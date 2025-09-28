unit xdc_codegeneration;
{
Contains all structures and procedures responsible for generating code.
}

interface

uses
  xdc_deltas;

type
  codeGenType=(size,speed);
  {size = default, for 8088.  Generate smallest deltas possible.
  speed = enforces faster code for 8086 platforms at the expense of size}

const
  codeGenMax=64; {XXX in bytes}
  optimizeCode:codeGenType=speed;
  (* DRAM refresh enabled: *)
  REPMOVSWcycleCost=(33+40+40+13+40+40)+30; {one iteration of REP MOVSW}
  REPSTOSWcycleCost=40+40+30; {XXX one iteration of REP STOSW}
  lastAL:word=0; {we can cache AX because our runs are sorted by value}
  ALcached:boolean=false;
  MOVSswab:boolean=false;

  frameHeaderLen=14;
  frameHeaderCode:array[0..frameHeaderLen-1] of byte=(
    $C4,$15,$A0,$FD, {MOV     #$176640, R4 = rADDR}
    $C5,$15,$A2,$FD, {MOV     #$176642, R5 = rDATA}
    $C3,$15,$FF,$00, {MOV     #$177777, R3 = rSRC}
    $C3,$61          {ADD     PC,R3}
  );
  frameHeaderCycles=33*3+13; {XXX}

  frameFooterLen=2;
  frameFooterCode:array[0..frameFooterLen-1] of byte=(
    $87,$00          {RTS     PC     }
  );
  frameFooterCycles=33; {XXX}

  frameByteOverhead=frameHeaderLen+frameFooterLen;
  frameCycleOverhead=frameHeaderCycles+frameFooterCycles;



type
  opcodetype=record
    ow:word; {opcode byte}
    oc:real; {total cycle time (higher value of (IOs*4) vs. execution time}
  end;

  opcodeList=(
    clrRVAL0,
    clrRVAL1,
    ashcRVAL0,
    incRADDR,
    movRADDRim,
    movRDATAii,
    movRDATAim,
    movRDATAri,
    mvbRDATAri,
    movRDATAr0,
    mvbRDATAr0,
    movRLOOP,
    movRVAL,
    movRVAL0,
    movRVALrii,
    sobRLOOP,
    sobRLOOPw,
    swabRDATAi,
    swabRVAL1
  );

  opcodesType=array[opcodeList] of opcodeType;

  {Data structure to hold output of delta compilation step for later linking.
  "Values" are stored on the stack and, as such, must be word-aligned.}
  PEncodeTarget=^TEncodeTarget;
  TEncodeTarget=record
    codes:array[0..codeGenMax-1] of byte;
    numOpcodeBytes:word;
    numDataBytes:word;
    totalBytes:word;
    totalCycles:real; {in cycles, represents TOTAL execution time}
    modifiedAL:boolean;
    AL:word;
  end;

procedure encodeDelta(d:pdelta; var enc:TEncodeTarget);

implementation

uses
  support,
  xdc_globals,xdc_common,xdc_log;

const
  {Order MUST match that of opcodeList!}
  opcode:opcodesType=(
    {clrRVAL0}   (ow:$0a00; oc:13), { clr rVALUE0 }
    {clrRVAL1}   (ow:$0a01; oc:13), { clr rVALUE1 }
    {ashcRVAL0}  (ow:$7617; oc:50), { ashc imm, rVALUE0, oc:XXX }
    {incRADDR}   (ow:$0a8c; oc:40), { inc (rADDR) }
    {movRADDRim} (ow:$15cc; oc:50), { mov imm, (rADDR) }
    {movRDATAii} (ow:$14cd; oc:50), { mov (rSRC)+, (rDATA) }
    {movRDATAim} (ow:$15cd; oc:50), { mov imm, (rDATA) }
    {movRDATAri} (ow:$104d; oc:35), { mov rVALUE, (rDATA) }
    {mvbRDATAri} (ow:$904d; oc:40), { movb rVALUE, (rDATA) }
    {movRDATAr0} (ow:$100d; oc:35), { mov rVAL0, (rDATA) }
    {mvbRDATAr0} (ow:$900d; oc:40), { movb rVAL0, (rDATA) }
    {movRLOOP}   (ow:$15c2; oc:33), { mov imm, rLOOP }
    {movRVAL}    (ow:$15c1; oc:33), { mov imm, rVALUE }
    {movRVAL0}   (ow:$15c0; oc:33), { mov imm, rVAL0 }
    {movRVALrii} (ow:$14c1; oc:33), { mov (rSRC)+, rVALUE1 }
    {sobRLOOP}   (ow:$7e83; oc:30), { sob rLOOP, label }
    {sobRLOOPw}  (ow:$7e87; oc:30), { sob rLOOP, label }
    {swabRDATAi} (ow:$00cd; oc:40), { swab (rDATA) }
    {swabRVAL1}  (ow:$00c1; oc:13)  { swab rVALUE1 }
  );

procedure encodeDelta(d:pdelta; var enc:TEncodeTarget);
{Encode to multiple targets; pick best target based on user preference.
We will use this not just
in the encode step, but in the delta optimization step that comes before
actual encoding.}

const
  maxUnroll=6;

var
  encodes:array[0..3] of TEncodeTarget;
  b,numEnc:byte;
  opcodepos:byte;

  procedure injectOpcode(o:opcodeList);
  begin
    if debug > 3 then stdout('injectOpcode '+inttostr(opcode[o].ow)+' at '+inttostr(opcodePos)+' len '+
      inttostr(encodes[numEnc].numOpcodeBytes));
    encodes[numEnc].codes[opcodepos  ]:=lo(opcode[o].ow);
    encodes[numEnc].codes[opcodepos+1]:=hi(opcode[o].ow);
    inc(opcodePos,2);
    inc(encodes[numEnc].numOpcodeBytes,2);
    encodes[numEnc].totalCycles:=encodes[numEnc].totalCycles+opcode[o].oc;
  end;

  procedure injectWordval(w:word);
  begin
    if debug > 3 then stdout('injectWord '+inttostr(w)+' at '+inttostr(opcodePos)+' len '+
      inttostr(encodes[numEnc].numOpcodeBytes));
    encodes[numEnc].codes[opcodepos  ]:=lo(w);
    encodes[numEnc].codes[opcodepos+1]:=hi(w);
    inc(opcodePos,2);
    inc(encodes[numEnc].numOpcodeBytes,2);
  end;

  procedure injectOpcodeMOVSWash;
  begin
    injectOpcode(clrRVAL0);
    injectOpcode(movRVALrii);
    injectOpcode(ashcRVAL0);
    injectWordVal(8);
    injectOpcode(swabRVAL1);
    injectOpcode(movRDATAri);
    injectOpcode(incRADDR);
    injectOpcode(movRDATAr0);
  end;

  procedure injectOpcodeMOVSW;
  begin
    injectOpcode(movRVALrii);	{ 33 }
    injectOpcode(mvbRDATAri);	{ 40 }
    injectOpcode(incRADDR);	{ 40 }
    injectOpcode(swabRVAL1);	{ 13 }
    injectOpcode(mvbRDATAri);	{ 40 }
{   injectOpcode(incRADDR); }	{ 40 }
  end;

  procedure injectOpcodeMOVSB;  { 90 }
  begin
    injectOpcode(incRADDR);	{ 40 }
    injectOpcode(movRDATAii);   { 50 }
  end;

  procedure encodeSTOS2;
  var
    loop:byte;
  begin
    opcodepos:=0;
    injectOpcode(movRADDRim);
    injectWordVal(d^.startofs+$8000);
    {if AL not cached, set new one}
    if (lastAL<>d^.fillvalue) or not ALcached then begin
      if (d^.fillvalue=0) then begin
        injectOpcode(clrRVAL0);
      end else begin
        injectOpcode(movRVAL0);
        injectWordVal(d^.fillvalue);
      end;
      ALcached:=true;
      encodes[numEnc].AL:=d^.fillValue;
      encodes[numEnc].modifiedAL:=true;
    end;
    {inject STOSBs}
    for loop:=1 to d^.blength do begin
      injectOpcode(mvbRDATAr0);
      if (loop < d^.blength) then injectOpcode(incRADDR);
    end;
    with encodes[numEnc] do totalbytes:=numOpcodeBytes+numDataBytes;
    if debug > 2 then with encodes[numEnc] do stdout('STOS2: '+inttostr(totalbytes)+'='+inttostr(numOpcodeBytes)+'+'+
      inttostr(numDataBytes));
    inc(numEnc);
  end;

  procedure encodeMOVS;
  var
    loop:byte;
  begin
    opcodepos:=0;
    if d^.blength = 1 then begin
      injectOpcode(movRADDRim);
      injectWordVal(d^.startofs+$8000);
      if MOVSswab = false then begin
        MOVSswab := true;
        injectOpcode(movRDATAii);
      end else begin
        MOVSswab := false;
        injectOpcode(movRDATAii);
{	injectOpcode(swabRDATAi); XXX }
      end
    end
    else begin
      injectOpcode(movRADDRim);
      injectWordVal(d^.startofs+$8000);
      case d^.blength of
        2:begin
          injectOpcodeMOVSW;
        end;
        3:begin
          injectOpcodeMOVSW;
          injectOpcodeMOVSB;
{	  injectOpcode(movRDATAii); }
        end;
        4:begin
          injectOpcodeMOVSW;
          injectOpcode(incRADDR);
          injectOpcodeMOVSW;
        end;
        5:begin
          injectOpcodeMOVSW;
          injectOpcode(incRADDR);
          injectOpcodeMOVSW;
          injectOpcodeMOVSB;
{	  injectOpcode(movRDATAii); }
        end;
        6:begin
          injectOpcodeMOVSW;
          injectOpcode(incRADDR);
          injectOpcodeMOVSW;
          injectOpcode(incRADDR);
          injectOpcodeMOVSW;
        end;
        else
          fatalerr('cannot unroll MOVS beyond max unroll length');
          end;
        end;
        encodes[numEnc].numDataBytes:=d^.blength;
    with encodes[numEnc] do totalbytes:=numOpcodeBytes+numDataBytes;
    if debug > 2 then with encodes[numEnc] do stdout('MOVS: '+inttostr(totalbytes)+'='+inttostr(numOpcodeBytes)+'+'+
      inttostr(numDataBytes));
    inc(numEnc);
  end;

  procedure encodeREPSTOS;
  begin
    opcodepos:=0;
    injectOpcode(movRADDRim);
    injectWordVal(d^.startofs-1+$8000);
    injectOpcode(movRLOOP);
    injectWordVal(d^.blength);
    if (lastAL<>d^.fillvalue) or not ALcached then begin
      if (d^.fillvalue=0) then begin
        injectOpcode(clrRVAL0);
      end else begin
        injectOpcode(movRVAL0);
        injectWordVal(d^.fillvalue);
      end;
      ALcached:=true;
      encodes[numEnc].AL:=d^.fillValue;
      encodes[numEnc].modifiedAL:=true;
    end;
    injectOpcode(incRADDR);
    injectOpcode(mvbRDATAr0);
    injectOpcode(sobRLOOP);
    encodes[numEnc].totalCycles:=
      encodes[numEnc].totalCycles+((d^.blength-1)*(REPSTOSWcycleCost))-13;
    with encodes[numEnc] do totalbytes:=numOpcodeBytes+numDataBytes;
    if debug > 2 then with encodes[numEnc] do stdout('REPSTOS: '+inttostr(totalbytes)+'='+inttostr(numOpcodeBytes)+'+'+
      inttostr(numDataBytes));
    inc(numEnc);
  end;

  procedure encodeREPMOVSW4;
  begin
    opcodepos:=0;
{   ALcached:=false; } { clobbers rVALUE }
    injectOpcode(movRADDRim);
    injectWordVal(d^.startofs+$8000);
    injectOpcode(movRLOOP);
    injectWordVal((d^.blength) div 2);
    { cycleCost start }
{   injectOpcode(incRADDR); }
    injectOpcodeMOVSW;
    injectOpcode(incRADDR);
    injectOpcode(sobRLOOPw);
    if ((d^.blength mod 2) <> 0) then begin
      injectOpcode(movRDATAii);
    end;
    encodes[numEnc].totalCycles:=
      encodes[numEnc].totalCycles+((d^.blength-2)*(REPMOVSWcycleCost/2)-13);
    encodes[numEnc].numDataBytes:=d^.blength; {XXX}
    with encodes[numEnc] do totalbytes:=numOpcodeBytes+numDataBytes;
    if debug > 2 then with encodes[numEnc] do stdout('REPMOVSW4: '+inttostr(totalbytes)+'='+inttostr(numOpcodeBytes)+'+'+
      inttostr(numDataBytes));
    inc(numEnc);
  end;

begin
  fillchar(Enc,sizeof(Enc),$ff);
  fillchar(encodes,sizeof(encodes),0);
  for b:=0 to 3 do encodes[b].modifiedAL:=false;
  enc.numOpcodeBytes:=maxVChunk;
  enc.numDataBytes:=maxVChunk;
  enc.totalBytes:=maxVChunk*2;
  enc.totalCycles:=totalCyclesPerFrame;
  enc.modifiedAL:=false;
  numEnc:=0;
  MOVSswab:=false; { XXX broken }

  {encode in every way that makes sense}
  if d^.dtype=run then begin
    if d^.blength<=maxUnroll then encodeSTOS2;
    encodeREPSTOS;
  end;
  if d^.blength<=maxUnroll then encodeMOVS;
  encodeREPMOVSW4;

  {pick the best encode for our user preferences: size or speed}
  for b:=0 to numEnc-1 do begin
    if optimizeCode=size then begin
      if (encodes[b].totalBytes < Enc.totalBytes) then begin Enc:=encodes[b]; end
        else if (encodes[b].totalBytes = Enc.totalBytes) and (encodes[b].totalCycles < Enc.totalCycles) then Enc:=encodes[b];
    end;
    if optimizeCode=speed then begin
      if (encodes[b].totalCycles < Enc.totalCycles)
        then Enc:=encodes[b];
    end;
  end;
  if debug>2 then stdout('encoded using method '+inttostr(b)+' of '+inttostr(numEnc)+'; from '+
  inttostr(d^.blength)+' to '+inttostr(Enc.totalBytes)+', '+realtostr(Enc.totalCycles)+' cycles');
end;


end.

(*
vim: sw=2 et
*)
