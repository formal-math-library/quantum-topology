/-
The levels of the potential of the sum of 7₆, checked in integers.
-/
import Canon.VolumeConjecture.Modularity.Proofs.Effective.CoverSplit
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenSix.Data

/-!
# The plane certificate of `7₆`

The levels that the criterion of non-vanishing asks of the sum of `7₆` from the level `256` on:
about `0.093` below the value at the saddle on the torus off the inner region, on the lines and on
the segments over the shell, `0.133` nearer than `8/256` to the ends, and `0.0475` on the plane off
the ellipsoid of radius `0.479`.  The covers are checked along recorded subdivisions.

## Main definitions

* `VolumeConjecture.ModularityAux.SevenSix.planeCertificate`: the data.
* `VolumeConjecture.ModularityAux.SevenSix.program`: its program, written out, so that the tests
  do not compile it at each box.

## Main results

* `VolumeConjecture.ModularityAux.SevenSix.outerCheck_planeCertificate` and the other tests.
-/

open VolumeConjecture.Expansion

namespace VolumeConjecture.ModularityAux.SevenSix

open GridBox (covers_of_recorded)
open HeightTable (packWords)

open Expansion.SevenSix (sumData)

/-- The data: the slant in units of `2⁻¹²`, the boxes of the saddle of the certificate of the
expansion, and the norm, the upper triangular factor of the form on the plane. -/
def planeCertificate : PlaneCertificate 3 where
  plane :=
    { slant := ![![-761, -341, 29], ![-438, 296, 786], ![42, 909, 1183]]
      saddleRe := [(25038, 25039), (36114, 36115), (34969, 34970)]
      saddleIm := [(-72351, -72338), (-65900, -65887), (27607, 27620)] }
  region := [(14, 109), (24, 138), (12, 134)]
  argRegion := [(58, 208), (57, 218), (114, 234), (14, 109), (24, 138), (122, 244)]
  height := 52429
  level := 1109500000
  planeLevel := 1158400000
  saddleLevel := 1209436761
  norm := [[(233, 0), (1, 0), (0, 10)], [(0, 0), (195, 0), (52, 0)], [(0, 0), (0, 0), (186, 0)]]
  radius := 491

/-- The level nearer than `8 / 256` to the ends, in units of `2⁻³⁰`. -/
def edgeLevel : ℕ := 1066500000

/-- The compiled constants of the sum and the plane. -/
def program : PlaneProgram where
  terms := [
    ⟨1, false, 58, 208, packWords 96 [1, 1], 0, packWords 96 [0, 0, 815],
      packWords 96 [1199, 45]⟩,
    ⟨1, false, 57, 218, packWords 96 [0, 1, 1], 0, packWords 96 [0, 1205, 1969], 396⟩,
    ⟨1, false, 114, 234, 0, packWords 96 [0, 1], 438, packWords 96 [0, 296, 786]⟩,
    ⟨3, true, 14, 109, 1, 0, packWords 96 [0, 0, 29], packWords 96 [761, 341]⟩,
    ⟨2, true, 24, 138, packWords 96 [0, 1], 0, packWords 96 [0, 296, 786], 438⟩,
    ⟨2, false, 122, 244, 0, packWords 96 [0, 0, 1], 0, packWords 96 [42, 909, 1183]⟩]
  columns := [
    ⟨packWords 96 [1, 0, 0, 1], 0, packWords 96 [0, 0, 438],
      packWords 96 [1199, 396, 0, 761, 438, 42], packWords 96 [0, 0, 1182], packWords 96 [876, 69],
      packWords 96 [438, 365, 396]⟩,
    ⟨packWords 96 [1, 1, 0, 0, 1], packWords 96 [0, 0, 1], packWords 96 [0, 1205, 0, 0, 296],
      packWords 96 [45, 0, 296, 341, 0, 909], 0, packWords 96 [69, 3092, 3145],
      packWords 96 [296, 1546, 1205]⟩,
    ⟨packWords 96 [0, 1], packWords 96 [0, 0, 0, 0, 0, 1], packWords 96 [815, 1969, 0, 29, 786],
      packWords 96 [0, 0, 786, 0, 0, 1183], 1182, packWords 96 [0, 3145, 3938],
      packWords 96 [786, 1940, 1969]⟩]
  basePos := packWords 96 [0, 0, 256, 0, 0, 256]
  baseNeg := 0
  offsetPos := packWords 96 [0, 0, 119028, 0, 0, 119347]
  offsetNeg := packWords 96 [132110, 238411, 0, 13065, 119045]
  offsetWidth := packWords 96 [33, 36, 17, 16, 17, 19]
  linPos := packWords 96 [0, 379586, 490443]
  linNeg := 169733
  constPos := 0
  constNeg := 61033216
  offsetError := 25931942400

theorem program_planeCertificate : planeCertificate.program sumData = program := by
  decide +kernel

theorem innerRegion_planeCertificate :
    planeCertificate.innerRegion = [(15, 108), (25, 137), (13, 133)] := by
  decide +kernel

theorem innerArgRegion_planeCertificate :
    planeCertificate.innerArgRegion sumData =
      [(60, 206), (59, 216), (115, 233), (15, 108), (25, 137), (123, 243)] := by
  decide +kernel

theorem valid_planeCertificate : planeCertificate.valid sumData = true := by decide +kernel

/-- The real values off the inner region. -/
theorem outerCheck_planeCertificate :
    PlaneProgram.outerCheck 3 program planeCertificate.innerRegion
      (planeCertificate.innerArgRegion sumData) planeCertificate.level = true := by
  rw [innerRegion_planeCertificate, innerArgRegion_planeCertificate]
  exact
  (covers_of_recorded (packWords 256
    [0xa282061822288082888a220056180618205882802881862220828888a2200000,
     0x8081a2058818608186220200618186021860618081860886182202186061808,
     0x2a080801988085980a05860186080280a22a08801688a2016180618205860186,
     0x86182068a01860a00068a0a6022618081860618086181860202288a061818602,
     0x9104410a92022484482844868a0005860618016a0a801a2828a001a068a08001,
     0x8a20002a82a00a82a02449100a88288912440091244112449104409124411244,
     0x898080800a4909202a202816262081a80628198061820200a289826020a88082,
     0xa1102490449211042892091218016181a06a00002a20a490a400a068a0a2a0a2,
     0x4910a411040a41124491044102a880a80a490a12402a2800a92402a480249044,
     0xa0a000a82aa8002a2900a4909284002a900a82a09124400a2a49002449241102,
     0x28a282028aa20200a2a8aa0a800a2a2000aa20028a2820a28880aa2808a82022,
     0xaa4900a924000aa8200a92424900a49092400a82a002a280002a2a8a2a80000a,
     0x82a22880a82a802a0a8000a82a0aa8aa80002aaa80a800aa0000a828a8a20202,
     0x2a0a2])
    (by decide +kernel))

/-- The real values near the ends. -/
theorem edgeCheck_planeCertificate :
    PlaneProgram.outerCheck 3 program (List.replicate 3 (8, 256))
      (List.replicate 6 (8, 248)) edgeLevel = true :=
  (covers_of_recorded (packWords 256
    [0x1621880161818600588a0006181886200586061801a060a28018a0622800000,
     0x19880618205860618018680a28000586061801a0586098006218a0015860618,
     0x8058606180005866098006198200158606180161818600161818600586061800,
     0x686180260a8016a018161818600686200061818862000244910449121a6001a,
     0x4a6006861800586061a600016819880161818600586061800001a60058606180,
     0x9298000a2a449100a9120028a22820a28880926180260a8000a4241244910442,
     0xa20202a449100a9200a16182600286260800028aa02a0a4491000a828a282028,
     0x80a8282a22a080a82a80260988000a288a02a0aa249002a44a260000a28288a8,
     0x2a])
    (by decide +kernel))

/-- The segments over the shell. -/
theorem segmentCheck_planeCertificate :
    planeCertificate.segmentCheck sumData program = true := by
  rw [PlaneCertificate.segmentCheck, innerRegion_planeCertificate, innerArgRegion_planeCertificate]
  exact
  (covers_of_recorded (packWords 256
    [0x80162818806218828001a28260058862016182028a00588620281a0a20a20000,
     0x18016181860001681a01a0680058606180058618206188801621880868a020a2,
     0x249092404922481a186006618000a1a202868280056181860058606180058606,
     0x5982600586061800660980161818600009282860a019860068198202862000,
     0x208162881862006a02198208280000a90a40290a4042a420a1a0028490a18286,
     0x8186005860618005860618016181860001618186005a0680681a000686201886,
     0xa00249092404922481986006861800028a404a2818600a219826002886280059,
     0x900aa4028a4040a290a600290a260058698006a0161818600000a828a042a0a1,
     0x2a])
    (by decide +kernel))

/-- The lines over the region. -/
theorem lineCheck_planeCertificate : planeCertificate.lineCheck sumData = true := by decide +kernel

/-- The plane off the ellipsoid. -/
theorem farCheck_planeCertificate :
    planeCertificate.farCheck program = true :=
  Bool.and_eq_true_iff.2 ⟨by decide +kernel,
  (covers_of_recorded (packWords 256
    [0x2805818a02281888a08a001860618092218880a06228822888280a222888000,
     0x200a2a280a8082a200561818600588620068a0158061880a2001a280628818a2,
     0x2889242490124a80982804288a205900a2161092a0000a286428480a0a6088,
     0x4905212404260a180868a00982a021610a000a22a0828a09121808a22608828,
     0xa80502a50280a218449240002a0a8a880802a280a80a82a00a12442846810125,
     0x6a09801a8001846421600a068a00a18822818a05808a0000a8a028a90a402a0,
     0x4486028002a2a028a800a28a00a8a082a200911119044112860921808a281602,
     0xa2a82802a88028a28910a410289250102890a42404a42824a0100a2a24808a1,
     0x9110000aa0aa002a0a80a8a10a2402a090a8240428aa020aa0224860610a000,
     0x2aa00aa028aaa4002aa00a829091])
    (by decide +kernel))⟩

/-- The value at the saddle, from eight pieces of the segment above it. -/
theorem valueCheck_planeCertificate : planeCertificate.valueCheck sumData 3 = true := by
  decide +kernel

end VolumeConjecture.ModularityAux.SevenSix
