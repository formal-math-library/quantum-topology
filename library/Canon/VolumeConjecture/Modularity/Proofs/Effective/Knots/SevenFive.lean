/-
The levels of the potential of the sum of 7₅, checked in integers.
-/
import Canon.VolumeConjecture.Modularity.Proofs.Effective.CoverSplit
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenFive.Data

/-!
# The plane certificate of `7₅`

The levels that the criterion of non-vanishing asks of the sum of `7₅` from the level `256` on:
`0.081` below the value at the saddle on the torus off the inner region, on the lines and on the
segments over the shell, `0.098` nearer than `2/256` to the ends, and `0.046` on the plane off the
ellipsoid of radius `0.4`.  The slant is the one at which the Hessian form on the plane is real.

## Main definitions

* `VolumeConjecture.ModularityAux.SevenFive.planeCertificate`: the data.
* `VolumeConjecture.ModularityAux.SevenFive.program`: its program, written out, so that the tests
  do not compile it at each box.

## Main results

* `VolumeConjecture.ModularityAux.SevenFive.outerCheck_planeCertificate` and the other tests.
-/

open VolumeConjecture.Expansion

namespace VolumeConjecture.ModularityAux.SevenFive

open Expansion.SevenFive (sumData)
open GridBox (covers_of_halves covers_of_recorded)
open HeightTable (packWords)

/-- The data: the slant in units of `2⁻¹²`, the boxes of the saddle of the certificate of the
expansion, and the norm, the upper triangular factor of the form on the plane. -/
def planeCertificate : PlaneCertificate 3 where
  plane :=
    { slant := ![![711, -474, -14], ![-452, 553, -985], ![-73, -1441, 1105]]
      saddleRe := [(27269, 27270), (105821, 105822), (21566, 21567)]
      saddleIm := [(56268, 56281), (15794, 15807), (30027, 30040)] }
  region := [(15, 97), (158, 244), (2, 113)]
  argRegion := [(158, 244), (15, 97), (39, 217), (143, 254), (4, 252)]
  height := 52429
  level := 1014175000
  planeLevel := 1051755000
  saddleLevel := 1100300000
  norm := [[(220, 0), (0, 6), (19, 0)], [(0, 0), (270, 0), (0, 64)], [(0, 0), (0, 0), (186, 0)]]
  radius := 405

/-- The level nearer than `2 / 256` to the ends, in units of `2⁻³⁰`. -/
def edgeLevel : ℕ := 996350000

/-- The compiled constants of the sum and the plane. -/
def program : PlaneProgram where
  terms := [
    ⟨3, false, 158, 244, packWords 96 [0, 1], 0, packWords 96 [0, 553],
      packWords 96 [452, 0, 985]⟩,
    ⟨3, true, 15, 97, 1, 0, 711, packWords 96 [0, 474, 14]⟩,
    ⟨1, true, 39, 217, packWords 96 [0, 1], 1, packWords 96 [0, 1027],
      packWords 96 [1163, 0, 971]⟩,
    ⟨1, false, 143, 254, 0, packWords 96 [0, 0, 1], packWords 96 [73, 1441],
      packWords 96 [0, 0, 1105]⟩,
    ⟨0, true, 4, 252, packWords 96 [0, 1], packWords 96 [0, 0, 1], packWords 96 [0, 1994],
      packWords 96 [379, 0, 2090]⟩]
  columns := [
    ⟨packWords 96 [0, 1], packWords 96 [0, 0, 1], packWords 96 [0, 711, 0, 73],
      packWords 96 [452, 0, 1163, 0, 379], packWords 96 [0, 2022], packWords 96 [904, 0, 1816],
      packWords 96 [452, 1469, 831]⟩,
    ⟨packWords 96 [1, 0, 1, 0, 1], 0, packWords 96 [553, 0, 1027, 1441, 1994],
      packWords 96 [0, 474], packWords 96 [2022, 0, 6713], packWords 96 [0, 8924],
      packWords 96 [553, 4462, 2547]⟩,
    ⟨0, packWords 96 [0, 0, 0, 1, 1], 0, packWords 96 [985, 14, 971, 1105, 2090],
      packWords 96 [0, 6713], packWords 96 [1816, 0, 6150], packWords 96 [985, 4166, 3075]⟩]
  basePos := packWords 96 [0, 0, 0, 256]
  baseNeg := 0
  offsetPos := packWords 96 [0, 116955]
  offsetNeg := packWords 96 [32940, 0, 149912, 285216, 318156]
  offsetWidth := packWords 96 [18, 17, 35, 19, 37]
  linPos := packWords 96 [0, 1569485]
  linNeg := packWords 96 [302636, 0, 1023973]
  constPos := 0
  constNeg := 295777536
  offsetError := 47963552000

theorem program_planeCertificate : planeCertificate.program sumData = program := by
  decide +kernel

theorem innerRegion_planeCertificate :
    planeCertificate.innerRegion = [(16, 96), (159, 243), (3, 112)] := by
  decide +kernel

theorem innerArgRegion_planeCertificate :
    planeCertificate.innerArgRegion sumData =
      [(159, 243), (16, 96), (41, 215), (144, 253), (6, 250)] := by
  decide +kernel

theorem valid_planeCertificate : planeCertificate.valid sumData = true := by decide +kernel

/-- The real values off the inner region. -/
theorem outerCheck_planeCertificate :
    PlaneProgram.outerCheck 3 program planeCertificate.innerRegion
      (planeCertificate.innerArgRegion sumData) planeCertificate.level = true := by
  rw [innerRegion_planeCertificate, innerArgRegion_planeCertificate]
  exact
  show GridBox.covers _ 64 _ = true from
    (covers_of_halves 63 (by decide +kernel)
     (covers_of_halves 62 (by decide +kernel)
      (covers_of_recorded 0x2a8a800 (by decide +kernel))
      (covers_of_halves 61 (by decide +kernel)
       (covers_of_halves 60 (by decide +kernel)
        (covers_of_recorded (packWords 256
          [0x1622016220600586062000a28288a20228a0828888a2200616182060828a000,
           0x2a02860a80156181860058606180058606180161818600016181860015860618,
           0x586061800586081618200002922480a0a48a202806161820586080a000922481,
           0x161818600161818600586061800016609801618186001a05860800561818600,
           0x8600924266098009982600015982600586061800660980161818600015860618,
           0x28a09240924249010a22a480828])
          (by decide +kernel))
        (covers_of_recorded (packWords 256
          [0x2a820a880856218600605986006058606180162188001621860002a820a88000,
           0x16181860001586061801618186001618186005860618000000aa02289204a80,
           0x2a02a0a8a000aa08a82002490982660980005981860058606180058698006898,
           0x2a80aa00a28249028924040a82a02a8])
          (by decide +kernel))
       )
       (covers_of_recorded (packWords 256
         [0x2a0a80a82a00a288828a82028a0a2800])
         (by decide +kernel))
      )
     )
     (covers_of_recorded 0x2a88228808 (by decide +kernel))
    )

/-- The real values near the ends. -/
theorem edgeCheck_planeCertificate :
    PlaneProgram.outerCheck 3 program (List.replicate 3 (2, 256))
      (List.replicate 5 (2, 254)) edgeLevel = true :=
  show GridBox.covers _ 64 _ = true from
    (covers_of_halves 63 (by decide +kernel)
     (covers_of_halves 62 (by decide +kernel)
      (covers_of_recorded 0x28a8a2a000 (by decide +kernel))
      (covers_of_halves 61 (by decide +kernel)
       (covers_of_halves 60 (by decide +kernel)
        (covers_of_halves 59 (by decide +kernel)
         (covers_of_recorded (packWords 256
           [0x860058606180058606201622001588818186000162188018586081a028062800,
            0x86001586061801a0161818806005860618000562188060588620180055888181,
            0x190618260055621860060586061801a0016181])
           (by decide +kernel))
         (covers_of_halves 58 (by decide +kernel)
          (covers_of_halves 57 (by decide +kernel)
           (covers_of_recorded (packWords 256
             [0x24a09982028068161a02805a0680a00a2800])
             (by decide +kernel))
           (covers_of_halves 56 (by decide +kernel)
            (covers_of_recorded (packWords 256
              [0x161818600185860800561818600586062005888180058606180161818600000,
               0x6180161818600000158606180161618260018600198280586061800055860618,
               0x1800015860618016181860016181860058606180005618186005860618005860,
               0x1860058606180058606180161818600015860618016181860016181860058606,
               0x6061800698016181860000586061801660980161818600185860618000015618,
               0x1561818600586])
              (by decide +kernel))
            (covers_of_recorded (packWords 256
              [0x2490a19a80268a00028668098000])
              (by decide +kernel))
           )
          )
          (covers_of_recorded (packWords 256
            [0x2490924049224a018600])
            (by decide +kernel))
         )
        )
        (covers_of_recorded (packWords 256
          [0x80600662005618186006620058606a018016181860001621988060001a188000,
           0xa01981860058606180005a806058606180162186000000006190198808562198,
           0x198600005a60058606180066061801618186980000158606180161818600161,
           0x2a404924249010a42a019860024909a8026609800056181869800058606618])
          (by decide +kernel))
       )
       (covers_of_recorded (packWords 256
         [0x2a0a80a82a00a22288a202a08a8260028a0a2800])
         (by decide +kernel))
      )
     )
     (covers_of_recorded 0x2a0a288228808 (by decide +kernel))
    )

/-- The segments over the shell. -/
theorem segmentCheck_planeCertificate :
    planeCertificate.segmentCheck sumData program = true := by
  rw [PlaneCertificate.segmentCheck, innerRegion_planeCertificate, innerArgRegion_planeCertificate]
  exact
  show GridBox.covers _ 64 _ = true from
    (covers_of_halves 63 (by decide +kernel)
     (covers_of_recorded (packWords 256
       [0x81621880600618186018862005a206061801a060621880186062188062288000,
        0x924124249049012898061802484909826005868061800a2189820015886201,
        0xa18016606180161801982805860002849880982805868a0061801a0680621880,
        0x10a42824a6002489204a18600586061a28000092424902490124908920428680,
        0x2a10a840a490129204092424901249092404])
       (by decide +kernel))
     (covers_of_recorded (packWords 256
       [0x249010a1828600586069801980000a422892404a60024a808588681802a0a000,
        0x2a0a40a4240a4290284a49010284a42901040a2429802498600284a2490])
       (by decide +kernel))
    )

/-- The lines over the region. -/
theorem lineCheck_planeCertificate : planeCertificate.lineCheck sumData = true := by decide +kernel

/-- The plane off the ellipsoid. -/
theorem farCheck_planeCertificate :
    planeCertificate.farCheck program = true := by
  simp only [PlaneCertificate.farCheck, Bool.and_eq_true]
  exact ⟨by decide +kernel,
    (covers_of_halves 63 (by decide +kernel)
     (covers_of_halves 62 (by decide +kernel)
      (covers_of_halves 61 (by decide +kernel)
       (covers_of_recorded (packWords 256
         [0x1a02061822188806818828822888028a08a0a2801888a088a20a2028a0a0a200,
          0xa282022a0818621482052288808a28200a228a028a0051560058818a00148550,
          0x2182a20200541852061480660816201886202152058806218808006216022818,
          0x158604922188015604009860226208186048616220202a08864])
         (by decide +kernel))
       (covers_of_recorded (packWords 256
         [0x49210a212920055100a488228819406050a0922188200a2288828a0028a22800,
          0x404a48912022512248081a8064050a0684190128000a28a200a922088282814,
          0x1044a4826018440161811042aa020a9820228486061980080191211841058461,
          0xa22a42248080a0aa124244900a0a490920202a00a121901911042a8248600191,
          0x2])
         (by decide +kernel))
      )
      (covers_of_halves 61 (by decide +kernel)
       (covers_of_recorded (packWords 256
         [0x420049282881642480292220161286000a228a0828a200a8822188608882a000,
          0x1a0209260218288862482021a060800a8a08a20282a0a0192404612410a18286,
          0x99092409228029222000a8a8082a282005561260041018461086061242180868,
          0x292424a102648600a192248000a490990924029242800])
         (by decide +kernel))
       (covers_of_recorded (packWords 256
         [0x2261082844a4042a9080244906404a824486001444a2481840428a0a28a08000,
          0x90441110912441126410a40644041100a22a22a080a028aa022a42248080a80a,
          0x46100028a8a029124402a0a84a4002849844a105840002449104491124411045,
          0xa80264410a49089124900000a2a80a90900a8a02a4124400a490a24028511248,
          0x2a80aa00aa4909100a9124400a128402a92429002])
         (by decide +kernel))
      )
     )
     (covers_of_halves 62 (by decide +kernel)
      (covers_of_recorded (packWords 256
        [0x1860226081a21860066180026208858118858026208028a00a22a2208a00a200,
         0xa08aa082a08a28a421a0082a09808690119104289860002a002a00a28228a08a,
         0x2])
        (by decide +kernel))
      (covers_of_recorded (packWords 256
        [0x1052606101610116248106212860040288a20a28289085202288861284208000,
         0x82641248920000a82a8200a490984240292824a002a6022480a6208a00155810,
         0x224819040648640404000a82a02a280a802a8a02a00a92410a490409240a8920,
         0xa840a29024444244409424411110a289210a6200244a824840590440249044a,
         0xa8aa9000aa40a2424402911100028aa0aa000a2aa40290028a88a48602002a90,
         0x2a80a2a00a2a02aa00])
        (by decide +kernel))
     )
    )⟩

/-- The value at the saddle, from eight pieces of the segment above it. -/
theorem valueCheck_planeCertificate : planeCertificate.valueCheck sumData 3 = true := by
  decide +kernel

end VolumeConjecture.ModularityAux.SevenFive
