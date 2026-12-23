/-
The levels of the potential of the sum of 7₄, checked in integers.
-/
import Canon.VolumeConjecture.Modularity.Proofs.Effective.CoverSplit
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenFour.Data

/-!
# The plane certificate of `7₄`

The levels that the criterion of non-vanishing asks of the sum of `7₄` from the level `256` on:
about `0.111` below the value at the saddle on the torus off the inner region, on the lines and
on the segments over the shell, and `0.065` on the plane off the ellipsoid of radius `0.43`.  The
subdivisions of the covers are recorded, two bits a node, in pieces that the kernel checks one
by one.

## Main definitions

* `VolumeConjecture.ModularityAux.SevenFour.planeCertificate`: the data.
* `VolumeConjecture.ModularityAux.SevenFour.program`: its program, written out, so that the tests
  do not compile it at each box.

## Main results

* `VolumeConjecture.ModularityAux.SevenFour.outerCheck_planeCertificate` and the other tests.
-/

open VolumeConjecture.Expansion

namespace VolumeConjecture.ModularityAux.SevenFour

open Expansion.SevenFour (sumData)
open GridBox (covers_of_halves covers_of_recorded)
open HeightTable (packWords)

/-- The data: the slant in units of `2⁻¹²`, the boxes of the saddle of the certificate of the
expansion, and the norm, the upper triangular factor of the form on the plane. -/
def planeCertificate : PlaneCertificate 3 where
  plane :=
    { slant := ![![892, 635, 635], ![529, 2802, 42], ![529, 42, 2802]]
      saddleRe := [(108419, 108420), (76862, 76863), (76862, 76863)]
      saddleIm := [(-31206, -31193), (-42245, -42232), (-42245, -42232)] }
  region := [(141, 236), (6, 209), (6, 209)]
  argRegion := [(141, 236), (6, 209), (4, 210), (6, 209), (4, 210)]
  height := 146800
  level := 757770744
  planeLevel := 806303874
  saddleLevel := 877340000
  norm := [[(363, 0), (15, 0), (15, 0)], [(0, 0), (208, 0), (20, 0)], [(0, 0), (0, 0), (207, 0)]]
  radius := 443

/-- The compiled constants of the sum and the plane. -/
def program : PlaneProgram where
  terms := [
    ⟨4, false, 141, 236, 1, 0, packWords 96 [892, 635, 635], 0⟩,
    ⟨1, true, 6, 209, packWords 96 [0, 1], 0, packWords 96 [529, 2802, 42], 0⟩,
    ⟨1, true, 4, 210, 1, packWords 96 [0, 1], packWords 96 [363, 0, 593],
      packWords 96 [0, 2167]⟩,
    ⟨1, true, 6, 209, packWords 96 [0, 0, 1], 0, packWords 96 [529, 42, 2802], 0⟩,
    ⟨1, true, 4, 210, 1, packWords 96 [0, 0, 1], packWords 96 [363, 593],
      packWords 96 [0, 0, 2167]⟩]
  columns := [
    ⟨packWords 96 [1, 0, 1, 0, 1], 0, packWords 96 [892, 529, 363, 529, 363], 0, 0,
      packWords 96 [5684, 6064, 6064], packWords 96 [2842, 1950, 1950]⟩,
    ⟨packWords 96 [0, 1], packWords 96 [0, 0, 1], packWords 96 [635, 2802, 0, 42, 593],
      packWords 96 [0, 0, 2167], 0, packWords 96 [6064, 12478, 1438],
      packWords 96 [4114, 6239, 719]⟩,
    ⟨packWords 96 [0, 0, 0, 1], packWords 96 [0, 0, 0, 0, 1], packWords 96 [635, 42, 593, 2802],
      packWords 96 [0, 0, 0, 0, 2167], 0, packWords 96 [6064, 1438, 12478],
      packWords 96 [4114, 719, 6239]⟩]
  basePos := 0
  baseNeg := 0
  offsetPos := packWords 96 [0, 0, 170444, 0, 170444]
  offsetNeg := packWords 96 [410751, 581215, 0, 581215]
  offsetWidth := packWords 96 [18, 20, 38, 20, 38]
  linPos := packWords 96 [3210684, 3516989, 3516989]
  linNeg := 0
  constPos := 0
  constNeg := 1821241856
  offsetError := 68730188800

theorem program_planeCertificate : planeCertificate.program sumData = program := by
  decide +kernel

theorem valid_planeCertificate : planeCertificate.valid sumData = true := by decide +kernel

theorem innerRegion_planeCertificate :
    planeCertificate.innerRegion = [(142, 235), (7, 208), (7, 208)] := by
  decide +kernel

theorem innerArgRegion_planeCertificate :
    planeCertificate.innerArgRegion sumData =
      [(142, 235), (7, 208), (6, 208), (7, 208), (6, 208)] := by
  decide +kernel

/-- The real values off the inner region. -/
theorem outerCheck_planeCertificate :
    PlaneProgram.outerCheck 3 program planeCertificate.innerRegion
      (planeCertificate.innerArgRegion sumData) planeCertificate.level = true := by
  rw [innerRegion_planeCertificate, innerArgRegion_planeCertificate]
  exact
  (covers_of_halves 63 (by decide +kernel)
   (covers_of_recorded 0x2a20a228a0aaa80000 (by decide +kernel))
   (covers_of_halves 62 (by decide +kernel)
    (covers_of_halves 61 (by decide +kernel)
     (covers_of_halves 60 (by decide +kernel)
      (covers_of_halves 59 (by decide +kernel)
       (covers_of_recorded (packWords 256
         [0x5618186005886200586081801618186005888062818801a222061820622800,
          0x5a8060688a2018016218801688a20181a0600588620006881a22288882018862,
          0x1])
         (by decide +kernel))
       (covers_of_halves 58 (by decide +kernel)
        (covers_of_recorded (packWords 256
          [0x68a081a282018600586061800586081618200068186081a822288a0880618200,
           0x1586806180168a081a28201860016182058608005])
          (by decide +kernel))
        (covers_of_recorded (packWords 256
          [0x806a808aa08a2020aa082a202186061808618186020618186021860620808000,
           0x16a01a801a2])
          (by decide +kernel))
       )
      )
      (covers_of_halves 59 (by decide +kernel)
       (covers_of_halves 58 (by decide +kernel)
        (covers_of_recorded (packWords 256
          [0xa082a005a21860066200586061801621860001a18260058606180062818a000,
           0x292424900a6208a200a6])
          (by decide +kernel))
        (covers_of_halves 57 (by decide +kernel)
         (covers_of_recorded (packWords 256
           [0xa0a2822800019826021a20260a086005a2828a006888a0a28006a081a2820000,
            0x166098086a009826021a280016a0a2801a228a001a2828a006a08])
           (by decide +kernel))
         (covers_of_recorded (packWords 256
           [0x292424900a49092400a68a009a2800a2802982602800])
           (by decide +kernel))
        )
       )
       (covers_of_halves 58 (by decide +kernel)
        (covers_of_halves 57 (by decide +kernel)
         (covers_of_halves 56 (by decide +kernel)
          (covers_of_recorded (packWords 256
            [0x228818600168a0a2801a228a001a22828a0068a0a280005a8060688a2018000,
             0x1661808986020681801986])
            (by decide +kernel))
          (covers_of_recorded (packWords 256
            [0xa2828a001a82068a0a280005a2828a0068a0a280068a20a2801a228828a00000,
             0x166180898602061a001986022618081a0680016a2801])
            (by decide +kernel))
         )
         (covers_of_recorded (packWords 256
           [0x292424900a681a00a09a06802800a490924029860226180800])
           (by decide +kernel))
        )
        (covers_of_recorded (packWords 256
          [0xa0100a8a0a280490a2828a012400a8a0a2804a2828a01092402a221242490004,
           0x2a2828a0128a0a280428a0a2804a2828])
          (by decide +kernel))
       )
      )
     )
     (covers_of_halves 60 (by decide +kernel)
      (covers_of_halves 59 (by decide +kernel)
       (covers_of_recorded (packWords 256
         [0x886849002a488220816490119204026480a8085886180184a80029826020a800,
          0x288984610982802924202192421249084029220])
         (by decide +kernel))
       (covers_of_halves 58 (by decide +kernel)
        (covers_of_halves 57 (by decide +kernel)
         (covers_of_recorded 0x29826020a6098080 (by decide +kernel))
         (covers_of_halves 56 (by decide +kernel)
          (covers_of_halves 55 (by decide +kernel)
           (covers_of_recorded 0x1649011924040 (by decide +kernel))
           (covers_of_halves 54 (by decide +kernel)
            (covers_of_recorded (packWords 256
              [0x2a490829242020a92420a4908080])
              (by decide +kernel))
            (covers_of_recorded (packWords 256
              [0x2609801009924046481098260026118426098002161184260a01184610a20400,
               0x24042649009924000a82a0219240464901099240260008584610982600461184,
               0x2a0a8086490119])
              (by decide +kernel))
           )
          )
          (covers_of_halves 55 (by decide +kernel)
           (covers_of_recorded 0x1649011924040 (by decide +kernel))
           (covers_of_halves 54 (by decide +kernel)
            (covers_of_recorded (packWords 256
              [0x2a82a42020a92420a4908080])
              (by decide +kernel))
            (covers_of_recorded (packWords 256
              [0x9826002a0a80864901192404269009924000216118428a01184610982600400,
               0x26118426098009a0464901098260008649084611842100a82a0219240464901])
              (by decide +kernel))
           )
          )
         )
        )
        (covers_of_recorded 0x28a08 (by decide +kernel))
       )
      )
      (covers_of_halves 59 (by decide +kernel)
       (covers_of_halves 58 (by decide +kernel)
        (covers_of_recorded (packWords 256
          [0x12490a2040464884901011a600648128618006a086098260218016181860000,
           0x292424900a49092400a980829826020056118426098])
          (by decide +kernel))
        (covers_of_recorded (packWords 256
          [0xa00a228a0280a888684900a192400a9242609800a490a20082a822002a22800,
           0x28a0a8280a9])
          (by decide +kernel))
       )
       (covers_of_halves 58 (by decide +kernel)
        (covers_of_halves 57 (by decide +kernel)
         (covers_of_halves 56 (by decide +kernel)
          (covers_of_recorded (packWords 256
            [0x864900a192400101164901192404286490099240011924046109920260040404,
             0x1592404649010a2821924028a086490004649011924042])
            (by decide +kernel))
          (covers_of_recorded (packWords 256
            [0x119240428864900a2821924001192404649010a2821924028a0864900040404,
             0x15924046490109826490004649011924042864900a1924001011649])
            (by decide +kernel))
         )
         (covers_of_recorded (packWords 256
           [0x292424900aa0a804a2828a010a828128a0a280400a49092402928a0a04249000])
           (by decide +kernel))
        )
        (covers_of_halves 57 (by decide +kernel)
         (covers_of_halves 56 (by decide +kernel)
          (covers_of_halves 55 (by decide +kernel)
           (covers_of_halves 54 (by decide +kernel)
            (covers_of_recorded (packWords 256
              [0x282020aa220a80800a64901192042649009924000984610992026000aa088200,
               0x2192404649010a2219240286490002649011924042864900a19240002a8a082a,
               0x2a82])
              (by decide +kernel))
            (covers_of_recorded (packWords 256
              [0x28a0a2064909924026490004924260980100a282192426098012490a280400])
              (by decide +kernel))
           )
           (covers_of_recorded 0x2 (by decide +kernel))
          )
          (covers_of_halves 55 (by decide +kernel)
           (covers_of_halves 54 (by decide +kernel)
            (covers_of_halves 53 (by decide +kernel)
             (covers_of_recorded (packWords 256
               [0x8086490119240428a0864900a28219240002a8a082a282020aa2820a8a080800,
                0x2a82a02192404649010a821924028a086490002a0a])
               (by decide +kernel))
             (covers_of_recorded (packWords 256
               [0x1099240286490002a808649011924042864900a19240002aa020aa0aa080800,
                0x2992404649])
               (by decide +kernel))
            )
            (covers_of_recorded (packWords 256
              [0x4924264900992400100a2828a01612426490099240012490992402649000400,
               0x28a0a064909826900])
              (by decide +kernel))
           )
           (covers_of_recorded 0x2 (by decide +kernel))
          )
         )
         (covers_of_recorded (packWords 256
           [0x288a20a82a00a90a400a22882a0a802a429000])
           (by decide +kernel))
        )
       )
      )
     )
    )
    (covers_of_halves 61 (by decide +kernel)
     (covers_of_halves 60 (by decide +kernel)
      (covers_of_halves 59 (by decide +kernel)
       (covers_of_halves 58 (by decide +kernel)
        (covers_of_recorded (packWords 256
          [0x892041a2100a9220880a190a020590640419820586061800621a000a61808a00,
           0x26181262024808a4882064])
          (by decide +kernel))
        (covers_of_halves 57 (by decide +kernel)
         (covers_of_recorded 0x2986022618080 (by decide +kernel))
         (covers_of_halves 56 (by decide +kernel)
          (covers_of_recorded 0x1641901059064040 (by decide +kernel))
          (covers_of_halves 55 (by decide +kernel)
           (covers_of_recorded (packWords 256
             [0x618002058604986006181261800416181262018604a0100a9224808a48920200,
              0x2a2808a8a020641901264190019064049906000899064049860061812])
             (by decide +kernel))
           (covers_of_recorded (packWords 256
             [0x6419012641900020648618120416181281860498600100aa24808a48920200,
              0x2861812618019064049860008a8a022a28081906404986])
             (by decide +kernel))
          )
         )
        )
       )
       (covers_of_recorded 0x288a20 (by decide +kernel))
      )
      (covers_of_halves 59 (by decide +kernel)
       (covers_of_halves 58 (by decide +kernel)
        (covers_of_recorded (packWords 256
          [0x69800642819826000168a2061801986022618081860016181860058606180000,
           0x292424900a8a60200a490924029860226180800561812618024a010648840418])
          (by decide +kernel))
        (covers_of_halves 57 (by decide +kernel)
         (covers_of_recorded (packWords 256
           [0x288a206419001906404a281906400105906404a2190640064181264180040404,
            0x90128a0641900041641901288a206419001906404a2288190640010105641901,
            0x15906404986400641])
           (by decide +kernel))
         (covers_of_recorded (packWords 256
           [0x292424900a49092400aa2804a8810a2828a0128a0a280402924288a2049000])
           (by decide +kernel))
        )
       )
       (covers_of_halves 58 (by decide +kernel)
        (covers_of_recorded (packWords 256
          [0x288a880a280a920280a288a068841900aa12618024a008a88200a82a000])
          (by decide +kernel))
        (covers_of_halves 57 (by decide +kernel)
         (covers_of_halves 56 (by decide +kernel)
          (covers_of_halves 55 (by decide +kernel)
           (covers_of_recorded (packWords 256
             [0x404a2819064000aa228808a88a020099064049906400618126418002a8822000,
              0x8a0a2064990640092618004192618024a0100aa2088641901288a06419001906,
              0x2])
             (by decide +kernel))
           (covers_of_halves 54 (by decide +kernel)
            (covers_of_recorded (packWords 256
              [0x8a8a020641901288a206419001906404a228819064000aa228808a88a202000,
               0x2aa8081906404a8190640064190128a064190002aa022a2880802a28])
              (by decide +kernel))
            (covers_of_recorded (packWords 256
              [0x28a0a28064986400a126419000416212641900249906400100])
              (by decide +kernel))
           )
          )
          (covers_of_recorded 0x2 (by decide +kernel))
         )
         (covers_of_recorded (packWords 256
           [0x28a08a8a00a2822a2800a92402a49000])
           (by decide +kernel))
        )
       )
      )
     )
     (covers_of_halves 60 (by decide +kernel)
      (covers_of_recorded (packWords 256
        [0x9068920402a00aa420219240292420984610a800868492421002816181840080,
         0x2a20a8229808a920229218604a0081])
        (by decide +kernel))
      (covers_of_halves 59 (by decide +kernel)
       (covers_of_halves 58 (by decide +kernel)
        (covers_of_recorded (packWords 256
          [0x2980186404986001010169084924210116118428980118469010982600404040,
           0xa49092400a4909240292a042a04a2828a010005a068406490101648920416181,
           0x292424900])
          (by decide +kernel))
        (covers_of_halves 57 (by decide +kernel)
         (covers_of_recorded (packWords 256
           [0x90982600400a92420a490a260008298461098260026119240426099240002000,
            0x289a4028649002aa80800a8a086849242a0100a282192428980124])
           (by decide +kernel))
         (covers_of_recorded (packWords 256
           [0x28a20a2a00aa400a22882a0a802a429000])
           (by decide +kernel))
        )
       )
       (covers_of_recorded (packWords 256
         [0x2068928041929802498600100a92284a60008986049860061901261900020000,
          0xa0280a2a60200a822a8028a08a8a002a900a92400288a819068402aa8080288a,
          0x2888a80a280a2828])
         (by decide +kernel))
      )
     )
    )
   )
  )

/-- The real values nearer than `4 / 256` to the ends. -/
theorem edgeCheck_planeCertificate :
    PlaneProgram.outerCheck 3 program (List.replicate 3 (4, 256))
      (List.replicate sumData.numTerms (4, 256 - 4)) planeCertificate.level = true :=
  PlaneProgram.outerCheck_mono (by decide +kernel) (by decide +kernel) outerCheck_planeCertificate

/-- The segments over the shell. -/
theorem segmentCheck_planeCertificate :
    planeCertificate.segmentCheck sumData program = true := by
  rw [PlaneCertificate.segmentCheck, innerRegion_planeCertificate, innerArgRegion_planeCertificate]
  exact
  (covers_of_halves 63 (by decide +kernel)
   (covers_of_recorded (packWords 256
     [0x428184900a80a2820a820a124212488424901860a028a0809228288288288a00,
      0x2908a2092])
     (by decide +kernel))
   (covers_of_halves 62 (by decide +kernel)
    (covers_of_recorded (packWords 256
      [0x2920a8089242818490280a22880a820a12248124248849018862028a080])
      (by decide +kernel))
    (covers_of_halves 61 (by decide +kernel)
     (covers_of_halves 60 (by decide +kernel)
      (covers_of_halves 59 (by decide +kernel)
       (covers_of_recorded 0x18606180 (by decide +kernel))
       (covers_of_halves 58 (by decide +kernel)
        (covers_of_recorded (packWords 256
          [0x1244049241092424901249042490490124904049221242490124904249049010,
           0x24909240492410a4])
          (by decide +kernel))
        (covers_of_recorded (packWords 256
          [0x4124404049242490129042490491012490424909240492410924124049241010,
           0x4049242490124904249049101092424901249042490491012490924049241092,
           0x24909240492410924124])
          (by decide +kernel))
       )
      )
      (covers_of_halves 59 (by decide +kernel)
       (covers_of_recorded 0x288a18286020a2260880 (by decide +kernel))
       (covers_of_halves 58 (by decide +kernel)
        (covers_of_recorded (packWords 256
          [0xa421240a218490a82092009242490124892404a104249049101611840464100,
           0x2a0a])
          (by decide +kernel))
        (covers_of_recorded (packWords 256
          [0x90124909240492410424a1092404924249012490410169011904045a04610100,
           0x9010a8290a4040a21a4046410986082620028864901190426182098800092424,
           0x29240a42])
          (by decide +kernel))
       )
      )
     )
     (covers_of_halves 60 (by decide +kernel)
      (covers_of_halves 59 (by decide +kernel)
       (covers_of_recorded 0x288a20a18286022862080 (by decide +kernel))
       (covers_of_halves 58 (by decide +kernel)
        (covers_of_recorded (packWords 256
          [0x4924104059064041164181040924249012490424892404a10491016181064040,
           0x24909240492424901249041092428490124909240])
          (by decide +kernel))
        (covers_of_recorded (packWords 256
          [0x2881906404a186086200641901286182188000a42829204902886212a2024800,
           0x290a40a249012924040a2])
          (by decide +kernel))
       )
      )
      (covers_of_recorded (packWords 256
        [0xa880028a40492410924129092404406606101681016810400a88288a82860200,
         0x2a40aa00a2824a4102a0921a04a88000a2824a4102a092421a04])
        (by decide +kernel))
     )
    )
   )
  )

/-- The lines over the region. -/
theorem lineCheck_planeCertificate : planeCertificate.lineCheck sumData = true :=
  
  (covers_of_recorded (S := fun _ => false) 0x28a0a2a0a2800 (by decide +kernel))

/-- The plane off the ellipsoid. -/
theorem farCheck_planeCertificate :
    planeCertificate.farCheck program = true := by
  simp only [PlaneCertificate.farCheck, Bool.and_eq_true]
  exact ⟨by decide +kernel,
    (covers_of_halves 63 (by decide +kernel)
     (covers_of_recorded (packWords 256
       [0xa28228a080a80a820a20a28228a08288a2028a028a082880a228288288288a00,
        0x288a0])
       (by decide +kernel))
     (covers_of_halves 62 (by decide +kernel)
      (covers_of_recorded (packWords 256
        [0x28a08a28228a08280a2880a20a2288288a2028288a20a0288a202880])
        (by decide +kernel))
      (covers_of_halves 61 (by decide +kernel)
       (covers_of_halves 60 (by decide +kernel)
        (covers_of_halves 59 (by decide +kernel)
         (covers_of_recorded 0x28a0a2808a2820a2822880 (by decide +kernel))
         (covers_of_halves 58 (by decide +kernel)
          (covers_of_halves 57 (by decide +kernel)
           (covers_of_recorded (packWords 256
             [0x161218061218202a02a080a0a205601888818888818888882828828828828880,
              0x2a08a092214602a02a08])
             (by decide +kernel))
           (covers_of_halves 56 (by decide +kernel)
            (covers_of_halves 55 (by decide +kernel)
             (covers_of_recorded (packWords 256
               [0x560162201a2058201862088a220160a086222208062822282228280a222820,
                0x1558016218806800558a00158806282806222])
               (by decide +kernel))
             (covers_of_recorded (packWords 256
               [0x828801560068288800611860216082821862062808a082880a22882228888820,
                0x154055600051a0a8206])
               (by decide +kernel))
            )
            (covers_of_halves 55 (by decide +kernel)
             (covers_of_recorded (packWords 256
               [0x866080988218480561011980586000a4886088184a808588a02000a228a0a00,
                0x292124029420a00a922080a8280561101151248404922182a01621004248494,
                0x29924])
               (by decide +kernel))
             (covers_of_recorded (packWords 256
               [0x846108584610061216100461148421611840100a28288a882a2020a28a220800,
                0x299240242a40a400a55100a49000aa02a006])
               (by decide +kernel))
            )
           )
          )
          (covers_of_halves 57 (by decide +kernel)
           (covers_of_halves 56 (by decide +kernel)
            (covers_of_halves 55 (by decide +kernel)
             (covers_of_recorded (packWords 256
               [0x200558a00158806282806222201608a20622220806228822288222880a222820,
                0x1562188015806800560162201a2058201862088a2])
               (by decide +kernel))
             (covers_of_recorded (packWords 256
               [0x560015600618288a0005816022160882281862062808a0880a22882228888820,
                0x15a0a82068288005])
               (by decide +kernel))
            )
            (covers_of_halves 55 (by decide +kernel)
             (covers_of_recorded (packWords 256
               [0x1512484049221602a01621004a4886208816048a8206188a08000a228a0a00,
                0x1240a00a80a922082805618110124849408660809882160480561011a80588a0,
                0x299064029420292])
               (by decide +kernel))
             (covers_of_recorded (packWords 256
               [0x18121618100416181218604816181058840100a28288a882a2020a28a2280800,
                0x2990502a4024a400aa00a55100a49002a00684610858461006])
               (by decide +kernel))
            )
           )
           (covers_of_halves 56 (by decide +kernel)
            (covers_of_halves 55 (by decide +kernel)
             (covers_of_recorded (packWords 256
               [0x22200a05860188888160618820820586018888816058220821608a20a2208800,
                0x162182a0058a0085608618220a2020055558200015818600586220058622016,
                0x156180580288158600a2])
               (by decide +kernel))
             (covers_of_recorded (packWords 256
               [0x8a0a208005586005600a28058860a80162802056180288158228188620880800,
                0x168a0a28801a2228a0801a2228a0806])
               (by decide +kernel))
            )
            (covers_of_recorded (packWords 256
              [0x490a0401264904249049100a4908492100a49084921029624810642812400040,
               0x4944492410502a4212484025440a4892040109444924110254402a42124840a,
               0x2a4244111090924])
              (by decide +kernel))
           )
          )
         )
        )
        (covers_of_halves 59 (by decide +kernel)
         (covers_of_recorded 0x28a82a020a28880 (by decide +kernel))
         (covers_of_halves 58 (by decide +kernel)
          (covers_of_halves 57 (by decide +kernel)
           (covers_of_halves 56 (by decide +kernel)
            (covers_of_recorded (packWords 256
              [0x9880621280562180098822184a0a2002a208852218a202208a00a822a208a080,
               0xa054188496001488580a880a8200a2a08a080a82056248106129220056218001,
               0x262808])
              (by decide +kernel))
            (covers_of_recorded (packWords 256
              [0x4a4184405844404a9210829085298001844a06620058441000aa028a22a80800,
               0x2a08aa0828a19100a80644112610a1002aa2000a88a48912402802a02449050])
              (by decide +kernel))
           )
           (covers_of_recorded 0x28a88280a2888a00 (by decide +kernel))
          )
          (covers_of_halves 57 (by decide +kernel)
           (covers_of_halves 56 (by decide +kernel)
            (covers_of_halves 55 (by decide +kernel)
             (covers_of_recorded (packWords 256
               [0xa822200598920052922005860416421800a8061248860281610a218488280200,
                0x5240492410a2162026005540092281262820155084a18000a261808990820828,
                0x1])
               (by decide +kernel))
             (covers_of_recorded (packWords 256
               [0x885860010a261808920828928422005986006600584410aa006860a18012a000,
                0x290a40464109828580046])
               (by decide +kernel))
            )
            (covers_of_halves 55 (by decide +kernel)
             (covers_of_recorded (packWords 256
               [0xa81a1040984290192110100a92410a440a4901290402a4a10a40258440015100,
                0x2a8a00a80a9124402a402486404a410249044911042a880])
               (by decide +kernel))
             (covers_of_recorded (packWords 256
               [0x4911042a44440924110912441100aa42440a440a1290402a44910290a404010,
                0x28aa00aa800aa402a402a04a41028911])
               (by decide +kernel))
            )
           )
           (covers_of_recorded (packWords 256
             [0x28aa0a800a2a82a000aa0a8082a828200])
             (by decide +kernel))
          )
         )
        )
       )
       (covers_of_halves 60 (by decide +kernel)
        (covers_of_halves 59 (by decide +kernel)
         (covers_of_recorded 0x28a0a82a022a080 (by decide +kernel))
         (covers_of_halves 58 (by decide +kernel)
          (covers_of_halves 57 (by decide +kernel)
           (covers_of_halves 56 (by decide +kernel)
            (covers_of_recorded (packWords 256
              [0x18648092218059205800a488218860a8002a208862189202208a028a220a080,
               0xa0544248499001488580a880a8202a20a080a2880a8205648106129820056180,
               0x262820a0])
              (by decide +kernel))
            (covers_of_recorded (packWords 256
              [0xa418444058444404a9812028920619002448606192005844110028a828a82000,
               0xa20228a19100a806441126110a100aa8000aa00a88a48912402802a024490504,
               0x2a20a])
              (by decide +kernel))
           )
           (covers_of_halves 56 (by decide +kernel)
            (covers_of_halves 55 (by decide +kernel)
             (covers_of_recorded (packWords 256
               [0x8a882200598920052a2005860416121800a806288160281604a2218860880200,
                0x19092404a2216206009228159002628200554015248a058000a28261808a4820])
               (by decide +kernel))
             (covers_of_recorded (packWords 256
               [0x5860004a282618089208a81422005986006600584410aa0068a061801502a000,
                0x24906404a81858005501288])
               (by decide +kernel))
            )
            (covers_of_halves 55 (by decide +kernel)
             (covers_of_recorded (packWords 256
               [0x24904491104a2449019104100a92410a440a4901290402a48912402644100140,
                0x28a8a0280a912440a4025090a4042a880a8191040])
               (by decide +kernel))
             (covers_of_recorded (packWords 256
               [0x9100924141028911049110492411100aa42440a440a1290402a4904292404010,
                0x288aa02a800aa40a40290a4042a44])
               (by decide +kernel))
            )
           )
          )
          (covers_of_recorded (packWords 256
            [0x28a0aa2802a8a000a2a2808a88200a2a0a028a822800])
            (by decide +kernel))
         )
        )
        (covers_of_halves 59 (by decide +kernel)
         (covers_of_recorded 0x2a0a28a8080 (by decide +kernel))
         (covers_of_halves 58 (by decide +kernel)
          (covers_of_halves 57 (by decide +kernel)
           (covers_of_halves 56 (by decide +kernel)
            (covers_of_recorded (packWords 256
              [0x42980191840028aa48082015844110a6021844aa001844aa006486061002a000,
               0x5402a6080244910498184298019810028aa4808200a25402a608024491049818,
               0x28aa40a8080a80a2])
              (by decide +kernel))
            (covers_of_halves 55 (by decide +kernel)
             (covers_of_recorded (packWords 256
               [0xa442444244100a8aa400a8a402911002a40a424440911109111109111111040,
                0x2a80aa028a91091002aa4100a290290491110])
               (by decide +kernel))
             (covers_of_recorded (packWords 256
               [0x2a2aa8000aa02a80a2a4424400aa4402a40a42441029109110910400])
               (by decide +kernel))
            )
           )
           (covers_of_recorded 0x28a2a800a28a8200 (by decide +kernel))
          )
          (covers_of_recorded 0x2a0a0a28aa0028a2a0800 (by decide +kernel))
         )
        )
       )
      )
     )
    )⟩

/-- The value at the saddle, from eight pieces of the segment above it. -/
theorem valueCheck_planeCertificate : planeCertificate.valueCheck sumData 3 = true := by
  decide +kernel

end VolumeConjecture.ModularityAux.SevenFour
