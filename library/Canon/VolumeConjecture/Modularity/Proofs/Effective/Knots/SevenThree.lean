/-
The levels of the potential of the sum of 7₃ in three indices, checked in integers.
-/
import Canon.VolumeConjecture.Modularity.Proofs.Effective.CoverSplit
import Canon.VolumeConjecture.Modularity.Proofs.Reduced.SevenThreeData

/-!
# The plane certificate of `7₃`

The levels that the criterion of non-vanishing asks of the sum of `7₃` in the indices `(a, b, m)`
from the level `352` on: `0.067` below the value at the saddle on the torus off the inner region, on
the lines and on the segments over the shell, `0.074` nearer than `2/256` to the ends, and `0.038`
on the plane off the ellipsoid of radius `0.34`.  The subdivisions of the covers are
recorded, two bits a node, in pieces that the kernel checks one by one.

## Main definitions

* `VolumeConjecture.ModularityAux.SevenThree.planeCertificate`: the data.
* `VolumeConjecture.ModularityAux.SevenThree.program`: its program, written out, so that the tests
  do not compile it at each box.

## Main results

* `VolumeConjecture.ModularityAux.SevenThree.outerCheck_planeCertificate` and the other tests.
-/

open VolumeConjecture.Expansion

namespace VolumeConjecture.ModularityAux.SevenThree

open GridBox (covers_of_halves covers_of_recorded)
open HeightTable (packWords)

/-- The data: the slant in units of `2⁻¹²`, the boxes of the saddle, and the norm, the upper
triangular factor of the form on the plane. -/
def planeCertificate : PlaneCertificate 3 where
  plane :=
    { slant := ![![733, -1144, -261], ![-870, -188, 1141], ![-139, 2135, -2333]]
      saddleRe := [(18623, 18624), (108233, 108234), (35019, 35020)]
      saddleIm := [(-4738, -4721), (-26791, -26774), (-80394, -80377)] }
  region := [(2, 116), (160, 234), (20, 190)]
  argRegion := [(160, 234), (2, 116), (20, 190), (20, 190), (80, 216)]
  height := 52429
  level := 711739972
  planeLevel := 742878485
  saddleLevel := 784060000
  norm := [[(196, 0), (0, 22), (0, 58)], [(0, 0), (329, 0), (0, 109)], [(0, 0), (0, 0), (199, 0)]]
  radius := 351

/-- The level nearer than `2 / 256` to the ends, in units of `2⁻³⁰`. -/
def edgeLevel : ℕ := 704760651

/-- The compiled constants of the sum and the plane. -/
def program : PlaneProgram where
  terms := [
    ⟨3, false, 160, 234, packWords 96 [0, 1], 0, packWords 96 [0, 0, 1141],
      packWords 96 [870, 188]⟩,
    ⟨1, true, 2, 116, 1, 0, 733, packWords 96 [0, 1144, 261]⟩,
    ⟨1, true, 20, 190, packWords 96 [0, 0, 1], 0, packWords 96 [0, 2135],
      packWords 96 [139, 0, 2333]⟩,
    ⟨1, true, 20, 190, packWords 96 [0, 1], packWords 96 [0, 0, 1], packWords 96 [0, 0, 3474],
      packWords 96 [731, 2323]⟩,
    ⟨0, true, 80, 216, packWords 96 [0, 1], 1, packWords 96 [0, 956, 1402], 1603⟩]
  columns := [
    ⟨packWords 96 [0, 1], packWords 96 [0, 0, 0, 0, 1], packWords 96 [0, 733],
      packWords 96 [870, 0, 139, 731, 1603], packWords 96 [0, 911, 4875], 4946,
      packWords 96 [2473, 143, 2332]⟩,
    ⟨packWords 96 [1, 0, 0, 1, 1], 0, packWords 96 [0, 0, 2135, 0, 956],
      packWords 96 [188, 1144, 0, 2323], packWords 96 [911, 0, 13593], packWords 96 [0, 18138],
      packWords 96 [768, 9069, 4834]⟩,
    ⟨packWords 96 [0, 0, 1], packWords 96 [0, 0, 0, 1], packWords 96 [1141, 0, 0, 3474, 1402],
      packWords 96 [0, 261, 2333], packWords 96 [4875, 13593], packWords 96 [0, 0, 16178],
      packWords 96 [2543, 8759, 8089]⟩]
  basePos := 0
  baseNeg := 0
  offsetPos := packWords 96 [0, 228283, 0, 333622]
  offsetNeg := packWords 96 [33448, 0, 367097, 0, 261753]
  offsetWidth := packWords 96 [23, 22, 27, 50, 45]
  linPos := packWords 96 [0, 3071505]
  linNeg := packWords 96 [425099, 0, 2020218]
  constPos := 0
  constNeg := 534103296
  offsetError := 99511193600

theorem program_planeCertificate : planeCertificate.program reducedData = program := by
  decide +kernel

theorem valid_planeCertificate : planeCertificate.valid reducedData = true := by decide +kernel

theorem innerRegion_planeCertificate :
    planeCertificate.innerRegion = [(3, 115), (161, 233), (21, 189)] := by
  decide +kernel

theorem innerArgRegion_planeCertificate :
    planeCertificate.innerArgRegion reducedData =
      [(161, 233), (3, 115), (21, 189), (22, 188), (82, 214)] := by
  decide +kernel

/-- The real values off the inner region. -/
theorem outerCheck_planeCertificate :
    PlaneProgram.outerCheck 3 program planeCertificate.innerRegion
      (planeCertificate.innerArgRegion reducedData) planeCertificate.level = true := by
  rw [innerRegion_planeCertificate, innerArgRegion_planeCertificate]
  exact
  (covers_of_halves 63 (by decide +kernel)
   (covers_of_halves 62 (by decide +kernel)
    (covers_of_recorded 0x2a0 (by decide +kernel))
    (covers_of_halves 61 (by decide +kernel)
     (covers_of_halves 60 (by decide +kernel)
      (covers_of_halves 59 (by decide +kernel)
       (covers_of_halves 58 (by decide +kernel)
        (covers_of_recorded (packWords 256
          [0x6218822818861808a00a056182068061801618206062201886208a0a202880,
           0x15860816181860018600561818600586061800618])
          (by decide +kernel))
        (covers_of_halves 57 (by decide +kernel)
         (covers_of_recorded (packWords 256
           [0x60058862005621880606180162188001618186005860618006218800a2282880,
            0x16620181618186006862000586098016181860018862005662018161818600])
           (by decide +kernel))
         (covers_of_halves 56 (by decide +kernel)
          (covers_of_recorded 0x288a20a280 (by decide +kernel))
          (covers_of_halves 55 (by decide +kernel)
           (covers_of_halves 54 (by decide +kernel)
            (covers_of_recorded (packWords 256
              [0x161818600161818600586061800056181860058606180058606180161820000,
               0x586061801618186000158606180161818600161818600586061800015860618,
               0x156181860058606180])
              (by decide +kernel))
            (covers_of_recorded (packWords 256
              [0x6181860058606180001619828018600561818600586061800660816182600000,
               0x158698006198260001586061801618186001])
              (by decide +kernel))
           )
           (covers_of_recorded (packWords 256
             [0x8186005860619860000059860066180058606618019860001618198600680000,
              0x168198600161])
             (by decide +kernel))
          )
         )
        )
       )
       (covers_of_halves 58 (by decide +kernel)
        (covers_of_halves 57 (by decide +kernel)
         (covers_of_recorded (packWords 256
           [0x119064049860062120586061801802a0886118420a48808618186020a228800,
            0x29264180292420a800a88a00a82805611840464901])
           (by decide +kernel))
         (covers_of_halves 56 (by decide +kernel)
          (covers_of_halves 55 (by decide +kernel)
           (covers_of_recorded (packWords 256
             [0x2182602021982600466098010829826020a60980808660811842021860618080,
              0x2a8086118420a6098082982602021846810808618186020a60a218082a])
             (by decide +kernel))
           (covers_of_recorded (packWords 256
             [0x1584610116980119826004040456609801198260040459826004660980101010])
             (by decide +kernel))
          )
          (covers_of_recorded (packWords 256
            [0x2924292420a490800a490a490a280292428000a882a200])
            (by decide +kernel))
         )
        )
        (covers_of_halves 57 (by decide +kernel)
         (covers_of_halves 56 (by decide +kernel)
          (covers_of_halves 55 (by decide +kernel)
           (covers_of_recorded (packWords 256
             [0x618088618186021886180801a801618186021860882888068888005860618000,
              0x159064041641810126180898602061801618105884049882281860016])
             (by decide +kernel))
           (covers_of_halves 54 (by decide +kernel)
            (covers_of_halves 53 (by decide +kernel)
             (covers_of_recorded (packWords 256
               [0x20618186021860618080058608861826020a0161818602186061808288a20000,
                0x161a8898260200186a2080059860226180818606180861818602006618089860])
               (by decide +kernel))
             (covers_of_recorded (packWords 256
               [0x901059064040498602261808186005906404164190101261808986020681a000,
                0x1641])
               (by decide +kernel))
            )
            (covers_of_recorded 0x1 (by decide +kernel))
           )
          )
          (covers_of_recorded (packWords 256
            [0x1900a099064020200a499064009264190002a641900898602022986022880800,
             0x292641900249a1064000a99064022641900a008a64])
            (by decide +kernel))
         )
         (covers_of_recorded (packWords 256
           [0x292a80424a100a8a0a2804a228810a2828a01288a0400a490924029242490004])
           (by decide +kernel))
        )
       )
      )
      (covers_of_halves 59 (by decide +kernel)
       (covers_of_halves 58 (by decide +kernel)
        (covers_of_recorded (packWords 256
          [0x2a488220886481184292208161a02600288988220280])
          (by decide +kernel))
        (covers_of_halves 57 (by decide +kernel)
         (covers_of_recorded (packWords 256
           [0x118404292420a488086118420a2184610801681618186001858606180000a820,
            0x4646101010a9082a80861184200586061981860000561184045849010116490,
            0x161184045a4])
           (by decide +kernel))
         (covers_of_recorded (packWords 256
           [0x49080858461011611840426118420984610800a48822192404610a4908200808,
            0xaa00291842098461080864610116118404291842098461080020a2611842098,
            0x288aa42021846901])
           (by decide +kernel))
        )
       )
       (covers_of_halves 58 (by decide +kernel)
        (covers_of_recorded (packWords 256
          [0x2020a908292428a80028a8019184045a40464901010a2828a490808a18602000,
           0x2a0a80989])
          (by decide +kernel))
        (covers_of_recorded (packWords 256
          [0x40402885649011a040464901000a4909240292424900292424900a4909240010,
           0x28a0a280a8164610116490119240])
          (by decide +kernel))
       )
      )
     )
     (covers_of_halves 60 (by decide +kernel)
      (covers_of_halves 59 (by decide +kernel)
       (covers_of_recorded (packWords 256
         [0x49860064190126180022a48920228808a88206419012618018a0586080a80080,
          0x2a0a9224808a489202022a4892022922480808190640])
         (by decide +kernel))
       (covers_of_halves 58 (by decide +kernel)
        (covers_of_halves 57 (by decide +kernel)
         (covers_of_halves 56 (by decide +kernel)
          (covers_of_recorded (packWords 256
            [0x905860404a818600586041641901012980898602061800586098016181860000,
             0x924049860498600928028292208162128248106488400a18640482886428005,
             0x290849282481])
            (by decide +kernel))
          (covers_of_recorded (packWords 256
            [0x428249864000aa200a499064009264190002a889860202298602264190080800,
             0x2a])
            (by decide +kernel))
         )
         (covers_of_halves 56 (by decide +kernel)
          (covers_of_halves 55 (by decide +kernel)
           (covers_of_recorded 0x1 (by decide +kernel))
           (covers_of_halves 54 (by decide +kernel)
            (covers_of_recorded (packWords 256
              [0x12618018604986000a0161812618018604986001058604986006181261800400,
               0x98600109242490124986009261800404a2818640498600641812618002828618,
               0x24909240492618024])
              (by decide +kernel))
            (covers_of_recorded (packWords 256
              [0x126180028261812618018604986000a0192260481058604a6006181261800400,
               0x2a4049224a0109242490124a6009261800404a4a098])
              (by decide +kernel))
           )
          )
          (covers_of_recorded (packWords 256
            [0x2a429024900aa2810a84092400a49092402924284a81000])
            (by decide +kernel))
         )
        )
        (covers_of_recorded (packWords 256
          [0x28a08a0a282280a82a00aa2a008aa0a80200a282282888a02a0a02a8822800])
          (by decide +kernel))
       )
      )
      (covers_of_halves 59 (by decide +kernel)
       (covers_of_recorded (packWords 256
         [0x2a8aa42020228a8aa020206181a0428190640498600080])
         (by decide +kernel))
       (covers_of_recorded (packWords 256
         [0x400a4909240292424900092a061900249092404a229224808190648920400100,
          0x2a0a2808a0a2828a08a028a02aa0800a828a02a809611a404002a900aa092])
         (by decide +kernel))
      )
     )
    )
   )
   (covers_of_recorded (packWords 256
     [0x2888a08a20a880a28a08a02a02a800a2288288a2202a0a280a82a2000a0])
     (by decide +kernel))
  )

/-- The real values near the ends. -/
theorem edgeCheck_planeCertificate :
    PlaneProgram.outerCheck 3 program (List.replicate 3 (2, 256))
      (List.replicate 5 (2, 254)) edgeLevel = true :=
  (covers_of_halves 63 (by decide +kernel)
   (covers_of_halves 62 (by decide +kernel)
    (covers_of_recorded 0x2a880 (by decide +kernel))
    (covers_of_halves 61 (by decide +kernel)
     (covers_of_halves 60 (by decide +kernel)
      (covers_of_halves 59 (by decide +kernel)
       (covers_of_recorded (packWords 256
         [0x61801618186001a060018a06005860618018158606201818600618188806200,
          0x161810561818600598205860806180061a001561820688])
         (by decide +kernel))
       (covers_of_halves 58 (by decide +kernel)
        (covers_of_recorded (packWords 256
          [0x982600586061800926180260a0158861801a016181860068a00061818862000,
           0x249])
          (by decide +kernel))
        (covers_of_halves 57 (by decide +kernel)
         (covers_of_halves 56 (by decide +kernel)
          (covers_of_halves 55 (by decide +kernel)
           (covers_of_recorded (packWords 256
             [0x6181860015860618016181860016181860058606180005a18806058862018000,
              0x15860661801988001])
             (by decide +kernel))
           (covers_of_recorded (packWords 256
             [0x8016181860019820586061800056181860058606180058606180161818600000,
              0x1586069801986000161819860066180001586061])
             (by decide +kernel))
          )
          (covers_of_recorded 0x249a0680092681800 (by decide +kernel))
         )
         (covers_of_recorded 0x249092404 (by decide +kernel))
        )
       )
      )
      (covers_of_recorded (packWords 256
        [0x2490924049242490109242a0182490a260058606180006198101885886201800])
        (by decide +kernel))
     )
     (covers_of_halves 60 (by decide +kernel)
      (covers_of_halves 59 (by decide +kernel)
       (covers_of_recorded (packWords 256
         [0x2a098602261808198105860402261808988206841a0586080980080])
         (by decide +kernel))
       (covers_of_halves 58 (by decide +kernel)
        (covers_of_recorded (packWords 256
          [0x9868001641901061a01886880056181860058606180058606180161818600000,
           0x249092405906404164190101092618024])
          (by decide +kernel))
        (covers_of_recorded (packWords 256
          [0xa2822a2800a42900a6419008990640200a2822a02888a0290a0299060228800,
           0x28a08aa0])
          (by decide +kernel))
       )
      )
      (covers_of_recorded (packWords 256
        [0x980800a42490264042490924066041619010100a61808a602261808190640200,
         0x2a0a2808a0a822828a08a028a02a2])
        (by decide +kernel))
     )
    )
   )
   (covers_of_recorded (packWords 256
     [0x2888a08a20a880a28a08a02a02a800a22288288a22028a10a280a82a2000a0])
     (by decide +kernel))
  )

/-- The segments over the shell. -/
theorem segmentCheck_planeCertificate :
    planeCertificate.segmentCheck reducedData program = true := by
  rw [PlaneCertificate.segmentCheck, innerRegion_planeCertificate, innerArgRegion_planeCertificate]
  exact
  (covers_of_halves 63 (by decide +kernel)
   (covers_of_halves 62 (by decide +kernel)
    (covers_of_halves 61 (by decide +kernel)
     (covers_of_halves 60 (by decide +kernel)
      (covers_of_recorded (packWords 256
        [0x1a8061a02a00562188060588818028a01a06818280a2800])
        (by decide +kernel))
      (covers_of_halves 59 (by decide +kernel)
       (covers_of_recorded (packWords 256
         [0x8800561818600586061800586098016181860000a4892022a2081a0681a02800,
          0x24909240492410a88282192404610a1826002861242])
         (by decide +kernel))
       (covers_of_recorded (packWords 256
         [0x249092404a410924249012490404aa022a24808186800])
         (by decide +kernel))
      )
     )
     (covers_of_halves 60 (by decide +kernel)
      (covers_of_recorded 0x186806a021621982080a200 (by decide +kernel))
      (covers_of_halves 59 (by decide +kernel)
       (covers_of_halves 58 (by decide +kernel)
        (covers_of_recorded (packWords 256
          [0x2480a058604116210428860a2180005618186006862005860618016181860000,
           0x92410924212484049242481288410a4908292028192404586041098288600292,
           0x249092404])
          (by decide +kernel))
        (covers_of_recorded (packWords 256
          [0x2490a404924212490424921010a28828a48086118428005886a01800])
          (by decide +kernel))
       )
       (covers_of_halves 58 (by decide +kernel)
        (covers_of_recorded (packWords 256
          [0x9241012490849242104249049241092404922124101249092404924249010404,
           0x4124904249049241012908492421040492429012490924041092412490424904,
           0x2490a41284049241092])
          (by decide +kernel))
        (covers_of_recorded (packWords 256
          [0x4249241012492410924840492424901249092404109242490124892049040404,
           0x40492424a10124a4290104249241092490404924249012490924041010a12490,
           0x2492410a12490])
          (by decide +kernel))
       )
      )
     )
    )
    (covers_of_recorded (packWords 256
      [0x9240492410124a2104040a2818600a82428248a24812404a8826002886260800,
       0x240a901292404249092904049284249092404924101012892404a410a1242490,
       0x2a4090a490])
      (by decide +kernel))
   )
   (covers_of_recorded (packWords 256
     [0x8a2a090284a42a41010289800a4282284a490429241010a2290a06800982a000,
      0x28a0])
     (by decide +kernel))
  )

/-- The lines over the region. -/
theorem lineCheck_planeCertificate : planeCertificate.lineCheck reducedData = true :=
  (covers_of_recorded (S := fun _ => false) 0x28a20a80 (by decide +kernel))

/-- The plane off the ellipsoid. -/
theorem farCheck_planeCertificate :
    planeCertificate.farCheck program = true := by
  simp only [PlaneCertificate.farCheck, Bool.and_eq_true]
  exact ⟨by decide +kernel,
  (covers_of_halves 63 (by decide +kernel)
   (covers_of_halves 62 (by decide +kernel)
    (covers_of_halves 61 (by decide +kernel)
     (covers_of_halves 60 (by decide +kernel)
      (covers_of_halves 59 (by decide +kernel)
       (covers_of_recorded (packWords 256
         [0x18602818606208288a02814852088a0a0820a22822288880a280a28222888280,
          0x902180a051888a0814a0206184821852082888a2202186051808a222080a0550,
          0x1a205860620a00541])
         (by decide +kernel))
       (covers_of_halves 58 (by decide +kernel)
        (covers_of_recorded 0x288a8220a0 (by decide +kernel))
        (covers_of_halves 57 (by decide +kernel)
         (covers_of_recorded 0x28 (by decide +kernel))
         (covers_of_halves 56 (by decide +kernel)
          (covers_of_recorded (packWords 256
            [0x518608620a00808a882218488520882218540a2480a05411860280a22880a020,
             0x1828612021504610a02068a801a2186098001a28058606180618002814a28820,
             0x1864085218206180861242])
            (by decide +kernel))
          (covers_of_recorded (packWords 256
            [0x288a8228826090852089822184820228a288220808a8820])
            (by decide +kernel))
         )
        )
       )
      )
      (covers_of_halves 59 (by decide +kernel)
       (covers_of_halves 58 (by decide +kernel)
        (covers_of_recorded 0x288a20a2828a0228a080 (by decide +kernel))
        (covers_of_halves 57 (by decide +kernel)
         (covers_of_halves 56 (by decide +kernel)
          (covers_of_recorded (packWords 256
            [0x14a060922182180a28052188620814862188202880a21888282818a08a20a080])
            (by decide +kernel))
          (covers_of_recorded (packWords 256
            [0x28a06248018490860a180540a248880151185018620054581801860a06222000,
             0x155810405154055000611841])
            (by decide +kernel))
         )
         (covers_of_recorded (packWords 256
           [0xa20562100a2184909209482000a982620228808a8200a289228820a80a02a200,
            0x8a206119084124a0424904950012642248820a8064904901900288540990880,
            0x2a2])
           (by decide +kernel))
        )
       )
       (covers_of_halves 58 (by decide +kernel)
        (covers_of_recorded 0x288a20a2228a0a28080 (by decide +kernel))
        (covers_of_halves 57 (by decide +kernel)
         (covers_of_halves 56 (by decide +kernel)
          (covers_of_recorded (packWords 256
            [0x68104a28249086112001648126016400a248a02a200586061405218215108000,
             0x1510a118421818448419042a0a8801a04])
            (by decide +kernel))
          (covers_of_halves 55 (by decide +kernel)
           (covers_of_recorded (packWords 256
             [0x288a82a0861202980860280a22608a06180a284880a00])
             (by decide +kernel))
           (covers_of_recorded (packWords 256
             [0x892200288621226080aa0801649011982054014059011886480a480544190000,
              0x8410a2921089212028611200544a406404409221292026208158402898221482,
              0x18444a48602405406])
             (by decide +kernel))
          )
         )
         (covers_of_halves 56 (by decide +kernel)
          (covers_of_recorded (packWords 256
            [0x4124904049860826182019241244405904000aa2a80808a92098089860202800,
             0xa8a02061184128980419241012a90820a4908520806112910901a10019241054,
             0x2a228808])
            (by decide +kernel))
          (covers_of_recorded (packWords 256
            [0x9806410aa4200a4212484126100584410a2829420a1808914218128000a8a200,
             0x288aa020a22a24480a02a420a421900a064112920a421002a88028])
            (by decide +kernel))
         )
        )
       )
      )
     )
     (covers_of_halves 60 (by decide +kernel)
      (covers_of_halves 59 (by decide +kernel)
       (covers_of_recorded (packWords 256
         [0x8089888820641812160486120618080a0a2260885822808a0208288a2220280,
          0x2a0a08a88282288a0582186])
         (by decide +kernel))
       (covers_of_halves 58 (by decide +kernel)
        (covers_of_halves 57 (by decide +kernel)
         (covers_of_recorded 0x2 (by decide +kernel))
         (covers_of_halves 56 (by decide +kernel)
          (covers_of_recorded (packWords 256
            [0x180861812028186048621206180896022608186020641901281906404a00a020,
             0x2a28820a88a0808a29808186086182022618089206180818448606])
            (by decide +kernel))
          (covers_of_recorded (packWords 256
            [0x28a808a2288a28a020a8282260980861206182188080820])
            (by decide +kernel))
         )
        )
        (covers_of_recorded 0x2a0a808 (by decide +kernel))
       )
      )
      (covers_of_halves 59 (by decide +kernel)
       (covers_of_halves 58 (by decide +kernel)
        (covers_of_halves 57 (by decide +kernel)
         (covers_of_halves 56 (by decide +kernel)
          (covers_of_recorded (packWords 256
            [0xa08a06118421886080a0a28888280618185402a0184a08a0584228862080a800,
             0x2])
            (by decide +kernel))
          (covers_of_halves 55 (by decide +kernel)
           (covers_of_recorded (packWords 256
             [0x1556049010115068184816028620054648160000])
             (by decide +kernel))
           (covers_of_recorded (packWords 256
             [0x81581218604816180588024886002861224820a0858848424884a0262220800,
              0x15440464888419092049892001064160482158118840248a085424802a2])
             (by decide +kernel))
          )
         )
         (covers_of_halves 56 (by decide +kernel)
          (covers_of_recorded (packWords 256
            [0x288a28288921820280a228861820a2186080a00])
            (by decide +kernel))
          (covers_of_recorded (packWords 256
            [0x610100a509488098a082802a22801564041054419012841184909204a1600400,
             0x29242a094800a8498400aa082a200541124486406410a2920066040641128])
            (by decide +kernel))
         )
        )
        (covers_of_halves 57 (by decide +kernel)
         (covers_of_recorded (packWords 256
           [0x424812484062122481560028620028a21a02620228802a882220a800a2a08a00,
            0x2888988490920a202a028815604106])
           (by decide +kernel))
         (covers_of_recorded (packWords 256
           [0x2a421900a809492402a005844112908640641010a8289808a2182000a28a200,
            0x288a20a882a48602802a8])
           (by decide +kernel))
        )
       )
       (covers_of_halves 58 (by decide +kernel)
        (covers_of_halves 57 (by decide +kernel)
         (covers_of_halves 56 (by decide +kernel)
          (covers_of_recorded (packWords 256
            [0x180419860260040192404660810a489202982820059600662004688140005440,
             0x1649011924042922480a490801681a016])
            (by decide +kernel))
          (covers_of_halves 55 (by decide +kernel)
           (covers_of_recorded (packWords 256
             [0x109429004a224908609218001681981840198041611104056181840458410400,
              0x152611090128a8218448260860016])
             (by decide +kernel))
           (covers_of_halves 54 (by decide +kernel)
            (covers_of_recorded (packWords 256
              [0x6412816181184401a424042a80a8a0801a60218604818486018444866060000,
               0x2184482098121844821904a900086112150190428a60019811844102a8298200,
               0x2a2089824])
              (by decide +kernel))
            (covers_of_recorded 0x166041611011044 (by decide +kernel))
           )
          )
         )
         (covers_of_halves 56 (by decide +kernel)
          (covers_of_recorded (packWords 256
            [0x21249040264190124909204004a4908492421098260029242124884260980010,
             0x251409445100990464109])
            (by decide +kernel))
          (covers_of_halves 55 (by decide +kernel)
           (covers_of_recorded (packWords 256
             [0x42114290a41011412a480891212a400a42118429010690441016904911011100,
              0x2a8292142802a00a8864440924210aa4208261200091])
             (by decide +kernel))
           (covers_of_recorded (packWords 256
             [0x904a4100aa2142a400a421400a44492410502924290124492404005111444410,
              0x2a4442924102])
             (by decide +kernel))
          )
         )
        )
        (covers_of_halves 57 (by decide +kernel)
         (covers_of_halves 56 (by decide +kernel)
          (covers_of_recorded (packWords 256
            [0x618105860404649010028a22481860228a06180820a288618089860862020800,
             0x1188490920842922480a490801424892085618100a22164092400a489202a005,
             0x2a20a808641604902])
            (by decide +kernel))
          (covers_of_halves 55 (by decide +kernel)
           (covers_of_halves 54 (by decide +kernel)
            (covers_of_recorded (packWords 256
              [0x2aa80820a286182184808a2818602080])
              (by decide +kernel))
            (covers_of_recorded (packWords 256
              [0x4009218604902161110184490640842922480a4908016841618101161110400,
               0x2a00a22482150491860400a2a280052860450412892061219800618121a40161,
               0x2a08a812184490])
              (by decide +kernel))
           )
           (covers_of_recorded 0x2a0aa0808 (by decide +kernel))
          )
         )
         (covers_of_halves 56 (by decide +kernel)
          (covers_of_recorded (packWords 256
            [0x2a26402a00a486404a1400150449129019012920644101610924049224810100,
             0x2a80a80aa0a0a8a02a002a228800aa090a240264112490440])
            (by decide +kernel))
          (covers_of_recorded (packWords 256
            [0x490449111002a0a40914110914144110a2490161104149064404051110511100,
             0xaa0a802a828902a280a8000aa0a251002a50910290a405002a82842520a100a,
             0x2a0aa0])
            (by decide +kernel))
         )
        )
       )
      )
     )
    )
    (covers_of_halves 61 (by decide +kernel)
     (covers_of_recorded (packWords 256
       [0x2a08a0a228a2a8080a028a2a826020a488082a82202802a0a800a22a208a8200])
       (by decide +kernel))
     (covers_of_halves 60 (by decide +kernel)
      (covers_of_recorded 0x28a0a8228a28080 (by decide +kernel))
      (covers_of_halves 59 (by decide +kernel)
       (covers_of_halves 58 (by decide +kernel)
        (covers_of_halves 57 (by decide +kernel)
         (covers_of_halves 56 (by decide +kernel)
          (covers_of_halves 55 (by decide +kernel)
           (covers_of_recorded (packWords 256
             [0xa480502a2808a4820690419100a821924109124000aa2182860208a860a08200,
              0x288a0a22812910284901289120])
             (by decide +kernel))
           (covers_of_recorded (packWords 256
             [0x2490924049241098212404a249082920161110400a2aa0808a89820a1808200,
              0x91029482402490a404a18440151042a0aa09080981841842a0150444a8241840,
              0x2a2808a8820a824214])
             (by decide +kernel))
          )
          (covers_of_recorded 0x288a0 (by decide +kernel))
         )
         (covers_of_halves 56 (by decide +kernel)
          (covers_of_halves 55 (by decide +kernel)
           (covers_of_recorded (packWords 256
             [0x2a820a2422449049400a8244940502a401911100aa02a08a4218244842a40000,
              0x2a880a28])
             (by decide +kernel))
           (covers_of_recorded (packWords 256
             [0x14290909240410aa02291240a90029084510a42440502908924050a50140400,
              0x28a0a8a2802a800a82a02a0a802a80a4440aa029110092411124904440a2609])
             (by decide +kernel))
          )
          (covers_of_recorded 0x28a80a0 (by decide +kernel))
         )
        )
        (covers_of_recorded (packWords 256
          [0xa2a082a08a28828a8a20808a8828a120282604a06404a8260402a8002a000,
           0xa8a02a0aa0a400aa02924289000a28a40290910911051102892900a14054410,
           0x28a0a828a802a0aa02a80])
          (by decide +kernel))
       )
       (covers_of_recorded 0x2a0a80a8280 (by decide +kernel))
      )
     )
    )
   )
   (covers_of_recorded (packWords 256
     [0x28a08a28828a2828a0028a800a28228a82a02a0a800a28a0a200a82a000])
     (by decide +kernel))
  )⟩

/-- The value at the saddle, from three pieces of the segment above it. -/
theorem valueCheck_planeCertificate : planeCertificate.valueCheck reducedData 3 = true := by
  decide +kernel

end VolumeConjecture.ModularityAux.SevenThree
