/-
The levels of the potential of the sum of 6₃, checked in integers.
-/
import Canon.VolumeConjecture.Modularity.Proofs.Effective.CoverSplit
import Canon.VolumeConjecture.Modularity.Proofs.Effective.Knots.SixThreeTorus

/-!
# The plane certificate of `6₃`

The levels that the criterion of non-vanishing asks of the sum of `6₃` from the level `400` on:
`0.053` below the value at the saddle on the torus off the inner region, on the lines and on the
segments over the shell, `0.0645` nearer than `2 / 256` to the ends, and `0.028` on the plane off
the ellipsoid of radius `333 / 1024`.  The torus is covered in the coordinates `(a, b, c - b)`.

## Main definitions

* `VolumeConjecture.ModularityAux.SixThree.planeCertificate`: the data.
* `VolumeConjecture.ModularityAux.SixThree.program`: its program, written out, so that the tests
  do not compile it at each box.

## Main results

* `edgeLevel`: the levels on the torus.
* `segmentCheck_planeCertificate` and the other tests.
-/

noncomputable section

open Set VolumeConjecture.Expansion

namespace VolumeConjecture.ModularityAux.SixThree

open Expansion.SixThree (sumData)
open GridBox (covers_of_halves covers_of_recorded)
open HeightTable (packWords)

/-- The data: the slant in units of `2⁻¹²`, the boxes of the saddle of the certificate of the
expansion, and the norm, the upper triangular factor of the form on the plane. -/
def planeCertificate : PlaneCertificate 3 where
  plane :=
    { slant := ![![-852, -1300, 200], ![-575, 262, -566], ![-505, 515, -890]]
      saddleRe := [(20015, 20016), (14525, 14526), (30023, 30024)]
      saddleIm := [(-63798, -63785), (-7, 7), (-31902, -31889)] }
  region := [(11, 86), (8, 70), (27, 112)]
  argRegion := [(170, 245), (186, 248), (11, 86), (27, 112), (1, 90), (70, 210)]
  height := 31457
  level := 914591684
  planeLevel := 941408632
  saddleLevel := 971817000
  norm := [[(233, 0), (35, 0), (14, 0)], [(0, 0), (334, 0), (0, 96)], [(0, 0), (0, 0), (199, 0)]]
  radius := 333

/-- The certificate on the whole cube in the sheared coordinates. -/
def shearCertificate : PlaneCertificate 3 where
  plane :=
    { slant := fun _ _ => 0
      saddleRe := List.replicate 3 (0, 0)
      saddleIm := List.replicate 3 (0, 0) }
  region := List.replicate 3 (0, 256)
  argRegion := List.replicate 6 (1, 255)
  height := 1
  level := 0
  planeLevel := 0
  saddleLevel := 0
  norm := []
  radius := 0

/-- The level nearer than `2 / 256` to the ends, in units of `2⁻³⁰`. -/
def edgeLevel : ℕ := 902243653

/-- The compiled constants of the sum and the plane. -/
def program : PlaneProgram where
  terms := [
    ⟨1, false, 170, 245, 0, 1, packWords 96 [852, 1300], packWords 96 [0, 0, 200]⟩,
    ⟨2, false, 186, 248, 0, packWords 96 [0, 1], packWords 96 [575, 0, 566],
      packWords 96 [0, 262]⟩,
    ⟨1, true, 11, 86, 1, 0, packWords 96 [0, 0, 200], packWords 96 [852, 1300]⟩,
    ⟨1, true, 27, 112, packWords 96 [0, 0, 1], 0, packWords 96 [0, 515],
      packWords 96 [505, 0, 890]⟩,
    ⟨1, true, 1, 90, packWords 96 [0, 0, 1], packWords 96 [0, 1], packWords 96 [70, 253],
      packWords 96 [0, 0, 324]⟩,
    ⟨0, true, 70, 210, 0, packWords 96 [1, 0, 1], packWords 96 [1357, 785, 690], 0⟩]
  columns := [
    ⟨packWords 96 [0, 0, 1], packWords 96 [1, 0, 0, 0, 0, 1],
      packWords 96 [852, 575, 0, 0, 70, 1357], packWords 96 [0, 0, 852, 505], 0,
      packWords 96 [2300, 1110, 1707], packWords 96 [1150, 1634, 575]⟩,
    ⟨0, packWords 96 [0, 1, 0, 0, 1], packWords 96 [1300, 0, 0, 515, 253, 785],
      packWords 96 [0, 262, 1300], packWords 96 [0, 0, 338], packWords 96 [1110, 4694],
      packWords 96 [524, 2347, 262]⟩,
    ⟨packWords 96 [0, 0, 0, 1, 1], packWords 96 [0, 0, 0, 0, 0, 1],
      packWords 96 [0, 566, 200, 0, 0, 690], packWords 96 [200, 0, 0, 890, 324],
      packWords 96 [0, 338], packWords 96 [1707, 0, 1132], packWords 96 [1132, 76, 566]⟩]
  basePos := packWords 96 [256, 256, 0, 0, 0, 256]
  baseNeg := 0
  offsetPos := packWords 96 [5322, 0, 0, 25416]
  offsetNeg := packWords 96 [0, 48244, 5341, 0, 22828, 20112]
  offsetWidth := packWords 96 [19, 17, 19, 18, 35, 37]
  linPos := packWords 96 [170054, 0, 120675]
  linNeg := packWords 96 [0, 67029]
  constPos := 0
  constNeg := 12346112
  offsetError := 27934816000

theorem program_planeCertificate : planeCertificate.program sumData = program := by
  decide +kernel

/-- The compiled constants of the sum in the sheared coordinates. -/
def shearProgram : PlaneProgram where
  terms := [
    ⟨1, false, 1, 255, 0, 1, 0, 0⟩,
    ⟨2, false, 1, 255, 0, packWords 96 [0, 1], 0, 0⟩,
    ⟨1, true, 1, 255, 1, 0, 0, 0⟩,
    ⟨1, true, 1, 255, packWords 96 [0, 1, 1], 0, 0, 0⟩,
    ⟨1, true, 1, 255, packWords 96 [0, 0, 1], 0, 0, 0⟩,
    ⟨0, true, 1, 255, 0, packWords 96 [1, 1, 1], 0, 0⟩]
  columns := [
    ⟨packWords 96 [0, 0, 1], packWords 96 [1, 0, 0, 0, 0, 1], 0, 0, 0, 0, 0⟩,
    ⟨packWords 96 [0, 0, 0, 1], packWords 96 [0, 1, 0, 0, 0, 1], 0, 0, 0, 0, 0⟩,
    ⟨packWords 96 [0, 0, 0, 1, 1], packWords 96 [0, 0, 0, 0, 0, 1], 0, 0, 0, 0, 0⟩]
  basePos := packWords 96 [256, 256, 0, 0, 0, 256]
  baseNeg := 0
  offsetPos := 0
  offsetNeg := 0
  offsetWidth := 0
  linPos := 0
  linNeg := 0
  constPos := 0
  constNeg := 0
  offsetError := 0

theorem program_shearCertificate : shearCertificate.program shearData = shearProgram := by
  decide +kernel

theorem innerRegion_planeCertificate :
    planeCertificate.innerRegion = [(12, 85), (9, 69), (28, 111)] := by
  decide +kernel

theorem innerArgRegion_planeCertificate :
    planeCertificate.innerArgRegion sumData =
      [(171, 244), (187, 247), (12, 85), (28, 111), (3, 88), (72, 208)] := by
  decide +kernel

/-- The boxes and the constants are as the proofs need. -/
theorem valid_planeCertificate : planeCertificate.valid sumData = true := by decide +kernel

/-- The boxes in the sheared coordinates are as the proofs need. -/
theorem valid_shearCertificate : shearCertificate.valid shearData = true := by decide +kernel

/-- The levels on the torus in the sheared coordinates. -/
theorem levelsTest_shearCertificate :
    GridBox.covers
      (fun b => shearProgram.inside
          [(12, 85), (9, 69), (0, 256)]
          [(171, 244), (187, 247), (12, 85), (28, 111), (3, 88), (72, 208)] b ||
        shearProgram.levelsTest [(2, 256), (2, 256), (0, 256)]
          (List.replicate 6 (2, 254)) planeCertificate.level edgeLevel b) 64
      (List.replicate 3 (0, 256)) = true :=
    (covers_of_halves 63 (by decide +kernel)
     (covers_of_halves 62 (by decide +kernel)
      (covers_of_halves 61 (by decide +kernel)
       (covers_of_halves 60 (by decide +kernel)
        (covers_of_halves 59 (by decide +kernel)
         (covers_of_halves 58 (by decide +kernel)
          (covers_of_halves 57 (by decide +kernel)
           (covers_of_halves 56 (by decide +kernel)
            (covers_of_recorded (packWords 256
              [0x860058160288a00586081888018606180862220a2288018606208a2820a22800,
               0x1a186022818606180862188200a21860980828a0056181])
              (by decide +kernel))
            (covers_of_halves 55 (by decide +kernel)
             (covers_of_recorded (packWords 256
               [0x5a2828a0068a0a200618005860618016181860000a22a08186061808a188200,
                0x15860980161a2828018600185860800568a0a2801a2828a001860])
               (by decide +kernel))
             (covers_of_recorded
               0x28a9202248449100a9200924112440921124411284410a2882886181860200
               (by decide +kernel))
            )
           )
           (covers_of_halves 56 (by decide +kernel)
            (covers_of_halves 55 (by decide +kernel)
             (covers_of_halves 54 (by decide +kernel)
              (covers_of_recorded (packWords 256
                [0xa20181a228806005a20160288a2000681a0186021a0606180828a088a282200,
                 0x15a2828a006068a0a2801801588620056218800a222880168a])
                (by decide +kernel))
              (covers_of_recorded (packWords 256
                [0x80a288016a20181a22880600581680288a200061818602186061808288a82200,
                 0x1586061801605])
                (by decide +kernel))
             )
             (covers_of_recorded (packWords 256
               [0x2005860618086181860206980198600161818600586061800218605888180800,
                0x19860218606180818606180861818680])
               (by decide +kernel))
            )
            (covers_of_halves 55 (by decide +kernel)
             (covers_of_halves 54 (by decide +kernel)
              (covers_of_halves 53 (by decide +kernel)
               (covers_of_halves 52 (by decide +kernel)
                (covers_of_halves 51 (by decide +kernel)
                 (covers_of_halves 50 (by decide +kernel)
                  (covers_of_recorded (packWords 256
                    [0x6180801618186022818606208a001618186021860620818888a0068a0a28000,
                     0x158606180861818602061818602186])
                    (by decide +kernel))
                  (covers_of_recorded (packWords 256
                    [0x6020016181860218606180828618220058606180861818602061822186088000,
                     0x6180861818602061818602186061808016181860218606180818606180861818,
                     0x15860])
                    (by decide +kernel))
                 )
                 (covers_of_halves 50 (by decide +kernel)
                  (covers_of_recorded (packWords 256
                    [0x8602186061808186061808618186020058606180862188206181860218888000,
                     0x1808618186020618186021860618080161818602281860618086218820016181,
                     0x158606])
                    (by decide +kernel))
                  (covers_of_recorded (packWords 256
                    [0x6061808186061808618186020058606180861818602061818602186061808000,
                     0x8186021860618080161818602186061808186061808618186020016181860218,
                     0x158606180861818602061])
                    (by decide +kernel))
                 )
                )
                (covers_of_recorded 0x1 (by decide +kernel))
               )
               (covers_of_recorded (packWords 256
                 [0x18080001618186005a282a0068618186020a186061808006a0a01a2828a00000,
                  0x606180168a0a2801a1860618082861818602001a2828a0068618186020a18606,
                  0x158])
                 (by decide +kernel))
              )
              (covers_of_halves 53 (by decide +kernel)
               (covers_of_halves 52 (by decide +kernel)
                (covers_of_halves 51 (by decide +kernel)
                 (covers_of_halves 50 (by decide +kernel)
                  (covers_of_recorded (packWords 256
                    [0x1a2828a00161818602186061808186061808618186020068a06181860228000,
                     0x168a06181860228])
                    (by decide +kernel))
                  (covers_of_recorded (packWords 256
                    [0x6061808186061808618186020058606180861818602061818602186061808000,
                     0x168a0a18606180801a28186061808618186020016181860218])
                    (by decide +kernel))
                 )
                 (covers_of_recorded
                   0x161a01a2828a0068a0a28000586068a0a2801a88000
                   (by decide +kernel))
                )
                (covers_of_recorded 0x1 (by decide +kernel))
               )
               (covers_of_recorded (packWords 256
                 [0x61801618186a80001618186005aa0068a0a28006a0a801a28286181860200000,
                  0x1660])
                 (by decide +kernel))
              )
             )
             (covers_of_halves 54 (by decide +kernel)
              (covers_of_recorded (packWords 256
                [0x124904400a411248441124491044091244112449104411244910449241104410,
                 0x9124402a44910024491044912441100aa4900a924002a449100a912400912441,
                 0x2a92402a49000a])
                (by decide +kernel))
              (covers_of_recorded (packWords 256
                [0x900a912440092411249104400924112449104409124411249044912441104410,
                 0x2aa9002449100aa900a924002a4])
                (by decide +kernel))
             )
            )
           )
          )
          (covers_of_recorded (packWords 256
            [0xa92002912440000a912440a8a00a449102a28000aaa448080a02a4482a202800,
             0x2aaa4402aa02a49000a44910002aa924402a449000a449100aa4900])
            (by decide +kernel))
         )
         (covers_of_recorded (packWords 256
           [0x2a490924029242490029242609800a490a00002aa82022a4892022a0a00800,
            0x2a0aaaa4000aa92402a490000aa0a49092400a829242])
           (by decide +kernel))
        )
        (covers_of_halves 59 (by decide +kernel)
         (covers_of_halves 58 (by decide +kernel)
          (covers_of_halves 57 (by decide +kernel)
           (covers_of_halves 56 (by decide +kernel)
            (covers_of_recorded (packWords 256
              [0x9080a068a0a260980800a49082a202a08162816218600618200a2608828a2000,
               0x2a])
              (by decide +kernel))
            (covers_of_recorded (packWords 256
              [0xa80292424900a8a0016181866061800059860066180058606180161818600000,
               0x28aa429000aa90024910244a411040a])
              (by decide +kernel))
           )
           (covers_of_recorded 0x2 (by decide +kernel))
          )
          (covers_of_recorded 0x2aa02a8800 (by decide +kernel))
         )
         (covers_of_recorded 0x2aa2aa80000 (by decide +kernel))
        )
       )
       (covers_of_recorded 0x28aa82020a28a8028a2820a22888080 (by decide +kernel))
      )
      (covers_of_recorded 0x2a880 (by decide +kernel))
     )
     (covers_of_recorded 0x28a88a200 (by decide +kernel))
    )

/-- The segments over the shell. -/
theorem segmentCheck_planeCertificate :
    planeCertificate.segmentCheck sumData program = true := by
  rw [PlaneCertificate.segmentCheck, innerRegion_planeCertificate, innerArgRegion_planeCertificate]
  exact
    (covers_of_halves 63 (by decide +kernel)
     (covers_of_halves 62 (by decide +kernel)
      (covers_of_halves 61 (by decide +kernel)
       (covers_of_halves 60 (by decide +kernel)
        (covers_of_halves 59 (by decide +kernel)
         (covers_of_recorded 0x19860260046218600988490828058862018608186220a00 (by decide +kernel))
         (covers_of_recorded (packWords 256
           [0x861811842a0800586061801618186001618205860a006218805860881860a000,
            0x26180898206419000466208a206419009920010a2818604a880618129220028,
            0x1a8228819064])
           (by decide +kernel))
        )
        (covers_of_recorded (packWords 256
          [0x6001618186005860618000586061801618186001621880618205886201860800,
           0x158606180161818])
          (by decide +kernel))
       )
       (covers_of_recorded (packWords 256
         [0x16218600922162124026248000a9a0268a0a0020a68a0809808082a608828200,
          0x288648920586041618100924216181184000a2])
         (by decide +kernel))
      )
      (covers_of_halves 61 (by decide +kernel)
       (covers_of_recorded (packWords 256
         [0x661809a40010a489202618118428005860980161818600260a80662018608000,
          0x2490982600598260058606180058606180161818600009842a0260a01a618004])
         (by decide +kernel))
       (covers_of_recorded 0x292a009986402864610000a2a29826020200 (by decide +kernel))
      )
     )
     (covers_of_recorded (packWords 256
       [0x498600a1a02620058606609801a18600019826005860618006281a8061820000,
        0xa90240a4a80290a60058606198600000a429802892404a2481a6006606180002,
        0x2a40])
       (by decide +kernel))
    )

/-- The lines over the region. -/
theorem lineCheck_planeCertificate : planeCertificate.lineCheck sumData = true := by
  decide +kernel

/-- The plane off the ellipsoid. -/
theorem farCheck_planeCertificate :
    planeCertificate.farCheck program = true := by
  simp only [PlaneCertificate.farCheck, Bool.and_eq_true]
  refine ⟨by decide +kernel, ?_⟩
  exact
    (covers_of_halves 63 (by decide +kernel)
     (covers_of_halves 62 (by decide +kernel)
      (covers_of_halves 61 (by decide +kernel)
       (covers_of_halves 60 (by decide +kernel)
        (covers_of_halves 59 (by decide +kernel)
         (covers_of_recorded
           0x28928280a08581288288922080a280a882058288228828282880
           (by decide +kernel))
         (covers_of_recorded (packWords 256
           [0x60202a88282005510428a20a2801560054601880a2288018888622208a222200,
            0x10a88a0292248005860440924212488649002a280a01618119086000aa280898,
            0x290908644409242])
           (by decide +kernel))
        )
        (covers_of_halves 59 (by decide +kernel)
         (covers_of_recorded (packWords 256
           [0x20498801560500288a0a2800621602281a20a028288161820a05888280a0a200,
            0x16181058604056218010a288288a005901248858024a09])
           (by decide +kernel))
         (covers_of_recorded (packWords 256
           [0x280164224818600662800561816000a28801a28882888a00550154028a0a2000,
            0x159044111592404040649089206818016181a06001442a])
           (by decide +kernel))
        )
       )
       (covers_of_halves 60 (by decide +kernel)
        (covers_of_recorded 0x2a82a2020a8880 (by decide +kernel))
        (covers_of_halves 59 (by decide +kernel)
         (covers_of_recorded
           0x2a288a205900a9200a2164092402a002a02a490920a20282a2080a800
           (by decide +kernel))
         (covers_of_halves 58 (by decide +kernel)
          (covers_of_halves 57 (by decide +kernel)
           (covers_of_recorded (packWords 256
             [0x2a2822480288a064410a490a092000a88a05900961092400a490892029282000,
              0x2a246109240640])
             (by decide +kernel))
           (covers_of_recorded (packWords 256
             [0x2404288a205109442824a0100a22849092404924249401092424a01250a08400,
              0x288a82502a0a401424909])
             (by decide +kernel))
          )
          (covers_of_recorded 0x2 (by decide +kernel))
         )
        )
       )
      )
      (covers_of_halves 61 (by decide +kernel)
       (covers_of_halves 60 (by decide +kernel)
        (covers_of_recorded (packWords 256
          [0xa0a21809242140028a8a0802a2208854424849801502860864802a0a00a28800,
           0x2a08a20a822a282284a00a802a6024280a244a2400a8061112905101128])
          (by decide +kernel))
        (covers_of_halves 59 (by decide +kernel)
         (covers_of_halves 58 (by decide +kernel)
          (covers_of_recorded (packWords 256
            [0x586051002a800a22489206108a214502021921818405058605010a2828a000,
             0x2a820a892180808a4218244a404219044a248600191044a22482486])
            (by decide +kernel))
          (covers_of_halves 57 (by decide +kernel)
           (covers_of_recorded (packWords 256
             [0x924249010a24281902490920400a4282490119104288a2091290109242901010,
              0x28a2a0a092402a28800a8249092404])
             (by decide +kernel))
           (covers_of_recorded (packWords 256
             [0x9010a288640029242490124a409240400a4128904112890a4050441644110440,
              0x2aa0a2400a8a828249000a892092])
             (by decide +kernel))
          )
         )
         (covers_of_recorded 0x28a80a82a00 (by decide +kernel))
        )
       )
       (covers_of_recorded (packWords 256
         [0x8aa2a00a4510914400a8a20292842490000aa02a82a242a0028a80000a2a8200,
          0x2a0a])
         (by decide +kernel))
      )
     )
     (covers_of_halves 62 (by decide +kernel)
      (covers_of_halves 61 (by decide +kernel)
       (covers_of_halves 60 (by decide +kernel)
        (covers_of_halves 59 (by decide +kernel)
         (covers_of_recorded (packWords 256
           [0xa0644121618140192049098820a05604610184802a0a800a228898822208a00,
            0x2a228820a888])
           (by decide +kernel))
         (covers_of_halves 58 (by decide +kernel)
          (covers_of_recorded (packWords 256
            [0x2861818209860808649011904288022a20a08a06490118428184892061808080,
             0x2a08a820a28218444a600584406410a0])
            (by decide +kernel))
          (covers_of_halves 57 (by decide +kernel)
           (covers_of_recorded
             0x1446490a6005844061124101164901190404056490119040584a0920580040
             (by decide +kernel))
           (covers_of_recorded (packWords 256
             [0x20980a20924281248428a0009505904092811908402892421248428a02620800,
              0x2a242842884a102905104509124901190400a9])
             (by decide +kernel))
          )
         )
        )
        (covers_of_recorded 0x2a808a820 (by decide +kernel))
       )
       (covers_of_halves 60 (by decide +kernel)
        (covers_of_halves 59 (by decide +kernel)
         (covers_of_recorded 0x2aa82022a24904a02288852440a00a00 (by decide +kernel))
         (covers_of_recorded (packWords 256
           [0xa4240510944242490100a924090a42404a2248140a124249012494092404000,
            0x2904002aa4250129040a88640002a2829091091091102a0a80a42405102a40a4,
            0x2aaa0a4028a90244])
           (by decide +kernel))
        )
        (covers_of_recorded 0x2a80aa00 (by decide +kernel))
       )
      )
      (covers_of_halves 61 (by decide +kernel)
       (covers_of_recorded (packWords 256
         [0x2826404a8260024a40504a4224a02484059044000a828a82a08a481860202000,
          0xa82aa2802a800aa802a88028a240a24244290440a82902490249091041440a8,
          0x2a2])
         (by decide +kernel))
       (covers_of_recorded 0x2a0a2aa8028aa8a400a82a424249000000 (by decide +kernel))
      )
     )
    )

/-- The value at the saddle, from eight pieces of the segment above it. -/
theorem valueCheck_planeCertificate : planeCertificate.valueCheck sumData 3 = true := by
  decide +kernel

end VolumeConjecture.ModularityAux.SixThree

end
