/-
The levels of the potential of the sum of 7₇, checked in integers.
-/
import Canon.VolumeConjecture.Modularity.Proofs.Effective.CoverSplit
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenSeven.Data

/-!
# The plane certificate of `7₇`

The levels that the criterion of non-vanishing asks of the sum of `7₇` from the level `320` on:
`0.12` below the value at the saddle on the torus off the inner region, `0.09` on the lines and on
the segments over the shell, and `0.052` on the plane off the ellipsoid of radius `0.544`.  The
slant is the one at which the Hessian form on the plane is real.  The covers are recorded and the
compiled constants are given as numbers, so that the kernel evaluates each piece once; the plane
off the ellipsoid is checked in `SevenSevenFar`.

## Main definitions

* `VolumeConjecture.ModularityAux.SevenSeven.planeCertificate`: the data.
* `VolumeConjecture.ModularityAux.SevenSeven.program`: its compiled constants.

## Main results

* `VolumeConjecture.ModularityAux.SevenSeven.outerCheck_planeCertificate` and the other tests.
-/

open VolumeConjecture.Expansion

namespace VolumeConjecture.ModularityAux.SevenSeven

open Expansion.SevenSeven (sumData)
open GridBox (covers_of_halves covers_of_recorded)
open HeightTable (packWords)

/-- The data: the slant in units of `2⁻¹²`, the boxes of the saddle of the certificate of the
expansion, and the norm, the upper triangular factor of the form on the plane. -/
def planeCertificate : PlaneCertificate 4 where
  plane :=
    { slant := ![![1049, 812, -13, 23], ![812, -15, -689, -13], ![-13, -689, -15, 812],
        ![23, -13, 812, 1049]]
      saddleRe := [(32031, 32032), (42245, 42246), (42245, 42246), (32031, 32032)]
      saddleIm := [(34263, 34276), (-36900, -36887), (-36900, -36887), (34263, 34276)] }
  region := [(12, 129), (24, 161), (24, 161), (12, 129)]
  argRegion := [(56, 236), (56, 236), (76, 250), (124, 242), (24, 161), (24, 161), (12, 129)]
  height := 52429
  level := 1208500000
  planeLevel := 1250000000
  saddleLevel := 1305600000
  norm := [[(201, 0), (41, 0), (0, 15), (0, 1)], [(0, 0), (171, 0), (39, 0), (0, 18)],
    [(0, 0), (0, 0), (171, 0), (52, 0)], [(0, 0), (0, 0), (0, 0), (193, 0)]]
  radius := 557

/-- The level off the inner region, in units of `2⁻³⁰`; it serves up to the ends. -/
def outerLevel : ℕ := 1176000000

/-- The compiled constants of the sum and the plane. -/
def program : PlaneProgram where
  terms := [
    ⟨1, false, 56, 236, packWords 96 [1, 1], 0, packWords 96 [1861, 797, 0, 10], packWords 96 [0,
      0, 702]⟩,
    ⟨1, false, 56, 236, packWords 96 [0, 0, 1, 1], 0, packWords 96 [10, 0, 797, 1861], packWords
      96 [0, 702]⟩,
    ⟨1, false, 76, 250, packWords 96 [0, 1, 1], 0, packWords 96 [799, 0, 0, 799], packWords 96
      [0, 704, 704]⟩,
    ⟨2, false, 124, 242, 0, 1, packWords 96 [0, 0, 13], packWords 96 [1049, 812, 0, 23]⟩,
    ⟨2, true, 24, 161, packWords 96 [0, 1], 0, 812, packWords 96 [0, 15, 689, 13]⟩,
    ⟨2, true, 24, 161, packWords 96 [0, 0, 1], 0, packWords 96 [0, 0, 0, 812], packWords 96 [13,
      689, 15]⟩,
    ⟨2, true, 12, 129, packWords 96 [0, 0, 0, 1], 0, packWords 96 [23, 0, 812, 1049], packWords
      96 [0, 13]⟩]
  columns := [
    ⟨1, packWords 96 [0, 0, 0, 1], packWords 96 [1861, 10, 799, 0, 812, 0, 23], packWords 96 [0,
      0, 0, 1049, 0, 13], packWords 96 [0, 0, 1491], packWords 96 [3722, 1859, 0, 20], packWords
      96 [1861, 1062, 789, 10]⟩,
    ⟨packWords 96 [1, 0, 1, 0, 1], 0, 797, packWords 96 [0, 702, 704, 812, 15, 689, 13],
      packWords 96 [0, 0, 0, 1491], packWords 96 [1859, 3002, 4], packWords 96 [797, 1501, 2,
      702]⟩,
    ⟨packWords 96 [0, 1, 1, 0, 0, 1], 0, packWords 96 [0, 797, 0, 13, 0, 0, 812], packWords 96
      [702, 0, 704, 0, 689, 15], 1491, packWords 96 [0, 4, 3002, 1859], packWords 96 [702, 2,
      1501, 797]⟩,
    ⟨packWords 96 [0, 1, 0, 0, 0, 0, 1], 0, packWords 96 [10, 1861, 799, 0, 0, 812, 1049],
      packWords 96 [0, 0, 0, 23, 13], packWords 96 [0, 1491], packWords 96 [20, 0, 1859, 3722],
      packWords 96 [10, 789, 1062, 1861]⟩]
  basePos := packWords 96 [0, 0, 0, 256]
  baseNeg := 0
  offsetPos := packWords 96 [0, 0, 0, 98714]
  offsetNeg := packWords 96 [127532, 127532, 57602, 0, 28801, 28801, 98731]
  offsetWidth := packWords 96 [34, 34, 34, 17, 17, 17, 17]
  linPos := packWords 96 [264748, 172202, 172202, 264748]
  linNeg := 0
  constPos := 0
  constNeg := 50550272
  offsetError := 32256806400

theorem program_planeCertificate : planeCertificate.program sumData = program := by
  decide +kernel

theorem valid_planeCertificate : planeCertificate.valid sumData = true := by decide +kernel

theorem innerRegion_planeCertificate :
    planeCertificate.innerRegion = [(13, 128), (25, 160), (25, 160), (13, 128)] := by
  decide +kernel

theorem innerArgRegion_planeCertificate :
    planeCertificate.innerArgRegion sumData =
      [(58, 234), (58, 234), (78, 248), (125, 241), (25, 160), (25, 160), (13, 128)] := by
  decide +kernel

/-- The real values off the inner region. -/
theorem outerCheck_planeCertificate :
    PlaneProgram.outerCheck 4 program planeCertificate.innerRegion
      (planeCertificate.innerArgRegion sumData) outerLevel = true := by
  rw [innerRegion_planeCertificate, innerArgRegion_planeCertificate]
  exact
  (covers_of_halves 63 (by decide +kernel)
   (covers_of_halves 62 (by decide +kernel)
    (covers_of_halves 61 (by decide +kernel)
     (covers_of_halves 60 (by decide +kernel)
      (covers_of_halves 59 (by decide +kernel)
       (covers_of_halves 58 (by decide +kernel)
        (covers_of_halves 57 (by decide +kernel)
         (covers_of_recorded (packWords 256
           [0xa082a02a0805816018a06206281880288a0a2028a0a0a01a0862220a20a22800,
            0x16060581600a88a00a8a020621])
           (by decide +kernel))
         (covers_of_halves 56 (by decide +kernel)
          (covers_of_recorded (packWords 256
            [0xa28005886206218802881860a2808162188188a00a22061828820288a0a22800,
             0x1618186018606180058606180618186000a8228828a02888a20])
            (by decide +kernel))
          (covers_of_recorded (packWords 256
            [0x2828a08a2202a22800a242821a1881886200a2018868620988028028a20a8800,
             0x29124244900922810a240a490920242890044a])
            (by decide +kernel))
         )
        )
        (covers_of_halves 57 (by decide +kernel)
         (covers_of_halves 56 (by decide +kernel)
          (covers_of_halves 55 (by decide +kernel)
           (covers_of_recorded (packWords 256
             [0x1a8062818a020a28068818a0620828a00])
             (by decide +kernel))
           (covers_of_recorded (packWords 256
             [0xa28005862188188620206188862208061886208818a200288a0a280a2828a000,
              0x161886206218808186218818862020186218822061886208800a28828a028a0])
             (by decide +kernel))
          )
          (covers_of_recorded (packWords 256
            [0x1a28a0a280068a2828a00061a02a018680a800])
            (by decide +kernel))
         )
         (covers_of_halves 56 (by decide +kernel)
          (covers_of_halves 55 (by decide +kernel)
           (covers_of_recorded (packWords 256
             [0x68a0a228018606180a0068a20a8018606180a201a2288288a0061818602800,
              0x24892044a2a200a1818602a])
             (by decide +kernel))
           (covers_of_recorded (packWords 256
             [0x61800586068a01806181860005868806180618186001681a01a0601860618000,
              0x24491091244044912442449101109242181868802490860])
             (by decide +kernel))
          )
          (covers_of_halves 55 (by decide +kernel)
           (covers_of_recorded (packWords 256
             [0x922481128aa00061a22a0a000a882428902881a2a028a800186a0a80a828000,
              0x290a240a8])
             (by decide +kernel))
           (covers_of_halves 54 (by decide +kernel)
            (covers_of_recorded (packWords 256
              [0x249010a449109124402490924040a491092402490a0429124424900924210044,
               0x2912442449100924])
              (by decide +kernel))
            (covers_of_recorded (packWords 256
              [0x2402490924040a88284292429009242810091244244910112449109124404404,
               0x2a42900a429010a4909])
              (by decide +kernel))
           )
          )
         )
        )
       )
       (covers_of_halves 58 (by decide +kernel)
        (covers_of_halves 57 (by decide +kernel)
         (covers_of_recorded (packWords 256
           [0x2a28802a808061602862202828816058062818818a06200a2882a00a28282800,
            0x26061600a0a06160160580])
           (by decide +kernel))
         (covers_of_halves 56 (by decide +kernel)
          (covers_of_recorded (packWords 256
            [0xa822a08058606180618186001618186018606180028a2820a280a288828a000,
             0x161821860618005860861818600])
            (by decide +kernel))
          (covers_of_recorded (packWords 256
            [0x4aa02a00a48924024289029124244900a24810a2401128a0a228a080a28a2000,
             0x288a242804])
            (by decide +kernel))
         )
        )
        (covers_of_halves 57 (by decide +kernel)
         (covers_of_halves 56 (by decide +kernel)
          (covers_of_halves 55 (by decide +kernel)
           (covers_of_recorded (packWords 256
             [0x8a0a280058a8a02062806188620621880818622188820028a0a2280a2828a000,
              0x1628818a8a02018988188620206188620621880800a28288a202])
             (by decide +kernel))
           (covers_of_recorded (packWords 256
             [0x292209242810a828862800a8280588a062818a00280])
             (by decide +kernel))
          )
          (covers_of_recorded (packWords 256
            [0x28a210a9082490a040aa006a0068a2828a2001a28a0a28000])
            (by decide +kernel))
         )
         (covers_of_halves 56 (by decide +kernel)
          (covers_of_halves 55 (by decide +kernel)
           (covers_of_recorded (packWords 256
             [0xa8000586061806181a80680005860618061a8018600161818601a06806818000,
              0x24910924404491244244910110a42181860249086061])
             (by decide +kernel))
           (covers_of_recorded (packWords 256
             [0x4024491091244042a28092281860005860618061818600161818601860618000,
              0x2892424900a429024491010a8a028a061800a28249092])
             (by decide +kernel))
          )
          (covers_of_halves 55 (by decide +kernel)
           (covers_of_halves 54 (by decide +kernel)
            (covers_of_recorded (packWords 256
              [0xa4909124402924040a449109124402490924042912442449100924249010044,
               0x2924249100a424901])
              (by decide +kernel))
            (covers_of_recorded (packWords 256
              [0x92402a4040a8a402a04292424900924249010092424910112449109124404404,
               0x2890a90])
              (by decide +kernel))
           )
           (covers_of_recorded (packWords 256
             [0x244040a88290a404288924249009124424910100a42902a490090a9240240110,
              0x2a0a828900a29092402a409])
             (by decide +kernel))
          )
         )
        )
       )
      )
      (covers_of_halves 59 (by decide +kernel)
       (covers_of_recorded (packWords 256
         [0x80aa000a2a08828a2220288a202a08a8820a2800a2a8808a202888a20a228800,
          0x28a82a28a028a2002a8a0a20a28002a])
         (by decide +kernel))
       (covers_of_recorded (packWords 256
         [0xa28288a20000a22828aa020a2a08028a0aa022a0800a8aa8020288a220a28800,
          0x2aa80282a80a8a0a228a000a])
         (by decide +kernel))
      )
     )
     (covers_of_halves 60 (by decide +kernel)
      (covers_of_halves 59 (by decide +kernel)
       (covers_of_halves 58 (by decide +kernel)
        (covers_of_halves 57 (by decide +kernel)
         (covers_of_halves 56 (by decide +kernel)
          (covers_of_recorded (packWords 256
            [0xa280a82288058606180618186000a228a0a2800a281a8a008982a02028a2800,
             0x28a])
            (by decide +kernel))
          (covers_of_recorded (packWords 256
            [0x892024892040a4909202490924042a20a21000aa228800a2a242a802802a8800,
             0x28a229242490091242449010a4])
            (by decide +kernel))
         )
         (covers_of_recorded (packWords 256
           [0x28a0a80a2a2828a00828a8a0a280200])
           (by decide +kernel))
        )
        (covers_of_halves 57 (by decide +kernel)
         (covers_of_halves 56 (by decide +kernel)
          (covers_of_recorded (packWords 256
            [0x244901109242181860248860618000aa4892008aa02028a0912828606180a000,
             0xa4491091244002a49080a9242000aa28202a802a80aa00244910912440449124,
             0x2a9124424491002])
            (by decide +kernel))
          (covers_of_halves 55 (by decide +kernel)
           (covers_of_recorded (packWords 256
             [0x2aa920080a28a288428a21028a000])
             (by decide +kernel))
           (covers_of_recorded (packWords 256
             [0x4042889242490091244244910102a4280924249010a490924024491092404000,
              0x49092409124400a82a4290244910000a882a8a00a80a280a2490924024910924,
              0x2a2a0a2])
             (by decide +kernel))
          )
         )
         (covers_of_recorded (packWords 256
           [0x2a82a00])
           (by decide +kernel))
        )
       )
       (covers_of_halves 58 (by decide +kernel)
        (covers_of_halves 57 (by decide +kernel)
         (covers_of_halves 56 (by decide +kernel)
          (covers_of_recorded (packWords 256
            [0x28660861826000a80a228a02a82016181860186061800288a2828a000])
            (by decide +kernel))
          (covers_of_recorded (packWords 256
            [0x24024909124042a0a81029242490091242449010a489202489204002a88a2000,
             0x2a90a0a29204289000aa800a2a0a4909])
            (by decide +kernel))
         )
         (covers_of_recorded (packWords 256
           [0x28a280a2a228a00828a8a0a280200])
           (by decide +kernel))
        )
        (covers_of_halves 57 (by decide +kernel)
         (covers_of_halves 56 (by decide +kernel)
          (covers_of_halves 55 (by decide +kernel)
           (covers_of_recorded (packWords 256
             [0x2a8a0802a80aa0024910924404491244244910110a421818602490860618000,
              0x2a92442491002a0a4491091244002a49080a9242000aa])
             (by decide +kernel))
           (covers_of_recorded (packWords 256
             [0x2aa90a4002aa000a828244a4290110982602860618000])
             (by decide +kernel))
          )
          (covers_of_halves 55 (by decide +kernel)
           (covers_of_recorded (packWords 256
             [0x42490092424491010289242490092442491010a8249092402449109124404000,
              0xa8a40924400a828a42490244910000aa028a0aa2802a00a90a40249092404292,
              0x2a28])
             (by decide +kernel))
           (covers_of_recorded (packWords 256
             [0x2aa0aa90000aa0a42902a0a9010aa0292404000])
             (by decide +kernel))
          )
         )
         (covers_of_recorded (packWords 256
           [0x2a828a00])
           (by decide +kernel))
        )
       )
      )
      (covers_of_recorded (packWords 256
        [0x2a0a82280a82888a00])
        (by decide +kernel))
     )
    )
    (covers_of_halves 61 (by decide +kernel)
     (covers_of_halves 60 (by decide +kernel)
      (covers_of_halves 59 (by decide +kernel)
       (covers_of_halves 58 (by decide +kernel)
        (covers_of_halves 57 (by decide +kernel)
         (covers_of_recorded (packWords 256
           [0x8a0288162818a82a02018a0628800a2828a028a0a80028a0a06286280828a000,
            0x2a820a806a2828a000a8281860a800a882a02])
           (by decide +kernel))
         (covers_of_halves 56 (by decide +kernel)
          (covers_of_recorded (packWords 256
            [0x90110a21818602860618000aa08a02a4892008aa02092248112828606180a000,
             0x80a800a89124424491002a24491091244002a49080a924200249092404492424,
             0x2aa8202a802a])
            (by decide +kernel))
          (covers_of_recorded (packWords 256
            [0x44a481109242491011249092404400a8a8202a08a9224802091224892044a000,
             0x2a22aa800aa000aa49002a9240028a2449109124400a28912442449100029240])
            (by decide +kernel))
         )
        )
        (covers_of_recorded (packWords 256
          [0x28a220a28a080a282a2828a200a02a0a20a28a20a288028800])
          (by decide +kernel))
       )
       (covers_of_halves 58 (by decide +kernel)
        (covers_of_halves 57 (by decide +kernel)
         (covers_of_recorded (packWords 256
           [0x8000aa8808a028a0a2244910924024490924042a280a2818a20028a80a2a0000,
            0x2aa8020a22a420a10a2244910924024910924040a28a2])
           (by decide +kernel))
         (covers_of_halves 56 (by decide +kernel)
          (covers_of_recorded (packWords 256
            [0xaa02a490800a228824491091244024909240912440428922480a281860000,
             0x2aa022a88a00aa000aaa0082a490a400a8912442491])
            (by decide +kernel))
          (covers_of_recorded (packWords 256
            [0x2a2491091244000a290a402a0a4042a0a8091244244910092424902449101000,
             0x2aa802a0aa828000aaa002a80aa49000aa424900])
            (by decide +kernel))
         )
        )
        (covers_of_recorded (packWords 256
          [0x2a82a200])
          (by decide +kernel))
       )
      )
      (covers_of_recorded (packWords 256
        [0x80002a8a200aa82000a8a8a0820a2a80802aaa0a8002aa000a2a02a02a0a8000,
         0x2a0aaa8a])
        (by decide +kernel))
     )
     (covers_of_recorded (packWords 256
       [0x2a0a280a822a0a02a0a2a280880a280a82800])
       (by decide +kernel))
    )
   )
   (covers_of_halves 62 (by decide +kernel)
    (covers_of_halves 61 (by decide +kernel)
     (covers_of_halves 60 (by decide +kernel)
      (covers_of_recorded (packWords 256
        [0x8a2028002a2a080a8288a220028aa202a8020a2a08a8820a800a28828a228000,
         0xa8022a2288082a208a88200a2a80a0a82a828a002a80028a82282a82a00a80a8,
         0x2a0a80aa0])
        (by decide +kernel))
      (covers_of_recorded (packWords 256
        [0x2a8288a200aa082a8200])
        (by decide +kernel))
     )
     (covers_of_recorded (packWords 256
       [0x820820aa8022a808028aaa28a0002aa82a0000a8a0a2a280802aa8020aa08000,
        0x2a0a80a82aa])
       (by decide +kernel))
    )
    (covers_of_recorded (packWords 256
      [0x2a22280a2282a2880a80a82a000])
      (by decide +kernel))
   )
  )

/-- The real values near the ends. -/
theorem edgeCheck_planeCertificate :
    PlaneProgram.outerCheck 4 program (List.replicate 4 (4, 256))
      (List.replicate sumData.numTerms (4, 256 - 4)) outerLevel = true :=
  PlaneProgram.outerCheck_mono (by decide +kernel) (by decide +kernel) outerCheck_planeCertificate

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
       (covers_of_recorded (packWords 256
         [0x188620a2800618288a20188620a22880068a028881860a0a2018a0a206222800,
          0x1618186018606180068181860])
         (by decide +kernel))
       (covers_of_halves 58 (by decide +kernel)
        (covers_of_recorded (packWords 256
          [0x86061800588620621880061828a01860a2800688188a081a0a20188a20622800,
           0x161818601])
          (by decide +kernel))
        (covers_of_recorded (packWords 256
          [0x16182280688a00681a0006a08a201a22828a001a2068a0018a0628062818a000,
           0x15888618201a228801a20680])
          (by decide +kernel))
       )
      )
      (covers_of_halves 59 (by decide +kernel)
       (covers_of_recorded (packWords 256
         [0x2490a09828206609809826001860a228009222881a280a22062828800])
         (by decide +kernel))
       (covers_of_recorded (packWords 256
         [0x92824a02860a80982801618186018606180068620a188006828620818a2000,
          0x284a10a1240a18286026098005a60a006622006a01a0])
         (by decide +kernel))
      )
     )
     (covers_of_halves 60 (by decide +kernel)
      (covers_of_halves 59 (by decide +kernel)
       (covers_of_recorded (packWords 256
         [0x58606180618186001868061806218828a000922828881a80a8206182828800,
          0x2490a280a182602a0a])
         (by decide +kernel))
       (covers_of_recorded (packWords 256
         [0x681a2280186800092248260898201a186061800686228006182a01860a8000,
          0x284a10a1240a18260286098005a0688a20061a])
         (by decide +kernel))
      )
      (covers_of_recorded (packWords 256
        [0x8a186001a2620000a22490a2802490a0660980a2600028922809221a80a82000,
         0x290a0a280a12424900a124249010a2824892024a092806])
        (by decide +kernel))
     )
    )
    (covers_of_halves 61 (by decide +kernel)
     (covers_of_halves 60 (by decide +kernel)
      (covers_of_halves 59 (by decide +kernel)
       (covers_of_recorded (packWords 256
         [0x806218a0005860618061818600186061806228188a001860a2806218828a2000,
          0x16a01a01a28a0068a001a2068068a0a01a200061a228018688018a062])
         (by decide +kernel))
       (covers_of_recorded (packWords 256
         [0x186061800a28186028a06218800a28281a28028a0a061828a00288620a188800,
          0x28a0a2804a2828a0])
         (by decide +kernel))
      )
      (covers_of_recorded (packWords 256
        [0xa8800a2428902980a600161a80186800290a0a820660a09826001860a288000,
         0x288a24909240289224800a2892428])
        (by decide +kernel))
     )
     (covers_of_halves 60 (by decide +kernel)
      (covers_of_halves 59 (by decide +kernel)
       (covers_of_recorded (packWords 256
         [0x1868a000092428a0260980a2a0016181860186061800618186028620a188000,
          0x24a1092409828602860a1800586a00681a28a00061a])
         (by decide +kernel))
       (covers_of_recorded (packWords 256
         [0xa2828a0128a0a280618186000a224828982028a0a068a00a28281860a28000,
          0x28a09240a2826098])
         (by decide +kernel))
      )
      (covers_of_recorded (packWords 256
        [0xa202a2490a000a82a024a10928402890a240428892428a00a421a28260980000,
         0x2a290a400a28924249000a])
        (by decide +kernel))
     )
    )
   )
   (covers_of_halves 62 (by decide +kernel)
    (covers_of_halves 61 (by decide +kernel)
     (covers_of_halves 60 (by decide +kernel)
      (covers_of_halves 59 (by decide +kernel)
       (covers_of_recorded (packWords 256
         [0x80161818601860618001860a28061828a001a0982206818608806228188a2000,
          0x6818006a0a01a82801a2828a00688a0a280018a0628062818a0005860980982,
          0x161818601a806a0])
         (by decide +kernel))
       (covers_of_recorded (packWords 256
         [0x61800a22881a068028a06218800a28281a280288618280288a062880a188800,
          0x28a0a2804a28186])
         (by decide +kernel))
      )
      (covers_of_halves 59 (by decide +kernel)
       (covers_of_recorded (packWords 256
         [0x92824a0260a098280198186028980058606180618186000682a081a098602000,
          0x2490a12409826026098005aa006a006a2801a8a0000])
         (by decide +kernel))
       (covers_of_recorded (packWords 256
         [0xa282609800a2828a01288a20681800a224828982028a0a068a00a22818a2000,
          0x28a0924])
         (by decide +kernel))
      )
     )
     (covers_of_halves 60 (by decide +kernel)
      (covers_of_recorded (packWords 256
        [0x8898260016181860186806180028920a8806a201a186098001860a06182a0000,
         0x288a2490289826000a289280a8800a2824902])
        (by decide +kernel))
      (covers_of_recorded (packWords 256
        [0x2a20a24a000a8a028a092402490a1284042a0a248092824a01a8068a18600000,
         0x2a0a290a402892400a])
        (by decide +kernel))
     )
    )
    (covers_of_halves 61 (by decide +kernel)
     (covers_of_halves 60 (by decide +kernel)
      (covers_of_recorded (packWords 256
        [0x24490912404492248186018606a01a00092421a01868a002886206218a0000,
         0x90028a248a0028a49080a28a2000a82891242490028a248920028a24880a28a2,
         0x2a82892424])
        (by decide +kernel))
      (covers_of_recorded (packWords 256
        [0xa8289242000a2a90a00aa200290a240a602980092429011290868061a80000,
         0x2aa02a802a0a2490924])
        (by decide +kernel))
     )
     (covers_of_recorded (packWords 256
       [0x8924249002a0a24892000a8249028982600248924044a2481860186061a00000,
        0xaa02aa290002a80a824900a4289028a404400a8aa4802aa0002a80aa00a82,
        0x2a2a0aa90])
       (by decide +kernel))
    )
   )
  )

/-- The lines over the region. -/
theorem lineCheck_planeCertificate : planeCertificate.lineCheck sumData = true :=
  (covers_of_recorded (S := fun _ => false) (packWords 256
    [0x28a0aa02a800a2a0a802a20a28a000])
    (by decide +kernel))

/-- The value at the saddle, from eight pieces of the segment above it. -/
theorem valueCheck_planeCertificate : planeCertificate.valueCheck sumData 3 = true := by
  decide +kernel

end VolumeConjecture.ModularityAux.SevenSeven
