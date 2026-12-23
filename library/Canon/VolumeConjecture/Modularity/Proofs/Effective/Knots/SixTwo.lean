/-
The levels of the potential of the sum of 6₂, checked in integers.
-/
import Canon.VolumeConjecture.Modularity.Proofs.Effective.CoverSplit
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SixTwo.Data

/-!
# The plane certificate of `6₂`

The levels that the criterion of non-vanishing asks of the sum of `6₂` from the level `420` on:
`0.060` below the value at the saddle on the torus off the inner region, on the lines and on the
segments over the shell, `0.076` nearer than `1/256` to the ends, and `0.038` on the plane off the
ellipsoid of radius `369/1024`.  The covers are checked along recorded subdivisions.

## Main definitions

* `VolumeConjecture.ModularityAux.SixTwo.planeCertificate`: the data.
* `VolumeConjecture.ModularityAux.SixTwo.program`: its program, written out, so that the tests
  do not compile it at each box.

## Main results

* `VolumeConjecture.ModularityAux.SixTwo.outerCheck_planeCertificate` and the other tests.
-/

open VolumeConjecture.Expansion

namespace VolumeConjecture.ModularityAux.SixTwo

open GridBox (covers_of_halves covers_of_recorded)
open HeightTable (packWords)

open Expansion.SixTwo (sumData)

/-- The data: the slant in units of `2⁻¹²`, the boxes of the saddle of the certificate of the
expansion, and the norm, an upper triangular matrix close to the root of the form on the plane. -/
def planeCertificate : PlaneCertificate 3 where
  plane :=
    { slant := ![![-1270, 41, -1024], ![-287, -2621, -369], ![-819, -819, -164]]
      saddleRe := [(37140, 37141), (53593, 53594), (31592, 31593)]
      saddleIm := [(-18665, -18652), (-23035, -23022), (78996, 79009)] }
  region := [(21, 125), (44, 194), (21, 125)]
  argRegion := [(131, 235), (131, 235), (21, 125), (1, 115), (58, 198)]
  height := 52429
  level := 685492079
  planeLevel := 709114400
  saddleLevel := 750421767
  norm := [[(188, 0), (25, 0), (50, 0)], [(0, 0), (208, 0), (0, 70)], [(0, 0), (0, 0), (201, 0)]]
  radius := 369

/-- The level nearer than `1 / 256` to the ends, in units of `2⁻³⁰`. -/
def edgeLevel : ℕ := 668312210

/-- The compiled constants of the sum and the plane. -/
def program : PlaneProgram where
  terms := [
    ⟨1, false, 131, 235, 0, 1, packWords 96 [1270, 0, 1024], packWords 96 [0, 41]⟩,
    ⟨2, false, 131, 235, 0, packWords 96 [0, 0, 1], packWords 96 [819, 819, 164], 0⟩,
    ⟨1, true, 21, 125, 1, 0, packWords 96 [0, 41], packWords 96 [1270, 0, 1024]⟩,
    ⟨1, true, 1, 115, packWords 96 [0, 1], packWords 96 [0, 0, 1], 532,
      packWords 96 [0, 1802, 205]⟩,
    ⟨1, true, 58, 198, 0, packWords 96 [1, 0, 1], packWords 96 [2089, 778, 1188], 0⟩]
  columns := [
    ⟨packWords 96 [0, 0, 1], packWords 96 [1, 0, 0, 0, 1], packWords 96 [1270, 819, 0, 532, 2089],
      packWords 96 [0, 0, 1270], 0, packWords 96 [4178, 1884, 2745],
      packWords 96 [2089, 1106, 1557]⟩,
    ⟨packWords 96 [0, 0, 0, 1], 0, packWords 96 [0, 819, 41, 0, 778],
      packWords 96 [41, 0, 0, 1802], 0, packWords 96 [1884, 6880, 3113],
      packWords 96 [778, 3440, 2580]⟩,
    ⟨0, packWords 96 [0, 1, 0, 1, 1], packWords 96 [1024, 164, 0, 0, 1188],
      packWords 96 [0, 0, 1024, 205], 0, packWords 96 [2745, 3113, 2786],
      packWords 96 [1188, 533, 1393]⟩]
  basePos := packWords 96 [256, 256, 0, 0, 256]
  baseNeg := 0
  offsetPos := packWords 96 [0, 0, 132351, 60632]
  offsetNeg := packWords 96 [132370, 234270, 0, 0, 366640]
  offsetWidth := packWords 96 [19, 18, 19, 38, 37]
  linPos := packWords 96 [775563, 1069058, 647541]
  linNeg := 0
  constPos := 0
  constNeg := 229313792
  offsetError := 31940563200

theorem program_planeCertificate : planeCertificate.program sumData = program := by
  decide +kernel

theorem valid_planeCertificate : planeCertificate.valid sumData = true := by decide +kernel

theorem innerRegion_planeCertificate :
    planeCertificate.innerRegion = [(22, 124), (45, 193), (22, 124)] := by
  decide +kernel

theorem innerArgRegion_planeCertificate :
    planeCertificate.innerArgRegion sumData =
      [(132, 234), (132, 234), (22, 124), (3, 113), (60, 196)] := by
  decide +kernel

/-- The real values off the inner region. -/
theorem outerCheck_planeCertificate :
    PlaneProgram.outerCheck 3 program planeCertificate.innerRegion
      (planeCertificate.innerArgRegion sumData) planeCertificate.level = true := by
  rw [innerRegion_planeCertificate, innerArgRegion_planeCertificate]
  exact
  (covers_of_halves 63 (by decide +kernel)
   (covers_of_halves 62 (by decide +kernel)
    (covers_of_halves 61 (by decide +kernel)
     (covers_of_halves 60 (by decide +kernel)
      (covers_of_halves 59 (by decide +kernel)
       (covers_of_halves 58 (by decide +kernel)
        (covers_of_halves 57 (by decide +kernel)
        (covers_of_recorded 0x262088581888280a8880a20a2222222820a8a0a200
         (by decide +kernel))
        (covers_of_halves 56 (by decide +kernel)
        (covers_of_recorded 0x2a2288228288a208a00
         (by decide +kernel))
        (covers_of_halves 55 (by decide +kernel)
        (covers_of_recorded (packWords 256
          [0x1a22008618221860882218608862220882068a0818161808588202288888880,
           0x1618186022620818606180862188200688a200586061808622206182228])
         (by decide +kernel))
        (covers_of_halves 54 (by decide +kernel)
        (covers_of_recorded (packWords 256
          [0xa88221906402a22005922810640416418100a88a2062186022880a0a882800,
           0x292824a008a489202064a09204192248100a9224808a4882])
         (by decide +kernel))
        (covers_of_halves 53 (by decide +kernel)
        (covers_of_recorded (packWords 256
          [0x681a00a06181a06802802a228802a2808a206181860281860618080a88a2000,
           0x2a4892022922808186])
         (by decide +kernel))
        (covers_of_recorded (packWords 256
          [0x2804029884a09280229282480800592248106489204041648920419224810100,
           0x61812618002261812618018604988008161812618018604986001058604a09,
           0x181261801860498600100a61812a018604a00898604a06181280200990604986,
           0x640008990640499064006419012641900020590640498600641901261800416,
           0x26419012641900190640499])
         (by decide +kernel)))))))
        (covers_of_recorded 0x28
         (by decide +kernel)))
       (covers_of_halves 58 (by decide +kernel)
        (covers_of_halves 57 (by decide +kernel)
        (covers_of_recorded (packWords 256
          [0x15860028802a02888a1860882208861822186088221860886222088220a2800,
           0x58609808618186020a221860a080158600561800a2822288016210a882805618,
           0x6020586061808a18820618186021860618080160561800a288800a80a2a08820,
           0x1a226208a0061])
         (by decide +kernel))
        (covers_of_halves 56 (by decide +kernel)
        (covers_of_recorded (packWords 256
          [0x8081860980861818820008186058602161808086a081a2820161808586020200,
           0x180861818602061818602186061808006861826020a260880161818602186061,
           0x4810105a210640404061a82a00186a08021a2186061808288618186020058606,
           0x6404990640064181261800416181261801860498600101010564a0928041922,
           0x5641901264190019064049906400105906404990640064190126419000404159,
           0x1])
         (by decide +kernel))
        (covers_of_recorded 0x19826021860618082608861818866020200
         (by decide +kernel))))
        (covers_of_halves 57 (by decide +kernel)
        (covers_of_recorded (packWords 256
          [0x828a60200190a0689826020a609808002a00a6208858842a20a00a620880a200,
           0x26420886a01a])
         (by decide +kernel))
        (covers_of_halves 56 (by decide +kernel)
        (covers_of_halves 55 (by decide +kernel)
        (covers_of_halves 54 (by decide +kernel)
        (covers_of_recorded (packWords 256
          [0x8a489202064a092804192248100a92824a008a48920200a1a2106402a8822000,
           0x8a041900a9224808a8820099064020592824810648a0404164190100a9282480,
           0x2864])
         (by decide +kernel))
        (covers_of_halves 53 (by decide +kernel)
        (covers_of_recorded (packWords 256
          [0x188498600100a641901264190019060499060008986049860061812618002000,
           0x1801860498600089884986009280205906049906400618126180041618126180,
           0x6404990640064190126419000226419012641900190640499064000802618126,
           0x1641901264190019064049906400105906404990640064190126419000402990,
           0x299064049906400641901264190002264181264190018604990640008])
         (by decide +kernel))
        (covers_of_recorded (packWords 256
          [0x49860010586049860061812618004041586049860092618004192824a010100,
           0x4892022922808192824810648920402a4a092802292824808005618126180186,
           0x808a489202064a092804192824a0100a926180249860008a498600926200200a,
           0x29224])
         (by decide +kernel))))
        (covers_of_recorded 0x2
         (by decide +kernel)))
        (covers_of_recorded (packWords 256
          [0x181064029906022620800568a041a2810105a210640404159064041641810100,
           0x25906041618100a641900899064020096])
         (by decide +kernel))))))
      (covers_of_halves 59 (by decide +kernel)
       (covers_of_halves 58 (by decide +kernel)
        (covers_of_halves 57 (by decide +kernel)
        (covers_of_halves 56 (by decide +kernel)
        (covers_of_recorded 0x2a2288228288a208a00
         (by decide +kernel))
        (covers_of_halves 55 (by decide +kernel)
        (covers_of_recorded 0x186061808a88206181a28261808a006a20022a220886182218608822080
         (by decide +kernel))
        (covers_of_halves 54 (by decide +kernel)
        (covers_of_halves 53 (by decide +kernel)
        (covers_of_recorded (packWords 256
          [0x826098086181860202a8802a2808a89202061818602186061a00a00a88a2000,
           0x2a22a8])
         (by decide +kernel))
        (covers_of_recorded (packWords 256
          [0x61812802261812818604a800800592248106489204041648920419224810100,
           0x990640008161812618018604986001059064049860064190126180040298604a,
           0x8a4a098128020099064049906400641901264190002264190126419001906404,
           0x49860064190126180020684a06181280416181261801860498600100a9224a00,
           0x26181261801860498600089860])
         (by decide +kernel)))
        (covers_of_recorded (packWords 256
          [0x4a09280402a8920229224808005864041641a2810100aa208a0a228828a02800,
           0x2a808a4892020641a248100a88a8200a489280229282604a008192248106])
         (by decide +kernel)))))
        (covers_of_recorded 0x28a09860226419008185860402a228800a226208a00a88a2800
         (by decide +kernel)))
        (covers_of_recorded 0x2a20
         (by decide +kernel)))
       (covers_of_halves 58 (by decide +kernel)
        (covers_of_recorded (packWords 256
          [0x61808186061aa00086a01a8a001a2828a6020068a0981860218861808002000,
           0x9001906404990640010590640499064006419012641900040404061818602186,
           0x5586049860061812618004164190126190019064049906400101056419012641,
           0x20982602186061808015a4810648920404164a09280419281860498600101010,
           0x2281288428864090158604164190101028a0a186021886180800698086181860,
           0x28490a2128404a828a602009])
         (by decide +kernel))
        (covers_of_halves 57 (by decide +kernel)
        (covers_of_halves 56 (by decide +kernel)
        (covers_of_halves 55 (by decide +kernel)
        (covers_of_halves 54 (by decide +kernel)
        (covers_of_halves 53 (by decide +kernel)
        (covers_of_recorded (packWords 256
          [0xa6419012641900190640499064000899064049906400641901264190002000,
           0x9000205906404990640064190126419000416419012641900190640499064001,
           0x4049906400080261812641900186404990640008990640499064006419012641,
           0x6049864006419012641900040298604986006181261800226190126419001906,
           0x2a4a600618126180022618126180186049860008161812618018604986001058])
         (by decide +kernel))
        (covers_of_recorded (packWords 256
          [0x8600618126180040415860498600618126180041618126180186049860010100,
           0x92824a01064a09280402a4a8092618002292618024986000800592824a010649,
           0xa808a48920206489204192248100a9224a008a4a09280200a489202292248081,
           0x2])
         (by decide +kernel)))
        (covers_of_recorded (packWords 256
          [0x202292824a00819224a01064a0a129800402a4a0928022928186049860008000,
           0x4041648920419224a010100aa8920206a04192248100aa4808a48920200a489,
           0x2641900a099068920402a8920229224808005906a])
         (by decide +kernel)))
        (covers_of_recorded 0x2
         (by decide +kernel)))
        (covers_of_recorded (packWords 256
          [0x86040299064022641900800561901059064040415906404168a041a281010100,
           0x2a4904292102844900a980898640200a1618105])
         (by decide +kernel)))
        (covers_of_recorded (packWords 256
          [0x248449810100aa28244900a80a22619008198105906404029860226419008000,
           0xa280a28284491002a92402a80092410a8249040a4901241124904404a4904290,
           0x2aaa20280280a8a029124402])
         (by decide +kernel))))))
     (covers_of_recorded 0x28a0a828a20228a0a282288080
      (by decide +kernel)))
    (covers_of_halves 61 (by decide +kernel)
     (covers_of_halves 60 (by decide +kernel)
      (covers_of_recorded (packWords 256
        [0x26098086608020a28609808086860a18011982042a0a800a21886260808a000,
         0x4901092424901249092404042a08986020982602186061808028982602198260,
         0x42901249092404290849242101a1982600266080046608102a0490a124049242,
         0x2a2a080a80a82a00a])
       (by decide +kernel))
      (covers_of_halves 59 (by decide +kernel)
       (covers_of_halves 58 (by decide +kernel)
        (covers_of_recorded (packWords 256
          [0xa60a1808289826021982600260a180866098002021a6004660a18010a82a000,
           0x2a808a2481842])
         (by decide +kernel))
        (covers_of_recorded (packWords 256
          [0x29240410a82920490409241124904400a49042924102490129210a4092404040,
           0x24a1042a92402a49000a4901292404102490449241100a8a02a92402a00a4901,
           0x24492411002a404a42924102490101a600466609800a19826000102a280aa80,
           0x410aa4900a92400249040a490129240411292404a49010440400aa4028a42a41,
           0xaaa92402a490002aa4900a9240000028a2a4400a29029044928411012aa00a,
           0x2a80aa910100a82a8aaa402a49000])
         (by decide +kernel)))
       (covers_of_recorded 0x2a0aa80aa000a8a00
        (by decide +kernel))))
     (covers_of_recorded 0x2aa800aaa802a88000a2828888a0282aa0a80282a0800
      (by decide +kernel))))
   (covers_of_recorded (packWords 256
     [0xaa802a28000a882aa082a282020aa220a888080aaa00aa2002a822802a8a0000,
      0x2a2a282028])
    (by decide +kernel)))

/-- The real values near the ends. -/
theorem edgeCheck_planeCertificate :
    PlaneProgram.outerCheck 3 program (List.replicate 3 (1, 256))
      (List.replicate 5 (1, 255)) edgeLevel = true :=
  (covers_of_halves 63 (by decide +kernel)
   (covers_of_halves 62 (by decide +kernel)
    (covers_of_halves 61 (by decide +kernel)
     (covers_of_halves 60 (by decide +kernel)
      (covers_of_halves 59 (by decide +kernel)
       (covers_of_halves 58 (by decide +kernel)
        (covers_of_halves 57 (by decide +kernel)
        (covers_of_recorded 0x2641808858841900a8880a2062882880a8888a0a200
         (by decide +kernel))
        (covers_of_halves 56 (by decide +kernel)
        (covers_of_recorded 0x2a2828a0228288a208a00
         (by decide +kernel))
        (covers_of_halves 55 (by decide +kernel)
        (covers_of_recorded 0x1a0618206186080
         (by decide +kernel))
        (covers_of_halves 54 (by decide +kernel)
        (covers_of_recorded (packWords 256
          [0x56419010586040415884190100a61808986020641900a88a200a2218602800,
           0x906404164190100a641900899064020099060226208164181058840298602288,
           0x2641900a0990640205])
         (by decide +kernel))
        (covers_of_halves 53 (by decide +kernel)
        (covers_of_recorded (packWords 256
          [0x82641900a01618105860402a22880264190089906020586041618100a88a2000,
           0x29906402])
         (by decide +kernel))
        (covers_of_halves 52 (by decide +kernel)
        (covers_of_recorded 0x159064041641901010564190105906404040
         (by decide +kernel))
        (covers_of_recorded (packWords 256
          [0x58604161810105621064040298602261808162106402a228802888641900a000,
           0x808161810586040298602261808026180898602058604162100a618089882001,
           0x86020586041618100a88a200986022618081618105860402a228800098602261,
           0x816419010586040298602261808005618105860404158604161810100a618089,
           0x26419008990640205906404164190100a64190089906020099064022641900])
         (by decide +kernel))))))))
        (covers_of_recorded 0x288a20
         (by decide +kernel)))
       (covers_of_halves 58 (by decide +kernel)
        (covers_of_recorded (packWords 256
          [0x1590604162101010186806180068a01860a8015906041901062288061828a000,
           0x4041641901010105586041618101056181058604040404156419010590640404,
           0x16181860055641901059064040415906])
         (by decide +kernel))
        (covers_of_halves 57 (by decide +kernel)
        (covers_of_recorded 0x26420a808562106404289800a6420885906041900a64180880a8200
         (by decide +kernel))
        (covers_of_halves 56 (by decide +kernel)
        (covers_of_halves 55 (by decide +kernel)
        (covers_of_halves 54 (by decide +kernel)
        (covers_of_recorded (packWords 256
          [0x64190100a641900a099064020099060226208164181058840299060226208000,
           0x4029860220056419010590640404158604190100a64190089906402059064041,
           0x26180898602059064041618100a641900899060200962106])
         (by decide +kernel))
        (covers_of_halves 53 (by decide +kernel)
        (covers_of_halves 52 (by decide +kernel)
        (covers_of_halves 51 (by decide +kernel)
        (covers_of_recorded (packWords 256
          [0x586041618100a641808986020098602261808161810586040298602261808000,
           0x8986020096210640298602200561810586040415860416210100a61808986020,
           0x261808986020586041618100a6180])
         (by decide +kernel))
        (covers_of_recorded (packWords 256
          [0x1900899064020099064022641900816419010590640402990640226419008000,
           0x1059064040415906404161810100a6419008990640205906404164190100a64,
           0x618100a641900899060200986022618081618105860402986022618080056419,
           0x261808986020586041])
         (by decide +kernel)))
        (covers_of_recorded 0x2
         (by decide +kernel)))
        (covers_of_recorded (packWords 256
          [0x4022641900800558604161810105618105860404041561810640416419010100,
           0x8986020099064029860226208000990640226419008164190105906404029906,
           0x26419008990640205906404164190100a641900a6180])
         (by decide +kernel))))
        (covers_of_recorded 0x2
         (by decide +kernel)))
        (covers_of_recorded (packWords 256
          [0x4180800559064041641901010564190105860404041561810640416419010100,
           0xa6180898602009906402986022618080009882216418105884029906402a026,
           0x2618089860205906404164190100a58604161810])
         (by decide +kernel))))))
      (covers_of_halves 59 (by decide +kernel)
       (covers_of_halves 58 (by decide +kernel)
        (covers_of_halves 57 (by decide +kernel)
        (covers_of_halves 56 (by decide +kernel)
        (covers_of_recorded 0x2a2288228288a2808a00
         (by decide +kernel))
        (covers_of_halves 55 (by decide +kernel)
        (covers_of_recorded 0x18618206186080
         (by decide +kernel))
        (covers_of_halves 54 (by decide +kernel)
        (covers_of_halves 53 (by decide +kernel)
        (covers_of_recorded (packWords 256
          [0x60226190081905860402a228802641900a0990640280586041618100a88a2000,
           0x298])
         (by decide +kernel))
        (covers_of_halves 52 (by decide +kernel)
        (covers_of_recorded 0x159064041641901010564190105906404040
         (by decide +kernel))
        (covers_of_recorded (packWords 256
          [0x2986022618081618105860402a22880261808986020586041618100a88a20000,
           0x40205906404164190100a6190089906402001586041618101056181058604040,
           0x2a22880009906402264190081619010590640402986022618080264190089906,
           0x261808005905860404158604161810100a88a20641900a098602261808190640,
           0x1808986020586041618100a61808986020098602261808161810586040298602,
           0x26])
         (by decide +kernel))))
        (covers_of_recorded (packWords 256
          [0x5a10586040415860416419010100a88a206180a0a602261808186402a2288000,
           0x20099064022a602064198100aa2001641901059064040299064022641900a000,
           0x26190089906402058604164190100a6180898640])
         (by decide +kernel)))))
        (covers_of_recorded (packWords 256
          [0x20641618100a88a602001981058640402a22a208a0006218a00a8a0a8822800,
           0x2a6020980aa20098640229808986])
         (by decide +kernel)))
        (covers_of_recorded 0x288a20
         (by decide +kernel)))
       (covers_of_halves 58 (by decide +kernel)
        (covers_of_recorded (packWords 256
          [0x8604161901010105590640416419010105641901059064040404040618186000,
           0x8606180156419010590640404159064041641618101010105561810586040415,
           0x19818600590660404159064041660416181010101860618005])
         (by decide +kernel))
        (covers_of_halves 57 (by decide +kernel)
        (covers_of_halves 56 (by decide +kernel)
        (covers_of_halves 55 (by decide +kernel)
        (covers_of_halves 54 (by decide +kernel)
        (covers_of_halves 53 (by decide +kernel)
        (covers_of_halves 52 (by decide +kernel)
        (covers_of_halves 51 (by decide +kernel)
        (covers_of_recorded (packWords 256
          [0x1900899064020099064022641900816419010590640402990640226419008000,
           0x5906404041590640416419010100a6419008990640205906404164190100a64,
           0x618100a618089860200986022618081618105860402986402264190080056181,
           0x261808986020586041])
         (by decide +kernel))
        (covers_of_recorded (packWords 256
          [0x86041618100a6180898602009860226180816181058640402986022619008000,
           0x810586040298602261808005618105860404158604161810100a618089860205,
           0x28641618100a9808986020098602261808161])
         (by decide +kernel)))
        (covers_of_recorded 0x2
         (by decide +kernel)))
        (covers_of_recorded (packWords 256
          [0x6180898602000056419010590660404041561810586040415860416181010100,
           0x90640200990640226419008164190105906404029906402a226180802641900a,
           0x26419008990640205906404164190100a64190089])
         (by decide +kernel)))
        (covers_of_recorded (packWords 256
          [0x906402264190081641901059064040299064022a6020641618100a9860200000,
           0x90640416419010100a6180899064020586404164190100a64190089906402009,
           0x860200a602261808161810590640402990640226419008005618105864040415,
           0x264198100a98089])
         (by decide +kernel)))
        (covers_of_recorded 0x2
         (by decide +kernel)))
        (covers_of_recorded (packWords 256
          [0x8986020000564190105906604040415618105860404159064041641901010100,
           0x990640200a602261808164190105906404029906402a618080264198100a6180,
           0x2641618100a61808])
         (by decide +kernel)))
        (covers_of_recorded (packWords 256
          [0x60226419008161901059064040299064022a6020641618100a98089860200000,
           0x288986402a00586404164161810100a64198100aa60200a])
         (by decide +kernel))))))
     (covers_of_recorded 0x28a0a28288a20228a0a2828a02288080
      (by decide +kernel)))
    (covers_of_recorded (packWords 256
      [0x1a6006182a0056419010590640404186058842180185860980062189820000,
       0x22620802a0a8000a412606180244a41901056190105906404040618186606180,
       0x2aa400aa906402a9808000a28288a208a02908299064029860])
     (by decide +kernel)))
   (covers_of_recorded (packWords 256
     [0x2a8a082a282020aa2820a8a08080a9900aa6020026289860002aa208aa200000,
      0x2a2a2a02028aa402618000a88])
    (by decide +kernel)))

/-- The segments over the shell. -/
theorem segmentCheck_planeCertificate :
    planeCertificate.segmentCheck sumData program = true := by
  rw [PlaneCertificate.segmentCheck, innerRegion_planeCertificate, innerArgRegion_planeCertificate]
  exact
  (covers_of_halves 63 (by decide +kernel)
   (covers_of_halves 62 (by decide +kernel)
    (covers_of_recorded (packWords 256
      [0x188001a2068a0062818a001846108648061242180a058881a0280a1822188800,
       0xa822819204a80a21a202a000aa20a8082a20056181860068620058606180162,
       0x20a8808584610116118404260980864908649009219200098260219221826000,
       0x2a])
     (by decide +kernel))
    (covers_of_recorded (packWords 256
      [0x606180002a0a42180a0a1a02061184219240184610864900219820586080a000,
       0x200a4290124909240429086a0092219828001660618016181860016181860058,
       0xaa0224a4046461010a2198260026098086908690092192400000a882a82a0,
       0x2a924028a4a])
     (by decide +kernel)))
   (covers_of_recorded (packWords 256
     [0x82a10a6006a061a0000a282892404a24818680028a068a06818018680a188000,
      0x2a80aaa4002aa00912904400a])
    (by decide +kernel)))

/-- The lines over the region. -/
theorem lineCheck_planeCertificate : planeCertificate.lineCheck sumData = true := by decide +kernel

/-- The plane off the ellipsoid. -/
theorem farCheck_planeCertificate :
    planeCertificate.farCheck program = true :=
  Bool.and_eq_true_iff.2 ⟨by decide +kernel,
  (covers_of_halves 63 (by decide +kernel)
   (covers_of_halves 62 (by decide +kernel)
    (covers_of_halves 61 (by decide +kernel)
     (covers_of_halves 60 (by decide +kernel)
      (covers_of_recorded 0x28a220a80861828218a08828a020a22288808a22228222888280a222880
       (by decide +kernel))
      (covers_of_halves 59 (by decide +kernel)
       (covers_of_recorded 0x28520a18808624818a020a82228a08808a2282282888820a2228880
        (by decide +kernel))
       (covers_of_recorded (packWords 256
         [0x1818a0056802880541862028881520a20a2080a2806281860882282888882800,
          0x84a180864808192281860059012802a02886216022808a058122818a02280816,
          0xa028a005560016061880622880146180a2061882820a2000618481548402a01,
          0x5924045812a0158400151581600560620001458118860160054212a021618,
          0x1505411548418481584006418481640288612200562188])
        (by decide +kernel))))
     (covers_of_recorded (packWords 256
       [0x49800a2184980a00a882000a228a0a28920228922080a0a2a088200a8a082a00,
        0x8892421248426098012489204988055002926020a60a0800a2224884980a058,
        0x801292824a00a0a6220a082a005144846104150590124840492212601540002a,
        0x28a08a9109092402924249002a48250280a4980])
      (by decide +kernel)))
    (covers_of_halves 61 (by decide +kernel)
     (covers_of_halves 60 (by decide +kernel)
      (covers_of_recorded (packWords 256
        [0xa0808618184218605808186058085818602020228a22088a1882228888228080,
         0x28a22a0808a8820a2a0228a0a8260226208082a2820a60])
       (by decide +kernel))
      (covers_of_halves 59 (by decide +kernel)
       (covers_of_recorded (packWords 256
         [0x5860618009221602a202146128098200a054156001510618205418608028800,
          0x8640610a06a098002818604860510a806128058606101618186000a80184610a,
          0x86180146404946001505001611289011904054400a286120228a108690082490,
          0x219012920921016411016411042a08a481842a00a48184219818400144641412,
          0xa42411050924112444110a4290141442891290091290901016444110144050a4,
          0x2a0a110a424410])
        (by decide +kernel))
       (covers_of_recorded (packWords 256
         [0xa284909902500942518002a82a022a208000a2a0a8a080828a88a082a20200,
          0x2a82910944002a940a802a800a4909240a44a0250000a2828a29210a92000aa,
          0x28a8aa80])
        (by decide +kernel))))
     (covers_of_recorded (packWords 256
       [0xa6000aa002a08a826021a1184029204aa0042a26020a6098080000a82a28200,
        0x2a8002a0aa08029109241091440450a12490424a101164110400a2a820a25061,
        0x2aa802aa0800a228aa802a0a441424402a502a800aa028144491000a2a8])
      (by decide +kernel))))
   (covers_of_halves 62 (by decide +kernel)
    (covers_of_recorded (packWords 256
      [0x8205900a18490880a24882000a2a8a08a022a0808a88200a2a220a88082a2000,
       0x2288162106600002922820a880a0541164042489205092216000a82218849809,
       0xa2828a20944251402509905240012924224808a88206489204192412484049,
       0x12449044402aa0280a2a202244a4054405410a2860245085400002a0a28a8808,
       0x28a0a8a028a0a2a8a400aa4290002a0a84500a252400944124441])
     (by decide +kernel))
    (covers_of_recorded (packWords 256
      [0xa41012889206490151100191110492248100028aa2022a8a0229826020808000,
       0x2a2248000aa02a029242440a490640025049104464411050288a940820981241,
       0xa82aa0a00aa00a828a82a9002a0a4094110a49014400a2a80a0a5021444910,
       0xa802a0a82aaa90000aa8028aa9000a28902909105102a092440a414410511000,
       0x2a0a])
     (by decide +kernel))))⟩

/-- The value at the saddle, from eight pieces of the segment above it. -/
theorem valueCheck_planeCertificate : planeCertificate.valueCheck sumData 3 = true := by
  decide +kernel

end VolumeConjecture.ModularityAux.SixTwo
