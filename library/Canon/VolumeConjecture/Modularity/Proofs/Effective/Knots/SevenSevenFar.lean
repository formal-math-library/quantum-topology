/-
The level of the potential of the sum of 7₇ on the plane off the ellipsoid, checked in integers.
-/
import Canon.VolumeConjecture.Modularity.Proofs.Effective.Knots.SevenSeven

/-!
# The plane of `7₇` off the ellipsoid

The recorded cover of the four quarters of the region by boxes inside the ellipsoid and boxes
below the level on the plane.

## Main results

* `VolumeConjecture.ModularityAux.SevenSeven.farCheck_planeCertificate`: the test.
-/

open VolumeConjecture.Expansion

namespace VolumeConjecture.ModularityAux.SevenSeven

open Expansion.SevenSeven (sumData)
open GridBox (covers_of_halves covers_of_recorded)
open HeightTable (packWords)

/-- The test of one box: in the ellipsoid or below the level. -/
noncomputable def farTest (b : GridBox) : Bool :=
  planeCertificate.inCore b ||
    program.below false false b (Nat.mul planeCertificate.planeLevel 65536)

theorem farCovers_quarter0 :
    GridBox.covers farTest 62
      [(12, 129), (24, 92), (24, 92), (12, 129)] = true :=
  (covers_of_halves 61 (by decide +kernel)
   (covers_of_halves 60 (by decide +kernel)
    (covers_of_halves 59 (by decide +kernel)
     (covers_of_halves 58 (by decide +kernel)
      (covers_of_recorded (packWords 256
        [0x288a20a22808a0a282280a222828880])
        (by decide +kernel))
      (covers_of_recorded (packWords 256
        [0x61818a022288a08828a0888a222028a0a200a222882288a20828288a20a2800,
         0x1560068160580a006815061880a016058062188085828288200a2288])
        (by decide +kernel))
     )
     (covers_of_halves 58 (by decide +kernel)
      (covers_of_recorded (packWords 256
        [0xa00a228228a08282888a220806218882888a2022882888a2208a0288a0a22800,
         0x16180560160858200a2806181605808621882014852188206188822888028])
        (by decide +kernel))
      (covers_of_halves 57 (by decide +kernel)
       (covers_of_recorded (packWords 256
         [0x188021860618228058228882888080622828a022288a208a028a0a088a222200,
          0x161818600a056018620618802806181860186062])
         (by decide +kernel))
       (covers_of_recorded (packWords 256
         [0x586008618818620201560086181862020618186201860a021a08a2062220800,
          0x1555600560160620000618605808184618])
         (by decide +kernel))
      )
     )
    )
    (covers_of_halves 59 (by decide +kernel)
     (covers_of_recorded (packWords 256
       [0x1a0202888649020a2184a0a2080288a02a208a820a200a22882a0a808a0a2200,
        0x28a08a20a2821a2028861260])
       (by decide +kernel))
     (covers_of_halves 58 (by decide +kernel)
      (covers_of_recorded (packWords 256
        [0xa0028a024908a061490809882216108982200a0288a062248808a0a288822800,
         0x2a08a820a822a08051224908118489820581])
        (by decide +kernel))
      (covers_of_halves 57 (by decide +kernel)
       (covers_of_halves 56 (by decide +kernel)
        (covers_of_recorded (packWords 256
          [0x806118600a092248248a01606180280a282184860a2288022888522482888080,
           0x288920a224])
          (by decide +kernel))
        (covers_of_recorded (packWords 256
          [0x584124909240128846210982600415184092424900462128580260a801590000,
           0x161118458101055184040])
          (by decide +kernel))
       )
       (covers_of_recorded (packWords 256
         [0x2a2828a00a88a200a88a02a2800a82a02a0a800])
         (by decide +kernel))
      )
     )
    )
   )
   (covers_of_halves 60 (by decide +kernel)
    (covers_of_halves 59 (by decide +kernel)
     (covers_of_recorded (packWords 256
       [0x49880a002a0a0288886248220a2288880a282a000a228828a228808a0a822800,
        0x2a0a80a0a82a0280912428284980a01590025088988220649028160])
       (by decide +kernel))
     (covers_of_halves 58 (by decide +kernel)
      (covers_of_recorded (packWords 256
        [0x1a0606190218860802a02888a20624908288608a8200a8028a2820a0a2888200,
         0x288a20a2280a228828a0])
        (by decide +kernel))
      (covers_of_halves 57 (by decide +kernel)
       (covers_of_halves 56 (by decide +kernel)
        (covers_of_recorded (packWords 256
          [0x16020a22a0822448a20628808098260260a802160618082a08a0862882488200,
           0x260a809826008618])
          (by decide +kernel))
        (covers_of_recorded (packWords 256
          [0x19028849806212600105610511840119061812500622126028580a8005584000,
           0x161184164100464])
          (by decide +kernel))
       )
       (covers_of_recorded (packWords 256
         [0x2a82a00a8a00a8a0a2802a2800a82a02a0a800])
         (by decide +kernel))
      )
     )
    )
    (covers_of_halves 59 (by decide +kernel)
     (covers_of_recorded (packWords 256
       [0x82a0280a2822a429020a221a00aa08828891290200a82800a288288a2a022800,
        0x28a])
       (by decide +kernel))
     (covers_of_halves 58 (by decide +kernel)
      (covers_of_recorded (packWords 256
        [0x2a0a22880a822a082a2280a42290818600a80a882a088912290802800])
        (by decide +kernel))
      (covers_of_halves 57 (by decide +kernel)
       (covers_of_recorded (packWords 256
         [0x40a20912442449100941244249010a5022825049440a12a00244a10929005000,
          0xa4290290a402449109110244491104290a0a420912424490064414910102940a,
          0x2a880aa00aa02a800])
         (by decide +kernel))
       (covers_of_recorded (packWords 256
         [0x288aa02a802a80aa000])
         (by decide +kernel))
      )
     )
    )
   )
  )

theorem farCovers_quarter1 :
    GridBox.covers farTest 62
      [(12, 129), (24, 92), (92, 161), (12, 129)] = true :=
  (covers_of_halves 61 (by decide +kernel)
   (covers_of_halves 60 (by decide +kernel)
    (covers_of_halves 59 (by decide +kernel)
     (covers_of_halves 58 (by decide +kernel)
      (covers_of_recorded (packWords 256
        [0x800a22880a18a02228881860518088a288220288a200a2288a20828288a20a00,
         0x28a04a80a2150280a8620226220805904161500186050a805281602])
        (by decide +kernel))
      (covers_of_halves 57 (by decide +kernel)
       (covers_of_recorded (packWords 256
         [0x218020a8282a082184860a18480621828a20080a2228a0a280882888a2822200,
          0x2a0a80a8280861184188605])
         (by decide +kernel))
       (covers_of_halves 56 (by decide +kernel)
        (covers_of_recorded (packWords 256
          [0x8a1882862020618606108062815028a05180228620a880815410861818860200,
           0x28a061806281500])
          (by decide +kernel))
        (covers_of_recorded (packWords 256
          [0xa2481286042885406421004591041541028604a818600621502886800155000,
           0x15044519011])
          (by decide +kernel))
       )
      )
     )
     (covers_of_recorded (packWords 256
       [0xa28288a0a222800a288a2028a228800a2288a0a0a0288a2828028a20a28800,
        0x288a0a282a028a02a0a0a20a228])
       (by decide +kernel))
    )
    (covers_of_halves 59 (by decide +kernel)
     (covers_of_halves 58 (by decide +kernel)
      (covers_of_recorded (packWords 256
        [0x2a08a20aa2082a2028892412a00a260892808028a280288a820a800])
        (by decide +kernel))
      (covers_of_halves 57 (by decide +kernel)
       (covers_of_recorded (packWords 256
         [0x4a82602a801a104912901610000a88228a0a21828860082a08a2288920a80200,
          0x9242490249064012a090a8240500a284a2490028a482a200249809240a24900,
          0x2892840a29280a480])
         (by decide +kernel))
       (covers_of_recorded (packWords 256
         [0x2a80aa00aa02a00])
         (by decide +kernel))
      )
     )
     (covers_of_recorded (packWords 256
       [0x28a28a0a2802a2800a2a220a800])
       (by decide +kernel))
    )
   )
   (covers_of_halves 60 (by decide +kernel)
    (covers_of_halves 59 (by decide +kernel)
     (covers_of_halves 58 (by decide +kernel)
      (covers_of_recorded (packWords 256
        [0x82904a098120284910a0928420541910028a0288a8220a28221860880a2a000,
         0x2a0a80a0a82a0280a902298])
        (by decide +kernel))
      (covers_of_halves 57 (by decide +kernel)
       (covers_of_halves 56 (by decide +kernel)
        (covers_of_recorded (packWords 256
          [0x886020a82a02609802186051080aa02a0224860a180826098098260085144200,
           0x28aa008a2482])
          (by decide +kernel))
        (covers_of_recorded (packWords 256
          [0x106411010a82842a0a102a0a10a2401491105111444014511105411184510040,
           0x2a440a82840a920289400a424124444286404641100a24111428846])
          (by decide +kernel))
       )
       (covers_of_recorded (packWords 256
         [0x2a20aa0a800a82a2828800a82a02a0a800])
         (by decide +kernel))
      )
     )
     (covers_of_recorded (packWords 256
       [0xa028a0a282a00a228a0a20028a0a28828a2000a882a20288a28820a228a0a000,
        0x28a280a28a800a82])
       (by decide +kernel))
    )
    (covers_of_halves 59 (by decide +kernel)
     (covers_of_halves 58 (by decide +kernel)
      (covers_of_recorded (packWords 256
        [0x28a82a0280a22a20aa4080aa0a40828892412800a2a000])
        (by decide +kernel))
      (covers_of_recorded (packWords 256
        [0x2a4090a424040aa80a802a2442924002a0a0a24244290a4100a4242a4014000,
         0x288a82aa002a0aa000aa02a02a82a800a29240a24400a82a80290a410a144244])
        (by decide +kernel))
     )
     (covers_of_recorded (packWords 256
       [0x2a80a8a2828a000aa02aa0800])
       (by decide +kernel))
    )
   )
  )

theorem farCovers_quarter2 :
    GridBox.covers farTest 62
      [(12, 129), (92, 161), (24, 92), (12, 129)] = true :=
  (covers_of_halves 61 (by decide +kernel)
   (covers_of_halves 60 (by decide +kernel)
    (covers_of_halves 59 (by decide +kernel)
     (covers_of_halves 58 (by decide +kernel)
      (covers_of_recorded (packWords 256
        [0x608028a00a28228a08a282080a228882a02288188620a2288808a202888a2200,
         0x2a08680a28520806221828628200a2806411860868014461821])
        (by decide +kernel))
      (covers_of_halves 57 (by decide +kernel)
       (covers_of_recorded (packWords 256
         [0x62288020518606180281604542188186200a00a22288828a0a28088a22882200,
          0x28a206180a2818862008a22881860288])
         (by decide +kernel))
       (covers_of_recorded (packWords 256
         [0x2082a208a882018606180508618186020921828a01860921802188a061880800,
          0x286010518a061480406490412860a8058600144628288161800055400a8a022a,
          0x14444a18])
         (by decide +kernel))
      )
     )
     (covers_of_recorded (packWords 256
       [0xa2828a0a2800a282888a22028a228800a22a08a20a028a20288a2280a28800,
        0x28a0a8282a0a02a20a0a828])
       (by decide +kernel))
    )
    (covers_of_halves 59 (by decide +kernel)
     (covers_of_halves 58 (by decide +kernel)
      (covers_of_recorded (packWords 256
        [0xa2180288245085120641092184816040a2802a0a28808a0a2288148862022800,
         0x2a08a820a822a080a29082a085120289820])
        (by decide +kernel))
      (covers_of_halves 57 (by decide +kernel)
       (covers_of_halves 56 (by decide +kernel)
        (covers_of_recorded (packWords 256
          [0x82486008a8a0288a0618020a2248288920186061028248920922480618160080,
           0x28a80a28])
          (by decide +kernel))
        (covers_of_recorded (packWords 256
          [0x2444a414042a0a0a124054150100a1244111288464106110415104451841100,
           0x2a80a42424900a424244410a82609024a4054040a8282490924])
          (by decide +kernel))
       )
       (covers_of_recorded (packWords 256
         [0x2a20a80a8a0a2802a82800a82a02a0a800])
         (by decide +kernel))
      )
     )
     (covers_of_recorded (packWords 256
       [0xa28a00a2828a80a2a00a2a02a0028a0aa022a0800a882a0288a82820a288800,
        0x28a28])
       (by decide +kernel))
    )
   )
   (covers_of_halves 60 (by decide +kernel)
    (covers_of_halves 59 (by decide +kernel)
     (covers_of_halves 58 (by decide +kernel)
      (covers_of_recorded (packWords 256
        [0x28a20a80a2a220a80282a0a8092421a029208a18200a802a08a2882800])
        (by decide +kernel))
      (covers_of_halves 57 (by decide +kernel)
       (covers_of_recorded (packWords 256
         [0x60a80059049219005904000a28828a8202a08a22881892020a82288892280800,
          0x826000a2828a06424900a260a800092424902a0a80924015102640a09240a822,
          0x28a0a8144289])
         (by decide +kernel))
       (covers_of_recorded (packWords 256
         [0x28a82a00a2a0a800])
         (by decide +kernel))
      )
     )
     (covers_of_recorded (packWords 256
       [0x28a2a0a802a2800a2a820a800])
       (by decide +kernel))
    )
    (covers_of_halves 59 (by decide +kernel)
     (covers_of_halves 58 (by decide +kernel)
      (covers_of_recorded (packWords 256
        [0x28a80a822a082a2a200a0aa02a08a42092144802800])
        (by decide +kernel))
      (covers_of_recorded (packWords 256
        [0xa28a02a40a409240290a2440a41244042a20a82249400a24290244910144000,
         0x2a0aa0a00a82a02aa00aa002a0a28a802a0a1424400a2a8280a2249400])
        (by decide +kernel))
     )
     (covers_of_recorded (packWords 256
       [0x28a828a82a000aa0a8800])
       (by decide +kernel))
    )
   )
  )

theorem farCovers_quarter3 :
    GridBox.covers farTest 62
      [(12, 129), (92, 161), (92, 161), (12, 129)] = true :=
  (covers_of_halves 61 (by decide +kernel)
   (covers_of_halves 60 (by decide +kernel)
    (covers_of_halves 59 (by decide +kernel)
     (covers_of_halves 58 (by decide +kernel)
      (covers_of_halves 57 (by decide +kernel)
       (covers_of_recorded (packWords 256
         [0x28a2a02a8020a282a02288606180a18818860080a2288288a2a02200])
         (by decide +kernel))
       (covers_of_recorded (packWords 256
         [0x58001456404400a282a08a82028a8a008aa020a2818601860422862062180800,
          0xa824442a0a1814402a0a1810a28858000a45028a042a180a102a280a1840a882,
          0x28a0a280])
         (by decide +kernel))
      )
      (covers_of_recorded (packWords 256
        [0x2a88a00aa2800aa02a800])
        (by decide +kernel))
     )
     (covers_of_recorded (packWords 256
       [0x2aa22802a8802a880aa000])
       (by decide +kernel))
    )
    (covers_of_halves 59 (by decide +kernel)
     (covers_of_recorded (packWords 256
       [0x249009114110a520289024a4046441000a228aa0082a08a2828920a224802000,
        0xa82a802a0a802a0a0a82a0a24402a0a28524000a28a49002a2920029240a28,
        0x28aa202a8])
       (by decide +kernel))
     (covers_of_recorded (packWords 256
       [0x2a82a028a8a00a2a2000])
       (by decide +kernel))
    )
   )
   (covers_of_halves 60 (by decide +kernel)
    (covers_of_halves 59 (by decide +kernel)
     (covers_of_recorded (packWords 256
       [0x240a8292094009124411286406410400a828a20288aa020a8228a20921808000,
        0xa8a000a28a8028a2a002a20a22a4900a98000a82a02a0a2440a82a14002a0a44,
        0x2a0a80a2a28028])
       (by decide +kernel))
     (covers_of_recorded (packWords 256
       [0x2a2a80aa000])
       (by decide +kernel))
    )
    (covers_of_recorded (packWords 256
      [0xa82a802a0a28aa8000a82a2a8002a0a82a0a400aa028a40289091091100000,
       0x2a28aa8000a82aa8002a0a28a8])
      (by decide +kernel))
   )
  )

/-- The plane off the ellipsoid. -/
theorem farCheck_planeCertificate : planeCertificate.farCheck program = true := by
  simp only [PlaneCertificate.farCheck, Bool.and_eq_true]
  refine ⟨by decide +kernel, ?_⟩
  exact covers_of_halves 63 (by decide +kernel)
    (covers_of_halves 62 (by decide +kernel) farCovers_quarter0 farCovers_quarter1)
    (covers_of_halves 62 (by decide +kernel) farCovers_quarter2 farCovers_quarter3)

end VolumeConjecture.ModularityAux.SevenSeven
