/-
The cells of BrFus as cells of RigidBrTens.
-/
import Canon.BraidedDualizability.BrFus.Proofs.Closure.CompactProjective
import Canon.BraidedDualizability.BrFusAdjoints.Proofs.TwoMorphisms
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.TwoCells.LoopDetection

/-!
# The cells of BrFus are cells of RigidBrTens

Objects, 1-morphisms and 2-morphisms of `BrFus` are cp-rigid or have enough compact projectives,
so they are cells of `RigidBrTens`.

* `BraidedDualizability.FFT.two_of_isBrFus`: finite semisimple 2-morphisms are rigid.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Theorem 5.21.
-/

universe u v w w' u'

namespace BraidedDualizability.FFT

open CategoryTheory Bicategory HigherCat PrTensor Reading RigidField

variable {k : Type u} [Field k] {R R' : SubBrTens k} (hR : R.IsRigidBrTens) (hR' : R'.IsBrFus)

include hR hR'

/-- An object of `BrFus` is one of `RigidBrTens`. -/
theorem obj_of_isBrFus {X : BrTensCat k} (hX : R'.obj X) : R.obj X :=
  (hR.1 X).2 ((hR'.2.1 X).1 hX).1.2.1.1

/-- A 1-morphism of `BrFus` is one of `RigidBrTens`. -/
theorem one_of_isBrFus {X Y : BrTensCat k} {C : CentralAlg X Y} (hC : R'.one C) : R.one C :=
  (hR.2.1 (X := ⟨X, obj_of_isBrFus hR hR' (R'.obj_source hC)⟩)
    (Y := ⟨Y, obj_of_isBrFus hR hR' (R'.obj_target hC)⟩) C).2
      ((hR'.2.2.1 (X := ⟨X, R'.obj_source hC⟩) (Y := ⟨Y, R'.obj_target hC⟩) C).1 hC).1

/-- A 2-morphism of `BrFus` is one of `RigidBrTens`. -/
theorem two_of_isBrFus {X Y : BrTensCat k} {C D : CentralAlg X Y} {M : CenteredBimod C D}
    (hM : R'.two M) : R.two M := by
  refine (hR.2.2.1 (X := ⟨X, obj_of_isBrFus hR hR' (R'.obj_source (R'.one_source hM))⟩)
    (Y := ⟨Y, obj_of_isBrFus hR hR' (R'.obj_target (R'.one_source hM))⟩)
    (C := ⟨C, one_of_isBrFus hR hR' (R'.one_source hM)⟩)
    (D := ⟨D, one_of_isBrFus hR hR' (R'.one_target hM)⟩) M).2 ?_
  exact Closure.hasEnoughCompactProjectives_of_ind (Closure.exists_isIndFiniteSemisimple
    ((hR'.2.2.2.1 (X := ⟨X, R'.obj_source (R'.one_source hM)⟩)
      (Y := ⟨Y, R'.obj_target (R'.one_source hM)⟩) (C := ⟨C, R'.one_source hM⟩)
      (D := ⟨D, R'.one_target hM⟩) M).1 hM))

end BraidedDualizability.FFT
