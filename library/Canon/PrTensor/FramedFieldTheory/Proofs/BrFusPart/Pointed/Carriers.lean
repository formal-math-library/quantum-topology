/-
Carriers of the cells of the braided fusion categories.
-/
import Canon.BraidedDualizability.CentralAdjunction.Proofs.Membership
import Canon.PrTensor.FramedFieldTheory.Proofs.BrFusPart.Pointed.Laws
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Pointed.AdjointCarriers

/-!
# `BrFus` is closed under carriers

The tensor category with the opposite multiplication of a multifusion category is multifusion, and
a category linearly equivalent to a multifusion one is finite semisimple. So `BrFus` is closed
under points, opposites and carriers, and the adjoints of pointed 1-morphisms stay inside it.

* `BraidedDualizability.FFT.carrierClosed_of_isBrFus`: the closure.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Theorem 5.21.
-/

noncomputable section

universe v u w w' u'

open CategoryTheory Bicategory HigherCat HigherCat.NUpleSimplicialSpace PrTensor

namespace BraidedDualizability.FFT

open Reading LevelOne RigidField

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {B : Type u'} [Bicategory.{w, w'} B]
  {C₀ : Comparison P.complete B} {R : SubBrTens k} (hR : R.IsBrFus)

include hR

/-- `BrFus` is closed under carriers. -/
theorem carrierClosed_of_isBrFus : CarrierClosed P C₀ R where
  point := isOneIn_pointLabel hR
  opposite {i j D G} hi hD h := by
    refine (hR.2.2.1 (X := ⟨_, R.obj_target hD⟩) (Y := ⟨_, hi⟩) _).2 ?_
    change IsPrMultifusion k ((oneLabels P).label C₀ G).1.toTensCat.carrier
    rw [h]
    exact (hR.2.2.1 (X := ⟨_, R.obj_target hD⟩) (Y := ⟨_, R.obj_vect⟩) _).1
      (one_mop hR (X := ⟨_, R.obj_vect⟩) (Y := ⟨_, R.obj_target hD⟩) ⟨_, hD⟩)
  two {i j f g h} hf hg hh M E _ hE := by
    have := hE.1
    have := hE.2.1
    exact (two_iff_isFiniteSemisimple hR hf hg M.1).2
      (isFiniteSemisimple_of_isEquivalence E
        (Closure.isFiniteSemisimple_of_isPrMultifusion ((oneLabels P).label C₀ h).1.toTensCat
          (isPrMultifusion_of_isOneIn hR hh)))

end BraidedDualizability.FFT

end
