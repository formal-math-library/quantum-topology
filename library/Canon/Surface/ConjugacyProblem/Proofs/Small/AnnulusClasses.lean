/-
The mapping classes of the closed annulus.
-/
import Canon.Lemmas.TopManifold.Corner
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.BandInterpolation
import Canon.Surface.ExtendedMappingClassGroup

/-!
# The mapping classes of the annulus

Up to an isotopy that may move the boundary, a homeomorphism of the closed annulus reverses or
keeps the circle and reverses or keeps the interval; twists do not matter.

Route: boundary invariance, then the interpolation of product structures of the annulus.

## Main definitions

* `NormalSurfaces.Conjugacy.annulusModel`: the four model homeomorphisms.

## Main results

* `NormalSurfaces.Conjugacy.exists_annulusModel_mk_eq`: every class is that of a model.
-/

open Homeomorph Set
open scoped unitInterval

namespace NormalSurfaces.Conjugacy

/-- The homeomorphism of the annulus that reverses the circle if `a` and the interval if `b`. -/
noncomputable def annulusModel (a b : Bool) : Circle × I ≃ₜ Circle × I :=
  (bif a then Homeomorph.inv Circle else Homeomorph.refl Circle).prodCongr
    (bif b then unitInterval.symmHomeomorph else Homeomorph.refl I)

/-- The values of a model homeomorphism. -/
theorem annulusModel_apply (a b : Bool) (q : Circle × I) :
    annulusModel a b q = (bif a then q.1⁻¹ else q.1, bif b then σ q.2 else q.2) := by
  cases a <;> cases b <;> rfl

/-- **The mapping classes of the annulus.**  A homeomorphism of the closed annulus is isotopic,
the boundary being allowed to move, to one of the four models. -/
theorem exists_annulusModel_mk_eq (k : Circle × I ≃ₜ Circle × I) :
    ∃ a b, MappingClassGroup.mk k = MappingClassGroup.mk (annulusModel a b) := by
  obtain ⟨a, b, Φ, h0, h1, hbij, -⟩ := Canon.exists_isotopy_annulus k (by
    have h := TopManifold.image_boundary (n := 2) k
    rwa [TopManifold.boundary_circle_prod_unitInterval] at h)
  refine ⟨!a, b, (mk_eq_mk_iff_isotopicThrough.2 (isotopicThrough_iff.2
    ⟨Φ, fun q => ?_, h1, fun t => ⟨(show Continuous (Equiv.ofBijective _ (hbij t)) from
      Φ.continuous.comp (Continuous.prodMk_right t)).homeoOfEquivCompactToT2,
      Subgroup.mem_top _, fun _ => rfl⟩⟩)).symm⟩
  rw [h0, annulusModel_apply]
  cases a <;> rfl

end NormalSurfaces.Conjugacy
