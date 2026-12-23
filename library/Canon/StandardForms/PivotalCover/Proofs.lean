import Canon.StandardForms.PivotalCover.Statements
import Canon.TensorCat.PivotalCover.Proofs

/-!
# Proof of the sphericality of the sphericalization
-/

universe w v u

namespace StandardForms.PivotalCover

open CategoryTheory MonoidalCategory TensorCat

/-- The pivotal cover of a fusion category with nonzero global dimension, in characteristic
different from `2`, is a spherical fusion category of twice the global dimension, with pivotal
structure `(X, f) ↦ f`; a simple object isomorphic to its double dual has exactly two lifts,
opposite to each other, and a simple object not isomorphic to it has none.

Route: the source states these properties without proof, for the sphericalization built from the
canonical isomorphism with the fourth dual (Etingof, Nikshych and Ostrik, Proposition 5.14, which
rests on their Theorem 2.6, here `TensorCat.nonempty_canonicalFourthDual`). Parts (1), (3), (5)
and the two lifts in (4) are `TensorCat.PivotalCover.dim_dual_proved`, whose `Route` names the
lemmas for the results that its proof uses; departure: there the cover is compared with the
category of objects with a balanced two-sided dual, not written as an equivariantization.
Part (2) is the definition of the pivotal structure of the cover,
`TensorCat.PivotalCover.Obj.pivotalIso_hom_val`. A lift of `X` is an isomorphism of `X` with its
double dual, so an object without such an isomorphism has none. -/
theorem sphericalization_spherical_proved (k : Type w) [Field k] [IsAlgClosed k] (h2 : (2 : k) ≠ 0)
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [RightRigidCategory C] [IsFusion k C] (hC : globalDim k C ≠ 0) :
    letI : PivotalCategoryB (TensorCat.PivotalCover k C).1 :=
      (TensorCat.PivotalCover k C).2.2.2.2.2.2
    IsFusion k (TensorCat.PivotalCover k C).1 ∧
      (∀ (X : C) (f : X ≅ ((Xᘁ : C)ᘁ : C))
          (hf : f.hom ≫ (f.homᘁ)ᘁ = (canonicalFourthDual k C X).hom),
        let Y : (TensorCat.PivotalCover k C).1 :=
          Sigma.mk (β := fun V : C => {ψ : V ≅ ((Vᘁ : C)ᘁ : C) //
            ψ.hom ≫ (ψ.homᘁ)ᘁ = (canonicalFourthDual k C V).hom}) X ⟨f, hf⟩
        (show {h : X ⟶ ((Xᘁ : C)ᘁ : C) // h ≫ (f.homᘁ)ᘁ = f.hom ≫ (hᘁ)ᘁ} from
          (PivotalCategoryB.pivotalIso Y).hom).1 = f.hom) ∧
      (IsSpherical (TensorCat.PivotalCover k C).1 ∧
        ∀ Y : (TensorCat.PivotalCover k C).1,
          PivotalCategoryB.dim Y = PivotalCategoryB.dim (Yᘁ)) ∧
      (∀ (X : C) [Simple X], Nonempty (X ≅ ((Xᘁ : C)ᘁ : C)) ∧
        (Nonempty (X ≅ ((Xᘁ : C)ᘁ : C)) →
          ∃ f f' : X ≅ ((Xᘁ : C)ᘁ : C), f'.hom = -f.hom ∧ f ≠ f' ∧
            ∀ φ : X ≅ ((Xᘁ : C)ᘁ : C),
              φ.hom ≫ (φ.homᘁ)ᘁ = (canonicalFourthDual k C X).hom ↔ φ = f ∨ φ = f') ∧
        (¬Nonempty (X ≅ ((Xᘁ : C)ᘁ : C)) →
          ¬∃ f : X ≅ ((Xᘁ : C)ᘁ : C),
            f.hom ≫ (f.homᘁ)ᘁ = (canonicalFourthDual k C X).hom)) ∧
      globalDim k (TensorCat.PivotalCover k C).1 = 2 * globalDim k C := by
  obtain ⟨hfus, hlift, hdim, hsph, hd⟩ := TensorCat.PivotalCover.dim_dual_proved k h2 (C := C) hC
  exact ⟨hfus, fun X f hf => TensorCat.PivotalCover.Obj.pivotalIso_hom_val _,
    ⟨hsph, fun Y => (hd Y).symm⟩,
    fun X _ => ⟨⟨(hlift X).choose⟩, fun _ => hlift X, fun hX ⟨f, _⟩ => hX ⟨f⟩⟩, hdim⟩

end StandardForms.PivotalCover
