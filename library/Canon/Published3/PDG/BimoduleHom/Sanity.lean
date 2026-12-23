/-
Tests of the hom functor of a p-DG bimodule.
-/
import Canon.Lemmas.Links3.PDG.BimoduleAlong
import Canon.Published3.PDG.BimoduleHom

/-!
# Tests of the hom functor of a p-DG bimodule

* The elements of degree zero and differential zero of `HOM_A(X, M)` are the morphisms.
* For the bimodule `A` along a morphism `φ : B → A` the hom functor is the restriction along `φ`.
-/

noncomputable section

open CategoryTheory MulOpposite

namespace Published3.PDG.BimoduleHomSanity

open _root_.PDG

universe u

variable {k : Type u} [CommRing k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A B : Alg k p δ}

/-- The elements of degree zero and differential zero are the morphisms `X → M`. -/
theorem mem_grading_zero_and_d_eq_zero_iff (X : Bimodule A B) (M : Mod A) (f : (X.hom M).carrier) :
    (f ∈ (X.hom M).grading 0 ∧ (X.hom M).d f = 0) ↔ ∃ g : X.toMod ⟶ M, g.toLinearMap = f.1 := by
  constructor
  · rintro ⟨h₀, h₁⟩
    refine ⟨⟨f.1, fun i x hx => ?_, fun x => ?_⟩, rfl⟩
    · have := h₀ i x hx
      rwa [add_zero] at this
    · exact (sub_eq_zero.1 (LinearMap.congr_fun (congrArg Subtype.val h₁) x)).symm
  · rintro ⟨g, hg⟩
    refine ⟨fun i x hx => ?_, Subtype.ext <| LinearMap.ext fun x => ?_⟩
    · show f.1 x ∈ M.grading (i + 0)
      rw [add_zero, ← hg]
      exact g.map_mem i x hx
    · show M.d (f.1 x) - f.1 (X.d x) = 0
      rw [← hg, g.map_d, sub_self]

/-- The hom functor of the bimodule `A` along `φ : B → A` is the restriction along `φ`. -/
theorem nonempty_homFunctor_along_iso (φ : AlgHom B A) (h : φ.toNonUnitalAlgHom 1 = 1) :
    Nonempty ((Bimodule.along φ h).homFunctor ≅ restrictMod φ) :=
  ⟨Bimodule.homFunctorAlongIso φ h⟩

end Published3.PDG.BimoduleHomSanity

end
