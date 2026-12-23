import Canon.Lemmas.Lyubashenko.DegreeScalars
import Canon.Lemmas.Lyubashenko.GradedOperatorsThree
import Canon.TensorCat.CoendTwist
import Canon.TensorCat.Ribbon

/-!
# Tests for `TensorCat.IsCoendTwist`

* Existence and uniqueness on a coend, the identity for `θ = 1`, composition, and invertibility.
* Example: for graded vector spaces of `ℤ/3` over `ℤ/7` with braiding `2 ^ (x y)` the operator
  multiplies `e_g` by `2 ^ (g²)`; an automorphism with any scalars in the degrees multiplies `e_g`
  by the scalar of `g`, not by that of the dual degree.
* Non-examples: neither the identity nor the inverse operator is induced by that twist.
-/

noncomputable section

open CategoryTheory MonoidalCategory groupCohomology
open groupCohomology.mulAbelianCocycles₃ (toCocycle)

universe v u

namespace TensorCat.CoendTwistTest

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [LeftRigidCategory C]
  {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}

/-- On a coend every automorphism of the identity functor induces exactly one endomorphism. -/
theorem existsUnique_isCoendTwist (hF : IsDualCoend (𝟭 C) F i) (θ : 𝟭 C ≅ 𝟭 C) :
    ∃! T : F ⟶ F, IsCoendTwist θ hF T := by
  refine hF.2 (fun X => ((θ.hom.app X : X ⟶ X) ▷ (ᘁX : C)) ≫ i X) fun A B f => ?_
  have h := hF.1 f
  simp only [Functor.id_map] at h ⊢
  have hn : f ≫ (θ.hom.app B : B ⟶ B) = (θ.hom.app A : A ⟶ A) ≫ f := θ.hom.naturality f
  rw [← comp_whiskerRight_assoc, hn, comp_whiskerRight_assoc, h, whisker_exchange_assoc]
  rfl

/-- The trivial twist induces the identity. -/
theorem isCoendTwist_id (hF : IsDualCoend (𝟭 C) F i) :
    IsCoendTwist (Iso.refl (𝟭 C)) hF (𝟙 F) := fun X => by simp

/-- Induced endomorphisms compose. -/
theorem isCoendTwist_comp {hF : IsDualCoend (𝟭 C) F i} {θ θ' : 𝟭 C ≅ 𝟭 C} {T T' : F ⟶ F}
    (h : IsCoendTwist θ hF T) (h' : IsCoendTwist θ' hF T') :
    IsCoendTwist (θ ≪≫ θ') hF (T ≫ T') := fun X => by
  rw [reassoc_of% h X, h' X, Iso.trans_hom, NatTrans.comp_app]
  simp

/-- The endomorphism induced by `θ⁻¹` is inverse to that induced by `θ`. -/
theorem comp_eq_id (hF : IsDualCoend (𝟭 C) F i) {θ : 𝟭 C ≅ 𝟭 C} {T T' : F ⟶ F}
    (h : IsCoendTwist θ hF T) (h' : IsCoendTwist θ.symm hF T') : T ≫ T' = 𝟙 F := by
  have h'' := isCoendTwist_comp h h'
  rw [Iso.self_symm_id] at h''
  exact (existsUnique_isCoendTwist hF _).unique h'' (isCoendTwist_id hF)

end General

open Lyubashenko.Graded VecG

attribute [local instance] Pointed.fact_prime_seven

/-- Example: the operator of the modular category of `ℤ/3`. -/
theorem isCoendTwist_three :
    IsCoendTwist (twist cyclicThree) isDualCoend_coendObj (coendTwist cyclicThree) :=
  fun L => coendι_comp_coendTwist cyclicThree L

/-- Value: `e_1` is multiplied by `2`, not by `4` or `1`. -/
theorem mat_eq_two {T : threeCoend ⟶ threeCoend}
    (h : IsCoendTwist (twist cyclicThree) isDualCoend_coendObj T) :
    mat T (Multiplicative.ofAdd (1 : ZMod 3)) (Multiplicative.ofAdd (1 : ZMod 3)) = 2 := by
  rw [(existsUnique_isCoendTwist isDualCoend_coendObj (twist cyclicThree)).unique h
    isCoendTwist_three, ← coendTwistIso_hom]
  exact (mat_coendTwistIso cyclicThree _ _).trans (by decide)

/-- Value: the automorphism of the identity functor that multiplies degree `g` by `s g` induces
the operator that multiplies `e_g` by `s g`; the scalar of the dual degree plays no part. -/
theorem mat_degreeAut (s : Multiplicative (ZMod 3) → (ZMod 7)ˣ) {T : threeCoend ⟶ threeCoend}
    (h : IsCoendTwist (degreeAut (toCocycle cyclicThree) s) isDualCoend_coendObj T)
    (g : Multiplicative (ZMod 3)) : mat T g g = (s g : ZMod 7) := by
  rw [(existsUnique_isCoendTwist isDualCoend_coendObj _).unique h
    fun L => coendι_comp_coendDegreeIso cyclicThree s L]
  exact if_pos rfl

/-- Non-example: the identity is not induced by a non-trivial twist. -/
theorem not_isCoendTwist_id : ¬ IsCoendTwist (twist cyclicThree) isDualCoend_coendObj (𝟙 threeCoend) := by
  intro h
  have h1 := mat_eq_two h
  change (1 : ZMod 7) = 2 at h1
  exact absurd h1 (by decide)

/-- Non-example: the inverse operator is not induced by the twist. -/
theorem not_isCoendTwist_inv :
    ¬ IsCoendTwist (twist cyclicThree) isDualCoend_coendObj (coendTwistIso cyclicThree).inv := by
  intro h
  have h1 := mat_eq_two h
  rw [coendTwistIso, monoIso_inv] at h1
  revert h1
  decide

end TensorCat.CoendTwistTest

end
