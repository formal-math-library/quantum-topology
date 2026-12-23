/-
The symmetries of the values at the vertices of a frame.
-/
import Canon.Lemmas.TensorCat.Shadow.ChainSymmetry
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Contraction.Relist

/-!
# Symmetries of the pairing and of the 6j-symbol

The pairing of opposite germs is symmetric.  The normalised 6j-symbol is unchanged when the three
outer nodes move on by one, and when the two last nodes change places with their vectors relisted.

## Main results

* `Geometry.SimplicialComplex.multiplicityPairing_symm`
* `Geometry.SimplicialComplex.normalisedSixJ_rotate`,
  `Geometry.SimplicialComplex.normalisedSixJ_mirror`
-/

open CategoryTheory MonoidalCategory TensorCat TensorCat.Shadow

noncomputable section

namespace Geometry.SimplicialComplex

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [Preadditive C] {k : Type w} [Field k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  {ι : Type*} {V : ι → C} {r : ι → k} {θ : 𝟭 C ≅ 𝟭 C}

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The pairing of opposite germs is symmetric. -/
theorem multiplicityPairing_symm (hθ : IsTwist θ) {x y z : ι × Bool}
    (f : multiplicitySpace V x y z) (g : multiplicitySpace V (negLeg z) (negLeg y) (negLeg x)) :
    multiplicityPairing k θ V g (recast V f) = multiplicityPairing k θ V f g := by
  simp only [multiplicityPairing_eq_pairVectors]
  refine congrArg (endScalar k) ?_
  rw [← pairVectors_tripleCap_symm hθ (legPairing θ V x) (legPairing θ V y) (legPairing θ V z) f g]
  obtain ⟨i, _ | _⟩ := x <;> obtain ⟨j, _ | _⟩ := y <;> obtain ⟨l, _ | _⟩ := z <;>
    simp only [turnCap_legPairing_false, turnCap_legPairing_true V hθ] <;>
    erw [recast_self] <;> rfl

variable [IsFusion k C] (hθ : IsRibbon θ) (h : ∀ i, θ.hom.app (V i) = r i ^ 2 • 𝟙 (V i))
  (hr : ∀ i, r i ≠ 0)

include hθ h hr

omit [IsFusion k C] in
/-- The transposition of the last two legs by the negative crossing. -/
theorem swapLast_eq_inv {x y z : ι × Bool} (f : multiplicitySpace V x y z) :
    swapLast k V r f =
      (r x.1 / (r z.1 * r y.1)) • (f ≫ legObj V x ◁ (β_ (legObj V z) (legObj V y)).inv) := by
  conv_rhs => rw [← swapLast_swapLast hθ h hr f]
  conv_rhs => rw [swapLast]
  have := hr x.1; have := hr y.1; have := hr z.1
  simp only [Linear.smul_comp, smul_smul, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
    Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id, Category.comp_id]
  rw [show r x.1 / (r z.1 * r y.1) * (r z.1 * r y.1 / r x.1) = 1 by field_simp, one_smul]

omit [IsFusion k C] in
/-- **The outer nodes moved on by one.** -/
theorem normalisedSixJ_rotate {a b c d e f : ι × Bool}
    (f₀ : multiplicitySpace V a b c) (f₁ : multiplicitySpace V (negLeg c) d e)
    (f₂ : multiplicitySpace V (negLeg e) f (negLeg a))
    (f₃ : multiplicitySpace V (negLeg f) (negLeg d) (negLeg b)) :
    normalisedSixJ k θ V (a := negLeg c) (b := d) (c := e) (d := f) (e := negLeg a) (f := b)
        f₁ f₂ (recast V f₀) (swapFirst k V r (swapLast k V r f₃)) =
      normalisedSixJ k θ V f₀ f₁ f₂ f₃ := by
  obtain ⟨g, hg⟩ : ∃ g, swapFirst k V r (swapLast k V r f₃) = g := ⟨_, rfl⟩
  have hf : f₃ = turn θ g ⊗≫ 𝟙 _ := by
    have e := swapLast_swapFirst hθ h hr g
    rw [← hg, swapFirst_swapFirst hθ h hr, swapLast_swapLast hθ h hr, hg] at e
    rw [e]
    monoidal
  have hrot := tetValue_rotate hθ.1 (cA := legPairing θ V a) (isBalancedCap_legPairing V hθ b)
    (legPairing θ V c) (legPairing θ V d) (legPairing θ V e) (legPairing θ V f) f₀ f₁ f₂ g
  rw [hg, normalisedSixJ_eq_pairVectors, normalisedSixJ_eq_pairVectors]
  refine congrArg (endScalar k) ?_
  rw [hf]
  obtain ⟨i, _ | _⟩ := a <;> obtain ⟨j, _ | _⟩ := c <;>
    simp only [turnCap_legPairing_false, turnCap_legPairing_true V hθ.1] at hrot <;>
    erw [recast_self] <;> exact hrot

/-- **The last two nodes exchanged**, all four relisted. -/
theorem normalisedSixJ_mirror {a b c d e f : ι × Bool}
    (f₀ : multiplicitySpace V a b c) (f₁ : multiplicitySpace V (negLeg c) d e)
    (f₂ : multiplicitySpace V (negLeg e) f (negLeg a))
    (f₃ : multiplicitySpace V (negLeg f) (negLeg d) (negLeg b)) :
    normalisedSixJ k θ V (a := b) (b := a) (c := c) (d := e) (e := d) (f := negLeg f)
        (swapFirst k V r f₀) (swapLast k V r f₁) (swapFirst k V r f₃)
        (recast V (swapFirst k V r f₂)) =
      normalisedSixJ k θ V f₀ f₁ f₂ f₃ := by
  obtain ⟨g, hg⟩ : ∃ g, swapFirst k V r f₂ = g := ⟨_, rfl⟩
  have hf : (turn θ g ⊗≫ 𝟙 _) ≫ legObj V (negLeg e) ◁ (β_ (legObj V (negLeg a)) (legObj V f)).hom =
      (r e.1 / (r a.1 * r f.1)) • f₂ := by
    have e' := swapLast_swapFirst hθ h hr g
    rw [← hg, swapFirst_swapFirst hθ h hr] at e'
    rw [← hg]
    conv_rhs => rw [← swapLast_swapLast hθ h hr f₂, swapLast]
    rw [smul_smul]
    have := hr a.1; have := hr e.1; have := hr f.1
    rw [show r e.1 / (r a.1 * r f.1) * (r (negLeg a).1 * r f.1 / r (negLeg e).1) = 1 by
      dsimp only; field_simp, one_smul, e']
    congr 1
    monoidal
  obtain ⟨i, hi⟩ : ∃ u : multiplicitySpace V b a c,
      f₀ ⊗≫ (β_ (legObj V a) (legObj V b)).hom ▷ legObj V c ⊗≫ 𝟙 _ = u := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ u : multiplicitySpace V (negLeg f) (negLeg d) (negLeg b) →
      multiplicitySpace V (negLeg d) (negLeg f) (negLeg b),
      (fun v => v ⊗≫ (β_ (legObj V (negLeg f)) (legObj V (negLeg d))).hom ▷ legObj V (negLeg b) ⊗≫
        𝟙 _) = u := ⟨_, rfl⟩
  have h₀ : swapFirst k V r f₀ = (r a.1 * r b.1 / r c.1) • i := by
    rw [← hi, swapFirst]; congr 1; monoidal
  have h₃ : swapFirst k V r f₃ = (r f.1 * r d.1 / r b.1) • j f₃ := by
    rw [← hj, swapFirst]; congr 1; monoidal
  rw [h₀, swapLast_eq_inv hθ h hr f₁, h₃, hg,
    (isLinearMap_normalisedSixJ_first (k := k) V θ _ _ _).map_smul,
    (isLinearMap_normalisedSixJ_second (k := k) V θ _ _ _).map_smul,
    (isLinearMap_normalisedSixJ_third (k := k) V θ _ _ _).map_smul]
  have hm : normalisedSixJ k θ V (a := b) (b := a) (c := c) (d := e) (e := d) (f := negLeg f)
        i (f₁ ≫ legObj V (negLeg c) ◁ (β_ (legObj V e) (legObj V d)).inv) (j f₃) (recast V g) =
      normalisedSixJ k θ V f₀ f₁ ((r e.1 / (r a.1 * r f.1)) • f₂) f₃ := by
    rw [← hf, ← hi, ← hj, normalisedSixJ_eq_pairVectors, normalisedSixJ_eq_pairVectors]
    refine congrArg (endScalar k) ?_
    have hmir := tetValue_mirror hθ.1 (legPairing θ V a) (legPairing θ V b) (legPairing θ V c)
      (legPairing θ V d) (legPairing θ V e) (cN := legPairing θ V f) (by
        obtain ⟨n, _ | _⟩ := f
        · exact (turnCap_legPairing_false (θ := θ) V n).symm ▸ isBalancedCap_legPairing V hθ (n, true)
        · exact (turnCap_legPairing_true V hθ.1 n).symm ▸ isBalancedCap_legPairing V hθ (n, false))
      f₀ f₁ g f₃
    obtain ⟨n, _ | _⟩ := f <;>
      simp only [turnCap_legPairing_false, turnCap_legPairing_true V hθ.1] at hmir <;>
      erw [recast_self] <;> exact hmir
  rw [hm, (isLinearMap_normalisedSixJ_third (k := k) V θ _ _ _).map_smul]
  simp only [smul_eq_mul, ← mul_assoc]
  have := hr a.1; have := hr b.1; have := hr c.1; have := hr d.1; have := hr e.1; have := hr f.1
  convert one_mul _ using 2
  field_simp

end Geometry.SimplicialComplex

end
