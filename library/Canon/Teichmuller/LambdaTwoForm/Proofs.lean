/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.LambdaChart
import Canon.Lemmas.FurtherTheorems.PennerBundle.SameOrientation
import Canon.Lemmas.FurtherNotions.WeilPetersson.ExchangeForm
import Canon.Lemmas.FurtherNotions.WeilPetersson.TorusForm
import Canon.Lemmas.Teichmuller.LambdaTwoForm.WeilPetersson
import Canon.Lemmas.Teichmuller.PantsSystemExists
import Canon.Teichmuller.LambdaTwoForm.Statements

/-!
# The Weil–Petersson form and the exchange matrix: proof

* `Teichmuller.weilPeterssonPullback_eq_lambdaTwoForm`: Penner's formula along every map that
  forgets the horocycles.
* `Teichmuller.positiveCharts_eq_of_subset`: an oriented atlas decides the orientation.
* `Teichmuller.exists_weilPeterssonPullback_eq_smul_lambdaTwoForm_proved`.
-/

universe u

open Topology

namespace Teichmuller

/-- **Penner's formula** along every map that forgets the horocycles in the coordinates
`exp (δ / 2)`: the sum `∑ dℓᵢ ∧ dτᵢ` is `-2` times the exchange two-form. -/
theorem weilPeterssonPullback_eq_lambdaTwoForm {S Sbar F E κ : Type*} [TopologicalSpace S]
    [TopologicalSpace Sbar] [Fintype F] [Fintype E] [DecidableEq E] [Fintype κ] {ι : S → Sbar}
    {g n : ℕ} (hS : Surface.IsPuncturedSurface ι g n) (T : Surface.IdealTriangulation S F E)
    {c : κ → C(Circle, S)} (hc : IsPantsSystem c) {aR aL : κ → C(Circle, S)}
    {τ : κ → FiniteAreaSpace S → ℝ}
    (hτ : ∀ i, IsOrientedTwistFunction ι T c i (aR i) (aL i) (τ i))
    {X : (E → ℝ) → FiniteAreaSpace S}
    (hX : ∀ x : DecoratedSpace ι,
      X (fun e => Real.exp (DecoratedSpace.signedLength x (T.edgeSet e) / 2)) = x.forget)
    (x : DecoratedSpace ι) :
    let y := fun e => Real.exp (DecoratedSpace.signedLength x (T.edgeSet e) / 2)
    (∀ i, DifferentiableAt ℝ (fun u => FiniteAreaSpace.lengthFunction (c i) (X u)) y ∧
        DifferentiableAt ℝ (fun u => twistLength (c i) (τ i) (X u)) y) ∧
      ∀ v w, weilPeterssonPullback c (fun i => twistLength (c i) (τ i)) X y v w =
        -2 * lambdaTwoForm T y v w := by
  intro y
  obtain ⟨X₀, hX₀, hform₀⟩ :=
    (FurtherTheory.exists_twistFunction_and_formula_of_pants hS T c hc).2.2.2 aR aL τ hτ
  obtain ⟨Y, hY, hform⟩ := exists_pullback_eq_lambdaTwoForm T c _ hX₀ hform₀
  obtain ⟨-, -, -, Ψ, hΨ⟩ := exists_homeomorph_lambdaLength (j := ι) hS T
  have hgerm : X =ᶠ[𝓝 y] Y := by
    have h : ∀ᶠ z in 𝓝 y, ∀ e, 0 < z e := Filter.eventually_all.2 fun e =>
      ((continuous_apply e).tendsto y).eventually_const_lt (Real.exp_pos _)
    filter_upwards [h] with z hz
    obtain ⟨x', rfl⟩ : ∃ x' : DecoratedSpace ι,
        (fun e => Real.exp (DecoratedSpace.signedLength x' (T.edgeSet e) / 2)) = z :=
      ⟨Ψ.symm fun e => ⟨z e, hz e⟩, funext fun e => by rw [← hΨ, Ψ.apply_symm_apply]⟩
    rw [hX, hY]
  refine ⟨fun i => ⟨?_, ?_⟩, fun v w => ?_⟩
  · exact (hgerm.fun_comp (FiniteAreaSpace.lengthFunction (c i))).differentiableAt_iff.2
      ((hform x).1 i).1
  · exact (hgerm.fun_comp (twistLength (c i) (τ i))).differentiableAt_iff.2 ((hform x).1 i).2
  · exact (_root_.FurtherTheory.weilPeterssonPullback_congr c _ hgerm v w).trans
      ((hform x).2 v w)

/-- Two ideal triangulations orient the surface alike if the charts of one oriented atlas are
positive for both. -/
theorem positiveCharts_eq_of_subset {S Sbar F E F' E' : Type*} [TopologicalSpace S]
    [TopologicalSpace Sbar] {ι : S → Sbar} {g n : ℕ} (hS : Surface.IsPuncturedSurface ι g n)
    (T : Surface.IdealTriangulation S F E) (T' : Surface.IdealTriangulation S F' E')
    {o : Set (OpenPartialHomeomorph S ℂ)} (ho : FurtherTheory.IsOrientedAtlas o)
    (hT : o ⊆ FurtherTheory.positiveCharts T) (hT' : o ⊆ FurtherTheory.positiveCharts T') :
    FurtherTheory.positiveCharts T' = FurtherTheory.positiveCharts T :=
  FurtherTheorems.PennerBundle.positiveCharts_eq_of_forall hS T T' fun e he e' he' x hx hx' => by
    obtain ⟨a, ha, hxa⟩ := ho.1 x
    exact FurtherTheorems.PennerBundle.isOrientationPreservingAt_change hx hxa
      ((FurtherTheory.isOrientedAtlas_positiveCharts hS T).2 e he a (hT ha) x ⟨hx, hxa⟩)
      ((FurtherTheory.isOrientedAtlas_positiveCharts hS T').2 a (hT' ha) e' he' x ⟨hxa, hx'⟩)

/-- Seed mutation in a numbering `σ` of the labels, when all are exchangeable. -/
theorem mutationAt_comp_equiv {K E : Type*} [Field K] [Fintype E] [DecidableEq E] {N : ℕ}
    (σ : Fin N ≃ E) {i : (Finset.univ : Finset (Fin N))} {e : E} (hi : σ i = e) (x : E → K)
    (B : Matrix E E ℤ) :
    Cluster.SkewSymmetrizableSeed.mutationAt i (x ∘ σ) (B.submatrix σ (σ ∘ Subtype.val)) =
      (Function.update x e
          ((∏ a, x a ^ (B a e).toNat + ∏ a, x a ^ (-B a e).toNat) / x e) ∘ σ,
        (Cluster.matrixMutation id B e).submatrix σ (σ ∘ Subtype.val)) := by
  subst hi
  refine Prod.ext (funext fun j => ?_) (Matrix.ext fun j l => ?_)
  · simp [Cluster.SkewSymmetrizableSeed.mutationAt, Function.update_apply,
      ← Equiv.prod_comp σ fun a => x a ^ _]
  · simp [Cluster.SkewSymmetrizableSeed.mutationAt, Cluster.matrixMutation]

attribute [local instance 10] CommCStarAlgebra.toNormedCommRing in
/-- **The Weil–Petersson form of a punctured-surface cluster algebra.**

Route: the constant is `4`. In lambda lengths the form is this multiple of the exchange two-form by
`FurtherNotions.WeilPetersson.isForm_lambdaTwoForm`. This rests on the form in the logarithms of lambda
lengths (`FurtherNotions.WeilPetersson.exists_dual_sideForm`), proved by Wolpert's duality: the two-form
pairs the twist along a closed geodesic with the derivative of its length
(`FurtherNotions.WeilPetersson.IsTwist.sideForm_eq_fderiv`). Two triangulations have one form because
for each of them Penner's formula
(`Teichmuller.FurtherTheory.exists_twistFunction_and_formula_of_pants`) gives `-1/2` times the same
`∑ dℓᵢ ∧ dτᵢ`, and the change of lambda lengths is differentiable
(`Teichmuller.exists_differentiableAt_changeTriangulation`). The flip is computed from Ptolemy's
relation, and the mutation of the matrix is that of the signed adjacency matrix. Departures: Fock
and Goncharov define the form as `d log` of a class in `K₂`, compute it in their Theorem 15.3 and
Corollary 15.2, and say without proof that it is the Weil–Petersson form; Gekhtman, Shapiro and
Vainshtein pass to Thurston's shear coordinates and quote Fock and Rosly. Neither is used here. -/
theorem exists_weilPeterssonPullback_eq_smul_lambdaTwoForm_proved :
    ∃ k : ℝ, k ≠ 0 ∧ ∀ (S Sbar : Type u) [TopologicalSpace S] [TopologicalSpace Sbar]
      (ι : S → Sbar) (g n : ℕ), Surface.IsPuncturedSurface ι g n → 1 ≤ n → 2 < 2 * g + n →
      ∀ o : Set (OpenPartialHomeomorph S ℂ), FurtherTheory.IsOrientedAtlas o →
      ∀ (F E : Type) [Fintype F] [Fintype E] [DecidableEq F] [DecidableEq E]
        (T : Surface.IdealTriangulation S F E), o ⊆ FurtherTheory.positiveCharts T →
        let lam : DecoratedSpace ι → E → ℝ := fun x e =>
          DecoratedSpace.pennerCoordinate x (T.edgeSet e)
        (∃ π : (E → ℝ) → FiniteAreaSpace S, (∀ x : DecoratedSpace ι, π (lam x) = x.forget) ∧
          ∀ x : DecoratedSpace ι, FurtherNotions.WeilPetersson.IsForm o π (lam x)
            fun v w => k * lambdaTwoForm T (lam x) v w) ∧
        (∀ (F' E' : Type) [Fintype F'] [Fintype E'] [DecidableEq E']
          (T' : Surface.IdealTriangulation S F' E'), o ⊆ FurtherTheory.positiveCharts T' →
          let lam' : DecoratedSpace ι → E' → ℝ := fun x e =>
            DecoratedSpace.pennerCoordinate x (T'.edgeSet e)
          ∃ Φ : (E → ℝ) → E' → ℝ, (∀ x, Φ (lam x) = lam' x) ∧ ∀ x,
            DifferentiableAt ℝ Φ (lam x) ∧ ∀ v w,
              pullbackTwoForm Φ (lambdaTwoForm T') (lam x) v w = lambdaTwoForm T (lam x) v w) ∧
        ∀ (T' : Surface.IdealTriangulation S F E) (f₁ f₂ : F) (k₁ k₂ : Fin 3),
          f₁ ≠ f₂ → T.IsDiagonalExchange T' f₁ k₁ f₂ k₂ →
          let lam' : DecoratedSpace ι → E → ℝ := fun x e =>
            DecoratedSpace.pennerCoordinate x (T'.edgeSet e)
          (∃ Φ : (E → ℝ) → E → ℝ, (∀ x, Φ (lam x) = lam' x) ∧ ∀ x,
            DifferentiableAt ℝ Φ (lam x) ∧ ∀ v w,
              pullbackTwoForm Φ (lambdaTwoForm T') (lam x) v w = lambdaTwoForm T (lam x) v w) ∧
          ((∀ f i, T.side f i ≠ T.side f (i + 1)) → (∀ f i, T'.side f i ≠ T'.side f (i + 1)) →
            ∀ (N : ℕ) (σ : Fin N ≃ E) (e₀ : (Finset.univ : Finset (Fin N))), σ e₀ = T.side f₁ k₁ →
              ∀ x, Cluster.SkewSymmetrizableSeed.mutationAt e₀ (lam x ∘ σ)
                  (T.skewAdjacency.submatrix σ (σ ∘ Subtype.val)) =
                (lam' x ∘ σ, T'.skewAdjacency.submatrix σ (σ ∘ Subtype.val))) := by
  refine ⟨4, four_ne_zero, fun S Sbar _ _ ι g n hS _ hgn o ho F E _ _ _ _ T hT => ?_⟩
  obtain ⟨X, hX⟩ := FurtherNotions.WeilPetersson.exists_forget (j := ι) hS T
  refine ⟨⟨X, hX, fun x => ?_⟩, fun F' E' _ _ _ T' hT' => ?_, fun T' f₁ f₂ k₁ k₂ hne hex => ?_⟩
  · obtain ⟨-, p, hp, ψ, hψ, hpT, h⟩ := FurtherNotions.WeilPetersson.isForm_lambdaTwoForm hS T one_pos
      (by simpa using hX) fun e => Real.exp_pos (x.signedLength (T.edgeSet e) / 2)
    exact ⟨ho, p, hp, ψ, hψ, fun e he => hpT e (hT he), h⟩
  · obtain ⟨m, c, hc⟩ := exists_isPantsSystem hS hgn
    obtain ⟨aR, aL, τ, h⟩ :=
      (FurtherTheory.exists_twistFunction_and_formula_of_pants hS T c hc).2.2.1
    obtain ⟨Y, hY⟩ := FurtherNotions.WeilPetersson.exists_forget (j := ι) hS T'
    obtain ⟨Φ, hΦ, hform⟩ := exists_change_lambdaTwoForm hS T T' (by norm_num) c _ hX hY
      (fun x => (weilPeterssonPullback_eq_lambdaTwoForm hS T hc h hX x).2)
      (weilPeterssonPullback_eq_lambdaTwoForm hS T' hc
        (by rwa [positiveCharts_eq_of_subset hS T T' ho hT hT']) hY)
    exact ⟨Φ, hΦ, fun x => ⟨(hform x).1, fun v w => (congrArg
      (lambdaTwoForm T' · _ _) (hΦ x)).trans ((hform x).2 v w)⟩⟩
  · obtain ⟨⟨Φ, hΦ, hform⟩, hmut⟩ := exists_flip_lambdaTwoForm hS T T' hne hex
    exact ⟨⟨Φ, hΦ, fun x => ⟨(hform x).1, fun v w => (congrArg
      (lambdaTwoForm T' · _ _) (hΦ x)).trans ((hform x).2 v w)⟩⟩, fun h h' N σ e₀ he x =>
        (mutationAt_comp_equiv σ he _ _).trans (Prod.ext (congrArg (· ∘ σ) ((hmut h h').2 x).symm)
          (congrArg (Matrix.submatrix · σ _) (hmut h h').1.symm))⟩

end Teichmuller
