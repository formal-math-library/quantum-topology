/-
Tests for KMS states.
-/
import Canon.Lemmas.Links2.CuntzAlgebra.KMS
import Canon.Published2.CuntzAlgebra.Sanity
import Canon.Published2.KMSState

/-!
# Tests for `Published2.IsKMSState`

* Example: the Cuntz algebra of two or more letters with the gauge action of weights `w` has exactly
  one KMS state at the inverse temperature `β` if the numbers `exp (-β w i)` add up to one, and none
  if they do not.
* Value: this state is `exp (-β w μ)` at `s μ * star (s μ)`, and `0` at `s μ * star (s ν)` for two
  different words.
* Degenerate case: for the trivial dynamics the KMS states are the tracial states.
* Property: a dynamics with a KMS state consists of automorphisms.
-/

namespace Published2.KMSStateSanity

open CuntzAlgebra
open scoped ComplexOrder InnerProductSpace lp

universe u

/-- Degenerate case. For the trivial dynamics the KMS states are the tracial states, at every
temperature. -/
theorem isKMSState_id_iff {A : Type*} [CStarAlgebra A] (β : ℝ) (φ : A →ₗ[ℂ] ℂ) :
    IsKMSState (fun _ => StarAlgHom.id ℂ A) β φ ↔
      CStarAlgebra.IsState φ ∧ ∀ a b, φ (a * b) = φ (b * a) := by
  refine ⟨fun h => ⟨h.isState, fun a b => ?_⟩, fun h => ⟨rfl, fun _ _ => rfl,
    fun _ => continuous_const, h.1, fun {b f} hf hb a => ?_⟩⟩
  · exact h.apply_mul (f := fun _ => b) (differentiable_const b) (fun _ => rfl) a
  · have h1 : f = fun _ => b := by
      refine AnalyticOnNhd.eq_of_frequently_eq (z₀ := 0) (fun z _ => hf.analyticAt z)
        (fun z _ => analyticAt_const) ?_
      have h7 : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℂ) + 1)) Filter.atTop
          (nhdsWithin 0 {0}ᶜ) :=
        tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
          Filter.Eventually.of_forall fun n => one_div_ne_zero (Nat.cast_add_one_ne_zero n)⟩
      refine h7.frequently (Filter.Eventually.of_forall fun n => ?_).frequently
      have h8 := hb (1 / ((n : ℝ) + 1))
      push_cast at h8
      exact h8
    rw [h1, h.2]

/-- Property. A dynamics with a KMS state consists of automorphisms. -/
theorem bijective_apply {A : Type*} [CStarAlgebra A] {α : ℝ → A →⋆ₐ[ℂ] A} {β : ℝ}
    {φ : A →ₗ[ℂ] ℂ} (h : IsKMSState α β φ) (t : ℝ) : Function.Bijective (α t) := by
  have h1 (s : ℝ) : Function.LeftInverse (α (-s)) (α s) := fun x => by
    rw [← StarAlgHom.comp_apply, ← h.map_add, neg_add_cancel, h.map_zero]
    rfl
  refine ⟨(h1 t).injective, Function.LeftInverse.surjective (g := α (-t)) ?_⟩
  simpa using h1 (-t)

variable {ι : Type u} [Fintype ι]

/-- The Cuntz algebra has a state, given by a basis vector of its representation on infinite
words. -/
theorem exists_isState [Nonempty ι] : ∃ ψ : CuntzAlgebra ι →ₗ[ℂ] ℂ, CStarAlgebra.IsState ψ := by
  let v : ℓ²(ℕ → ι, ℂ) := CuntzWords.Sanity.basis fun _ => Classical.arbitrary ι
  have hv : ⟪v, v⟫_ℂ = 1 :=
    (CuntzWords.Sanity.inner_basis _ _).trans (CuntzWords.Sanity.basis_apply_self _)
  refine ⟨{ toFun := fun x => ⟪v, CuntzAlgebraSanity.words ι x v⟫_ℂ
            map_add' := fun x y => by simp [inner_add_right]
            map_smul' := fun c x => by simp [inner_smul_right] }, ⟨fun a => ?_, ?_⟩⟩
  · change 0 ≤ ⟪v, CuntzAlgebraSanity.words ι (star a * a) v⟫_ℂ
    rw [map_mul, map_star, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
    exact Complex.nonneg_iff.2 ⟨inner_self_nonneg (𝕜 := ℂ), (inner_self_im (𝕜 := ℂ) _).symm⟩
  · change ⟪v, CuntzAlgebraSanity.words ι 1 v⟫_ℂ = 1
    rw [map_one]
    exact hv

/-- Example and non-example. The Cuntz algebra of two or more letters has a KMS state for the gauge
action with the weights `w` exactly when the numbers `exp (-β w i)` add up to one, and then only
one. -/
theorem existsUnique_isKMSState_iff [Nontrivial ι] (w : ι → ℝ) (β : ℝ) :
    (∃! φ, IsKMSState (gaugeAction w) β φ) ↔ ∑ i, Real.exp (-(β * w i)) = 1 := by
  classical
  refine ⟨fun ⟨φ, hφ, _⟩ => sum_exp_of_isKMSState hφ, fun h => ?_⟩
  obtain ⟨ψ, hψ⟩ := exists_isState (ι := ι)
  obtain ⟨φ, hφ, h1⟩ := exists_hasKMSValues h hψ
  refine ⟨φ, isKMSState_of_hasKMSValues hφ h1, fun ψ hψ => ?_⟩
  refine ext_of_monomial (continuous_of_isState hψ.isState) (continuous_of_isState hφ) fun μ ν => ?_
  rw [apply_monomial_of_isKMSState hψ, h1]

/-- Value. The KMS state at the product of a word and the adjoint of a word. -/
theorem isKMSState_apply [Nontrivial ι] [DecidableEq ι] {w : ι → ℝ} {β : ℝ}
    {φ : CuntzAlgebra ι →ₗ[ℂ] ℂ} (h : IsKMSState (gaugeAction w) β φ) (μ ν : List ι) :
    φ ((μ.map gen).prod * star (ν.map gen).prod) =
      if μ = ν then (Real.exp (-(β * (μ.map w).sum)) : ℂ) else 0 :=
  apply_monomial_of_isKMSState h μ ν

/-- Value. For `n` letters with the weight `1` the only temperature of a KMS state is given by
`β = log n`. -/
theorem exists_isKMSState_one_iff [Nontrivial ι] (β : ℝ) :
    (∃ φ, IsKMSState (gaugeAction fun _ : ι => 1) β φ) ↔ β = Real.log (Fintype.card ι) := by
  have h0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h1 : (∑ _i : ι, Real.exp (-(β * 1)) = 1) ↔ β = Real.log (Fintype.card ι) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Real.exp_neg,
      mul_inv_eq_one₀ (Real.exp_pos β).ne']
    exact ⟨fun h => by rw [h, Real.log_exp], fun h => by rw [h, Real.exp_log h0]⟩
  exact ⟨fun ⟨φ, hφ⟩ => h1.1 (sum_exp_of_isKMSState hφ), fun h =>
    ((existsUnique_isKMSState_iff _ β).2 (h1.2 h)).exists⟩

end Published2.KMSStateSanity
