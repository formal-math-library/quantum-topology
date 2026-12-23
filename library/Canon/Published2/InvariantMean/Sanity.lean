/-
Tests for invariant means and amenable groups.
-/
import Canon.Lemmas.Links2.InvariantMean.Groups
import Canon.Published2.InvariantMean

/-!
# Tests for invariant means

Finite groups and commutative groups are amenable, subgroups, quotients and products of amenable
groups are amenable, and a free group with two free generators is not. On a finite group the
average of the values is the only invariant mean. A group is amenable exactly when it has an
invariant finitely additive probability, as in von Neumann's definition.
-/

namespace Published2.InvariantMeanSanity

open scoped ENNReal lp ComplexOrder Pointwise

variable {Γ Δ : Type*} [Group Γ] [Group Δ]

/-! ### Values between bounds -/

/-- Property. The mean of a real function with values between `a` and `b` lies between `a` and
`b`. -/
theorem mem_Icc {m : ℓ^∞(Γ, ℂ) →ₗ[ℂ] ℂ} (hm : IsInvariantMean m) {f : ℓ^∞(Γ, ℂ)} {a b : ℝ}
    (hf : ∀ x, (a : ℂ) ≤ f x ∧ f x ≤ b) : (a : ℂ) ≤ m f ∧ m f ≤ b :=
  hm.mem_Icc hf

/-- Property. The mean of a bounded function is at most its supremum norm. -/
theorem norm_map_le {m : ℓ^∞(Γ, ℂ) →ₗ[ℂ] ℂ} (hm : IsInvariantMean m) (f : ℓ^∞(Γ, ℂ)) :
    ‖m f‖ ≤ ‖f‖ :=
  hm.norm_map_le f

/-! ### Finite groups -/

/-- The average of the values of a function on a finite set. -/
noncomputable def average (α : Type*) [Fintype α] : ℓ^∞(α, ℂ) →ₗ[ℂ] ℂ where
  toFun f := (∑ x, f x) / Fintype.card α
  map_add' f g := by
    change (∑ x, (f x + g x)) / _ = _
    rw [Finset.sum_add_distrib, add_div]
  map_smul' c f := by
    change (∑ x, c * f x) / _ = c * _
    rw [← Finset.mul_sum, mul_div_assoc]

/-- Example. On a finite group the average of the values is an invariant mean. -/
theorem isInvariantMean_average [Fintype Γ] : IsInvariantMean (average Γ) where
  nonneg f hf := by
    change 0 ≤ (∑ x, f x) / (Fintype.card Γ : ℂ)
    rw [div_eq_mul_inv, ← Complex.ofReal_natCast, ← Complex.ofReal_inv]
    exact mul_nonneg (Finset.sum_nonneg fun x _ => hf x)
      (Complex.zero_le_real.2 (inv_nonneg.2 (Nat.cast_nonneg _)))
  map_one := by
    change (∑ _ : Γ, (1 : ℂ)) / (Fintype.card Γ : ℂ) = 1
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact div_self (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  map_translate g f f' h := by
    change (∑ x, f' x) / _ = (∑ x, f x) / _
    simp only [h]
    rw [(Group.mulLeft_bijective g).sum_comp fun x => f x]

/-- Value. On a finite group the average of the values is the only invariant mean. -/
theorem eq_average [Fintype Γ] {m : ℓ^∞(Γ, ℂ) →ₗ[ℂ] ℂ} (hm : IsInvariantMean m) :
    m = average Γ := by
  ext f
  have h1 : ∑ g : Γ, pullback (fun x => g * x) f = (∑ x, f x) • (1 : ℓ^∞(Γ, ℂ)) := by
    ext x
    rw [lp.coeFn_sum, Finset.sum_apply]
    change ∑ g : Γ, f (g * x) = (∑ x, f x) * 1
    rw [mul_one, (Group.mulRight_bijective x).sum_comp fun x => f x]
  have h2 := congrArg m h1
  rw [map_sum, map_smul, hm.map_one, smul_eq_mul, mul_one,
    Finset.sum_congr rfl fun g _ => hm.map_translate g f _ fun x => rfl, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at h2
  change m f = (∑ x, f x) / _
  rw [← h2, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]

/-- Example. Finite groups are amenable. -/
theorem isAmenable_of_finite [Finite Γ] : IsAmenable Γ := by
  have := Fintype.ofFinite Γ
  exact ⟨_, isInvariantMean_average⟩

/-! ### Commutative groups -/

/-- Example. Commutative groups are amenable, such as the infinite cyclic group. -/
theorem isAmenable_of_commGroup {A : Type*} [CommGroup A] : IsAmenable A :=
  Published2.isAmenable_of_commGroup

/-! ### Subgroups, quotients and products -/

/-- Property. Quotients of amenable groups are amenable. -/
theorem isAmenable_of_surjective (hΓ : IsAmenable Γ) (φ : Γ →* Δ) (hφ : Function.Surjective φ) :
    IsAmenable Δ :=
  hΓ.of_surjective φ hφ

/-- Property. Subgroups of amenable groups are amenable. -/
theorem isAmenable_of_injective (hΓ : IsAmenable Γ) (φ : Δ →* Γ) (hφ : Function.Injective φ) :
    IsAmenable Δ :=
  hΓ.of_injective φ hφ

/-- Property. Products of amenable groups are amenable. -/
theorem isAmenable_prod (hΓ : IsAmenable Γ) (hΔ : IsAmenable Δ) : IsAmenable (Γ × Δ) :=
  hΓ.prod hΔ

/-! ### Free groups -/

/-- Non-example. A free group with two free generators is not amenable. -/
theorem not_isAmenable_freeGroup {α : Type*} [Nontrivial α] : ¬ IsAmenable (FreeGroup α) :=
  Published2.not_isAmenable_freeGroup

/-! ### Finitely additive measures -/

/-- Property. A group is amenable exactly when it has a finitely additive probability measure,
defined on all its subsets, that is invariant under left multiplication. -/
theorem isAmenable_iff_exists_measure : IsAmenable Γ ↔ ∃ μ : Set Γ → ℝ≥0∞, μ Set.univ = 1 ∧
    (∀ S T, Disjoint S T → μ (S ∪ T) = μ S + μ T) ∧ ∀ (g : Γ) (S : Set Γ), μ (g • S) = μ S :=
  Published2.isAmenable_iff_exists_measure

end Published2.InvariantMeanSanity
