import Canon.Other.Proofs.Lemmas.QuantumInvariant.TwistMonodromy.TorusLadder
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The invariant plane of a pair of the punctured torus

Let `A` be a primitive `2r`-th root of unity, `r ≥ 9` odd, and let a pair satisfy the relations of
the punctured torus with the loop round the puncture acting by the scalar of the colour `r - 5`,
the first element without the eigenvalue `-2`. An eigenvector of the first element with the
eigenvalue `A³ + A⁻³` then spans, with one more vector, a plane on which the pair is the block
`blockFirst A`, `blockSecond A ε`.

## Main results

* `Canon.TwistMonodromy.exists_torusBlock`: the plane;
* `Canon.TwistMonodromy.IsTorusPair.symm`: the pair in the other order, at `A⁻¹`.
-/

noncomputable section

open Matrix Function

namespace Canon.TwistMonodromy

section Symmetry

variable {B : Type*} [Ring B] [Algebra ℂ B] {A : ℂˣ} {e : ℂ} {x y : B}

/-- At the inverse parameter the bracket takes its arguments in the other order. -/
theorem torusBracket_inv (A : ℂˣ) (x y : B) : torusBracket A⁻¹ x y = torusBracket A y x := by
  simp only [torusBracket, inv_inv, ← neg_sub ((A : ℂ) ^ 2) _, inv_neg]
  module

/-- The twists at the inverse parameter are the twists in the other order. -/
theorem turn_inv_swap (A : ℂˣ) (p : B × B) :
    turnFirst A⁻¹ p.swap = (turnSecond A p).swap ∧
      turnSecond A⁻¹ p.swap = (turnFirst A p).swap := by
  simp [turnFirst, turnSecond, torusBracket_inv, Prod.swap]

/-- The pair in the other order satisfies the relations at the inverse parameter. -/
theorem IsTorusPair.symm (h : IsTorusPair A e x y) (hD : labelBracket A 1 ≠ 0) :
    IsTorusPair A⁻¹ e y x where
  bracket_second := by rw [torusBracket_inv, torusBracket_inv]; exact h.bracket_first
  bracket_first := by rw [torusBracket_inv, torusBracket_inv]; exact h.bracket_second
  boundary_eq := by
    set d := torusBracket A x y with hd
    have e1 := congrArg (· * d) (smul_torusBracket hD x y)
    simp only [sub_mul, smul_mul_assoc, ← hd] at e1
    rw [← h.boundary_eq, torusBoundary, torusBoundary, torusBracket_inv, ← hd, labelBracket_one]
      at *
    simp only [inv_inv, Units.val_inv_eq_inv_val, inv_pow, sq d] at e1 ⊢
    linear_combination (norm := module) -e1

end Symmetry

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {A : ℂˣ} {m : ℕ}

/-- The bracket of a label between minus and plus the order does not vanish. -/
theorem labelBracket_ne_zero {r : ℕ} (hq : IsPrimitiveRoot ((A : ℂ) ^ 2) r) (hr : Odd r) {k : ℤ}
    (hk : k ≠ 0) (h1 : -(r : ℤ) < k) (h2 : k < r) : labelBracket A k ≠ 0 := fun h => by
  have hq0 : (A : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 A.ne_zero
  have h' : ((A : ℂ) ^ 2) ^ (k + k) = 1 := by
    rw [zpow_add₀ hq0]
    nth_rw 1 [sub_eq_zero.1 h]
    rw [zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ hq0)]
  obtain ⟨c, hc⟩ := (hq.zpow_eq_one_iff_dvd _).1 h'
  obtain ⟨t, rfl⟩ := hr
  have hlt : c < 2 := by
    by_contra! hh
    nlinarith
  have hgt : -2 < c := by
    by_contra! hh
    nlinarith
  interval_cases c <;> omega

/-- No eigenvector of the first element lies at a label below `m + 1`, where `r = 2m + 5`. -/
theorem IsTorusPair.eq_zero_of_lt {a b : Module.End ℂ V}
    (h : IsTorusPair A (-(((A : ℂ) ^ 2) ^ 4 + (((A : ℂ) ^ 2) ^ 4)⁻¹)) a b)
    (hq : IsPrimitiveRoot ((A : ℂ) ^ 2) (2 * m + 5))
    (h2 : ∀ u, a u = (-2 : ℂ) • u → u = 0) :
    ∀ k : ℕ, k ≤ m → ∀ v : V, a v = labelEigenvalue A k • v → v = 0 := by
  intro k
  induction k with
  | zero =>
    intro _ v hv
    exact h2 v (by rw [hv]; norm_num [labelEigenvalue])
  | succ k ih =>
    intro hk v hv
    have hodd : Odd (2 * m + 5) := ⟨m + 2, by ring⟩
    have hb : ∀ i : ℤ, 0 < i → i ≤ m + 1 → labelBracket A i * labelBracket A 1 ≠ 0 := fun i hi h3 =>
      mul_ne_zero (labelBracket_ne_zero hq hodd hi.ne' (by push_cast; omega) (by push_cast; omega))
        (labelBracket_ne_zero hq hodd one_ne_zero (by push_cast; omega) (by push_cast; omega))
    have hW : labelStep A a b (-((k + 1 : ℕ) : ℤ)) v = 0 := ih (by omega) _ <| by
      simpa using h.apply_labelStep_neg (right_ne_zero_of_mul (hb 1 one_pos (by omega))) hv
    refine (smul_eq_zero.1 (h.smul_eq_zero_of_step_neg rfl (by
      rintro i (rfl | rfl) <;> apply hb <;> push_cast <;> omega) hv hW)).resolve_left fun h0 => ?_
    set q : ℂ := (A : ℂ) ^ 2
    have hq0 : q ≠ 0 := pow_ne_zero 2 A.ne_zero
    have hX := zpow_ne_zero (2 * ((k + 1 : ℕ) : ℤ) - 1) hq0
    rw [zpow_neg, sub_eq_zero] at h0
    field_simp at h0
    have hfac : (q ^ (2 * ((k + 1 : ℕ) : ℤ) - 1) - q ^ 4) *
        (q ^ (2 * ((k + 1 : ℕ) : ℤ) - 1) * q ^ 4 - 1) = 0 := by linear_combination h0
    rw [show 2 * ((k + 1 : ℕ) : ℤ) - 1 = ((2 * k + 1 : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast, ← pow_add] at hfac
    rcases mul_eq_zero.1 hfac with h' | h'
    · have := hq.pow_inj (by omega) (by omega) (sub_eq_zero.1 h')
      omega
    · have := Nat.le_of_dvd (by omega) ((hq.pow_eq_one_iff_dvd _).1 (sub_eq_zero.1 h'))
      omega

/-- An eigenvector with the eigenvalue `A³ + A⁻³` of the first element of a pair at the colour
`r - 5`, the first element without the eigenvalue `-2`, gives an invariant plane on which the pair
is a block. -/
theorem exists_torusBlock {r : ℕ} (hr : 9 ≤ r) (hodd : Odd r) (hA : IsPrimitiveRoot A (2 * r))
    {a b : Module.End ℂ V}
    (h : IsTorusPair A (-(((A : ℂ) ^ 2) ^ 4 + (((A : ℂ) ^ 2) ^ 4)⁻¹)) a b)
    (h2 : ∀ u, a u = (-2 : ℂ) • u → u = 0) {v : V} (hv0 : v ≠ 0)
    (hv : a v = ((A : ℂ) ^ 3 + (↑A⁻¹ : ℂ) ^ 3) • v) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ ∃ f : (Fin 2 → ℂ) →ₗ[ℂ] V, Injective f ∧
      a ∘ₗ f = f ∘ₗ toLin' (blockFirst A) ∧ b ∘ₗ f = f ∘ₗ toLin' (blockSecond A ε) := by
  obtain ⟨m, rfl⟩ : ∃ m, r = 2 * m + 5 := by
    obtain ⟨t, rfl⟩ := hodd
    exact ⟨t - 2, by omega⟩
  have hA' : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 5)) := IsPrimitiveRoot.coe_units_iff.2 hA
  have hq : IsPrimitiveRoot ((A : ℂ) ^ 2) (2 * m + 5) := hA'.pow (by omega) rfl
  have hodd' : Odd (2 * m + 5) := ⟨m + 2, by ring⟩
  have hA0 : (A : ℂ) ≠ 0 := A.ne_zero
  have hq0 : (A : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hA0
  have hhalf : (A : ℂ) ^ (2 * m + 5) = -1 := by
    have e : ((A : ℂ) ^ (2 * m + 5)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm]; exact hA'.pow_eq_one
    refine ((sq_eq_one_iff.1 e).resolve_left fun h1 => ?_)
    have := Nat.le_of_dvd (by omega) ((hA'.pow_eq_one_iff_dvd _).1 h1)
    omega
  have hb' : ∀ i : ℤ, i ≠ 0 → -(2 * m + 5 : ℤ) < i → i < 2 * m + 5 → labelBracket A i ≠ 0 :=
    fun i hi h1 h3 =>
      labelBracket_ne_zero hq hodd' hi (by push_cast; omega) (by push_cast; omega)
  have hD : labelBracket A 1 ≠ 0 := hb' 1 one_ne_zero (by omega) (by omega)
  have hb : ∀ i : ℤ, i ≠ 0 → -(2 * m + 5 : ℤ) < i → i < 2 * m + 5 →
      labelBracket A i * labelBracket A 1 ≠ 0 := fun i hi h1 h3 => mul_ne_zero (hb' i hi h1 h3) hD
  have hX : ((A : ℂ) ^ 2) ^ ((m : ℤ) + 2) = -(A : ℂ)⁻¹ := by
    rw [show (m : ℤ) + 2 = ((m + 2 : ℕ) : ℤ) by push_cast; ring, zpow_natCast, ← pow_mul,
      eq_neg_iff_add_eq_zero]
    field_simp
    linear_combination hhalf
  have hX1 : ((A : ℂ) ^ 2) ^ ((m : ℤ) + 1) = -(A : ℂ)⁻¹ * ((A : ℂ) ^ 2)⁻¹ := by
    rw [show (m : ℤ) + 1 = (m : ℤ) + 2 - 1 by ring, zpow_sub_one₀ hq0, hX]
  set l : ℂ := (A : ℂ) + (↑A⁻¹ : ℂ) with hldef
  set l' : ℂ := (A : ℂ) ^ 3 + (↑A⁻¹ : ℂ) ^ 3 with hl'def
  rw [Units.val_inv_eq_inv_val] at hldef hl'def
  have hl : labelEigenvalue A ((m : ℤ) + 2) = l := by
    simp only [hldef, labelEigenvalue, zpow_neg, hX]
    field_simp
    ring
  have hl' : labelEigenvalue A ((m : ℤ) + 1) = l' := by
    simp only [hl'def, labelEigenvalue, zpow_neg, hX1]
    field_simp
    ring
  rw [← hl'] at hv
  have hcoef : ((A : ℂ) ^ 2) ^ (2 * ((m : ℤ) + 1) + 1) +
        ((A : ℂ) ^ 2) ^ (-(2 * ((m : ℤ) + 1) + 1)) -
        (((A : ℂ) ^ 2) ^ 4 + (((A : ℂ) ^ 2) ^ 4)⁻¹) =
      labelBracket A ((m : ℤ) + 1) * labelBracket A ((m : ℤ) + 2) * -(l * l') := by
    rw [show 2 * ((m : ℤ) + 1) + 1 = ((m : ℤ) + 1) + ((m : ℤ) + 2) by ring]
    simp only [hldef, hl'def, labelBracket, zpow_neg]
    rw [zpow_add₀ hq0, hX, hX1]
    field_simp
    ring
  have hll : l * l' ≠ 0 := by
    refine mul_ne_zero ?_ ?_ <;> intro h0 <;>
      simp only [hldef, hl'def] at h0 <;> field_simp at h0
    · have : ((A : ℂ) ^ 2) ^ 2 = 1 := by linear_combination ((A : ℂ) ^ 2 - 1) * h0
      have := Nat.le_of_dvd two_pos ((hq.pow_eq_one_iff_dvd 2).1 this)
      omega
    · have : ((A : ℂ) ^ 2) ^ 6 = 1 := by linear_combination ((A : ℂ) ^ 6 - 1) * h0
      have := Nat.le_of_dvd (by norm_num) ((hq.pow_eq_one_iff_dvd 6).1 this)
      omega
  -- the step up from the given vector
  set u := labelStep A a b ((m : ℤ) + 1) v with hu
  have au : a u = labelEigenvalue A ((m : ℤ) + 2) • u := by
    rw [hu, h.apply_labelStep hD hv]; ring_nf
  have hu0 : u ≠ 0 := fun h0 => by
    have e := h.smul_step_step rfl (k := (m : ℤ) + 1) (v := v)
      (by rintro i (rfl | rfl | rfl) <;> apply hb <;> omega) hv
    rw [← hu, h0, map_zero, smul_zero, hcoef] at e
    refine hv0 ((smul_eq_zero.1 e.symm).resolve_left ?_)
    exact mul_ne_zero (mul_ne_zero (hb' _ (by omega) (by omega) (by omega))
      (hb' _ (by omega) (by omega) (by omega))) (neg_ne_zero.2 hll)
  -- the step from the middle label to itself
  have hper : ((A : ℂ) ^ 2) ^ (-((m : ℤ) + 2 + 1)) = ((A : ℂ) ^ 2) ^ ((m : ℤ) + 2) := by
    rw [zpow_neg, zpow_add_one₀ hq0, hX]
    field_simp
  have hper' : ((A : ℂ) ^ 2) ^ ((m : ℤ) + 2 + 1) = (((A : ℂ) ^ 2) ^ ((m : ℤ) + 2))⁻¹ := by
    rw [← hper, zpow_neg, inv_inv]
  have hstep : labelStep A a b (-((m : ℤ) + 2 + 1)) = labelStep A a b ((m : ℤ) + 2) := by
    simp only [labelStep, labelBracket, labelEigenvalue, zpow_neg, zpow_sub_one₀ hq0, hper',
      inv_inv]
  have hl1 : labelEigenvalue A ((m : ℤ) + 2 + 1) = labelEigenvalue A ((m : ℤ) + 2) := by
    simp only [labelEigenvalue, zpow_neg, hper', inv_inv]
    rw [add_comm]
  set S := labelStep A a b ((m : ℤ) + 2) with hS
  have hSS : S (S u) = ((l + l') ^ 2) • u := by
    have e := h.smul_step_step rfl (k := (m : ℤ) + 2) (v := u)
      (by rintro i (rfl | rfl | rfl) <;> apply hb <;> omega) au
    rw [hstep] at e
    refine smul_right_injective V (mul_ne_zero (hb' ((m : ℤ) + 2) (by omega) (by omega) (by omega))
      (hb' ((m : ℤ) + 2 + 1) (by omega) (by omega) (by omega))) ?_
    show _ • _ = _ • _
    rw [e, smul_smul]
    congr 1
    rw [show 2 * ((m : ℤ) + 2) + 1 = ((m : ℤ) + 2) + ((m : ℤ) + 2) + 1 by ring]
    simp only [hldef, hl'def, labelBracket, zpow_neg]
    rw [zpow_add_one₀ hq0, zpow_add_one₀ hq0, zpow_add₀ hq0, hX]
    field_simp
    ring
  -- an eigenvector of that step
  obtain ⟨ε, hε, u₁, hu₁, au₁, hSu₁⟩ : ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ ∃ u₁ : V, u₁ ≠ 0 ∧
      a u₁ = labelEigenvalue A ((m : ℤ) + 2) • u₁ ∧ S u₁ = (ε * (l + l')) • u₁ := by
    by_cases h' : S u + (l + l') • u = 0
    · exact ⟨-1, .inr rfl, u, hu0, au, by linear_combination (norm := module) h'⟩
    · refine ⟨1, .inl rfl, _, h', ?_, ?_⟩
      · rw [map_add, map_smul, hS, h.apply_labelStep hD au, hl1, au]
        module
      · rw [map_add, map_smul, hSS]
        module
  -- the plane
  set v₁ := labelStep A a b (-((m : ℤ) + 2)) u₁ with hv₁
  have av₁ : a v₁ = labelEigenvalue A ((m : ℤ) + 1) • v₁ := by
    rw [hv₁, h.apply_labelStep_neg hD au₁]; ring_nf
  have hbu : b u₁ = (ε * (l + l')) • u₁ + v₁ := by
    rw [← hSu₁, hS, hv₁, labelStep_add_labelStep_neg (hb _ (by omega) (by omega) (by omega))]
  have hup : labelStep A a b ((m : ℤ) + 1) v₁ = -(l * l') • u₁ := by
    have e := h.smul_step_step rfl (k := -((m : ℤ) + 2)) (v := u₁)
      (by rintro i (rfl | rfl | rfl) <;> apply hb <;> omega) (by rwa [labelEigenvalue_neg])
    rw [show -(-((m : ℤ) + 2) + 1) = (m : ℤ) + 1 by ring,
      show -((m : ℤ) + 2) + 1 = -((m : ℤ) + 1) by ring,
      show 2 * -((m : ℤ) + 2) + 1 = -(2 * ((m : ℤ) + 1) + 1) by ring, neg_neg,
      labelBracket_neg, labelBracket_neg, add_comm (((A : ℂ) ^ 2) ^ _) (((A : ℂ) ^ 2) ^ _), hcoef,
      mul_smul _ (-(l * l')), ← hv₁, neg_mul_neg, mul_comm (labelBracket A _)] at e
    exact smul_right_injective V (mul_ne_zero (hb' _ (by omega) (by omega) (by omega))
      (hb' _ (by omega) (by omega) (by omega))) e
  have hv₁0 : v₁ ≠ 0 := fun h0 => by
    rw [h0, map_zero, neg_smul, eq_comm, neg_eq_zero, smul_eq_zero] at hup
    exact hup.elim hll hu₁
  have hdown : labelStep A a b (-((m : ℤ) + 1)) v₁ = 0 :=
    h.eq_zero_of_lt hq h2 m le_rfl _ (by simpa using h.apply_labelStep_neg hD av₁)
  have hbv : b v₁ = -(l * l') • u₁ := by
    rw [← labelStep_add_labelStep_neg (k := (m : ℤ) + 1) (a := a) (b := b) (v := v₁)
      (hb _ (by omega) (by omega) (by omega)), hup, hdown, add_zero]
  refine ⟨ε, hε, Fintype.linearCombination ℂ ![v₁, u₁], ?_, ?_, ?_⟩
  · have hne : l' ≠ l := fun h' => by
      rw [hldef, hl'def] at h'
      field_simp at h'
      have : (((A : ℂ) ^ 2) ^ 2 - 1) * ((A : ℂ) ^ 2 - 1) = 0 := by linear_combination h'
      rcases mul_eq_zero.1 this with h'' | h''
      · have := Nat.le_of_dvd two_pos ((hq.pow_eq_one_iff_dvd 2).1 (sub_eq_zero.1 h''))
        omega
      · exact hq.ne_one (by omega) (sub_eq_zero.1 h'')
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    simp [Fintype.linearCombination_apply, Fin.sum_univ_two] at hc
    have hc' := congrArg a hc
    simp only [map_add, map_smul, av₁, au₁, hl, hl', map_zero] at hc'
    have h0 : ((l' - l) * c 0) • v₁ = 0 := by
      linear_combination (norm := module) hc' - l • hc
    have hc0 : c 0 = 0 :=
      (mul_eq_zero.1 ((smul_eq_zero.1 h0).resolve_right hv₁0)).resolve_left (sub_ne_zero.2 hne)
    rw [hc0, zero_smul, zero_add, smul_eq_zero] at hc
    ext i
    fin_cases i
    exacts [hc0, hc.resolve_right hu₁]
  · refine LinearMap.ext fun c => ?_
    simp only [LinearMap.comp_apply, Fintype.linearCombination_apply, Fin.sum_univ_two,
      toLin'_apply, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_smul, av₁, au₁, hl,
      hl']
    simp only [hldef, hl'def, blockFirst, mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_inv_eq_inv_val]
    module
  · refine LinearMap.ext fun c => ?_
    simp only [LinearMap.comp_apply, Fintype.linearCombination_apply, Fin.sum_univ_two,
      toLin'_apply, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_smul, hbv, hbu]
    simp only [hldef, hl'def, blockSecond, mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_inv_eq_inv_val]
    match_scalars <;> field_simp <;> ring

end Canon.TwistMonodromy

end
