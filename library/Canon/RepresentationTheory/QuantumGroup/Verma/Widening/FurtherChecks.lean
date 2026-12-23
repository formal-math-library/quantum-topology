import Canon.RepresentationTheory.QuantumGroup.Verma
import Mathlib.Algebra.Field.GeomSum
import Mathlib.RingTheory.Adjoin.Basic

namespace QuantumGroup

open Finset

section SkewDerivation

variable {F ι Q U : Type*} [Field F] [DecidableEq ι] [AddCommGroup Q] [DecidableEq Q] [Ring U]
  [Algebra F U] {v : Fˣ} {B : Q →+ Q →+ ℤ} {simpleRoot : ι → Q} {𝒰 : Q → Submodule F U}
  [SetLike.GradedMonoid 𝒰] {gen : ι → U} {α : ι} {r r' : U →ₗ[F] U}

theorem IsSkewDerivationPair.map_one_eq_zero
    (h : IsSkewDerivationPair v B simpleRoot 𝒰 gen α r r') : r 1 = 0 ∧ r' 1 = 0 := by
  have h1 : (1 : U) ∈ 𝒰 0 := SetLike.GradedOne.one_mem
  have e := h.map_mul 0 0 1 1 h1 h1
  have e' := h.map_mul' 0 0 1 1 h1 h1
  simp only [mul_one, map_zero, zpow_zero, Units.val_one, one_smul, one_mul] at e e'
  constructor
  · simpa using e
  · simpa using e'

omit [DecidableEq Q] in
theorem skewDerivation_twist_nsmul (v : Fˣ) (B : Q →+ Q →+ ℤ) (a : Q) (m : ℕ) :
    ((v ^ B a (m • a) : Fˣ) : F) = ((v ^ B a a : Fˣ) : F) ^ m := by
  rw [map_nsmul, nsmul_eq_mul, zpow_mul', zpow_natCast, Units.val_pow_eq_pow_val]

theorem IsSkewDerivationPair.map_gen_pow_succ
    (h : IsSkewDerivationPair v B simpleRoot 𝒰 gen α r r') (β : ι) (n : ℕ) :
    r (gen β ^ (n + 1)) =
      if β = α then
        (∑ k ∈ range (n + 1), ((v ^ B (simpleRoot α) (simpleRoot α) : Fˣ) : F) ^ k) •
          gen α ^ n
      else 0 := by
  induction n with
  | zero => by_cases hβ : β = α <;> simp [h.map_gen, hβ]
  | succ n ih =>
    rw [pow_succ, h.map_mul _ _ _ _ (SetLike.pow_mem_graded (n + 1) (h.gen_mem β))
      (h.gen_mem β), ih, h.map_gen]
    by_cases hβ : β = α
    · subst hβ
      simp only [if_true, mul_one, smul_mul_assoc, ← pow_succ, skewDerivation_twist_nsmul,
        ← add_smul]
      rw [sum_range_succ _ (n + 1)]
    · simp [hβ]

theorem IsSkewDerivationPair.map'_gen_pow_succ
    (h : IsSkewDerivationPair v B simpleRoot 𝒰 gen α r r') (β : ι) (n : ℕ) :
    r' (gen β ^ (n + 1)) =
      if β = α then
        (∑ k ∈ range (n + 1), ((v ^ B (simpleRoot α) (simpleRoot α) : Fˣ) : F) ^ k) •
          gen α ^ n
      else 0 := by
  induction n with
  | zero => by_cases hβ : β = α <;> simp [h.map_gen', hβ]
  | succ n ih =>
    rw [pow_succ, h.map_mul' _ _ _ _ (SetLike.pow_mem_graded (n + 1) (h.gen_mem β))
      (h.gen_mem β), ih, h.map_gen']
    by_cases hβ : β = α
    · subst hβ
      simp only [if_true, mul_one, smul_mul_assoc, ← pow_succ, smul_smul]
      rw [geom_sum_succ (n := n + 1), add_smul, one_smul, add_comm]
    · simp [hβ]

theorem IsSkewDerivationPair.map_gen_pow_eq_geomSum
    (h : IsSkewDerivationPair v B simpleRoot 𝒰 gen α r r') (β : ι) (n : ℕ) :
    r (gen β ^ n) =
      if β = α then
        (∑ k ∈ range n, ((v ^ B (simpleRoot α) (simpleRoot α) : Fˣ) : F) ^ k) •
          gen α ^ (n - 1)
      else 0 := by
  cases n with
  | zero => simp [h.map_one_eq_zero.1]
  | succ n => simpa using h.map_gen_pow_succ β n

theorem IsSkewDerivationPair.map'_gen_pow_eq_geomSum
    (h : IsSkewDerivationPair v B simpleRoot 𝒰 gen α r r') (β : ι) (n : ℕ) :
    r' (gen β ^ n) =
      if β = α then
        (∑ k ∈ range n, ((v ^ B (simpleRoot α) (simpleRoot α) : Fˣ) : F) ^ k) •
          gen α ^ (n - 1)
      else 0 := by
  cases n with
  | zero => simp [h.map_one_eq_zero.2]
  | succ n => simpa using h.map'_gen_pow_succ β n

theorem IsSkewDerivationPair.map_gen_pow_eq_map'_gen_pow
    (h : IsSkewDerivationPair v B simpleRoot 𝒰 gen α r r') (β : ι) (n : ℕ) :
    r (gen β ^ n) = r' (gen β ^ n) := by
  rw [h.map_gen_pow_eq_geomSum, h.map'_gen_pow_eq_geomSum]

omit [DecidableEq Q] in
theorem rootParameter_sq_of_even (v : Fˣ) (B : Q →+ Q →+ ℤ) (a : Q) (heven : Even (B a a)) :
    ((rootParameter (R := F) v B a : Fˣ) : F) ^ 2 = ((v ^ B a a : Fˣ) : F) := by
  rw [← Units.val_pow_eq_pow_val, rootParameter, ← zpow_natCast, ← zpow_mul]
  congr 2
  push_cast
  exact Int.ediv_mul_cancel (even_iff_two_dvd.mp heven)

theorem IsSkewDerivationPair.map_gen_pow_of_even
    (h : IsSkewDerivationPair v B simpleRoot 𝒰 gen α r r')
    (heven : Even (B (simpleRoot α) (simpleRoot α)))
    (hv : ((rootParameter (R := F) v B (simpleRoot α) : Fˣ) : F) ^ 2 ≠ 1) (β : ι) (n : ℕ) :
    r (gen β ^ n) =
      if β = α then
        ((1 - ((rootParameter (R := F) v B (simpleRoot α) : Fˣ) : F) ^ (2 * n)) /
          (1 - ((rootParameter (R := F) v B (simpleRoot α) : Fˣ) : F) ^ 2)) • gen α ^ (n - 1)
      else 0 := by
  rw [h.map_gen_pow_eq_geomSum, pow_mul, rootParameter_sq_of_even v B _ heven]
  rw [rootParameter_sq_of_even v B _ heven] at hv
  rw [geom_sum_eq hv, ← neg_sub, ← neg_sub 1, neg_div_neg_eq]

theorem IsSkewDerivationPair.map'_gen_pow_of_even
    (h : IsSkewDerivationPair v B simpleRoot 𝒰 gen α r r')
    (heven : Even (B (simpleRoot α) (simpleRoot α)))
    (hv : ((rootParameter (R := F) v B (simpleRoot α) : Fˣ) : F) ^ 2 ≠ 1) (β : ι) (n : ℕ) :
    r' (gen β ^ n) =
      if β = α then
        ((1 - ((rootParameter (R := F) v B (simpleRoot α) : Fˣ) : F) ^ (2 * n)) /
          (1 - ((rootParameter (R := F) v B (simpleRoot α) : Fˣ) : F) ^ 2)) • gen α ^ (n - 1)
      else 0 := by
  rw [← h.map_gen_pow_eq_map'_gen_pow, h.map_gen_pow_of_even heven hv]

theorem IsSkewDerivationPair.map'_gen_sq
    (h : IsSkewDerivationPair v B simpleRoot 𝒰 gen α r r') :
    r' (gen α * gen α) = (1 + ((v ^ B (simpleRoot α) (simpleRoot α) : Fˣ) : F)) • gen α := by
  rw [← sq, h.map'_gen_pow_eq_geomSum]
  simp [sum_range_succ]

theorem IsSkewDerivationPair.map_gen_pow_three
    (h : IsSkewDerivationPair v B simpleRoot 𝒰 gen α r r') :
    r (gen α ^ 3) = (1 + ((v ^ B (simpleRoot α) (simpleRoot α) : Fˣ) : F) +
        ((v ^ B (simpleRoot α) (simpleRoot α) : Fˣ) : F) ^ 2) • gen α ^ 2 ∧
      r' (gen α ^ 3) = (1 + ((v ^ B (simpleRoot α) (simpleRoot α) : Fˣ) : F) +
        ((v ^ B (simpleRoot α) (simpleRoot α) : Fˣ) : F) ^ 2) • gen α ^ 2 := by
  rw [h.map_gen_pow_eq_geomSum, h.map'_gen_pow_eq_geomSum]
  simp [sum_range_succ]

theorem IsSkewDerivationPair.eq_of_adjoin_eq_top
    (hgen : Algebra.adjoin F (Set.range gen) = ⊤)
    (h : IsSkewDerivationPair v B simpleRoot 𝒰 gen α r r')
    {s s' : U →ₗ[F] U} (h₂ : IsSkewDerivationPair v B simpleRoot 𝒰 gen α s s') :
    r = s ∧ r' = s' := by
  have key : ∀ x ∈ Submonoid.closure (Set.range gen),
      ∃ μ, x ∈ 𝒰 μ ∧ r x = s x ∧ r' x = s' x := by
    intro x hx
    induction hx using Submonoid.closure_induction with
    | mem x hx =>
      obtain ⟨β, rfl⟩ := hx
      exact ⟨_, h.gen_mem β, by rw [h.map_gen, h₂.map_gen], by rw [h.map_gen', h₂.map_gen']⟩
    | one =>
      exact ⟨0, SetLike.GradedOne.one_mem, by rw [h.map_one_eq_zero.1, h₂.map_one_eq_zero.1],
        by rw [h.map_one_eq_zero.2, h₂.map_one_eq_zero.2]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨μ, hxμ, e, e'⟩ := hx
      obtain ⟨ν, hyν, f, f'⟩ := hy
      refine ⟨μ + ν, SetLike.mul_mem_graded hxμ hyν, ?_, ?_⟩
      · rw [h.map_mul _ _ _ _ hxμ hyν, h₂.map_mul _ _ _ _ hxμ hyν, e, f]
      · rw [h.map_mul' _ _ _ _ hxμ hyν, h₂.map_mul' _ _ _ _ hxμ hyν, e', f']
  have hspan : ∀ x : U, x ∈ Submodule.span F (Submonoid.closure (Set.range gen) : Set U) := by
    intro x
    rw [← Algebra.adjoin_eq_span, hgen]
    trivial
  constructor
  · ext x
    refine LinearMap.eqOn_span' (fun y hy => ?_) (hspan x)
    obtain ⟨_, _, e, _⟩ := key y hy
    exact e
  · ext x
    refine LinearMap.eqOn_span' (fun y hy => ?_) (hspan x)
    obtain ⟨_, _, _, e'⟩ := key y hy
    exact e'

end SkewDerivation

end QuantumGroup
