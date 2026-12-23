import Canon.Other.Proofs.Lemmas.LinearAlgebra.BandedFamily.Rank
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CyclicExpansion.EigenMass

/-!
# The mass of a cyclic expansion against banded operators of large rank

Finite order operators with the normalised traces of a cyclic expansion have a large kernel of a
fixed product of `U ^ N - A ^ ((e - k) * N)`. If this product acts as a banded family whose blocks
have rank nearly `(n - 1)` per point, on a space of dimension nearly `n` times the normalisation,
the absolute coefficient sum of the Laurent polynomial is at most one.

## Main results

* `Canon.CyclicExpansion.sum_abs_coeff_lt_two`
-/

noncomputable section

open scoped LaurentPolynomial
open Finset

universe u

namespace Canon

/-- The points of a set whose whole box of radius `M` lies in the set. -/
def BandedFamily.boxInterior {ι : Type*} (R : Finset (ι → ℤ)) (M : ℕ) : Set (ι → ℤ) :=
  {σ | ∀ τ : ι → ℤ, (∀ i, |τ i - σ i| ≤ M) → τ ∈ R}

/-- The points deep inside a set are deep inside the set of its points of smaller depth. -/
theorem BandedFamily.card_boxInterior_add_le {ι : Type*} {R R' : Finset (ι → ℤ)} {M m : ℕ}
    (h : ∀ σ, σ ∈ R' ↔ σ ∈ R ∧ σ ∈ BandedFamily.boxInterior R m) :
    Nat.card {σ : R // (σ : ι → ℤ) ∈ BandedFamily.boxInterior R (M + m)} ≤
      Nat.card {σ : R' // (σ : ι → ℤ) ∈ BandedFamily.boxInterior R' M} := by
  have hmem : ∀ σ : {σ : R // (σ : ι → ℤ) ∈ BandedFamily.boxInterior R (M + m)},
      (σ.1 : ι → ℤ) ∈ R' := fun σ =>
    (h _).2 ⟨σ.1.2, fun τ hτ => σ.2 τ fun i => (hτ i).trans (by simp)⟩
  have hin : ∀ σ : {σ : R // (σ : ι → ℤ) ∈ BandedFamily.boxInterior R (M + m)},
      (σ.1 : ι → ℤ) ∈ BandedFamily.boxInterior R' M := fun σ τ hτ => by
    refine (h τ).2 ⟨σ.2 τ fun i => (hτ i).trans (by simp), fun υ hυ => σ.2 υ fun i => ?_⟩
    push_cast
    exact (abs_sub_le _ (τ i) _).trans (by linarith [hυ i, hτ i])
  refine Nat.card_le_card_of_injective
    (fun σ => (⟨⟨(σ.1 : ι → ℤ), hmem σ⟩, hin σ⟩ :
      {σ : R' // (σ : ι → ℤ) ∈ BandedFamily.boxInterior R' M})) ?_
  intro x y hxy
  exact Subtype.ext (Subtype.ext (congrArg (fun z => ((z.1 : R') : ι → ℤ)) hxy))

namespace CyclicExpansion

open BandedFamily

/-- The factor `(L / (L + 2 * w)) ^ d` tends to one. -/
theorem one_sub_le_div_pow {δ : ℝ} {L w d : ℕ} (hL : 0 < L)
    (h : 2 * (w : ℝ) * d ≤ δ * L) :
    (1 - δ) * ((L + 2 * w : ℕ) : ℝ) ^ d ≤ (L : ℝ) ^ d := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hpos : (0 : ℝ) < ((L + 2 * w : ℕ) : ℝ) := by positivity
  rw [← le_div_iff₀ (by positivity), ← div_pow]
  set x : ℝ := (L : ℝ) / ((L + 2 * w : ℕ) : ℝ) with hx
  have h1 : (1 : ℝ) + d * (x - 1) ≤ x ^ d := by
    have := one_add_mul_le_pow (a := x - 1) (by
      have : 0 ≤ x := by positivity
      linarith) d
    rwa [add_sub_cancel] at this
  refine le_trans ?_ h1
  have h2 : x - 1 = -(2 * (w : ℝ)) / ((L + 2 * w : ℕ) : ℝ) := by
    rw [hx, div_sub_one hpos.ne']
    push_cast
    ring
  rw [h2]
  have h3 : (d : ℝ) * (2 * (w : ℝ)) / ((L + 2 * w : ℕ) : ℝ) ≤ δ := by
    rw [div_le_iff₀ hpos]
    have hδ : 0 ≤ δ := by
      by_contra hδ
      nlinarith [Nat.cast_nonneg (α := ℝ) w, Nat.cast_nonneg (α := ℝ) d]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) w]
  rw [mul_div_assoc', mul_neg, neg_div]
  linarith

/-- If at arbitrarily high levels there are operators of finite order with the normalised traces of
a cyclic expansion, on spaces of dimension nearly `n` times the normalisation, whose products of
`U ^ N - A ^ ((e - k) * N)` are banded families with blocks of rank nearly `n - 1` per point, then
the absolute sum of the coefficients is less than two. -/
theorem sum_abs_coeff_lt_two {t : ℕ → ℂˣ → ℂ} {P : ℤ[T;T⁻¹]} (h : IsCyclicExpansion t P)
    (k : ℤ) (n : ℕ) (hn : 2 ≤ n) {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (Q : ℕ → BandedFamily ι κ) (m : ℕ → ℕ) (B : ℕ) {c : ℝ} (hc : 0 < c)
    (hblock : ∀ N > 0, ∀ ε > 0, ∀ L₀ : ℕ, ∃ (σ₀ : ι → ℤ) (L : ℕ), L₀ ≤ L ∧
      (∀ σ ∈ cube σ₀ L, MvPolynomial.aeval (point (RatFunc.X : RatFunc ℂ) σ) (Q N).den ≠ 0) ∧
      ((n : ℝ) - 1 - ε) * (L : ℝ) ^ Fintype.card ι ≤ ((Q N).block σ₀ L).rank)
    (hlevel : ∀ N > 0, ∀ ε > 0, ∀ M r₁ : ℕ, ∃ r ≥ r₁, ∃ A : ℂˣ, IsPrimitiveRoot A (4 * r) ∧
      ∃ (W : Type u) (_ : AddCommGroup W) (_ : Module ℂ W) (_ : FiniteDimensional ℂ W)
        (U : Module.End ℂ W) (D : ℝ) (e : (ι → ℤ) → κ → W) (R : Finset (ι → ℤ)),
        IsOfFinOrder U ∧
        (∀ σ : ℂ ≃+* ℂ, t (2 * r) (Units.map (σ : ℂ →* ℂ) A) =
          ((Units.map (σ : ℂ →* ℂ) A ^ k : ℂˣ) : ℂ) * σ (LinearMap.trace ℂ W U) / D) ∧
        c * (r : ℝ) ^ Fintype.card ι ≤ D ∧
        (Module.finrank ℂ W : ℝ) ≤ n * D + ε * (r : ℝ) ^ Fintype.card ι ∧
        (∀ σ ∈ R, ∀ i, |σ i| ≤ B * r) ∧
        LinearIndependent ℂ (fun x : R × κ => e x.1 x.2) ∧
        (∀ σ ∈ boxInterior R (m N), (Q N).ActsAt e (Polynomial.aeval U
          (∏ l ∈ P.coeff.support,
            (Polynomial.X ^ N - Polynomial.C ((A ^ ((l - k) * N) : ℂˣ) : ℂ)))) A σ) ∧
        (1 - ε) * D ≤ Nat.card {σ : R // (σ : ι → ℤ) ∈ boxInterior R M}) :
    ∑ l ∈ P.coeff.support, |(P.coeff l : ℝ)| < 2 := by
  classical
  set d := Fintype.card ι
  set s := ∑ l ∈ P.coeff.support, |(P.coeff l : ℝ)|
  by_contra hs
  rw [not_lt] at hs
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  -- one small parameter for all the errors
  set δ : ℝ := min (1 / 2) (min c (1 / (4 * ((n : ℝ) + 3 + 2 / c)))) with hδdef
  have hδ : 0 < δ := by positivity
  have hδc : δ ≤ c := (min_le_right _ _).trans (min_le_left _ _)
  have hδh : δ ≤ 1 / 2 := min_le_left _ _
  have hδn : δ * (4 * ((n : ℝ) + 3 + 2 / c)) ≤ 1 := by
    rw [← le_div_iff₀ (by positivity)]
    exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨N, hN, r₀, hmass⟩ := exists_finrank_ker_aeval h hδ ((n : ℝ) + 1) k
  set w := ∑ τ ∈ (Q N).shifts, ∑ i, (τ i).natAbs with hwdef
  have hw : ∀ τ ∈ (Q N).shifts, ∀ i, |τ i| ≤ (w : ℤ) := fun τ hτ i => by
    rw [← Int.natCast_natAbs, Int.ofNat_le]
    exact (single_le_sum (f := fun i => (τ i).natAbs) (fun _ _ => Nat.zero_le _)
      (mem_univ i)).trans (single_le_sum (f := fun τ : ι → ℤ => ∑ i, (τ i).natAbs)
        (fun _ _ => Nat.zero_le _) hτ)
  obtain ⟨L₁, hL₁⟩ := exists_nat_ge (2 * (w : ℝ) * d / δ)
  obtain ⟨σ₀, L, hL, hden, hrank⟩ := hblock N hN δ hδ (L₁ + 1)
  have hL0 : 0 < L := by omega
  have hLd : 2 * (w : ℝ) * d ≤ δ * L := by
    rw [div_le_iff₀ hδ] at hL₁
    have : (L₁ : ℝ) ≤ L := by exact_mod_cast (show L₁ ≤ L by omega)
    nlinarith
  -- the rank per point of the block
  set ρ : ℝ := ((Q N).block σ₀ L).rank / ((L + 2 * w : ℕ) : ℝ) ^ d
  have hρ : ((n : ℝ) - 1 - δ) * (1 - δ) ≤ ρ := by
    rw [le_div_iff₀ (by positivity), mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left (one_sub_le_div_pow hL0 hLd) (by linarith)) hrank
  obtain ⟨M, r₁, hrange⟩ :=
    exists_sub_le_finrank_range.{u} (Q N) σ₀ L hL0 hden w hw hδ B
  obtain ⟨r, hr, A, hA, W, iW, iW', iW'', U, D, e, R, hU, ht, hD, hdim, hbox, hli, hact, hcount⟩ :=
    hlevel N hN δ hδ (M + m N) (max (max r₀ r₁) 1)
  simp only [ge_iff_le, max_le_iff] at hr
  have hr0 : (0 : ℝ) < (r : ℝ) ^ d := by
    have : (0 : ℝ) < r := by exact_mod_cast hr.2
    positivity
  have hD0 : 0 < D := lt_of_lt_of_le (mul_pos hc hr0) hD
  have hδD : δ * (r : ℝ) ^ d ≤ δ / c * D := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc, mul_assoc, mul_comm _ c]
    exact mul_le_mul_of_nonneg_left hD hδ.le
  have hker := hmass r hr.1.1 A hA U D hD0 (hdim.trans ?_) hU ht
  swap
  · have : δ / c * D ≤ 1 * D :=
      mul_le_mul_of_nonneg_right ((div_le_one hc).2 hδc) hD0.le
    linarith
  set f : W →ₗ[ℂ] W := Polynomial.aeval U (∏ l ∈ P.coeff.support,
    (Polynomial.X ^ N - Polynomial.C ((A ^ ((l - k) * N) : ℂˣ) : ℂ)))
  -- the rank bound on the points of margin `m N`
  obtain ⟨R', hR'⟩ : ∃ R' : Finset (ι → ℤ), ∀ σ, σ ∈ R' ↔ σ ∈ R ∧ σ ∈ boxInterior R (m N) :=
    ⟨R.filter (· ∈ boxInterior R (m N)), fun σ => mem_filter⟩
  have hR'li : LinearIndependent ℂ (fun x : R' × κ => e x.1 x.2) :=
    hli.comp (fun x : R' × κ => ((⟨x.1, ((hR' _).1 x.1.2).1⟩ : R), x.2)) fun x y hxy =>
      Prod.ext (Subtype.ext (congrArg (fun z : R × κ => (z.1 : ι → ℤ)) hxy))
        (congrArg (fun z : R × κ => z.2) hxy)
  have hran := hrange r hr.1.2 A (IsPrimitiveRoot.coe_units_iff.2 hA) W e f R'
    (fun σ hσ => hbox σ ((hR' σ).1 hσ).1) hR'li
    (fun σ hσ => hact σ ((hR' σ).1 (hσ σ fun i => by simp)).2)
  have hsub := card_boxInterior_add_le (M := M) hR'
  -- rank and kernel together
  have hrn : (Module.finrank ℂ (LinearMap.range f) : ℝ) +
      Module.finrank ℂ (LinearMap.ker f) = Module.finrank ℂ W := by
    exact_mod_cast f.finrank_range_add_finrank_ker
  have hρ0 : 0 ≤ ρ := by positivity
  have hint : ρ * ((1 - δ) * D) ≤ ρ *
      (Nat.card {σ : R' // (σ : ι → ℤ) ∈ boxInterior R' M} : ℝ) :=
    mul_le_mul_of_nonneg_left (hcount.trans (by exact_mod_cast hsub)) hρ0
  have hρ' : ((n : ℝ) - 1 - δ) * (1 - δ) * ((1 - δ) * D) ≤ ρ * ((1 - δ) * D) :=
    mul_le_mul_of_nonneg_right hρ (mul_nonneg (by linarith) hD0.le)
  change ρ * (Nat.card {σ : R' // (σ : ι → ℤ) ∈ boxInterior R' M} : ℝ) - _ ≤ _ at hran
  have hfin : (s - δ) * D ≤
      n * D + 2 * (δ / c * D) - ((n : ℝ) - 1 - δ) * (1 - δ) * ((1 - δ) * D) := by
    linarith
  have hexp : (n : ℝ) - 1 - δ * (2 * n + 1) ≤ ((n : ℝ) - 1 - δ) * (1 - δ) * (1 - δ) := by
    have h₁ : δ * δ * δ ≤ δ * δ * 1 :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hδ.le hδ.le)
    have h₂ : 0 ≤ δ * δ * n := mul_nonneg (mul_nonneg hδ.le hδ.le) (Nat.cast_nonneg n)
    linarith [mul_nonneg hδ.le hδ.le]
  have hsd : s - δ ≤ 1 + δ * (2 * n + 1) + 2 * (δ / c) := by
    refine le_of_mul_le_mul_right ?_ hD0
    linarith [mul_le_mul_of_nonneg_right hexp hD0.le]
  have hdc : δ / c * 8 = δ * (4 * (2 / c)) := by ring
  have hnn : 0 ≤ δ * n := mul_nonneg hδ.le (Nat.cast_nonneg n)
  have hdc0 : 0 ≤ δ / c := div_nonneg hδ.le hc.le
  linarith

end CyclicExpansion

end Canon

end
