import Canon.Other.Proofs.Lemmas.Knot.DiagramIndices
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Cyclotomic.Basic
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Cyclotomic.TwistedColour
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbyCurl
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbyDivisors

/-!
# `τ_ζ` of a diagram with a cyclotomic expansion

Take a diagram whose linking matrix is diagonal with entries `w_i = ±1`, whose framed coloured
Jones function is `A ^ (∑ w_i n_i(n_i+2))` times `∑ c_p ∏ s_(p_i)(n_i)` in `v = A²`, and whose
coefficient `c_p` is a multiple of `{2k+1}_(k+1) / {1}` for each `k = p_i`. Then `τ_ζ` is the value
at `v = z²` of the sum of the `c_p` times the coefficients of the twist elements at the `P'_(p_i)`.
-/

noncomputable section

open Finset LaurentPolynomial

namespace Canon

/-- The coefficient at `P'_k` of the twist element for the framing `w = ±1`, a monomial in `v`. -/
def twistCoefficient (w : ℤˣ) (k : ℕ) : ℤ[T;T⁻¹] :=
  C ((-(w : ℤ)) ^ k) * T (-((w : ℤ) * twistExponent k))

/-- The map `v ↦ A²`. -/
def quantumSquare : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹] :=
  LaurentPolynomial.eval₂ C (isUnit_T (R := ℤ) 2).unit

/-- A cyclotomic expansion below `N` of the framed coloured Jones function of a diagram with
self-writhes `w`. -/
def LinkDiagram.HasCyclotomicExpansion (D : LinkDiagram) (w : D.Component → ℤˣ) (N : ℕ)
    (c : (D.Component → ℕ) → ℤ[T;T⁻¹]) : Prop :=
  ∀ n : D.Component → ℕ, (∀ i, n i < N) → D.framedColoredJones (fun i => n i + 1) =
    T (∑ i, (w i : ℤ) * ((n i : ℤ) * (n i + 2))) * quantumSquare
      (∑ p ∈ Fintype.piFinset fun _ => range N,
        c p * ∏ i, cyclotomicBasis (isUnit_T (R := ℤ) 1).unit (p i) (n i))

/-- `bracketEval` at `z` of a polynomial in `v` is its value at `z ^ 2`. -/
theorem bracketEval_quantumSquare (z : ℂˣ) (f : ℤ[T;T⁻¹]) :
    bracketEval z (quantumSquare f) = bracketEval (z ^ 2) f := by
  induction f using LaurentPolynomial.induction_on' with
  | add f g hf hg => simp only [map_add, hf, hg]
  | C_mul_T n a =>
    rw [map_mul, quantumSquare, eval₂_C, eval₂_T, map_mul, map_mul]
    congr 1
    · simp [bracketEval]
    rw [bracketEval_T]
    have h2 : Units.map (bracketEval z : ℤ[T;T⁻¹] →* ℂ) (isUnit_T (R := ℤ) 2).unit = z ^ 2 := by
      ext
      simp [bracketEval]
    rw [← MonoidHom.coe_coe (bracketEval z), ← Units.coe_map, map_zpow, h2,
      Units.val_zpow_eq_zpow_val]

theorem bracketEval_cyclotomicBasis (v : ℂˣ) (p n : ℕ) :
    bracketEval v (cyclotomicBasis (isUnit_T (R := ℤ) 1).unit p n) = cyclotomicBasis v p n := by
  have h : Units.map (bracketEval v : ℤ[T;T⁻¹] →* ℂ) (isUnit_T (R := ℤ) 1).unit = v := by
    ext
    simp [bracketEval]
  rw [cyclotomicBasis, cyclotomicBasis, map_mul, map_qBinom, map_qBraceProd, h]

theorem bracketEval_bracketQInt (z : ℂˣ) (m : ℕ) :
    bracketEval z (bracketQInt m) = qNat (z ^ 2) m := by
  rw [bracketQInt, map_qInt, qInt_natCast]
  congr 1
  ext
  simp [bracketEval]

/-- The Kirby colour with a twist `w = ±1` on `P'_k`, for `2k + 1 < r`. -/
theorem sum_kirby_cyclotomicBasis {r : ℕ} {z : ℂˣ} (hz : IsPrimitiveRoot (z : ℂ) (4 * r))
    (w : ℤˣ) {k : ℕ} (hk : 2 * k + 1 < r) :
    ∑ i ∈ range (r - 1), qNat (z ^ 2) (i + 1) *
        ((z : ℂ) ^ ((w : ℤ) * ((i : ℤ) * (i + 2))) * cyclotomicBasis (z ^ 2) k i) =
      bracketEval (z ^ 2) (twistCoefficient w k) *
        ∑ i ∈ range (r - 1), qNat (z ^ 2) (i + 1) ^ 2 *
          (z : ℂ) ^ ((w : ℤ) * ((i : ℤ) * (i + 2))) := by
  rcases Int.units_eq_one_or w with rfl | rfl
  · have h := sum_kirby_cyclotomic_inv hz k hk
    simp only [show ∀ i : ℕ, ((i : ℤ) + 1) ^ 2 - 1 = (i : ℤ) * (i + 2) from fun i => by ring] at h
    simp only [Units.val_one, one_mul, twistCoefficient, map_mul, bracketEval_T, cyclotomicBasis]
    rw [show bracketEval (z ^ 2) (C ((-1 : ℤ) ^ k)) = (-1) ^ k by simp [bracketEval],
      zpow_neg, zpow_natCast, ← inv_pow, ← Units.val_inv_eq_inv_val, ← h]
    exact sum_congr rfl fun i _ => by ring
  · have h := sum_kirby_cyclotomic hz k hk
    simp only [show ∀ i : ℕ, 1 - ((i : ℤ) + 1) ^ 2 = -((i : ℤ) * (i + 2)) from fun i => by ring]
      at h
    simp only [Units.val_neg, Units.val_one, neg_one_mul, neg_neg, twistCoefficient,
      bracketEval_T, cyclotomicBasis, one_pow, map_one, one_mul, zpow_natCast]
    rw [← h]
    exact sum_congr rfl fun i _ => by ring

/-- A multiple of `{2k+1}_(k+1) / {1}` vanishes at a primitive root with `r ≤ 2k + 1`. -/
theorem bracketEval_eq_zero_of_dvd {r : ℕ} {z : ℂˣ} (hz : IsPrimitiveRoot (z : ℂ) (4 * r))
    (hr : 2 ≤ r) {k : ℕ} (hk : r ≤ 2 * k + 1) {f : ℤ[T;T⁻¹]}
    (hf : qBraceProd (isUnit_T (R := ℤ) 1).unit (2 * k + 1 : ℕ) k *
      qNat (isUnit_T (R := ℤ) 1).unit (k + 1) ∣ f) : bracketEval (z ^ 2) f = 0 := by
  have hv : Units.map (bracketEval (z ^ 2) : ℤ[T;T⁻¹] →* ℂ) (isUnit_T (R := ℤ) 1).unit = z ^ 2 := by
    ext
    simp [bracketEval]
  suffices qBraceProd (z ^ 2) (2 * k + 1 : ℕ) k * qNat (z ^ 2) (k + 1) = 0 by
    refine zero_dvd_iff.1 ?_
    have h := map_dvd (bracketEval (z ^ 2)) hf
    rwa [map_mul, map_qBraceProd, map_qNat, hv, this] at h
  refine (mul_eq_zero.1 ?_).resolve_left
    (show ((z ^ 2 : ℂˣ) : ℂ) - (((z ^ 2)⁻¹ : ℂˣ) : ℂ) ≠ 0 by
      simpa [qBrace] using qBrace_one_ne_zero hz hr)
  rw [mul_left_comm, ← qBrace_natCast,
    show ((k + 1 : ℕ) : ℤ) = ((2 * k + 1 : ℕ) : ℤ) - k by push_cast; ring, ← qBraceProd_succ]
  obtain ⟨j, hj, hdvd⟩ : ∃ j < k + 1, (r : ℤ) ∣ ((2 * k + 1 : ℕ) : ℤ) - j := by
    have hmod := Nat.mod_lt (2 * k + 1) (show 0 < r by omega)
    rcases lt_or_ge ((2 * k + 1) % r) (k + 1) with h | h
    · exact ⟨(2 * k + 1) % r, h, ⟨((2 * k + 1) / r : ℕ), by
        rw [sub_eq_iff_eq_add]
        exact_mod_cast ((Nat.div_add_mod (2 * k + 1) r).symm)⟩⟩
    · exact ⟨2 * k + 1 - r, by omega, ⟨1, by omega⟩⟩
  exact qBraceProd_eq_zero _ hj (qBrace_eq_zero_of_dvd hz (by omega) hdvd)

namespace LinkDiagram

/-- The Kirby coloured curls at `z`: `∑ [i+1]² z ^ (± i(i+2))`. -/
theorem bracketEval_kirbyJones_curls (r : ℕ) (z : ℂˣ) :
    bracketEval z (curl.kirbyJones r) = ∑ i ∈ range (r - 1),
        qNat (z ^ 2) (i + 1) ^ 2 * (z : ℂ) ^ ((i : ℤ) * (i + 2)) ∧
      bracketEval z (curl.mirror.kirbyJones r) = ∑ i ∈ range (r - 1),
        qNat (z ^ 2) (i + 1) ^ 2 * (z : ℂ) ^ (-((i : ℤ) * (i + 2))) := by
  have := curl_subsingleton
  let _ : Unique curl.Component :=
    uniqueOfSubsingleton (curl.componentAt (⟨0, by decide⟩, true))
  have hcurl : ∀ u : ℂˣ, bracketEval u (curl.kirbyJones r) = ∑ i ∈ range (r - 1),
      qNat (u ^ 2) (i + 1) ^ 2 * (u : ℂ) ^ ((i : ℤ) * (i + 2)) := by
    intro u
    rw [kirbyJones, map_sum, ← (Equiv.funUnique curl.Component (Fin (r - 1))).symm.sum_comp,
      ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [framedColoredJones, Fintype.prod_unique, selfWrithe_curl, Equiv.funUnique_symm_apply,
      uniqueElim_const, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, coloredBracket_curl,
      unknotColourValue_eq, map_mul, map_pow, bracketEval_T, map_neg, map_one]
    rw [show ((i : ℕ) : ℤ) + 1 = ((i + 1 : ℕ) : ℤ) by push_cast; ring, bracketEval_bracketQInt,
      show bracketEval u (C ((((i : ℕ) : ℤ)) * (1 + 1)).negOnePow) = 1 by
        rw [Int.negOnePow_even _ ⟨_, by ring⟩]; simp [bracketEval],
      show bracketEval u (C ((((i : ℕ) : ℤ)).negOnePow : ℤ)) = (-1) ^ (i : ℕ) by
        simp [bracketEval, Int.coe_negOnePow_natCast]]
    rw [show ((i : ℕ) : ℤ) * ((i : ℕ) : ℤ) + 2 * ((i : ℕ) : ℤ) =
      ((i : ℕ) : ℤ) * (((i : ℕ) : ℤ) + 2) by ring]
    have hpm : ((-1 : ℂ) ^ (i : ℕ)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    linear_combination (qNat (u ^ 2) ((i : ℕ) + 1) ^ 2 *
      (u : ℂ) ^ (((i : ℕ) : ℤ) * (((i : ℕ) : ℤ) + 2))) * hpm
  refine ⟨hcurl z, ?_⟩
  have hK' := KnotExample.curlMirror_isProjectionOf_curlKnot
  have hK := hK'.mirror
  rw [mirror_mirror] at hK
  rw [hK'.bracketEval_kirbyJones, kirbyBracket_mirror, bracketEval_invert,
    show (-z : ℂˣ)⁻¹ = -z⁻¹ from inv_neg, ← hK.bracketEval_kirbyJones, hcurl]
  simp only [inv_pow, qNat_inv, Units.val_inv_eq_inv_val, inv_zpow']

/-- With a cyclotomic expansion by divisible coefficients, `τ_ζ` is the value of the twisted sum
of the coefficients. -/
theorem wrtValue_eq_sum_twistCoefficient {D : LinkDiagram} {r : ℕ} {z : ℂˣ}
    (hz : IsPrimitiveRoot (z : ℂ) (4 * r)) (hr : 2 ≤ r)
    {w : D.Component → ℤˣ}
    (hw : D.doubledLinkingMatrix = Matrix.diagonal fun i => 2 * (w i : ℤ))
    {N : ℕ} (hN : r - 1 ≤ N) {c : (D.Component → ℕ) → ℤ[T;T⁻¹]}
    (hc : D.HasCyclotomicExpansion w N c)
    (hdiv : ∀ p i, qBraceProd (isUnit_T (R := ℤ) 1).unit (2 * p i + 1 : ℕ) (p i) *
      qNat (isUnit_T (R := ℤ) 1).unit (p i + 1) ∣ c p) :
    D.wrtValue r z = bracketEval (z ^ 2) (∑ p ∈ Fintype.piFinset fun _ => range N,
      c p * ∏ i, twistCoefficient (w i) (p i)) := by
  obtain ⟨hpos, hneg⟩ := indices_of_diagonal hw
  obtain ⟨hCp, hCn⟩ := bracketEval_kirbyJones_curl_ne_zero hz hr
  obtain ⟨hcurl, hmirror⟩ := bracketEval_kirbyJones_curls r z
  set Cv : ℤˣ → ℂ := fun u => ∑ i ∈ range (r - 1),
    qNat (z ^ 2) (i + 1) ^ 2 * (z : ℂ) ^ ((u : ℤ) * ((i : ℤ) * (i + 2))) with hCv
  have hprod : ∏ i, Cv (w i) = bracketEval z (curl.kirbyJones r) ^ D.positiveIndex *
      bracketEval z (curl.mirror.kirbyJones r) ^ D.negativeIndex := by
    rw [← prod_filter_mul_prod_filter_not univ fun i => w i = 1, hpos, hneg,
      Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card', hcurl, hmirror]
    congr 1
    · rw [prod_congr rfl fun i hi => show Cv (w i) = Cv 1 by rw [(mem_filter.1 hi).2],
        prod_const, hCv]
      simp only [Units.val_one, one_mul]
      congr 2
      ext i
      rcases Int.units_eq_one_or (w i) with h | h <;> simp [h]
    · rw [prod_congr rfl fun i hi => show Cv (w i) = Cv (-1) by
          rw [(Int.units_eq_one_or (w i)).resolve_left (mem_filter.1 hi).2],
        prod_const, hCv]
      simp only [Units.val_neg, Units.val_one, neg_one_mul]
      congr 2
      ext i
      rcases Int.units_eq_one_or (w i) with h | h <;> simp [h]
  have hzsum : ∀ (e : D.Component → ℤ) (s : Finset D.Component),
      (z : ℂ) ^ ∑ i ∈ s, e i = ∏ i ∈ s, (z : ℂ) ^ e i := fun e s => by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons i s hi ih => rw [sum_cons, prod_cons, zpow_add₀ z.ne_zero, ih]
  have hsum : bracketEval z (D.kirbyJones r) = bracketEval (z ^ 2)
      (∑ p ∈ Fintype.piFinset fun _ => range N, c p * ∏ i, twistCoefficient (w i) (p i)) *
        ∏ i, Cv (w i) := by
    have hterm : ∀ p : D.Component → ℕ, bracketEval (z ^ 2) (c p) *
        ∏ i, (∑ j : Fin (r - 1), qNat (z ^ 2) (j + 1) *
          ((z : ℂ) ^ ((w i : ℤ) * ((j : ℤ) * (j + 2))) * cyclotomicBasis (z ^ 2) (p i) j)) =
        bracketEval (z ^ 2) (c p * ∏ i, twistCoefficient (w i) (p i)) * ∏ i, Cv (w i) := by
      intro p
      by_cases hp : ∃ i, r ≤ 2 * p i + 1
      · obtain ⟨i, hi⟩ := hp
        have h0 := bracketEval_eq_zero_of_dvd hz hr hi (hdiv p i)
        rw [map_mul, h0]
        ring
      · push Not at hp
        rw [map_mul, map_prod, mul_assoc, ← prod_mul_distrib]
        congr 1
        refine prod_congr rfl fun i _ => ?_
        rw [hCv, ← sum_kirby_cyclotomicBasis hz (w i) (hp i),
          ← Fin.sum_univ_eq_sum_range]
    rw [map_sum, sum_mul, ← sum_congr rfl fun p _ => hterm p]
    simp only [kirbyJones, map_sum, map_mul, map_prod, Fintype.prod_sum, mul_sum]
    rw [sum_comm]
    refine Fintype.sum_congr _ _ fun n => ?_
    rw [hc (fun i => n i) fun i => by have := (n i).2; omega, map_mul, bracketEval_T,
      bracketEval_quantumSquare, map_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [map_mul, map_prod, prod_mul_distrib, prod_mul_distrib]
    simp only [bracketEval_cyclotomicBasis, ← Nat.cast_add_one, bracketEval_bracketQInt]
    rw [hzsum]
    ring
  rw [wrtValue, if_neg (by omega), ← hprod, hsum, mul_div_cancel_right₀]
  rw [hprod]
  exact mul_ne_zero (pow_ne_zero _ hCp) (pow_ne_zero _ hCn)

end LinkDiagram

end Canon
