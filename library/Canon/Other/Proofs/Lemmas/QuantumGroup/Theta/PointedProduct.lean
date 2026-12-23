import Canon.Other.Proofs.Lemmas.QuantumGroup.QuantumSeed.Laurent
import Canon.Other.Proofs.Lemmas.QuantumGroup.Scattering.Series
import Canon.Other.Proofs.Lemmas.QuantumGroup.Theta.TopStratum

/-!
# Products and differences of pointed expansions

A sum of monomials at exponents `m + B n` with the coefficient one at `m` is a pointed expansion.
So products of expansions pointed at exponents that pair to zero are pointed at the sum, and so
are Chebyshev polynomials in an element pointed at `g` when `-g` is one of the exponents `g + B n`.

## Main results

* `Canon.QuantumSeed.IsPointedExpansion.exists_mul`
* `Canon.QuantumSeed.IsPointedExpansion.exists_chebyshev`
* `Canon.QuantumSeed.exists_isPointedExpansion_prod_chebyshev_mul`
-/

noncomputable section

open scoped LaurentPolynomial

namespace Canon.QuantumSeed

open Submodule Polynomial

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {ex : Finset ι}
  {k : Type*} [CommRing k] {v : kˣ} {F : Type*} [DivisionRing F] [Algebra k F]
  {S : QuantumSeed v F ex}

/-- A pointed expansion is a sum of monomials with the coefficient one at its exponent. -/
theorem IsPointedExpansion.exists_eq_sum {m : ι → ℤ} {P : (ex →₀ ℕ) → ℤ[T;T⁻¹]} {f : F}
    (h : S.IsPointedExpansion m P f) :
    ∃ (s : Finset (ex →₀ ℕ)) (c : (ex →₀ ℕ) → ℤ[T;T⁻¹]), 0 ∈ s ∧ c 0 = 1 ∧
      f = ∑ n ∈ s, LaurentPolynomial.eval₂ (Int.castRingHom k) v (c n) •
        S.M (m + seriesExponent S.B n) := by
  obtain ⟨h0, s, hs, hf⟩ := h
  refine ⟨s, fun n => P n * LaurentPolynomial.T (S.pairing m (seriesExponent S.B n)),
    by_contra fun h => one_ne_zero (h0.symm.trans (hs 0 h)), by simp [h0, seriesExponent_zero],
      hf.trans ?_⟩
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [S.M_mul_M, map_mul, LaurentPolynomial.eval₂_T, smul_smul]

/-- Monomials at exponents `m + B n` with coefficients adding to one at `n = 0` give a pointed
expansion. -/
theorem exists_isPointedExpansion_sum {m : ι → ℤ} {A : Type*} (s : Finset A)
    (d : A → ex →₀ ℕ) (c : A → ℤ[T;T⁻¹])
    (h1 : ∑ a ∈ s.filter (fun a => d a = 0), c a = 1) :
    ∃ P, S.IsPointedExpansion m P (∑ a ∈ s, LaurentPolynomial.eval₂ (Int.castRingHom k) v (c a) •
      S.M (m + seriesExponent S.B (d a))) := by
  classical
  refine ⟨fun n => (∑ a ∈ s.filter (fun a => d a = n), c a) *
    LaurentPolynomial.T (-S.pairing m (seriesExponent S.B n)),
    by simp [h1, seriesExponent_zero], s.image d, fun n hn => ?_, ?_⟩
  · dsimp only
    rw [Finset.sum_eq_zero fun a ha => absurd (Finset.mem_image.2
      ⟨a, (Finset.mem_filter.1 ha).1, (Finset.mem_filter.1 ha).2⟩) hn, zero_mul]
  · rw [← Finset.sum_fiberwise_of_maps_to fun a ha => Finset.mem_image_of_mem d ha]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [S.M_mul_M, map_mul, LaurentPolynomial.eval₂_T, smul_smul, mul_assoc, ← Units.val_mul,
      ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, mul_one, map_sum, Finset.sum_smul]
    exact Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.1 ha).2]

/-- A monomial has a pointed expansion at its exponent. -/
theorem exists_isPointedExpansion_M (S : QuantumSeed v F ex) (m : ι → ℤ) :
    ∃ P, S.IsPointedExpansion m P (S.M m) := by
  simpa [seriesExponent_zero] using exists_isPointedExpansion_sum (S := S) (m := m) {()}
    (fun _ => 0) (fun _ => 1) (by simp)

variable {m m' : ι → ℤ} {P P' : (ex →₀ ℕ) → ℤ[T;T⁻¹]} {f f' : F}

/-- Expansions pointed at exponents that pair to zero have a product pointed at the sum. -/
theorem IsPointedExpansion.exists_mul (h : S.IsPointedExpansion m P f)
    (h' : S.IsPointedExpansion m' P' f') (hm : S.pairing m m' = 0) :
    ∃ Q, S.IsPointedExpansion (m + m') Q (f * f') := by
  classical
  obtain ⟨s, c, hs, hc, rfl⟩ := h.exists_eq_sum
  obtain ⟨s', c', hs', hc', rfl⟩ := h'.exists_eq_sum
  obtain ⟨Q, hQ⟩ := exists_isPointedExpansion_sum (S := S) (m := m + m') (s ×ˢ s')
    (fun p => p.1 + p.2) (fun p => c p.1 * c' p.2 * LaurentPolynomial.T
      (S.pairing (m + seriesExponent S.B p.1) (m' + seriesExponent S.B p.2))) (by
    rw [show (s ×ˢ s').filter (fun p => p.1 + p.2 = 0) = {(0, 0)} from Finset.ext fun p => by
      simp only [Finset.mem_filter, Finset.mem_product, Finsupp.add_eq_zero_iff,
        Finset.mem_singleton, Prod.ext_iff]
      exact ⟨fun h => h.2, fun h => ⟨⟨by rw [h.1]; exact hs, by rw [h.2]; exact hs'⟩, h⟩⟩]
    simp [hc, hc', hm, seriesExponent_zero])
  refine ⟨Q, ?_⟩
  convert hQ using 1
  rw [Finset.sum_mul_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [smul_mul_smul_comm, S.M_mul_M, smul_smul, map_mul, map_mul, LaurentPolynomial.eval₂_T,
    seriesExponent_add, add_add_add_comm]

/-- Subtracting a multiple of an expansion pointed at another exponent `m + B t` keeps an
expansion pointed at `m`. -/
theorem IsPointedExpansion.exists_sub_zsmul {t : ex →₀ ℕ} (ht : t ≠ 0)
    (h : S.IsPointedExpansion m P f)
    (h' : S.IsPointedExpansion (m + seriesExponent S.B t) P' f') (a : ℤ) :
    ∃ Q, S.IsPointedExpansion m Q (f - a • f') := by
  classical
  obtain ⟨s, c, hs, hc, rfl⟩ := h.exists_eq_sum
  obtain ⟨s', c', -, -, rfl⟩ := h'.exists_eq_sum
  obtain ⟨Q, hQ⟩ := exists_isPointedExpansion_sum (S := S) (m := m) (s.disjSum s')
    (Sum.elim id (t + ·)) (Sum.elim c fun n => -(a • c' n)) (by
    rw [show (s.disjSum s').filter (fun p => Sum.elim id (t + ·) p = 0) = {Sum.inl 0} from
      Finset.ext fun p => by
        rcases p with n | n
        · simp only [Finset.mem_filter, Finset.inl_mem_disjSum, Sum.elim_inl, id_eq,
            Finset.mem_singleton, Sum.inl.injEq]
          exact ⟨fun h => h.2, fun h => ⟨by rw [h]; exact hs, h⟩⟩
        · simp [ht]]
    simp [hc])
  refine ⟨Q, ?_⟩
  convert hQ using 1
  rw [Finset.sum_disjSum, Finset.smul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun n _ => ?_)
  simp only [Sum.elim_inr, map_neg, map_zsmul, seriesExponent_add, add_assoc, neg_smul,
    smul_assoc]

/-- An element pointed at `g` in which the opposite of `g` also occurs has `-g = g + B t` for a
degree `t`. -/
theorem IsPointedExpansion.exists_seriesExponent_eq {g : ι → ℤ} (hg : g ≠ 0) {T : Set (ι → ℤ)}
    (h : S.IsPointedExpansion g P f)
    (hf : f - (S.M g + S.M (-g)) ∈ span k (S.M '' (T \ {g, -g}))) :
    ∃ t : ex →₀ ℕ, seriesExponent S.B t = -((2 : ℤ) • g) := by
  by_contra hne
  have : Nontrivial k := RingHom.domain_nontrivial (algebraMap k F)
  have hg' : g ≠ -g := fun e => hg (funext fun i => by
    have := congrFun e i
    simp only [Pi.neg_apply, Pi.zero_apply] at this ⊢
    omega)
  refine S.linearIndependent_M.notMem_span_image (s := ({α | α ≠ -g} : Set (ι → ℤ))) (x := -g)
    (fun h => h rfl) ?_
  rw [show S.M (-g) = f - S.M g - (f - (S.M g + S.M (-g))) by abel]
  refine sub_mem (sub_mem ?_ (M_mem_span_image hg'))
    (span_image_mono ?_ hf)
  swap
  · exact fun α hα e => hα.2 (Or.inr e)
  obtain ⟨s, c, -, -, rfl⟩ := h.exists_eq_sum
  refine sum_mem fun n _ => smul_mem _ _ (M_mem_span_image fun e => hne ⟨n, ?_⟩)
  rw [eq_sub_of_add_eq' e, two_smul]
  abel

/-- **Chebyshev polynomials of a pointed element.** If `f` is pointed at `g ≠ 0` and
`B t = -2 g`, then `Tₙ(f)` is pointed at `n g` for positive `n`. -/
theorem IsPointedExpansion.exists_chebyshev {g : ι → ℤ} (hg : g ≠ 0) {t : ex →₀ ℕ}
    (ht : seriesExponent S.B t = -((2 : ℤ) • g)) (h : S.IsPointedExpansion g P f) {n : ℕ}
    (hn : 1 ≤ n) :
    ∃ Q, S.IsPointedExpansion ((n : ℤ) • g) Q (aeval f (Chebyshev.C k n)) := by
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [seriesExponent_zero, eq_comm, neg_eq_zero, smul_eq_zero] at ht
    exact hg (ht.resolve_left two_ne_zero)
  have hpair : ∀ a : ℤ, S.pairing g (a • g) = 0 := fun a => by
    rw [S.pairing_smul_right, S.pairing_self, mul_zero]
  suffices ∀ n : ℕ,
      (∃ Q, S.IsPointedExpansion (((n + 1 : ℕ) : ℤ) • g) Q
        (aeval f (Chebyshev.C k ((n + 1 : ℕ) : ℤ)))) ∧
      ∃ Q, S.IsPointedExpansion (((n + 2 : ℕ) : ℤ) • g) Q
        (aeval f (Chebyshev.C k ((n + 2 : ℕ) : ℤ))) by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact (this n).1
  have hsub : ∀ a : ℤ, (a + 2) • g + seriesExponent S.B t = a • g := fun a => by
    rw [ht, add_smul]
    abel
  intro n
  induction n with
  | zero =>
    refine ⟨⟨P, by simpa using h⟩, ?_⟩
    obtain ⟨Q, hQ⟩ := h.exists_mul h (S.pairing_self g)
    obtain ⟨Q₀, hQ₀⟩ := exists_isPointedExpansion_M S (0 : ι → ℤ)
    have h2 := hQ.exists_sub_zsmul ht0 (P' := Q₀) (f' := S.M 0)
      (by rwa [ht, two_smul, add_neg_cancel]) 2
    simpa [← two_smul ℤ g, Chebyshev.C_two, S.M_zero, sq, map_ofNat] using h2
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    obtain ⟨⟨Q₁, h₁⟩, Q₂, h₂⟩ := ih
    obtain ⟨Q, hQ⟩ := h.exists_mul h₂ (hpair _)
    rw [show g + ((n + 2 : ℕ) : ℤ) • g = ((n + 1 + 2 : ℕ) : ℤ) • g by
      rw [show ((n + 1 + 2 : ℕ) : ℤ) = 1 + ((n + 2 : ℕ) : ℤ) by push_cast; ring, add_smul,
        one_smul]] at hQ
    have h3 := hQ.exists_sub_zsmul ht0 (P' := Q₁) (f' := aeval f (Chebyshev.C k ((n + 1 : ℕ) : ℤ)))
      (by rwa [show ((n + 1 + 2 : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ) + 2 by push_cast; rfl, hsub]) 1
    rwa [show ((n + 1 + 2 : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ) + 2 by push_cast; rfl,
      Chebyshev.C_add_two, map_sub, map_mul, aeval_X,
      show ((n + 1 : ℕ) : ℤ) + 1 = ((n + 2 : ℕ) : ℤ) by push_cast; ring, ← one_smul ℤ
        (aeval f (Chebyshev.C k ((n + 1 : ℕ) : ℤ)))]

/-- A product of elements pointed at exponents that pair to zero is pointed at their sum. -/
theorem exists_isPointedExpansion_list_prod {J : Type*} {x : J → F} {g : J → ι → ℤ}
    (hgg : ∀ i j, S.pairing (g i) (g j) = 0)
    (h : ∀ j, ∃ P, S.IsPointedExpansion (g j) P (x j)) :
    ∀ l : List J, ∃ P, S.IsPointedExpansion (l.map g).sum P (l.map x).prod
  | [] => by simpa [S.M_zero] using exists_isPointedExpansion_M S (0 : ι → ℤ)
  | j :: l => by
    obtain ⟨P, hP⟩ := h j
    obtain ⟨Q, hQ⟩ := exists_isPointedExpansion_list_prod hgg h l
    refine hP.exists_mul hQ ?_
    show S.pairingHom (g j) (l.map g).sum = 0
    rw [map_list_sum, List.map_map]
    exact List.sum_eq_zero fun a ha => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
      exact hgg j i

/-- **Pointedness of a product of Chebyshev polynomials.** If the `x j` are pointed at `g j` with
`-g j` among their exponents and `y` at `r`, these exponents pairing to zero, then the product of
`y` and the `T_(W j) (x j)` is pointed at `r + ∑ W j g j`. -/
theorem exists_isPointedExpansion_prod_chebyshev_mul {J : Type*} [Fintype J] {x : J → F}
    {g : J → ι → ℤ} {W : J → ℕ} (hW : ∀ j, 1 ≤ W j) (hg : ∀ j, g j ≠ 0)
    (ht : ∀ j, ∃ t : ex →₀ ℕ, seriesExponent S.B t = -((2 : ℤ) • g j))
    (hgg : ∀ i j, S.pairing (g i) (g j) = 0)
    (hx : ∀ j, ∃ P, S.IsPointedExpansion (g j) P (x j)) {y : F} {r : ι → ℤ}
    (hrg : ∀ j, S.pairing r (g j) = 0) (hy : S.IsPointedExpansion r P y) :
    ∃ Q, S.IsPointedExpansion (r + ∑ j, (W j : ℤ) • g j) Q
      ((Finset.univ.toList.map fun j => aeval (x j) (Chebyshev.C k (W j))).prod * y) := by
  obtain ⟨Q, hQ⟩ := exists_isPointedExpansion_list_prod (S := S)
    (g := fun j => (W j : ℤ) • g j) (x := fun j => aeval (x j) (Chebyshev.C k (W j)))
    (fun i j => by
      rw [S.pairing_smul_right, S.pairing_comm, S.pairing_smul_right, hgg, mul_zero, neg_zero,
        mul_zero])
    (fun j => by
      obtain ⟨t, ht⟩ := ht j
      obtain ⟨P, hP⟩ := hx j
      exact hP.exists_chebyshev (hg j) ht (hW j))
    Finset.univ.toList
  rw [Finset.sum_map_toList] at hQ
  rw [add_comm]
  refine hQ.exists_mul hy ?_
  rw [S.pairing_comm]
  change -S.pairingHom r _ = 0
  rw [map_sum, neg_eq_zero]
  exact Finset.sum_eq_zero fun j _ => by
    change S.pairing r _ = 0
    rw [S.pairing_smul_right, hrg, mul_zero]

end Canon.QuantumSeed
