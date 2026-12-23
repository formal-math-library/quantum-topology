import Canon.Other.Proofs.Lemmas.Subfactor.CornerCount
import Canon.Other.Proofs.Lemmas.Subfactor.EvenPartDimensions.RowWeights
import Canon.Other.Proofs.Lemmas.Subfactor.IndexGap.TowerLevelGraph
import Canon.Other.Proofs.Lemmas.Subfactor.PopaClassification.GraphFolner
import Canon.Other.Proofs.Lemmas.Subfactor.TowerRowData

/-!
# Følner sets at one level of a row

A Følner set of the principal graph of an amenable subfactor gives, at an even level of the row of
higher relative commutants above it, minimal projections most of whose squared trace is carried
by those whose neighbours are all among them.

## Main results

* `Canon.Subfactor.JonesTower.exists_folnerLevel`

## See more

S. Popa, *Classification of amenable subfactors of type II*, Acta Math. 172 (1994).
-/

noncomputable section

open scoped ComplexOrder ENNReal
open Module

universe u

namespace Canon.Subfactor

section Row

variable {A : ℕ → Type u} [∀ k, Ring (A k)] [∀ k, Algebra ℂ (A k)] [∀ k, StarRing (A k)]
  {e : ∀ k, A (k + 2)} {ι : ∀ k, A k →⋆ₐ[ℂ] A (k + 1)} {φ : ∀ k, A k →ₗ[ℂ] ℂ} {τ : ℝ}
  [∀ k, FiniteDimensional ℂ (A k)] [∀ k, StarModule ℂ (A k)]

/-- Minimal projections joined by an element of the next algebra have vertices with a common
neighbour. -/
theorem IsRowData.exists_common_neighbour (h : IsRowData e ι φ τ)
    (h₀ : IsMinimalProjection (1 : A 0)) {k : ℕ} {q p : A k} (hq : IsMinimalProjection q)
    (hp : IsMinimalProjection p) {C : A (k + 1)} (hne : ι k q * C * ι k p ≠ 0) :
    ∃ y, (principalPart e ι h₀).mult (h.foldVertex k p hp) y ≠ 0 ∧
      (principalPart e ι h₀).mult y (h.foldVertex k q hq) ≠ 0 := by
  obtain ⟨r, Q, hQ, horth, hsum⟩ := exists_isMinimalProjection_sum_eq (hp.1.map (ι k))
  obtain ⟨j, hj⟩ : ∃ j, ι k q * C * Q j ≠ 0 := by
    by_contra! hall
    rw [← hsum, Finset.mul_sum] at hne
    exact hne (Finset.sum_eq_zero fun j _ => hall j)
  have hpQ : ι k p * Q j = Q j := by
    rw [← hsum, Finset.sum_mul, Finset.sum_eq_single j (fun l _ hl => horth l j hl) (by simp),
      (hQ j).1.isIdempotentElem.eq]
  have hedge : ∀ (s : A k) (hs : IsMinimalProjection s) (x : A (k + 1)),
      ι k s * x * Q j ≠ 0 → (principalPart e ι h₀).mult (h.foldVertex k s hs)
        (h.foldVertex (k + 1) (Q j) (hQ j)) ≠ 0 := fun s hs x hx => by
    have h1 := one_le_finrank_cornerSubspace hx
    rw [h.finrank_cornerSubspace_foldVertex k s (Q j) hs (hQ j)] at h1
    exact Nat.one_le_iff_ne_zero.1 h1
  refine ⟨_, hedge p hp 1 (by rw [mul_one, hpQ]; exact (hQ j).2.1), ?_⟩
  exact fun h0 => hedge q hq C hj ((PointedGraph.mult_comm _ _ _).trans h0)

/-- A minimal projection whose vertex is below its level lies in the basic ideal. -/
theorem IsRowData.mem_basicIdeal_of_foldVertex_lt (h : IsRowData e ι φ τ) {k : ℕ} {q : A k}
    (hq : IsMinimalProjection q) (hlt : (h.foldVertex k q hq).1 < k) : q ∈ basicIdeal e k := by
  by_contra hI
  rw [h.foldVertex_new hq hI] at hlt
  exact lt_irrefl _ hlt

end Row

open FiniteVonNeumannAlgebra

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]

namespace JonesTower

variable {N : Subfactor M} (T : N.JonesTower)

/-- For a principal graph of norm `√[M : N]` there are, in some even level of its row, inequivalent
minimal projections, most of whose squared trace is carried by a set `K` of them, such that those
in `K` lie in the basic ideal of the next level and every minimal projection joined to one in `K`
by the next level is equivalent to one of the family. -/
theorem exists_folnerLevel (hT : T.principalGraph.graphNorm ^ 2 = N.index) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (m r : ℕ) (p : Fin r → T.evenRow m) (K : Finset (Fin r)), Even m ∧ 2 ≤ m ∧ K.Nonempty ∧
      (∀ k, IsMinimalProjection (p k)) ∧ (∀ k k', k ≠ k' → ∀ a, p k * a * p k' = 0) ∧
      (∑ k ∈ Kᶜ, (tr (p k : T.obj m)).re ^ 2 ≤ δ * ∑ k ∈ K, (tr (p k : T.obj m)).re ^ 2) ∧
      ∀ k ∈ K, T.commutantIncl m.zero_le (p k) ∈
          basicIdeal (A := T.evenRow) (fun j => T.commutantProj (Nat.zero_le j)) (m + 1) ∧
        ∀ q : T.evenRow m, IsMinimalProjection q →
          (∃ a, T.commutantIncl m.zero_le q * a * T.commutantIncl m.zero_le (p k) ≠ 0) →
            ∃ l v, star v * v = p l ∧ v * star v = q := by
  classical
  have := T.finiteDimensional_evenRow
  have h := T.isRowData_evenRow
  have h₀ := T.isMinimalProjection_one 0
  set w : T.principalGraph.V → ℝ := fun x => IsRowData.vertexWeight T.delta
    (fun j => T.commutantTr (Nat.zero_le j)) h.trace_mul_comm x.1 x.2
  have hfin : ∀ x : T.principalGraph.V, {y | T.principalGraph.mult x y ≠ 0}.Finite := fun x => by
    have := h.finite_vertices
    refine (((Finset.range (x.1 + 2)).finite_toSet).biUnion fun j _ =>
      Set.finite_range (fun a => (⟨j, a⟩ : T.principalGraph.V))).subset fun y hy => ?_
    refine Set.mem_biUnion (x := y.1) (Finset.mem_range.2 ?_) ⟨y.2, rfl⟩
    rcases IsRowData.eq_succ_of_mult_ne_zero hy with h1 | h1 <;> omega
  have hnorm' : T.principalGraph.graphNorm = ENNReal.ofReal T.delta := by
    refine (ENNReal.pow_right_strictMono two_ne_zero).injective ?_
    show T.principalGraph.graphNorm ^ 2 = ENNReal.ofReal T.delta ^ 2
    rw [hT, ← ENNReal.ofReal_pow T.delta_pos.le, T.delta_sq,
      ENNReal.ofReal_toReal fun htop => by simpa [htop] using inv_pos.1 T.inv_index_pos]
  obtain ⟨K₀, K', hne, hsub, hcol, hnbr, hweight⟩ := PointedGraph.exists_folner T.principalGraph
    w T.delta T.delta_pos (fun x => decide (Even x.1))
    (fun x y hxy => by
      simp only [ne_eq, decide_eq_decide]
      rcases IsRowData.eq_succ_of_mult_ne_zero hxy with h1 | h1 <;>
        · rw [h1, Nat.even_add_one]
          tauto)
    (fun x => IsRowData.vertexWeight_pos h.trace_pos _ T.delta_pos x.1 x.2) hfin
    (h.tsum_mult_vertexWeight T.delta_sq_mul_inv h₀) hnorm' hδ
  have heven : ∀ x ∈ K', Even x.1 := fun x hx =>
    decide_eq_true_iff.1 ((hcol x hx).trans (decide_eq_true Even.zero))
  obtain ⟨m, hm, hlevel⟩ : ∃ m, Even m ∧ ∀ x ∈ K', x.1 ≤ m :=
    ⟨2 * K'.sup fun x => x.1, even_two_mul _, fun x hx =>
      (Finset.le_sup (f := fun x : T.principalGraph.V => x.1) hx).trans (by omega)⟩
  let v : Fin K'.card → T.principalGraph.V := fun l => K'.equivFin.symm l
  have hv : ∀ l, v l ∈ K' := fun l => (K'.equivFin.symm l).2
  have hvinj : Function.Injective v := fun l l' hll =>
    K'.equivFin.symm.injective (Subtype.ext hll)
  choose P hP hPv using fun l => h.exists_foldVertex (m + 2) (v l)
    ((hlevel _ (hv l)).trans (by omega))
    (by rw [Nat.even_iff.1 (heven _ (hv l)), Nat.add_mod_right, Nat.even_iff.1 hm])
  set K : Finset (Fin K'.card) := Finset.univ.filter fun l => v l ∈ K₀
  refine ⟨m + 2, K'.card, P, K, hm.add even_two, Nat.le_add_left 2 m, ?_, hP, fun k k' hkk X => ?_,
    ?_, fun k hk => ⟨?_, ?_⟩⟩
  · obtain ⟨x, hx⟩ := hne
    exact ⟨K'.equivFin ⟨x, hsub hx⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [v, hx]⟩⟩
  · by_contra hne'
    have heq := (h.foldVertex_eq_iff _ _ _ (hP k') (hP k)).2
      ((hP k').exists_partialIsometry_of_ne_zero (h.trace_pos _) (hP k) hne')
    rw [hPv, hPv] at heq
    exact hkk (hvinj heq.symm)
  · have hpow : ∀ l, T.delta ^ (m + 2) * (T.commutantTr (Nat.zero_le (m + 2)) (P l)).re =
        w (v l) := fun l => by
      rw [h.pow_mul_re_trace_eq_vertexWeight T.delta_sq_mul_inv _ _ (hP l), hPv]
    have hall : ∑ l, w (v l) ^ 2 = ∑ x ∈ K', w x ^ 2 := by
      rw [← Finset.sum_coe_sort K', ← K'.equivFin.symm.sum_comp]
    have hsum : ∑ l ∈ K, w (v l) ^ 2 = ∑ x ∈ K₀, w x ^ 2 := by
      refine Finset.sum_bij (fun l _ => v l) (fun l hl => (Finset.mem_filter.1 hl).2)
        (fun l _ l' _ hll => hvinj hll) (fun x hx => ?_) fun l _ => rfl
      exact ⟨K'.equivFin ⟨x, hsub hx⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [v, hx]⟩,
        by simp [v]⟩
    have hmain : ∑ l ∈ Kᶜ, w (v l) ^ 2 ≤ δ * ∑ l ∈ K, w (v l) ^ 2 := by
      have := Finset.sum_compl_add_sum K fun l => w (v l) ^ 2
      rw [hall, hsum] at this
      rw [hsum]
      linarith
    simp only [← hpow, mul_pow, ← Finset.mul_sum, mul_left_comm δ] at hmain
    exact le_of_mul_le_mul_left hmain (pow_pos (pow_pos T.delta_pos _) _)
  · refine h.map_mem_basicIdeal (h.mem_basicIdeal_of_foldVertex_lt (hP k) ?_)
    rw [hPv]
    exact (hlevel _ (hv k)).trans_lt (by omega)
  · rintro q hq ⟨C, hC⟩
    obtain ⟨y, h1, h2⟩ := h.exists_common_neighbour h₀ hq (hP k) hC
    rw [hPv] at h1
    have hmem := hnbr _ (Finset.mem_filter.1 hk).2 y _ h1 h2
    refine ⟨K'.equivFin ⟨_, hmem⟩, ?_⟩
    exact (h.foldVertex_eq_iff _ _ _ (hP _) hq).1 (by rw [hPv]; simp [v])

end JonesTower

end Canon.Subfactor

end
