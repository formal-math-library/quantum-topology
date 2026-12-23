import Canon.Lemmas.Links2.PrincipalPart.NewPart
import Canon.Lemmas.Subfactor.Gap.GradedFinite
import Canon.Published2.PointedGraph.Depth.Sanity
import Canon.Published2.PointedGraph.InitialTriplePoint
import Canon.Published2.PrincipalPart.NewPart
import Canon.Published2.PrincipalPart.Sanity

/-!
# Tests for the new part of a level of a tower

For the rows `A i i ⊆ A i (i + 1) ⊆ ⋯` of a λ-lattice every level is the direct sum of the old and
the new part, the new part of a level is orthogonal to the old part of the level below, the
expectation onto the level below keeps the new part, and once a new part is zero all later ones are.

The minimal projections outside the old part, which make up the vertices of the principal graph, are
the minimal projections of the new part. The graph has an initial triple point at depth `n` exactly
when the new parts of the levels `0, …, n` are lines and the next one is a plane.

For the lattice of index two the new part of the level `2` is spanned by `1 - e 1`, and that of the
level `3` is zero.
-/

namespace Published2.PrincipalPart.NewPartSanity

open Module LambdaLattice

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

/-! ### Properties -/

/-- On the levels zero and one everything is new. -/
theorem mem_newPart_of_le_one (M : ℕ → StarSubalgebra ℂ 𝔄) (e : ℕ → 𝔄) {n : ℕ} (h : n ≤ 1) {y : 𝔄} :
    y ∈ newPart M e n ↔ y ∈ M n := by
  refine ⟨fun h => h.1, fun hy => ⟨hy, fun x hx => ?_⟩⟩
  rw [oldPart_eq_bot h, Submodule.mem_bot] at hx
  rw [hx, zero_mul, mul_zero]
  exact ⟨rfl, rfl⟩

/-! ### The rows of a λ-lattice -/

section Row

variable (L : LambdaLattice 𝔄) {i n k : ℕ} {M : ℕ → StarSubalgebra ℂ 𝔄} {e : ℕ → 𝔄}

/-- The Jones projections of a row lie in it, and they are self-adjoint. -/
theorem jones_mem (hM : ∀ k, M k = L.alg i (i + k)) (he : ∀ k, e k = L.e (i + k)) (n : ℕ) :
    e (n + 1) ∈ M (n + 2) ∧ star (e (n + 1)) = e (n + 1) := by
  rw [hM, he]
  exact ⟨L.alg_mono _ _ _ _ (by omega) (by omega) (L.e_mem (i + (n + 1)) (by omega)),
    (L.e_isStarProjection _ (by omega)).isSelfAdjoint⟩

/-- Every level is the direct sum of the old and the new part. -/
theorem oldPart_sup_newPart (hM : ∀ k, M k = L.alg i (i + k)) (he : ∀ k, e k = L.e (i + k))
    (n : ℕ) : oldPart M e n ⊔ newPart M e n = (M n).toSubmodule ∧
      Disjoint (oldPart M e n) (newPart M e n) := by
  have h1 (n : ℕ) := (jones_mem L hM he n).1
  have h2 (n : ℕ) := (jones_mem L hM he n).2
  have : FiniteDimensional ℂ (M n) := hM n ▸ L.alg_finite i (i + n)
  refine ⟨le_antisymm (sup_le (fun x => mem_of_mem_oldPart h1) fun x hx => hx.1) fun a ha => ?_,
    Submodule.disjoint_def.2 fun x => eq_zero_of_mem_oldPart L h2⟩
  obtain ⟨x, hx, hx'⟩ := exists_sub_mem_newPart L h1 h2 ha
  exact Submodule.mem_sup.2 ⟨x, hx, a - x, hx', by abel⟩

/-- The old parts increase. -/
theorem oldPart_le_succ (hM : ∀ k, M k = L.alg i (i + k)) (he : ∀ k, e k = L.e (i + k)) (n : ℕ) :
    oldPart M e n ≤ oldPart M e (n + 1) := by
  match n with
  | 0 | 1 => exact bot_le
  | n + 2 =>
    refine Submodule.span_le.2 ?_
    rintro _ ⟨x, hx, y, hy, rfl⟩
    have h : e (n + 1) * e (n + 2) * e (n + 1) = ((L.modulus : ℂ)⁻¹ ^ 2) • e (n + 1) := by
      rw [he, he]
      exact L.e_mul_e_succ_mul_e (i + (n + 1)) (by omega)
    have h' : e (n + 1) =
        ((L.modulus : ℂ)⁻¹ ^ 2)⁻¹ • (e (n + 1) * e (n + 2) * e (n + 1)) := by
      rw [h, smul_smul, inv_mul_cancel₀ L.inv_modulus_sq_ne_zero, one_smul]
    have hle : M (n + 2) ≤ M (n + 3) := by
      rw [hM, hM]
      exact L.alg_mono _ _ _ _ le_rfl (by omega)
    have h1 := hle (jones_mem L hM he n).1
    rw [h', mul_smul_comm, smul_mul_assoc]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x * e (n + 1), mul_mem (hle hx) h1,
      e (n + 1) * y, mul_mem h1 (hle hy), by simp only [mul_assoc]⟩)

/-- The new part of a level is orthogonal to the old part of the level below. -/
theorem mul_eq_zero (hM : ∀ k, M k = L.alg i (i + k)) (he : ∀ k, e k = L.e (i + k)) {x y : 𝔄}
    (hx : x ∈ oldPart M e n) (hy : y ∈ newPart M e (n + 1)) : x * y = 0 ∧ y * x = 0 :=
  hy.2 x (oldPart_le_succ L hM he n hx)

/-- The new part comes from the new part of the level below: the conditional expectation onto that
level carries the one into the other. -/
theorem cond_mem_newPart (hM : ∀ k, M k = L.alg i (i + k)) (he : ∀ k, e k = L.e (i + k)) {y : 𝔄}
    (hy : y ∈ newPart M e (n + 1)) : L.cond i (i + n) y ∈ newPart M e n := by
  refine ⟨hM n ▸ L.cond_mem _ _ _, fun x hx => ?_⟩
  have hx' : x ∈ L.alg i (i + n) :=
    hM n ▸ mem_of_mem_oldPart (fun n => (jones_mem L hM he n).1) hx
  have h := mul_eq_zero L hM he hx hy
  rw [← L.cond_mul_of_mem_left hx', ← L.cond_mul_of_mem_right y hx', h.1, h.2, map_zero]
  exact ⟨rfl, rfl⟩

/-- As soon as nothing is new on one level, nothing is new on any later one. -/
theorem newPart_eq_bot (hM : ∀ k, M k = L.alg i (i + k)) (he : ∀ k, e k = L.e (i + k))
    (h : newPart M e n = ⊥) (hk : n ≤ k) : newPart M e k = ⊥ := by
  induction k, hk using Nat.le_induction with
  | base => exact h
  | succ k _ ih =>
    refine (Submodule.eq_bot_iff _).2 fun y hy => L.eq_zero_of_tr_star_mul_self ?_
    have h1 := cond_mem_newPart L hM he (mul_mem_newPart (star_mem hy.1) hy)
    rw [ih, Submodule.mem_bot] at h1
    rw [← L.tr_cond i (i + k), h1, map_zero]

end Row

/-! ### The principal graph -/

section Graph

variable (L : LambdaLattice 𝔄) {k n : ℕ} {p q : 𝔄}

/-- The Jones projections are self-adjoint. -/
theorem star_e_succ (n : ℕ) : star (L.e (n + 1)) = L.e (n + 1) :=
  (L.e_isStarProjection _ (by omega)).isSelfAdjoint

/-- Link. The minimal projections that make up the vertices of depth `n` of the principal graph are
the minimal projections of the new part. -/
theorem notMem_basicIdeal_iff (hp : IsMinimalProjection (L.alg 0 n) p) :
    p ∉ L.basicIdeal n ↔ p ∈ newPart (L.alg 0) L.e n := by
  rw [← oldPart_eq_basicIdeal]
  exact notMem_oldPart_iff L L.e_succ_mem_alg_zero (star_e_succ L) hp

/-- If the simple summands of the new part are lines, then its dimension is the number of vertices
of this depth. -/
theorem finrank_newPart_eq_ncard (h : ∀ q ∈ newPart (L.alg 0) L.e k,
    IsMinimalProjection (L.alg 0 k) q → ∀ x ∈ L.alg 0 k, ∃ c : ℂ, x * q = c • q) :
    finrank ℂ (newPart (L.alg 0) L.e k) = {v : L.PrincipalVertex | v.1 = k}.ncard := by
  classical
  have := (L.finite_setOf_fst_eq k).fintype
  let r : {v : L.PrincipalVertex | v.1 = k} → 𝔄 := fun v => v.1.2.out.1
  have hr (v) : IsMinimalProjection (L.alg 0 k) (r v) ∧ r v ∈ newPart (L.alg 0) L.e k := by
    obtain ⟨h1, h2⟩ := L.isMinimalProjection_out v.1 v.2
    exact ⟨h1, (notMem_basicIdeal_iff L h1).1 h2⟩
  have hrr (v w) : r v * r w = if v = w then r v else 0 := by
    split_ifs with hvw
    · rw [← hvw, (hr v).1.2.1.isIdempotentElem.eq]
    · exact L.out_mul_out_eq_zero v.2 w.2 fun h => hvw (Subtype.ext h)
  have hspan : Submodule.span ℂ (Set.range r) = newPart (L.alg 0) L.e k := by
    refine le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 fun v => (hr v).2))
      fun y hy => ?_
    have hz : y - ∑ v, r v * y ∈ newPart (L.alg 0) L.e k :=
      sub_mem hy (sum_mem fun v _ => mul_mem_newPart (hr v).1.1 hy)
    have hz0 : y - ∑ v, r v * y = 0 := by
      by_contra h0
      have := L.alg_finite 0 k
      obtain ⟨b, hb, hq⟩ := exists_isMinimalProjection_mul L hz.1 h0
      obtain ⟨w, hw, u, hu, h1, h2⟩ := L.exists_vertex_projectionEquiv hq
        ((notMem_basicIdeal_iff L hq).2 (newPart_mul_mem hb hz))
      obtain ⟨hw1, hw2⟩ := hr ⟨w, hw⟩
      have h3 : r ⟨w, hw⟩ * (y - ∑ v, r v * y) = 0 := by
        simp only [mul_sub, Finset.mul_sum, ← mul_assoc, hrr, ite_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, if_true, sub_self]
      obtain ⟨c, hc⟩ := h _ hw2 hw1 _ (star_mem hu)
      have h4 : r ⟨w, hw⟩ * u = u := L.mul_eq_self_of_mul_star_self hw1.2.1 h2
      have h5 : star u = c • r ⟨w, hw⟩ := by
        rw [← hc, ← hw1.2.1.isSelfAdjoint.star_eq, ← star_mul, h4]
      have h6 : (y - ∑ v, r v * y) * b = c • u := by rw [← h1, h5, smul_mul_assoc, h4]
      refine hq.2.2.1 ?_
      rw [h6, ← h4, ← mul_smul_comm, ← h6, ← mul_assoc, h3, zero_mul]
    rw [sub_eq_zero.1 hz0]
    refine sum_mem fun v _ => ?_
    obtain ⟨c, hc⟩ := h _ (hr v).2 (hr v).1 _ (star_mem hy.1)
    have h7 : r v * y = star c • r v := by
      rw [← star_star (r v * y), star_mul, (hr v).1.2.1.isSelfAdjoint.star_eq, hc, star_smul,
        (hr v).1.2.1.isSelfAdjoint.star_eq]
    rw [h7]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, rfl⟩)
  have hind : LinearIndependent ℂ r := L.linearIndependent_out k
  rw [← hspan, finrank_span_eq_card hind, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

/-- In a new part of dimension at most two every simple summand is a line. -/
theorem exists_mul_eq_of_finrank_le (h : finrank ℂ (newPart (L.alg 0) L.e k) ≤ 2) {q : 𝔄}
    (hq : q ∈ newPart (L.alg 0) L.e k) (hqm : IsMinimalProjection (L.alg 0 k) q) {x : 𝔄}
    (hx : x ∈ L.alg 0 k) : ∃ c : ℂ, x * q = c • q := by
  by_contra! hc
  have := L.alg_finite 0 k
  have hfin : FiniteDimensional ℂ (L.alg 0 k).toSubalgebra.toSubmodule := L.alg_finite 0 k
  have hfin' : FiniteDimensional ℂ (newPart (L.alg 0) L.e k) :=
    Submodule.finiteDimensional_of_le (S₂ := (L.alg 0 k).toSubalgebra.toSubmodule) fun y hy => hy.1
  have hind : LinearIndependent ℂ ![q, x * q] :=
    (LinearIndependent.pair_iff' hqm.2.2.1).2 fun c h => hc c h.symm
  have hspan : Submodule.span ℂ (Set.range ![q, x * q]) = newPart (L.alg 0) L.e k := by
    refine Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨j, rfl⟩
      fin_cases j
      exacts [hq, mul_mem_newPart hx hq]
    · rwa [finrank_span_eq_card hind, Fintype.card_fin]
  have hqq := hqm.2.1.isIdempotentElem.eq
  have hright : ∀ z ∈ newPart (L.alg 0) L.e k, z * q = z := fun z hz => by
    rw [← hspan] at hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j, rfl⟩ := hz
      fin_cases j
      exacts [hqq, (mul_assoc x q q).trans (congrArg (x * ·) hqq)]
    | zero => exact zero_mul q
    | add a b _ _ ha hb => rw [add_mul, ha, hb]
    | smul c a _ ha => rw [smul_mul_assoc, ha]
  have h1 := congrArg star (hright _ (star_mem_newPart (star_e_succ L) (mul_mem_newPart hx hq)))
  rw [star_mul, star_star, hqm.2.1.isSelfAdjoint.star_eq, ← mul_assoc] at h1
  obtain ⟨c, hc'⟩ := hqm.2.2.2 x hx
  exact hc c (h1.symm.trans hc')

/-- The number of edges between two vertices of consecutive depths, from their representatives. -/
theorem adj_eq {v w : L.PrincipalVertex} (hv : v.1 = k) (hw : w.1 = k + 1) :
    L.principalGraph.adj v w = finrank ℂ (L.corner (k + 1) v.2.out.1 w.2.out.1) := by
  rw [← hw]
  exact if_pos (hw.trans (congrArg (· + 1) hv.symm))

/-- If the new part of the level `k` is a line and no vertex of depth `k` lies on a multiple edge to
a vertex of depth `k + 1`, then the simple summands of the next new part are lines. -/
theorem exists_mul_eq_of_adj_le (h : finrank ℂ (newPart (L.alg 0) L.e k) = 1)
    (hadj : ∀ v w : L.PrincipalVertex, v.1 = k → w.1 = k + 1 → L.principalGraph.adj v w ≤ 1) {q : 𝔄}
    (hq : q ∈ newPart (L.alg 0) L.e (k + 1)) (hqm : IsMinimalProjection (L.alg 0 (k + 1)) q) {x : 𝔄}
    (hx : x ∈ L.alg 0 (k + 1)) : ∃ c : ℂ, x * q = c • q := by
  have := L.alg_finite 0 k
  obtain ⟨⟨y, hy⟩, hy0, -⟩ := finrank_eq_one_iff'.1 h
  obtain ⟨b, hb, hyb⟩ := exists_isMinimalProjection_mul L hy.1 fun h0 => hy0 (Subtype.ext h0)
  obtain ⟨v, hv, -⟩ := L.exists_vertex_projectionEquiv hyb
    ((notMem_basicIdeal_iff L hyb).2 (newPart_mul_mem hb hy))
  obtain ⟨w, hw, hqw⟩ := L.exists_vertex_projectionEquiv hqm ((notMem_basicIdeal_iff L hqm).2 hq)
  obtain ⟨hp, hp'⟩ := L.isMinimalProjection_out v hv
  rw [notMem_basicIdeal_iff L hp] at hp'
  have hpk : v.2.out.1 ∈ L.alg 0 (k + 1) := L.mem_alg_zero_of_le (by omega) hp.1
  have hpp := hp.2.1.isIdempotentElem
  -- the representative of the vertex of depth `k` acts on the next new part as the unit
  have hunit : ∀ z ∈ newPart (L.alg 0) L.e (k + 1), v.2.out.1 * z = z := fun z hz => by
    obtain ⟨x₀, hx₀, hx₀'⟩ := exists_sub_mem_newPart (M := L.alg 0) (e := L.e) L
      L.e_succ_mem_alg_zero (star_e_succ L) (one_mem (L.alg 0 k))
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' ⟨_, hp'⟩ fun h0 =>
      hp.2.2.1 (congrArg Subtype.val h0)).1 h ⟨_, hx₀'⟩
    have hc' : c • v.2.out.1 = 1 - x₀ := congrArg Subtype.val hc
    have h1 := congrArg (· * v.2.out.1) hc'
    simp only [smul_mul_assoc, hpp.eq, sub_mul, one_mul, (hp'.2 x₀ hx₀).1, sub_zero] at h1
    rw [h1, eq_sub_iff_add_eq'] at hc'
    have h2 : x₀ * z = 0 := (hz.2 x₀ (by
      rw [oldPart_eq_basicIdeal] at hx₀ ⊢
      exact L.basicIdeal_le_succ k hx₀)).1
    calc v.2.out.1 * z = (x₀ + v.2.out.1) * z := by rw [add_mul, h2, zero_add]
      _ = z := by rw [hc', one_mul]
  have hfr : finrank ℂ (L.corner (k + 1) v.2.out.1 q) ≤ 1 := by
    have h1 := hadj v w hv hw
    rw [adj_eq L hv hw] at h1
    have hw' := (L.isMinimalProjection_out w hw).1.2.1.isIdempotentElem
    rwa [L.finrank_corner_eq_of_projectionEquiv (k + 1) hpp hqm.2.1.isIdempotentElem hpp hw'
      (.refl _ hpk hp.2.1) hqw]
  have := L.finiteDimensional_corner (k + 1) v.2.out.1 q
  obtain ⟨⟨u, hu⟩, hu'⟩ := finrank_le_one_iff.1 hfr
  obtain ⟨c₁, h₁⟩ := hu' ⟨q, (L.mem_corner _).2 ⟨1, one_mem _, by rw [mul_one, hunit q hq]⟩⟩
  obtain ⟨c₂, h₂⟩ := hu' ⟨x * q, (L.mem_corner _).2 ⟨x, hx, by
    rw [mul_assoc, hunit _ (mul_mem_newPart hx hq)]⟩⟩
  have h₁' : c₁ • u = q := congrArg Subtype.val h₁
  have h₂' : c₂ • u = x * q := congrArg Subtype.val h₂
  have hc₁ : c₁ ≠ 0 := fun h0 => hqm.2.2.1 (by rw [← h₁', h0, zero_smul])
  exact ⟨c₂ * c₁⁻¹, by rw [← h₂', ← h₁', smul_smul, mul_assoc, inv_mul_cancel₀ hc₁, mul_one]⟩

/-- A new part of dimension at most two allows no multiple edge from the level below. -/
theorem adj_le_one {v w : L.PrincipalVertex} (hv : v.1 = k) (hw : w.1 = k + 1)
    (h : finrank ℂ (newPart (L.alg 0) L.e (k + 1)) ≤ 2) : L.principalGraph.adj v w ≤ 1 := by
  rw [adj_eq L hv hw]
  obtain ⟨hq, hq'⟩ := L.isMinimalProjection_out w hw
  refine finrank_le_one ⟨v.2.out.1 * 1 * w.2.out.1, (L.mem_corner _).2 ⟨1, one_mem _, rfl⟩⟩ ?_
  rintro ⟨y, hy⟩
  obtain ⟨x, hx, rfl⟩ := (L.mem_corner _).1 hy
  obtain ⟨c, hc⟩ := exists_mul_eq_of_finrank_le L h ((notMem_basicIdeal_iff L hq).1 hq') hq hx
  exact ⟨c, Subtype.ext (by
    show c • (v.2.out.1 * 1 * w.2.out.1) = v.2.out.1 * x * w.2.out.1
    rw [mul_assoc _ x, hc, mul_one, mul_smul_comm])⟩

/-- **Link with initial triple points.** The principal graph has an initial triple point at depth
`n` exactly when the new parts of the levels `0, …, n` are lines and that of the level `n + 1` is
a plane. -/
theorem hasInitialTriplePoint_iff : PointedGraph.HasInitialTriplePoint L.principalGraph n ↔
    0 < n ∧ (∀ k ≤ n, finrank ℂ (newPart (L.alg 0) L.e k) = 1) ∧
      finrank ℂ (newPart (L.alg 0) L.e (n + 1)) = 2 := by
  have hone (k : ℕ) : (∃! v : L.PrincipalVertex, v.1 = k) ↔
      {v : L.PrincipalVertex | v.1 = k}.ncard = 1 := by
    rw [Set.ncard_eq_one]
    refine exists_congr fun v => ⟨fun h => ?_, fun h => ?_⟩
    · exact Set.eq_singleton_iff_unique_mem.2 h
    · exact Set.eq_singleton_iff_unique_mem.1 h
  have hloop (v : L.PrincipalVertex) : L.principalGraph.adj v v = 0 :=
    L.principalGraph_adj_eq_zero_of_fst_eq v v rfl
  simp only [PointedGraph.HasInitialTriplePoint, PointedGraph.DepthSanity.depth_principalGraph,
    hone, Nat.cast_inj, Nat.cast_le, hloop, true_and]
  norm_cast
  refine and_congr_right fun hn => ⟨fun ⟨h1, h2, h3⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
  · have step (k : ℕ) (hk : k ≤ n) (h : finrank ℂ (newPart (L.alg 0) L.e k) = 1) :=
      finrank_newPart_eq_ncard L fun q hq hqm x hx =>
        exists_mul_eq_of_adj_le L h (fun v w hv _ => h3 v (hv.trans_le hk) w) hq hqm hx
    have key : ∀ k ≤ n, finrank ℂ (newPart (L.alg 0) L.e k) = 1 := fun k hk => by
      induction k with
      | zero =>
        refine (finrank_newPart_eq_ncard L fun q _ _ x hx => ?_).trans (h1 0 hk)
        rw [L.alg_eq_bot 0 0 le_rfl, StarSubalgebra.mem_bot] at hx
        obtain ⟨c, rfl⟩ := hx
        exact ⟨c, by rw [Algebra.smul_def]⟩
      | succ k ih => exact (step k (by omega) (ih (by omega))).trans (h1 _ hk)
    exact ⟨key, (step n le_rfl (key n le_rfl)).trans h2⟩
  · have hcard (k : ℕ) (hk : finrank ℂ (newPart (L.alg 0) L.e k) ≤ 2) :=
      finrank_newPart_eq_ncard L fun q hq hqm x hx => exists_mul_eq_of_finrank_le L hk hq hqm hx
    have hle (k : ℕ) (hk : k ≤ n + 1) : finrank ℂ (newPart (L.alg 0) L.e k) ≤ 2 := by
      obtain hk | rfl := Nat.le_succ_iff.1 hk
      exacts [(h1 k hk).trans_le one_le_two, h2.le]
    refine ⟨fun k hk => (hcard k (hle k (by omega))).symm.trans (h1 k hk),
      (hcard _ (hle _ le_rfl)).symm.trans h2, fun v hv w => ?_⟩
    by_cases hvw : w.1 = v.1 + 1
    · exact adj_le_one L rfl hvw (hle _ (by omega))
    by_cases hwv : v.1 = w.1 + 1
    · rw [L.principalGraph.adj_comm]
      exact adj_le_one L rfl hwv (hle _ (by omega))
    · exact (L.principalGraph_adj_eq_zero v w hvw hwv).trans_le zero_le_one

end Graph

/-! ### Examples -/

/-- The new part of the level two of the lattice of index two is the line of the projection
`1 - e 1`. -/
theorem indexTwo_newPart_two :
    newPart (indexTwo.alg 0) indexTwo.e 2 = Submodule.span ℂ {1 - indexTwo.e 1} := by
  obtain ⟨hp, hp'⟩ := indexTwo_isMinimalProjection_one_sub_e
  refine le_antisymm (fun y hy => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2
    ((notMem_basicIdeal_iff indexTwo hp).1 hp'))
  obtain ⟨h1, h2⟩ := hy.2 _ (jones_mem_oldPart 0)
  obtain ⟨c, hc⟩ := hp.2.2.2 y hy.1
  refine Submodule.mem_span_singleton.2 ⟨c, ?_⟩
  rw [← hc, sub_mul, one_mul, h1, sub_zero, mul_sub, mul_one, h2, sub_zero]

/-- The new part of the level three of the lattice of index two is zero: its principal graph ends
with the level two. -/
theorem indexTwo_newPart_three : newPart (indexTwo.alg 0) indexTwo.e 3 = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun y hy => eq_zero_of_mem_oldPart indexTwo (star_e_succ indexTwo) (by
    rw [oldPart_eq_basicIdeal]
    exact indexTwo_mem_basicIdeal le_rfl hy.1) hy

/-- The new part of the level one of the tensor lattice of modulus `n` is the algebra of all `n × n`
matrices: the principal graph has a multiple edge. -/
theorem tensorLattice_newPart_one (n : ℕ) [NeZero n] :
    finrank ℂ (newPart ((tensorLattice n).alg 0) (tensorLattice n).e 1) = n ^ 2 := by
  have h : newPart ((tensorLattice n).alg 0) (tensorLattice n).e 1 =
      (TensorTower.loc n (Finset.Ico 0 1)).toSubalgebra.toSubmodule :=
    Submodule.ext fun y => mem_newPart_of_le_one _ _ le_rfl
  rw [h]
  exact (TensorTower.finrank_loc _).trans (by rw [Nat.card_Ico, pow_one])

end Published2.PrincipalPart.NewPartSanity
