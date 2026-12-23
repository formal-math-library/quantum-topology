import Canon.PrincipalGraph.Dynkin
import Canon.PrincipalGraph.Haagerup
import Canon.PrincipalGraph.IndexBelowFive
import Canon.Published2.PointedGraph.Depth.Sanity
import Canon.Published2.PointedGraph.InitialTriplePoint

/-!
# Tests for initial triple points

Both graphs of the Haagerup pair and of the extended Haagerup pair have an initial triple point,
and so has every tree with three arms that is pointed at the end of one of them. The graph 3311,
which branches at a vertex with four edges, and the path without end have none.

An initial triple point is unique, its vertex has three edges, and isomorphisms keep it.
-/

namespace Published2.PointedGraph.InitialTriplePointSanity

open DepthSanity

universe u v

variable {V : Type u} {W : Type v}

/-- A finite graph whose depths are known: the condition becomes a count of vertices. -/
theorem iff_of_depth [Fintype V] (G : PointedGraph V) (d : V → ℕ) (h : ∀ v, depth G v = d v)
    (n : ℕ) : HasInitialTriplePoint G n ↔ 0 < n ∧
      (∀ k < n + 1, (Finset.univ.filter fun v => d v = k).card = 1) ∧
      (Finset.univ.filter fun v => d v = n + 1).card = 2 ∧
      ∀ v, d v ≤ n → G.adj v v = 0 ∧ ∀ w, G.adj v w ≤ 1 := by
  have h1 : {v | (d v : ℕ∞) = n + 1} = Finset.univ.filter fun v => d v = n + 1 := by
    ext v
    simp
    norm_cast
  simp only [HasInitialTriplePoint, h, h1, Set.ncard_coe_finset, Nat.cast_inj, Nat.cast_le,
    Fintype.existsUnique_iff_card_one, Nat.lt_succ_iff]

/-- Both graphs of the Haagerup pair have an initial triple point at depth `3`. -/
theorem haagerup : HasInitialTriplePoint PointedGraph.haagerup 3 ∧
    HasInitialTriplePoint PointedGraph.haagerupDual 3 := by
  have h1 (v : Fin 10) : depth PointedGraph.haagerup v = (![0, 1, 2, 3, 4, 5, 6, 4, 5, 6] v : ℕ) :=
    depth_eq _ _ rfl (by decide) (by decide) v
  have h2 (v : Fin 8) : depth PointedGraph.haagerupDual v = (![0, 1, 2, 3, 4, 4, 5, 5] v : ℕ) :=
    depth_eq _ _ rfl (by decide) (by decide) v
  exact ⟨(iff_of_depth _ _ h1 3).2 (by decide), (iff_of_depth _ _ h2 3).2 (by decide)⟩

/-- The first graph of the extended Haagerup pair has an initial triple point at depth `7`, and so
has the second. -/
theorem extendedHaagerup : HasInitialTriplePoint PointedGraph.extendedHaagerup 7 ∧
    HasInitialTriplePoint PointedGraph.extendedHaagerupDual 7 := by
  have h (v : Fin 14) : depth PointedGraph.extendedHaagerup v =
      (![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 8, 9, 10] v : ℕ) :=
    depth_eq _ _ rfl (by decide) (by decide) v
  exact ⟨(iff_of_depth _ _ h 7).2 (by decide),
    (iff_of_depth _ _ depth_extendedHaagerupDual 7).2 (by decide)⟩

/-- A tree with three arms of `p`, `q` and `r` edges, pointed at the end of the first arm, has an
initial triple point at depth `p`. -/
theorem threeArmTree {p q r : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) :
    HasInitialTriplePoint (PointedGraph.threeArmTree p q r) p := by
  have hadj (v w : Fin (p + q + r + 1)) : (PointedGraph.threeArmTree p q r).adj v w =
      if (v ≠ w ∧ (((v.val + 1 = w.val ∧ (w.val ≤ p + q ∨ p + q + 1 ≤ v.val)) ∨
        (v.val = p ∧ w.val = p + q + 1)) ∨ ((w.val + 1 = v.val ∧ (v.val ≤ p + q ∨
          p + q + 1 ≤ w.val)) ∨ (w.val = p ∧ v.val = p + q + 1)))) then 1 else 0 := by
    simp only [PointedGraph.threeArmTree, PointedGraph.ofSimpleGraph, SimpleGraph.adjMatrix_apply,
      SimpleGraph.fromRel_adj]
  have h (v : Fin (p + q + r + 1)) : depth (PointedGraph.threeArmTree p q r) v =
      (if v.val ≤ p + q then v.val else v.val - q : ℕ) := by
    refine depth_eq _ (fun v => if v.val ≤ p + q then v.val else v.val - q) ?_ ?_ ?_ v
    · exact if_pos (Nat.zero_le _)
    · intro v w hvw
      rw [hadj] at hvw
      split_ifs at hvw ⊢ <;> simp_all <;> omega
    · intro v hv
      have hv0 : v.val ≠ 0 := fun h => hv (Fin.ext h)
      by_cases h1 : v.val = p + q + 1
      · refine ⟨⟨p, by omega⟩, ?_, ?_⟩
        · rw [hadj, if_pos ⟨by rw [ne_eq, Fin.ext_iff]; simp; omega, by simp; omega⟩]
          norm_num
        · simp [h1]; omega
      · refine ⟨⟨v.val - 1, by omega⟩, ?_, ?_⟩
        · rw [hadj, if_pos ⟨by rw [ne_eq, Fin.ext_iff]; simp; omega, by simp; omega⟩]
          norm_num
        · simp; split_ifs <;> omega
  refine ⟨hp, fun k hk => ⟨⟨k, by omega⟩, ?_, fun w hw => ?_⟩, ?_, fun v _ => ⟨?_, fun w => ?_⟩⟩
  · show depth _ _ = _
    rw [h, if_pos (show k ≤ p + q by omega)]
  · replace hw : depth _ w = _ := hw
    rw [h, Nat.cast_inj] at hw
    refine Fin.ext ?_
    show w.val = k
    split_ifs at hw <;> omega
  · have h2 : {v | depth (PointedGraph.threeArmTree p q r) v = p + 1} =
        {⟨p + 1, by omega⟩, ⟨p + q + 1, by omega⟩} := by
      ext v
      rw [Set.mem_ofPred_eq, h, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff, Fin.ext_iff]
      norm_cast
      show _ ↔ v.val = p + 1 ∨ v.val = p + q + 1
      split_ifs <;> omega
    rw [h2, Set.ncard_pair (by rw [ne_eq, Fin.ext_iff]; simp; omega)]
  · rw [hadj, if_neg (fun h => h.1 rfl)]
  · rw [hadj]
    split_ifs <;> omega

/-- The graph 3311 has no initial triple point: it branches at a vertex with four edges. -/
theorem ghj3311 (n : ℕ) : ¬ HasInitialTriplePoint PointedGraph.ghj3311 n := by
  have h (v : Fin 9) : depth PointedGraph.ghj3311 v = (![0, 1, 2, 3, 4, 5, 6, 4, 4] v : ℕ) :=
    depth_eq _ _ rfl (by decide) (by decide) v
  rw [iff_of_depth _ _ h]
  rintro ⟨-, h1, h2, -⟩
  have hn : n < 6 := by
    by_contra hn
    have h3 : (Finset.univ.filter fun v => ![0, 1, 2, 3, 4, 5, 6, 4, 4] v = n + 1) = ∅ := by
      refine Finset.filter_false_of_mem fun v _ hv => ?_
      have : ∀ v : Fin 9, ![0, 1, 2, 3, 4, 5, 6, 4, 4] v ≤ 6 := by decide
      have := this v
      omega
    rw [h3] at h2
    exact absurd h2 (by decide)
  interval_cases n <;> revert h1 h2 <;> decide

/-- A multiple edge is allowed beyond the two vertices after the triple point, but not before: the
tree `0 — 1 — {2, 3}` with a double edge from `2` to `4` has an initial triple point at depth `1`,
and the path `0 — 1 — 2` with two more vertices at `2` and a double edge from `0` to `1` has
none. -/
theorem double_edge (G H : PointedGraph (Fin 5)) (hG : G.base = 0) (hH : H.base = 0)
    (h1 : ∀ v w, G.adj v w = ![![0, 1, 0, 0, 0], ![1, 0, 1, 1, 0], ![0, 1, 0, 0, 2],
      ![0, 1, 0, 0, 0], ![0, 0, 2, 0, 0]] v w)
    (h2 : ∀ v w, H.adj v w = ![![0, 2, 0, 0, 0], ![2, 0, 1, 0, 0], ![0, 1, 0, 1, 1],
      ![0, 0, 1, 0, 0], ![0, 0, 1, 0, 0]] v w) :
    HasInitialTriplePoint G 1 ∧ ¬ HasInitialTriplePoint H 2 := by
  have h3 (v : Fin 5) : depth G v = (![0, 1, 2, 2, 3] v : ℕ) :=
    depth_eq G _ (by rw [hG]; rfl) (by simp only [h1]; decide) (by simp only [h1, hG]; decide) v
  have h4 (v : Fin 5) : depth H v = (![0, 1, 2, 3, 3] v : ℕ) :=
    depth_eq H _ (by rw [hH]; rfl) (by simp only [h2]; decide) (by simp only [h2, hH]; decide) v
  rw [iff_of_depth G _ h3, iff_of_depth H _ h4]
  simp only [h1, h2]
  decide

/-- The path without end has no initial triple point. -/
theorem dynkinAInfty (n : ℕ) : ¬ HasInitialTriplePoint PointedGraph.dynkinAInfty n := by
  rintro ⟨-, -, h, -⟩
  have h1 : {v | depth PointedGraph.dynkinAInfty v = n + 1} = {n + 1} := by
    ext v
    simp only [depth_dynkinAInfty, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    norm_cast
  rw [h1, Set.ncard_singleton] at h
  exact absurd h (by norm_num)

/-! ### Properties -/

/-- A graph has at most one initial triple point. -/
theorem unique {G : PointedGraph V} {m n : ℕ} (hm : HasInitialTriplePoint G m)
    (hn : HasInitialTriplePoint G n) : m = n := by
  by_contra hne
  wlog hlt : m < n generalizing m n
  · exact this hn hm (Ne.symm hne) (by omega)
  obtain ⟨v, hv⟩ := hn.2.1 (m + 1) hlt
  have h1 : {v | depth G v = m + 1} = {v} := by
    ext w
    refine ⟨fun hw => hv.2 w (by simpa using hw), ?_⟩
    rintro rfl
    simpa using hv.1
  have h2 := hm.2.2.1
  rw [h1, Set.ncard_singleton] at h2
  exact absurd h2 (by norm_num)

/-- A vertex of depth `k + 1` has a neighbour of depth `k`. -/
theorem exists_adj_of_depth_eq_succ (G : PointedGraph V) {v : V} {k : ℕ}
    (hv : depth G v = (k + 1 : ℕ)) : ∃ w, G.adj v w ≠ 0 ∧ depth G w = k := by
  obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_eq_coe ((SimpleGraph.edist_comm).trans hv)
  cases p with
  | nil => exact absurd hp (by simp)
  | @cons _ w _ h p =>
    have hadj : G.adj v w ≠ 0 := by
      obtain h | h := ((SimpleGraph.fromRel_adj _ _ _).1 h).2
      exacts [h, by rwa [G.adj_comm]]
    refine ⟨w, hadj, le_antisymm ?_ ?_⟩
    · rw [depth, SimpleGraph.edist_comm]
      refine (SimpleGraph.edist_le p).trans (Nat.cast_le.2 ?_)
      rw [SimpleGraph.Walk.length_cons] at hp
      omega
    · have h1 := depth_le_add_one G (v := w) (w := v) (by rwa [G.adj_comm])
      rw [hv, Nat.cast_add, Nat.cast_one] at h1
      exact (ENat.add_le_add_iff_right ENat.one_ne_top).1 h1

/-- The vertex at an initial triple point has three edges. -/
theorem sum_adj [Fintype V] {G : PointedGraph V} {n : ℕ} (h : HasInitialTriplePoint G n) {v : V}
    (hv : depth G v = n) : ∑ w, G.adj v w = 3 := by
  classical
  obtain ⟨h0, h1, h2, h3⟩ := h
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h4 (w : V) : G.adj v w =
      (if depth G w = n then 1 else 0) + if depth G w = (n + 1 : ℕ) + 1 then 1 else 0 := by
    by_cases hw : G.adj v w = 0
    · have h5 : depth G w ≠ n := fun h => by
        obtain ⟨u, hu, hu'⟩ := exists_adj_of_depth_eq_succ G hv
        exact hu ((h1 n (by omega)).unique hu' h ▸ hw)
      have h6 : depth G w ≠ (n + 1 : ℕ) + 1 := fun h => by
        obtain ⟨u, hu, hu'⟩ := exists_adj_of_depth_eq_succ G (h.trans (by norm_cast))
        rw [(h1 (n + 1) le_rfl).unique hu' hv, G.adj_comm] at hu
        exact hu hw
      rw [hw, if_neg h5, if_neg h6]
    · have h5 := depth_le_add_one G hw
      have h6 := depth_le_add_one G (v := w) (w := v) (by rwa [G.adj_comm])
      rw [hv] at h5 h6
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1
        (ne_top_of_le_ne_top (ENat.natCast_ne_top (n + 1 + 1)) (h5.trans_eq (by norm_cast)))
      have h7 : m ≠ n + 1 := by
        rintro rfl
        exact hw ((h1 (n + 1) le_rfl).unique hv hm.symm ▸ (h3 v hv.le).1)
      have h8 := (h3 v hv.le).2 w
      rw [← hm] at h5 h6 ⊢
      norm_cast at h5 h6 ⊢
      split_ifs <;> omega
  have h5 : ∑ w, (if depth G w = n then 1 else 0) = 1 := by
    rw [Finset.sum_boole, Nat.cast_id]
    exact (Fintype.existsUnique_iff_card_one _).1 (h1 n (by omega))
  have h6 : ∑ w, (if depth G w = (n + 1 : ℕ) + 1 then 1 else 0) = 2 := by
    rw [Finset.sum_boole, Nat.cast_id, ← h2, Set.ncard_eq_toFinset_card']
    simp
  rw [Finset.sum_congr rfl fun w _ => h4 w, Finset.sum_add_distrib, h5, h6]

/-- An isomorphism of pointed graphs keeps the initial triple point. -/
theorem of_isomorphic {G : PointedGraph V} {H : PointedGraph W} (h : G.Isomorphic H) {n : ℕ}
    (hG : HasInitialTriplePoint G n) : HasInitialTriplePoint H n := by
  obtain ⟨e, hb, he⟩ := h
  have hd := depth_equiv G H e hb he
  refine ⟨hG.1, fun k hk => ?_, ?_, fun v hv => ?_⟩
  · obtain ⟨v, hv, hv'⟩ := hG.2.1 k hk
    refine ⟨e v, (hd v).trans hv, fun w hw => ?_⟩
    rw [← hv' (e.symm w) ((hd _).symm.trans (by rwa [e.apply_symm_apply])), e.apply_symm_apply]
  · rw [← hG.2.2.1, ← Set.ncard_image_of_injective _ e.injective]
    congr 1
    ext w
    rw [e.image_eq_preimage_symm]
    simp [← hd]
  · obtain ⟨v, rfl⟩ := e.surjective v
    rw [hd] at hv
    refine ⟨(he v v).trans (hG.2.2.2 v hv).1, fun w => ?_⟩
    obtain ⟨w, rfl⟩ := e.surjective w
    exact (he v w).trans_le ((hG.2.2.2 v hv).2 w)

end Published2.PointedGraph.InitialTriplePointSanity
