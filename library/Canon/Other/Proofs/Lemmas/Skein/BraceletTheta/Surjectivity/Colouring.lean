import Canon.Other.Proofs.Lemmas.Skein.NormalColouring.EdgeVectors

/-!
# Every exponent from a colouring and the boundary

When no corner comes back to itself on turning, each boundary edge begins one fan, and its shifted
vector has corner coordinate `1` at the corners of that fan and `0` elsewhere. So a balanced vector
is, in exactly this way, the exponent of non-negative corner numbers that vanish somewhere in every
fan plus integers on the boundary edges: the least corner coordinates in their fans.

## Main results

* `Canon.TriangleGluing.exists_corners_add_boundary`
-/

noncomputable section

namespace Canon.TriangleGluing

variable {E F : Type*} (G : TriangleGluing E F) [Fintype F]
  (hc : ∀ c, ¬Relation.TransGen G.NextCorner c c)

include hc

/-- The corners before which a boundary edge has an end are those of the fan it begins: at each
corner exactly one boundary edge has one. -/
theorem exists_boundaryEdge_endsBefore (c : F × Fin 3) :
    ∃ e, G.IsBoundaryEdge e ∧ ∀ i, G.IsBoundaryEdge i →
      ((G.endsBefore i c).card = 0 ∧ i ≠ e ∨ (G.endsBefore i c).card = 1 ∧ i = e) := by
  classical
  have : IsTrans (F × Fin 3) (Relation.TransGen G.NextCorner) :=
    ⟨fun _ _ _ => Relation.TransGen.trans⟩
  have : Std.Irrefl (Relation.TransGen G.NextCorner) := ⟨hc⟩
  induction c using (Finite.wellFounded_of_trans_of_irrefl
    (Relation.TransGen G.NextCorner)).induction with
  | h c ih =>
    by_cases hp : ∃ p, G.NextCorner p c
    · obtain ⟨p, hp⟩ := hp
      obtain ⟨e, he, h⟩ := ih p (.single hp)
      refine ⟨e, he, fun i hi => ?_⟩
      have hne : G.side p.1 p.2 ≠ i := fun hpi => by
        obtain ⟨a, ha⟩ := Set.ncard_eq_one.1 hi
        exact hp.2 ((ha.subset (show (c.1, c.2 + 1) ∈ G.incidences i from hp.1.trans hpi)).trans
          (ha.subset (show p ∈ G.incidences i from hpi)).symm)
      rw [G.card_endsBefore_next hc (i := i) hp, if_neg hne, add_zero]
      exact h i hi
    · push Not at hp
      refine ⟨G.side c.1 (c.2 + 1), Set.ncard_eq_one.2 ⟨(c.1, c.2 + 1), Set.ext fun q => ?_⟩,
        fun i _ => ?_⟩
      · refine ⟨fun hq => by_contra fun hne => hp q ⟨Eq.symm hq, Ne.symm hne⟩, ?_⟩
        rintro rfl
        rfl
      · rw [G.card_endsBefore_first i hp]
        rcases eq_or_ne (G.side c.1 (c.2 + 1)) i with h | h
        · exact .inr ⟨if_pos h, h.symm⟩
        · exact .inl ⟨if_neg h, h.symm⟩

omit hc in
/-- A boundary edge has an end before some corner. -/
theorem exists_endsBefore_ne_zero {i : E} (hi : G.IsBoundaryEdge i) :
    ∃ c, (G.endsBefore i c).card ≠ 0 := by
  obtain ⟨h, rfl⟩ := G.exists_side_eq i
  refine ⟨prevSide h, fun h0 => ?_⟩
  have hp : ∀ p, ¬G.NextCorner p (prevSide h) := fun p hp => by
    obtain ⟨a, ha⟩ := Set.ncard_eq_one.1 hi
    have hs : ((prevSide h).1, (prevSide h).2 + 1) = h := nextSide_prevSide h
    refine hp.2 ?_
    rw [hs, ha.subset (show h ∈ G.incidences (G.side h.1 h.2) from rfl)]
    refine (ha.subset (show p ∈ G.incidences _ from ?_)).symm
    exact hp.1.symm.trans (congrArg (fun q : F × Fin 3 => G.side q.1 q.2) hs)
  have hs : G.side (prevSide h).1 ((prevSide h).2 + 1) = G.side h.1 h.2 :=
    congrArg (fun q : F × Fin 3 => G.side q.1 q.2) (nextSide_prevSide h)
  rw [G.card_endsBefore_first _ hp, if_pos hs] at h0
  exact one_ne_zero h0

variable [Fintype E]

/-- Every combination of shifted edges is the exponent of non-negative corner numbers, zero
somewhere in each fan, plus a combination of shifted boundary edges. -/
theorem exists_corners_add_boundary (r : E → ℤ) :
    ∃ (a : F × Fin 3 → ℕ) (k : E → ℤ), G.IsCornerData (fun c => (a c : ℤ)) ∧
      (∀ e, k e ≠ 0 → G.IsBoundaryEdge e) ∧
      (∀ e, G.IsBoundaryEdge e → ∃ c, (G.endsBefore e c).card ≠ 0 ∧ a c = 0) ∧
      G.edgeSum (fun c => (a c : ℤ)) + ∑ e, k e • G.edgeVector e =
        ∑ e, r e • G.edgeVector e := by
  classical
  set t : F × Fin 3 → ℤ := fun c => ∑ e, r e * ((G.endsBefore e c).card : ℤ) with ht
  let S : E → Finset (F × Fin 3) := fun e =>
    Finset.univ.filter fun c => (G.endsBefore e c).card ≠ 0
  have hS : ∀ {e}, G.IsBoundaryEdge e → (S e).Nonempty := fun he =>
    (G.exists_endsBefore_ne_zero he).imp fun c hc' => by simpa [S] using hc'
  let k : E → ℤ := fun e => if h : G.IsBoundaryEdge e then (S e).inf' (hS h) t else 0
  have hk : ∀ e, k e ≠ 0 → G.IsBoundaryEdge e := fun e he => by_contra fun h => he (dif_neg h)
  set u : F × Fin 3 → ℤ := fun c => t c - ∑ e, k e * ((G.endsBefore e c).card : ℤ) with hu
  -- at each corner the boundary takes away one least coordinate
  have hval : ∀ c, ∃ e, G.IsBoundaryEdge e ∧ c ∈ S e ∧ u c = t c - k e := fun c => by
    obtain ⟨e, he, h⟩ := G.exists_boundaryEdge_endsBefore hc c
    have he1 : (G.endsBefore e c).card = 1 := by
      rcases h e he with ⟨-, hne⟩ | ⟨h1, -⟩
      exacts [absurd rfl hne, h1]
    refine ⟨e, he, Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩, ?_⟩
    simp only [hu]
    rw [Finset.sum_eq_single e (fun i _ hi => ?_) (fun h => absurd (Finset.mem_univ e) h), he1,
      Nat.cast_one, mul_one]
    by_cases hki : k i = 0
    · rw [hki, zero_mul]
    · rcases h i (hk i hki) with ⟨h0, -⟩ | ⟨-, hie⟩
      · rw [h0, Nat.cast_zero, mul_zero]
      · exact absurd hie hi
  have hnn : ∀ c, 0 ≤ u c := fun c => by
    obtain ⟨e, he, hce, h⟩ := hval c
    rw [h, sub_nonneg]
    simp only [k, dif_pos he]
    exact Finset.inf'_le _ hce
  have hcd : ∀ s : E → ℤ, G.IsCornerData fun c => ∑ e, s e * ((G.endsBefore e c).card : ℤ) :=
    fun s p q e => by
      simp only [← Finset.sum_add_distrib, ← mul_add]
      exact Finset.sum_congr rfl fun i _ => congrArg (s i * ·)
        (G.isCornerData_endsBefore hc i p q e)
  have hcu : G.IsCornerData u := fun p q e => by
    have h₁ := hcd r p q e
    have h₂ := hcd k p q e
    simp only [hu, ht]
    linear_combination h₁ - h₂
  have hcast : (fun c => ((u c).toNat : ℤ)) = u := funext fun c => Int.toNat_of_nonneg (hnn c)
  refine ⟨fun c => (u c).toNat, k, by rw [hcast]; exact hcu, hk, fun e he => ?_, ?_⟩
  · obtain ⟨c, hcS, hmin⟩ := Finset.exists_mem_eq_inf' (hS he) t
    refine ⟨c, by simpa [S] using hcS, ?_⟩
    obtain ⟨e', he', hce', h⟩ := hval c
    obtain rfl : e' = e := by
      obtain ⟨e₀, -, h₀⟩ := G.exists_boundaryEdge_endsBefore hc c
      have key : ∀ {i}, G.IsBoundaryEdge i → c ∈ S i → i = e₀ := fun {i} hi hci => by
        rcases h₀ i hi with ⟨h0, -⟩ | ⟨-, h1⟩
        · exact absurd h0 (Finset.mem_filter.1 hci).2
        · exact h1
      rw [key he' hce', key he hcS]
    simp only [k, dif_pos he'] at h
    rw [hmin, sub_self] at h
    simp [h]
  · rw [hcast]
    funext x
    obtain ⟨q, rfl⟩ := G.exists_side_eq x
    rw [Pi.add_apply, edgeSum_side hcu q]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, G.edgeVector_side hc, mul_add,
      Finset.sum_add_distrib, hu, ht]
    ring

end Canon.TriangleGluing

end
