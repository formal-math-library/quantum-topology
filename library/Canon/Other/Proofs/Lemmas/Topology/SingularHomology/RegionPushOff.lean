import Canon.Other.Proofs.Lemmas.Topology.PuncturedStarRegion
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.PuncturedRegion

/-!
# Chains pushed off parts of regions

A chain of an open set of a vector space, whose boundary misses compact parts of finitely many
disjoint contractible regions in it, each part pictured as a point of its region, differs by a
boundary of that open set from a chain off those parts.

## Main results

* `Canon.exists_boundary_eq_sub_pair`
* `Canon.exists_pushOff_regions`
* `Canon.exists_pushOff_regions_points`
-/

noncomputable section

open Set Module

namespace Canon

variable {X : Type} [TopologicalSpace X] {P Q : Set X} {n : ℕ}

/-- A chain of the union of two open sets with boundary in the first differs by a boundary there
from a sum of chains of each. -/
theorem exists_boundary_eq_sub_pair (hP : IsOpen P) (hQ : IsOpen Q)
    {c : singularChains X (n + 1)} (hc : c ∈ chainsWithin (P ∪ Q) (n + 1))
    (hcb : singularBoundary X n c ∈ chainsWithin P n) :
    ∃ p ∈ chainsWithin P (n + 1), ∃ q ∈ chainsWithin Q (n + 1),
      ∃ w ∈ chainsWithin (P ∪ Q) (n + 2), singularBoundary X (n + 1) w = c - (p + q) := by
  obtain ⟨y, rfl⟩ := exists_pushChain_eq hc
  let U : Bool → Set ↥(P ∪ Q) := fun i => cond i (Subtype.val ⁻¹' P) (Subtype.val ⁻¹' Q)
  have hy : singularBoundary _ n y ∈ chainsWithin (U true) n := by
    have := chainRestriction_mem_preimage (U := P ∪ Q) hcb
    rwa [← pushChain_singularBoundary, chainRestriction_pushChain] at this
  -- what subdivision changes
  have hD : ∀ {k : ℕ} {d : singularChains ↥(P ∪ Q) k}, d ∈ chainsWithin (U true) k →
      subdivideChain _ k d ∈ chainsWithin (U true) k ∧
        chainHomotopy _ k d ∈ chainsWithin (U true) (k + 1) := fun {k d} hd =>
    ⟨map_mem_of_mem_chainsOf _ (fun σ hσ => by
      rw [subdivideChain_toChain]; exact pushChain_mem σ (fun t => hσ ⟨t, rfl⟩) _) hd,
    map_mem_of_mem_chainsOf _ (fun σ hσ => by
      rw [chainHomotopy_toChain]; exact pushChain_mem σ (fun t => hσ ⟨t, rfl⟩) _) hd⟩
  have hr : ∀ r, ∃ w, ∃ p ∈ chainsWithin (U true) (n + 1),
      singularBoundary _ (n + 1) w = y - ((subdivideChain _ (n + 1))^[r] y + p) := fun r => by
    induction r with
    | zero => exact ⟨0, 0, zero_mem _, by simp⟩
    | succ r ih =>
      obtain ⟨w, p, hp, hw⟩ := ih
      set d := (subdivideChain _ (n + 1))^[r] y with hd
      have hdb : singularBoundary _ n d ∈ chainsWithin (U true) n := by
        rw [hd, singularBoundary_iterate_subdivideChain]
        clear hw hd
        induction r with
        | zero => simpa
        | succ r ihr => rw [Function.iterate_succ_apply']; exact (hD ihr).1
      have h := singularBoundary_chainHomotopy d
      refine ⟨w + chainHomotopy _ (n + 1) d, p + chainHomotopy _ n (singularBoundary _ n d),
        add_mem hp (hD hdb).2, ?_⟩
      rw [map_add, hw, Function.iterate_succ_apply', ← hd, eq_sub_of_add_eq h]
      abel
  obtain ⟨r, hsmall⟩ := (eventually_iterate_subdivideChain_mem (U := U)
    (bool_isOpen (hP.preimage continuous_subtype_val) (hQ.preimage continuous_subtype_val))
    (bool_cover (eq_univ_of_forall fun p => p.2)) y).exists
  obtain ⟨w, p, hp, hw⟩ := hr r
  generalize (subdivideChain _ (n + 1))^[r] y = d at hsmall hw
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_smallChains_pair (A := (Subtype.val ⁻¹' P : Set ↥(P ∪ Q)))
    (B := Subtype.val ⁻¹' Q) hsmall
  let ι₀ := subtypeInclusion (P ∪ Q)
  have hP' : MapsTo ι₀ (Subtype.val ⁻¹' P : Set ↥(P ∪ Q)) P := fun _ h => h
  have hQ' : MapsTo ι₀ (Subtype.val ⁻¹' Q : Set ↥(P ∪ Q)) Q := fun _ h => h
  refine ⟨pushChain ι₀ (n + 1) (a + p), pushChain_mem_chainsWithin ι₀ hP' (add_mem ha hp),
    pushChain ι₀ (n + 1) b, pushChain_mem_chainsWithin ι₀ hQ' hb,
    pushChain ι₀ (n + 2) w, pushChain_mem ι₀ (fun p => p.2) w, ?_⟩
  rw [← pushChain_singularBoundary, hw, map_sub, map_add, map_add, map_add]
  abel

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A chain whose boundary misses compact parts of disjoint punctured regions differs by a
boundary, in an open set that contains them, from a chain off the parts. -/
theorem exists_pushOff_regions {ι : Type*} (I : Finset ι) {W : Set E} (hW : IsOpen W)
    {R K : ι → Set E} (hR : ∀ s ∈ I, IsPuncturedRegion (R s) (K s) ∧ R s ⊆ W)
    (hdis : (I : Set ι).PairwiseDisjoint R) (hn : n + 2 < finrank ℝ E)
    {S : singularChains E (n + 2)} (hS : S ∈ chainsWithin W (n + 2))
    (hSb : singularBoundary E (n + 1) S ∈ chainsWithin (W \ ⋃ s ∈ I, K s) (n + 1)) :
    ∃ S' ∈ chainsWithin (W \ ⋃ s ∈ I, K s) (n + 2),
      singularBoundary E (n + 1) S' = singularBoundary E (n + 1) S ∧
      ∃ w ∈ chainsWithin W (n + 3), singularBoundary E (n + 2) w = S - S' := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨S, by simpa using hS, rfl, 0, zero_mem _, by simp⟩
  | @insert a I ha ih =>
    obtain ⟨⟨hRo, hRc, hKc, hKR, p, hp, ⟨g⟩⟩, hRW⟩ := hR a (Finset.mem_insert_self a I)
    have hsub : W \ ⋃ s ∈ insert a I, K s = (W \ ⋃ s ∈ I, K s) \ K a := by
      rw [Finset.set_biUnion_insert, union_comm, sdiff_sdiff]
    obtain ⟨S₁, hS₁, hS₁b, w₁, hw₁, hw₁b⟩ :=
      ih (fun s hs => hR s (Finset.mem_insert_of_mem hs))
        (hdis.subset (Finset.coe_subset.2 (Finset.subset_insert a I)))
        (chainsWithin_mono (sdiff_subset_sdiff_right (biUnion_subset_biUnion_left fun s hs =>
          Finset.mem_insert_of_mem hs)) hSb)
    rw [hsub] at hSb ⊢
    set WI := W \ ⋃ s ∈ I, K s
    have hWI : IsOpen WI := hW.sdiff (isClosed_biUnion_finset fun s hs =>
      (hR s (Finset.mem_insert_of_mem hs)).1.2.2.1.isClosed)
    have hRI : R a ⊆ WI := fun x hx => ⟨hRW hx, fun h => by
      obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 h
      exact Set.disjoint_left.1 (hdis (Finset.mem_insert_self a I)
        (Finset.mem_insert_of_mem hs) fun e => ha (e ▸ hs)) hx
        ((hR s (Finset.mem_insert_of_mem hs)).1.2.2.2.1 hxs)⟩
    obtain ⟨P, hP, Q, hQ, w₂, hw₂, hw₂b⟩ := exists_boundary_eq_sub_pair
      (hWI.sdiff hKc.isClosed) hRo (chainsWithin_mono (fun x hx => by
        by_cases h : x ∈ K a
        exacts [Or.inr (hKR h), Or.inl ⟨hx, h⟩]) hS₁) (hS₁b ▸ hSb)
    have hPQ : singularBoundary E (n + 1) P + singularBoundary E (n + 1) Q =
        singularBoundary E (n + 1) S := by
      have := congrArg (singularBoundary E (n + 1)) hw₂b
      rw [singularBoundary_boundary, map_sub, map_add] at this
      rw [← hS₁b, sub_eq_zero.1 this.symm]
    have hQb : singularBoundary E (n + 1) Q ∈ chainsWithin (R a \ K a) (n + 1) := by
      refine chainsWithin_mono (fun x (hx : x ∈ R a ∩ (WI \ K a)) =>
        (⟨hx.1, hx.2.2⟩ : x ∈ R a \ K a)) (mem_chainsWithin_inter
        (B := WI \ K a) (singularBoundary_mem_chainsWithin hQ) ?_)
      rw [eq_sub_of_add_eq' hPQ]
      exact sub_mem hSb (singularBoundary_mem_chainsWithin hP)
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hRo p hp
    set c := OpenPartialHomeomorph.univBall p ρ
    have hcs : c.source = univ := OpenPartialHomeomorph.univBall_source _ _
    have hcU : range c ⊆ R a := range_subset_iff.2 fun x => hball (by
      rw [← OpenPartialHomeomorph.univBall_target p hρ]
      exact c.map_source (by simp [hcs]))
    have hc0 : c (0 : E) = p := OpenPartialHomeomorph.univBall_apply_zero _ _
    obtain ⟨v, hv, hvQ⟩ := exists_boundary_eq_of_homeomorph_punctured (c := c) hRo
      (c.isOpenEmbedding hcs) hcU hn (A := K a) (g.trans (Homeomorph.setCongr (by rw [hc0])))
      hQb (singularBoundary_boundary Q)
    -- the difference bounds in the contractible region
    obtain ⟨d, hd⟩ := exists_pushChain_eq
      (sub_mem hQ (chainsWithin_mono sdiff_subset hv) : Q - v ∈ chainsWithin (R a) (n + 2))
    have hd0 : singularBoundary _ (n + 1) d = 0 := pushChain_subtypeInclusion_injective _ (by
      rw [pushChain_singularBoundary, hd, map_sub, hvQ, sub_self, map_zero])
    have := subsingleton_reducedHomology_of_contractible (X := R a) (n := n + 2)
    obtain ⟨e, he⟩ := reducedClass_eq_zero.1
      (Subsingleton.elim (reducedClass (⟨d, hd0⟩ : reducedCycles (R a) _)) 0)
    refine ⟨P + v, add_mem hP (chainsWithin_mono
      (fun x (hx : x ∈ R a \ K a) => (⟨hRI hx.1, hx.2⟩ : x ∈ WI \ K a)) hv), ?_,
      w₁ + w₂ + pushChain (subtypeInclusion (R a)) (n + 3) e, ?_, ?_⟩
    · rw [map_add, hvQ, hPQ]
    · refine add_mem (add_mem hw₁ (chainsWithin_mono (union_subset
        (sdiff_subset.trans sdiff_subset) hRW) hw₂)) ?_
      exact pushChain_mem _ (fun x => hRW x.2) e
    · rw [map_add, map_add, hw₁b, hw₂b, ← pushChain_singularBoundary, he, hd]
      abel

/-- The chain can moreover be pushed off finitely many points that miss its boundary. -/
theorem exists_pushOff_regions_points {ι : Type*} (I : Finset ι) {W : Set E} (hW : IsOpen W)
    {R K : ι → Set E} (hR : ∀ s ∈ I, IsPuncturedRegion (R s) (K s) ∧ R s ⊆ W)
    (hdis : (I : Set ι).PairwiseDisjoint R) (hn : n + 2 < finrank ℝ E) {P : Set E} (hP : P.Finite)
    {S : singularChains E (n + 2)} (hS : S ∈ chainsWithin W (n + 2))
    (hSb : singularBoundary E (n + 1) S ∈
      chainsWithin (W \ ((⋃ s ∈ I, K s) ∪ P)) (n + 1)) :
    ∃ S' ∈ chainsWithin (W \ ((⋃ s ∈ I, K s) ∪ P)) (n + 2),
      singularBoundary E (n + 1) S' = singularBoundary E (n + 1) S ∧
      ∃ w ∈ chainsWithin W (n + 3), singularBoundary E (n + 2) w = S - S' := by
  classical
  obtain ⟨S₁, hS₁, hS₁b, w₁, hw₁, hw₁b⟩ := exists_pushOff_regions I hW hR hdis hn hS
    (chainsWithin_mono (sdiff_subset_sdiff_right subset_union_left) hSb)
  set W₁ := W \ ⋃ s ∈ I, K s
  have hW₁ : IsOpen W₁ :=
    hW.sdiff (isClosed_biUnion_finset fun s hs => (hR s hs).1.2.2.1.isClosed)
  have hball : ∀ p, ∃ r : ℝ, 0 < r ∧ (p ∈ W₁ → Metric.ball p r ⊆ W₁) ∧
      ∀ q ∈ P, q ≠ p → 2 * r ≤ dist q p := fun p => by
    obtain ⟨r, hr, hrW⟩ : ∃ r > 0, p ∈ W₁ → Metric.ball p r ⊆ W₁ := by
      by_cases hp : p ∈ W₁
      · obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.1 hW₁ p hp
        exact ⟨r, hr, fun _ => h⟩
      · exact ⟨1, one_pos, fun h => absurd h hp⟩
    obtain ⟨d, hd, hdis'⟩ : ∃ d > 0, ∀ q ∈ P, q ≠ p → d ≤ dist q p := by
      obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.1 (hP.sdiff (t := {p})).isClosed.isOpen_compl p
        fun h => h.2 rfl
      exact ⟨d, hd, fun q hq hne => not_lt.1 fun hlt =>
        hball (Metric.mem_ball.2 hlt) ⟨hq, hne⟩⟩
    exact ⟨min r (d / 2), lt_min hr (half_pos hd),
      fun hp => (Metric.ball_subset_ball (min_le_left _ _)).trans (hrW hp),
      fun q hq hne => by linarith [min_le_right r (d / 2), hdis' q hq hne]⟩
  choose r hr hrW hrd using hball
  let J := (hP.inter_of_left W₁).toFinset
  have hJ : ∀ {p}, p ∈ J ↔ p ∈ P ∧ p ∈ W₁ := fun {p} => (hP.inter_of_left W₁).mem_toFinset
  obtain ⟨S₂, hS₂, hS₂b, w₂, hw₂, hw₂b⟩ := exists_pushOff_regions J hW₁
    (R := fun p => Metric.ball p (r p)) (K := fun p => {p})
    (fun p hp => ⟨isPuncturedRegion_point p (hr p), hrW p (hJ.1 hp).2⟩)
    (fun p hp q hq hne => Metric.ball_disjoint_ball (by
      linarith [hrd q p (hJ.1 hp).1 hne, hrd p q (hJ.1 hq).1 (Ne.symm hne), dist_comm p q]))
    hn hS₁ (by
      rw [hS₁b]
      refine chainsWithin_mono ?_ hSb
      intro x hx
      refine ⟨⟨hx.1, fun h => hx.2 (Or.inl h)⟩, fun h => ?_⟩
      obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 h
      exact hx.2 (Or.inr (mem_singleton_iff.1 hxp ▸ (hJ.1 hp).1)))
  have hsub : W₁ \ ⋃ p ∈ J, {p} ⊆ W \ ((⋃ s ∈ I, K s) ∪ P) := fun x hx =>
    ⟨hx.1.1, fun h => h.elim hx.1.2 fun hP' =>
      hx.2 (mem_iUnion₂.2 ⟨x, hJ.2 ⟨hP', hx.1⟩, rfl⟩)⟩
  refine ⟨S₂, chainsWithin_mono hsub hS₂, hS₂b.trans hS₁b, w₁ + w₂,
    add_mem hw₁ (chainsWithin_mono sdiff_subset hw₂), ?_⟩
  rw [map_add, hw₁b, hw₂b]
  abel

end Canon

end
