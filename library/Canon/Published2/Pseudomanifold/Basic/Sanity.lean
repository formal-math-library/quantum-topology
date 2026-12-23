import Canon.Lemmas.Links2.Pseudomanifold.DualGraph
import Canon.Lemmas.SimplicialComplex.Examples
import Canon.Published2.PureComplex.Sanity
import Canon.Published2.Pseudomanifold.Boundary
import Canon.SimplicialComplex.SingularManifold

/-!
# Tests for pseudomanifolds and strongly connected complexes

The boundary of a simplex is a pseudomanifold and locally strongly connected. The simplex itself and
a point in dimension two are no pseudomanifolds; in dimension zero two points are one, and no other
number of points; the suspension of an infinite line is one that is not locally finite. Two
triangles with a common vertex are not strongly connected, and four triangles in a pinched ring are
strongly connected but not locally so. The star of a face is strongly connected exactly when its
link is. The dual graph of a pentagon is a cycle, and in a closed three-manifold every tetrahedron
has four neighbours. Pseudomanifolds have no boundary, and in dimension three singular manifolds are
pseudomanifolds.
-/

namespace Published2.Pseudomanifold.BasicSanity

open PureComplex

variable {V : Type*} {K : PreAbstractSimplicialComplex V} {n : ℕ}

/-- Example. The boundary of a simplex of dimension `n + 1` is a pseudomanifold of dimension `n`. -/
theorem isPseudomanifold_simplexBoundary {n : ℕ} {K : PreAbstractSimplicialComplex (Fin (n + 2))}
    (hK : ∀ s, s ∈ K.faces ↔ s.Nonempty ∧ s ≠ Finset.univ) : IsPseudomanifold K n := by
  have hcard (i : Fin (n + 2)) : ({i}ᶜ : Finset (Fin (n + 2))).card = n + 1 := by
    rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
    omega
  have hfacet (i : Fin (n + 2)) : {i}ᶜ ∈ facets K n := by
    refine ⟨(hK _).2 ⟨Finset.card_pos.1 (by rw [hcard]; omega), fun h => ?_⟩, hcard i⟩
    exact Finset.notMem_compl.2 (Finset.mem_singleton_self i) (h ▸ Finset.mem_univ i)
  refine ⟨fun s hs => ?_, fun r hr => ?_⟩
  · obtain ⟨i, hi⟩ : ∃ i, i ∉ s := by
      by_contra! h
      exact ((hK s).1 hs).2 (Finset.eq_univ_of_forall h)
    exact ⟨_, hfacet i, fun j hj => Finset.mem_compl.2 fun h =>
      hi (Finset.mem_singleton.1 h ▸ hj)⟩
  · have hr' : rᶜ.card = 2 := by
      rw [Finset.card_compl, hr.2, Fintype.card_fin]
      omega
    obtain ⟨i, j, hij, h⟩ := Finset.card_eq_two.1 hr'
    have hset : {s ∈ facets K n | r ⊆ s} = {{i}ᶜ, {j}ᶜ} := by
      ext s
      constructor
      · rintro ⟨hs, hrs⟩
        have hs' : sᶜ.card = 1 := by
          rw [Finset.card_compl, hs.2, Fintype.card_fin]
          omega
        obtain ⟨k, hk⟩ := Finset.card_eq_one.1 hs'
        have hk' : k ∈ ({i, j} : Finset (Fin (n + 2))) :=
          h ▸ Finset.compl_subset_compl.2 hrs (hk ▸ Finset.mem_singleton_self k)
        rw [← compl_compl s, hk]
        rcases Finset.mem_insert.1 hk' with rfl | hk'
        · exact .inl rfl
        · obtain rfl := Finset.mem_singleton.1 hk'
          exact .inr rfl
      · rw [← compl_compl r, h]
        rintro (rfl | rfl)
        · exact ⟨hfacet i, Finset.compl_subset_compl.2 (by simp)⟩
        · exact ⟨hfacet j, Finset.compl_subset_compl.2 (by simp)⟩
    rw [hset]
    exact Set.ncard_pair fun h => hij (Finset.singleton_injective (compl_injective h))

/-- Example. In the boundary of a simplex any two facets are neighbours. So it is strongly
connected, and it is also locally strongly connected. -/
theorem isStronglyConnected_simplexBoundary {n : ℕ} {K : PreAbstractSimplicialComplex (Fin (n + 2))}
    (hK : ∀ s, s ∈ K.faces ↔ s.Nonempty ∧ s ≠ Finset.univ) :
    dualGraph K n = ⊤ ∧ IsStronglyConnected K n ∧ IsLocallyStronglyConnected K n := by
  have hpure := (isPseudomanifold_simplexBoundary hK).isPure
  have hinter {s t : Finset (Fin (n + 2))} (hs : s.card = n + 1) (ht : t.card = n + 1)
      (hst : s ≠ t) : (s ∩ t).card = n := by
    have h1 := Finset.card_union_add_card_inter s t
    have h2 : (s ∪ t).card ≤ n + 2 := (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
    have h3 : (s ∩ t).card < s.card := Finset.card_lt_card
      ⟨Finset.inter_subset_left, fun h => hst (Finset.eq_of_subset_of_card_le
        (h.trans Finset.inter_subset_right) (ht.trans hs.symm).le)⟩
    omega
  have hcon {L : PreAbstractSimplicialComplex (Fin (n + 2))} (hL : (facets L n).Nonempty) :
      dualGraph L n = ⊤ ∧ IsStronglyConnected L n := by
    have : Nonempty (facets L n) := hL.to_subtype
    have htop : dualGraph L n = ⊤ := by
      ext s t
      rw [dualGraph_adj_iff, SimpleGraph.top_adj]
      refine ⟨fun h hst => ?_, fun h => hinter s.2.2 t.2.2 fun h' => h (Subtype.ext h')⟩
      rw [hst, Finset.inter_self, t.2.2] at h
      omega
    exact ⟨htop, by rw [IsStronglyConnected, htop]; exact SimpleGraph.connected_top⟩
  obtain ⟨t, ht, -⟩ := hpure {0} ((hK _).2 ⟨Finset.singleton_nonempty 0, fun h => by
    have h1 := congrArg Finset.card h
    rw [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at h1
    omega⟩)
  refine ⟨(hcon ⟨t, ht⟩).1, (hcon ⟨t, ht⟩).2, fun ⟨r, hr⟩ => ?_⟩
  obtain ⟨u, hu, hru⟩ := hpure r hr
  exact (hcon (L := K.simplexStar ⟨r, hr⟩)
    ⟨u, ⟨(K.isRelLowerSet_faces hu.1).1, u, hu.1, hru, subset_rfl⟩, hu.2⟩).2

/-- Non-example. A simplex is no pseudomanifold: each of its ridges lies in one facet only. -/
theorem not_isPseudomanifold_top {n : ℕ} :
    ¬ IsPseudomanifold (⊤ : PreAbstractSimplicialComplex (Fin (n + 1))) n := by
  intro h
  have hcard : ({0}ᶜ : Finset (Fin (n + 1))).card = n := by
    rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
    rfl
  have h1 := h.ncard_facets {0}ᶜ
    ⟨⟨Finset.univ, ⟨Finset.univ_nonempty, Finset.card_fin _⟩, Finset.subset_univ _⟩, hcard⟩
  have h2 : {s ∈ facets (⊤ : PreAbstractSimplicialComplex (Fin (n + 1))) n | {0}ᶜ ⊆ s} ⊆
      {Finset.univ} := fun s hs =>
    Finset.eq_univ_of_card s (hs.1.2.trans (Fintype.card_fin _).symm)
  have h3 := Set.ncard_le_ncard h2
  rw [h1, Set.ncard_singleton] at h3
  omega

/-- Non-example. A point is no pseudomanifold of dimension two: it lies in no triangle. -/
theorem not_isPseudomanifold_point :
    ¬ IsPseudomanifold (⊤ : PreAbstractSimplicialComplex (Fin 1)) 2 := by
  intro h
  obtain ⟨t, ht, -⟩ := h.isPure {0} (Finset.singleton_nonempty 0)
  have h1 := Finset.card_le_univ t
  rw [ht.2, Fintype.card_fin] at h1
  omega

/-- In a complex of `m` points there are `m` facets, and all contain the empty set. -/
theorem encard_facets_points {m : ℕ} :
    {s ∈ facets (PreAbstractSimplicialComplex.skeleton (Fin m) 0) 0 | ∅ ⊆ s}.encard = m := by
  have h : {s ∈ facets (PreAbstractSimplicialComplex.skeleton (Fin m) 0) 0 | ∅ ⊆ s} =
      ((Finset.univ.powersetCard 1 : Finset (Finset (Fin m))) : Set (Finset (Fin m))) := by
    ext s
    rw [Finset.mem_coe, Finset.mem_powersetCard_univ]
    exact ⟨fun h => h.1.2, fun h => ⟨⟨⟨Finset.card_pos.1 (by omega), h.le⟩, h⟩, s.empty_subset⟩⟩
  rw [h, Set.encard_coe_eq_coe_finsetCard, Finset.card_powersetCard, Finset.card_fin,
    Nat.choose_one_right]

/-- Example and non-example. A complex of points, not without any point, is a pseudomanifold of
dimension zero exactly when there are two points. -/
theorem isPseudomanifold_points_iff {m : ℕ} :
    IsPseudomanifold (PreAbstractSimplicialComplex.skeleton (Fin (m + 1)) 0) 0 ↔ m + 1 = 2 := by
  have hcount := congrArg ENat.toNat (encard_facets_points (m := m + 1))
  refine ⟨fun h => ?_, fun h => ⟨fun s hs => ⟨s, ⟨hs, ?_⟩, subset_rfl⟩, fun r hr => ?_⟩⟩
  · exact hcount.symm.trans (h.ncard_facets ∅
      ⟨⟨{0}, ⟨⟨Finset.singleton_nonempty 0, le_rfl⟩, rfl⟩, Finset.empty_subset _⟩, rfl⟩)
  · exact le_antisymm hs.2 (Finset.card_pos.2 hs.1)
  · rw [Finset.card_eq_zero.1 hr.2]
    exact hcount.trans h

/-- Example. The suspension of an infinite line is a pseudomanifold, although it is not locally
finite: its two apices lie in infinitely many triangles. -/
theorem isPseudomanifold_suspension {K : PreAbstractSimplicialComplex (Bool ⊕ ℤ)}
    (hK : ∀ s, s ∈ K.faces ↔ s.Nonempty ∧
      ∃ (b : Bool) (i : ℤ), s ⊆ {.inl b, .inr i, .inr (i + 1)}) :
    IsPseudomanifold K 2 ∧ ∀ b, {s ∈ K.faces | .inl b ∈ s}.Infinite := by
  let f : Bool × ℤ → Finset (Bool ⊕ ℤ) := fun p => {.inl p.1, .inr p.2, .inr (p.2 + 1)}
  have hl (b p) : .inl b ∈ f p ↔ b = p.1 := by simp [f]
  have hr (i p) : .inr i ∈ f p ↔ i = p.2 ∨ i = p.2 + 1 := by simp [f]
  have hcard (p) : (f p).card = 3 := by simp [f, Finset.card_insert_of_notMem]
  have hf : Function.Injective f := fun p q h => by
    have h0 := (hl p.1 q).1 (h ▸ (hl _ p).2 rfl)
    have h1 := (hr p.2 q).1 (h ▸ (hr _ p).2 (.inl rfl))
    have h2 := (hr (p.2 + 1) q).1 (h ▸ (hr _ p).2 (.inr rfl))
    exact Prod.ext h0 (by omega)
  have hfacet (s) : s ∈ facets K 2 ↔ ∃ p, s = f p := by
    constructor
    · rintro ⟨hs, hc⟩
      obtain ⟨b, i, h⟩ := ((hK s).1 hs).2
      exact ⟨(b, i), Finset.eq_of_subset_of_card_le h ((hcard (b, i)).trans hc.symm).le⟩
    · rintro ⟨p, rfl⟩
      exact ⟨(hK _).2 ⟨Finset.insert_nonempty _ _, p.1, p.2, subset_rfl⟩, hcard p⟩
  refine ⟨⟨fun s hs => ?_, fun r hr' => ?_⟩, fun b => ?_⟩
  · obtain ⟨b, i, h⟩ := ((hK s).1 hs).2
    exact ⟨_, (hfacet _).2 ⟨(b, i), rfl⟩, h⟩
  · obtain ⟨t, ht, v, hv, rfl⟩ := PureComplexTests.mem_ridges_iff_erase.1 hr'
    obtain ⟨⟨b, i⟩, rfl⟩ := (hfacet t).1 ht
    obtain ⟨p, hp, h⟩ : ∃ p, (b, i) ≠ p ∧ ∀ q, (f (b, i)).erase v ⊆ f q ↔ q = (b, i) ∨ q = p := by
      have key (q) : (f (b, i)).erase v ⊆ f q ↔ ∀ w ∈ f (b, i), w = v ∨ w ∈ f q := by
        simp only [Finset.subset_iff, Finset.mem_erase, and_imp, or_iff_not_imp_left]
        exact forall_congr' fun w => ⟨fun h h' h'' => h h'' h', fun h h' h'' => h h'' h'⟩
      simp only [key, Sum.forall, hl, hr, forall_eq, forall_eq_or_imp]
      obtain c | j := v
      · obtain rfl := (hl _ _).1 hv
        exact ⟨(!c, i), by simp, fun ⟨d, k⟩ => by cases c <;> cases d <;> simp <;> omega⟩
      · obtain rfl | rfl := (hr _ _).1 hv
        · exact ⟨(b, j + 1), by simp, fun ⟨d, k⟩ => by cases b <;> cases d <;> simp <;> omega⟩
        · exact ⟨(b, i - 1), by simp; omega,
            fun ⟨d, k⟩ => by cases b <;> cases d <;> simp <;> omega⟩
    refine (congrArg Set.ncard (Set.ext fun s => ⟨?_, ?_⟩)).trans (Set.ncard_pair (hf.ne hp))
    · rintro ⟨hs, hrs⟩
      obtain ⟨q, rfl⟩ := (hfacet s).1 hs
      exact ((h q).1 hrs).imp (congrArg f) (congrArg f)
    · rintro (rfl | rfl)
      exacts [⟨ht, (h _).2 (.inl rfl)⟩, ⟨(hfacet _).2 ⟨p, rfl⟩, (h p).2 (.inr rfl)⟩]
  · refine (Set.infinite_range_of_injective
      (f := fun i : ℤ => f (b, i)) fun i j hij => congrArg Prod.snd (hf hij)).mono ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨((hfacet _).2 ⟨_, rfl⟩).1, Finset.mem_insert_self _ _⟩

/-- Example. The dual graph of a pentagon is a cycle: the edge `{i, i + 1}` is joined to the edges
`{i + 1, i + 2}` and `{i - 1, i}`, and to no others. -/
theorem dualGraph_pentagon (e : ZMod 5 → facets (PreAbstractSimplicialComplex.polygon 5) 1)
    (he : ∀ i, (e i).1 = {i, i + 1}) (i j : ZMod 5) :
    (dualGraph (PreAbstractSimplicialComplex.polygon 5) 1).Adj (e i) (e j) ↔
      j = i + 1 ∨ i = j + 1 := by
  rw [dualGraph_adj_iff, he, he]
  revert i j
  decide

/-- Non-example. Two triangles with a common vertex and no common edge are not strongly
connected. -/
theorem not_isStronglyConnected_bowTie {K : PreAbstractSimplicialComplex (Fin 5)}
    (hK : ∀ s, s ∈ K.faces ↔ s.Nonempty ∧
      ∃ t ∈ ({{0, 1, 2}, {0, 3, 4}} : Finset (Finset (Fin 5))), s ⊆ t) :
    ¬ IsStronglyConnected K 2 := by
  have hmem (s : Finset (Fin 5)) : s ∈ facets K 2 ↔ s = {0, 1, 2} ∨ s = {0, 3, 4} := by
    refine (and_congr_left' (hK s)).trans ?_
    revert s
    decide
  intro h
  obtain ⟨w⟩ := h.preconnected ⟨_, (hmem _).2 (.inl rfl)⟩ ⟨_, (hmem _).2 (.inr rfl)⟩
  have hne : ({0, 1, 2} : Finset (Fin 5)) ≠ {0, 3, 4} := by decide
  obtain ⟨hne', r, hr, hr1, hr2⟩ := w.adj_snd
    (SimpleGraph.Walk.not_nil_of_ne fun h => hne (congrArg Subtype.val h))
  rcases (hmem _).1 w.snd.2 with h4 | h4
  · exact hne' (Subtype.ext h4.symm)
  · have h5 : r ⊆ {0, 1, 2} ∩ {0, 3, 4} := Finset.subset_inter hr1 (h4 ▸ hr2)
    exact absurd (hr.2.symm.trans_le (Finset.card_le_card h5)) (by decide)

/-- Non-example. Four triangles in a ring that is pinched at the vertex `0` are strongly connected,
but the star of `0` is not. -/
theorem pinched_ring {K : PreAbstractSimplicialComplex (Fin 5)}
    (hK : ∀ s, s ∈ K.faces ↔ s.Nonempty ∧
      ∃ t ∈ ({{0, 1, 2}, {1, 2, 3}, {2, 3, 4}, {0, 3, 4}} : Finset (Finset (Fin 5))), s ⊆ t) :
    IsStronglyConnected K 2 ∧ ¬ IsLocallyStronglyConnected K 2 := by
  have hmem (s : Finset (Fin 5)) : s ∈ facets K 2 ↔
      s = {0, 1, 2} ∨ s = {1, 2, 3} ∨ s = {2, 3, 4} ∨ s = {0, 3, 4} := by
    refine (and_congr_left' (hK s)).trans ?_
    revert s
    decide
  have hadj (s t r : Finset (Fin 5)) (hs : s ∈ facets K 2) (ht : t ∈ facets K 2) (hst : s ≠ t)
      (hr : r.card = 2) (hrs : r ⊆ s) (hrt : r ⊆ t) :
      (dualGraph K 2).Reachable ⟨s, hs⟩ ⟨t, ht⟩ :=
    SimpleGraph.Adj.reachable ⟨fun h => hst (congrArg Subtype.val h), r,
      ⟨⟨s, hs, hrs⟩, hr⟩, hrs, hrt⟩
  have h0 := (hmem {0, 1, 2}).2 (.inl rfl)
  have h1 := (hmem {1, 2, 3}).2 (.inr (.inl rfl))
  have h2 := (hmem {2, 3, 4}).2 (.inr (.inr (.inl rfl)))
  have h3 := (hmem {0, 3, 4}).2 (.inr (.inr (.inr rfl)))
  have h01 := hadj _ _ {1, 2} h0 h1 (by decide) (by decide) (by decide) (by decide)
  have h12 := hadj _ _ {2, 3} h1 h2 (by decide) (by decide) (by decide) (by decide)
  have h23 := hadj _ _ {3, 4} h2 h3 (by decide) (by decide) (by decide) (by decide)
  refine ⟨?_, fun h => ?_⟩
  · have : Nonempty (facets K 2) := ⟨⟨_, h0⟩⟩
    have hreach (s : facets K 2) : (dualGraph K 2).Reachable ⟨_, h0⟩ s := by
      obtain ⟨s, hs⟩ := s
      rcases (hmem s).1 hs with rfl | rfl | rfl | rfl
      · exact .refl _
      · exact h01
      · exact h01.trans h12
      · exact (h01.trans h12).trans h23
    exact SimpleGraph.Connected.mk fun s t => (hreach s).symm.trans (hreach t)
  · have hv : {0} ∈ K.faces := (K.isRelLowerSet_faces h0.1).2 (by decide) (by decide)
    have hstar (s : facets (K.simplexStar ⟨{0}, hv⟩) 2) : s.1 = {0, 1, 2} ∨ s.1 = {0, 3, 4} := by
      obtain ⟨⟨-, u, hu, hu0, hsu⟩, hc⟩ := s.2
      obtain ⟨t, ht, hut⟩ := ((hK u).1 hu).2
      have ht' : t.card = 3 ∧ (0 ∈ t → t = {0, 1, 2} ∨ t = {0, 3, 4}) := by
        clear hut
        revert t
        decide
      rw [Finset.eq_of_subset_of_card_le (hsu.trans hut) (ht'.1.trans hc.symm).le]
      exact ht'.2 (hut (Finset.singleton_subset_iff.1 hu0))
    have hmem' (s : Finset (Fin 5)) (hs : s ∈ facets K 2) (hs0 : {0} ⊆ s) :
        s ∈ facets (K.simplexStar ⟨{0}, hv⟩) 2 :=
      ⟨⟨(K.isRelLowerSet_faces hs.1).1, s, hs.1, hs0, subset_rfl⟩, hs.2⟩
    obtain ⟨w⟩ := (h ⟨{0}, hv⟩).preconnected ⟨_, hmem' _ h0 (by decide)⟩
      ⟨_, hmem' _ h3 (by decide)⟩
    have hne : ({0, 1, 2} : Finset (Fin 5)) ≠ {0, 3, 4} := by decide
    obtain ⟨hne', r, hr, hr1, hr2⟩ := w.adj_snd
      (SimpleGraph.Walk.not_nil_of_ne fun h => hne (congrArg Subtype.val h))
    rcases hstar w.snd with h4 | h4
    · exact hne' (Subtype.ext h4.symm)
    · have h5 : r ⊆ {0, 1, 2} ∩ {0, 3, 4} := Finset.subset_inter hr1 (h4 ▸ hr2)
      exact absurd (hr.2.symm.trans_le (Finset.card_le_card h5)) (by decide)

/-- Property. A pseudomanifold has no boundary. -/
theorem boundary_eq_bot (h : IsPseudomanifold K n) : boundary K n = ⊥ := by
  refine le_bot_iff.1 ?_
  rintro s ⟨-, r, hr, -, hc, u, hu, hu'⟩
  have h1 := h.ncard_facets r ⟨⟨u, ⟨hu.1, hu.2.2⟩, hu.2.1⟩, hc⟩
  have h2 : {s ∈ facets K n | r ⊆ s} = {u} := by
    ext s
    exact ⟨fun hs => hu' s ⟨hs.1.1, hs.2, hs.1.2⟩, by
      rintro rfl
      exact ⟨⟨hu.1, hu.2.2⟩, hu.2.1⟩⟩
  rw [h2, Set.ncard_singleton] at h1
  omega

/-- Property. The star of a face other than a facet is strongly connected exactly when its link
is. -/
theorem isStronglyConnected_star_iff [DecidableEq V] (h : IsPure K n) (s : K.faces)
    (hs : (s : Finset V).card ≤ n) :
    IsStronglyConnected (K.simplexStar s) n ↔
      IsStronglyConnected (K.simplexLink s) (n - (s : Finset V).card) := by
  obtain ⟨s, hsK⟩ := s
  change s.card ≤ n at hs
  change _ ↔ IsStronglyConnected (K.simplexLink ⟨s, hsK⟩) (n - s.card)
  have hstar (t : facets (K.simplexStar ⟨s, hsK⟩) n) : s ⊆ t.1 := by
    obtain ⟨⟨-, u, hu, hsu, htu⟩, ht⟩ := t.2
    obtain ⟨v, hv, huv⟩ := h u hu
    exact Finset.eq_of_subset_of_card_le htu
      ((Finset.card_le_card huv).trans (hv.2.trans ht.symm).le) ▸ hsu
  have hdiff (t : Finset V) (hst : s ⊆ t) : (t \ s).card = t.card - s.card :=
    Finset.card_sdiff_of_subset hst
  let e : facets (K.simplexStar ⟨s, hsK⟩) n ≃ facets (K.simplexLink ⟨s, hsK⟩) (n - s.card) :=
    { toFun := fun t => ⟨t.1 \ s, by
        have hc := hdiff t.1 (hstar t)
        have ht := t.2.2
        exact ⟨⟨((K.simplexStar ⟨s, hsK⟩).isRelLowerSet_faces t.2.1).2 Finset.sdiff_subset
          (Finset.card_pos.1 (by omega)), Finset.sdiff_disjoint⟩, by omega⟩⟩
      invFun := fun t => ⟨t.1 ∪ s, by
        obtain ⟨⟨⟨ht, u, hu, hsu, htu⟩, hdisj⟩, hc⟩ := t.2
        refine ⟨⟨ht.mono Finset.subset_union_left, u, hu, hsu, Finset.union_subset htu hsu⟩,
          (Finset.card_union_of_disjoint hdisj).trans ?_⟩
        change _ + s.card = n + 1
        omega⟩
      left_inv := fun t => Subtype.ext (Finset.sdiff_union_of_subset (hstar t))
      right_inv := fun t => Subtype.ext (Finset.union_sdiff_cancel_right t.2.1.2) }
  refine SimpleGraph.Iso.connected_iff ⟨e, fun {t t'} => ?_⟩
  have h1 : t.1 \ s ∩ (t'.1 \ s) = (t.1 ∩ t'.1) \ s := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have h2 := hdiff _ (Finset.subset_inter (hstar t) (hstar t'))
  have h3 := Finset.card_le_card (Finset.subset_inter (hstar t) (hstar t'))
  rw [dualGraph_adj_iff, dualGraph_adj_iff]
  change (t.1 \ s ∩ (t'.1 \ s)).card = n - s.card ↔ _
  rw [h1]
  omega

/-- Property. In a closed triangulated three-manifold every tetrahedron has exactly four neighbours,
one for each of its triangles. -/
theorem ncard_neighborSet [DecidableEq V] (hK : K.IsSingularManifold) (s : facets K 3) :
    ((dualGraph K 3).neighborSet s).ncard = 4 := by
  have key : ∀ x ∈ s.1, ∃ t, (dualGraph K 3).Adj s t ∧ x ∉ t.1 ∧
      ∀ t', (dualGraph K 3).Adj s t' → x ∉ t'.1 → t' = t := fun x hx => by
    have hr : (s.1.erase x).card = 3 := by rw [Finset.card_erase_of_mem hx, s.2.2]
    have hrK : s.1.erase x ∈ K.faces := (K.isRelLowerSet_faces s.2.1).2 (Finset.erase_subset _ _)
      (Finset.card_pos.1 (by rw [hr]; decide))
    obtain ⟨a, b, hab, hlink⟩ := hK.2.2.2 _ hrK hr
    have hmem : ∀ z, (z ∉ s.1.erase x ∧ {z} ∪ s.1.erase x ∈ K.faces) ↔ z = a ∨ z = b := fun z => by
      rw [← Finset.disjoint_singleton_left, ← Finset.singleton_inj (a := z) (b := a),
        ← Finset.singleton_inj (a := z) (b := b), ← Set.mem_singleton_iff (b := ({b} : Finset V)),
        ← Set.mem_insert_iff, ← hlink]
      exact ⟨fun h => ⟨Finset.singleton_nonempty z, h⟩, And.right⟩
    have hx' : x = a ∨ x = b := (hmem x).1 ⟨Finset.notMem_erase x _, by
      rw [← Finset.insert_eq, Finset.insert_erase hx]
      exact s.2.1⟩
    obtain ⟨y, hyx, hy⟩ : ∃ y, y ≠ x ∧ ∀ z, z ≠ x → (z = a ∨ z = b ↔ z = y) := by
      obtain rfl | rfl := hx'
      · exact ⟨b, hab.symm, fun z hz => or_iff_right hz⟩
      · exact ⟨a, hab, fun z hz => or_iff_left hz⟩
    obtain ⟨hyr, hyK⟩ := (hmem y).2 ((hy y hyx).2 rfl)
    have hinter : ∀ t : Finset V, (s.1 ∩ t).card = 3 → x ∉ t → s.1 ∩ t = s.1.erase x :=
      fun t ht hxt => Finset.eq_of_subset_of_card_le (fun z hz => Finset.mem_erase.2
        ⟨fun h => hxt (h ▸ (Finset.mem_inter.1 hz).2), (Finset.mem_inter.1 hz).1⟩)
        (by rw [hr, ht])
    refine ⟨⟨{y} ∪ s.1.erase x, hyK, ?_⟩, ?_, ?_, fun t ht hxt => Subtype.ext ?_⟩
    · rw [← Finset.insert_eq, Finset.card_insert_of_notMem hyr, hr]
    · have : s.1 ∩ ({y} ∪ s.1.erase x) = s.1.erase x := by
        ext z
        simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_singleton, Finset.mem_erase]
        refine ⟨fun h => h.2.elim (fun hzy => ?_) id, fun h => ⟨h.2, Or.inr h⟩⟩
        exact ⟨hzy ▸ hyx, h.1⟩
      exact (dualGraph_adj_iff _ _).2 ((congrArg Finset.card this).trans hr)
    · exact fun h => (Finset.mem_union.1 h).elim (fun h => hyx (Finset.mem_singleton.1 h).symm)
        (Finset.notMem_erase x _)
    · have hst := hinter t.1 ((dualGraph_adj_iff _ _).1 ht) hxt
      have hrt : s.1.erase x ⊆ t.1 := hst ▸ Finset.inter_subset_right
      obtain ⟨z, hz⟩ : ∃ z, t.1 \ s.1.erase x = {z} := Finset.card_eq_one.1 (by
        rw [Finset.card_sdiff_of_subset hrt, t.2.2, hr])
      have hzt : {z} ∪ s.1.erase x = t.1 := by rw [← hz, Finset.sdiff_union_of_subset hrt]
      have hz' : z ∈ t.1 \ s.1.erase x := hz ▸ Finset.mem_singleton_self z
      have hzx : z ≠ x := fun h => hxt (h ▸ (Finset.mem_sdiff.1 hz').1)
      have := (hy z hzx).1 ((hmem z).1 ⟨(Finset.mem_sdiff.1 hz').2, hzt ▸ t.2.1⟩)
      rw [← hzt, this]
  choose f hf using key
  have hsdiff : ∀ t, (dualGraph K 3).Adj s t → (s.1 \ t.1).card = 1 := fun t ht => by
    have h1 := Finset.card_sdiff_add_card_inter s.1 t.1
    have h2 : (s.1 ∩ t.1).card = 3 := (dualGraph_adj_iff _ _).1 ht
    have h3 := s.2.2
    omega
  rw [← Set.ncard_congr (s := (s.1 : Set V)) f (fun x hx => (hf x hx).1) (fun x y hx hy h => ?_)
    fun t ht => ?_, Set.ncard_coe_finset, s.2.2]
  · obtain ⟨z, hz⟩ := Finset.card_eq_one.1 (hsdiff _ (hf x hx).1)
    have h1 : x ∈ s.1 \ (f x hx).1 := Finset.mem_sdiff.2 ⟨hx, (hf x hx).2.1⟩
    have h2 : y ∈ s.1 \ (f x hx).1 := Finset.mem_sdiff.2 ⟨hy, h ▸ (hf y hy).2.1⟩
    rw [hz, Finset.mem_singleton] at h1 h2
    rw [h1, h2]
  · obtain ⟨x, hx⟩ := Finset.card_pos.1 ((hsdiff t ht).symm ▸ Nat.one_pos)
    obtain ⟨hxs, hxt⟩ := Finset.mem_sdiff.1 hx
    exact ⟨x, hxs, ((hf x hxs).2.2 t ht hxt).symm⟩

/-- Link. A singular manifold in the sense of Barrett and Westbury whose faces all lie in tetrahedra
is a pseudomanifold of dimension three. -/
theorem isPseudomanifold_of_isSingularManifold [DecidableEq V] (h : K.IsSingularManifold)
    (h' : IsPure K 3) : IsPseudomanifold K 3 := by
  refine ⟨h', fun r hr => ?_⟩
  obtain ⟨u, hu, hru⟩ := hr.1
  obtain ⟨a, b, hab, hlink⟩ := h.2.2.2 r
    ((K.isRelLowerSet_faces hu.1).2 hru (Finset.card_pos.1 (by rw [hr.2]; decide))) hr.2
  have hmem (t : Finset V) : t ∈ (K.link r).faces ↔ t = {a} ∨ t = {b} := by
    rw [hlink]
    rfl
  have hset : {s ∈ facets K 3 | r ⊆ s} = {{a} ∪ r, {b} ∪ r} := by
    ext s
    constructor
    · rintro ⟨hs, hrs⟩
      have h1 : s \ r ∈ (K.link r).faces := by
        refine ⟨Finset.card_pos.1 ?_, Finset.sdiff_disjoint, ?_⟩
        · rw [Finset.card_sdiff_of_subset hrs, hs.2, hr.2]
          norm_num
        · rw [Finset.sdiff_union_of_subset hrs]
          exact hs.1
      rw [← Finset.sdiff_union_of_subset hrs]
      rcases (hmem _).1 h1 with h2 | h2
      · exact .inl (h2 ▸ rfl)
      · exact .inr (h2 ▸ rfl)
    · have h1 (c : V) (hc : {c} ∈ (K.link r).faces) : {c} ∪ r ∈ facets K 3 := by
        refine ⟨hc.2.2, ?_⟩
        rw [Finset.card_union_of_disjoint hc.2.1, Finset.card_singleton, hr.2]
      rintro (rfl | rfl)
      · exact ⟨h1 a ((hmem _).2 (.inl rfl)), Finset.subset_union_right⟩
      · exact ⟨h1 b ((hmem _).2 (.inr rfl)), Finset.subset_union_right⟩
  rw [hset]
  refine Set.ncard_pair fun h1 => hab ?_
  have ha := ((hmem {a}).2 (.inl rfl)).2.1
  have hb := ((hmem {b}).2 (.inr rfl)).2.1
  refine Finset.singleton_injective ?_
  rw [← Finset.union_sdiff_cancel_right ha, h1, Finset.union_sdiff_cancel_right hb]

end Published2.Pseudomanifold.BasicSanity
