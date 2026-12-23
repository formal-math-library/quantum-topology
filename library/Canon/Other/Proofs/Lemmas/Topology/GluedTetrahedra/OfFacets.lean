import Canon.Other.Proofs.Lemmas.Topology.FacetComplex.Stellar
import Canon.Other.Proofs.Lemmas.Topology.GluedTetrahedra.Basic

/-!
# Complexes given by facets as glued tetrahedra

A complex given by facets of four vertices, with an order of the vertices of each facet and a
table of the facets across their faces, is checked by computation. Then the complex less one
vertex `v` is the glued space of the table whose ideal corners are those at `v`: the checked
condition says that the facets at each face are connected through faces that contain it.

## Main results

* `Canon.GluedTetrahedra.nonempty_homeomorph_of_checkFacets`
-/

noncomputable section

open Set Finset Topology

namespace Canon.GluedTetrahedra

open FacetComplex

variable (N v : ℕ) (L : List ℕ) (V : List (List ℕ)) (T : Table)

/-- The vertex of a complex at a corner of one of its facets. -/
def vertexAt (i : ℕ) (b : Fin 4) : ℕ := (V.getD i []).getD b.val 0

/-- The facets across the faces of the facet `u` that contain the face `M`. -/
def nextFacets (M u : ℕ) : List ℕ :=
  (List.finRange 4).filterMap fun a =>
    if M.testBit (vertexAt V u a) then none else some (target T u a)

/-- The facets reached by crossing faces that contain `M`, as a mask, with a bound on the steps. -/
def reachFacets (M : ℕ) : ℕ → List ℕ → ℕ → ℕ
  | 0, _, seen => seen
  | _ + 1, [], seen => seen
  | d + 1, u :: todo, seen =>
    if seen.testBit u then reachFacets M d todo seen
    else reachFacets M d (nextFacets V T M u ++ todo) (seen ||| 2 ^ u)

/-- For each vertex below `N` the facets that contain it, as masks. -/
def facetsAt : List ℕ :=
  (List.range N).map fun p => maskOf ((L.zipIdx.filter (·.1.testBit p)).map Prod.snd)

/-- The facets that contain all the given vertices, as a mask. -/
def commonFacets (l : List ℕ) : ℕ :=
  l.foldr (fun p m => (facetsAt N L).getD p 0 &&& m) (2 ^ L.length - 1)

/-- The computable conditions: facets have four distinct vertices below `N`, the table matches
vertices across faces and marks the corners at `v`, and from the first facet at each face other
than `v` all facets there are reached by crossing faces that contain it. -/
def checkFacets : Bool :=
  decide (v < N) && T.length == L.length &&
  ((L.zipIdx).all fun t =>
    (List.ofFn (vertexAt V t.2)).all (decide <| · < N) &&
    decide (List.ofFn (vertexAt V t.2)).Nodup && maskOf (List.ofFn (vertexAt V t.2)) == t.1 &&
    ((List.finRange 4).all fun a =>
      decide (target T t.2 a < T.length) && decide (List.ofFn (across T t.2 a)).Nodup &&
      ((List.finRange 4).all fun b => b == a ||
        vertexAt V (target T t.2 a) (across T t.2 a b) == vertexAt V t.2 b) &&
      (isIdeal T t.2 a == (vertexAt V t.2 a == v))) &&
    ((List.ofFn (vertexAt V t.2)).sublists.all fun l =>
      let M := maskOf l
      M == 0 || M == 2 ^ v ||
        let W := commonFacets N L l
        !(W &&& (2 ^ t.2 - 1) == 0) ||
          W &&& reachFacets V T M (4 * L.length + 1) [t.2] 0 == W))

/-- What the check provides, as propositions. -/
structure IsFacetTable : Prop where
  apex_lt : v < N
  length_eq : T.length = L.length
  vertex_lt : ∀ i < L.length, ∀ b, vertexAt V i b < N
  vertex_injective : ∀ i < L.length, Function.Injective (vertexAt V i)
  testBit_facet : ∀ (i : ℕ) (hi : i < L.length) (p : ℕ),
    L[i].testBit p ↔ ∃ b, vertexAt V i b = p
  target_lt : ∀ i < L.length, ∀ a, target T i a < T.length
  across_injective : ∀ i < L.length, ∀ a, Function.Injective (across T i a)
  vertexAt_across : ∀ i < L.length, ∀ a b, b ≠ a →
    vertexAt V (target T i a) (across T i a b) = vertexAt V i b
  isIdeal_iff : ∀ i < L.length, ∀ a, isIdeal T i a ↔ vertexAt V i a = v
  star : ∀ (i : ℕ) (_ : i < L.length) (l : List ℕ), l.Sublist (List.ofFn (vertexAt V i)) →
    maskOf l ≠ 0 → maskOf l ≠ 2 ^ v → (∀ t ∈ L.take i, t &&& maskOf l ≠ maskOf l) →
    ∀ (j : ℕ) (hj : j < L.length), L[j] &&& maskOf l = maskOf l →
      (reachFacets V T (maskOf l) (4 * L.length + 1) [i] 0).testBit j

variable {N v L V T}

/-- A facet contains vertices below `N` exactly when it is among their common facets. -/
theorem testBit_commonFacets {l : List ℕ} (hl : ∀ p ∈ l, p < N) {j : ℕ} :
    (commonFacets N L l).testBit j ↔ ∃ hj : j < L.length, ∀ p ∈ l, L[j].testBit p := by
  induction l with
  | nil => simp [commonFacets]
  | cons p l ih =>
    rw [show commonFacets N L (p :: l) = (facetsAt N L).getD p 0 &&& commonFacets N L l from rfl,
      Nat.testBit_land, Bool.and_eq_true, ih fun q hq => hl q (List.mem_cons_of_mem _ hq),
      facetsAt, List.getD_eq_getElem _ _ (by simpa using hl p List.mem_cons_self),
      List.getElem_map, List.getElem_range, testBit_maskOf, List.mem_map]
    simp only [List.mem_filter, List.mem_zipIdx_iff_getElem?, Prod.exists]
    constructor
    · rintro ⟨⟨s, k, ⟨hk, hs⟩, rfl⟩, hj, h⟩
      rw [List.getElem?_eq_getElem hj, Option.some.injEq] at hk
      exact ⟨hj, List.forall_mem_cons.2 ⟨hk ▸ hs, h⟩⟩
    · rintro ⟨hj, h⟩
      exact ⟨⟨_, j, ⟨List.getElem?_eq_getElem hj, (List.forall_mem_cons.1 h).1⟩, rfl⟩, hj,
        (List.forall_mem_cons.1 h).2⟩

/-- A checked list is a complex with a table. -/
theorem isFacetTable_of_checkFacets (h : checkFacets N v L V T = true) :
    IsFacetTable N v L V T := by
  simp only [checkFacets, Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true, beq_iff_eq,
    Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at h
  obtain ⟨⟨hv, hlen⟩, h⟩ := h
  have key := fun (i : ℕ) (hi : i < L.length) =>
    h (L[i], i) (List.mk_mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hi))
  refine ⟨hv, hlen, fun i hi b => (key i hi).1.1.1.1 _ (List.mem_ofFn.2 ⟨b, rfl⟩),
    fun i hi => List.nodup_ofFn.1 (key i hi).1.1.1.2, fun i hi p => ?_,
    fun i hi a => ((key i hi).1.2 a (List.mem_finRange a)).1.1.1,
    fun i hi a => List.nodup_ofFn.1 ((key i hi).1.2 a (List.mem_finRange a)).1.1.2,
    fun i hi a b hb => (((key i hi).1.2 a (List.mem_finRange a)).1.2 b
      (List.mem_finRange b)).resolve_left hb,
    fun i hi a => ?_, fun i hi l hl h0 hv' hfirst j hj hsub => ?_⟩
  · rw [← show maskOf (List.ofFn (vertexAt V i)) = L[i] from (key i hi).1.1.2, testBit_maskOf,
      List.mem_ofFn]
  · rw [((key i hi).1.2 a (List.mem_finRange a)).2, beq_iff_eq]
  · have hlN : ∀ p ∈ l, p < N := fun p hp => (key i hi).1.1.1.1 p (hl.subset hp)
    rcases (key i hi).2 l (List.mem_sublists.2 hl) with (h' | h') | h' | h'
    · exact absurd h' h0
    · exact absurd h' hv'
    · obtain ⟨k, hk⟩ := Nat.exists_testBit_of_ne_zero h'
      simp only [Nat.testBit_land, Nat.testBit_two_pow_sub_one, Bool.and_eq_true,
        decide_eq_true_iff] at hk
      obtain ⟨hkL, hkl⟩ := (testBit_commonFacets hlN).1 hk.1
      refine absurd ?_ (hfirst L[k] (List.mem_take_iff_getElem.2 ⟨k, by omega, rfl⟩))
      rw [Nat.land_comm, land_eq_left_iff]
      exact fun p hp => hkl p (testBit_maskOf.1 hp)
    · refine land_eq_left_iff.1 h' j ((testBit_commonFacets hlN).2 ⟨hj, fun p hp => ?_⟩)
      exact land_eq_left_iff.1 (Nat.land_comm (maskOf l) L[j] ▸ hsub) p (testBit_maskOf.2 hp)

/-- What holds at the facets to start from and passes across faces that contain `M` holds at all
facets reached. -/
theorem forall_mem_reachFacets {M : ℕ} {P : ℕ → Prop}
    (hP : ∀ u a, P u → M.testBit (vertexAt V u a) = false → P (target T u a)) :
    ∀ (d : ℕ) (todo : List ℕ) (seen : ℕ), (∀ u ∈ todo, P u) → (∀ u, seen.testBit u → P u) →
      ∀ u, (reachFacets V T M d todo seen).testBit u → P u
  | 0, _, seen, _, hs => by simpa [reachFacets] using hs
  | _ + 1, [], seen, _, hs => by simpa [reachFacets] using hs
  | d + 1, w :: todo, seen, ht, hs => by
    rw [reachFacets]
    split_ifs
    · exact forall_mem_reachFacets hP d todo seen (fun u hu => ht u (List.mem_cons_of_mem _ hu)) hs
    · refine forall_mem_reachFacets hP d _ _ (fun u hu => ?_) fun u hu => ?_
      · rcases List.mem_append.1 hu with hu | hu
        · obtain ⟨a, -, ha⟩ := List.mem_filterMap.1 hu
          split_ifs at ha with hM
          exact Option.some.inj ha ▸ hP w a (ht w List.mem_cons_self) (by simpa using hM)
        · exact ht u (List.mem_cons_of_mem _ hu)
      · simp only [Nat.testBit_lor, Nat.testBit_two_pow, Bool.or_eq_true,
          decide_eq_true_iff] at hu
        rcases hu with hu | rfl
        exacts [hs u hu, ht _ List.mem_cons_self]

/-- The point of the complex of a point of one of the tetrahedra. -/
def facetPoint (V : List (List ℕ)) (q : Point T) (p : ℕ) : ℝ :=
  ∑ b : Fin 4, if vertexAt V q.1 b = p then q.2.1 b else 0

theorem continuous_facetPoint : Continuous (facetPoint (T := T) V) :=
  continuous_of_forall_cell fun i => continuous_pi fun p => continuous_finsetSum _ fun b _ => by
    dsimp only
    split_ifs
    exacts [(continuous_apply b).comp continuous_subtype_val, continuous_const]

variable (h : IsFacetTable N v L V T)
include h

/-- Indices of tetrahedra are indices of facets. -/
theorem IsFacetTable.index_lt (q : Point T) : (q.1 : ℕ) < L.length := h.length_eq ▸ q.1.isLt

/-- The point of the complex has the weight of a corner at its vertex. -/
theorem IsFacetTable.facetPoint_vertexAt (q : Point T) (b : Fin 4) :
    facetPoint V q (vertexAt V q.1 b) = q.2.1 b := by
  rw [facetPoint, sum_eq_single b (fun c _ hc => if_neg fun e =>
    hc (h.vertex_injective _ (h.index_lt q) e)) fun hb => absurd (Finset.mem_univ b) hb, if_pos rfl]

/-- The point lies in the cell of its facet. -/
theorem IsFacetTable.facetPoint_mem_cell (q : Point T) :
    facetPoint V q ∈ cell N (L[(q.1 : ℕ)]'(h.index_lt q)) := by
  have hi := h.index_lt q
  refine ⟨fun p => sum_nonneg fun b _ => ?_,
    fun p hp => sum_eq_zero fun b _ => if_neg fun (e : vertexAt V q.1 b = p) =>
      hp ⟨e ▸ h.vertex_lt _ hi b, (h.testBit_facet _ hi p).2 ⟨b, e⟩⟩, ?_⟩
  · split_ifs
    exacts [q.2.2.1 b, le_rfl]
  · refine (Finset.sum_comm).trans ?_
    simp only [sum_ite_eq, Finset.mem_range, h.vertex_lt _ hi, if_true]
    exact q.2.2.2

/-- The point lies in the complex. -/
theorem IsFacetTable.facetPoint_mem (q : Point T) : facetPoint V q ∈ realization N L :=
  ⟨_, List.getElem_mem (h.index_lt q), h.facetPoint_mem_cell q⟩

/-- Glued points are one point of the complex. -/
theorem IsFacetTable.facetPoint_eq_of_glue {q q' : Point T} (hq : Glue T q q') :
    facetPoint V q = facetPoint V q' := by
  obtain ⟨a, ha, hn, hw⟩ := hq
  have hi := h.index_lt q
  have hbij := Finite.injective_iff_bijective.1 (h.across_injective _ hi a)
  funext p
  rw [facetPoint, facetPoint]
  refine Fintype.sum_bijective _ hbij _ _ fun b => ?_
  rw [hw, hn]
  by_cases hb : b = a
  · subst hb
    simp [ha]
  · rw [h.vertexAt_across _ hi a b hb]

/-- The facet with given index has a point over each point of its cell. -/
theorem IsFacetTable.exists_facetPoint_eq {k : ℕ} (hk : k < L.length) {z : ℕ → ℝ}
    (hz : z ∈ cell N L[k]) : ∃ q : Point T, (q.1 : ℕ) = k ∧ facetPoint V q = z := by
  have hsum : ∑ b, z (vertexAt V k b) = 1 := by
    rw [← hz.2.2, ← Finset.sum_image fun a _ b _ e => h.vertex_injective k hk e]
    refine sum_subset (fun p hp => ?_) fun p _ hp => hz.2.1 p fun hh => hp ?_
    · obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hp
      exact Finset.mem_range.2 (h.vertex_lt k hk b)
    · obtain ⟨b, hb⟩ := (h.testBit_facet k hk p).1 hh.2
      exact Finset.mem_image.2 ⟨b, Finset.mem_univ b, hb⟩
  refine ⟨(⟨k, h.length_eq.symm ▸ hk⟩, ⟨fun b => z (vertexAt V k b), fun b => hz.1 _, hsum⟩), rfl,
    funext fun p => ?_⟩
  by_cases hp : ∃ b, vertexAt V k b = p
  · obtain ⟨b, rfl⟩ := hp
    exact h.facetPoint_vertexAt _ b
  · rw [hz.2.1 p fun hh => hp ((h.testBit_facet k hk p).1 hh.2)]
    exact sum_eq_zero fun b _ => if_neg fun e => hp ⟨b, e⟩

/-- Points of one tetrahedron with one point of the complex are equal. -/
theorem IsFacetTable.eq_of_facetPoint_eq {q q' : Point T} (hn : (q.1 : ℕ) = q'.1)
    (he : facetPoint V q = facetPoint V q') : q = q' :=
  Point.ext' hn fun b => by rw [← h.facetPoint_vertexAt q, ← h.facetPoint_vertexAt q', he, hn]

/-- The map of the glued closed tetrahedra to the complex. -/
def IsFacetTable.closedMap : Closed T → realization N L :=
  Quot.lift (fun q => ⟨facetPoint V q, h.facetPoint_mem q⟩) fun _ _ hq =>
    Subtype.ext (h.facetPoint_eq_of_glue hq)

/-- The map to the complex is continuous. -/
theorem IsFacetTable.continuous_closedMap : Continuous h.closedMap :=
  continuous_quot_lift _ (continuous_facetPoint.subtype_mk _)

/-- A point of the complex is `v` exactly at the ideal corners. -/
theorem IsFacetTable.facetPoint_mem_apex_iff (q : Point T) :
    facetPoint V q ∈ realization N [2 ^ v] ↔ ∃ a, isIdeal T q.1 a ∧ q.2 = corner a := by
  have hi := h.index_lt q
  constructor
  · rintro ⟨t, ht, hc⟩
    rw [List.mem_singleton] at ht
    subst ht
    obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero (q.2.2.2 ▸ one_ne_zero (α := ℝ))
    have hat : ∀ b, q.2.1 b ≠ 0 → vertexAt V q.1 b = v := fun b hb => by
      by_contra hne
      refine hb ?_
      rw [← h.facetPoint_vertexAt q b]
      exact hc.2.1 _ fun hh => hne (of_decide_eq_true (Nat.testBit_two_pow.symm.trans hh.2)).symm
    have hz : ∀ b, b ≠ a → q.2.1 b = 0 := fun b hb => by
      by_contra hne
      exact hb (h.vertex_injective _ hi ((hat b hne).trans (hat a ha).symm))
    refine ⟨a, (h.isIdeal_iff _ hi a).2 (hat a ha), Subtype.ext (funext fun b => ?_)⟩
    by_cases hb : b = a
    · subst hb
      simpa [corner, sum_eq_single b (fun c _ hc => hz c hc)] using q.2.2.2
    · simp [corner, hz b hb, hb]
  · rintro ⟨a, ha, hqa⟩
    have hva := (h.isIdeal_iff _ hi a).1 ha
    have hc := h.facetPoint_mem_cell q
    refine ⟨_, List.mem_singleton_self _, hc.1, fun p hp => ?_, hc.2.2⟩
    refine sum_eq_zero fun b _ => ?_
    split_ifs with e
    · have hba : b ≠ a := fun hba => hp ⟨e ▸ h.vertex_lt _ hi b, by
        rw [← e, hba, hva]; simp⟩
      simp [hqa, corner, hba]
    · rfl

/-- The map sends exactly the ideal classes to `v`. -/
theorem IsFacetTable.closedMap_mem_apex_iff (x : Closed T) :
    (h.closedMap x : ℕ → ℝ) ∈ realization N [2 ^ v] ↔ x ∈ idealSet T := by
  obtain ⟨q, rfl⟩ := Quot.mk_surjective x
  refine (h.facetPoint_mem_apex_iff q).trans ⟨fun ⟨a, ha, e⟩ => ⟨q.1, a, ha, by rw [← e]⟩,
    fun ⟨i, a, ha, e⟩ => ?_⟩
  have := congrArg (fun x => (h.closedMap x : ℕ → ℝ)) e
  exact (h.facetPoint_mem_apex_iff q).1
    ((show facetPoint V q = facetPoint V (i, corner a) from this) ▸
      (h.facetPoint_mem_apex_iff (i, corner a)).2 ⟨a, ha, rfl⟩)

/-- Tetrahedra that meet at a point of the complex other than `v` are glued there. -/
theorem IsFacetTable.quot_eq {q q' : Point T} (he : facetPoint V q = facetPoint V q')
    (hv : facetPoint V q ∉ realization N [2 ^ v]) :
    (Quot.mk _ q : Closed T) = Quot.mk _ q' := by
  classical
  set z := facetPoint V q with hzdef
  have hz := h.facetPoint_mem_cell q
  rw [← hzdef] at hz
  set M := maskOf ((List.ofFn (vertexAt V q.1)).filter fun p => decide (z p ≠ 0)) with hMdef
  have hM : ∀ p, M.testBit p ↔ z p ≠ 0 := fun p => by
    rw [hMdef, testBit_maskOf, List.mem_filter, decide_eq_true_iff, List.mem_ofFn]
    exact ⟨And.right, fun hne => ⟨(h.testBit_facet _ (h.index_lt q) p).1
      (by by_contra hh; exact hne (hz.2.1 p fun hc => hh hc.2)), hne⟩⟩
  have hsupp : ∀ p, ¬M.testBit p → z p = 0 := fun p hp => by_contra fun hne => hp ((hM p).2 hne)
  have hfacet : ∀ r : Point T, facetPoint V r = z →
      L[(r.1 : ℕ)]'(h.index_lt r) &&& M = M := fun r hr => by
    rw [Nat.land_comm, land_eq_left_iff]
    intro p hp
    by_contra hh
    exact (hM p).1 hp (hr ▸ (h.facetPoint_mem_cell r).2.1 p fun hc => hh hc.2)
  have hex : ∃ k, ∃ hk : k < L.length, L[k] &&& M = M := ⟨_, h.index_lt q, hfacet q rfl⟩
  obtain ⟨hk, hkM⟩ := Nat.find_spec hex
  set k := Nat.find hex
  have hsub := land_eq_left_iff.1 (Nat.land_comm M _ ▸ hkM)
  set l := (List.ofFn (vertexAt V k)).filter (M.testBit ·) with hldef
  have hl : maskOf l = M := by
    refine Nat.eq_of_testBit_eq fun p => Bool.eq_iff_iff.2 ?_
    rw [testBit_maskOf, hldef, List.mem_filter, List.mem_ofFn]
    exact ⟨And.right, fun hp => ⟨(h.testBit_facet k hk p).1 (hsub p hp), hp⟩⟩
  have hzk : z ∈ cell N L[k] :=
    ⟨hz.1, fun p hp => hsupp p fun hMp => hp
      ⟨by by_contra hh; exact (hM p).1 hMp (hz.2.1 p fun hc => hh hc.1), hsub p hMp⟩, hz.2.2⟩
  obtain ⟨q₀, hq₀, hq₀z⟩ := h.exists_facetPoint_eq hk hzk
  let P : ℕ → Prop := fun j => ∃ r : Point T, (r.1 : ℕ) = j ∧ facetPoint V r = z ∧
    (Quot.mk _ q₀ : Closed T) = Quot.mk _ r
  have hstep : ∀ u a, P u → M.testBit (vertexAt V u a) = false → P (target T u a) := by
    rintro u a ⟨r, rfl, hrz, hr⟩ ha
    have hr0 : r.2.1 a = 0 := by
      rw [← h.facetPoint_vertexAt r a, hrz]
      exact hsupp _ (by simp [ha])
    let σ := Equiv.ofBijective _
      (Finite.injective_iff_bijective.1 (h.across_injective _ (h.index_lt r) a))
    let r' : Point T := (⟨target T r.1 a, h.target_lt _ (h.index_lt r) a⟩,
      ⟨fun c => r.2.1 (σ.symm c), fun c => r.2.2.1 _, (Equiv.sum_comp σ.symm r.2.1).trans r.2.2.2⟩)
    have hg : Glue T r r' :=
      ⟨a, hr0, rfl, fun b => congrArg r.2.1 (σ.symm_apply_apply b)⟩
    exact ⟨r', rfl, (h.facetPoint_eq_of_glue hg).symm.trans hrz, hr.trans (Quot.sound hg)⟩
  have hall : ∀ j, (reachFacets V T M (4 * L.length + 1) [k] 0).testBit j → P j :=
    forall_mem_reachFacets hstep _ _ _
      (fun u hu => ⟨q₀, hq₀.trans (List.mem_singleton.1 hu).symm, hq₀z, rfl⟩) (by simp)
  have hglued : ∀ r : Point T, facetPoint V r = z →
      (Quot.mk _ q₀ : Closed T) = Quot.mk _ r := fun r hr => by
    have hr' := hfacet r hr
    have hmem := h.star k hk l List.filter_sublist (hl ▸ ?_) (hl ▸ ?_) (fun t ht htM => ?_)
      r.1 (h.index_lt r) (hl.symm ▸ hr')
    · obtain ⟨r', hn, hr'z, e⟩ := hall _ (hl ▸ hmem)
      rwa [h.eq_of_facetPoint_eq hn (hr'z.trans hr.symm)] at e
    · intro h0
      obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hz.2.2 ▸ one_ne_zero (α := ℝ))
      exact hp (hsupp p (by simp [h0]))
    · intro hMv
      exact hv ⟨_, List.mem_singleton_self _, hz.1,
        fun p hp => hsupp p fun hMp => hp
          ⟨(by by_contra hh; exact (hM p).1 hMp (hz.2.1 p fun hc => hh hc.1)), hMv ▸ hMp⟩,
        hz.2.2⟩
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
      rw [List.length_take] at hj
      refine Nat.find_min hex (m := j) (by omega) ⟨by omega, ?_⟩
      rwa [List.getElem_take, hl] at htM
  exact (hglued q rfl).symm.trans (hglued q' he.symm)

omit h in
/-- A checked facet list gives a complex whose complement of `v` is the glued space of the
table. -/
theorem nonempty_homeomorph_of_checkFacets (h : checkFacets N v L V T = true) :
    Nonempty ((realization N L \ realization N [2 ^ v] : Set (ℕ → ℝ)) ≃ₜ Space T) := by
  have h := isFacetTable_of_checkFacets h
  let g : Space T → (realization N L \ realization N [2 ^ v] : Set (ℕ → ℝ)) := fun x =>
    ⟨h.closedMap x.1, (h.closedMap x.1).2, fun hh => x.2 ((h.closedMap_mem_apex_iff x.1).1 hh)⟩
  have hcont : Continuous g :=
    (continuous_subtype_val.comp (h.continuous_closedMap.comp continuous_subtype_val)).subtype_mk _
  have hinj : Function.Injective g := fun x y hxy => by
    obtain ⟨⟨q⟩, hx⟩ := x
    obtain ⟨⟨q'⟩, hy⟩ := y
    exact Subtype.ext (h.quot_eq (congrArg Subtype.val hxy)
      fun hh => hx ((h.closedMap_mem_apex_iff _).1 hh))
  have hsurj : Function.Surjective g := fun z => by
    obtain ⟨_, ht, hz⟩ := z.2.1
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ht
    obtain ⟨q, -, hq⟩ := h.exists_facetPoint_eq hk hz
    exact ⟨⟨Quot.mk _ q, fun hh => z.2.2 (hq ▸ (h.closedMap_mem_apex_iff _).2 hh)⟩, Subtype.ext hq⟩
  have hclosed : IsClosedMap g := fun C hC => by
    obtain ⟨D, hD, rfl⟩ := isClosed_induced_iff.1 hC
    refine isClosed_induced_iff.2 ⟨_, ((continuous_subtype_val.comp h.continuous_closedMap
      ).isClosedMap) D hD, ?_⟩
    ext z
    constructor
    · rintro ⟨x, hx, e⟩
      exact ⟨⟨x, fun hh => z.2.2 (e ▸ (h.closedMap_mem_apex_iff x).2 hh)⟩, hx, Subtype.ext e⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.1, hx, rfl⟩
  exact ⟨((Equiv.ofBijective g ⟨hinj, hsurj⟩).toHomeomorphOfContinuousClosed hcont hclosed).symm⟩

end Canon.GluedTetrahedra

end
