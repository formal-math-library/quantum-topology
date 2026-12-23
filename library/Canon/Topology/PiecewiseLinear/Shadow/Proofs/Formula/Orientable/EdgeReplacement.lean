/-
Replacing an edge of a graph by two edges through a new vertex.
-/
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Data.Set.Card

/-!
# Replacing an edge of a graph

In a finite one-dimensional complex with two or three edges at each vertex an edge is replaced by
two edges through a new vertex; the result is again such a graph.

## Main definitions

* `HandleCalculus.Shadow.IsBivalentOrTrivalent`: these graphs.

## Main results

* `HandleCalculus.Shadow.IsBivalentOrTrivalent.exists_replaceEdge`: the replacement.
* `HandleCalculus.Shadow.IsBivalentOrTrivalent.exists_map`: affine images.
-/

noncomputable section

open Set Geometry

namespace HandleCalculus.Shadow

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]

/-- A finite graph with two or three edges at every vertex. -/
structure IsBivalentOrTrivalent (T : SimplicialComplex ℝ E) : Prop where
  /-- There are finitely many faces. -/
  finite : T.faces.Finite
  /-- A face is a vertex or an edge. -/
  card_le : ∀ s ∈ T.faces, s.card ≤ 2
  /-- A vertex has two or three edges. -/
  valence : ∀ x, {x} ∈ T.faces → 2 ≤ {s ∈ T.faces | s.card = 2 ∧ x ∈ s}.ncard ∧
    {s ∈ T.faces | s.card = 2 ∧ x ∈ s}.ncard ≤ 3

variable {T : SimplicialComplex ℝ E}

namespace IsBivalentOrTrivalent

omit [DecidableEq E] in
/-- The graph is the union of its edges. -/
theorem mem_space_iff (h : IsBivalentOrTrivalent T) {z : E} :
    z ∈ T.space ↔ ∃ s ∈ T.faces, s.card = 2 ∧ z ∈ convexHull ℝ (s : Set E) := by
  rw [SimplicialComplex.mem_space_iff]
  refine ⟨fun ⟨s, hs, hz⟩ => ?_, fun ⟨s, hs, _, hz⟩ => ⟨s, hs, hz⟩⟩
  rcases Nat.lt_or_ge s.card 2 with hc | hc
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1
      (le_antisymm (Nat.lt_succ_iff.1 hc) (T.nonempty_of_mem_faces hs).card_pos)
    obtain ⟨t, ht, ht2, hv⟩ := nonempty_of_ncard_ne_zero
      (Nat.pos_iff_ne_zero.1 (zero_lt_two.trans_le (h.valence v hs).1))
    exact ⟨t, ht, ht2, convexHull_mono (by simpa using hv) hz⟩
  · exact ⟨s, hs, le_antisymm (h.card_le s hs) hc, hz⟩

/-- An edge is replaced by two edges through a new vertex that meet the other edges only in the
ends of the old one. -/
theorem exists_replaceEdge (h : IsBivalentOrTrivalent T) {x y c : E} (he : {x, y} ∈ T.faces)
    (hxy : x ≠ y) (hcx : c ≠ x) (hcy : c ≠ y) (hbend : segment ℝ x c ∩ segment ℝ c y ⊆ {c})
    (hmeet : ∀ s ∈ T.faces, s.card = 2 → s ≠ {x, y} →
      convexHull ℝ (s : Set E) ∩ (segment ℝ x c ∪ segment ℝ c y) ⊆ {x, y}) :
    ∃ T' : SimplicialComplex ℝ E, IsBivalentOrTrivalent T' ∧
      ∀ s, s.card = 2 →
        (s ∈ T'.faces ↔ (s ∈ T.faces ∧ s ≠ {x, y}) ∨ s = {x, c} ∨ s = {c, y}) := by
  -- the segments end where they should
  have hyc : y ∉ segment ℝ x c := fun hy =>
    hcy (hbend ⟨hy, right_mem_segment ℝ c y⟩).symm
  have hxc : x ∉ segment ℝ c y := fun hx =>
    hcx (hbend ⟨left_mem_segment ℝ x c, hx⟩).symm
  -- the vertices lie off the new vertex
  have hvert : ∀ v, {v} ∈ T.faces → v ≠ c := by
    rintro v hv rfl
    obtain ⟨t, ht, ht2, hvt⟩ := nonempty_of_ncard_ne_zero
      (Nat.pos_iff_ne_zero.1 (zero_lt_two.trans_le (h.valence v hv).1))
    by_cases hte : t = {x, y}
    · rcases (by simpa [hte] using hvt : v = x ∨ v = y) with rfl | rfl
      exacts [hcx rfl, hcy rfl]
    · rcases hmeet t ht ht2 hte ⟨subset_convexHull ℝ _ hvt,
        Or.inr (left_mem_segment ℝ v y)⟩ with e | e
      exacts [hcx e, hcy e]
  have hcnot : ∀ s ∈ T.faces, c ∉ s := fun s hs hc =>
    hvert c (T.down_closed hs (Finset.singleton_subset_iff.2 hc) (Finset.singleton_nonempty c)) rfl
  have hx : {x} ∈ T.faces := T.down_closed he (by simp) (Finset.singleton_nonempty x)
  have hy : {y} ∈ T.faces := T.down_closed he (by simp) (Finset.singleton_nonempty y)
  have hxc2 : ({x, c} : Finset E).card = 2 := Finset.card_pair hcx.symm
  have hcy2 : ({c, y} : Finset E).card = 2 := Finset.card_pair hcy
  -- the faces
  let new : Set (Finset E) := {{c}, {x, c}, {c, y}}
  have hold : ∀ s ∈ T.faces, s ≠ {x, y} → ∀ t ∈ new,
      convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) ⊆
        convexHull ℝ ((s : Set E) ∩ (t : Set E)) := by
    rintro s hs hse t ht z ⟨hzs, hzt⟩
    have hz2 : z ∈ segment ℝ x c ∪ segment ℝ c y := by
      rcases ht with rfl | rfl | rfl
      · rw [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] at hzt
        exact Or.inl (hzt ▸ right_mem_segment ℝ x c)
      · exact Or.inl (by simpa [convexHull_pair] using hzt)
      · exact Or.inr (by simpa [convexHull_pair] using hzt)
    -- an edge through `z` other than the replaced one
    obtain ⟨s', hs', hs'2, hs'e, hzs'⟩ : ∃ s' ∈ T.faces, s'.card = 2 ∧ s' ≠ {x, y} ∧
        z ∈ convexHull ℝ (s' : Set E) := by
      rcases Nat.lt_or_ge s.card 2 with hc | hc
      · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1
          (le_antisymm (Nat.lt_succ_iff.1 hc) (T.nonempty_of_mem_faces hs).card_pos)
        obtain ⟨t, ⟨ht1, ht2, hvt⟩, hte⟩ :=
          exists_ne_of_one_lt_ncard ((h.valence v hs).1 : 1 < _) ({x, y} : Finset E)
        exact ⟨t, ht1, ht2, hte, convexHull_mono (by simpa using hvt) hzs⟩
      · exact ⟨s, hs, le_antisymm (h.card_le s hs) hc, hse, hzs⟩
    have hzv : z = x ∨ z = y := hmeet s' hs' hs'2 hs'e ⟨hzs', hz2⟩
    refine subset_convexHull ℝ _ ⟨?_, ?_⟩
    · rcases hzv with rfl | rfl
      · exact (SimplicialComplex.vertex_mem_convexHull_iff hx hs).1 hzs
      · exact (SimplicialComplex.vertex_mem_convexHull_iff hy hs).1 hzs
    · rcases ht with rfl | rfl | rfl
      · rw [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] at hzt
        simp [hzt]
      · rw [Finset.coe_pair, convexHull_pair] at hzt
        rcases hzv with rfl | rfl
        exacts [by simp, absurd hzt hyc]
      · rw [Finset.coe_pair, convexHull_pair] at hzt
        rcases hzv with rfl | rfl
        exacts [absurd hzt hxc, by simp]
  have hnew : ∀ s ∈ new, ∀ t ∈ new, convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) ⊆
      convexHull ℝ ((s : Set E) ∩ (t : Set E)) := by
    intro s hs t ht z ⟨hzs, hzt⟩
    have hc : c ∈ s ∧ c ∈ t := by
      constructor
      · rcases hs with rfl | rfl | rfl <;> simp
      · rcases ht with rfl | rfl | rfl <;> simp
    by_cases hst : s = t
    · rw [hst, inter_self]; exact hzt
    suffices z = c by subst this; exact subset_convexHull ℝ _ ⟨hc.1, hc.2⟩
    rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;>
      simp only [Finset.coe_pair, Finset.coe_singleton, convexHull_pair, convexHull_singleton,
        mem_singleton_iff] at hzs hzt
    · exact hzs
    · exact hzs
    · exact hzs
    · exact hzt
    · exact absurd rfl hst
    · exact hbend ⟨hzs, hzt⟩
    · exact hzt
    · exact hbend ⟨hzt, hzs⟩
    · exact absurd rfl hst
  let T' : SimplicialComplex ℝ E :=
    { faces := (T.faces \ {{x, y}}) ∪ new
      isRelLowerSet_faces := by
        rintro s (⟨hs, hse⟩ | hs)
        · refine ⟨T.nonempty_of_mem_faces hs, fun u hu hne => Or.inl ⟨T.down_closed hs hu hne, ?_⟩⟩
          rintro rfl
          exact hse (Finset.eq_of_subset_of_card_le hu
            ((Finset.card_pair hxy).symm ▸ h.card_le s hs)).symm
        · refine ⟨by rcases hs with rfl | rfl | rfl <;> simp, fun u hu hne => ?_⟩
          have hu2 : u = s ∨ ∃ v ∈ s, u = {v} := by
            rcases hne.card_pos.nat_succ_le.eq_or_lt with e | e
            · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 e.symm
              exact Or.inr ⟨v, hu (Finset.mem_singleton_self v), rfl⟩
            · refine Or.inl (Finset.eq_of_subset_of_card_le hu ?_)
              have : s.card ≤ 2 := by
                rcases hs with rfl | rfl | rfl <;> simp [hxc2, hcy2]
              omega
          rcases hu2 with rfl | ⟨v, hv, rfl⟩
          · exact Or.inr hs
          · have hv' : v = c ∨ v = x ∨ v = y := by
              rcases hs with rfl | rfl | rfl <;> simp at hv <;> tauto
            rcases hv' with rfl | rfl | rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl ⟨hx, fun e => by
                have := congrArg Finset.card (mem_singleton_iff.1 e)
                simp [Finset.card_pair hxy] at this⟩
            · exact Or.inl ⟨hy, fun e => by
                have := congrArg Finset.card (mem_singleton_iff.1 e)
                simp [Finset.card_pair hxy] at this⟩
      indep := by
        rintro s (⟨hs, -⟩ | hs)
        · exact T.indep hs
        · classical
          rcases hs with rfl | rfl | rfl
          · exact affineIndependent_of_subsingleton ℝ _
          · refine (affineIndependent_of_ne ℝ hcx.symm).range.mono ?_
            simp [Matrix.range_cons, Set.pair_comm]
          · refine (affineIndependent_of_ne ℝ hcy).range.mono ?_
            simp [Matrix.range_cons, Set.pair_comm]
      inter_subset_convexHull := by
        rintro s t (⟨hs, hse⟩ | hs) (⟨ht, hte⟩ | ht)
        · exact T.inter_subset_convexHull hs ht
        · exact hold s hs hse t ht
        · rw [inter_comm, inter_comm (s : Set E)]
          exact hold t ht hte s hs
        · exact hnew s hs t ht }
  have hfaces : ∀ s, s.card = 2 →
      (s ∈ T'.faces ↔ (s ∈ T.faces ∧ s ≠ {x, y}) ∨ s = {x, c} ∨ s = {c, y}) := by
    intro s hs
    show (s ∈ T.faces ∧ s ≠ {x, y}) ∨ s ∈ new ↔ _
    refine or_congr_right ⟨?_, fun e => Or.inr e⟩
    rintro (rfl | e | e)
    exacts [by simp at hs, Or.inl e, Or.inr e]
  refine ⟨T', ⟨(h.finite.sdiff).union (by simp [new]), ?_, fun v hv => ?_⟩, hfaces⟩
  · rintro s (⟨hs, -⟩ | hs)
    · exact h.card_le s hs
    · rcases hs with rfl | rfl | rfl <;> simp [hxc2, hcy2]
  set A := {s ∈ T.faces | s.card = 2 ∧ v ∈ s} with hA
  set A' := {s ∈ T'.faces | s.card = 2 ∧ v ∈ s} with hA'
  by_cases hvc : v = c
  · subst hvc
    have : A' = {{x, v}, {v, y}} := by
      ext s
      constructor
      · rintro ⟨hs, hs2, hvs⟩
        exact ((hfaces s hs2).1 hs).resolve_left fun ⟨hs', _⟩ => hcnot s hs' hvs
      · rintro (rfl | rfl)
        · exact ⟨(hfaces _ hxc2).2 (Or.inr (Or.inl rfl)), hxc2, by simp⟩
        · exact ⟨(hfaces _ hcy2).2 (Or.inr (Or.inr rfl)), hcy2, by simp⟩
    rw [this, ncard_pair]
    · omega
    · intro e
      have : x ∈ ({v, y} : Finset E) := e ▸ by simp
      simp [hcx.symm, hxy] at this
  · have hvT : {v} ∈ T.faces := by
      rcases hv with ⟨hv, -⟩ | e | e | e
      · exact hv
      · exact absurd (Finset.singleton_injective e) hvc
      · exact absurd (congrArg Finset.card e) (by simp [hxc2])
      · exact absurd (congrArg Finset.card (mem_singleton_iff.1 e)) (by simp [hcy2])
    have hAfin : A.Finite := h.finite.subset fun s hs => hs.1
    have hA'eq : A' = if v = x then insert {x, c} (A \ {{x, y}})
        else if v = y then insert {c, y} (A \ {{x, y}}) else A := by
      ext s
      have hs' : s ∈ A' ↔ s.card = 2 ∧ v ∈ s ∧
          ((s ∈ T.faces ∧ s ≠ {x, y}) ∨ s = {x, c} ∨ s = {c, y}) :=
        ⟨fun ⟨a, b, d⟩ => ⟨b, d, (hfaces s b).1 a⟩, fun ⟨b, d, a⟩ => ⟨(hfaces s b).2 a, b, d⟩⟩
      rw [hs']
      split_ifs with h1 h2
      · subst h1
        simp only [A, mem_insert_iff, mem_sdiff, mem_ofPred_eq, mem_singleton_iff]
        constructor
        · rintro ⟨b, d, a | a | a⟩
          · exact Or.inr ⟨⟨a.1, b, d⟩, a.2⟩
          · exact Or.inl a
          · simp [a, hcx.symm, hxy] at d
        · rintro (rfl | ⟨⟨a, b, d⟩, e⟩)
          · exact ⟨hxc2, by simp, by simp⟩
          · exact ⟨b, d, Or.inl ⟨a, e⟩⟩
      · subst h2
        simp only [A, mem_insert_iff, mem_sdiff, mem_ofPred_eq, mem_singleton_iff]
        constructor
        · rintro ⟨b, d, a | a | a⟩
          · exact Or.inr ⟨⟨a.1, b, d⟩, a.2⟩
          · simp [a, hcy.symm, h1] at d
          · exact Or.inl a
        · rintro (rfl | ⟨⟨a, b, d⟩, e⟩)
          · exact ⟨hcy2, by simp, by simp⟩
          · exact ⟨b, d, Or.inl ⟨a, e⟩⟩
      · simp only [A, mem_ofPred_eq]
        constructor
        · rintro ⟨b, d, a | a | a⟩
          · exact ⟨a.1, b, d⟩
          · simp [a, hvc, h1] at d
          · simp [a, hvc, h2] at d
        · rintro ⟨a, b, d⟩
          exact ⟨b, d, Or.inl ⟨a, fun e => by simp [e, h1, h2] at d⟩⟩
    have hsame : A'.ncard = A.ncard := by
      rw [hA'eq]
      have key : ∀ s : Finset E, c ∈ s → ({x, y} : Finset E) ∈ A →
          (insert s (A \ {{x, y}})).ncard = A.ncard := fun s hcs hxyA => by
        rw [ncard_insert_of_notMem (fun hs => hcnot s hs.1.1 hcs) hAfin.sdiff,
          ncard_sdiff_singleton_add_one hxyA hAfin]
      split_ifs with h1 h2
      · exact key _ (by simp) ⟨he, Finset.card_pair hxy, by simp [h1]⟩
      · exact key _ (by simp) ⟨he, Finset.card_pair hxy, by simp [h2]⟩
      · rfl
    rw [hsame]
    exact h.valence v hvT

omit [DecidableEq E] in
/-- An injective affine map carries such a graph to one. -/
theorem exists_map {F : Type*} [AddCommGroup F] [Module ℝ F] [DecidableEq F]
    (h : IsBivalentOrTrivalent T) (L : E →ᵃ[ℝ] F) (hL : Function.Injective L) :
    ∃ T' : SimplicialComplex ℝ F, IsBivalentOrTrivalent T' ∧
      T'.faces = (fun s => s.image L) '' T.faces ∧ T'.space = L '' T.space := by
  classical
  have himg : ∀ s : Finset E, convexHull ℝ ((s.image L : Finset F) : Set F) =
      L '' convexHull ℝ (s : Set E) := fun s => by
    rw [Finset.coe_image, L.image_convexHull]
  let T' : SimplicialComplex ℝ F :=
    { faces := (fun s => s.image L) '' T.faces
      isRelLowerSet_faces := by
        rintro _ ⟨s, hs, rfl⟩
        refine ⟨(T.nonempty_of_mem_faces hs).image L, fun u hu hne => ?_⟩
        refine ⟨s.filter (L · ∈ u), T.down_closed hs (Finset.filter_subset _ _) ?_, ?_⟩
        · obtain ⟨y, hy⟩ := hne
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (hu hy)
          exact ⟨v, Finset.mem_filter.2 ⟨hv, hy⟩⟩
        · ext y
          simp only [Finset.mem_image, Finset.mem_filter]
          refine ⟨fun ⟨v, ⟨_, hv⟩, e⟩ => e ▸ hv, fun hy => ?_⟩
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (hu hy)
          exact ⟨v, ⟨hv, hy⟩, rfl⟩
      indep := by
        rintro _ ⟨s, hs, rfl⟩
        have := ((T.indep hs).map' L hL).range
        refine this.mono ?_
        rintro y hy
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hy
        exact ⟨⟨v, hv⟩, rfl⟩
      inter_subset_convexHull := by
        rintro _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
        rw [himg, himg, ← image_inter hL, Finset.coe_image, Finset.coe_image, ← image_inter hL,
          ← L.image_convexHull]
        exact image_mono (T.inter_subset_convexHull hs ht) }
  refine ⟨T', ⟨h.finite.image _, ?_, ?_⟩, rfl, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact Finset.card_image_le.trans (h.card_le s hs)
  · rintro y ⟨s, hs, e⟩
    obtain ⟨v, rfl⟩ : ∃ v, s = {v} := Finset.card_eq_one.1 <| by
      rw [← Finset.card_image_of_injective s hL]; simp [e]
    obtain rfl : L v = y := by simpa using e
    have : {u ∈ T'.faces | u.card = 2 ∧ L v ∈ u} =
        (fun s => s.image L) '' {u ∈ T.faces | u.card = 2 ∧ v ∈ u} := by
      ext u
      constructor
      · rintro ⟨⟨w, hw, rfl⟩, hc, hm⟩
        rw [Finset.card_image_of_injective _ hL] at hc
        exact ⟨w, ⟨hw, hc, by simpa [hL.eq_iff] using hm⟩, rfl⟩
      · rintro ⟨w, ⟨hw, hc, hm⟩, rfl⟩
        exact ⟨⟨w, hw, rfl⟩, by rwa [Finset.card_image_of_injective _ hL],
          Finset.mem_image_of_mem _ hm⟩
    rw [this, ncard_image_of_injective _ (Finset.image_injective hL)]
    exact h.valence v hs
  · simp only [SimplicialComplex.space, T', biUnion_image, image_iUnion₂, himg]

end IsBivalentOrTrivalent

end HandleCalculus.Shadow
