import Canon.Published2.SingularSurface.DoubleCurve

/-!
# Tests for the double curves of a singular disc

* A disc made of a triangle and four rings around it, with the boundary of the triangle glued to the
  third circle around it, has the first circle as a closed double curve with the third circle as
  its partner; the double edges are the six pairs of glued edges.
* A double curve ends at a branch point, and goes straight through a triple point.
* An injective map has no double curves. Neither has a map that folds a triangle onto another one,
  nor one that makes two discs touch along three edges with a common end.
* A double curve is the partner of its partner; a double curve and its partner are sets of edges
  with the same images; a double curve is not empty.
-/

namespace Published2.SingularSurface.DoubleCurveSanity

variable {V W : Type*} {K : PreAbstractSimplicialComplex V} {f : V → W} {J J' : Set (Finset V)}

/-! ### First properties -/

/-- The exchange of the two edges carries double edges to double edges, and moves each of them. -/
theorem swap_mem_doubleEdges {p : Finset V × Finset V} (h : p ∈ doubleEdges K f) :
    p.swap ∈ doubleEdges K f ∧ p.swap ≠ p := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := h
  refine ⟨⟨h₂, h₁, h₄, h₃, h₅.symm, ?_, h₇.symm⟩, fun h => h₅ (congrArg Prod.snd h)⟩
  have := congrArg Set.ncard h₇
  rw [Set.InjOn.ncard_image h₆, Set.ncard_coe_finset, h₃] at this
  exact Set.injOn_of_ncard_image_eq (by simpa [h₄] using this.symm) p.2.finite_toSet

/-- A double curve is the partner of its partner. -/
theorem symm (h : IsDoubleCurve K f J J') : IsDoubleCurve K f J' J := by
  obtain ⟨p, hp, C, rfl, h₁, h₂, rfl, rfl⟩ := h
  set R : Finset V × Finset V → Finset V × Finset V → Prop := fun q r => r ∈ doubleEdges K f ∧
    ∃ v v', v ∈ q.1 ∧ v ∈ r.1 ∧ v' ∈ q.2 ∧ v' ∈ r.2 ∧ v ≠ v' ∧ f v = f v'
  have key (p q) (h : Relation.ReflTransGen R p q) : Relation.ReflTransGen R p.swap q.swap :=
    h.lift Prod.swap fun q r ⟨hr, v, v', h₁, h₂, h₃, h₄, h₅, h₆⟩ =>
      ⟨(swap_mem_doubleEdges hr).1, v', v, h₃, h₄, h₁, h₂, h₅.symm, h₆.symm⟩
  have hC (q) : Relation.ReflTransGen R p.swap q ↔ Relation.ReflTransGen R p q.swap :=
    ⟨key _ _, fun h => key _ _ h⟩
  refine ⟨p.swap, (swap_mem_doubleEdges hp).1, _, rfl, fun v v' hv hf => ?_, ?_, ?_, ?_⟩
  · refine le_of_eq_of_le ?_ (h₁ v' v hv.symm hf.symm)
    rw [← Set.InjOn.encard_image (f := Prod.swap) Prod.swap_injective.injOn]
    rw [Set.image_swap_eq_preimage_swap]
    exact congrArg _ (Set.ext fun q => and_congr (hC q.swap) and_comm)
  · exact fun q hq s hs t ht hs' ht' h h' h'' => h₂ q.swap ((hC q).mp hq) t ht s hs ht' hs' h' h h''.symm
  · ext e
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q.swap, (hC _).mpr hq, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q.swap, (hC _).mp hq, rfl⟩
  · ext e
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q.swap, (hC _).mpr hq, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q.swap, (hC _).mp hq, rfl⟩

/-- A double curve is not empty and consists of edges of the complex. -/
theorem nonempty_and_subset (h : IsDoubleCurve K f J J') :
    J.Nonempty ∧ ∀ e ∈ J, e ∈ K ∧ e.card = 2 := by
  obtain ⟨p, hp, C, rfl, -, -, rfl, rfl⟩ := h
  refine ⟨⟨p.1, p, .refl, rfl⟩, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  obtain h | ⟨_, -, h, -⟩ := Relation.ReflTransGen.cases_tail hq
  · exact h ▸ ⟨hp.1, hp.2.2.1⟩
  · exact ⟨h.1, h.2.2.1⟩

/-- The map glues the double curve to its partner: they have the same images. -/
theorem image_eq (h : IsDoubleCurve K f J J') :
    (fun e : Finset V => f '' e) '' J = (fun e : Finset V => f '' e) '' J' := by
  obtain ⟨p, hp, C, rfl, -, -, rfl, rfl⟩ := h
  rw [Set.image_image, Set.image_image]
  refine Set.image_congr fun q hq => ?_
  obtain rfl | ⟨_, -, h, -⟩ := Relation.ReflTransGen.cases_tail hq
  exacts [hp.2.2.2.2.2.2, h.2.2.2.2.2.2]

/-- An injective map, a non-singular surface, has no double curves. -/
theorem not_isDoubleCurve_of_injective (hf : Function.Injective f) :
    doubleEdges K f = ∅ ∧ ¬ IsDoubleCurve K f J J' := by
  have h : doubleEdges K f = ∅ := Set.eq_empty_of_forall_notMem fun p hp =>
    hp.2.2.2.2.1 (Finset.coe_injective (hf.image_injective hp.2.2.2.2.2.2))
  exact ⟨h, fun ⟨p, hp, _⟩ => Set.notMem_empty p (h ▸ hp)⟩

/-! ### A singular disc with a closed double curve -/

/-- The triangles of a disc with fifteen vertices: a triangle in the middle with the vertices
`(0, i)`, and four rings of six triangles around it, between the circles of the vertices `(r, i)`
and `(r + 1, i)`. -/
def triangle : Option (Fin 4 × Fin 3 × Bool) → Finset (Fin 5 × Fin 3)
  | none => {(0, 0), (0, 1), (0, 2)}
  | some (r, i, false) => {(r.castSucc, i), (r.castSucc, i + 1), (r.succ, i)}
  | some (r, i, true) => {(r.castSucc, i + 1), (r.succ, i), (r.succ, i + 1)}

/-- The disc with these triangles. -/
def disc : PreAbstractSimplicialComplex (Fin 5 × Fin 3) where
  faces := {s | s.Nonempty ∧ ∃ x, s ⊆ triangle x}
  isRelLowerSet_faces := fun _ ⟨h, x, hs⟩ => ⟨h, fun _ h' h'' => ⟨h'', x, h'.trans hs⟩⟩

/-- The map that glues the fourth circle of the disc to the first one and does nothing else. -/
def glue (v : Fin 5 × Fin 3) : Fin 5 × Fin 3 :=
  if v.1 = 3 then (0, v.2) else v

/-- Neighbouring vertices of the disc lie on one circle or on neighbouring circles. -/
theorem near_of_mem {u v : Fin 5 × Fin 3} (h : {u, v} ∈ disc) :
    u.1.1 ≤ v.1.1 + 1 ∧ v.1.1 ≤ u.1.1 + 1 := by
  have key : ∀ x, ∀ u ∈ triangle x, ∀ v ∈ triangle x, u.1.1 ≤ v.1.1 + 1 := by decide +kernel
  obtain ⟨-, x, h⟩ := h
  exact ⟨key x u (h (by simp)) v (h (by simp)), key x v (h (by simp)) u (h (by simp))⟩

/-- Only the points of the first circle and those of the fourth are glued. -/
theorem glue_eq_glue_iff : ∀ {u v : Fin 5 × Fin 3}, glue u = glue v ↔
    u = v ∨ u.1 = 0 ∧ v.1 = 3 ∧ u.2 = v.2 ∨ u.1 = 3 ∧ v.1 = 0 ∧ u.2 = v.2 := by
  decide +kernel

/-- The disc has Euler characteristic one: 15 vertices, 39 edges and 25 triangles. -/
theorem card_disc : (Finset.univ.filter fun p : (Fin 5 × Fin 3) × (Fin 5 × Fin 3) =>
    p.1 ≠ p.2 ∧ ∃ x, p.1 ∈ triangle x ∧ p.2 ∈ triangle x).card = 2 * 39 := by
  decide +kernel

/-- The edges of the circle `r` of the disc. -/
def circleEdge (r : Fin 5) (i : Fin 3) : Finset (Fin 5 × Fin 3) :=
  {(r, i), (r, i + 1)}

/-- The double edges of this singular disc are the six pairs of glued edges. -/
theorem doubleEdges_glue : doubleEdges disc glue =
    Set.range (fun i => (circleEdge 0 i, circleEdge 3 i)) ∪
      Set.range (fun i => (circleEdge 3 i, circleEdge 0 i)) := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro ⟨e, e'⟩ ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp h₃
    obtain ⟨u', v', huv', rfl⟩ := Finset.card_eq_two.mp h₄
    have key : ∀ i j : Fin 3, i ≠ j → ∃ k, ∀ r, circleEdge r k = {(r, i), (r, j)} := by
      decide +kernel
    have main (u' v') (h₂ : {u', v'} ∈ disc) (h₅ : ({u, v} : Finset (Fin 5 × Fin 3)) ≠ {u', v'})
        (hu : glue u = glue u') (hv : glue v = glue v') :
        (({u, v}, {u', v'}) : Finset (Fin 5 × Fin 3) × Finset (Fin 5 × Fin 3)) ∈
          Set.range (fun i => (circleEdge 0 i, circleEdge 3 i)) ∪
            Set.range (fun i => (circleEdge 3 i, circleEdge 0 i)) := by
      have n₁ := near_of_mem h₁
      have n₂ := near_of_mem h₂
      obtain ⟨a, i⟩ := u
      obtain ⟨b, j⟩ := v
      obtain ⟨a', i'⟩ := u'
      obtain ⟨b', j'⟩ := v'
      rw [glue_eq_glue_iff] at hu hv
      dsimp only at n₁ n₂ hu hv
      rcases hu with hu | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        rcases hv with hv | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact (h₅ (by rw [hu, hv])).elim
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hu
        simp at n₁ n₂; omega
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hu
        simp at n₁ n₂; omega
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hv
        simp at n₁ n₂; omega
      · obtain ⟨k, hk⟩ := key i j (by rintro rfl; exact huv rfl)
        exact .inl ⟨k, Prod.ext (hk 0) (hk 3)⟩
      · simp at n₁
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hv
        simp at n₁ n₂; omega
      · simp at n₁
      · obtain ⟨k, hk⟩ := key i j (by rintro rfl; exact huv rfl)
        exact .inr ⟨k, Prod.ext (hk 3) (hk 0)⟩
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_pair] at h₇
    rcases Set.pair_eq_pair_iff.mp h₇ with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact main u' v' h₂ h₅ hu hv
    · rw [Finset.pair_comm u' v'] at h₂ h₅ ⊢
      exact main v' u' h₂ h₅ hu hv
  · have key : ∀ i, (∃ x, circleEdge 0 i ⊆ triangle x) ∧ (∃ x, circleEdge 3 i ⊆ triangle x) ∧
        (circleEdge 0 i).card = 2 ∧ (circleEdge 3 i).card = 2 ∧ circleEdge 0 i ≠ circleEdge 3 i ∧
        ((circleEdge 0 i).image glue).card = (circleEdge 0 i).card ∧
        (circleEdge 0 i).image glue = (circleEdge 3 i).image glue := by decide +kernel
    have hne (r i) : (circleEdge r i).Nonempty := ⟨_, Finset.mem_insert_self _ _⟩
    have h₁ : ∀ i, (circleEdge 0 i, circleEdge 3 i) ∈ doubleEdges disc glue := by
      intro i
      obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := key i
      refine ⟨⟨hne 0 i, h₁⟩, ⟨hne 3 i, h₂⟩, h₃, h₄, h₅, Finset.injOn_of_card_image_eq h₆, ?_⟩
      rw [← Finset.coe_image, ← Finset.coe_image, h₇]
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    exacts [h₁ i, (swap_mem_doubleEdges (h₁ i)).1]

/-- The double edges on one side of the gluing are linked by chains of neighbours, and no chain
leads to the other side. -/
theorem class_glue {r r' : Fin 5} (h : r = 0 ∧ r' = 3 ∨ r = 3 ∧ r' = 0) (i : Fin 3) :
    {q | Relation.ReflTransGen (fun q r => r ∈ doubleEdges disc glue ∧
      ∃ v v', v ∈ q.1 ∧ v ∈ r.1 ∧ v' ∈ q.2 ∧ v' ∈ r.2 ∧ v ≠ v' ∧ glue v = glue v')
        (circleEdge r i, circleEdge r' i) q} =
      Set.range fun i => (circleEdge r i, circleEdge r' i) := by
  have hD (i) : (circleEdge r i, circleEdge r' i) ∈ doubleEdges disc glue := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [doubleEdges_glue ▸ .inl ⟨i, rfl⟩, doubleEdges_glue ▸ .inr ⟨i, rfl⟩]
  refine Set.Subset.antisymm (fun q hq => ?_) ?_
  · induction hq with
    | refl => exact ⟨i, rfl⟩
    | tail _ h' ih =>
      obtain ⟨j, rfl⟩ := ih
      obtain ⟨h', v, -, h₁, h₂, -⟩ := h'
      have key : ∀ i j, ∀ v ∈ circleEdge 0 i, v ∉ circleEdge 3 j := by decide +kernel
      rw [doubleEdges_glue] at h'
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> obtain h' | h' := h'
      · exact h'
      · obtain ⟨k, rfl⟩ := h'
        exact (key j k v h₁ h₂).elim
      · obtain ⟨k, rfl⟩ := h'
        exact (key k j v h₂ h₁).elim
      · exact h'
  · rintro _ ⟨j, rfl⟩
    have key : ∀ i j, ∃ k, ∀ r, (r, k) ∈ circleEdge r i ∧ (r, k) ∈ circleEdge r j := by
      decide +kernel
    obtain ⟨k, hk⟩ := key i j
    refine .single ⟨hD j, (r, k), (r', k), (hk r).1, (hk r).2, (hk r').1, (hk r').2, ?_⟩
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [glue]

/-- **Example.** The singular disc has one closed double curve, in its interior: the first circle,
with the fourth circle as its partner, or the other way round. In particular a single edge of the
circle is not a double curve, and the curve is not its own partner. -/
theorem isDoubleCurve_glue_iff {J J' : Set (Finset (Fin 5 × Fin 3))} : IsDoubleCurve disc glue J J' ↔
    J = Set.range (circleEdge 0) ∧ J' = Set.range (circleEdge 3) ∨
      J = Set.range (circleEdge 3) ∧ J' = Set.range (circleEdge 0) := by
  have main : IsDoubleCurve disc glue (Set.range (circleEdge 0)) (Set.range (circleEdge 3)) := by
    refine ⟨(circleEdge 0 0, circleEdge 3 0), doubleEdges_glue ▸ .inl ⟨0, rfl⟩, _,
      (class_glue (.inl ⟨rfl, rfl⟩) 0).symm, ?_, ?_, ?_, ?_⟩
    · intro v v' _ _
      have key : ∀ i v, v ∈ circleEdge 0 i → i = v.2 ∨ i = v.2 + 2 := by decide +kernel
      refine (Set.encard_le_encard (t := {(circleEdge 0 v.2, circleEdge 3 v.2),
        (circleEdge 0 (v.2 + 2), circleEdge 3 (v.2 + 2))}) ?_).trans
          ((Set.encard_insert_le _ _).trans_eq (by rw [Set.encard_singleton]; rfl))
      rintro _ ⟨⟨i, rfl⟩, hv, -⟩
      obtain h | h := key i v hv
      exacts [.inl (by simp [h]), .inr (by simp [h])]
    · rintro _ ⟨i, rfl⟩ s ⟨-, x, hs⟩ t ⟨-, y, ht⟩ hs' ht' h h' hst
      have card : ∀ x, (triangle x).card ≤ 3 := by decide +kernel
      have key : ∀ x y i, circleEdge 0 i ⊆ triangle x → circleEdge 3 i ⊆ triangle y →
          (triangle x).image glue ≠ (triangle y).image glue := by decide +kernel
      obtain rfl := Finset.eq_of_subset_of_card_le hs ((card x).trans_eq hs'.symm)
      obtain rfl := Finset.eq_of_subset_of_card_le ht ((card y).trans_eq ht'.symm)
      rw [← Finset.coe_image, ← Finset.coe_image] at hst
      exact key x y i h h' (Finset.coe_injective hst)
    · rw [← Set.range_comp]
      rfl
    · rw [← Set.range_comp]
      rfl
  constructor
  · rintro ⟨p, hp, C, rfl, -, -, rfl, rfl⟩
    rw [doubleEdges_glue] at hp
    obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := hp
    · left
      rw [class_glue (.inl ⟨rfl, rfl⟩) i, ← Set.range_comp, ← Set.range_comp]
      exact ⟨rfl, rfl⟩
    · right
      rw [class_glue (.inr ⟨rfl, rfl⟩) i, ← Set.range_comp, ← Set.range_comp]
      exact ⟨rfl, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [main, symm main]

/-! ### A double curve that ends at a branch point, and a fold -/

/-- Double edges in terms of vertices: `f` glues the edge `uv` to the edge `u'v'`, taking `u` and
`u'` to one vertex and `v` and `v'` to another one. -/
theorem mem_doubleEdges_iff [DecidableEq V] {p : Finset V × Finset V} : p ∈ doubleEdges K f ↔
    ∃ u v u' v', p = ({u, v}, {u', v'}) ∧ {u, v} ∈ K ∧ {u', v'} ∈ K ∧ (u, v) ≠ (u', v') ∧
      f u ≠ f v ∧ f u = f u' ∧ f v = f v' := by
  constructor
  · obtain ⟨e, e'⟩ := p
    rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp h₃
    obtain ⟨u', v', -, rfl⟩ := Finset.card_eq_two.mp h₄
    have h₈ : f u ≠ f v := fun h => huv (h₆ (by simp) (by simp) h)
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_pair] at h₇
    rcases Set.pair_eq_pair_iff.mp h₇ with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact ⟨u, v, u', v', rfl, h₁, h₂, by rintro ⟨⟩; exact h₅ rfl, h₈, hu, hv⟩
    · refine ⟨u, v, v', u', by rw [Finset.pair_comm u'], h₁, by rwa [Finset.pair_comm], ?_, h₈, hu, hv⟩
      rintro ⟨⟩
      exact h₅ (Finset.pair_comm _ _)
  · rintro ⟨u, v, u', v', rfl, h₁, h₂, h₃, h₄, h₅, h₆⟩
    have huv : u ≠ v := fun h => h₄ (h ▸ rfl)
    have huv' : u' ≠ v' := fun h => h₄ (h₅.trans (h ▸ h₆.symm))
    refine ⟨h₁, h₂, Finset.card_pair huv, Finset.card_pair huv', fun h => ?_, ?_, ?_⟩
    · have h' := congrArg (fun s : Finset V => (s : Set V)) h
      simp only [Finset.coe_insert, Finset.coe_singleton] at h'
      rcases Set.pair_eq_pair_iff.mp h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [h₃ rfl, h₄ h₆.symm]
    · simpa only [Finset.coe_insert, Finset.coe_singleton, Set.injOn_pair] using fun h => (h₄ h).elim
    · simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_pair, h₅, h₆]

/-- Six triangles around the vertex `6`. -/
def coneTriangle (i : Fin 6) : Finset (Fin 7) :=
  {6, i.castSucc, (i + 1).castSucc}

/-- The disc with these triangles. -/
def cone : PreAbstractSimplicialComplex (Fin 7) where
  faces := {s | s.Nonempty ∧ ∃ i, s ⊆ coneTriangle i}
  isRelLowerSet_faces := fun _ ⟨h, x, hs⟩ => ⟨h, fun _ h' h'' => ⟨h'', x, h'.trans hs⟩⟩

/-- The map that glues the vertex `3` of this disc to the opposite vertex `0`. -/
def pinch (v : Fin 7) : Fin 7 :=
  if v = 3 then 0 else v

/-- **Example.** When two opposite edges at the middle vertex are glued, this vertex is a branch
point, and the double curve is one of the two edges: it ends at the branch point and does not run on
into its partner. -/
theorem isDoubleCurve_pinch : IsDoubleCurve cone pinch {{6, 0}} {{6, 3}} := by
  have hD (p) : p ∈ doubleEdges cone pinch ↔ p = ({6, 0}, {6, 3}) ∨ p = ({6, 3}, {6, 0}) := by
    rw [mem_doubleEdges_iff]
    constructor
    · rintro ⟨u, v, u', v', rfl, ⟨-, i, h₁⟩, ⟨-, j, h₂⟩, h₃, h₄, h₅, h₆⟩
      have key : ∀ u v u' v' : Fin 7, (∃ i, u ∈ coneTriangle i ∧ v ∈ coneTriangle i) →
          (∃ i, u' ∈ coneTriangle i ∧ v' ∈ coneTriangle i) → ¬ (u = u' ∧ v = v') →
          pinch u ≠ pinch v → pinch u = pinch u' → pinch v = pinch v' →
          (u = 6 ∧ u' = 6 ∧ (v = 0 ∧ v' = 3 ∨ v = 3 ∧ v' = 0)) ∨
            v = 6 ∧ v' = 6 ∧ (u = 0 ∧ u' = 3 ∨ u = 3 ∧ u' = 0) := by
        decide +kernel
      rcases key u v u' v' ⟨i, h₁ (by simp), h₁ (by simp)⟩ ⟨j, h₂ (by simp), h₂ (by simp)⟩
        (fun h => h₃ (Prod.ext h.1 h.2)) h₄ h₅ h₆ with
        ⟨rfl, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      exacts [.inl rfl, .inr rfl, .inl (by decide), .inr (by decide)]
    · have h₀ : ({6, 0} : Finset (Fin 7)) ∈ cone := ⟨⟨6, by simp⟩, 0, by decide⟩
      have h₃ : ({6, 3} : Finset (Fin 7)) ∈ cone := ⟨⟨6, by simp⟩, 3, by decide⟩
      rintro (rfl | rfl)
      exacts [⟨6, 0, 6, 3, rfl, h₀, h₃, by decide, by decide, by decide, by decide⟩,
        ⟨6, 3, 6, 0, rfl, h₃, h₀, by decide, by decide, by decide, by decide⟩]
  refine ⟨({6, 0}, {6, 3}), (hD _).mpr (.inl rfl), {({6, 0}, {6, 3})}, ?_, ?_, ?_, ?_, ?_⟩
  · refine Set.Subset.antisymm (fun q hq => hq ▸ .refl) fun q hq => ?_
    induction hq with
    | refl => rfl
    | tail _ h ih =>
      obtain rfl := ih
      obtain ⟨h, v, v', h₁, h₂, h₃, h₄, h₅, -⟩ := h
      obtain rfl | rfl := (hD _).mp h
      · rfl
      · have key : ∀ v ∈ ({6, 0} : Finset (Fin 7)), v ∈ ({6, 3} : Finset (Fin 7)) → v = 6 := by
          decide
        exact (h₅ ((key v h₁ h₂).trans (key v' h₄ h₃).symm)).elim
  · intro v v' _ _
    exact (Set.encard_le_encard (Set.sep_subset _ _)).trans
      ((Set.encard_singleton _).trans_le one_le_two)
  · rintro _ rfl s ⟨-, i, hs⟩ t ⟨-, j, ht⟩ hs' ht' h h' hst
    obtain rfl := Finset.eq_of_subset_of_card_le hs (Finset.card_le_three.trans_eq hs'.symm)
    obtain rfl := Finset.eq_of_subset_of_card_le ht (Finset.card_le_three.trans_eq ht'.symm)
    have key : ∀ i j, {6, 0} ⊆ coneTriangle i → {6, 3} ⊆ coneTriangle j →
        (coneTriangle i).image pinch ≠ (coneTriangle j).image pinch := by decide +kernel
    rw [← Finset.coe_image, ← Finset.coe_image] at hst
    exact key i j h h' (Finset.coe_injective hst)
  · simp
  · simp

/-- Two triangles with the common edge `01`. -/
def book : PreAbstractSimplicialComplex (Fin 4) where
  faces := {s | s.Nonempty ∧ (s ⊆ {0, 1, 2} ∨ s ⊆ {0, 1, 3})}
  isRelLowerSet_faces := fun _ ⟨h, hs⟩ =>
    ⟨h, fun _ h' h'' => ⟨h'', hs.imp h'.trans h'.trans⟩⟩

/-- **Non-example.** The map that folds one of two triangles onto the other has double edges, but no
double curve: all points of the two triangles are double points. -/
theorem not_isDoubleCurve_fold {J J' : Set (Finset (Fin 4))} :
    ({0, 2}, {0, 3}) ∈ doubleEdges book (fun v => if v = 3 then 2 else v) ∧
      ¬ IsDoubleCurve book (fun v => if v = 3 then 2 else v) J J' := by
  refine ⟨mem_doubleEdges_iff.mpr ⟨0, 2, 0, 3, rfl, ⟨⟨0, by simp⟩, by decide⟩,
    ⟨⟨0, by simp⟩, by decide⟩, by decide, by decide, by decide, by decide⟩, ?_⟩
  rintro ⟨p, hp, C, rfl, -, h, -⟩
  have key (e) (he : e ∈ book) : ∃ s ∈ book, s.card = 3 ∧ e ⊆ s ∧
      (s.image fun v => if v = 3 then 2 else v) = {0, 1, 2} := by
    obtain ⟨-, h | h⟩ := he
    exacts [⟨_, ⟨⟨0, by simp⟩, .inl subset_rfl⟩, by decide, h, by decide⟩,
      ⟨_, ⟨⟨0, by simp⟩, .inr subset_rfl⟩, by decide, h, by decide⟩]
  obtain ⟨s, h₁, h₂, h₃, h₄⟩ := key _ hp.1
  obtain ⟨t, h₅, h₆, h₇, h₈⟩ := key _ hp.2.1
  refine h p .refl s h₁ t h₅ h₂ h₆ h₃ h₇ ?_
  rw [← Finset.coe_image, ← Finset.coe_image, h₄, h₈]

/-- Two discs like the one above. -/
def cones : PreAbstractSimplicialComplex (Fin 7 × Bool) where
  faces := {s | s.Nonempty ∧ ∃ i b, s ⊆ coneTriangle i ×ˢ {b}}
  isRelLowerSet_faces := fun _ ⟨h, i, b, hs⟩ => ⟨h, fun _ h' h'' => ⟨h'', i, b, h'.trans hs⟩⟩

/-- The map that glues every other edge at the middle of the first disc to its copy in the
second. -/
def touch (v : Fin 7 × Bool) : Fin 7 × Bool :=
  (v.1, v.2 && v.1.1 % 2 == 1)

/-- **Non-example.** The two discs meet in three edges with a common end, and this is not a
curve. -/
theorem not_isDoubleCurve_touch {J J' : Set (Finset (Fin 7 × Bool))} :
    ¬ IsDoubleCurve cones touch J J' := by
  rintro ⟨p, hp, C, rfl, h, -⟩
  have key : ∀ i b b', ∀ u ∈ coneTriangle i, ∀ v ∈ coneTriangle i, touch (u, b) ≠ touch (v, b) →
      touch (u, b) = touch (u, b') → touch (v, b) = touch (v, b') → b = b' ∨ b' = !b ∧
        (u = 6 ∨ v = 6) := by decide
  obtain ⟨b, h₁, h₂⟩ : ∃ b, (6, b) ∈ p.1 ∧ (6, !b) ∈ p.2 := by
    obtain ⟨⟨u, b⟩, ⟨v, c⟩, ⟨u', b'⟩, ⟨v', c'⟩, rfl, ⟨-, i, x, h₁⟩, ⟨-, j, y, h₂⟩, h₃, h₄, h₅, h₆⟩ :=
      mem_doubleEdges_iff.mp hp
    obtain rfl : u = u' := congrArg Prod.fst h₅
    obtain rfl : v = v' := congrArg Prod.fst h₆
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_product,
      Finset.mem_singleton] at h₁ h₂
    obtain ⟨⟨h₁, rfl⟩, h₁', rfl⟩ := h₁
    obtain ⟨⟨-, rfl⟩, -, rfl⟩ := h₂
    obtain rfl | ⟨rfl, rfl | rfl⟩ := key i _ _ u h₁ v h₁' h₄ h₅ h₆
    exacts [(h₃ rfl).elim, ⟨c, by simp, by simp⟩, ⟨c, by simp, by simp⟩]
  let q (m : Fin 3) : Finset (Fin 7 × Bool) × Finset (Fin 7 × Bool) :=
    ({(6, b), (2 * m.castLE (by decide), b)}, {(6, !b), (2 * m.castLE (by decide), !b)})
  have h₃ : ∀ b, touch (6, b) = touch (6, !b) := by decide
  have h₄ : ∀ b (m : Fin 3), ∃ i c,
      ({(6, b), (2 * m.castLE (by decide), b)} : Finset (Fin 7 × Bool)) ⊆ coneTriangle i ×ˢ {c} := by
    decide
  have h₅ : ∀ b (m : Fin 3), touch (6, b) ≠ touch (2 * m.castLE (by decide), b) ∧
      touch (2 * m.castLE (by decide), b) = touch (2 * m.castLE (by decide), !b) := by decide
  have hq : Function.Injective q := by clear h₁ h₂; revert b; decide
  refine absurd (hq.encard_range.trans ((Set.encard_le_encard ?_).trans
    (h (6, b) (6, !b) (by simp) (h₃ b)))) (by
      rw [ENat.card_eq_coe_fintype_card, not_le]
      exact Nat.cast_lt.mpr (by decide))
  rintro _ ⟨m, rfl⟩
  exact ⟨.single ⟨mem_doubleEdges_iff.mpr ⟨_, _, _, _, rfl, ⟨⟨_, Finset.mem_insert_self _ _⟩, h₄ b m⟩,
    ⟨⟨_, Finset.mem_insert_self _ _⟩, h₄ (!b) m⟩, by simp, (h₅ b m).1, h₃ b, (h₅ b m).2⟩,
    (6, b), (6, !b), h₁, by simp [q], h₂, by simp [q], by simp, h₃ b⟩, by simp [q], by simp [q]⟩

/-! ### Three double curves through a triple point -/

/-- A quarter of the square in the coordinate plane `k`, with the middle `(k, none)` and the corners
`(k, some (false, s))` and `(k, some (true, t))` on the two axes of this plane. -/
def quarter (x : Fin 3 × Bool × Bool) : Finset (Fin 3 × Option (Bool × Bool)) :=
  {(x.1, none), (x.1, some (false, x.2.1)), (x.1, some (true, x.2.2))}

/-- Three squares, each made of four triangles. -/
def squares : PreAbstractSimplicialComplex (Fin 3 × Option (Bool × Bool)) where
  faces := {s | s.Nonempty ∧ ∃ x, s ⊆ quarter x}
  isRelLowerSet_faces := fun _ ⟨h, x, hs⟩ => ⟨h, fun _ h' h'' => ⟨h'', x, h'.trans hs⟩⟩

/-- The map of the three squares into the coordinate planes of space: the middle of each goes to the
origin, and the corners of the square `k` go to points of the axes `k + 1` and `k + 2`. -/
def planes : Fin 3 × Option (Bool × Bool) → Option (Fin 3 × Bool)
  | (_, none) => none
  | (k, some (a, s)) => some (if a then k + 2 else k + 1, s)

set_option synthInstance.maxSize 1000 in
/-- Two points of different squares are glued when they are both middles, or lie on the same half
axis. -/
theorem exists_of_planes_eq : ∀ {k k' : Fin 3} {b b' : Option (Bool × Bool)}, k ≠ k' →
    planes (k, b) = planes (k', b') → b = none ∧ b' = none ∨ ∃ j s,
      k = j ∧ b = some (false, s) ∧ k' = j + 2 ∧ b' = some (true, s) ∨
        k = j + 2 ∧ b = some (true, s) ∧ k' = j ∧ b' = some (false, s) := by
  decide +kernel

/-- The double edges of the three planes: on each half axis two edges are glued. -/
theorem mem_doubleEdges_planes_iff {p} : p ∈ doubleEdges squares planes ↔ ∃ k s,
    p = ({(k, none), (k, some (false, s))}, {(k + 2, none), (k + 2, some (true, s))}) ∨
      p = ({(k + 2, none), (k + 2, some (true, s))}, {(k, none), (k, some (false, s))}) := by
  have hE {u v} (h : {u, v} ∈ squares) (h' : planes u ≠ planes v) :
      u.1 = v.1 ∧ u.2.map Prod.fst ≠ v.2.map Prod.fst := by
    have key : ∀ x, ∀ u ∈ quarter x, ∀ v ∈ quarter x, planes u ≠ planes v →
        u.1 = v.1 ∧ u.2.map Prod.fst ≠ v.2.map Prod.fst := by decide +kernel
    obtain ⟨-, x, h⟩ := h
    exact key x u (h (by simp)) v (h (by simp)) h'
  have inj : ∀ k a a', planes (k, a) = planes (k, a') → a = a' := by decide +kernel
  rw [mem_doubleEdges_iff]
  constructor
  · rintro ⟨⟨k, a⟩, ⟨l, b⟩, ⟨k', a'⟩, ⟨l', b'⟩, rfl, h₁, h₂, h₃, h₄, h₅, h₆⟩
    obtain ⟨h, hab⟩ := hE h₁ h₄
    obtain ⟨h', -⟩ := hE h₂ (h₅ ▸ h₆ ▸ h₄)
    dsimp only at h h' hab
    subst h h'
    have hjk : ∀ i j : Fin 3, i = j + 2 → j = i + 2 → False := by decide
    by_cases hk : k = k'
    · subst hk
      exact (h₃ (by rw [inj _ _ _ h₅, inj _ _ _ h₆])).elim
    · rcases exists_of_planes_eq hk h₅ with ⟨rfl, rfl⟩ | ⟨j, s, h | h⟩ <;>
        rcases exists_of_planes_eq hk h₆ with ⟨rfl, rfl⟩ | ⟨i, t, h' | h'⟩
      · exact (h₄ rfl).elim
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := h'
        exact ⟨k, t, .inl rfl⟩
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := h'
        exact ⟨k', t, .inr rfl⟩
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        exact ⟨k, s, .inl (by rw [Finset.pair_comm, Finset.pair_comm (_, some _)])⟩
      · exact (hab (by rw [h.2.1, h'.2.1]; rfl)).elim
      · exact (hjk k k' (h'.1.trans (by rw [h'.2.2.1])) (h.2.2.1.trans (by rw [h.1]))).elim
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        exact ⟨k', s, .inr (by rw [Finset.pair_comm, Finset.pair_comm (_, some _)])⟩
      · exact (hjk k k' (h.1.trans (by rw [h.2.2.1])) (h'.2.2.1.trans (by rw [h'.1]))).elim
      · exact (hab (by rw [h.2.1, h'.2.1]; rfl)).elim
  · have hD (k s) : ({(k, none), (k, some (false, s))} ∈ squares) ∧
        {(k, none), (k, some (true, s))} ∈ squares :=
      ⟨⟨⟨_, Finset.mem_insert_self _ _⟩, (k, s, s), by simp [quarter, Finset.insert_subset_iff]⟩,
        ⟨⟨_, Finset.mem_insert_self _ _⟩, (k, s, s), by simp [quarter, Finset.insert_subset_iff]⟩⟩
    have h : ∀ k s, (k, none) ≠ (k + 2, (none : Option (Bool × Bool))) ∧
        planes (k, some (false, s)) = planes (k + 2, some (true, s)) := by decide
    rintro ⟨k, s, rfl | rfl⟩
    · exact ⟨_, _, _, _, rfl, (hD k s).1, (hD (k + 2) s).2, fun h' => (h k s).1 (congrArg Prod.fst h'),
        Option.some_ne_none _ ∘ Eq.symm, rfl, (h k s).2⟩
    · exact ⟨_, _, _, _, rfl, (hD (k + 2) s).2, (hD k s).1,
        fun h' => (h k s).1 (congrArg Prod.fst h').symm, Option.some_ne_none _ ∘ Eq.symm, rfl,
        (h k s).2.symm⟩

set_option synthInstance.maxSize 1000 in
/-- **Example.** The three coordinate planes meet in a triple point. The double curve in the square
`0` along the axis `1` goes straight through it, without turning into the other axis, and its
partner lies in the square `2`. -/
theorem isDoubleCurve_planes : IsDoubleCurve squares planes
    (Set.range fun s => {(0, none), (0, some (false, s))})
    (Set.range fun s => {(2, none), (2, some (true, s))}) := by
  have hD (s) : ({(0, none), (0, some (false, s))}, {(2, none), (2, some (true, s))}) ∈
      doubleEdges squares planes := mem_doubleEdges_planes_iff.mpr ⟨0, s, .inl rfl⟩
  refine ⟨_, hD true, Set.range fun s =>
    ({(0, none), (0, some (false, s))}, {(2, none), (2, some (true, s))}), ?_, ?_, ?_, ?_, ?_⟩
  · refine Set.Subset.antisymm ?_ fun q hq => ?_
    · rintro _ ⟨s, rfl⟩
      exact .single ⟨hD s, (0, none), (2, none), by simp, by simp, by simp, by simp, by simp, rfl⟩
    · induction hq with
      | refl => exact ⟨true, rfl⟩
      | tail _ h ih =>
        obtain ⟨s, rfl⟩ := ih
        obtain ⟨h, v, v', h₁, h₂, h₃, h₄, -⟩ := h
        have key {k l : Fin 3} {x y : Option (Bool × Bool)} {v : Fin 3 × Option (Bool × Bool)}
            (h₁ : v ∈ ({(k, none), (k, x)} : Finset (Fin 3 × Option (Bool × Bool))))
            (h₂ : v ∈ ({(l, none), (l, y)} : Finset (Fin 3 × Option (Bool × Bool)))) : k = l := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
          rcases h₁ with rfl | rfl <;> rcases h₂ with h₂ | h₂ <;> exact congrArg Prod.fst h₂
        obtain ⟨k, t, rfl | rfl⟩ := mem_doubleEdges_planes_iff.mp h
        · obtain rfl := key h₁ h₂
          exact ⟨t, rfl⟩
        · have hk : ∀ k : Fin 3, 0 = k + 2 → 2 = k → False := by decide
          exact (hk k (key h₁ h₂) (key h₃ h₄)).elim
  · intro v v' _ _
    refine (Set.encard_le_encard (Set.sep_subset _ _)).trans ?_
    rw [← Set.image_univ]
    exact (Set.encard_image_le _ _).trans_eq (by
      rw [Set.encard_univ, ENat.card_eq_coe_fintype_card]; rfl)
  · rintro _ ⟨s, rfl⟩ S ⟨-, x, hS⟩ T ⟨-, y, hT⟩ hS' hT' h h' hST
    obtain rfl := Finset.eq_of_subset_of_card_le hS (Finset.card_le_three.trans_eq hS'.symm)
    obtain rfl := Finset.eq_of_subset_of_card_le hT (Finset.card_le_three.trans_eq hT'.symm)
    have key : ∀ x y, (0, none) ∈ quarter x → (2, none) ∈ quarter y →
        (quarter x).image planes ≠ (quarter y).image planes := by decide +kernel
    rw [← Finset.coe_image, ← Finset.coe_image] at hST
    exact key x y (h (by simp)) (h' (by simp)) (Finset.coe_injective hST)
  · rw [← Set.range_comp]
    rfl
  · rw [← Set.range_comp]
    rfl

end Published2.SingularSurface.DoubleCurveSanity
