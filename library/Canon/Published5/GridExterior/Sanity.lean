import Canon.Lemmas.Grid.Diagram
import Canon.Lemmas.SimplicialComplex.JoinSphere
import Canon.Published5.GridExterior
import Canon.SimplicialComplex.SingularManifold

/-!
# Tests for the triangulated exterior of the link of a grid diagram

* Dynnikov's complex is a closed 3-manifold away from its vertices for every `n ≥ 3`: its edges have
  circles as links, and each triangle lies in two tetrahedra. It has `n²` tetrahedra. For `n = 3` it
  arises from the boundary of the 4-simplex by a stellar subdivision.
* The link lies in it as a closed curve, whose components are those of the grid diagram.
* The exterior of `L` is the largest subcomplex of the second barycentric subdivision without a
  common simplex with `L`. The exterior of the two ends of an edge is an arc.
* After the edges of the circles are halved, the complex is a closed 3-manifold away from its
  vertices for every grid diagram, of size two as well, and a tetrahedron contains at most one point
  of the link on each circle.
-/

namespace Published5.GridExteriorSanity

open DefectTQFT PreAbstractSimplicialComplex

/-- The columns in a simplex lie on one edge of the first circle, the rows on one edge of the
second. -/
theorem mem_gridSphere {m : ℕ} {s : Finset (Fin (m + 1) ⊕ Fin (m + 1))} :
    s ∈ (gridSphere (m + 1)).faces ↔
      s.Nonempty ∧ (∃ i, s.toLeft ⊆ {i, i + 1}) ∧ ∃ j, s.toRight ⊆ {j, j + 1} := by
  change (s.Nonempty ∧ ∃ i j, _) ↔ _
  refine and_congr_right fun _ => ?_
  rw [exists_and_exists_comm]
  simp only [finRotate_apply]
  refine exists_congr fun i => exists_congr fun j => ?_
  constructor
  · intro h
    exact ⟨fun x hx => by simpa using h (Finset.mem_toLeft.1 hx),
      fun x hx => by simpa using h (Finset.mem_toRight.1 hx)⟩
  · rintro ⟨h1, h2⟩ (x | x) hx
    · simpa using h1 (Finset.mem_toLeft.2 hx)
    · simpa using h2 (Finset.mem_toRight.2 hx)

/-- Two edges do not make a circle: for `n = 2` the complex is one tetrahedron. -/
theorem univ_mem_gridSphere_two : Finset.univ ∈ (gridSphere 2).faces :=
  ⟨by simp, 0, 0, by decide⟩

section Polygon

variable {m : ℕ}

theorem add_one_ne (i : Fin (m + 3)) : i + 1 ≠ i := by simp

theorem add_one_add_one_ne (i : Fin (m + 3)) : i + 1 + 1 ≠ i := by
  rw [add_assoc, Ne, add_eq_left]
  exact ne_of_gt (by simp [Fin.lt_def, Fin.val_add, Nat.mod_eq_of_lt])

/-- The part of a simplex that is left beside an edge of the polygon is empty. -/
theorem edge_part {X : Finset (Fin (m + 3))} {a : Fin (m + 3)} :
    (Disjoint X {a, a + 1} ∧ ∃ i, X ∪ {a, a + 1} ⊆ {i, i + 1}) ↔ X = ∅ := by
  constructor
  · rintro ⟨h1, i, h2⟩
    have h3 : ({a, a + 1} : Finset (Fin (m + 3))) = {i, i + 1} :=
      Finset.eq_of_subset_of_card_le (Finset.subset_union_right.trans h2) (by
        rw [Finset.card_pair (add_one_ne i).symm, Finset.card_pair (add_one_ne a).symm])
    rw [← h3] at h2
    exact (Finset.disjoint_self_iff_empty _).1 (h1.mono_right (Finset.subset_union_left.trans h2))
  · rintro rfl
    exact ⟨Finset.disjoint_empty_left _, a, by simp⟩

/-- The part of a simplex that is left beside a vertex of the polygon. -/
theorem vertex_part {X : Finset (Fin (m + 3))} {a : Fin (m + 3)} :
    (Disjoint X {a} ∧ ∃ i, X ∪ {a} ⊆ {i, i + 1}) ↔ X ⊆ {a + 1} ∨ X ⊆ {a - 1} := by
  have hs : a - 1 ≠ a := fun h => add_one_ne (a - 1) (by rw [sub_add_cancel, h])
  rw [Finset.disjoint_singleton_right]
  constructor
  · rintro ⟨h1, i, h2⟩
    have h3 : ∀ x ∈ X, x = i ∨ x = i + 1 := fun x hx => by
      simpa using h2 (Finset.mem_union_left _ hx)
    have h4 : a = i ∨ a = i + 1 := by
      simpa using h2 (Finset.mem_union_right _ (Finset.mem_singleton_self a))
    rcases h4 with rfl | rfl
    · exact .inl fun x hx => Finset.mem_singleton.2 ((h3 x hx).resolve_left fun h => h1 (h ▸ hx))
    · refine .inr fun x hx => Finset.mem_singleton.2 ?_
      rw [add_sub_cancel_right]
      exact (h3 x hx).resolve_right fun h => h1 (h ▸ hx)
  · rintro (h | h)
    · refine ⟨fun ha => add_one_ne a (Finset.mem_singleton.1 (h ha)).symm, a, ?_⟩
      exact Finset.union_subset (h.trans (by simp)) (by simp)
    · refine ⟨fun ha => hs (Finset.mem_singleton.1 (h ha)).symm, a - 1, ?_⟩
      exact Finset.union_subset (h.trans (by simp)) (by simp)

end Polygon

section Manifold

variable {m : ℕ} {t e : Finset (Fin (m + 3) ⊕ Fin (m + 3))} {a b : Fin (m + 3)}

theorem mem_link : t ∈ ((gridSphere (m + 3)).link e).faces ↔ t.Nonempty ∧
    (Disjoint t.toLeft e.toLeft ∧ ∃ i, t.toLeft ∪ e.toLeft ⊆ {i, i + 1}) ∧
      (Disjoint t.toRight e.toRight ∧ ∃ j, t.toRight ∪ e.toRight ⊆ {j, j + 1}) := by
  change t.Nonempty ∧ Disjoint t e ∧ t ∪ e ∈ (gridSphere (m + 3)).faces ↔ _
  rw [mem_gridSphere, Finset.toLeft_union, Finset.toRight_union]
  have h : Disjoint t e ↔ Disjoint t.toLeft e.toLeft ∧ Disjoint t.toRight e.toRight := by
    simp only [Finset.disjoint_left, Finset.mem_toLeft, Finset.mem_toRight, Sum.forall]
  rw [h]
  constructor
  · exact fun h => ⟨h.1, ⟨h.2.1.1, h.2.2.2.1⟩, h.2.1.2, h.2.2.2.2⟩
  · exact fun h => ⟨h.1, ⟨h.2.1.1, h.2.2.1⟩, h.1.mono Finset.subset_union_left, h.2.1.2, h.2.2.2⟩

theorem eq_iff : t = e ↔ t.toLeft = e.toLeft ∧ t.toRight = e.toRight :=
  ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun h => by
    rw [← t.toLeft_disjSum_toRight, h.1, h.2, e.toLeft_disjSum_toRight]⟩

theorem nonempty_iff_parts : t.Nonempty ↔ t.toLeft.Nonempty ∨ t.toRight.Nonempty := by
  simp only [Finset.Nonempty, Finset.mem_toLeft, Finset.mem_toRight, Sum.exists]

@[simp] theorem toLeft_inl : ({.inl a} : Finset (Fin (m + 3) ⊕ Fin (m + 3))).toLeft = {a} := by
  ext; simp

@[simp] theorem toRight_inl : ({.inl a} : Finset (Fin (m + 3) ⊕ Fin (m + 3))).toRight = ∅ := by
  ext; simp

@[simp] theorem toLeft_inr : ({.inr a} : Finset (Fin (m + 3) ⊕ Fin (m + 3))).toLeft = ∅ := by
  ext; simp

@[simp] theorem toRight_inr : ({.inr a} : Finset (Fin (m + 3) ⊕ Fin (m + 3))).toRight = {a} := by
  ext; simp

theorem subset_pair {X : Finset (Fin (m + 3))} :
    X ⊆ {a, b} ↔ X = ∅ ∨ X = {a} ∨ X = {b} ∨ X = {a, b} := by
  constructor
  · intro h
    have h' : ∀ x ∈ X, x = a ∨ x = b := fun x hx => by simpa using h hx
    by_cases ha : a ∈ X <;> by_cases hb : b ∈ X
    · exact .inr (.inr (.inr (h.antisymm (Finset.insert_subset ha (by simpa)))))
    · exact .inr (.inl (Finset.eq_singleton_iff_unique_mem.2
        ⟨ha, fun x hx => (h' x hx).resolve_right fun h => hb (h ▸ hx)⟩))
    · exact .inr (.inr (.inl (Finset.eq_singleton_iff_unique_mem.2
        ⟨hb, fun x hx => (h' x hx).resolve_left fun h => ha (h ▸ hx)⟩)))
    · exact .inl (Finset.eq_empty_of_forall_notMem fun x hx =>
        (h' x hx).elim (fun h => ha (h ▸ hx)) fun h => hb (h ▸ hx))
  · rintro (rfl | rfl | rfl | rfl) <;> simp

theorem isCircle_link_left (hl : e.toLeft = {a, a + 1}) (hr : e.toRight = ∅) :
    ((gridSphere (m + 3)).link e).IsCircle := by
  refine ⟨m + 3, fun i : Fin (m + 3) => .inr i, by omega, Sum.inr_injective, ?_⟩
  ext t
  rw [mem_link, hl, hr, edge_part, nonempty_iff_parts]
  simp only [Finset.disjoint_empty_right, Finset.union_empty, true_and, subset_pair]
  change _ ↔ ∃ i : Fin (m + 3), t = {.inr i} ∨ t = {.inr i, .inr (i + 1)}
  simp only [eq_iff, Finset.toLeft_insert_inr, Finset.toRight_insert_inr, toLeft_inr, toRight_inr]
  constructor
  · rintro ⟨h1, h2, i, h | h | h | h⟩
    · simp [h2, h] at h1
    · exact ⟨i, .inl ⟨h2, h⟩⟩
    · exact ⟨i + 1, .inl ⟨h2, h⟩⟩
    · exact ⟨i, .inr ⟨h2, h⟩⟩
  · rintro ⟨i, h | h⟩
    · exact ⟨.inr (h.2 ▸ Finset.singleton_nonempty i), h.1, i, .inr (.inl h.2)⟩
    · exact ⟨.inr (h.2 ▸ Finset.insert_nonempty i _), h.1, i, .inr (.inr (.inr h.2))⟩

theorem isCircle_link_right (hl : e.toLeft = ∅) (hr : e.toRight = {a, a + 1}) :
    ((gridSphere (m + 3)).link e).IsCircle := by
  refine ⟨m + 3, fun i : Fin (m + 3) => .inl i, by omega, Sum.inl_injective, ?_⟩
  ext t
  rw [mem_link, hl, hr, edge_part, nonempty_iff_parts]
  simp only [Finset.disjoint_empty_right, Finset.union_empty, true_and, subset_pair]
  change _ ↔ ∃ i : Fin (m + 3), t = {.inl i} ∨ t = {.inl i, .inl (i + 1)}
  simp only [eq_iff, Finset.toLeft_insert_inl, Finset.toRight_insert_inl, toLeft_inl, toRight_inl]
  constructor
  · rintro ⟨h1, ⟨i, h | h | h | h⟩, h2⟩
    · simp [h2, h] at h1
    · exact ⟨i, .inl ⟨h, h2⟩⟩
    · exact ⟨i + 1, .inl ⟨h, h2⟩⟩
    · exact ⟨i, .inr ⟨h, h2⟩⟩
  · rintro ⟨i, h | h⟩
    · exact ⟨.inl (h.1 ▸ Finset.singleton_nonempty i), ⟨i, .inr (.inl h.1)⟩, h.2⟩
    · exact ⟨.inl (h.1 ▸ Finset.insert_nonempty i _), ⟨i, .inr (.inr (.inr h.1))⟩, h.2⟩

theorem isCircle_link_both (hl : e.toLeft = {a}) (hr : e.toRight = {b}) :
    ((gridSphere (m + 3)).link e).IsCircle := by
  have hs : ∀ a : Fin (m + 3), a + 1 ≠ a - 1 := fun a h =>
    add_one_add_one_ne (a - 1) (by rw [sub_add_cancel, h])
  refine ⟨4, ![.inl (a + 1), .inr (b + 1), .inl (a - 1), .inr (b - 1)], by omega, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> first | (intro _; rfl) | simp [hs, (hs _).symm]
  ext t
  rw [mem_link, hl, hr, vertex_part, vertex_part, nonempty_iff_parts]
  simp only [Finset.subset_singleton_iff]
  have hc : ∀ P : ZMod 4 → Prop, (∃ i, P i) ↔ P 0 ∨ P 1 ∨ P 2 ∨ P 3 := fun P => by
    refine ⟨?_, by rintro (h | h | h | h) <;> exact ⟨_, h⟩⟩
    rintro ⟨i, h⟩
    fin_cases i
    exacts [.inl h, .inr (.inl h), .inr (.inr (.inl h)), .inr (.inr (.inr h))]
  rw [Set.mem_ofPred_eq, hc]
  change _ ↔ (t = {.inl (a + 1)} ∨ t = {.inl (a + 1), .inr (b + 1)}) ∨
    (t = {.inr (b + 1)} ∨ t = {.inr (b + 1), .inl (a - 1)}) ∨
    (t = {.inl (a - 1)} ∨ t = {.inl (a - 1), .inr (b - 1)}) ∨
    (t = {.inr (b - 1)} ∨ t = {.inr (b - 1), .inl (a + 1)})
  simp only [eq_iff, Finset.toLeft_insert_inl, Finset.toRight_insert_inl, Finset.toLeft_insert_inr,
    Finset.toRight_insert_inr, toLeft_inl, toRight_inl, toLeft_inr, toRight_inr,
    Finset.nonempty_iff_ne_empty, insert_empty_eq]
  have h1 := Finset.singleton_ne_empty (a + 1)
  have h2 := Finset.singleton_ne_empty (a - 1)
  have h3 := Finset.singleton_ne_empty (b + 1)
  have h4 := Finset.singleton_ne_empty (b - 1)
  generalize t.toLeft = X at *
  generalize t.toRight = Y at *
  constructor
  · rintro ⟨h, (h5 | h5) | h5 | h5, (h6 | h6) | h6 | h6⟩ <;> simp_all
  · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp

theorem isTwoPoints_link_left (hl : e.toLeft = {a, a + 1}) (hr : e.toRight = {b}) :
    ((gridSphere (m + 3)).link e).IsTwoPoints := by
  have hs : b + 1 ≠ b - 1 := fun h =>
    add_one_add_one_ne (b - 1) (by rw [sub_add_cancel, h])
  refine ⟨.inr (b + 1), .inr (b - 1), by simpa using hs, ?_⟩
  ext t
  rw [mem_link, hl, hr, vertex_part, edge_part, nonempty_iff_parts]
  simp only [Finset.subset_singleton_iff, Set.mem_insert_iff, Set.mem_singleton_iff, eq_iff,
    toLeft_inr, toRight_inr]
  constructor
  · rintro ⟨h1, h2, (h | h) | h | h⟩
    · simp [h2, h] at h1
    · exact .inl ⟨h2, h⟩
    · simp [h2, h] at h1
    · exact .inr ⟨h2, h⟩
  · rintro (h | h)
    · exact ⟨.inr (h.2 ▸ Finset.singleton_nonempty _), h.1, .inl (.inr h.2)⟩
    · exact ⟨.inr (h.2 ▸ Finset.singleton_nonempty _), h.1, .inr (.inr h.2)⟩

theorem isTwoPoints_link_right (hl : e.toLeft = {a}) (hr : e.toRight = {b, b + 1}) :
    ((gridSphere (m + 3)).link e).IsTwoPoints := by
  have hs : a + 1 ≠ a - 1 := fun h =>
    add_one_add_one_ne (a - 1) (by rw [sub_add_cancel, h])
  refine ⟨.inl (a + 1), .inl (a - 1), by simpa using hs, ?_⟩
  ext t
  rw [mem_link, hl, hr, vertex_part, edge_part, nonempty_iff_parts]
  simp only [Finset.subset_singleton_iff, Set.mem_insert_iff, Set.mem_singleton_iff, eq_iff,
    toLeft_inl, toRight_inl]
  constructor
  · rintro ⟨h1, (h | h) | h | h, h2⟩
    · simp [h2, h] at h1
    · exact .inl ⟨h, h2⟩
    · simp [h2, h] at h1
    · exact .inr ⟨h, h2⟩
  · rintro (h | h)
    · exact ⟨.inl (h.1 ▸ Finset.singleton_nonempty _), .inl (.inr h.1), h.2⟩
    · exact ⟨.inl (h.1 ▸ Finset.singleton_nonempty _), .inr (.inr h.1), h.2⟩

/-- The number of vertices of a part of a simplex determines it. -/
theorem part_cases {X : Finset (Fin (m + 3))} (h : ∃ i, X ⊆ {i, i + 1}) :
    (X.card = 0 ∧ X = ∅) ∨ (X.card = 1 ∧ ∃ a, X = {a}) ∨ X.card = 2 ∧ ∃ a, X = {a, a + 1} := by
  obtain ⟨i, h⟩ := h
  rcases subset_pair.1 h with rfl | rfl | rfl | rfl
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr (.inl ⟨rfl, _, rfl⟩)
  · exact .inr (.inl ⟨rfl, _, rfl⟩)
  · exact .inr (.inr ⟨Finset.card_pair (add_one_ne i).symm, _, rfl⟩)

/-- Dynnikov's triangulation is a closed 3-manifold away from its vertices. -/
theorem isSingularManifold_gridSphere (m : ℕ) : (gridSphere (m + 3)).IsSingularManifold := by
  refine ⟨Set.toFinite _, fun s hs => ?_, fun s hs h => ?_, fun s hs h => ?_⟩
  all_goals
    obtain ⟨-, h1, h2⟩ := mem_gridSphere.1 hs
    rw [← s.card_toLeft_add_card_toRight] at *
    rcases part_cases h1 with ⟨c1, e1⟩ | ⟨c1, a, e1⟩ | ⟨c1, a, e1⟩ <;>
      rcases part_cases h2 with ⟨c2, e2⟩ | ⟨c2, b, e2⟩ | ⟨c2, b, e2⟩ <;> try omega
  · exact isCircle_link_right e1 e2
  · exact isCircle_link_both e1 e2
  · exact isCircle_link_left e1 e2
  · exact isTwoPoints_link_right e1 e2
  · exact isTwoPoints_link_left e1 e2

theorem edge_injective {a b : Fin (m + 3)} (h : ({a, a + 1} : Finset (Fin (m + 3))) = {b, b + 1}) :
    a = b := by
  have h1 : a ∈ ({b, b + 1} : Finset (Fin (m + 3))) := h ▸ by simp
  have h2 : a + 1 ∈ ({b, b + 1} : Finset (Fin (m + 3))) := h ▸ by simp
  rcases (by simpa using h1 : a = b ∨ a = b + 1) with rfl | rfl
  · rfl
  · simp [add_one_add_one_ne] at h2

/-- The tetrahedra are the joins of an edge of the first circle and an edge of the second. -/
theorem card_eq_four_iff {s : Finset (Fin (m + 3) ⊕ Fin (m + 3))} :
    s ∈ (gridSphere (m + 3)).faces ∧ s.card = 4 ↔
      ∃ p : Fin (m + 3) × Fin (m + 3), ({p.1, p.1 + 1} : Finset _).disjSum {p.2, p.2 + 1} = s := by
  have hc : ∀ i : Fin (m + 3), ({i, i + 1} : Finset (Fin (m + 3))).card = 2 := fun i =>
    Finset.card_pair (add_one_ne i).symm
  constructor
  · rintro ⟨hs, h⟩
    obtain ⟨-, h1, h2⟩ := mem_gridSphere.1 hs
    rw [← s.card_toLeft_add_card_toRight] at h
    rcases part_cases h1 with ⟨c1, -⟩ | ⟨c1, -⟩ | ⟨c1, a, e1⟩ <;>
      rcases part_cases h2 with ⟨c2, -⟩ | ⟨c2, -⟩ | ⟨c2, b, e2⟩ <;> try omega
    exact ⟨(a, b), by rw [← e1, ← e2, s.toLeft_disjSum_toRight]⟩
  · rintro ⟨p, rfl⟩
    refine ⟨mem_gridSphere.2 ⟨?_, ⟨p.1, by simp⟩, p.2, by simp⟩, ?_⟩
    · exact ⟨.inl p.1, by simp⟩
    · rw [Finset.card_disjSum, hc, hc]

/-- **Dynnikov's triangulation has `n²` tetrahedra.** -/
theorem ncard_tetrahedra (m : ℕ) :
    {s | s ∈ (gridSphere (m + 3)).faces ∧ s.card = 4}.ncard = (m + 3) ^ 2 := by
  have h : {s | s ∈ (gridSphere (m + 3)).faces ∧ s.card = 4} = Set.range
      fun p : Fin (m + 3) × Fin (m + 3) =>
        ({p.1, p.1 + 1} : Finset (Fin (m + 3))).disjSum {p.2, p.2 + 1} :=
    Set.ext fun s => card_eq_four_iff
  rw [h, ← Set.image_univ, Set.ncard_image_of_injective, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_prod, Fintype.card_fin, sq]
  intro p q hpq
  have h1 := congrArg Finset.toLeft hpq
  have h2 := congrArg Finset.toRight hpq
  simp only [Finset.toLeft_disjSum, Finset.toRight_disjSum] at h1 h2
  exact Prod.ext (edge_injective h1) (edge_injective h2)

/-- The six columns and rows of a grid of size three as the vertices `0, …, 5`. -/
def sixVertices : Fin 3 ⊕ Fin 3 ≃ JoinVertex := finSumFinEquiv

theorem triangle_iff : ∀ X : Finset (Fin 3), (∃ i, X ⊆ {i, i + 1}) ↔ ¬{0, 1, 2} ⊆ X := by
  decide

/-- For `n = 3` the triangulation arises from the boundary of the 4-simplex by a stellar subdivision
of a triangle, so it is a 3-sphere. -/
theorem map_gridSphere_three : (gridSphere 3).map sixVertices = joinSphere := by
  refine PreAbstractSimplicialComplex.ext (Set.ext fun t => ?_)
  obtain ⟨s, rfl⟩ : ∃ s : Finset (Fin 3 ⊕ Fin 3), s.image sixVertices = t :=
    ⟨t.image sixVertices.symm, by simp [Finset.image_image]⟩
  have h0 : s.image sixVertices ∈ ((gridSphere 3).map sixVertices).faces ↔
      s ∈ (gridSphere 3).faces := (Finset.image_injective sixVertices.injective).mem_set_image
  have h1 : ∀ x, sixVertices x ∈ s.image sixVertices ↔ x ∈ s := fun x =>
    sixVertices.injective.mem_finset_image
  have hl : ({0, 1, 2} : Finset JoinVertex) ⊆ s.image sixVertices ↔ {0, 1, 2} ⊆ s.toLeft := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_toLeft, ← h1]
    rfl
  have hr : ({3, 4, 5} : Finset JoinVertex) ⊆ s.image sixVertices ↔ {0, 1, 2} ⊆ s.toRight := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_toRight, ← h1]
    rfl
  rw [h0, mem_faces_joinSphere, mem_gridSphere, triangle_iff, triangle_iff, hl, hr,
    Finset.image_nonempty]

end Manifold

section Link

variable {n : ℕ} (G : Grid.Diagram n)

/-- The link lies in the 1-skeleton of the triangulation. -/
theorem gridLink_le : gridLink G ≤ gridSphere n := by
  rintro s ⟨h, i, j, -, hs⟩
  exact ⟨h, i, j, hs.trans (by simp [Finset.insert_subset_iff])⟩

theorem mem_gridLink_pair {i j : Fin n} :
    {.inl i, .inr j} ∈ (gridLink G).faces ↔ j = G.O i ∨ j = G.X i := by
  constructor
  · rintro ⟨-, i', j', h, hs⟩
    have h1 : i = i' := by simpa using hs (Finset.mem_insert_self _ _)
    have h2 : j = j' := by simpa using hs (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    rwa [h1, h2]
  · exact fun h => ⟨Finset.insert_nonempty _ _, i, j, h, subset_rfl⟩

/-- The link is a closed curve: two edges end in each vertex. -/
theorem isTwoPoints_link_gridLink (v : Fin n ⊕ Fin n) : ((gridLink G).link {v}).IsTwoPoints := by
  rcases v with i | j
  · refine ⟨.inr (G.O i), .inr (G.X i), by simpa using G.O_ne_X i, ?_⟩
    ext t
    constructor
    · rintro ⟨ht, hd, -, i', j, h, hs⟩
      have h1 : i = i' := by simpa using hs (Finset.mem_union_right _ (Finset.mem_singleton_self _))
      subst h1
      have h2 : t = {.inr j} := by
        refine Finset.eq_singleton_iff_nonempty_unique_mem.2 ⟨ht, fun x hx => ?_⟩
        have h3 := hs (Finset.mem_union_left _ hx)
        simp only [Finset.mem_insert, Finset.mem_singleton] at h3
        exact h3.resolve_left fun h => Finset.disjoint_left.1 hd hx (by simp [h])
      rw [h2]
      rcases h with rfl | rfl
      · exact .inl rfl
      · exact .inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Finset.singleton_nonempty _, by simp, by simp, i, _, .inl rfl,
          by simp [Finset.insert_subset_iff]⟩
      · exact ⟨Finset.singleton_nonempty _, by simp, by simp, i, _, .inr rfl,
          by simp [Finset.insert_subset_iff]⟩
  · refine ⟨.inl (G.O.symm j), .inl (G.X.symm j), fun h => G.O_ne_X (G.O.symm j) ?_, ?_⟩
    · rw [G.O.apply_symm_apply, Sum.inl_injective h, G.X.apply_symm_apply]
    ext t
    constructor
    · rintro ⟨ht, hd, -, i, j', h, hs⟩
      have h1 : j = j' := by simpa using hs (Finset.mem_union_right _ (Finset.mem_singleton_self _))
      subst h1
      have h2 : t = {.inl i} := by
        refine Finset.eq_singleton_iff_nonempty_unique_mem.2 ⟨ht, fun x hx => ?_⟩
        have h3 := hs (Finset.mem_union_left _ hx)
        simp only [Finset.mem_insert, Finset.mem_singleton] at h3
        exact h3.resolve_right fun h => Finset.disjoint_left.1 hd hx (by simp [h])
      rw [h2]
      rcases h with rfl | rfl
      · exact .inl (by rw [G.O.symm_apply_apply])
      · exact .inr (by rw [G.X.symm_apply_apply]; rfl)
    · rintro (rfl | rfl)
      · exact ⟨Finset.singleton_nonempty _, by simp, by simp, G.O.symm j, j, .inl (by simp),
          by simp⟩
      · exact ⟨Finset.singleton_nonempty _, by simp, by simp, G.X.symm j, j, .inr (by simp),
          by simp⟩

/-- Two columns lie on the same component of the complex exactly when the diagram says so. -/
theorem eqvGen_gridLink_iff {i i' : Fin n} :
    Relation.EqvGen (fun v w => {v, w} ∈ (gridLink G).faces) (.inl i) (.inl i') ↔
      G.comp i = G.comp i' := by
  constructor
  · intro h
    have key : ∀ v w, Relation.EqvGen (fun v w => {v, w} ∈ (gridLink G).faces) v w →
        Sum.elim G.comp (fun j => G.comp (G.O.symm j)) v =
          Sum.elim G.comp (fun j => G.comp (G.O.symm j)) w := fun v w h => by
      induction h with
      | refl => rfl
      | symm _ _ _ h => exact h.symm
      | trans _ _ _ _ _ h h' => exact h.trans h'
      | rel v w h =>
        obtain ⟨-, a, b, hb, hs⟩ := h
        have h1 : ∀ x ∈ ({.inl a, .inr b} : Finset (Fin n ⊕ Fin n)),
            Sum.elim G.comp (fun j => G.comp (G.O.symm j)) x = G.comp a := by
          rintro x hx
          obtain rfl | rfl : x = .inl a ∨ x = .inr b := by simpa using hx
          · rfl
          · rcases hb with rfl | rfl
            · exact congrArg G.comp (G.O.symm_apply_apply a)
            · exact (G.comp_X_symm _).symm.trans (congrArg G.comp (G.X.symm_apply_apply a))
        rw [h1 v (hs (by simp)), h1 w (hs (by simp))]
    exact key _ _ h
  · intro h
    obtain ⟨k, rfl⟩ := (G.comp_eq_comp_iff.1 h).exists_nat_pow_eq
    clear h
    induction k with
    | zero => exact .refl _
    | succ k ih =>
      refine ih.trans _ _ _ (.trans _ (.inr (G.O ((G.next ^ k) i))) _ (.rel _ _ ?_)
        (.symm _ _ (.rel _ _ ?_)))
      · exact (mem_gridLink_pair G).2 (.inl rfl)
      · refine (mem_gridLink_pair G).2 (.inr ?_)
        rw [pow_succ', Equiv.Perm.mul_apply, G.next_apply, G.X.apply_symm_apply]

end Link

section Exterior

variable {V : Type*} {K L : PreAbstractSimplicialComplex V}

/-- The exterior is the largest subcomplex of the second barycentric subdivision without a common
simplex with `L`. -/
theorem le_simplicialExterior_iff {M : PreAbstractSimplicialComplex (Finset (Finset V))} :
    M ≤ simplicialExterior K L ↔ M ≤ barycentricSubdivision (barycentricSubdivision K) ∧
      Disjoint M.faces (barycentricSubdivision (barycentricSubdivision L)).faces := by
  constructor
  · refine fun h => ⟨fun c hc => (h hc).1, Set.disjoint_left.2 fun c hc hL => ?_⟩
    obtain ⟨d, hd⟩ := hL.1
    exact (h hc).2 d hd (hL.2.1 d hd)
  · rintro ⟨h, hL⟩ c hc
    refine ⟨h hc, fun d hd hdL => ?_⟩
    have h1 : {d} ∈ M.faces := (M.isRelLowerSet_faces hc).2 (Finset.singleton_subset_iff.2 hd)
      (Finset.singleton_nonempty d)
    exact Set.disjoint_left.1 hL h1 ⟨Finset.singleton_nonempty d, by simpa using hdL, by simp⟩

/-- The two ends of an edge. -/
def twoEnds : PreAbstractSimplicialComplex (Fin 2) where
  faces := {{0}, {1}}
  isRelLowerSet_faces := by
    rintro s (rfl | rfl)
    · exact ⟨by simp, fun t ht h =>
        .inl ((Finset.subset_singleton_iff.1 ht).resolve_left h.ne_empty)⟩
    · exact ⟨by simp, fun t ht h =>
        .inr ((Finset.subset_singleton_iff.1 ht).resolve_left h.ne_empty)⟩

theorem mem_barycentricSubdivision {V : Type*} {K : PreAbstractSimplicialComplex V}
    {c : Finset (Finset V)} : c ∈ (barycentricSubdivision K).faces ↔
      c.Nonempty ∧ (∀ s ∈ c, s ∈ K.faces) ∧ ∀ s ∈ c, ∀ t ∈ c, s ⊆ t ∨ t ⊆ s :=
  and_congr_right fun _ => and_congr Iff.rfl
    ⟨fun h _ hs _ ht => h.total hs ht, fun h s hs t ht _ => h s hs t ht⟩

theorem vertex_iff : ∀ d : Finset (Finset (Fin 2)),
    (∀ s ∈ d, s.Nonempty) ∧ (∀ s ∈ d, ∀ t ∈ d, s ⊆ t ∨ t ⊆ s) ∧ (∃ s ∈ d, s ≠ {0} ∧ s ≠ {1}) ↔
      d ∈ ({{{0}, {0, 1}}, {{0, 1}}, {{1}, {0, 1}}} : Finset (Finset (Finset (Fin 2)))) := by
  decide

theorem faces_simplicialExterior_twoEnds : (simplicialExterior ⊤ twoEnds).faces =
    {{{{0}, {0, 1}}}, {{{0, 1}}}, {{{1}, {0, 1}}}, {{{0}, {0, 1}}, {{0, 1}}},
      {{{0, 1}}, {{1}, {0, 1}}}} := by
  ext c
  let F : Finset (Finset (Finset (Fin 2))) := {{{0}, {0, 1}}, {{0, 1}}, {{1}, {0, 1}}}
  have h : c ∈ (simplicialExterior ⊤ twoEnds).faces ↔
      (c.Nonempty ∧ ∀ s ∈ c, ∀ t ∈ c, s ⊆ t ∨ t ⊆ s) ∧ c ∈ F.powerset := by
    rw [Finset.mem_powerset, Finset.subset_iff]
    simp only [F, ← vertex_iff]
    change _ ∧ _ ↔ _
    rw [mem_barycentricSubdivision]
    simp only [mem_barycentricSubdivision]
    constructor
    · refine fun h => ⟨⟨h.1.1, h.1.2.2⟩, fun d hd => ?_⟩
      obtain ⟨h2, h3, h4⟩ := h.1.2.1 d hd
      refine ⟨h3, h4, ?_⟩
      by_contra! h1
      exact h.2 d hd ⟨h2, fun s hs => or_iff_not_imp_left.2 (h1 s hs), h4⟩
    · refine fun h => ⟨⟨h.1.1, fun d hd => ⟨?_, (h.2 hd).1, (h.2 hd).2.1⟩, h.1.2⟩,
        fun d hd h1 => ?_⟩
      · obtain ⟨s, hs, -⟩ := (h.2 hd).2.2
        exact ⟨s, hs⟩
      · obtain ⟨s, hs, h2, h3⟩ := (h.2 hd).2.2
        exact (h1.2.1 s hs).elim h2 h3
  have h1 : F.powerset.filter (fun c => c.Nonempty ∧ ∀ s ∈ c, ∀ t ∈ c, s ⊆ t ∨ t ⊆ s) =
      {{{{0}, {0, 1}}}, {{{0, 1}}}, {{{1}, {0, 1}}}, {{{0}, {0, 1}}, {{0, 1}}},
        {{{0, 1}}, {{1}, {0, 1}}}} := by
    decide
  have h2 := Finset.ext_iff.1 h1 c
  rw [Finset.mem_filter] at h2
  rw [h, and_comm, h2]
  simp

/-- The exterior of the two ends of an edge is an arc with two edges. -/
theorem simplicialExterior_twoEnds : ∃ a b c : Finset (Finset (Fin 2)), a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
    (simplicialExterior ⊤ twoEnds).faces = {{a}, {b}, {c}, {a, b}, {b, c}} :=
  ⟨_, _, _, by decide, by decide, by decide, faces_simplicialExterior_twoEnds⟩

/-- The column or row `i` after the edges of the circles are halved. -/
def halved {n : ℕ} : Fin n ⊕ Fin n → Fin (2 * n) ⊕ Fin (2 * n) :=
  Sum.map (fun i => ⟨2 * i, by omega⟩) fun j => ⟨2 * j, by omega⟩

variable {n : ℕ} (G : Grid.Diagram n)

/-- The barycentre of a simplex lies in the exterior of the link exactly when the simplex is not one
of the link. -/
theorem barycentre_mem_gridExterior {s : Finset (Fin (2 * n) ⊕ Fin (2 * n))} :
    {{s}} ∈ (gridExterior G).faces ↔
      s ∈ (gridSphere (2 * n)).faces ∧ s ∉ ((gridLink G).map halved).faces := by
  change _ ∧ _ ↔ _
  simp only [mem_barycentricSubdivision]
  simp [halved]

theorem singleton_mem_gridLink (v : Fin n ⊕ Fin n) : {v} ∈ (gridLink G).faces :=
  match v with
  | .inl i => ⟨by simp, i, G.O i, .inl rfl, by simp⟩
  | .inr j => ⟨by simp, G.O.symm j, j, .inl (by simp), by simp⟩

theorem mem_range_halved {v : Fin (2 * n) ⊕ Fin (2 * n)} :
    v ∈ Set.range halved ↔ Even (v.elim Fin.val Fin.val) := by
  rw [even_iff_exists_two_mul]
  constructor
  · rintro ⟨i | j, rfl⟩
    exacts [⟨i, rfl⟩, ⟨j, rfl⟩]
  · rcases v with a | b
    · rintro ⟨i, hi⟩
      exact ⟨.inl ⟨i, by have := a.2; change a.val = _ at hi; omega⟩,
        congrArg Sum.inl (Fin.ext hi.symm)⟩
    · rintro ⟨j, hj⟩
      exact ⟨.inr ⟨j, by have := b.2; change b.val = _ at hj; omega⟩,
        congrArg Sum.inr (Fin.ext hj.symm)⟩

/-- **The vertices in the exterior** are those that halve an edge of one of the circles. -/
theorem vertex_mem_gridExterior {v : Fin (2 * n) ⊕ Fin (2 * n)} :
    {{{v}}} ∈ (gridExterior G).faces ↔ Odd (v.elim Fin.val Fin.val) := by
  rw [barycentre_mem_gridExterior, ← Nat.not_even_iff_odd, ← mem_range_halved]
  refine (and_iff_right ?_).trans (not_congr ⟨?_, ?_⟩)
  · rcases v with a | b
    · exact ⟨by simp, a, a, by simp⟩
    · exact ⟨by simp, b, b, by simp⟩
  · rintro ⟨t, -, ht⟩
    obtain ⟨x, -, hx⟩ := Finset.mem_image.1 (ht.symm ▸ Finset.mem_singleton_self v)
    exact ⟨x, hx⟩
  · rintro ⟨x, rfl⟩
    exact ⟨{x}, singleton_mem_gridLink G x, Finset.image_singleton _ _⟩

/-- After the edges are halved, a simplex contains at most one point of the link on each circle. -/
theorem eq_of_halved_mem {s : Finset (Fin (2 * n) ⊕ Fin (2 * n))}
    (hs : s ∈ (gridSphere (2 * n)).faces) (i j : Fin n) :
    (halved (.inl i) ∈ s → halved (.inl j) ∈ s → i = j) ∧
      (halved (.inr i) ∈ s → halved (.inr j) ∈ s → i = j) := by
  have key : ∀ (a : Fin (2 * n)) (i j : Fin n), 2 * i.val = a ∨ 2 * i.val = finRotate _ a →
      2 * j.val = a ∨ 2 * j.val = finRotate _ a → i = j := fun a i j hi hj => by
    have h1 : (finRotate (2 * n) a).val % 2 = (a.val + 1) % 2 := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (show 2 * n ≠ 0 by have := a.2; omega)
      have h2 : ∀ (N : ℕ) (h : N = m + 1) (a : Fin N), (finRotate N a).val = (a.val + 1) % N := by
        rintro _ rfl a
        rw [finRotate_apply, Fin.val_add]
        simp
      rw [h2 _ hm, Nat.mod_mul_right_mod]
    ext
    omega
  obtain ⟨-, a, b, h⟩ := hs
  refine ⟨fun hi hj => key a i j ?_ ?_, fun hi hj => key b i j ?_ ?_⟩
  · simpa [halved, Fin.ext_iff] using h hi
  · simpa [halved, Fin.ext_iff] using h hj
  · simpa [halved, Fin.ext_iff] using h hi
  · simpa [halved, Fin.ext_iff] using h hj

/-- After the edges are halved, the triangulation of the 3-sphere is a closed 3-manifold away from
its vertices, for a diagram of size two as well. -/
theorem isSingularManifold_gridSphere_two_mul (hn : 2 ≤ n) :
    (gridSphere (2 * n)).IsSingularManifold := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ 2 * n by omega)
  exact hm ▸ isSingularManifold_gridSphere m

end Exterior

end Published5.GridExteriorSanity
