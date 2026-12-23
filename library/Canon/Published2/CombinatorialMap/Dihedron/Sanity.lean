/-
Tests for the dihedron and the hosohedron.
-/
import Canon.Lemmas.CombinatorialMap.DualPeriod
import Canon.Lemmas.CombinatorialMap.SmallMaps
import Canon.Lemmas.CombinatorialMap.TrigonSphere
import Canon.Published2.CombinatorialMap.Dihedron

/-!
# Tests for dihedra and hosohedra

Both lie on the sphere.  Two edges meet at each vertex of a dihedron, which is the boundary of two
polygons with `n` sides, read in opposite directions; in a hosohedron `n` edges join two vertices
and each face has two sides.  The cases of two polygons with one side, of two triangles and of one
polygon with two sides that are glued to each other are written out, and compared with the small
maps of the library.
-/

namespace Published2.CombinatorialMap.DihedronSanity

open CombinatorialMapB

variable (n : ℕ) [NeZero n]

/-- The edge `i` joins the vertex `i` to the vertex `i + 1`. -/
theorem exists_edge_ends (i : ZMod n) :
    ∃ d, (dihedron n).edge d = i ∧ (dihedron n).vert d = i ∧
      (dihedron n).vert ((dihedron n).flip d) = i + 1 :=
  ⟨(i, false), rfl, rfl, rfl⟩

/-- The next side of the northern polygon after the one from `i` to `i + 1` is the one from `i + 1`
to `i + 2`. -/
theorem next_side_north (i : ZMod n) :
    ((dihedron n).rot⁻¹ * (dihedron n).flip) (i, false) = (i + 1, false) :=
  rfl

/-- The southern polygon is run through in the opposite direction: after the side from `i + 1` to
`i` comes the one from `i` to `i - 1`. -/
theorem next_side_south (i : ZMod n) :
    ((dihedron n).rot⁻¹ * (dihedron n).flip) (i + 1, true) = (i, true) := by
  have h : ((dihedron n).rot⁻¹ * (dihedron n).flip) (i + 1, true) = (i + 1 - 1, true) := rfl
  rw [h, add_sub_cancel_right]

/-- The two sides of an edge lie on different faces. -/
theorem face_flip_ne (d : ZMod n × Bool) :
    (dihedron n).face ((dihedron n).flip d) ≠ (dihedron n).face d := by
  obtain ⟨i, _ | _⟩ := d <;> simp [dihedron]

/-- Two darts leave each vertex. -/
theorem card_darts_at_vertex (i : ZMod n) : Nat.card {d // (dihedron n).vert d = i} = 2 :=
  (Nat.card_congr
    { toFun := fun d => d.1.2
      invFun := fun s => ⟨(i, s), rfl⟩
      left_inv := by rintro ⟨⟨j, s⟩, rfl⟩; rfl
      right_inv := fun _ => rfl }).trans (Nat.card_eq_fintype_card.trans Fintype.card_bool)

/-- Each of the two faces has `n` sides. -/
theorem card_sides (s : Bool) : Nat.card {d // (dihedron n).face d = s} = n :=
  (Nat.card_congr
    { toFun := fun d => d.1.1
      invFun := fun i => ⟨(i, s), rfl⟩
      left_inv := by rintro ⟨⟨j, s⟩, rfl⟩; rfl
      right_inv := fun _ => rfl }).trans (Nat.card_zmod n)

/-- The dihedron lies on the sphere. -/
theorem hasGenus_zero : (dihedron n).HasGenus 0 := by
  refine ⟨⟨(0, false)⟩, fun d d' => ?_, by simp [Nat.card_eq_fintype_card]⟩
  have hr : (dihedron n).rot ∈ Subgroup.closure {(dihedron n).rot, (dihedron n).flip} :=
    Subgroup.subset_closure (Set.mem_insert _ _)
  have hf : (dihedron n).flip ∈ Subgroup.closure {(dihedron n).rot, (dihedron n).flip} :=
    Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
  obtain ⟨k, hk⟩ := ((dihedron n).face_eq_iff d (d'.1, d.2)).1 rfl
  obtain ⟨l, hl⟩ := ((dihedron n).vert_eq_iff (d'.1, d.2) d').1 rfl
  refine ⟨(dihedron n).rot ^ l * ((dihedron n).rot⁻¹ * (dihedron n).flip) ^ k,
    mul_mem (zpow_mem hr _) (zpow_mem (mul_mem (inv_mem hr) hf) _), ?_⟩
  rw [Equiv.Perm.mul_apply, hk, hl]

/-- The dihedron does not lie on the torus. -/
theorem not_hasGenus_one : ¬ (dihedron n).HasGenus 1 := fun h => by
  have := h.2.2.symm.trans (hasGenus_zero n).2.2
  omega

/-- The hosohedron lies on the sphere. -/
theorem hosohedron_hasGenus_zero : (hosohedron n).HasGenus 0 :=
  CombinatorialMapB.HasGenus.dual (hasGenus_zero n)

/-- Around the northern pole of the hosohedron, in the counterclockwise order seen from outside, the
edge `i` is followed by the edge `i + 1`. -/
theorem hosohedron_rot_north (i : ZMod n) :
    (hosohedron n).rot (i, false) = (i + 1, false) ∧ (hosohedron n).edge (i, false) = i :=
  ⟨rfl, rfl⟩

/-- Every edge of the hosohedron joins its two vertices. -/
theorem hosohedron_vert_flip (d : ZMod n × Bool) :
    (hosohedron n).vert ((hosohedron n).flip d) = !(hosohedron n).vert d :=
  rfl

/-- At each of the two vertices of the hosohedron there are `n` darts. -/
theorem card_hosohedron_darts (s : Bool) : Nat.card {d // (hosohedron n).vert d = s} = n :=
  card_sides n s

/-- Each face of the hosohedron has two sides. -/
theorem card_hosohedron_sides (i : ZMod n) : Nat.card {d // (hosohedron n).face d = i} = 2 := by
  rw [← card_darts_at_vertex n i]
  exact Nat.card_congr ((dihedron n).flip.subtypeEquiv fun _ => Iff.rfl)

/-- The dihedron with one vertex is the loop on the sphere. -/
theorem dihedron_one : ∃ e : Fin 2 ≃ ZMod 1 × Bool, ∀ d,
    e (loopSphere.rot d) = (dihedron 1).rot (e d) ∧
      e (loopSphere.flip d) = (dihedron 1).flip (e d) :=
  ⟨⟨![(0, false), (0, true)], fun d => bif d.2 then 1 else 0, by decide, by decide⟩, by decide⟩

/-- The dihedron with three vertices is made of two triangles. -/
theorem dihedron_three : ∃ e : Fin 6 ≃ ZMod 3 × Bool, ∀ d,
    e (trigonSphere.rot d) = (dihedron 3).rot (e d) ∧
      e (trigonSphere.flip d) = (dihedron 3).flip (e d) :=
  ⟨Equiv.ofBijective ![(0, false), (0, true), (1, true), (1, false), (2, false), (2, true)]
    (by decide), by decide⟩

/-- The only face of the hosohedron with one edge has two sides, which are the two sides of that
edge: the boundary of the polygon is read as the word `a a⁻¹`. -/
theorem hosohedron_one_next_side (d : ZMod 1 × Bool) :
    ((hosohedron 1).rot⁻¹ * (hosohedron 1).flip) d = (hosohedron 1).flip d ∧
      (hosohedron 1).flip d ≠ d := by
  revert d
  decide

/-- The hosohedron with one edge is a single edge on the sphere. -/
theorem hosohedron_one : ∃ e : Fin 2 ≃ ZMod 1 × Bool, ∀ d,
    e (segmentSphere.rot d) = (hosohedron 1).rot (e d) ∧
      e (segmentSphere.flip d) = (hosohedron 1).flip (e d) :=
  ⟨⟨![(0, false), (0, true)], fun d => bif d.2 then 1 else 0, by decide, by decide⟩, by decide⟩

end Published2.CombinatorialMap.DihedronSanity
