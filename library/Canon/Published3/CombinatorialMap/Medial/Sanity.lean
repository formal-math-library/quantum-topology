/-
Tests of the medial map.
-/
import Mathlib.Tactic
import Canon.CombinatorialMap.Branching
import Canon.Published3.CombinatorialMap.Medial
import Canon.Published3.CombinatorialMap.Tetrahedron

/-!
# The medial map, tested

The medial map lies on the same surface, its vertices have valence four, its faces are coloured with
two colours, and it does not change when the map is replaced by its dual. The medial map of the
tetrahedron is the octahedron.
-/

namespace Published3.CombinatorialMap.MedialSanity

variable {D V E F : Type*} [Finite D] (M : CombinatorialMapB D V E F)

/-- Property. Four darts of the medial map start on each edge of the map. -/
theorem ncard_vert (e : E) : {x | (medial M).vert x = e}.ncard = 4 := by
  obtain ⟨d, rfl⟩ := M.edge_surjective e
  have h : {x | (medial M).vert x = M.edge d} =
      {(d, true), (d, false), (M.flip d, true), (M.flip d, false)} := by
    ext ⟨x, b⟩
    have h := M.edge_eq_iff d x
    rw [eq_comm] at h
    cases b <;> simpa [medial] using h
  have hd := (M.flip_ne d).symm
  rw [h, Set.ncard_insert_of_notMem (by simp [hd]), Set.ncard_insert_of_notMem (by simp [hd]),
    Set.ncard_pair (by simp)]

/-- Property. The medial map runs from the edge of a dart to the edge of the next dart at the same
vertex, with this vertex on its left and the face between the two darts on its right. -/
theorem exists_corner (d : D) : ∃ x, (medial M).vert x = M.edge d ∧
    (medial M).vert ((medial M).flip x) = M.edge (M.rot d) ∧ (medial M).face x = .inl (M.vert d) ∧
      (medial M).face ((medial M).flip x) = .inr (M.face d) :=
  ⟨(d, true), rfl, rfl, rfl, congrArg (fun d => Sum.inr (M.face d)) (M.rot.symm_apply_apply d)⟩

/-- Property. The faces of the medial map are coloured: each medial edge has a vertex of the map on
one side and a face of the map on the other side. -/
theorem isLeft_face_flip (x : D × Bool) :
    ((medial M).face ((medial M).flip x)).isLeft = !((medial M).face x).isLeft := by
  obtain ⟨d, _ | _⟩ := x <;> rfl

/-- There are twice as many darts as edges. -/
theorem card_eq_two_mul_card (M : CombinatorialMapB D V E F) : Nat.card D = 2 * Nat.card E := by
  choose o ho using M.edge_surjective
  have h : Function.Bijective fun x : Bool × E => cond x.1 (o x.2) (M.flip (o x.2)) := by
    have he (b : Bool) (e : E) : M.edge (cond b (o e) (M.flip (o e))) = e := by
      cases b
      · exact ((M.edge_eq_iff _ _).2 (.inr (M.flip_flip _).symm)).trans (ho e)
      · exact ho e
    constructor
    · rintro ⟨b, e⟩ ⟨c, e'⟩ h
      obtain rfl : e = e' := (he b e).symm.trans ((congrArg M.edge h).trans (he c e'))
      cases b <;> cases c <;> simp_all [M.flip_ne, (M.flip_ne _).symm]
    · intro d
      rcases (M.edge_eq_iff (o (M.edge d)) d).1 (ho _) with h | h
      exacts [⟨(true, M.edge d), h.symm⟩, ⟨(false, M.edge d), h.symm⟩]
  rw [← Nat.card_congr (Equiv.ofBijective _ h), Nat.card_prod, Nat.card_eq_fintype_card,
    Fintype.card_bool]

/-- Property. The medial map lies on a surface of the same genus. -/
theorem hasGenus_medial {g : ℕ} (h : M.HasGenus g) : (medial M).HasGenus g := by
  obtain ⟨⟨d₀⟩, htrans, hcard⟩ := h
  refine ⟨⟨(d₀, true)⟩, fun x y => ?_, ?_⟩
  · let H := Subgroup.closure {(medial M).rot, (medial M).flip}
    have hr : (medial M).rot ∈ H := Subgroup.subset_closure (.inl rfl)
    have hf : (medial M).flip ∈ H := Subgroup.subset_closure (.inr rfl)
    have key : ∀ s ∈ Subgroup.closure {M.rot, M.flip}, ∀ d, ∃ t ∈ H, t (d, true) = (s d, true) := by
      intro s hs
      induction hs using Subgroup.closure_induction with
      | mem s hs =>
        rcases hs with rfl | rfl
        · exact fun d => ⟨_, mul_mem (inv_mem hr) hf, rfl⟩
        · exact fun d => ⟨_, mul_mem hr hr, rfl⟩
      | one => exact fun d => ⟨1, one_mem _, rfl⟩
      | mul s s' _ _ h h' =>
        intro d
        obtain ⟨t', ht', h'⟩ := h' d
        obtain ⟨t, ht, h⟩ := h (s' d)
        exact ⟨t * t', mul_mem ht ht', (congrArg t h').trans h⟩
      | inv s _ h =>
        intro d
        obtain ⟨t, ht, h⟩ := h (s⁻¹ d)
        refine ⟨t⁻¹, inv_mem ht, Equiv.Perm.inv_eq_iff_eq.2 (h.trans ?_).symm⟩
        simp
    have key' : ∀ x : D × Bool, ∃ t ∈ H, t (x.1, true) = x := by
      rintro ⟨d, _ | _⟩
      exacts [⟨_, hr, rfl⟩, ⟨1, one_mem _, rfl⟩]
    obtain ⟨s, hs, hxy⟩ := htrans x.1 y.1
    obtain ⟨t, ht, h⟩ := key s hs x.1
    obtain ⟨p, hp, hpx⟩ := key' x
    obtain ⟨q, hq, hqy⟩ := key' y
    refine ⟨q * t * p⁻¹, mul_mem (mul_mem hq ht) (inv_mem hp), ?_⟩
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq.2 hpx.symm, h, hxy,
      hqy]
  · have : Finite V := .of_surjective _ M.vert_surjective
    have : Finite F := .of_surjective _ M.face_surjective
    rw [Nat.card_sum, card_eq_two_mul_card M]
    push_cast
    linarith

/-- Property. The map and its dual have the same medial map, up to the names of the darts. -/
theorem medial_dual : ∃ φ : D × Bool ≃ D × Bool, ∀ x,
    φ ((medial M.dual).rot x) = (medial M).rot (φ x) ∧
      φ ((medial M.dual).flip x) = (medial M).flip (φ x) ∧
        (medial M).vert (φ x) = (medial M.dual).vert x ∧
          (medial M).face (φ x) = ((medial M.dual).face x).swap := by
  have hv (d : D) : M.vert d = M.vert (M.rot d) := (M.vert_eq_iff _ _).2 ⟨1, rfl⟩
  have he (d : D) : M.edge (M.flip d) = M.edge d :=
    (M.edge_eq_iff _ _).2 (.inr (M.flip_flip d).symm)
  have hf (d : D) : M.face (M.rot.symm (M.flip d)) = M.face d :=
    ((M.face_eq_iff _ _).2 ⟨1, rfl⟩).symm
  refine ⟨(medial M).rot.symm, ?_⟩
  rintro ⟨d, _ | _⟩
  · simp [medial, CombinatorialMapB.dual, M.flip_flip, hv d]
  · simp [medial, CombinatorialMapB.dual, M.flip_flip, he, hf]

/-- Value. The medial map of the tetrahedron is the octahedron: six vertices of valence four, twelve
edges and eight triangles. -/
theorem medial_tetrahedron : (medial tetrahedron).dual.IsTrivalent ∧
    Nat.card (⊤ : SimpleGraph (Fin 4)).edgeSet = 6 ∧ Nat.card (⊤ : SimpleGraph (Fin 4)).Dart = 12 ∧
      Nat.card (Fin 4 ⊕ Fin 4) = 8 := by
  refine ⟨by decide +kernel, ?_, ?_, by simp⟩
  · rw [Nat.card_eq_fintype_card]; decide +kernel
  · rw [Nat.card_eq_fintype_card]; decide +kernel

/-- Value. In the medial map of the tetrahedron the edge `d` leads from the edge of the dart `d` to
the edge of the next dart at the same corner and has this corner on its left. -/
theorem medial_tetrahedron_edge : ∀ d x, (medial tetrahedron).edge x = d →
    (medial tetrahedron).face x = .inl (tetrahedron.vert d) →
      (medial tetrahedron).vert x = tetrahedron.edge d ∧
        (medial tetrahedron).vert ((medial tetrahedron).flip x) =
          tetrahedron.edge (tetrahedron.rot d) := by
  decide +kernel

end Published3.CombinatorialMap.MedialSanity
