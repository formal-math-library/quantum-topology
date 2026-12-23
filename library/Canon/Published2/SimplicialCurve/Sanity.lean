import Canon.Lemmas.Links2.SimplicialCurve.OneManifold
import Canon.Published2.SimplicialCurve
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Basic.Sanity
import Canon.Topology.PiecewiseLinear.Triangulated

/-!
# Tests for properly embedded curves in a triangulated surface
-/

namespace Published2.SimplicialCurve.Sanity

open Pseudomanifold Links.SimplicialCurve Geometry.SimplicialComplex BasicSanity

open Classical in
/-- The conditions on the links say that the curve is a combinatorial manifold of dimension one,
with or without boundary, in the sense of piecewise linear topology. -/
theorem isProperlyEmbedded_iff_isManifold {V : Type*} {K C : PreAbstractSimplicialComplex V} :
    IsProperlyEmbedded K C ↔ C ≤ K ∧ C.realization.IsCombinatorialManifoldWithBoundary 1 ∧
      C.vertices.Nonempty ∧ (∀ v ∈ C.vertices, ∀ w ∈ C.vertices,
        Relation.ReflTransGen (fun x y => ∃ e ∈ C, x ∈ e ∧ y ∈ e) v w) ∧
      C ⊓ boundary K 2 = boundary C 1 := by
  have hi := Finset.image_injective (single_one_injective (ι := V))
  have hfin : C.realization.faces.Finite ↔ C.faces.Finite := Set.finite_image_iff hi.injOn
  have hlink : ∀ v, (C.realization.link {Finsupp.single v 1}).faces =
      (fun u : Finset V => u.image fun i => Finsupp.single i (1 : ℝ)) '' (C.link {v}).faces :=
    fun v => by
      rw [← Finset.image_singleton (fun i : V => Finsupp.single i (1 : ℝ)), link_onFinsupp]
      rfl
  have hvert : C.realization.vertices = (fun v => Finsupp.single v (1 : ℝ)) '' C.vertices := by
    ext x
    constructor
    · rintro ⟨s, hs, h⟩
      obtain ⟨v, rfl⟩ : ∃ v, s = {v} := by
        rw [← Finset.card_eq_one, ← Finset.card_image_of_injective s single_one_injective]
        exact Finset.card_eq_one.mpr ⟨x, h⟩
      exact ⟨v, hs, (Finset.singleton_inj.mp h)⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨{v}, hv, Finset.image_singleton _ _⟩
  have key : C.realization.IsCombinatorialManifoldWithBoundary 1 ↔
      C.faces.Finite ∧ ∀ v ∈ C.vertices, ∃ a b, (C.link {v}).faces = {{a}, {b}} := by
    rw [(isCombinatorialManifold_one_iff _).2, hfin, hvert, Set.forall_mem_image]
    refine and_congr_right fun _ => forall₂_congr fun v _ => ?_
    rw [hlink]
    constructor
    · intro h
      obtain ⟨x, y, hxy⟩ : ∃ x y : V →₀ ℝ, (fun u : Finset V => u.image fun i =>
          Finsupp.single i (1 : ℝ)) '' (C.link {v}).faces = {{x}, {y}} := by
        rcases h with ⟨x, y, -, h⟩ | ⟨x, h⟩
        · exact ⟨x, y, h⟩
        · exact ⟨x, x, by simpa using h⟩
      have hx : ∀ z, ({z} : Finset (V →₀ ℝ)) ∈ ({{x}, {y}} : Set (Finset (V →₀ ℝ))) →
          ∃ a, z = Finsupp.single a 1 := by
        intro z hz
        rw [← hxy] at hz
        obtain ⟨u, -, hu⟩ := hz
        obtain ⟨a, -, ha⟩ := Finset.mem_image.mp (hu ▸ Finset.mem_singleton_self z)
        exact ⟨a, ha.symm⟩
      obtain ⟨a, rfl⟩ := hx x (by simp)
      obtain ⟨b, rfl⟩ := hx y (by simp)
      refine ⟨a, b, hi.image_injective ?_⟩
      rw [hxy, Set.image_pair]
      simp
    · rintro ⟨a, b, hab⟩
      rw [hab, Set.image_pair]
      by_cases h : a = b
      · exact Or.inr ⟨Finsupp.single a 1, by simp [h]⟩
      · exact Or.inl ⟨Finsupp.single a 1, Finsupp.single b 1,
          fun h' => h (single_one_injective h'), by simp⟩
  rw [key]
  exact ⟨fun h => ⟨h.le, ⟨h.finite, h.link_eq⟩, h.nonempty, h.connected, h.inf_boundary⟩,
    fun h => ⟨h.1, h.2.1.1, h.2.2.1, h.2.2.2.1, h.2.1.2, h.2.2.2.2⟩⟩

open Classical in
/-- A properly embedded curve in a triangulated surface is a connected curve of interior edges
which has one edge at a vertex on the boundary of the surface, and two edges at any other vertex. -/
theorem isProperlyEmbedded_iff {V : Type*} {K C : PreAbstractSimplicialComplex V} :
    IsProperlyEmbedded K C ↔ C ≤ K ∧ C.faces.Finite ∧ C.vertices.Nonempty ∧
      (∀ v ∈ C.vertices, ∀ w ∈ C.vertices,
        Relation.ReflTransGen (fun x y => ∃ e ∈ C, x ∈ e ∧ y ∈ e) v w) ∧
      (∀ s ∈ C, s.card ≤ 2) ∧ (∀ e ∈ C, e.card = 2 → e ∉ boundary K 2) ∧
      ∀ v ∈ C.vertices, ({v} ∈ boundary K 2 → (neighbours C v).ncard = 1) ∧
        ({v} ∉ boundary K 2 → (neighbours C v).ncard = 2) := by
  constructor
  · intro h
    obtain ⟨hcard, hnb⟩ := (link_eq_iff C).mp h.link_eq
    exact ⟨h.le, h.finite, h.nonempty, h.connected, hcard,
      (inf_boundary_iff hcard hnb).mp h.inf_boundary⟩
  · rintro ⟨hle, hfin, hne, hconn, hcard, hint, hdeg⟩
    have hnb : ∀ v ∈ C.vertices, ∃ a b, neighbours C v = {a, b} := fun v hv => by
      by_cases h : {v} ∈ boundary K 2
      · obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp ((hdeg v hv).1 h)
        exact ⟨a, a, by simpa using ha⟩
      · obtain ⟨a, b, -, ha⟩ := Set.ncard_eq_two.mp ((hdeg v hv).2 h)
        exact ⟨a, b, ha⟩
    exact ⟨hle, hfin, hne, hconn, (link_eq_iff C).mpr ⟨hcard, hnb⟩,
      (inf_boundary_iff hcard hnb).mpr ⟨hint, hdeg⟩⟩

/-! ### Examples -/

section Examples

variable {n : ℕ} (S T : Finset (Finset (Fin n)))

theorem isProperlyEmbedded_spanned (h : (∃ v, {v} ∈ spanned T) ∧
      (∀ v w, {v} ∈ spanned T → {w} ∈ spanned T → ∃ e, e ∈ spanned T ∧ v ∈ e ∧ w ∈ e) ∧
      (∀ s, s ∈ spanned T → s ∈ spanned S ∧ s.card ≤ 2 ∧
        (s.card = 2 → s ∉ boundary (spanned S) 2)) ∧
      ∀ v, {v} ∈ spanned T → degree T v = if {v} ∈ boundary (spanned S) 2 then 1 else 2) :
    IsProperlyEmbedded (spanned S) (spanned T) := by
  refine (isProperlyEmbedded_iff).mpr ⟨fun s hs => (h.2.2.1 s hs).1, Set.toFinite _, h.1,
    fun v hv w hw => .single (h.2.1 v w hv hw), fun s hs => (h.2.2.1 s hs).2.1,
    fun s hs => (h.2.2.1 s hs).2.2, fun v hv => ?_⟩
  rw [ncard_neighbours, h.2.2.2 v hv]
  exact ⟨fun h => if_pos h, fun h => if_neg h⟩

end Examples

/-- In the square `0123`, cut into two triangles by the diagonal `02`, this diagonal is a properly
embedded arc. -/
theorem isProperlyEmbedded_diagonal :
    IsProperlyEmbedded (spanned (n := 4) {{0, 1, 2}, {0, 2, 3}}) (spanned {{0, 2}}) :=
  isProperlyEmbedded_spanned _ _ (by decide +kernel)

/-- In the boundary of the tetrahedron, a sphere, the three sides of a face are a properly embedded
simple closed curve. -/
theorem isProperlyEmbedded_circle :
    IsProperlyEmbedded (spanned (n := 4) {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}})
      (spanned {{0, 1}, {1, 2}, {0, 2}}) :=
  isProperlyEmbedded_spanned _ _ (by decide +kernel)

/-- A side of the square is no properly embedded arc: it lies in the boundary. -/
theorem not_isProperlyEmbedded_side :
    ¬ IsProperlyEmbedded (spanned (n := 4) {{0, 1, 2}, {0, 2, 3}}) (spanned {{0, 1}}) := fun h =>
  ((isProperlyEmbedded_iff).mp h).2.2.2.2.2.1 {0, 1} (by decide +kernel) rfl
    (by decide +kernel)

/-- A single vertex is no curve. -/
theorem not_isProperlyEmbedded_vertex :
    ¬ IsProperlyEmbedded (spanned (n := 4) {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}})
      (spanned {{0}}) := fun h => by
  have := (((isProperlyEmbedded_iff).mp h).2.2.2.2.2.2 0
    (show {0} ∈ spanned _ by decide +kernel)).2 (by decide +kernel)
  rw [ncard_neighbours] at this
  exact absurd this (by decide +kernel)

/-- A closed surface is no curve in itself. -/
theorem not_isProperlyEmbedded_self :
    ¬ IsProperlyEmbedded (spanned (n := 4) {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}})
      (spanned {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}}) := fun h =>
  absurd (((isProperlyEmbedded_iff).mp h).2.2.2.2.1 {0, 1, 2} (by decide +kernel)) (by decide)

/-- The eight faces of the octahedron in which `0` and `3`, `1` and `4`, `2` and `5` are
opposite. -/
def octahedron : Finset (Finset (Fin 6)) :=
  {{0, 1, 2}, {0, 1, 5}, {0, 4, 2}, {0, 4, 5}, {3, 1, 2}, {3, 1, 5}, {3, 4, 2}, {3, 4, 5}}

/-- The sides of two opposite faces of the octahedron. -/
def twoCircles : Finset (Finset (Fin 6)) :=
  {{0, 1}, {1, 2}, {0, 2}, {3, 4}, {4, 5}, {3, 5}}

/-- On the octahedron the sides of two opposite faces are two curves and not one. -/
theorem not_isProperlyEmbedded_twoCircles :
    ¬ IsProperlyEmbedded (spanned octahedron) (spanned twoCircles) := fun h => by
  have key : ∀ x y : Fin 6, (∃ e, e ∈ spanned twoCircles ∧ x ∈ e ∧ y ∈ e) → x ≤ 2 → y ≤ 2 := by
    decide +kernel
  have h₀ : ∀ x, x ∈ (spanned twoCircles).vertices := show ∀ x, {x} ∈ spanned _ by decide +kernel
  have h₂ : ∀ y : Fin 6, y ≤ 2 := fun y => by
    induction h.connected 0 (h₀ 0) y (h₀ y) with
    | refl => decide
    | tail _ h ih => exact key _ _ h ih
  exact absurd (h₂ 3) (by decide)

/-- There is no curve in the surface without simplices. -/
theorem not_isProperlyEmbedded_bot (C : PreAbstractSimplicialComplex (Fin 4)) :
    ¬ IsProperlyEmbedded ⊥ C := fun h =>
  h.nonempty.elim fun _ hv => h.le hv

/-- The line with the vertices `n` and the edges from `n` to `n + 1`, for the integers `n`. -/
def line : PreAbstractSimplicialComplex ℤ where
  faces := {s | s.Nonempty ∧ ∃ n, s ⊆ {n, n + 1}}
  isRelLowerSet_faces := fun _ hs => ⟨hs.1, fun _ hts ht => ⟨ht, hs.2.imp fun _ h => hts.trans h⟩⟩

/-- An infinite line is no curve. -/
theorem not_isProperlyEmbedded_line : ¬ IsProperlyEmbedded line line := fun h =>
  Set.infinite_of_injective_forall_mem (s := line.faces) Finset.singleton_injective
    (fun n => ⟨Finset.singleton_nonempty n, n, by simp⟩) h.finite

end Published2.SimplicialCurve.Sanity
