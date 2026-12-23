/-
Tests for one-vertex triangulations.
-/
import Canon.Lemmas.NormalSurfaces.Crushing.Fallback
import Canon.Models.DoubledTetrahedronLink
import Canon.Published3.Triangulation.OneVertex
import Canon.Topology.PiecewiseLinear.Pachner.Sanity

/-!
# Tests for one-vertex triangulations

* The triangulations of a lens space and of the Gieseking manifold by one tetrahedron and of the
  complement of the figure-eight knot by two tetrahedra have one vertex.
* The triangulation of the 3-sphere by a folded tetrahedron has two vertices, and the doubled
  tetrahedron has four.
* A triangulation is a one-vertex triangulation when the set of its vertices has one element, and
  isomorphic triangulations have this property together.
-/

namespace Published3.OneVertexSanity

open Canon.Models.DoubledTetrahedron TetrahedralGluing TetrahedralGluing.Sanity

variable {τ : Type*}

/-- **A closed manifold.** The lens space `L(5, 2)` has a triangulation by one tetrahedron with one
vertex, and the link of this vertex is a sphere. -/
theorem isOneVertex_fallbackGluing : IsOneVertex NormalSurfaces.fallbackGluing ∧
    ∀ v, NormalSurfaces.fallbackGluing.tail v = v →
      NormalSurfaces.fallbackGluing.IsSphericalVertex v := by
  refine ⟨⟨_, ⟨0, 0, rfl⟩, fun _ ⟨t, a, h⟩ => h ▸ ?_⟩,
    fun v => NormalSurfaces.isSphericalVertex_fallbackGluing⟩
  obtain rfl : t = 0 := Subsingleton.elim t 0
  exact NormalSurfaces.vertex_fallbackGluing a

/-- **One tetrahedron.** The triangulation of the Gieseking manifold has one vertex. -/
theorem isOneVertex_giesekingGluing : IsOneVertex giesekingGluing :=
  ⟨_, ⟨(), 0, rfl⟩, fun _ ⟨_, a, h⟩ => h ▸ giesekingGluing_vertex_eq a 0⟩

/-- **Two tetrahedra.** The triangulation of the complement of the figure-eight knot has one
vertex. -/
theorem isOneVertex_figureEightGluing : IsOneVertex figureEightGluing :=
  ⟨_, ⟨0, 0, rfl⟩, fun _ ⟨t, a, h⟩ => h ▸ figureEightGluing_vertex_eq t 0 a 0⟩

/-- **Four vertices.** The doubled tetrahedron is not a one-vertex triangulation of the 3-sphere. -/
theorem not_isOneVertex_doubleGluing : ¬IsOneVertex doubleGluing := fun h =>
  absurd (doubleGluing_vertex_injective (h.unique ⟨0, 0, rfl⟩ ⟨0, 1, rfl⟩)) (by decide)

/-- **Two vertices.** The triangulation of the 3-sphere by one tetrahedron, folded along two
opposite edges, is not a one-vertex triangulation either: the sum of the first two barycentric
coordinates tells the two vertices apart. -/
theorem not_isOneVertex_foldGluing : ¬IsOneVertex foldGluing := fun h => by
  have key : ∀ x y, foldGluing.Glued x y →
      (x.2 : Fin 4 → ℝ) 0 + (x.2 : Fin 4 → ℝ) 1 = (y.2 : Fin 4 → ℝ) 0 + (y.2 : Fin 4 → ℝ) 1 := by
    rintro ⟨t, x⟩ ⟨t', y⟩ ⟨a, -, -, hc⟩
    have e0 := hc 0
    have e1 := hc 1
    fin_cases a <;> simp [foldGluing, Equiv.swap_apply_def] at e0 e1 <;> simp [e0, e1, add_comm]
  have := congrArg (Quot.lift _ key) (h.unique ⟨0, 0, rfl⟩ ⟨0, 2, rfl⟩)
  simp [TetrahedralGluing.vertex] at this

/-- **No tetrahedra.** The empty triangulation has no vertex. -/
theorem not_isOneVertex_of_isEmpty [IsEmpty τ] (g : TetrahedralGluing τ) : ¬IsOneVertex g :=
  fun ⟨_, ⟨t, _⟩, _⟩ => isEmptyElim t

/-- **The number of vertices.** A triangulation has one vertex when the set of its vertices has one
element. -/
theorem isOneVertex_iff_ncard (g : TetrahedralGluing τ) :
    IsOneVertex g ↔ (Set.range fun p : τ × Fin 4 => g.vertex p.1 p.2).ncard = 1 := by
  rw [Set.ncard_eq_one]
  refine exists_congr fun v => ?_
  rw [Set.eq_singleton_iff_unique_mem]
  simp

/-- **Isomorphisms.** Isomorphic triangulations are one-vertex triangulations together. -/
theorem isOneVertex_of_isIso {τ' : Type*} {K : TetrahedralGluing τ} {L : TetrahedralGluing τ'}
    (h : K.IsIso L) (hK : IsOneVertex K) : IsOneVertex L := by
  obtain ⟨e, π, φ, hφ⟩ := exists_homeomorph_of_isIso h
  obtain ⟨v, ⟨t, a, hv⟩, hu⟩ := hK
  refine ⟨φ v, ⟨e t, π t a, by rw [← hφ, hv]⟩, fun w ⟨s, b, hw⟩ => ?_⟩
  have := hφ (e.symm s) ((π (e.symm s)).symm b)
  rw [e.apply_symm_apply, Equiv.apply_symm_apply, hw] at this
  rw [← this, hu _ ⟨_, _, rfl⟩]

end Published3.OneVertexSanity
