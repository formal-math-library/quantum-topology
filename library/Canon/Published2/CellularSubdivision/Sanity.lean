/-
Tests for the carrier of a cell of a cellular subdivision.
-/
import Canon.EulerStructure.Combinatorial.Sanity
import Canon.Lemmas.CWComplex.SubdivisionDimension
import Canon.Published2.CellularSubdivision

/-!
# Tests for the carrier of a cell of a cellular subdivision

* The open cell lies in the open cell of its carrier, in no other open cell of the first
  structure, and the carrier is the cell that contains any one of its points.
* The closed cell lies in the closed cell of its carrier, and the dimension does not decrease.
* Every cell of the first structure is a carrier; the cells with a given carrier of dimension `n`
  have the alternating number `(-1) ^ n`.
* A cell of the trivial subdivision is its own carrier, and for a subdivision of a subdivision
  the carriers compose.
* **An example.**  The circle with the vertices `0` and `1 / 2` subdivides the circle with the
  single vertex `0`: the carrier of the vertex `0` is the vertex, the carrier of the other three
  cells is the edge.
-/

namespace Published2.CellularSubdivision.Sanity

open Topology Topology.CWComplex Set Metric

universe u

section General

variable {X : Type u} [TopologicalSpace X] {cw' cw : CWComplex (univ : Set X)}
  (h : IsSubdivision cw' cw)

/-- The open cell lies in the open cell of its carrier. -/
theorem image_ball_subset_carrier (c' : Σ n, cw'.cell n) :
    cw'.map c'.1 c'.2 '' ball 0 1 ⊆ cw.map (carrier h c').1 (carrier h c').2 '' ball 0 1 :=
  image_ball_subset_subdivisionParent cw' cw h c'

/-- The carrier is the cell whose open cell contains a given point of the cell. -/
theorem carrier_eq_of_mem {c' : Σ n, cw'.cell n} {c : Σ n, cw.cell n} {x : X}
    (hx' : x ∈ cw'.map c'.1 c'.2 '' ball 0 1) (hx : x ∈ cw.map c.1 c.2 '' ball 0 1) :
    carrier h c' = c :=
  subdivisionParent_eq_of_mem cw' cw h hx' hx

/-- **The carrier is unique**: no other open cell of the first structure contains the cell. -/
theorem carrier_eq_iff (c' : Σ n, cw'.cell n) (c : Σ n, cw.cell n) :
    carrier h c' = c ↔ cw'.map c'.1 c'.2 '' ball 0 1 ⊆ cw.map c.1 c.2 '' ball 0 1 := by
  constructor
  · rintro rfl
    exact image_ball_subset_carrier h c'
  · intro hc
    have h0 : cw'.map c'.1 c'.2 0 ∈ cw'.map c'.1 c'.2 '' ball 0 1 :=
      mem_image_of_mem _ (mem_ball_self one_pos)
    exact carrier_eq_of_mem h h0 (hc h0)

/-- The closed cell lies in the closed cell of its carrier. -/
theorem image_closedBall_subset_carrier [T2Space X] (c' : Σ n, cw'.cell n) :
    cw'.map c'.1 c'.2 '' closedBall 0 1 ⊆
      cw.map (carrier h c').1 (carrier h c').2 '' closedBall 0 1 :=
  image_closedBall_subset_subdivisionParent cw' cw h c'

/-- The dimension of a cell of a finite subdivision is at most that of its carrier. -/
theorem dim_le_dim_carrier [T2Space X]
    (fin' : @RelCWComplex.Finite X _ univ ∅ (@instRelCWComplex X _ univ cw'))
    (c' : Σ n, cw'.cell n) : c'.1 ≤ (carrier h c').1 :=
  h.dim_le fin' (image_ball_subset_carrier h c')

/-- Every cell of the first structure is the carrier of a cell of the subdivision. -/
theorem carrier_surjective : Function.Surjective (carrier h) := by
  intro c
  obtain ⟨m, j, hj⟩ := exists_mem_image_ball cw' (cw.map c.1 c.2 0)
  exact ⟨⟨m, j⟩, carrier_eq_of_mem h hj (mem_image_of_mem _ (mem_ball_self one_pos))⟩

/-- The cells of a finite subdivision whose carrier is a given cell `c` have the alternating
number `(-1) ^ dim c`. -/
theorem finsum_carrier_eq [T2Space X]
    (fin' : @RelCWComplex.Finite X _ univ ∅ (@instRelCWComplex X _ univ cw'))
    (fin : @RelCWComplex.Finite X _ univ ∅ (@instRelCWComplex X _ univ cw))
    (c : Σ n, cw.cell n) :
    ∑ᶠ c' ∈ {c' : Σ n, cw'.cell n | carrier h c' = c}, (-1 : ℤ) ^ c'.1 = (-1) ^ c.1 := by
  simp_rw [carrier_eq_iff]
  exact finsum_mem_subdivision_openCell (fin' := fin') (fin := fin) h c.1 c.2

/-- A cell of the trivial subdivision is its own carrier. -/
theorem carrier_refl (c : Σ n, cw.cell n) : carrier (isSubdivision_refl cw) c = c :=
  (carrier_eq_iff _ c c).2 subset_rfl

/-- For a subdivision of a subdivision the carrier is the carrier of the carrier. -/
theorem carrier_trans {cw'' : CWComplex (univ : Set X)} (h' : IsSubdivision cw'' cw')
    (c'' : Σ n, cw''.cell n) : carrier (h'.trans h) c'' = carrier h (carrier h' c'') :=
  (carrier_eq_iff _ _ _).2
    ((image_ball_subset_carrier h' c'').trans (image_ball_subset_carrier h _))

end General

section Circle

open UnitAddCircle

attribute [local instance] UnitAddCircle.cwComplex UnitAddCircle.finite_cwComplex

/-- The circle with the vertices `0` and `1 / 2` subdivides the circle with the vertex `0`: the
carrier of the vertex `0` is the vertex. -/
theorem carrier_vertex_zero :
    carrier isSubdivision_circle ⟨0, subdividedVertex false⟩ = ⟨0, vertex⟩ := by
  rw [carrier_eq_iff, image_map_subdividedVertex_ball]
  change _ ⊆ openCell 0 vertex
  rw [openCell_vertex]
  simp

/-- The carrier of the new vertex `1 / 2` of the circle is the edge. -/
theorem carrier_vertex_half :
    carrier isSubdivision_circle ⟨0, subdividedVertex true⟩ = ⟨1, edge⟩ := by
  rw [carrier_eq_iff, image_map_subdividedVertex_ball]
  change _ ⊆ openCell 1 edge
  rw [openCell_edge]
  rintro _ rfl
  exact half_ne_zero

/-- The carrier of each of the two edges of the subdivided circle is the edge. -/
theorem carrier_edge (h : IsSubdivision subdividedCWComplex cwComplex) (b : Bool) :
    carrier h ⟨1, subdividedEdge b⟩ = ⟨1, edge⟩ := by
  rw [carrier_eq_iff, image_map_subdividedEdge_ball]
  change _ ⊆ openCell 1 edge
  rw [openCell_edge]
  rintro _ ⟨t, ht, rfl⟩
  refine coe_ne_zero_of_mem_Ioo ?_
  cases b
  · exact ⟨ht.1, ht.2.trans (by norm_num)⟩
  · exact ⟨lt_trans (by norm_num) ht.1, ht.2⟩

/-- The carrier map of the subdivided circle is not injective. -/
theorem not_injective_carrier : ¬ Function.Injective (carrier isSubdivision_circle) := fun h =>
  absurd (congrArg Sigma.fst (h (carrier_vertex_half.trans (carrier_edge _ true).symm)))
    zero_ne_one

end Circle

end Published2.CellularSubdivision.Sanity
