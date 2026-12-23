import Canon.Published2.CellularSubdivision.Sanity
import Canon.Published2.InducedSubdivision

/-!
# Tests for the induced subdivision of a subcomplex

* The induced subdivision has the same points as the subcomplex, and this determines it.
* Its cells are the cells of the subdivision inside the subcomplex, and each of its open cells lies
  in an open cell of the subcomplex.
* The trivial subdivision induces the trivial one, and the construction is transitive.
* The subdivision of the circle by a second vertex does not change the subcomplex formed by the
  first vertex: the new vertex and the two edges are not in its subdivision.
-/

namespace Published2.CellularSubdivision.Sanity

open Topology Topology.CWComplex Set Metric

section General

variable {X : Type*} [TopologicalSpace X]

/-- The cells of a subcomplex. -/
def cells {cw : CWComplex (univ : Set X)}
    (E : @RelCWComplex.Subcomplex X _ univ ∅ (@instRelCWComplex X _ univ cw)) :
    Set (Σ n, cw.cell n) :=
  {c | c.2 ∈ E.I c.1}

/-- The points of a subcomplex. -/
def points {cw : CWComplex (univ : Set X)}
    (E : @RelCWComplex.Subcomplex X _ univ ∅ (@instRelCWComplex X _ univ cw)) : Set X :=
  E.carrier

/-- A cell belongs to a subcomplex when its open cell lies in the underlying set. -/
theorem mem_cells_iff {cw : CWComplex (univ : Set X)}
    (E : @RelCWComplex.Subcomplex X _ univ ∅ (@instRelCWComplex X _ univ cw)) {c : Σ n, cw.cell n} :
    c ∈ cells E ↔ cw.map c.1 c.2 '' ball 0 1 ⊆ E.carrier := by
  rw [← E.union', empty_union]
  constructor
  · exact fun hc => subset_iUnion₂_of_subset c.1 ⟨c.2, hc⟩ subset_rfl
  · intro hc
    have h0 : cw.map c.1 c.2 0 ∈ cw.map c.1 c.2 '' ball 0 1 :=
      mem_image_of_mem _ (mem_ball_self one_pos)
    obtain ⟨n, i, hi⟩ := mem_iUnion₂.1 (hc h0)
    obtain rfl : c = ⟨n, i⟩ := eq_of_mem_image_ball cw h0 hi
    exact i.2

variable {cw' cw : CWComplex (univ : Set X)} (h : IsSubdivision cw' cw)

/-- The induced subdivision has the same points as the subcomplex. -/
theorem points_restrict
    (E : @RelCWComplex.Subcomplex X _ univ ∅ (@instRelCWComplex X _ univ cw)) :
    points (restrict h E) = points E :=
  rfl

/-- A subcomplex for the finer structure that has the same points is the induced subdivision. -/
theorem eq_restrict
    {E : @RelCWComplex.Subcomplex X _ univ ∅ (@instRelCWComplex X _ univ cw)}
    {F : @RelCWComplex.Subcomplex X _ univ ∅ (@instRelCWComplex X _ univ cw')}
    (hF : points F = points E) : F = restrict h E :=
  SetLike.coe_injective hF

/-- The cells of the induced subdivision are those whose carrier is a cell of the subcomplex. -/
theorem mem_cells_restrict
    (E : @RelCWComplex.Subcomplex X _ univ ∅ (@instRelCWComplex X _ univ cw))
    {c' : Σ n, cw'.cell n} :
    c' ∈ cells (restrict h E) ↔ carrier h c' ∈ cells E :=
  Iff.rfl

/-- The cells of the induced subdivision are the cells of the subdivision inside the subcomplex. -/
theorem mem_cells_restrict_iff
    (E : @RelCWComplex.Subcomplex X _ univ ∅ (@instRelCWComplex X _ univ cw))
    {c' : Σ n, cw'.cell n} :
    c' ∈ cells (restrict h E) ↔ cw'.map c'.1 c'.2 '' ball 0 1 ⊆ E.carrier :=
  mem_cells_iff (restrict h E)

/-- Each open cell of the induced subdivision lies in an open cell of the subcomplex. -/
theorem exists_mem_cells
    (E : @RelCWComplex.Subcomplex X _ univ ∅ (@instRelCWComplex X _ univ cw)) {c' : Σ n, cw'.cell n}
    (hc' : c' ∈ cells (restrict h E)) :
    ∃ c ∈ cells E, cw'.map c'.1 c'.2 '' ball 0 1 ⊆ cw.map c.1 c.2 '' ball 0 1 :=
  ⟨_, hc', image_ball_subset_carrier h c'⟩

/-- The trivial subdivision induces the trivial subdivision of each subcomplex. -/
theorem restrict_refl
    (E : @RelCWComplex.Subcomplex X _ univ ∅ (@instRelCWComplex X _ univ cw)) :
    restrict (isSubdivision_refl cw) E = E :=
  SetLike.coe_injective rfl

/-- A subdivision of a subdivision induces the subdivision of the induced subdivision. -/
theorem restrict_trans
    (E : @RelCWComplex.Subcomplex X _ univ ∅ (@instRelCWComplex X _ univ cw))
    {cw'' : CWComplex (univ : Set X)} (h' : IsSubdivision cw'' cw') :
    restrict (h'.trans h) E = restrict h' (restrict h E) :=
  SetLike.coe_injective rfl

end General

section Circle

open UnitAddCircle

attribute [local instance] UnitAddCircle.cwComplex

/-- The vertex of the circle with one vertex and one edge, as a subcomplex. -/
def vertexSubcomplex : @RelCWComplex.Subcomplex UnitAddCircle _ univ ∅
    (@instRelCWComplex _ _ univ UnitAddCircle.cwComplex) where
  carrier := {0}
  I n := {_i | n = 0}
  closed' := isClosed_singleton
  union' := by
    refine subset_antisymm (union_subset (empty_subset _) (iUnion₂_subset fun n i => ?_)) ?_
    · match n, i with
      | 0, i => exact (openCell_vertex i).subset
    · exact fun x hx => .inr (mem_iUnion₂.2 ⟨0, ⟨vertex, rfl⟩, (openCell_vertex vertex).symm ▸ hx⟩)

/-- The subdivision of the circle by a second vertex does not change the first vertex. -/
theorem cells_restrict_vertexSubcomplex :
    cells (restrict isSubdivision_circle vertexSubcomplex) = {⟨0, subdividedVertex false⟩} := by
  ext ⟨n, i⟩
  change (carrier isSubdivision_circle ⟨n, i⟩).1 = 0 ↔ _
  match n, i with
  | 0, false => exact iff_of_true (congrArg Sigma.fst carrier_vertex_zero) rfl
  | 0, true =>
    refine iff_of_false (fun h => ?_) (fun h => ?_)
    · exact one_ne_zero ((congrArg Sigma.fst carrier_vertex_half).symm.trans h)
    · exact Bool.noConfusion (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
  | 1, b =>
    refine iff_of_false (fun h => ?_) (fun h => ?_)
    · exact one_ne_zero ((congrArg Sigma.fst (carrier_edge _ b)).symm.trans h)
    · exact one_ne_zero (congrArg Sigma.fst h)
  | _ + 2, i => exact i.elim

end Circle

end Published2.CellularSubdivision.Sanity
