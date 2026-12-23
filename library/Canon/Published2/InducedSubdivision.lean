import Canon.Published2.CellularSubdivision

/-!
# The subdivision of a subcomplex induced by a cellular subdivision

A cellular subdivision of a CW complex subdivides each of its subcomplexes: the open cells of the
subdivision that lie in the subcomplex form a subcomplex of the subdivision, with the same points.
-/

open Set Metric Topology Topology.CWComplex

namespace Published2.CellularSubdivision

variable {X : Type*} [TopologicalSpace X] {cw' cw : CWComplex (univ : Set X)}

/-- A cell whose open cell meets the underlying set of a subcomplex belongs to the subcomplex. -/
private theorem mem_I_of_mem
    (E : @RelCWComplex.Subcomplex X _ univ ∅ (@instRelCWComplex X _ univ cw))
    {c : Σ n, cw.cell n} {x : X} (hx : x ∈ cw.map c.1 c.2 '' ball 0 1) (hE : x ∈ E.carrier) :
    c.2 ∈ E.I c.1 := by
  rw [← E.union', empty_union] at hE
  obtain ⟨n, i, hi⟩ := mem_iUnion₂.1 hE
  obtain rfl : c = ⟨n, i⟩ := eq_of_mem_image_ball cw hx hi
  exact i.2

/-- The **induced subdivision** of a subcomplex. Let `cw'` be a cellular subdivision of the CW
structure `cw` on a space `X`, and let `E` be a subcomplex of `X` for the structure `cw`. The cells
of `cw'` whose carrier is a cell of `E` form a subcomplex for the structure `cw'`, with the same
underlying set as `E`.

See more: standard textbooks -/
def restrict (h : IsSubdivision cw' cw)
    (E : @RelCWComplex.Subcomplex X _ univ ∅ (@instRelCWComplex X _ univ cw)) :
    @RelCWComplex.Subcomplex X _ univ ∅ (@instRelCWComplex X _ univ cw') :=
  @RelCWComplex.Subcomplex.mk X _ univ ∅ (@instRelCWComplex X _ univ cw') E.carrier
    (fun n => {i' | (carrier h ⟨n, i'⟩).2 ∈ E.I (carrier h ⟨n, i'⟩).1}) E.closed' <| by
    refine subset_antisymm (union_subset (empty_subset _) (iUnion₂_subset fun n i' x hx => ?_)) ?_
    · rw [← E.union']
      exact .inr (mem_iUnion₂.2
        ⟨_, ⟨_, i'.2⟩, image_ball_subset_subdivisionParent cw' cw h ⟨n, i'⟩ hx⟩)
    · intro x hx
      obtain ⟨n, i', hi'⟩ := exists_mem_image_ball cw' x
      exact .inr (mem_iUnion₂.2 ⟨n, ⟨i', mem_I_of_mem E
        (image_ball_subset_subdivisionParent cw' cw h ⟨n, i'⟩ hi') hx⟩, hi'⟩)

end Published2.CellularSubdivision
