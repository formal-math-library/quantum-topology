/-
Tests of `Published3.forgetOrientation`.
-/
import Canon.Published3.BarNatan.ForgetOrientation
import Canon.BarNatan.OrientedPlanarArcDiagram.Sanity
import Canon.Lemmas.Links3.TwoClosedArcs

namespace Published3

open BarNatan

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ss : ι → List Bool} {s : List Bool}

/-- Of two closed arcs in a disk the directions are forgotten, but not whether one of them lies
inside the other. -/
theorem forgetOrientation_twoClosedArcs_eq_iff (nested nested' a b a' b' : Bool) :
    forgetOrientation (.mk (.twoClosedArcs nested a b)) =
      forgetOrientation (.mk (.twoClosedArcs nested' a' b')) ↔ nested = nested' := by
  constructor
  · intro h
    cases nested <;> cases nested'
    · rfl
    · exact absurd h PlanarArcCode.mk_twoClosedArcs_ne
    · exact absurd h.symm PlanarArcCode.mk_twoClosedArcs_ne
    · rfl
  · rintro rfl
    rfl

/-- The two directions of a closed arc in a disk give two oriented diagrams with one underlying
diagram. -/
theorem forgetOrientation_circle (ss : Fin 0 → List Bool) :
    forgetOrientation (.mk (OrientedPlanarArcDiagramSanity.circle ss true)) =
        forgetOrientation (.mk (OrientedPlanarArcDiagramSanity.circle ss false)) ∧
      OrientedPlanarArcDiagram.mk (OrientedPlanarArcDiagramSanity.circle ss true) ≠
        OrientedPlanarArcDiagram.mk (OrientedPlanarArcDiagramSanity.circle ss false) :=
  ⟨rfl, OrientedPlanarArcDiagramSanity.ne_circle ss⟩

/-- An oriented diagram without closed arcs is known from its underlying diagram, since the strings
give the directions of the other arcs. -/
theorem eq_of_forgetOrientation_eq {D D' : OrientedPlanarArcDiagram ι ss s}
    (h0 : (forgetOrientation D).toArcDiagram.loops = 0)
    (h : forgetOrientation D = forgetOrientation D') : D = D' :=
  OrientedPlanarArcDiagramSanity.eq_of_toPlanarArcDiagram_eq h0 h

/-- The diagrams that underlie oriented ones are those whose arcs between marked points can be
directed as the strings say. -/
theorem exists_forgetOrientation_eq_iff
    (E : PlanarArcDiagram ι (fun i => (ss i).length) s.length) :
    (∃ D : OrientedPlanarArcDiagram ι ss s, forgetOrientation D = E) ↔
      E.toArcDiagram.IsOrientedBy ss s := by
  constructor
  · rintro ⟨D, rfl⟩
    exact D.oriented
  · intro h
    obtain ⟨e, rfl⟩ := Quot.exists_rep E
    exact ⟨.mk (.mk e (fun l => (e.sides l).out.1) (fun l => (e.sides l).out_fst_mem) h), rfl⟩

/-- Placing diagrams into the holes of a diagram is compatible with forgetting the directions. -/
theorem isSubst_forgetOrientation {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    {ts : ∀ i, κ i → List Bool} {ι' : Type} [Fintype ι'] [DecidableEq ι']
    {D : OrientedPlanarArcDiagram ι ss s} {E : ∀ i, OrientedPlanarArcDiagram (κ i) (ts i) (ss i)}
    {τ : (Σ i, κ i) ≃ ι'}
    {F : OrientedPlanarArcDiagram ι' (fun c => ts (τ.symm c).1 (τ.symm c).2) s}
    (h : D.IsSubst E τ F) :
    (forgetOrientation D).IsSubst (fun i => forgetOrientation (E i)) τ (forgetOrientation F) :=
  h.toPlanarArcDiagram_isSubst

end Published3
