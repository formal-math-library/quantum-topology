/-
The sum over all liftings of a Jacobi diagram to the components over its skeleton.
-/
import Canon.Jacobi.TangleSpace

/-!
# Liftings of a Jacobi diagram

Some components of a new skeleton lie over components of the skeleton of a Jacobi diagram, as when
each component is replaced by parallel copies. A lifting moves each leg of the diagram to a
component over its own.

## Main definitions

* `Published2.JacobiCabling.lifting D f g h`: the diagram in which the leg `l` of `D` has moved to
  the component `g l`.
* `Published2.JacobiCabling.liftSum R ν f D`: the sum of all these diagrams.
-/

noncomputable section

namespace Published2.JacobiCabling

open Jacobi

variable {S T : Type} [DecidableEq T]

/-- The legs of a Jacobi diagram `D` on the component under the component `t`, in their order; none
when `t` lies over no component. -/
def legsUnder (D : TangleDiagram S) (f : T → Option S) (t : T) : List D.L :=
  (f t).elim [] D.legs

/-- The lifting of a Jacobi diagram `D` along a partial map `f` from the components `T` to the
components `S` of its skeleton, for a choice `g` of a component over its own for every leg: the same
graph, the leg `l` being moved to the component `g l`, where the legs keep the order in which they
were.

See more: cdm-vassiliev-book p.273
See more: le-murakami-ohtsuki p.5 -/
def lifting (D : TangleDiagram S) (f : T → Option S) (g : D.L → T)
    (hg : ∀ l, l ∈ legsUnder D f (g l)) : TangleDiagram T where
  V := D.V
  L := D.L
  graph := D.graph
  legs t := (legsUnder D f t).filter fun l => g l = t
  legs_nodup t := by
    unfold legsUnder
    cases f t with
    | none => exact List.nodup_nil
    | some s => exact (D.legs_nodup s).filter _
  legs_disjoint t u htu l h₁ h₂ :=
    htu ((of_decide_eq_true (List.mem_filter.1 h₁).2).symm.trans
      (of_decide_eq_true (List.mem_filter.1 h₂).2))
  legs_cover l := ⟨g l, List.mem_filter.2 ⟨hg l, decide_eq_true rfl⟩⟩
  linked_leg := D.linked_leg

/-- The sum of the classes of all liftings of a Jacobi diagram `D` along a partial map `f` from the
components `T`, of the kinds `ν`, to the components `S` of its skeleton. It is zero when a leg of
`D` lies on a component with no component over it.

See more: cdm-vassiliev-book p.273
See more: le-murakami-ohtsuki p.5 -/
def liftSum (R : Type*) [CommRing R] [Fintype T] (ν : T → SiteKind) (f : T → Option S)
    (D : TangleDiagram S) : TangleSpace R ν :=
  ∑ g : {g : D.L → T // ∀ l, l ∈ legsUnder D f (g l)}, TangleSpace.of R ν (lifting D f g.1 g.2)

end Published2.JacobiCabling

end
