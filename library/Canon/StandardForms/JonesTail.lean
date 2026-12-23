/-
Computable functions of link diagrams.
-/
import Canon.Diagram.Code
import Mathlib.Computability.Partrec

/-!
# Computable functions of link diagrams

An effective statement about link diagrams says that some quantity can be computed from a diagram
and from further finite data.  A diagram is finite data: it is determined by the list of natural
numbers `Diagram.PD.codeList`.  A function of diagrams is computable when a recursive function
computes it from this list.

## Main definitions

* `StandardForms.JonesTail.IsComputableOnDiagrams f`: `f` is a computable function of a diagram
  and a further argument.
-/

namespace StandardForms.JonesTail

/-- A function `f` of a link diagram and a further argument is *computable*, or effectively
computable from the diagram: some recursive function of two arguments gives the value `f D a` when
it is fed the finite list of natural numbers that records `D` and the argument `a`.  The list holds
the number of crossings, the partner of each of their ends, the over bit of each crossing and one
entry for each component without crossings, so it determines the diagram.

See more: standard textbooks
Convention: computable is Turing computable (partial recursive and total), with no bound on time; the values on lists that record no diagram are free; a diagram is undirected, and the further argument and the value lie in types with a primitive recursive encoding. -/
def IsComputableOnDiagrams {α β : Type*} [Primcodable α] [Primcodable β]
    (f : Diagram.PD → α → β) : Prop :=
  ∃ g : List ℕ → α → β, Computable₂ g ∧ ∀ D a, g D.codeList a = f D a

end StandardForms.JonesTail
