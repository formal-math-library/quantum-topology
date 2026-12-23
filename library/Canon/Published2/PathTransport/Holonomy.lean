/-
The holonomy representation of a path transport.
-/
import Canon.Topology.PathTransport
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# The holonomy representation

The parallel transport of a flat connection along a loop depends on the class of the loop in the
fundamental group alone, and the loops at a point give a homomorphism to the structure group, the
holonomy or monodromy representation.

## Main definition

* `Published2.PathTransport.holonomy τ x`: the holonomy representation of the path transport `τ`
  at the point `x`.
-/

universe u v

namespace Published2.PathTransport

variable {X : Type u} [TopologicalSpace X] {G : Type v} [Group G]

/-- The **holonomy representation**, or monodromy representation, of a flat connection, given as a
path transport `τ`, at the point `x`: the homomorphism from the fundamental group at `x` to `G`
that sends the class of a loop to the transport of the loop.

See more: standard textbooks
Convention: the product of the fundamental group is concatenation of loops, the first factor being run through first; this is the opposite of Mathlib's fundamental group. -/
noncomputable def holonomy (τ : PathTransport X G) (x : X) : (FundamentalGroup X x)ᵐᵒᵖ →* G :=
  MonoidHom.mk' (fun γ => Quotient.lift (fun p : Path x x => τ.toFun p)
    (fun _ _ h => τ.map_homotopic h) γ.unop) fun γ γ' => by
      obtain ⟨⟨p⟩⟩ := γ
      obtain ⟨⟨p'⟩⟩ := γ'
      exact τ.map_trans p p'

end Published2.PathTransport
