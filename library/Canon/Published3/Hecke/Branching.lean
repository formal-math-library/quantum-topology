/-
The branching rule for the seminormal representations of the Hecke algebras of type A.
-/
import Canon.Lemmas.Links3.Hecke.TableauRestriction
import Mathlib.LinearAlgebra.Finsupp.SumProd

/-!
# The branching rule for the Hecke algebras

The seminormal representation of a Young diagram with `n + 1` cells splits, as a representation of
the Hecke algebra on `n` strands, into the seminormal representations of the diagrams with one cell
less.

* `Published3.Hecke.branching`: the isomorphism.
-/

namespace Published3.Hecke

variable {n : ℕ} {ν : YoungDiagram}

/-- The isomorphism of the **branching rule** for the Hecke algebras: the linear isomorphism from
the span of the standard tableaux of a Young diagram `ν` with `n + 1` cells, the seminormal
representation of `ν`, to the product of the spans of the standard tableaux of the diagrams `μ` that
are left of `ν` when one cell is deleted.  It deletes the largest number of a tableau together with
its cell.  It commutes with the Hecke algebra on `n` strands, which acts on both sides.

Convention: given as a linear isomorphism, which commutes with the Hecke algebra on `n` strands; the direct sum of the source is a finite product; any field.

See more: crampe-d-andecy-fused-braids-centralisers p.31 -/
noncomputable def branching (k : Type*) [Field k] (hν : ν.card = n + 1) :
    (StandardYoungTableau ν →₀ k) ≃ₗ[k]
      ((μ : {μ : YoungDiagram // μ.card = n ∧ μ ≤ ν}) → StandardYoungTableau μ.1 →₀ k) :=
  have : Finite {μ : YoungDiagram // μ.card = n ∧ μ ≤ ν} := StandardTableau.finite_le ν
  have := Fintype.ofFinite {μ : YoungDiagram // μ.card = n ∧ μ ≤ ν}
  Finsupp.domLCongr (StandardTableau.restrictEquiv hν) ≪≫ₗ Finsupp.sigmaFinsuppLEquivPiFinsupp k

end Published3.Hecke
