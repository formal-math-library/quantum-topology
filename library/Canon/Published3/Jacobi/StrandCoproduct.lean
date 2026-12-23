import Canon.Jacobi.StrandAlgebra
import Canon.Lemmas.Jacobi.Forest.SplitSumStack
import Canon.Published3.Jacobi.TangleCoproduct
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# The coproduct of the algebra of Jacobi diagrams on strands

Jacobi diagrams on a family of strands, such as the skeleton of a string link, can be stacked, and
their space is an algebra. A set of connected components of a stack of two diagrams consists of a
set of components of the first and one of the second, so that the coproduct is multiplicative. It
makes the algebra of diagrams on strands a bialgebra.

## Main definitions

* `Published3.strandCoproduct k S`: the coproduct as a homomorphism of algebras.
-/

noncomputable section

namespace Published3

open Jacobi TensorProduct TangleSpace

variable (k : Type*) [CommRing k] (S : Type)

/-- On strands the coproduct of a product is the product of the coproducts. -/
theorem tangleCoproduct_mul (x y : TangleSpace k (fun _ : S => SiteKind.interval)) :
    tangleCoproduct k _ (fun _ => by decide) (x * y) =
      tangleCoproduct k _ (fun _ => by decide) x * tangleCoproduct k _ (fun _ => by decide) y := by
  have hmul : ∀ D E : TangleDiagram S, of k (fun _ : S => SiteKind.interval) D * of k _ E =
      of k _ (D.stack E) := stack_of_of k _ _
  induction x using TangleSpace.induction_on with
  | h0 => rw [zero_mul, map_zero, zero_mul]
  | hadd a b ha hb => rw [add_mul, map_add, map_add, ha, hb, add_mul]
  | hsmul r a ha => rw [smul_mul_assoc, map_smul, map_smul, ha, smul_mul_assoc]
  | hof D =>
    induction y using TangleSpace.induction_on with
    | h0 => rw [mul_zero, map_zero, mul_zero]
    | hadd a b ha hb => rw [mul_add, map_add, map_add, ha, hb, mul_add]
    | hsmul r a ha => rw [mul_smul_comm, map_smul, map_smul, ha, mul_smul_comm]
    | hof E =>
      rw [hmul, tangleCoproduct, splitMap_of, splitMap_of, splitMap_of,
        TangleDiagram.splitSum_stack]
      unfold TangleDiagram.splitSum
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => ?_
      by_cases hc : D.IsNodeColoring c
      · by_cases he : E.IsNodeColoring e
        · rw [dif_pos ⟨hc, he⟩, dif_pos hc, dif_pos he]
          simp only [TensorProduct.mk_apply, Algebra.TensorProduct.tmul_mul_tmul, hmul]
        · rw [dif_neg fun h => he h.2, dif_neg he, mul_zero]
      · rw [dif_neg fun h => hc h.1, dif_neg hc, zero_mul]

/-- The **coproduct of the algebra of Jacobi diagrams on strands**, as a homomorphism of algebras
from this algebra to its tensor square. The strands are indexed by `S`, and the product of the
algebra is the stacking of diagrams. The class of a diagram goes to the sum, over all sets of
connected components of its graph without the strands, of the class of the diagram with these
components tensor the class of the diagram with the other components (`tangleCoproduct`). That this
map is multiplicative is the compatibility of the product and the coproduct, which makes the algebra
a bialgebra.

Convention: any commutative ring of scalars and any set of strands, where the source has the rationals and `q` strands.

See more: nosaka-milnor-orr-invariants p.6
See more: cdm-vassiliev-book p.158 -/
def strandCoproduct : TangleSpace k (fun _ : S => SiteKind.interval) →ₐ[k]
    TangleSpace k (fun _ : S => SiteKind.interval) ⊗[k]
      TangleSpace k (fun _ : S => SiteKind.interval) :=
  AlgHom.ofLinearMap (tangleCoproduct k _ fun _ => by decide)
    ((splitMap_of _ _ _).trans (TangleDiagram.splitSum_empty _)) (tangleCoproduct_mul k S)

end Published3
