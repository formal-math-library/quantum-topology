import Canon.Lemmas.Jacobi.ProductLaws
import Canon.Lemmas.Jacobi.StackLaws
import Canon.RingTheory.GradedCompletion

/-!
# Open Jacobi diagrams with coloured legs, and their series

An open Jacobi diagram is a uni-trivalent graph without skeleton in which every component has a
leg. When the legs carry colours, the diagrams modulo the relations AS and IHX form a commutative
algebra under disjoint union, graded by the degree; the series of diagrams are the elements of its
completion.

## Main definitions

* `Published2.OpenJacobi.ColouredSpace k C`: the algebra of open diagrams with colours in `C`.
* `Published2.OpenJacobi.ColouredSeries k C`: its completion for the degree.
-/

noncomputable section

namespace Published2.OpenJacobi

open Jacobi TangleSpace TangleDiagram

variable (k : Type*) [CommRing k] (C : Type)

/-- The **algebra of open Jacobi diagrams with legs coloured by `C`**. It is spanned by the classes
of finite uni-trivalent graphs in which every component has a leg, with a cyclic order at each
trivalent vertex and a colour in `C` on each leg. The relations are AS and IHX, and two diagrams are
the same when a bijection keeps edges, cyclic orders and colours. The product is the disjoint union,
and the unit is the empty diagram.

See more: chmutov-duzhin-kontsevich-integral p.3
See more: cdm-vassiliev-book p.157
Convention: any set of colours and any commutative ring; a diagram lists the legs of each colour, and the order in the list is forgotten. -/
def ColouredSpace : Type _ :=
  TangleSpace k fun _ : C => SiteKind.asterisk
deriving AddCommGroup, Module k

namespace ColouredSpace

variable {C}

/-- The class of a diagram with legs coloured by `C`. -/
def of (D : TangleDiagram C) : ColouredSpace k C :=
  TangleSpace.of k _ D

/-- The disjoint union, as a bilinear map. -/
private def union : ColouredSpace k C →ₗ[k] ColouredSpace k C →ₗ[k] ColouredSpace k C :=
  stack k _ fun _ => Or.inr rfl

private theorem empty_union (a : ColouredSpace k C) : union k (of k (empty C)) a = a :=
  stack_empty_left k _ _ a

private theorem union_comm (a b : ColouredSpace k C) : union k a b = union k b a := by
  refine LinearMap.congr_fun₂ (f := union k) (g := (union k).flip) ?_ a b
  refine hom_ext fun D => hom_ext fun E => ?_
  refine (stack_of_of k _ _ D E).trans (Eq.trans ?_ (stack_of_of k _ _ E D).symm)
  exact (of_iso ⟨Equiv.sumComm D.V E.V, Equiv.sumComm D.L E.L, Diagram.sum_comm D.graph E.graph,
    fun t => SameLegs.congr rfl (legs_sumComm (D.legs t) (E.legs t))
      (SameLegs.append_comm (by decide) _ _)⟩).symm

instance : CommRing (ColouredSpace k C) :=
  { (inferInstance : AddCommGroup (ColouredSpace k C)) with
    mul := fun a b => union k a b
    one := of k (empty C)
    left_distrib := fun a b c => map_add (union k a) b c
    right_distrib := fun a b c => LinearMap.map_add₂ (union k) a b c
    zero_mul := fun a => LinearMap.map_zero₂ (union k) a
    mul_zero := fun a => map_zero (union k a)
    mul_assoc := fun a b c => stack_assoc k _ _ a b c
    one_mul := empty_union k
    mul_one := fun a => (union_comm k a _).trans (empty_union k a)
    mul_comm := fun a b => union_comm k a b }

instance : Algebra k (ColouredSpace k C) :=
  Algebra.ofModule (fun r a b => LinearMap.map_smul₂ (union k) r a b)
    fun r a b => map_smul (union k a) r b

variable (C)

/-- The combinations of diagrams of degree `d`, half the number of vertices. -/
def degreePart (d : ℕ) : Submodule k (ColouredSpace k C) :=
  TangleSpace.degreePart k _ d

private theorem of_empty_mem_degreePart : of k (empty C) ∈ degreePart k C 0 :=
  TangleSpace.of_empty_mem_degreePart k _

instance : SetLike.GradedMonoid (degreePart k C) where
  one_mem := of_empty_mem_degreePart k C
  mul_mem := fun _ _ _ _ ha hb => stack_mem_degreePart k _ _ ha hb

end ColouredSpace

/-- The **algebra of series of open Jacobi diagrams with legs coloured by `C`**: the completion of
the algebra `Published2.OpenJacobi.ColouredSpace k C` for the degree, half the number of vertices.
An element is a formal sum with one term in each degree, a combination of diagrams of that degree,
and the product is the disjoint union, extended to the series.

See more: chm-functorial-lmo-invariant p.15
See more: ohtsuki-problems-invariants p.65
Convention: the second source has one colour and rational coefficients; here any set of colours and any commutative ring. A series is the power series `∑ a_d T ^ d` over the algebra of diagrams, with `a_d` of degree `d`. -/
abbrev ColouredSeries : Subalgebra k (PowerSeries (ColouredSpace k C)) :=
  GradedCompletion (ColouredSpace.degreePart k C)

end Published2.OpenJacobi

end
