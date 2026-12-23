/-
The object of the simplicial set of locally presentable linear categories that a category is.
-/
import Canon.PrTensor.OperadCells

/-!
# Objects of the ∞-operad of locally presentable linear categories

The simplicial set `PrTensor.PrOp k` has the finite families of locally presentable `k`-linear
categories as its vertices.

* `PrTensor.PrOp.pt C`: the vertex that a category `C` is, the family with the one member `C`.
-/

universe w

open CategoryTheory Simplicial Opposite

namespace PrTensor

namespace PrOp

/-- The object of `PrOp k` that a locally presentable `k`-linear category `C` is: the vertex
given by the family whose one member is `C`.  It lies over the pointed set `⟨1⟩`, and the
vertices of `PrOp k` over `⟨1⟩` are the vertices of this form.

See more: standard textbooks
Convention: a category is seen in `PrOp k` as the family with that one member, a vertex of the fibre of `PrOp.proj k` over the pointed set `⟨1⟩`. -/
noncomputable def pt {k : Type w} [CommRing k] (C : Pr.{w, w, w+1} k) : (PrOp.{w} k) _⦋0⦌ :=
  vertex (Fam.single C)

end PrOp

end PrTensor
