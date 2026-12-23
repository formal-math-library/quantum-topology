/-
Operations on Temperley–Lieb diagrams (identity, stacking, reflection, juxtaposition, generators)
and their linear extensions to formal combinations of diagrams with a loop value.
-/
import Canon.TemperleyLieb.Diagram
import Canon.Lemmas.TemperleyLieb.Valid
import Canon.Lemmas.TemperleyLieb.Ops
import Canon.Lemmas.TemperleyLieb.Generator
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Finsupp.Defs

namespace TemperleyLiebB

namespace Diagram

variable {l m n p m' n' : ℕ}

/-- The identity diagram on `n` strands: `n` vertical arcs. -/
def id (n : ℕ) : Diagram n n :=
  ⟨idPartner n, isDiagram_idPartner n⟩

/-- The diagram obtained by stacking `b` on top of `a` and removing the closed loops. -/
def comp (a : Diagram l m) (b : Diagram m p) : Diagram l p :=
  ⟨(stack a.1 b.1).1, a.2.stack b.2⟩

/-- The number of closed loops that appear when `b` is stacked on top of `a`. -/
def loops (a : Diagram l m) (b : Diagram m p) : ℕ :=
  (stack a.1 b.1).2

/-- The diagram reflected in a horizontal line. -/
def flip (a : Diagram m n) : Diagram n m :=
  ⟨flipPartner a.1, a.2.flipPartner⟩

/-- The diagram `b` placed to the right of the diagram `a`. -/
def tensor (a : Diagram m n) (b : Diagram m' n') : Diagram (m + m') (n + n') :=
  ⟨tensorPartner a.1 b.1, a.2.tensorPartner b.2⟩

/-- The diagram of the `i`-th generator on `n` strands, for `i + 1 < n`: an arc joining the bottom
points `i` and `i + 1`, an arc joining the top points `i` and `i + 1`, and vertical strands
elsewhere. -/
def cupCap (i : ℕ) (h : i + 1 < n) : Diagram n n :=
  ⟨cupCapPartner i h, isDiagram_cupCapPartner i h⟩

end Diagram

variable {k : Type*} [CommRing k] {l m n p m' n' : ℕ}

/-- Composition of formal linear combinations of diagrams with loop value `δ`, as a bilinear
map: on two diagrams `a`, `b` it is the diagram obtained by stacking `b` on top of `a`, with
each closed loop replaced by a factor `δ`.

See more: ridout-saint-aubin-temperley-lieb p.4
Convention: `compose δ x y` places `y` above `x`; the loop value `δ` is the source's `β`; the source has coefficients in `ℂ` and diagrams with the same number of points on both edges, and here the coefficients lie in any commutative ring and the numbers of points may differ. -/
noncomputable def compose (δ : k) :
    (Diagram l m →₀ k) →ₗ[k] (Diagram m p →₀ k) →ₗ[k] (Diagram l p →₀ k) :=
  Finsupp.lift _ k _ fun a => Finsupp.lift _ k _ fun b =>
    Finsupp.single (a.comp b) (δ ^ a.loops b)

/-- Reflection in a horizontal line, extended linearly to combinations of diagrams. -/
noncomputable def flipLin : (Diagram m n →₀ k) →ₗ[k] (Diagram n m →₀ k) :=
  Finsupp.lmapDomain k k Diagram.flip

/-- Juxtaposition (the tensor product of morphisms of the Temperley–Lieb category), extended
bilinearly to combinations of diagrams: on two diagrams it is their disjoint union, the second
placed to the right of the first.

See more: snyder-tingley-half-twist p.7
Convention: the points of the second argument come after those of the first, on the bottom and on the top. -/
noncomputable def tensorLin :
    (Diagram m n →₀ k) →ₗ[k] (Diagram m' n' →₀ k) →ₗ[k] (Diagram (m + m') (n + n') →₀ k) :=
  Finsupp.lift _ k _ fun a => Finsupp.lift _ k _ fun b => Finsupp.single (a.tensor b) 1

end TemperleyLiebB
