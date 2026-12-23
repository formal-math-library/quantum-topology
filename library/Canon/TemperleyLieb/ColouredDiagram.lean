/-
Temperley–Lieb diagrams whose strings carry colours, and their composition with one loop value
for each colour.
-/
import Canon.TemperleyLieb.ColouredCompose
import Canon.Lemmas.TemperleyLieb.ColouredStack
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Finsupp.Defs

namespace TemperleyLiebB

variable {ι : Type*} {l m n p : ℕ}

/-- The diagrams with `m` bottom points and `n` top points that respect a colouring `col` of the
places of an edge: each string joins two points of one colour. -/
abbrev ColouredDiagram (col : ℕ → ι) (m n : ℕ) : Type :=
  {D : Diagram m n // D.IsColoured col}

namespace ColouredDiagram

/-- The identity diagram on `n` strands, which respects every colouring. -/
def id (col : ℕ → ι) (n : ℕ) : ColouredDiagram col n n :=
  ⟨Diagram.id n, Diagram.isColoured_id col n⟩

/-- The diagram obtained by stacking `b` on top of `a` and removing the closed loops; it
respects the colouring that `a` and `b` respect. -/
def comp {col : ℕ → ι} (a : ColouredDiagram col l m) (b : ColouredDiagram col m p) :
    ColouredDiagram col l p :=
  ⟨a.1.comp b.1, a.2.comp b.2⟩

end ColouredDiagram

/-- Composition of formal linear combinations of coloured diagrams with a loop value `w i` for
each colour `i`, as a bilinear map: on two diagrams `a`, `b` it is the diagram obtained by
stacking `b` on top of `a`, with each closed loop of colour `i` replaced by a factor `w i`. -/
noncomputable def colouredCompose [Fintype ι] [DecidableEq ι] {K : Type*} [CommRing K]
    (col : ℕ → ι) (w : ι → K) :
    (ColouredDiagram col l m →₀ K) →ₗ[K] (ColouredDiagram col m p →₀ K) →ₗ[K]
      (ColouredDiagram col l p →₀ K) :=
  Finsupp.lift _ K _ fun a => Finsupp.lift _ K _ fun b =>
    Finsupp.single (a.comp b) (∏ i, w i ^ a.1.colouredLoops col i b.1)

end TemperleyLiebB
