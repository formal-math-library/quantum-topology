import Canon.Other.Proofs.Category.FiniteLengthComplex.Tensor
import Canon.Other.Proofs.Knot.Tangle.PlanarArcDiagram
import Canon.Other.Proofs.LinkHomology.BarNatan.DottedAction
import Canon.Other.Proofs.LinkHomology.BarNatan.GradedBracket
import Canon.Other.Proofs.LinkHomology.BarNatan.Kob

/-!
# Complexes of dotted cobordisms

`Kob` with dotted cobordisms in place of cobordisms, and its graded form: the complexes of finite
length, the operations of planar arc diagrams on them and the brackets of tangle diagrams.

## Main definitions

* `Canon.BarNatan.toDottedComplex`: complexes read among dotted cobordisms;
* `Canon.BarNatan.dottedKobBracket`, `Canon.BarNatan.gradedKobBracket`: the brackets;
* `Canon.PlanarArcDiagram.dottedKobOp`, `Canon.PlanarArcDiagram.gradedKobOp`: the operations.
-/

namespace Canon

open CategoryTheory

namespace BarNatan

variable (R : Type*) [CommRing R]

/-- A complex over the additive closure of `Cob³/l` read among dotted cobordisms, and likewise a
chain map.

-/
noncomputable abbrev toDottedComplex (n : ℕ) :
    CochainComplex (Mat_ (UndottedCob R n)) ℤ ⥤ CochainComplex (Mat_ (DottedCob R n)) ℤ :=
  (UndottedCob.toDotted R n).mapMat_.mapHomologicalComplex (ComplexShape.up ℤ)

/-- `Kob` with dotted cobordisms: complexes of finite length over the additive closure of
`Cob³•/l` with `n` boundary points.

-/
abbrev DottedKob (n : ℕ) : Type _ :=
  FiniteLengthComplex (DottedCob R n)

/-- The morphisms of `DottedKob R n` are the chain maps of dotted cobordisms. -/
noncomputable instance DottedKob.category (n : ℕ) : Category (DottedKob R n) :=
  inferInstance

/-- The chain maps of dotted cobordisms are added height by height. -/
noncomputable instance DottedKob.preadditive (n : ℕ) : Preadditive (DottedKob R n) :=
  inferInstance

/-- The graded `Kob` of dotted cobordisms: complexes of finite length of formal sums of shifted
smoothings, with differentials and chain maps of degree zero, a dot counting `-2`.



-/
abbrev GradedDottedKob (n : ℕ) : Type _ :=
  FiniteLengthComplex (GradedDottedCob R n)

/-- The bracket of a planar tangle diagram read among dotted cobordisms, as a member of the
dotted `Kob`.

-/
noncomputable def dottedKobBracket {b : ℕ} (D : VirtualTangleDiagram b) (hD : D.IsPlanar) :
    DottedKob R b :=
  ⟨(toDottedComplex R b).obj (D.bracket R hD), (kobBracket R D hD).property⟩

/-- Bar-Natan's `Kh` of a planar tangle diagram among dotted cobordisms, as a member of the graded
`Kob` of dotted cobordisms: the bracket read among dotted cobordisms, with the column of degree
`r` shifted by `r + n₊ - n₋`.



-/
noncomputable def gradedKobBracket {b : ℕ} (D : VirtualTangleDiagram b) (hD : D.IsPlanar) :
    GradedDottedKob R b :=
  ⟨D.gradedBracket R hD, (kobBracket R D hD).property⟩

end BarNatan

namespace PlanarArcDiagram

open BarNatan

variable {R : Type*} [CommRing R] {d : ℕ} {k : Fin d → ℕ} {l : ℕ}

/-- The operation of a planar arc diagram on complexes of dotted cobordisms: their tensor product
along its action on dotted cobordisms.



-/
noncomputable def dottedKobOp (D : PlanarArcDiagram k l)
    (K : ∀ i, FiniteLengthComplex (DottedCob R (k i))) : FiniteLengthComplex (DottedCob R l) :=
  FiniteLengthComplex.tensor (D.toArcCode.dottedFunctor R) K

/-- The operation of a planar arc diagram on graded complexes of dotted cobordisms: their tensor
product along its action, in which the shifts add up.



-/
noncomputable def gradedKobOp (D : PlanarArcDiagram k l)
    (K : ∀ i, FiniteLengthComplex (GradedDottedCob R (k i))) :
    FiniteLengthComplex (GradedDottedCob R l) :=
  FiniteLengthComplex.tensor (D.toArcCode.gradedDottedFunctor R) K

end PlanarArcDiagram

end Canon
