import Canon.Other.Proofs.Category.FiniteLengthComplex
import Canon.Other.Proofs.LinkHomology.BarNatan.TangleBracket

/-!
# Bar-Natan's complexes with a given number of boundary points

`Kob(k)` is the category of complexes of finite length over the additive closure of `Cob³/l`
with `k` boundary points. Complexes are compared up to isomorphism in it or up to homotopy
equivalence (`CategoryTheory.FiniteLengthComplex.IsHomotopyEquivalent`), the second being
isomorphism in `Kob/h(k)`; the bracket of a tangle diagram lies among them.
-/

namespace Canon.BarNatan

open CategoryTheory

variable (R : Type*) [CommRing R]

/-- The category `Kob(k)`: the cochain complexes of finite length over the additive closure of
`Cob³/l` with `k` boundary points, with all maps of complexes between them.



-/
abbrev Kob (k : ℕ) : Type _ :=
  FiniteLengthComplex (UndottedCob R k)

/-- The bracket of a planar tangle diagram as a member of `Kob`.



-/
noncomputable def kobBracket {b : ℕ} (D : VirtualTangleDiagram b) (hD : D.IsPlanar) : Kob R b :=
  ⟨D.bracket R hD, Finite.of_equiv (Finset (Fin D.numCrossings))
    (Equiv.sigmaFiberEquiv fun B : Finset (Fin D.numCrossings) =>
      (B.card : ℤ) - D.numNegative).symm⟩

end Canon.BarNatan
