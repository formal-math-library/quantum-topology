import Canon.Other.Proofs.LinkHomology.KhovanovRozansky.MarkedDiagram
import Canon.Other.Proofs.LinkHomology.KhovanovRozansky.PairMap

/-!
# The edges of the cube of resolutions of a marked diagram

A resolution is the set of its crossings with a wide edge. An edge of the cube changes one
crossing and carries `χ₀` or `χ₁` there, with a sign that makes the squares anticommute.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky.Marking

variable {b : ℕ} {D : VirtualTangleDiagram b} (μ : Marking D) (n : ℕ)

/-- The map at the crossing `c` into the resolution `s` from its neighbour: `χ₀` if `c` is wide in
`s` and `χ₁` otherwise. -/
def neighbourMap (s : Finset (Fin D.numCrossings)) (c : Fin D.numCrossings) :
    (Finset (Fin μ.numRows) → μ.Ring) →ₗ[μ.Ring] (Finset (Fin μ.numRows) → μ.Ring) :=
  PairMap.map c <|
    if c ∈ s then
      chiZero n (μ.cornerVariable c 0) (μ.cornerVariable c 1) (μ.cornerVariable c 2)
        (μ.cornerVariable c 3)
    else
      chiOne n (μ.cornerVariable c 0) (μ.cornerVariable c 1) (μ.cornerVariable c 2)
        (μ.cornerVariable c 3)

variable (D) in
/-- An edge of the cube ends at the resolution `s` at the crossing `c`: the arrows run from the
wide edge at a right-handed crossing and to it at a left-handed one. -/
abbrev EndsAt (s : Finset (Fin D.numCrossings)) (c : Fin D.numCrossings) : Prop :=
  c ∈ s ↔ D.isPositive c = false

variable (D) in
/-- The sign of the edge into `s` at the crossing `c`: `-1` to the number of wide edges at later
crossings. -/
def edgeSign (s : Finset (Fin D.numCrossings)) (c : Fin D.numCrossings) : ℤ :=
  ((-1 : ℤˣ) ^ (s.filter fun a => c < a).card : ℤˣ).val

end Canon.LinkHomology.KhovanovRozansky.Marking
