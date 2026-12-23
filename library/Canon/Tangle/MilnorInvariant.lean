/-
Milnor's μ-invariants of string links.
-/
import Canon.Tangle.Longitude
import Canon.GroupTheory.MagnusExpansion
import Mathlib.LinearAlgebra.FreeAlgebra

/-!
# Milnor's invariants of string links

Modulo every term of the lower central series, the zero-framed longitude of each string of a
string link is a word in the meridians of the face where the strings start.  The coefficients of
the Magnus expansion of such words are Milnor's invariants of the string link.  Unlike those of
links they do not depend on choices; this rests on the theorem of Stallings on lower central
series, so the invariant is given here as a relation between a string link, a sequence of indices
and an integer.

## Main definitions

* `TangleB.IsStringLink.IsMilnorInvariant`: the integer `μ` is a value of Milnor's invariant
  `μ(i₁ ⋯ i_r j)` of a string link.
-/

namespace TangleB

namespace IsStringLink

variable {n : ℕ} {p : Fin n → ℝ} {L : TangleB n 0}

/-- Milnor's invariant `μ_L(i₁ ⋯ i_r j)` of a string link `L`, of length `r + 1`, as a relation:
for the non-empty list `I = [i₁, …, i_r]`, `hL.IsMilnorInvariant I j μ` says that some word `w` in
the meridians that represents the zero-framed longitude of the `j`-th string modulo `Γ_q` of the
group of `L`, for some `q > r`, has the Magnus expansion `x_i ↦ 1 + X_i` with coefficient `μ` at
the monomial `X_{i₁} ⋯ X_{i_r}`, the letters being read in this order.  That every string link
has exactly one value is a theorem, which uses Stallings' isomorphisms.

See more: meilhan-linking-number-milnor p.9
Convention: strings are numbered from 0 and end over points of a line; meridians are taken in the face where the strings start (`TangleB.IsStringLink.meridianHom`); `Γ_q` is Mathlib's `lowerCentralSeries (q - 1)`, so `w` is a word modulo `Γ_(k+1)` with `r ≤ k`; the indices may repeat; no value for `r = 0`. -/
def IsMilnorInvariant (hL : L.IsStringLink p) (I : List (Fin n)) (j : Fin n) (μ : ℤ) : Prop :=
  I ≠ [] ∧ ∃ (k : ℕ) (w : FreeGroup (Fin n)), I.length ≤ k ∧
    hL.IsZeroFramedLongitudeWord k j w ∧
      (FreeAlgebra.basisFreeMonoid ℤ (Fin n)).repr
        (GradedCompletion.component (FreeAlgebra.gradedPart ℤ (Fin n)) I.length
          (FreeGroup.magnus ℤ (Fin n) w : GradedCompletion (FreeAlgebra.gradedPart ℤ (Fin n))))
        (FreeMonoid.ofList I) = μ

end IsStringLink

end TangleB
