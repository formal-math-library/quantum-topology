/-
The grading of the rational functions on the space of decorated local systems by the holes.
-/
import Canon.Lemmas.Links2.HoleGrading.Independence

/-!
# The grading by the holes

A twisted decorated `SL₂`-local system on a surface has a vector at every hole.  These vectors can
be multiplied by numbers, so a torus acts on the space of decorated local systems, with one factor
for every hole.  A rational function that is multiplied by a character of the torus is homogeneous,
and its degree consists of one integer for every hole.  In the coordinates of a trivalent ribbon
graph every monomial is homogeneous.

## Main definitions

* `Published2.HoleGrading.rescale Γ c`: the action of the torus on the rational functions.
* `Published2.HoleGrading.IsHomogeneous Γ D f`: the function `f` is homogeneous of degree `D`.
* `Published2.HoleGrading.monomialDegree Γ m`: the degree of a Laurent monomial.
-/

namespace Published2.HoleGrading

open FockGoncharov

variable {E : Type*} [Fintype E] [DecidableEq E] (Γ : TrivalentRibbonGraph E)

/-- The **rescaling of the decorations** by the numbers `c p`, one for every hole `p`: the vector
at `p` is multiplied by `c p`.  It is read on the field of rational functions in the coordinates of
the trivalent ribbon graph `Γ`.  The coordinate of an edge is multiplied by the numbers of the two
holes on its sides.

See more: gsv-cluster-algebras-weil p.12
Convention: the numbers are rational, and may be negative; the action is on functions. -/
noncomputable def rescale (c : Γ.Hole → ℚˣ) :
    FractionRing (MvPolynomial E ℤ) →+* FractionRing (MvPolynomial E ℤ) :=
  IsFractionRing.lift (A := MvPolynomial E ℤ) (g := (MvPolynomial.aeval fun e =>
      ((c (Γ.hole (e, false)) * c (Γ.hole (e, true)) : ℚˣ) : ℚ) * coord e).toRingHom)
    (algebraicIndependent_mul_coord fun e => c (Γ.hole (e, false)) * c (Γ.hole (e, true)))

/-- A rational function `f` on the space of decorated local systems is **homogeneous** of degree
`D`, where `D` has one integer `D p` for every hole `p`, if every rescaling of the decorations by
numbers `c p` multiplies `f` by the product of the powers `c p ^ D p`.

See more: standard textbooks -/
def IsHomogeneous (D : Γ.Hole → ℤ) (f : FractionRing (MvPolynomial E ℤ)) : Prop :=
  ∀ c, rescale Γ c f = ((∏ p, c p ^ D p : ℚˣ) : ℚ) * f

/-- The **degree of the Laurent monomial** `∏ A_e ^ m e` in the coordinates of the edges: at a hole,
it is the sum of the exponents over the face path that runs around the hole.  An edge with the hole
on both sides counts twice.

See more: standard textbooks -/
def monomialDegree (m : E → ℤ) (p : Γ.Hole) : ℤ :=
  ∑ d : E × Bool with Γ.hole d = p, m d.1

end Published2.HoleGrading
