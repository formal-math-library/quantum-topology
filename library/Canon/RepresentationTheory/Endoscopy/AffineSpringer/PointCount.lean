import Canon.RepresentationTheory.Endoscopy.Kappa
import Canon.RepresentationTheory.Endoscopy.AffineSpringer
import Canon.RepresentationTheory.Endoscopy.AffineSpringer.Local
import Canon.AlgebraicGeometry.AffineGrassmannian.Basic
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.Data.Set.Card
import Mathlib.RingTheory.FractionalIdeal.Operations

noncomputable section

universe u

open AlgebraicGeometry nonZeroDivisors

namespace AlgebraicGeometry

variable (k : Type*) [CommRing k] (H : Type*) [CommRing H] [HopfAlgebra k H]
  (R : Type*) [CommRing R] [Algebra k R]

/-- The quotient `Z_γ = X_γ/Λ` of the affine Springer fibre `X_γ = M_v(γ)` by a subgroup `Λ` (the
source's `Z_θ`, acting freely) of the centraliser `T(F̄_v) = I_γ(F̄_v)` of `γ`: the geometric
counterpart of the orbital integral over `T\G`.
See more: clay-harmonic-analysis-trace-formula, §9.3, unnumbered.
Catalogue: nt-con-the-quotient-scheme-z-x-z. -/
abbrev affineSpringerQuotient (γ : HopfAlgebra.lieAlgebra k H (LaurentSeries R))
    (Λ : Subgroup (loopCentralizer k H R γ)) : Type _ :=
  MulAction.orbitRel.Quotient Λ (affineSpringerFiber k H R γ)

end AlgebraicGeometry

namespace MulAction

variable {Λ X : Type*} [Group Λ] [MulAction Λ X]

/-- The rational points of the quotient `X/Λ` for a twisting `σ : X → X` (`A ↦ A^⊥`): the classes
of the `x` with `σ x = λ • x` for some `λ ∈ Λ` (lattices self-dual modulo the action,
`A^⊥ = λA`). For the endoscopic group `H` this is `Z_γ^{H,st}`.
See more: clay-harmonic-analysis-trace-formula, §9.3, unnumbered.
Catalogue: nt-con-geometric-point-counting-counterparts-of-g-h-and-st-h. -/
def twistedRationalPoints (σ : X → X) : Set (orbitRel.Quotient Λ X) :=
  {z | ∃ x : X, ∃ l : Λ, (Quotient.mk'' x : orbitRel.Quotient Λ X) = z ∧ σ x = l • x}

/-- The sign part `Z_γ^ε = {A | A^⊥ = λA, κ(λ) = ε}` (`ε = ±1`) of the rational points of the
quotient, for `κ : Λ →* ℤˣ` the pull-back of the order-two endoscopic character:
`Z_γ^+` is `ε = 1`, `Z_γ^-` is `ε = -1`.
See more: clay-harmonic-analysis-trace-formula, §9.3, unnumbered.
Catalogue: nt-con-the-partition-z-by-the-sign-of. -/
def kappaSignPart (σ : X → X) (κ : Λ →* ℤˣ) (ε : ℤˣ) : Set (orbitRel.Quotient Λ X) :=
  {z | ∃ x : X, ∃ l : Λ, (Quotient.mk'' x : orbitRel.Quotient Λ X) = z ∧ σ x = l • x ∧ κ l = ε}

/-- The geometric counterpart `#Z_γ^+ − #Z_γ^-` of the `κ`-orbital integral `Λ_{G,H}(γ)`.
See more: clay-harmonic-analysis-trace-formula, §9.3, unnumbered.
Catalogue: nt-con-geometric-point-counting-counterparts-of-g-h-and-st-h. -/
def kappaPointCount (σ : X → X) (κ : Λ →* ℤˣ) : ℤ :=
  ((kappaSignPart σ κ 1).ncard : ℤ) - (kappaSignPart σ κ (-1)).ncard

/-- The geometric counterpart `#Z_γ^{H,st}` of the stable orbital integral `Λ^st_H(γ)`: the number
of rational points of the quotient built from the endoscopic group `H`.
See more: clay-harmonic-analysis-trace-formula, §9.3, unnumbered.
Catalogue: nt-con-geometric-point-counting-counterparts-of-g-h-and-st-h. -/
def stablePointCount (σ : X → X) : ℕ :=
  (twistedRationalPoints (Λ := Λ) σ).ncard

end MulAction

namespace AlgebraicGeometry.AffineSpace

/-- The number `#𝔸^n(k)` of `k`-points of the affine space `𝔸(n; Spec k)` over `Spec k` (morphisms
`Spec k ⟶ 𝔸(n; Spec k)` over `Spec k`); for `k = F_q` and `#n = d` it is the factor `q^d`.
See more: clay-harmonic-analysis-trace-formula, §9.3, unnumbered.
Catalogue: nt-con-the-factor-q-d-as-the-point-count-of-an-affine-space. -/
def rationalPointCount (n : Type u) (k : Type u) [Field k] : ℕ :=
  Nat.card {f : Spec (CommRingCat.of k) ⟶ 𝔸(n; Spec (CommRingCat.of k)) //
    f.IsOver (Spec (CommRingCat.of k))}

end AlgebraicGeometry.AffineSpace

namespace FractionalIdeal

variable (A E : Type*) [CommRing A] [CommRing E] [Algebra A E] [IsLocalization A⁰ E]

/-- `x ↦ x·A`, the principal fractional ideal, as a monoid map `E →* FractionalIdeal A⁰ E`.
See more: clay-harmonic-analysis-trace-formula, §9.4, unnumbered.
Catalogue: nt-con-compactified-jacobian. -/
def spanSingletonHom : E →* FractionalIdeal A⁰ E where
  toFun := spanSingleton A⁰
  map_one' := spanSingleton_one
  map_mul' x y := (spanSingleton_mul_spanSingleton x y).symm

/-- The local compactified Jacobian of the singularity `A = O_F[γ]`, with total ring of fractions
`E = F[γ]`, modulo `Λ ≤ Eˣ`: the classes of the finitely generated fractional ideals `I ⊆ E` of
`A` spanning `E` (rank-one torsion-free `A`-modules; `I` contains a unit of `E`) modulo
`I ↦ λI`, `λ ∈ Λ`. This is Laumon's local model only, not the compactified Jacobian `Jac̄(C)` of
the singular curve `C` (rank-one torsion-free sheaves on `C`), which is not defined here.
See more: clay-harmonic-analysis-trace-formula, §9.4, unnumbered.
Catalogue: nt-con-compactified-jacobian. -/
def localCompactifiedJacobian (Λ : Subgroup Eˣ) :
    Set (MulAction.orbitRel.Quotient (Λ.map (Units.map (spanSingletonHom A E)))
      (FractionalIdeal A⁰ E)) :=
  Quotient.mk'' '' {I | (I : Submodule A E).FG ∧ ∃ u : Eˣ, (u : E) ∈ I}

end FractionalIdeal
