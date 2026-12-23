import Canon.Other.Proofs.Knot.Tangle.BottomTangleClosure
import Canon.Other.Proofs.Lemmas.Knot.BottomTangleExamples
import Canon.Other.Proofs.Manifold.Surgery.Presentation
import Canon.Other.Proofs.QuantumInvariant.Hennings.BeadCalculus
import Canon.Other.Proofs.QuantumInvariant.Hennings.Integral
import Canon.Other.Proofs.QuantumInvariant.WRT.Manifold
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Invariants from the universal invariant of bottom tangles

A pair of full twist forms on a ribbon Hopf algebra gives a number for every algebraically split
presentation with unit framings; with all framings allowed a functional gives, after
normalisation, the Hennings invariant. Both invariants are relations between manifolds and
numbers: that a number exists and does not depend on the presentation are theorems.
-/

noncomputable section

open scoped TensorProduct

namespace Canon

section Powers

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] {R : H ⊗[k] H} {v : H}

/-- The product `φ₀(x₀) ⋯ φₙ₋₁(xₙ₋₁)` of functionals on a tensor power. -/
def tensorFunctional {n : ℕ} (φ : Fin n → H →ₗ[k] k) : (⨂[k] _ : Fin n, H) →ₗ[k] k :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra k (Fin n) k).compLinearMap φ)

/-- The power `r ^ m` of the ribbon element. -/
def ribbonPower (hv : IsRibbonElement R v) (m : ℤ) : H := ((hv.isUnit.unit ^ m : Hˣ) : H)

end Powers

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] {R : H ⊗[k] H} {v : H}

/-- The clasp: two arches at the bottom that link once. -/
def claspBottomTangle : BottomTangleDiagram 2 :=
  ⟨BottomTangleExamples.clasp, by decide, by decide⟩

/-- A pair of full twist forms `(T₊, T₋)`: functionals invariant under the adjoint action that
send the first factor of the universal invariant `c` of the clasp to a power of the ribbon
element: `(T_± ⊗ id)(c) = r ^ (±1)`, tested on the functionals on the second factor.
-/
def IsFullTwistForms (hv : IsRibbonElement R v) (Tp Tm : H →ₗ[k] k) : Prop :=
  IsAdInvariant Tp ∧ IsAdInvariant Tm ∧
    ∀ φ : H →ₗ[k] k,
      tensorFunctional ![Tp, φ] (universalInvariant hv claspBottomTangle) =
          φ (ribbonPower hv 1) ∧
        tensorFunctional ![Tm, φ] (universalInvariant hv claspBottomTangle) =
          φ (ribbonPower hv (-1))

/-- The number of a presentation with unit framings: `T₊` or `T₋`, as the framing says, on every
factor of the universal invariant. -/
def fullTwistValue (hv : IsRibbonElement R v) (Tp Tm : H →ₗ[k] k) {n : ℕ}
    (T : BottomTangleDiagram n) (ε : Fin n → ℤ) : k :=
  tensorFunctional (fun i => if ε i = 1 then Tp else Tm) (universalInvariant hv T)

/-- The number of a presentation with any framings `f`, for `p` positive and `q` negative
eigenvalues of the linking matrix:
`λ(r⁻¹) ^ (-p) λ(r) ^ (-q) (λ ⊗ ⋯ ⊗ λ)((r ^ (-f₀) ⊗ r ^ (-f₁) ⊗ ⋯) J_T)`. -/
def henningsTangleValue (hv : IsRibbonElement R v) (lam : H →ₗ[k] k) {n : ℕ}
    (T : BottomTangleDiagram n) (f : Fin n → ℤ) (p q : ℕ) : k :=
  lam (ribbonPower hv (-1)) ^ (-(p : ℤ)) * lam (ribbonPower hv 1) ^ (-(q : ℤ)) *
    tensorFunctional (fun _ => lam)
      (PiTensorProduct.map (fun i => LinearMap.mulLeft k (ribbonPower hv (-f i)))
        (universalInvariant hv T))

/-- The number of a presentation of the framed link `L`, for `σ₊`, `σ₋` the numbers of positive and
negative eigenvalues of its linking matrix. -/
def henningsPresentationValue (hv : IsRibbonElement R v) (lam : H →ₗ[k] k) {n : ℕ}
    (T : BottomTangleDiagram n) (f : Fin n → ℤ) (L : SpatialFramedLink) : k :=
  henningsTangleValue hv lam T f L.sigmaPos L.sigmaNeg

/-- `x` is the number of some algebraically split presentation of `M` with framings `±1`: some
such link gives the manifold by surgery, some bottom tangle with vanishing linking matrix presents
it, and `x` is the value of `T₊` or `T₋`, as the framings say, on its universal invariant. -/
def IsFullTwistPresentationValue (hv : IsRibbonElement R v) (Tp Tm : H →ₗ[k] k)
    (M : ClosedOrientedManifold 3) (x : k) : Prop :=
  ∃ (n : ℕ) (T : BottomTangleDiagram n) (ε : Fin n → ℤ) (L : SpatialFramedLink),
    T.IsFramedPresentation ε L ∧
      (∀ i j, i ≠ j → L.linkingMatrix i j = 0) ∧ M.IsPresentedBy L ∧
        x = fullTwistValue hv Tp Tm T ε

/-- `x` is the invariant `J_M` of `M` for full twist forms `T₊`, `T₋`: some algebraically split
presentation of `M` by a bottom tangle with framings `±1` has the value `x` when `T₊` or `T₋`, as
the framing says, is applied to every factor of its universal invariant.

-/
def IsFullTwistInvariant (hv : IsRibbonElement R v) (Tp Tm : H →ₗ[k] k)
    (M : ClosedOrientedManifold 3) (x : k) : Prop :=
  IsFullTwistForms hv Tp Tm ∧ IsFullTwistPresentationValue hv Tp Tm M x

/-- `z` is the number of some presentation of `M` by a bottom tangle with framings: a framed link
with framings `f` gives the manifold by surgery, a bottom tangle with closure of framing zero
presents it, and `z` is
`λ(r⁻¹) ^ (-σ₊) λ(r) ^ (-σ₋) (λ ⊗ ⋯ ⊗ λ)((r ^ (-f₀) ⊗ r ^ (-f₁) ⊗ ⋯) J_T)`. -/
def IsHenningsTanglePresentationValue (hv : IsRibbonElement R v) (lam : H →ₗ[k] k)
    (M : ClosedOrientedManifold 3) (z : k) : Prop :=
  ∃ (n : ℕ) (T : BottomTangleDiagram n) (f : Fin n → ℤ) (L : SpatialFramedLink),
    (∃ L₀ : SpatialFramedLink, L₀.IsZeroFramed ∧
        (T.framedClosure 0).linkDiagram.toUnorientedDiagram.RepresentsFramed L₀) ∧
      (T.framedClosure f).linkDiagram.toUnorientedDiagram.RepresentsFramed L ∧
      M.IsPresentedBy L ∧
      z = henningsPresentationValue hv lam T f L

/-- `z` is the Hennings invariant `τ_H` of `M` by bottom tangles: `λ` is an ad-invariant left
integral with `λ(r)` and `λ(r⁻¹)` invertible and some presentation of `M` by a bottom tangle with
framings has the normalised number `z`. It is the bottom-tangle counterpart of `IsHenningsValue`,
which evaluates closed diagrams with the same functional.

-/
def IsHenningsTangleInvariant (hv : IsRibbonElement R v) (lam : H →ₗ[k] k)
    (M : ClosedOrientedManifold 3) (z : k) : Prop :=
  IsHenningsIntegral hv lam ∧ IsHenningsTanglePresentationValue hv lam M z

end Canon

end
