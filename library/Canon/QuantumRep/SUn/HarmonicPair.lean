/-
Harmonic one-forms as tangent vectors of the moduli space of flat SU(n)-connections.
-/
import Canon.QuantumRep.SUn.Teichmuller
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# Harmonic representatives of tangent vectors

A tangent vector of the moduli space of flat `SU(n)`-connections is a class in `H¹(Σ, d_A)`.  A
complex structure on the surface gives it a harmonic representative, on which `-*` acts.

## Main definitions

* `QuantumRep.SUn.IsHarmonicPair`: two tangent vectors are the classes of a harmonic form and of its
  image under `-*`.
* `QuantumRep.SUn.IsRotationBy`: a linear map is the complex structure that such pairs prescribe.
-/

open FlatConnection
open scoped Manifold MatrixGroups

noncomputable section

namespace QuantumRep.SUn

/-- The real dimension `2(n² - 1)(g - 1)` of the moduli space. -/
abbrev moduliDim (g n : ℕ) : ℕ :=
  2 * ((n ^ 2 - 1) * (g - 1))

/-- The differential whose harmonic form is the image of that of `f` under `-*`: a form with
`dz` part `f dz` goes to one with `dz` part `√-1 f dz`. -/
def negStarDifferential {n : ℕ} (f : ℂ → Matrix (Fin n) (Fin n) ℂ) :
    ℂ → Matrix (Fin n) (Fin n) ℂ :=
  fun z => Complex.I • f z

/-- The image under `-*` of a twisted one-form is one. -/
theorem IsAdjointDifferential.negStar {g n : ℕ} {d : ZMod n}
    {h : SurfaceGroupExtension g →* SL(2, ℝ)} {ρ : IrreducibleRep g n d}
    {f : ℂ → Matrix (Fin n) (Fin n) ℂ} (hf : IsAdjointDifferential h ρ f) :
    IsAdjointDifferential h ρ (negStarDifferential f) :=
  hf.const_smul _

/-- At the point `m` the tangent vector `v` is the class of a harmonic form for the marking `h`
and `w` that of its image under `-*`: they are the velocities of curves of representations whose
cocycles are the periods of `f` and of its image. -/
def IsHarmonicPair {g n : ℕ} {d : ZMod n}
    [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (irreducibleModuli g n d)]
    (h : SurfaceGroupExtension g →* SL(2, ℝ)) (hh : IsTeichmullerPoint h)
    (m : irreducibleModuli g n d)
    (v w : EuclideanSpace ℝ (Fin (moduliDim g n))) : Prop :=
  ∃ (γ γ' : ℝ → IrreducibleRep g n d) (f : ℂ → Matrix (Fin n) (Fin n) ℂ),
    IsSmoothRepCurve γ ∧ IsSmoothRepCurve γ' ∧ γ 0 = γ' 0 ∧ (γ 0).toModuli = m ∧
      ∃ hf : IsAdjointDifferential h (γ 0) f,
      (∀ x, velocity γ (FreeGroup.of x) = harmonicPeriod h hh hf (PresentedGroup.of (some x))) ∧
      (∀ x, velocity γ' (FreeGroup.of x) =
        harmonicPeriod h hh hf.negStar (PresentedGroup.of (some x))) ∧
      v = mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n)) (fun t => (γ t).toModuli) 0 (1 : ℝ) ∧
      w = mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n)) (fun t => (γ' t).toModuli) 0 (1 : ℝ)

/-- The linear map `L` is the rotation prescribed by the relation `pair`: its square is `-1`,
every vector is the first member of a pair, and `L` takes the first member of a pair to the
second. -/
def IsRotationBy {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (pair : E → E → Prop) (L : E →L[ℝ] E) : Prop :=
  (∀ v, L (L v) = -v) ∧ (∀ v, ∃ w, pair v w) ∧ ∀ v w, pair v w → L v = w

end QuantumRep.SUn

end
