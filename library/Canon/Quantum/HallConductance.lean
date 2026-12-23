import Canon.Quantum.FermionFock
import Canon.Quantum.GroundSpace
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Data.Int.Interval
import Mathlib.Data.Prod.Lex
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.LinearAlgebra.Trace

/-!
# The Hall conductance of interacting fermions on a torus

Fermions with `m` orbitals at each site of the discrete torus `(ℤ/Lℤ)²` move under a Hamiltonian
made of local terms that conserve charge. Magnetic fluxes through the two cycles twist the terms,
either next to two lines in each direction, by the charges of half tori, or spread uniformly as a
vector potential `θ / L`, read on a lift of the sites of each term to the plane. The Hall
conductance of a unique gapped ground state is the curvature of its projection at zero flux.

## Main definitions

* `Quantum.HallTorus.siteModes`: the modes at a set of sites.
* `Quantum.HallTorus.IsShortLift`: the shortest unrollings of sets of sites into the plane.
* `Quantum.HallTorus.IsLift`: the unrollings of bounded diameter.
* `Quantum.HallTorus.IsChargeConservingTerm`: the terms of the Hamiltonian.
* `Quantum.HallTorus.twistedHamiltonian`: the Hamiltonian twisted next to two lines in each
  direction.
* `Quantum.HallTorus.spreadTwistedHamiltonian`: the Hamiltonian with the fluxes spread uniformly.
* `Quantum.hallConductance`: the Kubo formula.
* `Quantum.HasGappedUniqueGround`: a simple lowest level with a gap above it.
-/

namespace Quantum

variable {ι : Type*} [Fintype ι]

/-- `H` has a unique ground state and a spectral gap `Δ`: the lowest eigenvalue `E₀` of the
Hermitian operator `H` is simple, `Δ` is positive and the spectrum lies in `{E₀} ∪ [E₀ + Δ, ∞)`,
that is, the first excited level, if there is one, is at least `Δ` above the ground level.

See more: hastings-michalakis-quantization-hall-conductance p.2
See more: hastings-michalakis-quantization-hall-conductance p.8
Convention: stated for a finite-dimensional system in coordinates; false for an operator that is not Hermitian; "has spectral gap Δ" is used as on p.8: Δ may be any positive lower bound of the distance from the ground to the first excited level, and the exact distance of p.2 is the largest such Δ. -/
def HasGappedUniqueGround (H : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) (Δ : ℝ) : Prop :=
  0 < Δ ∧ Module.finrank ℂ (groundSpace H) = 1 ∧
    ∀ μ : ℝ, Module.End.HasEigenvalue (H : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) (μ : ℂ) →
      μ ≠ groundEnergy H → groundEnergy H + Δ ≤ μ

/-- The Hall conductance at zero flux of a family `H θ` of Hamiltonians on a pair of fluxes:
`i tr (P [∂₀ P, ∂₁ P])` at `θ = 0`, for `P θ` the projection onto the ground space of `H θ`.

See more: hastings-michalakis-quantization-hall-conductance p.18
Convention: units with e = ħ = 1, so that e²/h = 1/(2π); meant where the projection is differentiable at 0, a derivative that does not exist being 0; for a unit ground state ψ it is 2 Im ⟨∂₁ψ, ∂₀ψ⟩, as in the source. -/
noncomputable def hallConductance
    (H : (Fin 2 → ℝ) → EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) : ℂ :=
  let P := fun θ => (groundSpace (H θ)).starProjection
  let D := fun k : Fin 2 => lineDeriv ℝ P 0 (Pi.single k 1)
  Complex.I * LinearMap.trace ℂ (EuclideanSpace ℂ ι)
    ((P 0 * (D 0 * D 1 - D 1 * D 0) :
      EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι)

namespace HallTorus

/-- The modes of `m` orbitals at each site of the torus of size `L`, ordered lexicographically: the
two coordinates of the site, in `0, …, L − 1`, and the orbital.

See more: hastings-michalakis-quantization-hall-conductance p.2
Convention: the charged sites are realised by m fermionic orbitals, so each takes the charges 0, …, m. -/
abbrev Mode (L m : ℕ) : Type := Fin L ×ₗ Fin L ×ₗ Fin m

variable {L m : ℕ}

/-- The site of the torus at which a mode sits: its two coordinates, read modulo `L`. -/
def siteOf (p : Mode L m) : Fin 2 → ZMod L :=
  ![(((ofLex p).1 : ℕ) : ZMod L), (((ofLex (ofLex p).2).1 : ℕ) : ZMod L)]

/-- The modes at the sites of `X`, `m` at each of them; their charge is the charge `Q_X` and the
operators supported in them are those supported in `X`.

See more: hastings-michalakis-quantization-hall-conductance p.2
Convention: the charged sites are realised by m fermionic orbitals, ordered lexicographically by the coordinates 0, …, L − 1 and the orbital. -/
def siteModes (X : Finset (Fin 2 → ZMod L)) : Finset (Mode L m) :=
  {p | siteOf p ∈ X}

/-- `lift` unrolls the set `X` of sites into the plane the shortest way round: it reduces to the
identity on `X` modulo `L`, and in each coordinate two of its values differ by less than `L / 2`.

See more: standard notion (lift of a set of torus sites to the plane)
Convention: a lift along ℤ² → (ℤ/Lℤ)² on X alone; values off X are not used. It is short, so it is unique up to a translation by Lℤ² and keeps the torus distance of any two sites; a set of ℓ∞ diameter ≤ R has one when 3R < L. -/
def IsShortLift (X : Finset (Fin 2 → ZMod L)) (lift : (Fin 2 → ZMod L) → Fin 2 → ℤ) : Prop :=
  (∀ x ∈ X, (fun k => (lift x k : ZMod L)) = x) ∧
    ∀ x ∈ X, ∀ y ∈ X, ∀ k, 2 * |lift x k - lift y k| < (L : ℤ)

/-- `lift` lifts the set `X` of sites to the plane with range `R` in the `ℓᵖ` distance: it reduces
to the identity on `X` modulo `L`, and two of its values differ by at most `R`. For `p = 1` this is
the source's distance `|Δx| + |Δy|`, for `p = ∞` the largest of `|Δx|` and `|Δy|`.

See more: hastings-michalakis-quantization-hall-conductance p.2
Convention: diam X ≤ R witnessed by a lift, in any ℓᵖ distance, p ≥ 1: for p ∈ {1, ∞} and 3R < L some lift exists exactly when the torus diameter is at most R; for 2R < L a lift of range R is short; values of the lift off X are not used. -/
def IsLift (p : ENNReal) [Fact (1 ≤ p)] (R : ℝ) (X : Finset (Fin 2 → ZMod L))
    (lift : (Fin 2 → ZMod L) → Fin 2 → ℤ) : Prop :=
  (∀ x ∈ X, (fun k => (lift x k : ZMod L)) = x) ∧
    ∀ x ∈ X, ∀ y ∈ X, ‖WithLp.toLp p (fun k => ((lift x k - lift y k : ℤ) : ℝ))‖ ≤ R

/-- A term `Φ(X)` of a Hamiltonian with conserved charge: a self-adjoint element of the algebra of
the sites `X` that commutes with their charge.

See more: hastings-michalakis-quantization-hall-conductance p.2
See more: hastings-michalakis-quantization-hall-conductance p.3
See more: kapustin-fidkowski-local-commuting-projector p.3
Convention: the condition on one term; range and strength are conditions on the whole interaction. For A supported in X, commuting with Q_X is commuting with the total charge Q, as may be assumed of each term, and makes A even. -/
def IsChargeConservingTerm (X : Finset (Fin 2 → ZMod L))
    (A : EuclideanSpace ℂ (Finset (Mode L m)) →L[ℂ] EuclideanSpace ℂ (Finset (Mode L m))) : Prop :=
  IsSelfAdjoint A ∧ A ∈ Fermion.operatorsOn (siteModes X) ∧
    Commute (Fermion.charge (siteModes X)) A

/-- The unitary `exp (i ∑_{x ∈ X} a x nₓ)`, with `nₓ` the charge of the site `x`. -/
noncomputable def sitePhase (a : (Fin 2 → ZMod L) → ℝ) (X : Finset (Fin 2 → ZMod L)) :
    EuclideanSpace ℂ (Finset (Mode L m)) →L[ℂ] EuclideanSpace ℂ (Finset (Mode L m)) :=
  NormedSpace.exp (Complex.I • ∑ x ∈ X, (a x : ℂ) • Fermion.charge (siteModes {x}))

open Classical in
/-- The twisted boundary conditions spread uniformly over the torus: the Hamiltonian `H(θ)` in
which the term at a set `X` of sites is conjugated by `exp (i ∑_{x ∈ X} (θ · x̃ / L) nₓ)`, for a
short lift `x ↦ x̃` of `X` to the plane. For a charge-conserving term every short lift gives the
same operator. It is the form of the flux-twisted Hamiltonian in which the total flux `θ k` round
the cycle `k` is a uniform vector potential.

See more: standard notion (twisted boundary conditions as a uniform vector potential θ/L on the torus)
Convention: gauge equivalent to fluxes θ through one line per direction, the form of Hastings and Michalakis (`twistedHamiltonian`), but not equal to it; a term outside the setting (charge not conserved, or no short lift: diam ≤ R has one if 3R < L) is left untwisted. -/
noncomputable def spreadTwistedHamiltonian [NeZero L]
    (h : Finset (Fin 2 → ZMod L) →
      EuclideanSpace ℂ (Finset (Mode L m)) →L[ℂ] EuclideanSpace ℂ (Finset (Mode L m)))
    (θ : Fin 2 → ℝ) :
    EuclideanSpace ℂ (Finset (Mode L m)) →L[ℂ] EuclideanSpace ℂ (Finset (Mode L m)) :=
  ∑ X, if hX : (∃ lift, IsShortLift X lift) ∧ IsChargeConservingTerm X (h X) then
    sitePhase (fun x => (∑ k, θ k * (hX.1.choose x k : ℝ)) / L) X * h X *
      star (sitePhase (fun x => (∑ k, θ k * (hX.1.choose x k : ℝ)) / L) X)
  else h X

/-- The coordinate in `1, …, L` of a site in the direction `k`. -/
def coordinate (x : Fin 2 → ZMod L) (k : Fin 2) : ℕ := if (x k).val = 0 then L else (x k).val

/-- The twist `A ↦ exp (i a Q) A exp (-i a Q)` by the charge `Q` of the half torus
`1 ≤ coordinate ≤ L / 2` of the direction `k`. -/
noncomputable def halfTwist [NeZero L] (k : Fin 2) (a : ℝ)
    (A : EuclideanSpace ℂ (Finset (Mode L m)) →L[ℂ] EuclideanSpace ℂ (Finset (Mode L m))) :
    EuclideanSpace ℂ (Finset (Mode L m)) →L[ℂ] EuclideanSpace ℂ (Finset (Mode L m)) :=
  NormedSpace.exp ((Complex.I * (a : ℂ)) •
      Fermion.charge (siteModes {x | coordinate x k ≤ L / 2})) * A *
    NormedSpace.exp (-((Complex.I * (a : ℂ)) •
      Fermion.charge (siteModes {x | coordinate x k ≤ L / 2})))

open Classical in
/-- The angle by which a term at `X` is turned in the direction `k`: `θ` if `X` has a site closer
than `R` to the line `1`, otherwise `-φ` if it has one closer than `R` to the line `L / 2 + 1`,
otherwise `0`. -/
noncomputable def twistAngle (R : ℝ) (X : Finset (Fin 2 → ZMod L)) (k : Fin 2) (θ φ : ℝ) : ℝ :=
  if ∃ s ∈ X, |(coordinate s k : ℝ) - 1| < R then θ
  else if ∃ s ∈ X, |(coordinate s k : ℝ) - ((L : ℝ) / 2 + 1)| < R then -φ else 0

/-- The flux-twisted Hamiltonian `H(θx, φx, θy, φy)` of Hastings and Michalakis for interactions
of range `R`. With `Q_X` the charge of the half torus `1 ≤ x ≤ L / 2` and `R_X(θ)` the conjugation
by `exp (i θ Q_X)`, a term with a site closer than `R` to the line `x = 1` is turned by `R_X(θx)`,
one with a site that close to the line `x = L / 2 + 1` by `R_X(-φx)`, any other not at all; likewise,
first, in the direction `y`.

See more: hastings-michalakis-quantization-hall-conductance p.6
See more: hastings-michalakis-quantization-hall-conductance p.18
Convention: the coordinates run through 1, …, L and distances to the lines are taken without reduction modulo L; where both lines are closer than R, possible only for L < 4R, the first case is taken. -/
noncomputable def twistedHamiltonian [NeZero L] (R : ℝ)
    (h : Finset (Fin 2 → ZMod L) →
      EuclideanSpace ℂ (Finset (Mode L m)) →L[ℂ] EuclideanSpace ℂ (Finset (Mode L m)))
    (θx φx θy φy : ℝ) :
    EuclideanSpace ℂ (Finset (Mode L m)) →L[ℂ] EuclideanSpace ℂ (Finset (Mode L m)) :=
  ∑ X, halfTwist 0 (twistAngle R X 0 θx φx) (halfTwist 1 (twistAngle R X 1 θy φy) (h X))

end HallTorus

end Quantum
