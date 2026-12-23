/-
Lagrangian Floer cohomology for a Kähler potential.
-/
import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.FloerData
import Canon.HeegaardFloer.Holomorphic.Orientation
import Canon.SymplecticKhovanov.Invariant.KahlerPotential

/-!
# Lagrangian Floer cohomology for a Kähler potential

A closed complex submanifold of a vector space with a Kähler potential `Φ` is a Stein manifold with
the exact Kähler form `-ddᶜΦ`.  Two of its compact graded exact Lagrangian submanifolds have a Floer
cohomology.  The almost complex structures are compatible with the form of `Φ`; strips, gradings and
the complex are those of `EmbeddedKahler`, which is the case `Φ = ‖y‖² / 4`.

## Main definitions

* `KahlerPotential.IsRegularPath Φ ι J L₀ L₁`.
* `KahlerPotential.FloerData Φ Y η L₀ θ₀ L₁ θ₁`: the auxiliary data.
* `KahlerPotential.FloerData.cohomology`, `KahlerPotential.FloerData.differentialOver`.
-/

open EmbeddedKahler Set HeegaardFloer Manifold
open scoped ContDiff

noncomputable section

namespace KahlerPotential

section Paths

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M]

/-- The form `-ddᶜΦ` on the submanifold `ι`, at a point, on vectors of the model space. -/
def inducedForm (Φ : E → ℝ) (ι : M → E) (p : M) (v w : Fin d → ℂ) : ℝ :=
  kahlerForm Φ (ι p) (differentialAt ι p v) (differentialAt ι p w)

/-- The path `J` is admissible for Floer's equation in the closed complex submanifold `ι` with the
Kähler form `-ddᶜΦ`: a smooth path of almost complex structures compatible with this form, all
equal outside one compact set to the complex structure of the submanifold. -/
def IsFloerPath (Φ : E → ℝ) (ι : M → E) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M) : Prop :=
  IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J ∧
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ (p : M) (v w : Fin d → ℂ),
      inducedForm Φ ι p (J s p v) (J s p w) = inducedForm Φ ι p v w ∧
        (v ≠ 0 → 0 < inducedForm Φ ι p v (J s p v))) ∧
    (∃ K : Set M, IsCompact K ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∉ K, ∀ v : Fin d → ℂ,
      differentialAt ι p (J s p v) = Complex.I • differentialAt ι p v) ∧
    IsKahlerEmbedding (d := d) ι

/-- The admissible path `J` is regular for the Lagrangian submanifolds `L₀`, `L₁`: they meet
transversally, and every holomorphic strip between two of their common points is cut out
transversally.  For `Φ = ‖y‖² / 4` this is `EmbeddedKahler.IsRegularPath`
(`KahlerPotential.isRegularPath_flat`).

See more: seidel-smith-link-invariant-symplectic p.30
Convention: regularity is the meaning of generic data. In the disks' coordinate `s` Floer's time is `1 - s`: `L₀`, the source's `L` at time `0`, lies over `s = 1`, and `J s` is the source's `J_{1-s}`. -/
def IsRegularPath (Φ : E → ℝ) (ι : M → E) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M)
    (L₀ L₁ : Set E) : Prop :=
  IsFloerPath Φ ι J ∧ (∀ y ∈ L₀ ∩ L₁, tangent L₀ y ⊓ tangent L₁ y = ⊥) ∧
    ∀ x ∈ ι ⁻¹' (L₀ ∩ L₁), ∀ y ∈ ι ⁻¹' (L₀ ∩ L₁),
      ∀ φ : WhitneyClass (ι ⁻¹' L₀) (ι ⁻¹' L₁) x y,
        ∀ u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J (ι ⁻¹' L₀) (ι ⁻¹' L₁) x y φ,
          ∃ n : ℕ, IsCutOutWithIndex J φ u n

end Paths

/-- The transverse planes `Λ₀`, `Λ₁` in the tangent space of `Y` at `y`, Lagrangian for a Hermitian
metric, with the lifts `a₀`, `a₁` of their squared phases, have degree `k`: for a complex basis `e`
of the tangent space with `Λ₀` the real span of `e` and `Λ₁` that of `exp(iπ α_j) e_j`,
`0 < α_j < 1`, one has `k = a₁ - a₀ + d - ∑ α_j`.  There is exactly one such `k`
(`KahlerPotential.IsKahlerPotential.exists_hasMaslovDegree`,
`KahlerPotential.hasMaslovDegree_unique`).  Where a submanifold meets its push by a Morse function,
it is the Morse index (`KahlerPotential.IsCompactExactLagrangian.eventually_push`).

See more: seidel-smith-link-invariant-symplectic p.46
Convention: this is the Maslov index normalised so that a small Hamiltonian perturbation of a graded `L` meets it in degrees `0` to `dim L` and so that lowering the second grading by one lowers the degree by one. -/
def HasMaslovDegree {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (Y : Set E) (y : E)
    (Λ₀ : Submodule ℝ E) (a₀ : ℝ) (Λ₁ : Submodule ℝ E) (a₁ : ℝ) (k : ℤ) : Prop :=
  ∃ (d : ℕ) (e : Fin d → E) (α : Fin d → ℝ), LinearIndependent ℂ e ∧
    (Submodule.span ℂ (range e)).restrictScalars ℝ = tangent Y y ∧
    (∀ j, α j ∈ Ioo (0 : ℝ) 1) ∧ Λ₀ = Submodule.span ℝ (range e) ∧
    Λ₁ = Submodule.span ℝ (range fun j => (Circle.exp (Real.pi * α j) : ℂ) • e j) ∧
    (k : ℝ) = a₁ - a₀ + d - ∑ j, α j

/-- Auxiliary data for the Floer cohomology of the compact exact Lagrangian submanifolds `L₀`, `L₁`,
with the gradings `θ₀`, `θ₁`, of the closed complex submanifold `Y` with the Kähler form `-ddᶜΦ` and
the nowhere vanishing volume forms `η`: a manifold structure on `Y`; a compactly supported
Hamiltonian isotopy carrying `L₁` to a submanifold transverse to `L₀`, with the grading continued
along it; and a regular path of almost complex structures.  On the fibres of the slice such data
exist (`KahlerPotential.nonempty_floerData`).  For `Φ = ‖y‖² / 4` they are those of
`EmbeddedKahler.FloerData` (`KahlerPotential.FloerData.flatEquiv`).

See more: seidel-smith-link-invariant-symplectic p.30 ; seidel-smith-link-invariant-symplectic p.46
Convention: wider: exactness and gradings stand in for `H¹(L) = 0`, `η` for `c₁ = 0`, mod two no spin structures needed; the Lagrangians need not be connected; independence of the data is not built in. -/
structure FloerData {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ} (Φ : E → ℝ)
    (Y : Set E) (η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ) (L₀ : Set E) (θ₀ : E → ℝ) (L₁ : Set E)
    (θ₁ : E → ℝ) where
  /-- The manifold. -/
  M : Type
  [topology : TopologicalSpace M]
  [chartedSpace : ChartedSpace (Fin d → ℂ) M]
  [isManifold : IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M]
  /-- Its inclusion. -/
  ι : M → E
  range_eq : range ι = Y
  isKahlerPotential : IsKahlerPotential Φ
  isVolumeFormOn : IsVolumeFormOn Y η
  isCompactExactLagrangian_fst : IsCompactExactLagrangian Φ Y L₀
  isCompactExactLagrangian_snd : IsCompactExactLagrangian Φ Y L₁
  isGrading_fst : IsGrading η L₀ θ₀
  isGrading_snd : IsGrading η L₁ θ₁
  /-- The Hamiltonian of the perturbation. -/
  hamiltonian : ℝ → E → ℝ
  /-- Its flow. -/
  flow : ℝ → E → E
  isHamiltonianFlow : IsHamiltonianFlow Φ Y hamiltonian flow
  /-- The grading carried along the isotopy. -/
  grading : E → ℝ → ℝ
  continuousOn_grading : ContinuousOn (Function.uncurry grading) (L₁ ×ˢ Icc 0 1)
  grading_zero : ∀ y ∈ L₁, grading y 0 = θ₁ y
  hasSquaredPhase : ∀ y ∈ L₁, ∀ s ∈ Icc (0 : ℝ) 1,
    HasSquaredPhase (η (flow s y)) (tangent (flow s '' L₁) (flow s y))
      (Circle.exp (2 * Real.pi * grading y s))
  /-- The path of almost complex structures. -/
  J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M
  isRegularPath : IsRegularPath Φ ι J L₀ (flow 1 '' L₁)

namespace FloerData

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ} {Φ : E → ℝ}
  {Y : Set E} {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {L₀ L₁ : Set E} {θ₀ θ₁ : E → ℝ}
  (D : FloerData Φ Y η L₀ θ₀ L₁ θ₁)

instance instTopologicalSpace : TopologicalSpace D.M := D.topology

instance instChartedSpace : ChartedSpace (Fin d → ℂ) D.M := D.chartedSpace

instance instIsManifold : IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ D.M := D.isManifold

/-- The set over the arc of non-negative real part: the first submanifold. -/
abbrev firstSet : Set D.M := D.ι ⁻¹' L₀

/-- The set over the arc of non-positive real part: the second submanifold after the isotopy. -/
abbrev secondSet : Set D.M := D.ι ⁻¹' (D.flow 1 '' L₁)

/-- The generators of the Floer complex: the intersection points of the first submanifold with
the second moved by the isotopy. -/
abbrev Generator : Type := ↥(D.firstSet ∩ D.secondSet)

/-- A generator has the Maslov degree `k` of the two graded tangent spaces at it.  The holomorphic
strips have the differences of the degrees of their ends as indices:
`KahlerPotential.IsKahlerPotential.hasIndices`.

See more: seidel-smith-link-invariant-symplectic p.46 -/
def HasDegree (x : D.Generator) (k : ℤ) : Prop :=
  ∃ y ∈ L₁, D.flow 1 y = D.ι x ∧
    HasMaslovDegree Y (D.ι x) (tangent L₀ (D.ι x)) (θ₀ (D.ι x))
      (tangent (D.flow 1 '' L₁) (D.ι x)) (D.grading y 1) k

/-- The Floer differential modulo two: a generator `y` goes to the sum of the generators `x`
weighted by the number of rigid strips from `x` at `-∞` to `y` at `+∞`.

See more: seidel-smith-link-invariant-symplectic p.30
Convention: the coefficients are the integers mod two, so there are no signs; the sums and counts are finite, as the submanifolds are compact. -/
def differential : (D.Generator →₀ ZMod 2) →ₗ[ZMod 2] (D.Generator →₀ ZMod 2) :=
  Finsupp.linearCombination (ZMod 2) fun y => ∑ᶠ x : D.Generator,
    Finsupp.single x ((rigidStrips D.J D.firstSet D.secondSet x.1 y.1).ncard : ZMod 2)

/-- The Floer cohomology in degree `k` with coefficients in the field with two elements.

See more: seidel-smith-link-invariant-symplectic p.30
Convention: the coefficients are the field with two elements; the quotient is by the boundaries that are cocycles: all of them, as the differential squares to zero. -/
def cohomology (k : ℤ) : Type :=
  gradedCohomology D.differential (fun i => Finsupp.supported _ _ {x | D.HasDegree x i}) k
deriving AddCommGroup, Module (ZMod 2)

/-- The Floer differential over the ring `R`: a generator `y` goes to the sum of the generators
`x` weighted by the signed number of rigid strips from `x` at `-∞` to `y` at `+∞`.

See more: seidel-smith-link-invariant-symplectic p.30
Convention: wider: signs from any coherent system, an argument; it trivialises the orientation group of each generator, so that the signs are numbers; the sums and counts are finite, as the submanifolds are compact and exact. -/
def differentialOver (R : Type) [CommRing R]
    (o : CoherentOrientation {D.J} D.firstSet D.secondSet) :
    (D.Generator →₀ R) →ₗ[R] (D.Generator →₀ R) :=
  Finsupp.linearCombination R fun y => ∑ᶠ x : D.Generator,
    Finsupp.single x (o.signedCount D.J x y (fun _ => True) : R)

end FloerData

end KahlerPotential
