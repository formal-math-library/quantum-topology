/-
Symplectic Khovanov cohomology for an asymptotically homogeneous potential.
-/
import Canon.SymplecticKhovanov.Invariant
import Canon.SymplecticKhovanov.Invariant.KahlerPotential.FloerData
import Canon.SymplecticKhovanov.Invariant.KahlerPotential.Matching
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# Symplectic Khovanov cohomology for a potential on the slices

The fibres of the slice have the Kähler form of the potential `slicePotential n φ`.  The data for a
braid `β` on `n` strands are a graded Lagrangian of the nested matching, its image under the
monodromy of `β × 1_n` and data for the Floer cohomology of the two, all for this form.

## Main definitions

* `KahlerPotential.IsMonodromy Φ F f`.
* `KahlerPotential.InvariantData φ n β`.
* `KahlerPotential.InvariantData.cohomology`, over the field with two elements.
* `KahlerPotential.InvariantData.IsCohomologyOver D R V`, over rings.
-/

open EmbeddedKahler Set Braid SymplecticKhovanov
open HeegaardFloer (CoherentOrientation)

noncomputable section

namespace KahlerPotential

/-- The map `f` is a monodromy of the family `F` over a closed path, `F 1 = F 0`, for the Kähler
potential `Φ`: an exact symplectomorphism of `F 0` that agrees on every sublevel set of `Φ` with a
rescaled transport map defined on that set, at some level, followed by a Hamiltonian isotopy.  For
the source's potentials every loop of configurations has monodromies
(`SymplecticKhovanov.IsSlicePotential.exists_isMonodromy`), and those of homotopic loops are
Hamiltonian isotopic (`KahlerPotential.areHamiltonianIsotopicMaps_of_homotopic`).

See more: seidel-smith-link-invariant-symplectic p.22 ; seidel-smith-link-invariant-symplectic p.37
Convention: rescaled transport maps exist only on compact sets; the source's maps of the whole fibre agree with them on these up to isotopy, which is what is asked. -/
def IsMonodromy {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (Φ : E → ℝ)
    (F : ℝ → Set E) (f : E → E) : Prop :=
  F 1 = F 0 ∧ IsExactSymplectomorphism Φ (F 0) f ∧
    ∀ R : ℝ, ∃ (c σ : ℝ) (U : E → ℝ → E) (H : ℝ → E → ℝ) (Θ : ℝ → E → E),
      R ≤ c ∧ IsRescaledTransport Φ F c σ U ∧ IsHamiltonianFlow Φ (F 0) H Θ ∧
      ∀ y ∈ F 0 ∩ Φ ⁻¹' Iic R, Θ 1 (U y (1 + σ)) = f y

/-- The auxiliary data for the symplectic Khovanov cohomology of the braid `β` on `n` strands, for
the Kähler form of the potentials `slicePotential n φ`: increasing real eigenvalues with sum zero, a
graded Lagrangian of their nested matching, a smooth loop for `β × 1_n`, a rescaled transport of the
Lagrangian along it with the grading continued to its image, and data for the Floer cohomology of
the Lagrangian and that image.  Every braid has such data (`KahlerPotential.exists_invariantData`).

See more: seidel-smith-link-invariant-symplectic p.4 ; seidel-smith-link-invariant-symplectic p.46
Convention: existence and independence of the choices are not built in: they are claims of the theorem `seidelSmith_isLinkInvariant`. -/
structure InvariantData (φ : ℕ → ℂ → ℝ) (n : ℕ) (β : BraidGroup n) where
  /-- The eigenvalues. -/
  points : Fin (2 * n) → ℝ
  strictMono : StrictMono points
  sum_eq_zero : ∑ k, points k = 0
  /-- The Lagrangian of the nested matching. -/
  lagrangian : Set (Slice n)
  isNestedMatchingLagrangian : IsNestedMatchingLagrangian φ n points lagrangian
  /-- Its grading. -/
  grading : Slice n → ℝ
  isGrading : IsGrading (fibreVolume n) lagrangian grading
  /-- The loop of eigenvalues. -/
  loop : ℝ → Fin (2 * n) → ℂ
  isBraidLoop : IsBraidLoop points (addTrivialStrands n β) loop
  /-- The level of the transport. -/
  level : ℝ
  /-- The rescaling of the transport. -/
  rescaling : ℝ
  /-- The paths of the transport. -/
  transport : Slice n → ℝ → Slice n
  isRescaledTransport : IsRescaledTransport (slicePotential n φ) (fun s => fibre n (loop s)) level
    rescaling transport
  le_level : ∀ y ∈ lagrangian, slicePotential n φ y ≤ level
  /-- The grading continued along the transport. -/
  transportedGrading : Slice n → ℝ → ℝ
  continuousOn_transportedGrading :
    ContinuousOn (Function.uncurry transportedGrading) (lagrangian ×ˢ Icc 0 (1 + rescaling))
  transportedGrading_zero : ∀ y ∈ lagrangian, transportedGrading y 0 = grading y
  hasSquaredPhase : ∀ y ∈ lagrangian, ∀ s ∈ Icc 0 (1 + rescaling),
    HasSquaredPhase (fibreVolume n (transport y s))
      (tangent ((fun x => transport x s) '' lagrangian) (transport y s))
      (Circle.exp (2 * Real.pi * transportedGrading y s))
  /-- The grading of the image. -/
  imageGrading : Slice n → ℝ
  imageGrading_eq : ∀ y ∈ lagrangian,
    imageGrading (transport y (1 + rescaling)) = transportedGrading y (1 + rescaling)
  /-- The data of the Floer cohomology. -/
  floer : FloerData (slicePotential n φ) (fibre n fun k => (points k : ℂ)) (fibreVolume n)
    lagrangian grading ((fun x => transport x (1 + rescaling)) '' lagrangian) imageGrading

namespace InvariantData

variable {φ : ℕ → ℂ → ℝ} {n : ℕ} {β : BraidGroup n} (D : InvariantData φ n β)

/-- The symplectic Khovanov cohomology of the braid in degree `k`, over the field with two
elements: the Floer cohomology in degree `k + n + w`, `w` the exponent sum.  Data for the flat
Kähler form have the same cohomology (`KahlerPotential.InvariantData.exists_flat`).

See more: seidel-smith-link-invariant-symplectic p.4 ; seidel-smith-link-invariant-symplectic p.46
Convention: the coefficients are the integers mod two, for which no orientations are needed; that all data give isomorphic groups is a claim of `seidelSmith_isLinkInvariant`. -/
def cohomology (k : ℤ) : Type :=
  D.floer.cohomology (floerDegree β k)
deriving AddCommGroup, Module (ZMod 2)

/-- The graded module `V` is the symplectic Khovanov cohomology of the braid over the ring `R`: for
some coherent system of orientations, `V k` is isomorphic to the cohomology of the Floer cochain
complex `C` in degree `k + n + w`, for every `k`, where `n` is the number of strands and `w` the
exponent sum.  The generators of degree `i` span the complex in degree `i`, and its differential
counts rigid strips with their signs.

See more: seidel-smith-link-invariant-symplectic p.4 ; seidel-smith-link-invariant-symplectic p.30
Convention: a relation up to isomorphism, for given data; it asks for one coherent system of orientations, any one, where the source takes that of the spin structures; that all systems and all data give isomorphic modules is a theorem and not used. -/
def IsCohomologyOver (R : Type) [CommRing R] (V : ℤ → ModuleCat.{0} R) : Prop :=
  ∃ (o : CoherentOrientation {D.floer.J} D.floer.firstSet D.floer.secondSet)
    (C : CochainComplex (ModuleCat.{0} R) ℤ)
    (e : ∀ i, C.X i ≃ₗ[R] Finsupp.supported R R {x | D.floer.HasDegree x i}),
    (∀ i c, (e (i + 1) (C.d i (i + 1) c) : D.floer.Generator →₀ R) =
      D.floer.differentialOver R o (e i c)) ∧
    ∀ k, Nonempty (C.homology (floerDegree β k) ≅ V k)

end InvariantData

end KahlerPotential
