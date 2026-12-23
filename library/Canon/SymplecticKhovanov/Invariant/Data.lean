/-
The monodromy of a loop of configurations and the data of symplectic Khovanov cohomology.
-/
import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.SignedFloer
import Canon.SymplecticKhovanov.Braid
import Canon.SymplecticKhovanov.Matching

/-!
# Data of symplectic Khovanov cohomology

A loop of centred configurations gives, by rescaled transport, a symplectomorphism of the fibre
of the slice.  The data for a braid `β` on `n` strands are a graded Lagrangian of the nested
matching, its image under the monodromy of `β × 1_n`, with the grading continued along the
transport, and data for the Floer cohomology of the two.

## Main definitions

* `SymplecticKhovanov.IsMonodromy F Φ`.
* `SymplecticKhovanov.InvariantData n β`.
-/

open EmbeddedKahler Set Braid

noncomputable section

namespace SymplecticKhovanov

/-- The map `Φ` is a monodromy of the family `F` over a closed path, `F 1 = F 0`: an exact
symplectomorphism of `F 0` that agrees on every ball with a rescaled transport map defined on
that ball, at some level, followed by a Hamiltonian isotopy.  For a loop of configurations these are
the maps of the whole fibre that are Hamiltonian isotopic, with any support, to parallel transport
without rescaling: `SeidelSmith.isMonodromy_iff_isotopic_transport`.  The fibres of the slice carry
the flat Kähler form of the matrices, one of those for which the source constructs transport:
`SeidelSmith.flatPotential_conditions`.

See more: seidel-smith-link-invariant-symplectic p.22 ; seidel-smith-link-invariant-symplectic p.37
Convention: rescaled transport maps exist only on compact sets; the source's maps of the whole fibre agree with them on these up to isotopy, which is what is asked. -/
def IsMonodromy {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (F : ℝ → Set E)
    (Φ : E → E) : Prop :=
  F 1 = F 0 ∧ IsExactSymplectomorphism (F 0) Φ ∧
    ∀ R : ℝ, ∃ (c σ : ℝ) (U : E → ℝ → E) (H : ℝ → E → ℝ) (Ψ : ℝ → E → E),
      R ^ 2 / 4 ≤ c ∧ IsRescaledTransport F c σ U ∧
      IsHamiltonianFlow (F 0) H Ψ ∧
      ∀ y ∈ F 0 ∩ Metric.closedBall 0 R, Ψ 1 (U y (1 + σ)) = Φ y

/-- The auxiliary data for the symplectic Khovanov cohomology of the braid `β` on `n` strands:
increasing real eigenvalues with sum zero, a graded Lagrangian of their nested matching, a
smooth loop for `β × 1_n`, a rescaled transport of the Lagrangian along it with the grading
continued to its image, and data for the Floer cohomology of the Lagrangian and that image.

See more: seidel-smith-link-invariant-symplectic p.4 ; seidel-smith-link-invariant-symplectic p.46
Convention: existence and independence of the choices are not built in: they are claims of the theorem `seidelSmith_isLinkInvariant`. -/
structure InvariantData (n : ℕ) (β : BraidGroup n) where
  /-- The eigenvalues. -/
  points : Fin (2 * n) → ℝ
  strictMono : StrictMono points
  sum_eq_zero : ∑ k, points k = 0
  /-- The Lagrangian of the nested matching. -/
  lagrangian : Set (Slice n)
  isNestedMatchingLagrangian : IsNestedMatchingLagrangian n points lagrangian
  /-- Its grading. -/
  grading : Slice n → ℝ
  isGrading : IsGrading (fibreVolume n) lagrangian grading
  /-- The loop of eigenvalues. -/
  loop : ℝ → Fin (2 * n) → ℂ
  isBraidLoop : IsBraidLoop points (addTrivialStrands n β) loop
  /-- The bound of the transport. -/
  radius : ℝ
  /-- The rescaling of the transport. -/
  rescaling : ℝ
  /-- The paths of the transport. -/
  transport : Slice n → ℝ → Slice n
  isRescaledTransport :
    IsRescaledTransport (fun s => fibre n (loop s)) radius rescaling transport
  norm_sq_le_radius : ∀ y ∈ lagrangian, ‖y‖ ^ 2 / 4 ≤ radius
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
  floer : FloerData (fibre n fun k => (points k : ℂ)) (fibreVolume n) lagrangian grading
    ((fun x => transport x (1 + rescaling)) '' lagrangian) imageGrading

end SymplecticKhovanov
