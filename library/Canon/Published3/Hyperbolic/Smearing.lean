/-
Smearing a singular simplex of hyperbolic 3-space over a hyperbolic manifold.
-/
import Canon.Hyperbolic.SimplexSign
import Canon.Lemmas.Links3.Hyperbolic.OrbitMeasure
import Mathlib.Analysis.Convex.StdSimplex

/-!
# Smearing

Let `M = H³/Γ` be an oriented hyperbolic 3-manifold and `σ` a singular simplex of `H³`.  The
isometric copies `p ∘ g ∘ σ` of `σ` in `M`, where `p : H³ → M` is the covering projection and `g` an
orientation-preserving isometry, are given by the cosets `Γ g`.  The smeared chain of `σ` is the
measure on the singular simplices of `M` that is uniform on these copies.  Halves of its differences
with the smeared chains of mirror images are cycles, and they show that the simplicial volume of a
closed `M` is `vol M / v₃`.

## Main definitions

* `Published3.Hyperbolic.isometryMeasure`: the normalised Haar measure of the isometries.
* `Published3.Hyperbolic.smear hS hD σ`: the smeared chain of `σ`.
-/

noncomputable section

open MeasureTheory Metric _root_.Hyperbolic
open _root_.Hyperbolic.UpperHalfSpace (basePoint)
open scoped MatrixGroups

namespace Published3.Hyperbolic

variable {X : Type*} [TopologicalSpace X] {k : ℕ}

/-- The isometric copy `p ∘ g ∘ σ` of a singular simplex `σ` of hyperbolic 3-space in the hyperbolic
manifold of the structure `S`, whose covering projection is `p`. -/
def isometricCopy (S : CompleteStructure X) (σ : C(stdSimplex ℝ (Fin (k + 1)), UpperHalfSpace))
    (g : SL(2, ℂ)) : C(stdSimplex ℝ (Fin (k + 1)), X) :=
  ⟨fun t => S.proj (g • σ t), S.homeomorph.symm.continuous.comp
    (continuous_quotient_mk'.comp ((continuous_const_smul g).comp σ.continuous))⟩

/-- The compact set of the matrices whose isometries move the point `(0, 1)` by at most `1`. -/
def smallMotions : TopologicalSpace.PositiveCompacts SL(2, ℂ) where
  carrier := {g | g • basePoint ∈ closedBall basePoint 1}
  isCompact' := UpperHalfSpace.isCompact_setOf_smul_mem 1
  interior_nonempty' := ⟨1, mem_interior.2 ⟨{g | g • basePoint ∈ ball basePoint 1},
    fun _ hg => ball_subset_closedBall hg,
    isOpen_ball.preimage (UpperHalfSpace.continuous_sl_orbit _),
    show (1 : SL(2, ℂ)) • basePoint ∈ ball basePoint 1 by
      rw [one_smul]
      exact mem_ball_self one_pos⟩⟩

variable [MeasurableSpace SL(2, ℂ)] [BorelSpace SL(2, ℂ)]

/-- The **Haar measure of the group of orientation-preserving isometries** of hyperbolic 3-space,
normalised so that the isometries that take a point `x` to a region `R` have the measure `vol R`.

See more: thurston-gt3m-notes p.140
Convention: the isometries are given by the matrices of `SL(2, ℂ)`, of which `g` and `-g` give the same; the measure is normalised by a ball `R` of radius `1`. -/
def isometryMeasure : Measure SL(2, ℂ) :=
  volume (closedBall basePoint 1) • Measure.haarMeasure smallMotions

variable [MeasurableSpace C(stdSimplex ℝ (Fin (k + 1)), X)]
  [BorelSpace C(stdSimplex ℝ (Fin (k + 1)), X)]

/-- The **smeared chain** `smear_M(σ)` of a singular simplex `σ` of hyperbolic 3-space in the
oriented hyperbolic manifold `M = H³/Γ` of the structure `S`: the measure on the singular simplices
of `M` that is supported on the isometric copies `p ∘ g ∘ σ` of `σ` and weighted uniformly.  The
Haar measure of the isometries `g` is pushed forward along `g ↦ p ∘ g ∘ σ`, with one `g` from each
coset `Γ g`: those that take the point `(0, 1)` to the fundamental domain `D` of `Γ`.

See more: thurston-gt3m-notes p.140
Convention: the measure does not depend on the fundamental domain `D`; the singular simplices are continuous and have the compact-open topology. -/
def smear {S : CompleteStructure X} (_hS : S.IsOriented) {D : Set UpperHalfSpace}
    (_hD : IsFundamentalDomain S.Γ D) (σ : C(stdSimplex ℝ (Fin (k + 1)), UpperHalfSpace)) :
    Measure C(stdSimplex ℝ (Fin (k + 1)), X) :=
  (isometryMeasure.restrict {g | g • basePoint ∈ D}).map (isometricCopy S σ)

end Published3.Hyperbolic

end
