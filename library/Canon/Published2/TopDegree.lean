import Canon.FloerAnalysis.Domain

/-!
# Generators of top degree

Two families of curves that are related by small isotopies and handleslides give a diagram of a
connected sum of copies of `S¹ × S²`.  Among the common points of their tori one has the highest
relative grading.  It represents the top-dimensional homology class, which enters the maps between
Heegaard Floer complexes that come from isotopies and handleslides.

## Main definition

* `Published2.HasTopDegree a b w θ`: no generator has a higher relative grading than `θ`.
-/

open HeegaardFloer

namespace Published2

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d l : ℕ}

/-- The common point `θ` of the tori `T_a` and `T_b` of two families of curves **has top degree**
for the basepoints `w`: for every common point `y` some class `φ` of Whitney disks from `θ` to `y`
avoids all basepoints and has a Maslov index `μ ≥ 0`.  As `φ` avoids the basepoints, `μ` is the
relative grading `gr(θ, y)`.

See more: ozsvath-szabo-holomorphic-disks p.80
Convention: any families of curves and any number of basepoints; the source has small isotopies of one family and one basepoint, and shows that `gr(θ, y) ≥ 1` for `y ≠ θ`. The notion is meant for such diagrams, of connected sums of `S¹ × S²`, where the relative grading is a single integer. -/
def HasTopDegree (a b : Fin d → Set S) (w : Fin l → S) (θ : SymmetricProductSpace S d) : Prop :=
  θ ∈ torus a ∩ torus b ∧ ∀ y ∈ torus a ∩ torus b,
    ∃ (φ : WhitneyClass (torus a) (torus b) θ y) (μ : ℤ),
      FloerAnalysis.IsWFree a b w φ ∧ IsMaslovIndex a b φ μ ∧ 0 ≤ μ

end Published2
