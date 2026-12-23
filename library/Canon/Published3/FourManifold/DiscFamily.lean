/-
Families of thickened discs in general position.
-/
import Mathlib.Data.Set.Card
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.MFDeriv.Defs

/-!
# Families of thickened discs in general position

Constructions in a 4-manifold `M` start with finitely many immersed discs, each thickened by its
normal plane.  Such a family is in general position when the discs, taken together, have only
transverse double points, all of them off the boundary circles.

## Main definitions

* `Published3.FourManifold.discDoublePoints f`: the double points of the family of discs `f i`.
* `Published3.FourManifold.IsGenericDiscFamily IM F U`: the thickened discs `F i` are in general
  position.
-/

open Function Metric Set
open scoped ContDiff Manifold

namespace Published3.FourManifold

section DoublePoints

variable {ι E X : Type*} [NormedAddCommGroup E]

/-- The **double points** of a family of discs `f i` in `X`: the pairs of different points, on one
disc or on two of them, that `f` sends to the same point of `X`.  Each `f i` is given as a map of
the plane `E`, of which only the values on the closed unit disc matter.

Original citation: Freedman, Quinn, Topology of 4-manifolds.
See more: standard notion (Ray, Direct and indirect constructions of locally flat surfaces in 4-manifolds,
arXiv:2412.18423, Definition 2.8; Ranicki, Algebraic and Geometric Surgery)
Convention: a double point is recorded by its two preimages, in both orders. -/
def discDoublePoints (f : ι → E → X) : Set ((ι × E) × ι × E) :=
  {z | z.1 ≠ z.2 ∧ z.1.2 ∈ closedBall 0 1 ∧ z.2.2 ∈ closedBall 0 1 ∧
    f z.1.1 z.1.2 = f z.2.1 z.2.2}

end DoublePoints

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

/-- The thickened discs `F i` in the 4-manifold `M` are in **general position**.  Each `F i` is an
immersion of a neighbourhood `U` of the disc `D × 0` in the product of two planes, and the discs
are its restrictions to `D × 0`.  The discs are locally finite in `M`.  Taken together they have no
triple points; their double points, on one disc or on two of them, are off the boundary circles,
and there the two sheets are transverse.

Original citation: Freedman, Quinn, Topology of 4-manifolds.
See more: standard notion (Ray, Direct and indirect constructions of locally flat surfaces in 4-manifolds,
arXiv:2412.18423, Definition 2.8; Ranicki, Algebraic and Geometric Surgery)
Convention: `E` is the plane and `D` its closed unit disc, or any real normed space with discs of the middle dimension; the family may be infinite, and only then is local finiteness a condition; the discs lie in the interior of `M`, which need not be orientable. -/
structure IsGenericDiscFamily (IM : ModelWithCorners ℝ EM HM) (F : ι → E × E → M)
    (U : Set (E × E)) : Prop where
  /-- The domain is open. -/
  isOpen : IsOpen U
  /-- The domain contains the disc. -/
  disc_subset : closedBall 0 1 ×ˢ {0} ⊆ U
  /-- The thickened discs are smooth. -/
  contMDiffOn : ∀ i, ContMDiffOn 𝓘(ℝ, E × E) IM ∞ (F i) U
  /-- The thickened discs are immersed. -/
  bijective_mfderiv : ∀ i, ∀ p ∈ U, Bijective (mfderiv 𝓘(ℝ, E × E) IM (F i) p)
  /-- The discs are locally finite in the manifold. -/
  locallyFinite : LocallyFinite fun i => (fun x => F i (x, 0)) '' closedBall 0 1
  /-- There are no triple points. -/
  encard_le_two : ∀ y, {p : ι × E | p.2 ∈ closedBall 0 1 ∧ F p.1 (p.2, 0) = y}.encard ≤ 2
  /-- The boundary circles contain no double points. -/
  mem_ball : ∀ z ∈ discDoublePoints fun i x => F i (x, 0), z.1.2 ∈ ball 0 1
  /-- The two sheets at a double point are transverse. -/
  transverse : ∀ z ∈ discDoublePoints fun i x => F i (x, 0), ∀ w : EM, ∃ u v : E,
    (show EM from mfderiv 𝓘(ℝ, E × E) IM (F z.1.1) (z.1.2, 0) (u, 0)) +
      (show EM from mfderiv 𝓘(ℝ, E × E) IM (F z.2.1) (z.2.2, 0) (v, 0)) = w

end Published3.FourManifold
