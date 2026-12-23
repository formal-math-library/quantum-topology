/-
The Reshetikhin–Turaev invariant of the Drinfeld centre is the state sum invariant: statement.
-/
import Canon.FieldTheory.MaxCyclotomicReal.ToReal
import Canon.ReshetikhinTuraev.Invariant
import Canon.StateSum.ManifoldInvariant
import Canon.TensorCat.DrinfeldCenter.InducedPivotal
import Canon.TensorCat.PivotalTwist
import Canon.TensorCat.PositiveSpherical
import Canon.TensorCat.SemisimpleSpherical
import Canon.TensorCat.SphericalFusion
import Canon.TensorCat.Unitary
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# State sum invariants and Reshetikhin–Turaev invariants of closed 3-manifolds

* The theorem of Turaev and Virelizier: for a spherical fusion category `D` of non-zero
  dimension, the Reshetikhin–Turaev invariant of the Drinfeld centre of `D` is the state sum
  invariant of `D`.
* The theorem of Turaev: for a modular category, the state sum invariant of a closed
  connected oriented 3-manifold is the product of its Reshetikhin–Turaev invariant and that of
  the manifold with the opposite orientation; for a unitary modular category it is the square
  of the absolute value of the Reshetikhin–Turaev invariant.
-/

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe w v u

namespace StateSum

/-- **The theorem of Turaev and Virelizier.**  Let `D` be a spherical fusion category over an
algebraically closed field `k` (`TensorCat.IsSphericalFusion`; that it is then also an additive
spherical category over `k`, the setting of `dim D`, follows from that and is no further
condition)
whose dimension `dim D`, the sum of the squares of the dimensions of its simple objects, one
from each isomorphism class, is not zero, and let `M` be a closed oriented 3-manifold, connected
or not.  The Drinfeld centre of `D` has an additive structure and a `k`-linear structure
inherited from `D`, in which sums and scalar multiples of morphisms of the centre are those of
`D` (`TensorCat.DrinfeldCenter.IsInherited`), and with every such pair of structures, for the
pivotal structure that the centre inherits from `D`, the induced pivotal structure
`TensorCat.DrinfeldCenter.inducedPivotal`, which assigns to an object of the centre the pivot
of its underlying object, there is a scalar that is at once the only Reshetikhin–Turaev
invariant of `M` for the centre with its braiding and the twist of that pivotal structure,
computed with the scalar `dim D` as square root of the dimension `(dim D)²` of the centre (the
product over the components of `M` of the surgery invariants), and the only state sum invariant
of `M` for `D`.  The two invariants are those normalised to take the value `(dim D)⁻¹` on the
3-sphere.

Catalogue: qt-thm-turaev-virelizier-theorem
Convention: the instance `IsAdditiveSpherical k D`, in which `dim D` is written, is implied by `IsSphericalFusion k D` and restricts nothing; the centre has the inherited pivotal structure, and both invariants are 1/dim D on the 3-sphere.
First proved or stated (we believe): Turaev, Virelizier (2010), On two approaches to 3-dimensional TQFTs [first proof]; Kirillov, Balsam (2010), Turaev-Viro invariants as an extended TQFT [different proof in characteristic zero]; Balsam (2010), Turaev-Viro invariants as an extended TQFT II and III [continuation of that proof]. -/
theorem isInvariant_drinfeldCenter_iff_isManifoldInvariant (k : Type w) [Field k]
    [IsAlgClosed k] (D : Type u) [Category.{v} D] [Preadditive D] [Linear k D]
    [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D] [RigidCategory D]
    [PivotalCategoryB D] [IsAdditiveSpherical k D] [TensorCat.IsSphericalFusion k D]
    (hdim : IsAdditiveSpherical.categoryDim k D ≠ 0)
    (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
    [BoundarylessManifold (𝓡∂ 3) M] (o : Manifold.Orientation (𝓡∂ 3) M) :
    (∃ (_ : Preadditive (TensorCat.DrinfeldCenter D))
        (_ : Linear k (TensorCat.DrinfeldCenter D)), TensorCat.DrinfeldCenter.IsInherited k D) ∧
      ∀ [Preadditive (TensorCat.DrinfeldCenter D)] [Linear k (TensorCat.DrinfeldCenter D)],
        TensorCat.DrinfeldCenter.IsInherited k D →
        letI : PivotalCategoryB (TensorCat.DrinfeldCenter D) :=
          TensorCat.DrinfeldCenter.inducedPivotal D
        ∃ z : k,
          (∀ z' : k, ReshetikhinTuraev.IsInvariant k
              (TensorCat.pivotalTwist (TensorCat.DrinfeldCenter D) pivotalIso pivotalIso_naturality)
              (IsAdditiveSpherical.categoryDim k D) M o z' ↔ z' = z) ∧
          ∀ z' : k, IsManifoldInvariant k D M o z' ↔ z' = z :=
  sorry

/-- **The state sum invariant of a modular category.**  Let `C` be a modular category over a
field `k`, in the sense of Turaev: a braided fusion category over `k` whose simple objects have
only the scalars as endomorphisms (which is automatic when `k` is algebraically closed), with
a pivotal structure whose twist `θ` is a ribbon structure with non-degenerate S-matrix.  Let
`D` be a square root in `k` of its dimension, and let `M` be a closed connected oriented
3-manifold, with orientation `o`; let `o'` be the opposite orientation, the one for which the
identity map of `M` reverses orientation.  Then the manifold `M` has exactly one
Reshetikhin–Turaev invariant `r` (normalised by `D`, so that the 3-sphere has the invariant
`D⁻¹`), the manifold `-M`, which is `M` with the orientation `o'`, has exactly one
Reshetikhin–Turaev invariant `r'`, and `M` has exactly one state sum invariant for `C` with its
pivotal structure (normalised so that the 3-sphere has the invariant `(dim C)⁻¹`), which is
`r * r'`.

If moreover `k = ℂ`, the category is unitary (a unitary braided fusion category) and the pivotal
structure is positive (it is spherical and all simple objects have positive dimensions: it is
the spherical structure that a unitary category carries), then `r'` is the complex conjugate of
`r`, and the state sum invariant of `M` is `|r|²`.

Convention: over a ground field that need not be algebraically closed, the simple objects of a modular category are taken in the sense of Turaev, with only the scalars as endomorphisms; the normalisations are those of Turaev's book, the 3-sphere having the invariants `D⁻¹` and `(dim C)⁻¹`.

Catalogue: qt-thm-turaev-viro-invariant-equals-reshetikhin-turaev-invariant-2
First proved or stated (we believe): Walker (1991), On Witten's 3-manifold invariants [quantum sl2]; Turaev (1994), Quantum Invariants of Knots and 3-Manifolds [unimodal modular categories]; Turaev, Virelizier (2010), On two approaches to 3-dimensional TQFTs [all modular categories, algebraically closed field]. -/
theorem isManifoldInvariant_iff_eq_mul_isInvariant_neg :
    (∀ (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
      [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
      [RightRigidCategory C] [PivotalCategoryB C]
      (_ : TensorCat.IsModular k (TensorCat.pivotalTwist C pivotalIso pivotalIso_naturality))
      (_ : ∀ X : C, Simple X → IsSimpleObject k X) (D : k)
      (_ : D ^ 2 = TensorCat.premodularDim k (TensorCat.pivotalTwist C
        pivotalIso pivotalIso_naturality))
      (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
      [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M] (o o' : Manifold.Orientation (𝓡∂ 3) M)
      (_ : o.Reverses o' id),
      ∃ r r' : k,
        (∀ z : k, ReshetikhinTuraev.IsInvariant k (TensorCat.pivotalTwist C
          pivotalIso pivotalIso_naturality) D M o z ↔ z = r) ∧
        (∀ z : k,
          ReshetikhinTuraev.IsInvariant k (TensorCat.pivotalTwist C
            pivotalIso pivotalIso_naturality) D M o' z ↔ z = r') ∧
        ∀ z : k, IsManifoldInvariant k C M o z ↔ z = r * r') ∧
    ∀ (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
      [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] [RightRigidCategory C]
      [PivotalCategoryB C] [TensorCat.IsFusion ℂ C] [TensorCat.DaggerCategory C]
      [TensorCat.IsUnitaryBraidedFusion C]
      (_ : TensorCat.IsModular ℂ (TensorCat.pivotalTwist C pivotalIso pivotalIso_naturality))
      (_ : TensorCat.IsPositiveSpherical maxCyclotomicReal.toReal C) (D : ℂ)
      (_ : D ^ 2 = TensorCat.premodularDim ℂ (TensorCat.pivotalTwist C
        pivotalIso pivotalIso_naturality))
      (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
      [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M] (o o' : Manifold.Orientation (𝓡∂ 3) M)
      (_ : o.Reverses o' id),
      ∃ r : ℂ,
        (∀ z : ℂ, ReshetikhinTuraev.IsInvariant ℂ (TensorCat.pivotalTwist C
          pivotalIso pivotalIso_naturality) D M o z ↔ z = r) ∧
        (∀ z : ℂ, ReshetikhinTuraev.IsInvariant ℂ (TensorCat.pivotalTwist C
          pivotalIso pivotalIso_naturality) D M o' z ↔
          z = starRingEnd ℂ r) ∧
        ∀ z : ℂ, IsManifoldInvariant ℂ C M o z ↔ z = ((‖r‖ ^ 2 : ℝ) : ℂ) :=
  sorry

end StateSum
