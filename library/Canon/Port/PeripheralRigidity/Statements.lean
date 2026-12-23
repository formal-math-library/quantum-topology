/-
Sides with incompressible inclusion in an irreducible open set of space are rigid: statement.
-/
import Canon.Manifold.Orientation
import Canon.Manifold3.Incompressible
import Canon.Manifold3.PeripheralRigidity

/-!
# Peripheral rigidity of compact sides in Euclidean space
-/

open scoped Manifold ContDiff

namespace Port

/-- Let `M` be a connected oriented 3-manifold without boundary and `O` an open subset of `ℝ³` in
which every embedded 2-sphere bounds a ball. Let `h` be a function on `ℝ³` whose region
`{0 ≤ h}` is a compact side lying in `O`, such that every embedded 2-sphere in `{0 < h}` bounds a
ball there and discs of `O` retreat into `{0 ≤ h}`. Then `h` is peripherally rigid with respect
to `M`.

Catalogue: qt-thm-w-port-isperipherallyrigid-of-discsretreat
Convention: that discs of `O` retreat into the side is read on loops: a loop of the side that bounds a disc in `O` bounds one in the side, that is, the side is π₁-injective in `O`; no isotopy of the disc is asked for. Manifolds are smooth, Hausdorff and σ-compact. -/
theorem isPeripherallyRigid_of_discsRetreat {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
    [SigmaCompactSpace M] [ConnectedSpace M] (_oM : Manifold.Orientation (𝓡 3) M)
    {O : Set (EuclideanSpace ℝ (Fin 3))} (hO : IsOpen O) (hOb : Manifold3.IsIrreducible O)
    {h : EuclideanSpace ℝ (Fin 3) → ℝ} (hh : Manifold3.IsCompactSide h)
    (hb : Manifold3.IsIrreducible {x | 0 < h x}) (hsub : {x | 0 ≤ h x} ⊆ O)
    (hr : Manifold3.IsPi1Injective {x : O | 0 ≤ h x}) :
    Manifold3.IsPeripherallyRigid M h :=
  sorry

end Port
