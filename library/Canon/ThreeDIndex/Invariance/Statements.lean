/-
The 3D index as an invariant of cusped hyperbolic 3-manifolds.
-/
import Canon.Manifold3.BoundaryTori
import Canon.ThreeDIndex.Index
import Canon.ThreeDIndex.Invariance
import Canon.ThreeDIndex.MoveSequence
import Canon.ThreeDIndex.PeripheralClass
import Canon.ThreeDIndex.Subordinate

/-!
# Topological invariance of the 3D index
-/

open scoped Manifold

universe u

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M]
  {M' : Type*} [TopologicalSpace M'] [T2Space M'] [CompactSpace M'] [ConnectedSpace M']
  [ChartedSpace (EuclideanHalfSpace 3) M']

/-- **Topological invariance of the 3D index.**  Let the interiors of `M` and `M'`, compact with
boundary `r` and `r'` tori, be cusped hyperbolic 3-manifolds.
(0) Every cusped hyperbolic 3-manifold is the interior of a compact manifold whose boundary is a
non-empty union of tori.
(i) Triangulations subordinate to the Epstein–Penner decomposition exist, and each is 1-efficient,
with as many edges as tetrahedra.  (ii) Any two are connected by 2–3, 3–2, 0–2 and 2–0 moves
through 1-efficient triangulations.  (iii) Their indices are defined and take equal values at
equal peripheral classes, and more generally, for an orientation-preserving homeomorphism `f` from
`M` to `M'`, the value at `x` on `M` is the value at `f_* x` on `M'`.

Catalogue: qt-thm-w-topological-invariance-of-the-3d-index-via-epste
First proved or stated (we believe): Garoufalidis, Hodgson, Rubinstein, Segerman (2013), 1-efficient triangulations and the index of a cusped hyperbolic 3-manifold.
See more: ghrs-1-efficient-triangulations p.5
Convention: `M`, `M'` are the compact manifolds with torus boundary whose interiors are hyperbolic; `f` is on them, to act on `H₁(∂M)`, restricting to `f₀`; classes are singular ones on the boundary; the index at a class sums over edge weights modulo cusp relations, any representatives, as on basic edges. -/
theorem threeDIndex_topological_invariance
    {r : ℕ} (hM : Nonempty (Manifold3.BoundaryTori M r))
    (S : Hyperbolic.CompleteStructure ↥((𝓡∂ 3).interior M)) (hS : S.IsCuspedManifold)
    {r' : ℕ} (hM' : Nonempty (Manifold3.BoundaryTori M' r'))
    (S' : Hyperbolic.CompleteStructure ↥((𝓡∂ 3).interior M')) (hS' : S'.IsCuspedManifold) :
    (∀ (X : Type u) [TopologicalSpace X] (R : Hyperbolic.CompleteStructure X),
      R.IsCuspedManifold →
        ∃ (N : Type u) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanHalfSpace 3) N),
          T2Space N ∧ CompactSpace N ∧ ConnectedSpace N ∧
            Nonempty (↥((𝓡∂ 3).interior N) ≃ₜ X) ∧
              ∃ k, 0 < k ∧ Nonempty (Manifold3.BoundaryTori N k)) ∧
    ((∃ T : GluedTetrahedra M, T.IsSubordinate S) ∧
      ∀ T : GluedTetrahedra M, T.IsSubordinate S → T.IsTorusCusped ∧ T.IsOneEfficient ∧
        Fintype.card T.Edge = Fintype.card T.Tet) ∧
    (∀ T T₁ : GluedTetrahedra M, T.IsSubordinate S → T₁.IsSubordinate S →
      T.IsMoveConnected T₁) ∧
    (∀ T T₁ : GluedTetrahedra M, T.IsSubordinate S → T₁.IsSubordinate S → ∀ x,
      (∃! x₁, T.IsImageClass (Homeomorph.refl M) T₁ x x₁) ∧
        ∀ x₁, T.IsImageClass (Homeomorph.refl M) T₁ x x₁ →
          ∃ I, T.IsPeripheralIndex x I ∧ T₁.IsPeripheralIndex x₁ I) ∧
    ∀ (f : M ≃ₜ M') (f₀ : C(↥((𝓡∂ 3).interior M), ↥((𝓡∂ 3).interior M'))),
      (∀ p : ↥((𝓡∂ 3).interior M), (f₀ p : M') = f p) → S.PreservesOrientation S' f₀ →
      ∀ (T : GluedTetrahedra M) (T' : GluedTetrahedra M'),
        T.IsSubordinate S → T'.IsSubordinate S' → ∀ x,
          (∃! x', T.IsImageClass f T' x x') ∧
            ∀ x', T.IsImageClass f T' x x' →
              ∃ I, T.IsPeripheralIndex x I ∧ T'.IsPeripheralIndex x' I := sorry

end TuraevViro.GluedTetrahedra
