import Canon.TopManifold.HomologyBall
import Canon.AlgebraicTopology.HomologySphere.Sanity
import Canon.Lemmas.FoxMilnor.Ball.DiscComplement
import Canon.Lemmas.SingularHomology.HomologyOfPoint
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.DoubledEndpoint
import Canon.Lemmas.TopManifold.HomologyBallBoundary
import Canon.Manifold.Models.ClosedBall
import Canon.Models.Annulus.Manifold
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Equiv

/-!
# Integral homology balls: examples and first properties

The closed unit ball of `ℝⁿ`, with the atlas of `Manifold.ClosedBall`, is an integral homology
`n`-ball, and so is the unit interval with Mathlib's atlas; the boundary of the closed unit ball
of `ℝⁿ⁺¹` has the homology of the `n`-sphere.  Four spaces with an atlas of half-space charts
fail, each for one clause of the definition: the closed half-space, which is contractible but
not compact; two disjoint closed balls, which are not connected; the annulus `S¹ × [0, 1]`, a
compact connected surface with `H_1 ≅ ℤ`; and the interval with a doubled end point, which is
compact and contractible but not Hausdorff.

The definition is unfolded to the homology groups themselves and to the homology of the closed
ball; its clause of second countability follows from the others.  An integral homology ball is
a manifold in the sense of `TopManifold.IsTopologicalManifold`, it is path-connected, its
fundamental group is perfect and its boundary is not empty; the notion does not depend on the
atlas and is invariant under homeomorphism.  The complement of a slice disc in an integral
homology `4`-ball has the homology of a circle, which is what the Fox–Milnor theorem uses.
-/

namespace TopManifold

universe u

open scoped Manifold
open AlgebraicTopology

section Unfolding

variable {n : ℕ} [NeZero n] {X : Type u} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace n) X]

/-- Second countability is automatic: a compact space with an atlas of half-space charts is
covered by finitely many chart domains, each second countable. -/
theorem secondCountableTopology_of_compactSpace (n : ℕ) [NeZero n] (X : Type u)
    [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace n) X] [CompactSpace X] :
    SecondCountableTopology X :=
  haveI : SecondCountableTopology (EuclideanHalfSpace n) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin n) // 0 ≤ x 0})
  ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace n) X

/-- Value: an integral homology ball is a compact Hausdorff space with an atlas of half-space
charts, with `H_0(X; ℤ) ≅ ℤ` and `H_k(X; ℤ) = 0` for `k > 0`. -/
theorem isIntegralHomologyBall_iff :
    IsIntegralHomologyBall n X ↔ T2Space X ∧ CompactSpace X ∧
      Nonempty (singularHomology ℤ 0 X ≃ₗ[ℤ] ℤ) ∧
        ∀ k : ℕ, k ≠ 0 → Subsingleton (singularHomology ℤ k X) :=
  ⟨fun h => ⟨h.t2Space, h.compactSpace, (hasHomologyOfPoint_iff ℤ X).1 h.hasHomologyOfPoint⟩,
    fun h => ⟨h.1, haveI := h.2.1; secondCountableTopology_of_compactSpace n X, h.2.1,
      (hasHomologyOfPoint_iff ℤ X).2 h.2.2⟩⟩

/-- The notion of the source: a compact Hausdorff manifold with boundary whose integral
homology is, degree by degree, that of the closed unit ball of `ℝⁿ`. -/
theorem isIntegralHomologyBall_iff_closedBall :
    IsIntegralHomologyBall n X ↔ T2Space X ∧ SecondCountableTopology X ∧ CompactSpace X ∧
      ∀ k : ℕ, Nonempty (singularHomology ℤ k X ≃ₗ[ℤ]
        singularHomology ℤ k (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) :=
  ⟨fun h => ⟨h.t2Space, h.secondCountableTopology, h.compactSpace,
      (hasHomologyOfPoint_iff_closedBall ℤ n X).1 h.hasHomologyOfPoint⟩,
    fun h => ⟨h.1, h.2.1, h.2.2.1, (hasHomologyOfPoint_iff_closedBall ℤ n X).2 h.2.2.2⟩⟩

end Unfolding

section Examples

/-- Example: the closed unit ball of `ℝⁿ`, the model; for `n = 4` it is the ball `D⁴` of the
source. -/
theorem isIntegralHomologyBall_closedBall (n : ℕ) [NeZero n] :
    IsIntegralHomologyBall n (Manifold.ClosedBall n) :=
  ⟨inferInstance, inferInstance, inferInstance, hasHomologyOfPoint_closedBall ℤ n⟩

/-- The case of the source: the closed unit ball `D⁴` of `ℝ⁴`, whose boundary is the sphere
`S³`, is an integral homology `4`-ball. -/
theorem isIntegralHomologyBall_four_closedBall :
    IsIntegralHomologyBall 4 (Manifold.ClosedBall 4) :=
  isIntegralHomologyBall_closedBall 4

/-- Example: the unit interval, with Mathlib's atlas, is an integral homology `1`-ball. -/
theorem isIntegralHomologyBall_unitInterval : IsIntegralHomologyBall 1 (Set.Icc (0 : ℝ) 1) :=
  haveI := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, Set.left_mem_Icc.2 zero_le_one⟩
  ⟨inferInstance, inferInstance, inferInstance, hasHomologyOfPoint_of_contractibleSpace ℤ _⟩

/-- Example: every compact Hausdorff contractible manifold with boundary is an integral
homology ball. -/
theorem isIntegralHomologyBall_of_contractibleSpace (n : ℕ) [NeZero n] (X : Type u)
    [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace n) X] [T2Space X] [CompactSpace X]
    [ContractibleSpace X] : IsIntegralHomologyBall n X :=
  ⟨inferInstance, secondCountableTopology_of_compactSpace n X, inferInstance,
    hasHomologyOfPoint_of_contractibleSpace ℤ X⟩

end Examples

section Properties

variable {n : ℕ} [NeZero n] {X : Type u} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace n) X]

/-- Property: an integral homology ball is path-connected; in particular it is not empty. -/
theorem IsIntegralHomologyBall.pathConnectedSpace (h : IsIntegralHomologyBall n X) :
    PathConnectedSpace X :=
  HasHomologyOfPoint.pathConnectedSpace ℤ h.hasHomologyOfPoint

/-- Property: the fundamental group of an integral homology ball is perfect, because the first
homology vanishes. -/
theorem IsIntegralHomologyBall.subsingleton_abelianization (h : IsIntegralHomologyBall n X)
    (x : X) : Subsingleton (Abelianization (FundamentalGroup X x)) :=
  h.hasHomologyOfPoint.subsingleton_abelianization x

/-- Property: an integral homology ball is a manifold with boundary in the sense of the
source, a second countable Hausdorff space in which every point has a chart. -/
theorem IsIntegralHomologyBall.isTopologicalManifold (h : IsIntegralHomologyBall n X) :
    IsTopologicalManifold n X :=
  haveI := h.t2Space
  haveI := h.secondCountableTopology
  IsTopologicalManifold.of_chartedSpace

/-- Property: the notion is invariant under homeomorphism, whatever the two atlases. -/
theorem isIntegralHomologyBall_congr {Y : Type u} [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace n) Y] (e : X ≃ₜ Y) :
    IsIntegralHomologyBall n X ↔ IsIntegralHomologyBall n Y :=
  ⟨fun h => ⟨haveI := h.t2Space; e.t2Space,
      haveI := h.secondCountableTopology; e.symm.secondCountableTopology,
      haveI := h.compactSpace; e.compactSpace,
      (hasHomologyOfPoint_congr ℤ e).1 h.hasHomologyOfPoint⟩,
    fun h => ⟨haveI := h.t2Space; e.symm.t2Space,
      haveI := h.secondCountableTopology; e.secondCountableTopology,
      haveI := h.compactSpace; e.symm.compactSpace,
      (hasHomologyOfPoint_congr ℤ e).2 h.hasHomologyOfPoint⟩⟩

end Properties

section Boundary

/-- Property: an integral homology ball has a boundary point, so no closed manifold is an
integral homology ball: a closed manifold with vanishing first homology carries a fundamental
class in its top degree. -/
theorem IsIntegralHomologyBall.boundary_nonempty {n : ℕ} [NeZero n] {X : Type}
    [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace n) X]
    (h : IsIntegralHomologyBall n X) : ((𝓡∂ n).boundary X).Nonempty :=
  haveI := h.t2Space
  haveI := h.secondCountableTopology
  haveI := h.compactSpace
  boundary_nonempty_of_hasHomologyOfPoint h.hasHomologyOfPoint

end Boundary

section SliceDisc

open CategoryTheory in
/-- Property of the source: the complement of a slice disc in an integral homology `4`-ball has
the homology of a circle: it is path-connected, its first homology is infinite cyclic and its
higher homology vanishes. -/
theorem IsIntegralHomologyBall.homology_compl_of_isSliceDisc {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] (h : IsIntegralHomologyBall 4 X) {D K : Set X}
    (hD : IsSliceDisc D K) :
    IsPathConnected Dᶜ ∧
      Nonempty (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of ↥Dᶜ) ≃+ ℤ) ∧
      ∀ k, 2 ≤ k → Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of ↥Dᶜ)) :=
  haveI := h.t2Space
  ⟨FoxMilnor.isPathConnected_compl_of_isSliceDisc h.hasHomologyOfPoint.isAcyclic_univ hD,
    FoxMilnor.nonempty_homology_one_compl_addEquiv_of_isSliceDisc
      h.hasHomologyOfPoint.isAcyclic_univ hD,
    FoxMilnor.subsingleton_homology_compl_of_isSliceDisc h.hasHomologyOfPoint.isAcyclic_univ hD⟩

end SliceDisc

section ModelBoundary

/-- The boundary of the closed unit ball of `ℝⁿ`, as a manifold with boundary, is homeomorphic
to the unit sphere. -/
noncomputable def boundaryClosedBallHomeomorph (n : ℕ) [NeZero n] :
    ↥((𝓡∂ n).boundary (Manifold.ClosedBall n)) ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 where
  toFun x := ⟨x.1.val, mem_sphere_zero_iff_norm.2
    ((Set.ext_iff.1 Manifold.ClosedBall.boundary_eq x.1).1 x.2)⟩
  invFun y := ⟨Manifold.ClosedBall.mk y.1 (mem_sphere_zero_iff_norm.1 y.2).le,
    (Set.ext_iff.1 Manifold.ClosedBall.boundary_eq _).2 (mem_sphere_zero_iff_norm.1 y.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    (Manifold.ClosedBall.continuous_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- Value: the boundary of the model ball `Dⁿ⁺¹` is an integral homology `n`-sphere; for `n = 3`
this is the homology `3`-sphere `Y = ∂X` of the source. -/
theorem hasHomologyOfSphere_boundary_closedBall (n : ℕ) :
    HasHomologyOfSphere ℤ n ↥((𝓡∂ (n + 1)).boundary (Manifold.ClosedBall (n + 1))) :=
  (hasHomologyOfSphere_congr ℤ (boundaryClosedBallHomeomorph (n + 1))).2
    (hasHomologyOfSphere_sphere ℤ n)

/-- The pair of the source: the closed unit ball `Dⁿ⁺¹` is an integral homology ball and its
boundary, the sphere `Sⁿ`, is an integral homology sphere; for `n = 3` this is the homology
`3`-sphere `Y = S³` bounding the integral homology `4`-ball `X = D⁴`. -/
theorem isIntegralHomologyBall_closedBall_and_hasHomologyOfSphere_boundary (n : ℕ) :
    IsIntegralHomologyBall (n + 1) (Manifold.ClosedBall (n + 1)) ∧
      HasHomologyOfSphere ℤ n ↥((𝓡∂ (n + 1)).boundary (Manifold.ClosedBall (n + 1))) :=
  ⟨isIntegralHomologyBall_closedBall (n + 1), hasHomologyOfSphere_boundary_closedBall n⟩

end ModelBoundary

section NonExamples

/-- The closed half-space is not compact: its points `(r, 0, …, 0)` with `r ≥ 0` leave every
bounded set. -/
theorem not_compactSpace_euclideanHalfSpace (n : ℕ) [NeZero n] :
    ¬ CompactSpace (EuclideanHalfSpace n) := fun h => by
  have hf : Continuous fun y : EuclideanHalfSpace n => y.1 0 := by fun_prop
  obtain ⟨y, -, hy⟩ := (isCompact_univ (X := EuclideanHalfSpace n)).exists_isMaxOn
    Set.univ_nonempty hf.continuousOn
  have hz := hy (Set.mem_univ (⟨y.1 + EuclideanSpace.single 0 1, by
    have := y.2
    simp only [PiLp.add_apply, PiLp.single_apply, if_true]
    linarith⟩ : EuclideanHalfSpace n))
  simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.single_apply, if_true] at hz
  linarith

/-- Non-example: the closed half-space itself, with the identity chart.  It is a contractible
manifold with boundary, but it is not compact. -/
theorem not_isIntegralHomologyBall_euclideanHalfSpace (n : ℕ) [NeZero n] :
    ¬ IsIntegralHomologyBall n (EuclideanHalfSpace n) := fun h =>
  not_compactSpace_euclideanHalfSpace n h.compactSpace

/-- Non-example: a disjoint union of two non-empty manifolds with boundary is not connected. -/
theorem not_isIntegralHomologyBall_sum (n : ℕ) [NeZero n] (X Y : Type u) [TopologicalSpace X]
    [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace n) X]
    [ChartedSpace (EuclideanHalfSpace n) Y] [Nonempty X] [Nonempty Y] :
    ¬ IsIntegralHomologyBall n (X ⊕ Y) := fun h =>
  not_hasHomologyOfPoint_sum ℤ X Y h.hasHomologyOfPoint

/-- Non-example: two disjoint closed balls, a compact manifold with boundary whose homology
vanishes in positive degrees. -/
theorem not_isIntegralHomologyBall_closedBall_sum (n : ℕ) [NeZero n] :
    ¬ IsIntegralHomologyBall n (Manifold.ClosedBall n ⊕ Manifold.ClosedBall n) :=
  haveI : Nonempty (Manifold.ClosedBall n) := ⟨Manifold.ClosedBall.mk 0 (by simp)⟩
  not_isIntegralHomologyBall_sum n _ _

open Canon.Models.Annulus in
/-- Non-example: the annulus `S¹ × [0, 1]`.  It is a compact connected surface with boundary,
but it has the homotopy type of the circle, whose first homology is `ℤ`. -/
theorem not_isIntegralHomologyBall_annulus : ¬ IsIntegralHomologyBall 2 Ann := fun h => by
  have := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, Set.left_mem_Icc.2 zero_le_one⟩
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit unitInterval
  exact not_hasHomologyOfPoint_sphere ℤ 1 ((hasHomologyOfPoint_congr ℤ circHomeo).1
    (HasHomologyOfPoint.of_homotopyEquiv ℤ
      (((ContinuousMap.HomotopyEquiv.refl Circ).prodCongr e).trans
        (Homeomorph.prodPUnit Circ).toHomotopyEquiv) h.hasHomologyOfPoint))

/-- Non-example: the unit interval with a doubled end point.  It is compact, second countable
and contractible, and it has an atlas of half-space charts, but it is not Hausdorff. -/
theorem not_isIntegralHomologyBall_doubledEndpoint :
    ¬ IsIntegralHomologyBall 1 DoubledEndpoint := fun h =>
  DoubledEndpoint.not_t2Space h.t2Space

end NonExamples

end TopManifold
