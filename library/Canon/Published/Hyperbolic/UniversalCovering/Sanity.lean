import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Lemmas.Links.Hyperbolic.UniversalCovering
import Canon.Lemmas.Manifold.ScaledMetric
import Canon.Published.Hyperbolic.UniversalCovering
import Canon.Published.Hyperbolic.UniversalCovering.Witnesses.Tube

/-!
# Tests for the universal covering of a hyperbolic manifold by hyperbolic space

The identity of hyperbolic space is a universal covering, and so is the orbit map of every group
that acts on hyperbolic space freely and properly discontinuously by isometries. An example is the
tube, the orbit space of the translations of the hyperbolic plane by integral distances along a
line; here the covering is not injective. Two universal coverings of one manifold differ by an
isometry of hyperbolic space, and two points have the same image exactly when such an isometry that
preserves the covering carries one to the other. The covering determines the metric. The identity
is no universal covering if the metric is multiplied by `2`.
-/

namespace Published.Hyperbolic.UniversalCoveringSanity

open scoped Manifold ContDiff
open Bundle SpaceForm Riemannian

variable {n : ℕ}

/-- The inner product of two images under the derivative of the identity of hyperbolic space. -/
theorem inner_mfderiv_id (x : upperSheet n) (v w : EuclideanSpace ℝ (Fin n)) :
    (LocalModels.metric (isLocalMetric_hyperbolic (n := n))).inner x
      (mfderiv (𝓡 n) (𝓡 n) (id : upperSheet n → upperSheet n) x v)
      (mfderiv (𝓡 n) (𝓡 n) (id : upperSheet n → upperSheet n) x w) = hyperbolicMetric x v w := by
  rw [mfderiv_id]
  exact DFunLike.congr_fun (DFunLike.congr_fun (hyperbolicMetric_eq x).symm v) w

/-- The identity of hyperbolic `n`-space is a universal covering. -/
theorem isUniversalCovering_id (n : ℕ) :
    IsUniversalCovering (M := upperSheet n) (LocalModels.metric isLocalMetric_hyperbolic) id :=
  ⟨(Homeomorph.refl (upperSheet n)).isCoveringMap, Function.surjective_id,
    (Diffeomorph.refl (𝓡 n) (upperSheet n) ∞).isLocalDiffeomorph, inner_mfderiv_id⟩

/-- The identity of hyperbolic space of positive dimension is no universal covering if the metric of
the target is multiplied by `2`. -/
theorem not_isUniversalCovering_id_scaledMetric (n : ℕ) :
    ¬ IsUniversalCovering (M := upperSheet (n + 1))
      (Manifold.scaledMetric (LocalModels.metric isLocalMetric_hyperbolic) 2 one_le_two) id := by
  rintro ⟨-, -, -, h⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin (n + 1)))
  let x : upperSheet (n + 1) := ⟨sheetParam 0, sheetParam_mem (by simp)⟩
  have h1 : 2 * hyperbolicMetric x v v = hyperbolicMetric x v v := by
    rw [← inner_mfderiv_id]
    exact (h x v v).trans (inner_mfderiv_id x v v).symm
  linarith [hyperbolicMetric_pos x hv]

attribute [local instance] locallyCompactSpace_upperSheet

/-- The orbit map of a group that acts on hyperbolic `n`-space freely and properly discontinuously
by linear maps that preserve the Lorentz form is a universal covering of the orbit space. -/
theorem exists_isUniversalCovering_orbitMap (G : Type*) [Group G] [MulAction G (upperSheet n)]
    [ProperlyDiscontinuousSMul G (upperSheet n)] [ContinuousConstSMul G (upperSheet n)]
    [IsCancelSMul G (upperSheet n)]
    (hG : ∀ k : G, ∃ A : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)),
      (∀ u v, lorentzForm n (A u) (A v) = lorentzForm n u v) ∧
        ∀ x : upperSheet n, ((k • x : upperSheet n) : EuclideanSpace ℝ (Fin (n + 1))) = A x) :
    ∃ (_ : IsManifold (𝓡 n) ∞ (MulAction.orbitRel.Quotient G (upperSheet n)))
      (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun x : MulAction.orbitRel.Quotient G (upperSheet n) => TangentSpace (𝓡 n) x)),
      IsUniversalCovering g (Quotient.mk (MulAction.orbitRel G (upperSheet n))) :=
  exists_isUniversalCovering_quotientMk G hG

section Tube

attribute [local instance] Tube.action Tube.continuousConstSMul Tube.isCancelSMul
  Tube.properlyDiscontinuousSMul

/-- The tube, the orbit space of the translations of the hyperbolic plane by integral distances
along a line, has a metric for which the orbit map is a universal covering. -/
theorem exists_isUniversalCovering_tube :
    ∃ (_ : IsManifold (𝓡 2) ∞ (MulAction.orbitRel.Quotient (Multiplicative ℤ) (upperSheet 2)))
      (g : ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
        (fun x : MulAction.orbitRel.Quotient (Multiplicative ℤ) (upperSheet 2) =>
          TangentSpace (𝓡 2) x)),
      IsUniversalCovering g (Quotient.mk (MulAction.orbitRel (Multiplicative ℤ) (upperSheet 2))) :=
  exists_isUniversalCovering_quotientMk _ fun k =>
    ⟨Tube.boost (k.toAdd : ℝ), Tube.lorentzForm_boost _, fun _ => rfl⟩

/-- The universal covering of the tube is not injective. -/
theorem not_injective_tube :
    ¬ Function.Injective (Quotient.mk (MulAction.orbitRel (Multiplicative ℤ) (upperSheet 2))) := by
  intro h
  let x : upperSheet 2 := ⟨sheetParam 0, sheetParam_mem (by simp)⟩
  have h1 : Multiplicative.ofAdd (1 : ℤ) • x = (1 : Multiplicative ℤ) • x := by
    rw [one_smul]
    exact h (Quotient.sound ⟨Multiplicative.ofAdd 1, rfl⟩)
  exact absurd (IsCancelSMul.right_cancel' _ _ _ h1) (by decide)

end Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {g g' : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}
  {p q : (SpaceForm.model .neg n).carrier → M}

/-- Two points have the same image under a universal covering exactly when an isometry of
hyperbolic space that preserves the covering carries the first to the second. -/
theorem apply_eq_apply_iff (hp : IsUniversalCovering g p)
    (x y : (SpaceForm.model .neg n).carrier) :
    p x = p y ↔
      ∃ φ : (SpaceForm.model .neg n).carrier ≃ₘ⟮𝓡 n, 𝓡 n⟯ (SpaceForm.model .neg n).carrier,
      (∀ z, p (φ z) = p z) ∧ φ x = y ∧
      ∀ (z : (SpaceForm.model .neg n).carrier) (v w : TangentSpace (𝓡 n) z),
        (SpaceForm.model .neg n).metric (φ z) (mfderiv (𝓡 n) (𝓡 n) φ z v)
          (mfderiv (𝓡 n) (𝓡 n) φ z w) = (SpaceForm.model .neg n).metric z v w := by
  refine ⟨fun h => hp.exists_isometry hp h, ?_⟩
  rintro ⟨φ, hφ, rfl, -⟩
  exact (hφ x).symm

/-- Two universal coverings of one manifold by hyperbolic space differ by an isometry of
hyperbolic space. -/
theorem exists_isometry_comp_eq (hp : IsUniversalCovering g p) (hq : IsUniversalCovering g q) :
    ∃ φ : (SpaceForm.model .neg n).carrier ≃ₘ⟮𝓡 n, 𝓡 n⟯ (SpaceForm.model .neg n).carrier,
      q ∘ φ = p ∧
      ∀ (z : (SpaceForm.model .neg n).carrier) (v w : TangentSpace (𝓡 n) z),
        (SpaceForm.model .neg n).metric (φ z) (mfderiv (𝓡 n) (𝓡 n) φ z v)
          (mfderiv (𝓡 n) (𝓡 n) φ z w) = (SpaceForm.model .neg n).metric z v w := by
  let x : upperSheet n := ⟨sheetParam 0, sheetParam_mem (by simp)⟩
  obtain ⟨y, hy⟩ := hq.2.1 (p x)
  obtain ⟨φ, h1, -, h2⟩ := hp.exists_isometry hq (x := x) hy.symm
  exact ⟨φ, funext h1, h2⟩

/-- A universal covering by hyperbolic space determines the metric of the manifold. -/
theorem inner_eq (h : IsUniversalCovering g p) (h' : IsUniversalCovering g' p) :
    g.inner = g'.inner := by
  funext m
  obtain ⟨x, rfl⟩ := h.2.1 m
  have hs : Function.Surjective (mfderiv (𝓡 n) (𝓡 n) p x) := by
    rw [← (h.2.2.1 x).mfderivToContinuousLinearEquiv_coe (by simp)]
    exact ((h.2.2.1 x).mfderivToContinuousLinearEquiv (by simp)).surjective
  ext v w
  obtain ⟨v, rfl⟩ := hs v
  obtain ⟨w, rfl⟩ := hs w
  rw [h.2.2.2, h'.2.2.2]

end Published.Hyperbolic.UniversalCoveringSanity
