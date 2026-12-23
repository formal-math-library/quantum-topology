/-
Tests for strongly reversible links.
-/
import Canon.Knot.Standard
import Canon.Knot.Torus
import Canon.Lemmas.Links2.CoordinateScaling
import Canon.Lemmas.Links2.StrongReversal
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Published2.StrongReversal

/-!
# Tests for strongly reversible links

A strong reversal fixes exactly two points of each component.  The half-turn about the first axis of
three-space is a strong reversal of the standard unknot, of the trivial links, of the Hopf link and
of the trefoil.  The half-turn about the third axis is no strong reversal of the unknot, whose
direction it keeps, and neither is a reflection, which changes the orientation of space.

So these links are strongly reversible, and so are the torus knots in the three-sphere, where the
conjugation reverses them.  The unit circle is not strongly reversible as a knot in the plane.
-/

namespace Published2.StrongReversalTest

open Diagram
open Real (pi)
open scoped Manifold ContDiff

/-- A strong reversal fixes exactly two points of each component. -/
theorem ncard_fixed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] {n : ℕ} {o : Manifold.Orientation I M}
    {L : Knot.Link I M n} {τ : M → M} (h : IsStrongReversal o L τ) (i : Fin n) :
    {x ∈ Set.range (L i) | τ x = x}.ncard = 2 := by
  obtain ⟨θ, hθ, hL⟩ := h.reverses i
  let g : ℝ → ℝ := fun t => θ t + t
  have hg : StrictMono g := θ.strictMono.add strictMono_id
  have hper : ∀ (k : ℤ) t, g (t + k * (2 * pi)) = g t + 2 * (k * (2 * pi)) := fun k t => by
    have h1 : Function.Periodic (fun t => g t - 2 * t) (2 * pi) := fun t => by
      show θ _ + _ - _ = θ t + t - _
      rw [hθ]
      ring
    have h2 : g (t + k * (2 * pi)) - 2 * (t + k * (2 * pi)) = g t - 2 * t := h1.int_mul k t
    linarith
  have hsurj : Function.Surjective g := (θ.continuous.add continuous_id).surjective
    (θ.tendsto_atTop.atTop_add_atTop Filter.tendsto_id)
    (θ.tendsto_atBot.atBot_add_atBot Filter.tendsto_id)
  obtain ⟨a, ha⟩ := hsurj 0
  obtain ⟨b, hb⟩ := hsurj (2 * pi)
  have hL' : ∀ s t, L i s = L i t ↔ ∃ k : ℤ, s = t + k * (2 * pi) := fun s t =>
    ⟨fun h => (L.injective h).2.imp fun k hk => by linarith, fun ⟨k, hk⟩ =>
      hk ▸ (L.periodic i).int_mul k t⟩
  have hfix : ∀ t, τ (L i t) = L i t ↔ ∃ k : ℤ, g t = k * (2 * pi) := fun t => by
    rw [hL, hL']
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨-k, show θ t + t = _ by push_cast; linarith⟩
    · rintro ⟨k, hk⟩
      exact ⟨-k, by push_cast; linarith [show θ t + t = _ from hk]⟩
  have hab : L i a ≠ L i b := fun hab => by
    obtain ⟨k, hk⟩ := (hL' _ _).1 hab
    have h1 := hper k b
    rw [← hk, ha, hb] at h1
    have h2 : ((1 + 2 * k : ℤ) : ℝ) * (2 * pi) = 0 := by push_cast; linarith
    rcases mul_eq_zero.1 h2 with h3 | h3
    · have : 1 + 2 * k = 0 := by exact_mod_cast h3
      omega
    · linarith [Real.pi_pos]
  rw [Set.ncard_eq_two]
  refine ⟨L i a, L i b, hab, ?_⟩
  ext x
  constructor
  · rintro ⟨⟨t, rfl⟩, ht⟩
    obtain ⟨k, hk⟩ := (hfix t).1 ht
    obtain ⟨m, rfl | rfl⟩ := k.even_or_odd'
    · refine .inl ((hL' _ _).2 ⟨m, hg.injective ?_⟩)
      rw [hk, hper, ha]
      push_cast
      ring
    · refine .inr ((hL' _ _).2 ⟨m, hg.injective ?_⟩)
      rw [hk, hper, hb]
      push_cast
      ring
  · rintro (rfl | rfl)
    · exact ⟨⟨a, rfl⟩, (hfix a).2 ⟨0, by simp [ha]⟩⟩
    · exact ⟨⟨b, rfl⟩, (hfix b).2 ⟨1, by simp [hb]⟩⟩

/-- A strong reversal is a diffeomorphism. -/
theorem exists_diffeomorph {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] {n : ℕ} {o : Manifold.Orientation I M}
    {L : Knot.Link I M n} {τ : M → M} (h : IsStrongReversal o L τ) :
    ∃ φ : M ≃ₘ⟮I, I⟯ M, ⇑φ = τ :=
  ⟨⟨h.involutive.toPerm τ, h.contMDiff, h.contMDiff⟩, rfl⟩

/-- The half-turn about the first axis reverses a link that is parametrised symmetrically. -/
theorem isStrongReversal_of_symmetric {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (h : ∀ i t, scale ![1, -1, -1] (L i t) = L i (-t)) :
    IsStrongReversal (Manifold.Orientation.euclidean 3) L (scale ![1, -1, -1]) := by
  refine ⟨(scale _).contDiff.contMDiff, fun x => ?_, (preserves_scale _).2 (by simp), fun i =>
    ⟨OrderIso.refl ℝ, fun t => rfl, h i⟩⟩
  ext i
  fin_cases i <;> simp [scale_apply]

/-- The unit circle of the plane is strongly reversible. -/
theorem isStrongReversal_unknot :
    IsStrongReversal (Manifold.Orientation.euclidean 3) Knot.unknot (scale ![1, -1, -1]) := by
  refine isStrongReversal_of_symmetric fun i t => ?_
  ext k
  fin_cases k <;> simp [scale_apply, Knot.unknot, Knot.unknotCurve]

/-- The trivial links are strongly reversible. -/
theorem isStrongReversal_trivialLink (n : ℕ) :
    IsStrongReversal (Manifold.Orientation.euclidean 3) (Knot.trivialLink n)
      (scale ![1, -1, -1]) := by
  refine isStrongReversal_of_symmetric fun i t => ?_
  ext k
  fin_cases k <;> simp [scale_apply, Knot.trivialLink, Knot.latticeCircle, neg_div]

/-- The Hopf link is strongly reversible. -/
theorem isStrongReversal_hopfLink :
    IsStrongReversal (Manifold.Orientation.euclidean 3) Knot.hopfLink (scale ![1, -1, -1]) := by
  refine isStrongReversal_of_symmetric fun i t => ?_
  ext k
  fin_cases i <;> fin_cases k <;> simp [scale_apply, Knot.hopfLink, Knot.hopfCurve]

/-- The trefoil is strongly reversible. -/
theorem isStrongReversal_leftTrefoil :
    IsStrongReversal (Manifold.Orientation.euclidean 3) Knot.leftTrefoil (scale ![1, -1, -1]) := by
  refine isStrongReversal_of_symmetric fun i t => ?_
  ext k
  fin_cases k <;> simp [scale_apply, Knot.leftTrefoil, Knot.trefoilCurve]

/-- The half-turn of the unit circle in its plane keeps the direction: it is no strong reversal. -/
theorem not_isStrongReversal_rotation :
    ¬ IsStrongReversal (Manifold.Orientation.euclidean 3) Knot.unknot (scale ![-1, -1, 1]) := by
  intro h
  have h1 : {x ∈ Set.range (Knot.unknot 0) | scale ![-1, -1, 1] x = x} = ∅ := by
    refine Set.eq_empty_of_forall_notMem ?_
    rintro _ ⟨⟨t, rfl⟩, ht⟩
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) ht
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) ht
    simp [scale_apply, Knot.unknot, Knot.unknotCurve] at h0 h1
    nlinarith [Real.sin_sq_add_cos_sq t]
  have h2 := ncard_fixed h 0
  rw [h1, Set.ncard_empty] at h2
  exact absurd h2 (by norm_num)

/-- The reflection in a plane through the axis of the unit circle reverses the circle, but it does
not preserve the orientation of space. -/
theorem not_isStrongReversal_reflection :
    ¬ IsStrongReversal (Manifold.Orientation.euclidean 3) Knot.unknot (scale ![1, -1, 1]) := by
  intro h
  have h1 := (preserves_scale _).1 h.preserves
  simp at h1
  linarith

/-- A half-turn that also stretches the third axis reverses the unit circle and preserves the
orientation, but it is no involution. -/
theorem not_isStrongReversal_stretch :
    ¬ IsStrongReversal (Manifold.Orientation.euclidean 3) Knot.unknot (scale ![1, -1, -2]) := by
  intro h
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) (h.involutive !₂[0, 0, 1])
  simp [scale_apply] at h1
  norm_num at h1

/-- The unknot, the trivial links, the Hopf link and the trefoil are strongly reversible. -/
theorem isStronglyReversible_standard (n : ℕ) :
    IsStronglyReversible (Manifold.Orientation.euclidean 3) Knot.unknot ∧
      IsStronglyReversible (Manifold.Orientation.euclidean 3) (Knot.trivialLink n) ∧
      IsStronglyReversible (Manifold.Orientation.euclidean 3) Knot.hopfLink ∧
      IsStronglyReversible (Manifold.Orientation.euclidean 3) Knot.leftTrefoil :=
  ⟨⟨_, isStrongReversal_unknot⟩, ⟨_, isStrongReversal_trivialLink n⟩,
    ⟨_, isStrongReversal_hopfLink⟩, ⟨_, isStrongReversal_leftTrefoil⟩⟩

/-- The unit circle of the plane, run counterclockwise, as a knot in the plane. -/
noncomputable def planeCircle : Knot.Link (𝓡 2) (EuclideanSpace ℝ (Fin 2)) 1 :=
  .ofContDiff (fun _ => roundCurve) (fun _ => contDiff_roundCurve) (fun _ => periodic_roundCurve)
    (fun _ => deriv_roundCurve_ne_zero)
    fun i j _ _ h => ⟨Subsingleton.elim i j, roundCurve_injective h⟩

/-- In the plane the unit circle is not strongly reversible: a half-turn needs a third dimension. -/
theorem not_isStronglyReversible_planeCircle :
    ¬ IsStronglyReversible (Manifold.Orientation.euclidean 2) planeCircle := by
  rintro ⟨τ, h⟩
  obtain ⟨φ, hφ, hτ⟩ := Links.BranchedCover.exists_symmetric_reparam h 0
  have hd : ContDiff ℝ ∞ τ := h.contMDiff.contDiff
  refine not_apply_roundCurve_eq_roundCurve_neg
    ⟨h.involutive.toPerm τ, hd.continuous, hd.continuous⟩ (hd.differentiable (by simp))
    (fun x => ?_) (hφ.comp hφ.invFun.neg_comp_neg) fun t => ?_
  · have h1 := Manifold.Orientation.det_pos_of_preservesAt_euclidean (h.preserves x)
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis,
      Matrix.det_fin_two] at h1
    show 0 < planeDet (fderiv ℝ τ x _) (fderiv ℝ τ x _)
    simpa [LinearMap.toMatrix_apply, planeDet, mul_comm] using h1
  · have h1 := hτ (-Function.invFun φ (-t))
    rw [neg_neg, hφ.apply_invFun] at h1
    exact h1

/-- The conjugation `(z, w) ↦ (z̄, w̄)` of `ℂ² = ℝ⁴`. -/
noncomputable def conjugation : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearIsometryEquiv.piLpCongrRight 2
    ![.refl ℝ ℝ, .neg ℝ, .refl ℝ ℝ, .neg ℝ]

/-- The torus knots are strongly reversible in the three-sphere. -/
theorem isStronglyReversible_torusKnot (p q : ℤ) (h : Int.gcd p q = 1) :
    IsStronglyReversible (Manifold.sphereOrientation 3) (Knot.torusKnot p q h) := by
  have := Manifold.fact_finrank_euclideanSpace_succ 3
  refine ⟨Manifold.sphereEquiv conjugation,
    (Manifold.contMDiff_sphereEquiv conjugation).of_le le_top, fun x => ?_,
    (Manifold.preserves_sphereEquiv_iff 3 _).2 ?_, fun i => ⟨.refl ℝ, fun _ => rfl, fun t => ?_⟩⟩
  · ext i
    fin_cases i <;> simp [conjugation]
  · have h1 : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis conjugation.toLinearEquiv =
          Matrix.diagonal ![1, -1, 1, -1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix_apply, conjugation]
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis, h1,
      Matrix.det_diagonal]
    simp [Fin.prod_univ_four]
  · ext k
    fin_cases k <;> simp [conjugation, Knot.torusKnot, Knot.torusLink, Knot.torusCurve]

/-- Strongly reversible links stay so under orientation-preserving diffeomorphisms. -/
theorem isStronglyReversible_of_diffeomorph {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M M' : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [TopologicalSpace M']
    [ChartedSpace H M'] [IsManifold I 1 M'] {n : ℕ} {o : Manifold.Orientation I M}
    {o' : Manifold.Orientation I M'} {L : Knot.Link I M n} {L' : Knot.Link I M' n}
    (φ : M ≃ₘ⟮I, I⟯ M') (hφ : o.Preserves o' φ) (hL : ∀ i t, L' i t = φ (L i t))
    (h : IsStronglyReversible o L) : IsStronglyReversible o' L' := by
  obtain ⟨τ, hτ⟩ := h
  have hd := φ.contMDiff.mdifferentiable (by simp)
  have hd' := φ.symm.contMDiff.mdifferentiable (by simp)
  have hτd := hτ.contMDiff.mdifferentiable (by simp)
  refine ⟨φ ∘ τ ∘ φ.symm, φ.contMDiff.comp (hτ.contMDiff.comp φ.symm.contMDiff), fun x => ?_,
    hφ.comp (hτ.preserves.comp (hφ.of_inverse φ.apply_symm_apply hd hd') hτd hd') hd (hτd.comp hd'),
    fun i => ?_⟩
  · simp [hτ.involutive (φ.symm x)]
  · obtain ⟨θ, hθ, ht⟩ := hτ.reverses i
    exact ⟨θ, hθ, fun t => by simp [hL, ht]⟩

end Published2.StrongReversalTest
