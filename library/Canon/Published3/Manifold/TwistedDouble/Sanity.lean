import Canon.Bordism.GluckTwist
import Canon.Lemmas.Bordism.GluckCriterion.TwoTubeModels
import Canon.Published3.Manifold.TwistedDouble

/-!
# Tests of the twisted doubles of `S² × D²`

* The double without a twist is `S² × S²`; the double twisted by the Gluck twist is the connected
  sum of the projective plane and the projective plane with the reversed orientation.
* Two doubles with the same twist are diffeomorphic.
* A twisted double is compact, so `ℝ⁴` is not one.
-/

namespace Published3

namespace TwistedDoubleSanity

open Function Metric Set
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I 1 X] {o : Manifold.Orientation I X}
  {φ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle →
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle}

/-- A point of the plane in polar coordinates. -/
theorem planeVector_mul (t : ℝ) (z : ℂ) :
    planeVector (t * z) = t • Complex.orthonormalBasisOneI.repr z := by
  rw [← map_smul]
  ext i
  fin_cases i <;> simp [planeVector, Complex.orthonormalBasisOneI_repr_apply]

/-- A fibre preserving gluing of two tubes. -/
theorem isTwistedDouble_of_isTwoTubeModel
    {G : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle →
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    {α β : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) → X}
    (h : Manifold.IsTwoTubeModel G o α β) : IsTwistedDouble (fun p => (G p, p.2)) o := by
  refine ⟨α, β, ⟨h.smooth₁, h.injective₁, h.preserves₁⟩, ⟨h.smooth₂, h.injective₂, h.preserves₂⟩,
    h.compl₁, h.compl₂, fun s θ t ht => ?_⟩
  have h1 := h.glue s θ t ht
  rw [Manifold.CircleSurgery.circleVector, Manifold.CircleSurgery.circleVector, ← planeVector_mul,
    ← planeVector_mul, Circle.coe_inv, Complex.ofReal_inv, ← mul_inv] at h1
  exact h1.symm

/-- Example. The product `S² × S²` is the double of `S² × D²` without a twist. -/
theorem isTwistedDouble_id : IsTwistedDouble id
    ((Manifold.sphereOrientation 2).prod (Manifold.sphereOrientation 2)) :=
  isTwistedDouble_of_isTwoTubeModel Manifold.isTwoTubeModel_sphereProduct

/-- Example. The double twisted by the Gluck twist is the connected sum of the complex projective
plane and the same plane with the reversed orientation. -/
theorem exists_isTwistedDouble_gluckTwist :
    ∃ (B : BordismB (.empty 3) (.empty 3)) (S W : BordismB (.empty 3) (.empty 3))
      (ψ : S.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡 4⟯ Kirby.ProjectivePlane)
      (ψ' : W.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡 4⟯ Kirby.ProjectivePlane),
      S.orientation.Preserves (-Kirby.ProjectivePlane.orientation) ψ ∧
      W.orientation.Preserves Kirby.ProjectivePlane.orientation ψ' ∧
      BordismB.IsInteriorSum S W B ∧ IsTwistedDouble BordismB.gluckTwist B.orientation := by
  obtain ⟨B, i₁, i₂, j₁, j₂, F₁, F₂, hs, hm⟩ := BordismB.exists_projectivePlanesTubes
  exact ⟨B, _, _, _, _, BordismB.preserves_projectivePlaneModelDiffeo _,
    BordismB.preserves_projectivePlaneModelDiffeo _, hs.isInteriorSum,
    isTwistedDouble_of_isTwoTubeModel hm⟩

/-- The length of a vector in polar coordinates. -/
theorem norm_planeVector (t : ℝ) (θ : Circle) : ‖planeVector (t * θ)‖ = |t| := by
  rw [planeVector_mul, norm_smul, LinearIsometryEquiv.norm_map, Circle.norm_coe, mul_one,
    Real.norm_eq_abs]

/-- Every vector of the plane but zero has polar coordinates. -/
theorem exists_planeVector_eq {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    ∃ θ : Circle, planeVector (‖v‖ * θ) = v := by
  let e := Complex.orthonormalBasisOneI.repr
  have hz : (‖v‖ : ℂ) ≠ 0 := by simpa using hv
  refine ⟨⟨e.symm v / ‖v‖, mem_sphere_zero_iff_norm.2 ?_⟩, ?_⟩
  · rw [norm_div, LinearIsometryEquiv.norm_map, Complex.norm_real, norm_norm,
      div_self (norm_ne_zero_iff.2 hv)]
  · rw [planeVector_mul, ← map_smul]
    refine (congrArg e ?_).trans (e.apply_symm_apply v)
    rw [Complex.real_smul]
    exact mul_div_cancel₀ _ hz

/-- Maps of two tubes that agree on the overlap fit together. -/
theorem exists_forall_apply_eq {Y Y' : Type*}
    {α β : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) → Y}
    {α' β' : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) → Y'}
    (hα : Injective α) (hβ : Injective β) (hαc : (range α)ᶜ = β '' (univ ×ˢ {0}))
    (hβc : (range β)ᶜ = α '' (univ ×ˢ {0}))
    (hg : ∀ s (θ : Circle) (t : ℝ), 0 < t →
      α (s, planeVector (t * θ)) = β ((φ (s, θ)).1, planeVector (t * (φ (s, θ)).2)⁻¹))
    (hg' : ∀ s (θ : Circle) (t : ℝ), 0 < t →
      α' (s, planeVector (t * θ)) = β' ((φ (s, θ)).1, planeVector (t * (φ (s, θ)).2)⁻¹)) :
    ∃ f : Y → Y', (∀ p, f (α p) = α' p) ∧ ∀ p, f (β p) = β' p := by
  have key (x : Y) : ∃ y, (∀ p, α p = x → α' p = y) ∧ ∀ p, β p = x → β' p = y := by
    by_cases hx : x ∈ range α
    · obtain ⟨⟨s, v⟩, rfl⟩ := hx
      refine ⟨α' (s, v), fun p hp => congrArg α' (hα hp), fun p hp => ?_⟩
      have hv : v ≠ 0 := by
        rintro rfl
        exact hβc.superset (mem_image_of_mem α (mk_mem_prod (mem_univ s) (mem_singleton _))) ⟨p, hp⟩
      obtain ⟨θ, hθ⟩ := exists_planeVector_eq hv
      have h1 := hg s θ ‖v‖ (norm_pos_iff.2 hv)
      have h2 := hg' s θ ‖v‖ (norm_pos_iff.2 hv)
      rw [hθ] at h1 h2
      rw [h2, hβ (hp.trans h1)]
    · obtain ⟨q, -, rfl⟩ := hαc.subset hx
      exact ⟨β' q, fun p hp => (hx ⟨p, hp⟩).elim, fun p hp => congrArg β' (hβ hp)⟩
  choose f hf hf' using key
  exact ⟨f, fun p => (hf _ p rfl).symm, fun p => (hf' _ p rfl).symm⟩

/-- Property. Two doubles with the same twist are diffeomorphic, by a map that preserves
orientation. -/
theorem exists_diffeomorph {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*} [TopologicalSpace X']
    [ChartedSpace H' X'] [IsManifold I' 1 X'] {o' : Manifold.Orientation I' X'}
    (h : IsTwistedDouble φ o) (h' : IsTwistedDouble φ o') :
    ∃ ψ : X ≃ₘ^∞⟮I, I'⟯ X', o.Preserves o' ψ := by
  obtain ⟨α, β, hα, hβ, hαc, hβc, hg⟩ := h
  obtain ⟨α', β', hα', hβ', hαc', hβc', hg'⟩ := h'
  obtain ⟨f, hf, hf'⟩ := exists_forall_apply_eq hα.2.1 hβ.2.1 hαc hβc hg hg'
  obtain ⟨g, hg, hg'⟩ := exists_forall_apply_eq hα'.2.1 hβ'.2.1 hαc' hβc' hg' hg
  have hX (x : X) : (∃ p, α p = x) ∨ ∃ p, β p = x := or_iff_not_imp_left.2 fun hx => by
    obtain ⟨p, -, hp⟩ := hαc.subset hx
    exact ⟨p, hp⟩
  have hX' (x : X') : (∃ p, α' p = x) ∨ ∃ p, β' p = x := or_iff_not_imp_left.2 fun hx => by
    obtain ⟨p, -, hp⟩ := hαc'.subset hx
    exact ⟨p, hp⟩
  have hgf : LeftInverse g f := fun x => by
    rcases hX x with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · rw [hf, hg]
    · rw [hf', hg']
  have hfg : RightInverse g f := fun x => by
    rcases hX' x with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · rw [hg, hf]
    · rw [hg', hf']
  have hloc : IsLocalDiffeomorph I I' ∞ f := fun x => by
    rcases hX x with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (hα.1 p)
        (hα'.1 p) (.of_forall hf)
    · exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (hβ.1 p)
        (hβ'.1 p) (.of_forall hf')
  have hd (x) := (hloc x).contMDiffAt.mdifferentiableAt (by simp)
  refine ⟨hloc.diffeomorphOfBijective ⟨hgf.injective, hfg.surjective⟩, fun x => ?_⟩
  rcases hX x with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · exact (hα.2.2 p).of_comp_right ((hα'.2.2 p).congr_of_eventuallyEq
      (.of_forall fun q => (hf q).symm)) (hd _)
      ((hα.1 p).contMDiffAt.mdifferentiableAt (by simp))
  · exact (hβ.2.2 p).of_comp_right ((hβ'.2.2 p).congr_of_eventuallyEq
      (.of_forall fun q => (hf' q).symm)) (hd _)
      ((hβ.1 p).contMDiffAt.mdifferentiableAt (by simp))

/-- Property. Twisted doubles are compact. -/
theorem compactSpace_of_isTwistedDouble (h : IsTwistedDouble φ o) : CompactSpace X := by
  obtain ⟨α, β, hα, hβ, hαc, -, hg⟩ := h
  let D := (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ×ˢ
    closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
  have hD : IsCompact D := isCompact_univ.prod (isCompact_closedBall _ _)
  refine ⟨((hD.image hα.1.contMDiff.continuous).union
    (hD.image hβ.1.contMDiff.continuous)).of_isClosed_subset isClosed_univ ?_⟩
  intro x _
  by_cases hx : x ∈ range α
  · obtain ⟨⟨s, v⟩, rfl⟩ := hx
    rcases le_total ‖v‖ 1 with hv | hv
    · exact .inl (mem_image_of_mem α ⟨mem_univ _, mem_closedBall_zero_iff.2 hv⟩)
    · have hv0 : 0 < ‖v‖ := one_pos.trans_le hv
      obtain ⟨θ, hθ⟩ := exists_planeVector_eq (norm_pos_iff.1 hv0)
      have h1 := hg s θ ‖v‖ hv0
      rw [hθ] at h1
      rw [h1]
      refine .inr (mem_image_of_mem β ⟨mem_univ _, ?_⟩)
      rw [mem_closedBall_zero_iff, mul_inv, ← Complex.ofReal_inv, ← Circle.coe_inv,
        norm_planeVector, abs_inv, abs_norm]
      exact inv_le_one_of_one_le₀ hv
  · obtain ⟨p, hp, rfl⟩ := hαc.subset hx
    exact .inr (mem_image_of_mem β ⟨mem_univ _, by rw [hp.2]; simp⟩)

/-- Non-example. The space `ℝ⁴` is not a twisted double of `S² × D²`. -/
theorem not_isTwistedDouble_euclidean (o : Manifold.Orientation (𝓡 4) (EuclideanSpace ℝ (Fin 4))) :
    ¬ IsTwistedDouble φ o := fun h =>
  not_compactSpace_iff.2 inferInstance (compactSpace_of_isTwistedDouble h)

end TwistedDoubleSanity

end Published3
