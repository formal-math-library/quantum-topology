/-
Models of the unit ball are diffeomorphic over their collars.
-/
import Canon.DGGPR.Proofs.Local.ChartDiffeo
import Canon.Lemmas.Bordism.GluingUnique
import Canon.Lemmas.CGP.UnitBall.Model
import Canon.Lemmas.CGP.SphereGraphMap
import Canon.Lemmas.CGP.UnitBall.ModelHalves

/-!
# Models of the unit ball

Two models of the unit ball are diffeomorphic by the identity of the ball, which carries collar
to collar, and two balls glued along their spheres make the 3-sphere.

## Main results

* `BordismPresentation.ModularFunctor.exists_diffeomorph_unitBall`.
* `BordismPresentation.ModularFunctor.exists_diffeomorph_twoBalls`.
-/

open scoped Manifold ContDiff Topology
open BordismB RibbonGraphB Set Filter Function

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- The map `ι` undoes `σ` on the closed ball. -/
private theorem ι_σ (B : CGP.UnitBall.Model) {p : ℝ × ℝ × ℝ}
    (hp : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 1) : B.ι (B.σ p) = p := by
  obtain ⟨-, -, hrange, -⟩ := B.isSpaceModel
  have hp' : p ∈ range B.ι := by
    rw [hrange]
    exact hp
  obtain ⟨w, rfl⟩ := hp'
  rw [B.σ_ι]

/-- The map `ι` sends the outgoing end to the unit sphere, by the identity. -/
private theorem ι_outEnd (B : CGP.UnitBall.Model)
    (x : (ClosedOrientedManifold.sphere 2).carrier) :
    B.ι (B.W.outEnd x) = (x.1 0, x.1 1, x.1 2) := by
  have h0 : (Manifold.halfLineMk 0).1 0 = 0 := by
    simp [Manifold.halfLineMk]
  have h := B.ι_outCollar (Manifold.halfLineMk 0) (by rw [h0]; norm_num) x
  change B.ι (B.W.outCollar (Manifold.halfLineMk 0, x)) = _
  rw [h, h0]
  simp

/-- The open unit ball of space is open. -/
private theorem isOpen_openBall :
    IsOpen {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 < 1} :=
  isOpen_lt (by fun_prop) continuous_const

/-- A point of a model of the ball is on its collar or over the open ball. -/
theorem mem_ball_or_exists_outEnd (M : CGP.UnitBall.Model) (w : M.W.carrier) :
    ((M.ι w).1 ^ 2 + (M.ι w).2.1 ^ 2 + (M.ι w).2.2 ^ 2 < 1) ∨ ∃ x, M.W.outEnd x = w := by
  obtain ⟨-, hinj, hrange, -⟩ := M.isSpaceModel
  have h : (M.ι w).1 ^ 2 + (M.ι w).2.1 ^ 2 + (M.ι w).2.2 ^ 2 ≤ 1 :=
    (hrange ▸ mem_range_self w : M.ι w ∈ {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 1})
  refine h.lt_or_eq.imp_right fun he => ?_
  refine ⟨⟨!₂[(M.ι w).1, (M.ι w).2.1, (M.ι w).2.2], ?_⟩, hinj ?_⟩
  · rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
    simpa using he
  · refine (ι_outEnd M _).trans ?_
    simp

variable (M B : CGP.UnitBall.Model)

/-- The identity of the ball between two models near the collar. -/
theorem σ_ι_outCollar (u : EuclideanHalfSpace 1) (hu : u.1 0 < 1 / 8)
    (x : (ClosedOrientedManifold.sphere 2).carrier) :
    B.σ (M.ι (M.W.outCollar (u, x))) = B.W.outCollar (u, x) := by
  rw [M.ι_outCollar u hu, ← B.ι_outCollar u hu, B.σ_ι]

/-- **Models of the unit ball are diffeomorphic over their collars.** -/
theorem exists_diffeomorph_unitBall :
    ∃ φ : M.W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ B.W.carrier,
      M.W.orientation.Preserves B.W.orientation φ ∧
        ∀ (u : EuclideanHalfSpace 1), u.1 0 < 1 / 8 → ∀ x,
          φ (M.W.outCollar (u, x)) = B.W.outCollar (u, x) := by
  have hle : ∀ (M : CGP.UnitBall.Model) (w : M.W.carrier),
      (M.ι w).1 ^ 2 + (M.ι w).2.1 ^ 2 + (M.ι w).2.2 ^ 2 ≤ 1 := fun M w =>
    (M.isSpaceModel.2.2.1 ▸ mem_range_self w :
      M.ι w ∈ {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 1})
  set φ := B.σ ∘ M.ι with hφ
  have hσ : ∀ (N : CGP.UnitBall.Model) (p : ℝ × ℝ × ℝ), p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 < 1 →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ N.σ p := fun N p hp =>
    (DGGPR.isLocalDiffeomorphAt_chart isOpen_openBall N.contMDiffOn_σ
      (fun q hq => N.preservesAt_σ q hq) hp).1
  have hint : ∀ p : ℝ × ℝ × ℝ, p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 < 1 →
      φ ∘ M.σ =ᶠ[𝓝 p] B.σ := fun p hp => by
    filter_upwards [isOpen_openBall.mem_nhds hp] with q hq
    show B.σ (M.ι (M.σ q)) = B.σ q
    rw [ι_σ M (le_of_lt hq)]
  have hloc : IsLocalDiffeomorph (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ φ := fun w => by
    rcases mem_ball_or_exists_outEnd M w with hw | ⟨x, rfl⟩
    · have := Manifold.isLocalDiffeomorphAt_of_comp_right (hσ M _ hw)
        (Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (hσ B _ hw) (hint _ hw).symm)
      rwa [M.σ_ι] at this
    · refine Manifold.isLocalDiffeomorphAt_of_comp_right (j := M.W.outCollar)
        (w := (Manifold.halfLineMk 0, x)) (M.W.isLocalDiffeomorph_outCollar _) ?_
      have h0 := B.W.isLocalDiffeomorph_outCollar (Manifold.halfLineMk 0, x)
      refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq h0 ?_
      have ho : IsOpen {q : EuclideanHalfSpace 1 × (ClosedOrientedManifold.sphere 2).carrier |
          q.1.1 0 < 1 / 8} := isOpen_lt (((EuclideanSpace.proj (0 : Fin 1)).continuous.comp
            (continuous_subtype_val.comp continuous_fst))) continuous_const
      filter_upwards [ho.mem_nhds (show (Manifold.halfLineMk 0).1 0 < 1 / 8 by
        simp [Manifold.halfLineMk])] with q hq
      exact (σ_ι_outCollar M B q.1 hq q.2).symm
  have hbij : Bijective φ :=
    ⟨LeftInverse.injective (g := M.σ ∘ B.ι) fun w => by
        show M.σ (B.ι (B.σ (M.ι w))) = w
        rw [ι_σ B (hle M w), M.σ_ι],
      RightInverse.surjective (g := M.σ ∘ B.ι) fun w => by
        show B.σ (M.ι (M.σ (B.ι w))) = w
        rw [ι_σ M (hle B w), B.σ_ι]⟩
  refine ⟨hloc.diffeomorphOfBijective hbij, ?_, fun u hu x => σ_ι_outCollar M B u hu x⟩
  have hin : ∀ p : ℝ × ℝ × ℝ, p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 < 1 →
      M.W.orientation.PreservesAt B.W.orientation φ (M.σ p) := fun p hp => by
    refine Manifold.Orientation.PreservesAt.of_comp_right (M.preservesAt_σ p hp) ?_
      ((hloc _).mdifferentiableAt (by simp)) ((hσ M p hp).mdifferentiableAt (by simp))
    exact (B.preservesAt_σ p hp).congr_of_eventuallyEq (hint p hp).symm
  refine Manifold.Orientation.preserves_iff_forall_preservesAt.2 fun w => ?_
  refine Manifold.Orientation.preservesAt_of_mem_closure_of_isLocalDiffeomorphAt
    (by simp) (hloc w) ?_
  rcases mem_ball_or_exists_outEnd M w with hw | ⟨x, rfl⟩
  · have h := hin _ hw
    rw [M.σ_ι] at h
    exact subset_closure h
  · have hc : Tendsto (fun s : ℝ => M.W.outCollar (Manifold.halfLineMk s, x)) (𝓝[>] 0)
        (𝓝 (M.W.outEnd x)) := by
      have h : Continuous fun s : ℝ => M.W.outCollar (Manifold.halfLineMk s, x) :=
        M.W.isLocalDiffeomorph_outCollar.contMDiff.continuous.comp
          (Manifold.continuous_halfLineMk.prodMk continuous_const)
      exact (h.tendsto 0).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto hc ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 8 by norm_num)] with s hs
    have hs0 : (Manifold.halfLineMk s).1 0 = s := by simp [Manifold.halfLineMk, hs.1.le]
    have hι := M.ι_outCollar (Manifold.halfLineMk s) (hs0.symm ▸ hs.2) x
    rw [hs0] at hι
    have hn : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 = 1 := by
      have h : ‖x.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.1 x.2, one_pow]
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
        Fin.sum_univ_three] at h
      simpa using h
    have h := hin (M.ι (M.W.outCollar (Manifold.halfLineMk s, x))) (by
      rw [hι]
      simp only [mul_pow]
      nlinarith [hn, hs.1, hs.2])
    rwa [M.σ_ι] at h

/-- The inverse stereographic reading of the sphere charted over the half-space keeps the
orientation. -/
theorem preserves_overHalfSpace_sphere_symm :
    (BordismB.sphere 2).orientation.Preserves (Manifold.sphereOrientation 3)
      (Manifold.OverHalfSpace.diffeomorph 3
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞).symm := by
  have _hfact := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  set e := Manifold.OverHalfSpace.diffeomorph 3 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞
  refine Manifold.Orientation.preserves_iff_forall_preservesAt.2 fun y =>
    Manifold.Orientation.PreservesAt.of_comp_left
      (CGP.preserves_diffeomorph_overHalfSpace_sphere (e.symm y))
      (((BordismB.sphere 2).orientation.preservesAt_id y).congr_of_eventuallyEq
        (Eventually.of_forall fun x => (e.apply_symm_apply x).symm))
      (e.contMDiff.mdifferentiable (by simp) _) (e.symm.contMDiff.mdifferentiable (by simp) _)

/-- **Two balls make the 3-sphere.** -/
theorem exists_diffeomorph_twoBalls
    {X : BordismB (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.empty 2)}
    {j₁ : M.W.carrier → X.carrier} {j₂ : M.W.reverse.carrier → X.carrier}
    (hg : IsGluing M.W M.W.reverse X j₁ j₂) :
    ∃ e : X.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡 3⟯ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      X.orientation.Preserves (Manifold.sphereOrientation 3) e := by
  obtain ⟨B, -, i₁, i₂, -, -, -, -, hB, -⟩ := CGP.UnitBall.exists_model_halves
  obtain ⟨φ, hφo, hφc⟩ := exists_diffeomorph_unitBall M B
  have hφo' : M.W.reverse.orientation.Preserves B.W.reverse.orientation φ :=
    Manifold.Orientation.preserves_iff_forall_preservesAt.2 fun x => (hφo x).neg
  have hend : ∀ x, φ (M.W.outEnd x) = B.W.outEnd x := fun x =>
    hφc (Manifold.halfLineMk 0) (by simp [Manifold.halfLineMk]) x
  have hseam : ∀ w, φ w ∈ B.W.outCollar '' {p | p.1.1 0 = 0} →
      w ∈ M.W.outCollar '' {p | p.1.1 0 = 0} := by
    rintro w ⟨⟨u, x⟩, hu, he⟩
    exact ⟨(u, x), hu, φ.injective ((hφc u (by
      rw [show u.1 0 = 0 from hu]; norm_num) x).trans he)⟩
  have hM : IsGluing M.W M.W.reverse (BordismB.sphere 2) (i₁ ∘ φ) (i₂ ∘ φ) := by
    refine IsGluing.mk (hB.continuous_left.comp φ.continuous)
      (hB.continuous_right.comp φ.continuous) (hB.injective_left.comp φ.injective)
      (hB.injective_right.comp φ.injective) ?_ (fun w w' => ?_)
      (fun w hw => (φ.isLocalDiffeomorph w).comp _ _
        (hB.isLocalDiffeomorphAt_left _ fun h => hw (hseam w h)))
      (fun w hw => (hB.preservesAt_left _ fun h => hw (hseam w h)).comp (hφo w)
        ((hB.isLocalDiffeomorphAt_left _ fun h => hw (hseam w h)).mdifferentiableAt (by simp))
        (φ.contMDiff.mdifferentiable (by simp) _))
      (fun w hw => (φ.isLocalDiffeomorph w).comp _ _
        (hB.isLocalDiffeomorphAt_right _ fun h => hw (hseam w h)))
      (fun w hw => (hB.preservesAt_right _ fun h => hw (hseam w h)).comp (hφo' w)
        ((hB.isLocalDiffeomorphAt_right _ fun h => hw (hseam w h)).mdifferentiableAt (by simp))
        (φ.contMDiff.mdifferentiable (by simp) _))
      (fun y => ?_) ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩
        ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩
    · exact (congrArg₂ (· ∪ ·) (φ.surjective.range_comp i₁) (φ.surjective.range_comp i₂)).trans
        hB.range_union
    · refine (hB.eq_iff (φ w) (φ w')).trans (exists_congr fun y => ?_)
      show φ w = B.W.outEnd y ∧ φ w' = B.W.outEnd y ↔ w = M.W.outEnd y ∧ w' = M.W.outEnd y
      rw [← hend y]
      exact and_congr φ.injective.eq_iff φ.injective.eq_iff
    · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (hB.isLocalDiffeomorphAt_bicollar y) ?_
      have : ∀ᶠ p : ℝ × (ClosedOrientedManifold.sphere 2).carrier in 𝓝 (0, y), |p.1| < 1 / 8 :=
        (continuous_abs.comp continuous_fst).continuousAt.eventually_lt continuousAt_const
          (by simp)
      filter_upwards [this] with p hp
      obtain ⟨h1, h2⟩ := abs_lt.1 hp
      unfold BordismB.bicollar
      split_ifs with hs
      · show i₁ _ = i₁ (φ _)
        rw [hφc _ (by simp [Manifold.halfLineMk, hs]; linarith)]
      · show i₂ (B.W.outCollar _) = i₂ (φ (M.W.outCollar _))
        rw [hφc _ (by simp [Manifold.halfLineMk, (not_le.1 hs).le]; linarith)]
  obtain ⟨ψ, hψ₁, hψ₂⟩ := hg.exists_comparison hM
  let Ψ := (hg.isLocalDiffeomorph_comparison hM hψ₁ hψ₂).diffeomorphOfBijective
    (hg.bijective_comparison hM hψ₁ hψ₂)
  exact ⟨Ψ.trans (Manifold.OverHalfSpace.diffeomorph 3
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞).symm,
    Manifold.Orientation.preserves_iff_forall_preservesAt.2 fun x =>
      (preserves_overHalfSpace_sphere_symm _).comp (hg.preserves_comparison hM hψ₁ hψ₂ x)
        ((Diffeomorph.contMDiff _).mdifferentiable (by simp) _)
        (Ψ.contMDiff.mdifferentiable (by simp) _)⟩

end BordismPresentation.ModularFunctor

end
