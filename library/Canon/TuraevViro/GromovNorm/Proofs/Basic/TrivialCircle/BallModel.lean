/-
A smooth model of a toral manifold in which a given topological ball is smooth.
-/
import Canon.Other.Proofs.Lemmas.Skein.Threading.Separated
import Canon.TuraevViro.GromovNorm.Proofs.Basic.Exterior
import Canon.TuraevViro.GromovNorm.Proofs.Basic.TrivialCircle.Coordinates
import Canon.TuraevViro.GromovNorm.Proofs.Basic.TubeOrientation

/-!
# A smooth ball in a tubes model

For a compact oriented manifold bounded by tori and a copy of space in its interior there is a
closed smooth oriented manifold with framed tubes whose exterior is the manifold, a smooth ball
apart from the cores, and one more framed tube, in the ball, whose straight core is a round circle
framed upwards and whose removal takes the standard solid torus out of the given copy of space.

## Main results

* `Manifold3.BoundaryTori.exists_ballModel`
-/

noncomputable section

open Set Function Topology TopologicalSpace Filter Metric
open Canon
open Canon.Skein (modelBox vertical largeBox contDiff_largeBox injective_largeBox
  largeBox_eventuallyEq_id)
open scoped Manifold ContDiff Real

namespace Canon

/-- The plane squeezed into the disc of radius `b`, the unit circle staying in place. -/
private def discInto (b : ℝ) (z : ℂ) : ℂ :=
  b • OpenPartialHomeomorph.univUnitBall ((√(b ^ 2 - 1))⁻¹ • z : ℂ)

private theorem norm_discInto {b : ℝ} (hb : 1 < b) (z : ℂ) :
    ‖discInto b z‖ = b * ‖z‖ / √(b ^ 2 - 1 + ‖z‖ ^ 2) := by
  have hd : 0 < b ^ 2 - 1 := by nlinarith
  have hs : √(b ^ 2 - 1) ^ 2 = b ^ 2 - 1 := Real.sq_sqrt hd.le
  have e : √(b ^ 2 - 1) * √(1 + ((√(b ^ 2 - 1))⁻¹ * ‖z‖) ^ 2) = √(b ^ 2 - 1 + ‖z‖ ^ 2) := by
    rw [← Real.sqrt_mul hd.le]
    congr 1
    field_simp
    rw [hs]
  rw [discInto, OpenPartialHomeomorph.univUnitBall_apply, norm_smul, norm_smul, norm_smul,
    Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity), ← e]
  field_simp

private theorem isOpenEmbedding_discInto {b : ℝ} (hb : 1 < b) : IsOpenEmbedding (discInto b) := by
  have hd : (√(b ^ 2 - 1))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.2 (by nlinarith))
  have h0 : b ≠ 0 := by linarith
  have hs : IsOpenEmbedding (OpenPartialHomeomorph.univUnitBall : ℂ → ℂ) :=
    OpenPartialHomeomorph.univUnitBall.isOpenEmbedding rfl
  exact (Homeomorph.smulOfNeZero b h0).isOpenEmbedding.comp
    (hs.comp (Homeomorph.smulOfNeZero _ hd).isOpenEmbedding)

private theorem image_discInto {b : ℝ} (hb : 1 < b) :
    discInto b '' {z | ‖z‖ < 1} = {z | ‖z‖ < 1} := by
  have hd : 0 < b ^ 2 - 1 := by nlinarith
  refine Subset.antisymm ?_ fun v hv => ?_
  · rintro _ ⟨z, hz, rfl⟩
    show ‖discInto b z‖ < 1
    rw [norm_discInto hb, div_lt_one (by positivity), Real.lt_sqrt (by positivity)]
    have : ‖z‖ < 1 := hz
    have : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
    nlinarith [mul_lt_mul_of_pos_left this hd]
  · have hv' : ‖v‖ < 1 := hv
    obtain ⟨w, hw, hwv⟩ : ∃ w, w ∈ (univ : Set ℂ) ∧
        (OpenPartialHomeomorph.univUnitBall : ℂ → ℂ) w = b⁻¹ • v :=
      ⟨_, mem_univ _, OpenPartialHomeomorph.univUnitBall.right_inv (show b⁻¹ • v ∈ ball 0 1 by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity),
          inv_mul_lt_iff₀ (by linarith)]
        linarith)⟩
    have hvz : discInto b (√(b ^ 2 - 1) • w) = v := by
      rw [discInto, inv_smul_smul₀ (Real.sqrt_ne_zero'.2 hd), hwv,
        smul_inv_smul₀ (by linarith : b ≠ 0)]
    refine ⟨_, ?_, hvz⟩
    have h := norm_discInto hb (√(b ^ 2 - 1) • w)
    rw [hvz] at h
    show ‖√(b ^ 2 - 1) • w‖ < 1
    by_contra! hge
    have : 1 ≤ ‖v‖ := by
      rw [h, le_div_iff₀ (by positivity), one_mul, Real.sqrt_le_left (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ ‖√(b ^ 2 - 1) • w‖ ^ 2 by nlinarith) hd.le]
    linarith

private theorem norm_discInto_lt {b : ℝ} (hb : 1 < b) (z : ℂ) : ‖discInto b z‖ < b := by
  rw [norm_discInto hb, div_lt_iff₀ (by
    have : 0 < b ^ 2 - 1 := by nlinarith
    positivity)]
  refine mul_lt_mul_of_pos_left (Real.lt_sqrt_of_sq_lt ?_) (by linarith)
  nlinarith

/-- Some disc bundles a little wider than the unit ones miss a compact set outside these. -/
private theorem exists_one_lt_forall_notMem {X : Type*} [TopologicalSpace X] [T2Space X] {k : ℕ}
    {t : Fin k → Circle × ℂ → X} (ht : ∀ i, Continuous (t i)) {K : Set X} (hK : IsCompact K)
    (hd : ∀ i p, ‖p.2‖ ≤ 1 → t i p ∉ K) : ∃ b, 1 < b ∧ ∀ i p, ‖p.2‖ < b → t i p ∉ K := by
  have h : ∀ i, ∀ᶠ b in 𝓝[>] (1 : ℝ), ∀ p, ‖p.2‖ < b → t i p ∉ K := fun i => by
    have hc : IsCompact (Prod.snd '' ((univ ×ˢ closedBall (0 : ℂ) 2) ∩ t i ⁻¹' K)) :=
      ((isCompact_univ.prod (isCompact_closedBall _ _)).inter_right
        (hK.isClosed.preimage (ht i))).image continuous_snd
    by_cases hne : (Prod.snd '' ((univ ×ˢ closedBall (0 : ℂ) 2) ∩ t i ⁻¹' K)).Nonempty
    · obtain ⟨z, ⟨p, hp, rfl⟩, hmin⟩ := hc.exists_isMinOn hne continuous_norm.continuousOn
      have h1 : 1 < ‖p.2‖ := lt_of_not_ge fun h => hd i p h hp.2
      filter_upwards [Ioo_mem_nhdsGT (lt_min h1 one_lt_two)] with b hb q hq hqK
      have hb' := (lt_min_iff.1 hb.2)
      exact absurd (hmin ⟨q, ⟨⟨mem_univ _, mem_closedBall_zero_iff.2 (hq.le.trans hb'.2.le)⟩,
        hqK⟩, rfl⟩) (not_le.2 (show ‖q.2‖ < ‖p.2‖ from hq.trans hb'.1))
    · filter_upwards [Ioo_mem_nhdsGT one_lt_two] with b hb q hq hqK
      exact hne ⟨_, q, ⟨⟨mem_univ _, mem_closedBall_zero_iff.2 (hq.le.trans hb.2.le)⟩, hqK⟩, rfl⟩
  obtain ⟨b, hb, hb1⟩ := ((eventually_all.2 h).and self_mem_nhdsWithin).exists
  exact ⟨b, hb1, hb⟩

end Canon

namespace Manifold3.BoundaryTori

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] {k : ℕ}

/-- A copy of space in the interior of a toral manifold read in its tubes model. -/
private theorem exists_model_ball (B : BoundaryTori M k)
    (μ : TopManifold.ROrientation ℤ 3 ↥(TopManifold.boundary 3 M)ᶜ)
    {e : EuclideanSpace ℝ (Fin 3) → M} (he : IsOpenEmbedding e)
    (hei : ∀ x, e x ∉ TopManifold.boundary 3 M) :
    ∃ (X : ClosedOrientedManifold 3) (t : Fin k → Circle × ℂ → X.carrier)
      (g : M ≃ₜ ↥(⋃ i, t i '' {p | ‖p.2‖ < 1})ᶜ), IsFramedLinkTubes X.orientation t ∧
        IsOpenEmbedding (fun x => (g (e x)).1) ∧
        ∀ i p, ‖p.2‖ ≤ 1 → t i p ∉ range fun x => (g (e x)).1 := by
  obtain ⟨X, t, ht, ⟨g⟩⟩ := B.exists_tubesModel μ
  have hbd := ht.isTopologicalManifoldWithBoundary_exterior.2.2
  have hoff : ∀ i p, ‖p.2‖ ≤ 1 → t i p ∉ range fun x => (g (e x)).1 := by
    rintro i p hp ⟨x, hx⟩
    rcases lt_or_eq_of_le hp with h | h
    · exact (g (e x)).2 (mem_iUnion.2 ⟨i, p, h, hx.symm⟩)
    · refine hei x ?_
      rw [TopManifold.boundary_eq_other_of_chartedSpace,
        ← g.injective.mem_set_image, Canon.image_manifoldBoundary g, hbd]
      exact ⟨i, p, h, hx.symm⟩
  refine ⟨X, t, g, ht, ⟨(IsEmbedding.subtypeVal.comp (g.isEmbedding.comp he.isEmbedding)), ?_⟩,
    hoff⟩
  have hcl : IsClosed (⋃ i, t i '' {p | ‖p.2‖ ≤ 1}) := isClosed_iUnion_of_finite fun i =>
    (IsCompact.image (by
      rw [show {p : Circle × ℂ | ‖p.2‖ ≤ 1} = univ ×ˢ closedBall 0 1 by ext p; simp]
      exact isCompact_univ.prod (isCompact_closedBall _ _))
      (ht.tube i).isOpenEmbedding.continuous).isClosed
  obtain ⟨W, hW, hWe⟩ := isOpen_induced_iff.1 (g.isOpenEmbedding.comp he).isOpen_range
  rw [show range (fun x => (g (e x)).1) = W ∩ (⋃ i, t i '' {p | ‖p.2‖ ≤ 1})ᶜ from ?_]
  · exact hW.inter hcl.isOpen_compl
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨(hWe.symm ▸ mem_range_self x : g (e x) ∈ Subtype.val ⁻¹' W), fun h => ?_⟩
    obtain ⟨i, p, hp, hpx⟩ := mem_iUnion.1 h
    exact hoff i p hp ⟨x, hpx.symm⟩
  · rintro ⟨hyW, hy⟩
    have hyE : y ∈ (⋃ i, t i '' {p | ‖p.2‖ < 1})ᶜ := fun h => hy
      (iUnion_mono (fun i => image_mono fun p hp => le_of_lt (α := ℝ) hp) h)
    obtain ⟨x, hx⟩ := (hWe ▸ hyW : (⟨y, hyE⟩ : ↥(⋃ i, t i '' {p | ‖p.2‖ < 1})ᶜ) ∈ range (g ∘ e))
    exact ⟨x, congrArg Subtype.val hx⟩

/-- **A smooth ball in a tubes model.** -/
theorem exists_ballModel (B : BoundaryTori M k)
    (μ : TopManifold.ROrientation ℤ 3 ↥(TopManifold.boundary 3 M)ᶜ)
    {e : EuclideanSpace ℝ (Fin 3) → M} (he : IsOpenEmbedding e)
    (hei : ∀ x, e x ∉ TopManifold.boundary 3 M) :
    ∃ (X : ClosedOrientedManifold 3) (t : Fin (k + 1) → Circle × ℂ → X.carrier)
      (f : EuclideanSpace ℝ (Fin 3) → X.carrier),
      IsFramedLinkTubes X.orientation t ∧ ContMDiff (𝓡 3) (𝓡 3) ∞ f ∧ Injective f ∧
      IsOrientationPreserving (standardOrientation 3) X.orientation f ∧
      (∀ i : Fin k, Disjoint (coreCircle (t i.castSucc)) (closure (range f))) ∧
      (∀ u, tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (t (Fin.last k) ∘ Link.tubeCover)
          ⟨(u, 0), ((0 : ℝ), (1 : ℂ))⟩ =
        tangentMap (𝓡 3) (𝓡 3) f (⟨!₂[2 * Real.cos (2 * π * u), 2 * Real.sin (2 * π * u), 0],
          (2 / √3) • vertical⟩ : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)))) ∧
      Nonempty (M ≃ₜ ↥(⋃ i, t (Fin.castSuccEmb i) '' {p | ‖p.2‖ < 1})ᶜ) ∧
      Nonempty (↥(e '' {x | (√(x 0 ^ 2 + x 1 ^ 2) - 2) ^ 2 + x 2 ^ 2 < 1})ᶜ ≃ₜ
        ↥(⋃ i, t i '' {p | ‖p.2‖ < 1})ᶜ) := by
  classical
  obtain ⟨Y, s, g, hs, hι, hoff⟩ := B.exists_model_ball μ he hei
  set ι : EuclideanSpace ℝ (Fin 3) → Y.carrier := fun x => (g (e x)).1 with hιdef
  obtain ⟨σ₀, hσ₀e, hσ₀l, hσ₀i, hσ₀b, hσ₀t⟩ := exists_circleTube
  have h8 : (0 : ℝ) < 8 := by norm_num
  have h6 : (0 : ℝ) < 6 := by norm_num
  have hbdd : ∀ r : ℝ, 0 < r → IsCompact (closure (range (largeBox r))) := fun r hr => by
    refine Bornology.IsBounded.isCompact_closure (isBounded_iff_forall_norm_le.2 ⟨r * 9, ?_⟩)
    rintro _ ⟨p, rfl⟩
    obtain ⟨h0, h1, h2⟩ := Canon.Skein.abs_boxMap_lt (δ := 1) (μ := 1) one_ne_zero one_ne_zero
      (r⁻¹ • p)
    simp only [abs_one, mul_one] at h0 h1 h2
    rw [largeBox, norm_smul, Real.norm_of_nonneg hr.le]
    refine mul_le_mul_of_nonneg_left ?_ hr.le
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num), Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    have := abs_lt.1 h0
    have := abs_lt.1 h1
    have := abs_lt.1 h2
    nlinarith
  -- the copy of space drawn into a compact part
  set e₁ : EuclideanSpace ℝ (Fin 3) → Y.carrier := ι ∘ largeBox 8
  have he₁ : IsOpenEmbedding e₁ := hι.comp (.of_continuous_injective_isOpenMap
    (contDiff_largeBox 8).continuous (injective_largeBox h8)
    (isLocalDiffeomorph_of_bijective_mfderiv (contDiff_largeBox 8).contMDiff fun x => by
      have hi := (Canon.Skein.isOrientationPreserving_largeBox h8).injective_mfderiv x
      exact ⟨hi, (LinearMap.injective_iff_surjective (K := ℝ)
        (V := EuclideanSpace ℝ (Fin 3))).1 hi⟩).isOpenMap)
  obtain ⟨b, hb, hbK⟩ := exists_one_lt_forall_notMem
    (fun i => (hs.tube i).isOpenEmbedding.continuous)
    ((hbdd 8 h8).image hι.continuous) fun i p hp ⟨x, _, hx⟩ => hoff i p hp ⟨x, hx⟩
  -- a wide tube in space and all the tubes of the first model
  obtain ⟨V, hVe, hVl, hVK⟩ := exists_wideTube (K := closure (range (largeBox 6)) ∪ range σ₀)
    ((hbdd 6 h6).isBounded.union ((isBounded_iff_forall_norm_le).2 ⟨18, by
      rintro _ ⟨p, rfl⟩
      rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num), Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
      have := abs_lt.1 (hσ₀b p 0)
      have := abs_lt.1 (hσ₀b p 1)
      have := abs_lt.1 (hσ₀b p 2)
      nlinarith⟩))
  let σ : Fin (k + 1) → Circle × ℂ → Y.carrier :=
    Fin.snoc (fun i => s i ∘ Prod.map id (discInto b)) (e₁ ∘ V)
  have hσl : σ (Fin.last k) = e₁ ∘ V := Fin.snoc_last ..
  have hσc : ∀ i : Fin k, σ i.castSucc = s i ∘ Prod.map id (discInto b) := fun i =>
    Fin.snoc_castSucc ..
  have hσ : ∀ i, IsOpenEmbedding (σ i) := Fin.lastCases (hσl ▸ he₁.comp hVe) fun i =>
    hσc i ▸ (hs.tube i).isOpenEmbedding.comp (IsOpenEmbedding.id.prodMap
      (isOpenEmbedding_discInto hb))
  have hfar : ∀ i : Fin k, Disjoint (range (σ i.castSucc)) (range e₁) := fun i => by
    rw [hσc, disjoint_left]
    rintro _ ⟨p, rfl⟩ ⟨x, hx⟩
    exact hbK i _ (norm_discInto_lt hb p.2) ⟨_, subset_closure ⟨x, rfl⟩, hx⟩
  have hd : Pairwise fun i j => Disjoint (range (σ i)) (range (σ j)) := by
    intro i j hij
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact absurd rfl hij
      | cast j =>
        show Disjoint (range (σ (Fin.last k))) (range (σ j.castSucc))
        rw [hσl]
        exact (hfar j).symm.mono_left (range_comp_subset_range _ _)
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        show Disjoint (range (σ i.castSucc)) (range (σ (Fin.last k)))
        rw [hσl]
        exact (hfar i).mono_right (range_comp_subset_range _ _)
      | cast j =>
        show Disjoint (range (σ i.castSucc)) (range (σ j.castSucc))
        rw [hσc, hσc]
        exact (hs.disjoint fun h => hij (congrArg Fin.castSucc h)).mono
          (range_comp_subset_range _ _) (range_comp_subset_range _ _)
  have hY : ∀ y, ∃ φ : OpenPartialHomeomorph Y.carrier (EuclideanSpace ℝ (Fin 3)), y ∈ φ.source :=
    fun y => ⟨chartAt _ y, mem_chart_source _ y⟩
  have hμ : Nonempty (TopManifold.ROrientation ℤ 3 ↥(⋃ i, σ i '' {p | p.2 = 0})ᶜ) := by
    have hcl : IsClosed (⋃ i, σ i '' {p | p.2 = 0}) := isClosed_iUnion_of_finite fun i => by
      refine (IsCompact.image ?_ (hσ i).continuous).isClosed
      rw [show {p : Circle × ℂ | p.2 = 0} = univ ×ˢ {0} by ext p; simp]
      exact isCompact_univ.prod isCompact_singleton
    let U : Opens Y.carrier := ⟨(⋃ i, σ i '' {p | p.2 = 0})ᶜ, hcl.isOpen_compl⟩
    have h := (Manifold.isOrientableB_iff_nonempty_rOrientation (I := 𝓡 3) (M := U)).1
      ⟨Manifold.Orientation.ofOther (Y.orientation.restrict U)⟩
    rwa [finrank_euclideanSpace_fin] at h
  obtain ⟨X, h, τ, hτe, hτl, hτd, hτY⟩ := exists_smoothTubes hY hσ hd hμ
  -- the copy of space is smooth on the wide tube
  set E : EuclideanSpace ℝ (Fin 3) → X.carrier := h.symm ∘ e₁ with hEdef
  have hEτ : ∀ p, τ (Fin.last k) p = E (V (shrinkTorus p)) := fun p => h.injective (by
    rw [hτY, hσl]
    exact (h.apply_symm_apply _).symm)
  have hEl : ∀ x ∈ closure (range (largeBox 6)) ∪ range σ₀,
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ E x := fun x hx => by
    obtain ⟨_, ⟨p, rfl⟩, rfl⟩ := hVK hx
    refine IsLocalDiffeomorphAt.of_comp_right (f := V ∘ shrinkTorus)
      ((isLocalDiffeomorph_shrinkTorus p).comp _ _ (hVl _)) ?_
    rw [show E ∘ (V ∘ shrinkTorus) = τ (Fin.last k) from funext fun q => (hEτ q).symm]
    exact hτl _ p
  have hEin : Injective E := h.symm.injective.comp he₁.injective
  set f : EuclideanSpace ℝ (Fin 3) → X.carrier := E ∘ largeBox 6 with hfdef
  have hLl : ∀ x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (largeBox 6) x :=
    isLocalDiffeomorph_of_bijective_mfderiv (contDiff_largeBox 6).contMDiff fun x => by
      have hi := (Canon.Skein.isOrientationPreserving_largeBox h6).injective_mfderiv x
      exact ⟨hi, (LinearMap.injective_iff_surjective (K := ℝ)
        (V := EuclideanSpace ℝ (Fin 3))).1 hi⟩
  have hfl : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ f := fun x =>
    (hLl x).comp _ _ (hEl _ (.inl (subset_closure (mem_range_self x))))
  have hfb : ∀ x, Bijective (differential (𝓡 3) (𝓡 3) f x) := fun x =>
    bijective_differential (hfl x) (by simp)
  obtain ⟨o, hfo⟩ : ∃ o : ManifoldOrientation (𝓡 3) X.carrier,
      IsOrientationPreserving (standardOrientation 3) o f := by
    have hall : ∀ o : ManifoldOrientation (𝓡 3) X.carrier,
        PreservesOrientationAt (standardOrientation 3) o f 0 →
          IsOrientationPreserving (standardOrientation 3) o f := fun o h0 v =>
      PreservesOrientationAt.of_isPreconnected isPreconnected_univ
        (fun y _ => (hfl.contMDiff y).of_le (by simp)) (fun y _ => hfb y) (mem_univ _) h0
        (mem_univ v)
    rcases preservesOrientationAt_or_neg (o := standardOrientation 3) (o' := X.orientation)
      (hfb 0) with h0 | h0
    · exact ⟨_, hall _ h0⟩
    · exact ⟨_, hall _ h0⟩
  -- the framed tubes
  set T₀ : Circle × ℂ → X.carrier := E ∘ σ₀ with hT₀def
  have hT₀e : IsOpenEmbedding T₀ :=
    (h.symm.isOpenEmbedding.comp he₁).comp hσ₀e
  have hT₀l : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ T₀ := fun p =>
    (hσ₀l p).comp _ _ (hEl _ (.inr (mem_range_self p)))
  have hT₀sub : range T₀ ⊆ range (τ (Fin.last k)) := by
    rintro _ ⟨p, rfl⟩
    obtain ⟨_, ⟨q, rfl⟩, hq⟩ := hVK (.inr (mem_range_self p))
    exact ⟨q, (hEτ q).trans (congrArg E hq)⟩
  let τ' : Fin (k + 1) → Circle × ℂ → X.carrier := Fin.snoc (fun i => τ i.castSucc) T₀
  have hτl' : τ' (Fin.last k) = T₀ := Fin.snoc_last ..
  have hτc : ∀ i : Fin k, τ' i.castSucc = τ i.castSucc := fun i => Fin.snoc_castSucc ..
  have key : ∀ i : Fin k, Disjoint (range (τ' i.castSucc)) (range (τ' (Fin.last k))) := fun i => by
    rw [hτc, hτl']
    exact (hτd (Fin.castSucc_lt_last i).ne).mono_right hT₀sub
  have hτd' : Pairwise fun i j => Disjoint (range (τ' i)) (range (τ' j)) := fun i j hij => by
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact absurd rfl hij
      | cast j => exact (key j).symm
    | cast i =>
      induction j using Fin.lastCases with
      | last => exact key i
      | cast j =>
        show Disjoint (range (τ' i.castSucc)) (range (τ' j.castSucc))
        rw [hτc, hτc]
        exact hτd hij
  obtain ⟨t, htt, him, hband⟩ := exists_isFramedLinkTubes_band_eq o (τ := τ')
    (Fin.lastCases (hτl' ▸ hT₀e) fun i => hτc i ▸ hτe _)
    (Fin.lastCases (hτl' ▸ hT₀l) fun i => hτc i ▸ hτl _) hτd'
  -- the two exteriors
  have himg : ∀ i : Fin k, h '' (t i.castSucc '' {p | ‖p.2‖ < 1}) = s i '' {p | ‖p.2‖ < 1} := by
    intro i
    rw [him i.castSucc fun x => x < 1, hτc, image_image]
    simp only [hτY, hσc]
    rw [← image_image (s i ∘ Prod.map id (discInto b)) shrinkTorus, image_shrinkTorus, image_comp]
    congr 1
    rw [show {p : Circle × ℂ | ‖p.2‖ < 1} = univ ×ˢ {z : ℂ | ‖z‖ < 1} by ext p; simp,
      prodMap_image_prod, image_id, image_discInto hb]
  have hT : h '' (t (Fin.last k) '' {p | ‖p.2‖ < 1}) =
      ι '' {x | (√(x 0 ^ 2 + x 1 ^ 2) - 2) ^ 2 + x 2 ^ 2 < 1} := by
    rw [him _ fun x => x < 1, hτl', hT₀def, image_image]
    simp only [hEdef, Function.comp_apply, h.apply_symm_apply]
    rw [← hσ₀i, image_image]
    refine image_congr fun p _ => ?_
    show ι (largeBox 8 (σ₀ p)) = ι (σ₀ p)
    rw [(largeBox_eventuallyEq_id h8 (p := σ₀ p) fun i => ?_).eq_of_nhds, id]
    rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8⁻¹)]
    linarith [hσ₀b p i]
  refine ⟨⟨X.carrier, o⟩, t, f, htt, hfl.contMDiff,
    hEin.comp (injective_largeBox h6), hfo, fun i => ?_, fun u => ?_, ⟨?_⟩, ⟨?_⟩⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨z, rfl⟩ hz
    have hsub : closure (range f) ⊆ E '' closure (range (largeBox 6)) := by
      refine closure_minimal ?_ ((hbdd 6 h6).image (h.symm.continuous.comp he₁.continuous)).isClosed
      rw [hfdef, range_comp]
      exact image_mono subset_closure
    obtain ⟨x, hx, hxz⟩ := hsub hz
    obtain ⟨_, ⟨q, rfl⟩, hq⟩ := hVK (.inl hx)
    have hmem : t i.castSucc (z, 0) ∈ range (τ i.castSucc) := by
      rw [← hτc, ← image_univ,
        show (univ : Set (Circle × ℂ)) = {p | (fun _ => True) ‖p.2‖} from rfl,
        ← him i.castSucc fun _ => True]
      exact ⟨_, trivial, rfl⟩
    exact disjoint_left.1 (hτd (Fin.castSucc_lt_last i).ne) hmem
      ⟨q, (hEτ q).trans ((congrArg E hq).trans hxz)⟩
  · rw [hband (Fin.last k) u, hτl', ← hσ₀t u]
    have hmem : ∀ q, (6 : ℝ)⁻¹ • σ₀ q ∈ modelBox := fun q i => by
      rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6⁻¹)]
      linarith [hσ₀b q i]
    rw [← tangentMap_comp_at _ (hfl.contMDiff.mdifferentiableAt (by simp))
      (hσ₀l.contMDiff.comp contMDiff_linkTubeCover |>.mdifferentiableAt (by simp))]
    refine congrArg (fun F => tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) F _) (funext fun q => ?_)
    show E (σ₀ (Link.tubeCover q)) = E (largeBox 6 (σ₀ (Link.tubeCover q)))
    rw [(largeBox_eventuallyEq_id h6 (hmem _)).eq_of_nhds, id]
  · refine g.trans (h.symm.subtype fun y => ?_)
    simp only [mem_compl_iff, mem_iUnion, ← himg]
    refine not_congr (exists_congr fun i => ?_)
    exact (h.toEquiv.image_eq_preimage_symm (t i.castSucc '' {p | ‖p.2‖ < 1})).symm ▸ Iff.rfl
  · set T : Set (EuclideanSpace ℝ (Fin 3)) :=
      {x | (√(x 0 ^ 2 + x 1 ^ 2) - 2) ^ 2 + x 2 ^ 2 < 1}
    let Φ : ↥(e '' T)ᶜ → ↥(⋃ i, t i '' {p | ‖p.2‖ < 1})ᶜ := fun m =>
      ⟨h.symm (g m.1).1, fun hm => by
        obtain ⟨i, hi⟩ := mem_iUnion.1 hm
        induction i using Fin.lastCases with
        | last =>
          obtain ⟨x, hx, hxe⟩ : (g m.1).1 ∈ ι '' T := hT ▸ ⟨_, hi, h.apply_symm_apply _⟩
          exact m.2 ⟨x, hx, g.injective (Subtype.ext hxe)⟩
        | cast i => exact (g m.1).2 (mem_iUnion.2 ⟨i, himg i ▸ ⟨_, hi, h.apply_symm_apply _⟩⟩)⟩
    have hΦs : Surjective Φ := fun y => by
      have hy : h y.1 ∈ (⋃ i, s i '' {p | ‖p.2‖ < 1})ᶜ := fun hm => by
        obtain ⟨i, hi⟩ := mem_iUnion.1 hm
        rw [← himg i, h.injective.mem_set_image] at hi
        exact y.2 (mem_iUnion.2 ⟨_, hi⟩)
      refine ⟨⟨g.symm ⟨_, hy⟩, fun ⟨x, hx, hxe⟩ => ?_⟩, Subtype.ext ?_⟩
      · have hm : h y.1 ∈ ι '' T := ⟨x, hx, by simp [hιdef, hxe]⟩
        rw [← hT, h.injective.mem_set_image] at hm
        exact y.2 (mem_iUnion.2 ⟨_, hm⟩)
      · simp [Φ]
    have hT₀ : IsOpen T := hσ₀i ▸ hσ₀e.isOpenMap _
      (isOpen_lt (continuous_snd.norm) continuous_const)
    have : CompactSpace ↥(e '' T)ᶜ :=
      isCompact_iff_compactSpace.1 (he.isOpenMap _ hT₀).isClosed_compl.isCompact
    exact (show Continuous Φ by
      exact (h.symm.continuous.comp (continuous_subtype_val.comp
        (g.continuous.comp continuous_subtype_val))).subtype_mk _).homeoOfEquivCompactToT2
      (f := Equiv.ofBijective Φ ⟨fun a b hab => Subtype.ext (g.injective (Subtype.ext
        (h.symm.injective (congrArg Subtype.val hab)))), hΦs⟩)

end Manifold3.BoundaryTori

end
