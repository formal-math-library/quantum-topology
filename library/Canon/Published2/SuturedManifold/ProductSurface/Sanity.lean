import Canon.Lemmas.Links2.SuturedManifold.Carrier
import Canon.Lemmas.Manifold3.AnnulusCollar
import Canon.Lemmas.TopManifold.Corner
import Canon.Lemmas.TopManifold.SubmanifoldBoundary
import Canon.Manifold3.Models.SolidTorus
import Canon.Published2.SuturedManifold.Parts.Sanity
import Canon.Published2.SuturedManifold.ProductSurface
import Canon.Sutured.DecomposingSurface.Sanity

/-!
# Tests for product discs and product annuli

A vertical disc through the axis of the ball with one suture is a product disc, a horizontal disc is
none. In a product sutured manifold the product of a curve in the surface with the interval is a
product annulus.
-/

namespace Published2.SuturedManifold.Test

open scoped Manifold ContDiff
open Set Topology Sutured.Test

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : Sutured.SuturedManifold o}

theorem rPlus_subset_positivePart : γ.rPlus ⊆ positivePart γ := subset_union_left

theorem rMinus_subset_negativePart : γ.rMinus ⊆ negativePart γ := subset_union_left

theorem disjoint_rPlus_negativePart : Disjoint γ.rPlus (negativePart γ) := by
  refine disjoint_left.2 fun x hx h => ?_
  rcases h with h | h
  · exact γ.disjoint_rPlus_rMinus.le_bot ⟨hx, h⟩
  · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 h
    exact absurd ((γ.mem_rPlus_iff i p).1 hx) (by linarith [hp.2])

omit [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] in
/-- The boundary of a properly embedded annulus consists of its two boundary circles. -/
theorem mem_boundary_annulus_iff {A : Set M} (hA : TopManifold.IsProperSubmanifold 3 2 A)
    (h : Circle × unitInterval ≃ₜ A) (p : Circle × unitInterval) :
    (h p : M) ∈ (𝓡∂ 3).boundary M ↔ p.2 = 0 ∨ p.2 = 1 := by
  rw [← TopManifold.boundary_eq_modelBoundary, ← hA.mem_boundary_subtype_iff (h p)]
  have h1 := TopManifold.preimage_boundary (n := 2) h
  rw [TopManifold.boundary_circle_prod_unitInterval] at h1
  exact Set.ext_iff.1 h1 p

/-- A decomposing surface that is an annulus with one boundary circle in `R₊` and the other in `R₋`
is a product annulus. -/
theorem isProductAnnulus_carrier (S : Sutured.DecomposingSurface γ)
    (e : Circle × unitInterval ≃ₜ S.Surface) (h0 : ∀ z, S.tube (e (z, 0), 0) ∈ γ.rMinus)
    (h1 : ∀ z, S.tube (e (z, 1), 0) ∈ γ.rPlus) : IsProductAnnulus γ S.carrier := by
  have hA : TopManifold.IsProperSubmanifold 3 2 S.carrier :=
    isProperSubmanifold_image_tube S.isDecomposingTube.2.1
  let h : Circle × unitInterval ≃ₜ S.carrier :=
    e.trans (tubeHomeomorph S.isDecomposingTube.2.1.isEmbedding)
  refine ⟨hA, disjoint_left.2 fun x hx hs => ?_, h, fun z => .inl (h0 z), fun z => .inl (h1 z)⟩
  obtain ⟨i, z, rfl⟩ := (mem_sutures_iff_exists _ _).1 hs
  obtain ⟨⟨w, t⟩, hp⟩ := h.surjective ⟨_, hx⟩
  have hp' : (h (w, t) : M) = γ.collar i (z, 0) := congrArg Subtype.val hp
  have hb := (mem_boundary_annulus_iff hA h (w, t)).1
    (by rw [hp']; exact γ.collar_subset i (mem_range_self _))
  rcases hb with hb | hb
  · obtain rfl : t = 0 := hb
    have := h0 w
    rw [show S.tube (e (w, 0), 0) = γ.collar i (z, 0) from hp', γ.mem_rMinus_iff] at this
    norm_num at this
  · obtain rfl : t = 1 := hb
    have := h1 w
    rw [show S.tube (e (w, 1), 0) = γ.collar i (z, 0) from hp', γ.mem_rPlus_iff] at this
    norm_num at this

/-- An arc that crosses an annulus of the sutured manifold and meets the suture once passes there
from the negative to the positive part of the boundary. -/
theorem mem_closure_of_isCrossingArc {i : Fin γ.numAnnuli} {C : Set M}
    (hC : Sutured.IsCrossingArc γ i C) (hsub : C ⊆ range (γ.collar i)) {x : M} (hx : x ∈ C)
    (hs : x ∈ sutures γ) : x ∈ closure (C ∩ (positivePart γ \ sutures γ)) ∧
      x ∈ closure (C ∩ (negativePart γ \ sutures γ)) := by
  obtain ⟨⟨h, z0, z1, h0, h1⟩, z, hz, huniq⟩ := hC
  have hemb := (γ.collar_isEmbedding i).toHomeomorph
  let k : unitInterval → Circle × ℝ :=
    fun t => (γ.collar_isEmbedding i).toHomeomorph.symm ⟨h t, hsub (h t).2⟩
  have hk : ∀ t, γ.collar i (k t) = h t := fun t =>
    congrArg Subtype.val ((γ.collar_isEmbedding i).toHomeomorph.apply_symm_apply _)
  have hkc : Continuous k := (γ.collar_isEmbedding i).toHomeomorph.symm.continuous.comp
    ((continuous_subtype_val.comp h.continuous).subtype_mk _)
  have hg : Continuous fun t => (k t).2 := continuous_snd.comp hkc
  have hinj := (γ.collar_isEmbedding i).injective
  have hk0 : (k 0).2 = -1 := congrArg Prod.snd (hinj ((hk 0).trans h0))
  have hk1 : (k 1).2 = 1 := congrArg Prod.snd (hinj ((hk 1).trans h1))
  have hmem : ∀ t, (h t : M) ∈ sutures γ ↔ (k t).2 = 0 := fun t => by
    rw [← positivePart_inter_negativePart, mem_inter_iff, ← hk, collar_mem_positivePart,
      collar_mem_negativePart]
    exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩
  obtain ⟨t₀, ht₀⟩ := h.surjective ⟨x, hx⟩
  have hx' : (h t₀ : M) = x := congrArg Subtype.val ht₀
  have hz0 : (k t₀).2 = 0 := (hmem t₀).1 (hx' ▸ hs)
  have hzero : ∀ t, (k t).2 = 0 → t = t₀ := fun t ht => by
    have hC' : ∀ t, (k t).2 = 0 → (k t).1 = z := fun t ht => huniq _ (by
      show γ.collar i ((k t).1, 0) ∈ C
      rw [← ht, Prod.mk.eta, hk]
      exact (h t).2)
    refine h.injective (Subtype.ext ?_)
    rw [← hk, ← hk]
    exact congrArg _ (Prod.ext ((hC' t ht).trans (hC' t₀ hz0).symm) (ht.trans hz0.symm))
  have hneg : ∀ t < t₀, (k t).2 < 0 := fun t ht => by
    by_contra hcon
    obtain ⟨s, hs, hs'⟩ := intermediate_value_Icc (show (0 : unitInterval) ≤ t from t.2.1)
      hg.continuousOn (show (0 : ℝ) ∈ Icc _ _ from ⟨by rw [hk0]; norm_num, not_lt.1 hcon⟩)
    exact (hs.2.trans_lt ht).ne (hzero s hs')
  have hpos : ∀ t, t₀ < t → 0 < (k t).2 := fun t ht => by
    by_contra hcon
    obtain ⟨s, hs, hs'⟩ := intermediate_value_Icc (show t ≤ 1 from t.2.2)
      hg.continuousOn (show (0 : ℝ) ∈ Icc _ _ from ⟨not_lt.1 hcon, by rw [hk1]; norm_num⟩)
    exact (ht.trans_le hs.1).ne (hzero s hs').symm
  have hcont : Continuous fun t => (h t : M) := continuous_subtype_val.comp h.continuous
  constructor
  · have hne : t₀ ≠ 1 := fun e => by rw [e, hk1] at hz0; norm_num at hz0
    have hcl : t₀ ∈ closure (Ioi t₀) := by
      rw [closure_Ioi' ⟨1, lt_of_le_of_ne (show t₀ ≤ 1 from t₀.2.2) hne⟩]
      exact self_mem_Ici
    rw [← hx']
    refine map_mem_closure (f := fun t => (h t : M)) hcont hcl fun t ht => ⟨(h t).2, ?_, fun hs => ?_⟩
    · show (h t : M) ∈ _
      rw [← hk, collar_mem_positivePart]
      exact (hpos t ht).le
    · exact (hpos t ht).ne' ((hmem t).1 hs)
  · have hne : t₀ ≠ 0 := fun e => by rw [e, hk0] at hz0; norm_num at hz0
    have hcl : t₀ ∈ closure (Iio t₀) := by
      rw [closure_Iio' ⟨0, lt_of_le_of_ne (show 0 ≤ t₀ from t₀.2.1) hne.symm⟩]
      exact self_mem_Iic
    rw [← hx']
    refine map_mem_closure (f := fun t => (h t : M)) hcont hcl fun t ht => ⟨(h t).2, ?_, fun hs => ?_⟩
    · show (h t : M) ∈ _
      rw [← hk, collar_mem_negativePart]
      exact (hneg t ht).le
    · exact (hneg t ht).ne ((hmem t).1 hs)

/-- A decomposing surface that is a disc, meets the annuli in arcs and has two points in common with
the sutures is a product disc. -/
theorem isProductDisc_carrier (S : Sutured.DecomposingSurface γ)
    (e : S.Surface ≃ₜ Metric.closedBall (0 : ℂ) 1) (h2 : (S.carrier ∩ sutures γ).encard = 2)
    (harc : ∀ i, ∀ x ∈ S.carrier ∩ γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1},
      Sutured.IsCrossingArc γ i
        (connectedComponentIn (S.carrier ∩ γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) x)) :
    IsProductDisc γ S.carrier := by
  refine ⟨isProperSubmanifold_image_tube S.isDecomposingTube.2.1,
    ⟨(tubeHomeomorph S.isDecomposingTube.2.1.isEmbedding).symm.trans e⟩, h2, ?_⟩
  rintro x ⟨hx, hs⟩
  obtain ⟨i, z, rfl⟩ := (mem_sutures_iff_exists _ _).1 hs
  have hx' : γ.collar i (z, 0) ∈ S.carrier ∩ γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1} :=
    ⟨hx, (z, 0), by simp, rfl⟩
  have hsub := connectedComponentIn_subset
    (S.carrier ∩ γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) (γ.collar i (z, 0))
  have h := mem_closure_of_isCrossingArc (harc i _ hx')
    (hsub.trans (inter_subset_right.trans (image_subset_range _ _)))
    (mem_connectedComponentIn hx') hs
  have hC := inter_subset_inter_left (positivePart γ \ sutures γ) (hsub.trans inter_subset_left)
  have hC' := inter_subset_inter_left (negativePart γ \ sutures γ) (hsub.trans inter_subset_left)
  exact ⟨closure_mono hC h.1, closure_mono hC' h.2⟩

/-- The vertical disc through the axis of the ball with one suture is a product disc. -/
theorem isProductDisc_ballSutured : IsProductDisc ballSutured {q | q.val 0 = 0} := by
  have h := isProductDisc_carrier meridianDisc Manifold3.SolidTorus.complexDisc.symm ?_ ?_
  · rwa [carrier_meridianDisc] at h
  · rw [carrier_meridianDisc, sutures_ballSutured]
    have hn : ∀ σ : ℝ, σ ^ 2 = 1 → ‖(!₂[0, σ, 0] : EuclideanSpace ℝ (Fin 3))‖ = 1 := fun σ h =>
      norm_eq_one_of_sum_sq (by simpa using h)
    have hset : {q : Manifold.ClosedBall 3 | q.val 0 = 0} ∩ {q | ‖q.val‖ = 1 ∧ q.val 2 = 0} =
        {Manifold.ClosedBall.mk !₂[0, 1, 0] (hn 1 (by norm_num)).le,
          Manifold.ClosedBall.mk !₂[0, -1, 0] (hn (-1) (by norm_num)).le} := by
      ext q
      constructor
      · rintro ⟨h0, h1, h2⟩
        have h3 := sum_sq_of_norm_eq_one h1
        replace h0 : q.val 0 = 0 := h0
        rw [h0, h2] at h3
        have h4 : (q.val 1 - 1) * (q.val 1 + 1) = 0 := by linarith
        rcases mul_eq_zero.1 h4 with h4 | h4
        · refine .inl (Manifold.ClosedBall.ext ?_)
          ext i
          fin_cases i
          exacts [h0, by simpa using sub_eq_zero.1 h4, h2]
        · refine .inr (Manifold.ClosedBall.ext ?_)
          ext i
          fin_cases i
          exacts [h0, by simpa using eq_neg_of_add_eq_zero_left h4, h2]
      · rintro (rfl | rfl)
        exacts [⟨rfl, hn 1 (by norm_num), rfl⟩, ⟨rfl, hn (-1) (by norm_num), rfl⟩]
    rw [hset, encard_pair]
    intro e
    have := congrArg (fun q : Manifold.ClosedBall 3 => q.val 1) e
    have h1 : (1 : ℝ) = -1 := this
    norm_num at h1
  · intro i x hx
    rw [carrier_meridianDisc, collar_image_ballSutured] at hx ⊢
    obtain ⟨w, -, e⟩ := connectedComponentIn_meridian hx
    rw [e]
    exact isCrossingArc_meridianArc i w

/-- A horizontal disc in the ball with one suture is no product disc: it misses the suture or
contains it. -/
theorem not_isProductDisc_horizontal (c : ℝ) :
    ¬ IsProductDisc ballSutured {q | q.val 2 = c} := by
  rintro ⟨-, -, h2, h⟩
  obtain ⟨x, hx⟩ : ({q | q.val 2 = c} ∩ sutures ballSutured).Nonempty :=
    nonempty_of_encard_ne_zero (by rw [h2]; norm_num)
  obtain ⟨y, hy, hp, hs⟩ := closure_nonempty_iff.1 ⟨x, (h x hx).1⟩
  rw [sutures_ballSutured] at hx hs
  rw [positivePart_ballSutured] at hp
  exact hs ⟨hp.1, (show y.val 2 = c from hy).trans ((show x.val 2 = c from hx.1).symm.trans hx.2.2)⟩

/-- In a product sutured manifold the product of an open annulus in the surface and the interval is
a product neighbourhood of a product annulus. -/
theorem exists_isProductAnnulus_of_isProduct (hγ : γ.IsProduct) {c : Circle × ℝ → γ.rPlus}
    (hc : IsOpenEmbedding c) (hd : ∀ p, (c p : M) ∉ γ.annuli) :
    ∃ A, IsProductAnnulus γ A ∧ A ∩ (𝓡∂ 3).boundary M ⊆ γ.rPlus ∪ γ.rMinus ∧
      ∀ z, (c (z, 0) : M) ∈ A := by
  obtain ⟨-, -, h, h1, hm, ha⟩ := hγ
  let lift : unitInterval ≃ₜ Icc (-1 : ℝ) 1 :=
    { toFun := fun s => ⟨2 * (s : ℝ) - 1, by linarith [s.2.1], by linarith [s.2.2]⟩
      invFun := fun t => ⟨((t : ℝ) + 1) / 2, by linarith [t.2.1], by linarith [t.2.2]⟩
      left_inv := fun s => Subtype.ext (by simp)
      right_inv := fun t => Subtype.ext (by simp; ring)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let σ : (Circle × unitInterval) × ℝ ≃ₜ (Circle × ℝ) × unitInterval :=
    { toFun := fun q => ((q.1.1, q.2), q.1.2)
      invFun := fun q => ((q.1.1, q.2), q.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let d : (Circle × unitInterval) × ℝ → M := fun q => h (c (q.1.1, q.2), lift q.1.2)
  have hde : IsOpenEmbedding d :=
    h.isOpenEmbedding.comp ((hc.prodMap lift.isOpenEmbedding).comp σ.isOpenEmbedding)
  have hemb : IsEmbedding fun y : Circle × unitInterval => d (y, 0) :=
    hde.isEmbedding.comp (isEmbedding_prodMkLeft 0)
  have hA : TopManifold.IsProperSubmanifold 3 2 (range fun y => d (y, 0)) :=
    Manifold3.isProperSubmanifold_range_annulus hde (isCompact_range hemb.continuous).isClosed
  have h0 : ∀ z, d ((z, 0), 0) ∈ γ.rMinus := fun z => by
    rw [← hm]
    refine mem_image_of_mem h ?_
    show 2 * ((0 : unitInterval) : ℝ) - 1 = -1
    simp
  have h1' : ∀ z, d ((z, 1), 0) = c (z, 0) := fun z => by
    have e : lift 1 = ⟨1, by norm_num⟩ := Subtype.ext (by
      show 2 * ((1 : unitInterval) : ℝ) - 1 = 1
      norm_num)
    show h (c (z, 0), lift 1) = c (z, 0)
    rw [e]
    exact h1 (c (z, 0))
  refine ⟨range fun y => d (y, 0), ⟨hA, disjoint_left.2 ?_, hemb.toHomeomorph, fun z => .inl (h0 z),
    fun z => .inl ?_⟩, ?_, fun z => ⟨(z, 1), h1' z⟩⟩
  · rintro _ ⟨y, rfl⟩ hs
    obtain ⟨i, z, hz⟩ := (mem_sutures_iff_exists _ _).1 hs
    have hmem : d (y, 0) ∈ γ.annuli := by
      show (fun y => d (y, 0)) y ∈ γ.annuli
      rw [← hz]
      exact mem_iUnion.2 ⟨i, (z, 0), by simp, rfl⟩
    rw [← ha] at hmem
    obtain ⟨q, hq, hq'⟩ := hmem
    obtain rfl := h.injective hq'
    exact hd _ hq
  · show d ((z, 1), 0) ∈ γ.rPlus
    rw [h1' z]
    exact (c (z, 0)).2
  · rintro _ ⟨⟨y, rfl⟩, hb⟩
    rcases (mem_boundary_annulus_iff hA hemb.toHomeomorph y).1 hb with hb | hb
    · obtain ⟨z, s⟩ := y
      obtain rfl : s = 0 := hb
      exact .inr (h0 z)
    · obtain ⟨z, s⟩ := y
      obtain rfl : s = 1 := hb
      refine .inl ?_
      show d ((z, 1), 0) ∈ γ.rPlus
      rw [h1' z]
      exact (c (z, 0)).2

/-- An open annulus in the open disc. -/
theorem exists_openAnnulus_disc : ∃ c : Circle × ℝ → Metric.closedBall (0 : ℂ) 1,
    IsOpenEmbedding c ∧ ∀ p, ‖(c p : ℂ)‖ < 1 := by
  let f : Circle × ℝ → ℂ := fun p => Homeomorph.unitBall ((Real.exp p.2 : ℂ) * (p.1 : ℂ))
  have hf : IsOpenEmbedding f :=
    Metric.isOpen_ball.isOpenEmbedding_subtypeVal.comp
      (Homeomorph.unitBall.isOpenEmbedding.comp Manifold3.StandardTorus.isOpenEmbedding_coe_polar)
  have hn : ∀ p, ‖f p‖ < 1 := fun p => mem_ball_zero_iff.1 (Homeomorph.unitBall _).2
  let c : Circle × ℝ → Metric.closedBall (0 : ℂ) 1 :=
    fun p => ⟨f p, mem_closedBall_zero_iff.2 (hn p).le⟩
  have hc : Continuous c := hf.continuous.subtype_mk _
  refine ⟨c, ⟨.of_comp hc continuous_subtype_val hf.isEmbedding, ?_⟩, hn⟩
  convert hf.isOpen_range.preimage continuous_subtype_val using 1
  ext w
  exact ⟨fun ⟨p, hp⟩ => ⟨p, congrArg Subtype.val hp⟩, fun ⟨p, hp⟩ => ⟨p, Subtype.ext hp⟩⟩

/-- The ball with one suture contains a product annulus. For the ball with two parallel sutures,
where both ends of the annulus are in `R₊`, it is none. -/
theorem exists_isProductAnnulus_ballSutured :
    ∃ A, IsProductAnnulus ballSutured A ∧ ¬ IsProductAnnulus twoSutures A := by
  obtain ⟨c, hc, hn⟩ := exists_openAnnulus_disc
  let c' : Circle × ℝ → ballSutured.rPlus := fun p => (capDisc 1 (one_pow 2)).symm (c p)
  obtain ⟨A, hA, hb, -⟩ := exists_isProductAnnulus_of_isProduct isProduct_ballSutured (c := c')
    ((capDisc 1 (one_pow 2)).symm.isOpenEmbedding.comp hc) fun p => by
      rw [annuli_ballSutured]
      rintro ⟨-, h⟩
      have h1 : (c p : ℂ).re ^ 2 + (c p : ℂ).im ^ 2 < 1 := by
        have h3 := Complex.sq_norm (c p : ℂ)
        rw [Complex.normSq_apply] at h3
        nlinarith [hn p, norm_nonneg (c p : ℂ)]
      have h2 : ((c' p : Manifold.ClosedBall 3)).val 2 =
          1 * Real.sqrt (1 - ((c p : ℂ).re ^ 2 + (c p : ℂ).im ^ 2) / 2) := rfl
      rw [h2, one_mul, abs_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_inv] at h
      exact absurd h (not_le.2 (Real.sqrt_lt_sqrt (by norm_num) (by linarith)))
  refine ⟨A, hA, fun h => ?_⟩
  obtain ⟨hA, -, e, he, -⟩ := h
  have h1 : (e (1, 0) : Manifold.ClosedBall 3) ∈ twoSutures.rPlus := by
    rw [twoSutures_rPlus_eq]
    exact hb ⟨(e (1, 0)).2, (mem_boundary_annulus_iff hA e _).2 (.inl rfl)⟩
  exact disjoint_rPlus_negativePart.le_bot ⟨h1, he 1⟩

/-- Some sutured manifold has a product disc that meets the sutures in two given points. -/
theorem exists_isProductDisc :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (γ : Sutured.SuturedManifold o) (D : Set X) (x y : X),
      IsProductDisc γ D ∧ x ≠ y ∧ D ∩ sutures γ = {x, y} := by
  obtain ⟨x, y, hxy, h⟩ := encard_eq_two.1 isProductDisc_ballSutured.2.2.1
  exact ⟨_, _, _, inferInstance, inferInstance, inferInstance, _, ballSutured, _, x, y,
    isProductDisc_ballSutured, hxy, h⟩

/-- Some sutured manifold has a product annulus, which meets both parts of the boundary. -/
theorem exists_isProductAnnulus :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (γ : Sutured.SuturedManifold o) (A : Set X),
      IsProductAnnulus γ A ∧ (A ∩ positivePart γ).Nonempty ∧ (A ∩ negativePart γ).Nonempty := by
  obtain ⟨A, hA, -⟩ := exists_isProductAnnulus_ballSutured
  have hA' := hA
  obtain ⟨-, -, h, h0, h1⟩ := hA'
  exact ⟨_, _, _, inferInstance, inferInstance, inferInstance, _, ballSutured, A, hA,
    ⟨_, (h (1, 1)).2, h1 1⟩, ⟨_, (h (1, 0)).2, h0 1⟩⟩

end Published2.SuturedManifold.Test
