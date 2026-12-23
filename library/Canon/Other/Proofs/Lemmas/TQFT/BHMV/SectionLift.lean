import Canon.Other.Proofs.Lemmas.Skein.EmbeddedProjection
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.CutLoops
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.UprightOval

/-!
# Upright sections of the standard surface as loops near the boundary

Raised close to the boundary, the flat lift of an oval in which an upright plane cuts the standard
surface is the oval pushed along the gradient of the rounded profile. Its framing turns to the
first axis, it straightens back into the plane and becomes a loop of a profile shape in the
collar. So the operator of the flat lift adds the upright loops of the kinds of the plane.

## Main results

* `Canon.StandardSurface.UprightOval.adds_flatLift`
-/

noncomputable section

open Set Filter Function
open scoped Topology Manifold ContDiff

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction
open Skein (spaceFramedPoint IsSpaceKnot LoopShape)
open Skein.Closure (cn sn)

variable {g : ℕ}

namespace UprightOval

variable (σ : UprightOval g)

/-- The pushed oval is smooth in all its arguments. -/
lemma contDiff_pushed : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => σ.pushed p.1 p.2.1 p.2.2 := by
  have ht : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.2 := contDiff_snd.snd
  have hw : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.1 := contDiff_snd.fst
  have hc := Skein.Closure.contDiff_cn.comp ht
  refine contDiff_piLp' 2 fun i => ?_
  fin_cases i
  · simpa [pushed] using contDiff_const.add
      (((contDiff_const.sub contDiff_fst).mul hw).mul ((σ.contDiff_push 0).comp hc))
  · simpa [pushed] using (σ.contDiff_ordinate.comp hc).add (hw.mul ((σ.contDiff_push 1).comp hc))
  · simpa [pushed] using ((Skein.Closure.contDiff_sn.comp ht).mul
      (σ.contDiff_stretch_cn.comp ht)).mul (contDiff_const.sub (contDiff_const.mul hw))

/-- The velocity of a pushed oval with a moving depth, in the plane of the section. -/
lemma velocity_pushed {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (t : ℝ) :
    deriv (fun t => σ.pushed 0 (w t) t) t 1 =
        -(2 * Real.pi * sn t) * (deriv σ.ordinate (cn t) + w t * deriv (σ.push 1) (cn t)) +
          deriv w t * σ.push 1 (cn t) ∧
      deriv (fun t => σ.pushed 0 (w t) t) t 2 =
        2 * Real.pi * (cn t * σ.stretch (cn t) - sn t ^ 2 * deriv σ.stretch (cn t)) *
            (1 - 2 * w t) -
          2 * deriv w t * (sn t * σ.stretch (cn t)) := by
  have hd : ∀ i : Fin 3, deriv (fun t => σ.pushed 0 (w t) t) t i =
      deriv (fun t => σ.pushed 0 (w t) t i) t := fun i =>
    ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
      ((σ.contDiff_pushed.comp (contDiff_const.prodMk (hw.prodMk contDiff_id))).differentiable
        (by simp) t).hasDerivAt).deriv.symm
  have dw := (hw.differentiable (by simp) t).hasDerivAt
  have dc := Skein.Closure.hasDerivAt_cn t
  have dΦ := ((σ.contDiffAt_stretch _ (cn_mem t)).differentiableAt (by simp)).hasDerivAt.comp t dc
  refine ⟨?_, ?_⟩
  · rw [hd 1]
    refine HasDerivAt.deriv ?_
    have := ((σ.contDiff_ordinate.differentiable (by simp) _).hasDerivAt.comp t dc).fun_add
      (dw.fun_mul ((((σ.contDiff_push 1).differentiable (by simp)) _).hasDerivAt.comp t dc))
    refine (this.congr_of_eventuallyEq (.of_forall fun s => by simp [pushed])).congr_deriv ?_
    simp only [comp_apply]
    ring
  · rw [hd 2]
    refine HasDerivAt.deriv ?_
    have := ((Skein.Closure.hasDerivAt_sn t).fun_mul dΦ).fun_mul
      ((dw.const_mul (2 : ℝ)).const_sub 1)
    refine (this.congr_of_eventuallyEq (.of_forall fun s => by simp [pushed])).congr_deriv ?_
    simp only [comp_apply]
    ring

/-- The ordinates strictly inside the segment are those of strictly smaller cosine. -/
lemma exists_ordinate_eq {y : ℝ} (hy : y ∈ Ioo (σ.ordinate (-1)) (σ.ordinate 1)) :
    ∃ a ∈ Ioo (-1 : ℝ) 1, σ.ordinate a = y :=
  intermediate_value_Ioo (by norm_num) σ.contDiff_ordinate.continuous.continuousOn hy

/-- Over the open segment the profile is positive. -/
lemma profile_pos {y : ℝ} (hy : y ∈ Ioo (σ.ordinate (-1)) (σ.ordinate 1)) (z : ℝ) :
    0 < profile g !₂[σ.abscissa, y, z] := by
  obtain ⟨a, ha, rfl⟩ := σ.exists_ordinate_eq hy
  rw [profile_congr (q' := !₂[σ.abscissa, σ.ordinate a, 0]) (by simp) (by simp),
    σ.profile_eq a (Ioo_subset_Icc_self ha)]
  have := σ.stretch_pos a (Ioo_subset_Icc_self ha)
  exact mul_pos (by nlinarith [ha.1, ha.2]) (pow_pos this 2)

lemma rounded_unsqueeze_plane {y : ℝ} (hy : y ∈ Ioo (σ.ordinate (-1)) (σ.ordinate 1)) (z : ℝ) :
    rounded g (unsqueeze g !₂[σ.abscissa, y, z]) =
      profile g !₂[σ.abscissa, y, z] * (4 * z * (1 - z)) := by
  rw [rounded, profile_unsqueeze]
  simp [unsqueeze, mul_pow, Real.sq_sqrt (σ.profile_pos hy z).le]
  ring

/-- The collar as a map to the rounded region. -/
def roundedCollar (g : ℕ) (p : Surface g × openUnitInterval) : Space :=
  StandardCollar.normalMap g (StandardCollar.sink g (StandardCollar.levelPoint g p))

lemma sink_fst {p : Surface g × ℝ} (hp : p.2 ∈ Ioo 0 (StandardCollar.level g)) :
    StandardCollar.sink g p = (p.1, (StandardCollar.sink g p).2) :=
  Prod.ext (congrArg Prod.fst (StandardCollar.sink_spec g hp).2 :) rfl

lemma contMDiff_roundedCollar : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ (roundedCollar g) := fun p =>
  (StandardCollar.contMDiff_normalMap g _).comp p
    ((StandardCollar.contMDiffAt_sink g (StandardCollar.levelPoint_snd_mem g p)).comp p
      (StandardCollar.contMDiff_levelPoint g p))

lemma injective_roundedCollar : Injective (roundedCollar g) := fun _ _ h =>
  StandardCollar.injective_collar g (Subtype.ext (congrArg (squeeze g) h))

lemma range_roundedCollar_superset :
    {q : Space | rounded g q ∈ Ioo 0 (StandardCollar.level g)} ⊆ range (roundedCollar g) := by
  intro q hq
  have hL := (StandardCollar.level_spec g).1
  have h1 : rounded g q / StandardCollar.level g < 1 := (div_lt_one hL).2 hq.2
  have h0 : 0 < rounded g q / StandardCollar.level g := div_pos hq.1 hL
  let t : openUnitInterval :=
    ⟨(1 - rounded g q / StandardCollar.level g) / 2, by linarith, by linarith⟩
  obtain ⟨p, -, hp⟩ := (StandardCollar.mem_image_collar_upper g
    (p := ⟨squeeze g q, squeeze_mem hq.1⟩) (t := t)).2 (by
    rw [unsqueeze_squeeze hq.1]
    show rounded g q < StandardCollar.level g * (1 - (1 - rounded g q / StandardCollar.level g) / 2)
    field_simp
    linarith [hq.2])
  refine ⟨p, ?_⟩
  have e := congrArg (fun x : standardHandlebodyUnion [g] => unsqueeze g x.1) hp
  simp only [StandardCollar.collar, unsqueeze_squeeze (StandardCollar.rounded_pos g p),
    unsqueeze_squeeze hq.1] at e
  exact e

lemma tangentMap_collar (p : TangentBundle ((𝓡 2).prod 𝓘(ℝ)) (Surface g × openUnitInterval)) :
    tangentMap ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (Subtype.val ∘ StandardCollar.collar g) p =
      tangentMap (𝓡 3) (𝓡 3) (squeeze g)
        (tangentMap ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (roundedCollar g) p) :=
  tangentMap_comp_at (f := roundedCollar g) (g := squeeze g) p
    ((contDiffAt_squeeze (StandardCollar.rounded_pos g _)).contMDiffAt.mdifferentiableAt (by simp))
    (contMDiff_roundedCollar.mdifferentiableAt (by simp))

lemma bijective_mfderiv_roundedCollar (p : Surface g × openUnitInterval) :
    Bijective (mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (roundedCollar g) p) := by
  have hc : Bijective
      (mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (Subtype.val ∘ StandardCollar.collar g) p) := by
    rw [mfderiv_comp p ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      ((StandardCollar.contMDiff_collar g).mdifferentiableAt (by simp))]
    exact (ManifoldOrientation.bijective_differential_val (I := 𝓡 3) _
      (StandardCollar.collar g p)).comp (StandardCollar.bijective_differential_collar g p)
  have hi : Injective (mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (roundedCollar g) p) := fun a b h => by
    refine hc.1 ?_
    have ha := congrArg (fun x : TangentBundle (𝓡 3) Space => x.2) (tangentMap_collar ⟨p, a⟩)
    have hb := congrArg (fun x : TangentBundle (𝓡 3) Space => x.2) (tangentMap_collar ⟨p, b⟩)
    refine ha.trans (Eq.trans ?_ hb.symm)
    show mfderiv _ _ (squeeze g) (roundedCollar g p) _ =
      mfderiv _ _ (squeeze g) (roundedCollar g p) _
    simp only [tangentMap, h]
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [Module.finrank_prod])
    (f := (differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (roundedCollar g) p).toLinearMap)).1 hi⟩

/-- A knot family of space inside a chart joins isotopic lifts of its ends. -/
lemma exists_lift_spaceKnot {j : Surface g × openUnitInterval → Space}
    (hj : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ j) (hji : Injective j)
    (hjd : ∀ p, Bijective (mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) j p)) {P W : ℝ × ℝ → Space}
    (hP : ContDiff ℝ ∞ P) (hW : ContDiff ℝ ∞ W)
    (hknot : ∀ u ∈ Icc (0 : ℝ) 1, IsSpaceKnot (fun t => P (u, t)) fun t => W (u, t))
    (hin : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, P (u, t) ∈ range j)
    {L : FramedLink ((𝓡 2).prod 𝓘(ℝ)) (Surface g × openUnitInterval)}
    (hL : tangentMap ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) j '' L.support =
      range fun t => spaceFramedPoint (P (0, t)) (W (0, t))) :
    ∃ L', L.IsIsotopic L' ∧ tangentMap ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) j '' L'.support =
      range fun t => spaceFramedPoint (P (1, t)) (W (1, t)) := by
  have : Nonempty (Surface g × openUnitInterval) := ⟨(Classical.arbitrary _, middleHeight)⟩
  have hF := Skein.isSmoothFamily_spaceKnot P W hP hW hknot
  have hmem : ∀ s, (hF.member s).image ⊆ range j := fun s x hx => by
    obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hx
    exact hin _ ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩ t
  obtain ⟨Ψ, hΨ, hm⟩ := hF.exists_lift hj hji hjd hmem
  have hs : ∀ s, (hF.member s).support = range fun t =>
      spaceFramedPoint (P (Real.smoothTransition s, t)) (W (Real.smoothTransition s, t)) :=
    fun s => by
      ext x
      simp only [FramedLink.support, FramedLink.IsSmoothFamily.member, mem_iUnion, exists_const]
  refine ⟨hΨ.member 1, .trans _ (hΨ.member 0) _ (FramedLink.isIsotopic_of_support_eq ?_)
    hΨ.isIsotopic, by rw [hm, hs, Real.smoothTransition.one]⟩
  refine (injective_tangentMap hji fun p => (hjd p).injective).image_injective ?_
  rw [hL, hm, hs, Real.smoothTransition.zero]

open BHMVPlanar (LoopKind turnAxes)

variable {R : Type*} [CommRing R] {A : Rˣ}
  {Φ : SkeinAlgebra (StandardCollar.orientation g) R A →ₐ[R]
    Module.End R (bhmvStateSpace R A [g])}
  {κ : LoopKind [g]}


/-- Points of the plane near the rim or near the top or the bottom lie in the collar. -/
lemma mem_range_collar_of_near
    (hend : ∀ a ∈ Icc (-1 : ℝ) 1, 3 / 5 ≤ |a| →
      (1 - a ^ 2) * σ.stretch a ^ 2 < StandardCollar.level g / 2)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 4) (hηe : η * edge ≤ StandardCollar.level g / 4)
    {y : ℝ} (hy : y ∈ Ioo (σ.ordinate (-1)) (σ.ordinate 1)) {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1)
    (hcase : y ≤ σ.ordinate (-(3 / 5)) ∨ σ.ordinate (3 / 5) ≤ y ∨ z ≤ η / 2 ∨ 1 - η / 2 ≤ z) :
    !₂[σ.abscissa, y, z] ∈ range (Subtype.val ∘ StandardCollar.collar g) := by
  have hL := (StandardCollar.level_spec g).1
  have hq := σ.strictMonoOn_ordinate
  set L := StandardCollar.level g
  have hp := σ.profile_pos hy z
  have hmemH : !₂[σ.abscissa, y, z] ∈ standardHandlebodyUnion [g] :=
    mem_handlebody.2 ⟨hp, by simpa using hz.1, by simpa using hz.2⟩
  have hlt : rounded g (unsqueeze g !₂[σ.abscissa, y, z]) < L := by
    rw [σ.rounded_unsqueeze_plane hy]
    obtain ⟨a, ha, hay⟩ := σ.exists_ordinate_eq hy
    have hpa : profile g !₂[σ.abscissa, y, z] = (1 - a ^ 2) * σ.stretch a ^ 2 := by
      rw [profile_congr (q' := !₂[σ.abscissa, σ.ordinate a, 0]) (by simp [hay]) (by simp [hay]),
        σ.profile_eq a (Ioo_subset_Icc_self ha)]
    have h6 : (-(3 / 5) : ℝ) ∈ Icc (-1 : ℝ) 1 ∧ (3 / 5 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
    have hz1 : 4 * z * (1 - z) ≤ 1 := by nlinarith [sq_nonneg (2 * z - 1)]
    have hfirst : 3 / 5 ≤ |a| → profile g !₂[σ.abscissa, y, z] * (4 * z * (1 - z)) < L :=
      fun h => by
        have := hend a (Ioo_subset_Icc_self ha) h
        nlinarith [mul_le_mul_of_nonneg_left hz1 hp.le]
    have hsecond : 4 * z * (1 - z) ≤ 2 * η →
        profile g !₂[σ.abscissa, y, z] * (4 * z * (1 - z)) < L := fun h => by
      have := mul_le_mul (profile_le_edge g !₂[σ.abscissa, y, z]) h
        (by nlinarith [hz.1, hz.2]) edge_pos.le
      nlinarith
    rcases hcase with h | h | h | h
    · refine hfirst (le_abs.2 (.inr ?_))
      have := (hq.le_iff_le (Ioo_subset_Icc_self ha) h6.1).1 (hay ▸ h)
      linarith
    · exact hfirst (le_abs.2 (.inl ((hq.le_iff_le h6.2 (Ioo_subset_Icc_self ha)).1 (hay ▸ h))))
    · exact hsecond (by nlinarith [hz.1])
    · exact hsecond (by nlinarith [hz.2])
  have h0 : 0 < rounded g (unsqueeze g !₂[σ.abscissa, y, z]) := rounded_unsqueeze_pos hmemH
  obtain ⟨p, hp⟩ := range_roundedCollar_superset ⟨h0, hlt⟩
  refine ⟨p, ?_⟩
  show squeeze g (roundedCollar g p) = _
  rw [hp, squeeze_unsqueeze hmemH]

/-- Raised high enough the flat lift is the oval pushed by less than a given depth, framed along
the gradient. -/
lemma exists_isIsotopic_depth {γ : SimpleClosedCurve (𝓡 2) (Surface g)}
    (hγ : ∀ t, incl (γ t) = σ.point t) {δ : ℝ} (hδ : 0 < δ)
    (hδb : δ < 2 * StandardCollar.width g) :
    ∃ (L₁ : FramedLink ((𝓡 2).prod 𝓘(ℝ)) (Surface g × openUnitInterval)) (dep : ℝ → ℝ)
      (V : ℝ → Space), γ.flatLift.IsIsotopic L₁ ∧ ContDiff ℝ ∞ dep ∧ ContDiff ℝ ∞ V ∧
      (∀ t, dep (t + 1) = dep t ∧ V (t + 1) = V t) ∧ (∀ t, dep t ∈ Ioo 0 δ) ∧
      (∀ t, ∃ k : ℝ, k ≠ 0 ∧ V t = k • StandardCollar.gradient g (σ.point t)) ∧
      tangentMap ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (roundedCollar g) '' L₁.support =
        range fun t => spaceFramedPoint (σ.pushed 0 (dep t) t) (V t) := by
  have hL := (StandardCollar.level_spec g).1
  set L := StandardCollar.level g
  -- a height over which the collar is pushed less
  obtain ⟨μ, hμ, hμle⟩ := (isCompact_univ (X := Surface g)).exists_forall_le'
    (f := fun x => rounded g (StandardCollar.normalMap g (x, δ))) (a := 0)
    ((contDiff_rounded g).continuous.comp ((StandardCollar.contMDiff_normalMap g).continuous.comp
      (continuous_id.prodMk continuous_const))).continuousOn fun x _ =>
    (StandardCollar.rounded_normalMap_pos_iff g (y := (x, δ)) ⟨mem_univ _, by linarith, hδb⟩).2 hδ
  let τ : openUnitInterval :=
    ⟨max (1 / 2) (1 - μ / (2 * L)), lt_max_of_lt_left (by norm_num), max_lt (by norm_num)
      (by linarith [div_pos hμ (mul_pos two_pos hL)])⟩
  set v : ℝ := L * (1 - τ)
  have hv : v ∈ Ioo 0 L := StandardCollar.levelPoint_snd_mem g (γ 0, τ)
  have hvμ : v < μ := by
    calc v ≤ L * (μ / (2 * L)) := mul_le_mul_of_nonneg_left
          (by linarith [le_max_right (1 / 2) (1 - μ / (2 * L))]) hL.le
      _ < μ := by field_simp; linarith
  -- the flat lift moved to that height
  let L₁ : FramedLink ((𝓡 2).prod 𝓘(ℝ)) (Surface g × openUnitInterval) :=
    ⟨1, fun _ t => γ.verticalBand τ 1 t, isFramedLinkBand_graphLift (fun _ : Fin 1 => γ)
      (fun i j h => absurd (Subsingleton.elim i j) h) (h := fun _ _ => (τ : ℝ))
      (w := fun _ _ => 1) (fun _ => contDiff_const) (fun _ => contDiff_const) (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ => τ.2) fun _ _ => one_pos⟩
  have hA₁ : γ.flatLift.IsIsotopic L₁ :=
    FramedLink.isIsotopic_of_isVerticallyFramed_of_disjoint (L := γ.flatLift) (L' := L₁)
      (fun _ _ => ⟨1, one_pos, rfl⟩) (fun _ => γ) (fun _ _ => rfl)
      (fun i j h => absurd (Subsingleton.elim (α := Fin 1) i j) h) (Equiv.refl _) (h := fun _ => τ)
      (w := fun _ => 1) (fun _ => one_pos) fun _ => rfl
  let dep : ℝ → ℝ := fun t => (StandardCollar.sink g (γ t, v)).2
  have hω : ContDiff ℝ ∞ dep := contMDiff_iff_contDiff.1 fun t =>
    contMDiffAt_snd.comp t ((StandardCollar.contMDiffAt_sink g (p := (γ t, v)) hv).comp t
      (γ.contMDiff_toFun.prodMk contMDiff_const t))
  have hωb : ∀ t, dep t ∈ Ioo 0 δ ∧ StandardCollar.sink g (γ t, v) = (γ t, dep t) := fun t => by
    have e := sink_fst (p := (γ t, v)) hv
    obtain ⟨hb, he⟩ := StandardCollar.sink_spec g (p := (γ t, v)) hv
    have hr : rounded g (StandardCollar.normalMap g (γ t, dep t)) = v := by
      have := congrArg Prod.snd he
      rw [e] at this
      exact this
    rw [e] at hb
    have hmono := StandardCollar.strictMonoOn_rounded_normalMap g (γ t)
    refine ⟨⟨?_, ?_⟩, e⟩
    · exact (StandardCollar.rounded_normalMap_pos_iff g hb).1 (hr.symm ▸ hv.1)
    · refine (hmono.lt_iff_lt hb.2 ⟨by linarith, hδb⟩).1 ?_
      dsimp only
      rw [hr]
      exact hvμ.trans_le (hμle _ (mem_univ _))
  have hproj : ∀ t, roundedCollar g (γ t, τ) = σ.pushed 0 (dep t) t := fun t => by
    rw [← σ.normalMap_eq_pushed hγ]
    exact congrArg (StandardCollar.normalMap g) (hωb t).2
  let V : ℝ → Space := fun t =>
    (tangentMap ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (roundedCollar g) (γ.verticalBand τ 1 t)).2
  have hVs : ContDiff ℝ ∞ V := contMDiff_iff_contDiff.1
    ((contMDiff_snd_tangentBundle_modelSpace (EuclideanSpace ℝ (Fin 3)) (𝓡 3)).comp
      ((contMDiff_roundedCollar.contMDiff_tangentMap (by simp)).comp
        (L₁.isFramedLinkBand.smooth 0)))
  have hVn : ∀ t, ∃ k : ℝ, k ≠ 0 ∧ V t = k • StandardCollar.gradient g (incl (γ t)) := fun t => by
    let f : ℝ → Space := fun r => incl (γ t) +
      (StandardCollar.sink g (γ t, L * (1 - r))).2 • StandardCollar.gradient g (incl (γ t))
    have hd : DifferentiableAt ℝ (fun r => (StandardCollar.sink g (γ t, L * (1 - r))).2) (τ : ℝ) :=
      (mdifferentiableAt_iff_differentiableAt).1
        ((contMDiffAt_snd.comp (τ : ℝ) ((StandardCollar.contMDiffAt_sink g (p := (γ t, v)) hv).comp
          (f := fun r => (γ t, L * (1 - r))) (τ : ℝ) (contMDiff_const.prodMk
            (contDiff_const.mul (contDiff_const.sub contDiff_id)).contMDiff _))).mdifferentiableAt
              (by simp : (∞ : ℕ∞ω) ≠ 0))
    set k := deriv (fun r => (StandardCollar.sink g (γ t, L * (1 - r))).2) (τ : ℝ)
    have hf : HasDerivAt f (k • StandardCollar.gradient g (incl (γ t))) (τ : ℝ) :=
      (hd.hasDerivAt.smul_const _).const_add _
    have hVt : V t = k • StandardCollar.gradient g (incl (γ t)) := by
      show mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (roundedCollar g) (γ t, τ)
        ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) = _
      erw [mfderiv_prod_eq_add_apply (contMDiff_roundedCollar.mdifferentiableAt (by simp)),
        map_zero, zero_add]
      have e : (fun x : openUnitInterval => roundedCollar g (γ t, x)) = f ∘ Subtype.val := by
        funext x
        have := sink_fst (p := (γ t, L * (1 - (x : ℝ))))
          (StandardCollar.levelPoint_snd_mem g (γ t, x))
        show StandardCollar.normalMap g (StandardCollar.sink g (γ t, L * (1 - (x : ℝ)))) = _
        rw [this]
        rfl
      erw [e, mfderiv_comp τ hf.differentiableAt.mdifferentiableAt
        ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)), mfderiv_opens_val,
        ContinuousLinearMap.comp_id, mfderiv_eq_fderiv]
      show fderiv ℝ f (τ : ℝ) (1 : ℝ) = _
      exact fderiv_apply_one_eq_deriv.trans hf.deriv
    refine ⟨k, fun hk => ?_, hVt⟩
    rw [hk, zero_smul] at hVt
    have := congrArg Prod.snd
      ((bijective_mfderiv_roundedCollar (γ t, τ)).1
        (a₁ := ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))) (a₂ := 0) (hVt.trans (map_zero _).symm))
    exact one_ne_zero this
  have hperV : ∀ t, V (t + 1) = V t := fun t =>
    congrArg (fun x => (tangentMap ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (roundedCollar g) x).2)
      (L₁.isFramedLinkBand.periodic 0 t)
  have hperω : ∀ t, dep (t + 1) = dep t := fun t => by
    show (StandardCollar.sink g (γ (t + 1), v)).2 = _
    rw [γ.periodic t]
  refine ⟨L₁, dep, V, hA₁, hω, hVs, fun t => ⟨hperω t, hperV t⟩, fun t => (hωb t).1,
    fun t => by simpa [hγ] using hVn t, ?_⟩
  rw [show L₁.support = range (fun t => γ.verticalBand τ 1 t) by
    ext x; simp only [FramedLink.support, L₁, mem_iUnion, exists_const], ← range_comp]
  exact congrArg range (funext fun t => Bundle.TotalSpace.ext (hproj t) HEq.rfl)

/-- The flat lift is the oval pushed a little and straightened into its plane, framed along the
first axis. -/
lemma exists_isIsotopic_pushed {γ : SimpleClosedCurve (𝓡 2) (Surface g)}
    (hγ : ∀ t, incl (γ t) = σ.point t) {δ : ℝ} (hδ : 0 < δ)
    (hδw : δ ≤ StandardCollar.width g) (hsmall : ∀ w ∈ Ioc 0 δ, σ.IsSmallPush w) :
    ∃ L, γ.flatLift.IsIsotopic L ∧
      tangentMap ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (roundedCollar g) '' L.support =
        range fun t => spaceFramedPoint (σ.pushed 1 δ t) !₂[1, 0, 0] := by
  have hδb : δ < 2 * StandardCollar.width g := by linarith [(StandardCollar.width_spec g).1]
  obtain ⟨L₁, dep, V, hA₁, hω, hVs, hper, hωb, hVn, hL₁⟩ :=
    σ.exists_isIsotopic_depth hγ hδ hδb
  have hperω := fun t => (hper t).1
  have hperV := fun t => (hper t).2
  have hsδ := hsmall δ ⟨hδ, le_rfl⟩
  -- the framing turns towards the first axis while the depth becomes constant
  obtain ⟨L₂, h₁₂, hL₂⟩ := exists_lift_spaceKnot contMDiff_roundedCollar injective_roundedCollar
    bijective_mfderiv_roundedCollar (L := L₁)
    (P := fun p => σ.pushed 0 ((1 - p.1) * dep p.2 + p.1 * δ) p.2)
    (W := fun p => (1 - p.1) • V p.2 + p.1 • (!₂[1, 0, 0] : Space))
    (σ.contDiff_pushed.comp (contDiff_const.prodMk ((((contDiff_const.sub contDiff_fst).mul
      (hω.comp contDiff_snd)).add (contDiff_fst.mul contDiff_const)).prodMk contDiff_snd)))
    (((contDiff_const.sub contDiff_fst).smul (hVs.comp contDiff_snd)).add
      (contDiff_fst.smul contDiff_const))
    (fun u hu => by
      set w : ℝ → ℝ := fun t => (1 - u) * dep t + u * δ
      have hw : ContDiff ℝ ∞ w := (contDiff_const.mul hω).add contDiff_const
      have hwI : ∀ t, w t ∈ Ioc 0 δ := fun t => by
        obtain ⟨h1, h2⟩ := hωb t
        exact convex_Ioc (0 : ℝ) δ ⟨h1, h2.le⟩ ⟨hδ, le_rfl⟩ (sub_nonneg.2 hu.2) hu.1
          (sub_add_cancel _ _)
      have hwp : ∀ t, w (t + 1) = w t := fun t => by simp only [w, hperω]
      show IsSpaceKnot (fun t => σ.pushed 0 (w t) t)
        fun t => (1 - u) • V t + u • (!₂[1, 0, 0] : Space)
      refine ⟨σ.contDiff_pushed.comp (contDiff_const.prodMk (hw.prodMk contDiff_id)),
        (hVs.const_smul (1 - u)).add contDiff_const, fun t => ⟨?_, by simp only [hperV]⟩,
        fun s t e => ?_, fun t => ?_⟩
      · show σ.pushed 0 (w (t + 1)) (t + 1) = σ.pushed 0 (w t) t
        rw [← σ.normalMap_eq_pushed hγ, ← σ.normalMap_eq_pushed hγ, γ.periodic t, hwp]
      · change σ.pushed 0 (w s) s = σ.pushed 0 (w t) t at e
        rw [← σ.normalMap_eq_pushed hγ, ← σ.normalMap_eq_pushed hγ] at e
        have hb : ∀ r, (γ r, w r) ∈ StandardCollar.band g := fun r =>
          ⟨mem_univ _, by linarith [(hwI r).1, (StandardCollar.width_spec g).1],
            by linarith [(hwI r).2]⟩
        exact γ.injective_mod s t
            (congrArg Prod.fst ((StandardCollar.width_spec g).2.1 (hb s) (hb t) e))
      · obtain ⟨k, hk, hVk⟩ := hVn t
        obtain ⟨hv1, hv2⟩ := σ.velocity_pushed hw t
        show LinearIndependent ℝ ![deriv (fun t => σ.pushed 0 (w t) t) t,
          (1 - u) • V t + u • (!₂[1, 0, 0] : Space)]
        rw [hVk, gradient_point]
        have hD := (hsmall (w t) (hwI t)).minor_pos t
        have hne : ¬(deriv (fun t => σ.pushed 0 (w t) t) t 1 = 0 ∧
            deriv (fun t => σ.pushed 0 (w t) t) t 2 = 0) := by
          rintro ⟨h1, h2⟩
          rw [hv1] at h1
          rw [hv2] at h2
          have : 2 * Real.pi * σ.pushMinor (w t) t = 0 := by
            rw [pushMinor]
            linear_combination (-2 * (sn t * σ.stretch (cn t))) * h1 - σ.push 1 (cn t) * h2
          exact hD.ne' ((mul_eq_zero.1 this).resolve_left (by positivity))
        rcases eq_or_ne u 1 with rfl | hu1
        · by_cases h1 : deriv (fun t => σ.pushed 0 (w t) t) t 1 = 0
          · exact Skein.linearIndependent_pair_of_minor 0 2 (by
              simpa using fun h2 => hne ⟨h1, h2⟩)
          · exact Skein.linearIndependent_pair_of_minor 0 1 (by simpa using h1)
        · refine Skein.linearIndependent_pair_of_minor 1 2 ?_
          rw [hv1, hv2]
          simp
          intro h
          have : (1 - u) * k * (2 * Real.pi * σ.pushMinor (w t) t) = 0 := by
            rw [pushMinor]; linear_combination h
          have hu' : 1 - u ≠ 0 := sub_ne_zero.2 (Ne.symm hu1)
          simp [hu', hk, hD.ne', Real.pi_ne_zero] at this)
    (fun u hu t => range_roundedCollar_superset <| by
      have hwI : (1 - u) * dep t + u * δ ∈ Ioc 0 δ := convex_Ioc (0 : ℝ) δ
        ⟨(hωb t).1, (hωb t).2.le⟩ ⟨hδ, le_rfl⟩ (sub_nonneg.2 hu.2) hu.1 (sub_add_cancel _ _)
      exact (hsmall _ hwI).rounded_mem 0 ⟨le_rfl, zero_le_one⟩ t)
    (by rw [hL₁]; simp)
  -- straight back into the plane
  set Y : ℝ → ℝ := fun a => σ.ordinate a + δ * σ.push 1 a
  have hY : ContDiff ℝ ∞ Y := σ.contDiff_ordinate.add (contDiff_const.mul (σ.contDiff_push 1))
  have hY' : ∀ a ∈ Icc (-1 : ℝ) 1, 0 < deriv Y a := fun a ha => by
    rw [((σ.contDiff_ordinate.differentiable (by simp) a).hasDerivAt.fun_add
      (((σ.contDiff_push 1).differentiable (by simp) a).hasDerivAt.const_mul δ)).deriv]
    exact hsδ.deriv_pos a ha
  have h2δ : 0 < 1 - 2 * δ := by linarith [hsδ.lt_half]
  obtain ⟨L₃, h₂₃, hL₃⟩ := exists_lift_spaceKnot contMDiff_roundedCollar injective_roundedCollar
    bijective_mfderiv_roundedCollar (L := L₂) (P := fun p => σ.pushed p.1 δ p.2)
    (W := fun _ => !₂[1, 0, 0])
    (σ.contDiff_pushed.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)))
    contDiff_const
    (fun u _ => isSpaceKnot_oval
      (X := fun t => σ.abscissa + (1 - u) * δ * σ.push 0 (cn t))
      (Z := fun t => sn t * σ.stretch (cn t) * (1 - 2 * δ)) (β := fun _ => 0)
      (contDiff_const.add ((contDiff_const.mul ((σ.contDiff_push 0).comp
        Skein.Closure.contDiff_cn)))) hY
      ((Skein.Closure.contDiff_sn.mul σ.contDiff_stretch_cn).mul contDiff_const) contDiff_const
      (fun t => by simp [Skein.Closure.sn_add_one, Skein.Closure.cn_add_one]) hY'
      (fun t ht => mul_lt_mul_of_pos_right (σ.height_pos ht) h2δ)
      (fun t ht => by
        rw [deriv_mul_const_field]
        exact mul_ne_zero (σ.deriv_height_pole ht) h2δ.ne')
      fun _ => .inl rfl)
    (fun u hu t => range_roundedCollar_superset (hsδ.rounded_mem u hu t))
    (by
      rw [hL₂]
      congr 1
      funext t
      simp)
  exact ⟨L₃, .trans _ _ _ hA₁ (.trans _ _ _ h₁₂ h₂₃), hL₃⟩

/-- The pushed oval is isotopic in the collar to a loop of the plane which is out by the same
ends. -/
lemma exists_isIsotopic_shape
    (hend : ∀ a ∈ Icc (-1 : ℝ) 1, 3 / 5 ≤ |a| →
      (1 - a ^ 2) * σ.stretch a ^ 2 < StandardCollar.level g / 2)
    {η m : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 4) (hηe : η * edge ≤ StandardCollar.level g / 4)
    (hm : 0 < m)
    (hmid : ∀ y ∈ Icc (σ.ordinate (-(4 / 5))) (σ.ordinate (4 / 5)), ∀ z,
      y ∈ Ioo (σ.ordinate (-1)) (σ.ordinate 1) ∧ m ≤ profile g !₂[σ.abscissa, y, z])
    {δ : ℝ} (hsδ : σ.IsSmallPush δ)
    (hFη : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, rounded g (σ.pushed u δ t) < m * η)
    (hgap : σ.ordinate (7 / 10) + δ * σ.push 1 (7 / 10) ∈
          Icc (σ.ordinate (3 / 5)) (σ.ordinate (4 / 5)) ∧
        σ.ordinate (-(7 / 10)) + δ * σ.push 1 (-(7 / 10)) ∈
          Icc (σ.ordinate (-(4 / 5))) (σ.ordinate (-(3 / 5))) ∧
        σ.ordinate (3 / 4) + δ * σ.push 1 (3 / 4) ≤ σ.ordinate (4 / 5) ∧
        σ.ordinate (-(4 / 5)) ≤ σ.ordinate (-(3 / 4)) + δ * σ.push 1 (-(3 / 4)))
    {T : LoopShape}
    (hTin : ∀ a ∈ Icc (-1 : ℝ) 1,
      T.fst a ∈ Ioo (σ.ordinate (-1)) (σ.ordinate 1) ∧ T.snd a ∈ Ioo (0 : ℝ) 1)
    (hTy : T.fst (-(7 / 10)) ≤ σ.ordinate (-(3 / 5)) ∧ σ.ordinate (3 / 5) ≤ T.fst (7 / 10))
    (hTz : T.snd (-(7 / 10)) ≤ η / 2 ∧ 1 - η / 2 ≤ T.snd (7 / 10))
    {L₃ : FramedLink ((𝓡 2).prod 𝓘(ℝ)) (Surface g × openUnitInterval)}
    (hL₃ : tangentMap ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (roundedCollar g) '' L₃.support =
      range fun t => spaceFramedPoint (σ.pushed 1 δ t) !₂[1, 0, 0]) :
    ∃ L₄, L₃.IsIsotopic L₄ ∧
      tangentMap ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (Subtype.val ∘ StandardCollar.collar g) '' L₄.support =
        range fun t => spaceFramedPoint !₂[σ.abscissa, T.fst (cn t), T.snd (sn t)] !₂[1, 0, 0] := by
  set Y : ℝ → ℝ := fun a => σ.ordinate a + δ * σ.push 1 a
  have hY : ContDiff ℝ ∞ Y := σ.contDiff_ordinate.add (contDiff_const.mul (σ.contDiff_push 1))
  have hY' : ∀ a ∈ Icc (-1 : ℝ) 1, 0 < deriv Y a := fun a ha => by
    rw [((σ.contDiff_ordinate.differentiable (by simp) a).hasDerivAt.fun_add
      (((σ.contDiff_push 1).differentiable (by simp) a).hasDerivAt.const_mul δ)).deriv]
    exact hsδ.deriv_pos a ha
  have h2δ : 0 < 1 - 2 * δ := by linarith [hsδ.lt_half]
  -- in the plane, to the loop of the kind
  set P₁ : ℝ → Space := fun t => σ.pushed 1 δ t with hP₁def
  have hP₁ : ContDiff ℝ ∞ P₁ :=
    σ.contDiff_pushed.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
  have hR₁ : ∀ t, 0 < rounded g (P₁ t) ∧ rounded g (P₁ t) < m * η := fun t =>
    ⟨(hsδ.rounded_mem 1 ⟨zero_le_one, le_rfl⟩ t).1, hFη 1 ⟨zero_le_one, le_rfl⟩ t⟩
  set Z₁ : ℝ → ℝ := fun t => squeeze g (P₁ t) 2
  set β : ℝ → ℝ := fun t => fderiv ℝ (squeeze g) (P₁ t) !₂[1, 0, 0] 2
  have hsq : ∀ t, squeeze g (P₁ t) = !₂[σ.abscissa, Y (cn t), Z₁ t] := fun t => by
    ext i; fin_cases i <;> simp [Z₁, squeeze] <;> simp [P₁, pushed, Y]
  have hZ₁ : ContDiff ℝ ∞ Z₁ := (EuclideanSpace.proj 2 : Space →L[ℝ] ℝ).contDiff.comp
    (contDiff_iff_contDiffAt.2 fun t =>
      (contDiffAt_squeeze (hR₁ t).1).comp t hP₁.contDiffAt)
  have hβ : ContDiff ℝ ∞ β := (EuclideanSpace.proj 2 : Space →L[ℝ] ℝ).contDiff.comp
    (contDiff_iff_contDiffAt.2 fun t =>
      ((((contDiffAt_squeeze (hR₁ t).1).fderiv_right (m := ∞) (by simp)).clm_apply
        contDiffAt_const)).comp t hP₁.contDiffAt)
  set G : ℝ → ℝ := fun t => σ.stretch (cn t) * (1 - 2 * δ) / (2 * √(profile g (P₁ t)))
  have hp₁ : ∀ t, 0 < profile g (P₁ t) := fun t => profile_pos_of_rounded_pos (hR₁ t).1
  have hG : ∀ t, 0 < G t := fun t =>
    div_pos (mul_pos (σ.stretch_pos _ (cn_mem t)) h2δ) (mul_pos two_pos (Real.sqrt_pos.2 (hp₁ t)))
  have hGs : ContDiff ℝ ∞ G := (σ.contDiff_stretch_cn.mul contDiff_const).div
    (contDiff_const.mul (contDiff_iff_contDiffAt.2 fun t =>
      ((contDiff_profile g).comp hP₁).contDiffAt.sqrt (hp₁ t).ne'))
    fun t => (mul_pos two_pos (Real.sqrt_pos.2 (hp₁ t))).ne'
  have hZG : ∀ t, Z₁ t = 1 / 2 + sn t * G t := fun t => by
    simp [Z₁, squeeze, G, P₁, pushed]
    ring
  have hperP : ∀ t, P₁ (t + 1) = P₁ t := fun t => by
    simp [P₁, pushed, Skein.Closure.sn_add_one, Skein.Closure.cn_add_one]
  have hYI : ∀ t, Y (cn t) ∈ Ioo (σ.ordinate (-1)) (σ.ordinate 1) := fun t =>
    hsδ.inside _ (cn_mem t)
  have hZI : ∀ t, Z₁ t ∈ Ioo (0 : ℝ) 1 := fun t => by
    have := mem_handlebody.1 (squeeze_mem (hR₁ t).1)
    exact ⟨this.2.1, this.2.2⟩
  let j : Surface g × openUnitInterval → Space := Subtype.val ∘ StandardCollar.collar g
  have hjd : ∀ p, Bijective (mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) j p) := fun p => by
    rw [mfderiv_comp p ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      ((StandardCollar.contMDiff_collar g).mdifferentiableAt (by simp))]
    exact (ManifoldOrientation.bijective_differential_val (I := 𝓡 3) _
      (StandardCollar.collar g p)).comp (StandardCollar.bijective_differential_collar g p)
  obtain ⟨L₄, h₃₄, hL₄⟩ := exists_lift_spaceKnot
    (contMDiff_subtype_val.comp (StandardCollar.contMDiff_collar g) : ContMDiff _ _ ∞ j)
    (Subtype.val_injective.comp (StandardCollar.injective_collar g)) hjd (L := L₃)
    (P := fun p => !₂[σ.abscissa, (1 - p.1) * Y (cn p.2) + p.1 * T.fst (cn p.2),
      (1 - p.1) * Z₁ p.2 + p.1 * T.snd (sn p.2)])
    (W := fun p => !₂[1, 0, (1 - p.1) * β p.2])
    (by
      refine contDiff_piLp' 2 fun i => ?_
      fin_cases i
      · simpa using contDiff_const
      · simpa using ((contDiff_const.sub contDiff_fst).mul
          ((hY.comp Skein.Closure.contDiff_cn).comp contDiff_snd)).add (contDiff_fst.mul
            ((T.contDiff_fst.comp Skein.Closure.contDiff_cn).comp contDiff_snd))
      · simpa using ((contDiff_const.sub contDiff_fst).mul (hZ₁.comp contDiff_snd)).add
          (contDiff_fst.mul ((T.contDiff_snd.comp Skein.Closure.contDiff_sn).comp contDiff_snd)))
    (by
      refine contDiff_piLp' 2 fun i => ?_
      fin_cases i
      · simpa using contDiff_const
      · simpa using contDiff_const
      · simpa using (contDiff_const.sub contDiff_fst).mul (hβ.comp contDiff_snd))
    (fun u hu => isSpaceKnot_oval (X := fun _ => σ.abscissa)
      (Y := fun a => (1 - u) * Y a + u * T.fst a)
      (Z := fun t => (1 - u) * Z₁ t + u * T.snd (sn t)) (β := fun t => (1 - u) * β t)
      contDiff_const
      ((contDiff_const.mul hY).add (contDiff_const.mul T.contDiff_fst))
      ((contDiff_const.mul hZ₁).add (contDiff_const.mul (T.contDiff_snd.comp
        Skein.Closure.contDiff_sn))) (contDiff_const.mul hβ)
      (fun t => by simp [Z₁, β, hperP, Skein.Closure.sn_add_one])
      (fun a ha => by
        rw [(((hY.differentiable (by simp) a).hasDerivAt.const_mul _).fun_add
          ((T.contDiff_fst.differentiable (by simp) a).hasDerivAt.const_mul _)).deriv]
        exact convex_Ioi (0 : ℝ) (hY' a ha) (T.deriv_fst_pos a) (sub_nonneg.2 hu.2) hu.1
          (sub_add_cancel _ _))
      (fun t ht => by
        have e : sn (-t) = -sn t := by simp [sn]
        have h1 : T.snd (sn (-t)) < T.snd (sn t) := T.strictMono_snd (by linarith)
        have h2 : Z₁ (-t) < Z₁ t := by
          rw [hZG, hZG, e]
          nlinarith [hG t, hG (-t)]
        rcases eq_or_lt_of_le hu.1 with rfl | h0
        · simpa using h2
        · nlinarith [hu.2, mul_lt_mul_of_pos_left h1 h0,
            mul_le_mul_of_nonneg_left h2.le (sub_nonneg.2 hu.2)])
      (fun t ht => by
        have hd : HasDerivAt (fun t => (1 - u) * Z₁ t + u * T.snd (sn t))
            (2 * Real.pi * cn t * ((1 - u) * G t + u * deriv T.snd 0)) t := by
          have d1 := (((Skein.Closure.hasDerivAt_sn t).fun_mul
            ((hGs.differentiable (by simp)) t).hasDerivAt).const_add
            (1 / 2 : ℝ)).congr_of_eventuallyEq
              (.of_forall hZG)
          have d2 := (T.contDiff_snd.differentiable (by simp) (sn t)).hasDerivAt.comp t
            (Skein.Closure.hasDerivAt_sn t)
          refine ((d1.const_mul (1 - u)).fun_add (d2.const_mul u)).congr_deriv ?_
          rw [ht]; ring
        rw [hd.deriv]
        have hc : cn t ≠ 0 := fun h => by
          have := Skein.Closure.sn_sq_add_cn_sq t
          norm_num [h, ht] at this
        exact mul_ne_zero (mul_ne_zero (by positivity) hc)
          (convex_Ioi (0 : ℝ) (hG t) (T.deriv_snd_pos 0) (sub_nonneg.2 hu.2) hu.1
            (sub_add_cancel _ _)).ne')
      fun _ => .inr (deriv_const _ _))
    (fun u hu t => by
      have hu' := sub_nonneg.2 hu.2
      refine σ.mem_range_collar_of_near hend hη hη1 hηe
          (convex_Ioo _ _ (hYI t) (hTin _ (cn_mem t)).1 hu' hu.1 (sub_add_cancel _ _))
        (convex_Ioo _ _ (hZI t) (hTin _ ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩).2 hu' hu.1
          (sub_add_cancel _ _)) ?_
      have hYm : StrictMonoOn Y (Icc (-1 : ℝ) 1) := strictMonoOn_of_deriv_pos (convex_Icc _ _)
        hY.continuous.continuousOn fun a ha => hY' a (interior_subset ha)
      rcases le_total (cn t) (-(7 / 10)) with hc | hc
      · exact .inl (convex_Iic (σ.ordinate (-(3 / 5)))
          ((hYm.monotoneOn (cn_mem t) (by norm_num) hc).trans hgap.2.1.2)
          ((T.strictMono_fst.monotone hc).trans hTy.1) hu' hu.1 (sub_add_cancel _ _))
      rcases le_total (7 / 10) (cn t) with hc' | hc'
      · exact .inr (.inl (convex_Ici (σ.ordinate (3 / 5))
          (hgap.1.1.trans (hYm.monotoneOn (by norm_num) (cn_mem t) hc'))
          (hTy.2.trans (T.strictMono_fst.monotone hc')) hu' hu.1 (sub_add_cancel _ _)))
      have hs2 : (7 / 10 : ℝ) ^ 2 ≤ sn t ^ 2 := by
        nlinarith [Skein.Closure.sn_sq_add_cn_sq t]
      -- over the middle the pushed oval is near the top or the bottom
      have hYc : Y (cn t) ∈ Icc (σ.ordinate (-(4 / 5))) (σ.ordinate (4 / 5)) :=
        ⟨hgap.2.2.2.trans (hYm.monotoneOn (by norm_num) (cn_mem t) (by linarith)),
          (hYm.monotoneOn (cn_mem t) (by norm_num) (by linarith)).trans hgap.2.2.1⟩
      have hflat : 4 * Z₁ t * (1 - Z₁ t) ≤ η := by
        obtain ⟨-, hpm⟩ := hmid _ hYc (Z₁ t)
        have hr := σ.rounded_unsqueeze_plane (hYI t) (Z₁ t)
        rw [← hsq, unsqueeze_squeeze (hR₁ t).1] at hr
        rw [← hsq] at hpm
        have h0 : 0 ≤ 4 * Z₁ t * (1 - Z₁ t) := by nlinarith [(hZI t).1, (hZI t).2]
        by_contra hlt
        nlinarith [(hR₁ t).2, mul_le_mul hpm (not_le.1 hlt).le hη.le (hm.le.trans hpm)]
      rcases le_total (sn t) 0 with hs | hs
      · have hs' : sn t ≤ -(7 / 10) := by nlinarith
        have hz : Z₁ t ≤ η / 2 := by
          have : Z₁ t ≤ 1 / 2 := by rw [hZG]; nlinarith [hG t]
          by_contra hlt
          nlinarith [(hZI t).1]
        exact .inr (.inr (.inl (convex_Iic (η / 2) hz
          ((T.strictMono_snd.monotone hs').trans hTz.1) hu' hu.1 (sub_add_cancel _ _))))
      · have hs' : 7 / 10 ≤ sn t := by nlinarith
        have hz : 1 - η / 2 ≤ Z₁ t := by
          have : 1 / 2 ≤ Z₁ t := by rw [hZG]; nlinarith [hG t]
          by_contra hlt
          nlinarith [(hZI t).2]
        exact .inr (.inr (.inr (convex_Ici (1 - η / 2) hz
          (hTz.2.trans (T.strictMono_snd.monotone hs')) hu' hu.1 (sub_add_cancel _ _)))))
    (by
      show tangentMap _ _ (Subtype.val ∘ StandardCollar.collar g) '' _ = _
      simp only [show ∀ s, tangentMap ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3)
          (Subtype.val ∘ StandardCollar.collar g) '' s = tangentMap (𝓡 3) (𝓡 3) (squeeze g) ''
            (tangentMap ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (roundedCollar g) '' s) from fun s => by
        rw [image_image]; exact image_congr fun p _ => tangentMap_collar p]
      rw [hL₃, ← range_comp]
      congr 1
      funext t
      refine Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)
      · show squeeze g (P₁ t) = _
        simp [hsq, spaceFramedPoint]
      · show mfderiv (𝓡 3) (𝓡 3) (squeeze g) (P₁ t) (!₂[1, 0, 0] : Space) = _
        rw [mfderiv_eq_fderiv]
        have hd := (contDiffAt_squeeze (hR₁ t).1).differentiableAt (by simp)
        have hco : ∀ i : Fin 3, i ≠ 2 →
            fderiv ℝ (squeeze g) (P₁ t) !₂[1, 0, 0] i = (!₂[1, 0, 0] : Space) i := fun i hi => by
          have h1 := ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp (P₁ t)
            hd.hasFDerivAt).unique (((EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt
              (x := P₁ t)).congr_of_eventuallyEq (.of_forall fun q => by
                fin_cases i <;> simp [squeeze]
                simp at hi))
          exact congrArg (fun D : Space →L[ℝ] ℝ => D !₂[1, 0, 0]) h1
        show fderiv ℝ (squeeze g) (P₁ t) !₂[1, 0, 0] = (!₂[1, 0, (1 - (0 : ℝ)) * β t] : Space)
        ext i
        fin_cases i
        · simpa using hco 0 (by decide)
        · simpa using hco 1 (by decide)
        · simp [β])
  exact ⟨L₄, h₃₄, by simpa [j] using hL₄⟩
/-- The flat lift of an oval with short ends adds the upright loops of the kinds of its plane. -/
lemma adds_flatLift_of_ends
    (hΦ : ∀ L, IsTQFTOperator (StandardCollar.isBoundaryCollar g) L
      (Φ (SkeinAlgebra.mk _ R A L)))
    (hκ : κ.toFun = turnAxes)
    (hin : ∀ S, κ.Allowed S → S.height = σ.abscissa ∧ ∀ a ∈ Icc (-1 : ℝ) 1,
      S.fst a ∈ Ioo (σ.ordinate (-1)) (σ.ordinate 1) ∧ S.snd a ∈ Ioo (0 : ℝ) 1)
    (hencl : ∀ S D, κ.Allowed S → κ.Avoids S D →
      ∀ y ∈ Ioo (σ.ordinate (-1)) (σ.ordinate 1), ∀ z ∈ Ioo (0 : ℝ) 1,
        !₂[σ.abscissa, y, z] ∈ D → y ∈ Ioo (S.fst (-(7 / 10))) (S.fst (7 / 10)) ∧
          z ∈ Ioo (S.snd (-(7 / 10))) (S.snd (7 / 10)))
    (hend : ∀ a ∈ Icc (-1 : ℝ) 1, 3 / 5 ≤ |a| →
      (1 - a ^ 2) * σ.stretch a ^ 2 < StandardCollar.level g / 2)
    {γ : SimpleClosedCurve (𝓡 2) (Surface g)} (hγ : ∀ t, incl (γ t) = σ.point t) :
    κ.Adds (Φ (SkeinAlgebra.mk _ R A γ.flatLift)) := by
  have hL := (StandardCollar.level_spec g).1
  have hq := σ.strictMonoOn_ordinate
  set L := StandardCollar.level g with hLdef
  -- the bounds: the thickness `η` of the top and the least profile over the middle
  obtain ⟨η, hη, hη1, hηe⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 4 ∧ η * edge ≤ L / 4 := by
    refine ⟨min (1 / 4) (L / (4 * edge)), lt_min (by norm_num)
      (div_pos hL (mul_pos (by norm_num) edge_pos)), min_le_left _ _, ?_⟩
    calc min (1 / 4) (L / (4 * edge)) * edge ≤ L / (4 * edge) * edge :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) edge_pos.le
      _ = L / 4 := by have := edge_pos.ne'; field_simp
  have h8 : Icc (-(4 / 5) : ℝ) (4 / 5) ⊆ Icc (-1) 1 := Icc_subset_Icc (by norm_num) (by norm_num)
  obtain ⟨m, hm, hmle⟩ := (isCompact_Icc (a := (-(4 / 5) : ℝ)) (b := 4 / 5)).exists_forall_le'
    (f := fun a => (1 - a ^ 2) * σ.stretch a ^ 2) (a := 0)
    (fun a ha => (((contDiffAt_const.sub (contDiffAt_id.pow 2)).mul
      ((σ.contDiffAt_stretch a (h8 ha)).pow 2))).continuousAt.continuousWithinAt)
    (fun a ha => mul_pos (by nlinarith [ha.1, ha.2]) (pow_pos (σ.stretch_pos a (h8 ha)) 2))
  have hmid : ∀ y ∈ Icc (σ.ordinate (-(4 / 5))) (σ.ordinate (4 / 5)), ∀ z,
      y ∈ Ioo (σ.ordinate (-1)) (σ.ordinate 1) ∧ m ≤ profile g !₂[σ.abscissa, y, z] := by
    intro y hy z
    obtain ⟨a, ha, rfl⟩ := intermediate_value_Icc (by norm_num)
      σ.contDiff_ordinate.continuous.continuousOn hy
    refine ⟨⟨hq ⟨le_rfl, by norm_num⟩ (h8 ha) (by linarith [ha.1]),
      hq (h8 ha) ⟨by norm_num, le_rfl⟩ (by linarith [ha.2])⟩, ?_⟩
    rw [profile_congr (q' := !₂[σ.abscissa, σ.ordinate a, 0]) (by simp) (by simp),
      σ.profile_eq a (h8 ha)]
    exact hmle a ha
  -- a loop of the kind outside a high level
  obtain ⟨a, ha⟩ : ∃ a : openUnitInterval, L * (1 - a) < m * η :=
    ⟨⟨max (1 / 2) (1 - m * η / (2 * L)), lt_max_of_lt_left (by norm_num), max_lt (by norm_num)
      (by linarith [div_pos (mul_pos hm hη) (mul_pos two_pos hL)])⟩, by
      calc L * (1 - max (1 / 2) (1 - m * η / (2 * L))) ≤ L * (m * η / (2 * L)) :=
            mul_le_mul_of_nonneg_left (by linarith [le_max_right (1 / 2) (1 - m * η / (2 * L))])
              hL.le
        _ < m * η := by field_simp; linarith⟩
  obtain ⟨T, hT, hTD⟩ := κ.exists_avoids
    (D := Subtype.val '' (StandardCollar.collar g '' (univ ×ˢ Ioi a))ᶜ)
    ((StandardCollar.isCompact_compl_upper g a).image continuous_subtype_val)
    (by rintro _ ⟨q, -, rfl⟩; exact q.2)
  obtain ⟨hTh, hTin⟩ := hin T hT
  have hcorner : ∀ y ∈ Icc (σ.ordinate (-(4 / 5))) (σ.ordinate (4 / 5)),
      ∀ z ∈ Icc (η / 2) (1 - η / 2), y ∈ Ioo (T.fst (-(7 / 10))) (T.fst (7 / 10)) ∧
        z ∈ Ioo (T.snd (-(7 / 10))) (T.snd (7 / 10)) := by
    intro y hy z hz
    obtain ⟨hyI, hpm⟩ := hmid y hy z
    have hzI : z ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hmemH : !₂[σ.abscissa, y, z] ∈ standardHandlebodyUnion [g] :=
      mem_handlebody.2 ⟨σ.profile_pos hyI z, by simpa using hzI.1, by simpa using hzI.2⟩
    refine hencl T _ hT hTD y hyI z hzI ⟨⟨_, hmemH⟩, fun h => ?_, rfl⟩
    have h' := (StandardCollar.mem_image_collar_upper g).1 h
    rw [σ.rounded_unsqueeze_plane hyI] at h'
    have h4 : η ≤ 4 * z * (1 - z) := by nlinarith [hz.1, hz.2]
    nlinarith [mul_le_mul hpm h4 hη.le (hm.le.trans hpm)]
  have hqm := hq.monotoneOn
  have hTy : T.fst (-(7 / 10)) ≤ σ.ordinate (-(3 / 5)) ∧ σ.ordinate (3 / 5) ≤ T.fst (7 / 10) := by
    have hb : ∀ b ∈ Icc (-(4 / 5) : ℝ) (4 / 5),
        σ.ordinate b ∈ Icc (σ.ordinate (-(4 / 5))) (σ.ordinate (4 / 5)) := fun b hb =>
      ⟨hqm (h8 ⟨le_rfl, by norm_num⟩) (h8 hb) hb.1, hqm (h8 hb) (h8 ⟨by norm_num, le_rfl⟩) hb.2⟩
    have hz : (1 / 2 : ℝ) ∈ Icc (η / 2) (1 - η / 2) := ⟨by linarith, by linarith⟩
    exact ⟨(hcorner _ (hb _ (by norm_num)) _ hz).1.1.le,
      (hcorner _ (hb _ (by norm_num)) _ hz).1.2.le⟩
  have hTz : T.snd (-(7 / 10)) ≤ η / 2 ∧ 1 - η / 2 ≤ T.snd (7 / 10) := by
    have hb : σ.ordinate 0 ∈ Icc (σ.ordinate (-(4 / 5))) (σ.ordinate (4 / 5)) :=
      ⟨hqm (by norm_num) (by norm_num) (by norm_num), hqm (by norm_num) (by norm_num) (by norm_num)⟩
    exact ⟨(hcorner _ hb _ ⟨le_rfl, by linarith⟩).2.1.le,
      (hcorner _ hb _ ⟨by linarith, le_rfl⟩).2.2.le⟩
  -- a small push
  obtain ⟨δ₀, hδ₀, hδ₀w, hsmall⟩ := σ.exists_isSmallPush (η := m * η) (mul_pos hm hη)
  obtain ⟨δ, hδ, hδle, hgap⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧
      σ.ordinate (7 / 10) + δ * σ.push 1 (7 / 10) ∈
          Icc (σ.ordinate (3 / 5)) (σ.ordinate (4 / 5)) ∧
        σ.ordinate (-(7 / 10)) + δ * σ.push 1 (-(7 / 10)) ∈
          Icc (σ.ordinate (-(4 / 5))) (σ.ordinate (-(3 / 5))) ∧
        σ.ordinate (3 / 4) + δ * σ.push 1 (3 / 4) ≤ σ.ordinate (4 / 5) ∧
        σ.ordinate (-(4 / 5)) ≤ σ.ordinate (-(3 / 4)) + δ * σ.push 1 (-(3 / 4)) := by
    have hev : ∀ b v, σ.ordinate b < v →
        ∀ᶠ d in 𝓝 (0 : ℝ), σ.ordinate b + d * σ.push 1 b < v := fun b v h =>
      (continuous_const.add (continuous_id.mul continuous_const)).continuousAt.eventually_lt
        continuousAt_const (by simpa using h)
    have hev' : ∀ b v, v < σ.ordinate b →
        ∀ᶠ d in 𝓝 (0 : ℝ), v < σ.ordinate b + d * σ.push 1 b := fun b v h =>
      continuousAt_const.eventually_lt
        (continuous_const.add (continuous_id.mul continuous_const)).continuousAt (by simpa using h)
    have hlt : ∀ b c : ℝ, -1 ≤ b → b < c → c ≤ 1 → σ.ordinate b < σ.ordinate c := fun b
        c h1 h2 h3 =>
      hq ⟨h1, by linarith⟩ ⟨by linarith, h3⟩ h2
    have := ((hev' (7 / 10) _ (hlt (3 / 5) _ (by norm_num) (by norm_num) (by norm_num))).and
      ((hev (7 / 10) _ (hlt _ (4 / 5) (by norm_num) (by norm_num) (by norm_num))).and
      ((hev' (-(7 / 10)) _ (hlt (-(4 / 5)) _ (by norm_num) (by norm_num) (by norm_num))).and
      ((hev (-(7 / 10)) _ (hlt _ (-(3 / 5)) (by norm_num) (by norm_num) (by norm_num))).and
      ((hev (3 / 4) _ (hlt _ (4 / 5) (by norm_num) (by norm_num) (by norm_num))).and
      ((hev' (-(3 / 4)) _ (hlt (-(4 / 5)) _ (by norm_num) (by norm_num)
          (by norm_num))))))))).filter_mono
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    obtain ⟨d, ⟨e1, e2, e3, e4, e5, e6⟩, hd⟩ := (this.and (Ioc_mem_nhdsGT hδ₀)).exists
    exact ⟨d, hd.1, hd.2, ⟨e1.le, e2.le⟩, ⟨e3.le, e4.le⟩, e5.le, e6.le⟩
  obtain ⟨hsδ, hFη⟩ := hsmall δ ⟨hδ, hδle⟩
  obtain ⟨L₃, h₀₃, hL₃⟩ := σ.exists_isIsotopic_pushed hγ hδ (hδle.trans hδ₀w)
    fun w hw => (hsmall w ⟨hw.1, hw.2.trans hδle⟩).1
  obtain ⟨L₄, h₃₄, hL₄⟩ := σ.exists_isIsotopic_shape hend hη hη1 hηe hm hmid hsδ hFη hgap hTin
    hTy hTz hL₃
  rw [SkeinAlgebra.mk_eq_of_isIsotopic _ R A (.trans _ _ _ h₀₃ h₃₄)]
  refine κ.adds_of_avoids hΦ hT hTD ?_
  rw [hL₄, BHMVPlanar.LoopKind.support, ← LoopShape.range_band, ← range_comp, hκ]
  congr 1
  funext t
  refine Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)
  · show _ = turnAxes ((T.band t).proj)
    ext i
    fin_cases i <;>
      simp [LoopShape.band, Skein.Closure.vband, Skein.Closure.lift, spaceFramedPoint, hTh]
  · show _ = mfderiv (𝓡 3) (𝓡 3) turnAxes ((T.band t).proj) (EuclideanSpace.single 2 1)
    rw [mfderiv_eq_fderiv, turnAxes.fderiv]
    show (!₂[1, 0, 0] : Space) = turnAxes (EuclideanSpace.single 2 1)
    ext i
    fin_cases i <;> simp

/-- The flat lift of an oval adds the upright loops of the kinds of its plane. -/
theorem adds_flatLift
    (hΦ : ∀ L, IsTQFTOperator (StandardCollar.isBoundaryCollar g) L
      (Φ (SkeinAlgebra.mk _ R A L)))
    (hκ : κ.toFun = turnAxes)
    (hin : ∀ S, κ.Allowed S → S.height = σ.abscissa ∧ ∀ a ∈ Icc (-1 : ℝ) 1,
      S.fst a ∈ Ioo (σ.ordinate (-1)) (σ.ordinate 1) ∧ S.snd a ∈ Ioo (0 : ℝ) 1)
    (hencl : ∀ S D, κ.Allowed S → κ.Avoids S D →
      ∀ y ∈ Ioo (σ.ordinate (-1)) (σ.ordinate 1), ∀ z ∈ Ioo (0 : ℝ) 1,
        !₂[σ.abscissa, y, z] ∈ D → y ∈ Ioo (S.fst (-(7 / 10))) (S.fst (7 / 10)) ∧
          z ∈ Ioo (S.snd (-(7 / 10))) (S.snd (7 / 10)))
    {γ : SimpleClosedCurve (𝓡 2) (Surface g)} (hγ : ∀ t, incl (γ t) = σ.point t) :
    κ.Adds (Φ (SkeinAlgebra.mk _ R A γ.flatLift)) := by
  have hL := (StandardCollar.level_spec g).1
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := σ.stretch)
    fun a ha => (σ.contDiffAt_stretch a ha).continuousAt.continuousWithinAt
  set K : ℝ := 1 + 2 * (M ^ 2 + 1) / StandardCollar.level g
  have hK : 1 ≤ K := le_add_of_nonneg_right (by positivity)
  have hKd : 4 * (M ^ 2 + 1) / StandardCollar.level g ≤ K ^ 2 - 1 := by
    rw [show K ^ 2 - 1 = 4 * (M ^ 2 + 1) / StandardCollar.level g +
      (2 * (M ^ 2 + 1) / StandardCollar.level g) ^ 2 by simp only [K]; ring]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hends : (σ.contract K hK).ordinate (-1) = σ.ordinate (-1) ∧
      (σ.contract K hK).ordinate 1 = σ.ordinate 1 := by
    have : √(K ^ 2) = K := Real.sqrt_sq (by linarith)
    have hK0 : K ≠ 0 := by linarith
    constructor <;> simp [contract, this, hK0]
  obtain ⟨γ', hγ'⟩ := (σ.contract K hK).exists_curve
  have hrange : γ.range = γ'.range := by
    rw [σ.range_eq hγ, (σ.contract K hK).range_eq hγ']
    ext p
    refine and_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨a, ha, e⟩
      have hi := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1)
        (σ.contract K hK).contDiff_ordinate.continuous.continuousOn
      rw [hends.1, hends.2] at hi
      obtain ⟨b, hb, hbe⟩ := hi ⟨σ.strictMonoOn_ordinate.monotoneOn ⟨le_rfl, by norm_num⟩ ha ha.1,
        σ.strictMonoOn_ordinate.monotoneOn ha ⟨by norm_num, le_rfl⟩ ha.2⟩
      exact ⟨b, hb, hbe.trans e⟩
    · rintro ⟨a, ha, e⟩
      exact ⟨_, contraction_mem hK ha, e⟩
  rw [SkeinAlgebra.mk_eq_of_isIsotopic _ R A
    (SimpleClosedCurve.flatLift_isIsotopic_of_range_eq hrange)]
  refine (σ.contract K hK).adds_flatLift_of_ends hΦ hκ ?_ ?_ (fun a ha h6 => ?_) hγ'
  · rw [hends.1, hends.2]; exact hin
  · rw [hends.1, hends.2]; exact hencl
  · have hD := contraction_arg_pos hK a
    have hs := hM _ (contraction_mem hK ha)
    rw [Real.norm_eq_abs] at hs
    have hs2 := sq_abs (σ.stretch (K * a / √(1 + (K ^ 2 - 1) * a ^ 2)))
    have ha2 : (9 / 25 : ℝ) ≤ a ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg a]
    show (1 - a ^ 2) * (σ.stretch _ / √(1 + (K ^ 2 - 1) * a ^ 2)) ^ 2 < _
    rw [div_pow, Real.sq_sqrt hD.le, mul_div_assoc', div_lt_iff₀ hD]
    have h4 : 4 * (M ^ 2 + 1) ≤ StandardCollar.level g * (K ^ 2 - 1) := by
      rw [div_le_iff₀ hL] at hKd; linarith
    have h5 := mul_le_mul (show 1 - a ^ 2 ≤ 16 / 25 by linarith)
      (pow_le_pow_left₀ (abs_nonneg _) hs 2) (sq_nonneg _) (by norm_num)
    rw [hs2] at h5
    nlinarith [mul_le_mul h4 ha2 (by norm_num) (by nlinarith)]

end UprightOval

end Canon.StandardSurface

end
