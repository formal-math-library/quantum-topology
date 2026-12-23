import Canon.Other.Proofs.Lemmas.Analysis.IncreasingGerms
import Canon.Other.Proofs.Lemmas.Manifold.Curve.Reparam
import Canon.Other.Proofs.Lemmas.Manifold.SmoothConcatenation
import Canon.Other.Proofs.Skein.RibbonDrawing

/-!
# Framed curves as parts of pictures

The decorated points of a framed curve on a set of parameters do not change under an increasing
change of parameter and are those of its parts. Framed curves that follow one curve at their joint
make one framed curve, and near a point a regular curve has a coordinate.

## Main definitions

* `Canon.Skein.velocityIn`, `Canon.Skein.IsRegularBand`, `Canon.Skein.framedPoints`.

## Main results

* `Canon.Skein.framedPoints_comp`, `Canon.Skein.exists_concat_band`,
  `Canon.Skein.exists_periodic_band`, `Canon.Skein.exists_coordinate_along`.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

universe u w

variable {κ : Type u} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M]

/-- The velocity within `D` of the core of a framed curve. -/
def velocityIn (γ : ℝ → TangentBundle I M) (D : Set ℝ) (t : ℝ) : E :=
  mfderivWithin 𝓘(ℝ) I (fun u => (γ u).proj) D t (1 : ℝ)

/-- The decorated points of a framed curve of colour `c` on the parameters in `D`. -/
def framedPoints (γ : ℝ → TangentBundle I M) (c : κ) (D : Set ℝ) : Set (RibbonPoint κ I M) :=
  {d | ∃ t ∈ D, ∃ r : ℝ, 0 < r ∧ d = (γ t, ⟨(γ t).proj, r • velocityIn γ D t⟩, c)}

variable {γ γ' : ℝ → TangentBundle I M} {c : κ} {D D' : Set ℝ} {f : ℝ → ℝ} {t : ℝ}

/-- Curves that agree on the parameters have one velocity. -/
lemma velocityIn_congr (h : EqOn γ γ' D) (ht : t ∈ D) : velocityIn γ D t = velocityIn γ' D t := by
  have he : ∀ u ∈ D, (γ u).proj = (γ' u).proj := fun u hu =>
    congrArg (fun x : TangentBundle I M => x.proj) (h hu)
  exact DFunLike.congr_fun (mfderivWithin_congr (f := fun u => (γ' u).proj)
    (f₁ := fun u => (γ u).proj) (I := 𝓘(ℝ)) (I' := I) he (he t ht)) (1 : ℝ)

/-- Curves that agree near a parameter have one velocity there. -/
lemma velocityIn_congr_nhds (h : γ =ᶠ[𝓝[D] t] γ') (ht : t ∈ D) :
    velocityIn γ D t = velocityIn γ' D t := by
  have he : (fun u => (γ u).proj) =ᶠ[𝓝[D] t] fun u => (γ' u).proj :=
    h.mono fun _ hu => congrArg (fun x : TangentBundle I M => x.proj) hu
  exact DFunLike.congr_fun (he.mfderivWithin_eq (I := 𝓘(ℝ)) (I' := I)
    (he.self_of_nhdsWithin ht)) (1 : ℝ)

/-- Curves that agree on the parameters have the same decorated points. -/
lemma framedPoints_congr (h : EqOn γ γ' D) : framedPoints γ c D = framedPoints γ' c D := by
  ext d
  refine exists_congr fun t => and_congr_right fun ht => exists_congr fun r =>
    and_congr_right fun _ => ?_
  rw [velocityIn_congr h ht, h ht]

/-- The point of a decorated point of a curve is on the curve. -/
lemma exists_of_mem_framedPoints {d : RibbonPoint κ I M} (h : d ∈ framedPoints γ c D) :
    ∃ t ∈ D, (γ t).proj = d.framed.proj := by
  obtain ⟨t, ht, r, -, rfl⟩ := h
  exact ⟨t, ht, rfl⟩

/-- Every parameter gives a decorated point. -/
lemma mem_framedPoints (ht : t ∈ D) :
    ((γ t, ⟨(γ t).proj, (velocityIn γ D t : E)⟩, c) : RibbonPoint κ I M) ∈ framedPoints γ c D :=
  ⟨t, ht, 1, one_pos, by rw [one_smul (M := ℝ) (b := velocityIn γ D t)]⟩

variable [IsManifold I ∞ M]

/-- A framed curve is regular on `D` when it is smooth there and its velocity and framing are
independent. -/
structure IsRegularBand (γ : ℝ → TangentBundle I M) (D : Set ℝ) : Prop where
  smooth : ContMDiffOn 𝓘(ℝ) I.tangent ∞ γ D
  independent : ∀ t ∈ D, LinearIndependent ℝ ![velocityIn γ D t, ((γ t).2 : E)]

namespace IsRegularBand

/-- The core of a regular curve is differentiable. -/
lemma mdifferentiableWithinAt (h : IsRegularBand γ D) (ht : t ∈ D) :
    MDifferentiableWithinAt 𝓘(ℝ) I (fun u => (γ u).proj) D t :=
  (((Bundle.contMDiff_proj (IB := I) (TangentSpace I : M → Type _)).comp_contMDiffOn h.smooth)
    t ht).mdifferentiableWithinAt (by simp)

/-- The velocity of a regular curve does not vanish. -/
lemma velocityIn_ne_zero (h : IsRegularBand γ D) (ht : t ∈ D) : velocityIn γ D t ≠ 0 := by
  simpa using (h.independent t ht).ne_zero (0 : Fin 2)

/-- The velocity of a regular curve within fewer parameters. -/
lemma velocityIn_mono (h : IsRegularBand γ D) (hsub : D' ⊆ D) (ht : t ∈ D')
    (hu : UniqueDiffWithinAt ℝ D' t) : velocityIn γ D' t = velocityIn γ D t :=
  DFunLike.congr_fun (mfderivWithin_subset hsub hu.uniqueMDiffWithinAt
    (h.mdifferentiableWithinAt (hsub ht))) (1 : ℝ)

/-- A regular curve is regular on fewer parameters. -/
lemma mono (h : IsRegularBand γ D) (hsub : D' ⊆ D) (hu : UniqueDiffOn ℝ D') :
    IsRegularBand γ D' :=
  ⟨h.smooth.mono hsub, fun t ht => h.velocityIn_mono hsub ht (hu t ht) ▸
    h.independent t (hsub ht)⟩

/-- The velocity of a reparametrised curve. -/
lemma velocityIn_comp (h : IsRegularBand γ D') (hf : ContDiff ℝ ∞ f) (hm : MapsTo f D D')
    (ht : t ∈ D) (hu : UniqueDiffWithinAt ℝ D t) :
    velocityIn (fun x => γ (f x)) D t = deriv f t • velocityIn γ D' (f t) := by
  have hd := hf.differentiable (by simp) t
  refine (mfderivWithin_curve_reparam (γ := fun u => (γ u).proj)
    (h.mdifferentiableWithinAt (hm ht)) hd.differentiableWithinAt hm hu).trans ?_
  rw [hd.derivWithin hu]
  rfl

/-- An increasing change of parameter keeps a curve regular. -/
lemma comp (h : IsRegularBand γ D') (hf : ContDiff ℝ ∞ f) (hf' : ∀ x, 0 < deriv f x)
    (hm : MapsTo f D D') (hu : UniqueDiffOn ℝ D) : IsRegularBand (fun x => γ (f x)) D := by
  refine ⟨h.smooth.comp hf.contMDiff.contMDiffOn hm, fun t ht => ?_⟩
  rw [h.velocityIn_comp hf hm ht (hu t ht)]
  refine LinearIndependent.pair_iff.2 fun a b hab => ?_
  rw [smul_smul] at hab
  obtain ⟨ha, hb⟩ := LinearIndependent.pair_iff.1 (h.independent _ (hm ht)) _ _ hab
  exact ⟨(mul_eq_zero.1 ha).resolve_right (hf' t).ne', hb⟩

end IsRegularBand

/-- An increasing change of parameter keeps the decorated points. -/
theorem framedPoints_comp (h : IsRegularBand γ D') (hf : ContDiff ℝ ∞ f)
    (hf' : ∀ x, 0 < deriv f x) (hm : MapsTo f D D') (hs : SurjOn f D D') (hu : UniqueDiffOn ℝ D) :
    framedPoints (fun x => γ (f x)) c D = framedPoints γ c D' := by
  ext d
  constructor
  · rintro ⟨t, ht, r, hr, rfl⟩
    refine ⟨f t, hm ht, r * deriv f t, mul_pos hr (hf' t), ?_⟩
    rw [h.velocityIn_comp hf hm ht (hu t ht), smul_smul]
  · rintro ⟨t', ht', r, hr, rfl⟩
    obtain ⟨t, ht, rfl⟩ := hs ht'
    refine ⟨t, ht, r * (deriv f t)⁻¹, mul_pos hr (inv_pos.2 (hf' t)), ?_⟩
    rw [h.velocityIn_comp hf hm ht (hu t ht), smul_smul, mul_assoc,
      inv_mul_cancel₀ (hf' t).ne', mul_one]

/-- The decorated points of a regular curve on two sets of parameters. -/
theorem framedPoints_union {D₁ D₂ : Set ℝ} (h : IsRegularBand γ (D₁ ∪ D₂))
    (h₁ : UniqueDiffOn ℝ D₁) (h₂ : UniqueDiffOn ℝ D₂) :
    framedPoints γ c (D₁ ∪ D₂) = framedPoints γ c D₁ ∪ framedPoints γ c D₂ := by
  ext d
  constructor
  · rintro ⟨t, ht | ht, r, hr, rfl⟩
    · exact .inl ⟨t, ht, r, hr, by rw [h.velocityIn_mono subset_union_left ht (h₁ t ht)]⟩
    · exact .inr ⟨t, ht, r, hr, by rw [h.velocityIn_mono subset_union_right ht (h₂ t ht)]⟩
  · rintro (⟨t, ht, r, hr, rfl⟩ | ⟨t, ht, r, hr, rfl⟩)
    · exact ⟨t, .inl ht, r, hr, by rw [h.velocityIn_mono subset_union_left ht (h₁ t ht)]⟩
    · exact ⟨t, .inr ht, r, hr, by rw [h.velocityIn_mono subset_union_right ht (h₂ t ht)]⟩

/-- Two framed curves that follow a smooth curve at their joint are the halves of one. -/
theorem exists_concat_band {a b g : ℝ → TangentBundle I M} (ha : IsRegularBand a (Icc 0 1))
    (hb : IsRegularBand b (Icc 0 1)) (hg : ContMDiffAt 𝓘(ℝ) I.tangent ∞ g 0)
    (hend : ∀ᶠ u in 𝓝[≤] (1 : ℝ), a u = g (u - 1))
    (hstart : ∀ᶠ u in 𝓝[≥] (0 : ℝ), b u = g u) :
    ∃ C : ℝ → TangentBundle I M, IsRegularBand C (Icc 0 2) ∧ EqOn C a (Icc 0 1) ∧
      EqOn C (fun t => b (t - 1)) (Icc 1 2) := by
  set C : ℝ → TangentBundle I M := fun t => if t ≤ 1 then a t else b (t - 1) with hC
  have hjoin : a 1 = b 0 := by
    rw [hend.self_of_nhdsWithin (mem_Iic.2 le_rfl), hstart.self_of_nhdsWithin (mem_Ici.2 le_rfl),
      sub_self]
  have hl : EqOn C a (Icc 0 1) := fun t ht => if_pos ht.2
  have hr : EqOn C (fun t => b (t - 1)) (Icc 1 2) := fun t ht => by
    rcases ht.1.eq_or_lt with rfl | h
    · simp [hC, hjoin]
    · exact if_neg (not_le.2 h)
  have hshift : ContDiff ℝ ∞ fun t : ℝ => t - 1 := contDiff_id.sub contDiff_const
  have hshift' : ∀ x, 0 < deriv (fun t : ℝ => t - 1) x := fun x => by simp
  have hmaps : MapsTo (fun t : ℝ => t - 1) (Icc 1 2) (Icc 0 1) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hb' := hb.comp hshift hshift' hmaps (uniqueDiffOn_Icc one_lt_two)
  have hsm : ContMDiffOn 𝓘(ℝ) I.tangent ∞ C (Icc 0 2) := fun t ht => by
    rcases lt_trichotomy t 1 with h | rfl | h
    · refine ((ha.smooth.congr hl) t ⟨ht.1, h.le⟩).mono_of_mem_nhdsWithin ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_lt_nhds h)] with y hy hy'
        using ⟨hy.1, hy'.le⟩
    · have hsub : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ (fun t : ℝ => t - 1) 1 :=
        hshift.contMDiff.contMDiffAt
      have hg' : ContMDiffAt 𝓘(ℝ) I.tangent ∞ g ((1 : ℝ) - 1) := by rwa [sub_self]
      refine ((hg'.comp (x := (1 : ℝ)) (f := fun t : ℝ => t - 1) hsub
        ).congr_of_eventuallyEq ?_).contMDiffWithinAt
      rw [EventuallyEq, ← nhdsLE_sup_nhdsGE, eventually_sup]
      refine ⟨?_, ?_⟩
      · filter_upwards [hend, self_mem_nhdsWithin] with y hy hy'
        exact (if_pos (mem_Iic.1 hy')).trans hy
      · have htend : Tendsto (fun y : ℝ => y - 1) (𝓝[≥] (1 : ℝ)) (𝓝[≥] 0) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun y hy => ?_⟩
          · exact (hshift.continuous.tendsto' 1 0 (by simp)).mono_left nhdsWithin_le_nhds
          · simpa using hy
        filter_upwards [htend.eventually hstart, self_mem_nhdsWithin] with y hy hy'
        rcases (mem_Ici.1 hy').eq_or_lt with rfl | h'
        · show C 1 = g ((1 : ℝ) - 1)
          rw [show C 1 = a 1 from if_pos le_rfl, hjoin, ← hy, sub_self]
        · exact (if_neg (not_le.2 h')).trans hy
    · refine ((hb'.smooth.congr hr) t ⟨h.le, ht.2⟩).mono_of_mem_nhdsWithin ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_gt_nhds h)] with y hy hy'
        using ⟨hy'.le, hy.2⟩
  refine ⟨C, ⟨hsm, fun t ht => ?_⟩, hl, hr⟩
  have hd : MDifferentiableWithinAt 𝓘(ℝ) I (fun u => (C u).proj) (Icc 0 2) t :=
    (((Bundle.contMDiff_proj (IB := I) (TangentSpace I : M → Type _)).comp_contMDiffOn hsm)
      t ht).mdifferentiableWithinAt (by simp)
  rcases le_total t 1 with h | h
  · have hu := uniqueDiffOn_Icc (zero_lt_one (α := ℝ)) t ⟨ht.1, h⟩
    have e : velocityIn C (Icc 0 2) t = velocityIn C (Icc 0 1) t := (DFunLike.congr_fun
      (mfderivWithin_subset (Icc_subset_Icc_right one_le_two) hu.uniqueMDiffWithinAt hd)
      (1 : ℝ)).symm
    rw [e, velocityIn_congr hl ⟨ht.1, h⟩, hl ⟨ht.1, h⟩]
    exact ha.independent t ⟨ht.1, h⟩
  · have hu := uniqueDiffOn_Icc (one_lt_two (α := ℝ)) t ⟨h, ht.2⟩
    have e : velocityIn C (Icc 0 2) t = velocityIn C (Icc 1 2) t := (DFunLike.congr_fun
      (mfderivWithin_subset (Icc_subset_Icc_left zero_le_one) hu.uniqueMDiffWithinAt hd)
      (1 : ℝ)).symm
    rw [e, velocityIn_congr hr ⟨h, ht.2⟩, hr ⟨h, ht.2⟩]
    exact hb'.independent t ⟨h, ht.2⟩

/-- A framed curve that follows one smooth curve at both its ends closes up. -/
theorem exists_periodic_band {a g : ℝ → TangentBundle I M} (ha : IsRegularBand a (Icc 0 1))
    (hg : ContMDiffAt 𝓘(ℝ) I.tangent ∞ g 0) (hend : ∀ᶠ u in 𝓝[≤] (1 : ℝ), a u = g (u - 1))
    (hstart : ∀ᶠ u in 𝓝[≥] (0 : ℝ), a u = g u) :
    ∃ C : ℝ → TangentBundle I M, IsRegularBand C univ ∧ Periodic C 1 ∧ EqOn C a (Icc 0 1) := by
  obtain ⟨C, hC, hval, hper⟩ := exists_smooth_concat (fun _ : ℤ => a) (fun _ => g)
    (fun _ u hu => ha.smooth.contMDiffAt (Icc_mem_nhds hu.1 hu.2)) (fun _ => hg)
    (fun _ => hstart) fun _ => hend
  have hp : Periodic C 1 := by simpa using hper 1 fun _ => rfl
  have he : EqOn C a (Icc 0 1) := fun u hu => by simpa using hval 0 u hu
  refine ⟨C, ⟨hC.contMDiffOn, fun t _ => ?_⟩, hp, he⟩
  set k : ℝ := (⌊t⌋ : ℝ)
  have hu : t - k ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.2 (Int.floor_le t), by linarith [Int.lt_floor_add_one t]⟩
  have hshift : ContDiff ℝ ∞ fun x : ℝ => x - k := contDiff_id.sub contDiff_const
  have hm : MapsTo (fun x : ℝ => x - k) (Icc k (k + 1)) (Icc 0 1) := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have htk : t ∈ Icc k (k + 1) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have heq : EqOn C (fun x => a (x - k)) (Icc k (k + 1)) := fun x hx => by
    have := hval ⌊t⌋ (x - k) (hm hx)
    rwa [show ((⌊t⌋ : ℝ) + (x - k)) = x by ring] at this
  have hb := ha.comp hshift (fun x => by simp) hm (uniqueDiffOn_Icc (by linarith))
  have hd : MDifferentiableWithinAt 𝓘(ℝ) I (fun u => (C u).proj) univ t :=
    (((Bundle.contMDiff_proj (IB := I) (TangentSpace I : M → Type _)).comp hC).mdifferentiableAt
      (x := t) (by simp)).mdifferentiableWithinAt
  have e : velocityIn C univ t = velocityIn C (Icc k (k + 1)) t := (DFunLike.congr_fun
    (mfderivWithin_subset (subset_univ _)
      (uniqueDiffOn_Icc (by linarith) t htk).uniqueMDiffWithinAt hd) (1 : ℝ)).symm
  rw [e, velocityIn_congr heq htk, heq htk]
  exact hb.independent t htk

/-- The decorated points of a regular periodic curve are those over one period. -/
theorem framedPoints_univ (h : IsRegularBand γ univ) (hp : Periodic γ 1) :
    framedPoints γ c univ = framedPoints γ c (Icc 0 1) := by
  ext d
  constructor
  · rintro ⟨t, -, r, hr, rfl⟩
    set k : ℝ := (⌊t⌋ : ℝ)
    have hu : t - k ∈ Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.2 (Int.floor_le t), by linarith [Int.lt_floor_add_one t]⟩
    have hshift : ContDiff ℝ ∞ fun x : ℝ => x - k := contDiff_id.sub contDiff_const
    have hper : (fun x => γ (x - k)) = γ := funext fun x => hp.sub_int_mul_eq (x := x) ⌊t⌋ |>
      fun e => by simpa [k] using e
    refine ⟨t - k, hu, r, hr, ?_⟩
    have hv := h.velocityIn_comp (t := t) hshift (mapsTo_univ _ univ) (mem_univ t)
      uniqueDiffWithinAt_univ
    rw [hper] at hv
    rw [h.velocityIn_mono (subset_univ _) hu (uniqueDiffOn_Icc zero_lt_one _ hu), hv,
      congrFun hper t]
    simp
  · rintro ⟨t, ht, r, hr, rfl⟩
    exact ⟨t, mem_univ t, r, hr,
      by rw [h.velocityIn_mono (subset_univ _) ht (uniqueDiffOn_Icc zero_lt_one _ ht)]⟩

/-- Near a point a regular curve has a coordinate: a smooth function on a neighbourhood that
returns the parameter. -/
theorem exists_coordinate_along {g : ℝ → TangentBundle I M}
    (hg : ∀ᶠ u in 𝓝 (0 : ℝ), ContMDiffAt 𝓘(ℝ) I.tangent ∞ g u)
    (hv : velocityIn g univ 0 ≠ 0) :
    ∃ (L : M → ℝ) (S : Set M), IsOpen S ∧ (g 0).proj ∈ S ∧ ContMDiffOn I 𝓘(ℝ) ∞ L S ∧
      ∀ᶠ u in 𝓝 (0 : ℝ), L (g u).proj = u := by
  set γ₀ : ℝ → M := fun u => (g u).proj
  have hγ : ∀ᶠ u in 𝓝 (0 : ℝ), ContMDiffAt 𝓘(ℝ) I ∞ γ₀ u := hg.mono fun u hu =>
    (Bundle.contMDiff_proj (IB := I) (TangentSpace I : M → Type _)).contMDiffAt.comp u hu
  set κ₀ := extChartAt I (γ₀ 0)
  set S := (chartAt H (γ₀ 0)).source
  have hS : S ∈ 𝓝 (γ₀ 0) :=
    (chartAt H (γ₀ 0)).open_source.mem_nhds (mem_chart_source H _)
  have hκ : ContMDiffOn I 𝓘(ℝ, E) ∞ κ₀ S := contMDiffOn_extChartAt
  have h0 := hγ.self_of_nhds
  have hne : deriv (fun u => κ₀ (γ₀ u)) 0 ≠ 0 := by
    intro hz
    rw [← fderiv_apply_one_eq_deriv, ← mfderiv_eq_fderiv] at hz
    have hc := mfderiv_comp (I := 𝓘(ℝ)) 0 ((hκ.contMDiffAt hS).mdifferentiableAt (by simp))
      (h0.mdifferentiableAt (by simp))
    rw [show (fun u => κ₀ (γ₀ u)) = κ₀ ∘ γ₀ from rfl, hc] at hz
    obtain ⟨D, hD⟩ := isInvertible_mfderiv_extChartAt (I := I)
      (mem_extChartAt_source (I := I) (γ₀ 0))
    rw [← hD] at hz
    refine hv ?_
    show (mfderivWithin 𝓘(ℝ) I γ₀ univ 0 (1 : ℝ) : E) = 0
    rw [mfderivWithin_univ]
    exact D.injective (hz.trans (map_zero _).symm)
  obtain ⟨l, hl⟩ := SeparatingDual.exists_eq_one (R := ℝ) hne
  set f : ℝ → ℝ := fun u => l (κ₀ (γ₀ u))
  have hfs : ∀ᶠ u in 𝓝 (0 : ℝ), ContDiffAt ℝ ∞ f u := by
    filter_upwards [hγ, eventually_eventually_nhds.2 (h0.continuousAt.eventually hS)] with u hu hu'
    have hm : S ∈ 𝓝 (γ₀ u) := (chartAt H (γ₀ 0)).open_source.mem_nhds hu'.self_of_nhds
    exact ((l.contDiff.contMDiff.contMDiffAt).comp u
      ((hκ.contMDiffAt hm).comp u hu)).contDiffAt
  have hfd : 0 < deriv f 0 := by
    have hd : DifferentiableAt ℝ (fun u => κ₀ (γ₀ u)) 0 :=
      (((hκ.contMDiffAt hS).comp 0 h0).contDiffAt).differentiableAt (by simp)
    rw [show deriv f 0 = 1 from ((l.hasFDerivAt.comp_hasDerivAt 0 hd.hasDerivAt).deriv).trans hl]
    exact one_pos
  obtain ⟨F, hF, hF', hFf⟩ := exists_increasing_of_germ hfs hfd
  obtain ⟨G, hG, -, -, hGF, -⟩ := exists_increasing_inverse hF hF' 0
  refine ⟨fun y => G (l (κ₀ y)), S, (chartAt H (γ₀ 0)).open_source, mem_chart_source H _,
    (hG.comp l.contDiff).contMDiff.comp_contMDiffOn hκ, ?_⟩
  filter_upwards [hGF, hFf] with u hu hu'
  show G (f u) = u
  rw [← hu', hu]

end Canon.Skein

end
