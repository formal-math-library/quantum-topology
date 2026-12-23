import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.Criterion
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.Straightened

/-!
# Normal form of a ribbon graph in a thickened graph

In normal form a closed ribbon graph consists of pieces in the balls of radius `12 / 5`, which
contain its coupons, joined by straight segments along the slabs. An isotopy inside the open
thickening brings every closed ribbon graph there into normal form.

## Main definitions

* `Canon.Skein.GraphModel.IsNormalForm`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace Canon

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M}

namespace Skein.GraphModel

variable (Γ : GraphModel o)

/-- The graph lies in the balls of radius `12 / 5` and the slabs up to `5 / 3`, its coupons in
those balls, and over those slabs it consists of straight segments at places squeezed by `ρ`. -/
structure IsNormalForm (T : EmbeddedRibbonGraph κ Coupon (𝓡 3) M) (n : Γ.Edge → ℕ) (ρ : ℝ) :
    Prop where
  image_subset : T.image ⊆ (⋃ v, Γ.ball v '' Metric.ball 0 (12 / 5)) ∪
    ⋃ e, Γ.tube e '' {p ∈ openSlab | |p 0| ≤ 5 / 3}
  coupon_mem : ∀ c, ∀ x ∈ Icc (0 : ℝ × ℝ) 1, ∃ v, T.coupon c x ∈ Γ.ball v '' Metric.ball 0 (12 / 5)
  isStraightOver : ∀ e, Γ.IsStraightOver T e (-(5 / 3)) (5 / 3) (n e) ρ

variable {Γ}

/-- A motion that stretches the slabs by functions taking short intervals onto intervals about
`[-5 / 3, 5 / 3]` takes a graph straight over the short intervals to one straight over
`[-5 / 3, 5 / 3]`. -/
lemma IsStraightOver.stretch [T2Space M] {T : EmbeddedRibbonGraph κ Coupon (𝓡 3) M}
    (hT : T.image ⊆ Γ.core) {e : Γ.Edge} {lo hi : ℝ} {n : ℕ} (hlh : lo ≤ hi) (hlo : -2 ≤ lo)
    (hhi : hi ≤ 2) {ρ : ℝ} (hρ : |ρ| ≤ 1) (h : Γ.IsStraightOver T e lo hi n ρ)
    {f : M → M} {g : Γ.Edge → ℝ → ℝ}
    (hg : ∀ e, ContDiff ℝ ∞ (g e) ∧ (∀ r, 0 < deriv (g e) r) ∧ ∀ r, 7 / 4 ≤ |r| → g e r = r)
    (hl : g e lo ≤ -(5 / 3)) (hr : 5 / 3 ≤ g e hi)
    (hform : ∀ e, ∀ p ∈ openSlab, Γ.tube e p ∈ T.image →
      ∀ᶠ q in 𝓝 p, f (Γ.tube e q) = Γ.tube e !₂[g e (q 0), q 1, q 2])
    (hout : ∀ x, (∀ e, x ∉ Γ.tube e '' openSlab) → f x = x)
    (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f) (hinj : Injective f)
    (himm : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) f x)) :
    Γ.IsStraightOver (T.map hf hinj himm) e (-(5 / 3)) (5 / 3) n ρ := by
  have hmono : ∀ e, StrictMono (g e) := fun e => strictMono_of_deriv_pos (hg e).2.1
  -- a point over the wide interval comes from the narrow one
  have hback : ∀ x ∈ T.image, ∀ q ∈ closedSlab, q 0 ∈ Icc (-(5 / 3) : ℝ) (5 / 3) →
      f x = Γ.tube e q → ∃ p ∈ openSlab, x = Γ.tube e p ∧ p 0 ∈ Icc lo hi ∧
        g e (p 0) = q 0 ∧ p 1 = q 1 ∧ p 2 = q 2 := by
    intro x hx q hq hq0 he
    by_cases hxs : ∃ e', x ∈ Γ.tube e' '' openSlab
    · obtain ⟨e', p, hp, rfl⟩ := hxs
      rw [(hform e' p hp hx).self_of_nhds] at he
      have h2 : g e' 2 = 2 := (hg e').2.2 2 (by norm_num)
      have h2' : g e' (-2) = -2 := (hg e').2.2 (-2) (by norm_num)
      obtain ⟨hp0, hp1⟩ := abs_lt.1 hp.1
      have hb : -2 ≤ g e' (p 0) ∧ g e' (p 0) ≤ 2 :=
        ⟨h2'.symm.trans_le ((hmono e').monotone hp0.le), ((hmono e').monotone hp1.le).trans_eq h2⟩
      have hp' : !₂[g e' (p 0), p 1, p 2] ∈ closedSlab :=
        ⟨by simpa [abs_le] using hb, by simpa using hp.2.1.le, by simpa using hp.2.2.le⟩
      obtain rfl : e' = e := by
        by_contra hne
        exact (Γ.disjoint_tube e' e hne).le_bot ⟨⟨_, hp', he⟩, q, hq, rfl⟩
      have hq' := (Γ.isPositiveEmbedding_tube e').1.injective he
      have e0 : g e' (p 0) = q 0 := by rw [← hq']; simp
      refine ⟨p, hp, rfl, ⟨?_, ?_⟩, e0, by rw [← hq']; simp, by rw [← hq']; simp⟩
      · exact (hmono e').le_iff_le.1 (hl.trans (e0 ▸ hq0.1))
      · exact (hmono e').le_iff_le.1 ((e0 ▸ hq0.2).trans hr)
    · rw [hout x (not_exists.1 hxs)] at he
      refine absurd ⟨e, q, Γ.mem_openSlab_of_mem_core hq ?_ (he ▸ hT hx), he.symm⟩ hxs
      rw [abs_le]
      constructor <;> linarith [hq0.1, hq0.2]
  refine ⟨fun c x hx q hq hq0 he => ?_, fun a s hs q hq hq0 he => ?_, fun j r hr' => ?_⟩
  · obtain ⟨p, hp, hxp, hp0, -⟩ :=
      hback _ (.inr (mem_iUnion.2 ⟨c, x, hx, rfl⟩)) q hq hq0 he
    exact h.coupon_notMem c x hx p ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩ hp0 hxp
  · have he' : f (T.curve a s) = Γ.tube e q := (T.curve_map hf hinj himm a s).symm.trans he
    obtain ⟨p, hp, hxp, hp0, e0, e1, e2⟩ :=
      hback _ (.inl (mem_iUnion.2 ⟨a, s, hs, rfl⟩)) q hq hq0 he'
    obtain ⟨h2, h1, v, b, hvb, hv, hb⟩ :=
      h.exists_place a s hs p ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩ hp0 hxp
    set G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun y => !₂[g e (y 0), y 1, y 2]
    set n₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    have hG : HasFDerivAt G (ContinuousLinearMap.id ℝ _ +
        ((deriv (g e) (p 0) - 1) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight n₀) p := by
      have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => g e (y 0) - y 0)
          ((deriv (g e) (p 0) - 1) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) p := by
        exact (((hg e).1.differentiable (by simp) (p 0)).hasDerivAt.sub
          (hasDerivAt_id' (p 0))).comp_hasFDerivAt (f := fun y : EuclideanSpace ℝ (Fin 3) => y 0)
            p (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt
      refine ((hasFDerivAt_id p).add (hd.smul_const n₀)).congr_of_eventuallyEq
        (.of_forall fun y => ?_)
      ext k
      fin_cases k <;> simp [G, n₀]
    have hGp : G p = q := by
      ext k
      fin_cases k <;> simp [G, e0, e1, e2]
    have hdiff : ∀ w : EuclideanSpace ℝ (Fin 3), mfderiv (𝓡 3) (𝓡 3) f (T.curve a s)
        (mfderiv (𝓡 3) (𝓡 3) (Γ.tube e) p w) =
        mfderiv (𝓡 3) (𝓡 3) (Γ.tube e) q (w + ((deriv (g e) (p 0) - 1) * w 0) • n₀) := fun w => by
      have ht : MDifferentiable (𝓡 3) (𝓡 3) (Γ.tube e) :=
        (Γ.isPositiveEmbedding_tube e).2.1.mdifferentiable (by simp)
      have h1 := mfderiv_comp p (hf.mdifferentiable (by simp) (Γ.tube e p)) (ht p)
      have heq : f ∘ Γ.tube e =ᶠ[𝓝 p] Γ.tube e ∘ G :=
        hform e p hp (hxp ▸ .inl (mem_iUnion.2 ⟨a, s, hs, rfl⟩))
      rw [heq.mfderiv_eq, mfderiv_comp p (ht _) hG.differentiableAt.mdifferentiableAt,
        mfderiv_eq_fderiv, hG.fderiv, hGp] at h1
      rw [hxp]
      exact (DFunLike.congr_fun h1 w).symm
    refine ⟨e2 ▸ h2, e1 ▸ h1, deriv (g e) (p 0) * v, b, ?_, ?_, ?_⟩
    · rw [mul_assoc]
      exact mul_pos ((hg e).2.1 _) hvb
    · refine (T.velocity_map hf hinj himm a hs).trans ?_
      rw [hv]
      refine (hdiff _).trans (congrArg (mfderiv (𝓡 3) (𝓡 3) (Γ.tube e) q) ?_)
      change v • n₀ + ((deriv (g e) (p 0) - 1) * (v • n₀) 0) • n₀ = (deriv (g e) (p 0) * v) • n₀
      rw [← add_smul, show (v • n₀) 0 = v by simp [n₀]]
      ring_nf
    · refine (congrArg (fun z : TangentBundle (𝓡 3) M => (z.2 : EuclideanSpace ℝ (Fin 3)))
        (T.band_map hf hinj himm a s)).trans ?_
      show mfderiv (𝓡 3) (𝓡 3) f (T.curve a s) (T.band a s).2 = _
      rw [hb]
      refine (hdiff _).trans (congrArg (mfderiv (𝓡 3) (𝓡 3) (Γ.tube e) q) ?_)
      set n₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
      change b • n₁ + ((deriv (g e) (p 0) - 1) * (b • n₁) 0) • n₀ = b • n₁
      simp [n₁]
  · obtain ⟨r', hr'', her⟩ := intermediate_value_Icc hlh (hg e).1.continuous.continuousOn
      (show r ∈ Icc (g e lo) (g e hi) from ⟨hl.trans hr'.1, hr'.2.trans hr⟩)
    obtain ⟨a, s, hs, has⟩ := h.exists_param j r' hr''
    refine ⟨a, s, hs, (T.curve_map hf hinj himm a s).trans ?_⟩
    have hmem : Γ.tube e !₂[r', ρ * lanePlace n j, 0] ∈ T.image :=
      has ▸ .inl (mem_iUnion.2 ⟨a, s, hs, rfl⟩)
    have hp : !₂[r', ρ * lanePlace n j, 0] ∈ openSlab := by
      refine Γ.mem_openSlab_of_mem_core ⟨?_, ?_, by simp⟩ ?_ (hT hmem)
      · simpa [abs_le] using And.intro (hlo.trans hr''.1) (hr''.2.trans hhi)
      · simpa [abs_mul] using mul_le_one₀ hρ (abs_nonneg _)
          ((abs_lanePlace_lt n j).le.trans (by norm_num : (1 : ℝ) / 2 ≤ 1))
      · have habs : |r'| ≤ 7 / 4 := by
          by_contra hlt
          push Not at hlt
          have := (hg e).2.2 r' hlt.le
          rw [her] at this
          subst this
          linarith [abs_le.2 (And.intro hr'.1 hr'.2)]
        simpa using habs
    rw [has, (hform e _ hp hmem).self_of_nhds]
    simp [her]

/-- An isotopy inside the open thickening brings a closed ribbon graph there into normal form, with
places squeezed by a given factor. -/
theorem exists_isNormalForm [T2Space M] [CompactSpace M]
    (T : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) M) (hT : T.1.image ⊆ Γ.region) {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ (h : M → M) (hs : ContMDiff (𝓡 3) (𝓡 3) ∞ h) (hi : Injective h)
      (hm : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) h x)),
      IsIsotopicToIdIn (𝓡 3) Γ.region h ∧ ∃ n, Γ.IsNormalForm (T.1.map hs hi hm) n ρ := by
  have himm : ∀ {U : Set M} {h : M → M}, IsIsotopicToIdIn (𝓡 3) U h →
      ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) h x) := fun hh x => by
    obtain ⟨φ, hφ⟩ := hh.exists_diffeomorph
    rw [← hφ]; exact (φ.mfderivToContinuousLinearEquiv (by simp) x).injective
  obtain ⟨f₁, hf₁, hf₁C⟩ := Γ.exists_isIsotopicToIdIn_core T.1.isCompact_image hT
  set T₁ := T.map hf₁.contMDiff hf₁.bijective.injective (himm hf₁)
  have hT₁ : T₁.1.image ⊆ Γ.core :=
    (T.1.image_map hf₁.contMDiff hf₁.bijective.injective (himm hf₁)).trans_subset hf₁C
  obtain ⟨f₂, hs₂, hi₂, hm₂, t, δ, n, hf₂, hδ, hstr⟩ := exists_isStraightOver T₁ hT₁ hρ hρ1
  have hF := (hf₂.mono Γ.core_subset_region).comp hf₁
  set T₂ := T.1.map hF.contMDiff hF.bijective.injective (himm hF)
  have hT₂ : T₂.image ⊆ Γ.core := by
    rw [EmbeddedRibbonGraph.image_map, image_comp]
    exact (image_mono hf₁C).trans hf₂.mapsTo.image_subset
  have hstr₂ : ∀ e, Γ.IsStraightOver T₂ e (t e - δ) (t e + δ) (n e) ρ := fun e =>
    (hstr e).2.of_map_map hf₁.contMDiff hf₁.bijective.injective (himm hf₁) hs₂ hi₂ hm₂
      _ _ _
  obtain ⟨f₃, g, hf₃, hg, hform, hout, hfar⟩ :=
    Γ.exists_stretch hδ (fun e => (hstr e).1) T₂.isCompact_image hT₂
  have hG : IsIsotopicToIdIn (𝓡 3) Γ.region (f₃ ∘ f₂ ∘ f₁) :=
    (hf₃.mono Γ.core_subset_region).comp hF
  refine ⟨_, hG.contMDiff, hG.bijective.injective, himm hG, hG, n, ?_, fun c x hx => ?_,
    fun e => ?_⟩
  · rw [EmbeddedRibbonGraph.image_map, image_comp]
    rintro _ ⟨x, hx, rfl⟩
    replace hx : x ∈ T₂.image :=
      (T.1.image_map hF.contMDiff hF.bijective.injective (himm hF)).ge hx
    by_cases hnear : ∀ e, ∀ p ∈ openSlab, x = Γ.tube e p → δ ≤ |p 0 - t e|
    · exact .inl (mem_iUnion.2 (hfar x hx hnear))
    push Not at hnear
    obtain ⟨e, p, hp, rfl, -⟩ := hnear
    rw [(hform e p hp hx).self_of_nhds]
    have hp' : !₂[g e (p 0), p 1, p 2] ∈ openSlab := by
      obtain ⟨hgs, hgd, -, -, -, hgfix⟩ := hg e
      obtain ⟨hp0, hp1⟩ := abs_lt.1 hp.1
      refine ⟨?_, by simpa using hp.2.1, by simpa using hp.2.2⟩
      simpa [abs_lt] using And.intro
        ((hgfix (-2) (by norm_num)).symm.trans_lt (strictMono_of_deriv_pos hgd hp0))
        ((strictMono_of_deriv_pos hgd hp1).trans_eq (hgfix 2 (by norm_num)))
    rcases le_total |g e (p 0)| (5 / 3) with hle | hge
    · exact .inr (mem_iUnion.2 ⟨e, _, ⟨hp', by simpa using hle⟩, rfl⟩)
    · exact .inl (mem_iUnion.2 (Γ.exists_ball_of_far hp' (by simpa using hge)))
  · refine hfar _ (.inr (mem_iUnion.2 ⟨c, x, hx, rfl⟩)) fun e p hp he => ?_
    by_contra hlt
    push Not at hlt
    obtain ⟨h1, h2⟩ := abs_lt.1 hlt
    exact (hstr₂ e).coupon_notMem c x hx p ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩
      ⟨by linarith, by linarith⟩ he
  · obtain ⟨ht0, ht1⟩ := abs_le.1 (show |t e| ≤ 1 / 2 - δ by linarith [(hstr e).1])
    refine IsStraightOver.of_map_map hF.contMDiff hF.bijective.injective (himm hF) hf₃.contMDiff
      hf₃.bijective.injective (himm hf₃) _ _ _ ?_
    exact (hstr₂ e).stretch hT₂ (by linarith) (by linarith) (by linarith)
      (abs_le.2 ⟨by linarith, hρ1⟩)
      (fun e => ⟨(hg e).1, (hg e).2.1, (hg e).2.2.2.2.2⟩) (hg e).2.2.2.1 (hg e).2.2.2.2.1 hform
      hout _ _ _

end Skein.GraphModel

end Canon
