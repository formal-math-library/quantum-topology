import Canon.TangleGeneral.Higher.Proofs.Morse.Squeeze.Shrink

/-!
# Margins for squeezing towards a centre, and regularity

Let each member of a family of tangles have one horizontal point, moving continuously, and let
closed boxes around these points lie in the boxes of the family.  A fold point is a point at which
the member does not submerse onto the directions from the first row on.  Factors `α` of the rows
and `β` of the last time are allowed when, in the closed box, the fold points above the lower end
of the window zoomed by `β` have each row nearer to that of the centre than `α` times a gap, and
the member over the rows zoomed by `α` below the upper end of the zoomed window lies in a given
open set.  Both conditions are open by properness, and the second allows with a factor the smaller
ones.  At allowed factors the cuts are submersive all along the squeeze of the window and then of
the rows.

## Main definitions

* `TangleGeneral.Higher.SurjectsFrom M x i`: vertical vectors have every value from `i` on.
* `TangleGeneral.Higher.IsNarrowFold`, `IsLowInside`: the two conditions.

## Main results

* `TangleGeneral.Higher.eventually_isNarrowFold`, `eventually_isLowInside`: they are open.
* `TangleGeneral.Higher.cut_shrinkRows`: the squeeze is regular.
* `TangleGeneral.Higher.mem_of_squeezed`: the squeezed member lies in the open set.
-/

open Set Filter Metric HigherBord
open scoped ContDiff Topology

noncomputable section

namespace TangleGeneral.Higher

variable {r n d j l : ℕ} {K : Fin d → ℕ}

/-- The vertical vectors at a point have every value in the directions from `i` on. -/
def SurjectsFrom (M : Set (Total r d l)) (x : Total r d l) (i : Fin d) : Prop :=
  ∀ f : {a // i ≤ a} → ℝ, ∃ v ∈ verticalSpace M x, ∀ a : {a // i ≤ a}, v.2 a.1 = f a

/-- Where the vertical vectors have every value from a direction on, its cut is submersive. -/
theorem SurjectsFrom.isSubmersiveOnAt {σ : PBordSimplex r n d K l} {x : Total r d l}
    {i : Fin d} (h : SurjectsFrom σ.M x i) (hx : x ∈ σ.M) :
    IsSubmersiveOnAt (n + l) (Total.toAmbient '' σ.M) (cutProj r d l i)
      (Submodule.prod ⊤ (simplexDirection l)) x.toAmbient := by
  obtain ⟨hxS, c, F, hc, hF, hmaps, honto⟩ := σ.submersion x hx
  refine ⟨hxS, c, F, hc, hF, fun e he ↦ ⟨trivial, hmaps e he⟩, fun w hw ↦ ?_⟩
  obtain ⟨e, he, hew⟩ := honto w.2 hw.2
  obtain ⟨v, hv, hvf⟩ := h fun a ↦ w.1 a - e.2.1 a.1
  have hv' : ((v.1, v.2, 0) : Ambient r d l) ∈
      tangentSpace (Total.toAmbient '' σ.M) x.toAmbient := hv
  rw [tangentSpace_eq_ker hF hxS] at hv'
  refine ⟨e + (v.1, v.2, 0), ?_, Prod.ext (funext fun a ↦ ?_) ?_⟩
  · rw [map_add, he, show fderiv ℝ F x.toAmbient (v.1, v.2, 0) = 0 from hv', add_zero]
  · show e.2.1 a.1 + v.2 a.1 = _
    rw [hvf, add_sub_cancel]
  · show e.2.2 + 0 = _
    rw [add_zero]
    exact hew

/-- Having every value from a direction on gives it from later ones. -/
theorem SurjectsFrom.mono {M : Set (Total r d l)} {x : Total r d l} {i i' : Fin d}
    (h : SurjectsFrom M x i) (hle : i ≤ i') : SurjectsFrom M x i' := fun f ↦ by
  classical
  obtain ⟨v, hv, hvf⟩ := h fun a ↦ if ha : i' ≤ a.1 then f ⟨a.1, ha⟩ else 0
  exact ⟨v, hv, fun a ↦ by rw [hvf ⟨a.1, hle.trans a.2⟩, dif_pos a.2]⟩

/-- **Having every value from a direction on is open on a family.** -/
theorem eventually_surjectsFrom (σ : PBordSimplex r n d K l) {x : Total r d l} (hx : x ∈ σ.M)
    {i : Fin d} (h : SurjectsFrom σ.M x i) :
    ∀ᶠ y in 𝓝 x, y ∈ σ.M → SurjectsFrom σ.M y i := by
  obtain ⟨p, hp⟩ := LinearMap.exists_leftInverse_of_injective (verticalSpace σ.M x).subtype
    (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  let q := LinearMap.toContinuousLinearMap p
  have hq : Function.Bijective (q.toLinearMap.domRestrict (verticalSpace σ.M x)) := by
    rw [show q.toLinearMap.domRestrict (verticalSpace σ.M x) = LinearMap.id from
      LinearMap.ext fun v ↦ LinearMap.congr_fun hp v]
    exact Function.bijective_id
  obtain ⟨δ, ε, g, hg⟩ := exists_isSheetChart σ hx q hq
  have hG : Module.finrank ℝ (verticalSpace σ.M x) = n := σ.finrank_verticalSpace hx
  let P : (Fin r → ℝ) × (Fin d → ℝ) →L[ℝ] ({a // i ≤ a} → ℝ) :=
    ContinuousLinearMap.pi fun a ↦
      (ContinuousLinearMap.proj a.1).comp (ContinuousLinearMap.snd ℝ _ _)
  let π : Total r d l → verticalSpace σ.M x × (Fin (l + 1) → ℝ) :=
    fun y ↦ (q (y.1, y.2.1), y.2.2.1)
  have hπ : Continuous π := by fun_prop
  have hsurj : ∀ y ∈ σ.M, π y ∈ ball (π x) ε → dist (y.1, y.2.1) (x.1, x.2.1) < δ →
      (SurjectsFrom σ.M y i ↔ Function.Surjective (P.comp (chartVelocity g (π y)))) := by
    intro y hy hy' hd
    have he := (hg.mem_iff y hy' hd).1 hy
    have hrange : verticalSpace σ.M y = LinearMap.range (chartVelocity g (π y)).toLinearMap := by
      have hv := hg.verticalSpace_eq_range hG (a := (π y).1) (s := y.2.2) hy'
      rw [← he] at hv
      exact hv
    rw [SurjectsFrom, hrange]
    refine ⟨fun hs f ↦ ?_, fun hs f ↦ let ⟨w, hw⟩ := hs f; ⟨_, ⟨w, rfl⟩, congrFun hw⟩⟩
    obtain ⟨_, ⟨w, rfl⟩, hvf⟩ := hs f
    exact ⟨w, funext hvf⟩
  have hxx : π x ∈ ball (π x) ε := mem_ball_self hg.pos
  have hs := (hsurj x hx hxx (by simpa using hg.pos.trans_le hg.le)).1 h
  obtain ⟨R, hR⟩ := LinearMap.exists_rightInverse_of_surjective
    (P.comp (chartVelocity g (π x))).toLinearMap (LinearMap.range_eq_top.2 hs)
  have hvel : ContinuousAt (fun b ↦ chartVelocity g b) (π x) :=
    ContinuousOn.continuousAt (s := ball (π x) ε)
      (ContDiffOn.continuousOn (𝕜 := ℝ) (n := ∞)
        (((contDiffOn_infty_iff_fderiv_of_isOpen isOpen_ball).1 hg.contDiffOn).2.clm_comp
          contDiffOn_const)) (isOpen_ball.mem_nhds hxx)
  have hunit : IsUnit ((P.comp (chartVelocity g (π x))).comp (LinearMap.toContinuousLinearMap R)) :=
    by
      rw [show (P.comp (chartVelocity g (π x))).comp (LinearMap.toContinuousLinearMap R) = 1 from
        ContinuousLinearMap.ext fun f ↦ LinearMap.congr_fun hR f]
      exact isUnit_one
  have hev : ∀ᶠ b in 𝓝 (π x), Function.Surjective (P.comp (chartVelocity g b)) := by
    filter_upwards [(((continuous_const.clm_comp continuous_id).clm_comp
      continuous_const).continuousAt.comp hvel).preimage_mem_nhds
        (Units.isOpen.mem_nhds hunit)] with b hb
    exact fun f ↦ let ⟨u, hu⟩ := hb; ⟨R ((↑u⁻¹ : _ →L[ℝ] _) f), by
      have := DFunLike.congr_fun u.mul_inv f
      rw [hu] at this
      exact this⟩
  have hd : Continuous fun y : Total r d l ↦ dist (y.1, y.2.1) (x.1, x.2.1) := by fun_prop
  filter_upwards [hπ.continuousAt.eventually hev, hπ.continuousAt.preimage_mem_nhds
    (isOpen_ball.mem_nhds hxx), hd.continuousAt.eventually
    (gt_mem_nhds (show dist (x.1, x.2.1) (x.1, x.2.1) < δ by simpa using hg.pos.trans_le hg.le))]
    with y h₁ h₂ h₃ hy
  exact (hsurj y hy h₂ h₃).2 h₁

section Margins

variable {k : Fin (d + 1) → ℕ} (σ : PBordSimplex 0 n (d + 1) k l) (j : ℕ) (ε : ℝ)
  (c lo hi g : ExtSimplex l → Fin (d + 1) → ℝ) (U : Set ((Fin (d + 1) → ℝ) × ExtSimplex l))

/-- The lower end of the signed window. -/
def lowerEnd (s : ExtSimplex l) : ℝ := min (ε * lo s (Fin.last d)) (ε * hi s (Fin.last d))

/-- The upper end of the signed window. -/
def upperEnd (s : ExtSimplex l) : ℝ := max (ε * lo s (Fin.last d)) (ε * hi s (Fin.last d))

/-- **The fold in the zoomed window is narrow**: in the closed box the fold points above the lower
end of the window zoomed by `β` have their rows within `α` times the gaps from those of the
centre. -/
def IsNarrowFold (s : ExtSimplex l) (α β : ℝ) : Prop :=
  ∀ x ∈ σ.M, x.2.2 = s → (∀ i, x.2.1 i ∈ Icc (lo s i) (hi s i)) →
    ¬ SurjectsFrom σ.M x (firstRow d j) →
    ε * c s (Fin.last d) + β * (lowerEnd ε lo hi s - ε * c s (Fin.last d)) ≤
      ε * x.2.1 (Fin.last d) →
    ∀ i, firstRow d j ≤ i → i ≠ Fin.last d → |x.2.1 i - c s i| < α * g s i

/-- **Low points are inside**: in the closed box the points over the rows zoomed by `α` below the
upper end of the window zoomed by `β` lie in the open set. -/
def IsLowInside (s : ExtSimplex l) (α β : ℝ) : Prop :=
  ∀ x ∈ σ.M, x.2.2 = s → (∀ i, x.2.1 i ∈ Icc (lo s i) (hi s i)) →
    (∀ i, firstRow d j ≤ i → i ≠ Fin.last d →
      x.2.1 i ∈ Icc (c s i + α * (lo s i - c s i)) (c s i + α * (hi s i - c s i))) →
    ε * x.2.1 (Fin.last d) ≤
      ε * c s (Fin.last d) + β * (upperEnd ε lo hi s - ε * c s (Fin.last d)) →
    (x.2.1, x.2.2) ∈ U

variable {σ j ε c lo hi g U} {s : ExtSimplex l}

/-- With factors the smaller ones keep the low points inside. -/
theorem IsLowInside.mono {α α' β β' : ℝ} (h : IsLowInside σ j ε c lo hi U s α β) (hα : α' ≤ α)
    (hβ : β' ≤ β) (hcs : ∀ i, c s i ∈ Icc (lo s i) (hi s i)) :
    IsLowInside σ j ε c lo hi U s α' β' := fun x hx hxs hbox hrow hlast ↦ by
  refine h x hx hxs hbox (fun i h₁ h₂ ↦ ?_) (hlast.trans ?_)
  · obtain ⟨h₃, h₄⟩ := hrow i h₁ h₂
    exact ⟨le_trans (add_le_add_right
        (mul_le_mul_of_nonpos_right hα (sub_nonpos.2 (hcs i).1)) _) h₃,
      h₄.trans (add_le_add_right (mul_le_mul_of_nonneg_right hα (sub_nonneg.2 (hcs i).2)) _)⟩
  · refine add_le_add_right (mul_le_mul_of_nonneg_right hβ (sub_nonneg.2 ?_)) _
    rcases le_total 0 ε with hε | hε
    · exact (mul_le_mul_of_nonneg_left (hcs _).2 hε).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_left (hcs _).1 hε).trans (le_max_left _ _)

/-- With a factor of the window the smaller ones keep the fold narrow. -/
theorem IsNarrowFold.mono {α β β' : ℝ} (h : IsNarrowFold σ j ε c lo hi g s α β) (hβ : β' ≤ β)
    (hcs : c s (Fin.last d) ∈ Icc (lo s (Fin.last d)) (hi s (Fin.last d))) :
    IsNarrowFold σ j ε c lo hi g s α β' := fun x hx hxs hbox hfold hlast ↦ by
  refine h x hx hxs hbox hfold (le_trans ?_ hlast)
  refine add_le_add_right (mul_le_mul_of_nonpos_right hβ (sub_nonpos.2 ?_)) _
  rcases le_total 0 ε with hε | hε
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hcs.1 hε)
  · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hcs.2 hε)

/-- With a factor of the rows the greater ones keep the fold narrow. -/
theorem IsNarrowFold.mono_rows {α α' β : ℝ} (h : IsNarrowFold σ j ε c lo hi g s α β)
    (hα : α ≤ α') (hg : ∀ i, 0 ≤ g s i) : IsNarrowFold σ j ε c lo hi g s α' β :=
  fun x hx hxs hbox hfold hlast i h₁ h₂ ↦
    (h x hx hxs hbox hfold hlast i h₁ h₂).trans_le (mul_le_mul_of_nonneg_right hα (hg i))

variable (hlo : Continuous lo) (hhi : Continuous hi) (hc : Continuous c)
  (hin : ∀ i s, (σ.I i).a 0 s < lo s i ∧ hi s i < (σ.I i).b (Fin.last (k i)) s)

include hlo hhi hin in
/-- A condition which excludes, openly, every point of the member in the closed box excludes them
at the parameters nearby. -/
theorem eventually_forall_mem_box {Z : Type*} [TopologicalSpace Z] {p : Z → ExtSimplex l}
    (hp : Continuous p) {P : Z → Total 0 (d + 1) l → Prop} {z₀ : Z}
    (h : ∀ x ∈ σ.M, x.2.2 = p z₀ → (∀ i, x.2.1 i ∈ Icc (lo (p z₀) i) (hi (p z₀) i)) →
      ∀ᶠ w in 𝓝 (z₀, x), w.2 ∈ σ.M → P w.1 w.2) :
    ∀ᶠ z in 𝓝 z₀, ∀ x ∈ σ.M, x.2.2 = p z →
      (∀ i, x.2.1 i ∈ Icc (lo (p z) i) (hi (p z) i)) → P z x := by
  have : LocallyCompactSpace (ExtSimplex l) := ExtSimplex.isLocallyCompactSpace l
  obtain ⟨S, hS, hSmem⟩ := exists_compact_mem_nhds (p z₀)
  have hC := isCompact_box σ hS (lo := fun i s ↦ lo s i) (hi := fun i s ↦ hi s i)
    (fun i ↦ (continuous_apply i).comp hlo) (fun i ↦ (continuous_apply i).comp hhi)
    fun i s _ ↦ hin i s
  have hev := hC.eventually_forall_of_forall_eventually (x₀ := z₀)
    (P := fun z x ↦ x ∈ σ.M → x.2.2 = p z → P z x) fun x ⟨hx, _, hbox⟩ ↦ by
      rcases eq_or_ne x.2.2 (p z₀) with e | e
      · exact (h x hx e (e ▸ hbox)).mono fun w hw hwM _ ↦ hw hwM
      · have := (isOpen_ne_fun (f := fun w : Z × Total 0 (d + 1) l ↦ w.2.2.2)
          (g := fun w ↦ p w.1) (by fun_prop) (by fun_prop)).mem_nhds (x := (z₀, x)) e
        filter_upwards [this] with w hw _ he
        exact absurd he hw
  filter_upwards [hev, hp.continuousAt.preimage_mem_nhds hSmem] with z hz hzS x hx hxs hbox
  exact hz x ⟨hx, hxs ▸ hzS, hxs ▸ hbox⟩ hx hxs

include hlo hhi hc hin in
/-- **Narrow folds are open.** -/
theorem eventually_isNarrowFold (hg : Continuous g) {α β : ℝ}
    (h : IsNarrowFold σ j ε c lo hi g s α β) :
    ∀ᶠ z : ExtSimplex l × ℝ × ℝ in 𝓝 (s, α, β),
      IsNarrowFold σ j ε c lo hi g z.1 z.2.1 z.2.2 := by
  unfold IsNarrowFold
  refine eventually_forall_mem_box hlo hhi hin continuous_fst fun x hx hxs hbox ↦ ?_
  by_cases hsur : SurjectsFrom σ.M x (firstRow d j)
  · filter_upwards [(continuous_snd.continuousAt (x := ((s, α, β), x))).eventually
      (eventually_surjectsFrom σ hx hsur)] with w hw hwM hn
    exact absurd (hw hwM) hn
  by_cases hlev : ε * c s (Fin.last d) + β * (lowerEnd ε lo hi s - ε * c s (Fin.last d)) ≤
      ε * x.2.1 (Fin.last d)
  · have hrow := h x hx hxs hbox hsur hlev
    have hev : ∀ᶠ w : (ExtSimplex l × ℝ × ℝ) × Total 0 (d + 1) l in 𝓝 ((s, α, β), x),
        ∀ i, firstRow d j ≤ i → i ≠ Fin.last d →
          |w.2.2.1 i - c w.1.1 i| < w.1.2.1 * g w.1.1 i := eventually_all.2 fun i ↦ by
      by_cases hi' : firstRow d j ≤ i ∧ i ≠ Fin.last d
      · exact ((Continuous.continuousAt (by fun_prop)).eventually_lt
          (Continuous.continuousAt (by fun_prop)) (hrow i hi'.1 hi'.2)).mono fun _ hw _ _ ↦ hw
      · exact Eventually.of_forall fun _ h₁ h₂ ↦ absurd ⟨h₁, h₂⟩ hi'
    exact hev.mono fun w hw _ _ _ ↦ hw
  · have hcont : Continuous fun w : (ExtSimplex l × ℝ × ℝ) × Total 0 (d + 1) l ↦
        ε * c w.1.1 (Fin.last d) +
          w.1.2.2 * (lowerEnd ε lo hi w.1.1 - ε * c w.1.1 (Fin.last d)) := by
      unfold lowerEnd
      fun_prop
    filter_upwards [(Continuous.continuousAt (x := ((s, α, β), x))
      (f := fun w : (ExtSimplex l × ℝ × ℝ) × Total 0 (d + 1) l ↦ ε * w.2.2.1 (Fin.last d))
      (by fun_prop)).eventually_lt hcont.continuousAt (not_le.1 hlev)] with w hw _ _ hle
    exact absurd hle hw.not_ge

include hlo hhi hc hin in
/-- **Low points inside are open.** -/
theorem eventually_isLowInside (hU : IsOpen U) {α β : ℝ}
    (h : IsLowInside σ j ε c lo hi U s α β) :
    ∀ᶠ z : ExtSimplex l × ℝ × ℝ in 𝓝 (s, α, β),
      IsLowInside σ j ε c lo hi U z.1 z.2.1 z.2.2 := by
  unfold IsLowInside
  refine eventually_forall_mem_box hlo hhi hin continuous_fst fun x hx hxs hbox ↦ ?_
  by_cases hxU : (x.2.1, x.2.2) ∈ U
  · filter_upwards [(Continuous.continuousAt (x := ((s, α, β), x))
      (f := fun w : (ExtSimplex l × ℝ × ℝ) × Total 0 (d + 1) l ↦ (w.2.2.1, w.2.2.2))
      (by fun_prop)).preimage_mem_nhds (hU.mem_nhds hxU)] with w hw _ _ _
    exact hw
  by_cases hlev : ε * x.2.1 (Fin.last d) ≤
      ε * c s (Fin.last d) + β * (upperEnd ε lo hi s - ε * c s (Fin.last d))
  · obtain ⟨i, hi₁, hi₂, hbad⟩ : ∃ i, firstRow d j ≤ i ∧ i ≠ Fin.last d ∧
        x.2.1 i ∉ Icc (c s i + α * (lo s i - c s i)) (c s i + α * (hi s i - c s i)) := by
      by_contra hnone
      push Not at hnone
      exact hxU (h x hx hxs hbox hnone hlev)
    rcases not_and_or.1 hbad with hb | hb
    · filter_upwards [(Continuous.continuousAt (x := ((s, α, β), x))
        (f := fun w : (ExtSimplex l × ℝ × ℝ) × Total 0 (d + 1) l ↦ w.2.2.1 i) (by fun_prop)
        ).eventually_lt (Continuous.continuousAt
          (f := fun w : (ExtSimplex l × ℝ × ℝ) × Total 0 (d + 1) l ↦
            c w.1.1 i + w.1.2.1 * (lo w.1.1 i - c w.1.1 i)) (by fun_prop)) (not_le.1 hb)]
        with w hw _ hr
      exact absurd (hr i hi₁ hi₂).1 hw.not_ge
    · filter_upwards [(Continuous.continuousAt (x := ((s, α, β), x))
        (f := fun w : (ExtSimplex l × ℝ × ℝ) × Total 0 (d + 1) l ↦
          c w.1.1 i + w.1.2.1 * (hi w.1.1 i - c w.1.1 i)) (by fun_prop)).eventually_lt
          (Continuous.continuousAt
            (f := fun w : (ExtSimplex l × ℝ × ℝ) × Total 0 (d + 1) l ↦ w.2.2.1 i)
            (by fun_prop)) (not_le.1 hb)]
        with w hw _ hr
      exact absurd (hr i hi₁ hi₂).2 hw.not_ge
  · have hcont : Continuous fun w : (ExtSimplex l × ℝ × ℝ) × Total 0 (d + 1) l ↦
        ε * c w.1.1 (Fin.last d) +
          w.1.2.2 * (upperEnd ε lo hi w.1.1 - ε * c w.1.1 (Fin.last d)) := by
      unfold upperEnd
      fun_prop
    filter_upwards [hcont.continuousAt.eventually_lt (Continuous.continuousAt (x := ((s, α, β), x))
      (f := fun w : (ExtSimplex l × ℝ × ℝ) × Total 0 (d + 1) l ↦ ε * w.2.2.1 (Fin.last d))
      (by fun_prop)) (not_le.1 hlev)] with w hw _ _ hle
    exact absurd hle hw.not_ge

end Margins

section Squeeze

variable {k : Fin (d + 1) → ℕ} {σ : PBordSimplex 0 n (d + 1) k l} {j : ℕ} {ε : ℝ}
  {c lo hi g : ExtSimplex l → Fin (d + 1) → ℝ} {U : Set ((Fin (d + 1) → ℝ) × ExtSimplex l)}
  {T : ∀ i, IntSimplex (k i) l} (hc : ∀ i, ExtSimplex.IsSmooth fun s ↦ c s i)
  {Rl Rr α β : ExtSimplex l → ℝ} (hRl : ExtSimplex.IsSmooth Rl) (hRr : ExtSimplex.IsSmooth Rr)
  (hl : ∀ s, Rl s ∈ Ioc (0 : ℝ) 1) (hr : ∀ s, Rr s ∈ Ioc (0 : ℝ) 1)
  (hlo : ∀ s i, lo s i ≤ (T i).a 0 s) (hhi : ∀ s i, (T i).b (Fin.last _) s ≤ hi s i)
  (hcT : ∀ s, (c s, s) ∈ boxFamily T)

omit hc hRl hRr hl hr hcT in
include hlo hhi in
/-- The boxes of intervals inside the closed box lie in it. -/
theorem mem_Icc_of_mem_box {x : Total 0 (d + 1) l} (hx : x.2 ∈ boxFamily T) (i : Fin (d + 1)) :
    x.2.1 i ∈ Icc (lo x.2.2 i) (hi x.2.2 i) :=
  ⟨(hlo _ i).trans (hx i).1.le, (hx i).2.le.trans (hhi _ i)⟩

include hlo hhi hcT in
/-- **The squeeze is regular**: at allowed factors the member has every value from the direction
of each shrunk interval on, while the window moves first and then the rows. -/
theorem cut_shrinkRows
    (hhor : ∀ x ∈ σ.M, (∀ v ∈ verticalSpace σ.M x, v.2 (Fin.last d) = 0) → x.2.1 = c x.2.2)
    (hT : ∀ x ∈ σ.M, x.2 ∈ boxFamily T → ∀ i a, (T i).a a x.2.2 ≤ x.2.1 i →
      x.2.1 i ≤ (T i).b a x.2.2 → SurjectsFrom σ.M x i)
    (hgap : ∀ s i, firstRow d j ≤ i → i ≠ Fin.last d → ∀ a,
      g s i ≤ max ((T i).a a s - c s i) (c s i - (T i).b a s))
    (hlast : ∀ s a, ¬ ((T (Fin.last d)).a a s ≤ c s (Fin.last d) ∧
      c s (Fin.last d) ≤ (T (Fin.last d)).b a s))
    (hstage : ∀ s, Rr s = 1 ∨ IsNarrowFold σ j ε c lo hi g s (Rr s) (Rl s))
    {x : Total 0 (d + 1) l} (hx : x ∈ σ.M)
    (hbox : x.2 ∈ boxFamily (shrinkRows T j c hc hRl hRr hl hr)) (i : Fin (d + 1))
    (a : Fin (k i + 1)) (h₁ : (shrinkRows T j c hc hRl hRr hl hr i).a a x.2.2 ≤ x.2.1 i)
    (h₂ : x.2.1 i ≤ (shrinkRows T j c hc hRl hRr hl hr i).b a x.2.2) :
    SurjectsFrom σ.M x i := by
  have hxT : x.2 ∈ boxFamily T := boxFamily_shrinkRows_subset hc hRl hRr hl hr hcT hbox
  set t := x.2.2
  set R := rowRate d j Rl Rr i t
  have hR : R ∈ Ioc (0 : ℝ) 1 := rowRate_mem hl hr i t
  simp only [shrinkRows_a, shrinkRows_b] at h₁ h₂
  by_contra hsur
  by_cases hR1 : R = 1
  · exact hsur (hT x hx hxT i a (by simpa [R, t, hR1] using h₁) (by simpa [R, t, hR1] using h₂))
  rcases eq_or_ne i (Fin.last d) with rfl | hil
  · have hxc : x.2.1 = c t := hhor x hx fun v hv ↦ by_contra fun hne ↦ hsur fun f ↦
      ⟨(f ⟨Fin.last d, le_rfl⟩ / v.2 (Fin.last d)) • v, Submodule.smul_mem _ _ hv, fun b ↦ by
        obtain rfl : b = ⟨Fin.last d, le_rfl⟩ := Subtype.ext (le_antisymm (Fin.le_last _) b.2)
        simp [div_mul_cancel₀ _ hne]⟩
    rw [hxc] at h₁ h₂
    refine hlast t a ⟨?_, ?_⟩
    · nlinarith [hR.1]
    · nlinarith [hR.1]
  have hir : firstRow d j ≤ i := not_lt.1 fun h ↦ hR1 (congrFun (rowRate_of_lt h) t)
  have hRr : R = Rr t := congrFun (rowRate_row hir hil) t
  have hfold := (hstage t).resolve_left fun h ↦ hR1 (hRr.trans h)
  -- the point is a fold point in the zoomed window
  obtain ⟨h₃, h₄⟩ := hbox (Fin.last d)
  simp only [shrinkRows_a, shrinkRows_b, rowRate_last] at h₃ h₄
  have hβ := (hl t).1
  have hTl := hlo t (Fin.last d)
  have hTh := hhi t (Fin.last d)
  have hwin : ε * c t (Fin.last d) + Rl t * (lowerEnd ε lo hi t - ε * c t (Fin.last d)) ≤
      ε * x.2.1 (Fin.last d) := by
    rcases le_total 0 ε with hε | hε
    · calc _ ≤ ε * c t (Fin.last d) + Rl t * (ε * lo t (Fin.last d) - ε * c t (Fin.last d)) :=
            add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub_right (min_le_left _ _) _)
              hβ.le) _
        _ = ε * (c t (Fin.last d) + Rl t * (lo t (Fin.last d) - c t (Fin.last d))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
            ((add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub_right hTl _) hβ.le) _).trans
              h₃.le) hε
    · calc _ ≤ ε * c t (Fin.last d) + Rl t * (ε * hi t (Fin.last d) - ε * c t (Fin.last d)) :=
            add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub_right (min_le_right _ _) _)
              hβ.le) _
        _ = ε * (c t (Fin.last d) + Rl t * (hi t (Fin.last d) - c t (Fin.last d))) := by ring
        _ ≤ _ := mul_le_mul_of_nonpos_left
            (h₄.le.trans (add_le_add_right
              (mul_le_mul_of_nonneg_left (sub_le_sub_right hTh _) hβ.le) _)) hε
  have hrow := hfold x hx rfl (mem_Icc_of_mem_box hlo hhi hxT)
    (fun h ↦ hsur (h.mono hir)) hwin i hir hil
  -- so its row is off the shrunk interval
  have hg := hgap t i hir hil a
  have hpos := abs_nonneg (x.2.1 i - c t i)
  rw [← hRr] at hrow
  rcases le_max_iff.1 hg with hg | hg <;>
    nlinarith [le_abs_self (x.2.1 i - c t i), neg_le_abs (x.2.1 i - c t i),
      mul_le_mul_of_nonneg_left hg hR.1.le]

include hlo hhi hcT in
/-- **The squeezed member lies in the open set.** -/
theorem mem_of_squeezed (hU : ∀ s, IsLowInside σ j ε c lo hi U s (α s) (β s))
    (hRlβ : Rl = β) (hRrα : Rr = α) {x : Total 0 (d + 1) l} (hx : x ∈ σ.M)
    (hbox : x.2 ∈ boxFamily (shrinkRows T j c hc hRl hRr hl hr)) : (x.2.1, x.2.2) ∈ U := by
  subst hRlβ hRrα
  have hxT : x.2 ∈ boxFamily T := boxFamily_shrinkRows_subset hc hRl hRr hl hr hcT hbox
  refine hU x.2.2 x hx rfl (mem_Icc_of_mem_box hlo hhi hxT) (fun i hi₁ hi₂ ↦ ?_) ?_
  · obtain ⟨h₁, h₂⟩ := hbox i
    simp only [shrinkRows_a, shrinkRows_b, rowRate_row hi₁ hi₂] at h₁ h₂
    exact ⟨le_trans (add_le_add_right (mul_le_mul_of_nonneg_left
        (sub_le_sub_right (hlo _ i) _) (hr _).1.le) _) h₁.le,
      h₂.le.trans (add_le_add_right (mul_le_mul_of_nonneg_left
        (sub_le_sub_right (hhi _ i) _) (hr _).1.le) _)⟩
  · obtain ⟨h₁, h₂⟩ := hbox (Fin.last d)
    simp only [shrinkRows_a, shrinkRows_b, rowRate_last] at h₁ h₂
    have hβ := (hl x.2.2).1.le
    rcases le_total 0 ε with hε | hε
    · calc _ ≤ ε * (c x.2.2 (Fin.last d) + Rl x.2.2 *
            (hi x.2.2 (Fin.last d) - c x.2.2 (Fin.last d))) := mul_le_mul_of_nonneg_left
            (h₂.le.trans (add_le_add_right (mul_le_mul_of_nonneg_left
              (sub_le_sub_right (hhi _ _) _) hβ) _)) hε
        _ = ε * c x.2.2 (Fin.last d) + Rl x.2.2 *
            (ε * hi x.2.2 (Fin.last d) - ε * c x.2.2 (Fin.last d)) := by ring
        _ ≤ _ := add_le_add_right
            (mul_le_mul_of_nonneg_left (sub_le_sub_right (le_max_right _ _) _) hβ) _
    · calc _ ≤ ε * (c x.2.2 (Fin.last d) + Rl x.2.2 *
            (lo x.2.2 (Fin.last d) - c x.2.2 (Fin.last d))) := mul_le_mul_of_nonpos_left
            (le_trans (add_le_add_right (mul_le_mul_of_nonneg_left
              (sub_le_sub_right (hlo _ _) _) hβ) _) h₁.le) hε
        _ = ε * c x.2.2 (Fin.last d) + Rl x.2.2 *
            (ε * lo x.2.2 (Fin.last d) - ε * c x.2.2 (Fin.last d)) := by ring
        _ ≤ _ := add_le_add_right
            (mul_le_mul_of_nonneg_left (sub_le_sub_right (le_max_left _ _) _) hβ) _

end Squeeze

end TangleGeneral.Higher
