/-
The crossings of an arc of the strip with equally spaced vertical lines.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.MarkedSphere.Annulus.StripLifts

/-!
# Crossings with vertical lines

The image of the vertical line under a lift to the strip meets generic vertical lines, one at each
whole number plus `c`, in finitely many points, where it is straight and not vertical.  At such a
point the inverse of the lift puts the two sides of the arc on the two sides of the vertical line
at zero.

## Main definitions

* `Canon.MarkedSphere.crossings`, `Canon.MarkedSphere.IsTransverse`.

## Main results

* `Canon.MarkedSphere.exists_isTransverse`: generic lines.
* `Canon.MarkedSphere.IsStripLift.exists_side`: the sides at a crossing.
* `Canon.MarkedSphere.exists_gap`: a gap between two zeros.
-/

noncomputable section

open Set Topology Metric Filter Function

namespace Canon.MarkedSphere

variable {E : Type*} {γ : ℝ → E} {u : E × ℝ → E × ℝ} {F F' : ℝ × ℝ → ℝ × ℝ} {c : ℝ}
  {p : ℝ → ℝ × ℝ}

/-- The parameters at which a path meets the lines at whole numbers plus `c`. -/
def crossings (c : ℝ) (p : ℝ → ℝ × ℝ) : Set ℝ :=
  {t ∈ Icc (0 : ℝ) 1 | ∃ j : ℤ, (p t).1 = c + j}

/-- The path meets those lines finitely often, straight and not vertically. -/
def IsTransverse (c : ℝ) (p : ℝ → ℝ × ℝ) : Prop :=
  (crossings c p).Finite ∧
    ∀ t ∈ crossings c p, ∃ d : ℝ × ℝ, d.1 ≠ 0 ∧ ∀ᶠ s in 𝓝 t, p s = p t + (s - t) • d

/-- The oriented area of the parallelogram on two vectors. -/
def cross (d w : ℝ × ℝ) : ℝ :=
  d.1 * w.2 - d.2 * w.1

/-- The line of a whole number plus `c` is read from a point of it. -/
theorem floor_eq_of_crossing (hc : c ∈ Ioo (0 : ℝ) 1) {x : ℝ} {j : ℤ} (hx : x = c + j) :
    ⌊x⌋ = j :=
  Int.floor_eq_iff.2 ⟨by linarith [hc.1], by linarith [hc.2]⟩

/-- **Generic lines.**  A piecewise-affine path from the line at zero to itself is transverse to
the lines at some `c`. -/
theorem exists_isTransverse (hp : IsPiecewiseAffineOn p (Icc 0 1)) (hp0 : (p 0).1 = 0)
    (hp1 : (p 1).1 = 0) : ∃ c ∈ Ioo (0 : ℝ) 1, IsTransverse c p := by
  obtain ⟨A, hA, hAp⟩ := hp.exists_finite_selection isCompact_Icc
  have hline : ∀ a : ℝ →ᴬ[ℝ] ℝ × ℝ, ∀ s t, a s = a t + (s - t) • a.contLinear 1 := by
    intro a s t
    have h : ∀ r, a r = r • a.contLinear 1 + a 0 := fun r ↦ by
      have := congrFun a.decomp r
      rw [← map_smul, smul_eq_mul, mul_one]
      exact this
    rw [h s, h t, sub_smul]
    abel
  set Z := ⋃ a ∈ A, ⋃ b ∈ A, {t | a t = b t ∧ a ≠ b}
  have hZ : Z.Finite := hA.biUnion fun a _ ↦ hA.biUnion fun b _ ↦
    Set.Subsingleton.finite fun t ⟨ht, hab⟩ t' ⟨ht', _⟩ ↦ by
      by_contra hne
      have h1 : (t' - t) • a.contLinear 1 = (t' - t) • b.contLinear 1 := by
        have := ht'
        rwa [hline a t' t, hline b t' t, ht, add_right_inj] at this
      have h2 := smul_right_injective _ (sub_ne_zero.2 (Ne.symm hne)) h1
      exact hab (ContinuousAffineMap.ext fun s ↦ by rw [hline a s t, hline b s t, ht, h2])
  set Bad := Int.fract '' ((fun t ↦ (p t).1) '' Z ∪ (fun a : ℝ →ᴬ[ℝ] ℝ × ℝ ↦ (a 0).1) '' A)
  obtain ⟨c, hc, hcB⟩ := ((Ioo_infinite (zero_lt_one' ℝ)).sdiff
    (((hZ.image _).union (hA.image _)).image Int.fract : Bad.Finite)).nonempty
  have hfr : ∀ j : ℤ, Int.fract (c + j) = c := fun j ↦ by
    rw [Int.fract_add_intCast, Int.fract_eq_self.2 ⟨hc.1.le, hc.2⟩]
  have hlocal : ∀ t ∈ crossings c p, ∃ d : ℝ × ℝ, d.1 ≠ 0 ∧
      ∀ᶠ s in 𝓝 t, p s = p t + (s - t) • d := by
    rintro t ⟨ht, j, hj⟩
    have htZ : t ∉ Z := fun h ↦ hcB
      ⟨_, Or.inl (mem_image_of_mem _ h), by rw [hj]; exact hfr j⟩
    have hend : t ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨ht.1.lt_of_ne fun he ↦ ?_, ht.2.lt_of_ne fun he ↦ ?_⟩ <;> subst he
      · have := hfr j
        rw [← hj, hp0, Int.fract_zero] at this
        linarith [hc.1]
      · have := hfr j
        rw [← hj, hp1, Int.fract_zero] at this
        linarith [hc.1]
    obtain ⟨a, ha, hat⟩ := hAp t ht
    refine ⟨a.contLinear 1, fun h0 ↦ hcB ⟨_, Or.inr (mem_image_of_mem _ ha), ?_⟩, ?_⟩
    · have := congrArg Prod.fst (hline a 0 t)
      simp only [Prod.fst_add, Prod.smul_fst, h0, smul_zero, add_zero, ← hat, hj] at this
      simp only [this]
      exact hfr j
    · have hev : ∀ᶠ s in 𝓝 t, ∀ b ∈ A, p s = b s → b = a := by
        rw [hA.eventually_all]
        intro b hb
        by_cases hbt : b t = a t
        · refine Eventually.of_forall fun s _ ↦ ?_
          by_contra hne
          exact htZ (mem_biUnion hb (mem_biUnion ha ⟨hbt, hne⟩))
        · have hpc : ContinuousAt p t :=
            hp.1.continuousAt (Icc_mem_nhds hend.1 hend.2)
          have : ∀ᶠ s in 𝓝 t, p s ≠ b s :=
            (hpc.sub b.continuous.continuousAt).eventually_ne
              (sub_ne_zero.2 (hat ▸ Ne.symm hbt)) |>.mono fun s hs ↦ sub_ne_zero.1 hs
          exact this.mono fun s hs he ↦ absurd he hs
      filter_upwards [hev, Icc_mem_nhds hend.1 hend.2] with s hs hsI
      obtain ⟨b, hb, hbs⟩ := hAp s hsI
      rw [hbs, hs b hb hbs, hline a s t, ← hat]
  refine ⟨c, hc, ?_, hlocal⟩
  have hclosed : IsCompact (crossings c p) := by
    refine isCompact_Icc.of_isClosed_subset ?_ fun t ht ↦ ht.1
    have : crossings c p = Icc 0 1 ∩ (fun t ↦ (p t).1 - c) ⁻¹' range ((↑) : ℤ → ℝ) := by
      ext t
      simp only [crossings, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_range]
      exact and_congr_right fun _ ↦ exists_congr fun j ↦
        ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [this]
    exact (hp.1.fst.sub continuousOn_const).preimage_isClosed_of_isClosed isClosed_Icc
      Int.isClosedEmbedding_coe_real.isClosed_range
  obtain ⟨T, -, hT⟩ := hclosed.elim_nhds_subcover
    (fun t ↦ {s | s = t ∨ s ∉ crossings c p}) fun t ht ↦ by
    obtain ⟨d, hd, hev⟩ := hlocal t ht
    obtain ⟨-, j, hj⟩ := ht
    have hsmall : ∀ᶠ s in 𝓝 t, |(s - t) * d.1| < 1 :=
      (((continuous_id.sub continuous_const).mul continuous_const).abs.tendsto' t 0
        (by simp)).eventually_lt_const one_pos
    filter_upwards [hev, hsmall] with s hs hs1
    refine or_iff_not_imp_left.2 fun hne ⟨_, i, hi⟩ ↦ ?_
    have h1 : (s - t) * d.1 = ((i - j : ℤ) : ℝ) := by
      rw [hs, Prod.fst_add, Prod.smul_fst, smul_eq_mul, hj] at hi
      push_cast
      linarith
    rw [h1, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at hs1
    rw [hs1, Int.cast_zero, mul_eq_zero, sub_eq_zero] at h1
    exact h1.elim hne hd
  refine T.finite_toSet.subset fun s hs ↦ ?_
  obtain ⟨t, ht, hst⟩ := mem_iUnion₂.1 (hT hs)
  rcases hst with rfl | h
  · exact ht
  · exact absurd hs h

/-- A continuous function without zeros on a connected set keeps its sign. -/
theorem pos_of_ne_zero {X : Type*} [TopologicalSpace X] {D : Set X} (hD : IsPreconnected D)
    {f : X → ℝ} (hf : ContinuousOn f D) (h0 : ∀ x ∈ D, f x ≠ 0) {x y : X} (hx : x ∈ D)
    (hy : y ∈ D) (hfx : 0 < f x) : 0 < f y := by
  by_contra hfy
  obtain ⟨z, hz, hfz⟩ := hD.intermediate_value hy hx hf ⟨le_of_not_gt hfy, hfx.le⟩
  exact h0 z hz hfz

/-- Between two places where it is negative, round one where it is positive, a continuous
function is positive between two zeros. -/
theorem exists_gap {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 1)) (h0 : φ 0 < 0) (h1 : φ 1 < 0)
    {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) (hpos : 0 < φ y) :
    ∃ y₁ y₂, y₁ ∈ Ioo (0 : ℝ) 1 ∧ y₂ ∈ Ioo (0 : ℝ) 1 ∧ y₁ < y₂ ∧ φ y₁ = 0 ∧ φ y₂ = 0 ∧
      ∀ z ∈ Ioo y₁ y₂, 0 < φ z := by
  set A := Icc 0 y ∩ φ ⁻¹' Iic 0
  set B := Icc y 1 ∩ φ ⁻¹' Iic 0
  have hA : IsCompact A := isCompact_Icc.of_isClosed_subset
    ((hφ.mono (Icc_subset_Icc_right hy.2)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
    inter_subset_left
  have hB : IsCompact B := isCompact_Icc.of_isClosed_subset
    ((hφ.mono (Icc_subset_Icc_left hy.1)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
    inter_subset_left
  obtain ⟨a, ⟨haI, ha⟩, hamax⟩ := hA.exists_isGreatest ⟨0, ⟨le_rfl, hy.1⟩, h0.le⟩
  obtain ⟨b, ⟨hbI, hb⟩, hbmin⟩ := hB.exists_isLeast ⟨1, ⟨hy.2, le_rfl⟩, h1.le⟩
  simp only [mem_preimage, mem_Iic] at ha hb
  have hay : a < y := haI.2.lt_of_ne fun h ↦ by rw [h] at ha; linarith
  have hby : y < b := hbI.1.lt_of_ne fun h ↦ by rw [← h] at hb; linarith
  have hgap : ∀ z ∈ Ioo a b, 0 < φ z := fun z hz ↦ by
    by_contra hn
    rcases le_total z y with h | h
    · linarith [hamax ⟨⟨haI.1.trans hz.1.le, h⟩, le_of_not_gt hn⟩, hz.1]
    · linarith [hbmin ⟨⟨h, hz.2.le.trans hbI.2⟩, le_of_not_gt hn⟩, hz.2]
  have haz : φ a = 0 := by
    obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc hay.le
      (hφ.mono (Icc_subset_Icc haI.1 hy.2)) (⟨ha, hpos.le⟩ : (0 : ℝ) ∈ Icc (φ a) (φ y))
    rcases hz.1.eq_or_lt with rfl | h
    · exact hz0
    · linarith [hgap z ⟨h, hz.2.trans_lt hby⟩]
  have hbz : φ b = 0 := by
    obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hby.le
      (hφ.mono (Icc_subset_Icc hy.1 hbI.2)) (⟨hb, hpos.le⟩ : (0 : ℝ) ∈ Icc (φ b) (φ y))
    rcases hz.2.eq_or_lt with rfl | h
    · exact hz0
    · linarith [hgap z ⟨hay.trans_le hz.1, h⟩]
  refine ⟨a, b, ⟨haI.1.lt_of_ne fun h ↦ ?_, hay.trans_le hy.2⟩,
    ⟨hy.1.trans_lt hby, hbI.2.lt_of_ne fun h ↦ ?_⟩, hay.trans hby, haz, hbz, hgap⟩
  · rw [← h] at haz; linarith
  · rw [h] at hbz; linarith

namespace IsStripLift

variable (hF : IsStripLift γ u F F')
include hF

/-- Points off the edges stay off the edges. -/
theorem snd_mem_Ioo {z : ℝ × ℝ} (hz : z.2 ∈ Ioo (0 : ℝ) 1) :
    (F z).2 ∈ Ioo (0 : ℝ) 1 ∧ (F' z).2 ∈ Ioo (0 : ℝ) 1 := by
  have hzs : z ∈ strip := ⟨mem_univ _, Ioo_subset_Icc_self hz⟩
  have h0 : ∀ s, F' (s, 0) = (s, 0) ∧ F' (s, 1) = (s, 1) := fun s ↦ by
    constructor
    · have h1 := hF.invOn.1 (show ((s, 0) : ℝ × ℝ) ∈ strip from ⟨mem_univ _, le_rfl, zero_le_one⟩)
      rwa [hF.bottom] at h1
    · have h1 := hF.invOn.1 (show ((s, 1) : ℝ × ℝ) ∈ strip from ⟨mem_univ _, zero_le_one, le_rfl⟩)
      rwa [hF.top] at h1
  obtain ⟨h1, h2⟩ := (hF.mapsTo hzs).2
  obtain ⟨h3, h4⟩ := (hF.mapsTo' hzs).2
  refine ⟨⟨h1.lt_of_ne fun h ↦ ?_, h2.lt_of_ne fun h ↦ ?_⟩,
    ⟨h3.lt_of_ne fun h ↦ ?_, h4.lt_of_ne fun h ↦ ?_⟩⟩
  · have h5 := hF.invOn.1 hzs
    rw [show F z = ((F z).1, 0) from Prod.ext rfl h.symm, (h0 _).1] at h5
    rw [← h5] at hz
    exact lt_irrefl _ hz.1
  · have h5 := hF.invOn.1 hzs
    rw [show F z = ((F z).1, 1) from Prod.ext rfl h, (h0 _).2] at h5
    rw [← h5] at hz
    exact lt_irrefl _ hz.2
  · have h5 := hF.invOn.2 hzs
    rw [show F' z = ((F' z).1, 0) from Prod.ext rfl h.symm, hF.bottom] at h5
    rw [← h5] at hz
    exact lt_irrefl _ hz.1
  · have h5 := hF.invOn.2 hzs
    rw [show F' z = ((F' z).1, 1) from Prod.ext rfl h, hF.top] at h5
    rw [← h5] at hz
    exact lt_irrefl _ hz.2

/-- The inverse is continuous off the edges. -/
theorem continuousAt_inv {z : ℝ × ℝ} (hz : z.2 ∈ Ioo (0 : ℝ) 1) : ContinuousAt F' z := by
  refine hF.continuousOn'.continuousAt ?_
  rw [strip, nhds_prod_eq]
  exact prod_mem_prod univ_mem (Icc_mem_nhds hz.1 hz.2)

/-- **The two sides at a crossing.**  Near a point where the image of the vertical line is
straight and not vertical, its two sides go to the two sides of the vertical line. -/
theorem exists_side {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) {d : ℝ × ℝ} (hd : d.1 ≠ 0)
    (hev : ∀ᶠ s in 𝓝 t₀, F (0, s) = F (0, t₀) + (s - t₀) • d) {κ : ℝ} (hκ : κ ≠ 0) :
    ∃ r > 0, ∃ σ : ℝ, σ ≠ 0 ∧ ∀ z, dist z (F (0, t₀)) < r → z.2 ∈ Ioo (0 : ℝ) 1 ∧
      (0 < σ * cross d (z - F (0, t₀)) → 0 < κ * (F' z).1) ∧
      (σ * cross d (z - F (0, t₀)) < 0 → κ * (F' z).1 < 0) := by
  set p : ℝ → ℝ × ℝ := fun s ↦ F (0, s)
  set q := p t₀
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, ((0 : ℝ), s) ∈ strip := fun s hs ↦ ⟨mem_univ _, hs⟩
  have hq : q.2 ∈ Ioo (0 : ℝ) 1 := (hF.snd_mem_Ioo (z := (0, t₀)) ht₀).1
  obtain ⟨δ, hδ, hlin⟩ := Metric.eventually_nhds_iff.1
    (hev.and (Ioo_mem_nhds ht₀.1 ht₀.2))
  set K := Icc (0 : ℝ) 1 \ ball t₀ δ
  have hK : IsClosed (p '' K) := ((isCompact_Icc.diff isOpen_ball).image_of_continuousOn
    (hF.continuousOn.comp (Continuous.prodMk continuous_const continuous_id).continuousOn
      fun s hs ↦ hmem s hs.1)).isClosed
  have hqK : q ∉ p '' K := fun ⟨s, hs, hsq⟩ ↦ hs.2 (by
    have := hF.invOn.1.injOn (hmem s hs.1) (hmem t₀ (Ioo_subset_Icc_self ht₀)) hsq
    rw [(Prod.mk.inj this).2]
    exact mem_ball_self hδ)
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.1
    (hK.isOpen_compl.inter (isOpen_Ioo.preimage continuous_snd)) q ⟨hqK, hq⟩
  set r := min r₀ (δ * |d.1|)
  have hr : 0 < r := lt_min hr₀ (mul_pos hδ (abs_pos.2 hd))
  have hstrip : ∀ z ∈ ball q r, z ∈ strip ∧ z.2 ∈ Ioo (0 : ℝ) 1 := fun z hz ↦ by
    have := (hball (ball_subset_ball (min_le_left _ _) hz)).2
    exact ⟨⟨mem_univ _, Ioo_subset_Icc_self this⟩, this⟩
  set h : ℝ × ℝ → ℝ := fun z ↦ κ * (F' z).1
  have hzero : ∀ z ∈ ball q r, (h z = 0 ↔ cross d (z - q) = 0) := by
    intro z hz
    constructor
    · intro hz0
      have h1 : F' z = (0, (F' z).2) := Prod.ext ((mul_eq_zero.1 hz0).resolve_left hκ) rfl
      set s := (F' z).2
      have hs : s ∈ Icc (0 : ℝ) 1 := (hF.mapsTo' (hstrip z hz).1).2
      have h2 : p s = z := by
        show F (0, s) = z
        rw [← h1]
        exact hF.invOn.2 (hstrip z hz).1
      have h3 : dist s t₀ < δ := by
        by_contra hn
        exact (hball (ball_subset_ball (min_le_left _ _) hz)).1
          ⟨s, ⟨hs, fun hm ↦ hn (mem_ball.1 hm)⟩, h2⟩
      have h4 : z - q = (s - t₀) • d := by
        rw [← h2]
        exact sub_eq_iff_eq_add'.2 (hlin h3).1
      rw [h4, cross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul]
      ring
    · intro hz0
      set s := (z - q).1 / d.1
      have hzq : z - q = s • d := by
        refine Prod.ext ?_ ?_
        · simp only [Prod.smul_fst, smul_eq_mul, s]
          field_simp
        · simp only [Prod.smul_snd, smul_eq_mul, s]
          rw [div_mul_eq_mul_div, eq_div_iff hd]
          simp only [cross] at hz0
          linarith
      have hsδ : dist (t₀ + s) t₀ < δ := by
        rw [Real.dist_eq, add_sub_cancel_left, abs_div, div_lt_iff₀ (abs_pos.2 hd)]
        refine lt_of_le_of_lt ?_ ((mem_ball.1 hz).trans_le (min_le_right _ _))
        rw [dist_eq_norm]
        exact norm_fst_le (z - q)
      obtain ⟨h1, h2⟩ := hlin hsδ
      rw [add_sub_cancel_left, ← hzq, add_sub_cancel] at h1
      simp only [h]
      rw [← h1, hF.invOn.1 (hmem _ (Ioo_subset_Icc_self h2))]
      exact mul_zero _
  have hhc : ContinuousOn h (ball q r) := fun z hz ↦
    (continuousAt_const.mul (hF.continuousAt_inv (hstrip z hz).2).fst).continuousWithinAt
  have hhalf : ∀ e : ℝ, IsPreconnected {z ∈ ball q r | 0 < e * cross d (z - q)} := by
    intro e
    have hlinr : IsLinearMap ℝ fun z : ℝ × ℝ ↦ e * cross d z :=
      ⟨fun z w ↦ by simp [cross]; ring, fun k z ↦ by simp [cross]; ring⟩
    have : {z ∈ ball q r | 0 < e * cross d (z - q)} =
        ball q r ∩ {z | e * cross d q < e * cross d z} := by
      ext z
      simp only [mem_ofPred_eq, mem_inter_iff, cross, Prod.fst_sub, Prod.snd_sub]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
    rw [this]
    exact ((convex_ball q r).inter (convex_halfSpace_gt hlinr _)).isPreconnected
  have hne : ∀ e : ℝ, ∀ z ∈ {z ∈ ball q r | 0 < e * cross d (z - q)}, h z ≠ 0 :=
    fun e z hz h0 ↦ by
      have := hz.2
      rw [(hzero z hz.1).1 h0, mul_zero] at this
      exact lt_irrefl _ this
  obtain ⟨ε, hεball, hε⟩ : ∃ ε, (F (ε, t₀) ∈ ball q r ∧ F (-ε, t₀) ∈ ball q r) ∧ 0 < κ * ε := by
    have hc : ∀ g : ℝ → ℝ, Continuous g → g 0 = 0 →
        Tendsto (fun ε : ℝ ↦ F (g ε, t₀)) (𝓝 0) (𝓝 q) := fun g hg h0 ↦ by
      have h1 : ContinuousAt F (0, t₀) := hF.continuousOn.continuousAt (by
        rw [strip, nhds_prod_eq]
        exact prod_mem_prod univ_mem (Icc_mem_nhds ht₀.1 ht₀.2))
      exact h1.tendsto.comp ((hg.prodMk continuous_const).tendsto' 0 ((0 : ℝ), t₀) (by simp [h0]))
    obtain ⟨e, he, hef⟩ := Metric.eventually_nhds_iff.1
      (((hc id continuous_id rfl).eventually (ball_mem_nhds q hr)).and
        ((hc Neg.neg continuous_neg neg_zero).eventually (ball_mem_nhds q hr)))
    rcases lt_or_gt_of_ne hκ with hk | hk
    · exact ⟨-(e / 2), hef (by simp [abs_of_pos he]; linarith), mul_pos_of_neg_of_neg hk (by linarith)⟩
    · exact ⟨e / 2, hef (by simp [abs_of_pos he]; linarith), mul_pos hk (by linarith)⟩
  have hval : ∀ e : ℝ, h (F (e, t₀)) = κ * e := fun e ↦ by
    simp only [h]
    rw [hF.invOn.1 ⟨mem_univ _, Ioo_subset_Icc_self ht₀⟩]
  set σ := cross d (F (ε, t₀) - q)
  have hσ : σ ≠ 0 := fun h0 ↦ hε.ne' (by rw [← hval]; exact (hzero _ hεball.1).2 h0)
  have hA : F (ε, t₀) ∈ {z ∈ ball q r | 0 < σ * cross d (z - q)} :=
    ⟨hεball.1, mul_self_pos.2 hσ⟩
  have hside : ∀ z ∈ {z ∈ ball q r | 0 < σ * cross d (z - q)}, 0 < h z := fun z hz ↦
    pos_of_ne_zero (hhalf σ) (hhc.mono fun w hw ↦ hw.1) (hne σ) hA hz (hval ε ▸ hε)
  have hB : F (-ε, t₀) ∈ {z ∈ ball q r | 0 < -σ * cross d (z - q)} := by
    refine ⟨hεball.2, ?_⟩
    rcases lt_trichotomy (σ * cross d (F (-ε, t₀) - q)) 0 with h' | h' | h'
    · linarith
    · exfalso
      have := (hzero _ hεball.2).2 ((mul_eq_zero.1 h').resolve_left hσ)
      rw [hval] at this
      linarith
    · have := hside _ ⟨hεball.2, h'⟩
      rw [hval] at this
      linarith
  refine ⟨r, hr, σ, hσ, fun z hz ↦ ⟨(hstrip z hz).2, fun hp ↦ hside z ⟨hz, hp⟩, fun hn ↦ ?_⟩⟩
  have := pos_of_ne_zero (f := fun w ↦ -h w) (hhalf (-σ)) ((hhc.mono fun w hw ↦ hw.1).neg)
    (fun w hw ↦ neg_ne_zero.2 (hne (-σ) w hw)) hB (y := z) ⟨hz, by linarith⟩
    (by rw [hval]; linarith)
  linarith

end IsStripLift

end Canon.MarkedSphere
