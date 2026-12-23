/-
A gluing of two handle spaces as a cylinder with two handles.
-/
import Canon.Lemmas.CGP.GluingDiffeomorphic
import Canon.Lemmas.Bordism.GluingMaps
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Absorption
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.DoubleMap
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.TopPoints
import Mathlib.Topology.UrysohnsLemma

/-!
# Two handles one after the other are two handles in one cylinder

Let a handle space be glued to a handle space of the glued surface.  The cylinder of the first,
its thin top collar stretched through the second, maps onto the gluing with the two pairs of top
discs identified.  Over the two marked points of the second pair the heights are then changed so
that the column of the second arc sits between the heights `1/4` and `7/4`.

## Main definitions

* `BordismPresentation.ModularFunctor.joinLine Γ Γ'`: two lines, one above the other.
* `BordismPresentation.ModularFunctor.footShift`: the heights over the feet of the second arc.

## Main results

* `BordismPresentation.ModularFunctor.IsHandleMap.exists_isDoubleHandleMap`.
-/

open scoped Manifold ContDiff Topology
open BordismB BordismB.ParametrizedSurface Metric Set Filter Function Manifold
open DGGPR.Spanning

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- The coordinates `Γ` up to the height `1` and `Γ'`, lifted by one, above. -/
def joinLine {Z : Type*} (Γ Γ' : ℂ × ℝ → Z) (p : ℂ × ℝ) : Z :=
  if p.2 ≤ 1 then Γ p else Γ' (p.1, p.2 - 1)

/-- The heights over the feet of the second arc: one is added from `3/16`. -/
def footShift : ℝ → ℝ :=
  shiftUp (1 / 16) (1 / 8)

/-- The heights are kept below `1/16`. -/
theorem footShift_of_le {t : ℝ} (ht : t ≤ 1 / 16) : footShift t = t :=
  shiftUp_of_le (by norm_num) ht

/-- The heights are raised by one from `3/16`. -/
theorem footShift_of_ge {t : ℝ} (ht : 3 / 16 ≤ t) : footShift t = t + 1 :=
  shiftUp_of_ge (by norm_num) (by linarith)

/-- The change of the height in the coordinates of a line. -/
def heightDiffeo (l : ℝ) {w : ℝ} (hw : 0 < w) :
    (ℂ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℂ × ℝ), 𝓘(ℝ, ℂ × ℝ)⟯ (ℂ × ℝ) where
  toFun p := (p.1, shiftUp l w p.2)
  invFun p := (p.1, (shiftIso l hw).symm p.2)
  left_inv p := Prod.ext rfl ((shiftIso l hw).symm_apply_apply p.2)
  right_inv p := Prod.ext rfl ((shiftIso l hw).apply_symm_apply p.2)
  contMDiff_toFun := by
    rw [contMDiff_iff_contDiff]
    exact contDiff_fst.prodMk (contDiff_shiftUp.comp contDiff_snd)
  contMDiff_invFun := by
    rw [contMDiff_iff_contDiff]
    exact contDiff_fst.prodMk ((contDiff_shiftIso_symm hw).comp contDiff_snd)

/-- A translation of the height. -/
def liftDiffeo (v : ℝ) : (ℂ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℂ × ℝ), 𝓘(ℝ, ℂ × ℝ)⟯ (ℂ × ℝ) where
  toFun p := (p.1, p.2 + v)
  invFun p := (p.1, p.2 - v)
  left_inv p := Prod.ext rfl (add_sub_cancel_right p.2 v)
  right_inv p := Prod.ext rfl (sub_add_cancel p.2 v)
  contMDiff_toFun := by
    rw [contMDiff_iff_contDiff]
    exact contDiff_fst.prodMk (contDiff_snd.add contDiff_const)
  contMDiff_invFun := by
    rw [contMDiff_iff_contDiff]
    exact contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)

/-- Coordinates in which the line of a marked point changes only the height are regular when
those before are. -/
theorem isLocalDiffeomorphAt_comp_heightDiffeo {B : Type} [TopologicalSpace B]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) B] {Γ Γ' : ℂ × ℝ → B} {l w : ℝ} (hw : 0 < w)
    {p : ℂ × ℝ}
    (h : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) ∞ Γ' (p.1, shiftUp l w p.2))
    (he : ∀ᶠ q in 𝓝 p, Γ q = Γ' (q.1, shiftUp l w q.2)) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) ∞ Γ p :=
  isLocalDiffeomorphAt_congr_of_eventuallyEq
    (IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) B ((heightDiffeo l hw).isLocalDiffeomorph p) h)
    (he.mono fun _ hq => hq.symm)

variable {S S₁ T : ParametrizedSurface} {a b : S.index} {c₁ d₁ : S₁.index}
  {G₁ : Gluing S a b S₁} {G₁₂ : Gluing S₁ c₁ d₁ T} {X : SmoothModel S} {X₁ : SmoothModel S₁}
  {Y : SmoothModel T} {B₁ : BordismB X.surface X₁.surface} {B₂ : BordismB X₁.surface Y.surface}
  {Z : BordismB X.surface Y.surface} {j₁ : B₁.carrier → Z.carrier}
  {j₂ : B₂.carrier → Z.carrier} {q₁ : X.surface.carrier × ℝ → B₁.carrier}
  {q₂ : X₁.surface.carrier × ℝ → B₂.carrier}

variable (G₁ X X₁ j₁ j₂ q₁ q₂) in
/-- The coordinates about the line over the circle `j` through both pieces. -/
def compositeLine (j : S₁.index) : ℂ × ℝ → Z.carrier :=
  joinLine (j₁ ∘ discCoord X (G₁.keep j) q₁) (j₂ ∘ discCoord X₁ j q₂)

/-- In the first piece. -/
theorem compositeLine_of_le (j : S₁.index) {p : ℂ × ℝ} (hp : p.2 ≤ 1) :
    compositeLine G₁ X X₁ j₁ j₂ q₁ q₂ j p = j₁ (q₁ (X.disc (G₁.keep j) p.1, p.2)) :=
  if_pos hp

/-- In the second piece. -/
theorem compositeLine_of_gt (j : S₁.index) {p : ℂ × ℝ} (hp : 1 < p.2) :
    compositeLine G₁ X X₁ j₁ j₂ q₁ q₂ j p = j₂ (q₂ (X₁.disc j p.1, p.2 - 1)) :=
  if_neg (not_le.2 hp)

variable (hg : BordismB.IsGluing B₁ B₂ Z j₁ j₂) (hq₁ : IsHandleMap G₁ X X₁ B₁ q₁ (1 / 4))
  (hq₂ : IsHandleMap G₁₂ X₁ Y B₂ q₂ (1 / 4))

include hg hq₁ hq₂

/-- Near the seam the coordinates about the lines are the two-sided collar. -/
theorem eventually_bicollar_eq_compositeLine (j : S₁.index) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) (1 / 4)) :
    ∀ᶠ w in 𝓝 (z, (1 : ℝ)),
      bicollar B₁ B₂ j₁ j₂ (w.2 - 1, X₁.disc j w.1) = compositeLine G₁ X X₁ j₁ j₂ q₁ q₂ j w := by
  obtain ⟨ε₁, hε₁, h₁⟩ := hq₁.eq_outCollar
  obtain ⟨ε₂, hε₂, h₂⟩ := hq₂.eq_inCollar
  filter_upwards [(isOpen_ball.prod (isOpen_Ioo (a := 1 - min ε₁ 1) (b := 1 + min ε₂ 1))).mem_nhds
    (show (z, (1 : ℝ)) ∈ _ from ⟨hz, by linarith [lt_min hε₁ one_pos],
      by linarith [lt_min hε₂ one_pos]⟩)] with w hw
  obtain ⟨hw1, hw2, hw3⟩ := hw
  have e₁ := min_le_left ε₁ 1
  have e₂ := min_le_left ε₂ 1
  rcases le_or_gt w.2 1 with h | h
  · have e := h₁ j w.1 hw1 (1 - w.2) ⟨by linarith, by linarith⟩
    rw [sub_sub_cancel] at e
    rw [compositeLine_of_le j h, IsGluing.bicollar_of_nonpos (by linarith), neg_sub, e]
  · have e := h₂ j w.1 hw1 (w.2 - 1) ⟨by linarith, by linarith⟩
    rw [compositeLine_of_gt j h, hg.bicollar_of_nonneg (by linarith), e]

/-- The coordinates about the lines through both pieces are regular. -/
theorem regular_compositeLine (j : S₁.index) {p : ℂ × ℝ}
    (hp : p ∈ ball (0 : ℂ) (1 / 4) ×ˢ Ioo (0 : ℝ) 2) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) ∞
      (compositeLine G₁ X X₁ j₁ j₂ q₁ q₂ j) p := by
  obtain ⟨z, H⟩ := p
  obtain ⟨hz, hH0, hH2⟩ := hp
  have hz1 : z ∈ ball (0 : ℂ) 1 := ball_subset_ball (by norm_num) hz
  rcases lt_trichotomy H 1 with hH | rfl | hH
  · refine isLocalDiffeomorphAt_congr_of_eventuallyEq
      (IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) Z.carrier
        (hq₁.regular_disc (G₁.keep j) (p := (z, H)) ⟨hz, hH0, hH⟩)
        (hg.isLocalDiffeomorphAt_left _ fun h => ?_)) ?_
    · obtain ⟨y, hy⟩ := (mem_image_collar_zero_iff _ _).1 h
      exact hq₁.disc_notMem_range_outEnd hz1 ⟨hH0.le, hH.le⟩ (Or.inl hH) ⟨y, hy.symm⟩
    · filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds
        (show (z, H).2 < (1 : ℝ) from hH)] with p hp
      exact (compositeLine_of_le j (le_of_lt hp)).symm
  · have hL : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
        (fun p : ℂ × ℝ => (p.2 - 1, X₁.disc j p.1)) (z, 1) := by
      have h0 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ∞
          (fun p : ℂ × ℝ => (p.2 - 1, p.1)) (z, 1) :=
        ({ toFun := fun p => (p.2 - 1, p.1)
           invFun := fun p => (p.2, p.1 + 1)
           left_inv := fun p => Prod.ext rfl (sub_add_cancel p.2 1)
           right_inv := fun p => Prod.ext (add_sub_cancel_right p.1 1) rfl
           contMDiff_toFun := ((contDiff_snd.sub contDiff_const).contMDiff).prodMk
             contDiff_fst.contMDiff
           contMDiff_invFun := contMDiff_snd.prodMk_space
             ((contDiff_id.add contDiff_const).contMDiff.comp contMDiff_fst) } :
          (ℂ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℂ × ℝ), 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)⟯ (ℝ × ℂ)).isLocalDiffeomorph _
      exact IsLocalDiffeomorphAt.comp (𝓘(ℝ, ℝ).prod (𝓡 2)) (ℝ × X₁.surface.carrier)
        (g := Prod.map id (X₁.disc j)) h0
        (((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph _).prodMap
          (X₁.smooth j z (ball_subset_ball (by norm_num) hz)))
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq
      (IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) Z.carrier hL
        (g := bicollar B₁ B₂ j₁ j₂)
        (by rw [sub_self]; exact hg.isLocalDiffeomorphAt_bicollar (X₁.disc j z)))
      (eventually_bicollar_eq_compositeLine hg hq₁ hq₂ j hz)
  · refine isLocalDiffeomorphAt_congr_of_eventuallyEq
      (IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) Z.carrier
        ((liftDiffeo (-1)).isLocalDiffeomorph (z, H))
        (IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) Z.carrier
          (hq₂.regular_disc j (p := (z, H + -1)) ⟨hz, by linarith, by linarith⟩)
          (hg.isLocalDiffeomorphAt_right _ fun h => ?_))) ?_
    · obtain ⟨y, hy⟩ := (mem_image_collar_zero_iff _ _).1 h
      exact hq₂.notMem_range_inEnd (p := (X₁.disc j z, H + -1))
        ⟨by linarith, by linarith⟩ ⟨y, hy.symm⟩
    · filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds
        (show (1 : ℝ) < (z, H).2 from hH)] with p hp
      exact (compositeLine_of_gt j hp).symm

/-- **A gluing of two handle spaces is a cylinder with two handles.** -/
theorem IsHandleMap.exists_isDoubleHandleMap {c d : S.index} (hc : G₁.keep c₁ = c)
    (hd : G₁.keep d₁ = d) :
    ∃ (Q : X.surface.carrier × ℝ → Z.carrier) (δ : ℝ), 0 < δ ∧ δ ≤ 1 / 2 ∧
      IsDoubleHandleMap X Y (G₁.keep ∘ G₁₂.keep) (G₁₂.toFun ∘ G₁.toFun) a b c d Z Q ∧
      (∀ i, i = a ∨ i = b → ∀ z ∈ ball (0 : ℂ) (1 / 4), ∀ t ∈ Icc (0 : ℝ) 1,
        Q (X.disc i z, t) = j₁ (q₁ (X.disc i z, t))) ∧
      (∀ k, ∀ z ∈ ball (0 : ℂ) (1 / 4), ∀ t ∈ Icc (0 : ℝ) 1,
        Q (X.disc (G₁.keep (G₁₂.keep k)) z, t) =
          compositeLine G₁ X X₁ j₁ j₂ q₁ q₂ (G₁₂.keep k) (z, topShift δ t)) ∧
      (∀ j, j = c₁ ∨ j = d₁ → ∀ z ∈ ball (0 : ℂ) (1 / 4), ∀ t ∈ Icc (0 : ℝ) 1,
        Q (X.disc (G₁.keep j) z, t) =
          compositeLine G₁ X X₁ j₁ j₂ q₁ q₂ j (z, footShift t)) := by
  obtain ⟨δ, hδ, hδ2, hnear, hfar⟩ := hq₁.exists_collarDepth
  have hm : ∀ {z : ℂ}, z ∈ ball (0 : ℂ) (1 / 4) → z ∈ closedBall (0 : ℂ) 1 := fun hz =>
    ball_subset_closedBall (ball_subset_ball (by norm_num) hz)
  have hsh : 0 < δ / 2 := by positivity
  set p : X₁.surface.carrier × ℝ → Z.carrier := j₂ ∘ q₂
  have hseam : ∀ y, p (y, 0) = j₁ (B₁.outEnd y) := fun y =>
    (congrArg j₂ (hq₂.bottom y)).trans ((hg.eq_iff _ _).2 ⟨y, rfl, rfl⟩).symm
  -- the stretched map
  set Q₀ : X.surface.carrier × ℝ → Z.carrier := absorb B₁ j₁ p δ ∘ q₁
  have hQ₀fix : ∀ i, ∀ z ∈ ball (0 : ℂ) (1 / 4), ∀ t ∈ Icc (0 : ℝ) 1,
      (t ≤ 1 - δ ∨ i ∉ range G₁.keep) → Q₀ (X.disc i z, t) = j₁ (q₁ (X.disc i z, t)) :=
    fun i z hz t ht h => absorb_of_notMem hδ (hfar i z hz t ht h)
  have hQ₀keep : ∀ j, ∀ z ∈ ball (0 : ℂ) (1 / 4), ∀ t ∈ Icc (0 : ℝ) 1,
      Q₀ (X.disc (G₁.keep j) z, t) =
        compositeLine G₁ X X₁ j₁ j₂ q₁ q₂ j (z, topShift δ t) := by
    intro j z hz t ht
    rcases le_or_gt t (1 - δ) with h | h
    · rw [hQ₀fix _ z hz t ht (Or.inl h), topShift_of_le hδ (by linarith)]
      exact (compositeLine_of_le (p := (z, t)) j ht.2).symm
    · have e := hnear j z hz (1 - t) ⟨by linarith [ht.2], by linarith⟩
      rw [sub_sub_cancel] at e
      show absorb B₁ j₁ p δ (q₁ _) = _
      rw [e, absorb_outCollar, halfLineCoord_mk_of_nonneg (by linarith [ht.2]), sub_sub_cancel]
      have hle : t ≤ topShift δ t := (le_shiftUp t).1
      rcases le_or_gt (topShift δ t) 1 with hH | hH
      · rw [concatLine_of_le hH, compositeLine_of_le j (p := (z, topShift δ t)) hH]
        have e' := hnear j z hz (1 - topShift δ t) ⟨by linarith, by linarith⟩
        rw [sub_sub_cancel] at e'
        exact congrArg j₁ e'.symm
      · rw [concatLine_of_gt hH, compositeLine_of_gt j (p := (z, topShift δ t)) hH]
        rfl
  -- the change of heights over the second pair
  have hA : ∀ s : Set S.index, IsClosed (⋃ i ∈ s, X.disc i '' closedBall (0 : ℂ) (1 / 4)) :=
    fun s => (Set.toFinite s).isClosed_biUnion fun i _ =>
      ((isCompact_closedBall 0 (1 / 4)).image_of_continuousOn
        ((X.homeo.continuous.comp_continuousOn (S.continuousOn_disc i)).mono
          (closedBall_subset_closedBall (by norm_num)))).isClosed
  obtain ⟨β, hβ0, hβ1, hβ⟩ :=
    exists_continuous_zero_one_of_isClosed (hA {c, d}ᶜ) (hA {c, d}) (by
      refine Set.disjoint_left.2 fun x hx hx' => ?_
      obtain ⟨i, hi, z, hz, rfl⟩ := mem_iUnion₂.1 hx
      obtain ⟨i', hi', z', hz', e⟩ := mem_iUnion₂.1 hx'
      have hb : closedBall (0 : ℂ) (1 / 4) ⊆ closedBall 0 1 :=
        closedBall_subset_closedBall (by norm_num)
      obtain ⟨rfl, -⟩ := (X.disc_eq_iff (hb hz') (hb hz)).1 e
      exact hi hi')
  set η : ℝ → ℝ := fun t => (shiftIso (1 - 3 * δ / 4) hsh).symm (footShift t) with hη
  have hηeq : ∀ t, topShift δ (η t) = footShift t := fun t =>
    (shiftIso (1 - 3 * δ / 4) hsh).apply_symm_apply _
  have hη_le : ∀ {t : ℝ}, t ≤ 1 / 16 → η t = t := fun {t} ht => by
    apply (strictMono_topShift hδ).injective
    rw [hηeq, footShift_of_le ht, topShift_of_le hδ (by linarith)]
  have hη1 : η 1 = 1 := by
    apply (strictMono_topShift hδ).injective
    rw [hηeq, footShift_of_ge (by norm_num), topShift_one hδ]
    norm_num
  have hηmono : StrictMono η :=
    (shiftIso (1 - 3 * δ / 4) hsh).symm.strictMono.comp (strictMono_shiftUp (by norm_num))
  have hηc : Continuous η :=
    (contDiff_shiftIso_symm hsh).continuous.comp contDiff_shiftUp.continuous
  set hgt : X.surface.carrier → ℝ → ℝ := fun x t => (1 - β x) * t + β x * η t with hhgt
  have hgtc : Continuous fun p : X.surface.carrier × ℝ => hgt p.1 p.2 :=
    ((continuous_const.sub (β.continuous.comp continuous_fst)).mul continuous_snd).add
      ((β.continuous.comp continuous_fst).mul (hηc.comp continuous_snd))
  have hgtmono : ∀ x, StrictMono (hgt x) := fun x s t hst => by
    obtain ⟨h0, h1⟩ := hβ x
    rcases h1.lt_or_eq with h1 | h1
    · have h2 : (1 - β x) * s < (1 - β x) * t := mul_lt_mul_of_pos_left hst (sub_pos.2 h1)
      have h3 : β x * η s ≤ β x * η t := mul_le_mul_of_nonneg_left (hηmono.monotone hst.le) h0
      simp only [hhgt]
      linarith
    · simpa [hhgt, h1] using hηmono hst
  have hgt0 : ∀ x, hgt x 0 = 0 := fun x => by simp [hhgt, hη_le (show (0 : ℝ) ≤ 1 / 16 by norm_num)]
  have hgt1 : ∀ x, hgt x 1 = 1 := fun x => by simp [hhgt, hη1]
  have hgtmem : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, hgt x t ∈ Icc (0 : ℝ) 1 := fun x t ht =>
    ⟨(hgt0 x).symm.trans_le ((hgtmono x).monotone ht.1),
      ((hgtmono x).monotone ht.2).trans_eq (hgt1 x)⟩
  set Q : X.surface.carrier × ℝ → Z.carrier := fun p => Q₀ (p.1, hgt p.1 p.2)
  have hQoff : ∀ i, i ≠ c → i ≠ d → ∀ z ∈ ball (0 : ℂ) (1 / 4), ∀ t,
      Q (X.disc i z, t) = Q₀ (X.disc i z, t) := fun i hic hid z hz t => by
    have : β (X.disc i z) = 0 := hβ0 (mem_iUnion₂.2 ⟨i, by simp [hic, hid], z,
      ball_subset_closedBall hz, rfl⟩)
    simp [Q, hhgt, this]
  have hkeepne : ∀ j, j ≠ c₁ → j ≠ d₁ → G₁.keep j ≠ c ∧ G₁.keep j ≠ d := fun j hjc hjd =>
    ⟨fun h => hjc (G₁.injective_keep (h.trans hc.symm)),
      fun h => hjd (G₁.injective_keep (h.trans hd.symm))⟩
  have hab : ∀ i, i = a ∨ i = b → i ∉ range G₁.keep := fun i hi => by
    rw [G₁.range_keep]
    rcases hi with rfl | rfl <;> simp
  have hf₁ : ∀ i, i = a ∨ i = b → ∀ z ∈ ball (0 : ℂ) (1 / 4), ∀ t ∈ Icc (0 : ℝ) 1,
      Q (X.disc i z, t) = j₁ (q₁ (X.disc i z, t)) := fun i hi z hz t ht => by
    rw [hQoff i (fun h => hab i hi ⟨c₁, hc.trans h.symm⟩)
      (fun h => hab i hi ⟨d₁, hd.trans h.symm⟩) z hz]
    exact hQ₀fix i z hz t ht (Or.inr (hab i hi))
  have hf₂ : ∀ k, ∀ z ∈ ball (0 : ℂ) (1 / 4), ∀ t ∈ Icc (0 : ℝ) 1,
      Q (X.disc (G₁.keep (G₁₂.keep k)) z, t) =
        compositeLine G₁ X X₁ j₁ j₂ q₁ q₂ (G₁₂.keep k) (z, topShift δ t) := fun k z hz t ht => by
    obtain ⟨h1, h2⟩ := keep_ne_glued G₁₂ k
    obtain ⟨h3, h4⟩ := hkeepne _ h1 h2
    rw [hQoff _ h3 h4 z hz]
    exact hQ₀keep _ z hz t ht
  have hf₃ : ∀ j, j = c₁ ∨ j = d₁ → ∀ z ∈ ball (0 : ℂ) (1 / 4), ∀ t ∈ Icc (0 : ℝ) 1,
      Q (X.disc (G₁.keep j) z, t) =
        compositeLine G₁ X X₁ j₁ j₂ q₁ q₂ j (z, footShift t) := fun j hj z hz t ht => by
    have : β (X.disc (G₁.keep j) z) = 1 := hβ1 (mem_iUnion₂.2 ⟨_, by
      rcases hj with rfl | rfl <;> simp [hc, hd], z, ball_subset_closedBall hz, rfl⟩)
    have e : hgt (X.disc (G₁.keep j) z) t = η t := by simp [hhgt, this]
    show Q₀ (_, hgt _ t) = _
    rw [e, hQ₀keep j z hz _ (e ▸ hgtmem _ t ht), hηeq]
  -- regularity over the marked points
  have hline : ∀ i, ∀ w ∈ ball (0 : ℂ) (1 / 4) ×ˢ Ioo (0 : ℝ) 1,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) ∞ (discCoord X i Q) w := by
    rintro i ⟨z, t⟩ ⟨hz, ht⟩
    have hev : ∀ᶠ w : ℂ × ℝ in 𝓝 (z, t), w.1 ∈ ball (0 : ℂ) (1 / 4) ∧ w.2 ∈ Icc (0 : ℝ) 1 :=
      eventually_of_mem ((isOpen_ball.prod isOpen_Ioo).mem_nhds ⟨hz, ht⟩)
        fun w hw => ⟨hw.1, Ioo_subset_Icc_self hw.2⟩
    by_cases hi : i ∈ range G₁.keep
    · obtain ⟨j, rfl⟩ := hi
      by_cases hj : j = c₁ ∨ j = d₁
      · refine isLocalDiffeomorphAt_comp_heightDiffeo (p := (z, t)) (l := 1 / 16) (w := 1 / 8)
          (by norm_num) (regular_compositeLine hg hq₁ hq₂ j ⟨hz, ?_, ?_⟩) ?_
        · exact ht.1.trans_le (le_shiftUp t).1
        · linarith [(le_shiftUp (l := 1 / 16) (w := 1 / 8) t).2, ht.2]
        · exact hev.mono fun w hw => hf₃ j hj _ hw.1 _ hw.2
      · obtain ⟨k, rfl⟩ : j ∈ range G₁₂.keep := by
          rw [G₁₂.range_keep]
          simpa using hj
        refine isLocalDiffeomorphAt_comp_heightDiffeo (p := (z, t)) (l := 1 - 3 * δ / 4)
          (w := δ / 2) hsh (regular_compositeLine hg hq₁ hq₂ (G₁₂.keep k) ⟨hz, ?_, ?_⟩) ?_
        · exact ht.1.trans_le (le_shiftUp t).1
        · linarith [(le_shiftUp (l := 1 - 3 * δ / 4) (w := δ / 2) t).2, ht.2]
        · exact hev.mono fun w hw => hf₂ k _ hw.1 _ hw.2
    · have hi' : i = a ∨ i = b := by
        rw [G₁.range_keep] at hi
        simpa only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_not] using hi
      refine isLocalDiffeomorphAt_congr_of_eventuallyEq
        (IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) Z.carrier
          (hq₁.regular_disc i (p := (z, t)) ⟨hz, ht⟩)
          (hg.isLocalDiffeomorphAt_left _ fun h => ?_))
        (hev.mono fun w hw => (hf₁ i hi' _ hw.1 _ hw.2).symm)
      obtain ⟨y, hy⟩ := (mem_image_collar_zero_iff _ _).1 h
      exact hq₁.disc_notMem_range_outEnd (ball_subset_ball (by norm_num) hz)
        (Ioo_subset_Icc_self ht) (Or.inl ht.2) ⟨y, hy.symm⟩
  have hrefl : ∀ {z : ℂ}, z ∈ ball (0 : ℂ) (1 / 4) →
      seamReflection z ∈ ball (0 : ℂ) (1 / 4) := fun hz => by
    simpa [norm_seamReflection] using hz
  have harc₂ : ∀ w ∈ arcNhd, arcMap X c d Q w = j₂ (arcMap X₁ c₁ d₁ q₂ w) := by
    rintro ⟨z, u⟩ ⟨hz, hu⟩
    simp only [arcMap]
    split_ifs with h
    · have e := hf₃ c₁ (Or.inl rfl) z hz u ⟨by linarith [hu.1], h⟩
      rw [hc, footShift_of_ge hu.1.le,
        compositeLine_of_gt _ (p := (z, u + 1)) (show 1 < u + 1 by linarith [hu.1])] at e
      rw [e]
      simp
    · have e := hf₃ d₁ (Or.inr rfl) _ (hrefl hz) (2 - u)
        ⟨by linarith [hu.2], by linarith [not_le.1 h]⟩
      rw [hd, footShift_of_ge (by linarith [hu.2]),
        compositeLine_of_gt _ (p := (seamReflection z, 2 - u + 1))
          (show 1 < 2 - u + 1 by linarith [hu.2])] at e
      rw [e]
      simp
  refine ⟨Q, δ, hδ, hδ2, ?_, hf₁, hf₂, hf₃⟩
  constructor
  · -- continuity
    exact ((continuous_absorb hδ hg.continuous_left (hg.continuous_right.comp_continuousOn
      hq₂.continuousOn) hseam).comp_continuousOn hq₁.continuousOn).comp
        (continuous_fst.prodMk hgtc).continuousOn fun p hp => ⟨trivial, hgtmem p.1 p.2 hp.2⟩
  · -- onto
    intro w _
    obtain ⟨v, rfl⟩ := surjective_absorb (δ := δ) hδ hseam (fun z => by
      rcases (hg.range_union ▸ mem_univ z : z ∈ range j₁ ∪ range j₂) with h | ⟨v, rfl⟩
      · exact Or.inl h
      · obtain ⟨⟨y, s⟩, ⟨-, hs⟩, rfl⟩ := hq₂.surjOn (mem_univ v)
        exact Or.inr ⟨y, s, hs, rfl⟩) w
    obtain ⟨⟨x, s⟩, ⟨-, hs⟩, rfl⟩ := hq₁.surjOn (mem_univ v)
    obtain ⟨t, ht, hts⟩ := intermediate_value_Icc zero_le_one
      (hgtc.comp (continuous_const.prodMk continuous_id)).continuousOn
      (show s ∈ Icc (hgt x 0) (hgt x 1) by rwa [hgt0, hgt1])
    exact ⟨(x, t), ⟨trivial, ht⟩, congrArg (fun s => Q₀ (x, s)) hts⟩
  · -- identifications
    rintro ⟨x, t⟩ ⟨-, ht⟩ ⟨x', t'⟩ ⟨-, ht'⟩
    have hm₁ : (x, hgt x t) ∈ (univ : Set X.surface.carrier) ×ˢ Icc (0 : ℝ) 1 :=
      ⟨trivial, hgtmem x t ht⟩
    have hm₂ : (x', hgt x' t') ∈ (univ : Set X.surface.carrier) ×ˢ Icc (0 : ℝ) 1 :=
      ⟨trivial, hgtmem x' t' ht'⟩
    have hone : ∀ {x : X.surface.carrier} {t : ℝ}, hgt x t = 1 ↔ t = 1 := fun {x t} =>
      ⟨fun h => (hgtmono x).injective (h.trans (hgt1 x).symm), fun h => h ▸ hgt1 x⟩
    have htop : ∀ (i : S₁.index) (z : ℂ), z ∈ closedBall (0 : ℂ) 1 →
        (q₁ (x, hgt x t) = B₁.outEnd (X₁.disc i z) → x = X.disc (G₁.keep i) z ∧ t = 1) ∧
        (q₁ (x', hgt x' t') = B₁.outEnd (X₁.disc i z) →
          x' = X.disc (G₁.keep i) z ∧ t' = 1) := fun i z hz =>
      ⟨fun h => (Prod.ext_iff.1 (hq₁.eq_top_disc hm₁ hz h)).imp_right hone.1,
        fun h => (Prod.ext_iff.1 (hq₁.eq_top_disc hm₂ hz h)).imp_right hone.1⟩
    refine (absorb_eq_iff (δ := δ) hδ hg.injective_left
      (fun y v hv ⟨u, hu⟩ => by
        obtain ⟨y', -, h⟩ := (hg.eq_iff u _).1 hu
        exact hq₂.notMem_range_inEnd (p := (y, v)) hv ⟨y', h.symm⟩)
      (fun y v hv y' v' hv' h => by
        rcases (hq₂.eq_iff _ ⟨trivial, hv.1.le, hv.2⟩ _ ⟨trivial, hv'.1.le, hv'.2⟩).1
          (hg.injective_right h) with h | ⟨h, h', -⟩
        exacts [Or.inl h, Or.inr ⟨h, h'⟩])
      _ _).trans ?_
    rw [hq₁.eq_iff _ hm₁ _ hm₂]
    have hsr : ∀ z : ℂ, z ∈ closedBall (0 : ℂ) 1 → seamReflection z ∈ closedBall (0 : ℂ) 1 :=
      fun z hz => by simpa [norm_seamReflection] using hz
    constructor
    · rintro ((h | ⟨h, h', hcap⟩) | ⟨y, y', hy, hy', h⟩)
      · obtain ⟨rfl, h⟩ := Prod.ext_iff.1 h
        exact Or.inl (Prod.ext rfl ((hgtmono x).injective h))
      · exact Or.inr ⟨hone.1 h, hone.1 h', Or.inl hcap⟩
      · rcases (hq₂.eq_iff _ ⟨trivial, zero_le_one, le_rfl⟩ _ ⟨trivial, zero_le_one, le_rfl⟩).1
          (hg.injective_right h) with h | ⟨-, -, hcap⟩
        · obtain rfl : y = y' := (Prod.ext_iff.1 h).1
          rcases (hq₁.eq_iff _ hm₁ _ hm₂).1 (hy.trans hy'.symm) with h | ⟨h, h', hcap⟩
          · obtain ⟨rfl, h⟩ := Prod.ext_iff.1 h
            exact Or.inl (Prod.ext rfl ((hgtmono x).injective h))
          · exact Or.inr ⟨hone.1 h, hone.1 h', Or.inl hcap⟩
        · rcases hcap with ⟨z, hz, rfl, rfl⟩ | ⟨z, hz, rfl, rfl⟩
          · obtain ⟨rfl, e⟩ := (htop c₁ z hz).1 hy
            obtain ⟨rfl, e'⟩ := (htop d₁ _ (hsr z hz)).2 hy'
            exact Or.inr ⟨e, e', Or.inr (Or.inl ⟨z, hz, by rw [hc], by rw [hd]⟩)⟩
          · obtain ⟨rfl, e'⟩ := (htop c₁ z hz).2 hy'
            obtain ⟨rfl, e⟩ := (htop d₁ _ (hsr z hz)).1 hy
            exact Or.inr ⟨e, e', Or.inr (Or.inr ⟨z, hz, by rw [hc], by rw [hd]⟩)⟩
    · rintro (h | ⟨h, h', hcap | hcap⟩)
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
        exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr ⟨hone.2 h, hone.2 h', hcap⟩)
      · have key : ∀ z, z ∈ closedBall (0 : ℂ) 1 →
            q₁ (X.disc c z, 1) = B₁.outEnd (X₁.disc c₁ z) ∧
              q₁ (X.disc d (seamReflection z), 1) = B₁.outEnd (X₁.disc d₁ (seamReflection z)) :=
          fun z hz => ⟨hc ▸ hq₁.top_disc c₁ z hz, hd ▸ hq₁.top_disc d₁ _ (hsr z hz)⟩
        have hcap₂ : ∀ z, z ∈ closedBall (0 : ℂ) 1 →
            q₂ (X₁.disc c₁ z, 1) = q₂ (X₁.disc d₁ (seamReflection z), 1) := fun z hz =>
          (hq₂.eq_iff _ ⟨trivial, zero_le_one, le_rfl⟩ _ ⟨trivial, zero_le_one, le_rfl⟩).2
            (Or.inr ⟨rfl, rfl, Or.inl ⟨z, hz, rfl, rfl⟩⟩)
        rw [hone.2 h, hone.2 h']
        rcases hcap with ⟨z, hz, hx, hx'⟩ | ⟨z, hz, hx', hx⟩ <;> subst hx hx'
        · exact Or.inr ⟨_, _, (key z hz).1, (key z hz).2, congrArg j₂ (hcap₂ z hz)⟩
        · exact Or.inr ⟨_, _, (key z hz).2, (key z hz).1, congrArg j₂ (hcap₂ z hz).symm⟩
  · -- bottom
    intro x
    show absorb B₁ j₁ p δ (q₁ (x, hgt x 0)) = _
    rw [hgt0, hq₁.bottom, absorb_of_notMem hδ fun ⟨v, _, e⟩ =>
      Set.disjoint_left.1 B₁.disjoint_range ⟨_, rfl⟩ ⟨v, e⟩]
    exact hg.apply_inEnd x
  · rw [image_comp, G₁.image_body, G₁₂.image_body]
  · intro x hx
    have hx₁ : G₁.toFun x ∈ S₁.body := by
      rw [← G₁.image_body]
      exact mem_image_of_mem _ hx
    show absorb B₁ j₁ p δ (q₁ (X.homeo x, hgt _ 1)) = _
    rw [hgt1, hq₁.top_body x hx, absorb_outEnd hδ]
    show j₂ (q₂ _) = _
    rw [hq₂.top_body _ hx₁]
    exact hg.apply_outEnd _
  · intro k z hz
    show absorb B₁ j₁ p δ (q₁ (X.disc (G₁.keep (G₁₂.keep k)) z, hgt _ 1)) = _
    rw [hgt1, hq₁.top_disc _ z hz, absorb_outEnd hδ]
    show j₂ (q₂ _) = _
    rw [hq₂.top_disc k z hz]
    exact hg.apply_outEnd _
  · -- incoming collar
    obtain ⟨ε, hε, hin⟩ := hq₁.eq_inCollar
    obtain ⟨ε', hε', hin'⟩ := hg.exists_inCollar
    refine ⟨min (min ε ε') (1 / 16), lt_min (lt_min hε hε') (by norm_num), fun i z hz t ht => ?_⟩
    obtain ⟨⟨ht1, ht2⟩, ht3⟩ : (t < ε ∧ t < ε') ∧ t < 1 / 16 := by
      simpa [lt_min_iff] using ht.2
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, by linarith⟩
    have e : hgt (X.disc i z) t = t := by
      simp only [hhgt, hη_le ht3.le]
      ring
    show Q₀ (_, hgt _ t) = _
    rw [e, hQ₀fix i z hz t ht' (Or.inl (by linarith)), hin i z hz t ⟨ht.1, ht1⟩]
    refine hin' (halfLineMk t, X.disc i z) ?_
    show halfLineCoord (halfLineMk t) < ε'
    rwa [halfLineCoord_mk_of_nonneg ht.1]
  · -- outgoing collar
    obtain ⟨ε, hε, hout⟩ := hq₂.eq_outCollar
    obtain ⟨ε', hε', hout'⟩ := hg.exists_outCollar
    refine ⟨min (min ε ε') (δ / 4), lt_min (lt_min hε hε') (by positivity), fun k z hz t ht => ?_⟩
    obtain ⟨⟨ht1, ht2⟩, ht3⟩ : (t < ε ∧ t < ε') ∧ t < δ / 4 := by
      simpa [lt_min_iff] using ht.2
    show Q (X.disc (G₁.keep (G₁₂.keep k)) z, 1 - t) = _
    rw [hf₂ k z hz (1 - t) ⟨by linarith, by linarith [ht.1]⟩, topShift_of_ge hδ (by linarith),
      compositeLine_of_gt _ (p := (z, 1 - t + 1)) (show 1 < 1 - t + 1 by linarith)]
    simp only [add_sub_cancel_right]
    rw [hout k z hz t ⟨ht.1, ht1⟩]
    refine hout' (halfLineMk t, Y.disc k z) ?_
    show halfLineCoord (halfLineMk t) < ε'
    rwa [halfLineCoord_mk_of_nonneg ht.1]
  · exact hline
  · -- the first arc
    rintro ⟨z, u⟩ hw
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq
      (IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) Z.carrier (hq₁.regular_arc (z, u) hw)
        (hg.isLocalDiffeomorphAt_left _ fun h => ?_)) ?_
    · obtain ⟨y, hy⟩ := (mem_image_collar_zero_iff _ _).1 h
      obtain ⟨hz, hu⟩ := hw
      simp only [arcMap] at hy
      split_ifs at hy with h1
      · exact hq₁.disc_notMem_range_outEnd (ball_subset_ball (by norm_num) hz) ⟨hu.1.le, h1⟩
          (Or.inr (hab a (Or.inl rfl))) ⟨y, hy.symm⟩
      · exact hq₁.disc_notMem_range_outEnd (ball_subset_ball (by norm_num) (hrefl hz))
          ⟨by linarith [hu.2], by linarith [not_le.1 h1]⟩
          (Or.inr (hab b (Or.inr rfl))) ⟨y, hy.symm⟩
    · filter_upwards [(isOpen_ball.prod isOpen_Ioo).mem_nhds hw] with w hw'
      obtain ⟨hz, hu⟩ := hw'
      simp only [Function.comp_apply, arcMap]
      split_ifs with h1
      · exact (hf₁ a (Or.inl rfl) _ hz _ ⟨hu.1.le, h1⟩).symm
      · exact (hf₁ b (Or.inr rfl) _ (hrefl hz) _
          ⟨by linarith [hu.2], by linarith [not_le.1 h1]⟩).symm
  · -- the second arc
    rintro ⟨z, u⟩ ⟨hz, hu⟩
    rcases lt_trichotomy u 1 with h1 | rfl | h1
    · refine isLocalDiffeomorphAt_congr_of_eventuallyEq
        (hline c (z, u) ⟨hz, hu.1, h1⟩) ?_
      filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds
        (show (z, u).2 < (1 : ℝ) from h1)] with w hw
      exact (if_pos (le_of_lt hw)).symm
    · have hmem : (z, (1 : ℝ)) ∈ arcNhd := ⟨hz, by norm_num, by norm_num⟩
      refine isLocalDiffeomorphAt_congr_of_eventuallyEq
        (IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) Z.carrier (hq₂.regular_arc (z, 1) ⟨hz, hu⟩)
          (hg.isLocalDiffeomorphAt_right _ fun h => ?_))
        (eventually_of_mem (isOpen_arcNhd.mem_nhds hmem) fun w hw => (harc₂ w hw).symm)
      obtain ⟨y, hy⟩ := (mem_image_collar_zero_iff _ _).1 h
      simp only [arcMap, le_refl, if_true] at hy
      exact hq₂.notMem_range_inEnd (p := (X₁.disc c₁ z, 1)) ⟨one_pos, le_rfl⟩ ⟨y, hy.symm⟩
    · refine isLocalDiffeomorphAt_congr_of_eventuallyEq
        (IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) Z.carrier (arcTurn.isLocalDiffeomorph (z, u))
          (hline d (seamReflection z, 2 - u) ⟨hrefl hz, by linarith [hu.2], by linarith⟩)) ?_
      filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds
        (show (1 : ℝ) < (z, u).2 from h1)] with w hw
      exact (if_neg (not_le.2 hw)).symm

end BordismPresentation.ModularFunctor

end
