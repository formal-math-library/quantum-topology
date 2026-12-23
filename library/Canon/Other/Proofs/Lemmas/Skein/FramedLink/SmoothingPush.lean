import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SmoothingPoint

/-!
# The crossing pushed onto a smoothing

Without its middle points the crossing is four arms. Each arm is pushed onto the half of an arc of
a smoothing that leaves the cube where the arm does, the sum of the two horizontal coordinates
staying as it is; the middles of the arcs are missed. Away from the middle of the cube nothing
moves.

## Main definitions

* `Canon.Skein.smoothingTurn`, `Canon.Skein.smoothingPush`, `Canon.Skein.smoothingMiddle`
-/

noncomputable section

open Set Filter Topology

namespace Canon.Skein

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The model of the `B`-smoothing (`β = true`) or of the `A`-smoothing. -/
def smoothingModelOf (β : Bool) : Set E := if β then smoothingModelB else smoothingModelA

/-- The mirror that takes the `A`-smoothing to the smoothing `β`. -/
def smoothingTurn (β : Bool) : E ≃L[ℝ] E := if β then mirror else .refl ℝ E

lemma smoothingTurn_smoothingTurn (β : Bool) (u : E) :
    smoothingTurn β (smoothingTurn β u) = u := by
  cases β <;> ext i <;> fin_cases i <;> simp [smoothingTurn]

/-- The sign with which the mirror changes the second coordinate. -/
def smoothingFlip (β : Bool) : ℝ := if β then -1 else 1

@[simp] lemma smoothingTurn_zero (β : Bool) (u : E) : smoothingTurn β u 0 = u 0 := by
  cases β <;> simp [smoothingTurn]

@[simp] lemma smoothingTurn_one (β : Bool) (u : E) :
    smoothingTurn β u 1 = smoothingFlip β * u 1 := by
  cases β <;> simp [smoothingTurn, smoothingFlip]

@[simp] lemma smoothingTurn_two (β : Bool) (u : E) : smoothingTurn β u 2 = u 2 := by
  cases β <;> simp [smoothingTurn]

lemma smoothingTurn_preimage_modelBox (β : Bool) : smoothingTurn β ⁻¹' modelBox = modelBox := by
  cases β
  exacts [rfl, mirror_preimage_modelBox]

lemma smoothingTurn_preimage_crossingModel (β : Bool) :
    smoothingTurn β ⁻¹' crossingModel = crossingModel := by
  cases β
  exacts [rfl, mirror_preimage_crossingModel]

lemma smoothingTurn_preimage_smoothingModelOf (β : Bool) :
    smoothingTurn β ⁻¹' smoothingModelOf β = smoothingModelA := by
  cases β
  exacts [rfl, mirror_preimage_smoothingModelB]

/-- The arc of the smoothing `β` on the side `σ`, by the sum of its turned coordinates. -/
def smoothingStrand (β : Bool) (σ w : ℝ) : E := smoothingTurn β (smoothingPoint σ w)

/-- The middle of the arc of the smoothing `β` on the side `σ`. -/
def smoothingMiddle (β : Bool) (σ : ℝ) : E := smoothingStrand β σ 0

lemma continuous_smoothingStrand (β : Bool) (σ : ℝ) : Continuous (smoothingStrand β σ) :=
  (smoothingTurn β).continuous.comp (contDiff_smoothingPoint σ).continuous

/-- The side of the arc onto which a point is pushed. -/
def smoothingSide (β : Bool) (u : E) : ℝ := if 0 < u 0 - smoothingFlip β * u 1 then 1 else -1

lemma smoothingSide_eq (β : Bool) (u : E) : smoothingSide β u = 1 ∨ smoothingSide β u = -1 := by
  unfold smoothingSide
  split_ifs
  exacts [.inl rfl, .inr rfl]

/-- The push of the crossing onto the smoothing `β`. -/
def smoothingPush (β : Bool) (u : E) : E :=
  smoothingStrand β (smoothingSide β u) (u 0 + smoothingFlip β * u 1)

lemma smoothingStrand_inj {β : Bool} {σ τ w v : ℝ} (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1)
    (h : smoothingStrand β σ w = smoothingStrand β τ v) : σ = τ ∧ w = v := by
  have h' := (smoothingTurn β).injective h
  obtain rfl : σ = τ := by
    by_contra hne
    refine smoothingPoint_ne hσ w v ?_
    rwa [show -σ = τ by rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;> simp at hne ⊢]
  exact ⟨rfl, smoothingPoint_injective σ h'⟩

lemma smoothingStrand_mem {β : Bool} {σ w : ℝ} (hσ : σ = 1 ∨ σ = -1) (hw : |w| < 1) :
    smoothingStrand β σ w ∈ smoothingModelOf β ∩ modelBox := by
  show smoothingTurn β _ ∈ _
  have hu : (w + 1) / 2 ∈ Ioo (0 : ℝ) 1 := by
    constructor <;> linarith [(abs_lt.1 hw).1, (abs_lt.1 hw).2]
  have h : smoothingPoint σ w ∈ smoothingModelA ∩ modelBox :=
    smoothingModelA_inter_modelBox.symm.subset (by
      rcases hσ with rfl | rfl
      exacts [.inr (mem_image_of_mem _ hu), .inl (mem_image_of_mem _ hu)])
  exact ⟨(smoothingTurn_preimage_smoothingModelOf β).symm.subset h.1,
    (smoothingTurn_preimage_modelBox β).symm.subset h.2⟩

lemma exists_smoothingStrand_eq {β : Bool} {u : E} (hu : u ∈ smoothingModelOf β ∩ modelBox) :
    ∃ σ w, (σ = 1 ∨ σ = -1) ∧ |w| < 1 ∧ smoothingStrand β σ w = u := by
  have h : smoothingTurn β u ∈ smoothingModelA ∩ modelBox :=
    ⟨(smoothingTurn_preimage_smoothingModelOf β).subset
        (show smoothingTurn β u ∈ smoothingTurn β ⁻¹' smoothingModelOf β by
          simpa [smoothingTurn_smoothingTurn] using hu.1),
      (smoothingTurn_preimage_modelBox β).symm.subset hu.2⟩
  have key : ∀ σ t, (σ = 1 ∨ σ = -1) → t ∈ Ioo (0 : ℝ) 1 → smoothingArc σ t = smoothingTurn β u →
      ∃ σ w, (σ = 1 ∨ σ = -1) ∧ |w| < 1 ∧ smoothingStrand β σ w = u := fun σ t hσ ht e =>
    ⟨σ, 2 * t - 1, hσ, abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩, by
      rw [smoothingStrand, smoothingPoint, show (2 * t - 1 + 1) / 2 = t by ring, e,
        smoothingTurn_smoothingTurn]⟩
  rcases smoothingModelA_inter_modelBox.subset h with ⟨t, ht, e⟩ | ⟨t, ht, e⟩
  exacts [key _ t (.inr rfl) ht e, key _ t (.inl rfl) ht e]

lemma smoothingMiddle_mem_modelBox (β : Bool) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    smoothingMiddle β σ ∈ modelBox :=
  (smoothingStrand_mem hσ (by simp)).2

/-- The middle points of the crossing are those seen over the origin. -/
lemma crossing_cases {u : E} (hu : u ∈ crossingModel) (hne : u 0 ≠ 0 ∨ u 1 ≠ 0) :
    (u 1 = 0 ∧ u 2 = bend (u 0 ^ 2) ∧ u 0 ≠ 0) ∨ (u 0 = 0 ∧ u 2 = 0 ∧ u 1 ≠ 0) := by
  rcases hu with ⟨h1, h2⟩ | ⟨h0, h2⟩
  · exact .inl ⟨h1, h2, hne.resolve_right (not_not.2 h1)⟩
  · exact .inr ⟨h0, h2, hne.resolve_left (not_not.2 h0)⟩

lemma smoothingFlip_mul_self (β : Bool) : smoothingFlip β * smoothingFlip β = 1 := by
  cases β <;> simp [smoothingFlip]

@[simp] lemma abs_smoothingFlip (β : Bool) : |smoothingFlip β| = 1 := by
  cases β <;> simp [smoothingFlip]

lemma abs_smoothingFlip_mul (β : Bool) (x : ℝ) : |smoothingFlip β * x| = |x| := by
  simp [abs_mul]

lemma smoothingFlip_sub_ne {β : Bool} {u : E} (hu : u ∈ crossingModel)
    (hne : u 0 ≠ 0 ∨ u 1 ≠ 0) :
    u 0 - smoothingFlip β * u 1 ≠ 0 ∧ u 0 + smoothingFlip β * u 1 ≠ 0 := by
  rcases crossing_cases hu hne with ⟨h, -, hn⟩ | ⟨h, -, hn⟩ <;>
    cases β <;> simp [h, hn, smoothingFlip]

/-- The push stays in the cube. -/
lemma smoothingPush_mem {β : Bool} {u : E} (hu : u ∈ crossingModel ∩ modelBox)
    (hne : u 0 ≠ 0 ∨ u 1 ≠ 0) : smoothingPush β u ∈ smoothingModelOf β ∩ modelBox := by
  refine smoothingStrand_mem (smoothingSide_eq β u) ?_
  rcases crossing_cases hu.1 hne with ⟨h, -, -⟩ | ⟨h, -, -⟩
  · simpa [h] using hu.2 0
  · simpa [h, abs_smoothingFlip_mul] using hu.2 1

/-- The middles of the arcs are missed. -/
lemma smoothingPush_ne_middle {β : Bool} {u : E} (hu : u ∈ crossingModel)
    (hne : u 0 ≠ 0 ∨ u 1 ≠ 0) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    smoothingPush β u ≠ smoothingMiddle β σ := fun e =>
  (smoothingFlip_sub_ne hu hne).2 (smoothingStrand_inj (smoothingSide_eq β u) hσ e).2

/-- The push is injective on the arms. -/
lemma smoothingPush_injOn {β : Bool} {u v : E} (hu : u ∈ crossingModel)
    (hu' : u 0 ≠ 0 ∨ u 1 ≠ 0) (hv : v ∈ crossingModel) (hv' : v 0 ≠ 0 ∨ v 1 ≠ 0)
    (h : smoothingPush β u = smoothingPush β v) : u = v := by
  obtain ⟨hσ, hw⟩ := smoothingStrand_inj (smoothingSide_eq β u) (smoothingSide_eq β v) h
  have hside : (0 < u 0 - smoothingFlip β * u 1) ↔ (0 < v 0 - smoothingFlip β * v 1) := by
    unfold smoothingSide at hσ
    by_cases h1 : 0 < u 0 - smoothingFlip β * u 1 <;>
      by_cases h2 : 0 < v 0 - smoothingFlip β * v 1 <;> simp [h1, h2] at hσ ⊢
    all_goals norm_num at hσ
  rcases crossing_cases hu hu' with ⟨a, a', an⟩ | ⟨a, a', an⟩ <;>
    rcases crossing_cases hv hv' with ⟨b, b', bn⟩ | ⟨b, b', bn⟩ <;>
    simp [a, b] at hw hside
  · ext i
    fin_cases i
    exacts [hw, a.trans b.symm, by simpa [a', b'] using congrArg (fun x => bend (x ^ 2)) hw]
  · exfalso
    rcases lt_or_gt_of_ne an with h' | h' <;> rw [hw] at h' <;>
      cases β <;> simp [smoothingFlip, hw] at h' hside <;>
      first | exact lt_asymm h' (hside.1 h') | exact lt_asymm h' (hside.2 h')
  · exfalso
    rcases lt_or_gt_of_ne bn with h' | h' <;> rw [← hw] at h' <;>
      cases β <;> simp [smoothingFlip, ← hw] at h' hside <;>
      first | exact lt_asymm h' (hside.1 h') | exact lt_asymm h' (hside.2 h')
  · ext i
    fin_cases i
    exacts [a.trans b.symm, by cases β <;> simpa [smoothingFlip] using hw, a'.trans b'.symm]

/-- A point of the smoothing other than a middle is the push of a point of an arm. -/
lemma exists_smoothingPush_eq {β : Bool} {σ w : ℝ} (hσ : σ = 1 ∨ σ = -1) (hw : |w| < 1)
    (h0 : w ≠ 0) :
    ∃ u ∈ crossingModel ∩ modelBox, (u 0 ≠ 0 ∨ u 1 ≠ 0) ∧
      smoothingPush β u = smoothingStrand β σ w := by
  have hbox : ∀ x y z : ℝ, |x| < 1 → |y| < 1 → |z| < 1 → modelPoint x y z ∈ modelBox :=
    fun x y z hx hy hz => modelPoint_mem_modelBox.2 ⟨hx, hy, hz⟩
  have hsq := smoothingFlip_mul_self β
  by_cases hp : 0 < σ * w
  · refine ⟨modelPoint w 0 (bend (w ^ 2)), ⟨.inl ⟨rfl, rfl⟩, hbox _ _ _ hw (by simp) ?_⟩,
      .inl h0, ?_⟩
    · rw [abs_of_nonneg (bend_nonneg _)]; linarith [bend_le (w ^ 2)]
    · have : smoothingSide β (modelPoint w 0 (bend (w ^ 2))) = σ := by
        rcases hσ with rfl | rfl <;> simp [smoothingSide] <;> intros <;> linarith
      simp [smoothingPush, this]
  · refine ⟨modelPoint 0 (smoothingFlip β * w) 0, ⟨.inr ⟨rfl, rfl⟩, hbox _ _ _ (by simp)
      (by rwa [abs_smoothingFlip_mul]) (by simp)⟩,
      .inr (by cases β <;> simpa [smoothingFlip] using h0), ?_⟩
    have hlt : σ * w < 0 := lt_of_le_of_ne (not_lt.1 hp)
      (mul_ne_zero (by rcases hσ with rfl | rfl <;> norm_num) h0)
    have : smoothingSide β (modelPoint 0 (smoothingFlip β * w) 0) = σ := by
      rcases hσ with rfl | rfl <;> simp [smoothingSide, ← mul_assoc, hsq] <;> intros <;> linarith
    simp [smoothingPush, this, ← mul_assoc, hsq]

/-- Away from the middle of the cube the push moves nothing. -/
lemma smoothingPush_eq_self {β : Bool} {u : E} (hu : u ∈ crossingModel)
    (h : 1 / 2 ≤ |u 0| ∨ 1 / 2 ≤ |u 1|) : smoothingPush β u = u := by
  have hne : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
    rcases h with h | h
    exacts [.inl fun e => by simp [e] at h; linarith, .inr fun e => by simp [e] at h; linarith]
  rcases crossing_cases hu hne with ⟨h1, h2, hn⟩ | ⟨h0, h2, hn⟩
  · have hb : 1 / 2 ≤ |u 0| := h.resolve_right (by rw [h1]; norm_num)
    have hW := smoothingWidth_of_half_le_abs hb
    have hbend : bend (u 0 ^ 2) = 0 := bend_eq_zero (by nlinarith [sq_abs (u 0)])
    have hside : smoothingSide β u = if 0 < u 0 then 1 else -1 := by simp [smoothingSide, h1]
    ext i
    rcases abs_cases (u 0) with ⟨ha, hs⟩ | ⟨ha, hs⟩ <;> fin_cases i <;>
      simp [smoothingPush, smoothingStrand, hside, hW, ha, h1, h2, hbend] <;>
      (try split_ifs) <;> (try simp) <;> (try linarith)
  · have hb : 1 / 2 ≤ |u 1| := h.resolve_left (by rw [h0]; norm_num)
    have hW := smoothingWidth_of_half_le_abs
      (show 1 / 2 ≤ |smoothingFlip β * u 1| by rwa [abs_smoothingFlip_mul])
    rw [abs_smoothingFlip_mul] at hW
    ext i
    rcases abs_cases (u 1) with ⟨ha, hs⟩ | ⟨ha, hs⟩ <;> fin_cases i <;>
      simp [smoothingPush, smoothingStrand, smoothingSide, hW, ha, h0, h2] <;>
      cases β <;> simp [smoothingFlip] <;> (try split_ifs) <;> (try linarith)

/-- Where the side does not change the push is continuous. -/
lemma continuousAt_smoothingPush {β : Bool} {u : E}
    (hu : u 0 - smoothingFlip β * u 1 ≠ 0) : ContinuousAt (smoothingPush β) u := by
  have hc : Continuous fun v : E => v 0 - smoothingFlip β * v 1 := by fun_prop
  have hev : ∀ᶠ v in 𝓝 u, smoothingSide β v = smoothingSide β u := by
    rcases lt_or_gt_of_ne hu with h | h
    · filter_upwards [(isOpen_lt hc continuous_const).mem_nhds h] with v hv
      rw [smoothingSide, smoothingSide, if_neg (not_lt.2 (le_of_lt hv)),
        if_neg (not_lt.2 h.le)]
    · filter_upwards [(isOpen_lt continuous_const hc).mem_nhds h] with v hv
      rw [smoothingSide, smoothingSide, if_pos hv, if_pos h]
  refine ContinuousAt.congr (f := fun v => smoothingStrand β (smoothingSide β u)
    (v 0 + smoothingFlip β * v 1)) ((continuous_smoothingStrand β _).comp
      (by fun_prop)).continuousAt ?_
  filter_upwards [hev] with v hv
  rw [smoothingPush, hv]

/-- Along points that tend to the middle on one side the push tends to the middle of that side. -/
lemma tendsto_smoothingPush {β : Bool} {α : Type*} {l : Filter α} {γ : α → E} {σ : ℝ}
    (hside : ∀ᶠ a in l, smoothingSide β (γ a) = σ) (h0 : Tendsto (fun a => γ a 0) l (𝓝 0))
    (h1 : Tendsto (fun a => γ a 1) l (𝓝 0)) :
    Tendsto (fun a => smoothingPush β (γ a)) l (𝓝 (smoothingMiddle β σ)) := by
  have hw : Tendsto (fun a => γ a 0 + smoothingFlip β * γ a 1) l (𝓝 0) := by
    simpa using h0.add (h1.const_mul (smoothingFlip β))
  refine (((continuous_smoothingStrand β σ).tendsto 0).comp hw).congr' ?_
  filter_upwards [hside] with a ha
  simp [smoothingPush, ha]

end Canon.Skein
