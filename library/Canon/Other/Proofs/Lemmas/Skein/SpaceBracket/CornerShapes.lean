import Canon.Other.Proofs.Lemmas.Knot.SkeinRealisation.SquareReplacement
import Canon.Other.Proofs.Lemmas.Skein.LocalModel.BendProfile
import Canon.Other.Proofs.Lemmas.Skein.SpaceBracket.UnitSpeed
import Canon.Other.Proofs.Lemmas.Skein.TraceMap.LocalModels

/-!
# Corners in the shape of the local models

Where two branches of a link are the axes run at unit speed, corners can be chosen whose shadows
are the arcs of a smoothing model scaled down: the corners of the oriented smoothing those of the
model whose sign is the sign of the crossing, the turned corners those of the other.
-/

noncomputable section

open scoped ContDiff Topology
open Set Function Filter

namespace Canon.Skein.SpaceBracket

open FrameParity WritheForm

/-- The two smoothing models in one formula, by a sign. -/
def smoothingModel (σ : ℝ) : Set E3 :=
  {q | q 0 * q 1 = -σ * bend ((q 0 + σ * q 1) ^ 2) ∧ q 2 = 0}

lemma smoothingModel_one : smoothingModel 1 = smoothingModelA := by
  simp [smoothingModel, smoothingModelA]

lemma smoothingModel_neg_one : smoothingModel (-1) = smoothingModelB := by
  simp [smoothingModel, smoothingModelB, sub_eq_add_neg]

lemma abs_le_smoothingWidth (w : ℝ) : |w| ≤ smoothingWidth w :=
  abs_le_of_sq_le_sq (by linarith [sq_smoothingWidth w, bend_nonneg (w ^ 2)])
    (smoothingWidth_pos w).le

lemma smoothingWidth_le {w : ℝ} (h : |w| ≤ 1) : smoothingWidth w ≤ 2 - |w| := by
  rcases le_or_gt (1 / 2) |w| with h' | h'
  · rw [smoothingWidth_of_half_le_abs h']
    linarith
  · refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
    nlinarith [sq_smoothingWidth w, bend_le (w ^ 2), sq_abs w, abs_nonneg w]

lemma smoothingWidth_neg (w : ℝ) : smoothingWidth (-w) = smoothingWidth w := by
  simp [smoothingWidth]

/-- The first chart coordinate along a corner in the shape of the models, at scale `ρ`. -/
def modelProfile (ρ x : ℝ) : ℝ := (x - ρ * smoothingWidth (x / ρ)) / 2

lemma modelProfile_neg (ρ x : ℝ) : modelProfile ρ (-x) = modelProfile ρ x - x := by
  simp only [modelProfile, neg_div, smoothingWidth_neg]
  ring

lemma modelProfile_bounds {ρ : ℝ} (hρ : 0 < ρ) (x : ℝ) :
    modelProfile ρ x ≤ 0 ∧ modelProfile ρ x ≤ x ∧
      (|x| ≤ ρ → -ρ ≤ modelProfile ρ x ∧ x - ρ ≤ modelProfile ρ x) := by
  have hx : ρ * (x / ρ) = x := mul_div_cancel₀ x hρ.ne'
  have h := mul_le_mul_of_nonneg_left (abs_le.1 (abs_le_smoothingWidth (x / ρ))).1 hρ.le
  have h' := mul_le_mul_of_nonneg_left (abs_le.1 (abs_le_smoothingWidth (x / ρ))).2 hρ.le
  rw [hx] at h'
  rw [mul_neg] at h
  refine ⟨by simp only [modelProfile]; linarith, by simp only [modelProfile]; linarith,
    fun hxρ => ?_⟩
  have hb : |x / ρ| ≤ 1 := by rwa [abs_div, abs_of_pos hρ, div_le_one hρ]
  have hw := mul_le_mul_of_nonneg_left (smoothingWidth_le hb) hρ.le
  rw [mul_sub, abs_div, abs_of_pos hρ, mul_div_cancel₀ _ hρ.ne'] at hw
  simp only [modelProfile]
  constructor <;> linarith [neg_abs_le x, le_abs_self x]

/-- The points of the square on the arcs of a smoothing are those of the two corners. -/
lemma mem_arcs_iff {ρ : ℝ} (hρ : 0 < ρ) {a b : ℝ} :
    (|a| ≤ ρ ∧ |b| ≤ ρ ∧ a / ρ * (b / ρ) = -bend ((a / ρ + b / ρ) ^ 2)) ↔
      ∃ x, |x| ≤ ρ ∧ ((a = x - modelProfile ρ x ∧ b = modelProfile ρ x) ∨
        (a = modelProfile ρ x ∧ b = x - modelProfile ρ x)) := by
  constructor
  · rintro ⟨ha, hb, h⟩
    have hab : a * b ≤ 0 := by
      have h0 : a * b = ρ ^ 2 * (a / ρ * (b / ρ)) := by field_simp
      rw [h0, h]
      nlinarith [bend_nonneg ((a / ρ + b / ρ) ^ 2), sq_nonneg ρ]
    have hx : |a + b| ≤ ρ := by
      rw [abs_le] at ha hb ⊢
      rcases le_total 0 a with h0 | h0 <;> rcases le_total 0 b with h1 | h1 <;>
        constructor <;> nlinarith
    refine ⟨a + b, hx, ?_⟩
    have hw : smoothingWidth ((a + b) / ρ) ^ 2 = ((a - b) / ρ) ^ 2 := by
      rw [sq_smoothingWidth, add_div]
      linear_combination 4 * h
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hw with e | e
    · left
      simp only [modelProfile, e, mul_div_cancel₀ _ hρ.ne']
      constructor <;> ring
    · right
      simp only [modelProfile, e, mul_neg, mul_div_cancel₀ _ hρ.ne']
      constructor <;> ring
  · rintro ⟨x, hx, h⟩
    obtain ⟨h₁, h₂, h₃⟩ := modelProfile_bounds hρ x
    obtain ⟨h₃, h₄⟩ := h₃ hx
    have hsq := sq_smoothingWidth (x / ρ)
    obtain ⟨hx₁, hx₂⟩ := abs_le.1 hx
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩ <;>
      · rw [show (x - modelProfile ρ x) / ρ = (x / ρ + smoothingWidth (x / ρ)) / 2 by
            simp only [modelProfile]; field_simp; ring,
          show modelProfile ρ x / ρ = (x / ρ - smoothingWidth (x / ρ)) / 2 by
            simp only [modelProfile]; field_simp]
        ring_nf
        ring_nf at hsq
        linear_combination -(1 / 4 : ℝ) * hsq

variable {L : Link}

/-- A chart at a crossing may have corners in the shape of the models at every small scale. -/
theorem eventually_exists_cornerData (hg : L.IsGeneric) {p : Bool → Fin L.numComponents × ℝ}
    (hne : ¬SameParam (p true) (p false))
    (hmeet : L.shadow (p true).1 (p true).2 = L.shadow (p false).1 (p false).2) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∃ K : Link.CornerData L p,
      K.radius = ρ ∧ K.profile = modelProfile ρ := by
  have hsmall : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ b : Bool,
      4 * ρ < Link.pieceLength (.inr b : L.Piece p) := by
    refine eventually_all.2 fun b => Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    exact ContinuousAt.eventually_lt (by fun_prop) continuousAt_const
      (by simpa using Link.pieceLength_pos (.inr b : L.Piece p))
  filter_upwards [hg.eventually_crossingChart hne hmeet, hsmall, self_mem_nhdsWithin]
    with ρ ⟨hinj, hdet, haxes⟩ hlt (hρ : 0 < ρ)
  obtain ⟨A, S, -, hS, -, -, hl, hr⟩ := exists_cornerProfile hρ
  have hb := modelProfile_bounds hρ
  have hwidth : ∀ x, ρ ≤ |x| → ρ * smoothingWidth (x / ρ) = |x| := fun x hx => by
    have : 1 ≤ |x / ρ| := by rwa [abs_div, abs_of_pos hρ, one_le_div hρ]
    rw [smoothingWidth_of_half_le_abs (by linarith), abs_div, abs_of_pos hρ,
      mul_div_cancel₀ _ hρ.ne']
  exact ⟨{
    radius := ρ
    profile := modelProfile ρ
    step := S
    radius_pos := hρ
    radius_lt := hlt
    not_sameParam := hne
    meet := hmeet
    contDiff_profile := (contDiff_id.sub
      (contDiff_const.mul (contDiff_smoothingWidth.comp (contDiff_id.div_const _)))).div_const _
    contDiff_step := hS
    profile_zero := by
      simp only [modelProfile]
      nlinarith [smoothingWidth_pos ((0 : ℝ) / ρ)]
    profile_le := hb
    profile_left := fun x hx => ⟨by
      rw [modelProfile, hwidth x (by rw [abs_of_nonpos (by linarith)]; linarith),
        abs_of_nonpos (by linarith)]
      ring, (hl x hx).2⟩
    profile_right := fun x hx => ⟨by
      rw [modelProfile, hwidth x (by rw [abs_of_nonneg (by linarith)]; linarith),
        abs_of_nonneg (by linarith)]
      ring, (hr x hx).2⟩
    injOn := hinj
    transverse := hdet
    axes := haxes }, rfl, rfl⟩

/-- The branches `p` are the axes, run at unit speed in the directions `e`, whose signs have
product `κ`. -/
structure IsAxisCrossing (L : Link) (p : Bool → Fin L.numComponents × ℝ) (δ : ℝ)
    (e : Bool → ℝ × ℝ) (κ : ℝ) : Prop where
  shadow_eq : ∀ b u, |u| ≤ δ → L.shadow (p b).1 ((p b).2 + u) = u • e b
  axes : ∃ (k : Bool) (s t : ℝ), s ^ 2 = 1 ∧ t ^ 2 = 1 ∧ s * t = κ ∧
    e k = (s, 0) ∧ e (!k) = (0, t)

variable {p : Bool → Fin L.numComponents × ℝ} {δ κ : ℝ} {e : Bool → ℝ × ℝ}

/-- The sign of the crossing in the coordinates along the branches is a sign. -/
lemma IsAxisCrossing.sq_kappa (h : IsAxisCrossing L p δ e κ) : κ ^ 2 = 1 := by
  obtain ⟨k, s, t, hs, ht, rfl, -⟩ := h.axes
  rw [mul_pow, hs, ht, one_mul]

/-- A smoothing model in the coordinates along the branches. -/
lemma IsAxisCrossing.model_iff (h : IsAxisCrossing L p δ e κ) {σ : ℝ} (hσ : σ ^ 2 = 1)
    (ρ : ℝ) (a b : ℝ) :
    ((|(a • e true + b • e false).1| ≤ ρ ∧ |(a • e true + b • e false).2| ≤ ρ) ↔
      (|a| ≤ ρ ∧ |b| ≤ ρ)) ∧
    (modelPoint ((a • e true + b • e false).1 / ρ) ((a • e true + b • e false).2 / ρ) 0 ∈
      smoothingModel (σ * κ) ↔ a / ρ * (b / ρ) = -σ * bend ((a / ρ + σ * (b / ρ)) ^ 2)) := by
  obtain ⟨k, s, t, hs, ht, hκ, hk, hk'⟩ := h.axes
  have habs : ∀ {x : ℝ}, x ^ 2 = 1 → ∀ a, |a * x| = |a| := fun hx a => by
    rcases sq_eq_one_iff.1 hx with rfl | rfl <;> simp
  have key : ∀ u v : ℝ, (u * s * (v * t) = -(σ * κ) * bend ((u * s + σ * κ * (v * t)) ^ 2) ↔
      u * v = -σ * bend ((u + σ * v) ^ 2)) := fun u v => by
    subst hκ
    have : (u * s + σ * (s * t) * (v * t)) ^ 2 = (u + σ * v) ^ 2 := by
      rw [show u * s + σ * (s * t) * (v * t) = s * (u + σ * v * t ^ 2) by ring, mul_pow, hs, ht,
        one_mul, mul_one]
    rw [this, show u * s * (v * t) = s * t * (u * v) by ring,
      show -(σ * (s * t)) * bend ((u + σ * v) ^ 2) =
        s * t * (-σ * bend ((u + σ * v) ^ 2)) by ring]
    exact mul_right_inj'
        (fun e0 => by have := mul_pow s t 2; rw [e0, hs, ht] at this; norm_num at this)
  cases k
  · simp only [Bool.not_false] at hk'
    simp only [hk, hk', Prod.smul_mk, smul_eq_mul, mul_zero, Prod.mk_add_mk, zero_add, add_zero,
      habs hs, habs ht, smoothingModel, mem_ofPred_eq, modelPoint_zero,
      modelPoint_one, modelPoint_two, and_true, mul_div_right_comm]
    refine ⟨and_comm, (key _ _).trans ?_⟩
    rw [mul_comm, show (b / ρ + σ * (a / ρ)) ^ 2 = (a / ρ + σ * (b / ρ)) ^ 2 by
      linear_combination ((a / ρ) ^ 2 - (b / ρ) ^ 2) * hσ]
  · simp only [Bool.not_true] at hk'
    simp only [hk, hk', Prod.smul_mk, smul_eq_mul, mul_zero, Prod.mk_add_mk, zero_add, add_zero,
      habs hs, habs ht, smoothingModel, mem_ofPred_eq, modelPoint_zero,
      modelPoint_one, modelPoint_two, and_true, mul_div_right_comm]
    exact ⟨trivial, key _ _⟩

/-- Every point of the plane has coordinates along the branches. -/
lemma IsAxisCrossing.exists_coord (h : IsAxisCrossing L p δ e κ) (z : ℝ × ℝ) :
    ∃ a b : ℝ, a • e true + b • e false = z := by
  obtain ⟨k, s, t, hs, ht, -, hk, hk'⟩ := h.axes
  cases k
  · simp only [Bool.not_false] at hk'
    refine ⟨z.2 * t, z.1 * s, ?_⟩
    simp [hk, hk', mul_assoc, ← pow_two, hs, ht]
  · simp only [Bool.not_true] at hk'
    refine ⟨z.1 * s, z.2 * t, ?_⟩
    simp [hk, hk', mul_assoc, ← pow_two, hs, ht]

/-- The chart of an axis crossing is linear near the origin. -/
lemma IsAxisCrossing.crossingChart_eq (h : IsAxisCrossing L p δ e κ) (hδ : 0 ≤ δ) {u : ℝ × ℝ}
    (h₁ : |u.1| ≤ δ) (h₂ : |u.2| ≤ δ) :
    L.crossingChart (p true) (p false) u = u.1 • e true + u.2 • e false := by
  have h0 := h.shadow_eq false 0 (by simpa using hδ)
  rw [add_zero, zero_smul] at h0
  rw [Link.crossingChart, h.shadow_eq _ _ h₁, h.shadow_eq _ _ h₂, h0, sub_zero]

variable (K : Link.CornerData L p)

/-- The square of a chart at an axis crossing is a square. -/
lemma IsAxisCrossing.square_eq (h : IsAxisCrossing L p δ e κ) (hKδ : K.radius ≤ δ) :
    K.square = {z | |z.1| ≤ K.radius ∧ |z.2| ≤ K.radius} := by
  have hr := K.radius_pos
  refine Set.ext fun z => ⟨?_, fun hz => ?_⟩
  · rintro ⟨u, ⟨⟨h₁, h₂⟩, h₃, h₄⟩, rfl⟩
    rw [h.crossingChart_eq (by linarith) (abs_le.2 ⟨by linarith, by linarith⟩)
      (abs_le.2 ⟨by linarith, by linarith⟩)]
    exact (h.model_iff (one_pow 2) _ _ _).1.2 ⟨abs_le.2 ⟨h₁, h₂⟩, abs_le.2 ⟨h₃, h₄⟩⟩
  · obtain ⟨a, b, rfl⟩ := h.exists_coord z
    obtain ⟨ha, hb⟩ := (h.model_iff (one_pow 2) _ _ _).1.1 hz
    exact ⟨(a, b), ⟨abs_le.1 ha, abs_le.1 hb⟩,
      h.crossingChart_eq (by linarith) (ha.trans hKδ) (hb.trans hKδ)⟩

/-- Corners whose chart coordinates are those of two arcs with sign `σ` have as shadow the model
of sign `σ * κ`. -/
lemma IsAxisCrossing.shadow_arcs_iff (h : IsAxisCrossing L p δ e κ) (hKδ : K.radius ≤ δ)
    {σ : ℝ} (hσ : σ ^ 2 = 1) {γ : Bool → ℝ → E3} {C : Bool → ℝ → ℝ × ℝ}
    (hγ : ∀ b x, (γ b x 0, γ b x 1) = L.crossingChart (p true) (p false) (C b x))
    (hCr : ∀ b x, |x| ≤ K.radius → |(C b x).1| ≤ K.radius ∧ |(C b x).2| ≤ K.radius)
    (hC : ∀ a a' : ℝ, (∃ b x, |x| ≤ K.radius ∧ C b x = (a, σ * a')) ↔
      ∃ x, |x| ≤ K.radius ∧
        ((a = x - modelProfile K.radius x ∧ a' = modelProfile K.radius x) ∨
          (a = modelProfile K.radius x ∧ a' = x - modelProfile K.radius x)))
    (z : ℝ × ℝ) :
    (∃ b x, |x| ≤ K.radius ∧ (γ b x 0, γ b x 1) = z) ↔
      |z.1| ≤ K.radius ∧ |z.2| ≤ K.radius ∧
        modelPoint (z.1 / K.radius) (z.2 / K.radius) 0 ∈ smoothingModel (σ * κ) := by
  have hr := K.radius_pos
  obtain ⟨a, b, rfl⟩ := h.exists_coord z
  rw [← and_assoc, (h.model_iff hσ _ _ _).1, (h.model_iff hσ _ _ _).2, and_assoc]
  have hb : ∀ {u : ℝ}, |σ * u| = |u| := fun {u} => by
    rcases sq_eq_one_iff.1 hσ with rfl | rfl <;> simp
  have hσσ : ∀ u, σ * (σ * u) = u := fun u => by rw [← mul_assoc, ← pow_two, hσ, one_mul]
  have key : (|a| ≤ K.radius ∧ |b| ≤ K.radius ∧ a / K.radius * (b / K.radius) =
      -σ * bend ((a / K.radius + σ * (b / K.radius)) ^ 2)) ↔
      ∃ c x, |x| ≤ K.radius ∧ C c x = (a, b) := by
    have h₁ := (mem_arcs_iff hr (a := a) (b := σ * b)).trans (hC a (σ * b)).symm
    rw [hσσ, hb, mul_div_assoc σ b] at h₁
    refine Iff.trans ?_ h₁
    refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun e => ?_, fun e => ?_⟩
    · linear_combination σ * e - bend ((a / K.radius + σ * (b / K.radius)) ^ 2) * hσ
    · linear_combination σ * e - a / K.radius * (b / K.radius) * hσ
  rw [key]
  refine exists_congr fun c => exists_congr fun x => and_congr_right fun hx => ?_
  obtain ⟨h₁, h₂⟩ := hCr c x hx
  rw [hγ, h.crossingChart_eq (by linarith) (h₁.trans hKδ) (h₂.trans hKδ)]
  refine ⟨fun e' => ?_, fun e' => by rw [e']⟩
  obtain ⟨k, s, t, hs, ht, -, hk, hk'⟩ := h.axes
  have hs0 : s ≠ 0 := fun e0 => by simp [e0] at hs
  have ht0 : t ≠ 0 := fun e0 => by simp [e0] at ht
  cases k <;> simp only [Bool.not_false, Bool.not_true] at hk' <;>
    simp only [hk, hk', Prod.smul_mk, smul_eq_mul, mul_zero, Prod.mk_add_mk, zero_add, add_zero,
      Prod.mk.injEq] at e'
  · exact Prod.ext (mul_right_cancel₀ ht0 e'.2) (mul_right_cancel₀ hs0 e'.1)
  · exact Prod.ext (mul_right_cancel₀ hs0 e'.1) (mul_right_cancel₀ ht0 e'.2)

/-- The shadows of the corners of the oriented smoothing. -/
theorem IsAxisCrossing.corner_shadow_iff (h : IsAxisCrossing L p δ e κ) (hKδ : K.radius ≤ δ)
    (hK : K.profile = modelProfile K.radius) (z : ℝ × ℝ) :
    (∃ b x, |x| ≤ K.radius ∧ (K.corner b x 0, K.corner b x 1) = z) ↔
      |z.1| ≤ K.radius ∧ |z.2| ≤ K.radius ∧
        modelPoint (z.1 / K.radius) (z.2 / K.radius) 0 ∈ smoothingModel κ := by
  have := h.shadow_arcs_iff K hKδ (one_pow 2) (γ := K.corner) (C := K.coord) K.corner_shadow
    (fun b x hx => by
      obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := K.coord_mem (b := b) hx
      exact ⟨abs_le.2 ⟨h₁, h₂⟩, abs_le.2 ⟨h₃, h₄⟩⟩)
    (fun a a' => by
      rw [one_mul]
      constructor
      · rintro ⟨b, x, hx, e'⟩
        refine ⟨x, hx, ?_⟩
        cases b <;> simp only [Link.CornerData.coord, hK, Bool.false_eq_true, if_true, if_false,
          Prod.mk.injEq] at e'
        exacts [.inr ⟨e'.1.symm, e'.2.symm⟩, .inl ⟨e'.1.symm, e'.2.symm⟩]
      · rintro ⟨x, hx, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        exacts [⟨true, x, hx, by simp [Link.CornerData.coord, hK]⟩,
          ⟨false, x, hx, by simp [Link.CornerData.coord, hK]⟩]) z
  rwa [one_mul] at this

/-- The shadows of the corners of the turned link. -/
theorem IsAxisCrossing.turnCorner_shadow_iff (h : IsAxisCrossing L p δ e κ) (hKδ : K.radius ≤ δ)
    (hK : K.profile = modelProfile K.radius) (z : ℝ × ℝ) :
    (∃ b x, |x| ≤ K.radius ∧ (K.turnCorner b x 0, K.turnCorner b x 1) = z) ↔
      |z.1| ≤ K.radius ∧ |z.2| ≤ K.radius ∧
        modelPoint (z.1 / K.radius) (z.2 / K.radius) 0 ∈ smoothingModel (-κ) := by
  have := h.shadow_arcs_iff K hKδ (σ := -1) (by norm_num) (γ := K.turnCorner) (C := K.turnCoord)
    K.turnCorner_shadow
    (fun b x hx => by
      obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := K.turnCoord_mem (back := b) hx
      exact ⟨abs_le.2 ⟨h₁, h₂⟩, abs_le.2 ⟨h₃, h₄⟩⟩)
    (fun a a' => by
      constructor
      · rintro ⟨b, x, hx, e'⟩
        cases b <;> simp only [Link.CornerData.turnCoord, hK, Bool.false_eq_true, if_true, if_false,
          Prod.mk.injEq, neg_mul, one_mul] at e'
        · exact ⟨x, hx, .inl ⟨e'.1.symm, by linarith [e'.2]⟩⟩
        · exact ⟨-x, by rwa [abs_neg], .inr ⟨by rw [modelProfile_neg]; linarith [e'.1],
            by rw [modelProfile_neg]; linarith [e'.2]⟩⟩
      · rintro ⟨x, hx, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact ⟨false, x, hx, by simp [Link.CornerData.turnCoord, hK]⟩
        · refine ⟨true, -x, by rwa [abs_neg], ?_⟩
          simp [Link.CornerData.turnCoord, hK, modelProfile_neg]) z
  rwa [neg_one_mul] at this

/-- At the crossing of the model the branches are axes, the higher one the first. -/
theorem exists_isAxisCrossing {ε : ℝ} (hε : 0 < ε) (hL : IsCrossingOverSquare L ε)
    (hu : HasUnitSpeed L) {k : Bool} (h₀ : ∀ b, L.shadow (p b).1 (p b).2 = 0)
    (hlt : L.curve (p (!k)).1 (p (!k)).2 2 < L.curve (p k).1 (p k).2 2) :
    ∃ δ e κ, 0 < δ ∧ IsAxisCrossing L p δ e κ ∧
      κ = Link.planeCross (deriv (L.shadow (p k).1) (p k).2)
        (deriv (L.shadow (p (!k)).1) (p (!k)).2) := by
  have hb := mul_pos hε (bend_pos (show (0 : ℝ) < 1 / 4 by norm_num))
  rcases exists_branch hε hL hu (h₀ k) with ⟨hz, s, hs, hks⟩ | ⟨hz, -⟩
  swap
  · exfalso
    rcases exists_branch hε hL hu (h₀ (!k)) with ⟨hz', -⟩ | ⟨hz', -⟩ <;> linarith
  rcases exists_branch hε hL hu (h₀ (!k)) with ⟨hz', -⟩ | ⟨-, t, ht, hkt⟩
  · linarith
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hks.and hkt)
  let e : Bool → ℝ × ℝ := fun b => if b = k then (s, 0) else (0, t)
  have hev : ∀ b, ∀ u, |u| < δ → L.shadow (p b).1 ((p b).2 + u) = u • e b := fun b u hu' => by
    obtain ⟨h₁, h₂⟩ := hball u (by simpa [Real.dist_eq] using hu')
    by_cases hbk : b = k
    · subst hbk
      simp only [e, if_true, h₁, Prod.smul_mk, smul_eq_mul, mul_zero, mul_comm]
    · obtain rfl : b = !k := Bool.eq_not.2 hbk
      simp only [e, if_neg hbk, h₂, Prod.smul_mk, smul_eq_mul, mul_zero, mul_comm]
  have hd : ∀ b, deriv (L.shadow (p b).1) (p b).2 = e b := fun b => by
    have he : (fun u => L.shadow (p b).1 ((p b).2 + u)) =ᶠ[𝓝 0] fun u => u • e b :=
      Metric.eventually_nhds_iff_ball.2 ⟨δ, hδ, fun u hu' =>
        hev b u (by simpa [Real.dist_eq] using hu')⟩
    have := he.deriv_eq
    rw [deriv_comp_const_add, add_zero] at this
    rw [this]
    exact (((hasDerivAt_id (0 : ℝ)).smul_const (e b)).deriv.trans (one_smul ℝ _))
  refine ⟨δ / 2, e, s * t, half_pos hδ,
    ⟨fun b u hu' => hev b u (by linarith), k, s, t, hs, ht, rfl, if_pos rfl,
      if_neg (Bool.not_ne_self k)⟩, ?_⟩
  simp [hd, e, Link.planeCross]

end Canon.Skein.SpaceBracket
