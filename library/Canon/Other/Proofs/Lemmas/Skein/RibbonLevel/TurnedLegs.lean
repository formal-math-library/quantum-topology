import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.TrackedStrips
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.TurnVector

/-!
# Turned legs of a tracked strip

When the legs of a tracked strip are turned by a slowly varying angle of their height, a point of
one, turned back by the angle at its height, stays near the drawn leg, and so does its framing.

## Main definitions

* `Canon.Skein.RibbonLevel.Layout.IsTurnedAt`: the layouts differ by turned legs at a coupon.

## Main statements

* `Canon.Skein.RibbonLevel.Layout.IsTracked.leg_place`,
  `Canon.Skein.RibbonLevel.Layout.IsTracked.leg_frame`
-/

noncomputable section

open Set Real

namespace Canon.Skein.RibbonLevel

open SlicedTangle

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {S : Shape κ Coupon}

namespace CouponStrip

variable {l : CouponLabel κ Coupon} {Z : CouponStrip l} {g μ y₀ : ℝ}

/-- The turns over one mesh are small against the width. -/
theorem IsSlow.bound {φ : ℝ → ℝ} (slow : Z.IsSlow g μ y₀ φ) {s s' : ℝ} (h : |s' - s| ≤ g) :
    |2 * π * (φ s' - φ s)| ≤ 1 / 2 ∧ |2 * π * (φ s' - φ s)| * Z.halfWidth ≤
      μ * (2 * |s - y₀| / Z.boxHeight) / 8 := by
  obtain ⟨a, b⟩ := slow s s' h
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
  constructor
  · linarith [mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ 2 * π), pi_le_four]
  · linarith

/-- A constant angle is slow. -/
theorem isSlow_const (hμ : 0 ≤ μ) (a : ℝ) : Z.IsSlow g μ y₀ fun _ => a := fun s _ _ => by
  have := Z.boxHeight_pos
  simp only [sub_self, abs_zero, mul_zero]
  exact ⟨by norm_num, by positivity⟩

end CouponStrip

namespace Layout

variable (L L' : Layout S) (c : Fin S.numCoupons)

/-- In the band at the coupon `L` is `L'` with the nodes of the legs and their framings turned by
the angle at their height. -/
structure IsTurnedAt (Z : CouponStrip (S.label c)) (r : ℝ)
    (name : Fin S.numSegments → Option Z.Strand) (φ : ℝ → ℝ) : Prop where
  pos_one : ∀ n, L.pos n 1 = L'.pos n 1
  coupon_eq : L.coupon = L'.coupon
  node_other : ∀ k h, |h - L'.height (.inr c)| < r → L'.Reaches k h → ∀ i,
    name k = some (.inl i) →
      ∀ b, L.pos (S.node k b) = L'.pos (S.node k b) ∧ L.frame k b = L'.frame k b
  node_leg : ∀ k h, |h - L'.height (.inr c)| < r → L'.Reaches k h → ∀ p,
    name k = some (.inr p) →
      ∀ b, L.pos (S.node k b) = L'.coupon c +
          turnVector (φ (L'.pos (S.node k b) 1)) (L'.pos (S.node k b) - L'.coupon c) ∧
        L.frame k b = turnVector (φ (L'.pos (S.node k b) 1)) (L'.frame k b)

variable {L L'} {c} {Z : CouponStrip (S.label c)} {r g ρ μ : ℝ}
  {name : Fin S.numSegments → Option Z.Strand} {m : ℤ} {φ : ℝ → ℝ}

/-- Whole turns do not change a layout. -/
theorem isTurnedAt_self (m : ℤ) : L'.IsTurnedAt L' c Z r name fun _ => (m : ℝ) :=
  ⟨fun _ => rfl, rfl, fun _ _ _ _ _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ _ _ _ _ => by
    simp [turnVector_intCast]⟩

theorem IsTurnedAt.reaches_congr (hL : L.IsTurnedAt L' c Z r name φ) {k : Fin S.numSegments}
    {s : ℝ} : L.Reaches k s ↔ L'.Reaches k s := by
  simp only [Reaches, dir_one_congr hL.pos_one, hL.pos_one]

variable (hZ : Z.IsScale r g ρ μ) (hT : L'.IsTracked c Z r ρ μ name)
  (short : ∀ k, |L'.dir k 1| < g)
include hZ hT short

omit short in
/-- The nodes of a leg, seen from the coupon. -/
theorem IsTracked.leg_node {k : Fin S.numSegments} {p : (S.label c).Port}
    (hn : name k = some (.inr p)) {s : ℝ} (hs : |s - L'.height (.inr c)| < r)
    (hk : L'.Reaches k s) (b : Bool) :
    ∃ σ, 0 ≤ σ ∧ σ < 1 ∧ L'.pos (S.node k b) 1 - L'.height (.inr c) = Z.legRise p σ ∧
      |L'.pos (S.node k b) 0 - L'.coupon c 0 - Z.legOffset p σ| ≤ μ * σ ∧
      |L'.pos (S.node k b) 0 - L'.coupon c 0| + |L'.pos (S.node k b) 2 - L'.coupon c 2| <
        Z.halfWidth := by
  obtain ⟨σ, hσ, e, hx, hz, -, -⟩ := hT.near_leg k s hs hk p hn b
  have h₁ : σ < 1 := by
    refine hσ.2.trans_lt ((div_lt_one Z.boxHeight_pos).2 ?_)
    linarith [Z.radius_lt]
  refine ⟨σ, hσ.1, h₁, e, hx, ?_⟩
  have := hZ.leg_inside p σ hσ
  have := abs_sub_abs_le_abs_sub (L'.pos (S.node k b) 0 - L'.coupon c 0) (Z.legOffset p σ)
  linarith [mul_le_of_le_one_right hZ.legError_pos.le h₁.le, hZ.legError_pos]

/-- On a leg of turned ones the place turned back is near that of the drawn leg. -/
theorem IsTracked.leg_place (hL : L.IsTurnedAt L' c Z r name φ)
    (slow : Z.IsSlow g μ (L'.height (.inr c)) φ)
    {k : Fin S.numSegments} {p : (S.label c).Port} (hn : name k = some (.inr p)) {s : ℝ}
    (hs : |s - L'.height (.inr c)| < r) (hk : L'.Reaches k s) (s' : ℝ) :
    ((L.levelPoint k s s').1.1 - L'.coupon c 0) ^ 2 +
        ((L.levelPoint k s s').1.2 - L'.coupon c 2) ^ 2 < Z.halfWidth ^ 2 ∧
      |(rotate (-(2 * π * φ s)) ((L.levelPoint k s s').1 - planeCoords (L'.coupon c))).1 -
          Z.legOffset p (2 * |s - L'.height (.inr c)| / Z.boxHeight)| ≤
        2 * |s - L'.height (.inr c)| / Z.boxHeight *
          (2 * μ + g * Z.boxWidth / Z.boxHeight) := by
  set t := L'.paramAt k s with ht
  obtain ⟨t₀, t₁⟩ : 0 ≤ t ∧ t ≤ 1 := L'.paramAt_mem hk
  choose σ h₀ h₁ rise off size using hT.leg_node hZ hn hs hk
  set a := (centredPlace (S.label c) p).1
  have hH := Z.boxHeight_pos
  set σs := 2 * |s - L'.height (.inr c)| / Z.boxHeight with hσs
  -- the parameter of the height is affine in the parameter of the leg
  have mean : σs = (1 - t) * σ false + t * σ true := by
    have e := L'.paramAt_mul k s hk.2
    rw [dir_apply_one] at e
    have d : s - L'.height (.inr c) = (1 - t) * Z.legRise p (σ false) + t * Z.legRise p (σ true) :=
      by rw [← rise, ← rise, ht]; linear_combination -e
    have ha : |(centredPlace (S.label c) p).2| = 1 / 2 := by
      rcases p with j | j <;> norm_num [centredPlace]
    rw [hσs, d, show (1 - t) * Z.legRise p (σ false) + t * Z.legRise p (σ true) =
      Z.boxHeight * ((1 - t) * σ false + t * σ true) * (centredPlace (S.label c) p).2 by
        simp only [CouponStrip.legRise]; ring, abs_mul, ha,
      abs_of_nonneg (mul_nonneg hH.le
        (add_nonneg (mul_nonneg (sub_nonneg.2 t₁) (h₀ _)) (mul_nonneg t₀ (h₀ _))))]
    field_simp
  have close : |σ true - σ false| ≤ 2 * g / Z.boxHeight := by
    have e := short k
    rw [dir_apply_one, show L'.pos (S.node k true) 1 - L'.pos (S.node k false) 1 =
      Z.legRise p (σ true) - Z.legRise p (σ false) by rw [← rise, ← rise]; ring,
      CouponStrip.legRise, CouponStrip.legRise, ← mul_sub, ← sub_mul, abs_mul, abs_mul,
      abs_of_pos hH] at e
    rw [le_div_iff₀ hH]
    rcases p with j | j <;> norm_num [centredPlace] at e <;> linarith
  have σs₀ : 0 ≤ σs := by positivity
  have bend : |Z.legOffset p σs - ((1 - t) * Z.legOffset p (σ false) +
      t * Z.legOffset p (σ true))| ≤ σs * (g * Z.boxWidth / Z.boxHeight) := by
    rw [show Z.legOffset p σs - ((1 - t) * Z.legOffset p (σ false) +
        t * Z.legOffset p (σ true)) = Z.boxWidth * a * (t * (1 - t) * (σ true - σ false) ^ 2) by
      simp only [CouponStrip.legOffset, mean]; ring, abs_mul, abs_mul, abs_of_pos Z.boxWidth_pos]
    have q₀ : 0 ≤ t * (1 - t) * (σ true - σ false) ^ 2 := by
      have := sub_nonneg.2 t₁
      positivity
    have q : t * (1 - t) * (σ true - σ false) ^ 2 ≤ σs * |σ true - σ false| := by
      rw [← sq_abs, show t * (1 - t) * |σ true - σ false| ^ 2 =
        t * (1 - t) * |σ true - σ false| * |σ true - σ false| by ring]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      rw [mean]
      rcases abs_choice (σ true - σ false) with e | e <;> rw [e] <;>
        nlinarith [mul_nonneg t₀ (sub_nonneg.2 t₁), h₀ false, h₀ true,
          mul_nonneg t₀ (h₀ true), mul_nonneg (sub_nonneg.2 t₁) (h₀ false),
          mul_nonneg (mul_nonneg t₀ (sub_nonneg.2 t₁)) (h₀ false),
          mul_nonneg (mul_nonneg t₀ (sub_nonneg.2 t₁)) (h₀ true),
          mul_nonneg (mul_nonneg t₀ t₀) (h₀ true),
          mul_nonneg (mul_nonneg (sub_nonneg.2 t₁) (sub_nonneg.2 t₁)) (h₀ false)]
    rw [abs_of_nonneg q₀]
    have ha : |a| ≤ 1 / 2 := (abs_centredPlace_lt _ p).le
    calc Z.boxWidth * |a| * (t * (1 - t) * (σ true - σ false) ^ 2)
        ≤ Z.boxWidth * (1 / 2) * (σs * (2 * g / Z.boxHeight)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left ha Z.boxWidth_pos.le)
            (q.trans (mul_le_mul_of_nonneg_left close σs₀)) q₀ ?_
          linarith [Z.boxWidth_pos]
      _ = σs * (g * Z.boxWidth / Z.boxHeight) := by ring
  -- the nodes of the turned leg, seen from the coupon
  have turnedNode : ∀ b, planeCoords (L.pos (S.node k b)) - planeCoords (L'.coupon c) =
      rotate (2 * π * φ (L'.pos (S.node k b) 1))
        (planeCoords (L'.pos (S.node k b) - L'.coupon c)) := fun b => by
    rw [(hL.node_leg k s hs hk p hn b).1, planeCoords_add, planeCoords_turnVector,
      add_sub_cancel_left]
  have split := levelPoint_fst_combo (L := L) k s s' (planeCoords (L'.coupon c))
  rw [turnedNode, turnedNode,
    show L.paramAt k s = t by
      rw [ht]; simp only [paramAt, dir_one_congr hL.pos_one, hL.pos_one]] at split
  have turn : ∀ b, |2 * π * (φ (L'.pos (S.node k b) 1) - φ s)| ≤ 1 / 2 ∧
      |2 * π * (φ (L'.pos (S.node k b) 1) - φ s)| * Z.halfWidth ≤ μ * σs / 8 := fun b =>
    slow.bound (abs_node_sub_lt short hk b).le
  have back : ∀ b, |(rotate (2 * π * (φ (L'.pos (S.node k b) 1) - φ s))
      (planeCoords (L'.pos (S.node k b) - L'.coupon c))).1 - Z.legOffset p (σ b)| ≤
        μ * σ b + μ * σs / 8 := fun b => by
    have h := abs_rotate_fst_sub_le (turn b).1 (planeCoords (L'.pos (S.node k b) - L'.coupon c))
    simp only [planeCoords, PiLp.sub_apply] at h ⊢
    have := mul_le_mul_of_nonneg_left (size b).le
      (abs_nonneg (2 * π * (φ (L'.pos (S.node k b) 1) - φ s)))
    linarith [abs_sub_le (rotate (2 * π * (φ (L'.pos (S.node k b) 1) - φ s))
      (L'.pos (S.node k b) 0 - L'.coupon c 0, L'.pos (S.node k b) 2 - L'.coupon c 2)).1
      (L'.pos (S.node k b) 0 - L'.coupon c 0) (Z.legOffset p (σ b)), off b, (turn b).2]
  constructor
  · have disc : ∀ φ : ℝ, ∀ b, (rotate φ (planeCoords (L'.pos (S.node k b) - L'.coupon c))).1 ^ 2 +
        (rotate φ (planeCoords (L'.pos (S.node k b) - L'.coupon c))).2 ^ 2 <
          Z.halfWidth ^ 2 := fun φ b => by
      simp only [rotate, planeCoords, PiLp.sub_apply]
      have h := mul_self_lt_mul_self (by positivity) (size b)
      generalize L'.pos (S.node k b) 0 - L'.coupon c 0 = x at h ⊢
      generalize L'.pos (S.node k b) 2 - L'.coupon c 2 = z at h ⊢
      rw [show (x * cos φ + z * sin φ) ^ 2 + (z * cos φ - x * sin φ) ^ 2 = x ^ 2 + z ^ 2 by
        linear_combination (x ^ 2 + z ^ 2) * sin_sq_add_cos_sq φ]
      nlinarith [sq_abs x, sq_abs z, mul_nonneg (abs_nonneg x) (abs_nonneg z)]
    have e₁ := congrArg Prod.fst split
    have e₂ := congrArg Prod.snd split
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul] at e₁ e₂
    change ((L.levelPoint k s s').1.1 - (planeCoords (L'.coupon c)).1) ^ 2 +
      ((L.levelPoint k s s').1.2 - (planeCoords (L'.coupon c)).2) ^ 2 < _
    rw [e₁, e₂]
    have h₀ := disc (2 * π * φ (L'.pos (S.node k false) 1)) false
    have h₁ := disc (2 * π * φ (L'.pos (S.node k true) 1)) true
    generalize rotate (2 * π * φ (L'.pos (S.node k false) 1))
      (planeCoords (L'.pos (S.node k false) - L'.coupon c)) = u at h₀ ⊢
    generalize rotate (2 * π * φ (L'.pos (S.node k true) 1))
      (planeCoords (L'.pos (S.node k true) - L'.coupon c)) = v at h₁ ⊢
    nlinarith [mul_nonneg (mul_nonneg t₀ (sub_nonneg.2 t₁))
      (add_nonneg (sq_nonneg (u.1 - v.1)) (sq_nonneg (u.2 - v.2))),
      mul_le_mul_of_nonneg_left h₀.le (sub_nonneg.2 t₁), mul_le_mul_of_nonneg_left h₁.le t₀]
  · rw [split, rotate_combo, rotate_back, rotate_back]
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    have key : ∀ A B A' B' e f : ℝ, |A - A'| ≤ e → |B - B'| ≤ f →
        |(1 - t) * A + t * B - ((1 - t) * A' + t * B')| ≤ (1 - t) * e + t * f :=
      fun A B A' B' e f ha hb => by
        rw [show (1 - t) * A + t * B - ((1 - t) * A' + t * B') =
          (1 - t) * (A - A') + t * (B - B') by ring]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;>
          rw [abs_mul, abs_of_nonneg (by linarith)] <;>
          exact mul_le_mul_of_nonneg_left ‹_› (by linarith)
    have h := key _ _ _ _ _ _ (back false) (back true)
    refine (abs_sub_le _ ((1 - t) * Z.legOffset p (σ false) + t * Z.legOffset p (σ true))
      _).trans ?_
    rw [abs_sub_comm] at bend
    have e : (1 - t) * (μ * σ false + μ * σs / 8) + t * (μ * σ true + μ * σs / 8) =
        μ * ((1 - t) * σ false + t * σ true) + μ * σs / 8 := by ring
    rw [e, ← mean] at h
    linarith [mul_nonneg hZ.legError_pos.le σs₀]

/-- On a leg of turned ones the framing turned back points as in a drawing. -/
theorem IsTracked.leg_frame (hL : L.IsTurnedAt L' c Z r name φ)
    (slow : Z.IsSlow g μ (L'.height (.inr c)) φ)
    {k : Fin S.numSegments} {p : (S.label c).Port} (hn : name k = some (.inr p)) {s : ℝ}
    (hs : |s - L'.height (.inr c)| < r) (hk : L'.Reaches k s) (s' : ℝ) :
    0 < frameSign ((S.label c).portEnd p) *
      (rotate (-(2 * π * φ s)) (L.levelPoint k s' s).2).1 := by
  set t := L'.paramAt k s with ht
  obtain ⟨t₀, t₁⟩ : 0 ≤ t ∧ t ≤ 1 := L'.paramAt_mem hk
  choose σ h₀ h₁ rise off size using hT.leg_node hZ hn hs hk
  set ε := frameSign ((S.label c).portEnd p) with hε
  have hε₁ : |ε| = 1 := by rw [hε, frameSign]; split_ifs <;> simp
  set α : Bool → ℝ := fun b => 2 * π * (φ (L'.pos (S.node k b) 1) - φ s) with hα
  set u : Bool → ℝ × ℝ := fun b => planeCoords (L'.pos (S.node k b) - L'.coupon c) with hu
  set v : Bool → ℝ × ℝ := fun b => planeCoords (L'.frame k b) with hv
  have turn : ∀ b, |α b| ≤ 1 / 2 := fun b =>
    (slow.bound (abs_node_sub_lt short hk b).le).1
  have bounds : ∀ b, 0 < L'.frame k b 0 * ε ∧
      3 / 4 * (L'.frame k b 0 * ε) ≤ ε * (rotate (α b) (v b)).1 ∧
      16 * |L'.frame k b 1| * (|L'.dir k 0| + Z.halfWidth) <
        |L'.dir k 1| * (L'.frame k b 0 * ε) := fun b => by
    obtain ⟨σ, -, -, -, -, h₁, h₂⟩ := hT.near_leg k s hs hk p hn b
    rw [← hε] at h₁ h₂
    have hF : 0 < L'.frame k b 0 * ε := lt_of_le_of_lt (by positivity) h₂
    refine ⟨hF, ?_, lt_of_le_of_lt ?_ h₁⟩
    · have hc : 7 / 8 ≤ cos (α b) := by
        have := one_sub_sq_div_two_le_cos (x := α b)
        nlinarith [sq_abs (α b), turn b, abs_nonneg (α b)]
      have hsin : |ε * (L'.frame k b 2 * sin (α b))| ≤ |L'.frame k b 2| := by
        rw [abs_mul, abs_mul, hε₁, one_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)
      simp only [hv, rotate, planeCoords, mul_add]
      nlinarith [abs_le.1 hsin, mul_le_mul_of_nonneg_left hc hF.le]
    · have hW := Z.halfWidth_pos
      rw [mul_assoc (16 * |L'.frame k b 1|)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      nlinarith [abs_nonneg (L'.dir k 0), abs_nonneg (L'.dir k 2)]
  have drift : |(rotate (α true) (u true)).1 - (rotate (α false) (u false)).1| ≤
      |L'.dir k 0| + Z.halfWidth := by
    have d : ∀ b, |(rotate (α b) (u b)).1 - (u b).1| ≤ Z.halfWidth / 2 := fun b => by
      refine (abs_rotate_fst_sub_le (turn b) _).trans ?_
      have hsz : |(u b).1| + |(u b).2| < Z.halfWidth := by
        simpa [hu, planeCoords] using size b
      nlinarith [turn b, abs_nonneg (α b), abs_nonneg (u b).1, abs_nonneg (u b).2]
    have e : L'.dir k 0 = (u true).1 - (u false).1 := by simp [hu, planeCoords, dir]
    rw [e]
    obtain ⟨a, a'⟩ := abs_le.1 (d true)
    obtain ⟨b, b'⟩ := abs_le.1 (d false)
    rw [abs_le]
    constructor <;> linarith [le_abs_self ((u true).1 - (u false).1),
      neg_abs_le ((u true).1 - (u false).1)]
  have node := fun b => hL.node_leg k s hs hk p hn b
  have hd : L.dir k 1 = L'.dir k 1 := dir_one_congr hL.pos_one k
  have plane : planeCoords (L.dir k) = rotate (2 * π * φ (L'.pos (S.node k true) 1)) (u true) -
      rotate (2 * π * φ (L'.pos (S.node k false) 1)) (u false) := by
    simp [dir, hu, (node _).1]
  have e : (rotate (-(2 * π * φ s)) (L.levelPoint k s' s).2).1 =
      (1 - t) * (rotate (α false) (v false)).1 + t * (rotate (α true) (v true)).1 -
        ((1 - t) * L'.frame k false 1 + t * L'.frame k true 1) / L'.dir k 1 *
          ((rotate (α true) (u true)).1 - (rotate (α false) (u false)).1) := by
    have ht' : L.paramAt k s = t := by
      rw [ht]; simp only [paramAt, dir_one_congr hL.pos_one, hL.pos_one]
    simp only [levelPoint, horizontalPart, ht', hd, plane, frameAt, planeCoords_add,
      planeCoords_smul, (node _).2, planeCoords_turnVector, PiLp.add_apply, PiLp.smul_apply,
      turnVector_apply_one, smul_eq_mul]
    rw [rotate_sub_smul, rotate_combo]
    simp only [rotate_back, Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_eq_mul, hα, hv]
  rw [e]
  set D := (rotate (α true) (u true)).1 - (rotate (α false) (u false)).1
  have hd₀ : 0 < |L'.dir k 1| := abs_pos.2 hk.2
  set f := (1 - t) * L'.frame k false 1 + t * L'.frame k true 1
  have small : |f / L'.dir k 1 * D| * 16 ≤
      (1 - t) * (L'.frame k false 0 * ε) + t * (L'.frame k true 0 * ε) := by
    rw [abs_mul, abs_div, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hd₀]
    have hf : |f| ≤ (1 - t) * |L'.frame k false 1| + t * |L'.frame k true 1| := by
      refine (abs_add_le _ _).trans_eq ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 t₁), abs_of_nonneg t₀]
    have := mul_le_mul hf drift (abs_nonneg _) ((abs_nonneg f).trans hf)
    nlinarith [mul_le_mul_of_nonneg_left (bounds false).2.2.le (sub_nonneg.2 t₁),
      mul_le_mul_of_nonneg_left (bounds true).2.2.le t₀]
  have pos : 0 < (1 - t) * (L'.frame k false 0 * ε) + t * (L'.frame k true 0 * ε) :=
    convex_Ioi (𝕜 := ℝ) (0 : ℝ) (bounds false).1 (bounds true).1 (sub_nonneg.2 t₁) t₀
      (sub_add_cancel 1 t)
  have hX : |ε * (f / L'.dir k 1 * D)| = |f / L'.dir k 1 * D| := by rw [abs_mul, hε₁, one_mul]
  nlinarith [mul_le_mul_of_nonneg_left (bounds false).2.1 (sub_nonneg.2 t₁),
    mul_le_mul_of_nonneg_left (bounds true).2.1 t₀, le_abs_self (ε * (f / L'.dir k 1 * D))]

end Layout

end Canon.Skein.RibbonLevel

end
