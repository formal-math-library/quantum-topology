import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.Plateau
import Canon.Other.Proofs.Lemmas.Skein.Splitting.Finger
import Canon.Other.Proofs.Lemmas.Skein.Splitting.TurnPath

/-!
# State sums at an exchange across a cut

Two strands that make half a turn about each other over the zero line of a band along a cut and
turn back have in the two slots of a window paths that turn in opposite senses, and so have two
straight strands. Their state sums of classes are the two sums in the exchange of strands.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff TensorProduct

namespace Canon.Skein.Splitting

open SurfaceGluing
open Bigon (StripCurve coordSet graphCurve)

/-- The band coordinates of two strands at `p ± ρ (-1 + i)` that turn about `p` by the angle `θ`
times the bump. -/
def turnPlaces (w ρ : ℝ) (p : ℂ) (θ : ℝ) : Set (ℝ × ℂ) :=
  {q | ∃ δ : ℤˣ, ∃ x ∈ Icc (-w) w, q = (x, p + Complex.exp ((θ * levelBump w x : ℝ) * Complex.I) *
    ((δ : ℤ) * ρ * (-1 + Complex.I)))}

/-- An exchange consists of upright points at half a turn. -/
lemma exchangePart_eq (w ρ : ℝ) (p : ℂ) (ε : ℤˣ) :
    exchangePart w ρ p ε =
      (fun q => (q, ((0 : ℝ), Complex.I))) '' turnPlaces w ρ p (Real.pi * (ε : ℤ)) := by
  ext q
  constructor
  · rintro ⟨δ, x, hx, rfl⟩
    exact ⟨_, ⟨δ, x, hx, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨δ, x, hx, rfl⟩, rfl⟩
    exact ⟨δ, x, hx, rfl⟩

/-- Two straight strands consist of upright points without a turn. -/
lemma straightPair_eq (w ρ : ℝ) (p : ℂ) :
    straightPart w ![p + ρ * (-1 + Complex.I), p - ρ * (-1 + Complex.I)] =
      (fun q => (q, ((0 : ℝ), Complex.I))) '' turnPlaces w ρ p 0 := by
  ext q
  constructor
  · rintro ⟨j, x, hx, rfl⟩
    fin_cases j
    · exact ⟨_, ⟨1, x, hx, rfl⟩, by simp⟩
    · exact ⟨_, ⟨-1, x, hx, rfl⟩, by simp [sub_eq_add_neg]⟩
  · rintro ⟨_, ⟨δ, x, hx, rfl⟩, rfl⟩
    rcases Int.units_eq_one_or δ with rfl | rfl
    · exact ⟨0, x, hx, by simp⟩
    · exact ⟨1, x, hx, by simp [sub_eq_add_neg]⟩

/-- The position along the edge of a strand turning by the angle `θ` times the bump. -/
def turnY (c θ t : ℝ) : ℝ :=
  -(c * (Real.cos (θ * levelBump 1 t) + Real.sin (θ * levelBump 1 t)) / 4)

/-- The height about the middle of a strand turning by the angle `θ` times the bump. -/
def turnH (g c θ t : ℝ) : ℝ :=
  c * g * (Real.cos (θ * levelBump 1 t) - Real.sin (θ * levelBump 1 t))

/-- Turns by no angle or by half a turn to the side of the strand are turning paths. -/
lemma isTurnPath_turn {g c a θ : ℝ} (hg : |g| ∈ Ioo (1 / 8 : ℝ) (1 / 4)) (hc : c = 1 ∨ c = -1)
    (hθ : θ = 0 ∨ θ = Real.pi * c) (ha : 0 < a * (c * g * Real.cos θ)) :
    IsTurnPath g c a (turnY c θ) (turnH g c θ) := by
  have hcc : |c| = 1 := by rcases hc with rfl | rfl <;> norm_num
  have hφ : ContDiff ℝ ∞ fun t => θ * levelBump 1 t := contDiff_const.mul (contDiff_levelBump 1)
  refine ⟨⟨?_, ?_⟩, fun t ht => ?_, fun t _ => ?_, fun t _ => ?_, fun t _ => ?_, ?_, ?_⟩
  · exact ((contDiff_const.mul (hφ.cos.add hφ.sin)).div_const 4).neg
  · exact contDiff_const.mul (hφ.cos.sub hφ.sin)
  · rw [turnY, turnH, levelBump_eq_zero one_pos fun h => absurd h.2 (by linarith [ht.1])]
    simp [div_eq_mul_inv]
  · have hs : 0 ≤ c * Real.sin (θ * levelBump 1 t) := by
      obtain ⟨b0, b1⟩ := levelBump_mem 1 t
      rcases hθ with rfl | rfl
      · simp
      have := Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le b0)
        (mul_le_of_le_one_right Real.pi_pos.le b1)
      rcases hc with rfl | rfl <;> simpa [neg_mul, Real.sin_neg] using this
    have : -g * (turnH g c θ t / 4 + g * turnY c θ t) =
        g * g * (c * Real.sin (θ * levelBump 1 t)) / 2 := by
      simp only [turnH, turnY]; ring
    rw [this]
    exact div_nonneg (mul_nonneg (mul_self_nonneg g) hs) two_pos.le
  · rw [turnH, abs_mul, abs_mul, hcc, one_mul]
    set φ := θ * levelBump 1 t
    have := abs_sub (Real.cos φ) (Real.sin φ)
    nlinarith [hg.2, abs_nonneg g, Real.abs_cos_le_one φ, Real.abs_sin_le_one φ,
      abs_nonneg (Real.cos φ - Real.sin φ)]
  · by_contra! h
    obtain ⟨h1, h2⟩ := h
    set φ := θ * levelBump 1 t
    have hg0 : g ≠ 0 := fun e => by rw [e, abs_zero] at hg; linarith [hg.1]
    have hc0 : c ≠ 0 := fun e => by rw [e, abs_zero] at hcc; norm_num at hcc
    have e1 : Real.cos φ + Real.sin φ = 0 := by simpa [turnY, φ, hc0] using h1
    have e2 : Real.cos φ - Real.sin φ = 0 := by simpa [turnH, φ, hc0, hg0] using h2
    nlinarith [Real.sin_sq_add_cos_sq φ]
  · have hs : Real.sin θ = 0 := by
      rcases hθ with rfl | rfl
      · simp
      rcases hc with rfl | rfl <;> simp
    simpa [turnH, levelBump_zero, hs] using ha
  · have hs : Real.sin θ = 0 := by
      rcases hθ with rfl | rfl
      · simp
      rcases hc with rfl | rfl <;> simp
    rw [turnH, levelBump_zero, mul_one, hs, sub_zero, abs_mul, abs_mul, hcc, one_mul]
    exact (mul_le_of_le_one_right (abs_nonneg g) (Real.abs_cos_le_one θ)).trans_lt hg.2

namespace CutWindow

variable {S : MarkedSurface} {G : SurfaceGluing S} {R : Type*} [CommRing R] {u : Rˣ}
  {b : LevelBand S.punctured} {W : CutWindow G b} {w ρ κ θ c : ℝ} {p : ℂ} {s : Bool}

/-- A turning strand in the coordinates of a side. -/
lemma bandPoint_turn (hW : W.IsFingerWindow w ρ κ p) (δ : ℤˣ) (t : ℝ) :
    W.bandPoint s (t, turnY ((δ : ℤ) * (sideSign s * W.sides.sign)) θ t,
        1 / 2 + turnH (sideSign s * W.sides.sign * κ) ((δ : ℤ) * (sideSign s * W.sides.sign)) θ t) =
      (sideSign s * (w * t),
        p + Complex.exp ((θ * levelBump w (sideSign s * (w * t)) : ℝ) * Complex.I) *
          ((δ : ℤ) * ρ * (-1 + Complex.I))) := by
  have hb : levelBump w (sideSign s * (w * t)) = levelBump 1 t := by
    have hw : w ≠ 0 := hW.width_eq ▸ W.width_pos.ne'
    have h : (sideSign s * (w * t) / w) ^ 2 = t ^ 2 := by
      rw [show sideSign s * (w * t) / w = sideSign s * t by field_simp, mul_pow, sq (sideSign s),
        sideSign_mul_self, one_mul]
    simp [levelBump, h]
  have he := W.sideSign_mul_sign_sq (s := s)
  have hs : ρ / κ * κ = ρ := div_mul_cancel₀ ρ hW.ratio_pos.ne'
  refine Prod.ext (by simp [bandPoint, hW.width_eq]) (Complex.ext ?_ ?_) <;>
    simp only [bandPoint, turnY, turnH, hb, hW.unit_eq, hW.place_eq, hW.center_eq, hW.size_eq,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re,
      Complex.intCast_im, Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im,
      Complex.I_re, Complex.I_im]
  · linear_combination (-(ρ * (δ : ℤ) * (Real.cos (θ * levelBump 1 t) +
      Real.sin (θ * levelBump 1 t)))) * he
  · linear_combination (ρ / κ * κ * (δ : ℤ) * (Real.cos (θ * levelBump 1 t) -
      Real.sin (θ * levelBump 1 t))) * he + ((δ : ℤ) * (Real.cos (θ * levelBump 1 t) -
      Real.sin (θ * levelBump 1 t))) * hs

/-- Different coordinates in a slot give different points of the band. -/
lemma bandPoint_injective (W : CutWindow G b) (s : Bool) : Injective (W.bandPoint s) := by
  rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ e
  have hs : sideSign s ≠ 0 := left_ne_zero_of_mul_eq_one (sideSign_mul_self s)
  simpa [bandPoint, Complex.ext_iff, W.width_pos.ne', W.unit_pos.ne', W.size_pos.ne', hs,
    left_ne_zero_of_mul_eq_one W.sides.sign_sq] using e

/-- The points of two turning strands in the coordinates of a side. -/
lemma sideSet_turnPlaces (hW : W.IsFingerWindow w ρ κ p) (hc : c = 1 ∨ c = -1) :
    W.sideSet (turnPlaces w ρ p θ) s = coordSet (fun i : Fin 0 => i.elim0)
      (pairStrands (turnY c θ) (turnH (sideSign s * W.sides.sign * κ) c θ)) := by
  set e := sideSign s * W.sides.sign
  have he : e * e = 1 := W.sideSign_mul_sign_sq
  have hw : 0 < w := hW.width_eq ▸ W.width_pos
  have hneg : ∀ t, turnY (-c) θ t = -turnY c θ t ∧
      1 / 2 + turnH (e * κ) (-c) θ t = 1 / 2 - turnH (e * κ) c θ t := fun t => by
    constructor <;> simp only [turnY, turnH] <;> ring
  ext ⟨x, y, z⟩
  rw [mem_coordSet_pairStrands]
  constructor
  · rintro ⟨hx, δ, x', hx', h⟩
    obtain rfl : sideSign s * (w * x) = x' := by
      simpa [bandPoint, hW.width_eq] using congrArg Prod.fst h
    have hx1 : x ≤ 1 := by
      refine le_of_mul_le_mul_left ?_ hw
      obtain ⟨h1, h2⟩ := hx'
      cases s <;> simp [sideSign] at h1 h2 ⊢ <;> linarith
    rw [← bandPoint_turn hW δ x] at h
    obtain ⟨hy, hz⟩ := Prod.mk.inj (Prod.mk.inj (W.bandPoint_injective s h)).2
    refine ⟨x, ⟨hx, hx1⟩, ?_⟩
    have hd : ((δ : ℤ) : ℝ) * e = c ∨ ((δ : ℤ) : ℝ) * e = -c := by
      rcases Int.units_eq_one_or δ with rfl | rfl <;>
        rcases mul_self_eq_one_iff.1 he with h | h <;> rcases hc with rfl | rfl <;> simp [h]
    rcases hd with h | h <;> rw [h] at hy hz
    · exact .inl (by rw [hy, hz])
    · exact .inr (by rw [hy, hz, (hneg x).1, (hneg x).2])
  · rintro ⟨t, ht, h⟩
    obtain ⟨δ, hδ⟩ : ∃ δ : ℤˣ, (x, y, z) = (t, turnY ((δ : ℤ) * e) θ t,
        1 / 2 + turnH (e * κ) ((δ : ℤ) * e) θ t) := by
      have hu : ∀ r : ℝ, r * r = 1 → ∃ δ : ℤˣ, ((δ : ℤ) : ℝ) * e = r := fun r hr => by
        rcases mul_self_eq_one_iff.1 he with h | h <;>
          rcases mul_self_eq_one_iff.1 hr with rfl | rfl
        exacts [⟨1, by simp [h]⟩, ⟨-1, by simp [h]⟩, ⟨-1, by simp [h]⟩, ⟨1, by simp [h]⟩]
      have hcc : c * c = 1 := by rcases hc with rfl | rfl <;> norm_num
      rcases h with h | h
      · obtain ⟨δ, hδ⟩ := hu c hcc
        exact ⟨δ, by rw [hδ, h]⟩
      · obtain ⟨δ, hδ⟩ := hu (-c) (by rw [neg_mul_neg, hcc])
        exact ⟨δ, by rw [hδ, h, (hneg t).1, (hneg t).2]⟩
    rw [hδ]
    refine ⟨ht.1, δ, _, ?_, bandPoint_turn hW δ t⟩
    have := mul_le_of_le_one_right hw.le ht.2
    have := mul_nonneg hw.le ht.1
    cases s <;> simp [sideSign] <;> constructor <;> linarith

/-- The part of two turning strands on a side, with the sign `h` at the higher point over the cut
and `l` at the other. -/
theorem sideSigned_turnPlaces (hW : W.IsFingerWindow w ρ κ p) (hc : c = 1 ∨ c = -1) {a : ℝ}
    (hθ : Real.cos θ = 1 ∨ Real.cos θ = -1)
    (hp : IsTurnPath (sideSign s * W.sides.sign * κ) c a (turnY c θ)
      (turnH (sideSign s * W.sides.sign * κ) c θ))
    {sgn : S.punctured × ℝ → ℤˣ} {h l : ℤˣ}
    (hh : sgn (b.thick ((0 : ℝ), p + ρ * (-1 + Complex.I))) = h)
    (hl : sgn (b.thick ((0 : ℝ), p - ρ * (-1 + Complex.I))) = l) :
    W.sideSigned (turnPlaces w ρ p θ) sgn s =
      pairPart (turnY c θ) (turnH (sideSign s * W.sides.sign * κ) c θ) h l := by
  set e := sideSign s * W.sides.sign
  have he : e * e = 1 := W.sideSign_mul_sign_sq
  have hs : Real.sin θ = 0 := by
    have := Real.sin_sq_add_cos_sq θ
    rcases hθ with h | h <;> rw [h] at this <;> nlinarith
  have hH0 : turnH (e * κ) c θ 0 = c * e * Real.cos θ * κ := by
    rw [turnH, levelBump_zero, mul_one, hs]; ring
  have hslot := isSlotPart_pairStrands hp.smooth.1 hp.smooth.2 hp.height hp.ne
    (right_ne_zero_of_mul hp.edge.ne') hp.small (by
      rw [(hp.exit 1 ⟨by norm_num, le_rfl⟩).2]
      exact mul_ne_zero (by rcases hc with rfl | rfl <;> norm_num)
        (mul_ne_zero (left_ne_zero_of_mul_eq_one he) hW.ratio_pos.ne'))
  refine W.sideSigned_eq hslot.isStripTangle (sideSet_turnPlaces hW hc).symm fun i j hj => ?_
  cases j
  swap
  · fin_cases i <;> simp [pairStrands, graphCurve, endTime] at hj
  -- the sign of a point by its place
  have key : ∀ δ : ℤˣ, sgn (b.thick (W.bandPoint s (0, turnY ((δ : ℤ) * e) θ 0,
      1 / 2 + turnH (e * κ) ((δ : ℤ) * e) θ 0))) =
        if ((δ : ℤ) : ℝ) * Real.cos θ = 1 then h else l := fun δ => by
    rw [bandPoint_turn hW, mul_zero, mul_zero, levelBump_zero, mul_one]
    rcases Int.units_eq_one_or δ with rfl | rfl <;> rcases hθ with e' | e' <;>
      [rw [if_pos (by simp [e'])]; rw [if_neg (by simp [e']; norm_num)];
        rw [if_neg (by simp [e']; norm_num)]; rw [if_pos (by simp [e'])]] <;>
      first | rw [← hh] | rw [← hl]
    all_goals
      refine congrArg (fun z => sgn (b.thick ((0 : ℝ), z))) (Complex.ext ?_ ?_) <;>
        simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, hs, e', sub_eq_add_neg]
  have hcc : c * c = 1 := by rcases hc with rfl | rfl <;> norm_num
  obtain ⟨δ, hδ⟩ : ∃ δ : ℤˣ, ((δ : ℤ) : ℝ) * e = c := by
    rcases mul_self_eq_one_iff.1 he with h | h <;> rcases hc with rfl | rfl
    exacts [⟨1, by simp [h]⟩, ⟨-1, by simp [h]⟩, ⟨-1, by simp [h]⟩, ⟨1, by simp [h]⟩]
  have hsign : 0 < turnH (e * κ) c θ 0 ↔ ((δ : ℤ) : ℝ) * Real.cos θ = 1 := by
    have hce : c * e = ((δ : ℤ) : ℝ) := by
      rw [← hδ, mul_assoc, he, mul_one]
    rw [hH0, hce, mul_pos_iff_of_pos_right hW.ratio_pos]
    rcases Int.units_eq_one_or δ with rfl | rfl <;> rcases hθ with e' | e' <;>
      norm_num [e']
  fin_cases i
  · have k := key δ
    rw [hδ] at k
    show (if 0 < turnH (e * κ) c θ 0 then ![h, l] else ![l, h]) 0 = _
    refine Eq.trans ?_ k.symm
    simp only [hsign]
    split_ifs <;> rfl
  · have k := key (-δ)
    rw [Units.val_neg, Int.cast_neg, neg_mul, neg_mul, hδ] at k
    have hY : turnY (-c) θ 0 = -turnY c θ 0 := by simp only [turnY]; ring
    have hH : 1 / 2 + turnH (e * κ) (-c) θ 0 = 1 / 2 - turnH (e * κ) c θ 0 := by
      simp only [turnH]; ring
    rw [hY, hH] at k
    show (if 0 < turnH (e * κ) c θ 0 then ![h, l] else ![l, h]) 1 = _
    refine Eq.trans ?_ k.symm
    simp only [hsign]
    rcases Int.units_eq_one_or δ with rfl | rfl <;> rcases hθ with e' | e' <;>
      norm_num [e']

/-- Over the cuts two turning strands have the two places at the ends of the turn. -/
lemma thick_mem_turnPlaces_iff (hw : 0 < w) (hθ : Real.cos θ = 1 ∨ Real.cos θ = -1)
    (hoff : ∀ q : ℝ × ℝ, q.1 ≠ 0 → b.toFun q ∈ G.offCut)
    (hcut : ∀ t, b.toFun (0, t) ∉ G.offCut) {z : S.punctured × ℝ} :
    ((∃ a ∈ turnPlaces w ρ p θ, b.thick a = z) ∧ z.1 ∉ G.offCut) ↔
      (z = b.thick ((0 : ℝ), p + ρ * (-1 + Complex.I)) ∨
        z = b.thick ((0 : ℝ), p - ρ * (-1 + Complex.I))) := by
  have hs : Real.sin θ = 0 := by
    have := Real.sin_sq_add_cos_sq θ
    rcases hθ with h | h <;> rw [h] at this <;> nlinarith
  have hex : Complex.exp ((θ * levelBump w 0 : ℝ) * Complex.I) = (Real.cos θ : ℂ) :=
    Complex.ext
      (by simp [Complex.exp_ofReal_mul_I_re, Complex.cos_ofReal_re, levelBump_zero])
      (by simp [Complex.exp_ofReal_mul_I_im, levelBump_zero, hs])
  constructor
  · rintro ⟨⟨_, ⟨δ, x, hx, rfl⟩, rfl⟩, hz⟩
    obtain rfl : x = 0 := by_contra fun h0 => hz (hoff (x, _) h0)
    rw [hex]
    rcases Int.units_eq_one_or δ with rfl | rfl <;> rcases hθ with e | e <;> rw [e]
    exacts [.inl (by simp), .inr (by simp [sub_eq_add_neg]),
      .inr (by simp [sub_eq_add_neg]), .inl (by simp)]
  · intro h
    have h0 : (0 : ℝ) ∈ Icc (-w) w := ⟨by linarith, hw.le⟩
    rcases h with rfl | rfl <;> refine ⟨?_, hcut _⟩ <;> rcases hθ with e | e
    exacts [⟨_, ⟨1, 0, h0, rfl⟩, by rw [hex, e]; simp⟩,
      ⟨_, ⟨-1, 0, h0, rfl⟩, by rw [hex, e]; simp⟩,
      ⟨_, ⟨-1, 0, h0, rfl⟩, by rw [hex, e]; simp [sub_eq_add_neg]⟩,
      ⟨_, ⟨1, 0, h0, rfl⟩, by rw [hex, e]; simp [sub_eq_add_neg]⟩]

open scoped Classical in
/-- Tangles that differ by an exchange across a cut have the same state sum of classes. -/
theorem classSum_eq_of_exchange (B : BandSides G b)
    (hoff : ∀ q : ℝ × ℝ, q.1 ≠ 0 → b.toFun q ∈ G.offCut)
    (hcut : ∀ t, b.toFun (0, t) ∉ G.offCut) {N : ℕ} {τ : Fin N → ℂ} {ε : ℤˣ}
    {α β : StatedTangle S.punctured} {βα ββ : ∀ k, Tangle (G.piece k).punctured}
    (hwin : IsWindow ρ p τ)
    (hpair : IsSlicePair b w (straightPart w τ ∪ exchangePart w ρ p ε)
      (straightPart w τ ∪
        straightPart w ![p + ρ * (-1 + Complex.I), p - ρ * (-1 + Complex.I)]) α β)
    (hα : G.IsPreimage α.toTangle βα) (hβ : G.IsPreimage β.toTangle ββ) :
    (G.classSum u α βα : ⨂[R] k, StatedSkeinAlgebra (G.piece k).puncturedOrientation u) =
      G.classSum u β ββ := by
  obtain ⟨W, κ, -, rfl, hpl, hun, hce, hκ, hsize, hτ⟩ :=
    exists_sliceWindow B hpair.width_pos hwin
  have hW : W.IsFingerWindow W.width ρ κ p :=
    ⟨rfl, hun, hpl, hce, by rw [eq_div_iff (by linarith [hκ.1]), mul_comm]; exact hsize,
      hwin.radius_pos, by linarith [hκ.1]⟩
  have hK := W.avoids_sliceRest hτ α
  have hKβ : sliceRest b W.width τ β = sliceRest b W.width τ α := by
    rw [sliceRest, sliceRest, hpair.outside]
  have sα := support_eq_sliceRest hpair.left
  have sβ := support_eq_sliceRest hpair.right
  rw [exchangePart_eq] at sα
  rw [straightPair_eq, hKβ] at sβ
  obtain ⟨C, hC⟩ := exists_outerSet (K := sliceRest b W.width τ α) hα
    (fun q hq => sα.ge (.inl hq))
  set y := b.thick ((0 : ℝ), p + ρ * (-1 + Complex.I))
  set y' := b.thick ((0 : ℝ), p - ρ * (-1 + Complex.I))
  have hyy : y ≠ y' := fun e => by
    have := congrArg Prod.snd e
    simp [y, y', LevelBand.thick] at this
    linarith [hwin.radius_pos]
  have houtK : ∀ {r : ℝ}, r ∈ Ioo (-(W.size / 2)) (W.size / 2) → ∀ z : ℂ, z.im = p.im + r →
      b.thick ((0 : ℝ), z) ∉ C := fun {r} hr z hz h => by
    obtain ⟨⟨q, hq, e⟩, -⟩ := (hC _).1 h
    refine hK q hq ?_ ?_
    · rw [e]
      exact ⟨_, ⟨⟨by linarith [W.width_pos], W.width_pos.le⟩, trivial⟩, rfl⟩
    · rw [show q.height = q.proj.2 from rfl, e]
      show z.im ∈ Ioo _ _
      rw [hz, hce]
      exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hρ2 : ρ < W.size / 2 := by nlinarith [hκ.2, W.size_pos]
  have hy : y ∉ C := houtK ⟨by linarith [hwin.radius_pos, W.size_pos], hρ2⟩ _ (by simp)
  have hy' : y' ∉ C := houtK (r := -ρ) ⟨by linarith, by linarith [hwin.radius_pos, W.size_pos]⟩ _
    (by simp; ring)
  set g : Bool → ℝ := fun s => sideSign s * W.sides.sign * κ
  set c : ℝ := ((ε : ℤ) : ℝ)
  have hc : c = 1 ∨ c = -1 := by rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [c]
  have hcos : Real.cos (Real.pi * c) = -1 := by
    rcases hc with h | h <;> simp [h, Real.cos_pi]
  have hg : ∀ s, |g s| ∈ Ioo (1 / 8 : ℝ) (1 / 4) := fun s => by
    rcases mul_self_eq_one_iff.1 (W.sideSign_mul_sign_sq (s := s)) with h | h <;>
      simp only [g, h] <;> rw [abs_mul] <;> simp [abs_of_pos (show 0 < κ by linarith [hκ.1])] <;>
      constructor <;> linarith [hκ.1, hκ.2]
  set s₀ : Bool := decide (W.sides.sign * c = 1)
  have hs₀ : ∀ s, (if s = s₀ then (1 : ℝ) else -1) = c * (sideSign s * W.sides.sign) := fun s => by
    rcases hc with h | h <;> rcases mul_self_eq_one_iff.1 W.sides.sign_sq with h' | h' <;>
      cases s <;> simp [s₀, h, h', sideSign] <;> norm_num
  have hκ0 : 0 < κ := by linarith [hκ.1]
  have hp : ∀ s, IsTurnPath (g s) c (if s = s₀ then -(1 / 16) else 1 / 16)
      (turnY c (Real.pi * c)) (turnH (g s) c (Real.pi * c)) := fun s => by
    refine isTurnPath_turn (hg s) hc (.inr rfl) ?_
    have e := hs₀ s
    rw [hcos, show c * g s = c * (sideSign s * W.sides.sign) * κ by simp only [g]; ring, ← e]
    split_ifs <;> linarith
  have hp' : ∀ s, IsTurnPath (g s) c (if s = s₀ then 1 / 16 else -(1 / 16))
      (turnY c 0) (turnH (g s) c 0) := fun s => by
    refine isTurnPath_turn (hg s) hc (.inl rfl) ?_
    have e := hs₀ s
    rw [Real.cos_zero, show c * g s = c * (sideSign s * W.sides.sign) * κ by simp only [g]; ring,
      ← e]
    split_ifs <;> linarith
  rw [classSum_eq_sum_sum_value W hK hα sα hC hyy hy hy' fun z =>
      (thick_mem_turnPlaces_iff hpair.width_pos (.inr hcos) hoff hcut).symm,
    classSum_eq_sum_sum_value W hK hβ sβ hC hyy hy hy' fun z =>
      (thick_mem_turnPlaces_iff hpair.width_pos (.inl Real.cos_zero) hoff hcut).symm]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [endSign_congr hpair.ends]
  set σ := endSign β (extend Subtype.val f 1)
  have hsgn : ∀ a a' : ℤˣ, update (update σ y' a') y a y = a ∧
      update (update σ y' a') y a y' = a' := fun a a' =>
    ⟨update_self .., by rw [update_of_ne hyy.symm, update_self]⟩
  have eα : ∀ a a' : ℤˣ, W.sideSigned (turnPlaces W.width ρ p (Real.pi * c))
      (update (update σ y' a') y a) =
        fun s => pairPart (turnY c (Real.pi * c)) (turnH (g s) c (Real.pi * c)) a a' :=
    fun a a' => funext fun s =>
      sideSigned_turnPlaces hW hc (.inr hcos) (hp s) (hsgn a a').1 (hsgn a a').2
  have eβ : ∀ a a' : ℤˣ, W.sideSigned (turnPlaces W.width ρ p 0)
      (update (update σ y' a') y a) =
        fun s => pairPart (turnY c 0) (turnH (g s) c 0) a a' :=
    fun a a' => funext fun s =>
      sideSigned_turnPlaces hW hc (.inl Real.cos_zero) (hp' s) (hsgn a a').1 (hsgn a a').2
  simp only [eα, eβ]
  have hcy : y.1 ∉ G.offCut ∧ y'.1 ∉ G.offCut := ⟨hcut _, hcut _⟩
  refine SlotPair.sum_exchange_turnPath s₀ hg (fun _ => hc) hp hp' (fun a a' => ?_) fun a a' => ?_
  · have h := (W.isFilled_update (u := u) (R := R) hK hα sα hC hy hy' hcy.1 hcy.2
      (extend Subtype.val f 1) a a').1
    rwa [endSign_congr hpair.ends, eα] at h
  · have h := (W.isFilled_update (u := u) (R := R) hK hβ sβ hC hy hy' hcy.1 hcy.2
      (extend Subtype.val f 1) a a').1
    rwa [eβ] at h

end CutWindow

end Canon.Skein.Splitting

end
