import Canon.Other.Proofs.Lemmas.TQFT.BHMV.TurnedBunch

/-!
# The bunch from the handle up to a hole, as a turned lower curve

The half turn about the holes `1` to `i + 1` carries the segment below the hole `1` to a curve
that runs from the hole `i + 1` on its right down below it. So the conjugate of an operator adding
the upright loops over that segment by the half turn of the state space has the sectors of the
bunch of legs from the handle up to the middle of the hole `i + 1`.

On the way, in the frame before the turn, the near end of the loop goes round the left of the hole
`1` while the far end goes up the middle circle of the annulus beside it.

## Main results

* `Canon.BHMVPlanar.vector_eq_of_conj_lowerKind`: the conjugate adds the loop round the bunch;
* `Canon.BHMVPlanar.hasBunchSectors_conj_lowerKind`: it has the sectors of the bunch.
-/

noncomputable section

open Set Function
open Canon.PlanarMatching (petalSize)
open Canon.StrandShift (bundleEnd)
open scoped Manifold ContDiff Real

namespace Canon.BHMVPlanar

open Skein.LineKink (Space)
open SegmentSlide (uprightSupport)
open StandardSurface (centreBetween holesTurnSymmetry)

variable {g i : ℕ}

/-- The widened turn is odd about its centre. -/
theorem wideTurn_reflect (n : ℤ) (w : ℝ × ℝ) :
    wideTurn i n (2 * centreBetween 1 (i + 2) - w.1, -w.2) =
      (2 * centreBetween 1 (i + 2) - (wideTurn i n w).1, -(wideTurn i n w).2) := by
  have e : (2 * centreBetween 1 (i + 2) - w.1 - centreBetween 1 (i + 2)) ^ 2 + (-w.2) ^ 2 =
      (w.1 - centreBetween 1 (i + 2)) ^ 2 + w.2 ^ 2 := by ring
  simp only [wideTurn, radialTurn, e]
  ext <;> simp only <;> ring

/-- The preimage of the bottom of the middle circle is its left. -/
theorem wideTurn_middle {v : ℝ} (hv : v ^ 2 ≤ 36 / 25) :
    wideTurn i (-1) (centreBetween 1 (i + 2) - v,
        -√((wideInner i ^ 2 + wideOuter i ^ 2) / 2 - v ^ 2)) =
      (centreBetween 1 (i + 2) - √((wideInner i ^ 2 + wideOuter i ^ 2) / 2 - v ^ 2), v) := by
  have h0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  simp only [wideTurn, radialTurn, sub_sub_cancel_left, neg_sq, (middle_root hv).2.1,
    add_sub_cancel]
  rw [show ((wideInner i ^ 2 + wideOuter i ^ 2) / 2 - wideInner i ^ 2) /
      (wideOuter i ^ 2 - wideInner i ^ 2) = 1 / 2 by
    rw [div_eq_iff (by rw [wideOuter, wideInner]; nlinarith)]; ring, smoothTransition_half]
  push_cast
  rw [show π * -1 * (1 - 1 / 2) = -(π / 2) by ring]
  simp [sub_eq_add_neg]

/-- A segment on one side of the band through the holes lies in the region. -/
theorem segment_subset_planarRegion_side {p q : ℝ × ℝ}
    (hp : p.1 ^ 2 + p.2 ^ 2 < (3 * (g : ℝ) + 2) ^ 2)
    (hq : q.1 ^ 2 + q.2 ^ 2 < (3 * (g : ℝ) + 2) ^ 2) {C S m : ℝ} {σ : Set ℝ}
    (hσ : Convex ℝ σ) (hpσ : p.1 ∈ σ) (hqσ : q.1 ∈ σ) (hpl : m ≤ p.1 * C + p.2 * S)
    (hql : m ≤ q.1 * C + q.2 * S)
    (hk : ∀ z : ℝ × ℝ, z.1 ∈ σ → m ≤ z.1 * C + z.2 * S →
      ∀ k : Fin g, 1 < (z.1 - 3 * ((k : ℝ) + 1)) ^ 2 + z.2 ^ 2) :
    segment ℝ p q ⊆ planarRegion g := by
  rintro _ ⟨u, v, hu, hv, huv, rfl⟩
  refine mem_planarRegion.2 ⟨?_, hk _ ?_ ?_⟩
  · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    obtain rfl : u = 1 - v := by linarith
    rcases hv.eq_or_lt with e | e
    · simpa [← e] using hp
    · nlinarith [mul_pos e (sub_pos.2 hq), mul_nonneg hu (sub_pos.2 hp).le,
        mul_nonneg (mul_nonneg hu hv) (add_nonneg (sq_nonneg (p.1 - q.1)) (sq_nonneg (p.2 - q.2)))]
  · simpa using hσ hpσ hqσ hu hv huv
  · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    obtain rfl : u = 1 - v := by linarith
    linarith [mul_le_mul_of_nonneg_left hpl hu, mul_le_mul_of_nonneg_left hql hv]

/-- Segments that a line through a direction keeps off the hole `1`, near it, lie in the region. -/
theorem segment_subset_planarRegion_beside {p q : ℝ × ℝ}
    (hp : p.1 ^ 2 + p.2 ^ 2 < (3 * (g : ℝ) + 2) ^ 2)
    (hq : q.1 ^ 2 + q.2 ^ 2 < (3 * (g : ℝ) + 2) ^ 2) {C S : ℝ} (hCS : C ^ 2 + S ^ 2 = 1)
    (hpx : p.1 ∈ Icc (81 / 20 : ℝ) (79 / 10)) (hqx : q.1 ∈ Icc (81 / 20 : ℝ) (79 / 10))
    (hpl : 101 / 100 ≤ (p.1 - 6) * C + p.2 * S) (hql : 101 / 100 ≤ (q.1 - 6) * C + q.2 * S) :
    segment ℝ p q ⊆ planarRegion g :=
  segment_subset_planarRegion_side hp hq (C := C) (S := S) (m := 101 / 100 + 6 * C)
    (convex_Icc _ _) hpx hqx (by linarith) (by linarith) fun z hz hl k => by
      rcases lt_trichotomy (k : ℕ) 1 with e | e | e
      · obtain e : (k : ℕ) = 0 := by omega
        rw [e]; push_cast; nlinarith [hz.1]
      · rw [e]; push_cast
        norm_num
        nlinarith [sq_nonneg ((z.1 - 6) * S - z.2 * C)]
      · have : (2 : ℝ) ≤ (k : ℕ) := by exact_mod_cast e
        nlinarith [hz.2, sq_nonneg z.2]

/-- Segments above, or below, all the holes lie in the region. -/
theorem segment_subset_planarRegion_off {p q : ℝ × ℝ}
    (hp : p.1 ^ 2 + p.2 ^ 2 < (3 * (g : ℝ) + 2) ^ 2)
    (hq : q.1 ^ 2 + q.2 ^ 2 < (3 * (g : ℝ) + 2) ^ 2) {S : ℝ} (hS : S ^ 2 = 1)
    (hpl : 101 / 100 ≤ p.2 * S) (hql : 101 / 100 ≤ q.2 * S) :
    segment ℝ p q ⊆ planarRegion g :=
  segment_subset_planarRegion_side hp hq (C := 0) (S := S) (m := 101 / 100) convex_univ
    trivial trivial (by linarith) (by linarith) fun z _ hl k => by
      nlinarith [sq_nonneg (z.1 - 3 * ((k : ℝ) + 1))]

section Slides

variable {K : Type*} [Field K] {A : Kˣ} {N Z : ℝ → ℝ}
  (hN : ContDiff ℝ ∞ N) (hN' : ∀ x, 0 < deriv N x) (hZ : ContDiff ℝ ∞ Z)
  (hZ' : ∀ x, 0 < deriv Z x) (hN0 : N (-1) = 0) (hN1 : N 1 = 1) (hZ0 : Z 0 = 1 / 2)
  (hZmem : ∀ x ∈ Icc (-1 : ℝ) 1, Z x ∈ Ioo (0 : ℝ) 1)
  {b : Fin (g + 1) → ℕ} {y₀ y₁ : ℝ} {L' : FramedLink (𝓡 3) (standardHandlebodyUnion [g + 1])}
  (hi : i + 2 ≤ g + 1)
  (hL' : ∀ x ∈ (inSpace L').image, levelMap (wideTurn i 1) x ∈ legSpan b y₀)
  (hy₀ : -(26 / 25) < y₀) (hy₁ : y₁ ∈ Ioo y₀ (-(101 / 100)))

include hy₀ hy₁ in
/-- The circle near the hole `1` lies in the disc that turns rigidly. -/
theorem wideTurn_circle {q : ℝ × ℝ} (hq : (q.1 - 6) ^ 2 + q.2 ^ 2 = y₁ ^ 2) :
    wideTurn i 1 q = (12 + 3 * (i : ℝ) - q.1, -q.2) ∧ |q.1 - 6| ≤ -y₁ ∧ |q.2| ≤ -y₁ := by
  have hi₁ : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have h1 : |q.1 - 6| ≤ -y₁ := abs_le_of_sq_le_sq (by nlinarith) (by linarith [hy₁.2])
  have h2 : |q.2| ≤ -y₁ := abs_le_of_sq_le_sq (by nlinarith) (by linarith [hy₁.2])
  refine ⟨?_, h1, h2⟩
  rw [wideTurn_one_of_le i (by
    rw [centreBetween_one, wideInner]
    nlinarith [abs_le.1 h1, hy₁.1, hy₁.2]), centreBetween_one]
  ext <;> simp
  ring

include hi hL' hy₀ hy₁ in
/-- The preimage of a span misses the circle near the hole `1`. -/
theorem circle_notMem {q : ℝ × ℝ} (hq : (q.1 - 6) ^ 2 + q.2 ^ 2 = y₁ ^ 2) :
    ∀ x ∈ (inSpace L').image, (x 0, x 1) ≠ q := fun x hx e => by
  obtain ⟨hw, h1, h2⟩ := wideTurn_circle (i := i) hy₀ hy₁ hq
  have e0 : levelMap (wideTurn i 1) x 0 = 12 + 3 * (i : ℝ) - q.1 := by simp [e, hw]
  have e1 : levelMap (wideTurn i 1) x 1 = -q.2 := by simp [e, hw]
  rcases lt_or_ge y₀ (-q.2) with h | h
  · obtain ⟨-, -, -, -, hrow, -⟩ := legSpan_spec (hL' x hx)
    obtain ⟨r, hr⟩ := hrow (e1 ▸ h) (by rw [e1]; linarith [(abs_le.1 h2).1, hy₁.1])
    have := (petalRow_clear b r).2.2 ⟨i + 1, by omega⟩
    rw [← hr, e0, petalCentre_turned hi,
      show 12 + 3 * (i : ℝ) - q.1 - (6 + 3 * (i : ℝ)) = -(q.1 - 6) by ring, abs_neg] at this
    linarith [hy₁.1]
  · linarith [(abs_le.1 h2).2, hy₁.1]

include hN hN' hZ hZ' hN0 hN1 hZ0 hZmem hi hL' hy₀ hy₁

/-- A slide with the far end below the span in the original frame and the near end on the circle
near the hole `1`. -/
theorem exists_slide_round {c₁ : ℝ} (hc₁ : c₁ ≠ 0) (γ Q : ℝ → ℝ × ℝ) (hγ : ContDiff ℝ ∞ γ)
    (hQ : ContDiff ℝ ∞ Q) (hlow : ∀ s ∈ Icc (0 : ℝ) 1, (γ s).2 < -(3 / 2))
    (hcirc : ∀ s ∈ Icc (0 : ℝ) 1, ((Q s).1 - 6) ^ 2 + (Q s).2 ^ 2 = y₁ ^ 2)
    (hseg : ∀ s ∈ Icc (0 : ℝ) 1,
      segment ℝ (wideTurn i (-1) (γ s)) (Q s) ⊆ planarRegion (g + 1))
    (X₁ : FramedLink (𝓡 3) (standardHandlebodyUnion [g + 1]))
    (hX₁ : (inSpace X₁).support =
      uprightSupport N Z (wideTurn i (-1) (γ 0)) (Q 0) c₁ ∪ (inSpace L').support) :
    ∃ X₂ : FramedLink (𝓡 3) (standardHandlebodyUnion [g + 1]), (inSpace X₂).support =
      uprightSupport N Z (wideTurn i (-1) (γ 1)) (Q 1) c₁ ∪ (inSpace L').support ∧
      bhmvStateSpace.vector K A X₁ = bhmvStateSpace.vector K A X₂ := by
  have hback : ∀ w, wideTurn i 1 (wideTurn i (-1) w) = w := fun w => by
    simpa using wideTurn_neg_wideTurn i (-1) w
  refine SegmentSlide.exists_slide_vector hN hN' hZ hZ' hN0 hN1 hZ0 hZmem
    (fun x hx => by simpa using (hL' x hx).1)
    (P := fun s => wideTurn i (-1) (γ s)) ((contDiff_wideTurn i (-1)).comp hγ) hQ
    (fun s hs e => ?_) hseg (fun s hs x hx e => ?_)
    (fun s hs => circle_notMem hi hL' hy₀ hy₁ (hcirc s hs)) hc₁ hc₁ hX₁
  · obtain ⟨hw, -, h2⟩ := wideTurn_circle (i := i) hy₀ hy₁ (hcirc s hs)
    have e' := congrArg (fun w => (wideTurn i 1 w).2) e
    simp only [hback, hw] at e'
    linarith [hlow s hs, (abs_le.1 h2).2, hy₁.1]
  · have h := (legSpan_spec (hL' x hx)).2.2.1
    simp [e, hback] at h
    linarith [hlow s hs]

omit hN hN' hZ hZ' hN0 hN1 hZ0 hZmem hL' hy₀ hy₁ in
/-- Points near the disc of the turn below the holes lie in the disc of the handlebody. -/
theorem sq_lt_of_below {x y : ℝ} (hx : x ∈ Icc (4 : ℝ) (3 * (i : ℝ) / 2 + 36 / 5))
    (hy : y ∈ Icc (-(3 * (i : ℝ) / 2 + 57 / 25)) 0) :
    x ^ 2 + y ^ 2 < (3 * ((g + 1 : ℕ) : ℝ) + 2) ^ 2 := by
  have hi₁ : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hig : (i : ℝ) + 1 ≤ g := by exact_mod_cast (show i + 1 ≤ g by omega)
  push_cast
  nlinarith [hx.1, hx.2, hy.1, hy.2]

/-- The loop that the operator adds to the preimage of a span, from far below the annulus to near
the bottom of the hole `1`. -/
theorem exists_lower_far {T : Module.End K (bhmvStateSpace K A [g + 1])}
    (hT : (lowerKind (g := g + 1) (k := 1) (by omega)).Adds T) :
    ∃ (X : FramedLink (𝓡 3) (standardHandlebodyUnion [g + 1])) (κ : ℝ), κ ≠ 0 ∧
      (inSpace X).support =
        uprightSupport N Z (6, -(wideOuter i + 1 / 2)) (6, y₁) κ ∪ (inSpace L').support ∧
      T (bhmvStateSpace.vector K A L') = bhmvStateSpace.vector K A X := by
  have hi₁ : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hig : (i : ℝ) + 1 ≤ g := by exact_mod_cast (show i + 1 ≤ g by omega)
  have hh : StandardSurface.holeAbscissa 1 = (6 : ℝ) := by
    norm_num [StandardSurface.holeAbscissa]
  have hrim : wideOuter i + 1 / 2 < StandardSurface.rim (g + 1) 6 := by
    refine Real.lt_sqrt_of_sq_lt ?_
    rw [wideOuter]; push_cast; nlinarith
  refine SegmentSlide.exists_upright_of_adds (κ := lowerKind (g := g + 1) (k := 1) (by omega))
    hN hN' hZ hZ' hN0 hN1 hZ0 hZmem (fun x hx => by simpa using (hL' x hx).1) rfl hT
    (h := 6) (p := -(wideOuter i + 1 / 2)) (q := y₁) (a := -wideOuter i) (b := -(21 / 20))
    (by linarith) (by rw [wideOuter]; linarith) (by linarith [hy₁.1])
    (fun U hU hin => ⟨hU.trans hh.symm, fun t ht => ⟨?_, (hin t ht).2⟩⟩)
    (fun U _ h₁ h₂ x hx e₀ e₁ => ?_) (fun x hx e => ?_)
    (circle_notMem hi hL' hy₀ hy₁ (q := (6, y₁)) (by simp))
  · rw [hh]
    exact ⟨by linarith [(hin t ht).1.1], by linarith [(hin t ht).1.2, hy₁.2]⟩
  · have e2 : x 2 = 1 / 2 := by simpa using (hL' x hx).1
    refine ⟨h₁ ?_, e2 ▸ h₂⟩
    replace e₀ : x 0 = 6 := e₀.trans hh
    obtain ⟨-, -, hlo, -, hrow, -⟩ := legSpan_spec (hL' x hx)
    have hc := centreBetween_one i
    rcases le_or_gt ((x 0 - centreBetween 1 (i + 2)) ^ 2 + x 1 ^ 2) (wideInner i ^ 2)
      with hin | hout
    · rw [e₀] at hin
      have hturn := wideTurn_one_of_le i (w := ((6 : ℝ), x 1)) hin
      simp [hturn, e₀, hc] at hrow
      rw [hc, wideInner] at hin
      refine ⟨(abs_le.1 (abs_le_of_sq_le_sq (by rw [wideOuter]; nlinarith)
        (by rw [wideOuter]; linarith))).1, ?_⟩
      by_contra! h
      obtain ⟨r, hr⟩ := hrow (by linarith [e₁.2, hy₁.1, hy₁.2]) (by linarith)
      have := (petalRow_clear b r).2.2 ⟨i + 1, by omega⟩
      rw [petalCentre_turned hi, ← hr] at this
      ring_nf at this
      norm_num at this
    · have hneg : x 1 < 0 := lt_trans e₁.2 (by norm_num)
      rw [e₀, hc, wideInner] at hout
      refine ⟨?_, by nlinarith⟩
      rcases le_or_gt (wideOuter i ^ 2) ((x 0 - centreBetween 1 (i + 2)) ^ 2 + x 1 ^ 2) with ho | ho
      · simp [wideTurn_of_le i 1 (w := (x 0, x 1)) ho] at hlo
        rw [wideOuter]; linarith
      · exact (abs_le.1 (abs_le_of_sq_le_sq (by nlinarith) (by rw [wideOuter]; linarith))).1
  · obtain ⟨e₀, e₁⟩ := Prod.ext_iff.1 e
    dsimp only at e₀ e₁
    have ho : wideOuter i ^ 2 ≤ (x 0 - centreBetween 1 (i + 2)) ^ 2 + x 1 ^ 2 := by
      rw [e₀, e₁, centreBetween_one, wideOuter]; nlinarith
    have hlo := (legSpan_spec (hL' x hx)).2.2.1
    rw [levelMap_one, wideTurn_of_le i 1 (w := (x 0, x 1)) ho] at hlo
    dsimp only at hlo
    rw [e₁] at hlo
    rw [wideOuter] at hlo
    linarith

omit hN hN' hZ hZ' hN0 hN1 hZ0 hZmem hi hL' hy₀ hy₁ in
/-- For one hole the preimage of a point below it is as far from it. -/
theorem sq_wideTurn_single (ρ : ℝ) :
    ((wideTurn 0 (-1) (6, -ρ)).1 - 6) ^ 2 + (wideTurn 0 (-1) (6, -ρ)).2 ^ 2 = ρ ^ 2 := by
  have hc : centreBetween 1 (0 + 2) = (6 : ℝ) := by rw [centreBetween_one]; norm_num
  have h := sq_radialTurn (c := centreBetween 1 (0 + 2)) (θ := fun r => π * ((-1 : ℤ) : ℝ) *
    (1 - Real.smoothTransition ((r - wideInner 0 ^ 2) / (wideOuter 0 ^ 2 - wideInner 0 ^ 2))))
    ((6 : ℝ), -ρ)
  rw [hc] at h
  rw [wideTurn, hc]
  exact h.trans (by ring)

omit hN hN' hZ hZ' hN0 hN1 hZ0 hZmem hL' in
/-- For one hole the radial segments from near it lie in the region. -/
theorem segment_single {ρ : ℝ} (hρ : ρ ∈ Icc (8 / 5 : ℝ) (57 / 25)) :
    segment ℝ (wideTurn 0 (-1) (6, -ρ))
      (6 + -y₁ / ρ * ((wideTurn 0 (-1) (6, -ρ)).1 - 6), -y₁ / ρ * (wideTurn 0 (-1) (6, -ρ)).2) ⊆
        planarRegion (g + 1) := by
  have hig : (1 : ℝ) ≤ g := by exact_mod_cast (show 1 ≤ g by omega)
  have hc : centreBetween 1 (0 + 2) = (6 : ℝ) := by rw [centreBetween_one]; norm_num
  have hsq := sq_wideTurn_single ρ
  set w := wideTurn 0 (-1) (6, -ρ) with hw
  intro z hz
  obtain ⟨t, ht, rfl⟩ := (segment_eq_image' ℝ _ _).subset hz
  obtain ⟨hρ₀, hρ₁⟩ := hρ
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = 1 - t + t * (-y₁ / ρ) := ⟨_, rfl⟩
  have e : w + t • (((6 + -y₁ / ρ * (w.1 - 6), -y₁ / ρ * w.2) : ℝ × ℝ) - w) =
      ((6 + σ * (w.1 - 6), σ * w.2) : ℝ × ℝ) := by
    rw [hσ]; ext <;> simp <;> ring
  dsimp only
  rw [e]
  have hk₀ : 0 ≤ -y₁ / ρ := div_nonneg (by linarith [hy₁.2]) (by linarith)
  have hk₁ : -y₁ / ρ ≤ 1 := by rw [div_le_one (by linarith)]; linarith [hy₁.1]
  have hkρ : -y₁ / ρ * ρ = -y₁ := div_mul_cancel₀ _ (by linarith)
  have hσ₀ : 0 ≤ σ := by rw [hσ]; nlinarith [ht.1, ht.2]
  have hσ₁ : σ ≤ 1 := by rw [hσ]; nlinarith [ht.1, ht.2]
  have hlo : -y₁ ≤ σ * ρ := by
    rw [hσ, add_mul, mul_assoc t, hkρ]
    nlinarith [ht.2, hy₁.1]
  have hd : (σ * (w.1 - 6)) ^ 2 + (σ * w.2) ^ 2 = (σ * ρ) ^ 2 := by
    linear_combination σ ^ 2 * hsq
  have hx : |σ * (w.1 - 6)| ≤ 89 / 50 := by
    rcases le_or_gt (89 / 50) ρ with hh | hh
    · rw [hw, wideTurn_of_le 0 _ (by rw [hc, wideOuter]; norm_num; nlinarith)]
      norm_num
    · exact abs_le_of_sq_le_sq
        (by nlinarith [sq_nonneg (σ * w.2), mul_nonneg hσ₀ (show 0 ≤ ρ by linarith),
          mul_le_of_le_one_left (show 0 ≤ ρ by linarith) hσ₁]) (by norm_num)
  obtain ⟨hx₀, hx₁⟩ := abs_le.1 hx
  have hz₂ : (σ * w.2) ^ 2 ≤ (57 / 25) ^ 2 := by
    nlinarith [sq_nonneg (σ * (w.1 - 6)), mul_nonneg hσ₀ (show 0 ≤ ρ by linarith),
      mul_le_of_le_one_left (show 0 ≤ ρ by linarith) hσ₁]
  refine mem_planarRegion.2 ⟨?_, fun k => ?_⟩ <;> dsimp only
  · have : (σ * ρ) ^ 2 ≤ (57 / 25) ^ 2 := pow_le_pow_left₀ (by linarith [hy₁.2])
      ((mul_le_of_le_one_left (by linarith) hσ₁).trans hρ₁) 2
    push_cast; nlinarith
  · rcases lt_trichotomy (k : ℕ) 1 with e | e | e
    · obtain e : (k : ℕ) = 0 := by omega
      rw [e]; push_cast; nlinarith [sq_nonneg (σ * w.2)]
    · rw [e]; push_cast; norm_num; nlinarith [hy₁.2]
    · have : (2 : ℝ) ≤ (k : ℕ) := by exact_mod_cast e
      nlinarith [sq_nonneg (σ * w.2)]

/-- For one hole the ends go round it together. -/
theorem exists_lower_single (hi0 : i = 0) {c₁ : ℝ} (hc₁ : c₁ ≠ 0)
    {X₀ : FramedLink (𝓡 3) (standardHandlebodyUnion [g + 1])}
    (hX₀ : (inSpace X₀).support =
      uprightSupport N Z (6, -(wideOuter i + 1 / 2)) (6, y₁) c₁ ∪ (inSpace L').support) :
    ∃ X₁ : FramedLink (𝓡 3) (standardHandlebodyUnion [g + 1]), (inSpace X₁).support =
      uprightSupport N Z (6, 8 / 5) (6, -y₁) c₁ ∪ (inSpace L').support ∧
      bhmvStateSpace.vector K A X₀ = bhmvStateSpace.vector K A X₁ := by
  subst hi0
  have hc : centreBetween 1 (0 + 2) = (6 : ℝ) := by rw [centreBetween_one]; norm_num
  set ρ : ℝ → ℝ := fun s => 97 / 50 + 17 / 50 * Real.cos (π * s) with hρ
  have hρb : ∀ s, ρ s ∈ Icc (8 / 5 : ℝ) (57 / 25) := fun s => by
    simp only [hρ, mem_Icc]
    constructor <;> linarith [Real.neg_one_le_cos (π * s), Real.cos_le_one (π * s)]
  have hρs : ContDiff ℝ ∞ ρ := by fun_prop
  have hρ0 : ∀ s, ρ s ≠ 0 := fun s => by linarith [(hρb s).1]
  set P : ℝ → ℝ × ℝ := fun s => wideTurn 0 (-1) (6, -ρ s) with hP
  have hPs : ContDiff ℝ ∞ P := (contDiff_wideTurn 0 (-1)).comp (contDiff_const.prodMk hρs.neg)
  set Q : ℝ → ℝ × ℝ := fun s => (6 + -y₁ / ρ s * ((P s).1 - 6), -y₁ / ρ s * (P s).2) with hQ
  have hQs : ContDiff ℝ ∞ Q :=
    ((contDiff_const.add ((contDiff_const.div hρs hρ0).mul (hPs.fst.sub contDiff_const))).prodMk
      ((contDiff_const.div hρs hρ0).mul hPs.snd))
  have hend : P 0 = (6, -(wideOuter 0 + 1 / 2)) ∧ Q 0 = (6, y₁) ∧ P 1 = (6, 8 / 5) ∧
      Q 1 = (6, -y₁) := by
    have h0 : ρ 0 = 57 / 25 := by simp [hρ]; norm_num
    have h1 : ρ 1 = 8 / 5 := by simp [hρ]; norm_num
    have hP0 : P 0 = (6, -(57 / 25)) := by
      simp only [hP, h0]
      exact wideTurn_of_le 0 _ (by rw [hc, wideOuter]; norm_num)
    have hP1 : P 1 = (6, 8 / 5) := by
      simp only [hP, h1]
      have e := wideTurn_one_of_le 0 (w := ((6 : ℝ), 8 / 5)) (by rw [hc, wideInner]; norm_num)
      rw [hc, show (2 * (6 : ℝ) - ((6 : ℝ), (8 / 5 : ℝ)).1) = 6 by norm_num] at e
      rw [← e, wideTurn_neg_wideTurn]
    refine ⟨?_, ?_, hP1, ?_⟩
    · rw [hP0, wideOuter]; norm_num
    · simp only [hQ, hP0, h0]; ext <;> simp
    · simp only [hQ, hP1, h1]; ext <;> simp
  obtain ⟨X₁, hX₁, e₁⟩ := exists_slide_round (A := A) hN hN' hZ hZ' hN0 hN1 hZ0 hZmem
    hi hL' hy₀ hy₁ hc₁ (fun s => ((6 : ℝ), -ρ s)) Q (contDiff_const.prodMk hρs.neg) hQs
    (fun s _ => by dsimp only; linarith [(hρb s).1])
    (fun s _ => by
      have e : -y₁ / ρ s * ρ s = -y₁ := div_mul_cancel₀ _ (hρ0 s)
      show (6 + -y₁ / ρ s * ((P s).1 - 6) - 6) ^ 2 + (-y₁ / ρ s * (P s).2) ^ 2 = y₁ ^ 2
      linear_combination (-y₁ / ρ s) ^ 2 * sq_wideTurn_single (ρ s) +
        (-y₁ / ρ s * ρ s - y₁) * e)
    (fun s _ => segment_single hi hy₀ hy₁ (hρb s))
    X₀ (by
      show (inSpace X₀).support = uprightSupport N Z (P 0) (Q 0) c₁ ∪ _
      rw [hend.1, hend.2.1, hX₀])
  refine ⟨X₁, ?_, e₁⟩
  rw [hX₁]
  show uprightSupport N Z (P 1) (Q 1) c₁ ∪ _ = _
  rw [hend.2.2.1, hend.2.2.2]

variable (hi₀ : 1 ≤ i)
include hi₀

/-- The far end goes along below the annulus to the right of its centre. -/
theorem exists_lower_along {c₁ : ℝ} (hc₁ : c₁ ≠ 0)
    {X₀ : FramedLink (𝓡 3) (standardHandlebodyUnion [g + 1])}
    (hX₀ : (inSpace X₀).support =
      uprightSupport N Z (6, -(wideOuter i + 1 / 2)) (6, y₁) c₁ ∪ (inSpace L').support) :
    ∃ X₁ : FramedLink (𝓡 3) (standardHandlebodyUnion [g + 1]), (inSpace X₁).support =
      uprightSupport N Z (centreBetween 1 (i + 2) + 11 / 10, -(wideOuter i + 1 / 2)) (6, y₁) c₁ ∪
        (inSpace L').support ∧
      bhmvStateSpace.vector K A X₀ = bhmvStateSpace.vector K A X₁ := by
  have hi₁ : (1 : ℝ) ≤ i := by exact_mod_cast hi₀
  have hc := centreBetween_one i
  have hY : wideOuter i + 1 / 2 = 3 * (i : ℝ) / 2 + 57 / 25 := by rw [wideOuter]; ring
  have hig : (i : ℝ) + 1 ≤ g := by exact_mod_cast (show i + 1 ≤ g by omega)
  have h6 : (6 : ℝ) ^ 2 + y₁ ^ 2 < (3 * ((g + 1 : ℕ) : ℝ) + 2) ^ 2 := by
    push_cast; nlinarith [hy₁.1, hy₁.2]
  have hfix : ∀ x, wideTurn i (-1) (x, -(wideOuter i + 1 / 2)) = (x, -(wideOuter i + 1 / 2)) :=
    fun x => wideTurn_of_le i _ (by
      dsimp only
      rw [hY, wideOuter]
      nlinarith [sq_nonneg (x - centreBetween 1 (i + 2))])
  obtain ⟨X₁, hX₁, e₁⟩ := exists_slide_round (A := A) hN hN' hZ hZ' hN0 hN1 hZ0 hZmem
    hi hL' hy₀ hy₁ hc₁
    (fun s => ((1 - s) * 6 + s * (centreBetween 1 (i + 2) + 11 / 10), -(wideOuter i + 1 / 2)))
    (fun _ => (6, y₁)) (by fun_prop) contDiff_const (fun s _ => by dsimp only; linarith)
    (fun s _ => by simp)
    (fun s hs => segment_subset_planarRegion_off (sq_wideTurn_lt (by omega) _ (sq_lt_of_below hi
        ⟨by dsimp only; rw [hc]; nlinarith [hs.1, hs.2],
          by dsimp only; rw [hc]; nlinarith [hs.1, hs.2]⟩
        ⟨by linarith, by linarith⟩)) h6 (S := -1) (by norm_num)
      (by rw [hfix]; dsimp only; linarith) (by dsimp only; linarith [hy₁.2]))
    X₀ (by rw [hfix]; simpa using hX₀)
  refine ⟨X₁, ?_, e₁⟩
  rw [hX₁, hfix]
  simp

/-- The far end comes up to the middle circle right of the centre. -/
theorem exists_lower_up {c₁ : ℝ} (hc₁ : c₁ ≠ 0)
    {X₁ : FramedLink (𝓡 3) (standardHandlebodyUnion [g + 1])}
    (hX₁ : (inSpace X₁).support =
      uprightSupport N Z (centreBetween 1 (i + 2) + 11 / 10, -(wideOuter i + 1 / 2)) (6, y₁) c₁ ∪
        (inSpace L').support) :
    ∃ X₂ : FramedLink (𝓡 3) (standardHandlebodyUnion [g + 1]), (inSpace X₂).support =
      uprightSupport N Z (centreBetween 1 (i + 2) -
        √((wideInner i ^ 2 + wideOuter i ^ 2) / 2 - (11 / 10) ^ 2), -(11 / 10)) (6, y₁) c₁ ∪
          (inSpace L').support ∧
      bhmvStateSpace.vector K A X₁ = bhmvStateSpace.vector K A X₂ := by
  have hi₁ : (1 : ℝ) ≤ i := by exact_mod_cast hi₀
  have hc := centreBetween_one i
  set c := centreBetween 1 (i + 2) with hcdef
  obtain ⟨hr, hr2, -⟩ := middle_root (i := i) (v := 11 / 10) (by norm_num)
  set r := √((wideInner i ^ 2 + wideOuter i ^ 2) / 2 - (11 / 10) ^ 2) with hrdef
  set Y := wideOuter i + 1 / 2 with hY
  have hY' : Y = 3 * (i : ℝ) / 2 + 57 / 25 := by rw [hY, wideOuter]; ring
  have hig : (i : ℝ) + 1 ≤ g := by exact_mod_cast (show i + 1 ≤ g by omega)
  have h6 : (6 : ℝ) ^ 2 + y₁ ^ 2 < (3 * ((g + 1 : ℕ) : ℝ) + 2) ^ 2 := by
    push_cast; nlinarith [hy₁.1, hy₁.2]
  have hfix : wideTurn i (-1) (c + 11 / 10, -Y) = (c + 11 / 10, -Y) := wideTurn_of_le i _ (by
    dsimp only
    rw [← hcdef, hY', wideOuter]
    nlinarith)
  have hlow : ∀ s ∈ Icc (0 : ℝ) 1, 11 / 10 ≤ -(wideTurn i (-1)
      (c + 11 / 10, (1 - s) * -Y + s * -r)).2 := fun s hs => by
    obtain ⟨y, hy, hy₂⟩ : ∃ y, (1 - s) * -Y + s * -r = y ∧ y ≤ -r :=
      ⟨_, rfl, by nlinarith [hs.2, hr.2]⟩
    rw [hy]
    have h := wideTurn_snd_of_ge (i := i) (w := (c - 11 / 10, -y)) (m := 11 / 10)
      (by dsimp only; rw [← hcdef]; linarith) (by dsimp only; linarith [hr.1]) (by norm_num)
      (by dsimp only; rw [← hcdef]; nlinarith [hr.1])
    rw [show ((c - 11 / 10, -y) : ℝ × ℝ) =
      (2 * centreBetween 1 (i + 2) - (c + 11 / 10, y).1, -(c + 11 / 10, y).2) by
        rw [← hcdef]; ext <;> simp; ring, wideTurn_reflect] at h
    exact h
  obtain ⟨X₂, hX₂, e₂⟩ := exists_slide_round (A := A) hN hN' hZ hZ' hN0 hN1 hZ0 hZmem
    hi hL' hy₀ hy₁ hc₁ (fun s => (c + 11 / 10, (1 - s) * -Y + s * -r)) (fun _ => (6, y₁))
    (by fun_prop) contDiff_const
    (fun s hs => by dsimp only; nlinarith [hs.1, hs.2, hr.1])
    (fun s _ => by simp)
    (fun s hs => segment_subset_planarRegion_off (sq_wideTurn_lt (by omega) _ (sq_lt_of_below hi
        ⟨by dsimp only; linarith, by dsimp only; linarith⟩
        ⟨by dsimp only; nlinarith [hs.1, hs.2, hr.2], by dsimp only; nlinarith [hs.1, hs.2, hr.1]⟩))
      h6 (S := -1) (by norm_num) (by linarith [hlow s hs]) (by dsimp only; linarith [hy₁.2]))
    X₁ (by simpa [hfix] using hX₁)
  refine ⟨X₂, ?_, e₂⟩
  have h := wideTurn_middle (i := i) (v := -(11 / 10)) (by norm_num)
  rw [← hcdef, neg_sq, ← hrdef, sub_neg_eq_add] at h
  simpa [h] using hX₂

/-- Both ends go round the left of the hole `1`. -/
theorem exists_lower_round {c₁ : ℝ} (hc₁ : c₁ ≠ 0)
    {X₂ : FramedLink (𝓡 3) (standardHandlebodyUnion [g + 1])}
    (hX₂ : (inSpace X₂).support =
      uprightSupport N Z (centreBetween 1 (i + 2) -
        √((wideInner i ^ 2 + wideOuter i ^ 2) / 2 - (11 / 10) ^ 2), -(11 / 10)) (6, y₁) c₁ ∪
          (inSpace L').support) :
    ∃ X₅ : FramedLink (𝓡 3) (standardHandlebodyUnion [g + 1]), (inSpace X₅).support =
      uprightSupport N Z (centreBetween 1 (i + 2) -
        √((wideInner i ^ 2 + wideOuter i ^ 2) / 2 - (11 / 10) ^ 2), 11 / 10) (6, -y₁) c₁ ∪
          (inSpace L').support ∧
      bhmvStateSpace.vector K A X₂ = bhmvStateSpace.vector K A X₅ := by
  have hi₁ : (1 : ℝ) ≤ i := by exact_mod_cast hi₀
  have hig : (i : ℝ) + 1 ≤ g := by exact_mod_cast (show i + 1 ≤ g by omega)
  have hc := centreBetween_one i
  set c := centreBetween 1 (i + 2) with hcdef
  set ψ : ℝ → ℝ := fun s => -(11 / 10) * Real.cos (π * s) with hψ
  have hψb : ∀ s, ψ s ∈ Icc (-(11 / 10) : ℝ) (11 / 10) := fun s => by
    simp only [hψ, mem_Icc]
    constructor <;> linarith [Real.neg_one_le_cos (π * s), Real.cos_le_one (π * s)]
  have hψ2 : ∀ s, ψ s ^ 2 ≤ 36 / 25 := fun s => by nlinarith [(hψb s).1, (hψb s).2]
  set P : ℝ → ℝ × ℝ := fun v => (c - v, -√((wideInner i ^ 2 + wideOuter i ^ 2) / 2 - v ^ 2))
  have hP : ∀ v : ℝ, v ^ 2 ≤ 36 / 25 → (P v).2 < -(3 / 2) ∧
      ∃ x ∈ Icc (21 / 5 : ℝ) (24 / 5), wideTurn i (-1) (P v) = (x, v) ∧
        x ^ 2 + v ^ 2 < (3 * ((g + 1 : ℕ) : ℝ) + 2) ^ 2 := fun v hv => by
    obtain ⟨hr, -, -⟩ := middle_root (i := i) hv
    refine ⟨by dsimp only [P]; linarith [hr.1], _, ⟨by linarith [hr.2], by linarith [hr.1]⟩,
      wideTurn_middle hv, ?_⟩
    push_cast
    nlinarith [hr.1, hr.2]
  have hcircle : ∀ {C S : ℝ}, C ^ 2 + S ^ 2 = 1 →
      (6 + -y₁ * C - 6) ^ 2 + (-y₁ * S) ^ 2 = y₁ ^ 2 := fun h => by
    linear_combination y₁ ^ 2 * h
  have hrot : ∀ {C S v : ℝ}, C ^ 2 + S ^ 2 = 1 → v ^ 2 ≤ 36 / 25 →
      (C ≤ 0 ∧ 101 / 100 ≤ 6 / 5 * -C + v * S) →
      segment ℝ (wideTurn i (-1) (P v)) (6 + -y₁ * C, -y₁ * S) ⊆ planarRegion (g + 1) :=
    fun {C S v} hCS hv h => by
    obtain ⟨-, x, hx, e, hd⟩ := hP v hv
    rw [e]
    have hC : C ^ 2 ≤ 1 := by nlinarith [sq_nonneg S]
    refine segment_subset_planarRegion_beside hd (by
        push_cast
        have h0 : (y₁ * C) * -12 ≤ 0 := by nlinarith [hy₁.2, h.1]
        have h1 : (-y₁ * C) ^ 2 + (-y₁ * S) ^ 2 ≤ 2 := by
          rw [show (-y₁ * C) ^ 2 + (-y₁ * S) ^ 2 = y₁ ^ 2 by linear_combination y₁ ^ 2 * hCS]
          nlinarith [hy₁.1, hy₁.2]
        nlinarith)
      hCS ⟨by linarith [hx.1], by linarith [hx.2]⟩
      ⟨by nlinarith [hy₁.1, hy₁.2], by nlinarith [hy₁.1, hy₁.2]⟩ ?_ ?_
    · dsimp only
      nlinarith [mul_le_mul_of_nonneg_right (show 6 / 5 ≤ 6 - x by linarith [hx.2])
        (neg_nonneg.2 h.1)]
    · dsimp only
      nlinarith [hy₁.2]
  have htrig : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ Real.sin (π / 2 * s) ∧ 0 ≤ Real.cos (π / 2 * s) ∧
      1 ≤ Real.sin (π / 2 * s) + Real.cos (π / 2 * s) := fun s hs => by
    have h1 : 0 ≤ Real.sin (π / 2 * s) := Real.sin_nonneg_of_nonneg_of_le_pi
      (by nlinarith [Real.pi_pos, hs.1]) (by nlinarith [Real.pi_pos, hs.2])
    have h2 : 0 ≤ Real.cos (π / 2 * s) := Real.cos_nonneg_of_mem_Icc
      ⟨by nlinarith [Real.pi_pos, hs.1], by nlinarith [Real.pi_pos, hs.2]⟩
    exact ⟨h1, h2, by nlinarith [Real.sin_sq_add_cos_sq (π / 2 * s), mul_nonneg h1 h2]⟩
  obtain ⟨X₃, hX₃, e₃⟩ := exists_slide_round (A := A) hN hN' hZ hZ' hN0 hN1 hZ0 hZmem
    hi hL' hy₀ hy₁ hc₁ (fun _ => P (-(11 / 10)))
    (fun s => (6 + -y₁ * -Real.sin (π / 2 * s), -y₁ * -Real.cos (π / 2 * s))) contDiff_const
    (by fun_prop) (fun s _ => (hP _ (by norm_num)).1)
    (fun s _ => hcircle (by linear_combination Real.sin_sq_add_cos_sq (π / 2 * s)))
    (fun s hs => hrot (by linear_combination Real.sin_sq_add_cos_sq (π / 2 * s)) (by norm_num)
      (by obtain ⟨h1, h2, h3⟩ := htrig s hs; constructor <;> linarith))
    X₂ (by
      have := wideTurn_middle (i := i) (v := -(11 / 10)) (by norm_num)
      rw [← hcdef, neg_sq, sub_neg_eq_add] at this
      simpa [P, neg_sq, this] using hX₂)
  obtain ⟨X₄, hX₄, e₄⟩ := exists_slide_round (A := A) hN hN' hZ hZ' hN0 hN1 hZ0 hZmem
    hi hL' hy₀ hy₁ hc₁ (fun s => P (ψ s)) (fun _ => (6 + -y₁ * -1, -y₁ * 0))
    ((contDiff_const.sub (by fun_prop)).prodMk (ContDiff.neg (ContDiff.sqrt (by fun_prop)
      fun s => (middle_root (i := i) (hψ2 s)).2.2.ne')))
    contDiff_const (fun s _ => (hP _ (hψ2 s)).1) (fun s _ => hcircle (by norm_num))
    (fun s _ => hrot (by norm_num) (hψ2 s) (by norm_num))
    X₃ (by simpa [hψ] using hX₃)
  obtain ⟨X₅, hX₅, e₅⟩ := exists_slide_round (A := A) hN hN' hZ hZ' hN0 hN1 hZ0 hZmem
    hi hL' hy₀ hy₁ hc₁ (fun _ => P (11 / 10))
    (fun s => (6 + -y₁ * -Real.cos (π / 2 * s), -y₁ * Real.sin (π / 2 * s))) contDiff_const
    (by fun_prop) (fun s _ => (hP _ (by norm_num)).1)
    (fun s _ => hcircle (by linear_combination Real.sin_sq_add_cos_sq (π / 2 * s)))
    (fun s hs => hrot (by linear_combination Real.sin_sq_add_cos_sq (π / 2 * s)) (by norm_num)
      (by obtain ⟨h1, h2, h3⟩ := htrig s hs; constructor <;> linarith))
    X₄ (by simpa [hψ] using hX₄)
  refine ⟨X₅, ?_, e₃.trans (e₄.trans e₅)⟩
  have := wideTurn_middle (i := i) (v := 11 / 10) (by norm_num)
  rw [← hcdef] at this
  simpa [P, this] using hX₅

/-- The far end goes on to the reflection of the bottom under the hole `i + 1`. -/
theorem exists_lower_end {c₁ : ℝ} (hc₁ : c₁ ≠ 0)
    {X₅ : FramedLink (𝓡 3) (standardHandlebodyUnion [g + 1])}
    (hX₅ : (inSpace X₅).support =
      uprightSupport N Z (centreBetween 1 (i + 2) -
        √((wideInner i ^ 2 + wideOuter i ^ 2) / 2 - (11 / 10) ^ 2), 11 / 10) (6, -y₁) c₁ ∪
          (inSpace L').support) :
    ∃ X₇ : FramedLink (𝓡 3) (standardHandlebodyUnion [g + 1]), (inSpace X₇).support =
      uprightSupport N Z (6, 8 / 5) (6, -y₁) c₁ ∪ (inSpace L').support ∧
      bhmvStateSpace.vector K A X₅ = bhmvStateSpace.vector K A X₇ := by
  have hi₁ : (1 : ℝ) ≤ i := by exact_mod_cast hi₀
  have hig : (i : ℝ) + 1 ≤ g := by exact_mod_cast (show i + 1 ≤ g by omega)
  have hc := centreBetween_one i
  set c := centreBetween 1 (i + 2) with hcdef
  obtain ⟨hr, hr2, -⟩ := middle_root (i := i) (v := 11 / 10) (by norm_num)
  set r := √((wideInner i ^ 2 + wideOuter i ^ 2) / 2 - (11 / 10) ^ 2) with hrdef
  have h6 : (6 : ℝ) ^ 2 + (-y₁) ^ 2 < (3 * ((g + 1 : ℕ) : ℝ) + 2) ^ 2 := by
    push_cast; nlinarith [hy₁.1, hy₁.2]
  obtain ⟨X₆, hX₆, e₆⟩ := exists_slide_round (A := A) hN hN' hZ hZ' hN0 hN1 hZ0 hZmem
    hi hL' hy₀ hy₁ hc₁ (fun s => (c - 11 / 10, (1 - s) * -r + s * -(8 / 5)))
    (fun _ => (6, -y₁)) (by fun_prop) contDiff_const
    (fun s hs => by dsimp only; nlinarith [hs.1, hs.2, hr.1])
    (fun s _ => by simp)
    (fun s hs => segment_subset_planarRegion_off (sq_wideTurn_lt (by omega) _ (sq_lt_of_below hi
        ⟨by dsimp only; linarith, by dsimp only; linarith⟩
        ⟨by dsimp only; nlinarith [hs.1, hs.2, hr.2], by dsimp only; nlinarith [hs.1, hs.2, hr.1]⟩))
      h6 (S := 1) (by norm_num)
      (by
        rw [mul_one]
        obtain ⟨y, hy, hy₂, hy₃⟩ : ∃ y, (1 - s) * -r + s * -(8 / 5) = y ∧ -r ≤ y ∧
            y ≤ -(8 / 5) :=
          ⟨_, rfl, by nlinarith [hs.1, hr.1], by nlinarith [hs.2, hr.1]⟩
        rw [hy]
        refine wideTurn_snd_of_le ?_ ?_ (by norm_num) ?_ <;> dsimp only <;> try rw [← hcdef]
        · linarith
        · linarith
        · nlinarith)
      (by dsimp only; linarith [hy₁.2]))
    X₅ (by
      have := wideTurn_middle (i := i) (v := 11 / 10) (by norm_num)
      rw [← hcdef, ← hrdef] at this
      simpa [this] using hX₅)
  have hin : ∀ s ∈ Icc (0 : ℝ) 1,
      wideTurn i (-1) ((1 - s) * (c - 11 / 10) + s * (6 + 3 * (i : ℝ)), -(8 / 5)) =
        (2 * c - ((1 - s) * (c - 11 / 10) + s * (6 + 3 * (i : ℝ))), 8 / 5) := fun s hs => by
    obtain ⟨x, hx, hx₀, hx₁⟩ : ∃ x, (1 - s) * (c - 11 / 10) + s * (6 + 3 * (i : ℝ)) = x ∧
        c - 11 / 10 ≤ x ∧ x ≤ 6 + 3 * (i : ℝ) :=
      ⟨_, rfl, by nlinarith [hs.1], by nlinarith [hs.2]⟩
    rw [hx]
    have hw := wideTurn_one_of_le i (w := (2 * c - x, 8 / 5))
      (by dsimp only; rw [← hcdef, wideInner]; rw [hc] at *; nlinarith)
    simp only [← hcdef, sub_sub_cancel] at hw
    rw [← hw, wideTurn_neg_wideTurn]
  obtain ⟨X₇, hX₇, e₇⟩ := exists_slide_round (A := A) hN hN' hZ hZ' hN0 hN1 hZ0 hZmem
    hi hL' hy₀ hy₁ hc₁
    (fun s => ((1 - s) * (c - 11 / 10) + s * (6 + 3 * (i : ℝ)), -(8 / 5)))
    (fun _ => (6, -y₁)) (by fun_prop) contDiff_const
    (fun s _ => by norm_num) (fun s _ => by simp)
    (fun s hs => segment_subset_planarRegion_off (by
        obtain ⟨x, hx, hx₀, hx₁⟩ :
            ∃ x, 2 * c - ((1 - s) * (c - 11 / 10) + s * (6 + 3 * (i : ℝ))) = x ∧
              6 ≤ x ∧ x ≤ c + 11 / 10 :=
          ⟨_, rfl, by rw [hc]; nlinarith [hs.2], by rw [hc]; nlinarith [hs.1]⟩
        rw [hin s hs, hx]; push_cast; nlinarith) h6 (S := 1)
      (by norm_num) (by rw [hin s hs]; norm_num) (by dsimp only; linarith [hy₁.2]))
    X₆ (by simpa using hX₆)
  refine ⟨X₇, ?_, e₆.trans e₇⟩
  rw [hX₇, hin 1 (right_mem_Icc.2 zero_le_one), hc]
  congr 2
  ext <;> simp
  ring

end Slides

variable {K : Type*} [Field K] {A : Kˣ} {δ : K} {h : ℕ} {a : Fin g → ℕ} {N Z : ℝ → ℝ}
  (hN : ContDiff ℝ ∞ N) (hN' : ∀ x, 0 < deriv N x) (hZ : ContDiff ℝ ∞ Z)
  (hZ' : ∀ x, 0 < deriv Z x) (hN0 : N (-1) = 0) (hN1 : N 1 = 1) (hZ0 : Z 0 = 1 / 2)
  (hZmem : ∀ x ∈ Icc (-1 : ℝ) 1, Z x ∈ Ioo (0 : ℝ) 1) {y₀ y₁ u₀ u₁ : ℝ}
  {L : FramedLink (𝓡 3) (standardHandlebodyUnion [g + 1])}
include hN hN' hZ hZ' hN0 hN1 hZ0 hZmem

/-- **The turned lower curve.** The conjugate by the half turn of an operator adding the upright
loops below the hole `1` adds the loop of the window round the legs from the handle up to the
middle of the hole `i + 1`. -/
theorem vector_eq_of_conj_lowerKind (hi : i + 2 ≤ g + 1)
    (hL : (inSpace L).image ⊆ legSpan (Fin.cons h a) y₀)
    {T : Module.End K (bhmvStateSpace K A [g + 1])}
    (hT : (lowerKind (g := g + 1) (k := 1) (by omega)).Adds T)
    (hy₀ : -(26 / 25) < y₀) (hy₁ : y₁ ∈ Ioo y₀ (-(101 / 100))) (hu : u₀ < u₁)
    (hu' : u₀ ∈ Ioo (3 / 2 : ℝ) (3 * (g + 1 : ℕ) + 3 / 2) ∧
      u₁ ∈ Ioo (3 / 2 : ℝ) (3 * (g + 1 : ℕ) + 3 / 2))
    (hcut : ∀ r : Fin (petalSize (Fin.cons h a : Fin (g + 1) → ℕ)),
      u₀ < petalRow (Fin.cons h a) r ∧
      ((r : ℕ) < h + h + bundleEnd a (2 * i + 1) → petalRow (Fin.cons h a) r < u₁) ∧
      (h + h + bundleEnd a (2 * i + 1) ≤ r → u₁ < petalRow (Fin.cons h a) r))
    {c₀ : ℝ} (hc₀ : c₀ ≠ 0) {X : FramedLink (𝓡 3) (standardHandlebodyUnion [g + 1])}
    (hX : (inSpace X).support = uprightSupport N Z (u₀, y₁) (u₁, y₁) c₀ ∪ (inSpace L).support) :
    let S := (holesTurnSymmetry (g + 1) (show 1 < i + 2 by omega) hi 1).stateEquiv K A
    (S.toLinearMap * T * S.symm.toLinearMap) (bhmvStateSpace.vector K A L) =
      bhmvStateSpace.vector K A X := by
  intro S
  have hi₁ : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hig : (i : ℝ) + 1 ≤ g := by exact_mod_cast (show i + 1 ≤ g by omega)
  have hcentre := petalCentre_turned (g := g) hi
  obtain ⟨L', hL's, hL'i, hSL'⟩ := exists_wideTurn_preimage (R := K) (A := A) hi L
  have hL' : ∀ x ∈ (inSpace L').image, levelMap (wideTurn i 1) x ∈
      legSpan (Fin.cons h a : Fin (g + 1) → ℕ) y₀ :=
    fun x hx => hL (hL'i ▸ mem_image_of_mem _ hx)
  obtain ⟨X₀, c₁, hc₁, hX₀, hT₀⟩ :=
    exists_lower_far hN hN' hZ hZ' hN0 hN1 hZ0 hZmem hi hL' hy₀ hy₁ hT
  obtain ⟨X₇, hX₇, e₇⟩ : ∃ X₇ : FramedLink (𝓡 3) (standardHandlebodyUnion [g + 1]),
      (inSpace X₇).support = uprightSupport N Z (6, 8 / 5) (6, -y₁) c₁ ∪ (inSpace L').support ∧
        bhmvStateSpace.vector K A X₀ = bhmvStateSpace.vector K A X₇ := by
    rcases Nat.eq_zero_or_pos i with hi0 | hi₀
    · exact exists_lower_single hN hN' hZ hZ' hN0 hN1 hZ0 hZmem hi hL' hy₀ hy₁ hi0 hc₁ hX₀
    obtain ⟨X₁, hX₁, e₁⟩ := exists_lower_along (A := A) hN hN' hZ hZ' hN0 hN1 hZ0 hZmem
      hi hL' hy₀ hy₁ hi₀ hc₁ hX₀
    obtain ⟨X₂, hX₂, e₂⟩ := exists_lower_up (A := A) hN hN' hZ hZ' hN0 hN1 hZ0 hZmem
      hi hL' hy₀ hy₁ hi₀ hc₁ hX₁
    obtain ⟨X₅, hX₅, e₅⟩ := exists_lower_round (A := A) hN hN' hZ hZ' hN0 hN1 hZ0 hZmem
      hi hL' hy₀ hy₁ hi₀ hc₁ hX₂
    obtain ⟨X₇, hX₇, e₇⟩ := exists_lower_end (A := A) hN hN' hZ hZ' hN0 hN1 hZ0 hZmem
      hi hL' hy₀ hy₁ hi₀ hc₁ hX₅
    exact ⟨X₇, hX₇, e₁.trans (e₂.trans (e₅.trans e₇))⟩
  obtain ⟨X', hX', -, hSX'⟩ := exists_wideTurn_vector (R := K) (A := A) hi 1 X₇
  set v : ℝ := 6 + 3 * (i : ℝ) with hv
  have hdown : (inSpace X').support =
      uprightSupport N Z (v, -(8 / 5)) (v, y₁) c₁ ∪ (inSpace L).support := by
    rw [hX', hX₇, image_union, hL's, tangentMap_wideTurn_uprightSupport hN' hN0 hN1
      (by rw [centreBetween_one, wideInner]; dsimp only; nlinarith)
      (by rw [centreBetween_one, wideInner]; dsimp only; nlinarith [hy₁.1, hy₁.2]),
      centreBetween_one]
    congr 2 <;> ext <;> simp [hv] <;> ring
  have hy : y₁ ∈ Ico (-2 : ℝ) (-1) := ⟨by linarith [hy₁.1], by linarith [hy₁.2]⟩
  have hbox : ∀ {x y : ℝ}, x ∈ Icc (11 / 10 : ℝ) v → y ∈ Ico (-2 : ℝ) (-1) →
      ((x, y) : ℝ × ℝ) ∈ Icc (1 : ℝ) (3 * (g + 1 : ℕ) + 3 / 2) ×ˢ Ico (-2 : ℝ) (-1) :=
    fun hx hy => ⟨⟨by dsimp only; linarith [hx.1], by dsimp only; push_cast; linarith [hx.2]⟩, hy⟩
  have hconv : Convex ℝ (Icc (1 : ℝ) (3 * (g + 1 : ℕ) + 3 / 2) ×ˢ Ico (-2 : ℝ) (-1)) :=
    (convex_Icc _ _).prod (convex_Ico _ _)
  have hcomb : ∀ {p q : ℝ × ℝ}, p ∈ Icc (1 : ℝ) (3 * (g + 1 : ℕ) + 3 / 2) ×ˢ Ico (-2 : ℝ) (-1) →
      q ∈ Icc (1 : ℝ) (3 * (g + 1 : ℕ) + 3 / 2) ×ˢ Ico (-2 : ℝ) (-1) → ∀ s ∈ Icc (0 : ℝ) 1,
        (1 - s) • p + s • q ∈ Icc (1 : ℝ) (3 * (g + 1 : ℕ) + 3 / 2) ×ˢ Ico (-2 : ℝ) (-1) :=
    fun hp hq s hs => hconv hp hq (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel _ _)
  have hnear : ∀ z ∈ segment ℝ ((v, y₁) : ℝ × ℝ) (v, y₁),
      ∀ x ∈ legSpan (Fin.cons h a : Fin (g + 1) → ℕ) y₀, (x 0, x 1) ≠ z := fun z hz x hx e => by
    simp at hz
    subst hz
    obtain ⟨e₀, e₁⟩ := Prod.ext_iff.1 e
    dsimp only at e₀ e₁
    have := legSpan_under_hole hx (e₀.trans (hv.trans hcentre.symm)) (by linarith [hy₁.2])
    linarith [hy₁.1]
  have hv11 : (11 / 10 : ℝ) ∈ Icc (11 / 10 : ℝ) v := left_mem_Icc.2 (by linarith)
  have hvv : v ∈ Icc (11 / 10 : ℝ) v := right_mem_Icc.2 (by linarith)
  -- under everything to the left
  obtain ⟨X₈, hX₈, e₈⟩ := exists_line_slide (R := K) (A' := A) hN hN' hZ hZ' hN0 hN1 hZ0 hZmem hL
    (p := (v, -(8 / 5))) (p' := (11 / 10, -(8 / 5))) (q := (v, y₁)) (q' := (v, y₁))
    (fun s hs e => by
      have := congrArg Prod.snd e
      simp at this
      nlinarith [hy₁.1])
    (fun s hs => segment_subset_planarRegion_below (by omega)
      (hcomb (hbox hvv ⟨by norm_num, by norm_num⟩) (hbox hv11 ⟨by norm_num, by norm_num⟩) s hs)
      (hcomb (hbox hvv hy) (hbox hvv hy) s hs))
    (fun z hz x hx e => by
      obtain ⟨e₂, -⟩ := (mem_segment_axes hz).2 rfl
      subst e
      dsimp only at e₂
      linarith [(legSpan_spec hx).2.2.1])
    hnear hc₁ hc₁ hdown
  -- up to the level
  obtain ⟨X₉, hX₉, e₉⟩ := exists_line_slide (R := K) (A' := A) hN hN' hZ hZ' hN0 hN1 hZ0 hZmem hL
    (p := (11 / 10, -(8 / 5))) (p' := (11 / 10, y₁)) (q := (v, y₁)) (q' := (v, y₁))
    (fun s hs e => by
      have := congrArg Prod.fst e
      simp at this
      linarith)
    (fun s hs => segment_subset_planarRegion_below (by omega)
      (hcomb (hbox hv11 ⟨by norm_num, by norm_num⟩) (hbox hv11 hy) s hs)
      (hcomb (hbox hvv hy) (hbox hvv hy) s hs))
    (fun z hz x hx e => by
      obtain ⟨e₁, -⟩ := (mem_segment_axes hz).1 rfl
      subst e
      dsimp only at e₁
      linarith [(legSpan_spec hx).2.1])
    hnear hc₁ hc₁ hX₈
  show S (T (S.symm _)) = _
  rw [← hSL', LinearEquiv.symm_apply_apply, hT₀, e₇, hSX', e₈, e₉]
  refine vector_eq_of_level hN hN' hZ hZ' hN0 hN1 hZ0 hZmem hL hy₁ (by linarith) (by omega)
    (v₀ := 11 / 10) (v₁ := v) (by linarith) hu
    ⟨⟨by norm_num, by push_cast; linarith⟩, by linarith, by push_cast; linarith⟩
    ⟨⟨by linarith [hu'.1.1], hu'.1.2.le⟩, by linarith [hu'.2.1], hu'.2.2.le⟩
    (fun r hr => ?_) (fun r hr => ?_) hc₁ hc₀ hX₉ hX
  · rw [uIcc_of_le (by linarith [hu'.1.1])] at hr
    linarith [hr.2, (hcut r).1]
  · obtain ⟨s₀, s₁, s₂, s₃⟩ :=
      petalRow_bundles (Fin.cons h a : Fin (g + 1) → ℕ) ⟨i + 1, by omega⟩ r
    have hmid := sum_Iio_cons_add h a ⟨i, by omega⟩
    set o := ∑ m ∈ Finset.Iio (⟨i + 1, by omega⟩ : Fin (g + 1)),
      2 * (Fin.cons h a : Fin (g + 1) → ℕ) m
    set p := (Fin.cons h a : Fin (g + 1) → ℕ) ⟨i + 1, by omega⟩
    replace hmid : o + p = h + h + bundleEnd a (2 * i + 1) := hmid
    rw [hcentre] at s₀ s₁ s₂ s₃
    rcases lt_or_ge (r : ℕ) (h + h + bundleEnd a (2 * i + 1)) with hr' | hr'
    · have hlt : petalRow (Fin.cons h a) r < v := by
        rcases lt_or_ge (r : ℕ) o with h' | h'
        · linarith [s₀ h']
        · linarith [(s₁ h' (by omega)).2]
      rcases mem_uIcc.1 hr with h' | h'
      · linarith [h'.1]
      · linarith [h'.1, (hcut r).2.1 hr']
    · have hgt : v < petalRow (Fin.cons h a) r := by
        rcases lt_or_ge (r : ℕ) (o + p + p) with h' | h'
        · linarith [(s₂ (by omega) h').1]
        · linarith [s₃ h']
      rcases mem_uIcc.1 hr with h' | h'
      · linarith [h'.2, (hcut r).2.2 hr']
      · linarith [h'.2]

omit hN hN' hZ hZ' hN0 hN1 hZ0 hZmem in
/-- **The turned bunch from the handle.** The conjugate by the half turn of an operator adding the
upright loops below the hole `1` has the sectors of the bunch from the handle up to the middle of
the hole `i + 1`. -/
theorem hasBunchSectors_conj_lowerKind (hi : i + 2 ≤ g + 1)
    (hδA : δ = -(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2) (hδ : δ ≠ 0)
    {T : Module.End K (bhmvStateSpace K A [g + 1])}
    (hT : (lowerKind (g := g + 1) (k := 1) (by omega)).Adds T) (h : ℕ) (a : Fin g → ℕ) :
    let S := (holesTurnSymmetry (g + 1) (show 1 < i + 2 by omega) hi 1).stateEquiv K A
    HasBunchSectors δ (S.toLinearMap * T * S.symm.toLinearMap) (Fin.cons h a) 0
      (h + h + bundleEnd a (2 * i + 1)) := by
  intro S
  exact hasBunchSectors_of_vector_eq (by omega) hδA hδ
    fun N Z hN hN' hZ hZ' hN0 hN1 hZ0 hZm y₀ y₁ u₀ u₁ c₀ L X hL hy₀ hy₁ hu hu' hcut hc₀ hX =>
      vector_eq_of_conj_lowerKind hN hN' hZ hZ' hN0 hN1 hZ0 hZm hi hL hT hy₀ hy₁ hu hu'
        (fun r => ⟨(hcut r).2.1 (Nat.zero_le _), fun h' => (hcut r).2.2.1 (by omega),
          fun h' => (hcut r).2.2.2 (by omega)⟩) hc₀ hX

end Canon.BHMVPlanar

end
