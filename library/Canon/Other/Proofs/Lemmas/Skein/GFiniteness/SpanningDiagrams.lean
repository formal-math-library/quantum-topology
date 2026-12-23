import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.StepHeight

/-!
# Drawings of coupons on strands

Step strands and flat squares that draw a row of squares on the strands of a line, and one square
with strands fanning out below and above it. The squares and the ends of the fans have prescribed
places, sizes and heights.

## Main definitions

* `Canon.Skein.rampStrand`, `Canon.Skein.centredSquare`: the pieces of the layouts.
* `Canon.Skein.portPlace`: the places on a side of a centred square.

## Main statements

* `Canon.Skein.isWordPicture_of_slices`: pictures of words from pictures of their slices.
* `Canon.Skein.isWordPicture_row`: squares on the strands of a line.
* `Canon.Skein.isSlice_fan`: one square with strands fanning out below and above it.
* `Canon.Skein.isDrawing_stepPicture`: drawings from step strands and squares in the cube.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Skein

open RibbonExamples (Space)
open SlicedTangle (Slice IsPath)

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- A strand that goes from the place `u` to the place `v` between the heights `A` and `B` and is
vertical otherwise. -/
def rampStrand (e : TangleEnd κ) {ν : ℝ} (hν : 0 < ν) (u v : ℝ) {A B lo hi : ℝ} (hl : lo ≤ A)
    (hAB : A < B) (hh : B ≤ hi) : StepStrand κ where
  colour := e.1
  up := e.2
  lo := lo
  hi := hi
  width := ν
  x y := u + (v - u) * heightRamp A B y
  w _ := 0
  lo_lt_hi := hl.trans_lt (hAB.trans_le hh)
  width_pos := hν
  smooth_x := contDiff_const.add (contDiff_const.mul (contDiff_heightRamp A B))
  smooth_w := contDiff_const
  flat_lo := ⟨by
    rw [deriv_const_add, deriv_const_mul _ ((contDiff_heightRamp A B).differentiable (by simp) lo),
      deriv_heightRamp hAB (.inl hl), mul_zero], deriv_const _ _⟩
  flat_hi := ⟨by
    rw [deriv_const_add, deriv_const_mul _ ((contDiff_heightRamp A B).differentiable (by simp) hi),
      deriv_heightRamp hAB (.inr hh), mul_zero], deriv_const _ _⟩

/-- The square centred at the place `c`, with half width `d`, between the heights `a` and
`a + h`, in the middle plane. -/
def centredSquare (c : ℝ) {d : ℝ} (hd : 0 < d) (a : ℝ) {h : ℝ} (hh : 0 < h)
    (lab : CouponLabel κ Coupon) : FlatSquare κ Coupon :=
  ⟨!₂[c - d, a, 0], 2 * d, h, lab, by positivity, hh⟩

/-- The `i`-th of `n` places on a side of a square centred at `c` of half width `d`. -/
def portPlace (c d : ℝ) (n i : ℕ) : ℝ := c - d + 2 * d * (((i : ℝ) + 1) / ((n : ℝ) + 1))

variable {c d a h : ℝ}

/-- The places lie inside the square. -/
lemma portPlace_mem (hd : 0 < d) {n i : ℕ} (hi : i < n) : portPlace c d n i ∈ Ioo (c - d) (c + d) :=
    by
  have h1 : ((i : ℝ) + 1) / ((n : ℝ) + 1) < 1 := by
    rw [div_lt_one (by positivity)]
    exact add_lt_add_left (by exact_mod_cast hi) 1
  have h2 : 0 < ((i : ℝ) + 1) / ((n : ℝ) + 1) := by positivity
  constructor <;> unfold portPlace <;> nlinarith

/-- The places are in their order. -/
lemma portPlace_lt (hd : 0 < d) {n i j : ℕ} (hij : i < j) :
    portPlace c d n i < portPlace c d n j := by
  have : ((i : ℝ) + 1) / ((n : ℝ) + 1) < ((j : ℝ) + 1) / ((n : ℝ) + 1) :=
    div_lt_div_of_pos_right (by exact_mod_cast Nat.succ_lt_succ hij) (by positivity)
  unfold portPlace
  nlinarith

/-- A single place is the centre. -/
lemma portPlace_one : portPlace c d 1 0 = c := by
  unfold portPlace
  norm_num
  ring

/-- The places of a centred square. -/
lemma centredSquare_map_portPoint (hd : 0 < d) (hh : 0 < h) (lab : CouponLabel κ Coupon)
    (p : lab.Port) : (centredSquare c hd a hh lab).map (lab.portPoint p) =
      !₂[Sum.elim (fun j : Fin lab.bottom.length => portPlace c d lab.bottom.length (j : ℕ))
          (fun j : Fin lab.top.length => portPlace c d lab.top.length (j : ℕ)) p,
        Sum.elim (fun _ => a) (fun _ => a + h) p, 0] := by
  rcases p with j | j <;>
  · ext i
    fin_cases i <;>
      simp [centredSquare, FlatSquare.map, RibbonExamples.flatCoupon_apply,
        CouponLabel.portPoint, portPlace]

/-- Between two numbers in an interval a ramp stays in it. -/
lemma ramp_mem {u v L R : ℝ} (hu : u ∈ Ioo L R) (hv : v ∈ Ioo L R) (A B y : ℝ) :
    u + (v - u) * heightRamp A B y ∈ Ioo L R := by
  have h := (convex_Ioo L R).add_smul_sub_mem hu hv (heightRamp_mem A B y)
  rwa [smul_eq_mul, mul_comm] at h

/-- Ramps over the same heights keep an order. -/
lemma ramp_lt {u v u' v' : ℝ} (hu : u < u') (hv : v < v') (A B y : ℝ) :
    u + (v - u) * heightRamp A B y < u' + (v' - u') * heightRamp A B y := by
  obtain ⟨h0, h1⟩ := heightRamp_mem A B y
  rcases eq_or_lt_of_le h1 with h | h
  · rw [h]; linarith
  · nlinarith

/-- A picture of every slice of a path, stacked, and of a word above them is a picture of both. -/
theorem isWordPicture_of_slices {P : SpacePicture κ Coupon} {b : ℝ}
    {v : List (Slice κ Coupon)} :
    ∀ {s t : List (TangleEnd κ)} (w : List (Slice κ Coupon)), IsPath s w t → ∀ (cut : ℕ → ℝ),
      (∀ i < w.length, cut i < cut (i + 1)) → cut w.length < b →
      (∀ i (hi : i < w.length), IsSlice P w[i] (cut i) (cut (i + 1))) →
      IsWordPicture P v t (cut w.length) b → IsWordPicture P (w ++ v) s (cut 0) b
  | s, t, [], hw, _, _, _, _, htop => by
    obtain rfl : s = t := hw
    exact htop
  | s, t, x :: w, hw, cut, hcut, hb, hx, htop => by
    have hmono : ∀ i ≤ w.length, cut 1 ≤ cut (i + 1) := by
      intro i hi
      induction i with
      | zero => exact le_rfl
      | succ i ih => exact (ih (by omega)).trans (hcut (i + 1) (by simp; omega)).le
    refine ⟨cut 1, ⟨hcut 0 (by simp), ?_⟩, hx 0 (by simp), ?_⟩
    · exact (hmono w.length le_rfl).trans_lt hb
    · exact isWordPicture_of_slices w hw.2 (fun i => cut (i + 1))
        (fun i hi => hcut (i + 1) (by simp; omega)) hb
        (fun i hi => hx (i + 1) (by simp; omega)) htop

variable {ι ι' : Type*} {S : ι → StepStrand κ} {Q : ι' → FlatSquare κ Coupon}

/-- Squares on the strands of a line, one on each, rising from left to right. The strands `low` run
up to their squares and the strands `high` up from them, all at their places in the slabs; a word
above may follow. -/
theorem isWordPicture_row {s : List (TangleEnd κ)} {w : List (Slice κ Coupon)} (hw : IsPath s w s)
    (hlen : w.length = s.length) {x δ bot ht : Fin s.length → ℝ} (hx : StrictMono x)
    (hx1 : ∀ i, -1 < x i - δ i ∧ x i + δ i < 1) (hsep : ∀ i j, i < j → x i + δ i < x j)
    (hsep' : ∀ i j, i < j → x i < x j - δ j) (hδ : ∀ i, 0 < δ i) (hht : ∀ i, 0 < ht i)
    (lab : Fin s.length → CouponLabel κ Coupon)
    (hlab : ∀ i, ∃ (e : TangleEnd κ) (g : Coupon [e] [e]), e = s.get i ∧ lab i = ⟨[e], [e], g⟩ ∧
      w[(i : ℕ)]'(by rw [hlen]; exact i.2) = ⟨s.take i, .coupon g, s.drop ((i : ℕ) + 1)⟩)
    (sq : Fin s.length → ι')
    (hsq : ∀ i, Q (sq i) = centredSquare (x i) (hδ i) (bot i) (hht i) (lab i))
    (cut : ℕ → ℝ) (hcut : ∀ i : Fin s.length, cut i < bot i ∧ bot i + ht i < cut ((i : ℕ) + 1))
    {b : ℝ} (hb : cut s.length < b) (low high : Fin s.length → ι)
    (hlow : ∀ i, (S (low i)).tip = s.get i ∧ (S (low i)).lo ≤ cut 0 ∧ (S (low i)).hi = bot i)
    (hhigh : ∀ i, (S (high i)).tip = s.get i ∧ (S (high i)).lo = bot i + ht i ∧
      cut s.length ≤ (S (high i)).hi)
    (hplace : ∀ i, ∀ y ∈ Icc (cut 0) (cut s.length),
      (S (low i)).point y = !₂[x i, y, 0] ∧ (S (high i)).point y = !₂[x i, y, 0])
    (hall : ∀ j, (S j).lo ≤ cut s.length → cut 0 ≤ (S j).hi → j ∈ range low ∨ j ∈ range high)
    (hQ : ∀ j, (∀ i, j ≠ sq i) →
      (Q j).corner 1 + (Q j).height < cut 0 ∨ cut s.length < (Q j).corner 1)
    {v : List (Slice κ Coupon)} (htop : IsWordPicture (stepPicture S Q) v s (cut s.length) b) :
    IsWordPicture (stepPicture S Q) (w ++ v) s (cut 0) b := by
  have hstep : ∀ i : ℕ, i < s.length → cut i < cut (i + 1) := fun i hi => by
    linarith [(hcut ⟨i, hi⟩).1, (hcut ⟨i, hi⟩).2, hht ⟨i, hi⟩]
  have hmono : ∀ i j : ℕ, i ≤ j → j ≤ s.length → cut i ≤ cut j := by
    intro i j hij hj
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (ih (by omega)).trans (hstep j (by omega)).le
  refine isWordPicture_of_slices w hw cut (fun i hi => hstep i (hlen ▸ hi)) (by rw [hlen]; exact hb)
    (fun i hi => ?_) (by rw [hlen]; exact htop)
  have hi' : i < s.length := hlen ▸ hi
  set i₀ : Fin s.length := ⟨i, hi'⟩ with hi₀
  obtain ⟨e, g, rfl, hl, hwi⟩ := hlab i₀
  rw [show w[i] = _ from hwi]
  have hIcc : ∀ y ∈ Icc (cut i) (cut (i + 1)), y ∈ Icc (cut 0) (cut s.length) := fun y hy =>
    ⟨(hmono 0 i (Nat.zero_le _) hi'.le).trans hy.1, hy.2.trans (hmono (i + 1) _ hi' le_rfl)⟩
  have hxlow : ∀ k, ∀ y ∈ Icc (cut i) (cut (i + 1)), (S (low k)).x y = x k := fun k y hy => by
    simpa using congrArg (fun z : Space => z 0) (hplace k y (hIcc y hy)).1
  have hxhigh : ∀ k, ∀ y ∈ Icc (cut i) (cut (i + 1)), (S (high k)).x y = x k := fun k y hy => by
    simpa using congrArg (fun z : Space => z 0) (hplace k y (hIcc y hy)).2
  -- the strands left and right of the square
  have hL : ∀ k : Fin (s.take i).length, (k : ℕ) < i ∧ (k : ℕ) < s.length := fun k => by
    have := k.2
    simp only [List.length_take] at this
    omega
  have hR : ∀ k : Fin (s.drop (i + 1)).length, i + 1 + (k : ℕ) < s.length := fun k => by
    have := k.2
    simp only [List.length_drop] at this
    omega
  let kl : Fin (s.take i).length → ι := fun k => high ⟨k, (hL k).2⟩
  let kr : Fin (s.drop (i + 1)).length → ι := fun k => low ⟨i + 1 + k, hR k⟩
  have hbi := hcut i₀
  have hlab' : (centredSquare (x i₀) (hδ i₀) (bot i₀) (hht i₀) (lab i₀) : FlatSquare κ Coupon) =
      Q (sq i₀) := (hsq i₀).symm
  have hport : ∀ p, (Q (sq i₀)).map ((CouponLabel.portPoint (⟨[s.get i₀], [s.get i₀], g⟩ :
      CouponLabel κ Coupon)) p) =
        !₂[x i₀, Sum.elim (fun _ : Fin 1 => bot i₀) (fun _ : Fin 1 => bot i₀ + ht i₀) p, 0] := by
    intro p
    rw [hsq, hl, centredSquare_map_portPoint]
    rcases p with j | j <;>
    · fin_cases j
      simp [portPlace_one]
  have hc : (Q (sq i₀)).corner 0 = x i₀ - δ i₀ ∧ (Q (sq i₀)).corner 1 = bot i₀ ∧
      (Q (sq i₀)).width = 2 * δ i₀ ∧ (Q (sq i₀)).height = ht i₀ := by
    rw [hsq]
    simp [centredSquare]
  -- walls halfway between the square and the next places
  let p : ℝ := if h : i = 0 then -1 else (x ⟨i - 1, by omega⟩ + (x i₀ - δ i₀)) / 2
  let q : ℝ := if h : i + 1 < s.length then (x ⟨i + 1, h⟩ + (x i₀ + δ i₀)) / 2 else 1
  have hp : p < x i₀ - δ i₀ ∧ ∀ k : Fin s.length, (k : ℕ) < i → x k < p := by
    by_cases h0 : i = 0
    · simp only [p, h0, dite_true]
      exact ⟨(hx1 i₀).1, fun k hk => absurd hk (by omega)⟩
    · simp only [p, h0, dite_false]
      have h1 := hsep' ⟨i - 1, by omega⟩ i₀ (show i - 1 < i by omega)
      refine ⟨by linarith, fun k hk => ?_⟩
      have h2 : x k ≤ x ⟨i - 1, by omega⟩ := hx.monotone (show (k : ℕ) ≤ i - 1 by omega)
      linarith
  have hq : x i₀ + δ i₀ < q ∧ ∀ k : Fin s.length, i < (k : ℕ) → q < x k := by
    by_cases h0 : i + 1 < s.length
    · simp only [q, h0, dite_true]
      have h1 := hsep i₀ ⟨i + 1, h0⟩ (show i < i + 1 by omega)
      refine ⟨by linarith, fun k hk => ?_⟩
      have h2 : x ⟨i + 1, h0⟩ ≤ x k := hx.monotone (show i + 1 ≤ (k : ℕ) by omega)
      linarith
    · simp only [q, h0, dite_false]
      exact ⟨(hx1 i₀).2, fun k hk => absurd k.2 (by omega)⟩
  have hd0 := hδ i₀
  refine isSlice_coupon_stepPicture (p := fun _ => p) (q := fun _ => q) continuousOn_const
    continuousOn_const (sq i₀) kl kr (fun _ => low i₀) (fun _ => high i₀) ?_ ⟨?_, ?_⟩ ⟨?_, ?_⟩
    ⟨?_, ?_⟩ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun _ _ => by linarith [hp.1, hq.1]) ?_ ?_
  · rw [hsq]
    exact hl
  · rw [hc.2.1]; exact hbi.1
  · rw [hc.2.1, hc.2.2.2]; exact hbi.2
  · intro k
    have hk := hL k
    refine ⟨by simp [kl, (hhigh _).1], ?_, ?_⟩
    · rw [(hhigh _).2.1]
      exact ((hcut ⟨k, hk.2⟩).2.trans_le (hmono _ _ hk.1 hi'.le)).le
    · exact (hmono (i + 1) _ hi' le_rfl).trans (hhigh _).2.2
  · intro k k' hkk y hy
    rw [hxhigh _ y hy, hxhigh _ y hy]
    exact hx (show (k : ℕ) < k' from hkk)
  · intro k
    have hk := hR k
    refine ⟨by simp [kr, i₀, (hlow _).1], (hlow _).2.1.trans (hmono 0 i (Nat.zero_le _) hi'.le), ?_⟩
    rw [(hlow _).2.2]
    exact ((hmono (i + 1) _ (by omega) hk.le).trans_lt (hcut ⟨_, hk⟩).1).le
  · intro k k' hkk y hy
    rw [hxlow _ y hy, hxlow _ y hy]
    exact hx (show i + 1 + (k : ℕ) < i + 1 + k' from Nat.add_lt_add_left hkk _)
  · refine ⟨fun k => ⟨(hlow i₀).1.trans (by fin_cases k; rfl), ?_, ?_⟩, fun k k' h => ?_⟩
    · exact (hlow i₀).2.1.trans (hmono 0 i (Nat.zero_le _) hi'.le)
    · exact (hc.2.1.trans (hlow i₀).2.2.symm).le
    · fin_cases k; fin_cases k'; exact absurd h (lt_irrefl _)
  · refine ⟨fun k => ⟨(hhigh i₀).1.trans (by fin_cases k; rfl), ?_, ?_⟩, fun k k' h => ?_⟩
    · rw [hc.2.1, hc.2.2.2]
      exact (hhigh i₀).2.1.le
    · exact (hmono (i + 1) _ hi' le_rfl).trans (hhigh _).2.2
    · fin_cases k; fin_cases k'; exact absurd h (lt_irrefl _)
  · intro k
    refine ⟨(hlow i₀).2.2.trans hc.2.1.symm, ?_⟩
    rw [hc.2.1, (hplace i₀ _ (hIcc _ ⟨hbi.1.le, by linarith [hht i₀]⟩)).1, hport]
    rfl
  · intro k
    refine ⟨(hhigh i₀).2.1.trans (by rw [hc.2.1, hc.2.2.2]), ?_⟩
    rw [hc.2.1, hc.2.2.2, (hplace i₀ _ (hIcc _ ⟨by linarith [hht i₀], hbi.2.le⟩)).2, hport]
    rfl
  · intro k y hy
    rw [hxhigh _ y hy]
    exact hp.2 _ (hL k).1
  · intro k y hy
    rw [hxlow _ y hy]
    exact hq.2 _ (show i < i + 1 + (k : ℕ) by omega)
  · intro k y hy
    rw [hc.2.1] at hy
    rw [hxlow _ y ⟨hy.1, by linarith [hy.2, hht i₀]⟩]
    exact ⟨by linarith [hp.1], by linarith [hq.1]⟩
  · intro k y hy
    rw [hc.2.1, hc.2.2.2] at hy
    rw [hxhigh _ y ⟨by linarith [hy.1, hht i₀], hy.2⟩]
    exact ⟨by linarith [hp.1], by linarith [hq.1]⟩
  · intro y _
    rw [hc.1, hc.2.2.1]
    exact ⟨hp.1, by linarith [hq.1]⟩
  · intro j hj1 hj2
    rcases hall j (hj1.trans (hmono (i + 1) _ hi' le_rfl))
      ((hmono 0 i (Nat.zero_le _) hi'.le).trans hj2) with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rcases lt_trichotomy (k : ℕ) i with hk | hk | hk
      · exfalso
        rw [(hlow k).2.2] at hj2
        linarith [(hcut k).2, hmono _ _ hk hi'.le, hht k]
      · exact .inr (.inr (.inl ⟨0, congrArg low (Fin.ext hk.symm)⟩))
      · refine .inr (.inl ⟨⟨(k : ℕ) - (i + 1), by
            simp only [List.length_drop, i₀]
            omega⟩, ?_⟩)
        exact congrArg low (Fin.ext (show i + 1 + ((k : ℕ) - (i + 1)) = k by omega))
    · rcases lt_trichotomy (k : ℕ) i with hk | hk | hk
      · exact .inl ⟨⟨k, by simp only [List.length_take, i₀]; omega⟩, rfl⟩
      · exact .inr (.inr (.inr ⟨0, congrArg high (Fin.ext hk.symm)⟩))
      · exfalso
        rw [(hhigh k).2.1] at hj1
        linarith [(hcut k).1, hmono _ _ hk k.2.le, hht k]
  · intro j hj
    by_cases h' : ∃ k, j = sq k
    · obtain ⟨k, rfl⟩ := h'
      have hck : (Q (sq k)).corner 1 = bot k ∧ (Q (sq k)).height = ht k := by
        rw [hsq]; simp [centredSquare]
      rw [hck.1, hck.2]
      rcases lt_trichotomy (k : ℕ) i with hk | hk | hk
      · exact .inl ((hcut k).2.trans_le (hmono _ _ hk hi'.le))
      · exact absurd (congrArg sq (Fin.ext hk)) hj
      · exact .inr ((hmono _ _ hk k.2.le).trans_lt (hcut k).1)
    · rcases hQ j fun k e => h' ⟨k, e⟩ with h | h
      · exact .inl (h.trans_le (hmono 0 i (Nat.zero_le _) hi'.le))
      · exact .inr ((hmono (i + 1) _ hi' le_rfl).trans_lt h)

/-- One square with strands fanning out below it to the places `u` and above it to the places `v`,
between the walls at `L` and `R`. -/
theorem isSlice_fan {l r s t : List (TangleEnd κ)} {box : Coupon s t} {L R c d bot ht a b : ℝ}
    (hd : 0 < d) (hht : 0 < ht) (j₀ : ι') (hsq : Q j₀ = centredSquare c hd bot hht ⟨s, t, box⟩)
    (hab : a < bot ∧ bot + ht < b) (hcd : L < c - d ∧ c + d < R)
    (kl : Fin l.length → ι) (kr : Fin r.length → ι) (ks : Fin s.length → ι)
    (kt : Fin t.length → ι) (hl : IsRow S l.get kl a b) (hr : IsRow S r.get kr a b)
    (hlL : ∀ i, ∀ y ∈ Icc a b, (S (kl i)).x y < L) (hrR : ∀ i, ∀ y ∈ Icc a b, R < (S (kr i)).x y)
    {u : Fin s.length → ℝ} {v : Fin t.length → ℝ} (hu : StrictMono u) (hv : StrictMono v)
    (huI : ∀ i, u i ∈ Ioo L R) (hvI : ∀ i, v i ∈ Ioo L R) {A B A' B' : ℝ} (hAB : A < B)
    (hB : B ≤ bot) (hAB' : A' < B') (hA' : bot + ht ≤ A')
    (hs : ∀ i, (S (ks i)).tip = s.get i ∧ (S (ks i)).lo ≤ a ∧ (S (ks i)).hi = bot)
    (ht' : ∀ i, (S (kt i)).tip = t.get i ∧ (S (kt i)).lo = bot + ht ∧ b ≤ (S (kt i)).hi)
    (hsx : ∀ i, ∀ y ∈ Icc a bot, (S (ks i)).point y =
      !₂[u i + (portPlace c d s.length i - u i) * heightRamp A B y, y, 0])
    (htx : ∀ i, ∀ y ∈ Icc (bot + ht) b, (S (kt i)).point y =
      !₂[portPlace c d t.length i + (v i - portPlace c d t.length i) * heightRamp A' B' y, y, 0])
    (hall : ∀ i, (S i).lo ≤ b → a ≤ (S i).hi →
      i ∈ range kl ∨ i ∈ range kr ∨ i ∈ range ks ∨ i ∈ range kt)
    (hQ : ∀ j, j ≠ j₀ → (Q j).corner 1 + (Q j).height < a ∨ b < (Q j).corner 1) :
    IsSlice (stepPicture S Q) ⟨l, .coupon box, r⟩ a b := by
  have hc : (Q j₀).corner 0 = c - d ∧ (Q j₀).corner 1 = bot ∧ (Q j₀).width = 2 * d ∧
      (Q j₀).height = ht := by
    rw [hsq]
    simp [centredSquare]
  obtain ⟨hc0, hc1, hcw, hch⟩ := hc
  have xs : ∀ i, ∀ y ∈ Icc a bot, (S (ks i)).x y =
      u i + (portPlace c d s.length i - u i) * heightRamp A B y := fun i y hy =>
    congrArg (fun z : Space => z 0) (hsx i y hy)
  have xt : ∀ i, ∀ y ∈ Icc (bot + ht) b, (S (kt i)).x y =
      portPlace c d t.length i + (v i - portPlace c d t.length i) * heightRamp A' B' y :=
    fun i y hy => congrArg (fun z : Space => z 0) (htx i y hy)
  have hP : ∀ {n i : ℕ}, i < n → portPlace c d n i ∈ Ioo L R := fun hi =>
    ⟨hcd.1.trans (portPlace_mem hd hi).1, (portPlace_mem hd hi).2.trans hcd.2⟩
  refine isSlice_coupon_stepPicture (p := fun _ => L) (q := fun _ => R) continuousOn_const
    continuousOn_const j₀ kl kr ks kt (by rw [hsq]; rfl) (by rw [hc1, hch]; exact hab) hl hr
    ⟨fun i => ⟨(hs i).1, (hs i).2.1, by rw [hc1, (hs i).2.2]⟩, ?_⟩
    ⟨fun i => ⟨(ht' i).1, by rw [hc1, hch, (ht' i).2.1], (ht' i).2.2⟩, ?_⟩
    (fun i => ⟨by rw [hc1, (hs i).2.2], ?_⟩) (fun i => ⟨by rw [hc1, hch, (ht' i).2.1], ?_⟩)
    hlL hrR ?_ ?_ (fun _ _ => by rw [hc0, hcw]; exact ⟨hcd.1, by linarith [hcd.2]⟩)
    (fun _ _ => by linarith) hall hQ
  · intro i j hij y hy
    rw [hc1] at hy
    rw [xs i y hy, xs j y hy]
    exact ramp_lt (hu hij) (portPlace_lt hd hij) _ _ _
  · intro i j hij y hy
    rw [hc1, hch] at hy
    rw [xt i y hy, xt j y hy]
    exact ramp_lt (portPlace_lt hd hij) (hv hij) _ _ _
  · rw [hc1, hsx i bot ⟨hab.1.le, le_rfl⟩, heightRamp_of_ge hAB hB, hsq,
      centredSquare_map_portPoint]
    simp
  · rw [hc1, hch, htx i (bot + ht) ⟨le_rfl, hab.2.le⟩, heightRamp_of_le hAB' hA', hsq,
      centredSquare_map_portPoint]
    simp
  · intro i y hy
    rw [hc1] at hy
    rw [xs i y hy]
    exact ramp_mem (huI i) (hP i.2) _ _ _
  · intro i y hy
    rw [hc1, hch] at hy
    rw [xt i y hy]
    exact ramp_mem (hP i.2) (hvI i) _ _ _

/-- A picture of strands and squares that keep off the sides gives a drawing in the cube. -/
theorem isDrawing_stepPicture [Finite ι] {s t : List (TangleEnd κ)} {D : SlicedTangle κ Coupon s t}
    (hS : ∀ i, ∀ y ∈ Icc (S i).lo (S i).hi, y ∈ Icc (-1 : ℝ) 1 →
      |(S i).x y| < 1 ∧ |(S i).w y| < 1)
    (hQ : ∀ j, -1 < (Q j).corner 0 ∧ (Q j).corner 0 + (Q j).width < 1 ∧ -1 ≤ (Q j).corner 1 ∧
      (Q j).corner 1 + (Q j).height ≤ 1 ∧ (Q j).corner 2 = 0)
    (hcut : ∀ i, (S i).lo ≤ 1 → -1 ≤ (S i).hi → (S i).lo < 1 ∧ -1 < (S i).hi)
    (hne : ∀ i j, i ≠ j → ∀ y, y ∈ Icc (S i).lo (S i).hi → y ∈ Icc (S j).lo (S j).hi →
      (S i).point y ≠ (S j).point y)
    (hword : IsWordPicture (stepPicture S Q) D.slices s (-1) 1) :
    IsDrawing ((stepPicture S Q).restrict {z | z 1 ∈ Icc (-1 : ℝ) 1}) D := by
  refine isDrawing_restrict (fun z hz => ?_) hword
    (isOfArcs_restrict_stepPicture (by norm_num) hcut hne)
  rcases hz with ⟨e, ⟨he, hy⟩, rfl⟩ | hz
  · obtain ⟨i, y, hi, hz⟩ := (mem_ribbonSet_stepPicture S Q).1 ⟨e, he, rfl⟩
    change e.framed.proj = _ at hz
    change e.framed.proj ∈ _ at hy
    rw [hz] at hy
    change |e.framed.proj 0| < 1 ∧ |e.framed.proj 1| ≤ 1 ∧ |e.framed.proj 2| < 1
    rw [hz]
    obtain ⟨hx, hw⟩ := hS i y hi hy
    exact ⟨hx, abs_le.2 hy, hw⟩
  · simp only [mem_iUnion] at hz
    obtain ⟨_, ⟨⟨j, rfl⟩, -⟩, w, rfl⟩ := hz
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := (Q j).map_mem w
    obtain ⟨q0, q1, q2, q3, q4⟩ := hQ j
    exact ⟨abs_lt.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩,
      abs_lt.2 ⟨by linarith, by linarith⟩⟩

end Canon.Skein

end
