import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.Model.Ends

/-!
# The coupons of the model graph

The four coupons are apart, every place on one is an end of the run of an arc, and, as the numbers
of ends and of places agree, every end is at a place.

## Main results

* `Canon.JohnsonModel.couponSquare_inj`
* `Canon.JohnsonModel.exists_isPortOf`: every place is an end.
* `Canon.JohnsonModel.exists_port_eq`: every end is at a place.
-/

noncomputable section

open Real Set Function
open scoped Manifold ContDiff

namespace Canon.JohnsonModel

universe u v

open StandardSurface (holeAbscissa)
open Skein.RibbonExamples (flatCoupon_apply)

variable {l : Layout} {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  (C : Colouring l κ) (B : Boxes C Coupon)

/-- The height, the depth and the extent of the coupons. -/
lemma couponSquare_mem (c : Fin 4) {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ × ℝ) 1) :
    (c = 0 ∧ couponSquare l c p 1 ∈ Icc (-1 : ℝ) (Layout.lowerTop false) ∧
        couponSquare l c p 2 = 0) ∨
      (c = 1 ∧ couponSquare l c p 1 ∈ Icc (-(17 / 20) : ℝ) (Layout.lowerTop true) ∧
        couponSquare l c p 2 = Layout.depth) ∨
      (c = 2 ∧ couponSquare l c p 1 ∈ Icc (l.upperBottom false) (l.upperTop false) ∧
        couponSquare l c p 2 = 0) ∨
      (c = 3 ∧ couponSquare l c p 1 ∈ Icc (l.upperBottom true) (l.upperTop true) ∧
        couponSquare l c p 2 = Layout.depth) := by
  obtain ⟨⟨-, h0⟩, ⟨-, h1⟩⟩ := hp
  simp only [Prod.snd_zero, Prod.snd_one] at h0 h1
  have hu : ∀ m, l.upperTop m = l.upperBottom m + 3 / 100 := fun m => by
    cases m <;> simp [Layout.upperTop, Layout.upperBottom] <;> ring
  fin_cases c <;> simp [couponSquare, flatCoupon_apply, Layout.lowerTop, hu] <;>
    constructor <;> linarith

lemma couponSquare_inj {c c' : Fin 4} {p p' : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ × ℝ) 1)
    (hp' : p' ∈ Icc (0 : ℝ × ℝ) 1) (h : couponSquare l c p = couponSquare l c' p') :
    c = c' ∧ p = p' := by
  have hd := Layout.depth_pos
  have hc := Layout.three_le_holeAbscissa l.pair
  have hb := fun m => (l.upperBottom_mem m).1
  have ht := fun m => (Layout.lowerTop_mem m).2
  have hcc : c = c' := by
    rcases couponSquare_mem (l := l) c hp with ⟨rfl, ⟨a, b⟩, z⟩ | ⟨rfl, ⟨a, b⟩, z⟩ |
      ⟨rfl, ⟨a, b⟩, z⟩ | ⟨rfl, ⟨a, b⟩, z⟩ <;>
    rcases couponSquare_mem (l := l) c' hp' with ⟨rfl, ⟨a', b'⟩, z'⟩ | ⟨rfl, ⟨a', b'⟩, z'⟩ |
      ⟨rfl, ⟨a', b'⟩, z'⟩ | ⟨rfl, ⟨a', b'⟩, z'⟩ <;>
    first
      | rfl
      | (rw [h] at a b z; linarith [hb false, hb true, ht false, ht true])
  subst hcc
  refine ⟨rfl, ?_⟩
  fin_cases c <;>
    exact Skein.RibbonExamples.flatCoupon_injective _ (by norm_num) (by norm_num) h

/-- Every place of a coupon is an end of a run of the colour and direction of the place. -/
lemma exists_isPortOf (x : Σ c, ((pieces C B).label c).Port) :
    ∃ e τ, IsPortOf C e τ ((pieces C B).portAt x) (((pieces C B).label x.1).portEnd x.2)
      (x.2.elim (fun _ => false) fun _ => true) := by
  have hmir : ∀ (s : List (TangleEnd κ)) (j : ℕ) (hj : j < (Colouring.mirrorEnds s).length),
      ∃ (k : ℕ) (hk : k < s.length), (k : ℝ) + 1 = s.length - j ∧
        (Colouring.mirrorEnds s)[j] = (s[k]).flip := fun s j hj => by
    have hj' : j < s.length := by simpa [Colouring.mirrorEnds] using hj
    refine ⟨s.length - 1 - j, by omega, ?_, by simp [Colouring.mirrorEnds]⟩
    rw [Nat.cast_sub (by omega : j ≤ s.length - 1), Nat.cast_sub (by omega : 1 ≤ s.length)]
    push_cast
    ring
  have hlow : ∀ (j : ℕ) (hj : j < C.lowerEnds.length) (m : Bool),
      ∃ e τ, IsPortOf C e τ
        (place l m (-2 + 5 / 2 * ((j : ℝ) + 1) / (C.lowerEnds.length + 1)) (Layout.lowerTop m))
        (bif m then (C.lowerEnds[j]).flip else C.lowerEnds[j]) true := fun j hj m => by
    have hlen : ((C.lowerEnds.length : ℕ) : ℝ) + 1 = 2 * l.pair + l.points + 3 := by
      rw [length_lowerEnds]; push_cast; ring
    rw [hlen]
    rcases lowerEnds_cases C j hj with ⟨i, s, hi, hend, hpos⟩ | ⟨k, hend, hk⟩
    · rw [hpos, hend]
      rcases hi.lt_or_eq with hlt | heq
      · exact ⟨_, s, by
          simpa [Layout.startPort, Layout.startHeight, Layout.lowerPort, hlt.le] using
            isPortOf_loop C hlt.ne m s⟩
      · refine ⟨.inr (.inl (s, m)), false, ?_⟩
        obtain rfl : i = ⟨l.pair, l.pair_lt⟩ := Fin.ext heq
        simpa [Layout.lowerPort] using isPortOf_rise C s m false
    · refine ⟨.inr (.inr k), m, ?_⟩
      rw [hend, hk]
      have := isPortOf_point C k m
      push_cast
      simpa [Layout.pointPort, show (2 : ℝ) * l.pair + 2 + k + 1 = 2 * l.pair + k + 3 by ring]
        using this
  have hmid : ∀ (j : ℕ) (hj : j < C.middleEnds.length) (m : Bool),
      ∃ e τ, IsPortOf C e τ
        (place l m (-2 + 7 / 10 * ((j : ℝ) + 1) / 3) (l.upperBottom m))
        (bif m then (C.middleEnds[j]).flip else C.middleEnds[j]) false := fun j hj m => by
    have hj2 : j < 2 := by simpa [Colouring.middleEnds] using hj
    interval_cases j
    · refine ⟨.inr (.inl (false, m)), true, ?_⟩
      have h := isPortOf_rise C false m true
      simpa [Layout.middlePort, bit, Colouring.middleEnds] using h
    · refine ⟨.inr (.inl (true, m)), true, ?_⟩
      have h := isPortOf_rise C true m true
      simpa [Layout.middlePort, bit, Colouring.middleEnds] using h
  have hup : ∀ (j : ℕ) (hj : j < C.upperEnds.length) (m : Bool),
      ∃ e τ, IsPortOf C e τ
        (place l m (-2 + 7 / 10 * ((j : ℝ) + 1) / (C.upperEnds.length + 1)) (l.upperTop m))
        (bif m then (C.upperEnds[j]).flip else C.upperEnds[j]) true := fun j hj m => by
    obtain ⟨i, s, hi, hend, hpos⟩ := upperEnds_cases C j hj
    have hlen : ((C.upperEnds.length : ℕ) : ℝ) + 1 = 2 * ((l.genus : ℝ) - l.pair) - 1 := by
      have hp := l.pair_lt
      rw [length_upperEnds]
      push_cast [Nat.cast_sub (show l.pair ≤ l.genus - 1 by omega),
        Nat.cast_sub (show 1 ≤ l.genus by omega)]
      ring
    rw [hlen, hpos, hend]
    exact ⟨_, s, by
      simpa [Layout.startPort, Layout.startHeight, Layout.upperPort, hi.not_ge] using
        isPortOf_loop C hi.ne' m s⟩
  have hq : ∀ {u v : EuclideanSpace ℝ (Fin 3)}, u 0 = v 0 → u 1 = v 1 → u 2 = v 2 → u = v :=
    fun h0 h1 h2 => by ext k; fin_cases k <;> assumption
  have hsq : ∀ (c : Fin 4) (P : ℝ × ℝ) (m : Bool) (X y : ℝ),
      couponSquare l c P 0 = (bif m then 2 * l.centre - X else X) → couponSquare l c P 1 = y →
      couponSquare l c P 2 = (bif m then Layout.depth else 0) →
      couponSquare l c P = place l m X y := fun c P m X y h0 h1 h2 =>
    hq (h0.trans (place_zero l m X y).symm) (h1.trans (place_one l m X y).symm)
      (h2.trans (place_two l m X y).symm)
  have h0 : ∀ j : Fin C.lowerEnds.length, ∃ e τ, IsPortOf C e τ
      (couponSquare l 0 (((j : ℕ) + 1 : ℝ) / (C.lowerEnds.length + 1), 1)) C.lowerEnds[(j : ℕ)]
        true := fun j => by
    obtain ⟨e, τ, h⟩ := hlow j j.2 false
    refine ⟨e, τ, (hsq 0 _ false _ _ ?_ ?_ ?_) ▸ h⟩ <;>
      simp [couponSquare, flatCoupon_apply, Layout.lowerTop] <;> ring
  have h1 : ∀ j : Fin (Colouring.mirrorEnds C.lowerEnds).length, ∃ e τ, IsPortOf C e τ
      (couponSquare l 1 (((j : ℕ) + 1 : ℝ) / ((Colouring.mirrorEnds C.lowerEnds).length + 1), 1))
      (Colouring.mirrorEnds C.lowerEnds)[(j : ℕ)] true := fun j => by
    obtain ⟨k, hk, hkj, hend⟩ := hmir C.lowerEnds j j.2
    obtain ⟨e, τ, h⟩ := hlow k hk true
    rw [hkj] at h
    rw [hend]
    refine ⟨e, τ, (hsq 1 _ true _ _ ?_ ?_ ?_) ▸ h⟩ <;>
      simp [couponSquare, flatCoupon_apply, Layout.lowerTop, Colouring.mirrorEnds] <;>
      field_simp <;> ring
  have h2 : ∀ j : Fin C.middleEnds.length, ∃ e τ, IsPortOf C e τ
      (couponSquare l 2 (((j : ℕ) + 1 : ℝ) / (C.middleEnds.length + 1), 0))
      C.middleEnds[(j : ℕ)] false := fun j => by
    obtain ⟨e, τ, h⟩ := hmid j j.2 false
    refine ⟨e, τ, (hsq 2 _ false _ _ ?_ ?_ ?_) ▸ h⟩ <;>
      simp [couponSquare, flatCoupon_apply, Colouring.middleEnds]
    ring
  have h2' : ∀ j : Fin C.upperEnds.length, ∃ e τ, IsPortOf C e τ
      (couponSquare l 2 (((j : ℕ) + 1 : ℝ) / (C.upperEnds.length + 1), 1))
      C.upperEnds[(j : ℕ)] true := fun j => by
    obtain ⟨e, τ, h⟩ := hup j j.2 false
    refine ⟨e, τ, (hsq 2 _ false _ _ ?_ ?_ ?_) ▸ h⟩ <;>
      simp [couponSquare, flatCoupon_apply, Layout.upperBottom, Layout.upperTop] <;> ring
  have h3 : ∀ j : Fin (Colouring.mirrorEnds C.middleEnds).length, ∃ e τ, IsPortOf C e τ
      (couponSquare l 3 (((j : ℕ) + 1 : ℝ) / ((Colouring.mirrorEnds C.middleEnds).length + 1), 0))
      (Colouring.mirrorEnds C.middleEnds)[(j : ℕ)] false := fun j => by
    obtain ⟨k, hk, hkj, hend⟩ := hmir C.middleEnds j j.2
    obtain ⟨e, τ, h⟩ := hmid k hk true
    rw [hkj] at h
    rw [hend]
    refine ⟨e, τ, (hsq 3 _ true _ _ ?_ ?_ ?_) ▸ h⟩ <;>
      simp [couponSquare, flatCoupon_apply, Colouring.middleEnds, Colouring.mirrorEnds]
    ring
  have h3' : ∀ j : Fin (Colouring.mirrorEnds C.upperEnds).length, ∃ e τ, IsPortOf C e τ
      (couponSquare l 3 (((j : ℕ) + 1 : ℝ) / ((Colouring.mirrorEnds C.upperEnds).length + 1), 1))
      (Colouring.mirrorEnds C.upperEnds)[(j : ℕ)] true := fun j => by
    obtain ⟨k, hk, hkj, hend⟩ := hmir C.upperEnds j j.2
    obtain ⟨e, τ, h⟩ := hup k hk true
    rw [hkj] at h
    rw [hend]
    refine ⟨e, τ, (hsq 3 _ true _ _ ?_ ?_ ?_) ▸ h⟩ <;>
      simp [couponSquare, flatCoupon_apply, Layout.upperBottom, Layout.upperTop,
        Colouring.mirrorEnds] <;> field_simp <;> ring
  obtain ⟨c, p⟩ := x
  fin_cases c
  · rcases p with j | j
    · exact absurd j.2 (Nat.not_lt_zero _)
    · exact h0 j
  · rcases p with j | j
    · exact absurd j.2 (Nat.not_lt_zero _)
    · exact h1 j
  · rcases p with j | j
    · exact h2 j
    · exact h2' j
  · rcases p with j | j
    · exact h3 j
    · exact h3' j

/-- The numbers of ends of runs and of places agree, so every end is at a place. -/
lemma exists_port_eq (e : Arc l) (τ : Bool) :
    ∃ x, arcPath l e (runEnd τ) = (pieces C B).portAt x := by
  choose E T hET using exists_isPortOf C B
  have hport : Injective (pieces C B).portAt := by
    rintro ⟨c, p⟩ ⟨c', p'⟩ h
    obtain ⟨hc, hpp⟩ := couponSquare_inj (((pieces C B).label c).portPoint_mem p)
      (((pieces C B).label c').portPoint_mem p') h
    subst hc
    exact congrArg (Sigma.mk c) (((pieces C B).label c).portPoint_injective hpp)
  have hinj : Injective fun x => (E x, T x) := fun x y h => by
    obtain ⟨hE, hT⟩ := Prod.ext_iff.1 h
    refine hport ?_
    have hx := (hET x).1
    dsimp only at hE hT
    rw [hE, hT] at hx
    exact hx.symm.trans (hET y).1
  have hcard : Fintype.card (Σ c, ((pieces C B).label c).Port) = Fintype.card (Arc l × Bool) := by
    have hp := l.pair_lt
    have hsub : Fintype.card {i : Fin l.genus // i.1 ≠ l.pair} = l.genus - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin,
        show Fintype.card {i : Fin l.genus // i.1 = l.pair} = 1 from
          Fintype.card_eq_one_iff.2 ⟨⟨⟨l.pair, hp⟩, rfl⟩, fun x => Subtype.ext (Fin.ext x.2)⟩]
    rw [Fintype.card_sigma]
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, Fintype.card_bool, hsub]
    show ∑ c : Fin 4, (((pieces C B).label c).bottom.length + ((pieces C B).label c).top.length) = _
    rw [Fin.sum_univ_four]
    simp [pieces, Colouring.mirrorEnds, Colouring.middleEnds, length_lowerEnds, length_upperEnds]
    omega
  obtain ⟨x, hx⟩ := ((Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, hcard⟩).2 (e, τ)
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hx
  refine ⟨x, ?_⟩
  dsimp only at h1 h2
  rw [← h1, ← h2]
  exact (hET x).1

end Canon.JohnsonModel

end
