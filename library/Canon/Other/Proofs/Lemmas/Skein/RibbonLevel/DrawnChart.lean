import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.Curves
import Canon.Other.Proofs.Knot.Tangle.Sliced

/-!
# Charts of drawn graphs

A graph drawn as a word of slices is cut at its lowest and highest points and its coupons into
strands that are graphs over intervals of heights. A chart lists these strands; it shows a word
when between the levels of the slices they are ordered from left to right as the slices demand.

## Main definitions

* `Canon.Skein.RibbonLevel.Chart`: strands over intervals of heights, with their ends.
* `Canon.Skein.RibbonLevel.Chart.IsWord`: the chart shows a word of slices.
-/

noncomputable section

open Set

namespace Canon.Skein.RibbonLevel

open SlicedTangle

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- Strands over intervals of heights, each with its colour and direction. -/
structure Chart (κ : Type u) where
  /-- The number of strands. -/
  size : ℕ
  /-- The lower ends. -/
  lo : Fin size → ℝ
  /-- The upper ends. -/
  hi : Fin size → ℝ
  /-- The point of a strand at a height. -/
  place : Fin size → ℝ → Point
  /-- The colour and direction of a strand. -/
  strandEnd : Fin size → TangleEnd κ

namespace Chart

variable (C : Chart κ)

/-- The same strands, with the same ends, in other places. -/
abbrev moved (lo hi : Fin C.size → ℝ) (place : Fin C.size → ℝ → Point) : Chart κ :=
  ⟨C.size, lo, hi, place, C.strandEnd⟩

/-- The strands of the list run from left to right at the height. -/
def IsOrdered (y : ℝ) (l : List (Fin C.size)) : Prop :=
  l.Pairwise fun i j => C.place i y 0 < C.place j y 0

/-- The strands of the list reach across the slab. -/
def IsSpanning (a b : ℝ) (l : List (Fin C.size)) : Prop :=
  ∀ i ∈ l, C.lo i ≤ a ∧ b ≤ C.hi i

/-- The list has all strands that reach into the slab, once each. -/
def IsListed (a b : ℝ) (l : List (Fin C.size)) : Prop :=
  l.Nodup ∧ ∀ i, C.lo i ≤ b → a ≤ C.hi i → i ∈ l

variable {n : ℕ} (point : Fin n → Point) (label : Fin n → CouponLabel κ Coupon)

/-- No coupon lies in the slab. -/
def NoCoupon (a b : ℝ) : Prop := ∀ c, point c 1 ∉ Icc a b

/-- Between the strands `A` and `B` the chart shows one elementary tangle in the slab. -/
def IsGenerator (a b : ℝ) (A B : List (Fin C.size)) : Generator κ Coupon → Prop
  | .crossing x y o => ∃ i j, C.strandEnd i = x ∧ C.strandEnd j = y ∧
      C.IsSpanning a b [i, j] ∧ C.IsListed a b (A ++ i :: j :: B) ∧ NoCoupon point a b ∧
      (∀ t ∈ Icc a b, C.IsOrdered t (A ++ i :: B) ∧ C.IsOrdered t (A ++ j :: B)) ∧
      C.place i a 0 < C.place j a 0 ∧ C.place j b 0 < C.place i b 0 ∧
      ∀ t ∈ Icc a b, C.place i t 0 = C.place j t 0 →
        bif o then C.place j t 2 < C.place i t 2 else C.place i t 2 < C.place j t 2
  | .cup x => ∃ i j m, m ∈ Ioo a b ∧ C.strandEnd i = x ∧ C.strandEnd j = x.flip ∧
      C.lo i = m ∧ C.lo j = m ∧ b ≤ C.hi i ∧ b ≤ C.hi j ∧
      C.IsListed a b (A ++ i :: j :: B) ∧ NoCoupon point a b ∧
      C.place i m = C.place j m ∧
      (∀ t ∈ Icc m b, C.IsOrdered t (A ++ i :: B) ∧ C.IsOrdered t (A ++ j :: B)) ∧
      ∀ t ∈ Ioc m b, C.place i t 0 < C.place j t 0
  | .cap x => ∃ i j m, m ∈ Ioo a b ∧ C.strandEnd i = x ∧ C.strandEnd j = x.flip ∧
      C.hi i = m ∧ C.hi j = m ∧ C.lo i ≤ a ∧ C.lo j ≤ a ∧
      C.IsListed a b (A ++ i :: j :: B) ∧ NoCoupon point a b ∧
      C.place i m = C.place j m ∧
      (∀ t ∈ Icc a m, C.IsOrdered t (A ++ i :: B) ∧ C.IsOrdered t (A ++ j :: B)) ∧
      ∀ t ∈ Ico a m, C.place i t 0 < C.place j t 0
  | @Generator.coupon _ _ src tgt box => ∃ (c : Fin n) (below above : List (Fin C.size)),
      label c = ⟨src, tgt, box⟩ ∧ point c 1 ∈ Ioo a b ∧
      (∀ c', point c' 1 ∈ Icc a b → c' = c) ∧
      below.map C.strandEnd = src ∧ above.map C.strandEnd = tgt ∧
      (∀ i ∈ below, C.lo i ≤ a ∧ C.hi i = point c 1) ∧
      (∀ i ∈ above, C.lo i = point c 1 ∧ b ≤ C.hi i) ∧
      (∀ i ∈ below ++ above, C.place i (point c 1) = point c) ∧
      C.IsListed a b (A ++ below ++ above ++ B) ∧
      (∀ i ∈ A, C.place i (point c 1) 0 < point c 0) ∧
      (∀ i ∈ B, point c 0 < C.place i (point c 1) 0) ∧
      (∀ t ∈ Ico a (point c 1), C.IsOrdered t (A ++ below ++ B)) ∧
      ∀ t ∈ Ioc (point c 1) b, C.IsOrdered t (A ++ above ++ B)

/-- The chart shows one slice in the slab. -/
def IsSlice (x : Slice κ Coupon) (a b : ℝ) : Prop :=
  ∃ A B : List (Fin C.size), A.map C.strandEnd = x.left ∧ B.map C.strandEnd = x.right ∧
    C.IsSpanning a b (A ++ B) ∧ (∀ t ∈ Icc a b, C.IsOrdered t (A ++ B)) ∧
    C.IsGenerator point label a b A B x.gen

/-- The chart shows the word of slices between the heights `a` and `b`. -/
def IsWord : List (Slice κ Coupon) → List (TangleEnd κ) → ℝ → ℝ → Prop
  | [], s, a, b => NoCoupon point a b ∧ ∃ l : List (Fin C.size), l.map C.strandEnd = s ∧
      C.IsListed a b l ∧ C.IsSpanning a b l ∧ ∀ t ∈ Icc a b, C.IsOrdered t l
  | x :: w, _, a, b => ∃ c ∈ Ioo a b, C.IsSlice point label x a c ∧ IsWord w x.tgt c b

end Chart

end Canon.Skein.RibbonLevel

end
