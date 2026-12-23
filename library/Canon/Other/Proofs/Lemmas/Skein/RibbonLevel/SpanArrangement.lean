import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Join
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.SlabPictures

/-!
# Arrangements spanning a slab

An arrangement of arcs and squares spans a slab between two rows of ends when it lies in the slab
inside the box, has no junctions to seek inside, and meets the two faces only in ends of arcs that
are there vertical over the places of the ends and framed as in a drawing. Two arrangements that
span adjacent slabs span the union of these, and the words of their pictures follow each other.

## Main definitions

* `Canon.Skein.RibbonLevel.IsLineEnd`, `Canon.Skein.RibbonLevel.IsSpan`.

## Main results

* `Canon.Skein.RibbonLevel.IsSpan.sum`: stacking.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

open RibbonExamples (Space framedPoint)

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- Two arrangements together. -/
def RibbonArrangement.sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] (A B : RibbonArrangement κ Coupon I M) :
    RibbonArrangement κ Coupon I M where
  Loop := A.Loop ⊕ B.Loop
  Arc := A.Arc ⊕ B.Arc
  Square := A.Square ⊕ B.Square
  finite_loop := inferInstance
  finite_arc := inferInstance
  finite_square := inferInstance
  loop := Sum.elim A.loop B.loop
  arc := Sum.elim A.arc B.arc
  square := Sum.elim A.square B.square
  loopColour := Sum.elim A.loopColour B.loopColour
  arcColour := Sum.elim A.arcColour B.arcColour
  label := Sum.elim A.label B.label

/-- The picture of two arrangements together. -/
lemma RibbonArrangement.picture_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] (A B : RibbonArrangement κ Coupon I M) :
    (A.sum B).picture = A.picture.union B.picture := by
  refine Prod.ext ?_ ?_
  · refine Eq.trans ?_ (union_union_union_comm _ _ _ _)
    exact congrArg₂ (· ∪ ·) iUnion_sum iUnion_sum
  · refine Eq.trans (congrArg range (funext fun c => ?_)) (Set.Sum.elim_range
      (fun c => ((fun p : Icc (0 : ℝ × ℝ) 1 => A.square c p, A.label c) :
        (Icc (0 : ℝ × ℝ) 1 → M) × CouponLabel κ Coupon))
      fun c => (fun p : Icc (0 : ℝ × ℝ) 1 => B.square c p, B.label c))
    cases c <;> rfl

section Sum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {A B : RibbonArrangement κ Coupon I M}

/-- Arcs that go on as each other in one of two arrangements do so in both together. -/
lemma RibbonArrangement.IsJunction.sum_inl {k l : A.Arc} (h : A.IsJunction k l) :
    (A.sum B).IsJunction (.inl k) (.inl l) := by
  obtain ⟨g, α, β, h⟩ := h
  exact ⟨g, α, β, ⟨h.colour_eq, h.smooth, h.smooth_left, h.deriv_left, h.left_one, h.smooth_right,
    h.deriv_right, h.right_zero, h.eq_left, h.eq_right⟩⟩

/-- Arcs that go on as each other in the second of two arrangements do so in both together. -/
lemma RibbonArrangement.IsJunction.sum_inr {k l : B.Arc} (h : B.IsJunction k l) :
    (A.sum B).IsJunction (.inr k) (.inr l) := by
  obtain ⟨g, α, β, h⟩ := h
  exact ⟨g, α, β, ⟨h.colour_eq, h.smooth, h.smooth_left, h.deriv_left, h.left_one, h.smooth_right,
    h.deriv_right, h.right_zero, h.eq_left, h.eq_right⟩⟩

omit [IsManifold I ∞ M] in
/-- An end that is attached in one of two arrangements is attached in both together. -/
lemma RibbonArrangement.IsAttached.sum_inl {k : A.Arc} {d : Fin 2} (h : A.IsAttached (k, d)) :
    (A.sum B).IsAttached (.inl k, d) := by
  obtain ⟨⟨c, q⟩, h⟩ := h
  exact ⟨⟨.inl c, q⟩, h⟩

omit [IsManifold I ∞ M] in
/-- An end that is attached in the second of two arrangements is attached in both together. -/
lemma RibbonArrangement.IsAttached.sum_inr {k : B.Arc} {d : Fin 2} (h : B.IsAttached (k, d)) :
    (A.sum B).IsAttached (.inr k, d) := by
  obtain ⟨⟨c, q⟩, h⟩ := h
  exact ⟨⟨.inr c, q⟩, h⟩

/-- Two joinable arrangements without circles are joinable together when an arc of one meets no
square of the other, squares are apart, and arcs meet only at junctions. -/
theorem RibbonArrangement.IsJoinable.sum (hA : A.IsJoinable) (hB : B.IsJoinable)
    (hA₀ : IsEmpty A.Loop) (hB₀ : IsEmpty B.Loop)
    (hmeet : ∀ k l, ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      (A.arc k u).proj = (B.arc l v).proj →
        (u = 1 ∧ v = 0 ∧ (A.sum B).IsJunction (.inl k) (.inr l)) ∨
          (u = 0 ∧ v = 1 ∧ (A.sum B).IsJunction (.inr l) (.inl k)))
    (hAB : ∀ k c, ∀ u ∈ Icc (0 : ℝ) 1, ∀ q ∈ Icc (0 : ℝ × ℝ) 1,
      B.square c q ≠ (A.arc k u).proj)
    (hBA : ∀ k c, ∀ u ∈ Icc (0 : ℝ) 1, ∀ q ∈ Icc (0 : ℝ × ℝ) 1,
      A.square c q ≠ (B.arc k u).proj)
    (hsq : ∀ c d, ∀ q ∈ Icc (0 : ℝ × ℝ) 1, ∀ q' ∈ Icc (0 : ℝ × ℝ) 1,
      A.square c q ≠ B.square d q') :
    (A.sum B).IsJoinable where
  loop_regular i := i.casesOn (fun i => (hA₀.false i).elim) fun i => (hB₀.false i).elim
  loop_periodic i := i.casesOn (fun i => (hA₀.false i).elim) fun i => (hB₀.false i).elim
  loop_injective i := i.casesOn (fun i => (hA₀.false i).elim) fun i => (hB₀.false i).elim
  loop_ne_arc i := i.casesOn (fun i => (hA₀.false i).elim) fun i => (hB₀.false i).elim
  loop_notMem_square i := i.casesOn (fun i => (hA₀.false i).elim) fun i => (hB₀.false i).elim
  arc_regular k := k.casesOn hA.arc_regular hB.arc_regular
  arc_meet k l u hu v hv he := by
    rcases k with k | k <;> rcases l with l | l
    · rcases hA.arc_meet k l u hu v hv he with ⟨e, e'⟩ | ⟨e, e', hj⟩ | ⟨e, e', hj⟩
      exacts [.inl ⟨congrArg Sum.inl e, e'⟩, .inr (.inl ⟨e, e', hj.sum_inl⟩),
        .inr (.inr ⟨e, e', hj.sum_inl⟩)]
    · rcases hmeet k l u hu v hv he with ⟨e, e', hj⟩ | ⟨e, e', hj⟩
      exacts [.inr (.inl ⟨e, e', hj⟩), .inr (.inr ⟨e, e', hj⟩)]
    · rcases hmeet l k v hv u hu he.symm with ⟨e, e', hj⟩ | ⟨e, e', hj⟩
      exacts [.inr (.inr ⟨e', e, hj⟩), .inr (.inl ⟨e', e, hj⟩)]
    · rcases hB.arc_meet k l u hu v hv he with ⟨e, e'⟩ | ⟨e, e', hj⟩ | ⟨e, e', hj⟩
      exacts [.inl ⟨congrArg Sum.inr e, e'⟩, .inr (.inl ⟨e, e', hj.sum_inr⟩),
        .inr (.inr ⟨e, e', hj.sum_inr⟩)]
  smooth_square c := c.casesOn hA.smooth_square hB.smooth_square
  immersed_square c := c.casesOn hA.immersed_square hB.immersed_square
  injOn_square c d q hq q' hq' he := by
    rcases c with c | c <;> rcases d with d | d
    · exact ⟨congrArg Sum.inl (hA.injOn_square c d q hq q' hq' he).1,
        (hA.injOn_square c d q hq q' hq' he).2⟩
    · exact absurd he (hsq c d q hq q' hq')
    · exact absurd he.symm (hsq d c q' hq' q hq)
    · exact ⟨congrArg Sum.inr (hB.injOn_square c d q hq q' hq' he).1,
        (hB.injOn_square c d q hq q' hq' he).2⟩
  arc_notMem_square k u hu c hc := by
    rcases k with k | k <;> rcases c with c | c
    · exact hA.arc_notMem_square k u hu c hc
    · obtain ⟨q, hq, e⟩ := hc
      exact hAB k c u (Ioo_subset_Icc_self hu) q hq e
    · obtain ⟨q, hq, e⟩ := hc
      exact hBA k c u (Ioo_subset_Icc_self hu) q hq e
    · exact hB.arc_notMem_square k u hu c hc
  end_notMem_square := fun ⟨k, d⟩ hn c hc => by
    rcases k with k | k <;> rcases c with c | c
    · exact hA.end_notMem_square (k, d) (mt IsAttached.sum_inl hn) c hc
    · obtain ⟨q, hq, e⟩ := hc
      exact hAB k c _ (arcEnd_mem_Icc d) q hq e
    · obtain ⟨q, hq, e⟩ := hc
      exact hBA k c _ (arcEnd_mem_Icc d) q hq e
    · exact hB.end_notMem_square (k, d) (mt IsAttached.sum_inr hn) c hc
  port_used := fun ⟨c, x⟩ => by
    rcases c with c | c
    · obtain ⟨⟨k, d⟩, h⟩ := hA.port_used ⟨c, x⟩
      exact ⟨(.inl k, d), h⟩
    · obtain ⟨⟨k, d⟩, h⟩ := hB.port_used ⟨c, x⟩
      exact ⟨(.inr k, d), h⟩
  attached k d c x he := by
    rcases k with k | k <;> rcases c with c | c
    · exact hA.attached k d c x he
    · exact absurd he.symm (hAB k c _ (arcEnd_mem_Icc d) _ (CouponLabel.portPoint_mem _ _))
    · exact absurd he.symm (hBA k c _ (arcEnd_mem_Icc d) _ (CouponLabel.portPoint_mem _ _))
    · exact hB.attached k d c x he

end Sum

namespace RibbonLevel

/-- The side of an arc over an end of the bottom line. -/
def bottomEnd (e : TangleEnd κ) : Fin 2 := bif e.2 then 0 else 1

/-- The side of an arc under an end of the top line. -/
def topEnd (e : TangleEnd κ) : Fin 2 := bif e.2 then 1 else 0

/-- The framing of a vertical strand with the given direction in a drawing. -/
def lineFraming (up : Bool) : Space := (bif up then -1 else 1 : ℝ) • EuclideanSpace.single 0 1

/-- The arc is near its side `b` vertical through `(p, h)` with the colour and direction of the
end `e` and framed as in a drawing. -/
def IsLineEnd (γ : ℝ → TangentBundle (𝓡 3) Space) (col : κ) (e : TangleEnd κ) (p h : ℝ)
    (b : Fin 2) : Prop :=
  col = e.1 ∧ ∃ c : ℝ, 0 < c ∧ γ =ᶠ[𝓝[Icc (0 : ℝ) 1] ((b : ℕ) : ℝ)] fun u =>
    framedPoint !₂[p, h + (bif e.2 then c else -c) * (u - (b : ℕ)), 0] (lineFraming e.2)

variable {γ : ℝ → TangentBundle (𝓡 3) Space} {col : κ} {e : TangleEnd κ} {p h : ℝ} {b : Fin 2}

/-- A line end lies at its place. -/
lemma IsLineEnd.proj_eq (hγ : IsLineEnd γ col e p h b) :
    (γ ((b : ℕ) : ℝ)).proj = !₂[p, h, 0] := by
  obtain ⟨-, c, -, he⟩ := hγ
  rw [he.self_of_nhdsWithin (arcEnd_mem_Icc b)]
  simp

/-- The decorated points of an arc where it runs along a vertical line. -/
lemma ribbonPoint_eq_of_eventuallyEq {u u₀ k : ℝ} {w : Space} (hu : u ∈ Icc (0 : ℝ) 1)
    (he : γ =ᶠ[𝓝[Icc (0 : ℝ) 1] u] fun v => framedPoint !₂[p, h + k * (v - u₀), 0] w) (r : ℝ) :
    ((γ u, ⟨(γ u).proj, r • velocityIn γ (Icc 0 1) u⟩, col) : RibbonPoint κ (𝓡 3) Space) =
      (framedPoint !₂[p, h + k * (u - u₀), 0] w,
        framedPoint !₂[p, h + k * (u - u₀), 0] ((r * k) • EuclideanSpace.single 1 1), col) := by
  have hd : HasDerivAt (fun u : ℝ => (!₂[p, h + k * (u - u₀), 0] : Space))
      (k • EuclideanSpace.single 1 1) u := by
    have e1 : ∀ y : ℝ, (!₂[p, y, 0] : Space) =
        (!₂[p, 0, 0] : Space) + y • EuclideanSpace.single 1 1 := fun y => by
      ext i; fin_cases i <;> simp
    simp only [fun v : ℝ => e1 (h + k * (v - u₀))]
    exact ((((hasDerivAt_id' u).sub_const _).const_mul k).const_add h
      |>.congr_deriv (mul_one k)).smul_const _ |>.const_add _
  have hv : velocityIn γ (Icc 0 1) u = k • (EuclideanSpace.single 1 1 : Space) :=
    (velocityIn_congr_nhds he hu).trans (RibbonExamples.velocityWithin_eq _ hd hu)
  have hval : γ u = framedPoint !₂[p, h + k * (u - u₀), 0] w := he.self_of_nhdsWithin hu
  refine Prod.ext hval (Prod.ext ?_ rfl)
  show (⟨(γ u).proj, r • velocityIn γ (Icc 0 1) u⟩ : TangentBundle (𝓡 3) Space) = _
  rw [hv, hval]
  exact congrArg (framedPoint _) (smul_smul r k _)

/-- The decorated points of an arc at a line end. -/
lemma IsLineEnd.framedPoint_eq (hγ : IsLineEnd γ col e p h b) :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ,
      ((γ ((b : ℕ) : ℝ), ⟨(γ ((b : ℕ) : ℝ)).proj,
          r • velocityIn γ (Icc 0 1) ((b : ℕ) : ℝ)⟩, col) : RibbonPoint κ (𝓡 3) Space) =
        (framedPoint !₂[p, h, 0] (lineFraming e.2),
          framedPoint !₂[p, h, 0]
            ((r * bif e.2 then c else -c) • EuclideanSpace.single 1 1), e.1) := by
  obtain ⟨hcol, c, hc, he⟩ := hγ
  exact ⟨c, hc, fun r => (ribbonPoint_eq_of_eventuallyEq (arcEnd_mem_Icc b) he r).trans
    (by simp [hcol])⟩

/-- An arrangement that spans the slab `a ≤ z ≤ b` from the ends `s` at the places `P` to the
ends `t` at the places `Q`. -/
structure IsSpan (A : RibbonArrangement κ Coupon (𝓡 3) Space) (s t : List (TangleEnd κ))
    (P : Fin s.length → ℝ) (Q : Fin t.length → ℝ) (a b : ℝ) : Prop where
  no_loop : IsEmpty A.Loop
  joinable : A.IsJoinable
  arc_mem : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1,
    |(A.arc k u).proj 0| < 1 ∧ (A.arc k u).proj 1 ∈ Icc a b ∧ |(A.arc k u).proj 2| < 1
  square_mem : ∀ c, ∀ q ∈ Icc (0 : ℝ × ℝ) 1,
    |A.square c q 0| < 1 ∧ A.square c q 1 ∈ Ioo a b ∧ |A.square c q 2| < 1
  bottom : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, (A.arc k u).proj 1 = a →
    ∃ i, u = ((bottomEnd (s.get i) : ℕ) : ℝ) ∧
      IsLineEnd (A.arc k) (A.arcColour k) (s.get i) (P i) a (bottomEnd (s.get i))
  exists_bottom : ∀ i, ∃ k,
    IsLineEnd (A.arc k) (A.arcColour k) (s.get i) (P i) a (bottomEnd (s.get i))
  top : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, (A.arc k u).proj 1 = b →
    ∃ i, u = ((topEnd (t.get i) : ℕ) : ℝ) ∧
      IsLineEnd (A.arc k) (A.arcColour k) (t.get i) (Q i) b (topEnd (t.get i))
  exists_top : ∀ i, ∃ k,
    IsLineEnd (A.arc k) (A.arcColour k) (t.get i) (Q i) b (topEnd (t.get i))
  paired : A.IsPairedIn {z | z 1 ∈ Ioo a b}

namespace IsSpan

variable {A B : RibbonArrangement κ Coupon (𝓡 3) Space} {s t r : List (TangleEnd κ)}
  {P : Fin s.length → ℝ} {Q : Fin t.length → ℝ} {R : Fin r.length → ℝ} {a m b : ℝ}

/-- A span lies in its slab inside the box. -/
lemma points_mem (hA : IsSpan A s t P Q a b) {z : Space} (hz : z ∈ A.picture.points) :
    |z 0| < 1 ∧ z 1 ∈ Icc a b ∧ |z 2| < 1 := by
  rcases hz with ⟨d, hd, rfl⟩ | hz
  · rcases hd with h | h <;> obtain ⟨i, hi⟩ := mem_iUnion.1 h
    · exact hA.no_loop.elim i
    · obtain ⟨u, hu, ρ, -, rfl⟩ := hi
      exact hA.arc_mem i u hu
  · obtain ⟨c, ⟨j, rfl⟩, q, rfl⟩ := mem_iUnion₂.1 hz
    obtain ⟨h0, h1, h2⟩ := hA.square_mem j q q.2
    exact ⟨h0, Ioo_subset_Icc_self h1, h2⟩

/-- An arc of an arrangement lies in its picture. -/
lemma arc_mem_points (k : A.Arc) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    (A.arc k u).proj ∈ A.picture.points :=
  .inl ⟨_, .inr (mem_iUnion.2 ⟨k, u, hu, 1, one_pos, rfl⟩), rfl⟩

/-- A square of an arrangement lies in its picture. -/
lemma square_mem_points (c : A.Square) {q : ℝ × ℝ} (hq : q ∈ Icc (0 : ℝ × ℝ) 1) :
    A.square c q ∈ A.picture.points :=
  .inr (mem_iUnion₂.2 ⟨_, mem_range_self c, ⟨q, hq⟩, rfl⟩)

/-- An arc that goes on upwards across a line into another. -/
lemma isJunction_across {k : A.Arc} {l : B.Arc} {e : TangleEnd κ} {p h : ℝ}
    (hk : IsLineEnd (A.arc k) (A.arcColour k) e p h (topEnd e))
    (hl : IsLineEnd (B.arc l) (B.arcColour l) e p h (bottomEnd e)) :
    bif e.2 then (A.sum B).IsJunction (.inl k) (.inr l)
      else (A.sum B).IsJunction (.inr l) (.inl k) := by
  obtain ⟨hck, c, hc, hek⟩ := hk
  obtain ⟨hcl, d, hd, hel⟩ := hl
  have hf : ∀ c : ℝ, 0 < c → (∀ x : ℝ, 0 < deriv (fun u => c * (u - 1)) x) ∧
      ∀ x : ℝ, 0 < deriv (fun u : ℝ => c * u) x := fun c hc =>
    ⟨fun x => by simpa using hc, fun x => by simpa using hc⟩
  have hsm : ∀ k : ℝ, ContMDiff 𝓘(ℝ) (𝓡 3).tangent ∞
      fun u : ℝ => framedPoint !₂[p, h + k * u, 0] (lineFraming e.2) := fun k =>
    RibbonExamples.contMDiff_framedPoint
      (contDiff_euclidean.2 fun j => by fin_cases j <;> simp <;> fun_prop) contDiff_const
  cases he : e.2 <;> simp only [topEnd, bottomEnd, he, cond_true, cond_false] at hek hel ⊢
  · refine ⟨fun u => framedPoint !₂[p, h + -1 * u, 0] (lineFraming false), fun u => d * (u - 1),
      fun u => c * u, hcl.trans hck.symm, Eventually.of_forall fun u => he ▸ (hsm (-1)).contMDiffAt,
      contDiff_const.mul (contDiff_id.sub contDiff_const), (hf d hd).1, by simp,
      contDiff_const.mul contDiff_id, (hf c hc).2, by simp, ?_, ?_⟩
    · simpa [RibbonArrangement.sum] using hel
    · simpa [RibbonArrangement.sum] using hek
  · refine ⟨fun u => framedPoint !₂[p, h + 1 * u, 0] (lineFraming true), fun u => c * (u - 1),
      fun u => d * u, hck.trans hcl.symm, Eventually.of_forall fun u => he ▸ (hsm 1).contMDiffAt,
      contDiff_const.mul (contDiff_id.sub contDiff_const), (hf c hc).1, by simp,
      contDiff_const.mul contDiff_id, (hf d hd).2, by simp, ?_, ?_⟩
    · simpa [RibbonArrangement.sum] using hek
    · simpa [RibbonArrangement.sum] using hel

/-- The arcs of two stacked spans meet only at junctions on the line between them. -/
lemma meet_across (hA : IsSpan A s t P Q a m) (hB : IsSpan B t r Q R m b) (hQ : Injective Q)
    {k : A.Arc} {l : B.Arc} {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1)
    (he : (A.arc k u).proj = (B.arc l v).proj) :
    (u = 1 ∧ v = 0 ∧ (A.sum B).IsJunction (.inl k) (.inr l)) ∨
      (u = 0 ∧ v = 1 ∧ (A.sum B).IsJunction (.inr l) (.inl k)) := by
  have h1 := (hA.arc_mem k u hu).2.1
  have h2 := (hB.arc_mem l v hv).2.1
  rw [← he] at h2
  have hum : (A.arc k u).proj 1 = m := le_antisymm h1.2 h2.1
  obtain ⟨i, rfl, hk⟩ := hA.top k u hu hum
  obtain ⟨j, rfl, hl⟩ := hB.bottom l v hv (he ▸ hum)
  rw [hk.proj_eq, hl.proj_eq] at he
  obtain rfl : i = j := hQ (by simpa using congrArg (fun z : Space => z 0) he)
  have hj := isJunction_across hk hl
  cases h : (t.get i).2 <;> simp only [h, cond_true, cond_false] at hj
  · exact .inr ⟨by simp only [topEnd, h, cond_false]; simp,
      by simp only [bottomEnd, h, cond_false]; simp, hj⟩
  · exact .inl ⟨by simp only [topEnd, h, cond_true]; simp,
      by simp only [bottomEnd, h, cond_true]; simp, hj⟩

/-- Spans of adjacent slabs span the union. -/
theorem sum (hA : IsSpan A s t P Q a m) (hB : IsSpan B t r Q R m b) (hQ : Injective Q)
    (ham : a < m) (hmb : m < b) : IsSpan (A.sum B) s r P R a b := by
  have hl : ∀ {k : A.Arc} {u : ℝ}, u ∈ Icc (0 : ℝ) 1 → (A.arc k u).proj 1 ≤ m :=
    fun {k u} hu => (hA.arc_mem k u hu).2.1.2
  have hu' : ∀ {k : B.Arc} {u : ℝ}, u ∈ Icc (0 : ℝ) 1 → m ≤ (B.arc k u).proj 1 :=
    fun {k u} hu => (hB.arc_mem k u hu).2.1.1
  have hsq : ∀ {c : A.Square} {q : ℝ × ℝ}, q ∈ Icc (0 : ℝ × ℝ) 1 → A.square c q 1 < m :=
    fun {c q} hq => (hA.square_mem c q hq).2.1.2
  have hsq' : ∀ {c : B.Square} {q : ℝ × ℝ}, q ∈ Icc (0 : ℝ × ℝ) 1 → m < B.square c q 1 :=
    fun {c q} hq => (hB.square_mem c q hq).2.1.1
  refine ⟨?_, ?_, ?_, ?_, ?_, fun i => ?_, ?_, fun i => ?_, ?_⟩
  · have := hA.no_loop
    have := hB.no_loop
    exact inferInstanceAs (IsEmpty (A.Loop ⊕ B.Loop))
  · refine hA.joinable.sum hB.joinable hA.no_loop hB.no_loop
      (fun k l u hu v hv => meet_across hA hB hQ hu hv) (fun k c u hu q hq e => ?_)
      (fun k c u hu q hq e => ?_) fun c d q hq q' hq' e => ?_
    · exact ((hl hu).trans_lt (hsq' hq)).ne' (congrArg (fun z : Space => z 1) e)
    · exact ((hsq hq).trans_le (hu' hu)).ne (congrArg (fun z : Space => z 1) e)
    · exact ((hsq hq).trans (hsq' hq')).ne (congrArg (fun z : Space => z 1) e)
  · rintro (k | k) u hu
    · obtain ⟨h0, h1, h2⟩ := hA.arc_mem k u hu
      exact ⟨h0, ⟨h1.1, h1.2.trans hmb.le⟩, h2⟩
    · obtain ⟨h0, h1, h2⟩ := hB.arc_mem k u hu
      exact ⟨h0, ⟨ham.le.trans h1.1, h1.2⟩, h2⟩
  · rintro (c | c) q hq
    · obtain ⟨h0, h1, h2⟩ := hA.square_mem c q hq
      exact ⟨h0, ⟨h1.1, h1.2.trans hmb⟩, h2⟩
    · obtain ⟨h0, h1, h2⟩ := hB.square_mem c q hq
      exact ⟨h0, ⟨ham.trans h1.1, h1.2⟩, h2⟩
  · rintro (k | k) u hu he
    · exact hA.bottom k u hu he
    · have h := hu' (k := k) hu
      change (B.arc k u).proj 1 = a at he
      linarith
  · obtain ⟨k, hk⟩ := hA.exists_bottom i
    exact ⟨.inl k, hk⟩
  · rintro (k | k) u hu he
    · have h := hl (k := k) hu
      change (A.arc k u).proj 1 = b at he
      linarith
    · exact hB.top k u hu he
  · obtain ⟨k, hk⟩ := hB.exists_top i
    exact ⟨.inr k, hk⟩
  · rintro (k | k)
    · have hmid : ∀ d : Fin 2, (A.sum B).endPoint (Sum.inl k, d) ∈ {z : Space | z 1 ∈ Ioo a b} →
          ¬(A.sum B).IsAttached (Sum.inl k, d) →
          A.endPoint (k, d) ∈ {z : Space | z 1 ∈ Ioo a m} ∨
            ∃ i, (d : ℕ) = (topEnd (t.get i) : ℕ) ∧
              IsLineEnd (A.arc k) (A.arcColour k) (t.get i) (Q i) m (topEnd (t.get i)) := by
        intro d hd _
        rcases (hl (k := k) (arcEnd_mem_Icc d)).eq_or_lt with e | e
        · obtain ⟨i, hi, hi'⟩ := hA.top k _ (arcEnd_mem_Icc d) e
          exact .inr ⟨i, Nat.cast_injective hi, hi'⟩
        · exact .inl ⟨hd.1, e⟩
      constructor <;> intro hn hmem
      · rcases hmid 1 hmem hn with h | ⟨i, hi, hk⟩
        · obtain ⟨l, hj⟩ := (hA.paired k).1 (mt RibbonArrangement.IsAttached.sum_inl hn) h
          exact ⟨.inl l, hj.sum_inl⟩
        · obtain ⟨l, hl'⟩ := hB.exists_bottom i
          have hj := isJunction_across hk hl'
          cases h : (t.get i).2 <;> simp only [h, cond_true, cond_false] at hj
          · simp only [topEnd, h, cond_false] at hi
            simp at hi
          · exact ⟨_, hj⟩
      · rcases hmid 0 hmem hn with h | ⟨i, hi, hk⟩
        · obtain ⟨l, hj⟩ := (hA.paired k).2 (mt RibbonArrangement.IsAttached.sum_inl hn) h
          exact ⟨.inl l, hj.sum_inl⟩
        · obtain ⟨l, hl'⟩ := hB.exists_bottom i
          have hj := isJunction_across hk hl'
          cases h : (t.get i).2 <;> simp only [h, cond_true, cond_false] at hj
          · exact ⟨_, hj⟩
          · simp only [topEnd, h, cond_true] at hi
            simp at hi
    · have hmid : ∀ d : Fin 2, (A.sum B).endPoint (Sum.inr k, d) ∈ {z : Space | z 1 ∈ Ioo a b} →
          ¬(A.sum B).IsAttached (Sum.inr k, d) →
          B.endPoint (k, d) ∈ {z : Space | z 1 ∈ Ioo m b} ∨
            ∃ i, (d : ℕ) = (bottomEnd (t.get i) : ℕ) ∧
              IsLineEnd (B.arc k) (B.arcColour k) (t.get i) (Q i) m (bottomEnd (t.get i)) := by
        intro d hd _
        rcases (hu' (k := k) (arcEnd_mem_Icc d)).eq_or_lt with e | e
        · obtain ⟨i, hi, hi'⟩ := hB.bottom k _ (arcEnd_mem_Icc d) e.symm
          exact .inr ⟨i, Nat.cast_injective hi, hi'⟩
        · exact .inl ⟨e, hd.2⟩
      constructor <;> intro hn hmem
      · rcases hmid 1 hmem hn with h | ⟨i, hi, hk⟩
        · obtain ⟨l, hj⟩ := (hB.paired k).1 (mt RibbonArrangement.IsAttached.sum_inr hn) h
          exact ⟨.inr l, hj.sum_inr⟩
        · obtain ⟨l, hl'⟩ := hA.exists_top i
          have hj := isJunction_across hl' hk
          cases h : (t.get i).2 <;> simp only [h, cond_true, cond_false] at hj
          · exact ⟨_, hj⟩
          · simp only [bottomEnd, h, cond_true] at hi
            simp at hi
      · rcases hmid 0 hmem hn with h | ⟨i, hi, hk⟩
        · obtain ⟨l, hj⟩ := (hB.paired k).2 (mt RibbonArrangement.IsAttached.sum_inr hn) h
          exact ⟨.inr l, hj.sum_inr⟩
        · obtain ⟨l, hl'⟩ := hA.exists_top i
          have hj := isJunction_across hl' hk
          cases h : (t.get i).2 <;> simp only [h, cond_true, cond_false] at hj
          · simp only [bottomEnd, h, cond_false] at hi
            simp at hi
          · exact ⟨_, hj⟩

/-- Of two stacked spans neither shows anything new in the slab of the other. -/
lemma restrict_picture_sum (hA : IsSpan A s t P Q a m) (hB : IsSpan B t r Q R m b) :
    (A.sum B).picture.restrict {z | z 1 ∈ Icc a m} = A.picture.restrict {z | z 1 ∈ Icc a m} ∧
      (A.sum B).picture.restrict {z | z 1 ∈ Icc m b} = B.picture.restrict {z | z 1 ∈ Icc m b} := by
  have key : ∀ {D D' : RibbonArrangement κ Coupon (𝓡 3) Space} (_ : IsEmpty D'.Loop)
      (U : Set Space),
      (∀ c, ∀ q ∈ Icc (0 : ℝ × ℝ) 1, D'.square c q ∉ U) →
      (∀ k, ∀ u ∈ Icc (0 : ℝ) 1, (D'.arc k u).proj ∈ U → ∀ ρ : ℝ, 0 < ρ →
        ((D'.arc k u, ⟨(D'.arc k u).proj, ρ • velocityIn (D'.arc k) (Icc 0 1) u⟩,
          D'.arcColour k) : RibbonPoint κ (𝓡 3) Space) ∈ D.picture.ribbons) →
      (D.picture.union D'.picture).restrict U = D.picture.restrict U := by
    intro D D' hD' U hsq harc
    refine Prod.ext (Set.ext fun d => ⟨?_, fun h => ⟨.inl h.1, h.2⟩⟩)
      (Set.ext fun c => ⟨?_, fun h => ⟨.inl h.1, h.2⟩⟩)
    · rintro ⟨hd | hd, hU⟩
      · exact ⟨hd, hU⟩
      · rcases hd with h | h <;> obtain ⟨i, hi⟩ := mem_iUnion.1 h
        · exact hD'.elim i
        · obtain ⟨u, hu, ρ, hρ, rfl⟩ := hi
          exact ⟨harc i u hu hU ρ hρ, hU⟩
    · rintro ⟨hc | ⟨j, rfl⟩, hU⟩
      · exact ⟨hc, hU⟩
      · obtain ⟨q, hq⟩ := hU
        exact absurd hq (hsq j q q.2)
  have line : ∀ {D D' : RibbonArrangement κ Coupon (𝓡 3) Space} {k : D.Arc} {k' : D'.Arc}
      {e : TangleEnd κ} {p h : ℝ} {d d' : Fin 2}
      (_ : IsLineEnd (D.arc k) (D.arcColour k) e p h d)
      (_ : IsLineEnd (D'.arc k') (D'.arcColour k') e p h d') {ρ : ℝ}, 0 < ρ →
      ((D.arc k ((d : ℕ) : ℝ), ⟨(D.arc k ((d : ℕ) : ℝ)).proj,
        ρ • velocityIn (D.arc k) (Icc 0 1) ((d : ℕ) : ℝ)⟩, D.arcColour k) :
          RibbonPoint κ (𝓡 3) Space) ∈ D'.picture.ribbons := by
    intro D D' k k' e p h d d' hk hk' ρ hρ
    obtain ⟨c, hc, hk⟩ := hk.framedPoint_eq
    obtain ⟨c', hc', hk'⟩ := hk'.framedPoint_eq
    rw [hk ρ]
    refine .inr (mem_iUnion.2 ⟨k', _, arcEnd_mem_Icc d', ρ * c / c', by positivity, ?_⟩)
    rw [hk' (ρ * c / c')]
    refine Prod.ext rfl (Prod.ext (congrArg (framedPoint _) (congrArg (· • _) ?_)) rfl)
    cases e.2 <;> simp <;> field_simp
  rw [RibbonArrangement.picture_sum]
  constructor
  · refine key hB.no_loop _ (fun c q hq h => (hB.square_mem c q hq).2.1.1.not_ge h.2)
      fun k u hu hU ρ hρ => ?_
    obtain ⟨i, rfl, hk⟩ := hB.bottom k u hu (le_antisymm hU.2 (hB.arc_mem k u hu).2.1.1)
    obtain ⟨k', hk'⟩ := hA.exists_top i
    exact line hk hk' hρ
  · rw [show A.picture.union B.picture = B.picture.union A.picture from
      Prod.ext (union_comm _ _) (union_comm _ _)]
    refine key hA.no_loop _ (fun c q hq h => (hA.square_mem c q hq).2.1.2.not_ge h.1)
      fun k u hu hU ρ hρ => ?_
    obtain ⟨i, rfl, hk⟩ := hA.top k u hu (le_antisymm (hA.arc_mem k u hu).2.1.2 hU.1)
    obtain ⟨k', hk'⟩ := hB.exists_bottom i
    exact line hk hk' hρ

/-- The words of stacked spans follow each other. -/
theorem isWordPicture_sum (hA : IsSpan A s t P Q a m) (hB : IsSpan B t r Q R m b) (ham : a < m)
    (hmb : m < b) {x : SlicedTangle.Slice κ Coupon} (hx : x.tgt = t)
    {w : List (SlicedTangle.Slice κ Coupon)} (hs : IsSlice A.picture x a m)
    (hw : IsWordPicture B.picture w t m b) : IsWordPicture (A.sum B).picture (x :: w) s a b := by
  obtain ⟨h1, h2⟩ := hA.restrict_picture_sum hB
  exact ⟨m, ⟨ham, hmb⟩, isSlice_congr h1.symm hs, hx ▸ isWordPicture_congr h2.symm hw⟩

end IsSpan

end RibbonLevel

end Canon.Skein
