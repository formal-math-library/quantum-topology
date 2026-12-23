/-
Tests for ribbon graphs without coupons as framed tangles.
-/
import Canon.Lemmas.Links2.RibbonTangle.NormalDirection
import Canon.Lemmas.Links2.RibbonTangle.Ribbon
import Canon.Lemmas.Tangle.EndRays
import Canon.Lemmas.Tangle.FramedClass
import Canon.Lemmas.Tangle.FramedTensorUnit
import Canon.Lemmas.Tangle.FramedXShear
import Canon.Lemmas.Tangle.IdentityLaw
import Canon.Lemmas.Tangle.ProductFreeIsotopy
import Canon.Published2.RibbonTangle

/-!
# Ribbon graphs without coupons as framed tangles: tests

A vertical ribbon that faces the viewer is a vertical strand, with its direction and with the
blackboard framing, and a diagram with a coupon is no tangle. The ends of a diagram are the ends of
the tangle, from left to right. Two framed tangles that are the same diagram are isotopic, so a
diagram has at most one class.
-/

namespace Published2.RibbonTangle.Sanity

open CategoryTheory MonoidalCategory RibbonGraphB Set

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- Example: a vertical ribbon is a vertical strand with the blackboard framing, which runs
downwards if the ribbon does. -/
theorem isTangleOf_ribbon (X : C) (up : Bool) :
    IsTangleOf (ribbon X up) (FramedTangleB.strands [!up]) := by
  refine ⟨?_, orientedCarrier_strands_eq X up, framing_strands_subset X up _⟩
  rw [Diagram.vertical_figure]
  simp [Figure.map]

/-- The class of a vertical ribbon is the class of the vertical strand, the identity morphism of the
word with one letter. -/
theorem isTangleClass_ribbon (X : C) (up : Bool) : IsTangleClass (ribbon X up)
    (TangleB.FramedHom.mk (FramedTangleB.strands [!up]) (FramedTangleB.strands_hasEnds _)) :=
  ⟨_, _, _, TangleB.FramedHom.isClassOf_mk _ _, isTangleOf_ribbon X up⟩

/-- The framing counts: a straight ribbon is not the strand with one full twist. -/
theorem not_isTangleOf_fullTwist (X : C) :
    ¬ IsTangleOf (ribbon X false) FramedTangleB.fullTwist := fun h => by
  have h1 : (FramedTangleB.fullTwist.arc 0 (1 / 2), ((0, 1, 0) : ℝ × ℝ × ℝ)) ∈
      FramedTangleB.fullTwist.framing :=
    Or.inl ⟨0, 1 / 2, by norm_num, Prod.ext rfl TangleB.Curve.turningFrame_one_half.symm⟩
  obtain ⟨z, hz, e⟩ := h.2.2 h1
  obtain ⟨t, ht, x, hx, y, hy, w, rfl⟩ := (mem_ribbon_figure_map X false true z).1 hz
  simp only [Prod.mk.injEq] at e
  linarith [e.2.2.1]

/-- Non-example: a ribbon diagram with a coupon is no framed tangle. -/
theorem not_isTangleOf_floating (hA : A.pts = ∅) (hB : B.pts = ∅) (f : 𝟙_ C ⟶ 𝟙_ C) {a c : ℕ}
    (T : FramedTangleB a c) : ¬ IsTangleOf (Diagram.floating hA hB f : Diagram A B) T := fun h => by
  have := h.1
  simp [Figure.map, Diagram.floating_figure] at this

/-- The directions count: a ribbon that runs upwards is not a strand that runs downwards. -/
theorem not_isTangleOf_ribbon (X : C) (up : Bool) :
    ¬ IsTangleOf (ribbon X up) (FramedTangleB.strands [up]) := fun h => by
  have h1 : (FramedTangleB.strands [up]).orientedCarrier =
      (FramedTangleB.strands [!up]).orientedCarrier := by
    have hw (b) : (FramedTangleB.strands [b]).width = 1 := TangleB.strands_singleton_width b
    have hh (b) : (FramedTangleB.strands [b]).height = 1 := rfl
    rw [h.2.1, (isTangleOf_ribbon X up).2.1]
    simp only [hw, hh]
  have h2 (b) := TangleB.mem_orientedCarrier_strands_singleton b ((1 / 2, 0, 0), (0, 0, 1))
  have h3 := (h2 up).symm.trans ((Set.ext_iff.1 h1 _).trans (h2 (!up)))
  cases up <;> norm_num at h3

variable {D : Diagram A B} {a c a' c' : ℕ}

/-- **The ends.** The points at the bottom and at the top of a ribbon diagram that is a framed
tangle are the end points of the tangle, in the same order from left to right. -/
theorem mem_carrier {T : FramedTangleB a c} (h : IsTangleOf D T) {top : Bool}
    {x : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} (hx : x ∈ (if top then B else A).pts) :
    (T.width * x.1.2, 0, T.height * level top) ∈ T.carrier := by
  obtain ⟨b, -, hb⟩ := D.boundary_covered top x hx
  have h1 : (D.strand b.1 (level b.2), (1 * outward (D.graph.dir b.1)) •
      deriv (D.strand b.1) (level b.2), (1 : ℝ) • D.framing b.1 (level b.2) + (0 : ℝ) •
      deriv (D.strand b.1) (level b.2), D.colouring.ribbon b.1) ∈ D.figure.1 :=
    ⟨b.1, level b.2, by cases b.2 <;> simp [level], 1, one_pos, 1, one_pos, 0, rfl⟩
  have h2 := (h.2.1.symm ▸ mem_image_of_mem _ (mem_image_of_mem _ h1) :)
  simp only [hb] at h2
  have h3 : (1 : ℝ) - 2 * x.1.1 = 0 := TangleB.snd_fst_eq_zero_of_mem_orientedCarrier _ h2
    (by cases top <;> simp [level])
  rw [← TangleB.image_fst_orientedCarrier]
  exact ⟨_, h2, by rw [h3]⟩

/-- The box of a framed tangle may be stretched: it remains the same ribbon diagram. -/
theorem isTangleOf_rescale {T : FramedTangleB a c} (h : IsTangleOf D T) {r s : ℝ} (hr : 0 < r)
    (hs : 0 < s) : IsTangleOf D (T.rescale (fun x => r * x) (fun x => s * x)
      (FramedTangleB.isIncrDiffeo_const_mul hr) (FramedTangleB.isIncrDiffeo_const_mul hs)
      (mul_zero r) (mul_zero s)) := by
  have hd (r x : ℝ) : deriv (fun x : ℝ => r * x) x = r := by simp
  refine ⟨?_, ?_, ?_⟩
  · simpa [Figure.map] using h.1
  · refine (TangleB.orientedCarrier_rescale T.toTangleB (FramedTangleB.isIncrDiffeo_const_mul hr)
      (FramedTangleB.isIncrDiffeo_const_mul hs) (mul_zero r) (mul_zero s)).trans ?_
    rw [h.2.1, figure_map_box, figure_map_box]
    simp only [image_image, hd]
    exact image_congr fun q _ => by
      simp only [FramedTangleB.rescale, TangleB.rescale, mul_assoc]
  · rw [FramedTangleB.framing_rescale]
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨z, hz, rfl⟩ := h.2.2 hq
    rw [figure_map_box] at hz ⊢
    obtain ⟨y, hy, rfl⟩ := hz
    exact ⟨_, ⟨y, hy, rfl⟩, by
      simp only [hd, FramedTangleB.rescale, TangleB.rescale, mul_assoc]⟩

/-- Framed tangles in one box that are the same ribbon diagram have the same image. -/
theorem orientedCarrier_eq {T : FramedTangleB a c} {T' : FramedTangleB a' c'} (h : IsTangleOf D T)
    (h' : IsTangleOf D T') (hw : T.width = T'.width) (hh : T.height = T'.height) :
    T.orientedCarrier = T'.orientedCarrier := by
  rw [h.2.1, h'.2.1, hw, hh]

/-- Framed tangles in one box that are the same ribbon diagram are isotopic. -/
theorem fixedEndIsotopic {T T' : FramedTangleB a c} (h : IsTangleOf D T) (h' : IsTangleOf D T')
    (hw : T.width = T'.width) (hh : T.height = T'.height) : T.FixedEndIsotopic T' := by
  refine fixedEndIsotopic_of_normalDirection hw hh (orientedCarrier_eq h h' hw hh)
    fun p ν ν' hν hν' => ?_
  obtain ⟨z, hz, e⟩ := h.2.2 hν
  obtain ⟨z', hz', e'⟩ := h'.2.2 hν'
  have hc : (z'.1, z'.2.1) ∈ T'.orientedCarrier := h'.2.1 ▸ mem_image_of_mem _ hz'
  rw [figure_map_box] at hz hz'
  obtain ⟨q, hq, rfl⟩ := hz
  obtain ⟨q', hq', rfl⟩ := hz'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  obtain ⟨e1, rfl⟩ := Prod.mk.inj e'
  have hqq : q.1 = q'.1 := by
    simp only [hw, hh, Prod.mk.injEq] at e1
    obtain ⟨e3, e4, e5⟩ := e1
    exact Prod.ext (by linarith) (Prod.ext (mul_left_cancel₀ T'.width_pos.ne' e3.symm)
      (mul_left_cancel₀ T'.height_pos.ne' e5.symm))
  obtain ⟨l, r, hl, e2⟩ := exists_framing_eq D hq hq' hqq
  refine ⟨l, r, _, hl, e1 ▸ hc, ?_⟩
  simp only [e2, hw, hh]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring

/-- **The class of a ribbon diagram is unique.** -/
theorem isTangleClass_unique {v w : List Bool} {f g : TangleB.FramedHom v w}
    (hf : IsTangleClass D f) (hg : IsTangleClass D g) : f = g := by
  obtain ⟨a, c, T, hT, h⟩ := hf
  obtain ⟨a', c', T', hT', h'⟩ := hg
  obtain ⟨S, hw, hh, hS, hTS⟩ : ∃ S : FramedTangleB a c, S.width = T'.width ∧
      S.height = T'.height ∧ IsTangleOf D S ∧ T.FreeEndIsotopic S :=
    ⟨_, div_mul_cancel₀ _ T.width_pos.ne', div_mul_cancel₀ _ T.height_pos.ne',
      isTangleOf_rescale h (div_pos T'.width_pos T.width_pos) (div_pos T'.height_pos T.height_pos),
      (FramedTangleB.isotopic_rescale T _ _ _ _).freeEndIsotopic⟩
  obtain ⟨rfl, rfl⟩ := TangleB.eq_and_eq_of_carrier_eq hw hh (by
    rw [← TangleB.image_fst_orientedCarrier, orientedCarrier_eq hS h' hw hh,
      TangleB.image_fst_orientedCarrier])
  exact (hT.of_freeEndIsotopic
    (hTS.trans (fixedEndIsotopic hS h' hw hh).isotopic.freeEndIsotopic)).eq hT'

end Published2.RibbonTangle.Sanity
