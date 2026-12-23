import Canon.RibbonGraph.ElementaryGraph
import Canon.RibbonGraph.Diagram.Sanity
import Canon.Lemmas.RibbonGraph.EvalLaws.ElementaryGraph
import Canon.Lemmas.RibbonGraph.EvalLaws.StandardCoupon
import Canon.Lemmas.RibbonGraph.LegDirection

/-!
# Tests for elementary ribbon graphs

* Examples: the diagram of a morphism `f : X ⟶ Y`, with one ribbon on each base of its coupon;
  a coupon without ribbons; a coupon with two ribbons on its bottom base and none on its top
  base; a coupon with one ribbon of direction `-` on its top base.
* The graph of the evaluation theorem: an elementary ribbon graph with one ribbon of direction
  `+` on each base is a coupon between two ribbons that go up, and conversely.
* Properties: the coupon is the only coupon; every ribbon has exactly one base on the coupon,
  its other base is free and lies on the face of that side, and no ribbon is an annulus; the
  graph and the points of its two boundaries lie in one plane; every ribbon is a vertical
  segment; the points of the bottom boundary are the free ends of the ribbons on the bottom
  base, those of the top boundary the free ends of the ribbons on the top base, and all of
  them are framed by the first coordinate direction; the coupon is seen from its front where
  a ribbon is attached, and two ribbons on a base stand along it in the order of the list.
* The graph of the evaluation theorem once more: it has exactly two ribbons, and it leads from
  one point of direction `+` to one point of direction `+`, whose colours are the source and the
  target of the colour of the coupon.
* What fails: a diagram with two coupons, with an annulus, with a ribbon attached to nothing,
  with a ribbon that turns its framing, or with a ribbon that leaves its vertical line; the
  diagram of a morphism stacked below the diagram of a second one.
-/

namespace RibbonGraphB

namespace Diagram

open CategoryTheory MonoidalCategory Set

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-! ### Examples -/

/-- The diagram of a morphism `f : X ⟶ Y` of the lemma library is the elementary ribbon graph
of its coupon: one ribbon of direction `+` is attached to the bottom base by its top base, one
ribbon of direction `+` to the top base by its bottom base, and the coupon is coloured by
`f`. -/
theorem isElementaryGraph_elementary {X Y : C} (f : X ⟶ Y) :
    ∃ (c : Fin (elementary f).graph.coupons) (r r' : Fin (elementary f).graph.ribbons),
      (elementary f).IsElementaryGraph c ∧
      (elementary f).graph.legs c false = [(r, true)] ∧
      (elementary f).graph.legs c true = [(r', false)] ∧
      (elementary f).graph.dir r = true ∧ (elementary f).graph.dir r' = true ∧
      Arrow.mk ((elementary f).colouring.coupon c) = Arrow.mk f := by
  refine ⟨(0 : Fin 1), (0 : Fin 2), (1 : Fin 2), ⟨rfl, ?_, 1 / 2, ?_, fun q _ => rfl⟩,
    rfl, rfl, rfl, rfl, rfl⟩
  · have h : ∀ ρ : Fin 2, ∃ e top, (ρ, e) ∈ elementaryGraph.legs (0 : Fin 1) top ∧
        (legStrand ρ (level !e)).2.2 = level top := by
      intro ρ
      fin_cases ρ
      · refine ⟨true, false, by simp, ?_⟩
        show (legStrand 0 (level false)).2.2 = level false
        rw [legStrand_zero_apply]
        simp [level]
      · refine ⟨false, true, by simp, ?_⟩
        show (legStrand 1 (level true)).2.2 = level true
        rw [legStrand_one_apply]
        simp only [level, if_true]
        norm_num
    exact h
  · have h : ∀ (ρ : Fin 2) (s : ℝ),
        (legStrand ρ s).1 = 1 / 2 ∧ (legStrand ρ s).2.1 = 1 / 2 := by
      intro ρ s
      fin_cases ρ
      · show (legStrand 0 s).1 = 1 / 2 ∧ (legStrand 0 s).2.1 = 1 / 2
        rw [legStrand_zero_apply]
        exact ⟨rfl, rfl⟩
      · show (legStrand 1 s).1 = 1 / 2 ∧ (legStrand 1 s).2.1 = 1 / 2
        rw [legStrand_one_apply]
        exact ⟨rfl, rfl⟩
    exact fun r => ⟨1 / 2, fun s _ => ⟨(h r s).1, (h r s).2, rfl⟩⟩

/-- For every morphism `f : X ⟶ Y` there is an elementary ribbon graph with one ribbon of
direction `+` on each base of its coupon, coloured by `f`: its bottom is the centre of the
square with the colour `X`, its top the centre of the square with the colour `Y`, both framed
by the first coordinate direction and directed `+`. -/
theorem exists_isElementaryGraph {X Y : C} (f : X ⟶ Y) :
    ∃ (A B : Boundary C) (D : Diagram A B) (c : Fin D.graph.coupons)
      (r r' : Fin D.graph.ribbons), D.IsElementaryGraph c ∧
      A.pts = {((1 / 2, 1 / 2), (1, 0), X, true)} ∧
      B.pts = {((1 / 2, 1 / 2), (1, 0), Y, true)} ∧
      D.graph.legs c false = [(r, true)] ∧ D.graph.legs c true = [(r', false)] ∧
      D.graph.dir r = true ∧ D.graph.dir r' = true ∧
      Arrow.mk (D.colouring.coupon c) = Arrow.mk f := by
  obtain ⟨c, r, r', h, h'⟩ := isElementaryGraph_elementary f
  exact ⟨_, _, elementary f, c, r, r', h, rfl, rfl, h'⟩

/-- A coupon without ribbons, coloured by an endomorphism of the unit object, is an elementary
ribbon graph: the one with no ribbon on either base. -/
theorem isElementaryGraph_floating (hA : A.pts = ∅) (hB : B.pts = ∅) (f : 𝟙_ C ⟶ 𝟙_ C)
    (c : Fin (floating hA hB f : Diagram A B).graph.coupons) :
    (floating hA hB f : Diagram A B).IsElementaryGraph c ∧
      (floating hA hB f : Diagram A B).graph.ribbons = 0 :=
  ⟨⟨rfl, fun r => r.elim0, 1 / 2, fun r => r.elim0, fun _ _ => rfl⟩, rfl⟩

/-- A coupon with two ribbons on its bottom base and none on its top base is an elementary
ribbon graph: for a morphism `f : X ⊗ Y ⟶ 𝟙_ C` there is one from the two points
`(1 / 2, 5 / 12)` of colour `X` and `(1 / 2, 7 / 12)` of colour `Y` to the boundary without
points, whose coupon is coloured by `f`. The first ribbon on the bottom base has the colour `X`
and starts at the point with the smaller second coordinate, the second has the colour `Y`: seen
from large first coordinate, the ribbons stand from left to right in the order of the source
`X ⊗ Y` of `f`. -/
theorem exists_isElementaryGraph_fork {X Y : C} (f : X ⊗ Y ⟶ 𝟙_ C) :
    ∃ (A B : Boundary C) (D : Diagram A B) (c : Fin D.graph.coupons)
      (r r' : Fin D.graph.ribbons), D.IsElementaryGraph c ∧
      A.pts = {((1 / 2, 5 / 12), (1, 0), X, true), ((1 / 2, 7 / 12), (1, 0), Y, true)} ∧
      B.pts = ∅ ∧ D.graph.legs c false = [(r, true), (r', true)] ∧ D.graph.legs c true = [] ∧
      D.strand r 0 = (1 / 2, 5 / 12, 0) ∧ D.colouring.ribbon r = X ∧
      D.strand r' 0 = (1 / 2, 7 / 12, 0) ∧ D.colouring.ribbon r' = Y ∧
      Arrow.mk (D.colouring.coupon c) = Arrow.mk f := by
  refine ⟨forkBoundary X Y 1 one_ne_zero, ⟨∅, finite_empty, by simp, by simp, by simp⟩,
    fork f rfl, (0 : Fin 1), (0 : Fin 2), (1 : Fin 2), ⟨rfl, ?_, 1 / 2, ?_, fun q _ => rfl⟩,
    rfl, rfl, rfl, rfl, ?_, rfl, ?_, rfl, rfl⟩
  rotate_left 2
  · show forkStrand 0 0 = _
    rw [forkStrand_apply]
    simp [forkY]
  · show forkStrand 1 0 = _
    rw [forkStrand_apply]
    simp [forkY]
  · have h : ∀ ρ : Fin 2, ∃ e top, (ρ, e) ∈ (forkGraph false).legs (0 : Fin 1) top ∧
        (forkStrand ρ (level !e)).2.2 = level top := by
      intro ρ
      refine ⟨true, false, ?_, ?_⟩
      · rw [forkGraph_legs]
        fin_cases ρ <;> simp
      · show (forkStrand ρ (level false)).2.2 = level false
        rw [forkStrand_apply]
        simp [level]
    exact h
  · have h : ∀ (ρ : Fin 2) (s : ℝ),
        (forkStrand ρ s).1 = 1 / 2 ∧ (forkStrand ρ s).2.1 = forkY ρ := by
      intro ρ s
      rw [forkStrand_apply]
      exact ⟨rfl, rfl⟩
    exact fun r => ⟨forkY r, fun s _ => ⟨(h r s).1, (h r s).2, rfl⟩⟩

/-- The directions of the ribbons of an elementary ribbon graph are not restricted. For every
morphism `f : 𝟙_ C ⟶ Xᘁ` there is an elementary ribbon graph whose coupon is coloured by `f`:
it has no ribbon on its bottom base and one ribbon on its top base, coloured by `X` and of
direction `-`, which ends at the point of direction `-` at the centre of the top face. -/
theorem exists_isElementaryGraph_down (X : C) (f : 𝟙_ C ⟶ Xᘁ) :
    ∃ (B : Boundary C) (D : Diagram Boundary.empty B) (c : Fin D.graph.coupons)
      (r : Fin D.graph.ribbons), D.IsElementaryGraph c ∧
      B.pts = {((1 / 2, 1 / 2), (1, 0), X, false)} ∧
      D.graph.legs c false = [] ∧ D.graph.legs c true = [(r, false)] ∧
      D.graph.dir r = false ∧ D.colouring.ribbon r = X ∧
      Arrow.mk (D.colouring.coupon c) = Arrow.mk f := by
  have hp : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ openSquare := by
    simp only [openSquare, mem_prod, mem_Ioo]
    norm_num
  have hpts : (Boundary.point (1 / 2, 1 / 2) hp X false).pts =
      {((1 / 2, 1 / 2), (1, 0), X, false)} := rfl
  have hB := Boundary.isCentred_of_pts_eq_singleton hpts
  have hl := Boundary.pointList_of_pts_eq_singleton hpts
  have hn : (Boundary.point (1 / 2, 1 / 2) hp X false).pointList.length = 1 := by
    rw [hl]
    rfl
  have e1 : (Boundary.point (1 / 2, 1 / 2) hp X false).evalObj = Xᘁ := by
    rw [Boundary.evalObj_of_pts_eq_singleton' hpts]
    simp [Boundary.ptObj]
  have key : ∀ {U W U' W' : C} (g : U ⟶ W) (h : U' = U) (h' : W = W'),
      Arrow.mk (eqToHom h ≫ g ≫ eqToHom h') = Arrow.mk g := by
    intro U W U' W' g h h'
    subst h h'
    simp
  have hfin : ∀ (n : ℕ) (h : n = 1), (List.finRange n).map (fun j : Fin n => (j, false)) =
      [((⟨0, by omega⟩ : Fin n), false)] := by
    intro n h
    subst h
    rfl
  have hget : ∀ ρ : Fin (Boundary.point (1 / 2, 1 / 2) hp X false).pointList.length,
      (Boundary.point (1 / 2, 1 / 2) hp X false).pointList.get ρ =
        ((1 / 2, 1 / 2), (1, 0), X, false) := by
    intro ρ
    have h := (Boundary.mem_pointList _).1 (List.get_mem _ ρ)
    rw [hpts] at h
    exact h
  refine ⟨_, standardCoupon hB (eqToHom Boundary.evalObj_empty ≫ f ≫ eqToHom e1.symm),
    ⟨0, Nat.zero_lt_one⟩, ⟨0, lt_of_lt_of_eq Nat.zero_lt_one hn.symm⟩, ⟨rfl, fun ρ => ?_, 1 / 2,
      fun ρ => ⟨_, fun s _ => ⟨rfl, rfl, rfl⟩⟩, fun q _ => rfl⟩, hpts, rfl, hfin _ hn, ?_, ?_,
    (arrow_standardCoupon_coupon hB _ _).trans (key f _ _)⟩
  · refine ⟨false, true, List.mem_map.2 ⟨ρ, List.mem_finRange ρ, rfl⟩, ?_⟩
    simp only [standardCoupon_strand, Bool.not_false, level, vsegment]
    norm_num
  · exact congrArg (fun a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool => a.2.2.2) (hget _)
  · exact congrArg (fun a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool => a.2.2.1) (hget _)

/-! ### The graph of the evaluation theorem -/

/-- An elementary ribbon graph whose coupon has one ribbon of direction `+` on each base, the
lower one attached by its top base and the upper one by its bottom base, is a coupon between
two ribbons that go up, in the sense of the helper `RibbonGraphB.Diagram.IsSingleCoupon` of the
proofs; conversely such a diagram is an elementary ribbon graph as soon as its ribbons are
vertical segments in the plane of the coupon, framed by the first coordinate direction. -/
theorem isElementaryGraph_and_legs_iff_isSingleCoupon (D : Diagram A B)
    (c : Fin D.graph.coupons) (r r' : Fin D.graph.ribbons) :
    (D.IsElementaryGraph c ∧ D.graph.dir r = true ∧ D.graph.dir r' = true ∧
        D.graph.legs c false = [(r, true)] ∧ D.graph.legs c true = [(r', false)]) ↔
      D.IsSingleCoupon c r r' ∧ ∃ x₀ : ℝ,
        (∀ ρ, ∃ y : ℝ, ∀ s ∈ Icc (0 : ℝ) 1,
          (D.strand ρ s).1 = x₀ ∧ (D.strand ρ s).2.1 = y ∧ D.framing ρ s = (1, 0, 0)) ∧
        ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, (D.plaque c q).1 = x₀ := by
  constructor
  · rintro ⟨h, hr, hr', hb, ht⟩
    obtain ⟨h2, h1, h0, h1', -⟩ := h.two_ribbons hb ht
    obtain ⟨-, -, hx⟩ := h
    exact ⟨⟨h2, h1, hr, hr', hb, ht, h0, h1'⟩, hx⟩
  · rintro ⟨hS, x₀, hx, hq⟩
    refine ⟨⟨hS.coupons, fun ρ => ?_, x₀, hx, hq⟩, hS.dir_bot, hS.dir_top, hS.legs_bot,
      hS.legs_top⟩
    rcases hS.ribbon_eq ρ with rfl | rfl
    · refine ⟨true, false, by rw [hS.legs_bot]; exact List.mem_singleton_self _, ?_⟩
      simpa [level] using hS.strand_bot
    · refine ⟨false, true, by rw [hS.legs_top]; exact List.mem_singleton_self _, ?_⟩
      simpa [level] using hS.strand_top

/-! ### Properties -/

section Properties

variable {D : Diagram A B} {c : Fin D.graph.coupons}

/-- The coupon of an elementary ribbon graph is its only coupon. -/
theorem IsElementaryGraph.coupon_eq (h : D.IsElementaryGraph c) (c' : Fin D.graph.coupons) :
    c' = c := by
  obtain ⟨h1, -⟩ := h
  have : Subsingleton (Fin D.graph.coupons) := by
    rw [h1]
    infer_instance
  exact Subsingleton.elim _ _

/-- Every ribbon of an elementary ribbon graph has a base on a base of the coupon; its other
base is free and lies on the bottom face if the ribbon is attached to the bottom base of the
coupon, and on the top face if it is attached to the top base. -/
theorem IsElementaryGraph.exists_leg_isFree (h : D.IsElementaryGraph c)
    (r : Fin D.graph.ribbons) :
    ∃ e top, (r, e) ∈ D.graph.legs c top ∧ D.graph.IsFree (r, !e) ∧
      (D.strand r (level !e)).2.2 = level top := by
  have hc := h.coupon_eq
  obtain ⟨-, h2, -⟩ := h
  obtain ⟨e, top, hm, hh⟩ := h2 r
  refine ⟨e, top, hm, ⟨?_, fun c' top' hm' => ?_⟩, hh⟩
  · by_contra hρ
    rw [Bool.not_eq_false] at hρ
    exact D.graph.annular_not_leg r e c top hρ hm
  · rw [hc c'] at hm'
    have h4 : (D.strand r (level !e)).2.2 ∈ Ioo (0 : ℝ) 1 := strand_mem_Ioo_of_mem_legs hm'
    rw [hh] at h4
    cases top <;> simp [level] at h4

/-- A ribbon of an elementary ribbon graph is attached to the coupon by one of its bases only,
and to one base of the coupon only. -/
theorem IsElementaryGraph.leg_unique (h : D.IsElementaryGraph c) {r : Fin D.graph.ribbons}
    {e e' top top' : Bool} (hm : (r, e) ∈ D.graph.legs c top)
    (hm' : (r, e') ∈ D.graph.legs c top') : e = e' ∧ top = top' := by
  obtain ⟨e₀, top₀, -, hfree, -⟩ := h.exists_leg_isFree r
  have he : ∀ {e₁ top₁ : Bool}, (r, e₁) ∈ D.graph.legs c top₁ → e₁ = e₀ := by
    intro e₁ top₁ h₁
    by_contra hne
    have h2 : e₁ = !e₀ := by
      cases e₁ <;> cases e₀ <;> simp at hne ⊢
    rw [h2] at h₁
    exact hfree.2 c top₁ h₁
  have h1 := he hm
  have h2 := he hm'
  subst h1
  subst h2
  refine ⟨rfl, ?_⟩
  by_contra hne
  exact D.graph.legs_disjoint c top c top' (fun h3 => hne (Prod.mk.inj h3).2) hm hm'

/-- No ribbon of an elementary ribbon graph is an annulus. -/
theorem IsElementaryGraph.annular_eq (h : D.IsElementaryGraph c) (r : Fin D.graph.ribbons) :
    D.graph.annular r = false := by
  obtain ⟨e, top, -, hfree, -⟩ := h.exists_leg_isFree r
  exact hfree.1

/-- An elementary ribbon graph and the points of its two boundaries lie in one plane of
constant first coordinate. -/
theorem IsElementaryGraph.exists_plane (h : D.IsElementaryGraph c) :
    ∃ x₀ : ℝ, (∀ p ∈ D.support, p.1 = x₀) ∧ (∀ a ∈ A.pts, a.1.1 = x₀) ∧
      ∀ b ∈ B.pts, b.1.1 = x₀ := by
  have hc := h.coupon_eq
  obtain ⟨-, -, x₀, hx, hq⟩ := h
  have hpt : ∀ (top : Bool) (a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool),
      a ∈ (if top then B else A).pts → a.1.1 = x₀ := by
    intro top a ha
    obtain ⟨b, -, hs⟩ := D.boundary_covered top a ha
    obtain ⟨y, hy⟩ := hx b.1
    have h1 := (hy (level b.2) (level_mem_Icc _)).1
    rw [hs] at h1
    exact h1
  refine ⟨x₀, fun p hp => ?_, fun a ha => hpt false a ha, fun b hb => hpt true b hb⟩
  rcases hp with hp | hp
  · obtain ⟨ρ, hρ⟩ := mem_iUnion.1 hp
    obtain ⟨s, hs, rfl⟩ := hρ
    obtain ⟨y, hy⟩ := hx ρ
    exact (hy s hs).1
  · obtain ⟨c', hc'⟩ := mem_iUnion.1 hp
    obtain ⟨q, hq', rfl⟩ := hc'
    rw [hc c']
    exact hq q hq'

/-- Every ribbon of an elementary ribbon graph is a vertical segment: it keeps the first two
coordinates of its starting point, and it is framed by the first coordinate direction. -/
theorem IsElementaryGraph.strand_eq (h : D.IsElementaryGraph c) (r : Fin D.graph.ribbons)
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    D.strand r s = ((D.strand r 0).1, (D.strand r 0).2.1, (D.strand r s).2.2) ∧
      D.framing r s = (1, 0, 0) := by
  obtain ⟨-, -, x₀, hx, -⟩ := h
  obtain ⟨y, hy⟩ := hx r
  have h0 := hy 0 (left_mem_Icc.2 zero_le_one)
  have h1 := hy s hs
  exact ⟨Prod.ext (h1.1.trans h0.1.symm) (Prod.ext (h1.2.1.trans h0.2.1.symm) rfl), h1.2.2⟩

/-- Each point of the bottom boundary of an elementary ribbon graph is the free end of a ribbon
attached to the bottom base of the coupon, and each point of its top boundary the free end of a
ribbon attached to the top base; the point has the colour of that ribbon and is framed by the
first coordinate direction. -/
theorem IsElementaryGraph.exists_leg_of_mem (h : D.IsElementaryGraph c) (top : Bool)
    (a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) (ha : a ∈ (if top then B else A).pts) :
    a.2.1 = (1, 0) ∧ ∃ r e, (r, e) ∈ D.graph.legs c top ∧
      D.strand r (level !e) = (a.1.1, a.1.2, level top) ∧ D.colouring.ribbon r = a.2.2.1 := by
  obtain ⟨b, hb, hs⟩ := D.boundary_covered top a ha
  obtain ⟨r, e⟩ := b
  obtain ⟨e₀, top₀, hm, -, hh⟩ := h.exists_leg_isFree r
  have he : e = !e₀ := by
    by_contra hne
    have h2 : e = e₀ := by
      cases e <;> cases e₀ <;> simp at hne ⊢
    rw [h2] at hb
    exact hb.2 c top₀ hm
  subst he
  have htop : top₀ = top := by
    have h3 := congrArg (fun z : ℝ × ℝ × ℝ => z.2.2) hs
    exact level_injective (hh.symm.trans h3)
  subst htop
  obtain ⟨hν, hcol⟩ : D.framing r (level !e₀) = (a.2.1.1, a.2.1.2, 0) ∧
      D.colouring.ribbon r = a.2.2.1 := by
    obtain ⟨top', a', ha', hcol', -, hv⟩ := D.free_end (r, !e₀) hb
    have h1 : (a.1.1, a.1.2, level top₀) = (a'.1.1, a'.1.2, level top') := hs.symm.trans hv.1
    have h3 : top₀ = top' := level_injective (congrArg (fun z => z.2.2) h1)
    subst h3
    have hpos : a.1 = a'.1 :=
      Prod.ext (congrArg (fun z => z.1) h1) (congrArg (fun z => z.2.1) h1)
    have h4 : a = a' := by
      cases top₀
      · exact A.position_injective a ha a' ha' hpos
      · exact B.position_injective a ha a' ha' hpos
    rw [h4]
    exact ⟨hv.2.1, hcol'⟩
  rw [(h.strand_eq r (level !e₀) (level_mem_Icc _)).2] at hν
  exact ⟨Prod.ext (congrArg (fun z : ℝ × ℝ × ℝ => z.1) hν).symm
    (congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) hν).symm, r, e₀, hm, hs, hcol⟩

/-- The free end of a ribbon attached to the bottom base of the coupon of an elementary ribbon
graph is a point of its bottom boundary, and the free end of a ribbon attached to the top base
a point of its top boundary; the point has the colour of the ribbon. -/
theorem IsElementaryGraph.exists_mem_of_leg (h : D.IsElementaryGraph c)
    {r : Fin D.graph.ribbons} {e top : Bool} (hm : (r, e) ∈ D.graph.legs c top) :
    ∃ a ∈ (if top then B else A).pts,
      D.strand r (level !e) = (a.1.1, a.1.2, level top) ∧ a.2.2.1 = D.colouring.ribbon r := by
  obtain ⟨e₀, top₀, hm₀, hfree, hh⟩ := h.exists_leg_isFree r
  obtain ⟨rfl, rfl⟩ := h.leg_unique hm hm₀
  obtain ⟨top', a, ha, hcol, -, hv⟩ := D.free_end (r, !e) hfree
  have hp : D.strand r (level !e) = (a.1.1, a.1.2, level top') := hv.1
  have htop : top = top' := by
    have h3 := congrArg (fun z : ℝ × ℝ × ℝ => z.2.2) hp
    exact level_injective (hh.symm.trans h3)
  subst htop
  exact ⟨a, ha, hp, hcol.symm⟩

/-- Where a ribbon is attached, the coupon of an elementary ribbon graph is seen from its front.
A ribbon attached to a base of the coupon is attached at a point of that base, and there the
square of the coupon keeps the orientation of the plane of the second and third coordinates: the
derivative along the base and the derivative from the bottom base towards the top base form a
positively oriented pair. -/
theorem IsElementaryGraph.exists_front (h : D.IsElementaryGraph c) {r : Fin D.graph.ribbons}
    {e top : Bool} (hm : (r, e) ∈ D.graph.legs c top) :
    ∃ x ∈ Ioo (0 : ℝ) 1, D.strand r (level e) = D.plaque c (x, level top) ∧
      0 < (fderiv ℝ (D.plaque c) (x, level top) (1, 0)).2.1 *
          (fderiv ℝ (D.plaque c) (x, level top) (0, 1)).2.2 -
        (fderiv ℝ (D.plaque c) (x, level top) (1, 0)).2.2 *
          (fderiv ℝ (D.plaque c) (x, level top) (0, 1)).2.1 := by
  obtain ⟨x, hx, h1, -, h3⟩ := D.exists_isLegAt hm
  refine ⟨x, hx, h1, ?_⟩
  have hν : D.framing r (level e) = (1, 0, 0) := (h.strand_eq r (level e) (level_mem e)).2
  simp only [hν, det3] at h3
  linarith

/-- Two ribbons on one base of the coupon of an elementary ribbon graph stand along that base in
the order of the list. If exactly two ribbons are attached to a base, the first of the list is
attached at a smaller parameter of the base than the second, and at both points the coupon is
seen from its front, as in `IsElementaryGraph.exists_front`. -/
theorem IsElementaryGraph.exists_lt_of_legs (h : D.IsElementaryGraph c)
    {r r' : Fin D.graph.ribbons} {e e' top : Bool}
    (hl : D.graph.legs c top = [(r, e), (r', e')]) :
    ∃ x x' : ℝ, 0 < x ∧ x < x' ∧ x' < 1 ∧ D.strand r (level e) = D.plaque c (x, level top) ∧
      D.strand r' (level e') = D.plaque c (x', level top) ∧
      (∀ z ∈ ({x, x'} : Set ℝ),
        0 < (fderiv ℝ (D.plaque c) (z, level top) (1, 0)).2.1 *
            (fderiv ℝ (D.plaque c) (z, level top) (0, 1)).2.2 -
          (fderiv ℝ (D.plaque c) (z, level top) (1, 0)).2.2 *
            (fderiv ℝ (D.plaque c) (z, level top) (0, 1)).2.1) := by
  obtain ⟨xs, hs, hxs, hf⟩ := D.legs_attached c top
  rw [hl] at hf
  obtain ⟨x, xs', hx, hf', rfl⟩ := List.forall₂_cons_left_iff.1 hf
  obtain ⟨x', xs'', hx', hf'', rfl⟩ := List.forall₂_cons_left_iff.1 hf'
  obtain rfl := List.forall₂_nil_left_iff.1 hf''
  have hlt : x < x' := by
    have := hs
    simp [List.sortedLT_iff_pairwise] at this
    exact this
  have hν : D.framing r (level e) = (1, 0, 0) := (h.strand_eq r (level e) (level_mem e)).2
  have hν' : D.framing r' (level e') = (1, 0, 0) :=
    (h.strand_eq r' (level e') (level_mem e')).2
  have h3 := hx.2.2
  have h3' := hx'.2.2
  simp only [hν, det3] at h3
  simp only [hν', det3] at h3'
  refine ⟨x, x', (hxs x (by simp)).1, hlt, (hxs x' (by simp)).2, hx.1, hx'.1, ?_⟩
  rintro z (rfl | rfl)
  · linarith
  · linarith

end Properties

/-! ### The graph of the evaluation theorem: its ribbons and its boundaries -/

/-- The graph of the evaluation theorem. An elementary ribbon graph whose coupon has exactly
one ribbon on each base consists of the coupon and of these two ribbons, which are distinct. -/
theorem IsElementaryGraph.ribbons_eq_two {D : Diagram A B} {c : Fin D.graph.coupons}
    (h : D.IsElementaryGraph c) {r r' : Fin D.graph.ribbons}
    (hb : D.graph.legs c false = [(r, true)]) (ht : D.graph.legs c true = [(r', false)]) :
    D.graph.ribbons = 2 ∧ r ≠ r' ∧ ∀ ρ : Fin D.graph.ribbons, ρ = r ∨ ρ = r' := by
  obtain ⟨h2, -, h0, -⟩ := h.two_ribbons hb ht
  have hne : r ≠ r' := by
    rintro rfl
    have h1 := strand_mem_Ioo_of_mem_legs (D := D) (c := c) (top := true) (b := (r, false))
      (by rw [ht]; exact List.mem_singleton_self _)
    rw [show (D.strand r (level false)).2.2 = 0 from by simpa [level] using h0] at h1
    exact lt_irrefl _ h1.1
  refine ⟨h2, hne, fun ρ => ?_⟩
  obtain ⟨e, top, hm, -⟩ := h.2.1 ρ
  cases top
  · rw [hb] at hm
    exact Or.inl (congrArg Prod.fst (List.mem_singleton.1 hm))
  · rw [ht] at hm
    exact Or.inr (congrArg Prod.fst (List.mem_singleton.1 hm))

/-- The graph of the evaluation theorem leads from one point to one point. If the coupon of an
elementary ribbon graph has exactly one ribbon on each base, both of direction `+`, then the
bottom of the diagram is one point and its top is one point; both have the direction `+`, both
are framed by the first coordinate direction, they have the same first coordinate, and the
colour of the coupon is a morphism from the colour of the bottom point to the colour of the top
point. -/
theorem IsElementaryGraph.exists_bottom_top {D : Diagram A B} {c : Fin D.graph.coupons}
    (h : D.IsElementaryGraph c) {r r' : Fin D.graph.ribbons} (hr : D.graph.dir r = true)
    (hr' : D.graph.dir r' = true) (hb : D.graph.legs c false = [(r, true)])
    (ht : D.graph.legs c true = [(r', false)]) :
    ∃ a b : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool, A.pts = {a} ∧ B.pts = {b} ∧
      a.2.2.2 = true ∧ b.2.2.2 = true ∧ a.2.1 = (1, 0) ∧ b.2.1 = (1, 0) ∧ a.1.1 = b.1.1 ∧
      (Arrow.mk (D.colouring.coupon c)).left = a.2.2.1 ∧
      (Arrow.mk (D.colouring.coupon c)).right = b.2.2.1 := by
  obtain ⟨h2, h1, h0, h1', x₀, hx, -⟩ := h.two_ribbons hb ht
  have hS : D.IsSingleCoupon c r r' := ⟨h2, h1, hr, hr', hb, ht, h0, h1'⟩
  obtain ⟨a, hA, hstra, hcola, hdira⟩ := hS.exists_bot
  obtain ⟨b, hB, hstrb, hcolb, hdirb⟩ := hS.exists_top
  refine ⟨a, b, hA, hB, hdira, hdirb, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨top, a', ha', -, -, hv⟩ := D.free_end (r, false) ((hS.isFree_iff _).2 (Or.inl rfl))
    have hp : D.strand r 0 = (a'.1.1, a'.1.2, level top) := by simpa [level] using hv.1
    have htop : top = false := by
      have h3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hp
      simp only [h0] at h3
      cases top
      · rfl
      · simp [level] at h3
    subst htop
    have haa : a' = a := by
      have h4 : a' ∈ A.pts := ha'
      rw [hA] at h4
      exact h4
    subst haa
    have hν : D.framing r 0 = (a'.2.1.1, a'.2.1.2, 0) := by simpa [level] using hv.2.1
    rw [(hx r 0 (left_mem_Icc.2 zero_le_one)).2] at hν
    exact Prod.ext (congrArg (fun p : ℝ × ℝ × ℝ => p.1) hν).symm
      (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hν).symm
  · obtain ⟨top, b', hb', -, -, hv⟩ := D.free_end (r', true) ((hS.isFree_iff _).2 (Or.inr rfl))
    have hp : D.strand r' 1 = (b'.1.1, b'.1.2, level top) := by simpa [level] using hv.1
    have htop : top = true := by
      have h3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hp
      simp only [h1'] at h3
      cases top
      · simp [level] at h3
      · rfl
    subst htop
    have hbb : b' = b := by
      have h4 : b' ∈ B.pts := hb'
      rw [hB] at h4
      exact h4
    subst hbb
    have hν : D.framing r' 1 = (b'.2.1.1, b'.2.1.2, 0) := by simpa [level] using hv.2.1
    rw [(hx r' 1 (right_mem_Icc.2 zero_le_one)).2] at hν
    exact Prod.ext (congrArg (fun p : ℝ × ℝ × ℝ => p.1) hν).symm
      (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hν).symm
  · have h3 := congrArg (fun p : ℝ × ℝ × ℝ => p.1) hstra
    have h4 := congrArg (fun p : ℝ × ℝ × ℝ => p.1) hstrb
    exact (h3.symm.trans (hx r 0 (left_mem_Icc.2 zero_le_one)).1).trans
      ((hx r' 1 (right_mem_Icc.2 zero_le_one)).1.symm.trans h4)
  · show D.graph.baseColour D.colouring.ribbon c false = a.2.2.1
    rw [hcola]
    simp [RibbonGraphB.baseColour, hb, tensorList, legColour, RibbonGraphB.upward, hr]
  · show D.graph.baseColour D.colouring.ribbon c true = b.2.2.1
    rw [hcolb]
    simp [RibbonGraphB.baseColour, ht, tensorList, legColour, RibbonGraphB.upward, hr']

/-! ### What fails -/

/-- A diagram with two coupons, such as two coupons joined by a ribbon, is not an elementary
ribbon graph of either of them. -/
theorem not_isElementaryGraph_of_ne (D : Diagram A B) (c c' : Fin D.graph.coupons)
    (hne : c' ≠ c) : ¬ D.IsElementaryGraph c :=
  fun h => hne (h.coupon_eq c')


/-- A diagram with an annulus is not an elementary ribbon graph. -/
theorem not_isElementaryGraph_of_annular (D : Diagram A B) (c : Fin D.graph.coupons)
    (r : Fin D.graph.ribbons) (hr : D.graph.annular r = true) : ¬ D.IsElementaryGraph c :=
  fun h => by
    rw [h.annular_eq r] at hr
    exact Bool.noConfusion hr

/-- A diagram with a ribbon attached to nothing, such as a ribbon that passes beside the
coupon, is not an elementary ribbon graph. -/
theorem not_isElementaryGraph_of_isFree (D : Diagram A B) (c : Fin D.graph.coupons)
    (r : Fin D.graph.ribbons) (hr : ∀ e, D.graph.IsFree (r, e)) : ¬ D.IsElementaryGraph c :=
  fun h => by
    obtain ⟨e, top, hm, -⟩ := h.exists_leg_isFree r
    exact (hr e).2 c top hm

/-- A diagram with a ribbon whose framing leaves the first coordinate direction, such as a
twisted ribbon, is not an elementary ribbon graph. -/
theorem not_isElementaryGraph_of_framing_ne (D : Diagram A B) (c : Fin D.graph.coupons)
    (r : Fin D.graph.ribbons) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1)
    (hν : D.framing r s ≠ (1, 0, 0)) : ¬ D.IsElementaryGraph c :=
  fun h => hν (h.strand_eq r s hs).2

/-- A diagram with a ribbon that leaves the vertical line through its starting point, such as
a slanted ribbon, is not an elementary ribbon graph. -/
theorem not_isElementaryGraph_of_strand_ne (D : Diagram A B) (c : Fin D.graph.coupons)
    (r : Fin D.graph.ribbons) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1)
    (hy : (D.strand r s).2.1 ≠ (D.strand r 0).2.1) : ¬ D.IsElementaryGraph c :=
  fun h => hy (by rw [(h.strand_eq r s hs).1])

/-- Two coupons. A stack of two diagrams that each have a coupon is not an elementary ribbon
graph of any of its coupons. -/
theorem IsStack.not_isElementaryGraph {E : Boundary C} {F : Diagram A B} {G : Diagram B E}
    {S : Diagram A E} (hS : F.IsStack G S) (c₁ : Fin F.graph.coupons)
    (c₂ : Fin G.graph.coupons) (c : Fin S.graph.coupons) : ¬ S.IsElementaryGraph c := by
  intro h
  have h1 : (squeeze false ∘ unitSquare.domRestrict (F.plaque c₁),
      Arrow.mk (F.colouring.coupon c₁)) ∈ S.figure.2 := by
    rw [hS.coupons]
    exact Or.inl ⟨_, ⟨c₁, rfl⟩, rfl⟩
  have h2 : (squeeze true ∘ unitSquare.domRestrict (G.plaque c₂),
      Arrow.mk (G.colouring.coupon c₂)) ∈ S.figure.2 := by
    rw [hS.coupons]
    exact Or.inr ⟨_, ⟨c₂, rfl⟩, rfl⟩
  obtain ⟨d₁, hd₁⟩ := h1
  obtain ⟨d₂, hd₂⟩ := h2
  have hd : d₁ = d₂ := (h.coupon_eq d₁).trans (h.coupon_eq d₂).symm
  subst hd
  have hq : ((0 : ℝ), (0 : ℝ)) ∈ unitSquare :=
    ⟨left_mem_Icc.2 zero_le_one, left_mem_Icc.2 zero_le_one⟩
  have h3 := congrArg (fun w : (unitSquare → ℝ × ℝ × ℝ) × Arrow C => w.1 ⟨(0, 0), hq⟩)
    (hd₁.symm.trans hd₂)
  have h4 : squeeze false (F.plaque c₁ (0, 0)) = squeeze true (G.plaque c₂ (0, 0)) := h3
  have h5 := (squeeze_cross h4).2.2
  have h6 := (F.plaque_mem_openCube c₁ (0, 0) hq).2.2
  have h7 := (G.plaque_mem_openCube c₂ (0, 0) hq).2.1
  rw [h5] at h6
  linarith

/-- The diagram of a morphism `f : X ⟶ Y` stacked below the diagram of a morphism `g : Y ⟶ Z`
is a diagram with two coupons in one plane, joined by a vertical ribbon: it exists, and it is
not an elementary ribbon graph. -/
theorem exists_isStack_not_isElementaryGraph {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ∃ S, (elementary f).IsStack (elementary g) S ∧ ∀ c, ¬ S.IsElementaryGraph c := by
  obtain ⟨S, hS⟩ := (elementary f).exists_isStack (elementary g)
  exact ⟨S, hS, fun c => hS.not_isElementaryGraph (0 : Fin 1) (0 : Fin 1) c⟩

end Diagram

end RibbonGraphB
