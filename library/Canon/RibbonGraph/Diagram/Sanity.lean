import Canon.RibbonGraph.Diagram
import Canon.RibbonGraph.Diagram.Witnesses.Surface
import Canon.Lemmas.RibbonGraph.CreasedPlaque
import Canon.Lemmas.RibbonGraph.Diagrams
import Canon.Lemmas.RibbonGraph.ForkLoop
import Canon.Lemmas.RibbonGraph.FullTwist
import Canon.Lemmas.RibbonGraph.LoopFigure
import Canon.Lemmas.RibbonGraph.RoughLoop
import Canon.Lemmas.RibbonGraph.RoughPlaque
import Canon.Lemmas.RibbonGraph.RoundAnnulus
import Canon.Lemmas.RibbonGraph.Stacking
import Canon.Lemmas.RibbonGraph.Stacks
import Canon.Lemmas.RibbonGraph.StructureDiagrams
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Tests for coloured ribbon diagrams over the square

Explicit diagrams (a vertical ribbon, a coupon without ribbons, the diagram of a morphism, a
coupon with two ribbons on one base, a cup, an annulus), boundary pairs without diagram, and the
properties that the source states or uses: the bottom and the top of a diagram are its
intersections with the bottom and top faces, everything else lies in the open cube, coupons are
oriented upwards, the ribbons attached to a base of a coupon sit along it in the order in which
they are listed, with their front sides continuing the front side of the coupon, and a point of
a boundary is directed upwards exactly when the ribbon that ends there is.

The twist and the braiding of the source's Figure 3 are among the explicit diagrams: a vertical
ribbon whose framing makes one full turn, and two ribbons that exchange their places, one
passing in front of the other.

The identity on a boundary and the stack of two diagrams are built as well: vertical ribbons
over the points of any boundary, and one diagram retracted to the lower half of the cube below
another retracted to the upper half.

The source defines diagrams over any surface. The last tests compare the diagrams over the
square with the diagrams over an open subset of an oriented surface
(`RibbonGraphB.SurfaceDiagram`): the diagrams over the square are those over the open square of
the plane, a diagram that runs around an annulus is a diagram over the annulus, and an embedding
of the square into a surface carries diagrams to diagrams.
-/

namespace RibbonGraphB

namespace Diagram

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- The points of a diagram on a face of the cube are the points of the boundary there. -/
theorem face_eq (D : Diagram A B) (top : Bool) :
    {p : ℝ × ℝ | (p.1, p.2, level top) ∈ D.support} = Prod.fst '' (if top then B else A).pts := by
  ext p
  constructor
  · rintro (h | h)
    · obtain ⟨r, s, hs, hsp⟩ : ∃ r, ∃ s ∈ Icc (0 : ℝ) 1, D.strand r s = (p.1, p.2, level top) := by
        simpa using h
      by_cases hfree : ∀ e, D.graph.IsFree (r, e) → s ≠ level e
      · have hc := D.strand_mem_openCube r s hs hfree
        rw [hsp] at hc
        have h3 : level top ∈ Ioo (0 : ℝ) 1 := hc.2
        cases top <;> simp [level] at h3
      · push Not at hfree
        obtain ⟨e, he, rfl⟩ := hfree
        obtain ⟨top', a, ha, -, -, hv⟩ := D.free_end (r, e) he
        have h1 : (p.1, p.2, level top) = (a.1.1, a.1.2, level top') := hsp.symm.trans hv.1
        have h2 : level top = level top' := congrArg (fun z => z.2.2) h1
        have h3 : top = top' := level_injective h2
        subst h3
        refine ⟨a, ha, Prod.ext ?_ ?_⟩
        · exact (congrArg (fun z => z.1) h1).symm
        · exact (congrArg (fun z => z.2.1) h1).symm
    · obtain ⟨c, q, hq, hqp⟩ : ∃ c, ∃ q ∈ unitSquare, D.plaque c q = (p.1, p.2, level top) := by
        simpa using h
      have hc := D.plaque_mem_openCube c q hq
      rw [hqp] at hc
      have h3 : level top ∈ Ioo (0 : ℝ) 1 := hc.2
      cases top <;> simp [level] at h3
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨b, -, hbs⟩ := D.boundary_covered top a ha
    exact Or.inl (mem_iUnion.2 ⟨b.1, level b.2, level_mem_Icc _, hbs⟩)

/-- The bottom of a diagram is its intersection with the bottom face of the cube: the points of
the diagram at height `0` are exactly the points of the bottom boundary. -/
theorem bottom_eq (D : Diagram A B) :
    {p : ℝ × ℝ | (p.1, p.2, (0 : ℝ)) ∈ D.support} = Prod.fst '' A.pts :=
  D.face_eq false

/-- The top of a diagram is its intersection with the top face of the cube: the points of the
diagram at height `1` are exactly the points of the top boundary. -/
theorem top_eq (D : Diagram A B) :
    {p : ℝ × ℝ | (p.1, p.2, (1 : ℝ)) ∈ D.support} = Prod.fst '' B.pts :=
  D.face_eq true

/-- A diagram lies in the cube: over the open square, at heights between `0` and `1`. -/
theorem support_subset (D : Diagram A B) (p : ℝ × ℝ × ℝ) (hp : p ∈ D.support) :
    (p.1, p.2.1) ∈ openSquare ∧ p.2.2 ∈ Icc (0 : ℝ) 1 := by
  rcases hp with h | h
  · obtain ⟨r, s, hs, rfl⟩ : ∃ r, ∃ s ∈ Icc (0 : ℝ) 1, D.strand r s = p := by simpa using h
    by_cases hfree : ∀ e, D.graph.IsFree (r, e) → s ≠ level e
    · have hc := D.strand_mem_openCube r s hs hfree
      exact ⟨hc.1, Ioo_subset_Icc_self hc.2⟩
    · push Not at hfree
      obtain ⟨e, he, rfl⟩ := hfree
      obtain ⟨top, a, ha, -, -, hv⟩ := D.free_end (r, e) he
      have ha' : a.1 ∈ openSquare := by
        cases top
        · exact A.mem_openSquare a ha
        · exact B.mem_openSquare a ha
      rw [hv.1]
      exact ⟨ha', level_mem_Icc top⟩
  · obtain ⟨c, q, hq, rfl⟩ : ∃ c, ∃ q ∈ unitSquare, D.plaque c q = p := by simpa using h
    have hc := D.plaque_mem_openCube c q hq
    exact ⟨hc.1, Ioo_subset_Icc_self hc.2⟩

/-- The coupons are oriented upwards: the point of the top base of a coupon above a point of
its bottom base is higher in the cube. -/
theorem plaque_height_lt (D : Diagram A B) (c : Fin D.graph.coupons) (x : ℝ)
    (hx : x ∈ Icc (0 : ℝ) 1) : (D.plaque c (x, 0)).2.2 < (D.plaque c (x, 1)).2.2 := by
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => (D.plaque c (x, s)).2.2)
      (fderiv ℝ (D.plaque c) (x, s) (0, 1)).2.2 s := by
    intro s
    have h1 : HasFDerivAt (D.plaque c) (fderiv ℝ (D.plaque c) (x, s)) (x, s) :=
      ((D.plaque_contDiff c).differentiable (by simp) (x, s)).hasFDerivAt
    have h2 : HasDerivAt (fun s : ℝ => (x, s)) ((0 : ℝ), (1 : ℝ)) s :=
      (hasDerivAt_const s x).prodMk (hasDerivAt_id s)
    have h3 := h1.comp_hasDerivAt s h2
    have h4 : HasFDerivAt (fun z : ℝ × ℝ × ℝ => z.2.2)
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
        (D.plaque c (x, s)) :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
    exact h4.comp_hasDerivAt s h3
  have hmono : StrictMonoOn (fun s : ℝ => (D.plaque c (x, s)).2.2) (Icc 0 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    · exact fun s _ => (hd s).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(hd s).deriv]
      exact D.plaque_upward c (x, s) ⟨hx, Ioo_subset_Icc_self hs⟩
  exact hmono (by simp) (by simp) zero_lt_one

/-- The framing vector of a ribbon is nowhere zero, and the ribbon has nowhere zero velocity. -/
theorem framing_ne_zero (D : Diagram A B) (r : Fin D.graph.ribbons) (s : ℝ)
    (hs : s ∈ Icc (0 : ℝ) 1) : D.framing r s ≠ 0 ∧ deriv (D.strand r) s ≠ 0 :=
  ⟨(D.framing_independent r s hs).ne_zero 1, (D.framing_independent r s hs).ne_zero 0⟩

/-- A free base of a ribbon lies on the bottom face or on the top face of the cube. -/
theorem free_base_height (D : Diagram A B) (r : Fin D.graph.ribbons) (e : Bool)
    (h : D.graph.IsFree (r, e)) :
    (D.strand r (level e)).2.2 = 0 ∨ (D.strand r (level e)).2.2 = 1 := by
  obtain ⟨top, a, -, -, -, hv⟩ := D.free_end (r, e) h
  rw [hv.1]
  cases top
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Every point of the bottom boundary is the end of a ribbon that has the colour of the
point. -/
theorem exists_ribbon_of_mem_bottom (D : Diagram A B) (a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool)
    (ha : a ∈ A.pts) :
    ∃ r e, D.strand r (level e) = (a.1.1, a.1.2, 0) ∧ D.colouring.ribbon r = a.2.2.1 := by
  obtain ⟨b, hb, hbs⟩ := D.boundary_covered false a ha
  obtain ⟨top, a', ha', hcol, -, hv⟩ := D.free_end b hb
  have h1 : (a.1.1, a.1.2, level false) = (a'.1.1, a'.1.2, level top) := hbs.symm.trans hv.1
  have h3 : false = top := level_injective (congrArg (fun z => z.2.2) h1)
  subst h3
  have h4 : a = a' := A.position_injective a ha a' ha'
    (Prod.ext (congrArg (fun z => z.1) h1) (congrArg (fun z => z.2.1) h1))
  subst h4
  exact ⟨b.1, b.2, hbs, hcol⟩

/-- Each point of a boundary of a diagram is the end of exactly one free base of a ribbon:
distinct ribbons are disjoint, so no two of them end at the same point. -/
theorem existsUnique_free_base (D : Diagram A B) (top : Bool)
    (a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) (ha : a ∈ (if top then B else A).pts) :
    ∃! b : Fin D.graph.ribbons × Bool,
      D.graph.IsFree b ∧ D.strand b.1 (level b.2) = (a.1.1, a.1.2, level top) := by
  obtain ⟨b, hb, hbs⟩ := D.boundary_covered top a ha
  refine ⟨b, ⟨hb, hbs⟩, ?_⟩
  rintro b' ⟨hb', hbs'⟩
  obtain ⟨hr, hs⟩ := D.strand_injective b'.1 b.1 (level b'.2) (level b.2) (level_mem_Icc _)
    (level_mem_Icc _) (hbs'.trans hbs.symm)
  rcases hs with hs | ⟨han, -⟩
  · exact Prod.ext hr (level_injective hs)
  · rw [hb'.1] at han
    exact absurd han (by simp)

/-- A diagram has as many free bases of ribbons as its two boundaries have points: every free
base ends at a point of a boundary, and every point of a boundary is the end of one free base
only. -/
theorem card_free_eq (D : Diagram A B) :
    Nat.card {b : Fin D.graph.ribbons × Bool // D.graph.IsFree b} =
      A.pts.ncard + B.pts.ncard := by
  classical
  have : Finite A.pts := A.finite.to_subtype
  have : Finite B.pts := B.finite.to_subtype
  have key : ∀ (top : Bool) (a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool),
      a ∈ (if top then B else A).pts → ∃ b : {b : Fin D.graph.ribbons × Bool // D.graph.IsFree b},
        D.strand b.1.1 (level b.1.2) = (a.1.1, a.1.2, level top) := by
    intro top a ha
    obtain ⟨b, hb, hbs⟩ := D.boundary_covered top a ha
    exact ⟨⟨b, hb⟩, hbs⟩
  let g : A.pts ⊕ B.pts → {b : Fin D.graph.ribbons × Bool // D.graph.IsFree b} := fun x =>
    Sum.elim (fun a => Classical.choose (key false a.1 a.2))
      (fun a => Classical.choose (key true a.1 a.2)) x
  have hl : ∀ a : A.pts, D.strand (g (Sum.inl a)).1.1 (level (g (Sum.inl a)).1.2) =
      (a.1.1.1, a.1.1.2, level false) := fun a => Classical.choose_spec (key false a.1 a.2)
  have hr : ∀ a : B.pts, D.strand (g (Sum.inr a)).1.1 (level (g (Sum.inr a)).1.2) =
      (a.1.1.1, a.1.1.2, level true) := fun a => Classical.choose_spec (key true a.1 a.2)
  have hg : Function.Bijective g := by
    constructor
    · rintro (a | a) (a' | a') h
      · have e := (hl a).symm.trans ((congrArg (fun b => D.strand b.1.1 (level b.1.2)) h).trans
          (hl a'))
        exact congrArg Sum.inl (Subtype.ext (A.position_injective a.1 a.2 a'.1 a'.2
          (Prod.ext (congrArg (fun z => z.1) e) (congrArg (fun z => z.2.1) e))))
      · have e := (hl a).symm.trans ((congrArg (fun b => D.strand b.1.1 (level b.1.2)) h).trans
          (hr a'))
        have e' : level false = level true := congrArg (fun z => z.2.2) e
        exact absurd (level_injective e') (by simp)
      · have e := (hr a).symm.trans ((congrArg (fun b => D.strand b.1.1 (level b.1.2)) h).trans
          (hl a'))
        have e' : level true = level false := congrArg (fun z => z.2.2) e
        exact absurd (level_injective e') (by simp)
      · have e := (hr a).symm.trans ((congrArg (fun b => D.strand b.1.1 (level b.1.2)) h).trans
          (hr a'))
        exact congrArg Sum.inr (Subtype.ext (B.position_injective a.1 a.2 a'.1 a'.2
          (Prod.ext (congrArg (fun z => z.1) e) (congrArg (fun z => z.2.1) e))))
    · rintro ⟨b, hb⟩
      obtain ⟨top, a, ha, -, -, hv⟩ := D.free_end b hb
      cases top
      · exact ⟨Sum.inl ⟨a, ha⟩, Subtype.ext ((D.existsUnique_free_base false a ha).unique
          ⟨(g (Sum.inl ⟨a, ha⟩)).2, hl ⟨a, ha⟩⟩ ⟨hb, hv.1⟩)⟩
      · exact ⟨Sum.inr ⟨a, ha⟩, Subtype.ext ((D.existsUnique_free_base true a ha).unique
          ⟨(g (Sum.inr ⟨a, ha⟩)).2, hr ⟨a, ha⟩⟩ ⟨hb, hv.1⟩)⟩
  rw [← Nat.card_eq_of_bijective g hg, Nat.card_sum, Nat.card_coe_set_eq, Nat.card_coe_set_eq]

/-- Ribbons and coupons are disjoint apart from the attached bases. A point of a ribbon away
from its two bases lies on no coupon, and a ribbon with no base attached to a coupon - an
annulus, or a ribbon that runs from face to face - does not meet that coupon at all. -/
theorem disjoint_strand_plaque (D : Diagram A B) (r : Fin D.graph.ribbons)
    (c : Fin D.graph.coupons) :
    Disjoint (D.strand r '' Ioo 0 1) (D.plaque c '' unitSquare) ∧
      ((∀ e top, (r, e) ∉ D.graph.legs c top) →
        Disjoint (D.strand r '' Icc 0 1) (D.plaque c '' unitSquare)) := by
  refine ⟨disjoint_left.2 ?_, fun hleg => disjoint_left.2 ?_⟩
  · rintro _ ⟨s, hs, rfl⟩ ⟨q, hq, h⟩
    obtain ⟨e, top, -, hse, -⟩ := D.strand_plaque r c s q ⟨hs.1.le, hs.2.le⟩ hq h.symm
    cases e
    · exact hs.1.ne' (by simpa [level] using hse)
    · exact hs.2.ne (by simpa [level] using hse)
  · rintro _ ⟨s, hs, rfl⟩ ⟨q, hq, h⟩
    obtain ⟨e, top, hmem, -, -⟩ := D.strand_plaque r c s q hs hq h.symm
    exact hleg e top hmem

/-- A diagram without ribbons has empty bottom and top. -/
theorem pts_eq_empty_of_ribbons_eq_zero (D : Diagram A B) (h : D.graph.ribbons = 0) :
    A.pts = ∅ ∧ B.pts = ∅ := by
  constructor
  · refine eq_empty_of_forall_notMem fun a ha => ?_
    obtain ⟨b, -⟩ := D.boundary_covered false a ha
    exact (h ▸ b.1).elim0
  · refine eq_empty_of_forall_notMem fun a ha => ?_
    obtain ⟨b, -⟩ := D.boundary_covered true a ha
    exact (h ▸ b.1).elim0

/-- Without coupons no diagram leads from a boundary with one point to the boundary without
points: the ribbon that starts at the point would have to come back to it. -/
theorem coupons_ne_zero_of_single_empty (D : Diagram A B)
    (a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) (hA : A.pts = {a}) (hB : B.pts = ∅) :
    D.graph.coupons ≠ 0 := by
  intro h0
  have haA : a ∈ A.pts := by rw [hA]; rfl
  obtain ⟨⟨r, e⟩, hb, hbs⟩ := D.boundary_covered false a haA
  have hfree : D.graph.IsFree (r, !e) := ⟨hb.1, fun c => (h0 ▸ c).elim0⟩
  obtain ⟨top, a', ha', -, -, hv⟩ := D.free_end (r, !e) hfree
  cases top
  · have ha'' : a' = a := by
      have : a' ∈ ({a} : Set _) := hA ▸ ha'
      exact this
    subst ha''
    have h1 : D.strand r (level e) = D.strand r (level !e) := hbs.trans hv.1.symm
    rcases (D.strand_injective r r (level e) (level !e) (level_mem_Icc _) (level_mem_Icc _) h1).2
      with h2 | h2
    · cases e <;> simp [level] at h2
    · rw [hb.1] at h2
      exact absurd h2.1 (by simp)
  · have : a' ∈ (∅ : Set _) := hB ▸ ha'
    exact this

/-- Two boundaries without points are joined by the diagram with no ribbon and no coupon. -/
theorem void_graph (hA : A.pts = ∅) (hB : B.pts = ∅) :
    (void hA hB : Diagram A B).graph.ribbons = 0 ∧ (void hA hB : Diagram A B).graph.coupons = 0 :=
  ⟨rfl, rfl⟩

/-- The vertical ribbon over a framed, coloured, directed point is a diagram from the boundary
with that single point to itself: one ribbon and no coupon, the ribbon runs straight up at unit
speed, with the framing and the colour of the point, and it has the direction `+` exactly when
the point has. -/
theorem vertical_spec (p : ℝ × ℝ) (hp : p ∈ openSquare) (v : ℝ × ℝ) (hv : v ≠ 0) (X : C)
    (ε : Bool) :
    (vertical p hp v hv X ε).graph.ribbons = 1 ∧ (vertical p hp v hv X ε).graph.coupons = 0 ∧
      ∀ r, (vertical p hp v hv X ε).graph.dir r = ε ∧
        (vertical p hp v hv X ε).colouring.ribbon r = X ∧
        ∀ s, (vertical p hp v hv X ε).strand r s = (p.1, p.2, s) ∧
          (vertical p hp v hv X ε).framing r s = (v.1, v.2, 0) := by
  refine ⟨rfl, rfl, fun r => ⟨rfl, rfl, fun s => ⟨?_, rfl⟩⟩⟩
  show vsegment p 0 1 s = _
  simp [vsegment]

/-- The identity: over every boundary there is a diagram of vertical ribbons, without coupons
and with as many ribbons as the boundary has points. Each ribbon runs straight up over a point
of the boundary, at unit speed, and keeps the framing, the colour and the direction of that
point. -/
theorem exists_identity (A : Boundary C) :
    ∃ E : Diagram A A, E.graph.ribbons = A.pts.ncard ∧ E.graph.coupons = 0 ∧
      ∀ r, ∃ a ∈ A.pts, E.colouring.ribbon r = a.2.2.1 ∧ E.graph.dir r = a.2.2.2 ∧
        ∀ s, E.strand r s = (a.1.1, a.1.2, s) ∧ E.framing r s = (a.2.1.1, a.2.1.2, 0) := by
  refine ⟨A.cylinderDiagram, Nat.card_coe_set_eq _, rfl, fun r =>
    ⟨A.nthPoint r, A.nthPoint_mem r, rfl, rfl, fun s => ⟨?_, rfl⟩⟩⟩
  show vsegment (A.nthPoint r).1 0 1 s = _
  simp [vsegment]

/-- A coupon without ribbons, coloured by an endomorphism of the unit object, is a diagram
between two boundaries without points. -/
theorem floating_spec (hA : A.pts = ∅) (hB : B.pts = ∅) (f : 𝟙_ C ⟶ 𝟙_ C) :
    (floating hA hB f : Diagram A B).graph.ribbons = 0 ∧
      (floating hA hB f : Diagram A B).graph.coupons = 1 ∧
      ∀ c, Arrow.mk ((floating hA hB f : Diagram A B).colouring.coupon c) = Arrow.mk f :=
  ⟨rfl, rfl, fun _ => rfl⟩

/-- The diagram of a morphism `f : X ⟶ Y` leads from one point of colour `X` and direction `+`
to one point of colour `Y` and direction `+`. It has one coupon, coloured by `f`, whose bottom
base carries the top base of a ribbon of direction `+` that starts on the bottom face, and
whose top base carries the bottom base of a ribbon of direction `+` that ends on the top face.
Ribbons and coupon lie in one plane of constant first coordinate, and both ribbons are framed
by the first coordinate direction. -/
theorem elementary_spec {X Y : C} (f : X ⟶ Y) :
    ∃ (c : Fin (elementary f).graph.coupons) (r r' : Fin (elementary f).graph.ribbons),
      (elementary f).graph.ribbons = 2 ∧ (elementary f).graph.coupons = 1 ∧
      (elementary f).graph.dir r = true ∧ (elementary f).graph.dir r' = true ∧
      (elementary f).graph.legs c false = [(r, true)] ∧
      (elementary f).graph.legs c true = [(r', false)] ∧
      ((elementary f).strand r 0).2.2 = 0 ∧ ((elementary f).strand r' 1).2.2 = 1 ∧
      (∀ ρ s, ((elementary f).strand ρ s).1 = 1 / 2 ∧ (elementary f).framing ρ s = (1, 0, 0)) ∧
      (∀ q, ((elementary f).plaque c q).1 = 1 / 2) ∧
      Arrow.mk ((elementary f).colouring.coupon c) = Arrow.mk f := by
  refine ⟨(0 : Fin 1), (0 : Fin 2), (1 : Fin 2), rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_,
    fun q => rfl, rfl⟩
  · show (legStrand 0 0).2.2 = 0
    rw [legStrand_zero_apply]
    simp
  · show (legStrand 1 1).2.2 = 1
    rw [legStrand_one_apply]
    norm_num
  · intro ρ s
    refine ⟨?_, rfl⟩
    have h : ∀ ρ : Fin 2, (legStrand ρ s).1 = 1 / 2 := by
      intro ρ
      fin_cases ρ
      · show (legStrand 0 s).1 = 1 / 2
        rw [legStrand_zero_apply]
      · show (legStrand 1 s).1 = 1 / 2
        rw [legStrand_one_apply]
    exact h ρ

/-- The ribbons attached to a base of a coupon sit along that base in the order in which they
are listed: of two of them, the one listed first is attached at the smaller parameter of the
base. -/
theorem legs_pairwise_lt (D : Diagram A B) (c : Fin D.graph.coupons) (top : Bool) :
    (D.graph.legs c top).Pairwise fun b b' => ∃ x ∈ Ioo (0 : ℝ) 1, ∃ x' ∈ Ioo (0 : ℝ) 1, x < x' ∧
      D.strand b.1 (level b.2) = D.plaque c (x, level top) ∧
      D.strand b'.1 (level b'.2) = D.plaque c (x', level top) := by
  obtain ⟨xs, hsorted, hmem, hlegs⟩ := D.legs_attached c top
  rw [List.sortedLT_iff_pairwise] at hsorted
  obtain ⟨hlen, hget⟩ := List.forall₂_iff_get.1 hlegs
  rw [List.pairwise_iff_get]
  intro i j hij
  have hi : (i : ℕ) < xs.length := hlen ▸ i.2
  have hj : (j : ℕ) < xs.length := hlen ▸ j.2
  refine ⟨xs.get ⟨i, hi⟩, hmem _ (List.get_mem _ _), xs.get ⟨j, hj⟩, hmem _ (List.get_mem _ _),
    ?_, (hget i i.2 hi).1, (hget j j.2 hj).1⟩
  exact List.pairwise_iff_get.1 hsorted ⟨i, hi⟩ ⟨j, hj⟩ hij

/-- The order in which the ribbons attached to a base of a coupon are listed is forced by the
embedding: two ribbons attached at the parameters `x < x'` of the base are not listed in the
other order. -/
theorem legs_ne_swap (D : Diagram A B) (c : Fin D.graph.coupons) (top : Bool)
    (b b' : Fin D.graph.ribbons × Bool) {x x' : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hx' : x' ∈ Icc (0 : ℝ) 1) (hlt : x < x')
    (h : D.strand b.1 (level b.2) = D.plaque c (x, level top))
    (h' : D.strand b'.1 (level b'.2) = D.plaque c (x', level top)) :
    D.graph.legs c top ≠ [b', b] := by
  intro hl
  have hp := D.legs_pairwise_lt c top
  rw [hl, List.pairwise_cons] at hp
  obtain ⟨y, hy, y', hy', hlt', e, e'⟩ := hp.1 b (by simp)
  have h1 := (D.plaque_injective c c (x', level top) (y, level top) ⟨hx', level_mem_Icc top⟩
    ⟨Ioo_subset_Icc_self hy, level_mem_Icc top⟩ (h'.symm.trans e)).2
  have h2 := (D.plaque_injective c c (x, level top) (y', level top) ⟨hx, level_mem_Icc top⟩
    ⟨Ioo_subset_Icc_self hy', level_mem_Icc top⟩ (h.symm.trans e')).2
  have e1 : x' = y := congrArg Prod.fst h1
  have e2 : x = y' := congrArg Prod.fst h2
  linarith

/-- The front side of a ribbon continues the front side of the coupon to which it is attached:
if a coupon is a flat rectangle facing the viewer, then the framing of each ribbon attached to
it points towards the viewer at the attached base. -/
theorem leg_framing_fst_pos (D : Diagram A B) (c : Fin D.graph.coupons) (o : ℝ × ℝ × ℝ)
    (w h : ℝ) (hw : 0 < w) (hc : D.plaque c = flatPlaque o w h) (top : Bool)
    (b : Fin D.graph.ribbons × Bool) (hb : b ∈ D.graph.legs c top) :
    0 < (D.framing b.1 (level b.2)).1 := by
  obtain ⟨xs, -, -, hlegs⟩ := D.legs_attached c top
  obtain ⟨hlen, hget⟩ := List.forall₂_iff_get.1 hlegs
  obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hb
  have hleg := (hget i i.2 (hlen ▸ i.2)).2.2
  have hup := D.plaque_upward c (0, 0) ⟨by simp, by simp⟩
  rw [hc, fderiv_flatPlaque] at hup
  have hh : 0 < h := by simpa using hup
  rw [hc, fderiv_flatPlaque, fderiv_flatPlaque] at hleg
  simp only [det3, mul_one, mul_zero, sub_zero, zero_sub, zero_mul, add_zero] at hleg
  nlinarith [mul_pos hw hh]

/-- A ribbon fits smoothly to the coupon to which it is attached: at the attached base its core curve
is tangent to the coupon. -/
theorem leg_tangent (D : Diagram A B) (c : Fin D.graph.coupons) (top : Bool)
    (b : Fin D.graph.ribbons × Bool) (hb : b ∈ D.graph.legs c top) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1)
    (h : D.strand b.1 (level b.2) = D.plaque c (x, level top)) :
    deriv (D.strand b.1) (level b.2) ∈ range (fderiv ℝ (D.plaque c) (x, level top)) := by
  obtain ⟨xs, -, hmem, hlegs⟩ := D.legs_attached c top
  obtain ⟨hlen, hget⟩ := List.forall₂_iff_get.1 hlegs
  obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hb
  have hi : (i : ℕ) < xs.length := hlen ▸ i.2
  obtain ⟨hy, ⟨a, β, -, hv⟩, -⟩ := hget i i.2 hi
  have hxy : x = xs.get ⟨i, hi⟩ := congrArg Prod.fst
    (D.plaque_injective c c (x, level top) (xs.get ⟨i, hi⟩, level top) ⟨hx, level_mem_Icc top⟩
      ⟨Ioo_subset_Icc_self (hmem _ (List.get_mem _ _)), level_mem_Icc top⟩ (h.symm.trans hy)).2
  subst hxy
  have hsq : ∀ e : Bool, -outward e * -outward e = 1 := by
    rintro (_ | _) <;> simp [outward]
  refine ⟨-outward ((D.graph.legs c top).get i).2 • (a • (1, 0) + (β * outward top) • (0, 1)), ?_⟩
  rw [map_smul, map_add, map_smul, map_smul, ← hv, smul_smul, hsq, one_smul]

/-- The direction of a point of a boundary is `+` exactly when the ribbon that ends there points
upwards at it: at a point of the bottom, when the end is the first point of the ribbon along its
direction, and at a point of the top, when it is the last one. -/
theorem direction_eq (D : Diagram A B) (r : Fin D.graph.ribbons) (e top : Bool)
    (hfree : D.graph.IsFree (r, e)) (a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool)
    (ha : a ∈ (if top then B else A).pts)
    (h : D.strand r (level e) = (a.1.1, a.1.2, level top)) :
    a.2.2.2 = ((e == D.graph.dir r) == top) := by
  obtain ⟨top', a', ha', -, hdir, hv⟩ := D.free_end (r, e) hfree
  have h1 : (a.1.1, a.1.2, level top) = (a'.1.1, a'.1.2, level top') := h.symm.trans hv.1
  have h3 : top = top' := level_injective (congrArg (fun z => z.2.2) h1)
  subst h3
  have hpos : a.1 = a'.1 :=
    Prod.ext (congrArg (fun z => z.1) h1) (congrArg (fun z => z.2.1) h1)
  have h4 : a = a' := by
    cases top
    · exact A.position_injective a ha a' ha' hpos
    · exact B.position_injective a ha a' ha' hpos
  rw [h4, hdir]
  rfl

/-- A free base of a ribbon that ends at a point of a boundary carries the framing vector and
the colour of that point. -/
theorem framing_eq (D : Diagram A B) (r : Fin D.graph.ribbons) (e top : Bool)
    (hfree : D.graph.IsFree (r, e)) (a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool)
    (ha : a ∈ (if top then B else A).pts)
    (h : D.strand r (level e) = (a.1.1, a.1.2, level top)) :
    D.framing r (level e) = (a.2.1.1, a.2.1.2, 0) ∧ D.colouring.ribbon r = a.2.2.1 := by
  obtain ⟨top', a', ha', hcol, -, hv⟩ := D.free_end (r, e) hfree
  have h1 : (a.1.1, a.1.2, level top) = (a'.1.1, a'.1.2, level top') := h.symm.trans hv.1
  have h3 : top = top' := level_injective (congrArg (fun z => z.2.2) h1)
  subst h3
  have hpos : a.1 = a'.1 :=
    Prod.ext (congrArg (fun z => z.1) h1) (congrArg (fun z => z.2.1) h1)
  have h4 : a = a' := by
    cases top
    · exact A.position_injective a ha a' ha' hpos
    · exact B.position_injective a ha a' ha' hpos
  rw [h4]
  exact ⟨hv.2.1, hcol⟩

/-- A ribbon with both ends on one face of the cube, as in a cup or a cap, ends at two points of
opposite directions. -/
theorem direction_ne_of_same_face (D : Diagram A B) (r : Fin D.graph.ribbons) (top : Bool)
    (hfree : ∀ e, D.graph.IsFree (r, e)) (a a' : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool)
    (ha : a ∈ (if top then B else A).pts) (ha' : a' ∈ (if top then B else A).pts)
    (h : D.strand r 0 = (a.1.1, a.1.2, level top))
    (h' : D.strand r 1 = (a'.1.1, a'.1.2, level top)) : a.2.2.2 = !a'.2.2.2 := by
  rw [D.direction_eq r false top (hfree false) a ha h,
    D.direction_eq r true top (hfree true) a' ha' h']
  cases D.graph.dir r <;> cases top <;> rfl

/-- A ribbon from a point of the bottom to a point of the top gives both points one direction:
the direction of the ribbon if its bottom base is the end on the bottom face, and the opposite
direction if its top base is. -/
theorem direction_eq_of_through (D : Diagram A B) (r : Fin D.graph.ribbons) (e : Bool)
    (hfree : ∀ e, D.graph.IsFree (r, e)) (a a' : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool)
    (ha : a ∈ A.pts) (ha' : a' ∈ B.pts) (h : D.strand r (level e) = (a.1.1, a.1.2, 0))
    (h' : D.strand r (level !e) = (a'.1.1, a'.1.2, 1)) :
    a.2.2.2 = (e != D.graph.dir r) ∧ a'.2.2.2 = (e != D.graph.dir r) := by
  rw [D.direction_eq r e false (hfree e) a ha h, D.direction_eq r (!e) true (hfree _) a' ha' h']
  cases D.graph.dir r <;> cases e <;> exact ⟨rfl, rfl⟩

/-- Without coupons no diagram leads from the boundary without points to a boundary with two
points of the same direction: the ribbon that joins them would point upwards at both. -/
theorem coupons_ne_zero_of_empty_pair (D : Diagram A B)
    (a a' : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) (hA : A.pts = ∅) (hB : B.pts = {a, a'})
    (hdir : a.2.2.2 = a'.2.2.2) : D.graph.coupons ≠ 0 := by
  intro h0
  have haB : a ∈ B.pts := by rw [hB]; exact mem_insert _ _
  obtain ⟨⟨r, e⟩, hb, hbs⟩ := D.boundary_covered true a haB
  have hfree : ∀ e', D.graph.IsFree (r, e') := fun e' => ⟨hb.1, fun c => (h0 ▸ c).elim0⟩
  obtain ⟨top, a'', ha'', -, -, hv⟩ := D.free_end (r, !e) (hfree _)
  cases top
  · have : a'' ∈ (∅ : Set _) := hA ▸ ha''
    exact this
  · have hne : D.strand r (level e) ≠ D.strand r (level !e) := by
      intro h1
      rcases (D.strand_injective r r (level e) (level !e) (level_mem_Icc _) (level_mem_Icc _)
        h1).2 with h2 | h2
      · cases e <;> simp [level] at h2
      · rw [hb.1] at h2
        exact absurd h2.1 (by simp)
    have ha''B : a'' ∈ ({a, a'} : Set _) := hB ▸ ha''
    have h2 : a'' = a' := by
      rcases ha''B with h3 | h3
      · exfalso
        apply hne
        rw [hbs, hv.1, h3]
      · exact h3
    subst h2
    have haB' : a'' ∈ B.pts := ha''
    cases e
    · have := D.direction_ne_of_same_face r true hfree a a'' haB haB' hbs hv.1
      rw [hdir] at this
      cases h5 : a''.2.2.2 <;> simp [h5] at this
    · have := D.direction_ne_of_same_face r true hfree a'' a haB' haB hv.1 hbs
      rw [hdir] at this
      cases h5 : a''.2.2.2 <;> simp [h5] at this

/-- An annulus closes up, and only an annulus does: the two ends of a ribbon are the same point
exactly when the ribbon is an annulus. -/
theorem strand_zero_eq_one_iff (D : Diagram A B) (r : Fin D.graph.ribbons) :
    D.strand r 0 = D.strand r 1 ↔ D.graph.annular r = true := by
  constructor
  · intro h
    rcases (D.strand_injective r r 0 1 (by simp) (by simp) h).2 with h1 | h1
    · exact absurd h1 (by norm_num)
    · exact h1.1
  · intro h
    have := (D.annular_periodic r h).1 0
    rw [zero_add] at this
    exact this.symm

/-- An annulus has no free base and stays away from the faces of the cube: all its points lie in
the open cube, and its framing closes up as well. -/
theorem annular_mem_openCube (D : Diagram A B) (r : Fin D.graph.ribbons)
    (hr : D.graph.annular r = true) :
    (∀ e, ¬ D.graph.IsFree (r, e)) ∧ (∀ s ∈ Icc (0 : ℝ) 1, D.strand r s ∈ openCube) ∧
      D.framing r 0 = D.framing r 1 := by
  have hnot : ∀ e, ¬ D.graph.IsFree (r, e) := by
    intro e he
    rw [he.1] at hr
    exact absurd hr (by simp)
  refine ⟨hnot, fun s hs => D.strand_mem_openCube r s hs fun e he => absurd he (hnot e), ?_⟩
  have := (D.annular_periodic r hr).2 0
  rw [zero_add] at this
  exact this.symm

/-- A coupon with two ribbons on its bottom base: for a morphism `f : X ⊗ Y ⟶ 𝟙_ C` there is a
diagram from the two points `(1 / 2, 5 / 12)` of colour `X` and `(1 / 2, 7 / 12)` of colour `Y`
to the boundary without points, with one coupon coloured by `f`. The ribbon of colour `X` is
listed first on the bottom base of the coupon and is attached at the parameter `1 / 3` of that
base, to the left of the ribbon of colour `Y`, which is attached at `2 / 3`. -/
theorem exists_fork {X Y : C} (f : X ⊗ Y ⟶ 𝟙_ C) :
    ∃ (A B : Boundary C) (D : Diagram A B),
      A.pts = {((1 / 2, 5 / 12), (1, 0), X, true), ((1 / 2, 7 / 12), (1, 0), Y, true)} ∧
      B.pts = ∅ ∧ D.graph.ribbons = 2 ∧ D.graph.coupons = 1 ∧
      ∃ (c : Fin D.graph.coupons) (r r' : Fin D.graph.ribbons),
        D.graph.legs c false = [(r, true), (r', true)] ∧ D.graph.legs c true = [] ∧
        D.colouring.ribbon r = X ∧ D.colouring.ribbon r' = Y ∧
        D.strand r 0 = (1 / 2, 5 / 12, 0) ∧ D.strand r' 0 = (1 / 2, 7 / 12, 0) ∧
        D.strand r 1 = D.plaque c (1 / 3, 0) ∧ D.strand r' 1 = D.plaque c (2 / 3, 0) ∧
        Arrow.mk (D.colouring.coupon c) = Arrow.mk f := by
  refine ⟨forkBoundary X Y 1 one_ne_zero, ⟨∅, finite_empty, by simp, by simp, by simp⟩,
    fork f rfl, rfl, rfl, rfl, rfl, (0 : Fin 1), (0 : Fin 2), (1 : Fin 2), rfl, rfl, rfl, rfl,
    ?_, ?_, ?_, ?_, rfl⟩
  · show forkStrand 0 0 = _
    rw [forkStrand_apply]
    simp [forkY]
  · show forkStrand 1 0 = _
    rw [forkStrand_apply]
    simp [forkY]
  · show forkStrand 0 1 = forkPlaque (1 / 3, 0)
    rw [forkStrand_one]
    simp [forkX]
  · show forkStrand 1 1 = forkPlaque (2 / 3, 0)
    rw [forkStrand_one]
    simp [forkX]

/-- A cup: there is a diagram with one ribbon and no coupon from the boundary without points to
the two points `(1 / 2, 1 / 4)` and `(1 / 2, 3 / 4)` of one colour. The ribbon starts at the
first point and ends at the second, so for a ribbon of direction `-` the first point is
directed `+` and the second `-`. -/
theorem exists_cup (X : C) :
    ∃ (A B : Boundary C) (D : Diagram A B), A.pts = ∅ ∧
      B.pts = {((1 / 2, 1 / 4), (1, 0), X, true), ((1 / 2, 3 / 4), (1, 0), X, false)} ∧
      D.graph.ribbons = 1 ∧ D.graph.coupons = 0 ∧
      ∀ r, D.graph.dir r = false ∧ D.graph.annular r = false ∧ D.colouring.ribbon r = X ∧
        D.strand r 0 = (1 / 2, 1 / 4, 1) ∧ D.strand r 1 = (1 / 2, 3 / 4, 1) := by
  have hq : ((1 / 2 : ℝ), (1 / 4 : ℝ)) ∈ openSquare := by
    simp only [openSquare, mem_prod, mem_Ioo]
    norm_num
  have hq' : ((1 / 2 : ℝ), (3 / 4 : ℝ)) ∈ openSquare := by
    simp only [openSquare, mem_prod, mem_Ioo]
    norm_num
  let A : Boundary C := ⟨∅, finite_empty, by simp, by simp, by simp⟩
  let B : Boundary C :=
    { pts := {((1 / 2, 1 / 4), (1, 0), X, true), ((1 / 2, 3 / 4), (1, 0), X, false)}
      finite := by simp
      mem_openSquare := by
        rintro a (rfl | rfl)
        · exact hq
        · exact hq'
      framing_ne_zero := by
        rintro a (rfl | rfl) <;> simp
      position_injective := by
        rintro a (rfl | rfl) b (rfl | rfl) h
        · rfl
        · norm_num at h
        · norm_num at h
        · rfl }
  have hnear : (if true then B else A).pts = ⋃ i : Fin 1,
      {((((fun _ : Fin 1 => ((1 / 2 : ℝ), (1 / 2 : ℝ))) i).1,
          ((fun _ : Fin 1 => ((1 / 2 : ℝ), (1 / 2 : ℝ))) i).2 / 2),
          (((fun _ : Fin 1 => ((1 : ℝ), (0 : ℝ))) i).1,
          ((fun _ : Fin 1 => ((1 : ℝ), (0 : ℝ))) i).2 / 2), (fun _ : Fin 1 => X) i,
          (fun _ : Fin 1 => true) i == true),
        ((((fun _ : Fin 1 => ((1 / 2 : ℝ), (1 / 2 : ℝ))) i).1,
          (1 + ((fun _ : Fin 1 => ((1 / 2 : ℝ), (1 / 2 : ℝ))) i).2) / 2),
          (((fun _ : Fin 1 => ((1 : ℝ), (0 : ℝ))) i).1,
          ((fun _ : Fin 1 => ((1 : ℝ), (0 : ℝ))) i).2 / 2), (fun _ : Fin 1 => X) i,
          !(fun _ : Fin 1 => true) i == true)} := by
    show ({((1 / 2, 1 / 4), (1, 0), X, true), ((1 / 2, 3 / 4), (1, 0), X, false)} : Set _) = _
    rw [iUnion_const]
    norm_num
  refine ⟨A, B, arcsDiagram true (c := 0) le_rfl (fun _ : Fin 1 => (1 / 2, 1 / 2))
    (fun _ => (1, 0)) (fun _ => half_mem_openSquare) (fun _ => by simp) (fun _ => by norm_num)
    (fun i j _ => Subsingleton.elim i j) (fun _ => X) (fun _ => true) A B rfl hnear, rfl, rfl,
    rfl, rfl, fun r => ⟨rfl, rfl, rfl, ?_, ?_⟩⟩
  · show arc true 0 (1 / 2, 1 / 2) 0 = _
    rw [arc_start]
    norm_num [level]
  · show arc true 0 (1 / 2, 1 / 2) 1 = _
    rw [arc_finish]
    norm_num [level]

/-- An annulus: between two boundaries without points there is a diagram with one ribbon, which
is an annulus of a given colour and direction, and no coupon. The ribbon runs once around the
circle of radius `1 / 4` about the centre of the plane of first coordinate `1 / 2`, back to its
first point, framed towards the viewer. -/
theorem loop_spec (hA : A.pts = ∅) (hB : B.pts = ∅) (X : C) (ε : Bool) :
    (loop hA hB X ε).graph.ribbons = 1 ∧ (loop hA hB X ε).graph.coupons = 0 ∧
      ∀ r, (loop hA hB X ε).graph.annular r = true ∧ (loop hA hB X ε).graph.dir r = ε ∧
        (loop hA hB X ε).colouring.ribbon r = X ∧
        (loop hA hB X ε).strand r 0 = (1 / 2, 3 / 4, 1 / 2) ∧
        (loop hA hB X ε).strand r (1 / 4) = (1 / 2, 1 / 2, 3 / 4) ∧
        (loop hA hB X ε).strand r (1 / 2) = (1 / 2, 1 / 4, 1 / 2) ∧
        (loop hA hB X ε).strand r 1 = (1 / 2, 3 / 4, 1 / 2) ∧
        ∀ s, (loop hA hB X ε).framing r s = (1, 0, 0) := by
  refine ⟨rfl, rfl, fun r => ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_, fun s => rfl⟩⟩
  · show loopStrand 0 = _
    simp only [loopStrand, mul_zero, Real.cos_zero, Real.sin_zero]
    norm_num
  · show loopStrand (1 / 4) = _
    have e : 2 * Real.pi * (1 / 4) = Real.pi / 2 := by ring
    simp only [loopStrand, e, Real.cos_pi_div_two, Real.sin_pi_div_two]
    norm_num
  · show loopStrand (1 / 2) = _
    have e : 2 * Real.pi * (1 / 2) = Real.pi := by ring
    simp only [loopStrand, e, Real.cos_pi, Real.sin_pi]
    norm_num
  · show loopStrand 1 = _
    simp only [loopStrand, mul_one, Real.cos_two_pi, Real.sin_two_pi]
    norm_num

/-- A twist: there is a diagram with one ribbon and no coupon from the point `(1 / 2, 1 / 2)`
of a given colour and direction to itself whose ribbon runs straight up while its framing makes
one full turn: the framing is the horizontal unit vector at an angle that grows from `0` on the
bottom face to `2π` on the top face. -/
theorem exists_twist (X : C) (ε : Bool) :
    ∃ (A : Boundary C) (D : Diagram A A), A.pts = {((1 / 2, 1 / 2), (1, 0), X, ε)} ∧
      D.graph.ribbons = 1 ∧ D.graph.coupons = 0 ∧
      ∃ θ : ℝ → ℝ, Continuous θ ∧ Monotone θ ∧ θ 0 = 0 ∧ θ 1 = 2 * Real.pi ∧
        ∀ r, D.graph.dir r = ε ∧ D.colouring.ribbon r = X ∧
          ∀ s, D.strand r s = (1 / 2, 1 / 2, s) ∧
            D.framing r s = (Real.cos (θ s), Real.sin (θ s), 0) := by
  refine ⟨_, fullTwist X ε, rfl, rfl, rfl, twistAngle, contDiff_twistAngle.continuous,
    fun s t h => ?_, ?_, ?_, fun r => ⟨rfl, rfl, fun s => ⟨?_, rfl⟩⟩⟩
  · exact mul_le_mul_of_nonneg_left (monotone_smoothStep (by norm_num) h)
      (by positivity)
  · show 2 * Real.pi * smoothStep (4 / 9) (5 / 9) 0 = 0
    rw [smoothStep_of_le (by norm_num) (by norm_num), mul_zero]
  · show 2 * Real.pi * smoothStep (4 / 9) (5 / 9) 1 = 2 * Real.pi
    rw [smoothStep_of_ge (by norm_num) (by norm_num), mul_one]
  · show vsegment (1 / 2, 1 / 2) 0 1 s = _
    simp [vsegment]

/-- A crossing: for the points `a = (1 / 2, 1 / 4)` and `b = (1 / 2, 3 / 4)` there is a diagram
with two ribbons and no coupon from `a` of colour `X` and `b` of colour `Y` to `a` of colour
`Y` and `b` of colour `X`. The ribbon of colour `X` runs from `a` to `b`, so the two ribbons
exchange their places, and half-way up it passes in front of the ribbon of colour `Y`: both are
at the second coordinate `1 / 2` there, at the first coordinates `3 / 4` and `1 / 4`. -/
theorem exists_crossing (X Y : C) (a b : ℝ × ℝ) (ha : a = (1 / 2, 1 / 4))
    (hb : b = (1 / 2, 3 / 4)) :
    ∃ (A B : Boundary C) (D : Diagram A B),
      A.pts = {(a, (1, 0), X, true), (b, (1, 0), Y, true)} ∧
      B.pts = {(a, (1, 0), Y, true), (b, (1, 0), X, true)} ∧
      D.graph.ribbons = 2 ∧ D.graph.coupons = 0 ∧
      ∃ r r' : Fin D.graph.ribbons, D.colouring.ribbon r = X ∧ D.colouring.ribbon r' = Y ∧
        D.strand r 0 = (a.1, a.2, 0) ∧ D.strand r 1 = (b.1, b.2, 1) ∧
        D.strand r (1 / 2) = (3 / 4, 1 / 2, 1 / 2) ∧
        D.strand r' (1 / 2) = (1 / 4, 1 / 2, 1 / 2) := by
  subst ha hb
  -- `σ` moves a point across, `β` pushes it out of the way while it moves
  set σ : ℝ → ℝ := smoothStep (1 / 3) (2 / 3) with hσ
  set β : ℝ → ℝ := fun t => smoothStep (1 / 9) (2 / 9) t - smoothStep (7 / 9) (8 / 9) t with hβ
  have σ_le : ∀ {t : ℝ}, t ≤ 1 / 3 → σ t = 0 := fun h => smoothStep_of_le (by norm_num) h
  have σ_ge : ∀ {t : ℝ}, 2 / 3 ≤ t → σ t = 1 := fun h => smoothStep_of_ge (by norm_num) h
  have σ_half : σ (1 / 2) = 1 / 2 := by
    have h := smoothStep_midpoint (a := 1 / 3) (b := 2 / 3) (by norm_num)
    norm_num at h
    exact h
  have β_le : ∀ {t : ℝ}, t ≤ 1 / 9 → β t = 0 := fun {t} h => by
    show smoothStep (1 / 9) (2 / 9) t - smoothStep (7 / 9) (8 / 9) t = 0
    rw [smoothStep_of_le (by norm_num) h, smoothStep_of_le (by norm_num) (by linarith), sub_zero]
  have β_ge : ∀ {t : ℝ}, 8 / 9 ≤ t → β t = 0 := fun {t} h => by
    show smoothStep (1 / 9) (2 / 9) t - smoothStep (7 / 9) (8 / 9) t = 0
    rw [smoothStep_of_ge (by norm_num) h, smoothStep_of_ge (by norm_num) (by linarith), sub_self]
  have β_mid : ∀ {t : ℝ}, 2 / 9 ≤ t → t ≤ 7 / 9 → β t = 1 := fun {t} h h' => by
    show smoothStep (1 / 9) (2 / 9) t - smoothStep (7 / 9) (8 / 9) t = 1
    rw [smoothStep_of_ge (by norm_num) h, smoothStep_of_le (by norm_num) h', sub_zero]
  have β_mem : ∀ t, -1 ≤ β t ∧ β t ≤ 1 := fun t =>
    ⟨by have := smoothStep_nonneg (1 / 9) (2 / 9) t; have := smoothStep_le_one (7 / 9) (8 / 9) t
        show -1 ≤ smoothStep (1 / 9) (2 / 9) t - smoothStep (7 / 9) (8 / 9) t
        linarith,
      by have := smoothStep_le_one (1 / 9) (2 / 9) t; have := smoothStep_nonneg (7 / 9) (8 / 9) t
         show smoothStep (1 / 9) (2 / 9) t - smoothStep (7 / 9) (8 / 9) t ≤ 1
         linarith⟩
  have σ_mem : ∀ t, 0 ≤ σ t ∧ σ t ≤ 1 := fun t =>
    ⟨smoothStep_nonneg _ _ t, smoothStep_le_one _ _ t⟩
  have σ_cd : ContDiff ℝ ∞ σ := contDiff_smoothStep _ _
  have β_cd : ContDiff ℝ ∞ β := (contDiff_smoothStep _ _).sub (contDiff_smoothStep _ _)
  let W : MovingPoints (Fin 2) C :=
    { pos := fun i t => if i = 0 then (1 / 2 + β t / 4, 1 / 4 + σ t / 2)
        else (1 / 2 - β t / 4, 3 / 4 - σ t / 2)
      frame := fun _ _ => (1, 0)
      colour := ![X, Y]
      dir := fun _ => true
      pos_contDiff := fun i => by
        by_cases h : i = 0
        · simp only [h, if_true]
          exact (contDiff_const.add (β_cd.div_const 4)).prodMk
            (contDiff_const.add (σ_cd.div_const 2))
        · simp only [h, if_false]
          exact (contDiff_const.sub (β_cd.div_const 4)).prodMk
            (contDiff_const.sub (σ_cd.div_const 2))
      frame_contDiff := fun _ => contDiff_const
      pos_mem := fun i t => by
        have h1 := β_mem t
        have h2 := σ_mem t
        by_cases h : i = 0
        · simp only [h, if_true, openSquare, mem_prod, mem_Ioo]
          refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
        · simp only [h, if_false, openSquare, mem_prod, mem_Ioo]
          refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
      frame_ne_zero := fun _ _ => by simp
      pos_injective := by
        have key : ∀ t, ((1 / 2 + β t / 4, 1 / 4 + σ t / 2) : ℝ × ℝ) ≠
            (1 / 2 - β t / 4, 3 / 4 - σ t / 2) := by
          intro t h
          have hx : β t = 0 := by
            have := congrArg Prod.fst h
            simp only at this
            linarith
          have hy : σ t = 1 / 2 := by
            have := congrArg Prod.snd h
            simp only at this
            linarith
          rcases le_or_gt t (1 / 3) with h1 | h1
          · rw [σ_le h1] at hy
            norm_num at hy
          · rcases le_or_gt (2 / 3) t with h2 | h2
            · rw [σ_ge h2] at hy
              norm_num at hy
            · rw [β_mid (by linarith) (by linarith)] at hx
              norm_num at hx
        intro i j t h
        by_cases hi : i = 0 <;> by_cases hj : j = 0
        · rw [hi, hj]
        · simp only [hi, hj, if_true, if_false] at h
          exact absurd h (key t)
        · simp only [hi, hj, if_true, if_false] at h
          exact absurd h.symm (key t)
        · have e : ∀ k : Fin 2, k ≠ 0 → k = 1 := by decide
          rw [e i hi, e j hj]
      const_near := ⟨1 / 9, by norm_num, fun i t => by
        refine ⟨fun h => ⟨?_, rfl⟩, fun h => ⟨?_, rfl⟩⟩
        · show (if i = 0 then ((1 / 2 + β t / 4, 1 / 4 + σ t / 2) : ℝ × ℝ)
              else (1 / 2 - β t / 4, 3 / 4 - σ t / 2)) =
            if i = 0 then (1 / 2 + β 0 / 4, 1 / 4 + σ 0 / 2) else (1 / 2 - β 0 / 4, 3 / 4 - σ 0 / 2)
          rw [β_le h, σ_le (by linarith), β_le (by norm_num), σ_le (by norm_num)]
        · show (if i = 0 then ((1 / 2 + β t / 4, 1 / 4 + σ t / 2) : ℝ × ℝ)
              else (1 / 2 - β t / 4, 3 / 4 - σ t / 2)) =
            if i = 0 then (1 / 2 + β 1 / 4, 1 / 4 + σ 1 / 2) else (1 / 2 - β 1 / 4, 3 / 4 - σ 1 / 2)
          rw [β_ge (by linarith), σ_ge (by linarith), β_ge (by norm_num), σ_ge (by norm_num)]⟩ }
  have p00 : W.pos 0 0 = (1 / 2, 1 / 4) := by
    show ((1 / 2 + β 0 / 4, 1 / 4 + σ 0 / 2) : ℝ × ℝ) = _
    rw [β_le (by norm_num), σ_le (by norm_num)]
    norm_num
  have p10 : W.pos 1 0 = (1 / 2, 3 / 4) := by
    show ((1 / 2 - β 0 / 4, 3 / 4 - σ 0 / 2) : ℝ × ℝ) = _
    rw [β_le (by norm_num), σ_le (by norm_num)]
    norm_num
  have p0h : W.pos 0 (1 / 2) = (3 / 4, 1 / 2) := by
    show ((1 / 2 + β (1 / 2) / 4, 1 / 4 + σ (1 / 2) / 2) : ℝ × ℝ) = _
    rw [β_mid (by norm_num) (by norm_num), σ_half]
    norm_num
  have p1h : W.pos 1 (1 / 2) = (1 / 4, 1 / 2) := by
    show ((1 / 2 - β (1 / 2) / 4, 3 / 4 - σ (1 / 2) / 2) : ℝ × ℝ) = _
    rw [β_mid (by norm_num) (by norm_num), σ_half]
    norm_num
  have p01 : W.pos 0 1 = (1 / 2, 3 / 4) := by
    show ((1 / 2 + β 1 / 4, 1 / 4 + σ 1 / 2) : ℝ × ℝ) = _
    rw [β_ge (by norm_num), σ_ge (by norm_num)]
    norm_num
  have p11 : W.pos 1 1 = (1 / 2, 1 / 4) := by
    show ((1 / 2 - β 1 / 4, 3 / 4 - σ 1 / 2) : ℝ × ℝ) = _
    rw [β_ge (by norm_num), σ_ge (by norm_num)]
    norm_num
  have hr : ∀ t, (range fun i => (W.pos i t, W.frame i t, W.colour i, W.dir i)) =
      {(W.pos 0 t, ((1 : ℝ), (0 : ℝ)), X, true), (W.pos 1 t, ((1 : ℝ), (0 : ℝ)), Y, true)} := by
    intro t
    ext z
    simp only [mem_range, Fin.exists_fin_two, mem_insert_iff, mem_singleton_iff]
    exact or_congr eq_comm eq_comm
  refine ⟨W.boundary 0, W.boundary 1, W.diagram, ?_, ?_, rfl, rfl, (0 : Fin 2), (1 : Fin 2),
    rfl, rfl, ?_, ?_, ?_, ?_⟩
  · show (range fun i => (W.pos i 0, W.frame i 0, W.colour i, W.dir i)) = _
    rw [hr, p00, p10]
  · show (range fun i => (W.pos i 1, W.frame i 1, W.colour i, W.dir i)) = _
    rw [hr, p01, p11, pair_comm]
  · show ((W.pos 0 0).1, (W.pos 0 0).2, (0 : ℝ)) = _
    rw [p00]
  · show ((W.pos 0 1).1, (W.pos 0 1).2, (1 : ℝ)) = _
    rw [p01]
  · show ((W.pos 0 (1 / 2)).1, (W.pos 0 (1 / 2)).2, (1 / 2 : ℝ)) = _
    rw [p0h]
  · show ((W.pos 1 (1 / 2)).1, (W.pos 1 (1 / 2)).2, (1 / 2 : ℝ)) = _
    rw [p1h]

/-- Stacking: a diagram from `A` to `B` and a diagram from `B` to `E` give a diagram from `A`
to `E`, whose ribbons and coupons are those of the first diagram, retracted to the lower half
of the cube, and those of the second, retracted to the upper half. -/
theorem exists_stack {E : Boundary C} (F : Diagram A B) (G : Diagram B E) :
    ∃ H : Diagram A E,
      H.figure.1 = (F.figure.map fun p => (p.1, p.2.1, p.2.2 / 2)).1 ∪
        (G.figure.map fun p => (p.1, p.2.1, (1 + p.2.2) / 2)).1 ∧
      H.figure.2 = (F.figure.map fun p => (p.1, p.2.1, p.2.2 / 2)).2 ∪
        (G.figure.map fun p => (p.1, p.2.1, (1 + p.2.2) / 2)).2 := by
  obtain ⟨H, hH⟩ := F.exists_isStack G
  have e0 : squeeze false = fun p : ℝ × ℝ × ℝ => (p.1, p.2.1, p.2.2 / 2) := by
    funext p
    simp [squeeze, level]
  have e1 : squeeze true = fun p : ℝ × ℝ × ℝ => (p.1, p.2.1, (1 + p.2.2) / 2) := by
    funext p
    simp [squeeze, level]
  rw [Diagram.IsStack, e0, e1] at hH
  exact ⟨H, hH⟩

/-- Over a surface. The diagrams over the square are the case of the open square of the plane
of the diagrams over an open subset of an oriented surface, `RibbonGraphB.SurfaceDiagram`:
there is a bijection between the two that keeps the graph, the points, with `(x, y, t)` read as
the point `(x, y)` of the plane at the height `t`, and the figure: the ribbons with their
tangent directions, framing directions and colours, and the coupons with their colours. -/
theorem exists_equiv_surfaceDiagram (A B : Boundary C) :
    ∃ e : Diagram A B ≃ SurfaceDiagram openSquareOpens A.toSurface B.toSurface,
      ∀ D : Diagram A B, (e D).graph = D.graph ∧
        (e D).support = (fun p : ℝ × ℝ × ℝ => (((p.1, p.2.1), p.2.2) : (ℝ × ℝ) × ℝ)) '' D.support ∧
        (e D).figure = D.figure.toSurface :=
  ⟨Diagram.surfaceEquiv, fun D => ⟨rfl, D.support_toSurface, D.figure_toSurface⟩⟩

/-- Over an annulus. The round annular ribbon about the centre of the square is a diagram over
the open annulus between the circles of radii `1 / 8` and `3 / 8` about that centre, a surface
that is not the square: its one ribbon, an annulus, runs once around the surface, along the
circle of radius `1 / 4` at the height `1 / 2`. -/
theorem exists_surfaceDiagram_annulus (X : C) (d : Bool) :
    ∃ (D : Diagram (Boundary.empty : Boundary C) Boundary.empty)
      (h : ∀ p ∈ D.toSurface.support, p.1 ∈ annulusOpens),
      (D.toSurface.restrict annulusOpens h).graph.ribbons = 1 ∧
      (∀ r, (D.toSurface.restrict annulusOpens h).graph.annular r = true) ∧
      (D.toSurface.restrict annulusOpens h).support = range fun s : ℝ =>
        (((1 / 2 + 1 / 4 * Real.cos (2 * Real.pi * s),
          1 / 2 + 1 / 4 * Real.sin (2 * Real.pi * s)), 1 / 2) : (ℝ × ℝ) × ℝ) := by
  have hsupp : (roundAnnulus X d).toSurface.support = range fun s : ℝ =>
      (((1 / 2 + 1 / 4 * Real.cos (2 * Real.pi * s),
        1 / 2 + 1 / 4 * Real.sin (2 * Real.pi * s)), 1 / 2) : (ℝ × ℝ) × ℝ) := by
    rw [support_toSurface, roundAnnulus_support, ← range_comp]
    rfl
  refine ⟨roundAnnulus X d, ?_, rfl, fun r => rfl, hsupp⟩
  intro p hp
  rw [hsupp] at hp
  obtain ⟨s, rfl⟩ := hp
  have h1 := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
  have e : (1 / 2 + 1 / 4 * Real.cos (2 * Real.pi * s) - 1 / 2) ^ 2 +
      (1 / 2 + 1 / 4 * Real.sin (2 * Real.pi * s) - 1 / 2) ^ 2 = 1 / 16 := by
    linear_combination (1 / 16 : ℝ) * h1
  show _ < _ ∧ _ < _
  rw [e]
  norm_num

/-- Embeddings of surfaces. A diagram over the square is carried by an orientation-preserving
embedding `f` of the open square into an oriented surface to a diagram over that surface, as in
the functor that an embedding of surfaces induces: its points are the points `(f (x, y), t)`
for the points `(x, y, t)` of the given diagram, its figure is the image of the given one, and
its bottom and top are the images of the bottom and top. The map `f` is a smooth map of the
plane, injective on the open square, with a differential of positive determinant there. -/
theorem exists_surfaceDiagram_of_embedding {M : Type*} [TopologicalSpace M]
    [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] (D : Diagram A B)
    (f : ℝ × ℝ → M) (U : Opens M) (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ f)
    (hU : ∀ p ∈ openSquare, f p ∈ U) (hinj : InjOn f openSquare)
    (hd : ∀ p ∈ openSquare, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p))
    (hdet : ∀ p ∈ openSquare,
      0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det) :
    ∃ S : SurfaceDiagram U (A.mapSurface 𝓘(ℝ, ℝ × ℝ) f U hU hinj hd)
        (B.mapSurface 𝓘(ℝ, ℝ × ℝ) f U hU hinj hd),
      S.graph = D.graph ∧
        S.support = (fun p : ℝ × ℝ × ℝ => (f (p.1, p.2.1), p.2.2)) '' D.support ∧
        S.figure = D.figure.toSurface.map f := by
  have key : ∀ A' B' : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C,
      A.toSurface.map f U hU hinj hd = A' → B.toSurface.map f U hU hinj hd = B' →
      ∃ S : SurfaceDiagram U A' B', S.graph = D.graph ∧
        S.support = (fun p : ℝ × ℝ × ℝ => (f (p.1, p.2.1), p.2.2)) '' D.support ∧
        S.figure = D.figure.toSurface.map f := by
    rintro _ _ rfl rfl
    refine ⟨D.toSurface.map f U hf hU hinj hdet, rfl, ?_, ?_⟩
    · exact (SurfaceDiagram.support_map D.toSurface f U hf hU hinj hdet).trans
        (by rw [support_toSurface, image_image])
    · exact (SurfaceDiagram.figure_map D.toSurface f U hf hU hinj hdet).trans
        (by rw [figure_toSurface])
  exact key _ _ (A.toSurface_map f U hU hinj hd) (B.toSurface_map f U hU hinj hd)

/-- The figure records the direction of a ribbon and the front side of its band: some diagram
has a ribbon of direction `false` whose figure holds, at its first point, the reversed velocity
with the framing vector, also when that is moved along the velocity, and holds neither the
velocity nor the reversed framing vector there. -/
theorem exists_figure_direction_front (X : C) :
    ∃ (A B : Boundary C) (D : Diagram A B) (r : Fin D.graph.ribbons),
      D.graph.dir r = false ∧ D.colouring.ribbon r = X ∧
      (D.strand r 0, -deriv (D.strand r) 0, D.framing r 0, X) ∈ D.figure.1 ∧
      (D.strand r 0, -deriv (D.strand r) 0, D.framing r 0 + deriv (D.strand r) 0, X) ∈
        D.figure.1 ∧
      (D.strand r 0, deriv (D.strand r) 0, D.framing r 0, X) ∉ D.figure.1 ∧
      (D.strand r 0, -deriv (D.strand r) 0, -D.framing r 0, X) ∉ D.figure.1 :=
  exists_loop_figure X

/-- A ribbon attached to the bottom base of a coupon comes from outside the coupon: some diagram
of a morphism has a ribbon that arrives at that base straight from below, the base being
horizontal. -/
theorem exists_straight_leg {X Y : C} (f : X ⟶ Y) :
    ∃ (A B : Boundary C) (D : Diagram A B) (c : Fin D.graph.coupons) (r : Fin D.graph.ribbons),
      Arrow.mk (D.colouring.coupon c) = Arrow.mk f ∧ D.graph.legs c false = [(r, true)] ∧
      deriv (D.strand r) 1 = (0, 0, 1 / 3) ∧
      ∀ x : ℝ, (fderiv ℝ (D.plaque c) (x, 0) (1, 0)).2.2 = 0 := by
  refine ⟨_, _, elementary f, (0 : Fin 1), (0 : Fin 2), rfl, rfl, ?_, fun x => ?_⟩
  · show deriv (legStrand 0) 1 = _
    have h : HasDerivAt (fun s : ℝ => ((1 / 2 : ℝ), (1 / 2 : ℝ), 1 / 3 * s))
        ((0 : ℝ), (0 : ℝ), (1 / 3 : ℝ)) 1 :=
      (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk
        (by simpa using (hasDerivAt_id (1 : ℝ)).const_mul (1 / 3 : ℝ)))
    rw [funext legStrand_zero_apply, h.deriv]
  · show (fderiv ℝ midPlaque (x, 0) (1, 0)).2.2 = 0
    rw [midPlaque, fderiv_flatPlaque]
    simp

/-- The core of a ribbon is smooth: no ribbon of a diagram runs along the closed curve over a
round circle whose first coordinate is moved by a multiple of `sin θ |sin θ|`, `θ = 2πs`, which is
only once continuously differentiable. -/
theorem strand_ne_of_class_C1 (D : Diagram A B) (r : Fin D.graph.ribbons) :
    D.strand r ≠ fun s =>
      (1 / 2 + 1 / 4 * (Real.sin (2 * Real.pi * s) * |Real.sin (2 * Real.pi * s)|),
        1 / 2 + 1 / 4 * Real.cos (2 * Real.pi * s), 1 / 2 + 1 / 4 * Real.sin (2 * Real.pi * s)) :=
  fun h => not_contDiff_roughLoop ((show D.strand r = roughLoop from h) ▸ D.strand_contDiff r)

/-- The framing of a ribbon is smooth: the vectors `(1 + sin θ |sin θ| / 2, 0, 0)`, `θ = 2πs`,
frame no ribbon of a diagram, although they are once continuously differentiable and never
tangent to the round circle of the plane of first coordinate `1 / 2`. -/
theorem framing_ne_of_class_C1 (D : Diagram A B) (r : Fin D.graph.ribbons) :
    D.framing r ≠ fun s =>
      (1 + 1 / 2 * (Real.sin (2 * Real.pi * s) * |Real.sin (2 * Real.pi * s)|), 0, 0) :=
  fun h => not_contDiff_roughLoopFraming
    ((show D.framing r = roughLoopFraming from h) ▸ D.framing_contDiff r)

/-- A ribbon moves and is framed at its bases as well: no ribbon of a diagram runs up the middle
of the cube at the height `3 s² - 2 s³`, which is at rest at both ends. -/
theorem strand_ne_of_resting_ends (D : Diagram A B) (r : Fin D.graph.ribbons) :
    D.strand r ≠ fun s => (1 / 2, 1 / 2, 3 * s ^ 2 - 2 * s ^ 3) := by
  intro h
  have hd : HasDerivAt (fun s : ℝ => ((1 / 2 : ℝ), (1 / 2 : ℝ), 3 * s ^ 2 - 2 * s ^ 3)) 0 0 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk
      (by
        simpa using ((hasDerivAt_pow 2 (0 : ℝ)).const_mul 3).fun_sub
          ((hasDerivAt_pow 3 (0 : ℝ)).const_mul 2)))
  have h0 := (D.framing_independent r 0 (left_mem_Icc.2 zero_le_one)).ne_zero 0
  rw [h] at h0
  exact h0 hd.deriv

/-- A coupon is smooth: no coupon of a diagram is the square
`(1 / 2 + t |t| / 4, 1 / 4 + x / 2, 1 / 4 + y / 2)`, `t = x - 1 / 2`, which is immersed and only
once continuously differentiable. -/
theorem plaque_ne_of_class_C1 (D : Diagram A B) (c : Fin D.graph.coupons) :
    D.plaque c ≠ fun q => (1 / 2 + 1 / 4 * ((q.1 - 1 / 2) * |q.1 - 1 / 2|),
      1 / 4 + 1 / 2 * q.1, 1 / 4 + 1 / 2 * q.2) :=
  fun h => not_contDiff_roughPlaque
    ((show D.plaque c = roughPlaque from h) ▸ D.plaque_contDiff c)

/-- A coupon is immersed along its sides as well: no coupon of a diagram is the square
`(1 / 2, 1 / 4 + (3 x² - 2 x³) / 2, 1 / 3 + y / 3)`, whose derivative in `x` vanishes on both
sides. -/
theorem plaque_ne_of_creased_sides (D : Diagram A B) (c : Fin D.graph.coupons) :
    D.plaque c ≠ fun q =>
      (1 / 2, 1 / 4 + 1 / 2 * (3 * q.1 ^ 2 - 2 * q.1 ^ 3), 1 / 3 + 1 / 3 * q.2) := by
  intro h
  have h1 := fderiv_creasedPlaque_side
  have hinj := D.plaque_immersion c (0, 0)
    ⟨left_mem_Icc.2 zero_le_one, left_mem_Icc.2 zero_le_one⟩
  rw [show D.plaque c = creasedPlaque from h] at hinj
  exact one_ne_zero (congrArg Prod.fst (hinj (h1.trans (map_zero _).symm)) : (1 : ℝ) = 0)

/-- A coupon is a square embedded with its boundary: its two lower corners are different points, so
it is not a rolled up band whose sides are glued. -/
theorem plaque_corners_ne (D : Diagram A B) (c : Fin D.graph.coupons) :
    D.plaque c (0, 0) ≠ D.plaque c (1, 0) := by
  intro h
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have := (D.plaque_injective c c (0, 0) (1, 0) ⟨h0, h0⟩ ⟨right_mem_Icc.2 zero_le_one, h0⟩ h).2
  exact zero_ne_one (congrArg Prod.fst this : (0 : ℝ) = 1)

end Diagram

end RibbonGraphB
