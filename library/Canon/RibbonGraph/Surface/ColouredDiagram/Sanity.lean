import Canon.RibbonGraph.Surface.ColouredDiagram
import Canon.Lemmas.RibbonGraph.Surface.Bordered
import Canon.Lemmas.RibbonGraph.Surface.Diagram
import Canon.Lemmas.RibbonGraph.Surface.Empty
import Canon.Lemmas.RibbonGraph.StructureDiagrams
import Canon.Lemmas.RibbonGraph.CrossingStrands
import Canon.Lemmas.RibbonGraph.Diagrams
import Canon.Lemmas.RibbonGraph.SlopedCoupon
import Mathlib.Algebra.Category.FGModuleCat.Basic

/-!
# Tests for the coloured ribbon diagrams of a surface

* A coloured ribbon diagram of a surface is a diagram between two boundaries,
  `RibbonGraphB.DiagramIn`, given together with the two boundaries; for a surface without
  boundary, taken whole, it is a `RibbonGraphB.SurfaceDiagram` with its two boundaries.
* The bottom and the top are the parts of the diagram at the heights `0` and `1`: their points
  are the free bases at these heights, with the framing vectors, colours and directions of the
  ribbons. The embedded graph determines them.
* The free bases are the only points at the heights `0` and `1`; all else lies over the surface
  at heights strictly in between, and the top base of a coupon lies higher than its bottom base.
* The graph is embedded: different ribbons are disjoint, and so are different coupons.
* The coupons are oriented upwards: along every line of a coupon from its bottom base to its
  top base the height grows at a positive rate. Over the open square of the plane a leaning
  rectangle is a coupon exactly when its sides rise, so an upright rectangle and one that leans
  back or forward are coupons, a level rectangle and one turned upside down are not. The front
  side of a coupon is turned up exactly when the projection of the coupon to the surface
  preserves orientation; in the square this is the case for the rectangle that leans back.
* Examples: over every surface the diagram without ribbons and coupons and the vertical ribbon
  over a framed point, also over a point of the edge of the closed square; over the open square
  of the plane a coupon with one ribbon on each base and the crossing of two families of ribbons.
* The crossing of two ribbons, ribbon by ribbon, with the ribbon that passes over the other,
  and for the colours `ℚ` and `ℚ²` in the finite-dimensional vector spaces over `ℚ`.
* Non-examples: over the empty surface there is no other diagram than the empty one, and
  without coupons no diagram has one point at the bottom and none at the top.
-/

namespace RibbonGraphB

namespace ColouredRibbonDiagram

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] {S : Set M}

/-! ### The diagrams between two boundaries -/

/-- The coloured ribbon diagrams of a surface are the diagrams in it from one boundary to
another, `RibbonGraphB.DiagramIn`, each taken with its two boundaries. -/
theorem exists_equiv_sigma (S : Set M) (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] :
    ∃ e : ColouredRibbonDiagram S C ≃ (Σ A B : BoundaryIn S C, DiagramIn A B),
      ∀ D, e D = ⟨D.bottom, D.top, D.diagram⟩ :=
  ⟨⟨fun D => ⟨D.bottom, D.top, D.diagram⟩, fun x => ⟨x.1, x.2.1, x.2.2⟩, fun _ => rfl,
    fun _ => rfl⟩, fun _ => rfl⟩

/-- For a surface without boundary, taken whole, the coloured ribbon diagrams are the diagrams
over it, `RibbonGraphB.SurfaceDiagram`, each taken with its two boundaries. -/
theorem exists_equiv_univ (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] :
    ∃ e : ColouredRibbonDiagram (univ : Set M) C ≃
        (Σ A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (⊤ : Opens M) C, SurfaceDiagram ⊤ A B),
      ∀ D, e D = ⟨D.bottom.1, D.top.1, D.diagram.1⟩ :=
  ⟨⟨fun D => ⟨D.bottom.1, D.top.1, D.diagram.1⟩,
    fun x => ⟨⟨x.1, fun _ _ => mem_univ _⟩, ⟨x.2.1, fun _ _ => mem_univ _⟩,
      ⟨x.2.2, fun _ _ => ⟨mem_univ _, mem_univ _⟩⟩⟩, fun _ => rfl, fun _ => rfl⟩, fun _ => rfl⟩

/-! ### The bottom and the top -/

/-- The points of the bottom (`top = false`) and of the top (`top = true`) of a diagram are read
off the embedded graph: they are the points over which a free base of a ribbon lies at the
height `0`, respectively `1`, framed by the framing vector of the ribbon at that base, which is
horizontal, coloured by the colour of the ribbon, and directed by `+` exactly when the ribbon
points upwards there. -/
theorem mem_face_iff (D : ColouredRibbonDiagram S C) (top : Bool)
    (a : TangentBundle 𝓘(ℝ, ℝ × ℝ) M × C × Bool) :
    a ∈ (if top then D.top.1 else D.bottom.1).pts ↔
      ∃ b : Fin D.diagram.1.graph.ribbons × Bool, D.diagram.1.graph.IsFree b ∧
        D.diagram.1.strand b.1 (level b.2) = (a.1.proj, level top) ∧
        D.diagram.1.framing b.1 (level b.2) = ((a.1.snd : ℝ × ℝ).1, (a.1.snd : ℝ × ℝ).2, 0) ∧
        D.diagram.1.colouring.ribbon b.1 = a.2.1 ∧ a.2.2 = D.diagram.1.graph.upward b top := by
  constructor
  · intro ha
    obtain ⟨b, hb, hbs⟩ := D.diagram.1.boundary_covered top a ha
    obtain ⟨top', a', ha', hcol, hdir, hv⟩ := D.diagram.1.free_end b hb
    have h1 : ((a.1.proj, level top) : M × ℝ) = (a'.1.proj, level top') := hbs.symm.trans hv.1
    have h3 : top = top' := level_injective (congrArg Prod.snd h1)
    subst h3
    have h4 : a = a' := by
      cases top
      · exact D.bottom.1.position_injective a ha a' ha' (congrArg Prod.fst h1)
      · exact D.top.1.position_injective a ha a' ha' (congrArg Prod.fst h1)
    subst h4
    exact ⟨b, hb, hbs, hv.2.1, hcol, hdir⟩
  · rintro ⟨b, hb, hbs, hfr, hcol, hdir⟩
    obtain ⟨top', a', ha', hcol', hdir', hv⟩ := D.diagram.1.free_end b hb
    have h1 : ((a.1.proj, level top) : M × ℝ) = (a'.1.proj, level top') := hbs.symm.trans hv.1
    have h3 : top = top' := level_injective (congrArg Prod.snd h1)
    subst h3
    have h4 : a = a' := by
      obtain ⟨⟨p, w⟩, X, ε⟩ := a
      obtain ⟨⟨p', w'⟩, X', ε'⟩ := a'
      have hp : p = p' := congrArg Prod.fst h1
      subst hp
      have hw : ((w : ℝ × ℝ).1, (w : ℝ × ℝ).2, (0 : ℝ)) = ((w' : ℝ × ℝ).1, (w' : ℝ × ℝ).2, 0) :=
        hfr.symm.trans hv.2.1
      have hw' : (w : ℝ × ℝ) = w' :=
        Prod.ext (congrArg (fun z : ℝ × ℝ × ℝ => z.1) hw)
          (congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) hw)
      subst hw'
      have hX : X = X' := hcol.symm.trans hcol'
      subst hX
      have hε : ε = ε' := hdir.trans hdir'.symm
      subst hε
      rfl
    rw [h4]
    exact ha'

/-- The points of the surface over which a diagram has a point at the height `0` or `1` are the
positions of the points of its bottom, respectively of its top. -/
theorem image_proj_face (D : ColouredRibbonDiagram S C) (top : Bool) :
    (fun a => a.1.proj) '' (if top then D.top.1 else D.bottom.1).pts =
      {p : M | (p, level top) ∈ D.support} := by
  ext p
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨b, -, hbs⟩ := D.diagram.1.boundary_covered top a ha
    exact Or.inl (mem_iUnion.2 ⟨b.1, level b.2, level_mem_Icc _, hbs⟩)
  · rintro (h | h)
    · obtain ⟨r, s, hs, hsp⟩ :
          ∃ r, ∃ s ∈ Icc (0 : ℝ) 1, D.diagram.1.strand r s = (p, level top) := by
        simpa using h
      by_cases hfree : ∀ e, D.diagram.1.graph.IsFree (r, e) → s ≠ level e
      · have hc := D.diagram.1.strand_mem r s hs hfree
        rw [hsp] at hc
        have h3 : level top ∈ Ioo (0 : ℝ) 1 := hc.2
        cases top <;> simp [level] at h3
      · push Not at hfree
        obtain ⟨e, he, rfl⟩ := hfree
        obtain ⟨top', a, ha, -, -, hv⟩ := D.diagram.1.free_end (r, e) he
        have h1 : ((p, level top) : M × ℝ) = (a.1.proj, level top') := hsp.symm.trans hv.1
        have h3 : top = top' := level_injective (congrArg Prod.snd h1)
        subst h3
        exact ⟨a, ha, (congrArg Prod.fst h1).symm⟩
    · obtain ⟨c, q, hq, hqp⟩ :
          ∃ c, ∃ q ∈ unitSquare, D.diagram.1.plaque c q = (p, level top) := by
        simpa using h
      have hc := D.diagram.1.plaque_mem c q hq
      rw [hqp] at hc
      have h3 : level top ∈ Ioo (0 : ℝ) 1 := hc.2
      cases top <;> simp [level] at h3

/-- The bottom of a diagram is its part at the height `0`: the points of the surface over which
the diagram has a point at the height `0` are the positions of the points of the bottom. -/
theorem image_proj_bottom (D : ColouredRibbonDiagram S C) :
    (fun a => a.1.proj) '' D.bottom.1.pts = {p : M | (p, (0 : ℝ)) ∈ D.support} :=
  D.image_proj_face false

/-- The top of a diagram is its part at the height `1`: the points of the surface over which
the diagram has a point at the height `1` are the positions of the points of the top. -/
theorem image_proj_top (D : ColouredRibbonDiagram S C) :
    (fun a => a.1.proj) '' D.top.1.pts = {p : M | (p, (1 : ℝ)) ∈ D.support} :=
  D.image_proj_face true

/-- The embedded graph determines the bottom and the top: two diagrams of a surface with the
same graph, the same ribbons with the same framings and the same colours of the ribbons have
the same bottom and the same top. -/
theorem bottom_top_eq_of_graph_eq (D D' : ColouredRibbonDiagram S C)
    (hg : D.diagram.1.graph = D'.diagram.1.graph)
    (h : ∀ (r : Fin D.diagram.1.graph.ribbons) (r' : Fin D'.diagram.1.graph.ribbons),
      r.1 = r'.1 → D.diagram.1.strand r = D'.diagram.1.strand r' ∧
        D.diagram.1.framing r = D'.diagram.1.framing r' ∧
        D.diagram.1.colouring.ribbon r = D'.diagram.1.colouring.ribbon r') :
    D.bottom = D'.bottom ∧ D.top = D'.top := by
  have key : ∀ (top : Bool) a, a ∈ (if top then D.top.1 else D.bottom.1).pts ↔
      a ∈ (if top then D'.top.1 else D'.bottom.1).pts := by
    intro top a
    rw [D.mem_face_iff top a, D'.mem_face_iff top a]
    obtain ⟨A, B, T, hT⟩ := D
    obtain ⟨A', B', T', hT'⟩ := D'
    obtain ⟨g, col, str, fr, pl⟩ := T
    obtain ⟨g', col', str', fr', pl'⟩ := T'
    have hg' : g = g' := hg
    subst hg'
    constructor
    · rintro ⟨b, hb, h1, h2, h3, h4⟩
      obtain ⟨e1, e2, e3⟩ := h b.1 b.1 rfl
      exact ⟨b, hb, by rw [← h1]; exact (congrFun e1 _).symm,
        by rw [← h2]; exact (congrFun e2 _).symm, by rw [← h3]; exact e3.symm, h4⟩
    · rintro ⟨b, hb, h1, h2, h3, h4⟩
      obtain ⟨e1, e2, e3⟩ := h b.1 b.1 rfl
      exact ⟨b, hb, by rw [← h1]; exact congrFun e1 _, by rw [← h2]; exact congrFun e2 _,
        by rw [← h3]; exact e3, h4⟩
  exact ⟨Subtype.ext (SurfaceBoundary.ext_pts (Set.ext fun a => key false a)),
    Subtype.ext (SurfaceBoundary.ext_pts (Set.ext fun a => key true a))⟩

/-! ### Heights -/

/-- A diagram lies over its surface, at heights between `0` and `1`. -/
theorem mem_of_mem_support (D : ColouredRibbonDiagram S C) (p : M × ℝ)
    (hp : p ∈ D.support) : p.1 ∈ S ∧ p.2 ∈ Icc (0 : ℝ) 1 := by
  refine ⟨(D.diagram.2 hp).1, ?_⟩
  rcases hp with h | h
  · obtain ⟨r, s, hs, rfl⟩ : ∃ r, ∃ s ∈ Icc (0 : ℝ) 1, D.diagram.1.strand r s = p := by
      simpa using h
    by_cases hfree : ∀ e, D.diagram.1.graph.IsFree (r, e) → s ≠ level e
    · exact Ioo_subset_Icc_self (D.diagram.1.strand_mem r s hs hfree).2
    · push Not at hfree
      obtain ⟨e, he, rfl⟩ := hfree
      obtain ⟨top, a, -, -, -, hv⟩ := D.diagram.1.free_end (r, e) he
      rw [hv.1]
      exact level_mem_Icc top
  · obtain ⟨c, q, hq, rfl⟩ : ∃ c, ∃ q ∈ unitSquare, D.diagram.1.plaque c q = p := by
      simpa using h
    exact Ioo_subset_Icc_self (D.diagram.1.plaque_mem c q hq).2

/-- The free bases of the ribbons are the only points of a ribbon at the heights `0` and `1`: a
point of a ribbon lies at a height strictly between `0` and `1` exactly when it is not a free
base, and a free base lies at the height `0` or at the height `1`. -/
theorem strand_snd_mem_Ioo_iff (D : ColouredRibbonDiagram S C) (r : Fin D.diagram.1.graph.ribbons)
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    ((D.diagram.1.strand r s).2 ∈ Ioo (0 : ℝ) 1 ↔
        ∀ e, D.diagram.1.graph.IsFree (r, e) → s ≠ level e) ∧
      ∀ e, D.diagram.1.graph.IsFree (r, e) →
        (D.diagram.1.strand r (level e)).2 = 0 ∨ (D.diagram.1.strand r (level e)).2 = 1 := by
  have hfree : ∀ e, D.diagram.1.graph.IsFree (r, e) →
      (D.diagram.1.strand r (level e)).2 = 0 ∨ (D.diagram.1.strand r (level e)).2 = 1 := by
    intro e he
    obtain ⟨top, a, -, -, -, hv⟩ := D.diagram.1.free_end (r, e) he
    rw [hv.1]
    cases top
    · exact Or.inl rfl
    · exact Or.inr rfl
  refine ⟨⟨fun h e he hse => ?_, fun h => (D.diagram.1.strand_mem r s hs h).2⟩, hfree⟩
  subst hse
  rcases hfree e he with h0 | h1
  · rw [h0] at h
    exact lt_irrefl _ h.1
  · rw [h1] at h
    exact lt_irrefl _ h.2

/-- The coupons lie at heights strictly between `0` and `1`, and every coupon faces upwards: on
each line of the square across the two bases, the point of the top base is higher than the
point of the bottom base. -/
theorem plaque_snd_lt (D : ColouredRibbonDiagram S C) (c : Fin D.diagram.1.graph.coupons) (x : ℝ)
    (hx : x ∈ Icc (0 : ℝ) 1) :
    0 < (D.diagram.1.plaque c (x, 0)).2 ∧
      (D.diagram.1.plaque c (x, 0)).2 < (D.diagram.1.plaque c (x, 1)).2 ∧
      (D.diagram.1.plaque c (x, 1)).2 < 1 := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨(D.diagram.1.plaque_mem c (x, 0) ⟨hx, h0⟩).2.1, ?_,
    (D.diagram.1.plaque_mem c (x, 1) ⟨hx, h1⟩).2.2⟩
  have hg : ContDiff ℝ ∞ fun q : ℝ × ℝ => (D.diagram.1.plaque c q).2 :=
    (D.diagram.1.plaque_contMDiff c).2
  have hd : ∀ y : ℝ, HasDerivAt (fun y : ℝ => (D.diagram.1.plaque c (x, y)).2)
      (fderiv ℝ (fun q : ℝ × ℝ => (D.diagram.1.plaque c q).2) (x, y) (0, 1)) y := by
    intro y
    have e1 : HasFDerivAt (fun q : ℝ × ℝ => (D.diagram.1.plaque c q).2)
        (fderiv ℝ (fun q : ℝ × ℝ => (D.diagram.1.plaque c q).2) (x, y)) (x, y) :=
      (hg.differentiable (by simp) (x, y)).hasFDerivAt
    have e2 : HasDerivAt (fun y : ℝ => ((x, y) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) y :=
      (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
    exact e1.comp_hasDerivAt y e2
  have hmono : StrictMonoOn (fun y : ℝ => (D.diagram.1.plaque c (x, y)).2) (Icc (0 : ℝ) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
      (fun y _ => (hd y).continuousAt.continuousWithinAt) fun y hy => ?_
    rw [(hd y).deriv]
    exact D.diagram.1.plaque_upward c (x, y) ⟨hx, interior_subset hy⟩
  exact hmono h0 h1 zero_lt_one

/-- The graph is embedded: different coupons are disjoint, and so are different ribbons. -/
theorem disjoint_pieces (D : ColouredRibbonDiagram S C) :
    (Pairwise fun c c' => Disjoint (D.diagram.1.plaque c '' unitSquare)
        (D.diagram.1.plaque c' '' unitSquare)) ∧
      Pairwise fun r r' => Disjoint (D.diagram.1.strand r '' Icc 0 1)
        (D.diagram.1.strand r' '' Icc 0 1) := by
  refine ⟨fun c c' h => disjoint_left.2 ?_, fun r r' h => disjoint_left.2 ?_⟩
  · rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', e⟩
    exact h (D.diagram.1.plaque_injective c c' q q' hq hq' e.symm).1
  · rintro _ ⟨s, hs, rfl⟩ ⟨s', hs', e⟩
    exact h (D.diagram.1.strand_injective r r' s s' hs hs' e.symm).1

/-! ### The coupons are oriented upwards -/

/-- Every coupon is oriented upwards, all along: on each line of the square from the bottom
base to the top base the height grows, and it grows at a positive rate, also at the two bases.
The projection of such a line to the interval of the heights preserves the direction. -/
theorem plaque_snd_strictMonoOn (D : ColouredRibbonDiagram S C)
    (c : Fin D.diagram.1.graph.coupons) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    StrictMonoOn (fun y : ℝ => (D.diagram.1.plaque c (x, y)).2) (Icc (0 : ℝ) 1) ∧
      ∀ y ∈ Icc (0 : ℝ) 1, 0 < deriv (fun y : ℝ => (D.diagram.1.plaque c (x, y)).2) y := by
  have hg : ContDiff ℝ ∞ fun q : ℝ × ℝ => (D.diagram.1.plaque c q).2 :=
    (D.diagram.1.plaque_contMDiff c).2
  have hd : ∀ y : ℝ, HasDerivAt (fun y : ℝ => (D.diagram.1.plaque c (x, y)).2)
      (fderiv ℝ (fun q : ℝ × ℝ => (D.diagram.1.plaque c q).2) (x, y) (0, 1)) y := fun y =>
    ((hg.differentiable (by simp) (x, y)).hasFDerivAt).comp_hasDerivAt y
      ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))
  have hpos : ∀ y ∈ Icc (0 : ℝ) 1,
      0 < deriv (fun y : ℝ => (D.diagram.1.plaque c (x, y)).2) y := by
    intro y hy
    rw [(hd y).deriv]
    exact D.diagram.1.plaque_upward c (x, y) ⟨hx, hy⟩
  exact ⟨strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    (fun y _ => (hd y).continuousAt.continuousWithinAt) fun y hy =>
      hpos y (interior_subset hy), hpos⟩

/-- Which leaning rectangles are coupons. Over the open square of the plane, take the rectangle
whose bottom base runs along the first coordinate and whose sides advance by `a / 4` in the
second coordinate while they rise by `b / 4`. It is a coupon of a coloured ribbon diagram
exactly when `b > 0`, that is, when it rises from its bottom base to its top base: the upright
rectangle `(a, b) = (0, 1)` is a coupon, and so are the rectangle `(1, 1)`, which leans back,
and the rectangle `(-1, 1)`, which leans forward; the level rectangle `(1, 0)` and the upright
rectangle turned upside down, `(0, -1)`, are not. -/
theorem exists_coupon_slope_iff (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    (∃ (D : ColouredRibbonDiagram (openSquareOpens : Set (ℝ × ℝ)) C) (c : Fin D.diagram.1.graph.coupons),
      ∀ q : ℝ × ℝ, D.diagram.1.plaque c q =
        ((3 / 8 + 1 / 4 * q.1, 1 / 2 + a / 4 * q.2), 1 / 2 + b / 4 * q.2)) ↔ 0 < b := by
  constructor
  · rintro ⟨D, c, h⟩
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hlt := (D.plaque_snd_strictMonoOn c 0 h0).1 h0 h1 zero_lt_one
    simp only [h] at hlt
    linarith
  · intro hb0
    exact ⟨⟨_, _, (Diagram.sloped (A := Boundary.empty) (B := Boundary.empty) rfl rfl a b ha hb0
      (le_of_abs_le hb) (𝟙 _)).toSurface.toIn subset_rfl⟩, (0 : Fin 1), fun _ => rfl⟩

/-- The side to which a coupon faces, read off its projection to the surface. At a point of a
coupon, the determinant of the two partial derivatives of the coupon and the upward vertical
vector is the Jacobian determinant of the projection of the coupon to the surface, read in the
charts. -/
theorem det3_up_eq_det (D : ColouredRibbonDiagram S C) (c : Fin D.diagram.1.graph.coupons)
    (q : ℝ × ℝ) :
    det3 (spaceDeriv (D.diagram.1.plaque c) q (1, 0)) (spaceDeriv (D.diagram.1.plaque c) q (0, 1))
        (0, 0, 1) =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun y => (D.diagram.1.plaque c y).1) q :
        ℝ × ℝ →L[ℝ] ℝ × ℝ).det := by
  refine Eq.trans ?_ (det_plane _).symm
  simp only [det3, spaceDeriv, mul_one, mul_zero, sub_zero, add_zero]
  exact sub_right_inj.2 (mul_comm _ _)

/-- A coupon faces up exactly when its projection to the surface preserves orientation. At a
point of a coupon, the upward vertical vector is on the front side of the coupon, the side from
which the two partial derivatives of the coupon and that vector are seen as a right-handed
basis, if and only if the differential of the projection of the coupon to the surface, read in
the charts, has positive determinant there. -/
theorem front_up_iff (D : ColouredRibbonDiagram S C) (c : Fin D.diagram.1.graph.coupons)
    (q : ℝ × ℝ) :
    0 < det3 (spaceDeriv (D.diagram.1.plaque c) q (1, 0))
        (spaceDeriv (D.diagram.1.plaque c) q (0, 1)) (0, 0, 1) ↔
      0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun y => (D.diagram.1.plaque c y).1) q :
        ℝ × ℝ →L[ℝ] ℝ × ℝ).det := by
  rw [D.det3_up_eq_det c q]

/-- In the square, a leaning coupon faces up exactly when its projection to the square
preserves orientation. For a diagram over the open square of the plane with the coupon of
`exists_coupon_slope_iff`, the projection of the coupon to the square is
`(x, y) ↦ (3 / 8 + x / 4, 1 / 2 + a y / 4)`. Its Jacobian determinant is `a / 16` at every
point, and so is the determinant of the two partial derivatives of the coupon and the upward
vertical vector: the coupon that leans back, `a > 0`, has its front side turned up and its
projection preserves orientation; the coupon that leans forward, `a < 0`, has its front side
turned down and its projection reverses orientation; the upright coupon, `a = 0`, is seen from
above as a segment. All three are oriented upwards. -/
theorem slope_front_up (D : ColouredRibbonDiagram (openSquareOpens : Set (ℝ × ℝ)) C)
    (c : Fin D.diagram.1.graph.coupons) (a b : ℝ)
    (h : ∀ q : ℝ × ℝ, D.diagram.1.plaque c q =
      ((3 / 8 + 1 / 4 * q.1, 1 / 2 + a / 4 * q.2), 1 / 2 + b / 4 * q.2)) (q : ℝ × ℝ) :
    det3 (spaceDeriv (D.diagram.1.plaque c) q (1, 0)) (spaceDeriv (D.diagram.1.plaque c) q (0, 1))
        (0, 0, 1) = a / 16 ∧
      (fderiv ℝ (fun y => (D.diagram.1.plaque c y).1) q).det = a / 16 := by
  have e : D.diagram.1.plaque c = fun y : ℝ × ℝ =>
      ((((slopePlaque a b y).1, (slopePlaque a b y).2.1), (slopePlaque a b y).2.2) :
        (ℝ × ℝ) × ℝ) := funext h
  have hd : DifferentiableAt ℝ (slopePlaque a b) q :=
    (contDiff_slopePlaque a b).differentiable (by simp) q
  have h3 : det3 (spaceDeriv (D.diagram.1.plaque c) q (1, 0))
      (spaceDeriv (D.diagram.1.plaque c) q (0, 1)) (0, 0, 1) = a / 16 := by
    rw [e, spaceDeriv_plane hd, spaceDeriv_plane hd, fderiv_slopePlaque, fderiv_slopePlaque]
    simp only [det3]
    ring
  have h4 := D.det3_up_eq_det c q
  rw [h3, mfderiv_eq_fderiv] at h4
  exact ⟨h3, h4.symm⟩

/-- Either side of a coupon may be turned up: over the open square of the plane there are
coupons whose projection to the square preserves orientation, coupons whose projection reverses
it, and coupons seen from above as a segment. All of them rise from their bottom base to their
top base. -/
theorem exists_coupon_each_front (a : ℝ) (ha : |a| ≤ 1) :
    ∃ (D : ColouredRibbonDiagram (openSquareOpens : Set (ℝ × ℝ)) C) (c : Fin D.diagram.1.graph.coupons),
      ∀ q : ℝ × ℝ, (fderiv ℝ (fun y => (D.diagram.1.plaque c y).1) q).det = a / 16 := by
  obtain ⟨D, c, h⟩ := (exists_coupon_slope_iff (C := C) a 1 ha (by simp)).2 one_pos
  exact ⟨D, c, fun q => (slope_front_up D c a 1 h q).2⟩

/-! ### Examples -/

/-- Over every surface, also the empty one, there is the diagram without ribbons and coupons.
It has no point, and its bottom and its top have no point. -/
theorem exists_empty (S : Set M) (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] :
    ∃ D : ColouredRibbonDiagram S C, D.diagram.1.graph.ribbons = 0 ∧
      D.diagram.1.graph.coupons = 0 ∧ D.support = ∅ ∧ D.bottom.1.pts = ∅ ∧ D.top.1.pts = ∅ :=
  ⟨⟨⟨SurfaceBoundary.empty ⊤ C, fun _ ha => absurd ha (notMem_empty _)⟩,
    ⟨SurfaceBoundary.empty ⊤ C, fun _ ha => absurd ha (notMem_empty _)⟩,
    ⟨SurfaceDiagram.empty ⊤, (SurfaceDiagram.support_empty ⊤).subset.trans (empty_subset _)⟩⟩,
    rfl, rfl, SurfaceDiagram.support_empty ⊤, rfl, rfl⟩

/-- Over every point of every surface, on its boundary or not, the vertical ribbon over a framed,
coloured, directed point is a diagram whose bottom and top both consist of that point: it has
one ribbon and no coupon, the ribbon runs straight up over the point with the framing and the
colour of the point, and it has the direction `+` exactly when the point has. -/
theorem exists_vertical (ξ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M) (hξ : ξ.proj ∈ S) (hv : ξ.snd ≠ 0)
    (X : C) (ε : Bool) :
    ∃ D : ColouredRibbonDiagram S C, D.bottom.1.pts = {(ξ, X, ε)} ∧
      D.top.1.pts = {(ξ, X, ε)} ∧
      D.diagram.1.graph.ribbons = 1 ∧ D.diagram.1.graph.coupons = 0 ∧
      ∀ r, D.diagram.1.graph.dir r = ε ∧ D.diagram.1.colouring.ribbon r = X ∧
        ∀ s, D.diagram.1.strand r s = (ξ.proj, s) ∧
          D.diagram.1.framing r s = ((ξ.snd : ℝ × ℝ).1, (ξ.snd : ℝ × ℝ).2, 0) := by
  have hA : ∀ a ∈ (SurfaceBoundary.single (⊤ : Opens M) ξ trivial hv X ε).pts, a.1.proj ∈ S := by
    intro a ha
    cases (mem_singleton_iff.1 ha)
    exact hξ
  refine ⟨⟨⟨_, hA⟩, ⟨_, hA⟩, ⟨SurfaceDiagram.vertical ⊤ ξ trivial hv X ε, ?_⟩⟩, rfl, rfl, rfl,
    rfl, fun _ => ⟨rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩⟩
  rintro p (hp | hp)
  · obtain ⟨r, s, -, rfl⟩ := mem_iUnion.1 hp
    exact ⟨hξ, trivial⟩
  · obtain ⟨c, -⟩ := mem_iUnion.1 hp
    exact c.elim0

/-- A diagram of the closed square may lie over its boundary: over the point `(0, 1 / 2)` of the
left edge, which is not in the interior of the square, there is a diagram with that point at
the bottom and at the top. -/
theorem exists_vertical_edge (X : C) :
    ((0 : ℝ), (1 / 2 : ℝ)) ∉ interior (Icc (0 : ℝ × ℝ) 1) ∧
      ∃ D : ColouredRibbonDiagram (Icc (0 : ℝ × ℝ) 1) C,
        (fun a => a.1.proj) '' D.bottom.1.pts = {((0 : ℝ), (1 / 2 : ℝ))} ∧
          (fun a => a.1.proj) '' D.top.1.pts = {((0 : ℝ), (1 / 2 : ℝ))} := by
  refine ⟨fun h => ?_, ?_⟩
  · have e : Icc (0 : ℝ × ℝ) 1 = Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := (Icc_prod_Icc _ _ _ _).symm
    rw [e, interior_prod_eq, interior_Icc] at h
    exact lt_irrefl _ h.1.1
  · obtain ⟨D, hb, ht, -⟩ := exists_vertical (S := Icc (0 : ℝ × ℝ) 1)
      (⟨((0 : ℝ), (1 / 2 : ℝ)), ((1 : ℝ), (0 : ℝ))⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))
      ⟨⟨le_rfl, by norm_num⟩, ⟨zero_le_one, by norm_num⟩⟩
      (fun e => one_ne_zero (congrArg Prod.fst e : (1 : ℝ) = 0)) X true
    exact ⟨D, by rw [hb, image_singleton], by rw [ht, image_singleton]⟩

/-- A coupon over the open square of the plane: for a morphism `f : X ⟶ Y` there is a diagram
with one coupon coloured by `f` and two ribbons, whose bottom is the centre of the square with
the colour `X` and whose top is the centre of the square with the colour `Y`, both framed by
the first coordinate direction and directed by `+`. -/
theorem exists_coupon {X Y : C} (f : X ⟶ Y) :
    ∃ D : ColouredRibbonDiagram (openSquareOpens : Set (ℝ × ℝ)) C,
      D.bottom.1.pts = {((⟨(1 / 2, 1 / 2), ((1 : ℝ), (0 : ℝ))⟩ :
        TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)), X, true)} ∧
      D.top.1.pts = {((⟨(1 / 2, 1 / 2), ((1 : ℝ), (0 : ℝ))⟩ :
        TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)), Y, true)} ∧
      D.diagram.1.graph.ribbons = 2 ∧ D.diagram.1.graph.coupons = 1 ∧
      ∀ c, Arrow.mk (D.diagram.1.colouring.coupon c) = Arrow.mk f :=
  ⟨⟨_, _, (Diagram.elementary f).toSurface.toIn subset_rfl⟩, image_singleton, image_singleton, rfl, rfl, fun _ => rfl⟩

/-- A crossing over the open square of the plane: for two boundaries `A` and `B` of the square
there is a diagram from `A` beside `B` to `B` beside `A` whose figure is that of the braiding,
in which the ribbons from `A` cross over the ribbons from `B`. -/
theorem exists_crossing (A B : Boundary C) :
    ∃ D : ColouredRibbonDiagram (openSquareOpens : Set (ℝ × ℝ)) C, D.bottom = (A.tensor B).toSurface.toIn subset_rfl ∧
      D.top = (B.tensor A).toSurface.toIn subset_rfl ∧
      D.diagram.1.figure = (Boundary.braidFigure A B).toSurface := by
  obtain ⟨E, hE⟩ := exists_diagram_braiding A B
  exact ⟨⟨_, _, E.toSurface.toIn subset_rfl⟩, rfl, rfl, by rw [← hE]; exact E.figure_toSurface⟩

/-- A crossing, ribbon by ribbon: over the open square of the plane, for two colours `X` and
`Y`, there is a diagram of two ribbons without coupons, of the colours `X` and `Y`, that
exchange their places. Each ribbon is at the height `s` at the parameter `s`. At the bottom
the ribbon of colour `X` is over `(1 / 2, 1 / 4)` and the ribbon of colour `Y` over
`(1 / 2, 3 / 4)`, at the top it is the other way round, and all four points are framed by the
first coordinate direction and directed by `+`. Wherever the two ribbons are over the same
second coordinate the ribbon of colour `X` has the larger first coordinate: seen from large
first coordinate, the ribbon of colour `X` passes over the ribbon of colour `Y`. -/
theorem exists_crossing_over (X Y : C) :
    ∃ (D : ColouredRibbonDiagram (openSquareOpens : Set (ℝ × ℝ)) C) (r r' : Fin D.diagram.1.graph.ribbons),
      D.diagram.1.graph.ribbons = 2 ∧ D.diagram.1.graph.coupons = 0 ∧
      D.diagram.1.colouring.ribbon r = X ∧ D.diagram.1.colouring.ribbon r' = Y ∧
      (∀ s : ℝ, (D.diagram.1.strand r s).2 = s ∧ (D.diagram.1.strand r' s).2 = s) ∧
      D.bottom.1.pts = {((⟨(1 / 2, 1 / 4), ((1 : ℝ), (0 : ℝ))⟩ :
          TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)), X, true),
        ((⟨(1 / 2, 3 / 4), ((1 : ℝ), (0 : ℝ))⟩ :
          TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)), Y, true)} ∧
      D.top.1.pts = {((⟨(1 / 2, 3 / 4), ((1 : ℝ), (0 : ℝ))⟩ :
          TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)), X, true),
        ((⟨(1 / 2, 1 / 4), ((1 : ℝ), (0 : ℝ))⟩ :
          TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)), Y, true)} ∧
      ∀ s : ℝ, (D.diagram.1.strand r s).1.2 = (D.diagram.1.strand r' s).1.2 →
        (D.diagram.1.strand r' s).1.1 < (D.diagram.1.strand r s).1.1 := by
  have h0 : crossPos 1 0 = (1 / 2, 1 / 4) := by
    rw [crossPos_of_le 1 (by norm_num)]
    norm_num
  have h0' : crossPos (-1) 0 = (1 / 2, 3 / 4) := by
    rw [crossPos_of_le (-1) (by norm_num)]
    norm_num
  have h1 : crossPos 1 1 = (1 / 2, 3 / 4) := by
    rw [crossPos_of_ge 1 (by norm_num)]
    norm_num
  have h1' : crossPos (-1) 1 = (1 / 2, 1 / 4) := by
    rw [crossPos_of_ge (-1) (by norm_num)]
    norm_num
  have key : ∀ t : ℝ, ((crossPoints X Y).boundary t).toSurface.pts =
      {((⟨crossPos 1 t, ((1 : ℝ), (0 : ℝ))⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)), X, true),
        ((⟨crossPos (-1) t, ((1 : ℝ), (0 : ℝ))⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)), Y,
          true)} := by
    intro t
    ext a
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨_, ⟨(0 : Fin 2), rfl⟩, rfl⟩
      · exact ⟨_, ⟨(1 : Fin 2), rfl⟩, rfl⟩
  refine ⟨⟨_, _, (crossPoints X Y).diagram.toSurface.toIn subset_rfl⟩, (0 : Fin 2), (1 : Fin 2), rfl, rfl, rfl,
    rfl, fun s => ⟨rfl, rfl⟩, ?_, ?_, fun s hs => ?_⟩
  · exact (key 0).trans (by rw [h0, h0'])
  · exact (key 1).trans (by rw [h1, h1'])
  · have hs' : s = 1 / 2 := eq_half_of_crossPos_snd_eq hs
    show (crossPos (-1) s).1 < (crossPos 1 s).1
    rw [hs', crossPos_half, crossPos_half]
    norm_num

/-- The crossing of a ribbon coloured by the line `ℚ` over a ribbon coloured by the plane `ℚ²`,
in the finite-dimensional vector spaces over `ℚ`: a diagram over the open square of the plane
with two ribbons and no coupon. At the bottom the ribbon coloured by `ℚ` is over
`(1 / 2, 1 / 4)` and the ribbon coloured by `ℚ²` over `(1 / 2, 3 / 4)`, at the top it is the
other way round, and where the two ribbons cross, the ribbon coloured by `ℚ` passes over the
ribbon coloured by `ℚ²`. -/
theorem exists_crossing_rat :
    ∃ (D : ColouredRibbonDiagram (openSquareOpens : Set (ℝ × ℝ)) (FGModuleCat ℚ))
      (r r' : Fin D.diagram.1.graph.ribbons),
      D.diagram.1.graph.ribbons = 2 ∧ D.diagram.1.graph.coupons = 0 ∧
      D.diagram.1.colouring.ribbon r = FGModuleCat.of ℚ ℚ ∧
      D.diagram.1.colouring.ribbon r' = FGModuleCat.of ℚ (ℚ × ℚ) ∧
      D.bottom.1.pts = {((⟨(1 / 2, 1 / 4), ((1 : ℝ), (0 : ℝ))⟩ :
          TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)), FGModuleCat.of ℚ ℚ, true),
        ((⟨(1 / 2, 3 / 4), ((1 : ℝ), (0 : ℝ))⟩ :
          TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)), FGModuleCat.of ℚ (ℚ × ℚ), true)} ∧
      D.top.1.pts = {((⟨(1 / 2, 3 / 4), ((1 : ℝ), (0 : ℝ))⟩ :
          TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)), FGModuleCat.of ℚ ℚ, true),
        ((⟨(1 / 2, 1 / 4), ((1 : ℝ), (0 : ℝ))⟩ :
          TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)), FGModuleCat.of ℚ (ℚ × ℚ), true)} ∧
      ∀ s : ℝ, (D.diagram.1.strand r s).1.2 = (D.diagram.1.strand r' s).1.2 →
        (D.diagram.1.strand r' s).1.1 < (D.diagram.1.strand r s).1.1 := by
  obtain ⟨D, r, r', h1, h2, h3, h4, -, h6, h7, h8⟩ :=
    exists_crossing_over (FGModuleCat.of ℚ ℚ) (FGModuleCat.of ℚ (ℚ × ℚ))
  exact ⟨D, r, r', h1, h2, h3, h4, h6, h7, h8⟩

/-- The crossing of `ℚ` over `ℚ²` in few words: a diagram over the open square of the plane
with a ribbon coloured by the line `ℚ` and a ribbon coloured by the plane `ℚ²`, each at the
height `s` at the parameter `s`. The two ribbons are over the same second coordinate at the
height `1 / 2` and at no other height, and there the ribbon coloured by `ℚ` has the larger first
coordinate: seen from large first coordinate, it passes over the ribbon coloured by `ℚ²`. -/
theorem exists_rat_over_rat_sq :
    ∃ (D : ColouredRibbonDiagram (openSquareOpens : Set (ℝ × ℝ)) (FGModuleCat ℚ))
      (r r' : Fin D.diagram.1.graph.ribbons),
      D.diagram.1.colouring.ribbon r = FGModuleCat.of ℚ ℚ ∧
      D.diagram.1.colouring.ribbon r' = FGModuleCat.of ℚ (ℚ × ℚ) ∧
      (∀ s : ℝ, (D.diagram.1.strand r s).2 = s ∧ (D.diagram.1.strand r' s).2 = s) ∧
      (∀ s : ℝ, (D.diagram.1.strand r s).1.2 = (D.diagram.1.strand r' s).1.2 ↔ s = 1 / 2) ∧
      (D.diagram.1.strand r' (1 / 2)).1.1 < (D.diagram.1.strand r (1 / 2)).1.1 := by
  refine ⟨⟨_, _,
      (crossPoints (FGModuleCat.of ℚ ℚ) (FGModuleCat.of ℚ (ℚ × ℚ))).diagram.toSurface.toIn
        subset_rfl⟩,
    (0 : Fin 2), (1 : Fin 2), rfl, rfl, fun s => ⟨rfl, rfl⟩,
    fun s => ⟨fun hs => eq_half_of_crossPos_snd_eq hs, fun hs => ?_⟩, ?_⟩
  · show (crossPos 1 s).2 = (crossPos (-1) s).2
    rw [hs, crossPos_half, crossPos_half]
  · show (crossPos (-1) (1 / 2)).1 < (crossPos 1 (1 / 2)).1
    rw [crossPos_half, crossPos_half]
    norm_num

/-! ### Non-examples -/

/-- Over the empty surface there is no diagram with a ribbon or a coupon, and the bottom and
the top of a diagram have no point. -/
theorem eq_zero_of_empty (D : ColouredRibbonDiagram (∅ : Set M) C) :
    D.diagram.1.graph.ribbons = 0 ∧ D.diagram.1.graph.coupons = 0 ∧ D.bottom.1.pts = ∅ ∧
      D.top.1.pts = ∅ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra h
    have r : Fin D.diagram.1.graph.ribbons := ⟨0, Nat.pos_of_ne_zero h⟩
    exact (D.mem_of_mem_support (D.diagram.1.strand r 0)
      (Or.inl (mem_iUnion.2 ⟨r, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩))).1
  · by_contra h
    have c : Fin D.diagram.1.graph.coupons := ⟨0, Nat.pos_of_ne_zero h⟩
    exact (D.mem_of_mem_support (D.diagram.1.plaque c 0)
      (Or.inr (mem_iUnion.2 ⟨c, 0, ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩, rfl⟩))).1
  · exact eq_empty_of_forall_notMem fun a ha => D.bottom.2 a ha
  · exact eq_empty_of_forall_notMem fun a ha => D.top.2 a ha

/-- Without coupons no diagram has one point at the bottom and no point at the top: the ribbon
that starts at the point would have to come back to it. -/
theorem coupons_ne_zero_of_single_empty (D : ColouredRibbonDiagram S C)
    (a : TangentBundle 𝓘(ℝ, ℝ × ℝ) M × C × Bool) (hA : D.bottom.1.pts = {a})
    (hB : D.top.1.pts = ∅) : D.diagram.1.graph.coupons ≠ 0 := by
  intro h0
  have haA : a ∈ D.bottom.1.pts := by rw [hA]; rfl
  obtain ⟨⟨r, e⟩, hb, hbs⟩ := D.diagram.1.boundary_covered false a haA
  have hfree : D.diagram.1.graph.IsFree (r, !e) := ⟨hb.1, fun c => (h0 ▸ c).elim0⟩
  obtain ⟨top, a', ha', -, -, hv⟩ := D.diagram.1.free_end (r, !e) hfree
  cases top
  · have ha'' : a' = a := by
      have : a' ∈ ({a} : Set _) := hA ▸ ha'
      exact this
    subst ha''
    have h1 : D.diagram.1.strand r (level e) = D.diagram.1.strand r (level !e) :=
      hbs.trans hv.1.symm
    rcases (D.diagram.1.strand_injective r r (level e) (level !e) (level_mem_Icc _)
      (level_mem_Icc _) h1).2 with h2 | h2
    · cases e <;> simp [level] at h2
    · rw [hb.1] at h2
      exact absurd h2.1 (by simp)
  · have : a' ∈ (∅ : Set _) := hB ▸ ha'
    exact this

end ColouredRibbonDiagram

end RibbonGraphB
