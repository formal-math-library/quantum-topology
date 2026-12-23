import Canon.RibbonGraph.Surface.Diagram
import Canon.RibbonGraph.Diagram.Sanity
import Canon.Lemmas.Checks.SkeinCategory.Stacks
import Canon.Lemmas.RibbonGraph.CrossingStrands
import Canon.Lemmas.RibbonGraph.FullTwist
import Canon.Lemmas.RibbonGraph.SlopedCoupon
import Canon.Lemmas.RibbonGraph.Surface.Diagram
import Canon.Lemmas.RibbonGraph.Surface.Empty
import Canon.Lemmas.RibbonGraph.Surface.PlaneStacks
import Canon.Lemmas.RibbonGraph.Surface.StackSupport
import Canon.Lemmas.RibbonGraph.Surface.Verticals
import Canon.Manifold.Orientation
import Canon.Models.PlaneAtlas

/-!
# Tests for ribbon diagrams over a surface

* Oriented atlases: the plane is oriented, the plane with the reflected chart added is not, and
  in an oriented atlas no change of charts is singular. The changes of charts of an oriented
  atlas need not have determinant `1`: the sheared plane, a smooth surface whose two charts are
  defined on half-planes and differ by the shear `(x, y) ↦ (x, y e^x)`, is oriented.
* Differentials: in the plane the differential of a map into the surface times the line is its
  derivative, and a vertical segment over any surface has the vertical unit vector as velocity.
* Diagrams over every surface: the bottom and the top of a diagram are its intersections with
  the heights `0` and `1`, all else lies over the surface at heights in between, every point of
  a boundary is the end of a ribbon of its colour, and a point is directed upwards exactly when
  the ribbon that ends there points upwards at it.
* Examples: over every surface, also the empty one, the diagram without ribbons and coupons,
  and the vertical ribbon over a framed point; over the open square of the plane a coupon with
  two ribbons on one base and a cup; over an annulus in the plane an annular ribbon running once
  around it. Over the empty surface there is no other diagram, and
  without coupons no diagram leads from one point to no point.
* The diagrams over the open square of the plane are the diagrams over the square,
  `RibbonGraphB.Diagram`.
* The ribbons attached to a base of a coupon are listed in the direction of the base.
* Identities, images, twists and stacks: over every boundary of every surface the diagram of
  vertical ribbons, one over each point; the image of a diagram under an orientation-preserving
  embedding of surfaces; over the open square of the plane a ribbon whose framing makes a full
  turn and the crossing of two objects; over every surface the stack of two composable diagrams.
* The coupons are oriented upwards: along a coupon the height grows from the bottom base to the
  top base. A rectangle that rises, upright or leaning back, is the coupon of a diagram, and
  turned upside down it is not; and the front side of a coupon is turned up exactly when the
  projection of the coupon to the surface preserves orientation.
-/

namespace RibbonGraphB

namespace SurfaceDiagram

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]

/-! ### Oriented atlases -/

/-- The plane, with its one chart, is an oriented surface. -/
theorem isOrientedAtlas_plane : IsOrientedAtlas (ℝ × ℝ) :=
  inferInstance

/-- In an oriented atlas no change of charts is singular: its differential at a point where it
is defined is injective. -/
theorem fderiv_transition_injective [IsOrientedAtlas M] (e e' : OpenPartialHomeomorph M (ℝ × ℝ))
    (he : e ∈ atlas (ℝ × ℝ) M) (he' : e' ∈ atlas (ℝ × ℝ) M) (x : ℝ × ℝ)
    (hx : x ∈ (e.symm ≫ₕ e').source) :
    Function.Injective (fderiv ℝ (e.symm ≫ₕ e') x) :=
  injective_of_det_pos (IsOrientedAtlas.det_pos e he e' he' x hx)

/-- An atlas that is not oriented: the plane with two charts, the identity and the reflection
that exchanges the two coordinates. The change of charts between them has determinant `-1`. -/
theorem not_isOrientedAtlas_mirror :
    ¬ @IsOrientedAtlas (ℝ × ℝ) _
      { atlas := {OpenPartialHomeomorph.refl (ℝ × ℝ),
          (Homeomorph.prodComm ℝ ℝ).toOpenPartialHomeomorph}
        chartAt := fun _ => OpenPartialHomeomorph.refl (ℝ × ℝ)
        mem_chart_source := fun _ => mem_univ _
        chart_mem_atlas := fun _ => mem_insert _ _ } := by
  intro h
  have hpos := @IsOrientedAtlas.det_pos (ℝ × ℝ) _ _ h
    (OpenPartialHomeomorph.refl (ℝ × ℝ)) (mem_insert _ _)
    (Homeomorph.prodComm ℝ ℝ).toOpenPartialHomeomorph (mem_insert_of_mem _ rfl) 0 (by simp)
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hL : ⇑((OpenPartialHomeomorph.refl (ℝ × ℝ)).symm ≫ₕ
      (Homeomorph.prodComm ℝ ℝ).toOpenPartialHomeomorph) = ⇑L := by
    funext p
    rfl
  rw [hL, ContinuousLinearMap.fderiv, det_plane] at hpos
  norm_num [L] at hpos

/-- The mirrored plane, the plane with the identity and the reflection `(x, y) ↦ (y, x)` as
charts, is not an oriented surface: it is the plane with the atlas of the last test. -/
theorem not_isOrientedAtlas_mirrorPlane : ¬ IsOrientedAtlas MirrorPlane :=
  not_isOrientedAtlas_mirror

/-- An oriented surface with two charts, neither defined on the whole surface, and a change of
charts that is not linear: the sheared plane. It is a smooth surface with an oriented atlas. Its
charts, the identity of the half-plane `x < 1` and the shear `(x, y) ↦ (x, y e^x)` of the
half-plane `0 < x`, are both defined on the strip `0 < x < 1`, and there the Jacobian
determinant of the change of charts at `(x, y)` is `e^x`: positive, and not `1`. -/
theorem isOrientedAtlas_shearedPlane :
    IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ ShearedPlane ∧ IsOrientedAtlas ShearedPlane ∧
      (ShearedPlane.leftChart.symm ≫ₕ ShearedPlane.rightChart).source =
        {p | 0 < p.1 ∧ p.1 < 1} ∧
      ∀ p ∈ (ShearedPlane.leftChart.symm ≫ₕ ShearedPlane.rightChart).source,
        (fderiv ℝ (ShearedPlane.leftChart.symm ≫ₕ ShearedPlane.rightChart) p).det =
          Real.exp p.1 := by
  refine ⟨inferInstance, ⟨fun e he e' he' x _ => ?_⟩,
    ShearedPlane.source_leftChart_symm_trans_rightChart,
    fun p _ => ShearedPlane.det_fderiv_leftChart_symm_trans_rightChart p⟩
  rcases ShearedPlane.mem_atlas_iff.1 he with rfl | rfl <;>
    rcases ShearedPlane.mem_atlas_iff.1 he' with rfl | rfl
  · rw [ShearedPlane.det_fderiv_leftChart_symm_trans_leftChart]
    exact one_pos
  · rw [ShearedPlane.det_fderiv_leftChart_symm_trans_rightChart]
    exact Real.exp_pos _
  · rw [ShearedPlane.det_fderiv_rightChart_symm_trans_leftChart]
    exact Real.exp_pos _
  · rw [ShearedPlane.det_fderiv_rightChart_symm_trans_rightChart]
    exact one_pos

/-! ### Differentials -/

/-- In the plane the differential of a map into the surface times the line is its derivative:
for a differentiable map `f = (f₁, f₂, f₃)` into space, the differential of
`y ↦ ((f₁ y, f₂ y), f₃ y)` applied to `w` is the derivative of `f` applied to `w`. -/
theorem spaceDeriv_eq_fderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : F → ℝ × ℝ × ℝ} {x : F} (hf : DifferentiableAt ℝ f x) (w : F) :
    spaceDeriv (M := ℝ × ℝ) (fun y => (((f y).1, (f y).2.1), (f y).2.2)) x w = fderiv ℝ f x w :=
  spaceDeriv_plane hf w

/-- Over every surface, the vertical line over a point, run at unit speed, has the vertical
unit vector as velocity. -/
theorem spaceDeriv_vertical (p : M) (s : ℝ) :
    spaceDeriv (fun s : ℝ => ((p, s) : M × ℝ)) s 1 = (0, 0, 1) := by
  unfold spaceDeriv
  rw [mfderiv_const]
  exact Prod.ext rfl (Prod.ext rfl (by simp))

variable [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] {U : Opens M}
  {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

/-! ### Properties of the diagrams over every surface -/

/-- The points of a diagram at the height `0` or `1` are the points of the boundary there. -/
theorem face_eq (D : SurfaceDiagram U A B) (top : Bool) :
    {p : M | (p, level top) ∈ D.support} =
      (fun a => a.1.proj) '' (if top then B else A).pts := by
  ext p
  constructor
  · rintro (h | h)
    · obtain ⟨r, s, hs, hsp⟩ : ∃ r, ∃ s ∈ Icc (0 : ℝ) 1, D.strand r s = (p, level top) := by
        simpa using h
      by_cases hfree : ∀ e, D.graph.IsFree (r, e) → s ≠ level e
      · have hc := D.strand_mem r s hs hfree
        rw [hsp] at hc
        have h3 : level top ∈ Ioo (0 : ℝ) 1 := hc.2
        cases top <;> simp [level] at h3
      · push Not at hfree
        obtain ⟨e, he, rfl⟩ := hfree
        obtain ⟨top', a, ha, -, -, hv⟩ := D.free_end (r, e) he
        have h1 : ((p, level top) : M × ℝ) = (a.1.proj, level top') := hsp.symm.trans hv.1
        have h2 : level top = level top' := congrArg Prod.snd h1
        have h3 : top = top' := level_injective h2
        subst h3
        exact ⟨a, ha, (congrArg Prod.fst h1).symm⟩
    · obtain ⟨c, q, hq, hqp⟩ : ∃ c, ∃ q ∈ unitSquare, D.plaque c q = (p, level top) := by
        simpa using h
      have hc := D.plaque_mem c q hq
      rw [hqp] at hc
      have h3 : level top ∈ Ioo (0 : ℝ) 1 := hc.2
      cases top <;> simp [level] at h3
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨b, -, hbs⟩ := D.boundary_covered top a ha
    exact Or.inl (mem_iUnion.2 ⟨b.1, level b.2, level_mem_Icc _, hbs⟩)

/-- The bottom of a diagram is its intersection with the height `0`: the points of the diagram
at height `0` are exactly the positions of the points of the bottom boundary. -/
theorem bottom_eq (D : SurfaceDiagram U A B) :
    {p : M | (p, (0 : ℝ)) ∈ D.support} = (fun a => a.1.proj) '' A.pts :=
  D.face_eq false

/-- The top of a diagram is its intersection with the height `1`: the points of the diagram at
height `1` are exactly the positions of the points of the top boundary. -/
theorem top_eq (D : SurfaceDiagram U A B) :
    {p : M | (p, (1 : ℝ)) ∈ D.support} = (fun a => a.1.proj) '' B.pts :=
  D.face_eq true

/-- A diagram lies over its surface, at heights between `0` and `1`. -/
theorem support_subset (D : SurfaceDiagram U A B) (p : M × ℝ) (hp : p ∈ D.support) :
    p.1 ∈ U ∧ p.2 ∈ Icc (0 : ℝ) 1 := by
  rcases hp with h | h
  · obtain ⟨r, s, hs, rfl⟩ : ∃ r, ∃ s ∈ Icc (0 : ℝ) 1, D.strand r s = p := by simpa using h
    by_cases hfree : ∀ e, D.graph.IsFree (r, e) → s ≠ level e
    · have hc := D.strand_mem r s hs hfree
      exact ⟨hc.1, Ioo_subset_Icc_self hc.2⟩
    · push Not at hfree
      obtain ⟨e, he, rfl⟩ := hfree
      obtain ⟨top, a, ha, -, -, hv⟩ := D.free_end (r, e) he
      have ha' : a.1.proj ∈ U := by
        cases top
        · exact A.mem_surface a ha
        · exact B.mem_surface a ha
      rw [hv.1]
      exact ⟨ha', level_mem_Icc top⟩
  · obtain ⟨c, q, hq, rfl⟩ : ∃ c, ∃ q ∈ unitSquare, D.plaque c q = p := by simpa using h
    have hc := D.plaque_mem c q hq
    exact ⟨hc.1, Ioo_subset_Icc_self hc.2⟩

/-- The framing vector of a ribbon is nowhere zero, and the ribbon has nowhere zero velocity. -/
theorem framing_ne_zero (D : SurfaceDiagram U A B) (r : Fin D.graph.ribbons) (s : ℝ)
    (hs : s ∈ Icc (0 : ℝ) 1) : D.framing r s ≠ 0 ∧ spaceDeriv (D.strand r) s 1 ≠ 0 :=
  ⟨(D.framing_independent r s hs).ne_zero 1, (D.framing_independent r s hs).ne_zero 0⟩

/-- A free base of a ribbon lies at the height `0` or at the height `1`. -/
theorem free_base_height (D : SurfaceDiagram U A B) (r : Fin D.graph.ribbons) (e : Bool)
    (h : D.graph.IsFree (r, e)) :
    (D.strand r (level e)).2 = 0 ∨ (D.strand r (level e)).2 = 1 := by
  obtain ⟨top, a, -, -, -, hv⟩ := D.free_end (r, e) h
  rw [hv.1]
  cases top
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Every point of the bottom boundary is the end of a ribbon that has the colour of the
point. -/
theorem exists_ribbon_of_mem_bottom (D : SurfaceDiagram U A B)
    (a : TangentBundle 𝓘(ℝ, ℝ × ℝ) M × C × Bool) (ha : a ∈ A.pts) :
    ∃ r e, D.strand r (level e) = (a.1.proj, 0) ∧ D.colouring.ribbon r = a.2.1 := by
  obtain ⟨b, hb, hbs⟩ := D.boundary_covered false a ha
  obtain ⟨top, a', ha', hcol, -, hv⟩ := D.free_end b hb
  have h1 : ((a.1.proj, level false) : M × ℝ) = (a'.1.proj, level top) := hbs.symm.trans hv.1
  have h3 : false = top := level_injective (congrArg Prod.snd h1)
  subst h3
  have h4 : a = a' := A.position_injective a ha a' ha' (congrArg Prod.fst h1)
  subst h4
  exact ⟨b.1, b.2, hbs, hcol⟩

/-- The direction of a point of a boundary is `+` exactly when the ribbon that ends there points
upwards at it: at a point of the bottom, when the end is the first point of the ribbon along its
direction, and at a point of the top, when it is the last one. -/
theorem direction_eq (D : SurfaceDiagram U A B) (r : Fin D.graph.ribbons) (e top : Bool)
    (hfree : D.graph.IsFree (r, e)) (a : TangentBundle 𝓘(ℝ, ℝ × ℝ) M × C × Bool)
    (ha : a ∈ (if top then B else A).pts) (h : D.strand r (level e) = (a.1.proj, level top)) :
    a.2.2 = ((e == D.graph.dir r) == top) := by
  obtain ⟨top', a', ha', -, hdir, hv⟩ := D.free_end (r, e) hfree
  have h1 : ((a.1.proj, level top) : M × ℝ) = (a'.1.proj, level top') := h.symm.trans hv.1
  have h3 : top = top' := level_injective (congrArg Prod.snd h1)
  subst h3
  have hpos : a.1.proj = a'.1.proj := congrArg Prod.fst h1
  have h4 : a = a' := by
    cases top
    · exact A.position_injective a ha a' ha' hpos
    · exact B.position_injective a ha a' ha' hpos
  rw [h4, hdir]
  rfl

/-- The framing of a point of a boundary is the framing vector of the ribbon at its end there,
which is horizontal. -/
theorem framing_eq (D : SurfaceDiagram U A B) (r : Fin D.graph.ribbons) (e top : Bool)
    (hfree : D.graph.IsFree (r, e)) (a : TangentBundle 𝓘(ℝ, ℝ × ℝ) M × C × Bool)
    (ha : a ∈ (if top then B else A).pts) (h : D.strand r (level e) = (a.1.proj, level top)) :
    D.framing r (level e) = ((a.1.snd : ℝ × ℝ).1, (a.1.snd : ℝ × ℝ).2, 0) := by
  obtain ⟨top', a', ha', -, -, hv⟩ := D.free_end (r, e) hfree
  have h1 : ((a.1.proj, level top) : M × ℝ) = (a'.1.proj, level top') := h.symm.trans hv.1
  have h3 : top = top' := level_injective (congrArg Prod.snd h1)
  subst h3
  have hpos : a.1.proj = a'.1.proj := congrArg Prod.fst h1
  have h4 : a = a' := by
    cases top
    · exact A.position_injective a ha a' ha' hpos
    · exact B.position_injective a ha a' ha' hpos
  rw [h4]
  exact hv.2.1

/-- A diagram without ribbons has empty bottom and top. -/
theorem pts_eq_empty_of_ribbons_eq_zero (D : SurfaceDiagram U A B) (h : D.graph.ribbons = 0) :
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
theorem coupons_ne_zero_of_single_empty (D : SurfaceDiagram U A B)
    (a : TangentBundle 𝓘(ℝ, ℝ × ℝ) M × C × Bool) (hA : A.pts = {a}) (hB : B.pts = ∅) :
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

/-- An annulus closes up, and only an annulus does: the two ends of a ribbon are the same point
exactly when the ribbon is an annulus. -/
theorem strand_zero_eq_one_iff (D : SurfaceDiagram U A B) (r : Fin D.graph.ribbons) :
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

/-! ### Examples and non-examples -/

/-- Over the empty surface a diagram has no ribbon and no coupon. -/
theorem ribbons_eq_zero_of_bot {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (⊥ : Opens M) C}
    (D : SurfaceDiagram (⊥ : Opens M) A B) : D.graph.ribbons = 0 ∧ D.graph.coupons = 0 := by
  constructor
  · by_contra h
    have r : Fin D.graph.ribbons := ⟨0, Nat.pos_of_ne_zero h⟩
    exact (D.support_subset (D.strand r 0)
      (Or.inl (mem_iUnion.2 ⟨r, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩))).1
  · by_contra h
    have c : Fin D.graph.coupons := ⟨0, Nat.pos_of_ne_zero h⟩
    exact (D.plaque_mem c 0 ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩).1

/-- Over every surface, also the empty one, there is the diagram with no ribbon and no coupon,
from the boundary with no point to itself; it has no point. -/
theorem empty_spec (U : Opens M) :
    (SurfaceDiagram.empty (C := C) U).graph.ribbons = 0 ∧
      (SurfaceDiagram.empty (C := C) U).graph.coupons = 0 ∧
      (SurfaceDiagram.empty (C := C) U).support = ∅ ∧
      (SurfaceBoundary.empty U C).pts = ∅ :=
  ⟨rfl, rfl, SurfaceDiagram.support_empty U, rfl⟩

/-- Over every oriented surface, the vertical ribbon over a framed, coloured, directed point is
a diagram from the boundary with that single point to itself: one ribbon and no coupon, the
ribbon runs straight up at unit speed over the point, with the framing and the colour of the
point, and it has the direction `+` exactly when the point has. -/
theorem vertical_spec (ξ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M) (hξ : ξ.proj ∈ U) (hv : ξ.snd ≠ 0)
    (X : C) (ε : Bool) :
    (vertical U ξ hξ hv X ε).graph.ribbons = 1 ∧ (vertical U ξ hξ hv X ε).graph.coupons = 0 ∧
      (SurfaceBoundary.single U ξ hξ hv X ε).pts = {(ξ, X, ε)} ∧
      ∀ r, (vertical U ξ hξ hv X ε).graph.dir r = ε ∧
        (vertical U ξ hξ hv X ε).colouring.ribbon r = X ∧
        ∀ s, (vertical U ξ hξ hv X ε).strand r s = (ξ.proj, s) ∧
          (vertical U ξ hξ hv X ε).framing r s =
            ((ξ.snd : ℝ × ℝ).1, (ξ.snd : ℝ × ℝ).2, 0) :=
  ⟨rfl, rfl, rfl, fun _ => ⟨rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩⟩

omit [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] in
/-- A coupon with two ribbons on its bottom base, over the open square of the plane: for a
morphism `f : X ⊗ Y ⟶ 𝟙_ C` there is a diagram from the two points `(1 / 2, 5 / 12)` of colour
`X` and `(1 / 2, 7 / 12)` of colour `Y`, framed by the first coordinate direction, to the
boundary without points, with one coupon coloured by `f`. The ribbon of colour `X` is listed
first on the bottom base of the coupon and is attached at the parameter `1 / 3` of that base,
to the left of the ribbon of colour `Y`, which is attached at `2 / 3`. -/
theorem exists_fork {X Y : C} (f : X ⊗ Y ⟶ 𝟙_ C) :
    ∃ (A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) openSquareOpens C)
      (D : SurfaceDiagram openSquareOpens A B),
      A.pts = {((⟨(1 / 2, 5 / 12), ((1 : ℝ), (0 : ℝ))⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)),
          X, true),
        ((⟨(1 / 2, 7 / 12), ((1 : ℝ), (0 : ℝ))⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)),
          Y, true)} ∧
      B.pts = ∅ ∧ D.graph.ribbons = 2 ∧ D.graph.coupons = 1 ∧
      ∃ (c : Fin D.graph.coupons) (r r' : Fin D.graph.ribbons),
        D.graph.legs c false = [(r, true), (r', true)] ∧ D.graph.legs c true = [] ∧
        D.colouring.ribbon r = X ∧ D.colouring.ribbon r' = Y ∧
        D.strand r 0 = ((1 / 2, 5 / 12), 0) ∧ D.strand r' 0 = ((1 / 2, 7 / 12), 0) ∧
        D.strand r 1 = D.plaque c (1 / 3, 0) ∧ D.strand r' 1 = D.plaque c (2 / 3, 0) ∧
        Arrow.mk (D.colouring.coupon c) = Arrow.mk f := by
  obtain ⟨A, B, D, hA, hB, hr, hc, c, r, r', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    Diagram.exists_fork f
  refine ⟨A.toSurface, B.toSurface, D.toSurface, ?_, ?_, hr, hc, c, r, r', h1, h2, h3, h4, ?_, ?_,
    ?_, ?_, h9⟩
  · show _ '' A.pts = _
    rw [hA, image_pair]
  · show _ '' B.pts = _
    rw [hB, image_empty]
  · show (((D.strand r 0).1, (D.strand r 0).2.1), (D.strand r 0).2.2) = _
    rw [h5]
  · show (((D.strand r' 0).1, (D.strand r' 0).2.1), (D.strand r' 0).2.2) = _
    rw [h6]
  · show (((D.strand r 1).1, (D.strand r 1).2.1), (D.strand r 1).2.2) = _
    rw [h7]
    rfl
  · show (((D.strand r' 1).1, (D.strand r' 1).2.1), (D.strand r' 1).2.2) = _
    rw [h8]
    rfl

omit [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] in
/-- An annulus: over the open annulus `1 / 64 < (x - 1 / 2)² + (y - 1 / 2)² < 9 / 64` of the plane
there is a diagram from the boundary without points to itself whose only piece is an annular
ribbon of a given colour and direction. It runs once around the surface along the circle of radius
`1 / 4` at the height `1 / 2`, framed vertically, and closes up: it has no free base. -/
theorem exists_annulus (X : C) (d : Bool) :
    ∃ D : SurfaceDiagram annulusOpens (SurfaceBoundary.empty annulusOpens C)
        (SurfaceBoundary.empty annulusOpens C),
      D.graph.ribbons = 1 ∧ D.graph.coupons = 0 ∧
      D.support = (range fun s : ℝ => (((1 / 2 + 1 / 4 * Real.cos (2 * Real.pi * s),
        1 / 2 + 1 / 4 * Real.sin (2 * Real.pi * s)), 1 / 2) : (ℝ × ℝ) × ℝ)) ∧
      ∀ r, D.graph.annular r = true ∧ D.graph.dir r = d ∧ D.colouring.ribbon r = X ∧
        D.strand r 0 = D.strand r 1 ∧ (∀ e, ¬ D.graph.IsFree (r, e)) ∧
        ∀ s, D.framing r s = (0, 0, 1) ∧
          D.strand r s = ((1 / 2 + 1 / 4 * Real.cos (2 * Real.pi * s),
            1 / 2 + 1 / 4 * Real.sin (2 * Real.pi * s)), 1 / 2) := by
  have hsupp : (Diagram.roundAnnulus X d).toSurface.support = range fun s : ℝ =>
      (((1 / 2 + 1 / 4 * Real.cos (2 * Real.pi * s),
        1 / 2 + 1 / 4 * Real.sin (2 * Real.pi * s)), 1 / 2) : (ℝ × ℝ) × ℝ) := by
    rw [Diagram.support_toSurface, Diagram.roundAnnulus_support, ← range_comp]
    rfl
  have hmem : ∀ p ∈ (Diagram.roundAnnulus X d).toSurface.support, p.1 ∈ annulusOpens := by
    rw [hsupp]
    rintro _ ⟨s, rfl⟩
    have h1 := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
    show _ < _ ∧ _ < _
    constructor <;> nlinarith
  -- Over the annulus there is only one boundary without points.
  suffices h : ∀ A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) annulusOpens C, A.pts = ∅ → B.pts = ∅ →
      ∃ D : SurfaceDiagram annulusOpens A B, D.graph.ribbons = 1 ∧ D.graph.coupons = 0 ∧
        D.support = (Diagram.roundAnnulus X d).toSurface.support ∧
        ∀ r, D.graph.annular r = true ∧ D.graph.dir r = d ∧ D.colouring.ribbon r = X ∧
          ∀ s, D.framing r s = (0, 0, 1) ∧
            D.strand r s = (((roundStrand s).1, (roundStrand s).2.1), (roundStrand s).2.2) by
    obtain ⟨D, h1, h2, hS, hr⟩ := h (SurfaceBoundary.empty annulusOpens C)
      (SurfaceBoundary.empty annulusOpens C) rfl rfl
    refine ⟨D, h1, h2, hS.trans hsupp, fun r => ?_⟩
    obtain ⟨ha, hd, hX, hs⟩ := hr r
    refine ⟨ha, hd, hX, by simpa using ((D.annular_periodic r ha).1 0).symm, fun e h => ?_, hs⟩
    rw [IsFree, ha] at h
    exact Bool.noConfusion (h.1 : true = false)
  intro A B hA hB
  obtain rfl : SurfaceBoundary.restrict _ annulusOpens (fun a ha => hmem _
      ((Diagram.roundAnnulus X d).toSurface.boundary_mem_support false a ha)) = A :=
    SurfaceBoundary.ext_pts (by
      simp [SurfaceBoundary.restrict, Boundary.toSurface, Boundary.empty, hA])
  obtain rfl : SurfaceBoundary.restrict _ annulusOpens (fun a ha => hmem _
      ((Diagram.roundAnnulus X d).toSurface.boundary_mem_support true a ha)) = B :=
    SurfaceBoundary.ext_pts (by
      simp [SurfaceBoundary.restrict, Boundary.toSurface, Boundary.empty, hB])
  exact ⟨(Diagram.roundAnnulus X d).toSurface.restrict annulusOpens hmem, rfl, rfl, rfl,
    fun r => ⟨rfl, rfl, rfl, fun s => ⟨rfl, rfl⟩⟩⟩

omit [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] in
/-- A cup over the open square of the plane: there is a diagram with one ribbon and no coupon
from the boundary without points to the two points `(1 / 2, 1 / 4)` and `(1 / 2, 3 / 4)` of one
colour. The ribbon starts at the first point and ends at the second, both at the height `1`,
so for a ribbon of direction `-` the first point is directed `+` and the second `-`. -/
theorem exists_cup (X : C) :
    ∃ (A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) openSquareOpens C)
      (D : SurfaceDiagram openSquareOpens A B), A.pts = ∅ ∧
      B.pts = {((⟨(1 / 2, 1 / 4), ((1 : ℝ), (0 : ℝ))⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)),
          X, true),
        ((⟨(1 / 2, 3 / 4), ((1 : ℝ), (0 : ℝ))⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)),
          X, false)} ∧
      D.graph.ribbons = 1 ∧ D.graph.coupons = 0 ∧
      ∀ r, D.graph.dir r = false ∧ D.graph.annular r = false ∧ D.colouring.ribbon r = X ∧
        D.strand r 0 = ((1 / 2, 1 / 4), 1) ∧ D.strand r 1 = ((1 / 2, 3 / 4), 1) := by
  obtain ⟨A, B, D, hA, hB, hr, hc, hall⟩ := Diagram.exists_cup X
  refine ⟨A.toSurface, B.toSurface, D.toSurface, ?_, ?_, hr, hc, fun r => ?_⟩
  · show _ '' A.pts = _
    rw [hA, image_empty]
  · show _ '' B.pts = _
    rw [hB, image_pair]
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hall r
    refine ⟨h1, h2, h3, ?_, ?_⟩
    · show (((D.strand r 0).1, (D.strand r 0).2.1), (D.strand r 0).2.2) = _
      rw [h4]
    · show (((D.strand r 1).1, (D.strand r 1).2.1), (D.strand r 1).2.2) = _
      rw [h5]

omit [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] in
/-- The front side of a ribbon continues the front side of its coupon. Over the open square of
the plane, for a morphism `f : X ⊗ Y ⟶ 𝟙_ C`, there is a diagram with a coupon that is the flat
rectangle `(x, y) ↦ ((1 / 2, 1 / 4 + x / 2), 1 / 2 + y / 4)`, which faces the first coordinate
direction, and with a ribbon attached to the bottom base of that coupon whose framing vector at
the attached end is the first coordinate direction. -/
theorem exists_leg_framed_front {X Y : C} (f : X ⊗ Y ⟶ 𝟙_ C) :
    ∃ (A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) openSquareOpens C)
      (D : SurfaceDiagram openSquareOpens A B) (c : Fin D.graph.coupons)
      (b : Fin D.graph.ribbons × Bool), b ∈ D.graph.legs c false ∧
      (∀ q : ℝ × ℝ, D.plaque c q = ((1 / 2, 1 / 4 + 1 / 2 * q.1), 1 / 2 + 1 / 4 * q.2)) ∧
      D.framing b.1 (level b.2) = (1, 0, 0) ∧
      Arrow.mk (D.colouring.coupon c) = Arrow.mk f :=
  ⟨_, _, (Diagram.fork f (B := ⟨∅, finite_empty, by simp, by simp, by simp⟩) rfl).toSurface,
    (0 : Fin 1), ((0 : Fin 2), true), List.mem_cons_self, fun _ => rfl, rfl, rfl⟩

omit [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] in
/-- A ribbon is smooth: the closed curve over the round circle of the plane of first coordinate
`1 / 2` whose first coordinate is moved by a multiple of `sin θ |sin θ|`, `θ = 2πs`, is no ribbon
of a diagram over the open square, although it is once continuously differentiable. -/
theorem strand_ne_of_class_C1 {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) openSquareOpens C}
    (D : SurfaceDiagram openSquareOpens A B) (r : Fin D.graph.ribbons) :
    D.strand r ≠ fun s => ((1 / 2 + 1 / 4 *
        (Real.sin (2 * Real.pi * s) * |Real.sin (2 * Real.pi * s)|),
      1 / 2 + 1 / 4 * Real.cos (2 * Real.pi * s)), 1 / 2 + 1 / 4 * Real.sin (2 * Real.pi * s)) := by
  intro h
  obtain ⟨hp, hz⟩ := D.strand_contMDiff r
  rw [h] at hp hz
  have hp' := contMDiff_iff_contDiff.1 hp
  exact not_contDiff_roughLoop ((hp'.fst).prodMk ((hp'.snd).prodMk hz))

omit [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] in
/-- A coupon is smooth: no coupon of a diagram over the open square is the square whose first
coordinate is `1 / 2 + t |t| / 4`, `t = x - 1 / 2`, immersed and once continuously
differentiable. -/
theorem plaque_ne_of_class_C1 {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) openSquareOpens C}
    (D : SurfaceDiagram openSquareOpens A B) (c : Fin D.graph.coupons) :
    D.plaque c ≠ fun q => ((1 / 2 + 1 / 4 * ((q.1 - 1 / 2) * |q.1 - 1 / 2|), 1 / 4 + 1 / 2 * q.1),
        1 / 4 + 1 / 2 * q.2) := by
  intro h
  obtain ⟨hp, hz⟩ := D.plaque_contMDiff c
  rw [h] at hp hz
  have hp' := contMDiff_iff_contDiff.1 hp
  exact not_contDiff_roughPlaque ((hp'.fst).prodMk ((hp'.snd).prodMk hz))

/-! ### The square -/

omit [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] in
/-- The diagrams over the open square of the plane are the diagrams over the square,
`RibbonGraphB.Diagram`: there is a bijection between the two that keeps the graph, the points,
with `(x, y, t)` read as the point `(x, y)` of the plane at the height `t`, and the figure. -/
theorem exists_equiv_square (A B : Boundary C) :
    ∃ e : SurfaceDiagram openSquareOpens A.toSurface B.toSurface ≃ Diagram A B,
      ∀ D : Diagram A B, (e.symm D).graph = D.graph ∧
        (e.symm D).support =
          (fun p : ℝ × ℝ × ℝ => (((p.1, p.2.1), p.2.2) : (ℝ × ℝ) × ℝ)) '' D.support ∧
        (e.symm D).figure = D.figure.toSurface :=
  ⟨Diagram.surfaceEquiv.symm, fun D => ⟨rfl, D.support_toSurface, D.figure_toSurface⟩⟩

/-! ### The order of the ribbons along a base -/

omit [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] in
/-- The ribbons attached to a base of a coupon are listed in the direction of the base. Over the
open square of the plane, for a morphism `f : X ⊗ Y ⟶ 𝟙_ C`, there is a diagram with a coupon
coloured by `f` that has two ribbons on its bottom base: the one listed first ends at the
parameter `1 / 3` of that base and the one listed second at the parameter `2 / 3`. -/
theorem exists_legs_ordered {X Y : C} (f : X ⊗ Y ⟶ 𝟙_ C) :
    ∃ (A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) openSquareOpens C)
      (D : SurfaceDiagram openSquareOpens A B) (c : Fin D.graph.coupons)
      (r r' : Fin D.graph.ribbons), D.graph.legs c false = [(r, true), (r', true)] ∧
      D.strand r 1 = D.plaque c (1 / 3, 0) ∧ D.strand r' 1 = D.plaque c (2 / 3, 0) ∧
      Arrow.mk (D.colouring.coupon c) = Arrow.mk f := by
  obtain ⟨A, B, D, -, -, -, -, c, r, r', h1, -, -, -, -, -, h7, h8, h9⟩ := exists_fork f
  exact ⟨A, B, D, c, r, r', h1, h7, h8, h9⟩

/-! ### Identities, images, twists and stacks -/

/-- The identity of a boundary, Definition 1.5 (III): over every boundary of every surface
there is a diagram of vertical ribbons without coupons, one ribbon over each point, constant in
the surface and in the framing, with the colour, the framing and the direction of its point. -/
theorem exists_vertical_ribbons (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) :
    ∃ E : SurfaceDiagram U X X, E.graph.coupons = 0 ∧ E.graph.ribbons = X.pts.ncard ∧
      ∀ r : Fin E.graph.ribbons, ∃ a ∈ X.pts, E.colouring.ribbon r = a.2.1 ∧
        E.graph.dir r = a.2.2 ∧ ∀ s : ℝ, E.strand r s = (a.1.proj, s) ∧
          E.framing r s = ((a.1.snd : ℝ × ℝ).1, (a.1.snd : ℝ × ℝ).2, 0) :=
  ⟨verticals X, rfl, (Nat.card_coe_set_eq X.pts), fun r =>
    ⟨(X.enum r).1, (X.enum r).2, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩⟩

/-- The image of a diagram under an embedding of surfaces, Remark 1.6. For a smooth map `f`
that is injective on `U`, sends `U` into `V` and has differentials of positive determinant on
`U`, a diagram over `U` has an image over `V`: a diagram with the same graph whose points are
the images `(f p, t)` of the points `(p, t)` of the diagram, between the boundaries whose points
are the points of its bottom and of its top moved by the tangent map of `f`. -/
theorem exists_image {N : Type*} [TopologicalSpace N] [ChartedSpace (ℝ × ℝ) N]
    [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ N] [IsOrientedAtlas N] (S : SurfaceDiagram U A B) (f : M → N)
    (V : Opens N) (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ f) (hV : ∀ p ∈ U, f p ∈ V)
    (hinj : InjOn f U)
    (hdet : ∀ p ∈ U, 0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det) :
    ∃ (A' B' : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) V C) (T : SurfaceDiagram V A' B'),
      A'.pts = (fun a => (tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f a.1, a.2)) '' A.pts ∧
      B'.pts = (fun a => (tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f a.1, a.2)) '' B.pts ∧
      T.graph = S.graph ∧ T.support = (fun p : M × ℝ => (f p.1, p.2)) '' S.support :=
  ⟨_, _, S.map f V hf hV hinj hdet, rfl, rfl, rfl, S.support_map f V hf hV hinj hdet⟩

omit [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] in
/-- The twist: over the open square of the plane there is a diagram of one vertical ribbon over
the centre of the square, without coupons, whose framing is horizontal and makes one full turn
about the ribbon, from the first coordinate direction at the bottom through the second back to
the first at the top. -/
theorem exists_full_twist (X : C) (ε : Bool) :
    ∃ (A : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) openSquareOpens C)
      (D : SurfaceDiagram openSquareOpens A A) (θ : ℝ → ℝ),
      D.graph.ribbons = 1 ∧ D.graph.coupons = 0 ∧ Continuous θ ∧ θ 0 = 0 ∧
        θ 1 = 2 * Real.pi ∧ ∀ (r : Fin D.graph.ribbons) (s : ℝ),
          D.strand r s = ((1 / 2, 1 / 2), s) ∧
            D.framing r s = (Real.cos (θ s), Real.sin (θ s), 0) := by
  refine ⟨_, (Diagram.fullTwist X ε).toSurface, twistAngle, rfl, rfl,
    contDiff_twistAngle.continuous, ?_, ?_, fun r s => ⟨?_, rfl⟩⟩
  · simp [twistAngle, smoothStep_of_le (by norm_num : (4 / 9 : ℝ) < 5 / 9)
      (by norm_num : (0 : ℝ) ≤ 4 / 9)]
  · simp [twistAngle, smoothStep_of_ge (by norm_num : (4 / 9 : ℝ) < 5 / 9)
      (by norm_num : (5 / 9 : ℝ) ≤ 1)]
  · simp [Diagram.toSurface, Diagram.fullTwist, vsegment]

omit [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] in
/-- Stacking, Definition 1.5 (IV), over the open square of the plane: two composable diagrams
have a stack, a diagram from the bottom of the first to the top of the second whose points are
the points of the first retracted to the heights from `0` to `1 / 2` and the points of the
second retracted to the heights from `1 / 2` to `1`. -/
theorem exists_stack_square {X Y Z : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) openSquareOpens C}
    (F : SurfaceDiagram openSquareOpens X Y) (G : SurfaceDiagram openSquareOpens Y Z) :
    ∃ H : SurfaceDiagram openSquareOpens X Z,
      H.support = (fun p : (ℝ × ℝ) × ℝ => (p.1, p.2 / 2)) '' F.support ∪
        (fun p : (ℝ × ℝ) × ℝ => (p.1, (1 + p.2) / 2)) '' G.support :=
  F.exists_support_eq_of_square G

omit [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] in
/-- Stacking, Definition 1.5 (IV), over every open subset of the plane, a disc or an annulus as
well as the square: two composable diagrams have a stack, a diagram from the bottom of the first
to the top of the second whose points are the points of the first retracted to the heights from
`0` to `1 / 2` and the points of the second retracted to the heights from `1 / 2` to `1`. -/
theorem exists_stack_plane {U : Opens (ℝ × ℝ)} {X Y Z : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
    (F : SurfaceDiagram U X Y) (G : SurfaceDiagram U Y Z) :
    ∃ H : SurfaceDiagram U X Z,
      H.support = (fun p : (ℝ × ℝ) × ℝ => (p.1, p.2 / 2)) '' F.support ∪
        (fun p : (ℝ × ℝ) × ℝ => (p.1, (1 + p.2) / 2)) '' G.support := by
  obtain ⟨H, hH⟩ := F.exists_isStack_of_plane G
  exact ⟨H, hH.support_eq⟩

/-- **Stacking**, Definition 1.5 (IV), over every open subset of every oriented surface: two
composable diagrams have a stack, a diagram from the bottom of the first to the top of the second
whose points are the points of the first retracted to the heights from `0` to `1 / 2` and the
points of the second retracted to the heights from `1 / 2` to `1`. -/
theorem exists_stack {X Y Z : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (F : SurfaceDiagram U X Y)
    (G : SurfaceDiagram U Y Z) :
    ∃ H : SurfaceDiagram U X Z,
      H.support = (fun p : M × ℝ => (p.1, p.2 / 2)) '' F.support ∪
        (fun p : M × ℝ => (p.1, (1 + p.2) / 2)) '' G.support := by
  obtain ⟨H, hH⟩ := Checks.SkeinCategory.exists_isStack F G
  exact ⟨H, hH.support_eq⟩

omit [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] in
/-- The crossing, Figure 3, over the open square of the plane: for two objects `A` and `B` of
the square there is a diagram from `A ⊗ B` to `B ⊗ A` with the figure of the braiding, in which
the ribbons over `A` pass through the front half of the square and the ribbons over `B` through
the back half. -/
theorem exists_crossing (A B : Boundary C) :
    ∃ E : SurfaceDiagram openSquareOpens (A.tensor B).toSurface (B.tensor A).toSurface,
      E.figure = (Boundary.braidFigure A B).toSurface := by
  obtain ⟨E, hE⟩ := exists_diagram_braiding A B
  exact ⟨E.toSurface, by rw [Diagram.figure_toSurface, hE]⟩

/-! ### The coupons are oriented upwards -/

/-- The coupons are oriented upwards: along every line of a coupon from its bottom base to its
top base the height grows. In particular the point of the top base is higher than the point of
the bottom base, and no coupon lies in a level of the surface. -/
theorem plaque_height_lt (D : SurfaceDiagram U A B) (c : Fin D.graph.coupons) {x y y' : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) (hy' : y' ∈ Icc (0 : ℝ) 1) (h : y < y') :
    (D.plaque c (x, y)).2 < (D.plaque c (x, y')).2 := by
  have hg : ContDiff ℝ ∞ fun q : ℝ × ℝ => (D.plaque c q).2 := (D.plaque_contMDiff c).2
  have hd : ∀ z : ℝ, HasDerivAt (fun z : ℝ => (D.plaque c (x, z)).2)
      (fderiv ℝ (fun q : ℝ × ℝ => (D.plaque c q).2) (x, z) (0, 1)) z := fun z =>
    ((hg.differentiable (by simp) (x, z)).hasFDerivAt).comp_hasDerivAt z
      ((hasDerivAt_const z x).prodMk (hasDerivAt_id z))
  have hmono : StrictMonoOn (fun z : ℝ => (D.plaque c (x, z)).2) (Icc (0 : ℝ) 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 1)
      (fun z _ => (hd z).continuousAt.continuousWithinAt) fun z hz => by
        rw [(hd z).deriv]
        exact D.plaque_upward c (x, z) ⟨hx, interior_subset hz⟩
  exact hmono hy hy' h

omit [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] in
/-- A rectangle that rises is a coupon, and turned upside down it is not. Over the open square
of the plane, take the rectangle whose bottom base runs along the first coordinate and whose
sides advance by `a / 4` in the second coordinate, upright for `a = 0` and leaning back for
`a > 0`. If its sides rise by `1 / 4`, so that its top base is higher than its bottom base, it
is the coupon of a diagram; if they fall by `1 / 4`, it is the coupon of no diagram. -/
theorem exists_coupon_rising (a : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    (∃ (A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) openSquareOpens C)
      (D : SurfaceDiagram openSquareOpens A B) (c : Fin D.graph.coupons), ∀ q : ℝ × ℝ,
        D.plaque c q = ((3 / 8 + 1 / 4 * q.1, 1 / 2 + a / 4 * q.2), 1 / 2 + 1 / 4 * q.2)) ∧
      ¬ ∃ (A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) openSquareOpens C)
        (D : SurfaceDiagram openSquareOpens A B) (c : Fin D.graph.coupons), ∀ q : ℝ × ℝ,
          D.plaque c q = ((3 / 8 + 1 / 4 * q.1, 1 / 2 + a / 4 * q.2), 1 / 2 + -1 / 4 * q.2) := by
  refine ⟨⟨_, _, (Diagram.sloped (A := Boundary.empty) (B := Boundary.empty) rfl rfl a 1
    (abs_le.2 ⟨by linarith, ha1⟩) one_pos le_rfl (𝟙 _)).toSurface, (0 : Fin 1), fun _ => rfl⟩,
    ?_⟩
  rintro ⟨A, B, D, c, h⟩
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈ unitSquare :=
    ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩
  have hup : 0 < fderiv ℝ (fun q : ℝ × ℝ => (D.plaque c q).2) (0, 0) (0, 1) :=
    D.plaque_upward c (0, 0) h0
  have e : (fun q : ℝ × ℝ => (D.plaque c q).2) = fun q : ℝ × ℝ => 1 / 2 + -1 / 4 * q.2 :=
    funext fun q => by rw [h q]
  rw [e, ((hasFDerivAt_snd.const_mul (-1 / 4 : ℝ)).const_add (1 / 2)).fderiv] at hup
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.coe_snd',
    smul_eq_mul, mul_one] at hup
  linarith

/-- A coupon faces up exactly when its projection to the surface preserves orientation. At a
point of a coupon, the upward vertical vector is on the front side of the coupon, the side of
the framing vectors of the ribbons attached to it, if and only if the differential of the
projection of the coupon to the surface, read in the charts, has positive determinant there. -/
theorem front_up_iff (D : SurfaceDiagram U A B) (c : Fin D.graph.coupons) (q : ℝ × ℝ) :
    0 < det3 (spaceDeriv (D.plaque c) q (1, 0)) (spaceDeriv (D.plaque c) q (0, 1)) (0, 0, 1) ↔
      0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun y => (D.plaque c y).1) q :
        ℝ × ℝ →L[ℝ] ℝ × ℝ).det := by
  have e : det3 (spaceDeriv (D.plaque c) q (1, 0)) (spaceDeriv (D.plaque c) q (0, 1))
      (0, 0, 1) = (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun y => (D.plaque c y).1) q :
        ℝ × ℝ →L[ℝ] ℝ × ℝ).det := by
    refine Eq.trans ?_ (det_plane _).symm
    simp only [det3, spaceDeriv, mul_one, mul_zero, sub_zero, add_zero]
    exact sub_right_inj.2 (mul_comm _ _)
  rw [e]

/-! ### The crossing, ribbon by ribbon -/

omit [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] in
/-- A crossing, Figure 3: over the open square of the plane, for two colours `X` and `Y`, there
is a diagram of two ribbons without coupons, of the colours `X` and `Y`, that exchange their
places. Each ribbon is at the height `s` at the parameter `s`. The ribbon of colour `X` starts
at a smaller second coordinate than the ribbon of colour `Y`, each ends over the point where
the other starts, and wherever the two are over the same second coordinate the ribbon of
colour `X` has the larger first coordinate: seen from large first coordinate, it crosses in
front of the ribbon of colour `Y`. -/
theorem exists_crossing_in_front (X Y : C) :
    ∃ (A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) openSquareOpens C)
      (D : SurfaceDiagram openSquareOpens A B) (r r' : Fin D.graph.ribbons),
      D.graph.ribbons = 2 ∧ D.graph.coupons = 0 ∧
      D.colouring.ribbon r = X ∧ D.colouring.ribbon r' = Y ∧
      (∀ s : ℝ, (D.strand r s).2 = s ∧ (D.strand r' s).2 = s) ∧
      (D.strand r 0).1.2 < (D.strand r' 0).1.2 ∧
      (D.strand r 1).1 = (D.strand r' 0).1 ∧ (D.strand r' 1).1 = (D.strand r 0).1 ∧
      ∀ s : ℝ, (D.strand r s).1.2 = (D.strand r' s).1.2 →
        (D.strand r' s).1.1 < (D.strand r s).1.1 := by
  have h0 : crossPos 1 0 = (1 / 2, 1 / 2 - 1 / 4) := crossPos_of_le 1 (by norm_num)
  have h0' : crossPos (-1) 0 = (1 / 2, 1 / 2 - -1 / 4) := crossPos_of_le (-1) (by norm_num)
  have h1 : crossPos 1 1 = (1 / 2, 1 / 2 + 1 / 4) := crossPos_of_ge 1 (by norm_num)
  have h1' : crossPos (-1) 1 = (1 / 2, 1 / 2 + -1 / 4) := crossPos_of_ge (-1) (by norm_num)
  refine ⟨_, _, (crossPoints X Y).diagram.toSurface, (0 : Fin 2), (1 : Fin 2), rfl, rfl, rfl, rfl,
    fun s => ⟨rfl, rfl⟩, ?_, ?_, ?_, fun s hs => ?_⟩
  · show (crossPos 1 0).2 < (crossPos (-1) 0).2
    rw [h0, h0']
    norm_num
  · show crossPos 1 1 = crossPos (-1) 0
    rw [h1, h0']
    norm_num
  · show crossPos (-1) 1 = crossPos 1 0
    rw [h1', h0]
    norm_num
  · have hs' : s = 1 / 2 := eq_half_of_crossPos_snd_eq hs
    show (crossPos (-1) s).1 < (crossPos 1 s).1
    rw [hs', crossPos_half, crossPos_half]
    norm_num

/-! ### Coupons near a level -/

omit [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] in
/-- The position in which the source draws a diagram, its coupons lying in `Σ × {1 / 2}` with
their front sides turned up, is a limit of diagrams. For every `ε > 0` there is a diagram over
the open square of the plane with a coupon all of whose points have heights within `ε` of
`1 / 2`, and at every point of which the upward vertical vector is on the front side of the
coupon. -/
theorem exists_coupon_near_level {ε : ℝ} (hε : 0 < ε) :
    ∃ (A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) openSquareOpens C)
      (D : SurfaceDiagram openSquareOpens A B) (c : Fin D.graph.coupons),
      (∀ q ∈ unitSquare, |(D.plaque c q).2 - 1 / 2| < ε) ∧
        ∀ q : ℝ × ℝ, 0 < det3 (spaceDeriv (D.plaque c) q (1, 0))
          (spaceDeriv (D.plaque c) q (0, 1)) (0, 0, 1) := by
  have hb : 0 < min ε 1 := lt_min hε one_pos
  obtain ⟨A, B, D, c, h⟩ : ∃ (A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) openSquareOpens C)
      (D : SurfaceDiagram openSquareOpens A B) (c : Fin D.graph.coupons), ∀ q : ℝ × ℝ,
        D.plaque c q = ((3 / 8 + 1 / 4 * q.1, 1 / 2 + 1 / 4 * q.2), 1 / 2 + min ε 1 / 4 * q.2) :=
    ⟨_, _, (Diagram.sloped (A := Boundary.empty) (B := Boundary.empty) rfl rfl 1 (min ε 1)
      (by simp) hb (min_le_right _ _) (𝟙 _)).toSurface, (0 : Fin 1), fun _ => rfl⟩
  refine ⟨A, B, D, c, fun q hq => ?_, fun q => ?_⟩
  · have h0 : (0 : ℝ) ≤ q.2 := hq.2.1
    have h1 : q.2 ≤ 1 := hq.2.2
    have hbε : min ε 1 ≤ ε := min_le_left _ _
    rw [h q, abs_lt]
    constructor <;> nlinarith
  · have e : D.plaque c = fun y : ℝ × ℝ =>
        ((((slopePlaque 1 (min ε 1) y).1, (slopePlaque 1 (min ε 1) y).2.1),
          (slopePlaque 1 (min ε 1) y).2.2) : (ℝ × ℝ) × ℝ) := funext h
    have hd : DifferentiableAt ℝ (slopePlaque 1 (min ε 1)) q :=
      (contDiff_slopePlaque 1 (min ε 1)).differentiable (by simp) q
    rw [e, spaceDeriv_plane hd, spaceDeriv_plane hd, fderiv_slopePlaque, fderiv_slopePlaque]
    simp only [det3]
    norm_num

/-! ### The orientation of an oriented surface -/

omit [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] in
/-- An oriented atlas orients the surface in the sense of `Manifold.Orientation`, the
orientations of manifolds of any dimension, given by orientations of the tangent spaces. For
every orientation `o₀` of the plane there is an orientation of `M` which, read in the preferred
chart at each point, is `o₀`. -/
theorem exists_orientation_of_isOrientedAtlas [IsManifold 𝓘(ℝ, ℝ × ℝ) 1 M]
    (o₀ : Orientation ℝ (ℝ × ℝ) (Fin (Module.finrank ℝ (ℝ × ℝ)))) :
    ∃ o : Manifold.Orientation 𝓘(ℝ, ℝ × ℝ) M, ∀ x : M, o.toFun x = o₀ := by
  refine ⟨⟨fun _ => o₀, fun x₀ => ?_⟩, fun _ => rfl⟩
  have hmem : (chartAt (ℝ × ℝ) x₀).source ∈ 𝓝 x₀ :=
    (chartAt (ℝ × ℝ) x₀).open_source.mem_nhds (mem_chart_source _ x₀)
  filter_upwards [hmem] with x hx
  have hsrc : chartAt (ℝ × ℝ) x x ∈
      ((chartAt (ℝ × ℝ) x).symm ≫ₕ chartAt (ℝ × ℝ) x₀).source := by
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨(chartAt (ℝ × ℝ) x).map_source (mem_chart_source _ x), ?_⟩
    show (chartAt (ℝ × ℝ) x).symm (chartAt (ℝ × ℝ) x x) ∈ (chartAt (ℝ × ℝ) x₀).source
    rw [(chartAt (ℝ × ℝ) x).left_inv (mem_chart_source _ x)]
    exact hx
  have hdet : 0 < (fderiv ℝ ((chartAt (ℝ × ℝ) x).symm ≫ₕ chartAt (ℝ × ℝ) x₀)
      (chartAt (ℝ × ℝ) x x)).det :=
    IsOrientedAtlas.det_pos _ (chart_mem_atlas _ x) _ (chart_mem_atlas _ x₀) _ hsrc
  have hT : tangentCoordChange 𝓘(ℝ, ℝ × ℝ) x x₀ x =
      fderiv ℝ ((chartAt (ℝ × ℝ) x).symm ≫ₕ chartAt (ℝ × ℝ) x₀) (chartAt (ℝ × ℝ) x x) := by
    rw [tangentCoordChange_def]
    simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, Function.id_comp, Function.comp_id]
    rw [Set.range_id, fderivWithin_univ]
    rfl
  rw [← hT] at hdet
  refine ⟨((tangentCoordChange 𝓘(ℝ, ℝ × ℝ) x x₀ x).toContinuousLinearEquivOfDetNeZero
    hdet.ne').toLinearEquiv, fun v => rfl, ?_⟩
  exact (Orientation.map_eq_iff_det_pos o₀ _ (by simp)).2 hdet

end SurfaceDiagram

end RibbonGraphB
