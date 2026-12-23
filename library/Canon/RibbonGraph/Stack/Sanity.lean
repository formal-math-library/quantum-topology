import Canon.RibbonGraph.Stack
import Canon.RibbonGraph.Isotopy.Sanity
import Canon.Lemmas.RibbonGraph.CouponOrder
import Canon.Lemmas.RibbonGraph.StackLaws
import Canon.Lemmas.RibbonGraph.Stacking

/-!
# Tests for stacking of ribbon diagrams and for diagrams of vertical ribbons

* The retractions of the cube onto its halves and their derivatives.
* The figure of vertical ribbons over a boundary: its value for a boundary with one point, its
  points, tangent vectors and framing vectors.
* Diagrams of vertical ribbons: the vertical ribbon over a point and the empty diagram are
  examples and a coupon is not; over every boundary there is one, any two are isomorphic, and
  they have no coupons.
* Stacks: a coupon stacked below the empty diagram lies in the lower half of the cube and a
  coupon stacked above it in the upper half; a diagram of vertical ribbons is the stack of
  itself with itself; a coupon is not the stack of two empty diagrams.
* Every two composable diagrams have a stack, two stacks of the same diagrams have the same
  figure, stacks of isomorphic diagrams are isomorphic, and stacking is associative and has the
  diagrams of vertical ribbons as units, up to isomorphism.
* Stacking is not commutative up to isomorphism: two coupons of different colours on one ribbon
  cannot be exchanged.
-/

namespace RibbonGraphB

namespace StackSanity

open CategoryTheory MonoidalCategory Set

universe v u

variable {C : Type u} [Category.{v} C]

/-! ### The retractions -/

/-- The retraction onto the lower half halves the height, and the retraction onto the upper
half sends the height `t` to `(1 + t) / 2`; both keep the other two coordinates. -/
theorem squeeze_apply (x y t : ℝ) :
    squeeze false (x, y, t) = (x, y, t / 2) ∧ squeeze true (x, y, t) = (x, y, (1 + t) / 2) := by
  simp [squeeze, level]

/-- The two retractions send the cube onto its lower and upper halves: the bottom face stays,
the top face of the lower copy and the bottom face of the upper copy meet at the height `1 / 2`,
and the top face stays. -/
theorem squeeze_faces (x y : ℝ) :
    squeeze false (x, y, 0) = (x, y, 0) ∧ squeeze false (x, y, 1) = (x, y, 1 / 2) ∧
      squeeze true (x, y, 0) = (x, y, 1 / 2) ∧ squeeze true (x, y, 1) = (x, y, 1) := by
  simp only [squeeze, level]
  norm_num

/-- The derivative of either retraction keeps horizontal vectors and halves the vertical
component. -/
theorem fderiv_squeeze (top : Bool) (p u : ℝ × ℝ × ℝ) :
    fderiv ℝ (squeeze top) p u = (u.1, u.2.1, u.2.2 / 2) := by
  rw [_root_.RibbonGraphB.fderiv_squeeze, squeezeL_apply]

/-! ### The figure of vertical ribbons -/

/-- The figure of vertical ribbons over a boundary with a single point: the vertical segment
over the point, with upward tangent vectors when the direction is `+` and downward ones when it
is `-`, framed by the positive multiples of the framing vector up to vertical vectors. -/
theorem cylinder_single (p : ℝ × ℝ) (hp : p ∈ openSquare) (v : ℝ × ℝ) (hv : v ≠ 0) (X : C)
    (ε : Bool) :
    (Boundary.single p hp v hv X ε).cylinder =
      ({z | ∃ t ∈ Icc (0 : ℝ) 1, ∃ x > (0 : ℝ), ∃ y > (0 : ℝ), ∃ w : ℝ,
        z = ((p.1, p.2, t), (0, 0, x * outward ε), (y * v.1, y * v.2, w), X)}, ∅) := by
  refine Prod.ext ?_ rfl
  ext z
  constructor
  · rintro ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩
    have ha' : a = (p, v, X, ε) := ha
    subst ha'
    exact ⟨t, ht, x, hx, y, hy, w, rfl⟩
  · rintro ⟨t, ht, x, hx, y, hy, w, rfl⟩
    exact ⟨(p, v, X, ε), rfl, t, ht, x, hx, y, hy, w, rfl⟩

/-- Over a boundary without points the figure of vertical ribbons is empty. -/
theorem cylinder_of_pts_eq_empty (A : Boundary C) (h : A.pts = ∅) : A.cylinder = (∅, ∅) := by
  refine Prod.ext ?_ rfl
  ext z
  simp [Boundary.cylinder, h]

/-- Over a point of a boundary the vertical vector `(0, 0, c)` is a tangent vector of the
figure of vertical ribbons exactly when it points upwards for the direction `+` and downwards
for the direction `-`. -/
theorem tangent_mem_cylinder_iff (A : Boundary C) (a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool)
    (ha : a ∈ A.pts) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (c : ℝ) :
    ((a.1.1, a.1.2, t), (0, 0, c), (a.2.1.1, a.2.1.2, 0), a.2.2.1) ∈ A.cylinder.1 ↔
      0 < c * outward a.2.2.2 := by
  constructor
  · rintro ⟨a', ha', t', -, x, hx, y, -, w, h⟩
    have h1 : a.1 = a'.1 := by
      have e1 : a.1.1 = a'.1.1 := congrArg (fun z => z.1.1) h
      have e2 : a.1.2 = a'.1.2 := congrArg (fun z => z.1.2.1) h
      exact Prod.ext e1 e2
    have h2 : a = a' := A.position_injective a ha a' ha' h1
    subst h2
    have h3 : c = x * outward a.2.2.2 := congrArg (fun z => z.2.1.2.2) h
    rw [h3]
    have h4 : outward a.2.2.2 * outward a.2.2.2 = 1 := by cases a.2.2.2 <;> simp [outward]
    nlinarith
  · intro hc
    have h4 : outward a.2.2.2 * outward a.2.2.2 = 1 := by cases a.2.2.2 <;> simp [outward]
    refine ⟨a, ha, t, ht, c * outward a.2.2.2, hc, 1, one_pos, 0, ?_⟩
    have h5 : c * outward a.2.2.2 * outward a.2.2.2 = c := by rw [mul_assoc, h4, mul_one]
    rw [h5, one_mul, one_mul]

/-- Every point of the figure of vertical ribbons lies over a point of the boundary, and its
framing vector is horizontally a positive multiple of the framing vector of that point. -/
theorem exists_of_mem_cylinder (A : Boundary C)
    (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) (hz : z ∈ A.cylinder.1) :
    ∃ a ∈ A.pts, (z.1.1, z.1.2.1) = a.1 ∧ z.1.2.2 ∈ Icc (0 : ℝ) 1 ∧ z.2.2.2 = a.2.2.1 ∧
      ∃ y > (0 : ℝ), (z.2.2.1.1, z.2.2.1.2.1) = y • a.2.1 := by
  obtain ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩ := hz
  exact ⟨a, ha, rfl, ht, rfl, y, hy, rfl⟩

/-- The figure of vertical ribbons retracted to a half of the cube: the same ribbons between
the heights of that half. -/
theorem cylinder_map_squeeze (A : Boundary C) (top : Bool) :
    (A.cylinder.map (squeeze top)).1 =
      {z | ∃ a ∈ A.pts, ∃ t ∈ Icc (0 : ℝ) 1, ∃ x > (0 : ℝ), ∃ y > (0 : ℝ), ∃ w : ℝ,
        z = ((a.1.1, a.1.2, (level top + t) / 2), (0, 0, x * outward a.2.2.2),
          (y * a.2.1.1, y * a.2.1.2, w), a.2.2.1)} := by
  ext z
  constructor
  · rintro ⟨z', ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩, rfl⟩
    refine ⟨a, ha, t, ht, x / 2, by positivity, y, hy, w / 2, ?_⟩
    simp only [fderiv_squeeze, squeeze, Prod.mk.injEq, true_and, and_true]
    ring
  · rintro ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩
    refine ⟨((a.1.1, a.1.2, t), (0, 0, 2 * x * outward a.2.2.2),
      (y * a.2.1.1, y * a.2.1.2, 2 * w), a.2.2.1),
      ⟨a, ha, t, ht, 2 * x, by positivity, y, hy, 2 * w, rfl⟩, ?_⟩
    simp only [fderiv_squeeze, squeeze, Prod.mk.injEq, true_and, and_true]
    constructor <;> ring

variable [MonoidalCategory C] [RightRigidCategory C]

/-! ### Diagrams of vertical ribbons -/

/-- The diagram of one vertical ribbon over a point consists of vertical ribbons. -/
theorem isVertical_vertical (p : ℝ × ℝ) (hp : p ∈ openSquare) (v : ℝ × ℝ) (hv : v ≠ 0)
    (X : C) (ε : Bool) : (Diagram.vertical p hp v hv X ε).IsVertical := by
  unfold Diagram.IsVertical
  rw [Diagram.vertical_figure, cylinder_single]

/-- Over a boundary without points the diagram with no ribbon and no coupon consists of
vertical ribbons. -/
theorem isVertical_void {A : Boundary C} (hA : A.pts = ∅) : (Diagram.void hA hA).IsVertical := by
  unfold Diagram.IsVertical
  rw [cylinder_of_pts_eq_empty A hA, Diagram.void_figure]

/-- A diagram of vertical ribbons has no coupons. -/
theorem coupons_eq_zero_of_isVertical {A : Boundary C} {E : Diagram A A} (h : E.IsVertical) :
    E.graph.coupons = 0 := by
  by_contra h0
  have h1 : (unitSquare.domRestrict (E.plaque ⟨0, Nat.pos_of_ne_zero h0⟩),
      Arrow.mk (E.colouring.coupon ⟨0, Nat.pos_of_ne_zero h0⟩)) ∈ E.figure.2 := ⟨_, rfl⟩
  rw [h] at h1
  exact h1

/-- A coupon is not a diagram of vertical ribbons. -/
theorem not_isVertical_floating {A : Boundary C} (hA : A.pts = ∅) (f : 𝟙_ C ⟶ 𝟙_ C) :
    ¬ (Diagram.floating hA hA f).IsVertical := fun h => by
  have h1 := coupons_eq_zero_of_isVertical h
  exact one_ne_zero h1

/-- Over every boundary there is a diagram of vertical ribbons. -/
theorem exists_isVertical (A : Boundary C) : ∃ E : Diagram A A, E.IsVertical :=
  A.exists_isVertical

/-- Two diagrams of vertical ribbons over the same boundary are isomorphic. -/
theorem isomorphic_of_isVertical {A : Boundary C} {E E' : Diagram A A} (h : E.IsVertical)
    (h' : E'.IsVertical) : E.Isomorphic E' :=
  h.isomorphic h'

/-- A diagram of vertical ribbons has, over every point of its boundary and at every height, a
point of a ribbon with the colour of that point. -/
theorem exists_mem_figure_of_isVertical {A : Boundary C} {E : Diagram A A} (h : E.IsVertical)
    (a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) (ha : a ∈ A.pts) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ((a.1.1, a.1.2, t), (0, 0, outward a.2.2.2), (a.2.1.1, a.2.1.2, 0), a.2.2.1) ∈
      E.figure.1 := by
  rw [h]
  exact ⟨a, ha, t, ht, 1, one_pos, 1, one_pos, 0, by simp⟩

/-! ### Stacks -/

variable {A B D : Boundary C}

/-- A coupon stacked below the diagram with no ribbon and no coupon: the coupon is retracted to
the lower half of the cube, where its corner is at half its height and it is half as high. -/
theorem isStack_floatingRect_void (hA : A.pts = ∅) (hB : B.pts = ∅) (hD : D.pts = ∅)
    (o : ℝ × ℝ × ℝ) (w h : ℝ) (hw : 0 < w) (hh : 0 < h) (ho : o ∈ openCube)
    (ho' : (o.1, o.2.1 + w, o.2.2 + h) ∈ openCube) (f : 𝟙_ C ⟶ 𝟙_ C)
    (ho₁ : (o.1, o.2.1, o.2.2 / 2) ∈ openCube)
    (ho₁' : (o.1, o.2.1 + w, o.2.2 / 2 + h / 2) ∈ openCube) :
    (Diagram.floatingRect hA hB o w h hw hh ho ho' f).IsStack (Diagram.void hB hD)
      (Diagram.floatingRect hA hD (o.1, o.2.1, o.2.2 / 2) w (h / 2) hw (half_pos hh) ho₁ ho₁'
        f) := by
  unfold Diagram.IsStack
  rw [Diagram.floatingRect_figure, Diagram.floatingRect_figure, Diagram.void_figure]
  refine ⟨by simp [Figure.map], ?_⟩
  simp only [Figure.map, image_singleton, image_empty, union_empty, singleton_eq_singleton_iff,
    Prod.mk.injEq, and_true]
  funext q
  simp only [Function.comp_apply, Set.domRestrict, squeeze, level, flatPlaque,
    Bool.false_eq_true, if_false, Prod.mk.injEq, true_and]
  ring

/-- A coupon stacked above the diagram with no ribbon and no coupon: the coupon is retracted to
the upper half of the cube. -/
theorem isStack_void_floatingRect (hA : A.pts = ∅) (hB : B.pts = ∅) (hD : D.pts = ∅)
    (o : ℝ × ℝ × ℝ) (w h : ℝ) (hw : 0 < w) (hh : 0 < h) (ho : o ∈ openCube)
    (ho' : (o.1, o.2.1 + w, o.2.2 + h) ∈ openCube) (f : 𝟙_ C ⟶ 𝟙_ C)
    (ho₁ : (o.1, o.2.1, (1 + o.2.2) / 2) ∈ openCube)
    (ho₁' : (o.1, o.2.1 + w, (1 + o.2.2) / 2 + h / 2) ∈ openCube) :
    (Diagram.void hA hB).IsStack (Diagram.floatingRect hB hD o w h hw hh ho ho' f)
      (Diagram.floatingRect hA hD (o.1, o.2.1, (1 + o.2.2) / 2) w (h / 2) hw (half_pos hh) ho₁
        ho₁' f) := by
  unfold Diagram.IsStack
  rw [Diagram.floatingRect_figure, Diagram.floatingRect_figure, Diagram.void_figure]
  refine ⟨by simp [Figure.map], ?_⟩
  simp only [Figure.map, image_singleton, image_empty, empty_union, singleton_eq_singleton_iff,
    Prod.mk.injEq, and_true]
  funext q
  simp only [Function.comp_apply, Set.domRestrict, squeeze, level, flatPlaque, if_true,
    Prod.mk.injEq, true_and]
  ring

/-- A diagram of vertical ribbons is the stack of itself with itself: the two halves of every
ribbon are merged into one ribbon. -/
theorem isStack_of_isVertical {E : Diagram A A} (h : E.IsVertical) : E.IsStack E E := by
  unfold Diagram.IsStack
  rw [h]
  constructor
  · rw [cylinder_map_squeeze, cylinder_map_squeeze]
    ext z
    constructor
    · rintro ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩
      by_cases h2 : t ≤ 1 / 2
      · refine Or.inl ⟨a, ha, 2 * t, ⟨by linarith [ht.1], by linarith⟩, x, hx, y, hy, w, ?_⟩
        simp [level]
      · push Not at h2
        refine Or.inr ⟨a, ha, 2 * t - 1, ⟨by linarith, by linarith [ht.2]⟩, x, hx, y, hy, w, ?_⟩
        simp [level]
    · rintro (⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩ | ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩)
      · refine ⟨a, ha, (level false + t) / 2, ?_, x, hx, y, hy, w, rfl⟩
        simp only [level, Bool.false_eq_true, if_false, mem_Icc]
        constructor <;> linarith [ht.1, ht.2]
      · refine ⟨a, ha, (level true + t) / 2, ?_, x, hx, y, hy, w, rfl⟩
        simp only [level, if_true, mem_Icc]
        constructor <;> linarith [ht.1, ht.2]
  · simp [Figure.map, Boundary.cylinder]

/-- The stack of a vertical ribbon with itself is the vertical ribbon. -/
theorem isStack_vertical (p : ℝ × ℝ) (hp : p ∈ openSquare) (v : ℝ × ℝ) (hv : v ≠ 0) (X : C)
    (ε : Bool) :
    (Diagram.vertical p hp v hv X ε).IsStack (Diagram.vertical p hp v hv X ε)
      (Diagram.vertical p hp v hv X ε) :=
  isStack_of_isVertical (isVertical_vertical p hp v hv X ε)

/-- A coupon is not the stack of two diagrams without coupons. -/
theorem not_isStack_void_floating (hA : A.pts = ∅) (hB : B.pts = ∅) (hD : D.pts = ∅)
    (f : 𝟙_ C ⟶ 𝟙_ C) :
    ¬ (Diagram.void hA hB).IsStack (Diagram.void hB hD) (Diagram.floating hA hD f) := by
  intro h
  have h1 : (unitSquare.domRestrict Diagram.midPlaque, Arrow.mk f) ∈
      (Diagram.floating hA hD f).figure.2 := ⟨(0 : Fin 1), rfl⟩
  rw [h.2] at h1
  simp [Figure.map, Diagram.void_figure] at h1

/-- Every two diagrams, the top of the first being the bottom of the second, have a stack. -/
theorem exists_isStack (F : Diagram A B) (G : Diagram B D) : ∃ H : Diagram A D, F.IsStack G H :=
  F.exists_isStack G

/-- Two stacks of the same two diagrams have the same figure, and so they are isomorphic. -/
theorem figure_eq_of_isStack {F : Diagram A B} {G : Diagram B D} {H H' : Diagram A D}
    (h : F.IsStack G H) (h' : F.IsStack G H') : H.figure = H'.figure ∧ H.Isomorphic H' :=
  ⟨Prod.ext (h.1.trans h'.1.symm) (h.2.trans h'.2.symm), h.isomorphic h'⟩

/-- Every point of a ribbon of a stack lies in the lower half of the cube and comes from the
first diagram, or lies in the upper half and comes from the second. -/
theorem height_of_mem_figure_of_isStack {F : Diagram A B} {G : Diagram B D} {H : Diagram A D}
    (h : F.IsStack G H) (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C)
    (hz : z ∈ H.figure.1) :
    (∃ z' ∈ F.figure.1, z.1 = (z'.1.1, z'.1.2.1, z'.1.2.2 / 2) ∧ z.2.2.2 = z'.2.2.2) ∨
      ∃ z' ∈ G.figure.1, z.1 = (z'.1.1, z'.1.2.1, (1 + z'.1.2.2) / 2) ∧ z.2.2.2 = z'.2.2.2 := by
  rw [h.1] at hz
  rcases hz with ⟨z', hz', rfl⟩ | ⟨z', hz', rfl⟩
  · exact Or.inl ⟨z', hz', by simp [squeeze, level], rfl⟩
  · exact Or.inr ⟨z', hz', by simp [squeeze, level], rfl⟩

/-- Stacking is compatible with isomorphism: stacks of isomorphic diagrams are isomorphic. -/
theorem isomorphic_of_isStack_of_isomorphic {F F' : Diagram A B} {G G' : Diagram B D}
    {H H' : Diagram A D} (hF : F.Isomorphic F') (hG : G.Isomorphic G') (h : F.IsStack G H)
    (h' : F'.IsStack G' H') : H.Isomorphic H' := by
  obtain ⟨K, hK⟩ := F'.exists_isStack G
  exact Relation.EqvGen.trans _ _ _ (hF.stack_left h hK) (hG.stack_right hK h')

/-- Stacking a diagram of vertical ribbons over its top on a diagram, or a diagram on a diagram
of vertical ribbons over its bottom, gives a diagram isomorphic to it. -/
theorem isomorphic_of_isStack_unit (F : Diagram A B) (E : Diagram A A) (E' : Diagram B B)
    (hE : E.IsVertical) (hE' : E'.IsVertical) (H H' : Diagram A B)
    (h : E.IsStack F H) (h' : F.IsStack E' H') : H.Isomorphic F ∧ H'.Isomorphic F :=
  ⟨Diagram.isomorphic_of_cylinder_isStack E F H hE h,
    Diagram.isomorphic_of_isStack_cylinder F E' H' hE' h'⟩

/-- The two ways of stacking three diagrams give isomorphic diagrams. -/
theorem isomorphic_of_isStack_isStack {A' : Boundary C} (F : Diagram A B) (G : Diagram B D)
    (K : Diagram D A') (FG : Diagram A D) (GK : Diagram B A') (H H' : Diagram A A')
    (h1 : F.IsStack G FG) (h2 : G.IsStack K GK) (h3 : FG.IsStack K H) (h4 : F.IsStack GK H') :
    H.Isomorphic H' :=
  Diagram.isomorphic_of_isStack_assoc F G K FG H GK H' h1 h3 h2 h4

/-- Stacking is not commutative, even up to isomorphism. For two different endomorphisms `f`
and `g` of an object, a stack of the diagram of `f` below the diagram of `g` is not isomorphic
to a stack of the diagram of `g` below the diagram of `f`: in the first the ribbon that starts
at the bottom ends on the coupon coloured by `f`, in the second on the coupon coloured by
`g`. -/
theorem not_isomorphic_of_isStack_elementary {X : C} (f g : X ⟶ X) (hfg : f ≠ g)
    (H H' : Diagram (Boundary.single (1 / 2, 1 / 2) half_mem_openSquare (1, 0) (by simp) X true)
      (Boundary.single (1 / 2, 1 / 2) half_mem_openSquare (1, 0) (by simp) X true))
    (h : (Diagram.elementary f).IsStack (Diagram.elementary g) H)
    (h' : (Diagram.elementary g).IsStack (Diagram.elementary f) H') : ¬ H.Isomorphic H' :=
  Diagram.not_isomorphic_of_isStack_elementary hfg h h'

end StackSanity

end RibbonGraphB
