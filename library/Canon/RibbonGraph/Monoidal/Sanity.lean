/-
Tests of the monoidal structure, the duals, the braiding and the twist of coloured ribbon
diagrams over the square (Cooke, Excision of skein categories and factorisation homology,
Remark 1.7).
-/
import Canon.RibbonGraph.Monoidal
import Canon.RibbonGraph.Isotopy.Sanity
import Canon.TensorCat.Ribbon
import Canon.Lemmas.RibbonGraph.StructureDiagrams
import Canon.Lemmas.RibbonGraph.MonoidalStructure
import Canon.Lemmas.RibbonGraph.RigidStructure
import Canon.Lemmas.RibbonGraph.BalanceStructure
import Canon.Lemmas.RibbonGraph.RibbonLaw
import Canon.Lemmas.RibbonGraph.Cylinder.SquareLink
import Canon.Lemmas.RibbonGraph.StructureUnique

/-!
# Tests of the ribbon structure of ribbon diagrams over the square

The tests compute the blocks and the paths of blocks that carry the structure morphisms, the tensor
product and the duals of objects, the arcs of the caps and the cups with their framings and their
admissible pushes, and the positions of the ribbons of the structure figures. They show that each
figure that defines a structure morphism is the figure of a diagram between the expected objects,
for every object, and derive the first consequences of the two conditions
`RibbonGraphB.RibbonCat.IsCrossingTwist.IsJuxtaposition` and
`RibbonGraphB.RibbonCat.IsCrossingTwist`. The last parts show that the two conditions leave no
choice: each structure morphism is the morphism of every diagram with the prescribed figure, so two
structures that satisfy a condition agree; the paths of blocks chosen for the structure morphisms
may be replaced by homotopic paths, since diagrams of tubes along homotopic paths are isomorphic;
and the caps and the cups do not depend on the admissible push of their arcs. One part gives the
example of the source: over every commutative ring, juxtaposition with the straight slides as
associator and unitors, the crossings, the caps and the cups of arcs and the full turn are a
monoidal structure, a braiding, duals and a twist on the ribbon diagrams, they satisfy the two
conditions, the twist is a ribbon structure, and the two halves of the juxtaposition fill the
square. One part states the senses of the example in terms of its figures: the first factor of a
braiding crosses in front, through the front half, while the second crosses through the whole back
half, and the full turn goes from the first coordinate direction towards the second, after the block
has shrunk to half its size; and this sense is the one that the side of the crossing demands, since
the full turn of the square, followed on its two halves, is homotopic to the crossing of the two
halves run twice and followed by their own full turns. One part gives structures that fail, over a
ring with one element: the structure with the two halves exchanged and the structure in which every
object is its own dual. The last part places the square among the cylinders of the source: a
structure of the square that satisfies one of the two conditions is given by the same diagrams as a
structure of the cylinder over the open unit interval that satisfies the condition which is defined
for the cylinder over every 1-manifold (`RibbonGraphB.SurfaceRibbonCat.IsCylinderJuxtaposition`,
`RibbonGraphB.SurfaceRibbonCat.IsCylinderRibbon`). -/

namespace RibbonGraphB

open CategoryTheory MonoidalCategory Set

open scoped _root_.ContDiff

universe w v u

section Blocks

/-- The retraction `l` halves the second coordinate. -/
theorem lHalf_app (p : ℝ × ℝ) : Block.lHalf.app p = (p.1, p.2 / 2) := by
  rw [Block.lHalf, Block.app_rect]
  ext <;> simp
  ring

/-- The retraction `r` halves the second coordinate and moves it into the second half. -/
theorem rHalf_app (p : ℝ × ℝ) : Block.rHalf.app p = (p.1, (1 + p.2) / 2) := by
  rw [Block.rHalf, Block.app_rect]
  ext <;> simp
  ring

/-- The retraction onto the front half moves the first coordinate into `(1 / 2, 1)`. -/
theorem front_app (p : ℝ × ℝ) : Block.front.app p = ((1 + p.1) / 2, p.2) := by
  rw [Block.front, Block.app_rect]
  ext <;> simp
  ring

/-- The retraction onto the back half halves the first coordinate. -/
theorem back_app (p : ℝ × ℝ) : Block.back.app p = (p.1 / 2, p.2) := by
  rw [Block.back, Block.app_rect]
  ext <;> simp
  ring

/-- The two retractions have disjoint images of the open square. -/
theorem lHalf_app_ne_rHalf_app {p q : ℝ × ℝ} (hp : p ∈ openSquare) (hq : q ∈ openSquare) :
    Block.lHalf.app p ≠ Block.rHalf.app q := by
  rw [lHalf_app, rHalf_app]
  simp only [openSquare, mem_prod, mem_Ioo] at hp hq
  intro h
  have h2 := congrArg Prod.snd h
  simp only at h2
  linarith [hp.2.2, hq.2.1]

/-- A straight path of blocks rests at its first block up to the height `1 / 3`. -/
theorem slide_start (m m' : Block) {t : ℝ} (ht : t ≤ 1 / 3) : Block.slide m m' t = m :=
  Block.slide_of_le ht

/-- A straight path of blocks rests at its last block from the height `2 / 3` on. -/
theorem slide_end (m m' : Block) {t : ℝ} (ht : 2 / 3 ≤ t) : Block.slide m m' t = m' :=
  Block.slide_of_ge ht

/-- Half-way up, a straight path of blocks is at the midpoint of its two blocks. -/
theorem slide_half (m m' : Block) :
    Block.slide m m' (1 / 2) = (1 / 2 : ℝ) • m + (1 / 2 : ℝ) • m' := by
  have h : smoothStep (1 / 3) (2 / 3) (1 / 2) = 1 / 2 := by
    have := smoothStep_midpoint (a := 1 / 3) (b := 2 / 3) (by norm_num)
    norm_num at this
    exact this
  rw [Block.slide, h]
  norm_num

/-- A crossing path starts at its first block. -/
theorem cross_zero (h m m' : Block) : Block.cross h m m' 0 = m :=
  Block.slide3_zero _ _ _ _

/-- At the height `2 / 9` the block of a crossing path has been compressed by `h`. -/
theorem cross_two_ninths (h m m' : Block) : Block.cross h m m' (2 / 9) = h.comp m := by
  rw [Block.cross, Block.slide3_of_mem (by norm_num) (by norm_num),
    smoothStep_of_le (by norm_num) (by norm_num)]
  simp

/-- At the height `1 / 3` the block of a crossing path has been compressed by `h`. -/
theorem cross_third (h m m' : Block) : Block.cross h m m' (1 / 3) = h.comp m := by
  rw [Block.cross, Block.slide3_of_mem (by norm_num) (by norm_num),
    smoothStep_of_le (by norm_num) (by norm_num)]
  simp

/-- At the height `2 / 3` the compressed block of a crossing path has moved to its new place. -/
theorem cross_two_thirds (h m m' : Block) : Block.cross h m m' (2 / 3) = h.comp m' := by
  rw [Block.cross, Block.slide3_of_mem (by norm_num) (by norm_num),
    smoothStep_of_ge (by norm_num) (by norm_num)]
  simp

/-- A crossing path ends at its last block. -/
theorem cross_one (h m m' : Block) : Block.cross h m m' 1 = m' :=
  Block.slide3_one _ _ _ _

/-- The square turned by the angle `0` at full size is the identity block. -/
theorem spin_one_zero : Block.spin 1 0 = Block.one := by
  simp [Block.spin, Block.one]

/-- A quarter turn takes the first coordinate direction to the second coordinate direction. -/
theorem spin_quarter_lin : (Block.spin 1 (Real.pi / 2)).lin (1, 0) = (0, 1) := by
  simp [Block.spin, Block.lin]

/-- Scaling and turning the square fixes its centre. -/
theorem spin_app_centre (c φ : ℝ) : (Block.spin c φ).app (1 / 2, 1 / 2) = (1 / 2, 1 / 2) := by
  ext
  · simp only [Block.spin, Block.app_fst]
    ring
  · simp only [Block.spin, Block.app_snd]
    ring

/-- The full turn starts at the identity block. -/
theorem fullTurn_start : Block.fullTurn 0 = Block.one :=
  Block.fullTurn_zero

/-- The full turn ends at the identity block. -/
theorem fullTurn_end : Block.fullTurn 1 = Block.one :=
  Block.fullTurn_one

/-- At the height `2 / 9` the block of the full turn has half its size and has not turned. -/
theorem fullTurn_two_ninths : Block.fullTurn (2 / 9) = Block.spin (1 / 2) 0 := by
  rw [Block.fullTurn, smoothStep_of_ge (by norm_num) (by norm_num),
    smoothStep_of_le (by norm_num) (by norm_num), smoothStep_of_le (by norm_num) (by norm_num)]
  norm_num

/-- At the height `1 / 3` the block of the full turn has half its size and has not turned. -/
theorem fullTurn_third : Block.fullTurn (1 / 3) = Block.spin (1 / 2) 0 := by
  rw [Block.fullTurn, smoothStep_of_ge (by norm_num) (by norm_num),
    smoothStep_of_le (by norm_num) (by norm_num), smoothStep_of_le (by norm_num) (by norm_num)]
  norm_num

/-- Half-way up, the block of the full turn has half its size and has made half a turn: the
first coordinate direction is reversed. -/
theorem fullTurn_half_lin : (Block.fullTurn (1 / 2)).lin (1, 0) = (-(1 / 2), 0) := by
  have h : smoothStep (4 / 9) (5 / 9) (1 / 2) = 1 / 2 := by
    have := smoothStep_midpoint (a := 4 / 9) (b := 5 / 9) (by norm_num)
    norm_num at this
    exact this
  rw [Block.fullTurn, smoothStep_of_ge (by norm_num) (by norm_num),
    smoothStep_of_le (by norm_num) (by norm_num), h]
  have e : (2 : ℝ) * Real.pi * (1 / 2) = Real.pi := by ring
  rw [e]
  simp [Block.spin, Block.lin]
  norm_num

/-- At the middle of the full turn the framing vector of the first coordinate direction, which
then points in the opposite direction, moves towards the negative second coordinate direction:
the full turn goes from the first coordinate direction towards the second. -/
theorem hasDerivAt_fullTurn_lin_half :
    HasDerivAt (fun t => (Block.fullTurn t).lin (1, 0)) (0, -(18 * Real.pi)) (1 / 2) := by
  have hc : (fun t => 1 - (smoothStep (1 / 9) (2 / 9) t - smoothStep (7 / 9) (8 / 9) t) / 2)
      =ᶠ[nhds (1 / 2)] fun _ => 1 / 2 := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (2 / 9 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 7 / 9)] with t ht
    rw [smoothStep_of_ge (by norm_num) ht.1.le, smoothStep_of_le (by norm_num) ht.2.le]
    norm_num
  have h := hasDerivAt_turn_half hc (2 * Real.pi)
  have e : (fun t => (Block.fullTurn t).lin (1, 0)) = fun t =>
      ((1 - (smoothStep (1 / 9) (2 / 9) t - smoothStep (7 / 9) (8 / 9) t) / 2) *
          Real.cos (2 * Real.pi * smoothStep (4 / 9) (5 / 9) t),
        (1 - (smoothStep (1 / 9) (2 / 9) t - smoothStep (7 / 9) (8 / 9) t) / 2) *
          Real.sin (2 * Real.pi * smoothStep (4 / 9) (5 / 9) t)) := by
    funext t
    ext <;> simp [Block.fullTurn, Block.spin, Block.lin]
  rw [e]
  refine h.congr_deriv ?_
  have e2 : 2 * Real.pi / 2 = Real.pi := by ring
  rw [e2, Real.sin_pi, Real.cos_pi]
  ext <;> simp
  ring

/-- At the height `2 / 3` the block of the full turn has half its size and has made one turn. -/
theorem fullTurn_two_thirds : Block.fullTurn (2 / 3) = Block.spin (1 / 2) (2 * Real.pi) := by
  rw [Block.fullTurn, smoothStep_of_ge (by norm_num) (by norm_num),
    smoothStep_of_le (by norm_num) (by norm_num), smoothStep_of_ge (by norm_num) (by norm_num)]
  norm_num

end Blocks

section Objects

variable {C : Type u}

/-- The points of a tensor product: the points of the first object with second coordinate and
second framing component halved, and the points of the second object treated in the same way
and moved into the half `y > 1 / 2`. -/
theorem mem_tensor_pts (A B : Boundary C) (z : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) :
    z ∈ (A.tensor B).pts ↔
      (∃ a ∈ A.pts, z = ((a.1.1, a.1.2 / 2), (a.2.1.1, a.2.1.2 / 2), a.2.2)) ∨
        ∃ b ∈ B.pts, z = ((b.1.1, (1 + b.1.2) / 2), (b.2.1.1, b.2.1.2 / 2), b.2.2) :=
  Boundary.mem_tensor_pts_iff A B z

/-- The tensor product of the object with one point at the centre of the square and of the
empty object has its point at `(1 / 2, 1 / 4)`: the first factor goes to the half `y < 1 / 2`. -/
theorem tensor_point_empty {D : Type} (X : D) (h : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ openSquare) :
    (((1 / 2 : ℝ), (1 / 4 : ℝ)), ((1 : ℝ), (0 : ℝ)), X, true) ∈
      ((Boundary.point (1 / 2, 1 / 2) h X true).tensor Boundary.empty).pts := by
  rw [mem_tensor_pts]
  refine Or.inl ⟨_, rfl, ?_⟩
  norm_num

/-- The tensor product of the empty object and of the object with one point at the centre of
the square has its point at `(1 / 2, 3 / 4)`: the second factor goes to the half `y > 1 / 2`. -/
theorem tensor_empty_point {D : Type} (X : D) (h : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ openSquare) :
    (((1 / 2 : ℝ), (3 / 4 : ℝ)), ((1 : ℝ), (0 : ℝ)), X, true) ∈
      (Boundary.empty.tensor (Boundary.point (1 / 2, 1 / 2) h X true)).pts := by
  rw [mem_tensor_pts]
  refine Or.inr ⟨_, rfl, ?_⟩
  norm_num

/-- The tensor product with the empty object is the object retracted into one half, which is
not the object itself: the tensor product of objects is not strictly unital. -/
theorem tensor_empty_ne (p : ℝ × ℝ) (hp : p ∈ openSquare) (X : C) (d : Bool) :
    (Boundary.point p hp X d).tensor Boundary.empty ≠ Boundary.point p hp X d := by
  intro h
  have h1 : ((p.1, p.2 / 2), ((1 : ℝ), (0 : ℝ) / 2), X, d) ∈
      ((Boundary.point p hp X d).tensor Boundary.empty).pts := by
    rw [mem_tensor_pts]
    exact Or.inl ⟨_, rfl, rfl⟩
  rw [h] at h1
  have h2 : (p.1, p.2 / 2) = p := congrArg Prod.fst h1
  have h3 : p.2 / 2 = p.2 := congrArg Prod.snd h2
  simp only [openSquare, mem_prod, mem_Ioo] at hp
  linarith [hp.2.1]

/-- The two bracketings of a triple tensor product are different objects: in the first the
first factor lies below `y = 1 / 4`, in the second it reaches up to `y = 1 / 2`. -/
theorem tensor_assoc_ne (p : ℝ × ℝ) (hp : p ∈ openSquare) (X : C) (d : Bool) :
    ((Boundary.point p hp X d).tensor Boundary.empty).tensor Boundary.empty ≠
      (Boundary.point p hp X d).tensor (Boundary.empty.tensor Boundary.empty) := by
  intro h
  have h1 : ((p.1, p.2 / 2), ((1 : ℝ), (0 : ℝ) / 2), X, d) ∈
      ((Boundary.point p hp X d).tensor (Boundary.empty.tensor Boundary.empty)).pts := by
    rw [mem_tensor_pts]
    exact Or.inl ⟨_, rfl, rfl⟩
  rw [← h, mem_tensor_pts] at h1
  rcases h1 with ⟨a, ha, h1⟩ | ⟨b, hb, -⟩
  · rw [mem_tensor_pts] at ha
    rcases ha with ⟨a', ha', rfl⟩ | ⟨b, hb, -⟩
    · have e : a' = (p, (1, 0), X, d) := ha'
      subst e
      have h2 : p.2 / 2 = p.2 / 2 / 2 := congrArg (fun z => z.1.2) h1
      simp only [openSquare, mem_prod, mem_Ioo] at hp
      linarith [hp.2.1]
    · exact hb
  · exact hb

/-- The number of points of a tensor product is the sum of the numbers of points. -/
theorem ncard_tensor_pts (A B : Boundary C) :
    (A.tensor B).pts.ncard = A.pts.ncard + B.pts.ncard := by
  have hinj : ∀ m : Block, m.det ≠ 0 → Function.Injective (Boundary.movePt (C := C) m) := by
    intro m hm a b h
    have h1 : m.app a.1 = m.app b.1 := congrArg Prod.fst h
    have h2 : m.lin a.2.1 = m.lin b.2.1 := congrArg (fun z => z.2.1) h
    have h3 : a.2.2 = b.2.2 := congrArg (fun z => z.2.2) h
    exact Prod.ext (Block.app_injective hm h1) (Prod.ext (Block.lin_injective hm h2) h3)
  have hdisj : Disjoint (Boundary.movePt Block.lHalf '' A.pts)
      (Boundary.movePt Block.rHalf '' B.pts) := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, h⟩
    exact lHalf_app_ne_rHalf_app (A.mem_openSquare a ha) (B.mem_openSquare b hb)
      (congrArg Prod.fst h).symm
  have hl : Block.lHalf.det ≠ 0 := by norm_num [Block.lHalf, Block.det_rect]
  have hr : Block.rHalf.det ≠ 0 := by norm_num [Block.rHalf, Block.det_rect]
  show (Boundary.movePt Block.lHalf '' A.pts ∪ Boundary.movePt Block.rHalf '' B.pts).ncard = _
  rw [Set.ncard_union_eq hdisj (A.finite.image _) (B.finite.image _),
    Set.ncard_image_of_injective _ (hinj _ hl), Set.ncard_image_of_injective _ (hinj _ hr)]

/-- The points of the dual of an object are the points of the object with the opposite
directions. -/
theorem mem_dual_pts (A : Boundary C) (p v : ℝ × ℝ) (X : C) (d : Bool) :
    (p, v, X, d) ∈ A.dual.pts ↔ (p, v, X, !d) ∈ A.pts := by
  constructor
  · rintro ⟨a, ha, h⟩
    obtain ⟨p', v', X', d'⟩ := a
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    simpa using ha
  · intro h
    exact ⟨(p, v, X, !d), h, by simp⟩

/-- The dual of the dual of an object is the object. -/
theorem dual_dual (A : Boundary C) : A.dual.dual = A := by
  apply Boundary.eq_of_pts_eq
  ext ⟨p, v, X, d⟩
  rw [mem_dual_pts, mem_dual_pts, Bool.not_not]

/-- The dual of the empty object is the empty object. -/
theorem dual_empty : (Boundary.empty : Boundary C).dual = Boundary.empty := by
  apply Boundary.eq_of_pts_eq
  simp [Boundary.dual, Boundary.empty]

/-- The dual of an object with one point is the object with the same point directed the other
way. -/
theorem dual_point (p : ℝ × ℝ) (hp : p ∈ openSquare) (X : C) (d : Bool) :
    (Boundary.point p hp X d).dual = Boundary.point p hp X (!d) :=
  Boundary.dual_point_eq p hp X d

/-- The dual of a tensor product is the tensor product of the duals, in the same order: taking
duals does not move the points. -/
theorem dual_tensor (A B : Boundary C) : (A.tensor B).dual = A.dual.tensor B.dual := by
  apply Boundary.eq_of_pts_eq
  ext ⟨p, v, X, d⟩
  rw [mem_dual_pts, mem_tensor_pts, mem_tensor_pts]
  constructor
  · rintro (⟨⟨p', v', X', d'⟩, ha, h⟩ | ⟨⟨p', v', X', d'⟩, hb, h⟩)
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, h4⟩ := h
      refine Or.inl ⟨(p', v', X, d), (mem_dual_pts A _ _ _ _).2 (by rw [h4]; exact ha), rfl⟩
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, h4⟩ := h
      refine Or.inr ⟨(p', v', X, d), (mem_dual_pts B _ _ _ _).2 (by rw [h4]; exact hb), rfl⟩
  · rintro (⟨⟨p', v', X', d'⟩, ha, h⟩ | ⟨⟨p', v', X', d'⟩, hb, h⟩)
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact Or.inl ⟨(p', v', X, !d), (mem_dual_pts A _ _ _ _).1 ha, rfl⟩
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact Or.inr ⟨(p', v', X, !d), (mem_dual_pts B _ _ _ _).1 hb, rfl⟩

/-- The tensor product of an object with one point and of its dual has two points, over the
same first coordinate, framed alike and directed in opposite ways: the two ends of the arcs
that give the unit and the counit of the duality. -/
theorem point_tensor_dual_pts (p : ℝ × ℝ) (hp : p ∈ openSquare) (X : C) (d : Bool) :
    ((Boundary.point p hp X d).tensor (Boundary.point p hp X d).dual).pts =
      {((p.1, p.2 / 2), (1, 0), X, d), ((p.1, (1 + p.2) / 2), (1, 0), X, !d)} := by
  rw [dual_point, Boundary.point_tensor_point_pts]

/-- The push by `0` is admissible exactly for the objects whose points have pairwise distinct
first coordinates: their arcs stay in the planes of constant first coordinate. -/
theorem isPush_zero_iff (A : Boundary C) :
    A.IsPush 0 ↔ ∀ a ∈ A.pts, ∀ b ∈ A.pts, a.1.1 = b.1.1 → a = b := by
  constructor
  · intro h a ha b hb hab
    exact h.injOn ha hb (by rw [hab]; simp)
  · intro h
    refine ⟨le_rfl, fun a ha => ?_, fun a ha b hb hab => ?_⟩
    · have := A.mem_openSquare a ha
      simp only [openSquare, mem_prod, mem_Ioo] at this
      simpa using this.1.2
    · rcases hab with hlt | ⟨he, hlt⟩
      · simpa using hlt
      · rw [h a ha b hb he] at hlt
        exact absurd hlt (lt_irrefl _)

/-- Every object has an admissible push for its arcs. -/
theorem exists_isPush (A : Boundary C) : ∃ c, A.IsPush c :=
  A.exists_isPush

/-- An admissible push is positive when two points of the object have the same first
coordinate, and then the arc of the point with the larger second coordinate is pushed
further. -/
theorem pos_of_isPush {A : Boundary C} {c : ℝ} (hc : A.IsPush c)
    {a b : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} (ha : a ∈ A.pts) (hb : b ∈ A.pts)
    (hab : a.1.1 = b.1.1) (hlt : a.1.2 < b.1.2) :
    0 < c ∧ a.1.1 + c * a.1.2 < b.1.1 + c * b.1.2 := by
  have h := hc.2.2 a ha b hb (Or.inr ⟨hab, hlt⟩)
  refine ⟨?_, h⟩
  rw [hab] at h
  by_contra hle
  nlinarith [hc.1]

/-- The arcs over two distinct points of an object, pushed by an admissible number, do not
meet. -/
theorem arc_ne_arc_of_isPush (top : Bool) {A : Boundary C} {c : ℝ} (hc : A.IsPush c)
    {a b : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} (ha : a ∈ A.pts) (hb : b ∈ A.pts) (hab : a ≠ b)
    (s s' : ℝ) : arc top c a.1 s ≠ arc top c b.1 s' := fun h =>
  hab (hc.injOn ha hb (arc_push_eq_of_eq (A.mem_openSquare a ha) (A.mem_openSquare b hb) h))

/-- An object with two points one behind the other: for the tensor product of two objects with
one point each over the centre of the square, whose points are `(1 / 2, 1 / 4)` and
`(1 / 2, 3 / 4)`, the admissible pushes are the numbers strictly between `0` and `2 / 3`. -/
theorem isPush_point_tensor_point_iff (X : C) (d d' : Bool)
    (h : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ openSquare) (c : ℝ) :
    ((Boundary.point (1 / 2, 1 / 2) h X d).tensor (Boundary.point (1 / 2, 1 / 2) h X d')).IsPush
      c ↔ 0 < c ∧ c < 2 / 3 := by
  have hpts := Boundary.point_tensor_point_pts (1 / 2, 1 / 2) h X d d'
  have ha : (((1 / 2 : ℝ), (1 / 2 : ℝ) / 2), ((1 : ℝ), (0 : ℝ)), X, d) ∈
      ((Boundary.point (1 / 2, 1 / 2) h X d).tensor
        (Boundary.point (1 / 2, 1 / 2) h X d')).pts := by
    rw [hpts]
    exact Or.inl rfl
  have hb : (((1 / 2 : ℝ), (1 + (1 / 2 : ℝ)) / 2), ((1 : ℝ), (0 : ℝ)), X, d') ∈
      ((Boundary.point (1 / 2, 1 / 2) h X d).tensor
        (Boundary.point (1 / 2, 1 / 2) h X d')).pts := by
    rw [hpts]
    exact Or.inr rfl
  constructor
  · intro hc
    have h1 := pos_of_isPush hc ha hb rfl (by norm_num)
    have h2 := hc.2.1 _ hb
    simp only [] at h2
    exact ⟨h1.1, by linarith⟩
  · rintro ⟨h0, h1⟩
    refine ⟨h0.le, fun a ha' => ?_, fun a ha' b hb' hab => ?_⟩
    · rw [hpts] at ha'
      rcases ha' with rfl | rfl
      · simp only []
        linarith
      · simp only []
        linarith
    · rw [hpts] at ha' hb'
      rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
      · norm_num at hab
      · simp only []
        linarith
      · norm_num at hab
      · norm_num at hab

end Objects

section Figures

variable {C : Type u} [Category.{v} C]

/-- The positions of the ribbons of a tube: over each point of the object, at each height `t`,
the point moved by the block of that height. -/
theorem image_fst_tubeFigure (A : Boundary C) (P : ℝ → Block) :
    (fun z => z.1) '' (A.tubeFigure P).1 =
      {q | ∃ a ∈ A.pts, ∃ t ∈ Icc (0 : ℝ) 1,
        q = (((P t).app a.1).1, ((P t).app a.1).2, t)} := by
  ext q
  simp only [Boundary.tubeFigure, Figure.map, Boundary.cylinder, mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨_, ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩, rfl⟩, rfl⟩
    exact ⟨a, ha, t, ht, rfl⟩
  · rintro ⟨a, ha, t, ht, rfl⟩
    exact ⟨_, ⟨_, ⟨a, ha, t, ht, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩, rfl⟩

/-- A tube has no coupon. -/
theorem tubeFigure_no_coupon (A : Boundary C) (P : ℝ → Block) : (A.tubeFigure P).2 = ∅ :=
  Boundary.tubeFigure_snd A P

/-- The tube of an object along the constant path at the identity block is the figure of
vertical ribbons over the object. -/
theorem tubeFigure_const_one (A : Boundary C) :
    A.tubeFigure (fun _ => Block.one) = A.cylinder :=
  A.tubeFigure_one

/-- In the braiding of the object with one point at the centre of the square with the empty
object, the ribbon passes through the point `(3 / 4, 1 / 4)` at the height `1 / 3`: the ribbons
of the first factor cross through the front half of the square. -/
theorem braidFigure_front {D : Type} [Category.{0} D] (X : D)
    (h : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ openSquare) :
    ((3 / 4 : ℝ), (1 / 4 : ℝ), (1 / 3 : ℝ)) ∈ (fun z => z.1) ''
      (Boundary.braidFigure (Boundary.point (1 / 2, 1 / 2) h X true) Boundary.empty).1 := by
  have e : (Boundary.braidFigure (Boundary.point (1 / 2, 1 / 2) h X true) Boundary.empty).1 =
      ((Boundary.point (1 / 2, 1 / 2) h X true).tubeFigure
        (Block.cross Block.front Block.lHalf Block.rHalf)).1 ∪
      ((Boundary.empty : Boundary D).tubeFigure
        (Block.cross Block.back Block.rHalf Block.lHalf)).1 := rfl
  rw [e, image_union, image_fst_tubeFigure]
  refine Or.inl ⟨_, rfl, 1 / 3, ⟨by norm_num, by norm_num⟩, ?_⟩
  rw [cross_third, Block.app_comp, lHalf_app, front_app]
  norm_num

/-- In the braiding of the empty object with the object with one point at the centre of the
square, the ribbon passes through the point `(1 / 4, 3 / 4)` at the height `1 / 3`: the ribbons
of the second factor cross through the back half of the square. -/
theorem braidFigure_back {D : Type} [Category.{0} D] (X : D)
    (h : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ openSquare) :
    ((1 / 4 : ℝ), (3 / 4 : ℝ), (1 / 3 : ℝ)) ∈ (fun z => z.1) ''
      (Boundary.braidFigure Boundary.empty (Boundary.point (1 / 2, 1 / 2) h X true)).1 := by
  have e : (Boundary.braidFigure Boundary.empty (Boundary.point (1 / 2, 1 / 2) h X true)).1 =
      ((Boundary.empty : Boundary D).tubeFigure
        (Block.cross Block.front Block.lHalf Block.rHalf)).1 ∪
      ((Boundary.point (1 / 2, 1 / 2) h X true).tubeFigure
        (Block.cross Block.back Block.rHalf Block.lHalf)).1 := rfl
  rw [e, image_union, image_fst_tubeFigure, image_fst_tubeFigure]
  refine Or.inr ⟨_, rfl, 1 / 3, ⟨by norm_num, by norm_num⟩, ?_⟩
  rw [cross_third, Block.app_comp, rHalf_app, back_app]
  norm_num

/-- The profile of the middle of an arc vanishes near the two ends of the arc. -/
theorem arcBump_ends {s : ℝ} (h : s ≤ 1 / 6 ∨ 5 / 6 ≤ s) : arcBump s = 0 :=
  h.elim arcBump_of_le arcBump_of_ge

/-- The profile of the middle of an arc is `1` on the middle third of the parameters. -/
theorem arcBump_middle {s : ℝ} (h : s ∈ Icc (1 / 3 : ℝ) (2 / 3)) : arcBump s = 1 :=
  arcBump_of_mem h

/-- The profile of the middle of an arc takes its values between `0` and `1`. -/
theorem arcBump_mem_Icc (s : ℝ) : arcBump s ∈ Icc (0 : ℝ) 1 :=
  ⟨arcBump_nonneg s, arcBump_le_one s⟩

/-- The two ends of the arcs: the arc starts over `(x, y / 2)`, on the top or the bottom face,
whatever the push. -/
theorem arc_zero (top : Bool) (c : ℝ) (p : ℝ × ℝ) :
    arc top c p 0 = (p.1, p.2 / 2, level top) :=
  arc_start top c p

/-- The arc ends over `(x, (1 + y) / 2)`, on the same face. -/
theorem arc_one (top : Bool) (c : ℝ) (p : ℝ × ℝ) :
    arc top c p 1 = (p.1, (1 + p.2) / 2, level top) :=
  arc_finish top c p

/-- Half-way, the arc is at the height `1 / 2`, in the middle between its two ends, and pushed
to the first coordinate `x + c * y`. -/
theorem arc_half (top : Bool) (c : ℝ) (p : ℝ × ℝ) :
    arc top c p (1 / 2) = (p.1 + c * p.2, p.2 / 2 + 1 / 4, 1 / 2) := by
  have h : smoothStep (1 / 3) (2 / 3) (1 / 2) = 1 / 2 := by
    have := smoothStep_midpoint (a := 1 / 3) (b := 2 / 3) (by norm_num)
    norm_num at this
    exact this
  rw [arc, h, arcBump_of_mem ⟨by norm_num, by norm_num⟩, arcHeight_half]
  refine Prod.ext (by simp) (Prod.ext ?_ ?_)
  · simp only []
    ring
  · cases top
    · simp only [level, outward, Bool.false_eq_true, if_false]
      norm_num
    · simp only [level, outward, if_true]
      norm_num

/-- In its first third the arc is at the distance `s` from the face of its ends, and in its last
third at the distance `1 - s`: there it moves away from the face and back to it with unit
speed. -/
theorem arc_height_legs (top : Bool) (c : ℝ) (p : ℝ × ℝ) {s : ℝ} :
    (s ≤ 1 / 3 → (arc top c p s).2.2 = level top - outward top * s) ∧
      (2 / 3 ≤ s → (arc top c p s).2.2 = level top - outward top * (1 - s)) :=
  ⟨fun h => by simp only [arc, arcHeight_of_le h], fun h => by simp only [arc, arcHeight_of_ge h]⟩

/-- The arc is farthest from the face of its ends half-way only: at every other parameter its
distance from that face is less than `1 / 2`, and between the ends it is positive. -/
theorem arc_height_lt (top : Bool) (c : ℝ) (p : ℝ × ℝ) {s : ℝ} (hs : s ≠ 1 / 2) :
    (level top - (arc top c p s).2.2) * outward top < 1 / 2 ∧
      (s ∈ Ioo (0 : ℝ) 1 → 0 < (level top - (arc top c p s).2.2) * outward top) := by
  have ho : outward top * outward top = 1 := by cases top <;> simp [outward]
  have e : (level top - (arc top c p s).2.2) * outward top = arcHeight s := by
    simp only [arc]
    calc (level top - (level top - outward top * arcHeight s)) * outward top
        = outward top * outward top * arcHeight s := by ring
      _ = arcHeight s := by rw [ho, one_mul]
  rw [e]
  refine ⟨?_, arcHeight_pos⟩
  rcases lt_or_gt_of_ne hs with h | h
  · rw [← arcHeight_half]
    exact arcHeight_lt h le_rfl
  · rw [← arcHeight_half, ← arcHeight_one_sub s]
    exact arcHeight_lt (by linarith) le_rfl

/-- Without a push the arc stays in the plane of constant first coordinate. -/
theorem arc_fst (top : Bool) (p : ℝ × ℝ) (s : ℝ) : (arc top 0 p s).1 = p.1 := by
  simp [arc]

/-- While the arc crosses from one half of the square to the other, its first coordinate is
`x + c * y`. -/
theorem arc_fst_middle (top : Bool) (c : ℝ) (p : ℝ × ℝ) {s : ℝ}
    (hs : s ∈ Icc (1 / 3 : ℝ) (2 / 3)) : (arc top c p s).1 = p.1 + c * p.2 := by
  simp [arc, arcBump_of_mem hs]

/-- Between its ends, the arc over a point of the open square, pushed by a number that is not
negative and keeps it inside the cube, lies in the open cube. -/
theorem arc_mem_openCube (top : Bool) {c : ℝ} (hc : 0 ≤ c) {p : ℝ × ℝ} (hp : p ∈ openSquare)
    (hlt : p.1 + c * p.2 < 1) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : arc top c p s ∈ openCube :=
  arc_mem_openCube_of_mem_Ioo top hc hp hlt hs

/-- The arc does not meet itself. -/
theorem arc_injective (top : Bool) (c : ℝ) (p : ℝ × ℝ) :
    InjOn (arc top c p) (Icc (0 : ℝ) 1) :=
  arc_injOn top c p

/-- The arcs over two points of the open square, with the same push `c`, meet exactly when the
two points have the same number `x + c * y`. In particular, without a push the arcs over two
points with the same first coordinate meet: such arcs have to be pushed apart. -/
theorem exists_arc_eq_arc_iff (top : Bool) (c : ℝ) {p q : ℝ × ℝ} (hp : p ∈ openSquare)
    (hq : q ∈ openSquare) :
    (∃ s ∈ Icc (0 : ℝ) 1, ∃ s' ∈ Icc (0 : ℝ) 1, arc top c p s = arc top c q s') ↔
      p.1 + c * p.2 = q.1 + c * q.2 := by
  constructor
  · rintro ⟨s, -, s', -, h⟩
    exact arc_push_eq_of_eq hp hq h
  · intro h
    have hp' := hp
    have hq' := hq
    simp only [openSquare, mem_prod, mem_Ioo] at hp' hq'
    have hcont : ContinuousOn (smoothStep (1 / 3) (2 / 3)) (Icc (1 / 3 : ℝ) (2 / 3)) :=
      (contDiff_smoothStep _ _).continuous.continuousOn
    have hmem : (q.2 - p.2 + 1) / 2 ∈ Icc (smoothStep (1 / 3) (2 / 3) (1 / 3))
        (smoothStep (1 / 3) (2 / 3) (2 / 3)) := by
      rw [smoothStep_of_le (by norm_num) le_rfl, smoothStep_of_ge (by norm_num) le_rfl]
      constructor <;> linarith [hp'.2.1, hp'.2.2, hq'.2.1, hq'.2.2]
    obtain ⟨s, hs, hσ⟩ := intermediate_value_Icc (by norm_num) hcont hmem
    have hsym := smoothStep_one_sub (a := 1 / 3) (b := 2 / 3) (by norm_num) s
    norm_num at hsym
    refine ⟨s, ⟨by linarith [hs.1], by linarith [hs.2]⟩, 1 - s,
      ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩
    rw [arc, arc, hsym, hσ, arcBump_of_mem hs,
      arcBump_of_mem ⟨by linarith [hs.2], by linarith [hs.1]⟩]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only []
      linarith
    · simp only []
      ring
    · simp only []
      rw [arcHeight_one_sub]

/-- At its lowest or highest point, half-way, the arc moves in the second coordinate direction
with speed `3`. -/
theorem deriv_arc_half (top : Bool) (c : ℝ) (p : ℝ × ℝ) :
    deriv (arc top c p) (1 / 2) = (0, 3, 0) := by
  rw [(hasDerivAt_arc top c p (1 / 2)).deriv, deriv_arcBump_half, deriv_arcHeight_half]
  have h : deriv (smoothStep (1 / 3) (2 / 3)) (1 / 2) = 6 := by
    have h1 := deriv_smoothStep_midpoint (a := 1 / 3) (b := 2 / 3) (by norm_num)
    norm_num at h1
    exact h1
  rw [h]
  norm_num

/-- At its start the arc moves vertically, away from the face of its ends, with speed `1`. -/
theorem deriv_arc_zero (top : Bool) (c : ℝ) (p : ℝ × ℝ) :
    deriv (arc top c p) 0 = (0, 0, -outward top) := by
  have hev : arcBump =ᶠ[nhds (0 : ℝ)] fun _ => 0 := by
    filter_upwards [Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 6)] with s hs
    exact arcBump_of_le (le_of_lt hs)
  rw [(hasDerivAt_arc top c p 0).deriv, deriv_smoothStep_of_lt (by norm_num) (by norm_num),
    hev.deriv_eq, deriv_const, deriv_arcHeight_of_lt (by norm_num)]
  norm_num

/-- At the two ends of an arc its framing is the framing of its point moved into a half of the
square: the second component is halved. -/
theorem arcFraming_ends (v : ℝ × ℝ) :
    arcFraming v 0 = ((Block.lHalf.lin v).1, (Block.lHalf.lin v).2, 0) ∧
      arcFraming v 1 = ((Block.rHalf.lin v).1, (Block.rHalf.lin v).2, 0) := by
  rw [arcFraming_of_le v (by norm_num), arcFraming_of_ge v (by norm_num), Block.lHalf,
    Block.rHalf, Block.lin_rect, Block.lin_rect]
  constructor <;> refine Prod.ext (by simp) (Prod.ext ?_ rfl) <;> simp only [] <;> ring

/-- Half-way, the framing of the arc of a point whose framing has a first component that is
not negative is the first coordinate direction. -/
theorem arcFraming_half_of_nonneg {v : ℝ × ℝ} (h : 0 ≤ v.1) :
    arcFraming v (1 / 2) = (1, 0, 0) := by
  rw [arcFraming_of_mem v ⟨by norm_num, by norm_num⟩, if_pos h]

/-- Half-way, the framing of the arc of a point whose framing has a negative first component is
the opposite of the first coordinate direction. -/
theorem arcFraming_half_of_neg {v : ℝ × ℝ} (h : v.1 < 0) :
    arcFraming v (1 / 2) = (-1, 0, 0) := by
  rw [arcFraming_of_mem v ⟨by norm_num, by norm_num⟩, if_neg (not_le.2 h)]

/-- The arc of a point framed by the first coordinate direction is framed by the first
coordinate direction. -/
theorem arcFraming_fst_dir (s : ℝ) : arcFraming (1, 0) s = (1, 0, 0) :=
  arcFraming_one_zero s

/-- The framing of an arc is horizontal, and its first component keeps the sign of the first
component of the framing of its point: the framing turns to the first coordinate direction on
its own side. -/
theorem arcFraming_sign (v : ℝ × ℝ) (s : ℝ) :
    (arcFraming v s).2.2 = 0 ∧ (0 < v.1 → 0 < (arcFraming v s).1) ∧
      (v.1 < 0 → (arcFraming v s).1 < 0) := by
  have hb0 := arcBump_nonneg s
  have hb1 := arcBump_le_one s
  refine ⟨rfl, fun h => ?_, fun h => ?_⟩
  · show 0 < (1 - arcBump s) * v.1 + arcBump s * (if 0 ≤ v.1 then 1 else -1)
    rw [if_pos h.le]
    rcases eq_or_lt_of_le hb1 with h1 | h1
    · rw [h1]
      norm_num
    · nlinarith [mul_pos (sub_pos.2 h1) h]
  · show (1 - arcBump s) * v.1 + arcBump s * (if 0 ≤ v.1 then 1 else -1) < 0
    rw [if_neg (not_le.2 h)]
    rcases eq_or_lt_of_le hb1 with h1 | h1
    · rw [h1]
      norm_num
    · nlinarith [mul_pos (sub_pos.2 h1) (neg_pos.2 h)]

/-- The framing of the arc of a point with a framing vector that is not zero is nowhere tangent
to the arc. -/
theorem arcFraming_not_tangent (top : Bool) (c : ℝ) (p : ℝ × ℝ) {v : ℝ × ℝ} (hv : v ≠ 0)
    (s : ℝ) : LinearIndependent ℝ ![deriv (arc top c p) s, arcFraming v s] :=
  linearIndependent_deriv_arc_arcFraming top c p hv s

/-- The points of the figure of an arc are the points of the arc. -/
theorem image_fst_arcFigure (top : Bool) (c : ℝ) (p v : ℝ × ℝ) (σ : ℝ) (X : C) :
    (fun z => z.1) '' (arcFigure top c p v σ X).1 = arc top c p '' Icc (0 : ℝ) 1 := by
  ext q
  simp only [arcFigure, mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨s, hs, a, ha, b, hb, e, rfl⟩, rfl⟩
    exact ⟨s, hs, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨_, ⟨s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩

/-- The figure of an arc has no coupon. -/
theorem arcFigure_no_coupon (top : Bool) (c : ℝ) (p v : ℝ × ℝ) (σ : ℝ) (X : C) :
    (arcFigure top c p v σ X).2 = ∅ :=
  rfl

/-- The figure of the arcs over an object with one point is the figure of the arc of the point,
directed against the arc for the direction `+`. -/
theorem arcsFigure_point (top : Bool) (c : ℝ) (p : ℝ × ℝ) (hp : p ∈ openSquare) (X : C)
    (d : Bool) :
    (Boundary.point p hp X d).arcsFigure top c = arcFigure top c p (1, 0) (-outward d) X :=
  Boundary.arcsFigure_point top c p hp X d

/-- The figure of the arcs over the empty object is empty. -/
theorem arcsFigure_empty (top : Bool) (c : ℝ) :
    (Boundary.empty : Boundary C).arcsFigure top c = (∅, ∅) := by
  simp [Boundary.arcsFigure, Boundary.empty]
  rfl

/-- The positions of the ribbons of the arcs over an object: the arcs of its points. -/
theorem image_fst_arcsFigure (top : Bool) (c : ℝ) (A : Boundary C) :
    (fun z => z.1) '' (A.arcsFigure top c).1 = ⋃ a ∈ A.pts, arc top c a.1 '' Icc (0 : ℝ) 1 := by
  simp only [Boundary.arcsFigure, Prod.fst_iSup, iSup_eq_iUnion, image_iUnion,
    image_fst_arcFigure]

/-- The figure of the arcs over an object has no coupon. -/
theorem arcsFigure_no_coupon (top : Bool) (c : ℝ) (A : Boundary C) :
    (A.arcsFigure top c).2 = ∅ := by
  simp only [Boundary.arcsFigure, Prod.snd_iSup, iSup_eq_iUnion, arcFigure_no_coupon,
    iUnion_empty]

end Figures

section Witnesses

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The figure of vertical ribbons over an object is the figure of a diagram from the object to
itself. -/
theorem exists_diagram_vertical (A : Boundary C) : ∃ E : Diagram A A, E.figure = A.cylinder :=
  exists_diagram_cylinder A

/-- Any two diagrams have a juxtaposition: a diagram between the tensor products of their
bottoms and of their tops whose figure is the union of the two figures, each retracted into its
half of the cube. -/
theorem exists_diagram_isTensor {A B A' B' : Boundary C} (F : Diagram A B) (G : Diagram A' B') :
    ∃ H : Diagram (A.tensor A') (B.tensor B'), F.IsTensor G H :=
  F.exists_isTensor G

/-- The figure of the associator is the figure of a diagram from `(A ⊗ B) ⊗ D` to
`A ⊗ (B ⊗ D)`. -/
theorem exists_diagram_assocFigure (A B D : Boundary C) :
    ∃ E : Diagram ((A.tensor B).tensor D) (A.tensor (B.tensor D)),
      E.figure = Boundary.assocFigure A B D :=
  exists_diagram_associator A B D

/-- The figure of the left unitor is the figure of a diagram from `𝟙 ⊗ A` to `A`. -/
theorem exists_diagram_slide_rHalf (A : Boundary C) :
    ∃ E : Diagram (Boundary.empty.tensor A) A,
      E.figure = A.tubeFigure (Block.slide Block.rHalf Block.one) :=
  exists_diagram_leftUnitor A

/-- The figure of the right unitor is the figure of a diagram from `A ⊗ 𝟙` to `A`. -/
theorem exists_diagram_slide_lHalf (A : Boundary C) :
    ∃ E : Diagram (A.tensor Boundary.empty) A,
      E.figure = A.tubeFigure (Block.slide Block.lHalf Block.one) :=
  exists_diagram_rightUnitor A

/-- The figure of the braiding is the figure of a diagram from `A ⊗ B` to `B ⊗ A`. -/
theorem exists_diagram_braidFigure (A B : Boundary C) :
    ∃ E : Diagram (A.tensor B) (B.tensor A), E.figure = Boundary.braidFigure A B :=
  exists_diagram_braiding A B

/-- The figure of the twist is the figure of a diagram from `A` to `A`. -/
theorem exists_diagram_fullTurn (A : Boundary C) :
    ∃ E : Diagram A A, E.figure = A.tubeFigure Block.fullTurn :=
  exists_diagram_twist A

/-- The figure of the arc of the unit of the duality of an object `P` with one point is the
figure of a diagram from the empty object to `P ⊗ Pᘁ`. -/
theorem exists_diagram_arcFigure_true {p : ℝ × ℝ} (hp : p ∈ openSquare) (X : C) (d : Bool) :
    ∃ E : Diagram Boundary.empty
        ((Boundary.point p hp X d).tensor (Boundary.point p hp X d).dual),
      E.figure = arcFigure true 0 p (1, 0) (-outward d) X :=
  exists_diagram_unitArc hp X d

/-- The figure of the arc of the counit of the duality of an object `P` with one point is the
figure of a diagram from `Pᘁ ⊗ P` to the empty object. -/
theorem exists_diagram_arcFigure_false {p : ℝ × ℝ} (hp : p ∈ openSquare) (X : C) (d : Bool) :
    ∃ E : Diagram ((Boundary.point p hp X d).dual.tensor (Boundary.point p hp X d))
        Boundary.empty,
      E.figure = arcFigure false 0 p (1, 0) (-outward d) X :=
  exists_diagram_counitArc hp X d

/-- The figure of the arcs over an object, with both ends on the top face and pushed by an
admissible number, is the figure of a diagram from the unit object to `P ⊗ Pᘁ`. -/
theorem exists_diagram_arcsFigure_true (P : Boundary C) {c : ℝ} (hc : P.IsPush c) :
    ∃ E : Diagram Boundary.empty (P.tensor P.dual), E.figure = P.arcsFigure true c :=
  exists_diagram_arcs true P hc _ _ rfl rfl

/-- The figure of the arcs over an object, with both ends on the bottom face and pushed by an
admissible number, is the figure of a diagram from `Pᘁ ⊗ P` to the unit object. -/
theorem exists_diagram_arcsFigure_false (P : Boundary C) {c : ℝ} (hc : P.IsPush c) :
    ∃ E : Diagram (P.dual.tensor P) Boundary.empty, E.figure = P.arcsFigure false c :=
  exists_diagram_arcs false P hc _ _ rfl rfl

/-- Every object has the diagrams of arcs that the unit and the counit of its duality ask
for: for some admissible push, the arcs with both ends on the top face form a diagram from the
unit object to `P ⊗ Pᘁ`, and the arcs with both ends on the bottom face form a diagram from
`Pᘁ ⊗ P` to the unit object. -/
theorem exists_diagram_arcsFigure (P : Boundary C) :
    ∃ c, P.IsPush c ∧
      (∃ E : Diagram Boundary.empty (P.tensor P.dual), E.figure = P.arcsFigure true c) ∧
        ∃ E : Diagram (P.dual.tensor P) Boundary.empty, E.figure = P.arcsFigure false c := by
  obtain ⟨c, hc⟩ := P.exists_isPush
  exact ⟨c, hc, exists_diagram_arcsFigure_true P hc, exists_diagram_arcsFigure_false P hc⟩

/-- An object with two points in general position: the tensor product of two objects with one
point each, at different first coordinates, has the diagram of two arcs, each in its plane of
constant first coordinate, for the unit of its duality. -/
theorem exists_diagram_arcsFigure_two_points (X Y : C) (d d' : Bool)
    (h : ((1 / 3 : ℝ), (1 / 2 : ℝ)) ∈ openSquare)
    (h' : ((2 / 3 : ℝ), (1 / 2 : ℝ)) ∈ openSquare) :
    ∃ E : Diagram Boundary.empty
        (((Boundary.point (1 / 3, 1 / 2) h X d).tensor
            (Boundary.point (2 / 3, 1 / 2) h' Y d')).tensor
          ((Boundary.point (1 / 3, 1 / 2) h X d).tensor
            (Boundary.point (2 / 3, 1 / 2) h' Y d')).dual),
      E.figure = ((Boundary.point (1 / 3, 1 / 2) h X d).tensor
        (Boundary.point (2 / 3, 1 / 2) h' Y d')).arcsFigure true 0 := by
  have hpts : ∀ a ∈ ((Boundary.point (1 / 3, 1 / 2) h X d).tensor
      (Boundary.point (2 / 3, 1 / 2) h' Y d')).pts,
      a = (((1 / 3 : ℝ), (1 / 4 : ℝ)), ((1 : ℝ), (0 : ℝ)), X, d) ∨
        a = (((2 / 3 : ℝ), (3 / 4 : ℝ)), ((1 : ℝ), (0 : ℝ)), Y, d') := by
    intro a ha
    rw [Boundary.mem_tensor_pts_iff] at ha
    rcases ha with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
    · left
      rw [show b = ((1 / 3, 1 / 2), ((1 : ℝ), (0 : ℝ)), X, d) from hb]
      norm_num
    · right
      rw [show b = ((2 / 3, 1 / 2), ((1 : ℝ), (0 : ℝ)), Y, d') from hb]
      norm_num
  refine exists_diagram_arcsFigure_true _ ((isPush_zero_iff _).2 ?_)
  intro a ha b hb hab
  rcases hpts a ha with rfl | rfl <;> rcases hpts b hb with rfl | rfl
  · rfl
  · norm_num at hab
  · norm_num at hab
  · rfl

/-- An object with two points one behind the other: the tensor product of two objects with one
point each over the centre of the square has, for the unit of its duality, the diagram of two
arcs pushed by `1 / 3`, of which the arc of the second point passes in front. -/
theorem exists_diagram_arcsFigure_same_fst (X : C) (d d' : Bool)
    (h : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ openSquare) :
    ∃ E : Diagram Boundary.empty
        (((Boundary.point (1 / 2, 1 / 2) h X d).tensor
            (Boundary.point (1 / 2, 1 / 2) h X d')).tensor
          ((Boundary.point (1 / 2, 1 / 2) h X d).tensor
            (Boundary.point (1 / 2, 1 / 2) h X d')).dual),
      E.figure = ((Boundary.point (1 / 2, 1 / 2) h X d).tensor
        (Boundary.point (1 / 2, 1 / 2) h X d')).arcsFigure true (1 / 3) :=
  exists_diagram_arcsFigure_true _
    ((isPush_point_tensor_point_iff X d d' h (1 / 3)).2 ⟨by norm_num, by norm_num⟩)

end Witnesses

section Conditions

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
variable {k : Type w} [CommRing k]

/-- Under the monoidal structure of juxtaposition the unit object has no point. -/
theorem tensorUnit_pts_of_isJuxtaposition [M : MonoidalCategory (RibbonCat k C)]
    (h : RibbonCat.IsCrossingTwist.IsJuxtaposition M) : Boundary.pts (𝟙_ (RibbonCat k C)) = ∅ := by
  rw [h.2.1]
  rfl

/-- A monoidal structure whose unit object has a point is not the one of juxtaposition. -/
theorem not_isJuxtaposition_of_tensorUnit_pts [M : MonoidalCategory (RibbonCat k C)]
    (h : (Boundary.pts (𝟙_ (RibbonCat k C))).Nonempty) :
    ¬ RibbonCat.IsCrossingTwist.IsJuxtaposition M := by
  intro hM
  rw [tensorUnit_pts_of_isJuxtaposition hM] at h
  exact Set.not_nonempty_empty h

/-- Under the monoidal structure of juxtaposition the number of points of a tensor product is
the sum of the numbers of points of the factors. -/
theorem ncard_tensorObj_of_isJuxtaposition [M : MonoidalCategory (RibbonCat k C)]
    (h : RibbonCat.IsCrossingTwist.IsJuxtaposition M) (A B : RibbonCat k C) :
    (Boundary.pts (A ⊗ B : RibbonCat k C)).ncard =
      (Boundary.pts A).ncard + (Boundary.pts B).ncard := by
  rw [h.1 A B]
  exact ncard_tensor_pts A B

/-- The monoidal structure of juxtaposition is not strict: the tensor product of the unit object
with an object that has a point is not that object. -/
theorem tensorUnit_tensorObj_ne_of_isJuxtaposition [M : MonoidalCategory (RibbonCat k C)]
    (h : RibbonCat.IsCrossingTwist.IsJuxtaposition M) (p : ℝ × ℝ) (hp : p ∈ openSquare) (X : C)
    (d : Bool) (P : RibbonCat k C) (hP : P = Boundary.point p hp X d) :
    P ⊗ 𝟙_ (RibbonCat k C) ≠ P := by
  rw [h.1, h.2.1, hP]
  exact tensor_empty_ne p hp X d

/-- Under the monoidal structure of juxtaposition the tensor product of the zero morphism with
any morphism is zero. -/
theorem zero_tensorHom_of_isJuxtaposition [M : MonoidalCategory (RibbonCat k C)]
    (h : RibbonCat.IsCrossingTwist.IsJuxtaposition M) {A B A' B' : RibbonCat k C} (g : A' ⟶ B') :
    (0 : A ⟶ B) ⊗ₘ g = 0 := by
  have h5 := h.2.2.2.2.1 (0 : k) (0 : A ⟶ B) g
  simpa using h5

/-- Under the structure of crossings and twists the dual of an object has the same points with
the opposite directions. -/
theorem mem_rightDual_pts_of_isCrossingTwist [M : MonoidalCategory (RibbonCat k C)]
    [Br : BraidedCategory (RibbonCat k C)] [Rg : RightRigidCategory (RibbonCat k C)]
    (ϑ : 𝟭 (RibbonCat k C) ≅ 𝟭 (RibbonCat k C)) (h : RibbonCat.IsCrossingTwist M Br Rg ϑ)
    (A : RibbonCat k C) (p v : ℝ × ℝ) (X : C) (d : Bool) :
    (p, v, X, d) ∈ Boundary.pts (Aᘁ : RibbonCat k C) ↔ (p, v, X, !d) ∈ Boundary.pts A := by
  rw [h.2.2.2.1 A]
  exact mem_dual_pts A p v X d

/-- Under the structure of crossings and twists the dual of the dual of an object is the
object. -/
theorem rightDual_rightDual_of_isCrossingTwist [M : MonoidalCategory (RibbonCat k C)]
    [Br : BraidedCategory (RibbonCat k C)] [Rg : RightRigidCategory (RibbonCat k C)]
    (ϑ : 𝟭 (RibbonCat k C) ≅ 𝟭 (RibbonCat k C)) (h : RibbonCat.IsCrossingTwist M Br Rg ϑ)
    (A : RibbonCat k C) : (Aᘁ)ᘁ = A := by
  rw [h.2.2.2.1 (Aᘁ), h.2.2.2.1 A]
  exact dual_dual A

/-- Under the structure of crossings and twists, whose monoidal structure is the one of
juxtaposition, the dual of a tensor product is the tensor product of the duals in the same
order. -/
theorem rightDual_tensorObj_of_isCrossingTwist [M : MonoidalCategory (RibbonCat k C)]
    [Br : BraidedCategory (RibbonCat k C)] [Rg : RightRigidCategory (RibbonCat k C)]
    (ϑ : 𝟭 (RibbonCat k C) ≅ 𝟭 (RibbonCat k C)) (h : RibbonCat.IsCrossingTwist M Br Rg ϑ)
    (A B : RibbonCat k C) : (A ⊗ B)ᘁ = Aᘁ ⊗ Bᘁ := by
  rw [h.2.2.2.1 (A ⊗ B), h.1.1 A B, h.1.1 (Aᘁ) (Bᘁ), h.2.2.2.1 A, h.2.2.2.1 B]
  exact dual_tensor A B

/-- A rigid structure in which an object with one point is its own dual is not the structure of
crossings and twists. -/
theorem not_isCrossingTwist_of_rightDual_eq [M : MonoidalCategory (RibbonCat k C)]
    [Br : BraidedCategory (RibbonCat k C)] [Rg : RightRigidCategory (RibbonCat k C)]
    (ϑ : 𝟭 (RibbonCat k C) ≅ 𝟭 (RibbonCat k C)) (p : ℝ × ℝ) (hp : p ∈ openSquare) (X : C)
    (d : Bool) (P : RibbonCat k C) (hP : P = Boundary.point p hp X d) (hd : Pᘁ = P) :
    ¬ RibbonCat.IsCrossingTwist M Br Rg ϑ := by
  intro h
  rw [h.2.2.2.1 P, hP, dual_point] at hd
  have h1 : (p, ((1 : ℝ), (0 : ℝ)), X, !d) ∈ (Boundary.point p hp X d).pts := by
    rw [← hd]
    rfl
  have h2 : (!d) = d := congrArg (fun z => z.2.2.2) h1
  cases d <;> simp at h2

end Conditions

section Uniqueness

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
variable {k : Type w} [CommRing k]

/-- Two diagrams with the same figure give the same morphism: they are isotopic by the isotopy
that does not move. So the diagrams that the two conditions ask for may be chosen freely. -/
theorem hom_eq_of_figure_eq {A B : Boundary C} {E E' : Diagram A B}
    (h : E'.figure = E.figure) : E.hom k = E'.hom k := by
  unfold Diagram.hom
  rw [Quot.sound (IsotopySanity.isomorphic_of_figure_eq h)]

/-- Under the monoidal structure of juxtaposition the tensor product of the morphisms of two
diagrams is the morphism of every juxtaposition of the two diagrams. -/
theorem tensorHom_eq_hom_of_isJuxtaposition [M : MonoidalCategory (RibbonCat k C)]
    (h : RibbonCat.IsCrossingTwist.IsJuxtaposition M) {A B A' B' : Boundary C} (F : Diagram A B)
    (G : Diagram A' B') (H : Diagram (A.tensor A') (B.tensor B')) (hH : F.IsTensor G H) :
    Arrow.mk (F.hom k ⊗ₘ G.hom k) = Arrow.mk (H.hom k) := by
  obtain ⟨H', hH', e⟩ := h.2.2.2.2.2.2.1 F G
  rw [e, hom_eq_of_figure_eq (k := k) (hH.trans hH'.symm)]

/-- Under the monoidal structure of juxtaposition the associator is the morphism of every
diagram whose figure is the figure of the associator. -/
theorem associator_eq_hom_of_isJuxtaposition [M : MonoidalCategory (RibbonCat k C)]
    (h : RibbonCat.IsCrossingTwist.IsJuxtaposition M) (A B D : RibbonCat k C)
    (E : Diagram (Boundary.tensor (Boundary.tensor A B) D)
      (Boundary.tensor A (Boundary.tensor B D)))
    (hE : E.figure = Boundary.assocFigure A B D) :
    Arrow.mk (α_ A B D).hom = Arrow.mk (E.hom k) := by
  obtain ⟨E', hE', e⟩ := h.2.2.2.2.2.2.2.1 A B D
  rw [e, hom_eq_of_figure_eq (k := k) (hE.trans hE'.symm)]

/-- Under the monoidal structure of juxtaposition the left unitor is the morphism of every
diagram in which the object slides from the second half of the square to the whole square. -/
theorem leftUnitor_eq_hom_of_isJuxtaposition [M : MonoidalCategory (RibbonCat k C)]
    (h : RibbonCat.IsCrossingTwist.IsJuxtaposition M) (A : RibbonCat k C)
    (E : Diagram (Boundary.tensor Boundary.empty A) A)
    (hE : E.figure = Boundary.tubeFigure A (Block.slide Block.rHalf Block.one)) :
    Arrow.mk (λ_ A).hom = Arrow.mk (E.hom k) := by
  obtain ⟨E', hE', e⟩ := h.2.2.2.2.2.2.2.2.1 A
  rw [e, hom_eq_of_figure_eq (k := k) (hE.trans hE'.symm)]

/-- Under the monoidal structure of juxtaposition the right unitor is the morphism of every
diagram in which the object slides from the first half of the square to the whole square. -/
theorem rightUnitor_eq_hom_of_isJuxtaposition [M : MonoidalCategory (RibbonCat k C)]
    (h : RibbonCat.IsCrossingTwist.IsJuxtaposition M) (A : RibbonCat k C)
    (E : Diagram (Boundary.tensor A Boundary.empty) A)
    (hE : E.figure = Boundary.tubeFigure A (Block.slide Block.lHalf Block.one)) :
    Arrow.mk (ρ_ A).hom = Arrow.mk (E.hom k) := by
  obtain ⟨E', hE', e⟩ := h.2.2.2.2.2.2.2.2.2 A
  rw [e, hom_eq_of_figure_eq (k := k) (hE.trans hE'.symm)]

/-- Two monoidal structures of juxtaposition have the same tensor product of objects, the same
unit object, the same associators and the same tensor products of the morphisms of diagrams:
the condition leaves no choice for them. -/
theorem isJuxtaposition_unique (M M' : MonoidalCategory (RibbonCat k C))
    (h : RibbonCat.IsCrossingTwist.IsJuxtaposition M)
    (h' : RibbonCat.IsCrossingTwist.IsJuxtaposition M') :
    (∀ A B : RibbonCat k C, M.tensorObj A B = M'.tensorObj A B) ∧
      M.tensorUnit = M'.tensorUnit ∧
      (∀ A B D : RibbonCat k C,
        Arrow.mk (M.associator A B D).hom = Arrow.mk (M'.associator A B D).hom) ∧
      ∀ {A B A' B' : Boundary C} (F : Diagram A B) (G : Diagram A' B'),
        Arrow.mk (M.tensorHom (F.hom k) (G.hom k)) =
          Arrow.mk (M'.tensorHom (F.hom k) (G.hom k)) := by
  refine ⟨fun A B => (h.1 A B).trans (h'.1 A B).symm, h.2.1.trans h'.2.1.symm, fun A B D => ?_,
    fun F G => ?_⟩
  · obtain ⟨E, hE, e⟩ := h.2.2.2.2.2.2.2.1 A B D
    obtain ⟨E', hE', e'⟩ := h'.2.2.2.2.2.2.2.1 A B D
    exact e.trans ((congrArg Arrow.mk (hom_eq_of_figure_eq (k := k) (hE'.trans hE.symm))).trans
      e'.symm)
  · obtain ⟨H, hH, e⟩ := h.2.2.2.2.2.2.1 F G
    obtain ⟨H', hH', e'⟩ := h'.2.2.2.2.2.2.1 F G
    exact e.trans ((congrArg Arrow.mk (hom_eq_of_figure_eq (k := k) (hH'.trans hH.symm))).trans
      e'.symm)

/-- Under the structure of crossings and twists the braiding is the morphism of every diagram
whose figure is the figure of the crossing. -/
theorem braiding_eq_hom_of_isCrossingTwist [M : MonoidalCategory (RibbonCat k C)]
    [Br : BraidedCategory (RibbonCat k C)] [Rg : RightRigidCategory (RibbonCat k C)]
    (ϑ : 𝟭 (RibbonCat k C) ≅ 𝟭 (RibbonCat k C)) (h : RibbonCat.IsCrossingTwist M Br Rg ϑ)
    (A B : RibbonCat k C) (E : Diagram (Boundary.tensor A B) (Boundary.tensor B A))
    (hE : E.figure = Boundary.braidFigure A B) :
    Arrow.mk (β_ A B).hom = Arrow.mk (E.hom k) := by
  obtain ⟨E', hE', e⟩ := h.2.1 A B
  rw [e, hom_eq_of_figure_eq (k := k) (hE.trans hE'.symm)]

/-- Under the structure of crossings and twists the twist of an object is the morphism of every
diagram in which the object makes one full turn. -/
theorem twist_eq_hom_of_isCrossingTwist [M : MonoidalCategory (RibbonCat k C)]
    [Br : BraidedCategory (RibbonCat k C)] [Rg : RightRigidCategory (RibbonCat k C)]
    (ϑ : 𝟭 (RibbonCat k C) ≅ 𝟭 (RibbonCat k C)) (h : RibbonCat.IsCrossingTwist M Br Rg ϑ)
    (A : RibbonCat k C) (E : Diagram A A)
    (hE : E.figure = Boundary.tubeFigure A Block.fullTurn) : ϑ.hom.app A = E.hom k := by
  obtain ⟨E', hE', e⟩ := h.2.2.1 A
  rw [← hom_eq_of_figure_eq (k := k) (hE'.trans hE.symm)] at e
  exact Arrow.mk_injective A A e

/-- Under the structure of crossings and twists the unit of the duality of an object is the
morphism of every diagram of the arcs over its points with both ends on the top face, pushed
by an admissible number. -/
theorem coevaluation_eq_hom_of_isCrossingTwist [M : MonoidalCategory (RibbonCat k C)]
    [Br : BraidedCategory (RibbonCat k C)] [Rg : RightRigidCategory (RibbonCat k C)]
    (ϑ : 𝟭 (RibbonCat k C) ≅ 𝟭 (RibbonCat k C)) (h : RibbonCat.IsCrossingTwist M Br Rg ϑ)
    (P : RibbonCat k C) {c : ℝ} (hc : Boundary.IsPush P c)
    (E : Diagram Boundary.empty (Boundary.tensor P (Boundary.dual P)))
    (hE : E.figure = Boundary.arcsFigure true c P) :
    Arrow.mk (η_ P Pᘁ) = Arrow.mk (E.hom k) := by
  obtain ⟨E', hE', e⟩ := h.2.2.2.2.1 P c hc
  rw [e, hom_eq_of_figure_eq (k := k) (hE.trans hE'.symm)]

/-- Under the structure of crossings and twists the counit of the duality of an object is the
morphism of every diagram of the arcs over its points with both ends on the bottom face,
pushed by an admissible number. -/
theorem evaluation_eq_hom_of_isCrossingTwist [M : MonoidalCategory (RibbonCat k C)]
    [Br : BraidedCategory (RibbonCat k C)] [Rg : RightRigidCategory (RibbonCat k C)]
    (ϑ : 𝟭 (RibbonCat k C) ≅ 𝟭 (RibbonCat k C)) (h : RibbonCat.IsCrossingTwist M Br Rg ϑ)
    (P : RibbonCat k C) {c : ℝ} (hc : Boundary.IsPush P c)
    (E : Diagram (Boundary.tensor (Boundary.dual P) P) Boundary.empty)
    (hE : E.figure = Boundary.arcsFigure false c P) :
    Arrow.mk (ε_ P Pᘁ) = Arrow.mk (E.hom k) := by
  obtain ⟨E', hE', e⟩ := h.2.2.2.2.2 P c hc
  rw [e, hom_eq_of_figure_eq (k := k) (hE.trans hE'.symm)]

/-- The case of the picture of the source: under the structure of crossings and twists the
unit of the duality of an object in general position, with points at pairwise distinct first
coordinates, is the morphism of every diagram of the arcs over its points that lie in the
planes of constant first coordinate, with both ends on the top face. -/
theorem coevaluation_eq_hom_of_injective_fst [M : MonoidalCategory (RibbonCat k C)]
    [Br : BraidedCategory (RibbonCat k C)] [Rg : RightRigidCategory (RibbonCat k C)]
    (ϑ : 𝟭 (RibbonCat k C) ≅ 𝟭 (RibbonCat k C)) (h : RibbonCat.IsCrossingTwist M Br Rg ϑ)
    (P : RibbonCat k C)
    (hx : ∀ a ∈ Boundary.pts P, ∀ b ∈ Boundary.pts P, a.1.1 = b.1.1 → a = b)
    (E : Diagram Boundary.empty (Boundary.tensor P (Boundary.dual P)))
    (hE : E.figure = Boundary.arcsFigure true 0 P) :
    Arrow.mk (η_ P Pᘁ) = Arrow.mk (E.hom k) :=
  coevaluation_eq_hom_of_isCrossingTwist ϑ h P ((isPush_zero_iff _).2 hx) E hE

/-- The admissible push is harmless: the diagrams of the arcs over an object for two admissible
pushes are isotopic, so they give the same morphism. -/
theorem hom_arcs_eq_of_isPush (top : Bool) (P : Boundary C) {c c' : ℝ} (hc : P.IsPush c)
    (hc' : P.IsPush c') {A B : Boundary C} (E E' : Diagram A B)
    (hE : E.figure = P.arcsFigure top c) (hE' : E'.figure = P.arcsFigure top c') :
    E.IsotopicB E' ∧ E.hom k = E'.hom k := by
  have h := isotopic_arcs_of_isPush top P hc hc' hE hE'
  exact ⟨h, Diagram.toHom_eq_of_isomorphic k (Relation.EqvGen.rel _ _ h)⟩

/-- Under the structure of crossings and twists the morphism of the diagram of the arcs over an
object does not depend on the admissible push: the diagrams for two admissible pushes give the
same morphism. -/
theorem hom_arcs_eq_of_isCrossingTwist [M : MonoidalCategory (RibbonCat k C)]
    [Br : BraidedCategory (RibbonCat k C)] [Rg : RightRigidCategory (RibbonCat k C)]
    (ϑ : 𝟭 (RibbonCat k C) ≅ 𝟭 (RibbonCat k C)) (h : RibbonCat.IsCrossingTwist M Br Rg ϑ)
    (P : RibbonCat k C) {c c' : ℝ} (hc : Boundary.IsPush P c) (hc' : Boundary.IsPush P c')
    (E E' : Diagram Boundary.empty (Boundary.tensor P (Boundary.dual P)))
    (hE : E.figure = Boundary.arcsFigure true c P)
    (hE' : E'.figure = Boundary.arcsFigure true c' P) : E.hom k = E'.hom k := by
  have e := (coevaluation_eq_hom_of_isCrossingTwist ϑ h P hc E hE).symm.trans
    (coevaluation_eq_hom_of_isCrossingTwist ϑ h P hc' E' hE')
  exact Arrow.mk_injective _ _ e

/-- For an object with one point, framed by the first coordinate direction, the unit of the
duality is the morphism of every diagram of one arc with both ends on the top face, in the
plane of constant first coordinate through the point. -/
theorem coevaluation_point_eq_hom_of_isCrossingTwist [M : MonoidalCategory (RibbonCat k C)]
    [Br : BraidedCategory (RibbonCat k C)] [Rg : RightRigidCategory (RibbonCat k C)]
    (ϑ : 𝟭 (RibbonCat k C) ≅ 𝟭 (RibbonCat k C)) (h : RibbonCat.IsCrossingTwist M Br Rg ϑ)
    (P : RibbonCat k C) (p : ℝ × ℝ) (hp : p ∈ openSquare) (X : C) (d : Bool)
    (hP : P = Boundary.point p hp X d)
    (E : Diagram Boundary.empty (Boundary.tensor P (Boundary.dual P)))
    (hE : E.figure = arcFigure true 0 p (1, 0) (-outward d) X) :
    Arrow.mk (η_ P Pᘁ) = Arrow.mk (E.hom k) := by
  subst hP
  exact coevaluation_eq_hom_of_isCrossingTwist ϑ h _ (Boundary.isPush_zero_point p hp X d) E
    (hE.trans (Boundary.arcsFigure_point true 0 p hp X d).symm)

/-- For an object with one point, framed by the first coordinate direction, the counit of the
duality is the morphism of every diagram of one arc with both ends on the bottom face, in the
plane of constant first coordinate through the point. -/
theorem evaluation_point_eq_hom_of_isCrossingTwist [M : MonoidalCategory (RibbonCat k C)]
    [Br : BraidedCategory (RibbonCat k C)] [Rg : RightRigidCategory (RibbonCat k C)]
    (ϑ : 𝟭 (RibbonCat k C) ≅ 𝟭 (RibbonCat k C)) (h : RibbonCat.IsCrossingTwist M Br Rg ϑ)
    (P : RibbonCat k C) (p : ℝ × ℝ) (hp : p ∈ openSquare) (X : C) (d : Bool)
    (hP : P = Boundary.point p hp X d)
    (E : Diagram (Boundary.tensor (Boundary.dual P) P) Boundary.empty)
    (hE : E.figure = arcFigure false 0 p (1, 0) (-outward d) X) :
    Arrow.mk (ε_ P Pᘁ) = Arrow.mk (E.hom k) := by
  subst hP
  exact evaluation_eq_hom_of_isCrossingTwist ϑ h _ (Boundary.isPush_zero_point p hp X d) E
    (hE.trans (Boundary.arcsFigure_point false 0 p hp X d).symm)

/-- Two structures of crossings and twists have the same twist, the same duals of objects and
the same braidings: the condition leaves no choice for them. -/
theorem isCrossingTwist_unique (M M' : MonoidalCategory (RibbonCat k C))
    (Br : @BraidedCategory (RibbonCat k C) _ M) (Br' : @BraidedCategory (RibbonCat k C) _ M')
    (Rg : @RightRigidCategory (RibbonCat k C) _ M)
    (Rg' : @RightRigidCategory (RibbonCat k C) _ M')
    (ϑ ϑ' : 𝟭 (RibbonCat k C) ≅ 𝟭 (RibbonCat k C)) (h : RibbonCat.IsCrossingTwist M Br Rg ϑ)
    (h' : RibbonCat.IsCrossingTwist M' Br' Rg' ϑ') :
    ϑ = ϑ' ∧
      (∀ A : RibbonCat k C, (Rg.rightDual A).rightDual = (Rg'.rightDual A).rightDual) ∧
      ∀ A B : RibbonCat k C,
        Arrow.mk (Br.braiding A B).hom = Arrow.mk (Br'.braiding A B).hom := by
  refine ⟨?_, fun A => (h.2.2.2.1 A).trans (h'.2.2.2.1 A).symm, fun A B => ?_⟩
  · ext A
    obtain ⟨E, hE, e⟩ := h.2.2.1 A
    obtain ⟨E', hE', e'⟩ := h'.2.2.1 A
    rw [hom_eq_of_figure_eq (k := k) (hE'.trans hE.symm)] at e
    exact Arrow.mk_injective A A (e.trans e'.symm)
  · obtain ⟨E, hE, e⟩ := h.2.1 A B
    obtain ⟨E', hE', e'⟩ := h'.2.1 A B
    exact e.trans ((congrArg Arrow.mk (hom_eq_of_figure_eq (k := k) (hE'.trans hE.symm))).trans
      e'.symm)

/-- Two monoidal structures of juxtaposition are equal: the condition determines the monoidal
structure, with its tensor product of all morphisms, its associator and its unitors. -/
theorem isJuxtaposition_eq (M M' : MonoidalCategory (RibbonCat k C))
    (h : RibbonCat.IsCrossingTwist.IsJuxtaposition M)
    (h' : RibbonCat.IsCrossingTwist.IsJuxtaposition M') : M = M' :=
  RibbonCat.isJuxtaposition_eq h h'

/-- Two structures of crossings and twists are equal: they have the same monoidal structure
and, over it, the same braiding, the same duals with their units and counits, and the same
twist. -/
theorem isCrossingTwist_eq (M M' : MonoidalCategory (RibbonCat k C))
    (Br : @BraidedCategory (RibbonCat k C) _ M) (Br' : @BraidedCategory (RibbonCat k C) _ M')
    (Rg : @RightRigidCategory (RibbonCat k C) _ M)
    (Rg' : @RightRigidCategory (RibbonCat k C) _ M')
    (ϑ ϑ' : 𝟭 (RibbonCat k C) ≅ 𝟭 (RibbonCat k C)) (h : RibbonCat.IsCrossingTwist M Br Rg ϑ)
    (h' : RibbonCat.IsCrossingTwist M' Br' Rg' ϑ') :
    M = M' ∧ HEq Br Br' ∧ HEq Rg Rg' ∧ ϑ = ϑ' :=
  RibbonCat.isCrossingTwist_eq h h'

end Uniqueness

section Choices

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
variable {k : Type w} [CommRing k]

/-- Two diagrams whose figures are the tubes of the same objects carried along homotopic paths
of block configurations are isomorphic, by isotopies that are fixed outside the interior of the
cube: the morphism of a diagram of tubes depends only on the homotopy class of its path. -/
theorem isomorphic_tubes_of_homotopic {κ : Type} [Fintype κ] (A : κ → Boundary C)
    {P P' : ℝ → κ → Block} (hP : Block.IsPath P) (h : Block.Homotopic P P')
    {X Y : Boundary C} (hX : X.pts = ⋃ j, Boundary.movePt (P 0 j) '' (A j).pts)
    (hY : Y.pts = ⋃ j, Boundary.movePt (P 1 j) '' (A j).pts) (D D' : Diagram X Y)
    (hD : D.figure = ⨆ j, (A j).tubeFigure (fun t => P t j))
    (hD' : D'.figure = ⨆ j, (A j).tubeFigure (fun t => P' t j)) : D.Isomorphic D' :=
  isomorphic_of_homotopic A hP h hX hY D D' hD hD'

/-- Two diagrams in which one object is carried along two homotopic paths of blocks give the
same morphism. -/
theorem hom_eq_of_homotopic_tube (A : Boundary C) {P P' : ℝ → Block}
    (hP : Block.IsPath (fun t (_ : Fin 1) => P t))
    (h : Block.Homotopic (fun t (_ : Fin 1) => P t) (fun t _ => P' t)) {X Y : Boundary C}
    (hX : X.pts = Boundary.movePt (P 0) '' A.pts) (hY : Y.pts = Boundary.movePt (P 1) '' A.pts)
    (D D' : Diagram X Y) (hD : D.figure = A.tubeFigure P) (hD' : D'.figure = A.tubeFigure P') :
    D.hom k = D'.hom k := by
  unfold Diagram.hom
  rw [Quot.sound (isomorphic_tubes_of_homotopic (fun _ : Fin 1 => A) hP h
    (by rw [hX, iUnion_const]) (by rw [hY, iUnion_const]) D D' (hD.trans iSup_const.symm)
    (hD'.trans iSup_const.symm))]

/-- The twist does not depend on the way in which the full turn is made: every diagram in which
the object is carried along a path of blocks homotopic to the path of the full turn gives the
twist of the structure of crossings and twists. -/
theorem twist_eq_hom_of_homotopic [M : MonoidalCategory (RibbonCat k C)]
    [Br : BraidedCategory (RibbonCat k C)] [Rg : RightRigidCategory (RibbonCat k C)]
    (ϑ : 𝟭 (RibbonCat k C) ≅ 𝟭 (RibbonCat k C)) (h : RibbonCat.IsCrossingTwist M Br Rg ϑ)
    (A : RibbonCat k C) (P : ℝ → Block)
    (hP : Block.Homotopic (fun t (_ : Fin 1) => Block.fullTurn t) (fun t _ => P t))
    (E : Diagram A A) (hE : E.figure = Boundary.tubeFigure A P) : ϑ.hom.app A = E.hom k := by
  obtain ⟨E₀, hE₀, e⟩ := h.2.2.1 A
  have hX : Boundary.pts A = Boundary.movePt (Block.fullTurn 0) '' Boundary.pts A := by
    rw [Block.fullTurn_zero, image_congr fun a _ => Boundary.movePt_one a, image_id']
  have hY : Boundary.pts A = Boundary.movePt (Block.fullTurn 1) '' Boundary.pts A := by
    rw [Block.fullTurn_one, image_congr fun a _ => Boundary.movePt_one a, image_id']
  have e' := hom_eq_of_homotopic_tube (k := k) A Block.isPath_fullTurn hP hX hY E₀ E hE₀ hE
  exact Arrow.mk_injective A A (e.trans (congrArg Arrow.mk e'))

/-- The right unitor does not depend on the way in which the object is moved: for every smooth
path of rectangles from the half `y < 1 / 2` of the square to the whole square, the diagram in
which the object is carried along this path gives the right unitor of the monoidal structure
of juxtaposition. -/
theorem rightUnitor_eq_hom_of_isRect [M : MonoidalCategory (RibbonCat k C)]
    (h : RibbonCat.IsCrossingTwist.IsJuxtaposition M) (A : RibbonCat k C) (P : ℝ → Block)
    (hP : ContDiff ℝ ∞ P) (hr : ∀ t, Block.IsRect (P t)) {δ : ℝ} (hδ : 0 < δ)
    (h0 : ∀ t ≤ δ, P t = Block.lHalf) (h1 : ∀ t, 1 - δ ≤ t → P t = Block.one)
    (E : Diagram (Boundary.tensor A Boundary.empty) A)
    (hE : E.figure = Boundary.tubeFigure A P) : Arrow.mk (ρ_ A).hom = Arrow.mk (E.hom k) := by
  obtain ⟨E₀, hE₀, e⟩ := h.2.2.2.2.2.2.2.2.2 A
  have hhom : Block.Homotopic (fun t (_ : Fin 1) => Block.slide Block.lHalf Block.one t)
      (fun t _ => P t) := by
    refine Block.homotopic_of_isRect_yBelow (contDiff_pi.2 fun _ => Block.contDiff_slide _ _)
      (contDiff_pi.2 fun _ => hP)
      (fun t _ => Block.isRect_lHalf.combo Block.isRect_one
        ⟨smoothStep_nonneg _ _ _, smoothStep_le_one _ _ _⟩)
      (fun t _ => hr t) (fun t i j hij => absurd (Subsingleton.elim i j) (ne_of_lt hij))
      (fun t i j hij => absurd (Subsingleton.elim i j) (ne_of_lt hij))
      (lt_min hδ (by norm_num : (0 : ℝ) < 1 / 3)) (fun t ht => funext fun _ => ?_)
    rcases ht with ht | ht
    · rw [Block.slide_of_le (ht.trans (min_le_right _ _)), h0 t (ht.trans (min_le_left _ _))]
    · rw [Block.slide_of_ge (by linarith [min_le_right δ (1 / 3)]),
        h1 t (by linarith [min_le_left δ (1 / 3)])]
  have hX : (Boundary.tensor A Boundary.empty).pts =
      Boundary.movePt (Block.slide Block.lHalf Block.one 0) '' Boundary.pts A := by
    simp [Block.slide_of_le (by norm_num : (0 : ℝ) ≤ 1 / 3), Boundary.tensor, Boundary.empty]
  have hY : Boundary.pts A =
      Boundary.movePt (Block.slide Block.lHalf Block.one 1) '' Boundary.pts A := by
    rw [Block.slide_of_ge (by norm_num : (2 : ℝ) / 3 ≤ 1),
      image_congr fun a _ => Boundary.movePt_one a, image_id']
  rw [e, hom_eq_of_homotopic_tube (k := k) A
    (Block.isPath_slide_one Block.isRect_lHalf Block.isRect_one) hhom hX hY E₀ E hE₀ hE]

/-- The left unitor does not depend on the way in which the object is moved: for every smooth
path of rectangles from the half `y > 1 / 2` of the square to the whole square, the diagram in
which the object is carried along this path gives the left unitor of the monoidal structure
of juxtaposition. -/
theorem leftUnitor_eq_hom_of_isRect [M : MonoidalCategory (RibbonCat k C)]
    (h : RibbonCat.IsCrossingTwist.IsJuxtaposition M) (A : RibbonCat k C) (P : ℝ → Block)
    (hP : ContDiff ℝ ∞ P) (hr : ∀ t, Block.IsRect (P t)) {δ : ℝ} (hδ : 0 < δ)
    (h0 : ∀ t ≤ δ, P t = Block.rHalf) (h1 : ∀ t, 1 - δ ≤ t → P t = Block.one)
    (E : Diagram (Boundary.tensor Boundary.empty A) A)
    (hE : E.figure = Boundary.tubeFigure A P) : Arrow.mk (λ_ A).hom = Arrow.mk (E.hom k) := by
  obtain ⟨E₀, hE₀, e⟩ := h.2.2.2.2.2.2.2.2.1 A
  have hhom : Block.Homotopic (fun t (_ : Fin 1) => Block.slide Block.rHalf Block.one t)
      (fun t _ => P t) := by
    refine Block.homotopic_of_isRect_yBelow (contDiff_pi.2 fun _ => Block.contDiff_slide _ _)
      (contDiff_pi.2 fun _ => hP)
      (fun t _ => Block.isRect_rHalf.combo Block.isRect_one
        ⟨smoothStep_nonneg _ _ _, smoothStep_le_one _ _ _⟩)
      (fun t _ => hr t) (fun t i j hij => absurd (Subsingleton.elim i j) (ne_of_lt hij))
      (fun t i j hij => absurd (Subsingleton.elim i j) (ne_of_lt hij))
      (lt_min hδ (by norm_num : (0 : ℝ) < 1 / 3)) (fun t ht => funext fun _ => ?_)
    rcases ht with ht | ht
    · rw [Block.slide_of_le (ht.trans (min_le_right _ _)), h0 t (ht.trans (min_le_left _ _))]
    · rw [Block.slide_of_ge (by linarith [min_le_right δ (1 / 3)]),
        h1 t (by linarith [min_le_left δ (1 / 3)])]
  have hX : (Boundary.tensor Boundary.empty A).pts =
      Boundary.movePt (Block.slide Block.rHalf Block.one 0) '' Boundary.pts A := by
    simp [Block.slide_of_le (by norm_num : (0 : ℝ) ≤ 1 / 3), Boundary.tensor, Boundary.empty]
  have hY : Boundary.pts A =
      Boundary.movePt (Block.slide Block.rHalf Block.one 1) '' Boundary.pts A := by
    rw [Block.slide_of_ge (by norm_num : (2 : ℝ) / 3 ≤ 1),
      image_congr fun a _ => Boundary.movePt_one a, image_id']
  rw [e, hom_eq_of_homotopic_tube (k := k) A
    (Block.isPath_slide_one Block.isRect_rHalf Block.isRect_one) hhom hX hY E₀ E hE₀ hE]

/-- For instance the right unitor is also given by the object sliding between any two heights
`a < b` inside the cube, in place of the heights `1 / 3` and `2 / 3`. -/
theorem rightUnitor_eq_hom_of_smoothStep [M : MonoidalCategory (RibbonCat k C)]
    (h : RibbonCat.IsCrossingTwist.IsJuxtaposition M) (A : RibbonCat k C) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) (hb : b < 1) (E : Diagram (Boundary.tensor A Boundary.empty) A)
    (hE : E.figure = Boundary.tubeFigure A
      (fun t => (1 - smoothStep a b t) • Block.lHalf + smoothStep a b t • Block.one)) :
    Arrow.mk (ρ_ A).hom = Arrow.mk (E.hom k) := by
  refine rightUnitor_eq_hom_of_isRect h A _ ?_ (fun t => Block.isRect_lHalf.combo
    Block.isRect_one ⟨smoothStep_nonneg _ _ _, smoothStep_le_one _ _ _⟩)
    (lt_min ha (sub_pos.2 hb)) ?_ ?_ E hE
  · exact ((contDiff_const.sub (contDiff_smoothStep a b)).smul contDiff_const).add
      ((contDiff_smoothStep a b).smul contDiff_const)
  · intro t ht
    rw [smoothStep_of_le hab (ht.trans (min_le_left _ _))]
    simp
  · intro t ht
    rw [smoothStep_of_ge hab (by linarith [min_le_right a (1 - b)])]
    simp

/-- The places of the three factors in `(A ⊗ B) ⊗ D`: the quarters `y < 1 / 4` and
`1 / 4 < y < 1 / 2` and the half `y > 1 / 2` of the square. -/
noncomputable def Block.assocSource : Fin 3 → Block :=
  ![Block.lHalf.comp Block.lHalf, Block.lHalf.comp Block.rHalf, Block.rHalf]

/-- The places of the three factors in `A ⊗ (B ⊗ D)`: the half `y < 1 / 2` and the quarters
`1 / 2 < y < 3 / 4` and `y > 3 / 4` of the square. -/
noncomputable def Block.assocTarget : Fin 3 → Block :=
  ![Block.lHalf, Block.rHalf.comp Block.lHalf, Block.rHalf.comp Block.rHalf]

/-- The places of three tensor factors under the monoidal structure of juxtaposition: the
points of `(A ⊗ B) ⊗ D` are the points of `A`, `B` and `D` moved by the three blocks of
`Block.assocSource`, and the points of `A ⊗ (B ⊗ D)` are the same points moved by the three
blocks of `Block.assocTarget`. -/
theorem tensorObj_tensorObj_pts_of_isJuxtaposition [M : MonoidalCategory (RibbonCat k C)]
    (h : RibbonCat.IsCrossingTwist.IsJuxtaposition M) (A B D : RibbonCat k C) :
    Boundary.pts ((A ⊗ B) ⊗ D : RibbonCat k C) = ⋃ j, Boundary.movePt (Block.assocSource j) ''
        ((![A, B, D] : Fin 3 → Boundary C) j).pts ∧
      Boundary.pts (A ⊗ (B ⊗ D) : RibbonCat k C) =
        ⋃ j, Boundary.movePt (Block.assocTarget j) ''
          ((![A, B, D] : Fin 3 → Boundary C) j).pts := by
  rw [h.1 (A ⊗ B) D, h.1 A B, h.1 A (B ⊗ D), h.1 B D]
  exact ⟨Boundary.tensor_tensor_pts A B D, Boundary.tensor_tensor_pts' A B D⟩

/-- The associator does not depend on the way in which the three factors are moved: for every
smooth path of triples of rectangles that follow each other in the second coordinate, from the
places of the factors in `(A ⊗ B) ⊗ D` to their places in `A ⊗ (B ⊗ D)`, the diagram in which
the factors are carried along this path gives the associator of the monoidal structure of
juxtaposition. -/
theorem associator_eq_hom_of_isRect [M : MonoidalCategory (RibbonCat k C)]
    (h : RibbonCat.IsCrossingTwist.IsJuxtaposition M) (A B D : RibbonCat k C)
    (P : ℝ → Fin 3 → Block) (hP : ContDiff ℝ ∞ P) (hr : ∀ t j, Block.IsRect (P t j))
    (hy : ∀ t i j, i < j → Block.YBelow (P t i) (P t j)) {δ : ℝ} (hδ : 0 < δ)
    (h0 : ∀ t ≤ δ, P t = Block.assocSource) (h1 : ∀ t, 1 - δ ≤ t → P t = Block.assocTarget)
    (E : Diagram (Boundary.tensor (Boundary.tensor A B) D)
      (Boundary.tensor A (Boundary.tensor B D)))
    (hE : E.figure = Boundary.tubeFigure A (fun t => P t 0) ⊔
      Boundary.tubeFigure B (fun t => P t 1) ⊔ Boundary.tubeFigure D (fun t => P t 2)) :
    Arrow.mk (α_ A B D).hom = Arrow.mk (E.hom k) := by
  obtain ⟨E₀, hE₀, e⟩ := h.2.2.2.2.2.2.2.1 A B D
  have hu : ∀ t : ℝ, smoothStep (1 / 3) (2 / 3) t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨smoothStep_nonneg _ _ _, smoothStep_le_one _ _ _⟩
  have hhom : Block.Homotopic (fun t (j : Fin 3) => Block.slide
      (![Block.lHalf.comp Block.lHalf, Block.lHalf.comp Block.rHalf, Block.rHalf] j)
      (![Block.lHalf, Block.rHalf.comp Block.lHalf, Block.rHalf.comp Block.rHalf] j) t) P := by
    refine Block.homotopic_of_isRect_yBelow Block.isPath_assoc.contDiff hP
      (fun t j => (Block.isRect_assoc_source j).combo (Block.isRect_assoc_target j) (hu t)) hr
      (fun t i j hij => Block.YBelow.combo (Block.yBelow_assoc_source hij)
        (Block.yBelow_assoc_target hij) (hu t)) hy
      (lt_min hδ (by norm_num : (0 : ℝ) < 1 / 3)) (fun t ht => funext fun j => ?_)
    rcases ht with ht | ht
    · rw [Block.slide_of_le (ht.trans (min_le_right _ _)), h0 t (ht.trans (min_le_left _ _))]
      rfl
    · rw [Block.slide_of_ge (by linarith [min_le_right δ (1 / 3)]),
        h1 t (by linarith [min_le_left δ (1 / 3)])]
      rfl
  have hX : (Boundary.tensor (Boundary.tensor A B) D).pts = ⋃ j : Fin 3, Boundary.movePt
      (Block.slide (![Block.lHalf.comp Block.lHalf, Block.lHalf.comp Block.rHalf, Block.rHalf] j)
        (![Block.lHalf, Block.rHalf.comp Block.lHalf, Block.rHalf.comp Block.rHalf] j) 0) ''
      ((![A, B, D] : Fin 3 → Boundary C) j).pts := by
    simp only [Block.slide_of_le (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    exact Boundary.tensor_tensor_pts A B D
  have hY : (Boundary.tensor A (Boundary.tensor B D)).pts = ⋃ j : Fin 3, Boundary.movePt
      (Block.slide (![Block.lHalf.comp Block.lHalf, Block.lHalf.comp Block.rHalf, Block.rHalf] j)
        (![Block.lHalf, Block.rHalf.comp Block.lHalf, Block.rHalf.comp Block.rHalf] j) 1) ''
      ((![A, B, D] : Fin 3 → Boundary C) j).pts := by
    simp only [Block.slide_of_ge (by norm_num : (2 : ℝ) / 3 ≤ 1)]
    exact Boundary.tensor_tensor_pts' A B D
  have hE' : E.figure = ⨆ j : Fin 3, ((![A, B, D] : Fin 3 → Boundary C) j).tubeFigure
      (fun t => P t j) := by
    rw [iSup_fin_three]
    exact hE
  have hiso := isomorphic_tubes_of_homotopic (![A, B, D] : Fin 3 → Boundary C)
    Block.isPath_assoc hhom hX hY E₀ E (hE₀.trans (Boundary.assocFigure_eq_iSup A B D)) hE'
  rw [e]
  unfold Diagram.hom
  rw [Quot.sound hiso]

/-- The braiding does not depend on the way in which the two factors cross: every diagram in
which the factors are carried along a path of block configurations homotopic to the path of
the crossing gives the braiding of the structure of crossings and twists. -/
theorem braiding_eq_hom_of_homotopic [M : MonoidalCategory (RibbonCat k C)]
    [Br : BraidedCategory (RibbonCat k C)] [Rg : RightRigidCategory (RibbonCat k C)]
    (ϑ : 𝟭 (RibbonCat k C) ≅ 𝟭 (RibbonCat k C)) (h : RibbonCat.IsCrossingTwist M Br Rg ϑ)
    (A B : RibbonCat k C) (P : ℝ → Fin 2 → Block)
    (hP : Block.Homotopic (fun t => ![Block.cross Block.front Block.lHalf Block.rHalf t,
      Block.cross Block.back Block.rHalf Block.lHalf t]) P)
    (E : Diagram (Boundary.tensor A B) (Boundary.tensor B A))
    (hE : E.figure = Boundary.tubeFigure A (fun t => P t 0) ⊔
      Boundary.tubeFigure B (fun t => P t 1)) :
    Arrow.mk (β_ A B).hom = Arrow.mk (E.hom k) := by
  obtain ⟨E₀, hE₀, e⟩ := h.2.1 A B
  have epath : (fun t => ![Block.cross Block.front Block.lHalf Block.rHalf t,
      Block.cross Block.back Block.rHalf Block.lHalf t]) = fun t (j : Fin 2) =>
      Block.slide3 (![Block.lHalf, Block.rHalf] j)
        (![Block.front.comp Block.lHalf, Block.back.comp Block.rHalf] j)
        (![Block.front.comp Block.rHalf, Block.back.comp Block.lHalf] j)
        (![Block.rHalf, Block.lHalf] j) t := by
    funext t j
    fin_cases j <;> rfl
  rw [epath] at hP
  have hX : (Boundary.tensor A B).pts = ⋃ j : Fin 2, Boundary.movePt
      (Block.slide3 (![Block.lHalf, Block.rHalf] j)
        (![Block.front.comp Block.lHalf, Block.back.comp Block.rHalf] j)
        (![Block.front.comp Block.rHalf, Block.back.comp Block.lHalf] j)
        (![Block.rHalf, Block.lHalf] j) 0) '' ((![A, B] : Fin 2 → Boundary C) j).pts := by
    simp only [Block.slide3_zero]
    exact Boundary.tensor_pts_eq_iUnion A B
  have hY : (Boundary.tensor B A).pts = ⋃ j : Fin 2, Boundary.movePt
      (Block.slide3 (![Block.lHalf, Block.rHalf] j)
        (![Block.front.comp Block.lHalf, Block.back.comp Block.rHalf] j)
        (![Block.front.comp Block.rHalf, Block.back.comp Block.lHalf] j)
        (![Block.rHalf, Block.lHalf] j) 1) '' ((![A, B] : Fin 2 → Boundary C) j).pts := by
    simp only [Block.slide3_one]
    exact Boundary.tensor_pts_eq_iUnion' A B
  have hE' : E.figure = ⨆ j : Fin 2, ((![A, B] : Fin 2 → Boundary C) j).tubeFigure
      (fun t => P t j) := by
    rw [iSup_fin_two]
    exact hE
  have hiso := isomorphic_tubes_of_homotopic (![A, B] : Fin 2 → Boundary C)
    Block.isPath_braid hP hX hY E₀ E (hE₀.trans (Boundary.braidFigure_eq_iSup A B)) hE'
  rw [e]
  unfold Diagram.hom
  rw [Quot.sound hiso]

/-- A diagram of tubes along a path of block configurations may be replaced by a diagram of
tubes along a homotopic path: if an arrow is the morphism of a diagram in which a family of
objects is carried along a path, then it is the morphism of a diagram in which the family is
carried along any homotopic path of block configurations with the same ends, and there is such
a diagram. -/
theorem exists_tubes_of_homotopic {κ : Type} [Fintype κ] (A : κ → Boundary C)
    {P P' : ℝ → κ → Block} (hP : Block.IsPath P) (hP' : Block.IsPath P')
    (h : Block.Homotopic P P') {X Y : Boundary C}
    (hX : X.pts = ⋃ j, Boundary.movePt (P 0 j) '' (A j).pts)
    (hY : Y.pts = ⋃ j, Boundary.movePt (P 1 j) '' (A j).pts) (h0 : P 0 = P' 0)
    (h1 : P 1 = P' 1) {f : Arrow (RibbonCat k C)}
    (hf : ∃ E : Diagram X Y, E.figure = ⨆ j, (A j).tubeFigure (fun t => P t j) ∧
      f = Arrow.mk (E.hom k)) :
    ∃ E : Diagram X Y, E.figure = ⨆ j, (A j).tubeFigure (fun t => P' t j) ∧
      f = Arrow.mk (E.hom k) := by
  obtain ⟨E, hE, e⟩ := hf
  obtain ⟨E', hE'⟩ := exists_diagram_tubeFigure A hP' X Y (h0 ▸ hX) (h1 ▸ hY)
  refine ⟨E', hE', e.trans (congrArg Arrow.mk ?_)⟩
  unfold Diagram.hom
  rw [Quot.sound (isomorphic_tubes_of_homotopic A hP h hX hY E E' hE hE')]

/-- The condition of crossings and twists does not depend on the paths of blocks chosen for the
crossing and for the full turn, within their homotopy classes: the paths of the two factors of
a braiding may be replaced by any path of block configurations from the two halves of the
square to the two halves exchanged that is homotopic to the path of the crossing, and the path
of the full turn by any homotopic path of one block from the whole square to itself. -/
theorem isCrossingTwist_iff_of_homotopic (M : MonoidalCategory (RibbonCat k C))
    (Br : @BraidedCategory (RibbonCat k C) _ M) (Rg : @RightRigidCategory (RibbonCat k C) _ M)
    (ϑ : 𝟭 (RibbonCat k C) ≅ 𝟭 (RibbonCat k C)) {P : ℝ → Fin 2 → Block} {Q : ℝ → Block}
    (hP : Block.IsPath P)
    (hPh : Block.Homotopic (fun t => ![Block.cross Block.front Block.lHalf Block.rHalf t,
      Block.cross Block.back Block.rHalf Block.lHalf t]) P)
    (hP0 : P 0 = ![Block.lHalf, Block.rHalf]) (hP1 : P 1 = ![Block.rHalf, Block.lHalf])
    (hQ : Block.IsPath fun t (_ : Fin 1) => Q t)
    (hQh : Block.Homotopic (fun t (_ : Fin 1) => Block.fullTurn t) fun t _ => Q t)
    (hQ0 : Q 0 = Block.one) (hQ1 : Q 1 = Block.one) :
    RibbonCat.IsCrossingTwist M Br Rg ϑ ↔
      letI := M
      letI := Br
      letI := Rg
      RibbonCat.IsCrossingTwist.IsJuxtaposition M ∧
      (∀ A B : RibbonCat k C, ∃ E : Diagram (Boundary.tensor A B) (Boundary.tensor B A),
        E.figure = Boundary.tubeFigure A (fun t => P t 0) ⊔
            Boundary.tubeFigure B (fun t => P t 1) ∧
          Arrow.mk (β_ A B).hom = Arrow.mk (E.hom k)) ∧
      (∀ A : RibbonCat k C, ∃ E : Diagram A A, E.figure = Boundary.tubeFigure A Q ∧
        Arrow.mk (ϑ.hom.app A) = Arrow.mk (E.hom k)) ∧
      (∀ A : RibbonCat k C, Aᘁ = Boundary.dual A) ∧
      (∀ (P : RibbonCat k C) (c : ℝ), Boundary.IsPush P c →
        ∃ E : Diagram Boundary.empty (Boundary.tensor P (Boundary.dual P)),
          E.figure = Boundary.arcsFigure true c P ∧ Arrow.mk (η_ P Pᘁ) = Arrow.mk (E.hom k)) ∧
      ∀ (P : RibbonCat k C) (c : ℝ), Boundary.IsPush P c →
        ∃ E : Diagram (Boundary.tensor (Boundary.dual P) P) Boundary.empty,
          E.figure = Boundary.arcsFigure false c P ∧
            Arrow.mk (ε_ P Pᘁ) = Arrow.mk (E.hom k) := by
  let _ := M
  let _ := Br
  let _ := Rg
  have p0 : (fun t => ![Block.cross Block.front Block.lHalf Block.rHalf t,
      Block.cross Block.back Block.rHalf Block.lHalf t]) 0 = ![Block.lHalf, Block.rHalf] := by
    simp [Block.cross, Block.slide3_zero]
  have p1 : (fun t => ![Block.cross Block.front Block.lHalf Block.rHalf t,
      Block.cross Block.back Block.rHalf Block.lHalf t]) 1 = ![Block.rHalf, Block.lHalf] := by
    simp [Block.cross, Block.slide3_one]
  have kb : ∀ A B : RibbonCat k C,
      (∃ E : Diagram (Boundary.tensor A B) (Boundary.tensor B A),
        E.figure = Boundary.braidFigure A B ∧ Arrow.mk (β_ A B).hom = Arrow.mk (E.hom k)) ↔
      ∃ E : Diagram (Boundary.tensor A B) (Boundary.tensor B A),
        E.figure = Boundary.tubeFigure A (fun t => P t 0) ⊔
            Boundary.tubeFigure B (fun t => P t 1) ∧
          Arrow.mk (β_ A B).hom = Arrow.mk (E.hom k) := by
    intro A B
    have fig : ∀ R : ℝ → Fin 2 → Block, Boundary.tubeFigure A (fun t => R t 0) ⊔
        Boundary.tubeFigure B (fun t => R t 1) =
        ⨆ j : Fin 2, ((![A, B] : Fin 2 → Boundary C) j).tubeFigure (fun t => R t j) := by
      intro R
      rw [iSup_fin_two]
      rfl
    have hX : (Boundary.tensor A B).pts = ⋃ j : Fin 2, Boundary.movePt
        ((fun t => ![Block.cross Block.front Block.lHalf Block.rHalf t,
          Block.cross Block.back Block.rHalf Block.lHalf t]) 0 j) ''
        ((![A, B] : Fin 2 → Boundary C) j).pts := by
      rw [p0]
      exact Boundary.tensor_pts_eq_iUnion A B
    have hY : (Boundary.tensor B A).pts = ⋃ j : Fin 2, Boundary.movePt
        ((fun t => ![Block.cross Block.front Block.lHalf Block.rHalf t,
          Block.cross Block.back Block.rHalf Block.lHalf t]) 1 j) ''
        ((![A, B] : Fin 2 → Boundary C) j).pts := by
      rw [p1]
      exact Boundary.tensor_pts_eq_iUnion' A B
    have e : Boundary.braidFigure A B = ⨆ j : Fin 2, ((![A, B] : Fin 2 → Boundary C) j).tubeFigure
        (fun t => (fun t => ![Block.cross Block.front Block.lHalf Block.rHalf t,
          Block.cross Block.back Block.rHalf Block.lHalf t]) t j) := by
      rw [iSup_fin_two]
      rfl
    rw [e, fig]
    exact ⟨exists_tubes_of_homotopic _ Block.isPath_cross hP hPh hX hY (p0.trans hP0.symm)
        (p1.trans hP1.symm),
      exists_tubes_of_homotopic _ hP Block.isPath_cross hPh.symm (hP0 ▸ p0 ▸ hX)
        (hP1 ▸ p1 ▸ hY) (hP0.trans p0.symm) (hP1.trans p1.symm)⟩
  have kt : ∀ A : RibbonCat k C,
      (∃ E : Diagram A A, E.figure = Boundary.tubeFigure A Block.fullTurn ∧
        Arrow.mk (ϑ.hom.app A) = Arrow.mk (E.hom k)) ↔
      ∃ E : Diagram A A, E.figure = Boundary.tubeFigure A Q ∧
        Arrow.mk (ϑ.hom.app A) = Arrow.mk (E.hom k) := by
    intro A
    have fig : ∀ R : ℝ → Block, Boundary.tubeFigure A R =
        ⨆ _ : Fin 1, Boundary.tubeFigure A (fun t => (fun t (_ : Fin 1) => R t) t 0) :=
      fun R => iSup_const.symm
    have hX : ∀ m : Block, m = Block.one →
        Boundary.pts A = ⋃ _ : Fin 1, Boundary.movePt m '' Boundary.pts A := by
      rintro m rfl
      rw [iUnion_const, image_congr fun a _ => Boundary.movePt_one a, image_id']
    have q0 : (fun t (_ : Fin 1) => Block.fullTurn t) 0 = (fun t (_ : Fin 1) => Q t) 0 := by
      funext _
      exact Block.fullTurn_zero.trans hQ0.symm
    have q1 : (fun t (_ : Fin 1) => Block.fullTurn t) 1 = (fun t (_ : Fin 1) => Q t) 1 := by
      funext _
      exact Block.fullTurn_one.trans hQ1.symm
    rw [fig Block.fullTurn, fig Q]
    exact ⟨exists_tubes_of_homotopic (fun _ : Fin 1 => A) Block.isPath_fullTurn hQ hQh
        (hX _ Block.fullTurn_zero) (hX _ Block.fullTurn_one) q0 q1,
      exists_tubes_of_homotopic (fun _ : Fin 1 => A) hQ Block.isPath_fullTurn hQh.symm
        (hX _ hQ0) (hX _ hQ1) q0.symm q1.symm⟩
  unfold RibbonCat.IsCrossingTwist
  exact and_congr_right fun _ => and_congr (forall₂_congr kb)
    (and_congr_left' (forall_congr' kt))

/-- A crossing in which the second factor stays behind is the crossing, up to homotopy: two
resting paths of rectangles, from the two halves of the square to the two halves exchanged, in
which the second rectangle is never in front of the first, form a path of block configurations
that is homotopic to the path of the crossing. -/
theorem isPath_homotopic_cross_of_behind {P : ℝ → Fin 2 → Block}
    (hs : ∀ j, Block.IsResting fun t => P t j) (hr : ∀ t j, Block.IsRect (P t j))
    (hb : ∀ t, Block.Behind (P t 1) (P t 0)) (h0 : P 0 = ![Block.lHalf, Block.rHalf])
    (h1 : P 1 = ![Block.rHalf, Block.lHalf]) :
    Block.IsPath P ∧ Block.Homotopic (fun t =>
      ![Block.cross Block.front Block.lHalf Block.rHalf t,
        Block.cross Block.back Block.rHalf Block.lHalf t]) P := by
  have key : ∀ {R : ℝ → Fin 2 → Block}, (∀ t j, Block.IsRect (R t j)) →
      (∀ t, Block.Behind (R t 1) (R t 0)) → ∀ t,
      Block.IsFrontBack ![true, false] (fun _ _ => False) (R t) := by
    intro R hr hb t
    refine ⟨hr t, fun _ _ h => h.elim, fun i j hi hj => ?_⟩
    fin_cases i <;> fin_cases j <;> simp at hi hj
    exact hb t
  have hP : Block.IsPath P :=
    Block.isPath_of_isResting hs fun t => (key hr hb t).isConfig (by decide)
  refine ⟨hP, Block.homotopic_of_isFrontBack (by decide) Block.isPath_cross hP
    (key (fun t j => ?_) fun t => Block.behind_cross t) (key hr hb) ?_ ?_⟩
  · fin_cases j
    · exact Block.isRect_cross_front t
    · exact Block.isRect_cross_back t
  · rw [h0]
    simp [Block.cross, Block.slide3_zero]
  · rw [h1]
    simp [Block.cross, Block.slide3_one]

/-- The full turn does not depend on how fast the block shrinks before it turns: if the block
shrinks to half its size between the heights `1 / 9` and `b`, for any `b` with `1 / 9 < b` and
`b ≤ 4 / 9`, instead of between the heights `1 / 9` and `2 / 9`, the path is still a path of
block configurations with one block, and it is homotopic to the path of the full turn. -/
theorem isPath_homotopic_fullTurn_of_shrink {b : ℝ} (hb : 1 / 9 < b) (hb' : b ≤ 4 / 9) :
    Block.IsPath (fun t (_ : Fin 1) =>
      Block.spin (1 - (smoothStep (1 / 9) b t - smoothStep (7 / 9) (8 / 9) t) / 2)
        (2 * Real.pi * smoothStep (4 / 9) (5 / 9) t)) ∧
    Block.Homotopic (fun t (_ : Fin 1) => Block.fullTurn t) fun t _ =>
      Block.spin (1 - (smoothStep (1 / 9) b t - smoothStep (7 / 9) (8 / 9) t) / 2)
        (2 * Real.pi * smoothStep (4 / 9) (5 / 9) t) := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ → ℝ → ℝ, c = fun a t =>
      1 - (smoothStep (1 / 9) a t - smoothStep (7 / 9) (8 / 9) t) / 2 := ⟨_, rfl⟩
  have hcd : ∀ a, ContDiff ℝ ∞ (c a) := by
    intro a
    rw [hc]
    exact contDiff_const.sub
      (((contDiff_smoothStep _ _).sub (contDiff_smoothStep _ _)).div_const 2)
  have F : ∀ a, 1 / 9 < a → a ≤ 4 / 9 → ∀ t, 1 / 2 ≤ c a t ∧ c a t ≤ 1 ∧
      (4 / 9 ≤ t → t ≤ 5 / 9 → c a t = 1 / 2) ∧ (t ≤ 1 / 9 → c a t = 1) ∧
      (8 / 9 ≤ t → c a t = 1) := by
    intro a ha ha' t
    have a1 := smoothStep_nonneg (1 / 9) a t
    have a2 := smoothStep_le_one (1 / 9) a t
    have a3 := smoothStep_nonneg (7 / 9) (8 / 9) t
    have a4 := smoothStep_le_one (7 / 9) (8 / 9) t
    simp only [hc]
    rcases le_or_gt t (7 / 9) with ht | ht
    · have e3 : smoothStep (7 / 9) (8 / 9) t = 0 := smoothStep_of_le (by norm_num) ht
      refine ⟨by linarith, by linarith, fun h1 _ => ?_, fun h1 => ?_, fun h1 => by linarith⟩
      · rw [e3, smoothStep_of_ge ha (by linarith)]
        norm_num
      · rw [e3, smoothStep_of_le ha h1]
        norm_num
    · have e1 : smoothStep (1 / 9) a t = 1 := smoothStep_of_ge ha (by linarith)
      refine ⟨by linarith, by linarith, fun _ h2 => by linarith, fun h1 => by linarith,
        fun h1 => ?_⟩
      rw [e1, smoothStep_of_ge (by norm_num) h1]
      norm_num
  have cfg : ∀ t x, 1 / 2 ≤ x → x ≤ 1 → (4 / 9 ≤ t → t ≤ 5 / 9 → x = 1 / 2) →
      Block.IsConfig (fun _ : Fin 1 =>
        Block.spin x (2 * Real.pi * smoothStep (4 / 9) (5 / 9) t)) := by
    intro t x hx hx' hm
    rcases le_or_gt t (4 / 9) with ht | ht
    · have e2 : smoothStep (4 / 9) (5 / 9) t = 0 := smoothStep_of_le (by norm_num) ht
      exact Block.isConfig_spin (by linarith) (Or.inr ⟨hx', by simp [e2], by simp [e2]⟩)
    · rcases le_or_gt t (5 / 9) with ht' | ht'
      · exact Block.isConfig_spin (by linarith) (Or.inl (hm ht.le ht').le)
      · have e2 : smoothStep (4 / 9) (5 / 9) t = 1 := smoothStep_of_ge (by norm_num) ht'.le
        exact Block.isConfig_spin (by linarith) (Or.inr ⟨hx', by simp [e2], by simp [e2]⟩)
  have path : ∀ a, 1 / 9 < a → a ≤ 4 / 9 → Block.IsPath (fun t (_ : Fin 1) =>
      Block.spin (c a t) (2 * Real.pi * smoothStep (4 / 9) (5 / 9) t)) := by
    intro a ha ha'
    refine ⟨contDiff_pi.2 fun _ => ?_, fun t => cfg t _ (F a ha ha' t).1 (F a ha ha' t).2.1
      (F a ha ha' t).2.2.1, ⟨1 / 9, by norm_num, fun t ht => funext fun _ => ?_,
      fun t ht => funext fun _ => ?_⟩⟩
    · have hφ : ContDiff ℝ ∞ fun t : ℝ => 2 * Real.pi * smoothStep (4 / 9) (5 / 9) t :=
        contDiff_const.mul (contDiff_smoothStep _ _)
      have hcos := Real.contDiff_cos.comp hφ
      have hsin := Real.contDiff_sin.comp hφ
      have h := hcd a
      exact ((contDiff_const.sub ((h.mul (hcos.sub hsin)).div_const 2)).prodMk
        (contDiff_const.sub ((h.mul (hsin.add hcos)).div_const 2))).prodMk
          (((h.mul hcos).prodMk (h.mul hsin)).prodMk ((h.mul hsin).neg.prodMk (h.mul hcos)))
    · show Block.spin (c a t) _ = Block.spin (c a 0) _
      rw [(F a ha ha' t).2.2.2.1 ht, (F a ha ha' 0).2.2.2.1 (by norm_num),
        smoothStep_of_le (by norm_num) (by linarith : t ≤ 4 / 9),
        smoothStep_of_le (by norm_num) (by norm_num : (0 : ℝ) ≤ 4 / 9)]
    · show Block.spin (c a t) _ = Block.spin (c a 1) _
      rw [(F a ha ha' t).2.2.2.2 (by linarith), (F a ha ha' 1).2.2.2.2 (by norm_num),
        smoothStep_of_ge (by norm_num) (by linarith : (5 : ℝ) / 9 ≤ t),
        smoothStep_of_ge (by norm_num) (by norm_num : (5 : ℝ) / 9 ≤ 1)]
  have hP := path b hb hb'
  have hP₀ := path (2 / 9) (by norm_num) (by norm_num)
  have hstep : Block.HomotopyStep
      (fun t (_ : Fin 1) => Block.spin (c (2 / 9) t) (2 * Real.pi * smoothStep (4 / 9) (5 / 9) t))
      (fun t (_ : Fin 1) => Block.spin (c b t) (2 * Real.pi * smoothStep (4 / 9) (5 / 9) t)) := by
    refine Block.homotopyStep_of_segment hP₀.contDiff hP.contDiff (fun u hu t => ?_)
      (δ := 1 / 9) (by norm_num) fun t ht => funext fun _ => ?_
    · have e : (1 - u) • (fun _ : Fin 1 =>
            Block.spin (c (2 / 9) t) (2 * Real.pi * smoothStep (4 / 9) (5 / 9) t)) +
          u • (fun _ : Fin 1 =>
            Block.spin (c b t) (2 * Real.pi * smoothStep (4 / 9) (5 / 9) t)) =
          fun _ : Fin 1 => Block.spin ((1 - u) * c (2 / 9) t + u * c b t)
            (2 * Real.pi * smoothStep (4 / 9) (5 / 9) t) := by
        funext _
        simp only [Pi.add_apply, Pi.smul_apply, Block.spin, Prod.smul_mk, Prod.mk_add_mk,
          smul_eq_mul]
        refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)) <;>
          simp <;> ring
      rw [e]
      obtain ⟨f1, f2, f3, -⟩ := F (2 / 9) (by norm_num) (by norm_num) t
      obtain ⟨g1, g2, g3, -⟩ := F b hb hb' t
      refine cfg t _ ?_ ?_ fun h1 h2 => ?_
      · nlinarith [mul_nonneg (sub_nonneg.2 hu.2) (sub_nonneg.2 f1),
          mul_nonneg hu.1 (sub_nonneg.2 g1)]
      · nlinarith [mul_nonneg (sub_nonneg.2 hu.2) (sub_nonneg.2 f2),
          mul_nonneg hu.1 (sub_nonneg.2 g2)]
      · rw [f3 h1 h2, g3 h1 h2]
        ring
    · show Block.spin (c (2 / 9) t) _ = Block.spin (c b t) _
      rcases ht with ht | ht
      · rw [(F _ (by norm_num) (by norm_num) t).2.2.2.1 ht, (F b hb hb' t).2.2.2.1 ht]
      · rw [(F _ (by norm_num) (by norm_num) t).2.2.2.2 (by linarith),
          (F b hb hb' t).2.2.2.2 (by linarith)]
  subst hc
  exact ⟨hP, Relation.EqvGen.rel _ _ hstep⟩

end Choices

section Positions

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
variable {k : Type w} [CommRing k]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The ribbons of a tube pass, at each height, through the points of the object moved by the
block of that height. -/
theorem mem_image_fst_tubeFigure (A : Boundary C) (P : ℝ → Block)
    {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} (ha : a ∈ A.pts) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (((P t).app a.1).1, ((P t).app a.1).2, t) ∈ (fun z => z.1) '' (A.tubeFigure P).1 := by
  rw [image_fst_tubeFigure]
  exact ⟨a, ha, t, ht, rfl⟩

/-- Under the monoidal structure of juxtaposition a point of the first factor at `(x, y)` gives
the point of the tensor product at `(x, y / 2)`, with the second component of its framing
halved: the first copy of the square is retracted onto the half `y < 1 / 2`. -/
theorem tensorObj_fst_of_isJuxtaposition [M : MonoidalCategory (RibbonCat k C)]
    (h : RibbonCat.IsCrossingTwist.IsJuxtaposition M) (A B : RibbonCat k C)
    (a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) (ha : a ∈ Boundary.pts A) :
    ((a.1.1, a.1.2 / 2), (a.2.1.1, a.2.1.2 / 2), a.2.2) ∈
      Boundary.pts (A ⊗ B : RibbonCat k C) := by
  rw [h.1 A B]
  exact (mem_tensor_pts A B _).2 (Or.inl ⟨a, ha, rfl⟩)

/-- Under the monoidal structure of juxtaposition the tensor product of the object with one
point at the centre of the square and of the unit object has its point at `(1 / 2, 1 / 4)`:
the first factor goes to the half `y < 1 / 2`. -/
theorem tensorObj_point_unit_of_isJuxtaposition [M : MonoidalCategory (RibbonCat k C)]
    (hJ : RibbonCat.IsCrossingTwist.IsJuxtaposition M) (X : C)
    (h : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ openSquare)
    (P : RibbonCat k C) (hP : P = Boundary.point (1 / 2, 1 / 2) h X true) :
    (((1 / 2 : ℝ), (1 / 4 : ℝ)), ((1 : ℝ), (0 : ℝ)), X, true) ∈
      Boundary.pts (P ⊗ 𝟙_ (RibbonCat k C) : RibbonCat k C) := by
  rw [hJ.1, hJ.2.1, hP, mem_tensor_pts]
  refine Or.inl ⟨_, rfl, ?_⟩
  norm_num

/-- Under the monoidal structure of juxtaposition the right unitor of `A` is the morphism of a
diagram whose ribbons stand over the points of `A` from the height `2 / 3` on: the slide of
the factor to its place in `A` is over at that height. -/
theorem rightUnitor_end_of_isJuxtaposition [M : MonoidalCategory (RibbonCat k C)]
    (h : RibbonCat.IsCrossingTwist.IsJuxtaposition M) (A : RibbonCat k C) :
    ∃ E : Diagram (Boundary.tensor A Boundary.empty) A,
      Arrow.mk (ρ_ A).hom = Arrow.mk (E.hom k) ∧
        ∀ a ∈ Boundary.pts A, ∀ t ∈ Icc (2 / 3 : ℝ) 1,
          (a.1.1, a.1.2, t) ∈ (fun z => z.1) '' E.figure.1 := by
  obtain ⟨E, hE, e⟩ := h.2.2.2.2.2.2.2.2.2 A
  refine ⟨E, e, fun a ha t ht => ?_⟩
  have h1 := mem_image_fst_tubeFigure A (Block.slide Block.lHalf Block.one) ha
    (t := t) ⟨by linarith [ht.1], ht.2⟩
  rw [slide_end _ _ ht.1, Block.app_one] at h1
  rw [hE]
  exact h1

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- In the figure of the associator the ribbons of the three tensor factors stand, up to the
height `1 / 3`, over their places in `(A ⊗ B) ⊗ D`, and from the height `2 / 3` on over their
places in `A ⊗ (B ⊗ D)`. -/
theorem image_fst_assocFigure {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (A B D : Boundary C) :
    (t ≤ 1 / 3 →
      (∀ a ∈ A.pts, (a.1.1, a.1.2 / 4, t) ∈
        (fun z => z.1) '' (Boundary.assocFigure A B D).1) ∧
      (∀ b ∈ B.pts, (b.1.1, (1 + b.1.2) / 4, t) ∈
        (fun z => z.1) '' (Boundary.assocFigure A B D).1) ∧
      ∀ d ∈ D.pts, (d.1.1, (1 + d.1.2) / 2, t) ∈
        (fun z => z.1) '' (Boundary.assocFigure A B D).1) ∧
    (2 / 3 ≤ t →
      (∀ a ∈ A.pts, (a.1.1, a.1.2 / 2, t) ∈
        (fun z => z.1) '' (Boundary.assocFigure A B D).1) ∧
      (∀ b ∈ B.pts, (b.1.1, (2 + b.1.2) / 4, t) ∈
        (fun z => z.1) '' (Boundary.assocFigure A B D).1) ∧
      ∀ d ∈ D.pts, (d.1.1, (3 + d.1.2) / 4, t) ∈
        (fun z => z.1) '' (Boundary.assocFigure A B D).1) := by
  have e : (Boundary.assocFigure A B D).1 =
      (A.tubeFigure (Block.slide (Block.lHalf.comp Block.lHalf) Block.lHalf)).1 ∪
        (B.tubeFigure (Block.slide (Block.lHalf.comp Block.rHalf)
          (Block.rHalf.comp Block.lHalf))).1 ∪
        (D.tubeFigure (Block.slide Block.rHalf (Block.rHalf.comp Block.rHalf))).1 := rfl
  rw [e, image_union, image_union]
  refine ⟨fun h => ⟨fun a ha => ?_, fun b hb => ?_, fun d hd => ?_⟩,
    fun h => ⟨fun a ha => ?_, fun b hb => ?_, fun d hd => ?_⟩⟩
  · have h1 := mem_image_fst_tubeFigure A
      (Block.slide (Block.lHalf.comp Block.lHalf) Block.lHalf) ha ht
    rw [slide_start _ _ h, Block.app_comp, lHalf_app, lHalf_app] at h1
    refine Or.inl (Or.inl ?_)
    convert h1 using 2
    simp only [Prod.mk.injEq]
    exact ⟨by ring, trivial⟩
  · have h1 := mem_image_fst_tubeFigure B
      (Block.slide (Block.lHalf.comp Block.rHalf) (Block.rHalf.comp Block.lHalf)) hb ht
    rw [slide_start _ _ h, Block.app_comp, rHalf_app, lHalf_app] at h1
    refine Or.inl (Or.inr ?_)
    convert h1 using 2
    simp only [Prod.mk.injEq]
    exact ⟨by ring, trivial⟩
  · have h1 := mem_image_fst_tubeFigure D
      (Block.slide Block.rHalf (Block.rHalf.comp Block.rHalf)) hd ht
    rw [slide_start _ _ h, rHalf_app] at h1
    exact Or.inr h1
  · have h1 := mem_image_fst_tubeFigure A
      (Block.slide (Block.lHalf.comp Block.lHalf) Block.lHalf) ha ht
    rw [slide_end _ _ h, lHalf_app] at h1
    exact Or.inl (Or.inl h1)
  · have h1 := mem_image_fst_tubeFigure B
      (Block.slide (Block.lHalf.comp Block.rHalf) (Block.rHalf.comp Block.lHalf)) hb ht
    rw [slide_end _ _ h, Block.app_comp, lHalf_app, rHalf_app] at h1
    refine Or.inl (Or.inr ?_)
    convert h1 using 2
    simp only [Prod.mk.injEq]
    exact ⟨by ring, trivial⟩
  · have h1 := mem_image_fst_tubeFigure D
      (Block.slide Block.rHalf (Block.rHalf.comp Block.rHalf)) hd ht
    rw [slide_end _ _ h, Block.app_comp, rHalf_app, rHalf_app] at h1
    refine Or.inr ?_
    convert h1 using 2
    simp only [Prod.mk.injEq]
    exact ⟨by ring, trivial⟩

/-- Under the monoidal structure of juxtaposition the associator is the morphism of a diagram
in which, up to the height `1 / 3`, the ribbons of the three tensor factors stand over their
places in `(A ⊗ B) ⊗ D`: the quarter `y < 1 / 4`, the quarter `1 / 4 < y < 1 / 2` and the
half `y > 1 / 2`. -/
theorem associator_start_of_isJuxtaposition [M : MonoidalCategory (RibbonCat k C)]
    (h : RibbonCat.IsCrossingTwist.IsJuxtaposition M) (A B D : RibbonCat k C) :
    ∃ E : Diagram (Boundary.tensor (Boundary.tensor A B) D)
        (Boundary.tensor A (Boundary.tensor B D)),
      Arrow.mk (α_ A B D).hom = Arrow.mk (E.hom k) ∧ ∀ t ∈ Icc (0 : ℝ) (1 / 3),
        (∀ a ∈ Boundary.pts A, (a.1.1, a.1.2 / 4, t) ∈ (fun z => z.1) '' E.figure.1) ∧
        (∀ b ∈ Boundary.pts B, (b.1.1, (1 + b.1.2) / 4, t) ∈ (fun z => z.1) '' E.figure.1) ∧
        ∀ d ∈ Boundary.pts D, (d.1.1, (1 + d.1.2) / 2, t) ∈ (fun z => z.1) '' E.figure.1 := by
  obtain ⟨E, hE, e'⟩ := h.2.2.2.2.2.2.2.1 A B D
  refine ⟨E, e', fun t ht => ?_⟩
  rw [hE]
  exact (image_fst_assocFigure ⟨ht.1, by linarith [ht.2]⟩ A B D).1 ht.2

/-- Under the monoidal structure of juxtaposition the associator is the morphism of a diagram
in which, from the height `2 / 3` on, the ribbons of the three tensor factors stand over their
places in `A ⊗ (B ⊗ D)`: the half `y < 1 / 2`, the quarter `1 / 2 < y < 3 / 4` and the
quarter `y > 3 / 4`. -/
theorem associator_end_of_isJuxtaposition [M : MonoidalCategory (RibbonCat k C)]
    (h : RibbonCat.IsCrossingTwist.IsJuxtaposition M) (A B D : RibbonCat k C) :
    ∃ E : Diagram (Boundary.tensor (Boundary.tensor A B) D)
        (Boundary.tensor A (Boundary.tensor B D)),
      Arrow.mk (α_ A B D).hom = Arrow.mk (E.hom k) ∧ ∀ t ∈ Icc (2 / 3 : ℝ) 1,
        (∀ a ∈ Boundary.pts A, (a.1.1, a.1.2 / 2, t) ∈ (fun z => z.1) '' E.figure.1) ∧
        (∀ b ∈ Boundary.pts B, (b.1.1, (2 + b.1.2) / 4, t) ∈ (fun z => z.1) '' E.figure.1) ∧
        ∀ d ∈ Boundary.pts D, (d.1.1, (3 + d.1.2) / 4, t) ∈ (fun z => z.1) '' E.figure.1 := by
  obtain ⟨E, hE, e'⟩ := h.2.2.2.2.2.2.2.1 A B D
  refine ⟨E, e', fun t ht => ?_⟩
  rw [hE]
  exact (image_fst_assocFigure ⟨by linarith [ht.1], ht.2⟩ A B D).2 ht.1

/-- Under the structure of crossings and twists the braiding of `A` and `B` is the morphism of
a diagram in which, at the height `1 / 3`, the ribbons over the points of `A` stand in the
front half of the square: the point `(x, y)` of `A` is at `((1 + x) / 2, y / 2)`. -/
theorem braiding_front_of_isCrossingTwist [M : MonoidalCategory (RibbonCat k C)]
    [Br : BraidedCategory (RibbonCat k C)] [Rg : RightRigidCategory (RibbonCat k C)]
    (ϑ : 𝟭 (RibbonCat k C) ≅ 𝟭 (RibbonCat k C)) (h : RibbonCat.IsCrossingTwist M Br Rg ϑ)
    (A B : RibbonCat k C) :
    ∃ E : Diagram (Boundary.tensor A B) (Boundary.tensor B A),
      Arrow.mk (β_ A B).hom = Arrow.mk (E.hom k) ∧
        ∀ a ∈ Boundary.pts A,
          ((1 + a.1.1) / 2, a.1.2 / 2, 1 / 3) ∈ (fun z => z.1) '' E.figure.1 := by
  obtain ⟨E, hE, e⟩ := h.2.1 A B
  refine ⟨E, e, fun a ha => ?_⟩
  have h1 := mem_image_fst_tubeFigure A (Block.cross Block.front Block.lHalf Block.rHalf) ha
    (t := 1 / 3) ⟨by norm_num, by norm_num⟩
  rw [cross_third, Block.app_comp, lHalf_app, front_app] at h1
  rw [hE]
  obtain ⟨z, hz, hz1⟩ := h1
  exact ⟨z, Or.inl hz, hz1⟩

/-- Under the structure of crossings and twists the braiding of `A` and `B` is the morphism of
a diagram in which, at the height `1 / 3`, the ribbons over the points of `B` stand in the back
half of the square: the point `(x, y)` of `B` is at `(x / 2, (1 + y) / 2)`. -/
theorem braiding_back_of_isCrossingTwist [M : MonoidalCategory (RibbonCat k C)]
    [Br : BraidedCategory (RibbonCat k C)] [Rg : RightRigidCategory (RibbonCat k C)]
    (ϑ : 𝟭 (RibbonCat k C) ≅ 𝟭 (RibbonCat k C)) (h : RibbonCat.IsCrossingTwist M Br Rg ϑ)
    (A B : RibbonCat k C) :
    ∃ E : Diagram (Boundary.tensor A B) (Boundary.tensor B A),
      Arrow.mk (β_ A B).hom = Arrow.mk (E.hom k) ∧
        ∀ b ∈ Boundary.pts B,
          (b.1.1 / 2, (1 + b.1.2) / 2, 1 / 3) ∈ (fun z => z.1) '' E.figure.1 := by
  obtain ⟨E, hE, e⟩ := h.2.1 A B
  refine ⟨E, e, fun b hb => ?_⟩
  have h1 := mem_image_fst_tubeFigure B (Block.cross Block.back Block.rHalf Block.lHalf) hb
    (t := 1 / 3) ⟨by norm_num, by norm_num⟩
  rw [cross_third, Block.app_comp, rHalf_app, back_app] at h1
  rw [hE]
  obtain ⟨z, hz, hz1⟩ := h1
  exact ⟨z, Or.inr hz, hz1⟩

/-- Under the structure of crossings and twists the braiding of `A` and `B` is the morphism of
a diagram in which the ribbons over the points of `A` have reached the front half of the
square at the height `2 / 9`, before they change sides. -/
theorem braiding_two_ninths_of_isCrossingTwist [M : MonoidalCategory (RibbonCat k C)]
    [Br : BraidedCategory (RibbonCat k C)] [Rg : RightRigidCategory (RibbonCat k C)]
    (ϑ : 𝟭 (RibbonCat k C) ≅ 𝟭 (RibbonCat k C)) (hC : RibbonCat.IsCrossingTwist M Br Rg ϑ)
    (A B : RibbonCat k C) :
    ∃ E : Diagram (Boundary.tensor A B) (Boundary.tensor B A),
      Arrow.mk (β_ A B).hom = Arrow.mk (E.hom k) ∧
        ∀ a ∈ Boundary.pts A,
          ((1 + a.1.1) / 2, a.1.2 / 2, 2 / 9) ∈ (fun z => z.1) '' E.figure.1 := by
  obtain ⟨E, hE, e⟩ := hC.2.1 A B
  refine ⟨E, e, fun a ha => ?_⟩
  have h1 := mem_image_fst_tubeFigure A (Block.cross Block.front Block.lHalf Block.rHalf) ha
    (t := 2 / 9) ⟨by norm_num, by norm_num⟩
  rw [cross_two_ninths, Block.app_comp, lHalf_app, front_app] at h1
  rw [hE]
  obtain ⟨z, hz, hz1⟩ := h1
  exact ⟨z, Or.inl hz, hz1⟩

/-- Under the structure of crossings and twists the twist of `A` is the morphism of a diagram
in which, at the height `2 / 9`, the ribbons over the points of `A` have moved half-way towards
the centre of the square: the block has half its size and has not turned. -/
theorem twist_two_ninths_of_isCrossingTwist [M : MonoidalCategory (RibbonCat k C)]
    [Br : BraidedCategory (RibbonCat k C)] [Rg : RightRigidCategory (RibbonCat k C)]
    (ϑ : 𝟭 (RibbonCat k C) ≅ 𝟭 (RibbonCat k C)) (h : RibbonCat.IsCrossingTwist M Br Rg ϑ)
    (A : RibbonCat k C) :
    ∃ E : Diagram A A, Arrow.mk (ϑ.hom.app A) = Arrow.mk (E.hom k) ∧
      ∀ a ∈ Boundary.pts A, (1 / 4 + a.1.1 / 2, 1 / 4 + a.1.2 / 2, 2 / 9) ∈
        (fun z => z.1) '' E.figure.1 := by
  obtain ⟨E, hE, e⟩ := h.2.2.1 A
  refine ⟨E, e, fun a ha => ?_⟩
  have h1 := mem_image_fst_tubeFigure A Block.fullTurn ha (t := 2 / 9)
    ⟨by norm_num, by norm_num⟩
  rw [fullTurn_two_ninths] at h1
  rw [hE]
  convert h1 using 2
  · simp [Block.spin, Block.app]
    ring
  · simp [Block.spin, Block.app]
    ring

/-- Under the structure of crossings and twists the twist of `A` is the morphism of a diagram
whose ribbons start, at the height `0`, at the points of `A`. -/
theorem twist_start_of_isCrossingTwist [M : MonoidalCategory (RibbonCat k C)]
    [Br : BraidedCategory (RibbonCat k C)] [Rg : RightRigidCategory (RibbonCat k C)]
    (ϑ : 𝟭 (RibbonCat k C) ≅ 𝟭 (RibbonCat k C)) (h : RibbonCat.IsCrossingTwist M Br Rg ϑ)
    (A : RibbonCat k C) :
    ∃ E : Diagram A A, Arrow.mk (ϑ.hom.app A) = Arrow.mk (E.hom k) ∧
      ∀ a ∈ Boundary.pts A, (a.1.1, a.1.2, 0) ∈ (fun z => z.1) '' E.figure.1 := by
  obtain ⟨E, hE, e⟩ := h.2.2.1 A
  refine ⟨E, e, fun a ha => ?_⟩
  have h1 := mem_image_fst_tubeFigure A Block.fullTurn ha (t := 0) ⟨le_rfl, zero_le_one⟩
  rw [fullTurn_start, Block.app_one] at h1
  rw [hE]
  exact h1

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The ribbons of the arcs over an object pass through the points of the arcs of its
points. -/
theorem mem_image_fst_arcsFigure (top : Bool) (c : ℝ) (A : Boundary C)
    {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} (ha : a ∈ A.pts) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    arc top c a.1 s ∈ (fun z => z.1) '' (A.arcsFigure top c).1 := by
  rw [image_fst_arcsFigure]
  exact mem_iUnion₂.2 ⟨a, ha, s, hs, rfl⟩

/-- Under the structure of crossings and twists the unit of the duality of `P` is the morphism
of a diagram whose ribbons start on the top face over the points of the first factor of
`P ⊗ Pᘁ`: the arc of the point `(x, y)` of `P` starts over `(x, y / 2)`. -/
theorem coevaluation_start_of_isCrossingTwist [M : MonoidalCategory (RibbonCat k C)]
    [Br : BraidedCategory (RibbonCat k C)] [Rg : RightRigidCategory (RibbonCat k C)]
    (ϑ : 𝟭 (RibbonCat k C) ≅ 𝟭 (RibbonCat k C)) (h : RibbonCat.IsCrossingTwist M Br Rg ϑ)
    (P : RibbonCat k C) (c : ℝ) (hc : Boundary.IsPush P c) :
    ∃ E : Diagram Boundary.empty (Boundary.tensor P (Boundary.dual P)),
      Arrow.mk (η_ P Pᘁ) = Arrow.mk (E.hom k) ∧
        ∀ a ∈ Boundary.pts P, (a.1.1, a.1.2 / 2, 1) ∈ (fun z => z.1) '' E.figure.1 := by
  obtain ⟨E, hE, e⟩ := h.2.2.2.2.1 P c hc
  refine ⟨E, e, fun a ha => ?_⟩
  have h1 := mem_image_fst_arcsFigure true c P ha (s := 0) ⟨le_rfl, zero_le_one⟩
  rw [arc_zero] at h1
  rw [hE]
  exact h1

/-- Under the structure of crossings and twists the unit of the duality of `P` is the morphism
of a diagram in which the ribbon of each point `(x, y)` of `P` passes, at its lowest point,
through the plane of first coordinate `x + c * y`, for every admissible push `c`. -/
theorem coevaluation_half_of_isCrossingTwist [M : MonoidalCategory (RibbonCat k C)]
    [Br : BraidedCategory (RibbonCat k C)] [Rg : RightRigidCategory (RibbonCat k C)]
    (ϑ : 𝟭 (RibbonCat k C) ≅ 𝟭 (RibbonCat k C)) (h : RibbonCat.IsCrossingTwist M Br Rg ϑ)
    (P : RibbonCat k C) (c : ℝ) (hc : Boundary.IsPush P c) :
    ∃ E : Diagram Boundary.empty (Boundary.tensor P (Boundary.dual P)),
      Arrow.mk (η_ P Pᘁ) = Arrow.mk (E.hom k) ∧
        ∀ a ∈ Boundary.pts P, (a.1.1 + c * a.1.2, a.1.2 / 2 + 1 / 4, 1 / 2) ∈
          (fun z => z.1) '' E.figure.1 := by
  obtain ⟨E, hE, e⟩ := h.2.2.2.2.1 P c hc
  refine ⟨E, e, fun a ha => ?_⟩
  have h1 := mem_image_fst_arcsFigure true c P ha (s := 1 / 2) ⟨by norm_num, by norm_num⟩
  rw [arc_half] at h1
  rw [hE]
  exact h1

/-- Under the structure of crossings and twists the unit of the duality of `P` is the morphism
of a diagram in which the ribbon of each point `(x, y)` of `P` passes through the point over
`(x, (1 + y) / 2)` at every height from `5 / 6` on, for every admissible push `c`: in its last
sixth an arc is straight below its end. -/
theorem coevaluation_leg_of_isCrossingTwist [M : MonoidalCategory (RibbonCat k C)]
    [Br : BraidedCategory (RibbonCat k C)] [Rg : RightRigidCategory (RibbonCat k C)]
    (ϑ : 𝟭 (RibbonCat k C) ≅ 𝟭 (RibbonCat k C)) (h : RibbonCat.IsCrossingTwist M Br Rg ϑ)
    (P : RibbonCat k C) (c : ℝ) (hc : Boundary.IsPush P c) :
    ∃ E : Diagram Boundary.empty (Boundary.tensor P (Boundary.dual P)),
      Arrow.mk (η_ P Pᘁ) = Arrow.mk (E.hom k) ∧
        ∀ a ∈ Boundary.pts P, ∀ s ∈ Icc (5 / 6 : ℝ) 1,
          (a.1.1, (1 + a.1.2) / 2, s) ∈ (fun z => z.1) '' E.figure.1 := by
  obtain ⟨E, hE, e⟩ := h.2.2.2.2.1 P c hc
  refine ⟨E, e, fun a ha s hs => ?_⟩
  have h1 := mem_image_fst_arcsFigure true c P ha (s := s) ⟨by linarith [hs.1], hs.2⟩
  have e1 : arc true c a.1 s = (a.1.1, (1 + a.1.2) / 2, s) := by
    rw [arc, arcBump_of_ge hs.1, smoothStep_of_ge (by norm_num) (by linarith [hs.1]),
      arcHeight_of_ge (by linarith [hs.1])]
    refine Prod.ext (by simp) (Prod.ext ?_ ?_)
    · simp only []
      ring
    · simp only [level, outward, if_true]
      ring
  rw [e1] at h1
  rw [hE]
  exact h1

/-- Under the structure of crossings and twists the unit of the duality of `P` is the morphism
of a diagram that stays in the upper half of the cube, and the counit the morphism of a
diagram that stays in the lower half: the arcs of a cap have their ends on the top face and
those of a cup on the bottom face, and both reach the height `1 / 2`. -/
theorem coevaluation_height_of_isCrossingTwist [M : MonoidalCategory (RibbonCat k C)]
    [Br : BraidedCategory (RibbonCat k C)] [Rg : RightRigidCategory (RibbonCat k C)]
    (ϑ : 𝟭 (RibbonCat k C) ≅ 𝟭 (RibbonCat k C)) (h : RibbonCat.IsCrossingTwist M Br Rg ϑ)
    (P : RibbonCat k C) (c : ℝ) (hc : Boundary.IsPush P c) :
    (∃ E : Diagram Boundary.empty (Boundary.tensor P (Boundary.dual P)),
      Arrow.mk (η_ P Pᘁ) = Arrow.mk (E.hom k) ∧ ∀ z ∈ E.figure.1, 1 / 2 ≤ z.1.2.2) ∧
    ∃ E : Diagram (Boundary.tensor (Boundary.dual P) P) Boundary.empty,
      Arrow.mk (ε_ P Pᘁ) = Arrow.mk (E.hom k) ∧ ∀ z ∈ E.figure.1, z.1.2.2 ≤ 1 / 2 := by
  have key : ∀ (c : ℝ) (p v : ℝ × ℝ) (σ : ℝ) (X : C),
      (∀ z ∈ (arcFigure true c p v σ X).1, 1 / 2 ≤ z.1.2.2) ∧
        ∀ z ∈ (arcFigure false c p v σ X).1, z.1.2.2 ≤ 1 / 2 := by
    intro c p v σ X
    constructor
    · rintro _ ⟨s, -, a, -, b, -, e, rfl⟩
      have h := arcHeight_le_half s
      simp only [arc, level, outward, if_true]
      linarith
    · rintro _ ⟨s, -, a, -, b, -, e, rfl⟩
      have h := arcHeight_le_half s
      simp only [arc, level, outward]
      norm_num
      linarith
  constructor
  · obtain ⟨E, hE, e⟩ := h.2.2.2.2.1 P c hc
    refine ⟨E, e, fun z hz => ?_⟩
    rw [hE] at hz
    simp only [Boundary.arcsFigure, Prod.fst_iSup, iSup_eq_iUnion, mem_iUnion] at hz
    obtain ⟨a, ha, hz⟩ := hz
    exact (key _ _ _ _ _).1 z hz
  · obtain ⟨E, hE, e⟩ := h.2.2.2.2.2 P c hc
    refine ⟨E, e, fun z hz => ?_⟩
    rw [hE] at hz
    simp only [Boundary.arcsFigure, Prod.fst_iSup, iSup_eq_iUnion, mem_iUnion] at hz
    obtain ⟨a, ha, hz⟩ := hz
    exact (key _ _ _ _ _).2 z hz

/-- Under the structure of crossings and twists the unit of the duality of `P` is the morphism
of a diagram in which the ribbon of each point whose framing has a first component that is not
negative is, at its lowest point, framed by the first coordinate direction and runs in the
second coordinate direction, against that direction when the point is directed by `+`. -/
theorem coevaluation_framing_of_isCrossingTwist [M : MonoidalCategory (RibbonCat k C)]
    [Br : BraidedCategory (RibbonCat k C)] [Rg : RightRigidCategory (RibbonCat k C)]
    (ϑ : 𝟭 (RibbonCat k C) ≅ 𝟭 (RibbonCat k C)) (h : RibbonCat.IsCrossingTwist M Br Rg ϑ)
    (P : RibbonCat k C) (c : ℝ) (hc : Boundary.IsPush P c) :
    ∃ E : Diagram Boundary.empty (Boundary.tensor P (Boundary.dual P)),
      Arrow.mk (η_ P Pᘁ) = Arrow.mk (E.hom k) ∧
        ∀ a ∈ Boundary.pts P, 0 ≤ a.2.1.1 →
          ((a.1.1 + c * a.1.2, a.1.2 / 2 + 1 / 4, 1 / 2), (0, -outward a.2.2.2, 0),
            (1, 0, 0), a.2.2.1) ∈ E.figure.1 := by
  obtain ⟨E, hE, e⟩ := h.2.2.2.2.1 P c hc
  refine ⟨E, e, fun a ha hv => ?_⟩
  rw [hE]
  have hmem : ((arc true c a.1 (1 / 2), ((1 / 3 : ℝ) * -outward a.2.2.2) •
      deriv (arc true c a.1) (1 / 2), (1 : ℝ) • arcFraming a.2.1 (1 / 2) +
        (0 : ℝ) • deriv (arc true c a.1) (1 / 2), a.2.2.1) :
      (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) ∈ (Boundary.arcsFigure true c P).1 := by
    simp only [Boundary.arcsFigure, Prod.fst_iSup, iSup_eq_iUnion, mem_iUnion]
    exact ⟨a, ha, 1 / 2, ⟨by norm_num, by norm_num⟩, 1 / 3, by norm_num, 1, one_pos, 0, rfl⟩
  rw [arc_half, deriv_arc_half, arcFraming_half_of_nonneg hv] at hmem
  convert hmem using 2
  simp
  ring

/-- An object with two points one behind the other: under the structure of crossings and
twists the unit of the duality of the tensor product of two objects with one point each over
the centre of the square is the morphism of a diagram of its two arcs pushed by any number
strictly between `0` and `2 / 3`; these are the admissible pushes of this object. -/
theorem coevaluation_same_fst_of_isCrossingTwist [M : MonoidalCategory (RibbonCat k C)]
    [Br : BraidedCategory (RibbonCat k C)] [Rg : RightRigidCategory (RibbonCat k C)]
    (ϑ : 𝟭 (RibbonCat k C) ≅ 𝟭 (RibbonCat k C)) (hC : RibbonCat.IsCrossingTwist M Br Rg ϑ)
    (X : C) (d d' : Bool) (h : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ openSquare) (Q : RibbonCat k C)
    (hQ : Q = (Boundary.point (1 / 2, 1 / 2) h X d).tensor (Boundary.point (1 / 2, 1 / 2) h X d'))
    {c : ℝ} (h0 : 0 < c) (h1 : c < 2 / 3) :
    ∃ E : Diagram Boundary.empty (Boundary.tensor Q (Boundary.dual Q)),
      E.figure = Boundary.arcsFigure true c Q ∧ Arrow.mk (η_ Q Qᘁ) = Arrow.mk (E.hom k) := by
  subst hQ
  exact hC.2.2.2.2.1 _ c ((isPush_point_tensor_point_iff X d d' h c).2 ⟨h0, h1⟩)

end Positions

section Example

variable (k : Type w) [CommRing k] (C : Type u) [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C]

/-- **The example of the source.** Over every commutative ring and for every category of
colours, the ribbon diagrams over the square carry a monoidal structure which is the one of
juxtaposition: the tensor product of juxtaposition with the straight slides of the tensor
factors as associator and unitors. The naturality of these slides, the pentagon and the
triangle hold up to isotopy of diagrams. -/
theorem exists_isJuxtaposition :
    ∃ M : MonoidalCategory (RibbonCat k C), RibbonCat.IsCrossingTwist.IsJuxtaposition M :=
  ⟨RibbonCat.monoidalCategory k C, RibbonCat.isJuxtaposition_monoidalCategory k C⟩

/-- The two copies of the square fill the square: there is a monoidal structure of
juxtaposition under which every point of the open square off the line `y = 1 / 2` is the
position of a point of a tensor product of two objects. -/
theorem exists_isJuxtaposition_covering :
    ∃ M : MonoidalCategory (RibbonCat k C), RibbonCat.IsCrossingTwist.IsJuxtaposition M ∧
      ∀ p ∈ openSquare, p.2 ≠ 1 / 2 → ∃ A B : RibbonCat k C,
        ∃ a ∈ Boundary.pts (M.tensorObj A B), a.1 = p := by
  refine ⟨RibbonCat.monoidalCategory k C, RibbonCat.isJuxtaposition_monoidalCategory k C, ?_⟩
  intro p hp hp2
  have hJ := RibbonCat.isJuxtaposition_monoidalCategory k C
  simp only [openSquare, mem_prod, mem_Ioo] at hp
  rcases lt_or_gt_of_ne hp2 with h | h
  · have hq : (p.1, 2 * p.2) ∈ openSquare := by
      simp only [openSquare, mem_prod, mem_Ioo]
      exact ⟨hp.1, by linarith [hp.2.1], by linarith⟩
    obtain ⟨A, hA⟩ : ∃ A : RibbonCat k C, A = Boundary.point (p.1, 2 * p.2) hq (𝟙_ C) true :=
      ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B : RibbonCat k C, B = Boundary.empty := ⟨_, rfl⟩
    refine ⟨A, B, ((p.1, p.2), (1, 0), 𝟙_ C, true), ?_, rfl⟩
    rw [hJ.1, hA, hB, mem_tensor_pts]
    refine Or.inl ⟨_, rfl, ?_⟩
    norm_num
  · have hq : (p.1, 2 * p.2 - 1) ∈ openSquare := by
      simp only [openSquare, mem_prod, mem_Ioo]
      exact ⟨hp.1, by linarith, by linarith [hp.2.2]⟩
    obtain ⟨A, hA⟩ : ∃ A : RibbonCat k C, A = Boundary.empty := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B : RibbonCat k C,
        B = Boundary.point (p.1, 2 * p.2 - 1) hq (𝟙_ C) true := ⟨_, rfl⟩
    refine ⟨A, B, ((p.1, p.2), (1, 0), 𝟙_ C, true), ?_, rfl⟩
    rw [hJ.1, hA, hB, mem_tensor_pts]
    refine Or.inr ⟨_, rfl, ?_⟩
    norm_num

/-- **The example of the source.** Over every commutative ring and for every category of
colours, the ribbon diagrams over the square carry the structure of crossings and twists: the
monoidal structure of juxtaposition, the braiding of crossing ribbons, the duals of reversed
directions with the caps and the cups of arcs as units and counits, and the twist of the full
turn. The hexagons, the naturality of the braiding and of the twist and the two zigzag
identities of the caps and the cups hold up to isotopy of diagrams. The twist is compatible
with the braiding: the twist of a tensor product is the braiding of the two factors, followed
by the braiding back, followed by the twists of the two factors, since the full turn of a
juxtaposition is isotopic to this composite. With the caps and the cups the twist is a ribbon
structure: the dual morphism of the full turn of an object is the full turn of the dual
object, since a ribbon with a full turn between a cup and a cap is isotopic to the full turn
of the reversed ribbon. -/
theorem exists_isCrossingTwist :
    ∃ (M : MonoidalCategory (RibbonCat k C)) (Br : BraidedCategory (RibbonCat k C))
      (Rg : RightRigidCategory (RibbonCat k C)) (ϑ : 𝟭 (RibbonCat k C) ≅ 𝟭 (RibbonCat k C)),
      RibbonCat.IsCrossingTwist.IsJuxtaposition M ∧ RibbonCat.IsCrossingTwist M Br Rg ϑ ∧
        TensorCat.IsRibbon ϑ :=
  ⟨RibbonCat.monoidalCategory k C, RibbonCat.braidedCategory k C,
    RibbonCat.rightRigidCategory k C, RibbonCat.twistIso k C,
    RibbonCat.isJuxtaposition_monoidalCategory k C, RibbonCat.isCrossingTwist k C,
    RibbonCat.isRibbon_twistIso k C⟩

variable {C}

/-- Over a ring in which `1 ≠ 0` the morphism of a diagram is not zero, so the example is not a
structure on a category with a single morphism between any two objects. -/
theorem hom_ne_zero [Nontrivial k] {A B : RibbonCat k C} (F : Diagram A B) : F.hom k ≠ 0 := by
  unfold Diagram.hom
  exact Finsupp.single_ne_zero.2 one_ne_zero

/-- In the example, the tensor product of the morphisms of two diagrams is the morphism of
every juxtaposition of the two, as morphisms between the same objects. -/
theorem tensorHom_hom_monoidalCategory {A B A' B' : Boundary C} (F : Diagram A B)
    (G : Diagram A' B') (H : Diagram (A.tensor A') (B.tensor B')) (hH : F.IsTensor G H) :
    (RibbonCat.monoidalCategory k C).tensorHom (F.hom k) (G.hom k) = H.hom k :=
  RibbonCat.tensorHom_toHom k hH

/-- In the example, over a ring in which `1 ≠ 0`, the tensor product of the morphisms of two
diagrams is not zero. -/
theorem tensorHom_hom_ne_zero [Nontrivial k] {A B A' B' : RibbonCat k C} (F : Diagram A B)
    (G : Diagram A' B') :
    (RibbonCat.monoidalCategory k C).tensorHom (F.hom k) (G.hom k) ≠ 0 := by
  obtain ⟨H, hH⟩ := F.exists_isTensor G
  rw [tensorHom_hom_monoidalCategory k F G H hH]
  exact hom_ne_zero k H

/-- In the example, the associator is the morphism of every diagram in which the three tensor
factors slide along straight paths from their places in `(A ⊗ B) ⊗ D` to their places in
`A ⊗ (B ⊗ D)`, and its inverse is the morphism of every diagram in which they slide back. -/
theorem associator_monoidalCategory (A B D : Boundary C)
    (E : Diagram ((A.tensor B).tensor D) (A.tensor (B.tensor D)))
    (hE : E.figure = Boundary.assocFigure A B D)
    (E' : Diagram (A.tensor (B.tensor D)) ((A.tensor B).tensor D))
    (hE' : E'.figure = A.tubeFigure (Block.slide Block.lHalf (Block.lHalf.comp Block.lHalf)) ⊔
      B.tubeFigure (Block.slide (Block.rHalf.comp Block.lHalf) (Block.lHalf.comp Block.rHalf)) ⊔
      D.tubeFigure (Block.slide (Block.rHalf.comp Block.rHalf) Block.rHalf)) :
    ((RibbonCat.monoidalCategory k C).associator A B D).hom = E.hom k ∧
      ((RibbonCat.monoidalCategory k C).associator A B D).inv = E'.hom k := by
  refine ⟨RibbonCat.assocHom_eq k A B D hE, ?_⟩
  refine RibbonCat.slideHom_eq k Block.isStrip_assoc_target Block.isStrip_assoc_source
    (Boundary.tensor_tensor_pts' A B D) (Boundary.tensor_tensor_pts A B D) (hE'.trans ?_)
  rw [iSup_fin_three]
  rfl

end Example

section Senses

variable (k : Type w) [CommRing k] (C : Type u) [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C]

/-- **The first factor crosses in front.** There is a structure of crossings and twists, and
under it the braiding of an object with one point directed by `+` and of an object with one
point directed by `-` is the morphism of a diagram with the figure of the braiding in which,
wherever a point of the upward ribbon and a point of the downward ribbon lie on a line parallel
to the first coordinate axis, the point of the upward ribbon, the ribbon of the first factor,
has the larger first coordinate. -/
theorem exists_isCrossingTwist_front :
    ∃ (M : MonoidalCategory (RibbonCat k C)) (Br : BraidedCategory (RibbonCat k C))
      (Rg : RightRigidCategory (RibbonCat k C)) (ϑ : 𝟭 (RibbonCat k C) ≅ 𝟭 (RibbonCat k C)),
      RibbonCat.IsCrossingTwist M Br Rg ϑ ∧
        ∀ (p q : ℝ × ℝ) (hp : p ∈ openSquare) (hq : q ∈ openSquare) (X Y : C)
          (P Q : RibbonCat k C), P = Boundary.point p hp X true →
          Q = Boundary.point q hq Y false →
          ∃ E : Diagram (Boundary.tensor P Q) (Boundary.tensor Q P),
            E.figure = Boundary.braidFigure P Q ∧
              Arrow.mk (β_ P Q).hom = Arrow.mk (E.hom k) ∧
              ∀ z ∈ E.figure.1, ∀ z' ∈ E.figure.1, 0 < z.2.1.2.2 → z'.2.1.2.2 < 0 →
                z.1.2 = z'.1.2 → z'.1.1 < z.1.1 := by
  refine ⟨RibbonCat.monoidalCategory k C, RibbonCat.braidedCategory k C,
    RibbonCat.rightRigidCategory k C, RibbonCat.twistIso k C, RibbonCat.isCrossingTwist k C, ?_⟩
  have hC := RibbonCat.isCrossingTwist k C
  intro p q hp hq X Y P Q hP hQ
  obtain ⟨E, hE, e⟩ := hC.2.1 P Q
  refine ⟨E, hE, e, ?_⟩
  subst hP hQ
  rw [hE]
  have key : ∀ t : ℝ, ((Block.cross Block.front Block.lHalf Block.rHalf t).app p).2 =
      ((Block.cross Block.back Block.rHalf Block.lHalf t).app q).2 →
      ((Block.cross Block.back Block.rHalf Block.lHalf t).app q).1 <
        ((Block.cross Block.front Block.lHalf Block.rHalf t).app p).1 := by
    intro t hy
    simp only [openSquare, mem_prod, mem_Ioo] at hp hq
    have hs2 : 0 < smoothStep (4 / 9) (5 / 9) t ∧ smoothStep (4 / 9) (5 / 9) t < 1 := by
      simp only [Block.cross, Block.slide3, Block.front, Block.back, Block.lHalf, Block.rHalf,
        Block.comp, Block.app, Block.lin, Block.rect, Prod.smul_mk, Prod.mk_add_mk,
        Prod.mk_sub_mk, smul_eq_mul] at hy
      ring_nf at hy
      constructor <;> linarith [hp.2.1, hp.2.2, hq.2.1, hq.2.2]
    have h1 : 4 / 9 < t := by
      by_contra h
      rw [smoothStep_of_le (by norm_num) (not_lt.1 h)] at hs2
      exact lt_irrefl _ hs2.1
    have h2 : t < 5 / 9 := by
      by_contra h
      rw [smoothStep_of_ge (by norm_num) (not_lt.1 h)] at hs2
      exact lt_irrefl _ hs2.2
    have e1 : smoothStep (1 / 9) (2 / 9) t = 1 := smoothStep_of_ge (by norm_num) (by linarith)
    have e3 : smoothStep (7 / 9) (8 / 9) t = 0 := smoothStep_of_le (by norm_num) (by linarith)
    simp only [Block.cross, Block.slide3, Block.front, Block.back, Block.lHalf, Block.rHalf,
      Block.comp, Block.app, Block.lin, Block.rect, Prod.smul_mk, Prod.mk_add_mk,
      Prod.mk_sub_mk, smul_eq_mul, e1, e3]
    ring_nf
    linarith [hp.1.1, hq.1.2]
  have hcA : ContDiff ℝ ∞ (Block.cross Block.front Block.lHalf Block.rHalf) :=
    Block.contDiff_slide3 _ _ _ _
  have hcB : ContDiff ℝ ∞ (Block.cross Block.back Block.rHalf Block.lHalf) :=
    Block.contDiff_slide3 _ _ _ _
  rintro z (hz | hz) z' (hz' | hz') hup hdown hyt
  · obtain ⟨w', ⟨a', ha', t', ht', x', hx', y', hy', u', rfl⟩, rfl⟩ := hz'
    have ea' : a' = (p, (1, 0), X, true) := ha'
    subst ea'
    have h1 : (fderiv ℝ (Block.tube (Block.cross Block.front Block.lHalf Block.rHalf))
        (p.1, p.2, t') (0, 0, x' * outward true)).2.2 = x' * outward true :=
      Block.fderiv_tube_height hcA _ _
    have h2 : x' * outward true < 0 := h1 ▸ hdown
    rw [outward_true, mul_one] at h2
    exact absurd hx' (not_lt.2 h2.le)
  · obtain ⟨w, ⟨a, ha, t, ht, x, hx, y, hy, u, rfl⟩, rfl⟩ := hz
    obtain ⟨w', ⟨a', ha', t', ht', x', hx', y', hy', u', rfl⟩, rfl⟩ := hz'
    have ea : a = (p, (1, 0), X, true) := ha
    have ea' : a' = (q, (1, 0), Y, false) := ha'
    subst ea ea'
    have htt : t = t' := congrArg (fun v : ℝ × ℝ => v.2) hyt
    subst htt
    exact key t (congrArg (fun v : ℝ × ℝ => v.1) hyt)
  · obtain ⟨w, ⟨a, ha, t, ht, x, hx, y, hy, u, rfl⟩, rfl⟩ := hz
    have ea : a = (q, (1, 0), Y, false) := ha
    subst ea
    have h1 : (fderiv ℝ (Block.tube (Block.cross Block.back Block.rHalf Block.lHalf))
        (q.1, q.2, t) (0, 0, x * outward false)).2.2 = x * outward false :=
      Block.fderiv_tube_height hcB _ _
    have h2 : 0 < x * outward false := h1 ▸ hup
    rw [outward_false] at h2
    linarith
  · obtain ⟨w, ⟨a, ha, t, ht, x, hx, y, hy, u, rfl⟩, rfl⟩ := hz
    have ea : a = (q, (1, 0), Y, false) := ha
    subst ea
    have h1 : (fderiv ℝ (Block.tube (Block.cross Block.back Block.rHalf Block.lHalf))
        (q.1, q.2, t) (0, 0, x * outward false)).2.2 = x * outward false :=
      Block.fderiv_tube_height hcB _ _
    have h2 : 0 < x * outward false := h1 ▸ hup
    rw [outward_false] at h2
    linarith

/-- **The sense of the full turn.** There is a structure of crossings and twists, and under it
the twist of an object with one point `p` on the line `y = 1 / 2`, at `x > 1 / 2`, is the
morphism of a diagram with the figure of the full turn whose ribbon is in the half `y ≥ 1 / 2`
up to the height `1 / 2` and in the half `y ≤ 1 / 2` from the height `1 / 2` on: the turn goes
from the first coordinate direction towards the second. -/
theorem exists_isCrossingTwist_turn :
    ∃ (M : MonoidalCategory (RibbonCat k C)) (Br : BraidedCategory (RibbonCat k C))
      (Rg : RightRigidCategory (RibbonCat k C)) (ϑ : 𝟭 (RibbonCat k C) ≅ 𝟭 (RibbonCat k C)),
      RibbonCat.IsCrossingTwist M Br Rg ϑ ∧
        ∀ (p : ℝ × ℝ) (hp : p ∈ openSquare), p.2 = 1 / 2 → 1 / 2 < p.1 →
          ∀ (X : C) (d : Bool) (P : RibbonCat k C), P = Boundary.point p hp X d →
            ∃ E : Diagram P P, E.figure = Boundary.tubeFigure P Block.fullTurn ∧
              Arrow.mk (ϑ.hom.app P) = Arrow.mk (E.hom k) ∧
              ∀ z ∈ E.figure.1, (z.1.2.2 ≤ 1 / 2 → 1 / 2 ≤ z.1.2.1) ∧
                (1 / 2 ≤ z.1.2.2 → z.1.2.1 ≤ 1 / 2) := by
  refine ⟨RibbonCat.monoidalCategory k C, RibbonCat.braidedCategory k C,
    RibbonCat.rightRigidCategory k C, RibbonCat.twistIso k C, RibbonCat.isCrossingTwist k C, ?_⟩
  have hC := RibbonCat.isCrossingTwist k C
  intro p hp hp2 hp1 X d P hP
  obtain ⟨E, hE, e⟩ := hC.2.2.1 P
  refine ⟨E, hE, e, ?_⟩
  subst hP
  rw [hE]
  rintro z ⟨w, ⟨a, ha, t, ht, x, hx, y, hy, u, rfl⟩, rfl⟩
  have ea : a = (p, (1, 0), X, d) := ha
  subst ea
  have hmid : smoothStep (4 / 9) (5 / 9) (1 / 2) = 1 / 2 := by
    have := smoothStep_midpoint (a := 4 / 9) (b := 5 / 9) (by norm_num)
    norm_num at this
    exact this
  have hc : 0 < 1 - (smoothStep (1 / 9) (2 / 9) t - smoothStep (7 / 9) (8 / 9) t) / 2 := by
    linarith [smoothStep_le_one (1 / 9) (2 / 9) t, smoothStep_nonneg (7 / 9) (8 / 9) t]
  have hyv : ((Block.fullTurn t).app p).2 = 1 / 2 +
      (p.1 - 1 / 2) * ((1 - (smoothStep (1 / 9) (2 / 9) t - smoothStep (7 / 9) (8 / 9) t) / 2) *
        Real.sin (2 * Real.pi * smoothStep (4 / 9) (5 / 9) t)) := by
    simp only [Block.fullTurn, Block.spin, Block.app, Prod.smul_mk, Prod.mk_add_mk,
      smul_eq_mul, hp2]
    ring
  have hr0 : 0 < p.1 - 1 / 2 := sub_pos.2 hp1
  have h0 := smoothStep_nonneg (4 / 9) (5 / 9) t
  have h1 := smoothStep_le_one (4 / 9) (5 / 9) t
  constructor
  · intro htle
    have h2 : smoothStep (4 / 9) (5 / 9) t ≤ 1 / 2 :=
      hmid ▸ monotone_smoothStep (by norm_num) htle
    have h3 : 0 ≤ Real.sin (2 * Real.pi * smoothStep (4 / 9) (5 / 9) t) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
    show 1 / 2 ≤ ((Block.fullTurn t).app p).2
    rw [hyv]
    nlinarith [mul_nonneg hr0.le (mul_nonneg hc.le h3)]
  · intro htge
    have h2 : 1 / 2 ≤ smoothStep (4 / 9) (5 / 9) t :=
      hmid ▸ monotone_smoothStep (by norm_num) htge
    have h3 : Real.sin (2 * Real.pi * smoothStep (4 / 9) (5 / 9) t) ≤ 0 := by
      rw [← Real.sin_sub_two_pi]
      exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith [Real.pi_pos])
        (by nlinarith [Real.pi_pos])
    show ((Block.fullTurn t).app p).2 ≤ 1 / 2
    rw [hyv]
    nlinarith [mul_nonneg hr0.le (mul_nonneg hc.le (neg_nonneg.2 h3))]

/-- **The sense of the full turn is the one that the side of the crossing demands.** There is a
structure of crossings and twists, and under it the figures of all braidings are swept by one
path of pairs of disjoint blocks, the first block carrying the first factor and the second block
the second, such that the full turn of the square, followed on its two halves, is homotopic,
among paths of pairs of disjoint blocks with fixed ends, to this path, followed by the same path
with the two blocks exchanged, followed by the full turns of the two halves, each inside its
half: the twist of a tensor product is the braiding, then the braiding back, then the twists of
the two factors. Along both paths the two blocks go once around each other in the same sense;
with the crossing on the other side, or with the full turn in the other sense, they would go
around each other in opposite senses, and the two paths would not be homotopic. -/
theorem exists_isCrossingTwist_balanced :
    ∃ (M : MonoidalCategory (RibbonCat k C)) (Br : BraidedCategory (RibbonCat k C))
      (Rg : RightRigidCategory (RibbonCat k C)) (ϑ : 𝟭 (RibbonCat k C) ≅ 𝟭 (RibbonCat k C)),
      RibbonCat.IsCrossingTwist M Br Rg ϑ ∧ ∃ P : ℝ → Fin 2 → Block, Block.IsPath P ∧
        (∀ A B : RibbonCat k C, ∃ E : Diagram (Boundary.tensor A B) (Boundary.tensor B A),
          E.figure = Boundary.braidFigure A B ∧
            E.figure = Boundary.tubeFigure A (fun t => P t 0) ⊔
              Boundary.tubeFigure B (fun t => P t 1) ∧
            Arrow.mk (β_ A B).hom = Arrow.mk (E.hom k)) ∧
        Block.Homotopic
          (fun t => ![(Block.fullTurn t).comp Block.lHalf, (Block.fullTurn t).comp Block.rHalf])
          (Block.concat P (Block.concat (fun t => ![P t 1, P t 0])
            (fun t => ![Block.lHalf.comp (Block.fullTurn t),
              Block.rHalf.comp (Block.fullTurn t)]))) := by
  have hC := RibbonCat.isCrossingTwist k C
  refine ⟨RibbonCat.monoidalCategory k C, RibbonCat.braidedCategory k C,
    RibbonCat.rightRigidCategory k C, RibbonCat.twistIso k C, hC,
    fun t => ![Block.cross Block.front Block.lHalf Block.rHalf t,
      Block.cross Block.back Block.rHalf Block.lHalf t],
    Block.isPath_cross, fun A B => ?_, Block.fullTurn_tensor_homotopic⟩
  obtain ⟨E, hE, e⟩ := hC.2.1 A B
  exact ⟨E, hE, hE, e⟩

/-- While the two factors of a braiding exchange their places they are separated by the plane
`x = 1 / 2`: there is a structure of crossings and twists, and under it every braiding is the
morphism of a diagram with the figure of the braiding in which no ribbon meets this plane
between the heights `2 / 9` and `7 / 9`. -/
theorem exists_isCrossingTwist_separated :
    ∃ (M : MonoidalCategory (RibbonCat k C)) (Br : BraidedCategory (RibbonCat k C))
      (Rg : RightRigidCategory (RibbonCat k C)) (ϑ : 𝟭 (RibbonCat k C) ≅ 𝟭 (RibbonCat k C)),
      RibbonCat.IsCrossingTwist M Br Rg ϑ ∧
        ∀ A B : RibbonCat k C, ∃ E : Diagram (Boundary.tensor A B) (Boundary.tensor B A),
          E.figure = Boundary.braidFigure A B ∧
            Arrow.mk (β_ A B).hom = Arrow.mk (E.hom k) ∧
            ∀ z ∈ E.figure.1, 2 / 9 ≤ z.1.2.2 → z.1.2.2 ≤ 7 / 9 → z.1.1 ≠ 1 / 2 := by
  refine ⟨RibbonCat.monoidalCategory k C, RibbonCat.braidedCategory k C,
    RibbonCat.rightRigidCategory k C, RibbonCat.twistIso k C, RibbonCat.isCrossingTwist k C, ?_⟩
  have hC := RibbonCat.isCrossingTwist k C
  intro A B
  obtain ⟨E, hE, e⟩ := hC.2.1 A B
  refine ⟨E, hE, e, ?_⟩
  rw [hE]
  rintro z (hz | hz) h1 h2
  · obtain ⟨w, ⟨a, ha, t, ht, x, hx, y, hy, u, rfl⟩, rfl⟩ := hz
    have hsq := Boundary.mem_openSquare A a ha
    simp only [openSquare, mem_prod, mem_Ioo] at hsq
    have h1' : 2 / 9 ≤ t := h1
    have h2' : t ≤ 7 / 9 := h2
    show ((Block.cross Block.front Block.lHalf Block.rHalf t).app (a.1.1, a.1.2)).1 ≠ 1 / 2
    rw [Block.cross, Block.slide3_of_mem h1' h2']
    simp only [Block.front, Block.lHalf, Block.rHalf, Block.comp, Block.app, Block.lin,
      Block.rect, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    ring_nf
    linarith [hsq.1.1]
  · obtain ⟨w, ⟨a, ha, t, ht, x, hx, y, hy, u, rfl⟩, rfl⟩ := hz
    have hsq := Boundary.mem_openSquare B a ha
    simp only [openSquare, mem_prod, mem_Ioo] at hsq
    have h1' : 2 / 9 ≤ t := h1
    have h2' : t ≤ 7 / 9 := h2
    show ((Block.cross Block.back Block.rHalf Block.lHalf t).app (a.1.1, a.1.2)).1 ≠ 1 / 2
    rw [Block.cross, Block.slide3_of_mem h1' h2']
    simp only [Block.back, Block.lHalf, Block.rHalf, Block.comp, Block.app, Block.lin,
      Block.rect, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    ring_nf
    linarith [hsq.1.2]

/-- The second factor of a braiding crosses through the whole back half: there is a structure
of crossings and twists, and under it every point `(x, y)` with `x < 1 / 2` and `y > 1 / 2`
lies, at the height `1 / 3`, on a ribbon of a diagram with the figure of the braiding of two
suitable objects, whose morphism is their braiding. -/
theorem exists_isCrossingTwist_back :
    ∃ (M : MonoidalCategory (RibbonCat k C)) (Br : BraidedCategory (RibbonCat k C))
      (Rg : RightRigidCategory (RibbonCat k C)) (ϑ : 𝟭 (RibbonCat k C) ≅ 𝟭 (RibbonCat k C)),
      RibbonCat.IsCrossingTwist M Br Rg ϑ ∧
        ∀ p : ℝ × ℝ, 0 < p.1 → p.1 < 1 / 2 → 1 / 2 < p.2 → p.2 < 1 →
          ∃ (A B : RibbonCat k C) (E : Diagram (Boundary.tensor A B) (Boundary.tensor B A)),
            E.figure = Boundary.braidFigure A B ∧
              Arrow.mk (β_ A B).hom = Arrow.mk (E.hom k) ∧
              (p.1, p.2, 1 / 3) ∈ (fun z => z.1) '' E.figure.1 := by
  refine ⟨RibbonCat.monoidalCategory k C, RibbonCat.braidedCategory k C,
    RibbonCat.rightRigidCategory k C, RibbonCat.twistIso k C, RibbonCat.isCrossingTwist k C, ?_⟩
  have hC := RibbonCat.isCrossingTwist k C
  intro p hp1 hp2 hp3 hp4
  have hq : (2 * p.1, 2 * p.2 - 1) ∈ openSquare := by
    simp only [openSquare, mem_prod, mem_Ioo]
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  obtain ⟨A, hA⟩ : ∃ A : RibbonCat k C, A = Boundary.empty := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : RibbonCat k C,
      B = Boundary.point (2 * p.1, 2 * p.2 - 1) hq (𝟙_ C) true := ⟨_, rfl⟩
  obtain ⟨E, hE, e⟩ := hC.2.1 A B
  refine ⟨A, B, E, hE, e, ?_⟩
  have hb : ((2 * p.1, 2 * p.2 - 1), ((1 : ℝ), (0 : ℝ)), 𝟙_ C, true) ∈ Boundary.pts B := by
    rw [hB]
    rfl
  have h1 := mem_image_fst_tubeFigure B (Block.cross Block.back Block.rHalf Block.lHalf) hb
    (t := 1 / 3) ⟨by norm_num, by norm_num⟩
  rw [cross_third, Block.app_comp, rHalf_app, back_app] at h1
  rw [hE]
  obtain ⟨z, hz, hz1⟩ := h1
  refine ⟨z, Or.inr hz, hz1.trans ?_⟩
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · show 2 * p.1 / 2 = p.1
    ring
  · show (1 + (2 * p.2 - 1)) / 2 = p.2
    ring

/-- Before it turns, the block of a twist has shrunk to half its size: there is a structure of
crossings and twists, and under it every twist is the morphism of a diagram with the figure of
the full turn in which, between the heights `2 / 9` and `4 / 9`, the ribbons stand in the
middle square `1 / 4 < x < 3 / 4`, `1 / 4 < y < 3 / 4`. -/
theorem exists_isCrossingTwist_shrunk :
    ∃ (M : MonoidalCategory (RibbonCat k C)) (Br : BraidedCategory (RibbonCat k C))
      (Rg : RightRigidCategory (RibbonCat k C)) (ϑ : 𝟭 (RibbonCat k C) ≅ 𝟭 (RibbonCat k C)),
      RibbonCat.IsCrossingTwist M Br Rg ϑ ∧
        ∀ A : RibbonCat k C, ∃ E : Diagram A A,
          E.figure = Boundary.tubeFigure A Block.fullTurn ∧
            Arrow.mk (ϑ.hom.app A) = Arrow.mk (E.hom k) ∧
            ∀ z ∈ E.figure.1, 2 / 9 ≤ z.1.2.2 → z.1.2.2 ≤ 4 / 9 →
              1 / 4 < z.1.1 ∧ z.1.1 < 3 / 4 ∧ 1 / 4 < z.1.2.1 ∧ z.1.2.1 < 3 / 4 := by
  refine ⟨RibbonCat.monoidalCategory k C, RibbonCat.braidedCategory k C,
    RibbonCat.rightRigidCategory k C, RibbonCat.twistIso k C, RibbonCat.isCrossingTwist k C, ?_⟩
  have hC := RibbonCat.isCrossingTwist k C
  intro A
  obtain ⟨E, hE, e⟩ := hC.2.2.1 A
  refine ⟨E, hE, e, ?_⟩
  rw [hE]
  rintro z ⟨w, ⟨a, ha, t, ht, x, hx, y, hy, u, rfl⟩, rfl⟩ h1 h2
  have hsq := Boundary.mem_openSquare A a ha
  simp only [openSquare, mem_prod, mem_Ioo] at hsq
  have h1' : 2 / 9 ≤ t := h1
  have h2' : t ≤ 4 / 9 := h2
  have e1 : smoothStep (1 / 9) (2 / 9) t = 1 := smoothStep_of_ge (by norm_num) h1'
  have e2 : smoothStep (4 / 9) (5 / 9) t = 0 := smoothStep_of_le (by norm_num) h2'
  have e3 : smoothStep (7 / 9) (8 / 9) t = 0 := smoothStep_of_le (by norm_num) (by linarith)
  show 1 / 4 < ((Block.fullTurn t).app (a.1.1, a.1.2)).1 ∧
    ((Block.fullTurn t).app (a.1.1, a.1.2)).1 < 3 / 4 ∧
    1 / 4 < ((Block.fullTurn t).app (a.1.1, a.1.2)).2 ∧
    ((Block.fullTurn t).app (a.1.1, a.1.2)).2 < 3 / 4
  simp only [Block.fullTurn, e1, e2, e3, Block.spin, Block.app, mul_zero, Real.cos_zero,
    Real.sin_zero, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring_nf <;> linarith [hsq.1.1, hsq.1.2, hsq.2.1, hsq.2.2]

end Senses

section Model

/-- A category in which there is exactly one morphism between any two objects carries a
monoidal structure with any given tensor product of objects and any unit object, which is
braided and has any given duals, and a twist. -/
theorem exists_monoidal_of_unique {D : Type u} [Category.{v} D] [∀ X Y : D, Unique (X ⟶ Y)]
    (t : D → D → D) (e : D) (dl : D → D) :
    ∃ (_ : MonoidalCategory D) (_ : BraidedCategory D) (_ : RightRigidCategory D)
      (_ : 𝟭 D ≅ 𝟭 D), (∀ A B : D, A ⊗ B = t A B) ∧ 𝟙_ D = e ∧ ∀ A : D, Aᘁ = dl A := by
  let M : MonoidalCategory D :=
    { tensorObj := t
      whiskerLeft := fun _ _ _ _ => default
      whiskerRight := fun _ _ => default
      tensorHom := fun _ _ => default
      tensorUnit := e
      associator := fun _ _ _ => ⟨default, default, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
      leftUnitor := fun _ => ⟨default, default, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
      rightUnitor := fun _ => ⟨default, default, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
      tensorHom_def := fun _ _ => Subsingleton.elim _ _
      id_tensorHom_id := fun _ _ => Subsingleton.elim _ _
      tensorHom_comp_tensorHom := fun _ _ _ _ => Subsingleton.elim _ _
      whiskerLeft_id := fun _ _ => Subsingleton.elim _ _
      id_whiskerRight := fun _ _ => Subsingleton.elim _ _
      associator_naturality := fun _ _ _ => Subsingleton.elim _ _
      leftUnitor_naturality := fun _ => Subsingleton.elim _ _
      rightUnitor_naturality := fun _ => Subsingleton.elim _ _
      pentagon := fun _ _ _ _ => Subsingleton.elim _ _
      triangle := fun _ _ => Subsingleton.elim _ _ }
  let Br : BraidedCategory D :=
    { braiding := fun _ _ => ⟨default, default, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
      braiding_naturality_right := fun _ _ _ _ => Subsingleton.elim _ _
      braiding_naturality_left := fun _ _ => Subsingleton.elim _ _
      hexagon_forward := fun _ _ _ => Subsingleton.elim _ _
      hexagon_reverse := fun _ _ _ => Subsingleton.elim _ _ }
  let Rg : RightRigidCategory D :=
    { rightDual := fun A =>
        { rightDual := dl A
          exact :=
            { coevaluation' := default
              evaluation' := default
              coevaluation_evaluation' := Subsingleton.elim _ _
              evaluation_coevaluation' := Subsingleton.elim _ _ } } }
  exact ⟨M, Br, Rg, Iso.refl _, fun _ _ => rfl, rfl, fun _ => rfl⟩

/-- In a category with at most one morphism between any two objects, two morphisms are equal
as arrows as soon as their sources are equal and their targets are equal. -/
theorem arrow_mk_eq_of_subsingleton {D : Type u} [Category.{v} D]
    [∀ X Y : D, Subsingleton (X ⟶ Y)] {X Y X' Y' : D} (f : X ⟶ Y) (g : X' ⟶ Y') (hX : X = X')
    (hY : Y = Y') : Arrow.mk f = Arrow.mk g := by
  subst hX
  subst hY
  exact congrArg Arrow.mk (Subsingleton.elim _ _)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

variable {k : Type w} [CommRing k]

/-- When any two morphisms between the same objects are equal, a monoidal structure is the one
of juxtaposition as soon as its tensor product of objects is the juxtaposition and its unit
object is empty: every diagram that the condition asks for exists. -/
theorem isJuxtaposition_of_subsingleton [∀ A B : RibbonCat k C, Subsingleton (A ⟶ B)]
    (M : MonoidalCategory (RibbonCat k C))
    (hM : ∀ A B : RibbonCat k C, A ⊗ B = Boundary.tensor A B)
    (he : 𝟙_ (RibbonCat k C) = Boundary.empty) : RibbonCat.IsCrossingTwist.IsJuxtaposition M := by
  refine ⟨hM, he, fun _ _ _ => Subsingleton.elim _ _,
    fun _ _ _ => Subsingleton.elim _ _, fun _ _ _ => Subsingleton.elim _ _,
    fun _ _ _ => Subsingleton.elim _ _, fun F G => ?_, fun A B D => ?_, fun A => ?_,
    fun A => ?_⟩
  · obtain ⟨H, hH⟩ := F.exists_isTensor G
    exact ⟨H, hH, arrow_mk_eq_of_subsingleton _ _ (hM _ _) (hM _ _)⟩
  · obtain ⟨E, hE⟩ := exists_diagram_associator A B D
    exact ⟨E, hE, arrow_mk_eq_of_subsingleton _ _ (by rw [hM, hM]) (by rw [hM, hM])⟩
  · obtain ⟨E, hE⟩ := exists_diagram_leftUnitor A
    exact ⟨E, hE, arrow_mk_eq_of_subsingleton _ _ (by rw [hM, he]) rfl⟩
  · obtain ⟨E, hE⟩ := exists_diagram_rightUnitor A
    exact ⟨E, hE, arrow_mk_eq_of_subsingleton _ _ (by rw [hM, he]) rfl⟩

/-- A structure that fails: over a ring with one element, the monoidal structure whose tensor
product puts the first object into the half `y > 1 / 2` and the second into the half
`y < 1 / 2` is not the one of juxtaposition. -/
theorem exists_not_isJuxtaposition_of_subsingleton [Subsingleton k] (X : C)
    (h : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ openSquare) :
    ∃ M : MonoidalCategory (RibbonCat k C),
      (∀ A B : RibbonCat k C, A ⊗ B = Boundary.tensor B A) ∧
        ¬ RibbonCat.IsCrossingTwist.IsJuxtaposition M := by
  have hun : ∀ A B : RibbonCat k C, Unique (A ⟶ B) := fun A B =>
    inferInstanceAs (Unique (RibbonCat.Hom k A B))
  obtain ⟨M, -, -, -, hM, -, -⟩ := exists_monoidal_of_unique (D := RibbonCat k C)
    (fun A B => Boundary.tensor B A) Boundary.empty (fun A => Boundary.dual A)
  refine ⟨M, hM, fun hJ => ?_⟩
  have e : Boundary.tensor Boundary.empty (Boundary.point (1 / 2, 1 / 2) h X true) =
      Boundary.tensor (Boundary.point (1 / 2, 1 / 2) h X true) Boundary.empty :=
    (hM (Boundary.point (1 / 2, 1 / 2) h X true) Boundary.empty).symm.trans (hJ.1 _ _)
  have h1 : (((1 / 2 : ℝ), (1 / 2 : ℝ) / 2), ((1 : ℝ), (0 : ℝ) / 2), X, true) ∈
      ((Boundary.point (1 / 2, 1 / 2) h X true).tensor Boundary.empty).pts := by
    rw [mem_tensor_pts]
    exact Or.inl ⟨_, rfl, rfl⟩
  rw [← e, mem_tensor_pts] at h1
  rcases h1 with ⟨a, ha, -⟩ | ⟨b, hb, h1⟩
  · exact ha
  · have hb' : b = ((1 / 2, 1 / 2), (1, 0), X, true) := hb
    subst hb'
    have h2 : (1 / 2 : ℝ) / 2 = (1 + 1 / 2) / 2 := congrArg (fun z => z.1.2) h1
    norm_num at h2

/-- A structure that fails: over a ring with one element, duals for the monoidal structure of
juxtaposition in which every object is its own dual are not the duals of the structure of
crossings and twists. -/
theorem exists_not_isCrossingTwist_of_subsingleton [Subsingleton k] (X : C)
    (h : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ openSquare) :
    ∃ (M : MonoidalCategory (RibbonCat k C)) (Br : BraidedCategory (RibbonCat k C))
      (Rg : RightRigidCategory (RibbonCat k C)) (ϑ : 𝟭 (RibbonCat k C) ≅ 𝟭 (RibbonCat k C)),
      RibbonCat.IsCrossingTwist.IsJuxtaposition M ∧ (∀ A : RibbonCat k C, Aᘁ = A) ∧
        ¬ RibbonCat.IsCrossingTwist M Br Rg ϑ := by
  have hun : ∀ A B : RibbonCat k C, Unique (A ⟶ B) := fun A B =>
    inferInstanceAs (Unique (RibbonCat.Hom k A B))
  obtain ⟨M, Br, Rg, ϑ, hM, he, hd⟩ := exists_monoidal_of_unique (D := RibbonCat k C)
    (fun A B => Boundary.tensor A B) Boundary.empty (fun A => A)
  exact ⟨M, Br, Rg, ϑ, isJuxtaposition_of_subsingleton M hM he, hd,
    not_isCrossingTwist_of_rightDual_eq ϑ (1 / 2, 1 / 2) h X true _ rfl (hd _)⟩

end Model

section Cylinders

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
variable {k : Type w} [CommRing k]

/-- The square among the cylinders of the source. A monoidal structure of juxtaposition on the ribbon
diagrams over the square and one on those over the cylinder over the open unit interval, in the sense
that is defined for every 1-manifold, have the same tensor product of objects, and their tensor
products of the morphisms of two diagrams and their associators are the morphisms of the same
diagrams. -/
theorem exists_diagram_of_isCylinderJuxtaposition [M : MonoidalCategory (RibbonCat k C)]
    [N : MonoidalCategory (SurfaceRibbonCat k (cylinderOpens unitIntervalOpens) C)]
    (h : RibbonCat.IsCrossingTwist.IsJuxtaposition M)
    (h' : SurfaceRibbonCat.IsCylinderJuxtaposition unitIntervalOpens N) :
    (∀ A B : RibbonCat k C, RibbonCat.toCylinder A ⊗ RibbonCat.toCylinder B =
      RibbonCat.toCylinder (A ⊗ B)) ∧
    (∀ {A B A' B' : Boundary C} (F : Diagram A B) (G : Diagram A' B'),
      ∃ H : Diagram (A.tensor A') (B.tensor B'),
        Arrow.mk (F.hom k ⊗ₘ G.hom k) = Arrow.mk (H.hom k) ∧
          Arrow.mk (F.cylinderHom k ⊗ₘ G.cylinderHom k) = Arrow.mk (H.cylinderHom k)) ∧
    ∀ A B D : RibbonCat k C,
      ∃ E : Diagram (Boundary.tensor (Boundary.tensor A B) D)
          (Boundary.tensor A (Boundary.tensor B D)),
        Arrow.mk (α_ A B D).hom = Arrow.mk (E.hom k) ∧
          Arrow.mk (α_ (RibbonCat.toCylinder A) (RibbonCat.toCylinder B)
            (RibbonCat.toCylinder D)).hom = Arrow.mk (E.cylinderHom k) :=
  have H := RibbonCat.exists_diagram_of_isJuxtaposition h h'
  ⟨H.1, H.2.2.1, H.2.2.2.1⟩

/-- The square among the cylinders of the source. A structure of crossings and twists on the ribbon
diagrams over the square and a ribbon structure over the cylinder over the open unit interval, in the
sense that is defined for every 1-manifold, have the same duals, and their braidings and twists are
the morphisms of the same diagrams. -/
theorem exists_diagram_of_isCylinderRibbon [M : MonoidalCategory (RibbonCat k C)]
    [Br : BraidedCategory (RibbonCat k C)] [Rg : RightRigidCategory (RibbonCat k C)]
    [N : MonoidalCategory (SurfaceRibbonCat k (cylinderOpens unitIntervalOpens) C)]
    [Rg' : RightRigidCategory (SurfaceRibbonCat k (cylinderOpens unitIntervalOpens) C)]
    {Br' : HasIntervalComponents unitIntervalOpens →
      BraidedCategory (SurfaceRibbonCat k (cylinderOpens unitIntervalOpens) C)}
    {ϑ : 𝟭 (RibbonCat k C) ≅ 𝟭 (RibbonCat k C)}
    {ϑ' : HasIntervalComponents unitIntervalOpens →
      (𝟭 (SurfaceRibbonCat k (cylinderOpens unitIntervalOpens) C) ≅
        𝟭 (SurfaceRibbonCat k (cylinderOpens unitIntervalOpens) C))}
    (h : RibbonCat.IsCrossingTwist M Br Rg ϑ)
    (h' : SurfaceRibbonCat.IsCylinderRibbon unitIntervalOpens N Rg' Br' ϑ')
    (hJ : HasIntervalComponents unitIntervalOpens) :
    (∀ A : RibbonCat k C, (RibbonCat.toCylinder A)ᘁ = RibbonCat.toCylinder Aᘁ) ∧
    (∀ A B : RibbonCat k C, ∃ E : Diagram (Boundary.tensor A B) (Boundary.tensor B A),
      Arrow.mk (β_ A B).hom = Arrow.mk (E.hom k) ∧
        Arrow.mk ((Br' hJ).braiding (RibbonCat.toCylinder A) (RibbonCat.toCylinder B)).hom =
          Arrow.mk (E.cylinderHom k)) ∧
    ∀ A : RibbonCat k C, ∃ E : Diagram A A, Arrow.mk (ϑ.hom.app A) = Arrow.mk (E.hom k) ∧
      Arrow.mk ((ϑ' hJ).hom.app (RibbonCat.toCylinder A)) = Arrow.mk (E.cylinderHom k) :=
  RibbonCat.exists_diagram_of_isCrossingTwist h h' hJ

end Cylinders

end RibbonGraphB
