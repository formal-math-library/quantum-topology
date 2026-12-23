/-
Tests of the monoidal structure, the duals, the braiding and the twist of coloured ribbon
diagrams over a cylinder (Cooke, Excision of skein categories and factorisation homology,
Remark 1.7).
-/
import Canon.RibbonGraph.Cylinder
import Canon.Lemmas.RibbonGraph.Cylinder.SquareLink
import Canon.Lemmas.RibbonGraph.Cylinder.Objects
import Canon.Lemmas.RibbonGraph.Cylinder.Pushes
import Canon.Lemmas.RibbonGraph.Cylinder.Twist
import Canon.Lemmas.RibbonGraph.Cylinder.SlidePoints
import Canon.Lemmas.RibbonGraph.Cylinder.Unique
import Canon.Lemmas.RibbonGraph.Cylinder.Components
import Canon.Lemmas.RibbonGraph.Cylinder.TensorPts
import Canon.Lemmas.RibbonGraph.Cylinder.Compact
import Canon.Lemmas.RibbonGraph.Cylinder.CircleSurface

/-!
# Tests of the ribbon structure of ribbon diagrams over a cylinder

The tests compute the two retractions of the cylinder, the tensor product and the dual of
objects, the admissible pushes of the arcs of caps and cups, and the components of a 1-manifold
that are intervals: the open unit interval, the two intervals of a union, and the whole line,
which no map affine in the chart parametrises; a circle has none, and over it a structure of the
cylinder has no condition on a braiding. They derive the first consequences of the two
conditions `RibbonGraphB.SurfaceRibbonCat.IsCylinderJuxtaposition` and
`RibbonGraphB.SurfaceRibbonCat.IsCylinderRibbon`. Over the open unit interval the cylinder is the
open square, and the structures are given by the diagrams of the structures over the square. A
structure with the identity as its twist fails, and so does every structure whose unit object has a
point or in which an object with a point is its own dual.
-/

namespace RibbonGraphB

namespace CylinderSanity

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace

open scoped ContDiff Manifold

universe w v u

/-! ### The two retractions of the cylinder -/

section Moves

variable {N : Type*} [TopologicalSpace N]

variable [ChartedSpace (ℝ × ℝ) (N × ℝ)]

/-- A move by `s ↦ a + b * s` with `0 ≤ a`, `0 < b` and `a + b ≤ 1` keeps the points of the
cylinder in the cylinder, between the levels `a` and `a + b`. -/
theorem fibreMove_mem_cylinderOpens (J : Opens N) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hab : a + b ≤ 1) {ξ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (N × ℝ)} (hξ : ξ.proj ∈ cylinderOpens J) :
    (fibreMove a b ξ).proj ∈ cylinderOpens J ∧ a < (fibreMove a b ξ).proj.2 ∧
      (fibreMove a b ξ).proj.2 < a + b := by
  have h2 : ξ.proj.2 ∈ Ioo (0 : ℝ) 1 := hξ.2
  have h3 : 0 < b * ξ.proj.2 := mul_pos hb h2.1
  have h4 : b * ξ.proj.2 < b * 1 := mul_lt_mul_of_pos_left h2.2 hb
  have e : (fibreMove a b ξ).proj.2 = a + b * ξ.proj.2 := rfl
  refine ⟨⟨hξ.1, ?_, ?_⟩, ?_, ?_⟩
  · show 0 < a + b * ξ.proj.2
    linarith
  · show a + b * ξ.proj.2 < 1
    linarith
  · rw [e]
    linarith
  · rw [e]
    linarith

/-- The two retractions have disjoint images of the cylinder: a point moved by `l` lies below
the level `1 / 2` and a point moved by `r` above it. -/
theorem fibreMove_lower_ne_upper (J : Opens N) {ξ ξ' : TangentBundle 𝓘(ℝ, ℝ × ℝ) (N × ℝ)}
    (hξ : ξ.proj ∈ cylinderOpens J) (hξ' : ξ'.proj ∈ cylinderOpens J) :
    (fibreMove 0 (1 / 2) ξ).proj.2 < 1 / 2 ∧ 1 / 2 < (fibreMove (1 / 2) (1 / 2) ξ').proj.2 ∧
      fibreMove 0 (1 / 2) ξ ≠ fibreMove (1 / 2) (1 / 2) ξ' := by
  have h1 := (fibreMove_mem_cylinderOpens J le_rfl (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num) hξ).2.2
  have h2 := (fibreMove_mem_cylinderOpens J (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hξ').2.1
  refine ⟨by linarith, h2, fun e => ?_⟩
  rw [e] at h1
  linarith

end Moves

/-! ### Objects: tensor products and duals -/

section Objects

variable {C : Type u} {N : Type*} [TopologicalSpace N] [ChartedSpace (ℝ × ℝ) (N × ℝ)]
  {J : Opens N}

/-- A move along the fibres by a non-constant affine map is injective on framed points. -/
theorem fibreMove_injective (a : ℝ) {b : ℝ} (hb : b ≠ 0) :
    Function.Injective (fibreMove (N := N) a b) :=
  RibbonGraphB.fibreMove_injective a hb

/-- A tensor product has as many points as its two factors together. -/
theorem ncard_tensor_pts (A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (cylinderOpens J) C) :
    (A.tensor B).pts.ncard = A.pts.ncard + B.pts.ncard :=
  A.ncard_tensor_pts B

/-- The tensor product with the empty object on the left moves the points by `r`, and on the
right by `l`: it has the points of the object at other places. -/
theorem tensor_empty_pts (A : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (cylinderOpens J) C) :
    ((SurfaceBoundary.empty (cylinderOpens J) C).tensor A).pts =
        (fun a => (fibreMove (1 / 2) (1 / 2) a.1, a.2)) '' A.pts ∧
      (A.tensor (SurfaceBoundary.empty (cylinderOpens J) C)).pts =
        (fun a => (fibreMove 0 (1 / 2) a.1, a.2)) '' A.pts :=
  A.tensor_empty_pts

/-- The empty object is not a strict unit: the tensor product of an object with a point and of
the empty object, on either side, is another object. -/
theorem tensor_empty_ne (A : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (cylinderOpens J) C)
    (hA : A.pts.Nonempty) :
    (SurfaceBoundary.empty (cylinderOpens J) C).tensor A ≠ A ∧
      A.tensor (SurfaceBoundary.empty (cylinderOpens J) C) ≠ A :=
  A.tensor_empty_ne hA

/-- The dual of an object has the same points, framings and colours, with the opposite
directions. -/
theorem mem_dual_pts (A : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (cylinderOpens J) C)
    (ξ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (N × ℝ)) (X : C) (d : Bool) :
    (ξ, X, d) ∈ A.dual.pts ↔ (ξ, X, !d) ∈ A.pts := by
  constructor
  · rintro ⟨⟨ξ', X', d'⟩, ha, e⟩
    have e' : ξ' = ξ ∧ X' = X ∧ (!d') = d := by
      simpa [Prod.ext_iff] using e
    obtain ⟨rfl, rfl, rfl⟩ := e'
    rwa [Bool.not_not]
  · intro h
    exact ⟨(ξ, X, !d), h, by simp⟩

/-- The dual of the dual of an object is the object, the dual of the empty object is empty, and
the dual of a tensor product is the tensor product of the duals in the same order. -/
theorem dual_dual_empty_tensor (A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (cylinderOpens J) C) :
    A.dual.dual = A ∧
      (SurfaceBoundary.empty (cylinderOpens J) C).dual = SurfaceBoundary.empty (cylinderOpens J) C ∧
      (A.tensor B).dual = A.dual.tensor B.dual := by
  refine ⟨SurfaceBoundary.ext_pts ?_, SurfaceBoundary.ext_pts ?_, SurfaceBoundary.ext_pts ?_⟩
  · show _ '' (_ '' A.pts) = A.pts
    rw [image_image]
    simp
  · show _ '' (∅ : Set _) = ∅
    rw [image_empty]
  · show _ '' (_ '' A.pts ∪ _ '' B.pts) = _ '' (_ '' A.pts) ∪ _ '' (_ '' B.pts)
    rw [image_union, image_image, image_image, image_image, image_image]

/-- An object with a point is not its own dual. -/
theorem dual_ne (A : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (cylinderOpens J) C) (hA : A.pts.Nonempty) :
    A.dual ≠ A := by
  obtain ⟨⟨ξ, X, d⟩, ha⟩ := hA
  intro e
  have h : (ξ, X, !d) ∈ A.pts := by
    have h' : (ξ, X, !d) ∈ A.dual.pts := (mem_dual_pts A ξ X (!d)).2 (by rwa [Bool.not_not])
    rwa [e] at h'
  have := A.position_injective _ ha _ h rfl
  simp at this

end Objects

/-! ### Admissible pushes of the arcs of caps and cups -/

section Pushes

variable {C : Type u} {N : Type*} [TopologicalSpace N] [ChartedSpace (ℝ × ℝ) (N × ℝ)]
  [ChartedSpace ℝ N] {J : Opens N}

omit [ChartedSpace (ℝ × ℝ) (N × ℝ)] in
/-- Without a push the segment of a point is the point of the 1-manifold below it, and over the
line the segment of the point `(x, s)` pushed by `c` is the interval from `x` to `x + c * s`. -/
theorem pushSegment_zero_line (p : N × ℝ) (c : ℝ) (q : ℝ × ℝ) :
    SurfaceBoundary.pushSegment 0 p = {p.1} ∧
      SurfaceBoundary.pushSegment c q = Icc q.1 (q.1 + c * q.2) := by
  refine ⟨?_, SurfaceBoundary.pushSegment_line c q⟩
  unfold SurfaceBoundary.pushSegment
  rw [zero_mul, add_zero, Icc_self, image_singleton,
    (chartAt ℝ p.1).left_inv (mem_chart_source ℝ p.1)]

/-- The number `0` is an admissible push exactly when distinct points of the object lie over
distinct points of the 1-manifold: then the arcs need not be pushed apart. -/
theorem isPush_zero_iff (P : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (cylinderOpens J) C) :
    P.IsPush 0 ↔ ∀ a ∈ P.pts, ∀ b ∈ P.pts, a.1.proj.1 = b.1.proj.1 → a = b := by
  constructor
  · rintro ⟨-, -, -, h⟩ a ha b hb hab
    by_contra hne
    exact lt_irrefl _ (h a ha b hb hab hne)
  · intro h
    refine ⟨le_rfl, fun a ha => ⟨?_, ?_⟩, fun a ha b hb hab => ?_, fun a ha b hb hab hne => ?_⟩
    · rw [zero_mul, add_zero, Icc_self, singleton_subset_iff]
      exact mem_chart_target ℝ a.1.proj.1
    · rw [(pushSegment_zero_line a.1.proj 0 0).1, singleton_subset_iff]
      exact (P.mem_surface a ha).1
    · rw [(pushSegment_zero_line a.1.proj 0 0).1, (pushSegment_zero_line b.1.proj 0 0).1,
        disjoint_singleton]
      exact hab
    · exact absurd (h a ha b hb hab) hne

/-- For the empty object the admissible pushes are the numbers that are not negative. -/
theorem isPush_empty_iff (c : ℝ) :
    (SurfaceBoundary.empty (cylinderOpens J) C).IsPush c ↔ 0 ≤ c :=
  ⟨fun h => h.1, fun h => ⟨h, fun _ ha => absurd ha (notMem_empty _),
    fun _ ha => absurd ha (notMem_empty _), fun _ ha => absurd ha (notMem_empty _)⟩⟩

end Pushes

/-! ### Components that are intervals, and their strips -/

section Components

variable {C : Type u}

/-- Over the line the map that is affine in the chart for a triple `(n, l, w)` is
`x ↦ l + w * x`, whatever the base point `n`; the strip of this map is parametrised by
`(x, s) ↦ (l + w * x, s)`, and for a positive `w` the map parametrises the open interval from
`l` to `l + w`. -/
theorem stripBase_stripMap_line (n l w : ℝ) (p : ℝ × ℝ) :
    chartLine (n, l, w) p.1 = l + w * p.1 ∧
      stripMap (chartLine (n, l, w)) p = (l + w * p.1, p.2) ∧
      (0 < w → stripBase (chartLine (n, l, w)) = Ioo l (l + w)) := by
  refine ⟨congrFun (chartLine_real (n, l, w)) p.1, ?_, fun hw => ?_⟩
  · rw [chartLine_real]
    rfl
  · rw [chartLine_real]
    exact image_affine_Ioo l hw

/-- The open unit interval is its one component, and among the maps that are affine in the chart
exactly the identity parametrises it: the one of the triples with left end `0` and slope `1`.
The decreasing map `x ↦ 1 - x` does not, and the map `x ↦ x / 2` onto half the interval does
not. -/
theorem isIntervalComponent_unitInterval_iff (σ : ℝ × ℝ × ℝ) :
    IsIntervalComponent unitIntervalOpens (chartLine σ) ↔ σ.2.1 = 0 ∧ σ.2.2 = 1 := by
  constructor
  · intro h
    exact ⟨h.left_eq_zero, h.width_eq_one⟩
  · rintro ⟨h0, h1⟩
    have e : chartLine σ = chartLine ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
      rw [chartLine_real, chartLine_real, h0, h1]
    rw [e]
    exact isIntervalComponent_unitIntervalOpens

/-- The whole line is an interval: the map `x ↦ log x - log (1 - x)` parametrises it by the
open unit interval, although no map that is affine in the chart does. -/
theorem hasIntervalComponents_top :
    IsIntervalComponent (⊤ : Opens ℝ) (fun x => Real.log x - Real.log (1 - x)) ∧
      HasIntervalComponents (⊤ : Opens ℝ) ∧
      ∀ σ : ℝ × ℝ × ℝ, ¬ IsIntervalComponent (⊤ : Opens ℝ) (chartLine σ) :=
  ⟨isIntervalComponent_logit, fun _ _ => ⟨_, isIntervalComponent_logit, by
    show _ ∈ (fun x : ℝ => Real.log x - Real.log (1 - x)) '' Ioo 0 1
    rw [image_logit_Ioo]
    exact mem_univ _⟩, not_isIntervalComponent_top_chartLine⟩

/-- The union of the open intervals `(0, 1)` and `(2, 3)`, as an open subset of the line: a
1-manifold with two components. -/
def twoIntervals : Opens ℝ :=
  ⟨Ioo 0 1 ∪ Ioo 2 3, isOpen_Ioo.union isOpen_Ioo⟩

/-- In the union of the intervals `(0, 1)` and `(2, 3)` of the line both are components, which
the maps `x ↦ x` and `x ↦ 2 + x` parametrise; so every component is an interval. -/
theorem hasIntervalComponents_twoIntervals :
    IsIntervalComponent twoIntervals (chartLine ((0 : ℝ), (0 : ℝ), (1 : ℝ))) ∧
      IsIntervalComponent twoIntervals (chartLine ((0 : ℝ), (2 : ℝ), (1 : ℝ))) ∧
      HasIntervalComponents twoIntervals := by
  have hc : ∀ l : ℝ, l = 0 ∨ l = 2 →
      IsIntervalComponent twoIntervals (chartLine ((0 : ℝ), l, (1 : ℝ))) := by
    intro l hl
    rw [chartLine_real]
    exact isIntervalComponent_affine (x₀ := l + 1 / 2) one_pos
      (connectedComponentIn_twoIntervals hl ⟨by linarith, by linarith⟩)
  refine ⟨hc 0 (Or.inl rfl), hc 2 (Or.inr rfl), ?_⟩
  rintro x (hx | hx)
  · exact ⟨_, hc 0 (Or.inl rfl), by
      rw [(stripBase_stripMap_line 0 0 1 0).2.2 one_pos, zero_add]; exact hx⟩
  · exact ⟨_, hc 2 (Or.inr rfl), by
      rw [(stripBase_stripMap_line 0 2 1 0).2.2 one_pos]; norm_num; exact hx⟩

end Components

/-! ### First consequences of the two conditions -/

section Conditions

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (ℝ × ℝ) (N × ℝ)]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ (N × ℝ)] [IsOrientedAtlas (N × ℝ)] [ChartedSpace ℝ N]
  {k : Type w} [CommRing k] {J : Opens N}

/-- Under a monoidal structure of juxtaposition the charts of the surface are the charts of the
1-manifold times the identity, the unit object has no point, and the tensor product of two
objects has as many points as the two together. -/
theorem tensorUnit_tensorObj_of_isCylinderJuxtaposition
    {M : MonoidalCategory (SurfaceRibbonCat k (cylinderOpens J) C)}
    (h : SurfaceRibbonCat.IsCylinderJuxtaposition J M)
    (A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (cylinderOpens J) C) :
    (∀ p : N × ℝ, chartAt (ℝ × ℝ) p = (chartAt ℝ p.1).prod (OpenPartialHomeomorph.refl ℝ)) ∧
      (∃ E : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (cylinderOpens J) C,
        M.tensorUnit = SurfaceRibbonCat.of k E ∧ E.pts = ∅) ∧
      ∃ T : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (cylinderOpens J) C,
        M.tensorObj (SurfaceRibbonCat.of k A) (SurfaceRibbonCat.of k B) =
          SurfaceRibbonCat.of k T ∧ T.pts.ncard = A.pts.ncard + B.pts.ncard :=
  ⟨h.1, ⟨_, h.2.2.1, rfl⟩, ⟨_, h.2.1 A B, ncard_tensor_pts A B⟩⟩

/-- Under a monoidal structure of juxtaposition the unit object is not a strict unit: its
tensor product with an object that has a point, on either side, is another object. -/
theorem tensorUnit_tensorObj_ne_of_isCylinderJuxtaposition
    {M : MonoidalCategory (SurfaceRibbonCat k (cylinderOpens J) C)}
    (h : SurfaceRibbonCat.IsCylinderJuxtaposition J M)
    (A : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (cylinderOpens J) C) (hA : A.pts.Nonempty) :
    M.tensorObj M.tensorUnit (SurfaceRibbonCat.of k A) ≠ SurfaceRibbonCat.of k A ∧
      M.tensorObj (SurfaceRibbonCat.of k A) M.tensorUnit ≠ SurfaceRibbonCat.of k A := by
  have hu : M.tensorUnit = SurfaceRibbonCat.of k (SurfaceBoundary.empty (cylinderOpens J) C) :=
    h.2.2.1
  rw [hu]
  constructor
  · intro e
    exact (tensor_empty_ne A hA).1 (SurfaceRibbonCat.of_injective k ((h.2.1 _ _).symm.trans e))
  · intro e
    exact (tensor_empty_ne A hA).2 (SurfaceRibbonCat.of_injective k ((h.2.1 _ _).symm.trans e))

/-- A monoidal structure whose unit object has a point is not one of juxtaposition. -/
theorem not_isCylinderJuxtaposition_of_tensorUnit
    {M : MonoidalCategory (SurfaceRibbonCat k (cylinderOpens J) C)}
    (A : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (cylinderOpens J) C) (hA : A.pts.Nonempty)
    (hM : M.tensorUnit = SurfaceRibbonCat.of k A) :
    ¬ SurfaceRibbonCat.IsCylinderJuxtaposition J M := by
  intro h
  have e : A = SurfaceBoundary.empty (cylinderOpens J) C :=
    SurfaceRibbonCat.of_injective k (hM.symm.trans h.2.2.1)
  rw [e] at hA
  exact Set.not_nonempty_empty hA

/-- Under a monoidal structure of juxtaposition the tensor product of morphisms with a zero
morphism is zero, and scalars of both factors multiply. -/
theorem zero_tensorHom_of_isCylinderJuxtaposition
    {M : MonoidalCategory (SurfaceRibbonCat k (cylinderOpens J) C)}
    (h : SurfaceRibbonCat.IsCylinderJuxtaposition J M)
    {A B A' B' : SurfaceRibbonCat k (cylinderOpens J) C} (r r' : k) (f : A ⟶ B) (g : A' ⟶ B') :
    M.tensorHom (0 : A ⟶ B) g = 0 ∧ M.tensorHom f (0 : A' ⟶ B') = 0 ∧
      M.tensorHom (r • f) (r' • g) = (r * r') • M.tensorHom f g := by
  have h1 := h.2.2.2.1 (0 : A ⟶ B) 0 g
  have h2 := h.2.2.2.2.1 f (0 : A' ⟶ B') 0
  rw [add_zero] at h1 h2
  refine ⟨by simpa using h1, by simpa using h2, ?_⟩
  have h3 := h.2.2.2.2.2.1 r f (r' • g)
  have h4 := h.2.2.2.2.2.2.1 r' f g
  exact h3.trans ((congrArg (fun x => r • x) h4).trans (smul_smul r r' _))

/-- A structure of juxtaposition is determined: over a Hausdorff 1-manifold two of them have
the same tensor products of objects and the same unit and, as arrows, the same tensor product
of the morphisms of two diagrams and the same associators and unitors of objects. -/
theorem eq_of_isCylinderJuxtaposition [T2Space N]
    {M M' : MonoidalCategory (SurfaceRibbonCat k (cylinderOpens J) C)}
    (h : SurfaceRibbonCat.IsCylinderJuxtaposition J M)
    (h' : SurfaceRibbonCat.IsCylinderJuxtaposition J M')
    {A B A' B' : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (cylinderOpens J) C}
    (F : SurfaceDiagram (cylinderOpens J) A B) (G : SurfaceDiagram (cylinderOpens J) A' B') :
    M.tensorObj (SurfaceRibbonCat.of k A) (SurfaceRibbonCat.of k B) =
        M'.tensorObj (SurfaceRibbonCat.of k A) (SurfaceRibbonCat.of k B) ∧
      M.tensorUnit = M'.tensorUnit ∧
      Arrow.mk (M.tensorHom (F.toHom k) (G.toHom k)) =
        Arrow.mk (M'.tensorHom (F.toHom k) (G.toHom k)) ∧
      Arrow.mk (M.associator (SurfaceRibbonCat.of k A) (SurfaceRibbonCat.of k B)
          (SurfaceRibbonCat.of k A')).hom =
        Arrow.mk (M'.associator (SurfaceRibbonCat.of k A) (SurfaceRibbonCat.of k B)
          (SurfaceRibbonCat.of k A')).hom ∧
      Arrow.mk (M.leftUnitor (SurfaceRibbonCat.of k A)).hom =
        Arrow.mk (M'.leftUnitor (SurfaceRibbonCat.of k A)).hom ∧
      Arrow.mk (M.rightUnitor (SurfaceRibbonCat.of k A)).hom =
        Arrow.mk (M'.rightUnitor (SurfaceRibbonCat.of k A)).hom :=
  have e := h.eq_of_isCylinderJuxtaposition h'
  ⟨e.1 A B, e.2.1, e.2.2.1 F G, e.2.2.2.1 A B A', e.2.2.2.2.1 A, e.2.2.2.2.2 A⟩

/-- A structure of the cylinder has a monoidal structure of juxtaposition; the dual of an
object has the opposite directions, so the dual of the dual of an object is the object, and
the dual of a tensor product is the tensor product of the duals in the same order. -/
theorem rightDual_of_isCylinderRibbon
    {M : MonoidalCategory (SurfaceRibbonCat k (cylinderOpens J) C)}
    {Rg : @RightRigidCategory (SurfaceRibbonCat k (cylinderOpens J) C) _ M}
    {Br : HasIntervalComponents J →
      @BraidedCategory (SurfaceRibbonCat k (cylinderOpens J) C) _ M}
    {ϑ : HasIntervalComponents J → (𝟭 (SurfaceRibbonCat k (cylinderOpens J) C) ≅
      𝟭 (SurfaceRibbonCat k (cylinderOpens J) C))}
    (h : SurfaceRibbonCat.IsCylinderRibbon J M Rg Br ϑ)
    (A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (cylinderOpens J) C) :
    letI := M
    letI := Rg
    SurfaceRibbonCat.IsCylinderJuxtaposition J M ∧
      ((SurfaceRibbonCat.of k A)ᘁ)ᘁ = SurfaceRibbonCat.of k A ∧
      (SurfaceRibbonCat.of k A ⊗ SurfaceRibbonCat.of k B)ᘁ =
        (SurfaceRibbonCat.of k A)ᘁ ⊗ (SurfaceRibbonCat.of k B)ᘁ := by
  refine ⟨h.1, ?_, ?_⟩
  · rw [h.2.1 A, h.2.1 A.dual, (dual_dual_empty_tensor A A).1]
  · rw [h.1.2.1 A B, h.2.1 (A.tensor B), h.2.1 A, h.2.1 B, h.1.2.1 A.dual B.dual,
      (dual_dual_empty_tensor A B).2.2]

/-- A structure in which an object with a point is its own dual is not a structure of the
cylinder. -/
theorem not_isCylinderRibbon_of_rightDual_eq
    {M : MonoidalCategory (SurfaceRibbonCat k (cylinderOpens J) C)}
    {Rg : @RightRigidCategory (SurfaceRibbonCat k (cylinderOpens J) C) _ M}
    {Br : HasIntervalComponents J →
      @BraidedCategory (SurfaceRibbonCat k (cylinderOpens J) C) _ M}
    {ϑ : HasIntervalComponents J → (𝟭 (SurfaceRibbonCat k (cylinderOpens J) C) ≅
      𝟭 (SurfaceRibbonCat k (cylinderOpens J) C))}
    (A : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (cylinderOpens J) C) (hA : A.pts.Nonempty)
    (hd : (letI := M; letI := Rg; (SurfaceRibbonCat.of k A)ᘁ) = SurfaceRibbonCat.of k A) :
    ¬ SurfaceRibbonCat.IsCylinderRibbon J M Rg Br ϑ := fun h =>
  dual_ne A hA (SurfaceRibbonCat.of_injective k ((h.2.1 A).symm.trans hd))

/-- Under a structure of the cylinder over a 1-manifold whose components are intervals, the
twist is a ribbon structure for the braiding and the duals. -/
theorem isRibbon_of_isCylinderRibbon
    {M : MonoidalCategory (SurfaceRibbonCat k (cylinderOpens J) C)}
    {Rg : @RightRigidCategory (SurfaceRibbonCat k (cylinderOpens J) C) _ M}
    {Br : HasIntervalComponents J →
      @BraidedCategory (SurfaceRibbonCat k (cylinderOpens J) C) _ M}
    {ϑ : HasIntervalComponents J → (𝟭 (SurfaceRibbonCat k (cylinderOpens J) C) ≅
      𝟭 (SurfaceRibbonCat k (cylinderOpens J) C))}
    (h : SurfaceRibbonCat.IsCylinderRibbon J M Rg Br ϑ) (hJ : HasIntervalComponents J) :
    @TensorCat.IsRibbon _ _ M (Br hJ) Rg (ϑ hJ) :=
  (h.2.2.2.2 hJ).2.2.2

omit [TopologicalSpace N] [ChartedSpace (ℝ × ℝ) (N × ℝ)] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ (N × ℝ)]
  [IsOrientedAtlas (N × ℝ)] [ChartedSpace ℝ N] in
/-- Two components. Over the union of the intervals `(0, 1)` and `(2, 3)` of the line every
component is an interval, the second being parametrised by the map of the triple `(0, 2, 1)`,
affine in the chart, whose strip is parametrised by `(x, s) ↦ (2 + x, s)`; so under every
structure of the cylinder over this union the twist is a ribbon structure for the braiding and
the duals. -/
theorem isRibbon_twoIntervals_of_isCylinderRibbon
    {M : MonoidalCategory (SurfaceRibbonCat k (cylinderOpens twoIntervals) C)}
    {Rg : @RightRigidCategory (SurfaceRibbonCat k (cylinderOpens twoIntervals) C) _ M}
    {Br : HasIntervalComponents twoIntervals →
      @BraidedCategory (SurfaceRibbonCat k (cylinderOpens twoIntervals) C) _ M}
    {ϑ : HasIntervalComponents twoIntervals →
      (𝟭 (SurfaceRibbonCat k (cylinderOpens twoIntervals) C) ≅
        𝟭 (SurfaceRibbonCat k (cylinderOpens twoIntervals) C))}
    (h : SurfaceRibbonCat.IsCylinderRibbon twoIntervals M Rg Br ϑ) :
    IsIntervalComponent twoIntervals (chartLine ((0 : ℝ), (2 : ℝ), (1 : ℝ))) ∧
      (∀ p : ℝ × ℝ, stripMap (chartLine ((0 : ℝ), (2 : ℝ), (1 : ℝ))) p = (2 + p.1, p.2)) ∧
      ∃ hJ : HasIntervalComponents twoIntervals, @TensorCat.IsRibbon _ _ M (Br hJ) Rg (ϑ hJ) :=
  ⟨hasIntervalComponents_twoIntervals.2.1,
    fun p => by rw [(stripBase_stripMap_line 0 2 1 p).2.1, one_mul],
    hasIntervalComponents_twoIntervals.2.2, (h.2.2.2.2 _).2.2.2⟩

omit [TopologicalSpace N] [ChartedSpace (ℝ × ℝ) (N × ℝ)] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ (N × ℝ)]
  [IsOrientedAtlas (N × ℝ)] [ChartedSpace ℝ N] in
/-- The line. The whole line is an interval: the map `x ↦ log x - log (1 - x)` parametrises it
by the open unit interval, although no map affine in the chart does. So under every structure
of the cylinder over the line the twist is a ribbon structure for the braiding and the duals,
and every object is given by objects of the square through strips of such parametrisations. -/
theorem isRibbon_line_of_isCylinderRibbon
    {M : MonoidalCategory (SurfaceRibbonCat k (cylinderOpens (⊤ : Opens ℝ)) C)}
    {Rg : @RightRigidCategory (SurfaceRibbonCat k (cylinderOpens (⊤ : Opens ℝ)) C) _ M}
    {Br : HasIntervalComponents (⊤ : Opens ℝ) →
      @BraidedCategory (SurfaceRibbonCat k (cylinderOpens (⊤ : Opens ℝ)) C) _ M}
    {ϑ : HasIntervalComponents (⊤ : Opens ℝ) →
      (𝟭 (SurfaceRibbonCat k (cylinderOpens (⊤ : Opens ℝ)) C) ≅
        𝟭 (SurfaceRibbonCat k (cylinderOpens (⊤ : Opens ℝ)) C))}
    (h : SurfaceRibbonCat.IsCylinderRibbon (⊤ : Opens ℝ) M Rg Br ϑ) :
    IsIntervalComponent (⊤ : Opens ℝ) (fun x => Real.log x - Real.log (1 - x)) ∧
      (∀ σ : ℝ × ℝ × ℝ, ¬ IsIntervalComponent (⊤ : Opens ℝ) (chartLine σ)) ∧
      (∃ hJ : HasIntervalComponents (⊤ : Opens ℝ),
        @TensorCat.IsRibbon _ _ M (Br hJ) Rg (ϑ hJ)) ∧
      ∀ A : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (cylinderOpens (⊤ : Opens ℝ)) C,
        ∃ (m : ℕ) (γ : Fin m → ℝ → ℝ) (A' : Fin m → Boundary C),
          (∀ i, IsIntervalComponent (⊤ : Opens ℝ) (γ i)) ∧
            A.pts = ⋃ i, stripPts (γ i) (A' i) := by
  refine ⟨hasIntervalComponents_top.1, hasIntervalComponents_top.2.2,
    ⟨hasIntervalComponents_top.2.1, (h.2.2.2.2 _).2.2.2⟩, fun A => ?_⟩
  obtain ⟨m, γ, A', -, hγ, -, hA, -⟩ := (h.2.2.2.2 hasIntervalComponents_top.2.1).2.2.1 A A
  exact ⟨m, γ, A', hγ, hA⟩

/-- **Every cap is prescribed.** Over a Hausdorff 1-manifold every object of the cylinder has a
positive admissible push, and under a structure of the cylinder the unit of its duality is the
morphism of a diagram with the figure of the arcs on the top face, pushed by that number. -/
theorem coevaluation_of_isCylinderRibbon [T2Space N]
    {M : MonoidalCategory (SurfaceRibbonCat k (cylinderOpens J) C)}
    {Rg : @RightRigidCategory (SurfaceRibbonCat k (cylinderOpens J) C) _ M}
    {Br : HasIntervalComponents J → @BraidedCategory (SurfaceRibbonCat k (cylinderOpens J) C) _ M}
    {ϑ : HasIntervalComponents J → (𝟭 (SurfaceRibbonCat k (cylinderOpens J) C) ≅
      𝟭 (SurfaceRibbonCat k (cylinderOpens J) C))}
    (h : SurfaceRibbonCat.IsCylinderRibbon J M Rg Br ϑ)
    (P : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (cylinderOpens J) C) :
    ∃ c, 0 < c ∧ P.IsPush c ∧
      ∃ E : SurfaceDiagram (cylinderOpens J) (SurfaceBoundary.empty (cylinderOpens J) C)
          (P.tensor P.dual),
        E.figure = P.arcsFigure true c ∧
          Arrow.mk (letI := M; letI := Rg;
            η_ (SurfaceRibbonCat.of k P) (SurfaceRibbonCat.of k P)ᘁ) = Arrow.mk (E.toHom k) := by
  obtain ⟨c, hc, hP⟩ := P.exists_isPush
  exact ⟨c, hc, hP, h.2.2.1 P c hP⟩

end Conditions

/-! ### The cylinder over the circle and the cylinder over the unit interval -/

section Square

variable (k : Type w) [CommRing k] (C : Type u) [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C]

attribute [local instance] circleChartedSpace circleCylinderChartedSpace circleCylinder_isManifold
  circleCylinder_isOrientedAtlas in
/-- **A circle is no interval.** The circle `ℝ/ℤ` is charted by the inverses of `t ↦ t mod 1`
on the windows `(0, 1)` and `(-1 / 2, 1 / 2)`, and its cylinder by these charts times the
identity. No component of the circle is an interval, although the map `t ↦ 2 * t mod 1`, which
winds the open unit interval twice around the circle, is smooth, increasing in the charts and
onto the component: it is not injective. So a structure of the cylinder over the circle is
juxtaposition with duals, and remains one whatever braiding and twist replace its own. -/
theorem isCylinderRibbon_circle :
    ¬ HasIntervalComponents (⊤ : Opens UnitAddCircle) ∧
      (∀ p : UnitAddCircle × ℝ,
        chartAt (ℝ × ℝ) p = (chartAt ℝ p.1).prod (OpenPartialHomeomorph.refl ℝ)) ∧
      ContMDiffOn 𝓘(ℝ) 𝓘(ℝ) ∞ (fun t : ℝ => ((2 * t : ℝ) : UnitAddCircle)) (Ioo 0 1) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, (0 : ℝ) <
        mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun t : ℝ => ((2 * t : ℝ) : UnitAddCircle)) t (1 : ℝ)) ∧
      (∃ x, connectedComponentIn ((⊤ : Opens UnitAddCircle) : Set UnitAddCircle) x =
        stripBase fun t : ℝ => ((2 * t : ℝ) : UnitAddCircle)) ∧
      ∀ {M : MonoidalCategory (SurfaceRibbonCat k (cylinderOpens (⊤ : Opens UnitAddCircle)) C)}
        {Rg : @RightRigidCategory
          (SurfaceRibbonCat k (cylinderOpens (⊤ : Opens UnitAddCircle)) C) _ M}
        {Br Br' : HasIntervalComponents (⊤ : Opens UnitAddCircle) →
          @BraidedCategory (SurfaceRibbonCat k (cylinderOpens (⊤ : Opens UnitAddCircle)) C) _ M}
        {ϑ ϑ' : HasIntervalComponents (⊤ : Opens UnitAddCircle) →
          (𝟭 (SurfaceRibbonCat k (cylinderOpens (⊤ : Opens UnitAddCircle)) C) ≅
            𝟭 (SurfaceRibbonCat k (cylinderOpens (⊤ : Opens UnitAddCircle)) C))},
        SurfaceRibbonCat.IsCylinderRibbon (⊤ : Opens UnitAddCircle) M Rg Br ϑ →
          SurfaceRibbonCat.IsCylinderRibbon (⊤ : Opens UnitAddCircle) M Rg Br' ϑ' :=
  have hc := not_hasIntervalComponents_circle
  ⟨hc.1, chartAt_circleCylinder, hc.2.1, hc.2.2.1, hc.2.2.2,
    fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun hJ => absurd hJ hc.1⟩⟩

variable {C}

/-- Under every structure of the cylinder over the open unit interval, the tensor product and the duals of objects of the square
are those of the square, read over the cylinder. -/
theorem tensorObj_rightDual_square_of_isCylinderRibbon
    {M : MonoidalCategory (SurfaceRibbonCat k (cylinderOpens unitIntervalOpens) C)}
    {Rg : @RightRigidCategory (SurfaceRibbonCat k (cylinderOpens unitIntervalOpens) C) _ M}
    {Br : HasIntervalComponents unitIntervalOpens →
      @BraidedCategory (SurfaceRibbonCat k (cylinderOpens unitIntervalOpens) C) _ M}
    {ϑ : HasIntervalComponents unitIntervalOpens →
      (𝟭 (SurfaceRibbonCat k (cylinderOpens unitIntervalOpens) C) ≅
        𝟭 (SurfaceRibbonCat k (cylinderOpens unitIntervalOpens) C))}
    (h : SurfaceRibbonCat.IsCylinderRibbon unitIntervalOpens M Rg Br ϑ) (A B : Boundary C) :
    M.tensorObj (SurfaceRibbonCat.of k A.toSurface) (SurfaceRibbonCat.of k B.toSurface) =
        SurfaceRibbonCat.of k (A.tensor B).toSurface ∧
      M.tensorUnit = SurfaceRibbonCat.of k (Boundary.empty : Boundary C).toSurface ∧
      (Rg.rightDual (SurfaceRibbonCat.of k A.toSurface)).rightDual =
        SurfaceRibbonCat.of k A.dual.toSurface := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Boundary.toSurface_tensor]
    exact h.1.2.1 _ _
  · rw [Boundary.toSurface_empty]
    exact h.1.2.2.1
  · rw [Boundary.toSurface_dual]
    exact h.2.1 _

/-- Under every structure of the cylinder over the open unit interval, the braiding of objects
of the square is the morphism of a diagram with the figure of the square, read over the
cylinder: the crossing in which the ribbons of the first object pass in front of those of the
second. -/
theorem braiding_square_of_isCylinderRibbon
    {M : MonoidalCategory (SurfaceRibbonCat k (cylinderOpens unitIntervalOpens) C)}
    {Rg : @RightRigidCategory (SurfaceRibbonCat k (cylinderOpens unitIntervalOpens) C) _ M}
    {Br : HasIntervalComponents unitIntervalOpens →
      @BraidedCategory (SurfaceRibbonCat k (cylinderOpens unitIntervalOpens) C) _ M}
    {ϑ : HasIntervalComponents unitIntervalOpens →
      (𝟭 (SurfaceRibbonCat k (cylinderOpens unitIntervalOpens) C) ≅
        𝟭 (SurfaceRibbonCat k (cylinderOpens unitIntervalOpens) C))}
    (h : SurfaceRibbonCat.IsCylinderRibbon unitIntervalOpens M Rg Br ϑ)
    (hJ : HasIntervalComponents unitIntervalOpens) (A B : Boundary C) :
    ∃ E : SurfaceDiagram (cylinderOpens unitIntervalOpens)
        (SurfaceBoundary.tensor (J := unitIntervalOpens) A.toSurface B.toSurface)
        (SurfaceBoundary.tensor (J := unitIntervalOpens) B.toSurface A.toSurface),
      E.figure = (Boundary.braidFigure A B).toSurface ∧
        Arrow.mk (@BraidedCategory.braiding _ _ M (Br hJ) (SurfaceRibbonCat.of k A.toSurface)
          (SurfaceRibbonCat.of k B.toSurface)).hom = Arrow.mk (E.toHom k) := by
  have hσ : ∀ _ : Fin 1, IsIntervalComponent unitIntervalOpens
      (chartLine ((0 : ℝ), (0 : ℝ), (1 : ℝ))) := fun _ => isIntervalComponent_unitIntervalOpens
  have hd : Pairwise fun i j : Fin 1 =>
      Disjoint (stripBase (chartLine ((0 : ℝ), (0 : ℝ), (1 : ℝ))))
        (stripBase (chartLine ((0 : ℝ), (0 : ℝ), (1 : ℝ)))) :=
    fun i j hij => absurd (Subsingleton.elim i j) hij
  have hp : ∀ X : Boundary C, X.toSurface.pts =
      ⋃ _ : Fin 1, stripPts (chartLine ((0 : ℝ), (0 : ℝ), (1 : ℝ))) X := fun X => by
    rw [iUnion_const, (hσ 0).stripPts_eq]
  obtain ⟨E, hE, harr⟩ := (h.2.2.2.2 hJ).1 1 (fun _ => ((0 : ℝ), (0 : ℝ), (1 : ℝ)))
    (fun _ => A) (fun _ => B) A.toSurface B.toSurface hσ hd (hp A) (hp B)
  refine ⟨E, hE.trans ?_, harr⟩
  rw [iSup_const, (hσ 0).stripSpace_eq_surfacePt, Figure.push_surfacePt]

/-- Under every structure of the cylinder over the open unit interval, the twist of an object
of the square is the morphism of a diagram with the figure of the square, read over the
cylinder: the full turn of the block of the object. -/
theorem twist_square_of_isCylinderRibbon
    {M : MonoidalCategory (SurfaceRibbonCat k (cylinderOpens unitIntervalOpens) C)}
    {Rg : @RightRigidCategory (SurfaceRibbonCat k (cylinderOpens unitIntervalOpens) C) _ M}
    {Br : HasIntervalComponents unitIntervalOpens →
      @BraidedCategory (SurfaceRibbonCat k (cylinderOpens unitIntervalOpens) C) _ M}
    {ϑ : HasIntervalComponents unitIntervalOpens →
      (𝟭 (SurfaceRibbonCat k (cylinderOpens unitIntervalOpens) C) ≅
        𝟭 (SurfaceRibbonCat k (cylinderOpens unitIntervalOpens) C))}
    (h : SurfaceRibbonCat.IsCylinderRibbon unitIntervalOpens M Rg Br ϑ)
    (hJ : HasIntervalComponents unitIntervalOpens) (A : Boundary C) :
    ∃ E : SurfaceDiagram (cylinderOpens unitIntervalOpens) A.toSurface A.toSurface,
      E.figure = (A.tubeFigure Block.fullTurn).toSurface ∧
        Arrow.mk ((ϑ hJ).hom.app (SurfaceRibbonCat.of k A.toSurface)) =
          Arrow.mk (E.toHom k) := by
  have hσ : ∀ _ : Fin 1, IsIntervalComponent unitIntervalOpens
      (chartLine ((0 : ℝ), (0 : ℝ), (1 : ℝ))) := fun _ => isIntervalComponent_unitIntervalOpens
  have hd : Pairwise fun i j : Fin 1 =>
      Disjoint (stripBase (chartLine ((0 : ℝ), (0 : ℝ), (1 : ℝ))))
        (stripBase (chartLine ((0 : ℝ), (0 : ℝ), (1 : ℝ)))) :=
    fun i j hij => absurd (Subsingleton.elim i j) hij
  have hp : A.toSurface.pts =
      ⋃ _ : Fin 1, stripPts (chartLine ((0 : ℝ), (0 : ℝ), (1 : ℝ))) A := by
    rw [iUnion_const, (hσ 0).stripPts_eq]
  obtain ⟨E, hE, harr⟩ := (h.2.2.2.2 hJ).2.1 1 (fun _ => ((0 : ℝ), (0 : ℝ), (1 : ℝ)))
    (fun _ => A) A.toSurface hσ hd hp
  refine ⟨E, hE.trans ?_, harr⟩
  rw [iSup_const, (hσ 0).stripSpace_eq_surfacePt, Figure.push_surfacePt]

/-- Under every monoidal structure of juxtaposition over the open unit interval, the associator
of objects of the square is the morphism of a diagram with the figure of the square, read over
the cylinder: the slides of the three factors. -/
theorem associator_square_of_isCylinderJuxtaposition
    {M : MonoidalCategory (SurfaceRibbonCat k (cylinderOpens unitIntervalOpens) C)}
    (h : SurfaceRibbonCat.IsCylinderJuxtaposition unitIntervalOpens M) (A B D : Boundary C) :
    ∃ E : SurfaceDiagram (cylinderOpens unitIntervalOpens)
        (SurfaceBoundary.tensor (J := unitIntervalOpens)
          (SurfaceBoundary.tensor (J := unitIntervalOpens) A.toSurface B.toSurface) D.toSurface)
        (SurfaceBoundary.tensor (J := unitIntervalOpens) A.toSurface
          (SurfaceBoundary.tensor (J := unitIntervalOpens) B.toSurface D.toSurface)),
      E.figure = (Boundary.assocFigure A B D).toSurface ∧
        Arrow.mk (M.associator (SurfaceRibbonCat.of k A.toSurface)
          (SurfaceRibbonCat.of k B.toSurface) (SurfaceRibbonCat.of k D.toSurface)).hom =
            Arrow.mk (E.toHom k) := by
  obtain ⟨E, hE, harr⟩ := h.2.2.2.2.2.2.2.2.1 A.toSurface B.toSurface D.toSurface
  exact ⟨E, hE.trans (Boundary.toSurface_assocFigure A B D).symm, harr⟩

/-- Under every structure of the cylinder over the open unit interval, a push that is
admissible for an object of the square read over the cylinder is admissible over the square, and
for it the unit of the duality of the object is the morphism of a diagram with the figure of
the square, read over the cylinder: the cap of arcs. -/
theorem coevaluation_square_of_isCylinderRibbon
    {M : MonoidalCategory (SurfaceRibbonCat k (cylinderOpens unitIntervalOpens) C)}
    {Rg : @RightRigidCategory (SurfaceRibbonCat k (cylinderOpens unitIntervalOpens) C) _ M}
    {Br : HasIntervalComponents unitIntervalOpens →
      @BraidedCategory (SurfaceRibbonCat k (cylinderOpens unitIntervalOpens) C) _ M}
    {ϑ : HasIntervalComponents unitIntervalOpens →
      (𝟭 (SurfaceRibbonCat k (cylinderOpens unitIntervalOpens) C) ≅
        𝟭 (SurfaceRibbonCat k (cylinderOpens unitIntervalOpens) C))}
    (h : SurfaceRibbonCat.IsCylinderRibbon unitIntervalOpens M Rg Br ϑ) (A : Boundary C)
    {c : ℝ} (hc : SurfaceBoundary.IsPush (J := unitIntervalOpens) A.toSurface c) :
    A.IsPush c ∧
      ∃ E : SurfaceDiagram (cylinderOpens unitIntervalOpens)
          (SurfaceBoundary.empty (cylinderOpens unitIntervalOpens) C)
          (SurfaceBoundary.tensor (J := unitIntervalOpens) A.toSurface A.toSurface.dual),
        E.figure = (Boundary.arcsFigure true c A).toSurface ∧
          Arrow.mk (letI := M; letI := Rg;
            η_ (SurfaceRibbonCat.of k (U := cylinderOpens unitIntervalOpens) A.toSurface)
              (SurfaceRibbonCat.of k (U := cylinderOpens unitIntervalOpens) A.toSurface)ᘁ) =
                Arrow.mk (E.toHom k) := by
  obtain ⟨E, hE, harr⟩ := h.2.2.1 A.toSurface c hc
  exact ⟨Boundary.isPush_of_toSurface hc,
    E, hE.trans (Boundary.toSurface_arcsFigure true c A).symm, harr⟩

/-- **A structure that fails.** Over a ring of coefficients that is not zero, no structure of
the cylinder over the open unit interval has the identity as its twist: a ribbon with a full
turn of its framing is not isomorphic to the vertical ribbon. -/
theorem not_isCylinderRibbon_twist_refl [Nontrivial k] (X : C)
    (M : MonoidalCategory (SurfaceRibbonCat k (cylinderOpens unitIntervalOpens) C))
    (Rg : @RightRigidCategory (SurfaceRibbonCat k (cylinderOpens unitIntervalOpens) C) _ M)
    (Br : HasIntervalComponents unitIntervalOpens →
      @BraidedCategory (SurfaceRibbonCat k (cylinderOpens unitIntervalOpens) C) _ M) :
    ¬ SurfaceRibbonCat.IsCylinderRibbon unitIntervalOpens M Rg Br (fun _ => Iso.refl _) :=
  fun h => h.twist_app_ne_id X true rfl

end Square

end CylinderSanity

end RibbonGraphB
