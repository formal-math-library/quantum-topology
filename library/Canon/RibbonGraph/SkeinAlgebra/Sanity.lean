import Canon.RibbonGraph.SkeinAlgebra
import Canon.Lemmas.RibbonGraph.Surface.SkeinAlgebra
import Canon.Lemmas.RibbonGraph.Surface.SkeinWeight
import Canon.Lemmas.RibbonGraph.Surface.DotLinear
import Canon.Lemmas.RibbonGraph.Surface.SkeinAlgebraPlane
import Canon.Lemmas.Tangle.LinkingScalar
import Canon.CategoryTheory.Linear.CauchyTensor

/-!
# Tests for the skein algebra of an oriented surface

* The algebra: it is an algebra over the ring of coefficients whose elements are the
  endomorphisms of the object of the skein category with no point, the only boundary with no
  point; the product is the composition, the second factor first, and it is bilinear over the
  ring of coefficients; the unit is the identity.
* Closed diagrams: the class of the empty diagram is the unit, isotopic closed diagrams have
  the same class, the product of the classes of two closed diagrams is the class of each of
  their stacks, the first factor over the second, and a linear combination of closed diagrams
  that vanishes in a cube is zero. Every element of the skein algebra is the class of an
  endomorphism of the empty boundary in the category of ribbon diagrams.
* The Cauchy completion: the endomorphisms of the empty set in the Cauchy completion of the
  skein category form the same algebra.
* Values: the skein algebra of the empty surface is the ring of coefficients. Over a surface
  with an embedded cube, a closed diagram drawn in the cube is the multiple of the unit by its
  value under the functor of Reshetikhin and Turaev, and a coefficient that annihilates the
  unit object of the coefficients annihilates the skein algebra; over the plane every closed
  expression in elementary graphs is so drawn, and a coupon coloured by a multiple of the
  identity is that multiple of the unit.
* The plane: for every linear ribbon category the skein algebra of the plane is the algebra of
  endomorphisms of the unit object, a closed diagram going to its value under the functor of
  Reshetikhin and Turaev. So it is commutative, and the multiples of its unit differ exactly as
  those of the identity of the unit object do; for rational pointed coefficients with a
  braiding that is not symmetric it contains the rational numbers.
* Two categories of coefficients: with coefficients in the category with one morphism the skein
  algebra of the plane is zero, while the endomorphisms of the empty boundary in the category
  of ribbon diagrams are not; with coefficients in graded lines over the field with two
  elements the skein algebra of every surface is not zero, and contains the field.
-/

namespace RibbonGraphB

namespace SkeinAlgebra

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace
open scoped _root_.ContDiff Manifold

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]
  [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  (θ : 𝟭 C ≅ 𝟭 C) {U : Opens M}

/-! ### The algebra -/

omit [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] [MonoidalCategory C]
  [RightRigidCategory C] [BraidedCategory C] [Preadditive C] [Category.{v} C] in
/-- The empty set is the boundary with no point, and the only one. -/
theorem pts_eq_empty_iff (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) :
    X.pts = ∅ ↔ X = SurfaceBoundary.empty U C := by
  constructor
  · intro h
    obtain ⟨pts, hf, hm, h1, h2⟩ := X
    change pts = ∅ at h
    subst h
    rfl
  · rintro rfl
    rfl

/-- The elements of the skein algebra are the endomorphisms of the empty set in the skein
category. -/
theorem coe_eq_end :
    (SkeinAlgebra k θ U : Type _) = End (SkeinCat.obj k θ (SurfaceBoundary.empty U C)) :=
  rfl

/-- The product of the skein algebra is the composition of morphisms of the skein category: the
product `x * y` is `y` followed by `x`. The unit is the identity of the empty set. -/
theorem mul_eq_comp (x y : SkeinAlgebra k θ U) :
    x * y = y ≫ x ∧
      (1 : SkeinAlgebra k θ U) = 𝟙 (SkeinCat.obj k θ (SurfaceBoundary.empty U C)) :=
  ⟨rfl, rfl⟩

/-- The skein algebra is an algebra over the ring of coefficients: the product is bilinear, and
a coefficient gives the multiple of the unit by it. -/
theorem mul_bilinear (a : k) (x x' y : SkeinAlgebra k θ U) :
    (a • x + x') * y = a • (x * y) + x' * y ∧ y * (a • x + x') = a • (y * x) + y * x' ∧
      algebraMap k (SkeinAlgebra k θ U) a = a • 1 := by
  refine ⟨?_, ?_, Algebra.algebraMap_eq_smul_one a⟩
  · rw [add_mul, smul_mul_assoc]
  · rw [mul_add, mul_smul_comm]

/-! ### Closed diagrams -/

/-- The class of the empty diagram, which has no ribbon and no coupon, is the unit of the skein
algebra. -/
theorem mk_empty_eq_one : mk k θ (SurfaceDiagram.empty U) = 1 :=
  mk_empty k θ

/-- Isotopic closed diagrams have the same class in the skein algebra. -/
theorem mk_eq_of_isomorphic
    {T T' : SurfaceDiagram U (SurfaceBoundary.empty U C) (SurfaceBoundary.empty U C)}
    (h : T.Isomorphic T') : mk k θ T = mk k θ T' :=
  SkeinCat.homMk_eq_of_isomorphic k θ h

/-- The product of the classes of two closed diagrams is the class of each of their stacks: the
diagram of the first factor lies over that of the second. -/
theorem mk_mul_mk_of_isStack
    {F G H : SurfaceDiagram U (SurfaceBoundary.empty U C) (SurfaceBoundary.empty U C)}
    (h : G.IsStack F H) : mk k θ F * mk k θ G = mk k θ H :=
  mk_mul_mk k θ h

/-- A linear combination of closed diagrams that vanishes in a cube is zero in the skein
algebra. -/
theorem sum_smul_mk_eq_zero {n : ℕ} (c : Fin n → k)
    (T : Fin n → SurfaceDiagram U (SurfaceBoundary.empty U C) (SurfaceBoundary.empty U C))
    (h : SurfaceDiagram.IsCubeRelation k θ c T) : ∑ i, c i • mk k θ (T i) = 0 :=
  SkeinCat.sum_smul_homMk_eq_zero k θ c T h

/-- Every element of the skein algebra is the class of an endomorphism of the empty boundary in
the category of ribbon diagrams over the surface, and two endomorphisms have the same class
exactly when the relations of the skein category identify them. -/
theorem exists_proj_map_eq (x : SkeinAlgebra k θ U) :
    (∃ f : End (SurfaceRibbonCat.of k (SurfaceBoundary.empty U C)),
      (SkeinCat.proj k θ U).map f = x) ∧
    ∀ f g : End (SurfaceRibbonCat.of k (SurfaceBoundary.empty U C)),
      (SkeinCat.proj k θ U).map f = (SkeinCat.proj k θ U).map g ↔
        f - g ∈ skeinIdeal k θ U _ _ :=
  ⟨SkeinCat.proj_map_surjective k θ _ _ x, fun f g => SkeinCat.proj_map_eq_iff k θ f g⟩

/-! ### The Cauchy completion -/

/-- The endomorphisms of the empty set in the Cauchy completion of the skein category form the
same algebra: the inclusion of the skein category in its Cauchy completion restricts to an
isomorphism of algebras from the skein algebra onto them. -/
theorem cauchyCompletion_end :
    ∃ e : SkeinAlgebra k θ U ≃ₐ[k]
        End ((cauchyCompletion.incl k (SkeinCat k θ U)).obj
          (SkeinCat.obj k θ (SurfaceBoundary.empty U C))),
      ∀ x, e x = (cauchyCompletion.incl k (SkeinCat k θ U)).map x := by
  let f : SkeinAlgebra k θ U →ₐ[k]
      End ((cauchyCompletion.incl k (SkeinCat k θ U)).obj
        (SkeinCat.obj k θ (SurfaceBoundary.empty U C))) :=
    { toFun := fun x => (cauchyCompletion.incl k (SkeinCat k θ U)).map x
      map_one' := (cauchyCompletion.incl k (SkeinCat k θ U)).map_id _
      map_mul' := fun x y => (cauchyCompletion.incl k (SkeinCat k θ U)).map_comp y x
      map_zero' := (cauchyCompletion.incl k (SkeinCat k θ U)).map_zero _ _
      map_add' := fun x y => (cauchyCompletion.incl k (SkeinCat k θ U)).map_add
      commutes' := fun a => by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
        exact ((cauchyCompletion.incl k (SkeinCat k θ U)).map_smul a _).trans
          (congrArg _ ((cauchyCompletion.incl k (SkeinCat k θ U)).map_id _)) }
  have hb : Function.Bijective f :=
    (Functor.FullyFaithful.ofFullyFaithful
      (Mat_.embedding (SkeinCat k θ U) ⋙ Idempotents.toKaroubi _)).map_bijective _ _
  exact ⟨AlgEquiv.ofBijective f hb, fun x => rfl⟩

/-! ### Values -/

/-- The skein algebra of the empty surface is the ring of coefficients: every element is the
multiple of the unit by exactly one coefficient. -/
theorem bot_algebraMap_bijective :
    Function.Bijective (algebraMap k (SkeinAlgebra k θ (⊥ : Opens M))) :=
  algebraMap_bijective_bot k θ

/-- The value of a closed diagram in a cube. Let a closed diagram lie in an embedded cube of
the surface, where it is the drawing of an expression in elementary graphs whose value under
the functor of Reshetikhin and Turaev is the multiple `q` of the identity of the unit object.
Then its class is `q` times the unit of the skein algebra. -/
theorem mk_eq_smul_one (hθ : TensorCat.IsRibbon θ) {ε : ℝ × ℝ × ℝ → M × ℝ}
    (hε : IsSurfaceCube U ε)
    (T : SurfaceDiagram U (SurfaceBoundary.empty U C) (SurfaceBoundary.empty U C))
    (D : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit)
    (hin : T.figure.inside (ε '' Icc 0 1) = (RibbonDiagramB.figure D).push ε)
    (hout : T.figure.outside (ε '' Icc 0 1) = (∅, ∅)) (q : k)
    (hq : RibbonDiagramB.eval θ D = q • 𝟙 (𝟙_ C)) : mk k θ T = q • 1 :=
  mk_eq_smul_one_of_cube k θ hθ hε T D hin hout q hq

/-- Over a surface with an embedded cube, a coefficient that annihilates the identity of the
unit object of the category of coefficients annihilates the unit of the skein algebra, and so
the whole algebra. -/
theorem smul_eq_zero (hθ : TensorCat.IsRibbon θ) {ε : ℝ × ℝ × ℝ → M × ℝ}
    (hε : IsSurfaceCube U ε) (q : k) (hq : q • 𝟙 (𝟙_ C) = 0) (x : SkeinAlgebra k θ U) :
    q • x = 0 := by
  rw [← mul_one x, ← mul_smul_comm, smul_one_eq_zero_of_cube k θ hθ hε q hq, mul_zero]

/-- The skein algebra of the plane contains the values of the functor of Reshetikhin and
Turaev. Over an open subset of the plane that contains the closed unit square, every closed
expression in elementary graphs is drawn by a closed diagram, and if the value of the
expression is the multiple `q` of the identity of the unit object, the class of every closed
diagram that draws it is `q` times the unit. -/
theorem plane_mk_eq_smul_one (hθ : TensorCat.IsRibbon θ) {U : Opens (ℝ × ℝ)}
    (hU : Icc (0 : ℝ × ℝ) 1 ⊆ U)
    (D : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit) (q : k)
    (hq : RibbonDiagramB.eval θ D = q • 𝟙 (𝟙_ C)) :
    (∃ T : SurfaceDiagram U (SurfaceBoundary.empty U C) (SurfaceBoundary.empty U C),
      T.figure = (RibbonDiagramB.figure D).toSurface) ∧
    ∀ T : SurfaceDiagram U (SurfaceBoundary.empty U C) (SurfaceBoundary.empty U C),
      T.figure = (RibbonDiagramB.figure D).toSurface → mk k θ T = q • 1 :=
  ⟨SurfaceDiagram.exists_figure_eq_toSurface
      (fun _ hp => hU ⟨⟨hp.1.1.le, hp.2.1.le⟩, hp.1.2.le, hp.2.2.le⟩) D,
    fun T hT => mk_eq_smul_one_of_figure_eq_toSurface k θ hθ hU T D hT q hq⟩

/-- A coupon in the plane. Over an open subset of the plane that contains the closed unit
square, the closed diagrams that draw one coupon coloured by the multiple `q` of the identity
of the unit object exist, and the class of each is `q` times the unit of the skein algebra. -/
theorem plane_coupon_eq_smul_one (hθ : TensorCat.IsRibbon θ) {U : Opens (ℝ × ℝ)}
    (hU : Icc (0 : ℝ × ℝ) 1 ⊆ U) (q : k) :
    (∃ T : SurfaceDiagram U (SurfaceBoundary.empty U C) (SurfaceBoundary.empty U C),
      T.figure = (RibbonDiagramB.figure (RibbonDiagramB.coupon FreeMonoidalCategory.unit
        FreeMonoidalCategory.unit (q • 𝟙 (𝟙_ C)))).toSurface) ∧
    ∀ T : SurfaceDiagram U (SurfaceBoundary.empty U C) (SurfaceBoundary.empty U C),
      T.figure = (RibbonDiagramB.figure (RibbonDiagramB.coupon FreeMonoidalCategory.unit
        FreeMonoidalCategory.unit (q • 𝟙 (𝟙_ C)))).toSurface → mk k θ T = q • 1 :=
  plane_mk_eq_smul_one k θ hθ hU _ q rfl

/-- **The skein algebra of the plane is the algebra of endomorphisms of the unit object.** Under
the isomorphism a closed diagram that draws an expression in elementary graphs is the value of
the expression. -/
theorem plane_algEquiv (hθ : TensorCat.IsRibbon θ) :
    ∃ e : SkeinAlgebra k θ (⊤ : Opens (ℝ × ℝ)) ≃ₐ[k] End (𝟙_ C),
      ∀ (D : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit)
        (T : SurfaceDiagram (⊤ : Opens (ℝ × ℝ)) (SurfaceBoundary.empty ⊤ C)
          (SurfaceBoundary.empty ⊤ C)),
        T.figure = (RibbonDiagramB.figure D).toSurface →
          e (mk k θ T) = RibbonDiagramB.eval θ D := by
  obtain ⟨e, he⟩ := exists_algEquiv_plane k θ hθ
  exact ⟨e.symm, fun D T hT => e.symm_apply_eq.2 (he D T hT).symm⟩

/-- Two multiples of the unit of the skein algebra of the plane are equal exactly when the same
multiples of the identity of the unit object are. -/
theorem plane_smul_one_eq_iff (hθ : TensorCat.IsRibbon θ) (q q' : k) :
    (q • 1 : SkeinAlgebra k θ (⊤ : Opens (ℝ × ℝ))) = q' • 1 ↔
      q • 𝟙 (𝟙_ C) = q' • 𝟙 (𝟙_ C) := by
  obtain ⟨e, -⟩ := plane_algEquiv k θ hθ
  rw [← e.injective.eq_iff, map_smul, map_smul, map_one]
  exact Iff.rfl

/-- The skein algebra of the plane is commutative. -/
theorem plane_mul_comm (hθ : TensorCat.IsRibbon θ)
    (x y : SkeinAlgebra k θ (⊤ : Opens (ℝ × ℝ))) : x * y = y * x := by
  obtain ⟨e, -⟩ := plane_algEquiv k θ hθ
  refine e.injective ?_
  rw [map_mul, map_mul]
  have h := whisker_exchange (e x : 𝟙_ C ⟶ 𝟙_ C) (e y : 𝟙_ C ⟶ 𝟙_ C)
  rw [id_whiskerLeft, whiskerRight_id, ← unitors_equal, ← unitors_inv_equal] at h
  simp only [Category.assoc, Iso.inv_hom_id_assoc] at h
  rw [cancel_epi, ← Category.assoc, ← Category.assoc, cancel_mono] at h
  exact h

/-- With coefficients in the rational pointed category of the bicharacter `2 ^ (a d)` on pairs
of integers, whose braiding is not symmetric, the skein algebra of the plane contains the
rational numbers. -/
theorem pointed_plane_smul_one_injective :
    Function.Injective fun q : ℚ => (q • 1 : SkeinAlgebra ℚ
      (TensorCat.Pointed.quadraticTwist TangleB.FT.linkingBicharacter) (⊤ : Opens (ℝ × ℝ))) := by
  intro q q' h
  have h' := congrArg TensorCat.Pointed.scalar
    ((plane_smul_one_eq_iff ℚ _ TangleB.FT.isRibbon_linking q q').1 h)
  simpa using h'

/-! ### Two categories of coefficients -/

/-- With coefficients in the category with one morphism, the skein algebra of an open subset of
the plane that contains the closed unit square is zero. -/
theorem dot_eq_zero (ϑ : 𝟭 Dot.{u} ≅ 𝟭 Dot.{u}) {U : Opens (ℝ × ℝ)}
    (hU : Icc (0 : ℝ × ℝ) 1 ⊆ U) (x : SkeinAlgebra k ϑ U) : x = 0 := by
  have h := smul_eq_zero k ϑ (Dot.isRibbon ϑ) (isSurfaceCube_surfacePt hU) 1
    (Dot.hom_eq _ _) x
  rwa [one_smul] at h

/-- The skein algebra is not the algebra of the endomorphisms of the empty boundary in the
category of ribbon diagrams: over a non-zero ring of coefficients the identity of the empty
boundary is not zero there, over every surface and for every category of colours, while its
class in the skein algebra is zero in the case of `RibbonGraphB.SkeinAlgebra.dot_eq_zero`. -/
theorem ribbon_id_ne_zero [Nontrivial k] :
    𝟙 (SurfaceRibbonCat.of k (SurfaceBoundary.empty U C)) ≠ 0 ∧
      (SkeinCat.proj k θ U).map (𝟙 (SurfaceRibbonCat.of k (SurfaceBoundary.empty U C))) =
        (1 : SkeinAlgebra k θ U) :=
  ⟨Finsupp.single_ne_zero.2 one_ne_zero, (SkeinCat.proj k θ U).map_id _⟩

section Lines

open CategoryTheory.SphericalStructureSanity

variable {G : Type} [CommGroup G] (ϑ : 𝟭 (Ln (ZMod 2) G) ≅ 𝟭 (Ln (ZMod 2) G)) {W : Opens M}

/-- With coefficients in the lines graded by a commutative group, over the field with two
elements and with any twist, the skein algebra of every open subset of every oriented surface
is not zero, and the field embeds in it. -/
theorem lines_one_ne_zero :
    (1 : SkeinAlgebra (ZMod 2) ϑ W) ≠ 0 ∧
      Function.Injective (algebraMap (ZMod 2) (SkeinAlgebra (ZMod 2) ϑ W)) := by
  have h : (1 : SkeinAlgebra (ZMod 2) ϑ W) ≠ 0 := SkeinCat.id_ne_zero_of_lines ϑ _
  have : Nontrivial (SkeinAlgebra (ZMod 2) ϑ W) := ⟨⟨1, 0, h⟩⟩
  exact ⟨h, (algebraMap (ZMod 2) (SkeinAlgebra (ZMod 2) ϑ W)).injective⟩

end Lines

end SkeinAlgebra

end RibbonGraphB
