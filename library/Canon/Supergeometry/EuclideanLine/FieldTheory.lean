/-
Twisted field theories of dimension 1|1 over a manifold.
-/
import Canon.Supergeometry.Concordance
import Canon.Supergeometry.EuclideanLine.FieldTheory.Scalars
import Canon.Supergeometry.EuclideanLine.Twist
import Mathlib.CategoryTheory.Groupoid

/-!
# Field theories of dimension `1|1`

For a twist `T` and a manifold `X`, a `T`-twisted field theory over `X` gives a left module over
`T(A)` for each object `A` with a smooth map to `X`, and lets the bimodule `T(B)` of a bordism `B`
over `X` act from the module of the incoming to that of the outgoing object.  The modules are vector
spaces over a field `𝕜`, the complex or, by default, the real numbers.

## Main definitions

* `Supermanifold.LineFieldTheory T I X`: the `T`-twisted field theories over `X`.
* `Supermanifold.LineFieldTheory.pullback`: the pullback of a field theory along a smooth map.
* `Supermanifold.LineFieldTheory.IsConcordant`: the concordance of field theories.
-/

open CategoryTheory TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Supermanifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type u}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X] [SecondCountableTopology X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {G : Type*}
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless] {Y : Type u}
  [TopologicalSpace Y] [ChartedSpace G Y] [IsManifold J ∞ Y] [T2Space Y] [SecondCountableTopology Y]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F'] {G' : Type*}
  [TopologicalSpace G'] {K : ModelWithCorners ℝ F' G'} [K.Boundaryless] {Z : Type u}
  [TopologicalSpace Z] [ChartedSpace G' Z] [IsManifold K ∞ Z] [T2Space Z]
  [SecondCountableTopology Z]
  {S'' S' S : Supermanifold.{u}}

theorem Germ.IsOver.push {M N : Supermanifold.{u}} {A : Set M.space} {B : Set N.space}
    {φ : Germ A B} {v' : MapToManifold J Y M} {v : MapToManifold J Y N} (h : φ.IsOver v' v)
    (g : C^∞⟮J, Y; I, X⟯) : φ.IsOver (v'.push g) (v.push g) :=
  let ⟨ψ, e, h⟩ := h
  ⟨ψ, e, congrArg (MapToManifold.push · g) h⟩

/-- An object with its map to `Y` composed with a smooth map `g : Y → X`. -/
def LineObject.Over.push (A : LineObject.Over J Y S) (g : C^∞⟮J, Y; I, X⟯) :
    LineObject.Over I X S :=
  ⟨A.1, A.2.push g⟩

namespace LineBordism.Over

variable {A₀' A₁' : LineObject.Over J Y S'} {A₀ A₁ A₂ C₀ C₁ D₀ D₁ : LineObject.Over J Y S}

/-- A bordism with its map to `Y` composed with a smooth map `g : Y → X`. -/
def push (B : Over A₀ A₁) (g : C^∞⟮J, Y; I, X⟯) : Over (A₀.push g) (A₁.push g) :=
  ⟨B.toLineBordism, B.toTarget.push g, B.isOver_incoming.push g, B.isOver_outgoing.push g⟩

/-- A map of bordisms over `Y`, as one over `X`. -/
def Map.push {f : Hom S' S} {B' : Over A₀' A₁'} {B : Over A₀ A₁} (φ : Map f B' B)
    (g : C^∞⟮J, Y; I, X⟯) : Map f (B'.push g) (B.push g) :=
  ⟨φ.toMap, φ.isFibrewise, φ.isOver.push g⟩

/-- A gluing over `Y`, as one over `X`. -/
def Gluing.push {B₁ : Over A₀ A₁} {B₂ : Over A₁ A₂} {B : Over A₀ A₂} (k : Gluing B₁ B₂ B)
    (g : C^∞⟮J, Y; I, X⟯) : Gluing (B₁.push g) (B₂.push g) (B.push g) :=
  ⟨k.first, k.second, k.isGluing, k.isOver_first.push g, k.isOver_second.push g⟩

/-- A disjoint union over `Y`, as one over `X`. -/
def Union.push {B : Over A₀ A₁} {C : Over C₀ C₁} {D : Over D₀ D₁} (w : Union B C D)
    (g : C^∞⟮J, Y; I, X⟯) : Union (B.push g) (C.push g) (D.push g) :=
  ⟨w.left, w.right, w.isUnion, w.isOver_left.push g, w.isOver_right.push g⟩

end LineBordism.Over

/-- The pullback of a twist along a smooth map `g`: the maps of objects and bordisms to `Y` are
composed with `g`.

See more: stolz-teichner-supersymmetric-field-theories p.10
Convention: p.10 defines it for field theories; twists are functors on the same bordisms over `X`. -/
def LineTwist.pullback (T : LineTwist I X) (g : C^∞⟮J, Y; I, X⟯) : LineTwist J Y where
  obj B := T.obj (B.push g)
  map φ := T.map (φ.push g)
  isPullback_map φ := T.isPullback_map (φ.push g)
  map_id φ := T.map_id (φ.push g)
  map_comp φ ψ χ := T.map_comp (φ.push g) (ψ.push g) (χ.push g)
  map_flip φ := T.map_flip (φ.push g)
  glue k := T.glue (k.push g)
  isTensorOver_glue k r l := T.isTensorOver_glue (k.push g) (r.push g) (l.push g)
  glue_assoc k₁₂ k k₂₃ k' := T.glue_assoc (k₁₂.push g) (k.push g) (k₂₃.push g) (k'.push g)
  map_glue k' k φ₁ φ₂ φ := T.map_glue (k'.push g) (k.push g) (φ₁.push g) (φ₂.push g) (φ.push g)
  one A := T.one (A.push g)
  map_one φ := T.map_one (φ.push g)
  one_glue k := T.one_glue (k.push g)
  glue_one k := T.glue_one (k.push g)
  union w := T.union (w.push g)
  isTensor_union w := T.isTensor_union (w.push g)
  union_comm w w' := T.union_comm (w.push g) (w'.push g)
  union_assoc w₁₂ w w₂₃ w' := T.union_assoc (w₁₂.push g) (w.push g) (w₂₃.push g) (w'.push g)
  map_union w' w φ ψ χ := T.map_union (w'.push g) (w.push g) (φ.push g) (ψ.push g) (χ.push g)
  glue_union k k' l w₁ w₂ w := T.glue_union (k.push g) (k'.push g) (l.push g) (w₁.push g)
    (w₂.push g) (w.push g)
  isFreeOn_one A := T.isFreeOn_one (A.push g)
  one_union w φ := T.one_union (w.push g) (φ.push g)

open ModuleSheaf LineBordism.Over FurtherNotions

/-- A field theory over the manifold `X` twisted by `T`: a natural transformation from the constant
twist to `T` on the super Euclidean bordisms over `X`, symmetric monoidal and preserving flips, as
the source unravels it.  By `LineFieldTheory.isEquivalence_lineFieldTheory` the groupoid of these
data is equivalent to that of the natural transformations of internal functors.  An object over `X`
gets a family of vector spaces over `𝕜`; sections of `T(B)`, for a bordism `B` that starts there,
map it to the family of the other end.  Gluing becomes composition, disjoint unions tensor products.

See more: stolz-teichner-supersymmetric-field-theories p.53
See more: stolz-teichner-supersymmetric-field-theories p.54
See more: stolz-teichner-supersymmetric-field-theories p.56
Convention: supermanifolds and values are real by default, as p.48 admits in dimension `1|1`; `𝕜 = ℂ` gives complex values, on which `T` acts by its complexification. `T` may live over any manifold to which `X` is mapped by `g`, by default the point; in the source `g` is the identity of `X`. In full: p.48 admits real supermanifolds in dimension `1|1`; the values are then real vector spaces, the default; `𝕜 = ℂ` gives the complex vector spaces of the source, also over real supermanifolds, and `T` acts on them by its complexification. The twist may live over any manifold to which `X` is mapped; in the source this map `g` is the identity of `X`. If the twist lives over the point, `g` is by default the constant map. -/
structure LineFieldTheory (T : LineTwist K Z) (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (X : Type u) [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
    [SecondCountableTopology X] (g : C^∞⟮I, X; K, Z⟯ := by exact .const ⟨⟩) (𝕜 : Type := ℝ)
    [RCLike 𝕜] where
  /-- The family of vector spaces of an object. -/
  obj : ∀ {S : Supermanifold.{u}}, LineObject.Over I X S → ModuleSheaf S
  /-- The multiplication of its sections by numbers. -/
  scalars : ∀ {S : Supermanifold.{u}} (A : LineObject.Over I X S), Scalars 𝕜 (obj A) := by
    exact fun _ => .real _
  /-- The pullback of sections along a map of objects. -/
  map : ∀ {S' S : Supermanifold.{u}} {f : Hom S' S} {A' : LineObject.Over I X S'}
    {A : LineObject.Over I X S}, Map f (refl A') (refl A) → Cohomomorphism f (obj A) (obj A')
  map_scalars : ∀ {S' S : Supermanifold.{u}} {f : Hom S' S} {A' : LineObject.Over I X S'}
    {A : LineObject.Over I X S} (φ : Map f (refl A') (refl A)) U c x,
      (map φ).app U ((scalars A).app U c x) = (scalars A').app _ c ((map φ).app U x) := by
    exact fun _ => FurtherNotions.Scalars.map_real _ _ _
  isPullback_map : ∀ {S' S : Supermanifold.{u}} {f : Hom S' S} {A' : LineObject.Over I X S'}
    {A : LineObject.Over I X S} (φ : Map f (refl A') (refl A)), (map φ).IsPullback
  map_id : ∀ {S : Supermanifold.{u}} {A : LineObject.Over I X S}
    (φ : Map (.id S) (refl A) (refl A)), φ.toMap = .id _ → ∀ U x, (map φ).app U x = x
  map_comp : ∀ {S'' S' S : Supermanifold.{u}} {f' : Hom S'' S'} {f : Hom S' S}
    {A'' : LineObject.Over I X S''} {A' : LineObject.Over I X S'} {A : LineObject.Over I X S}
    (φ : Map f (refl A') (refl A)) (ψ : Map f' (refl A'') (refl A'))
    (χ : Map (f.comp f') (refl A'') (refl A)), χ.toMap = φ.toMap.comp ψ.toMap → ∀ U x,
      (map χ).app U x = (map ψ).app _ ((map φ).app U x)
  map_flip : ∀ {S : Supermanifold.{u}} {A : LineObject.Over I X S}
    (φ : Map (parityHom S) (refl A) (refl A)), φ.toMap = (refl A).flip → ∀ U x, (map φ).app U x =
      (obj A).parity U x
  /-- The action of the sections of the twist on a bordism. -/
  act : ∀ {S : Supermanifold.{u}} {A₀ A₁ : LineObject.Over I X S} (B : LineBordism.Over A₀ A₁),
    Bilinear ((T.pullback g).obj B) (obj A₀) (obj A₁)
  act_scalars : ∀ {S : Supermanifold.{u}} {A₀ A₁ : LineObject.Over I X S}
    (B : LineBordism.Over A₀ A₁) U x c e,
      (act B).app U x ((scalars A₀).app U c e) = (scalars A₁).app U c ((act B).app U x e) := by
    exact fun _ => FurtherNotions.Scalars.act_real _ _ _
  one_act : ∀ {S : Supermanifold.{u}} (A : LineObject.Over I X S) U x, (act (refl A)).app U
    (((T.pullback g).obj (refl A)).restrict le_top ((T.pullback g).one A)) x = x
  glue_act : ∀ {S : Supermanifold.{u}} {A₀ A₁ A₂ : LineObject.Over I X S}
    {B₁ : LineBordism.Over A₀ A₁} {B₂ : LineBordism.Over A₁ A₂} {B : LineBordism.Over A₀ A₂}
    (k : Gluing B₁ B₂ B) U x₂ x₁ e, (act B).app U (((T.pullback g).glue k).app U x₂ x₁) e =
      (act B₂).app U x₂ ((act B₁).app U x₁ e)
  map_act : ∀ {S' S : Supermanifold.{u}} {f : Hom S' S} {A₀' A₁' : LineObject.Over I X S'}
    {A₀ A₁ : LineObject.Over I X S} {B' : LineBordism.Over A₀' A₁'} {B : LineBordism.Over A₀ A₁}
    (φ : Map f B' B) (φ₀ : Map f (refl A₀') (refl A₀)) (φ₁ : Map f (refl A₁') (refl A₁)),
    φ₀.onSource = φ.onSource → φ₁.onSource = φ.onTarget → ∀ U x e,
      (map φ₁).app U ((act B).app U x e) =
        (act B').app _ (((T.pullback g).map φ).app U x) ((map φ₀).app U e)
  /-- The multiplication of sections by disjoint union. -/
  union : ∀ {S : Supermanifold.{u}} {A C D : LineObject.Over I X S},
    Union (refl A) (refl C) (refl D) → Bilinear (obj A) (obj C) (obj D)
  isTensor_union : ∀ {S : Supermanifold.{u}} {A C D : LineObject.Over I X S}
    (w : Union (refl A) (refl C) (refl D)),
      (scalars A).IsTensor (scalars C) (scalars D) (union w)
  union_comm : ∀ {S : Supermanifold.{u}} {A C D : LineObject.Over I X S}
    (w : Union (refl A) (refl C) (refl D)) (w' : Union (refl C) (refl A) (refl D)),
    w.left = w'.right → w.right = w'.left → ∀ U x y p q, (obj A).HasDegree x p →
    (obj C).HasDegree y q → (union w).app U x y = (-1 : ℤ) ^ (p * q) • (union w').app U y x
  union_assoc : ∀ {S : Supermanifold.{u}} {A₁ A₂ A₃ A₁₂ A₂₃ A : LineObject.Over I X S}
    (w₁₂ : Union (refl A₁) (refl A₂) (refl A₁₂)) (w : Union (refl A₁₂) (refl A₃) (refl A))
    (w₂₃ : Union (refl A₂) (refl A₃) (refl A₂₃)) (w' : Union (refl A₁) (refl A₂₃) (refl A)),
    w.left.comp w₁₂.left = w'.left → w.left.comp w₁₂.right = w'.right.comp w₂₃.left →
    w.right = w'.right.comp w₂₃.right → ∀ U x y z,
      (union w).app U ((union w₁₂).app U x y) z = (union w').app U x ((union w₂₃).app U y z)
  map_union : ∀ {S' S : Supermanifold.{u}} {f : Hom S' S} {A' C' D' : LineObject.Over I X S'}
    {A C D : LineObject.Over I X S} (w' : Union (refl A') (refl C') (refl D'))
    (w : Union (refl A) (refl C) (refl D)) (φ : Map f (refl A') (refl A))
    (ψ : Map f (refl C') (refl C)) (χ : Map f (refl D') (refl D)),
    χ.toMap.comp w'.left = w.left.comp φ.toMap → χ.toMap.comp w'.right = w.right.comp ψ.toMap →
    ∀ U x y, (map χ).app U ((union w).app U x y) =
      (union w').app _ ((map φ).app U x) ((map ψ).app U y)
  act_union : ∀ {S : Supermanifold.{u}} {A₀ A₁ C₀ C₁ D₀ D₁ : LineObject.Over I X S}
    {B : LineBordism.Over A₀ A₁} {C : LineBordism.Over C₀ C₁} {D : LineBordism.Over D₀ D₁}
    (w : Union B C D) (w₀ : Union (refl A₀) (refl C₀) (refl D₀))
    (w₁ : Union (refl A₁) (refl C₁) (refl D₁)), w₀.left.onSource = w.left.onSource →
      w₀.right.onSource = w.right.onSource → w₁.left.onSource = w.left.onTarget →
      w₁.right.onSource = w.right.onTarget → ∀ U x y e e' p q,
      ((T.pullback g).obj C).HasDegree y p → (obj A₀).HasDegree e q →
      (act D).app U (((T.pullback g).union w).app U x y) ((union w₀).app U e e') =
      (-1 : ℤ) ^ (p * q) • (union w₁).app U ((act B).app U x e) ((act C).app U y e')
  /-- The unit section of an object with empty core. -/
  unit : ∀ {S : Supermanifold.{u}} (A : LineObject.Over I X S), IsEmpty A.1.core.space →
      (obj A).sections ⊤
  isFreeOn_unit : ∀ {S : Supermanifold.{u}} (A : LineObject.Over I X S)
    (h : IsEmpty A.1.core.space), (scalars A).IsFreeOn (unit A h)
  map_unit : ∀ {S' S : Supermanifold.{u}} {f : Hom S' S} {A' : LineObject.Over I X S'}
    {A : LineObject.Over I X S} (φ : Map f (refl A') (refl A)) (h' : IsEmpty A'.1.core.space)
    (h : IsEmpty A.1.core.space), (map φ).app ⊤ (unit A h) = unit A' h'
  unit_union : ∀ {S : Supermanifold.{u}} {A C D : LineObject.Over I X S}
    (w : Union (refl A) (refl C) (refl D)) (h : IsEmpty A.1.core.space)
    (φ : Map (.id S) (refl C) (refl D)), φ.toMap = w.right → ∀ U x,
      (map φ).app U ((union w).app U ((obj A).restrict le_top (unit A h)) x) = x

namespace LineFieldTheory

variable {T : LineTwist K Z} {g : C^∞⟮I, X; K, Z⟯} {𝕜 : Type} [RCLike 𝕜]

/-- An isomorphism of field theories: isomorphisms of the sections of the families of all objects,
continuous in both directions and linear over the functions on the parameter space, that commute
with the actions of the twist, the maps of objects, the products, the units, the multiplication by
numbers, the restrictions and the gradings.

See more: stolz-teichner-supersymmetric-field-theories p.55
See more: stolz-teichner-supersymmetric-field-theories p.16 -/
@[ext]
structure Iso (Φ Ψ : LineFieldTheory T I X g 𝕜) where
  /-- The isomorphism at each object. -/
  hom : ∀ {S : Supermanifold.{u}} (A : LineObject.Over I X S) (U : Opens S.space),
    (Φ.obj A).sections U ≃L[S.functions U] (Ψ.obj A).sections U
  hom_act : ∀ {S : Supermanifold.{u}} {A₀ A₁ : LineObject.Over I X S} (B : LineBordism.Over A₀ A₁)
    U x e, hom A₁ U ((Φ.act B).app U x e) = (Ψ.act B).app U x (hom A₀ U e)
  hom_map : ∀ {S' S : Supermanifold.{u}} {f : Hom S' S} {A' : LineObject.Over I X S'}
    {A : LineObject.Over I X S} (φ : Map f (refl A') (refl A)) U x,
      hom A' _ ((Φ.map φ).app U x) = (Ψ.map φ).app U (hom A U x)
  hom_union : ∀ {S : Supermanifold.{u}} {A C D : LineObject.Over I X S}
    (w : Union (refl A) (refl C) (refl D)) U x y, hom D U ((Φ.union w).app U x y) =
      (Ψ.union w).app U (hom A U x) (hom C U y)
  hom_unit : ∀ {S : Supermanifold.{u}} (A : LineObject.Over I X S) (h : IsEmpty A.1.core.space),
    hom A ⊤ (Φ.unit A h) = Ψ.unit A h
  hom_scalars : ∀ {S : Supermanifold.{u}} (A : LineObject.Over I X S) U c x,
    hom A U ((Φ.scalars A).app U c x) = (Ψ.scalars A).app U c (hom A U x)
  hom_restrict : ∀ {S : Supermanifold.{u}} (A : LineObject.Over I X S) {U U' : Opens S.space}
    (h : U ≤ U') x, hom A U ((Φ.obj A).restrict h x) = (Ψ.obj A).restrict h (hom A U' x)
  hom_parity : ∀ {S : Supermanifold.{u}} (A : LineObject.Over I X S) U x,
    hom A U ((Φ.obj A).parity U x) = (Ψ.obj A).parity U (hom A U x)

/-- Every field theory is isomorphic to itself. -/
def Iso.refl (Φ : LineFieldTheory T I X g 𝕜) : Iso Φ Φ where
  hom _ _ := .refl _ _
  hom_act _ _ _ _ := rfl
  hom_map _ _ _ := rfl
  hom_union _ _ _ _ := rfl
  hom_unit _ _ := rfl
  hom_scalars _ _ _ _ := rfl
  hom_restrict _ _ _ _ _ := rfl
  hom_parity _ _ _ := rfl

/-- The inverse of an isomorphism of field theories. -/
def Iso.symm {Φ Ψ : LineFieldTheory T I X g 𝕜} (e : Iso Φ Ψ) : Iso Ψ Φ where
  hom A U := (e.hom A U).symm
  hom_act B U x y := by
    rw [ContinuousLinearEquiv.symm_apply_eq, e.hom_act, ContinuousLinearEquiv.apply_symm_apply]
  hom_map φ U x := by
    rw [ContinuousLinearEquiv.symm_apply_eq, e.hom_map, ContinuousLinearEquiv.apply_symm_apply]
  hom_union w U x y := by
    rw [ContinuousLinearEquiv.symm_apply_eq, e.hom_union, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply]
  hom_unit A h := by rw [ContinuousLinearEquiv.symm_apply_eq, e.hom_unit]
  hom_scalars A U c x := by
    rw [ContinuousLinearEquiv.symm_apply_eq, e.hom_scalars, ContinuousLinearEquiv.apply_symm_apply]
  hom_restrict A _ _ h x := by
    rw [ContinuousLinearEquiv.symm_apply_eq, e.hom_restrict, ContinuousLinearEquiv.apply_symm_apply]
  hom_parity A U x := by
    rw [ContinuousLinearEquiv.symm_apply_eq, e.hom_parity, ContinuousLinearEquiv.apply_symm_apply]

/-- The composite of two isomorphisms of field theories. -/
def Iso.trans {Φ Ψ Θ : LineFieldTheory T I X g 𝕜} (e : Iso Φ Ψ) (e' : Iso Ψ Θ) : Iso Φ Θ where
  hom A U := (e.hom A U).trans (e'.hom A U)
  hom_act B U x y := (congrArg (e'.hom _ U) (e.hom_act B U x y)).trans (e'.hom_act B U x _)
  hom_map φ U x := (congrArg (e'.hom _ _) (e.hom_map φ U x)).trans (e'.hom_map φ U _)
  hom_union w U x y := (congrArg (e'.hom _ U) (e.hom_union w U x y)).trans (e'.hom_union w U _ _)
  hom_unit A h := (congrArg (e'.hom A ⊤) (e.hom_unit A h)).trans (e'.hom_unit A h)
  hom_scalars A U c x := (congrArg (e'.hom A U) (e.hom_scalars A U c x)).trans
    (e'.hom_scalars A U c _)
  hom_restrict A U _ h x := (congrArg (e'.hom A U) (e.hom_restrict A h x)).trans
    (e'.hom_restrict A h _)
  hom_parity A U x := (congrArg (e'.hom A U) (e.hom_parity A U x)).trans (e'.hom_parity A U _)

instance : Groupoid (LineFieldTheory T I X g 𝕜) where
  Hom := Iso
  id := .refl
  comp := .trans
  inv := .symm
  inv_comp e := Iso.ext <| by
    funext S A U
    exact ContinuousLinearEquiv.symm_trans_self _
  comp_inv e := Iso.ext <| by
    funext S A U
    exact ContinuousLinearEquiv.self_trans_symm _

/-- The pullback along a smooth map `h` as a functor between the groupoids of field theories: the
maps of objects and bordisms to `Y` are composed with `h`, and an isomorphism keeps its components.
-/
def pullbackFunctor (h : C^∞⟮J, Y; I, X⟯) :
    LineFieldTheory T I X g 𝕜 ⥤ LineFieldTheory T J Y (g.comp h) 𝕜 where
  obj Φ :=
    { obj A := Φ.obj (A.push h)
      scalars A := Φ.scalars (A.push h)
      map φ := Φ.map (φ.push h)
      map_scalars φ := Φ.map_scalars (φ.push h)
      isPullback_map φ := Φ.isPullback_map (φ.push h)
      map_id φ := Φ.map_id (φ.push h)
      map_comp φ ψ χ := Φ.map_comp (φ.push h) (ψ.push h) (χ.push h)
      map_flip φ := Φ.map_flip (φ.push h)
      act B := Φ.act (B.push h)
      act_scalars B := Φ.act_scalars (B.push h)
      one_act A := Φ.one_act (A.push h)
      glue_act k := Φ.glue_act (k.push h)
      map_act φ φ₀ φ₁ := Φ.map_act (φ.push h) (φ₀.push h) (φ₁.push h)
      union w := Φ.union (w.push h)
      isTensor_union w := Φ.isTensor_union (w.push h)
      union_comm w w' := Φ.union_comm (w.push h) (w'.push h)
      union_assoc w₁₂ w w₂₃ w' := Φ.union_assoc (w₁₂.push h) (w.push h) (w₂₃.push h) (w'.push h)
      map_union w' w φ ψ χ := Φ.map_union (w'.push h) (w.push h) (φ.push h) (ψ.push h) (χ.push h)
      act_union w w₀ w₁ := Φ.act_union (w.push h) (w₀.push h) (w₁.push h)
      unit A := Φ.unit (A.push h)
      isFreeOn_unit A := Φ.isFreeOn_unit (A.push h)
      map_unit φ := Φ.map_unit (φ.push h)
      unit_union w hA φ := Φ.unit_union (w.push h) hA (φ.push h) }
  map e :=
    { hom A := e.hom (A.push h)
      hom_act B := e.hom_act (B.push h)
      hom_map φ := e.hom_map (φ.push h)
      hom_union w := e.hom_union (w.push h)
      hom_unit A := e.hom_unit (A.push h)
      hom_scalars A := e.hom_scalars (A.push h)
      hom_restrict A := e.hom_restrict (A.push h)
      hom_parity A := e.hom_parity (A.push h) }

/-- The pullback of a field theory along a smooth map `h`, by composing the maps of objects and
bordisms to `Y` with `h`: the value on objects of the functor `pullbackFunctor`.

See more: stolz-teichner-supersymmetric-field-theories p.10
Convention: the source's functor `f^*` on objects, namely that of `pullbackFunctor`, which keeps the components of isomorphisms. In full: the functor of the source on objects alone; on isomorphisms it keeps the components. -/
def pullback (Φ : LineFieldTheory T I X g 𝕜) (h : C^∞⟮J, Y; I, X⟯) :
    LineFieldTheory T J Y (g.comp h) 𝕜 :=
  (pullbackFunctor h).obj Φ

/-- Two field theories over `X` with the same twist are concordant if such a theory over `X × ℝ`
restricts along `x ↦ (x, i)` to theories isomorphic to them for `i = 0` and `i = 1`. Theories that
agree with the given ones on the half cylinders `X × (1, ∞)` and `X × (-∞, -1)` give the same
relation, by `FurtherNotions.HalfCylinder.isConcordant_line_iff`.

See more: stolz-teichner-supersymmetric-field-theories p.10
Convention: the ends are the slices at `0` and `1`, not the half cylinders beyond `±1` of the survey; both give the same classes. -/
def IsConcordant {T : LineTwist 𝓘(ℝ, PUnit.{u + 1}) PUnit.{u + 1}}
    (Φ₀ Φ₁ : LineFieldTheory T I X (𝕜 := 𝕜)) : Prop :=
  ∃ Θ : LineFieldTheory T (I.prod 𝓘(ℝ)) (X × ℝ) (𝕜 := 𝕜),
    Nonempty (Iso (Θ.pullback (EuclideanFieldTheory.slice I X 0)) Φ₀) ∧
      Nonempty (Iso (Θ.pullback (EuclideanFieldTheory.slice I X 1)) Φ₁)

end LineFieldTheory

end Supermanifold
