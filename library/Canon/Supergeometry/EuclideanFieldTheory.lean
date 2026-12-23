/-
Twisted supersymmetric Euclidean field theories of dimension 0|1 over a manifold.
-/
import Canon.Lemmas.Supergeometry.FreeGenerator
import Canon.Lemmas.Supergeometry.TwistProductComm
import Canon.Lemmas.Supergeometry.TwistTensor
import Mathlib.CategoryTheory.Functor.Basic

/-!
# Supersymmetric Euclidean field theories of dimension `0|1`

A twist in dimension `0|1` gives each bordism over a supermanifold `S` a family of vector spaces
over `S`, naturally in `S` and in isometries, and turns disjoint unions into tensor products.  A
field theory gives the empty manifold a family of vector spaces over `S` and lets the sections of
the twist on each bordism act on it.

## Main definitions

* `Supermanifold.EuclideanTwist`: the twists on the bordisms over a manifold.
* `Supermanifold.EuclideanBordism.twist`: the powers of the standard twist.
* `Supermanifold.EuclideanFieldTheory`: field theories of degree `n`, with their groupoid.
-/

open TopologicalSpace CategoryTheory
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Supermanifold

open ModuleSheaf

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {X : Type u} [TopologicalSpace X] [ChartedSpace H X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {Y : Type u} [TopologicalSpace Y] [ChartedSpace G Y]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G} [IsManifold I ∞ X] [IsManifold J ∞ Y]

/-- A twist over the manifold `X` in dimension `0|1`: a functor from the super Euclidean bordism
category over `X` to topological algebras and bimodules, in families over all supermanifolds,
symmetric monoidal and preserving flips.  These twists are equivalent to the functors of internal
categories by which the source defines them, quadruples `(T₀, T₁, μ, ε)` of a functor `T₀` from the
objects to families of topological algebras, a functor `T₁` from the bordisms over `X` to families
of bimodules, and natural isomorphisms `μ` and `ε` for composites and identities:
`Supermanifold.EuclideanTwist.isEquivalence_oddInternalFunctor`.

Up to isomorphism the empty manifold is the only object over `S`, and it goes to the ground field;
so a bordism over `S` goes to a family of vector spaces over `S`, and a morphism of bordisms to the
pullback of its sections.  Disjoint unions, which are also the composites of bordisms, go to tensor
products, in which homogeneous sections that pass each other change the sign.

See more: stolz-teichner-supersymmetric-field-theories p.53
See more: stolz-teichner-supersymmetric-field-theories p.52
Convention: dimension `0|1` with super Euclidean geometry, where the empty manifold is the only object up to isomorphism; its algebra is the ground field, whose bimodules are vector spaces, in families `ModuleSheaf`; real vector spaces over real supermanifolds. -/
structure EuclideanTwist (I : ModelWithCorners ℝ E H) (X : Type u) [TopologicalSpace X]
    [ChartedSpace H X] [IsManifold I ∞ X] where
  /-- The family of vector spaces of a bordism. -/
  obj : ∀ {S : Supermanifold.{u}}, EuclideanBordism I X S → ModuleSheaf S
  /-- The pullback of sections along a morphism of bordisms. -/
  map : ∀ {S' S : Supermanifold.{u}} {f : Hom S' S} {B' : EuclideanBordism I X S'}
    {B : EuclideanBordism I X S}, EuclideanBordism.Hom f B' B → Cohomomorphism f (obj B) (obj B')
  isPullback_map : ∀ {S' S : Supermanifold.{u}} {f : Hom S' S} {B' : EuclideanBordism I X S'}
    {B : EuclideanBordism I X S} (h : EuclideanBordism.Hom f B' B), (map h).IsPullback
  map_id : ∀ {S : Supermanifold.{u}} {B : EuclideanBordism I X S}
    (h : EuclideanBordism.Hom (.id S) B B), h.map = .id _ → ∀ U x, (map h).app U x = x
  map_comp : ∀ {S'' S' S : Supermanifold.{u}} {g : Hom S'' S'} {f : Hom S' S}
    {B'' : EuclideanBordism I X S''} {B' : EuclideanBordism I X S'} {B : EuclideanBordism I X S}
    (h : EuclideanBordism.Hom f B' B) (h' : EuclideanBordism.Hom g B'' B') U x,
      (map (h.comp h')).app U x = (map h').app _ ((map h).app U x)
  map_flip : ∀ {S : Supermanifold.{u}} {B : EuclideanBordism I X S}
    (h : EuclideanBordism.Hom (parityHom S) B B), h.map = parityHom B.total → ∀ U x,
      (map h).app U x = (obj B).parity U x
  /-- The multiplication of sections by disjoint union. -/
  union : ∀ {S : Supermanifold.{u}} {B₁ B₂ B : EuclideanBordism I X S},
    EuclideanBordism.Union B₁ B₂ B → Bilinear (obj B₁) (obj B₂) (obj B)
  isTensor_union : ∀ {S : Supermanifold.{u}} {B₁ B₂ B : EuclideanBordism I X S}
    (w : EuclideanBordism.Union B₁ B₂ B), (union w).IsTensor
  union_comm : ∀ {S : Supermanifold.{u}} {B₁ B₂ B : EuclideanBordism I X S}
    (w : EuclideanBordism.Union B₁ B₂ B) (w' : EuclideanBordism.Union B₂ B₁ B),
    w.left = w'.right → w.right = w'.left → ∀ U x y p q, (obj B₁).HasDegree x p →
      (obj B₂).HasDegree y q → (union w).app U x y = (-1 : ℤ) ^ (p * q) • (union w').app U y x
  union_assoc : ∀ {S : Supermanifold.{u}} {B₁ B₂ B₃ B₁₂ B₂₃ B : EuclideanBordism I X S}
    (w₁₂ : EuclideanBordism.Union B₁ B₂ B₁₂) (w : EuclideanBordism.Union B₁₂ B₃ B)
    (w₂₃ : EuclideanBordism.Union B₂ B₃ B₂₃) (w' : EuclideanBordism.Union B₁ B₂₃ B),
    w.left.map.comp w₁₂.left.map = w'.left.map →
    w.left.map.comp w₁₂.right.map = w'.right.map.comp w₂₃.left.map →
    w.right.map = w'.right.map.comp w₂₃.right.map → ∀ U x y z,
      (union w).app U ((union w₁₂).app U x y) z = (union w').app U x ((union w₂₃).app U y z)
  map_union : ∀ {S' S : Supermanifold.{u}} {f : Hom S' S} {B₁' B₂' B' : EuclideanBordism I X S'}
    {B₁ B₂ B : EuclideanBordism I X S} (w' : EuclideanBordism.Union B₁' B₂' B')
    (w : EuclideanBordism.Union B₁ B₂ B) (h₁ : EuclideanBordism.Hom f B₁' B₁)
    (h₂ : EuclideanBordism.Hom f B₂' B₂) (h : EuclideanBordism.Hom f B' B),
    h.map.comp w'.left.map = w.left.map.comp h₁.map →
    h.map.comp w'.right.map = w.right.map.comp h₂.map → ∀ U x y,
      (map h).app U ((union w).app U x y) = (union w').app _ ((map h₁).app U x) ((map h₂).app U y)
  /-- The unit section on the empty bordism. -/
  one : ∀ {S : Supermanifold.{u}} (B : EuclideanBordism I X S), IsEmpty B.total.space →
    (obj B).sections ⊤
  isFreeOn_one : ∀ {S : Supermanifold.{u}} (B : EuclideanBordism I X S)
    (hB : IsEmpty B.total.space), (obj B).IsFreeOn (one B hB)
  map_one : ∀ {S' S : Supermanifold.{u}} {f : Hom S' S} {B' : EuclideanBordism I X S'}
    {B : EuclideanBordism I X S} (h : EuclideanBordism.Hom f B' B) (hB' : IsEmpty B'.total.space)
    (hB : IsEmpty B.total.space), (map h).app ⊤ (one B hB) = one B' hB'
  one_union : ∀ {S : Supermanifold.{u}} {B₀ B B' : EuclideanBordism I X S}
    (w : EuclideanBordism.Union B₀ B B') (hB : IsEmpty B₀.total.space)
    (h : EuclideanBordism.Hom (.id S) B B'), h.map = w.right.map → ∀ U x,
      (map h).app U ((union w).app U ((obj B₀).restrict le_top (one B₀ hB)) x) = x

/-- Twists `T^n` for all integers `n`. -/
def TwistPowers (I : ModelWithCorners ℝ E H) (X : Type u) [TopologicalSpace X]
    [ChartedSpace H X] [IsManifold I ∞ X] : Type _ :=
  ULift.{0} (ℤ → EuclideanTwist I X)

/-- The twist `T^n`. -/
def TwistPowers.power (T : TwistPowers I X) (n : ℤ) : EuclideanTwist I X :=
  T.down n

/-- The value of `T^n` on a morphism of bordisms. -/
def TwistPowers.map (T : TwistPowers I X) {S' S : Supermanifold.{u}} {f : Hom S' S}
    {B' : EuclideanBordism I X S'} {B : EuclideanBordism I X S} (h : EuclideanBordism.Hom f B' B)
    (n : ℤ) : Cohomomorphism f ((T.power n).obj B) ((T.power n).obj B') :=
  (T.power n).map h

instance : CoeFun (TwistPowers I X) fun T => ∀ {S' S : Supermanifold.{u}} {f : Hom S' S}
    {B' : EuclideanBordism I X S'} {B : EuclideanBordism I X S} (_ : EuclideanBordism.Hom f B' B)
    (n : ℤ), Cohomomorphism f ((T.power n).obj B) ((T.power n).obj B') where
  coe T := T.map

/-- The twists `T^n` in dimension `0|1`, for all integers `n`.  `T^n` sends a bordism over `S` to
the family of the sections of its line, in which a frame with `k` lines gives a section of the
parity of `n k`.  On a disjoint union the sections given by frames of the parts multiply to that of
the frame made up of them.

See more: stolz-teichner-supersymmetric-field-theories p.56
See more: stolz-teichner-supersymmetric-field-theories p.53
See more: stolz-teichner-supersymmetric-field-theories p.54
Convention: the twists `T^n` of p.56, among the general twists of p.53, which are `EuclideanTwist`; for `d|δ = 0|1` the page points to Hohnhold–Kreck–Stolz–Teichner for `T^1`. -/
def EuclideanBordism.twist : TwistPowers I X where
  down n :=
    { obj B := B.toOddFamily.twistSheaf n B.isProperMap
      map {_ _ _ B' B} h := h.toIsometry.twistMap B'.isProperMap B.isProperMap n h.existsUnique
      isPullback_map h := OddFamily.isPullback_twistMap _ _ h.existsUnique
      map_id h := OddFamily.twistMap_id _ h.existsUnique
      map_comp h h' := OddFamily.twistMap_comp _ _ _ h.existsUnique h'.existsUnique
        (h.comp h').existsUnique
      map_flip h := OddFamily.twistMap_parityHom _ h.existsUnique
      union w := OddFamily.twistMul _ _ _ n w.left w.right w.isUnion.1
      isTensor_union w := OddFamily.isTensor_of_isProduct _ _ _ w.isUnion.1 fun _ =>
        OddFamily.isProduct_twistMul _ _ _ _ _
      union_comm := by
        rintro S B₁ B₂ B ⟨_, _, h⟩ ⟨_, _, h'⟩ rfl rfl U x y p q hx hy
        exact OddFamily.twistMul_comm _ _ _ h.1 h'.1 hx hy
      union_assoc w₁₂ w w₂₃ w' e₁ e₂ e₃ _ := OddFamily.twistMul_assoc _ _ _ _ _ _ w₁₂.isUnion.1
        w.isUnion.1 w₂₃.isUnion.1 w'.isUnion.1 e₁ e₂ e₃
      map_union w' w h₁ h₂ h e₁ e₂ _ := OddFamily.twistMap_twistMul _ _ _ _ _ _ w'.isUnion.1
        w.isUnion.1 h₁.existsUnique h₂.existsUnique h.existsUnique e₁ e₂
      one B := B.toOddFamily.twistOne n B.isProperMap
      isFreeOn_one _ h := OddFamily.isFreeOn_of_coeff_eq_one _ (OddFamily.coeff_twistOne _ _ h)
      map_one h := OddFamily.twistMap_twistOne _ _ h.existsUnique
      one_union w hB h e _ := OddFamily.twistMap_twistMul_twistOne _ _ _ hB w.isUnion.1
        h.existsUnique e }

open EuclideanBordism (single singleFrame twist)

/-- The section of `T^n` on the connected family given by `P` with coefficient one in the standard
frame. -/
def EuclideanBordism.generator (n : ℤ) {S : Supermanifold.{u}} (P : OddPath I X S) :
    ((twist.power n).obj (single P)).sections ⊤ :=
  OddFamily.frameSection (single P).isProperMap _ (singleFrame P) rfl

open EuclideanBordism (generator)

/-- A map from the sections of `T^n` on a connected family to the functions is a function, the image
of the section with coefficient one. -/
instance {S : Supermanifold.{u}} {P : OddPath I X S} {n : ℤ} :
    CoeOut (((twist.power n).obj (single P)).sections ⊤ → S.functions ⊤) (S.functions ⊤) where
  coe v := v (generator n P)

/-- A map between the sections of `T^n` on connected families is a function, the coefficient of the
image of the section with coefficient one. -/
instance {S T : Supermanifold.{u}} {f : Hom T S} {P : OddPath I X S} {Q : OddPath I X T} {n : ℤ} :
    CoeOut (Cohomomorphism f ((twist.power n).obj (single P)) ((twist.power n).obj (single Q)))
      (T.functions ⊤) where
  coe φ := ((single Q).twistEquiv _ (single Q).isProperMap ⊤ (φ.app ⊤ (generator n P))).coeff
    (singleFrame Q)

/-- A supersymmetric `0|1`-dimensional Euclidean field theory of degree `n` over `X`: a symmetric
monoidal natural transformation, over the site of supermanifolds, from the constant twist to the
twist `T^n` on the Euclidean bordism category over `X`.  Field theories are equivalent to these
transformations as the source defines them, pairs of a functor that gives the empty manifold over
`S` a bimodule `m(S)` and a natural map `T^n(B) ⊗ m(S) → m(S) ⊗ T⁰(B)` for the bordisms `B` over
`S`: `Supermanifold.EuclideanFieldTheory.isEquivalence_oddFieldTheory`.

A field theory gives the empty manifold over `S`, up to isomorphism the only object, a family of
vector spaces over `S`, free on a unit, and lets the sections of `T^n` on the bordisms over `S` act
on it.  Disjoint unions, which are the composites of bordisms, act by composition.

See more: stolz-teichner-supersymmetric-field-theories p.53
See more: stolz-teichner-supersymmetric-field-theories p.54
See more: stolz-teichner-supersymmetric-field-theories p.55
See more: stolz-teichner-supersymmetric-field-theories p.56
See more: stolz-teichner-supersymmetric-field-theories p.10
Convention: the case `d|δ = 0|1`, where the empty manifold is the only object up to isomorphism, so the data of p.54 are its module `space` and the actions `act` of the bordisms; the twist is that of the Remark on p.56; real vector spaces. -/
structure EuclideanFieldTheory (n : ℤ) (I : ModelWithCorners ℝ E H) (X : Type u)
    [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] where
  /-- The family of vector spaces of the empty manifold over `S`. -/
  space : ∀ S : Supermanifold.{u}, ModuleSheaf S
  /-- The pullback of sections along a map of supermanifolds. -/
  map : ∀ {S' S : Supermanifold.{u}} (f : Hom S' S), Cohomomorphism f (space S) (space S')
  map_id : ∀ {S : Supermanifold.{u}} U x, (map (.id S)).app U x = x
  map_comp : ∀ {S'' S' S : Supermanifold.{u}} (f : Hom S' S) (g : Hom S'' S') U x,
    (map (f.comp g)).app U x = (map g).app _ ((map f).app U x)
  map_flip : ∀ {S : Supermanifold.{u}} U x, (map (parityHom S)).app U x = (space S).parity U x
  /-- The action of the sections of the twist on a bordism. -/
  act : ∀ {S : Supermanifold.{u}} (B : EuclideanBordism I X S),
    Bilinear ((twist.power n).obj B) (space S) (space S)
  map_act : ∀ {S' S : Supermanifold.{u}} {f : Hom S' S} {B' : EuclideanBordism I X S'}
    {B : EuclideanBordism I X S} (h : EuclideanBordism.Hom f B' B) U x e,
      (map f).app U ((act B).app U x e) =
        (act B').app _ (((twist.power n).map h).app U x) ((map f).app U e)
  union_act : ∀ {S : Supermanifold.{u}} {B₁ B₂ B : EuclideanBordism I X S}
    (w : EuclideanBordism.Union B₁ B₂ B) U x y e,
      (act B).app U (((twist.power n).union w).app U x y) e = (act B₁).app U x ((act B₂).app U y e)
  one_act : ∀ {S : Supermanifold.{u}} (B : EuclideanBordism I X S) (hB : IsEmpty B.total.space) U e,
    (act B).app U (((twist.power n).obj B).restrict le_top ((twist.power n).one B hB)) e = e
  /-- The unit. -/
  unit : ∀ S : Supermanifold.{u}, (space S).sections ⊤
  isFreeOn_unit : ∀ S : Supermanifold.{u}, (space S).IsFreeOn (unit S)
  map_unit : ∀ {S' S : Supermanifold.{u}} (f : Hom S' S), (map f).app ⊤ (unit S) = unit S'

namespace EuclideanFieldTheory

variable {n : ℤ}

/-- The value of a theory on a bordism: the functions by which the sections of the twist multiply
the unit. -/
def value (Φ : EuclideanFieldTheory n I X) {S : Supermanifold.{u}} (B : EuclideanBordism I X S)
    (x : ((twist.power n).obj B).sections ⊤) : S.functions ⊤ :=
  (Φ.isFreeOn_unit S).coordinate.app ⊤ ((Φ.act B).app ⊤ x (Φ.unit S))

/-- The value of a theory on the connected family given by `P`: a function on the parameters, by
which the section of the twist with coefficient one in the standard frame multiplies the unit. -/
def onPath (Φ : EuclideanFieldTheory n I X) {S : Supermanifold.{u}} (P : OddPath I X S) :
    S.functions ⊤ :=
  Φ.value (single P)

/-- An isomorphism of field theories: a symmetric monoidal natural isomorphism.  Its component at
the object over `S`, the empty manifold, is a linear map between the families over `S`.  The
components respect the units and the pullbacks and commute with the actions of the twist.

See more: stolz-teichner-supersymmetric-field-theories p.53
See more: stolz-teichner-supersymmetric-field-theories p.10
Convention: as both families are free on their units, a component is invertible. -/
@[ext]
structure Hom (Φ Ψ : EuclideanFieldTheory n I X) where
  /-- The component at the empty manifold over `S`. -/
  app : ∀ S : Supermanifold.{u}, Operator (Φ.space S) (Ψ.space S)
  app_unit : ∀ S : Supermanifold.{u}, (app S).app ⊤ (Φ.unit S) = Ψ.unit S
  app_map : ∀ {S' S : Supermanifold.{u}} (f : Supermanifold.Hom S' S) U x,
    (app S').app _ ((Φ.map f).app U x) = (Ψ.map f).app U ((app S).app U x)
  app_act : ∀ {S : Supermanifold.{u}} (B : EuclideanBordism I X S) U x e,
    (app S).app U ((Φ.act B).app U x e) = (Ψ.act B).app U x ((app S).app U e)

instance : Category (EuclideanFieldTheory n I X) where
  Hom := Hom
  id Φ := ⟨fun S => .id (Φ.space S), fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  comp f g :=
    { app := fun S => (g.app S).comp (f.app S)
      app_unit := fun S => (congrArg _ (f.app_unit S)).trans (g.app_unit S)
      app_map := fun h U x => (congrArg _ (f.app_map h U x)).trans (g.app_map h U _)
      app_act := fun B U x e => (congrArg _ (f.app_act B U x e)).trans (g.app_act B U x _) }

/-- The pullback along a smooth map as a functor between the groupoids of field theories: a
morphism keeps its components. -/
def pullbackFunctor (g : C^∞⟮J, Y; I, X⟯) :
    EuclideanFieldTheory n I X ⥤ EuclideanFieldTheory n J Y where
  obj Φ :=
    { Φ with
      act B := Φ.act (B.push g)
      map_act {_ _ _ B' B} h := Φ.map_act (B' := B'.push g) (B := B.push g)
        ⟨h.toIsometry, h.existsUnique, h.push_toTarget g⟩
      union_act w := Φ.union_act (w.push g)
      one_act B := Φ.one_act (B.push g) }
  map f := { f with app_act := fun B => f.app_act (B.push g) }

/-- The pullback of a field theory along a smooth map of manifolds, by composing the maps of the
bordisms with it: the value on objects of the functor `pullbackFunctor`.

See more: stolz-teichner-supersymmetric-field-theories p.10
Convention: the source’s functor `f^*` on objects, namely that of `pullbackFunctor`, which keeps the components of morphisms. -/
def pullback (Φ : EuclideanFieldTheory n I X) (g : C^∞⟮J, Y; I, X⟯) :
    EuclideanFieldTheory n J Y :=
  (pullbackFunctor g).obj Φ

end EuclideanFieldTheory

end Supermanifold
