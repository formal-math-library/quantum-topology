/-
Braided G-crossed extensions with a given associated lift.
-/
import Canon.Lemmas.FurtherTheory.CrossedTwist.Extension
import Canon.Lemmas.GroupCohomology.TrivialUnitsThree
import Canon.TensorCat.Picard.CrossedExtension
import Canon.TensorCat.Picard.LiftRealisation

/-!
# Braided G-crossed extensions with associated lift `L`

* `TensorCat.LiftedExtension L`: a braided `G`-crossed extension of `C` whose action, restricted
  to `C`, is identified with the monoidal functor `L : G → Aut^br(C)`.
* `TensorCat.LiftedExtension.IsEquivalent`: equivalences fixing `C` and inducing the identity
  on `L`.
* `TensorCat.BraidedGCrossed.translationTensorScalar`, `translationCompScalar`: the scalars by
  which a twist of the associativity constraint changes the translations.
* `TensorCat.BraidedGCrossedExtension.cocycleTwist E ω hω`: a braided `G`-crossed extension with
  its associativity constraint multiplied by the normalised cocycle `ω`.
* `TensorCat.LiftedExtension.TwistEquiv ω E E'`: an equivalence of braided `G`-crossed categories
  from `E` with its associativity constraint multiplied by `ω` to `E'`.
* `TensorCat.LiftedExtension.cocycleTwist E ω hω`: the extension `E` with its associativity
  constraint multiplied by the normalised cocycle `ω`.
* `TensorCat.LiftedExtension.IsTwist x E E'`: `E'` is equivalent to the twist of `E` by a
  cocycle in the class `x ∈ H³(G, k^×)`.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open trivialUnitsModule FurtherTheory

universe w v u t

variable {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k} [BraidedCategory C.carrier]
  {G : Type t} [Group G]

namespace BraidedGCrossed

/-- When the associativity constraint on degrees `a`, `b`, `c` is multiplied by `ω a b c` and the
crossed braiding is kept, the tensor structure of the translation by `g` at degrees `h`, `l` is
multiplied by this scalar. -/
def translationTensorScalar (ω : G → G → G → kˣ) (g h l : G) : kˣ :=
  ω g h l * ω (g * h * g⁻¹) (g * l * g⁻¹) g * (ω (g * h * g⁻¹) g l)⁻¹

/-- When the associativity constraint on degrees `a`, `b`, `c` is multiplied by `ω a b c` and the
crossed braiding is kept, the isomorphism from the translation by `g * h` to the composite of
those by `g` and `h`, the inverse of `γ g h`, is multiplied at degree `l` by this scalar. -/
def translationCompScalar (ω : G → G → G → kˣ) (g h l : G) : kˣ :=
  ω g h l * ω (g * (h * l * h⁻¹) * g⁻¹) g h * (ω g (h * l * h⁻¹) h)⁻¹

end BraidedGCrossed

namespace BraidedGCrossedExtension

open Classical in
/-- The **twist `E^ω` of a braided `G`-crossed extension** by a normalised cocycle `ω`: the same
graded category, translation functors, crossed braiding and identification with `C`; the
associativity constraint on degrees `g`, `h`, `l` is multiplied by `ω g h l`, and, as the hexagons
then require, the tensor structure of the translation by `g` and the inverse of the composition
of two translations by `translationTensorScalar` and `translationCompScalar`.

See more: bbcw-symmetry-fractionalization-defects p.164
See more: egno-tensor-categories p.283
See more: bbcw-symmetry-fractionalization-defects p.119
Convention: `ω` is normalised, so the unit constraints and the trivial component with its tensor structure and action stay; the crossed braiding is kept, which forces the scalars on the translations. -/
def cocycleTwist (E : BraidedGCrossedExtension k G C.carrier) (ω : G → G → G → kˣ)
    (hω : groupCohomology.IsNormalizedMulCocycle₃ ω) : BraidedGCrossedExtension k G C.carrier :=
  CrossedTwist.twistExtension E hω

end BraidedGCrossedExtension

/-- A braided `G`-crossed extension of `C` whose associated lift is identified with the monoidal
functor `L : G → Aut^br(C)`: monoidal isomorphisms between `T_g` restricted to `C` and `L_g`,
carrying the composition isomorphisms of the action to the tensorators of `L`.

Convention: non-degeneracy of the G-braiding, unitary or modular C and finite G are not asked: a faithfully graded braided G-crossed fusion category (EGNO 8.24) with trivial component C; C may be any braided finite tensor category and G any group, but only a fusion category C and a finite group G have an extension; for nondegenerate fusion C and finite G non-degeneracy follows.

See more: bbcw-symmetry-fractionalization-defects p.163
See more: egno-tensor-categories p.271
See more: bbcw-symmetry-fractionalization-defects p.165 -/
structure LiftedExtension
    (L : MonoidalFunctor (Discrete G) (BraidedAutGroupoid k C.carrier)) where
  /-- The extension. -/
  extension : BraidedGCrossedExtension k G C.carrier
  /-- The action on the trivial component is `L`. -/
  liftIso (g : G) :
    extension.emb ⋙ extension.total.crossed.translateComponent g ≅
      autFunctor L g ⋙ extension.emb
  /-- These isomorphisms are monoidal. -/
  liftIso_monoidal (g : G) : NatTrans.IsMonoidal (liftIso g).hom
  /-- They carry the composition isomorphisms of the action to the tensorators of `L`. -/
  liftIso_γ (g h : G) (b : C.carrier) :
    (extension.total.crossed.action.γ g h).hom.app (extension.emb.obj b).obj ≫
        ((liftIso (g * h)).hom.app b).hom =
      (extension.total.crossed.action.F g).map ((liftIso h).hom.app b).hom ≫
        ((liftIso g).hom.app ((autFunctor L h).obj b)).hom ≫
          (extension.emb.map (autTensorator L (rfl : g * h = g * h) b)).hom

namespace LiftedExtension

variable {L : MonoidalFunctor (Discrete G) (BraidedAutGroupoid k C.carrier)}

/-- The functor from `C` into the extension. -/
abbrev incl (E : LiftedExtension L) : C.carrier ⥤ E.extension.total.carrier :=
  E.extension.emb ⋙ (E.extension.total.crossed.grading.component 1).ι

/-- Two extensions with lift `L` are equivalent when an equivalence of braided `G`-crossed
categories carries one identification of `C` to the other, up to a monoidal natural isomorphism
that carries the one identification of the lift with `L` to the other.

See more: bbcw-symmetry-fractionalization-defects p.163 -/
def IsEquivalent (E E' : LiftedExtension L) : Prop :=
  ∃ F : BraidedGCrossed.Hom E.extension.total.crossed E'.extension.total.crossed,
    F.functor.IsEquivalence ∧
      ∃ θ : E.incl ⋙ F.functor ≅ E'.incl, NatTrans.IsMonoidal θ.hom ∧
        ∀ (g : G) (b : C.carrier),
          F.functor.map ((E.liftIso g).hom.app b).hom ≫ θ.hom.app ((autFunctor L g).obj b) =
            (F.η g).hom.app (E.incl.obj b) ≫
              (E'.extension.total.crossed.action.F g).map (θ.hom.app b) ≫
                ((E'.liftIso g).hom.app b).hom

/-- An equivalence of braided `G`-crossed categories to `E'` from the category `E` twisted by
`ω`, fixing `C` and inducing the identity on `L`. The twisted category has the crossed braiding
of `E`, its associativity constraint on degrees `g`, `h`, `l` is multiplied by `ω (g, h, l)`, and
the unit constraints, the tensor structures of the translations and their composition
isomorphisms are multiplied accordingly. The equivalence is a linear equivalence preserving
degrees, monoidal for these constraints, with isomorphisms of its composites with the translations
that are monoidal, compatible with the compositions and carry the braiding to the braiding.

Convention: `ω` may be any function, more than the source's normalised cocycle (an equivalence forces a cocycle); for a normalised one, as `IsTwist` asks, the twisted category's lift is `E`'s without a further scalar, and such an equivalence exists iff `cocycleTwist E ω` is equivalent to `E'`.

See more: egno-tensor-categories p.283 -/
structure TwistEquiv (ω : G → G → G → kˣ) (E E' : LiftedExtension L) where
  /-- The functor. -/
  functor : E.extension.total.carrier ⥤ E'.extension.total.carrier
  /-- It is linear and an equivalence. -/
  isLinearEquivalence :
    (∃ _ : functor.Additive, functor.Linear k) ∧ functor.IsEquivalence
  /-- It preserves degrees. -/
  map_component (g : G) (X : E.extension.total.carrier)
    (hX : E.extension.total.crossed.grading.component g X) :
    E'.extension.total.crossed.grading.component g (functor.obj X)
  /-- The tensorator. -/
  tensorIso (X Y : E.extension.total.carrier) :
    functor.obj X ⊗ functor.obj Y ≅ functor.obj (X ⊗ Y)
  /-- It is natural. -/
  tensorIso_naturality {X X' Y Y' : E.extension.total.carrier} (f : X ⟶ X') (f' : Y ⟶ Y') :
    (functor.map f ⊗ₘ functor.map f') ≫ (tensorIso X' Y').hom =
      (tensorIso X Y).hom ≫ functor.map (f ⊗ₘ f')
  /-- It is coherent for the multiplied associativity constraint. -/
  tensorIso_assoc {g h l : G} {X Y Z : E.extension.total.carrier} :
    E.extension.total.crossed.grading.component g X →
      E.extension.total.crossed.grading.component h Y →
        E.extension.total.crossed.grading.component l Z →
          (tensorIso X Y).hom ▷ functor.obj Z ≫ (tensorIso (X ⊗ Y) Z).hom ≫
              functor.map ((ω g h l : k) • (α_ X Y Z).hom) =
            (α_ (functor.obj X) (functor.obj Y) (functor.obj Z)).hom ≫
              functor.obj X ◁ (tensorIso Y Z).hom ≫ (tensorIso X (Y ⊗ Z)).hom
  /-- The isomorphism between the two ways of translating along the functor. -/
  η (g : G) : E.extension.total.crossed.action.F g ⋙ functor ≅
    functor ⋙ E'.extension.total.crossed.action.F g
  /-- It carries the crossed braiding to the crossed braiding. -/
  map_braiding (g : G) (X : E.extension.total.carrier)
    (hX : E.extension.total.crossed.grading.component g X) (Y : E.extension.total.carrier) :
    functor.map (E.extension.total.crossed.braiding g X hX Y).hom ≫
        (tensorIso ((E.extension.total.crossed.action.F g).obj Y) X).inv ≫
          (η g).hom.app Y ▷ functor.obj X =
      (tensorIso X Y).inv ≫
        (E'.extension.total.crossed.braiding g (functor.obj X) (map_component g X hX)
          (functor.obj Y)).hom
  /-- It is monoidal for the twisted tensor structures of the translations. -/
  η_monoidal (g h l : G) (Y Z : E.extension.total.carrier)
      (hY : E.extension.total.crossed.grading.component h Y)
      (hZ : E.extension.total.crossed.grading.component l Z) :
    (BraidedGCrossed.translationTensorScalar ω g h l : k) •
        ((tensorIso ((E.extension.total.crossed.action.F g).obj Y)
              ((E.extension.total.crossed.action.F g).obj Z)).hom ≫
          functor.map (μ (E.extension.total.crossed.action.F g) Y Z) ≫ (η g).hom.app (Y ⊗ Z)) =
      ((η g).hom.app Y ⊗ₘ (η g).hom.app Z) ≫
        μ (E'.extension.total.crossed.action.F g) (functor.obj Y) (functor.obj Z) ≫
          (E'.extension.total.crossed.action.F g).map (tensorIso Y Z).hom
  /-- It is compatible with the twisted composition isomorphisms of the translations. -/
  η_comp (g h l : G) (Y : E.extension.total.carrier)
      (hY : E.extension.total.crossed.grading.component l Y) :
    (BraidedGCrossed.translationCompScalar ω g h l : k) •
        ((η g).hom.app ((E.extension.total.crossed.action.F h).obj Y) ≫
          (E'.extension.total.crossed.action.F g).map ((η h).hom.app Y) ≫
            (E'.extension.total.crossed.action.γ g h).hom.app (functor.obj Y)) =
      functor.map ((E.extension.total.crossed.action.γ g h).hom.app Y) ≫ (η (g * h)).hom.app Y
  /-- The compatibility with the identifications with `C`. -/
  inclIso : E.incl ⋙ functor ≅ E'.incl
  /-- It respects the tensor products. -/
  inclIso_tensor (b b' : C.carrier) :
    (tensorIso (E.incl.obj b) (E.incl.obj b')).hom ≫
        functor.map (Functor.LaxMonoidal.μ E.incl b b') ≫ inclIso.hom.app (b ⊗ b') =
      (inclIso.hom.app b ⊗ₘ inclIso.hom.app b') ≫ Functor.LaxMonoidal.μ E'.incl b b'
  /-- The unit it takes from `C` obeys the twisted left unit law. -/
  tensorIso_unit_left {g : G} {X : E.extension.total.carrier} :
    E.extension.total.crossed.grading.component g X →
      (ε E'.incl ≫ inclIso.inv.app (𝟙_ C.carrier) ≫
            functor.map (Functor.OplaxMonoidal.η E.incl)) ▷ functor.obj X ≫
          (tensorIso (𝟙_ _) X).hom ≫ functor.map (λ_ X).hom =
        (ω 1 1 g : k) • (λ_ (functor.obj X)).hom
  /-- The unit it takes from `C` obeys the twisted right unit law. -/
  tensorIso_unit_right {g : G} {X : E.extension.total.carrier} :
    E.extension.total.crossed.grading.component g X →
      (ω g 1 1 : k) • (functor.obj X ◁ (ε E'.incl ≫ inclIso.inv.app (𝟙_ C.carrier) ≫
            functor.map (Functor.OplaxMonoidal.η E.incl)) ≫
          (tensorIso X (𝟙_ _)).hom ≫ functor.map (ρ_ X).hom) =
        (ρ_ (functor.obj X)).hom
  /-- It induces the identity on `L`. -/
  inclIso_lift (g : G) (b : C.carrier) :
    functor.map ((E.liftIso g).hom.app b).hom ≫ inclIso.hom.app ((autFunctor L g).obj b) =
      (η g).hom.app (E.incl.obj b) ≫
        (E'.extension.total.crossed.action.F g).map (inclIso.hom.app b) ≫
          ((E'.liftIso g).hom.app b).hom

open Classical in
/-- The **twist `E^ω` of an extension with lift `L`** by a normalised cocycle `ω`: the twist
`BraidedGCrossedExtension.cocycleTwist` of the extension, with the same identification of the
action on `C` with `L`.

See more: bbcw-symmetry-fractionalization-defects p.164
See more: egno-tensor-categories p.283
See more: bbcw-symmetry-fractionalization-defects p.119
Convention: `ω` is normalised, so unit constraints and the trivial component with its tensor structure, action and lift stay; the crossed braiding is kept, which forces the scalars on the translations. -/
def cocycleTwist (E : LiftedExtension L) (ω : G → G → G → kˣ)
    (hω : groupCohomology.IsNormalizedMulCocycle₃ ω) : LiftedExtension L where
  extension := E.extension.cocycleTwist ω hω
  liftIso := E.liftIso
  liftIso_monoidal g := by
    have := IsMultitensor.monoidalPreadditiveB (k := k) (C := E.extension.total.carrier)
    have := IsMultitensor.monoidalLinear (k := k) (C := E.extension.total.carrier)
    constructor
    · exact (E.liftIso_monoidal g).unit
    · intro b b'
      refine ObjectProperty.hom_ext _ ?_
      refine Eq.trans ?_ (congrArg InducedCategory.Hom.hom ((E.liftIso_monoidal g).tensor b b'))
      exact congrArg (fun f => (f ≫ (E.extension.total.crossed.action.F g).map
          (μ E.extension.emb b b').hom) ≫ ((E.liftIso g).hom.app (b ⊗ b')).hom)
        (CrossedTwist.tensorIso_of_component_one E.extension.total.crossed hω g
          (E.extension.emb.obj b).property (E.extension.emb.obj b').property)
  liftIso_γ g h b := by
    have := IsMultitensor.monoidalPreadditiveB (k := k) (C := E.extension.total.carrier)
    have := IsMultitensor.monoidalLinear (k := k) (C := E.extension.total.carrier)
    exact (congrArg (· ≫ ((E.liftIso (g * h)).hom.app b).hom)
      (CrossedTwist.compositionIso_of_component_one E.extension.total.crossed hω g h
        (E.extension.emb.obj b).property)).trans (E.liftIso_γ g h b)

/-- The **twist of an extension with lift `L`** by a class `x ∈ H³(G, k^×)`, trivial action: for
some normalised cocycle `ω` in the class `x`, an equivalence of braided `G`-crossed categories,
fixing `C` and inducing the identity on `L`, carries the twist `E^ω` to `E'`.

See more: bbcw-symmetry-fractionalization-defects p.163
See more: bbcw-symmetry-fractionalization-defects p.119
Convention: the cocycle is normalised, so the trivial component keeps its tensor structure. The twisted category `cocycleTwist E ω` keeps the crossed braiding; its translations' tensor structures `μ` and inverse compositions `γ⁻¹` are then `E`'s times `translationTensorScalar` and `translationCompScalar`. -/
def IsTwist {G : Type (max w t)} [Group G]
    {L : MonoidalFunctor (Discrete G) (BraidedAutGroupoid k C.carrier)}
    (x : groupCohomology (trivialUnitsModule.{w, t} k G) 3) (E E' : LiftedExtension L) : Prop :=
  ∃ z : groupCohomology.cocycles (trivialUnitsModule.{w, t} k G) 3,
    groupCohomology.π (trivialUnitsModule.{w, t} k G) 3 z = x ∧
      ∃ hz : groupCohomology.IsNormalizedMulCocycle₃ (cocycleValue z),
        (E.cocycleTwist (cocycleValue z) hz).IsEquivalent E'

end LiftedExtension

end TensorCat

end
