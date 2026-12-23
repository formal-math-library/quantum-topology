/-
Graded extensions that realise a lift to the Brauer–Picard categorical group.
-/
import Canon.CategoryTheory.Monoidal.CategoricalGroup.Basic
import Canon.GroupCohomology.Cocycle3
import Canon.Lemmas.FurtherTheory.TensorCat.RealisationUnit
import Canon.Lemmas.TensorCat.GradedExtension.Invertible
import Canon.TensorCat.GradedExtension
import Canon.TensorCat.GradedExtension.UnitsModule
import Canon.TensorCat.Picard.BrauerPicard
import Canon.TensorCat.Picard.BrauerPicardGroup
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic

/-!
# Realisations of a lift

Let `S` present the categorical group `BrPic(C)` on a monoidal category `P`, and let `T` be a
monoidal functor from a group `G` to `P`.

* `TensorCat.GradedExtension.Realisation S T E`: the extension `E` realises `T`; it carries
  equivalences of the bimodule categories `T g` with the components `E_g` that turn the tensorators
  of `T` into the tensor product of `E`.
* `TensorCat.RealisedExtension S T`: extensions with a realisation of `T`.
* `TensorCat.RealisedExtension.IsTwist x R R'`: `R'` is `R` with the associativity constraint
  multiplied by a cocycle in the class `x ∈ H³(G, k^×)`.
* `TensorCat.RealisationClass S T`: realised extensions up to equivalence.
* `FurtherTheory.GradedExtension.classifyingHom E`: the homomorphism `g ↦ [E_g]` from `G` to
  `BrPic(C)`, which every lift realised by `E` induces on classes.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v₁ u₁

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type w} [Group G]
variable {P : Type u₁} [Category.{v₁} P] [MonoidalCategory P]

open FurtherTheory.GradedExtension in
/-- A **realisation** of the monoidal functor `T : G → BrPic(C)`, given in the presentation `S`, by
the extension `E`: an isomorphism of monoidal functors between `T` and the lift of `E`, which is
`g ↦ E_g` with the equivalences `E_g ⊠_C E_h → E_{gh}` of the tensor product and `ι : C → E_1`.  For
each `g` it has a bimodule functor from `T g` into `E` that is fully faithful with essential image
the component `E_g`; for `g`, `h` it has isomorphisms between the value of the tensorator of `T` on
`m ⊠ n` and `m ⊗ n`, natural and compatible with the balancing and the two outer actions; and it
carries the unit of `T` to `ι`.  In particular `T` induces on classes the homomorphism
`FurtherTheory.GradedExtension.classifyingHom E`.

Convention: the isomorphisms between tensorators and tensor products are not part of the data and need no coherence, as morphisms of the categorical group are classes of equivalences up to isomorphism; compatibility with the units is proved from the rest, every object being invertible.

See more: egno-tensor-categories p.282 -/
structure GradedExtension.Realisation (S : BrauerPicardPresentation k C P)
    (T : MonoidalFunctor (Discrete G) P) (E : GradedExtension C G) where
  /-- The equivalence of `T g` with the component of degree `g`. -/
  comp (g : G) : (brauerPicardClass k C).toBimod (S.obj (T.obj ⟨g⟩)) ⟶ E.toBimod
  /-- It is fully faithful. -/
  comp_full (g : G) : (comp g).toFunctor.Full
  /-- It is fully faithful. -/
  comp_faithful (g : G) : (comp g).toFunctor.Faithful
  /-- Its essential image is the component. -/
  comp_essImage (g : G) (x : E.total.carrier) :
    E.grading.component g x ↔ (comp g).toFunctor.essImage x
  /-- The tensorators of `T` are the tensor product. -/
  exists_tensor (g h : G) :
    letI M := (brauerPicardClass k C).toBimod (S.obj (T.obj ⟨g⟩))
    letI N := (brauerPicardClass k C).toBimod (S.obj (T.obj ⟨h⟩))
    letI c := S.tensor (T.obj ⟨g⟩) (T.obj ⟨h⟩)
    letI K := S.map (Functor.Monoidal.μIso T.toFunctor ⟨g⟩ ⟨h⟩).hom ≫ comp (g * h)
    letI : MonoidalCategory E.toBimod.carrier := E.total.monoidal
    ∃ e : ∀ (m : M.carrier) (n : N.carrier),
        K.toFunctor.obj ((c.functor.functor.obj m).obj n) ≅
          (comp g).toFunctor.obj m ⊗ (comp h).toFunctor.obj n,
      (∀ {m m' : M.carrier} {n n' : N.carrier} (f : m ⟶ m') (f' : n ⟶ n'),
        K.toFunctor.map ((c.functor.functor.map f).app n ≫ (c.functor.functor.obj m').map f') ≫
            (e m' n').hom =
          (e m n).hom ≫ ((comp g).toFunctor.map f ⊗ₘ (comp h).toFunctor.map f')) ∧
      (∀ (m : M.carrier) (β : C.carrier) (n : N.carrier),
        K.toFunctor.map (c.functor.balancing m β n).hom ≫ (e m (β ⊙ₗ n)).hom ≫
            (comp g).toFunctor.obj m ◁ δₗ (comp h).toFunctor β n =
          (e (m ⊙ᵣ β) n).hom ≫ δᵣ (comp g).toFunctor m β ▷ (comp h).toFunctor.obj n ≫
            (α_ ((comp g).toFunctor.obj m) (E.incl.obj β : E.toBimod.carrier)
              ((comp h).toFunctor.obj n)).hom) ∧
      (∀ (a : C.carrier) (m : M.carrier) (n : N.carrier),
        K.toFunctor.map (δₗ (c.functor.functor.flip.obj n) a m) ≫
            δₗ K.toFunctor a ((c.functor.functor.obj m).obj n) ≫
              (E.incl.obj a : E.toBimod.carrier) ◁ (e m n).hom =
          (e (a ⊙ₗ m) n).hom ≫ δₗ (comp g).toFunctor a m ▷ (comp h).toFunctor.obj n ≫
            (α_ (E.incl.obj a : E.toBimod.carrier) ((comp g).toFunctor.obj m)
              ((comp h).toFunctor.obj n)).hom) ∧
      ∀ (m : M.carrier) (n : N.carrier) (d : C.carrier),
        K.toFunctor.map (δᵣ (c.functor.functor.obj m) n d) ≫
            δᵣ K.toFunctor ((c.functor.functor.obj m).obj n) d ≫
              (e m n).hom ▷ (E.incl.obj d : E.toBimod.carrier) =
          (e m (n ⊙ᵣ d)).hom ≫ (comp g).toFunctor.obj m ◁ δᵣ (comp h).toFunctor n d ≫
            (α_ ((comp g).toFunctor.obj m) ((comp h).toFunctor.obj n)
              (E.incl.obj d : E.toBimod.carrier)).inv
  /-- The unit of `T` is the identification of `C` with the trivial component, by the equivalence
  of the unit object with `C` that carries the unitor to the multiplication. -/
  exists_unit :
    ∃ U, IsUnitEquivalence S U ∧
      Nonempty
        (S.map (Functor.Monoidal.εIso T.toFunctor).hom ≫ comp 1 ≅ U ≫ E.inclBimoduleFunctor) :=
    exists_unit_of_comparison comp (comp_full 1) (comp_faithful 1) (comp_essImage 1)
      (nonempty_comparison_of_exists (exists_tensor 1 1))

/-- A `G`-extension of `C` together with an identification of its lift with `T`: the fixed lift
is part of the setting, and it determines the classifying homomorphism of the extension.

See more: egno-tensor-categories p.282 -/
structure RealisedExtension (S : BrauerPicardPresentation k C P)
    (T : MonoidalFunctor (Discrete G) P) where
  /-- The extension. -/
  extension : GradedExtension C G
  /-- The identification of its lift with `T`. -/
  realisation : extension.Realisation S T

variable {S : BrauerPicardPresentation k C P} {T : MonoidalFunctor (Discrete G) P}

/-- A graded equivalence from the extension of `R`, its associativity constraint multiplied by
`ω (g, h, l)` on objects of degrees `g`, `h`, `l`, to the extension of `R'`: `ω` is a normalised
`3`-cocycle and there is a linear equivalence `F` that preserves degrees, with
`F x ⊗ F y ≅ F (x ⊗ y)` coherent for the multiplied constraint and `𝟙 ≅ F 𝟙` coherent for the
unitors, so a monoidal equivalence from the multiplied category, compatible up to isomorphism
with the identifications with `C` and with `T`.

Convention: `ω` sits on the associator of the source; the unitors are unchanged, so `ω` is taken normalised. An identification with `T` consists of classes of equivalences, so compatibility with it is an isomorphism of bimodule functors on each component, without comparing tensorators. -/
structure RealisedExtension.TwistEquiv (ω : G → G → G → kˣ) (R R' : RealisedExtension S T) where
  /-- The functor. -/
  functor : R.extension.total.carrier ⥤ R'.extension.total.carrier
  /-- It is linear and right exact. -/
  isRightExactLinear : IsRightExactLinear k functor
  /-- It is an equivalence. -/
  isEquivalence : functor.IsEquivalence
  /-- It preserves degrees. -/
  map_component (g : G) (x : R.extension.total.carrier) :
    R.extension.grading.component g x → R'.extension.grading.component g (functor.obj x)
  /-- The tensorator. -/
  tensorIso (x y : R.extension.total.carrier) :
    functor.obj x ⊗ functor.obj y ≅ functor.obj (x ⊗ y)
  /-- It is natural. -/
  tensorIso_naturality {x x' y y' : R.extension.total.carrier} (f : x ⟶ x') (f' : y ⟶ y') :
    (functor.map f ⊗ₘ functor.map f') ≫ (tensorIso x' y').hom =
      (tensorIso x y).hom ≫ functor.map (f ⊗ₘ f')
  /-- It is coherent for the multiplied associativity constraint. -/
  tensorIso_assoc {g h l : G} {x y z : R.extension.total.carrier} :
    R.extension.grading.component g x → R.extension.grading.component h y →
      R.extension.grading.component l z →
        (tensorIso x y).hom ▷ functor.obj z ≫ (tensorIso (x ⊗ y) z).hom ≫
            functor.map ((ω g h l : k) • (α_ x y z).hom) =
          (α_ (functor.obj x) (functor.obj y) (functor.obj z)).hom ≫
            functor.obj x ◁ (tensorIso y z).hom ≫ (tensorIso x (y ⊗ z)).hom
  /-- It carries the unit to the unit, coherently with the tensorator and the unitors. -/
  exists_unitIso :
    ∃ u : 𝟙_ R'.extension.total.carrier ≅ functor.obj (𝟙_ R.extension.total.carrier),
      ∀ x : R.extension.total.carrier,
        (u.hom ▷ functor.obj x ≫ (tensorIso (𝟙_ R.extension.total.carrier) x).hom ≫
            functor.map (λ_ x).hom = (λ_ (functor.obj x)).hom) ∧
          (functor.obj x ◁ u.hom ≫ (tensorIso x (𝟙_ R.extension.total.carrier)).hom ≫
            functor.map (ρ_ x).hom = (ρ_ (functor.obj x)).hom)
  /-- The compatibility with the identifications with `C`. -/
  inclIso : R.extension.incl ⋙ functor ≅ R'.extension.incl
  /-- It respects the tensor products. -/
  inclIso_tensor (c c' : C.carrier) :
    (tensorIso (R.extension.incl.obj c) (R.extension.incl.obj c')).hom ≫
        functor.map (Functor.LaxMonoidal.μ R.extension.incl c c') ≫ inclIso.hom.app (c ⊗ c') =
      (inclIso.hom.app c ⊗ₘ inclIso.hom.app c') ≫
        Functor.LaxMonoidal.μ R'.extension.incl c c'
  /-- The compatibility with the identifications with `T`. -/
  exists_compIso (g : G) :
    letI M := (brauerPicardClass k C).toBimod (S.obj (T.obj ⟨g⟩))
    letI Φ := (R.realisation.comp g).toFunctor
    letI Φ' := (R'.realisation.comp g).toFunctor
    ∃ η : Φ ⋙ functor ≅ Φ',
      (∀ (c : C.carrier) (m : M.carrier),
        η.hom.app (c ⊙ₗ m) ≫ δₗ Φ' c m =
          functor.map (δₗ Φ c m) ≫
            (tensorIso (R.extension.incl.obj c) (Φ.obj m)).inv ≫
              (inclIso.hom.app c ⊗ₘ η.hom.app m)) ∧
      ∀ (m : M.carrier) (d : C.carrier),
        η.hom.app (m ⊙ᵣ d) ≫ δᵣ Φ' m d =
          functor.map (δᵣ Φ m d) ≫
            (tensorIso (Φ.obj m) (R.extension.incl.obj d)).inv ≫
              (η.hom.app m ⊗ₘ inclIso.hom.app d)
  /-- The function `ω` is a normalised 3-cocycle: `ω (g, 1, h) = 1`, so that `ω` is one as soon as
  an argument is one. -/
  isNormalised : groupCohomology.IsNormalizedMulCocycle₃ ω

/-- Two realised extensions are equivalent when some tensor equivalence of the extensions that
preserves degrees is compatible, up to isomorphism, with the identifications with `C` and with `T`.

See more: egno-tensor-categories p.282 -/
def RealisedExtension.IsEquivalent (R R' : RealisedExtension S T) : Prop :=
  Nonempty (TwistEquiv (fun _ _ _ => 1) R R')

/-- The classes of realised extensions under `TensorCat.RealisedExtension.IsEquivalent`.

See more: egno-tensor-categories p.282 -/
def RealisationClass (S : BrauerPicardPresentation k C P) (T : MonoidalFunctor (Discrete G) P) :=
  Quot (RealisedExtension.IsEquivalent (S := S) (T := T))

/-- The class of a realised extension.

See more: egno-tensor-categories p.282 -/
def RealisationClass.mk (R : RealisedExtension S T) : RealisationClass S T :=
  Quot.mk _ R

/-- The **twist of a realised extension** by `x ∈ H³(G, k^×)`, trivial action: `R'` is equivalent
to `R` with the associativity constraint on homogeneous objects of degrees `g`, `h`, `l` multiplied
by `ω (g, h, l)`, for a normalised cocycle `ω` in the class `x`.

Convention: the cocycle is normalised, so that the identifications with `C` stay tensor functors; every class contains such a cocycle.

See more: egno-tensor-categories p.282 -/
def RealisedExtension.IsTwist (x : groupCohomology (unitsModule k G) 3)
    (R R' : RealisedExtension S T) : Prop :=
  ∃ z : groupCohomology.cocycles (unitsModule k G) 3,
    groupCohomology.π (unitsModule k G) 3 z = x ∧
      (∀ g h : G,
        groupCohomology.iCocycles (unitsModule k G) 3 z ![1, g, h] = 0 ∧
          groupCohomology.iCocycles (unitsModule k G) 3 z ![g, 1, h] = 0 ∧
            groupCohomology.iCocycles (unitsModule k G) 3 z ![g, h, 1] = 0) ∧
      Nonempty (TwistEquiv
        (fun g h l => Additive.toMul (groupCohomology.iCocycles (unitsModule k G) 3 z ![g, h, l]))
        R R')

end TensorCat

namespace FurtherTheory.GradedExtension

open TensorCat CategoryTheory MonoidalCategory EquivClassCat

universe w

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type w} [Group G]

attribute [local instance] BrauerPicardClasses.group

/-- The **classifying homomorphism** of a `G`-extension `E` of `C`: it sends `g` to the class of the
invertible bimodule category `E_g`, the component of degree `g` with `C` acting through `ι` by the
tensor product of `E`.  It is the homomorphism underlying every monoidal functor that `E` realises
(`TensorCat.GradedExtension.Realisation`).

See more: egno-tensor-categories p.282
See more: gjs-cyclic-extensions-fusion p.5 -/
def classifyingHom (E : GradedExtension C G) : G →* BrauerPicardClasses k C :=
  MonoidHom.mk' (fun g => BrauerPicardClasses.mk ⟨E.component g, E.isInvertible_component g⟩)
    fun g h => by
      apply BrauerPicardClasses.toUnit_bijective.1
      refine Eq.trans ?_
        ((Equiv.ofBijective _ BrauerPicardClasses.toUnit_bijective).apply_symm_apply _).symm
      obtain ⟨e⟩ := nonempty_iso_of_composite (M := ⟨E.component g⟩) (N := ⟨E.component h⟩)
        (L := ⟨E.component (g * h)⟩) (E.tensorComposite rfl)
      refine Units.ext ?_
      change toSkeleton (⟨E.component (g * h)⟩ : EquivClassCat C C) =
        toSkeleton ⟨E.component g⟩ * toSkeleton ⟨E.component h⟩
      rw [← Skeleton.toSkeleton_tensorObj]
      refine Eq.symm ?_
      exact _root_.Quotient.sound ⟨e⟩

end FurtherTheory.GradedExtension

end
