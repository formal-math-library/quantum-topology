import Canon.CategoryTheory.Bicategory.IdempotentCompletion.Deloop
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricHomomorphism
import Canon.HigherFusion.BraidedDelooping.Sanity
import Canon.Lemmas.Bicategory.MapDualPair
import Canon.Lemmas.FurtherTheory.FusionTwo.SuspensionBraiding
import Canon.Lemmas.FurtherTheory.FusionTwo.SuspensionProduct
import Canon.Lemmas.FurtherTheory.RelativeDeligneTransport
import Canon.Lemmas.FurtherTheory.SignSquare
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Obstruction.Invertible
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.SuspensionProducts
import Canon.Lemmas.HigherFusion.Suspension.InclusionEquivalence
import Canon.Lemmas.HigherFusion.Suspension.ParityFusionRules
import Canon.Lemmas.HigherFusion.Suspension.RegularPoint
import Canon.Lemmas.HigherFusion.Suspension.RelativeDeligne
import Canon.Lemmas.Supplements.FusionTwo.EndUnitBraided
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.Uniqueness
import Canon.Lemmas.TensorCat.SVec
import Canon.Lemmas.TensorCat.SimpleFamily
import Canon.Lemmas.TensorCat.SimpleGroup
import Canon.Lemmas.TensorCat.VecG.Fusion
import Canon.Lemmas.TensorCat.VecG.Semion
import Canon.TensorCat.AbelianCocycleCategory
import Canon.TensorCat.RelativeDeligne.Sanity
import Canon.TensorCat.Suspension.Basic
import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-!
# Tests for the suspension of a braided category

Over an algebraically closed field of characteristic zero the module categories of a braided fusion
category `B` have a monoidal structure that extends the delooping, and only one: the identity is
monoidal between any two, over the delooping. An additive homomorphism out of the module categories
is monoidal as soon as its restriction to the delooping is. Every extension is linear and makes the
module categories a fusion 2-category. The endomorphisms of its unit are `B` again, with its own
braiding and not the reversed one: for the semion some simple endomorphism braids with itself by `i`.
The module category of `𝟙 ⊕ f`, `f² = 1`, squares to the regular one for the Koszul sign and to two
copies of itself for the plain exchange. No structure whose unit is a zero category extends the
delooping, nor does the one that the reversed braiding of the semion induces extend that of the
semion.

With relative Deligne tensor data the structure extends the delooping, its product is unique up to
equivalence and on the delooping the tensor product of `B`, balanced functors factor through the
products, the unit is `B` over itself, no morphism of `B` is lost in `B ⊠ B`, and the lineators
determine the braiding up to double braidings. Such data exist for every braided fusion category, so
for super vector spaces and for the semion, where they do not commute with the balancings through the
inverse braiding.
-/

namespace TensorCat.RelativeDeligneTensorSanity

universe w v u w' v' u' w'' v'' u''

open CategoryTheory MonoidalCategory Bicategory Limits
open TensorCat.Suspension TensorCat.AbelianCocycleCategory
open scoped MonoidalLeftAction Pseudofunctor.StrongTrans CategoryTheory.Prod
open Functor.OplaxLeftLinear Functor.LaxLeftLinear
open HigherFusion (DeloopingExtension)

/-- Equivalences compose. -/
theorem equivalent_trans {C : Type*} [Bicategory C] {a b c : C} (e₁ : Bicategory.Equivalence a b)
    (e₂ : Bicategory.Equivalence b c) : Bicategory.Equivalent _ a c :=
  ⟨e₁.hom ≫ e₂.hom, e₂.inv ≫ e₁.inv,
    ⟨e₁.unit ≪≫ whiskerLeftIso e₁.hom ((Bicategory.leftUnitor e₁.inv).symm ≪≫
      whiskerRightIso e₂.unit e₁.inv ≪≫ Bicategory.associator _ _ _) ≪≫
        (Bicategory.associator _ _ _).symm⟩,
    ⟨Bicategory.associator _ _ _ ≪≫ whiskerLeftIso e₂.inv
      ((Bicategory.associator _ _ _).symm ≪≫ whiskerRightIso e₁.counit e₂.hom ≪≫
        Bicategory.leftUnitor _) ≪≫ e₂.counit⟩⟩

/-- Braidings aside, symmetric monoidal homomorphisms are composed as monoidal ones. -/
theorem toMonoidalHomomorphism_comp {M : SymMonBicat.{w, v, u}} {M' : SymMonBicat.{w', v', u'}}
    {M'' : SymMonBicat.{w'', v'', u''}} (H : SymmetricMonoidalHomomorphism M M')
    (K : SymmetricMonoidalHomomorphism M' M'') : (H.comp K).toMonoidalHomomorphism =
      FurtherNotions.compHomomorphism H.toMonoidalHomomorphism K.toMonoidalHomomorphism := rfl

attribute [local instance] mopPreadditive mopLinear mopMonoidalPreadditive mopMonoidalLinear
  mopLeftAction mopIsMultifusion

section General

variable {k : Type w} [Field k] {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B]
  [MonoidalCategory B] [MonoidalPreadditive B] [MonoidalLinear k B]

/-- The left action is the right action of the monoidal opposite. -/
theorem mopLeftAction_actionObj (X : SemisimpleModuleCat.{v, u} k Bᴹᵒᵖ) (a : B) (x : X.carrier) :
    (mopLeftAction X).actionObj a x =
      MonoidalRightActionStruct.actionObj (C := Bᴹᵒᵖ) x (MonoidalOpposite.mop a) := rfl

variable [BraidedCategory B] [TensorCat.IsFusion k B]
  {M : MonoidalBicategory (SemisimpleModuleCat.{v, u} k Bᴹᵒᵖ)}

/-- An extension takes the point to `B` as a module over itself. -/
theorem point_equivalent_regular (d : DeloopingExtension M) :
    Bicategory.Equivalent _ (d.extension.obj (MonoidalSingleObj.star B)) (regular k Bᴹᵒᵖ) :=
  let e := FurtherTheory.RelativeDeligne.appEquivalence d.extensionIso (MonoidalSingleObj.star B)
  ⟨e.hom, e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩

/-- The extension is an equivalence on 1-morphisms of the delooping: the module functors between
the images of the point are the objects of `B`, their transformations its morphisms. -/
theorem extension_mapFunctor_isEquivalence (d : DeloopingExtension M) :
    (d.extension.toPseudofunctor.mapFunctor
      (MonoidalSingleObj.star B) (MonoidalSingleObj.star B)).IsEquivalence :=
  d.isEquivalence_mapFunctor

/-- The endomorphisms of the unit of the monoidal 2-category `N` are `B` as a braided category. -/
def UnitEndIsBraided (B : Type u) [Category.{v} B] [MonoidalCategory B] [BraidedCategory B]
    {D : Type u'} [Bicategory.{w', v'} D] (N : MonoidalBicategory D) : Prop :=
  letI := Supplements.endUnitBraided N
  ∃ (Φ : EndMonoidal N.tensorUnit.unit ⥤ B) (_ : Φ.Braided), Φ.IsEquivalence

/-- A monoidal 2-category with a monoidal equivalence to an extension has `B` as braided category of
endomorphisms of the unit. -/
theorem unitEndIsBraided_of_homomorphism (d : DeloopingExtension M) {D : Type u'}
    [Bicategory.{w', v'} D] {N : MonoidalBicategory D} (H : MonoidalHomomorphism N M)
    (hH : (H.toPseudofunctor.mapFunctor N.tensorUnit.unit N.tensorUnit.unit).IsEquivalence) :
    UnitEndIsBraided B N := by
  obtain ⟨Φ, i, hΦ, h⟩ := @HigherFusion.exists_braided_unitEnd_equivalence B _ _ (reverseBraiding B)
    _ _ M _ _ N d.extension H (extension_mapFunctor_isEquivalence d) hH
  refine ⟨Φ, @Functor.Braided.mk _ _ _ (_) _ _ _ _ Φ i fun f g => ?_, hΦ⟩
  let s := (Supplements.endUnitBraided N).braiding f g
  have hs : Functor.LaxMonoidal.μ Φ g f ≫ Φ.map s.inv =
      (β_ (Φ.obj f) (Φ.obj g)).inv ≫ Functor.LaxMonoidal.μ Φ f g := h _ g f
  rw [Iso.eq_inv_comp] at hs
  rw [← hs, Category.assoc, Category.assoc, ← Φ.map_comp, s.inv_hom_id, Φ.map_id, Category.comp_id]

/-- Under an extension the endomorphisms of the unit are `B` as a braided category. -/
theorem extension_unitEndIsBraided (d : DeloopingExtension M) : UnitEndIsBraided B M :=
  unitEndIsBraided_of_homomorphism d (MonoidalHomomorphism.ofData
    (SymBicatId.monoidalId M.tensorUnit) (SymBicatId.monoidalId_hta1 M)
      (SymBicatId.monoidalId_hta2 M))
    (inferInstanceAs (𝟭 (M.tensorUnit.unit ⟶ M.tensorUnit.unit)).IsEquivalence)

/-- Under an extension the simple endomorphisms of the unit braid with themselves by the scalars by
which the simple objects of `B` do. -/
theorem extension_simple_braiding_iff (d : DeloopingExtension M) (c : kˣ) :
    (∃ f : M.tensorUnit.unit ⟶ M.tensorUnit.unit, Simple f ∧
        ((Supplements.endUnitBraided M).braiding f f).hom = (c : k) • 𝟙 (f ≫ f)) ↔
      ∃ b : B, Simple b ∧ (β_ b b).hom = (c : k) • 𝟙 (b ⊗ b) := by
  have := SemisimpleModuleCat.locallyLinear.{v, u} (k := k) (A := Bᴹᵒᵖ)
  let H := MonoidalHomomorphism.ofData (SymBicatId.monoidalId M.tensorUnit)
    (SymBicatId.monoidalId_hta1 M) (SymBicatId.monoidalId_hta2 M)
  have : ∀ X Y, (H.toPseudofunctor.mapFunctor X Y).IsEquivalence := fun X Y =>
    inferInstanceAs (𝟭 (X ⟶ Y)).IsEquivalence
  have : ∀ X Y, (H.toPseudofunctor.mapFunctor X Y).Linear k := fun X Y =>
    inferInstanceAs ((𝟭 (X ⟶ Y)).Linear k)
  exact d.exists_simple_braiding_iff H c

/-- A monoidal structure whose unit is a zero category extends no delooping. -/
theorem isEmpty_deloopingExtension_of_isZero_unit
    (h : ∀ z : M.tensorUnit.unit.carrier, IsZero z) : IsEmpty (DeloopingExtension M) :=
  ⟨fun d => by
    obtain ⟨Φ, _, hΦ⟩ := extension_unitEndIsBraided d
    have hz : ∀ f g : EndMonoidal M.tensorUnit.unit, ∀ s t : f ⟶ g, s = t := fun f g s t =>
      Subtype.ext (NatTrans.ext (funext fun x => (h _).eq_of_src _ _))
    refine id_ne_zero_of_bijective_algebraMap ‹TensorCat.IsFusion k B›.unit_end ?_
    rw [← cancel_epi (Functor.Monoidal.εIso Φ).inv, ← cancel_mono (Functor.Monoidal.εIso Φ).hom]
    exact (Φ.map_preimage _).symm.trans ((congrArg Φ.map (hz _ _ _ _)).trans (Φ.map_preimage _))⟩

section Tensor

open FurtherTheory.RelativeDeligne

attribute [local instance] mopRightAction

variable {M' : MonoidalBicategory (SemisimpleModuleCat.{v, u} k Bᴹᵒᵖ)}

/-- The tensor product of a monoidal structure with relative Deligne tensor data is the relative
Deligne product, for the reversed braiding, as a homomorphism of two variables. -/
def toRelativeDeligneFunctor (d : RelativeDeligneTensor M) :
    @RelativeDeligneFunctor k _ B _ _ _ _ (reverseBraiding B) _ _ _ M.tensor :=
  @RelativeDeligneFunctor.mk k _ B _ _ _ _ (reverseBraiding B) _ _ _ _ d.box
    d.isRelativeDeligneProduct d.boxLinear d.lineator_natural d.lineator_balancing d.boxMap
    d.boxMap_natural d.boxMap_balancing d.boxMap_lineator d.boxMap_map₂ d.boxMap_comp d.boxMap_id

/-- The product is unique as a homomorphism of two variables: any two are equivalent. -/
theorem tensor_equivalent (d : RelativeDeligneTensor M) (d' : RelativeDeligneTensor M') :
    Bicategory.Equivalent _ M.tensor M'.tensor := by
  let F := toRelativeDeligneFunctor d
  let F' := toRelativeDeligneFunctor d'
  let _ := reverseBraiding B
  let e := equivalenceTensor F (products F')
  let e' := equivalenceTensor F' (products F')
  exact equivalent_trans e (Bicategory.Equivalence.mkOfAdjointifyCounit e'.counit.symm e'.unit.symm)

/-- On the delooping, whose point is `B` as a module over itself, the product is that of the
delooping. -/
theorem tensor_delooping (d : RelativeDeligneTensor M) :
    Bicategory.Equivalent _
      (((HigherFusion.Suspension.inclusion k B).prod
        (HigherFusion.Suspension.inclusion k B)).comp M.tensor)
      ((HigherFusion.braidedDelooping B).tensor.comp (HigherFusion.Suspension.inclusion k B)) := by
  let F := toRelativeDeligneFunctor d
  let _ := reverseBraiding B
  exact equivalent_trans (restrict _ (equivalenceTensor F (products F)))
    (HigherFusion.Suspension.extension k B (products F)).χ

/-- The product of `B`, as a module over itself, with `X` is `X`. -/
theorem tensorObj_regular (d : RelativeDeligneTensor M) (X : SemisimpleModuleCat.{v, u} k Bᴹᵒᵖ) :
    Bicategory.Equivalent _ (M.tensorObj (regular k Bᴹᵒᵖ) X) X := by
  let F := toRelativeDeligneFunctor d
  let _ := reverseBraiding B
  exact ⟨(products F).leftHom X, (products F).isEquivalence_leftHom X⟩

/-- The product is determined by the universal property: every universal balanced functor out
of `X × Y` has a target equivalent to `X ⊗ Y`. -/
theorem exists_equivalence_tensorObj (d : RelativeDeligneTensor M)
    (X Y : SemisimpleModuleCat.{v, u} k Bᴹᵒᵖ) {P : Type u} [Category.{v} P] [Preadditive P]
    [Linear k P] (T : BalancedFunctor k B X.carrier Y.carrier P) (hT : IsRelativeDeligneProduct k T) :
    Nonempty ((M.tensorObj X Y).carrier ≌ P) :=
  have ⟨e, _⟩ := RelativeDeligneSanity.exists_equivalence (d.isRelativeDeligneProduct X Y) hT
  ⟨e⟩

/-- The product with a zero category is a zero category. -/
theorem isZero_tensorObj (d : RelativeDeligneTensor M)
    {X : SemisimpleModuleCat.{v, u} k Bᴹᵒᵖ} (Y : SemisimpleModuleCat.{v, u} k Bᴹᵒᵖ)
    (hX : ∀ x : X.carrier, IsZero x) (z : (M.tensorObj X Y).carrier) : IsZero z :=
  RelativeDeligneSanity.isZero_of_forall_isZero_left (d.isRelativeDeligneProduct X Y) hX z

/-- A monoidal structure in which the product with a zero category has a nonzero object has no
such data. -/
theorem isEmpty_of_not_isZero_tensorObj {X Y : SemisimpleModuleCat.{v, u} k Bᴹᵒᵖ}
    (hX : ∀ x : X.carrier, IsZero x) {z : (M.tensorObj X Y).carrier} (hz : ¬ IsZero z) :
    IsEmpty (RelativeDeligneTensor M) :=
  ⟨fun d => hz (isZero_tensorObj d Y hX z)⟩

/-- The unit is `B` as a module category over itself: a module functor from the regular module
category to it is an equivalence of categories. -/
theorem exists_unit_hom_isEquivalence (d : RelativeDeligneTensor M) :
    ∃ F : regular k Bᴹᵒᵖ ⟶ M.tensorUnit.unit, F.functor.IsEquivalence := by
  obtain ⟨-, unit, _, add, -⟩ := d.constraints.out
  let u := unit.functor
  have : u.IsEquivalence := unit.isEquivalence_functor
  refine ⟨SemisimpleModuleCat.homMk (M := regular k Bᴹᵒᵖ)
    (unmopFunctor B ⋙ u)
    (fun m c => (Functor.LeftLinear.μₗIso u c.unmop m.unmop).symm)
    (fun m _ _ f => Functor.OplaxLeftLinear.δₗ_naturality_left u f.unmop m.unmop)
    (fun f c => Functor.OplaxLeftLinear.δₗ_naturality_right u c.unmop f.unmop)
    (fun m c c' => Functor.OplaxLeftLinear.δₗ_associativity u c'.unmop c.unmop m.unmop)
    (fun m => Functor.OplaxLeftLinear.δₗ_unitality_hom u m.unmop)
    (fun f g r => add r f.unmop g.unmop),
    (inferInstance : ((MonoidalOpposite.mopEquiv B).inverse ⋙ u).IsEquivalence)⟩

/-- Every balanced functor factors through the product. -/
theorem exists_factor (d : RelativeDeligneTensor M) (X Y : SemisimpleModuleCat.{v, u} k Bᴹᵒᵖ)
    (L : Type u) [Category.{v} L] [Abelian L] [Linear k L]
    (G : BalancedFunctor k B X.carrier Y.carrier L) :
    ∃ H, Nonempty (((d.box X Y).postcompFunctor L).obj H ≅ G) :=
  have := (d.isRelativeDeligneProduct X Y).isEquivalence L
  ⟨_, ⟨((d.box X Y).postcompFunctor L).objObjPreimageIso G⟩⟩

end Tensor

/-- In a fusion category and its monoidal opposite idempotents split, and the opposite has
coequalizers, which its tensor product preserves. -/
theorem fusion_hypotheses (k : Type w) [Field k] (B : Type u) [Category.{v} B]
    [Preadditive B] [Linear k B] [MonoidalCategory B] [MonoidalPreadditive B] [MonoidalLinear k B]
    [TensorCat.IsFusion k B] :
    (∀ a b : MonoidalSingleObj B, IsIdempotentComplete (a ⟶ b)) ∧ IsIdempotentComplete Bᴹᵒᵖ ∧
      (∀ a b : MonoidalSingleObj Bᴹᵒᵖᴹᵒᵖ, IsIdempotentComplete (a ⟶ b)) ∧
      HasCoequalizers Bᴹᵒᵖ ∧ (∀ X : Bᴹᵒᵖ, PreservesColimitsOfSize.{0, 0} (tensorLeft X)) ∧
      ∀ X : Bᴹᵒᵖ, PreservesColimitsOfSize.{0, 0} (tensorRight X) := by
  have h := IsLocallyFinite.isIdempotentComplete k B
  have h' := IsLocallyFinite.isIdempotentComplete k Bᴹᵒᵖ
  exact ⟨fun _ _ => h, h', fun a b => inferInstanceAs (IsIdempotentComplete
      ((show Bicategory.MonoidalDelooping Bᴹᵒᵖ from a) ⟶ b)),
    IsMultitensor.hasCoequalizers k Bᴹᵒᵖ,
    IsMultitensor.preservesColimits_tensorLeft k (C := Bᴹᵒᵖ),
    IsMultitensor.preservesColimits_tensorRight k (C := Bᴹᵒᵖ)⟩

end General

section Setting

open HigherFusion (tensorMonad)

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {B : Type (max u v)} [Category.{v} B]
  [Preadditive B] [Linear k B] [MonoidalCategory B] [BraidedCategory B] [MonoidalPreadditive B]
  [MonoidalLinear k B] [TensorCat.IsFusion k B]
  {M M' : MonoidalBicategory (SemisimpleModuleCat.{v, max u v} k Bᴹᵒᵖ)}
  {T : SemisimpleModuleCat.{v, max u v} k Bᴹᵒᵖ × SemisimpleModuleCat.{v, max u v} k Bᴹᵒᵖ ⥤ᵖ
    SemisimpleModuleCat.{v, max u v} k Bᴹᵒᵖ}

variable (k B) in
/-- Some monoidal structure on the module categories extends that of the delooping and has the
relative Deligne product over `B` as product. -/
theorem exists_deloopingExtension_of_isFusion :
    ∃ M : MonoidalBicategory (SemisimpleModuleCat.{v, max u v} k Bᴹᵒᵖ),
      Nonempty (DeloopingExtension M) ∧ Nonempty (RelativeDeligneTensor M) := by
  let _ := reverseBraiding B
  obtain ⟨P⟩ := Suspension.nonempty_products.{w, v, u} k B
  exact ⟨P.monoidalBicategory, ⟨HigherFusion.Suspension.deloopingExtension.{w, v, u} k B P⟩,
    HigherFusion.Suspension.nonempty_relativeDeligneTensor.{w, v, u} k B P⟩

/-- **The delooping has only one extension**: the identity is monoidal between any two structures
that extend it, and carries one inclusion of the delooping to the other as monoidal
homomorphisms. -/
theorem _root_.Supplements.deloopingExtension_unique (d : DeloopingExtension M)
    (d' : DeloopingExtension M') :
    ∃ (L : MonoidalHomomorphism M M') (hL : L.toPseudofunctor = Pseudofunctor.id _)
      (θ : MonoidalTransformation d'.extension (FurtherNotions.compHomomorphism d.extension L)),
      θ.toStrongTrans = d'.extensionIso.hom ≫ d.extensionIso.inv ≫ eqToHom
        ((congrArg d.extension.toPseudofunctor.comp hL).trans (Pseudofunctor.comp_id _)).symm :=
  Supplements.DeloopingExtension.exists_monoidalTransformation.{w, v, u} d d'

/-- **Every extension makes the module categories a fusion 2-category**: its product is linear in
both variables, every object has duals and the unit is simple. -/
theorem extension_isFusionTwoCategory (d : DeloopingExtension M) : IsFusionTwoCategory k M := by
  have := SemisimpleModuleCat.locallyLinear.{v, max u v} (k := k) (A := Bᴹᵒᵖ)
  have hf := SemisimpleModuleCat.isFiniteSemisimpleTwoCategory.{w, v, u} (k := k) (A := Bᴹᵒᵖ)
  obtain ⟨E, i⟩ := d
  let _ := reverseBraiding B
  obtain ⟨P⟩ := Suspension.nonempty_products.{w, v, u} k B
  obtain ⟨e⟩ := FurtherTheory.nonempty_equivalence_tensor_of_inclusion.{w, v, u} k P E i
  obtain ⟨L, hL, -⟩ := FurtherNotions.exists_over_inclusion.{w, v, u} k
    (HigherFusion.Suspension.extension k B P) (Bicategory.Equivalence.id _) E i
  obtain ⟨ι, q, ⟨a⟩, ⟨b⟩⟩ := FurtherTheory.exists_isEquivalence_regular_unit k P e
  have hL : ∀ X, L.obj X = X := fun X => congrArg (fun F => F.obj X) hL
  have := simple_id_regular_mop k B
  exact
    { isLinear := FurtherTheory.isLinear_of_equivalence
        (HigherFusion.Suspension.isLinear_monoidalBicategory P) e
      isFiniteSemisimpleTwoCategory := hf
      exists_rightDual := fun X =>
        have ⟨Q, hQ⟩ := P.exists_rightDual.{w, v, u} hf X
        ⟨L.mapDualPair Q, (hL _).trans hQ⟩
      exists_leftDual := fun X =>
        have ⟨Q, hQ⟩ := P.exists_leftDual.{w, v, u} hf X
        ⟨L.mapDualPair Q, (hL _).trans hQ⟩
      simple_unit := HigherFusion.Reduction.simple_id_of_equivalent
        ⟨q, ι, ⟨b.symm⟩, ⟨a.symm⟩⟩ }

open FurtherProofs.EmergentFermions HigherFusion.Reduction in
/-- **The universal property of the induced structure**: an additive homomorphism from the module
categories to a linear monoidal 2-category, with direct sums and split idempotents, is monoidal as
soon as its restriction to the delooping is, and then the equivalence of the two is monoidal. -/
theorem exists_monoidalTransformation_of_restriction (d : DeloopingExtension M) {D : Type u'}
    [Bicategory.{w', v'} D] [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)]
    [∀ a b : D, HasFiniteBiproducts (a ⟶ b)] (hD : ∀ a b : D, IsIdempotentComplete (a ⟶ b))
    {N : MonoidalBicategory D} (hN : N.IsLinear k)
    (K : MonoidalHomomorphism (HigherFusion.braidedDelooping B) N)
    (G : SemisimpleModuleCat.{v, max u v} k Bᴹᵒᵖ ⥤ᵖ D) [∀ X Y, (G.mapFunctor X Y).Additive]
    (e : Bicategory.Equivalence K.toPseudofunctor (d.extension.toPseudofunctor.comp G)) :
    ∃ (L : MonoidalHomomorphism M N) (hL : L.toPseudofunctor = G)
      (θ : MonoidalTransformation K (FurtherNotions.compHomomorphism d.extension L)),
      (hL ▸ θ.toStrongTrans : K.toPseudofunctor ⟶ d.extension.toPseudofunctor.comp G) = e.hom := by
  let H := d.extension
  let o := MonoidalSingleObj.star B
  have hH : ∀ a b, (H.toPseudofunctor.mapFunctor a b).IsEquivalence :=
    fun _ _ => extension_mapFunctor_isEquivalence d
  let r := FurtherTheory.RelativeDeligne.appEquivalence d.extensionIso o
  refine exists_monoidalTransformation_of_dense (k := k) H K G e.hom
    (fun x => (TensorComparison.isEquivalence_app e x).1) (fun X => ?_)
    (fun {a b} x => ⟨(H.toPseudofunctor.mapFunctor a b).objPreimage x,
      ⟨Retract.ofIso ((H.toPseudofunctor.mapFunctor a b).objObjPreimageIso x).symm⟩⟩)
    (isMultiplicative_of_localEquivalence H K G e.hom) (extension_isFusionTwoCategory d).isLinear
    hN hD
  obtain ⟨r⟩ := nonempty_pointRetraction_trans
    (⟨r.hom, r.inv, r.counit.inv, r.counit.hom, r.counit.inv_hom_id⟩ :
      PointRetraction (H.obj o) (regular k Bᴹᵒᵖ))
    (exists_pointRetraction_regular.{w, v, u} k Bᴹᵒᵖ X).choose
  exact ⟨⟨Unit, fun _ => o, fun _ => r.point, fun _ => r.back, fun _ => r.sec, fun _ => r.ret⟩,
    (Fintype.sum_unique _).trans r.sec_ret⟩

/-- **The two descriptions of the product agree**: a monoidal structure extends the delooping
exactly if its product is the relative Deligne product. -/
theorem nonempty_deloopingExtension_iff :
    Nonempty (DeloopingExtension M) ↔
      Nonempty (@RelativeDeligneFunctor k _ B _ _ _ _ (reverseBraiding B) _ _ _ M.tensor) := by
  constructor
  · rintro ⟨d⟩
    let _ := reverseBraiding B
    obtain ⟨P⟩ := Suspension.nonempty_products.{w, v, u} k B
    obtain ⟨e⟩ := FurtherTheory.nonempty_equivalence_tensor.{w, v, u} k P d
    exact ⟨FurtherTheory.RelativeDeligne.ofEquivalence P e⟩
  · rintro ⟨d⟩
    let _ := reverseBraiding B
    let P := FurtherTheory.RelativeDeligne.products d
    let e := FurtherTheory.RelativeDeligne.equivalenceTensor d P
    exact FurtherTheory.nonempty_deloopingExtension.{w, v, u} k P
      (Bicategory.Equivalence.mkOfAdjointifyCounit e.counit.symm e.unit.symm)

/-- With relative Deligne tensor data a monoidal structure extends the delooping. -/
theorem nonempty_deloopingExtension (d : RelativeDeligneTensor M) : Nonempty (DeloopingExtension M) :=
  nonempty_deloopingExtension_iff.{w, v, u}.2 ⟨toRelativeDeligneFunctor d⟩

/-- Relative Deligne tensor data fix the monoidal structure: the identity is monoidal between any
two structures that have them. -/
theorem relativeDeligneTensor_unique (d : RelativeDeligneTensor M) (d' : RelativeDeligneTensor M') :
    ∃ L : MonoidalHomomorphism M M', L.toPseudofunctor = Pseudofunctor.id _ :=
  have ⟨e⟩ := nonempty_deloopingExtension.{w, v, u} d
  have ⟨e'⟩ := nonempty_deloopingExtension.{w, v, u} d'
  e.exists_toPseudofunctor_eq_id e'.extension e'.extensionIso

/-- Every extension factors through the completion of the delooping by an equivalence: the module
categories are that completion and the structure is induced along it. -/
theorem exists_completion (d : DeloopingExtension M) :
    haveI : ∀ a b : MonoidalSingleObj B, IsIdempotentComplete (a ⟶ b) := (fusion_hypotheses k B).1
    ∃ completion : SeparableMonad (MonoidalSingleObj B) ⥤ᵖ
        SemisimpleModuleCat.{v, max u v} k Bᴹᵒᵖ,
      completion.IsEquivalence ∧ Bicategory.Equivalent _ d.extension.toPseudofunctor
        ((HigherFusion.Suspension.completionInclusion B).comp completion) := by
  obtain ⟨_, _, _, _, _, _⟩ := fusion_hypotheses k B
  exact ⟨HigherFusion.Suspension.completion.{w, v, u} k B,
    HigherFusion.Suspension.completion_isEquivalence.{w, v, u} k B,
    equivalent_trans d.extensionIso (HigherFusion.Suspension.completionEquiv.{w, v, u} k B)⟩

variable (k) in
omit [BraidedCategory B] in
/-- The module category of a separable algebra in `B`. -/
noncomputable def algebraModules (P : SeparableMonad (MonoidalSingleObj B)) :
    SemisimpleModuleCat.{v, max u v} k Bᴹᵒᵖ :=
  have h := fusion_hypotheses k B
  have := h.1
  have := h.2.1
  have := h.2.2.1
  have := h.2.2.2.1
  have := h.2.2.2.2.1
  have := h.2.2.2.2.2
  (HigherFusion.Suspension.completion.{w, v, u} k B).obj P

/-- The relative Deligne product of the module categories of two separable algebras is that of
their tensor product. -/
theorem functor_algebras (d : RelativeDeligneFunctor T)
    (P Q : SeparableMonad (MonoidalSingleObj B)) :
    Nonempty (Bicategory.Equivalence (T.obj (algebraModules k P, algebraModules k Q))
      (algebraModules k (tensorMonad P Q))) := by
  obtain ⟨_, _, _, _, _, _⟩ := fusion_hypotheses k B
  exact HigherFusion.nonempty_tensorObj_equivalence.{w, v, u} k B
    (FurtherTheory.RelativeDeligne.products d) P Q

/-- The tensor product of two separable algebras, `Q` passing `P` by the braiding: `tensorMonad` has
the inverse of the braiding of `P` and `Q`, so it is taken for the reversed braiding. -/
noncomputable abbrev algebraProduct (P Q : SeparableMonad (MonoidalSingleObj B)) :
    SeparableMonad (MonoidalSingleObj B) :=
  @tensorMonad B _ _ (reverseBraiding B) P Q

omit [Preadditive B] [MonoidalPreadditive B] in
/-- It is the usual tensor product of algebras. -/
theorem algebraProduct_mul (P Q : SeparableMonad (MonoidalSingleObj B)) :
    ∃ e : ((algebraProduct P Q).p : B) ≅ (P.p : B) ⊗ (Q.p : B),
      (monadMul (algebraProduct P Q).p :
          ((algebraProduct P Q).p : B) ⊗ ((algebraProduct P Q).p : B) ⟶
            ((algebraProduct P Q).p : B)) ≫ e.hom =
        (e.hom ⊗ₘ e.hom) ≫ tensorμ (P.p : B) (Q.p : B) (P.p : B) (Q.p : B) ≫
          ((monadMul P.p : (P.p : B) ⊗ (P.p : B) ⟶ (P.p : B)) ⊗ₘ
            (monadMul Q.p : (Q.p : B) ⊗ (Q.p : B) ⟶ (Q.p : B))) :=
  have ⟨e, _, h⟩ := @HigherFusion.exists_iso_tensorMonad B _ _ (reverseBraiding B) P Q
  ⟨e, h⟩

/-- Under any extension the product of the module categories of two separable algebras is that
of their tensor product, the algebra multiplied through the braiding. -/
theorem extension_tensorObj_algebras (d : DeloopingExtension M)
    (P Q : SeparableMonad (MonoidalSingleObj B)) :
    Nonempty (Bicategory.Equivalence (M.tensorObj (algebraModules k P) (algebraModules k Q))
      (algebraModules k (algebraProduct P Q))) := by
  obtain ⟨e⟩ := nonempty_deloopingExtension_iff.{w, v, u}.1 ⟨d⟩
  let _ := reverseBraiding B
  exact functor_algebras e P Q

/-- No morphism of `B` is lost in the product of `B` with itself as a homomorphism. -/
theorem functor_map_action_injective (d : RelativeDeligneFunctor T) (c c' : B) :
    letI := regularLeftAction k B
    letI := braidedRightAction B (regular k Bᴹᵒᵖ).carrier
    let R := regular k Bᴹᵒᵖ
    let x : R.carrier := (unitFunctor k B).obj (𝟙_ B)
    Function.Injective fun f : c ⟶ c' => ((d.box R R).functor.map (f ⊵ₗ x)).app x := by
  let := regularLeftAction k B
  let := braidedRightAction B (regular k Bᴹᵒᵖ).carrier
  intro R x f g h
  obtain ⟨P⟩ := Suspension.nonempty_products.{w, v, u} k B
  let G := P.balanced R R
  obtain ⟨H, hH, ⟨e⟩⟩ := RelativeDeligneSanity.exists_equivalence
    (d.isRelativeDeligneProduct R R) (P.isRelativeDeligneProduct_balanced R R)
  have hG : (G.functor.map (f ⊵ₗ x)).app x = (G.functor.map (g ⊵ₗ x)).app x := by
    have hn : ∀ p : (c ⊙ₗ x) ⟶ (c' ⊙ₗ x),
        H.functor.map (((d.box R R).functor.map p).app x) ≫ (e.hom.natTrans.app (c' ⊙ₗ x)).app x =
          (e.hom.natTrans.app (c ⊙ₗ x)).app x ≫ (G.functor.map p).app x := fun p =>
      congrArg (fun t => t.app x) (e.hom.natTrans.naturality p)
    have he : IsIso ((e.hom.natTrans.app (c ⊙ₗ x)).app x) :=
      ⟨(e.inv.natTrans.app (c ⊙ₗ x)).app x,
        congrArg (fun t => (t.natTrans.app (c ⊙ₗ x)).app x) e.hom_inv_id,
        congrArg (fun t => (t.natTrans.app (c ⊙ₗ x)).app x) e.inv_hom_id⟩
    rw [← cancel_epi ((e.hom.natTrans.app (c ⊙ₗ x)).app x), ← hn, ← hn]
    exact congrArg (fun t => H.functor.map t ≫ _) h
  have := unitFunctor_isEquivalence (k := k) (B := B)
  have hn : ∀ p : c ⟶ c',
      (P.leftHom R).functor.map ((G.functor.map ((unitFunctor k B).map (p ▷ 𝟙_ B))).app x) ≫
          (P.balancedBoxLeft R (c' ⊗ 𝟙_ B) x).hom =
        (P.balancedBoxLeft R (c ⊗ 𝟙_ B) x).hom ≫ (p ▷ 𝟙_ B) ⊵ₗ x := fun p => by
    have h0 := P.balancedBoxLeft_natural R (p ▷ 𝟙_ B) (𝟙 x)
    erw [CategoryTheory.Functor.map_id, Category.comp_id,
      MonoidalLeftAction.actionHom_id] at h0
    exact h0
  have h'' : (f ▷ 𝟙_ B) ⊵ₗ x = (g ▷ 𝟙_ B) ⊵ₗ x := by
    rw [← cancel_epi (P.balancedBoxLeft R (c ⊗ 𝟙_ B) x).hom, ← hn f, ← hn g]
    exact congrArg (fun t => (P.leftHom R).functor.map t ≫ _) hG
  exact (whiskerRight_iff f g).1
    ((whiskerRight_iff (f ▷ 𝟙_ B) (g ▷ 𝟙_ B)).1 ((unitFunctor k B).map_injective h''))

/-- The action through the inverse braiding on the regular module category. -/
local instance : MonoidalRightAction B (regular k Bᴹᵒᵖ).carrier := mopRightAction (regular k Bᴹᵒᵖ)

/-- No morphism of `B` is lost in the product of `B` with itself. -/
theorem box_map_action_injective (d : RelativeDeligneTensor M) (c c' : B) :
    letI := regularLeftAction k B
    let R := regular k Bᴹᵒᵖ
    let x : R.carrier := (unitFunctor k B).obj (𝟙_ B)
    Function.Injective fun f : c ⟶ c' => ((d.box R R).functor.map (f ⊵ₗ x)).app x := by
  let F := toRelativeDeligneFunctor d
  let _ := reverseBraiding B
  exact functor_map_action_injective F c c'

/-- In `B ⊠ B` the lineators of `a` commute with the balancings of `b` through the inverse
braiding. -/
def CommutesThroughInverse (d : RelativeDeligneTensor M) (a b : B) : Prop :=
  letI := regularLeftAction k B
  letI := d.boxLinear
  let R := regular k Bᴹᵒᵖ
  let x : R.carrier := (unitFunctor k B).obj (𝟙_ B)
  ((d.box R R).balancing (a ⊙ₗ x) b x).hom ≫ δₗ ((d.box R R).functor.flip.obj (b ⊙ₗ x)) a x =
    ((d.box R R).functor.map ((αₗ b a x).inv ≫ (β_ a b).inv ⊵ₗ x ≫ (αₗ a b x).hom)).app x ≫
      δₗ ((d.box R R).functor.flip.obj x) a (b ⊙ₗ x) ≫ a ⊴ₗ ((d.box R R).balancing x b x).hom

/-- The braiding of `B` enters the product: if the lineators commuted with the balancings also
through the inverse braiding, the double braiding would be trivial. -/
theorem doubleBraiding_eq_id_of_commutesThroughInverse (d : RelativeDeligneTensor M) (a b : B)
    (h : CommutesThroughInverse d a b) : (β_ a b).hom ≫ (β_ b a).hom = 𝟙 (a ⊗ b) := by
  let := regularLeftAction k B
  let R := regular k Bᴹᵒᵖ
  let := @braidedBimoduleCategory B _ _ (reverseBraiding B) R.carrier _ _
  let := d.boxLinear
  let x : R.carrier := (unitFunctor k B).obj (𝟙_ B)
  have h' : ((d.box R R).functor.map
        ((αₗ b a x).inv ≫ (β_ b a).hom ⊵ₗ x ≫ (αₗ a b x).hom)).app x ≫
          δₗ ((d.box R R).functor.flip.obj x) a (b ⊙ₗ x) ≫
            a ⊴ₗ ((d.box R R).balancing x b x).hom = _ :=
    (d.lineator_balancing R R a x b x).symm.trans h
  have h₁ : IsIso (δₗ ((d.box R R).functor.flip.obj x) a (b ⊙ₗ x) ≫
      a ⊴ₗ ((d.box R R).balancing x b x).hom) :=
    IsIso.comp_isIso' inferInstance
      (((MonoidalLeftAction.curriedAction B _).obj a).mapIso ((d.box R R).balancing x b x)).isIso_hom
  replace h' := (cancel_mono _).1 h'
  simp only [Functor.map_comp, NatTrans.comp_app] at h'
  rw [cancel_epi, cancel_mono] at h'
  rw [box_map_action_injective d _ _ h', Iso.hom_inv_id]

end Setting

section SuperVectorSpaces

open HigherFusion

/-- The module categories of super vector spaces have a monoidal structure extending the
delooping of super vector spaces. -/
theorem exists_deloopingExtension_sVec :
    ∃ M : MonoidalBicategory (SemisimpleModuleCat.{0, 1} ℂ (SVec.1)ᴹᵒᵖ),
      Nonempty (HigherFusion.DeloopingExtension M) :=
  have ⟨M, hd, _⟩ := exists_deloopingExtension_of_isFusion.{0, 0, 1} ℂ SVec.1
  ⟨M, hd⟩

/-- Over a symmetric category the reversed braiding is the braiding. -/
theorem nonempty_functor_of_symmetric {k : Type w} [Field k] {S : Type u} [Category.{v} S]
    [Preadditive S] [Linear k S] [MonoidalCategory S] [SymmetricCategory S] [MonoidalPreadditive S]
    [MonoidalLinear k S] [IsFusion k S]
    {T : SemisimpleModuleCat.{v, u} k Sᴹᵒᵖ × SemisimpleModuleCat.{v, u} k Sᴹᵒᵖ ⥤ᵖ
      SemisimpleModuleCat.{v, u} k Sᴹᵒᵖ}
    (d : @RelativeDeligneFunctor k _ S _ _ _ _ (reverseBraiding S) _ _ _ T) :
    Nonempty (RelativeDeligneFunctor T) := by
  rw [SymmetricCategory.reverseBraiding_eq] at d
  exact ⟨d⟩

local instance : IsFusion ℂ SVec.Rep := fdRep_isFusion ℂ (Multiplicative (ZMod 2))

/-- The algebra `𝟙 ⊕ f`, `f² = 1`, in super vector spaces. -/
noncomputable abbrev cliffordMonad : SeparableMonad (MonoidalSingleObj SVec.1) :=
  parityMonad (k := ℂ) SignAlgebra.oddSquareIso SignAlgebra.oddSquareIso_central two_ne_zero

/-- The same algebra, the lines being exchanged without sign. -/
noncomputable abbrev signMonad : SeparableMonad (MonoidalSingleObj SVec.Rep) :=
  parityMonad (k := ℂ) SignAlgebra.squareIso SignAlgebra.squareIso_central two_ne_zero

/-- The relative Deligne square of the module category of `𝟙 ⊕ f`, `f² = 1`, is the regular one
with the Koszul sign. -/
theorem functor_square_fermion_regular
    {T : SemisimpleModuleCat.{0, 1} ℂ (SVec.1)ᴹᵒᵖ × SemisimpleModuleCat.{0, 1} ℂ (SVec.1)ᴹᵒᵖ ⥤ᵖ
      SemisimpleModuleCat.{0, 1} ℂ (SVec.1)ᴹᵒᵖ} (d : RelativeDeligneFunctor T) :
    Bicategory.Equivalent _
      (T.obj (algebraModules ℂ cliffordMonad, algebraModules ℂ cliffordMonad))
      (regular ℂ (SVec.1)ᴹᵒᵖ) := by
  obtain ⟨_, _, _, _, _, _⟩ := fusion_hypotheses ℂ SVec.1
  have := SemisimpleModuleCat.locallyLinear.{0, 1} (k := ℂ) (A := (SVec.1)ᴹᵒᵖ)
  obtain ⟨b, l, r, S, ⟨⟨se⟩⟩⟩ := exists_monadSplitting_tensorMonad_clifford
  have h : SplitsThrough (tensorMonad cliffordMonad cliffordMonad).p
      (monadMul (tensorMonad cliffordMonad cliffordMonad).p) b :=
    ⟨l, r, S.adj, ⟨se.section_, se.id⟩, S.ψ, by simpa [adjunctionMul] using S.mul_ψ⟩
  obtain ⟨f⟩ := functor_algebras d cliffordMonad cliffordMonad
  obtain ⟨g⟩ := SplitsThrough.nonempty_equivalence
    (SemisimpleModuleCat.isFiniteSemisimpleTwoCategory.{0, 0, 1}
      (k := ℂ) (A := (SVec.1)ᴹᵒᵖ)).isFiniteSemisimple
    (splitsThrough_completion.{0, 0, 1} ℂ SVec.1 (tensorMonad cliffordMonad cliffordMonad))
    (h.map (HigherFusion.Suspension.inclusion ℂ SVec.1))
  exact equivalent_trans f g

/-- With the plain exchange it is a direct sum of two copies of the module category. -/
theorem functor_square_sign
    {T : SemisimpleModuleCat.{0, 1} ℂ (SVec.Rep)ᴹᵒᵖ × SemisimpleModuleCat.{0, 1} ℂ (SVec.Rep)ᴹᵒᵖ ⥤ᵖ
      SemisimpleModuleCat.{0, 1} ℂ (SVec.Rep)ᴹᵒᵖ} (d : RelativeDeligneFunctor T) :
    ∃ S : BinaryDirectSum (algebraModules ℂ signMonad) (algebraModules ℂ signMonad),
      Bicategory.Equivalent _ (T.obj (algebraModules ℂ signMonad, algebraModules ℂ signMonad))
        S.pt := by
  obtain ⟨_, _, _, _, _, _⟩ := fusion_hypotheses ℂ SVec.Rep
  obtain ⟨f⟩ := functor_algebras d signMonad signMonad
  let S := SemisimpleModuleCat.binaryDirectSum (algebraModules ℂ signMonad)
    (algebraModules ℂ signMonad)
  obtain ⟨g⟩ := FurtherTheory.SignSquare.nonempty_equivalence_directSum.{0, 0, 1} (k := ℂ)
    SignAlgebra.squareIso SignAlgebra.squareIso_central two_ne_zero SignAlgebra.braiding_sign S
  exact ⟨S, equivalent_trans f g⟩

/-- This sum is not the regular module category, so the braiding matters. -/
theorem not_functor_square_sign_regular
    {T : SemisimpleModuleCat.{0, 1} ℂ (SVec.Rep)ᴹᵒᵖ × SemisimpleModuleCat.{0, 1} ℂ (SVec.Rep)ᴹᵒᵖ ⥤ᵖ
      SemisimpleModuleCat.{0, 1} ℂ (SVec.Rep)ᴹᵒᵖ} (d : RelativeDeligneFunctor T) :
    ¬ Bicategory.Equivalent _ (T.obj (algebraModules ℂ signMonad, algebraModules ℂ signMonad))
      (regular ℂ (SVec.Rep)ᴹᵒᵖ) := by
  rintro ⟨h, h', ⟨u⟩, ⟨c⟩⟩
  obtain ⟨_, _, _, _, _, _⟩ := fusion_hypotheses ℂ SVec.Rep
  obtain ⟨f⟩ := functor_algebras d signMonad signMonad
  obtain ⟨g, g', ⟨u'⟩, ⟨c'⟩⟩ := equivalent_trans
    (Bicategory.Equivalence.mkOfAdjointifyCounit f.counit.symm f.unit.symm)
    (Bicategory.Equivalence.mkOfAdjointifyCounit u c)
  obtain ⟨x, hx, hne⟩ := exists_central_point_tensorMonad_parityMonad (k := ℂ)
    SignAlgebra.squareIso SignAlgebra.squareIso_central two_ne_zero SignAlgebra.braiding_sign
    SignAlgebra.id_unit_ne_zero
  obtain ⟨a, ha⟩ := exists_eq_smul_unit_of_equivalence_regular.{0, 0, 1}
    (tensorMonad signMonad signMonad) (Bicategory.Equivalence.mkOfAdjointifyCounit u' c') x hx
  exact hne a ha

/-- With the Koszul sign the module category of `𝟙 ⊕ f`, `f² = 1`, squares to the regular one
under every extension. -/
theorem extension_square_fermion_regular
    {M : MonoidalBicategory (SemisimpleModuleCat.{0, 1} ℂ (SVec.1)ᴹᵒᵖ)}
    (d : DeloopingExtension M) :
    Bicategory.Equivalent _
      (M.tensorObj (algebraModules ℂ cliffordMonad) (algebraModules ℂ cliffordMonad))
      (regular ℂ (SVec.1)ᴹᵒᵖ) :=
  have ⟨e⟩ := nonempty_deloopingExtension_iff.{0, 0, 1}.1 ⟨d⟩
  have ⟨e⟩ := nonempty_functor_of_symmetric e
  functor_square_fermion_regular e

/-- With the plain exchange it squares to a direct sum of two copies of itself. -/
theorem extension_square_sign
    {M : MonoidalBicategory (SemisimpleModuleCat.{0, 1} ℂ (SVec.Rep)ᴹᵒᵖ)}
    (d : DeloopingExtension M) :
    ∃ S : BinaryDirectSum (algebraModules ℂ signMonad) (algebraModules ℂ signMonad),
      Bicategory.Equivalent _
        (M.tensorObj (algebraModules ℂ signMonad) (algebraModules ℂ signMonad)) S.pt :=
  have ⟨e⟩ := nonempty_deloopingExtension_iff.{0, 0, 1}.1 ⟨d⟩
  have ⟨e⟩ := nonempty_functor_of_symmetric e
  functor_square_sign e

/-- With the plain exchange it does not square to the regular one. -/
theorem not_extension_square_sign_regular
    {M : MonoidalBicategory (SemisimpleModuleCat.{0, 1} ℂ (SVec.Rep)ᴹᵒᵖ)}
    (d : DeloopingExtension M) :
    ¬ Bicategory.Equivalent _
      (M.tensorObj (algebraModules ℂ signMonad) (algebraModules ℂ signMonad))
      (regular ℂ (SVec.Rep)ᴹᵒᵖ) :=
  have ⟨e⟩ := nonempty_deloopingExtension_iff.{0, 0, 1}.1 ⟨d⟩
  have ⟨e⟩ := nonempty_functor_of_symmetric e
  not_functor_square_sign_regular e

/-- With the Koszul sign it squares to the regular one if there are relative Deligne tensor data. -/
theorem tensorObj_square_fermion_regular
    {M : MonoidalBicategory (SemisimpleModuleCat.{0, 1} ℂ (SVec.1)ᴹᵒᵖ)}
    (d : RelativeDeligneTensor M) :
    Bicategory.Equivalent _
      (M.tensorObj (algebraModules ℂ cliffordMonad) (algebraModules ℂ cliffordMonad))
      (regular ℂ (SVec.1)ᴹᵒᵖ) :=
  have ⟨e⟩ := nonempty_functor_of_symmetric (toRelativeDeligneFunctor d)
  functor_square_fermion_regular e

/-- With the plain exchange it then squares to a direct sum of two copies of itself. -/
theorem tensorObj_square_sign
    {M : MonoidalBicategory (SemisimpleModuleCat.{0, 1} ℂ (SVec.Rep)ᴹᵒᵖ)}
    (d : RelativeDeligneTensor M) :
    ∃ S : BinaryDirectSum (algebraModules ℂ signMonad) (algebraModules ℂ signMonad),
      Bicategory.Equivalent _
        (M.tensorObj (algebraModules ℂ signMonad) (algebraModules ℂ signMonad)) S.pt :=
  have ⟨e⟩ := nonempty_functor_of_symmetric (toRelativeDeligneFunctor d)
  functor_square_sign e

end SuperVectorSpaces

section Semion

/-- The suspension of the semion, whose braiding is not symmetric, exists. -/
theorem exists_relativeDeligneTensor_semion :
    haveI : IsFusion ℂ (AbelianCocycleCategory ℂ VecG.semion) :=
      inferInstanceAs (IsFusion ℂ (VecG ℂ (groupCohomology.mulAbelianCocycles₃.toCocycle VecG.semion)))
    ∃ M : MonoidalBicategory (SemisimpleModuleCat.{0, 1} ℂ (AbelianCocycleCategory ℂ VecG.semion)ᴹᵒᵖ),
      Nonempty (RelativeDeligneTensor M) :=
  have : IsFusion ℂ (AbelianCocycleCategory ℂ VecG.semion) :=
    inferInstanceAs (IsFusion ℂ (VecG ℂ (groupCohomology.mulAbelianCocycles₃.toCocycle VecG.semion)))
  have ⟨M, _, hd⟩ := exists_deloopingExtension_of_isFusion.{0, 0, 1} ℂ
    (AbelianCocycleCategory ℂ VecG.semion)
  ⟨M, hd⟩

/-- For the semion some simple endomorphism of the unit braids with itself by `i`, as the generator
does. -/
theorem exists_braiding_semion :
    haveI : IsFusion ℂ (AbelianCocycleCategory ℂ VecG.semion) :=
      inferInstanceAs (IsFusion ℂ (VecG ℂ (groupCohomology.mulAbelianCocycles₃.toCocycle VecG.semion)))
    ∃ M : MonoidalBicategory (SemisimpleModuleCat.{0, 1} ℂ (AbelianCocycleCategory ℂ VecG.semion)ᴹᵒᵖ),
      Nonempty (DeloopingExtension M) ∧
        ∃ f : M.tensorUnit.unit ⟶ M.tensorUnit.unit, Simple f ∧
          ((Supplements.endUnitBraided M).braiding f f).hom = Complex.I • 𝟙 (f ≫ f) :=
  have : IsFusion ℂ (AbelianCocycleCategory ℂ VecG.semion) :=
    inferInstanceAs (IsFusion ℂ (VecG ℂ (groupCohomology.mulAbelianCocycles₃.toCocycle VecG.semion)))
  have ⟨M, ⟨d⟩, _⟩ := exists_deloopingExtension_of_isFusion.{0, 0, 1} ℂ
    (AbelianCocycleCategory ℂ VecG.semion)
  ⟨M, ⟨d⟩, (extension_simple_braiding_iff d (Units.mk0 Complex.I Complex.I_ne_zero)).2
    ⟨delta VecG.semion VecG.genTwo, VecG.single_simple _,
      HigherFusion.BraidedDeloopingSanity.braiding_gen⟩⟩

/-- The double braiding of the semion with itself is not the identity. -/
theorem doubleBraiding_semion_ne_id :
    (β_ (delta VecG.semion VecG.genTwo) (delta VecG.semion VecG.genTwo)).hom ≫
        (β_ (delta VecG.semion VecG.genTwo) (delta VecG.semion VecG.genTwo)).hom ≠ 𝟙 _ := by
  intro h
  set g := delta VecG.semion VecG.genTwo
  have hb : (β_ g g).hom = (VecG.semion.1.2 VecG.genTwo VecG.genTwo : ℂ) • 𝟙 _ :=
    VecG.braiding_single_self VecG.semion VecG.genTwo
  rw [VecG.semion_braid, if_pos ⟨rfl, rfl⟩] at hb
  rw [hb, Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul] at h
  have hg := VecG.isGroupOfSimples_single ℂ
    (groupCohomology.mulAbelianCocycles₃.toCocycle VecG.semion)
  have : Simple (g ⊗ g) := hg.simple_tensor (hg.simple VecG.genTwo) (hg.simple VecG.genTwo)
  have h3 := smul_id_injective_of_simple (g ⊗ g) (h.trans (one_smul ℂ _).symm)
  simp [VecG.imagUnit] at h3
  norm_num at h3

local instance : IsFusion ℂ (AbelianCocycleCategory ℂ VecG.semion) :=
  inferInstanceAs (IsFusion ℂ (VecG ℂ (groupCohomology.mulAbelianCocycles₃.toCocycle VecG.semion)))

/-- The inverse braiding of the semion induces another monoidal structure on the same module
categories, in which a simple endomorphism of the unit braids with itself by `-i`. It does not
extend the delooping of the semion. -/
theorem exists_isEmpty_deloopingExtension_semion :
    ∃ M : MonoidalBicategory
        (SemisimpleModuleCat.{0, 1} ℂ (AbelianCocycleCategory ℂ VecG.semion)ᴹᵒᵖ),
      IsEmpty (DeloopingExtension M) ∧
        ∃ f : M.tensorUnit.unit ⟶ M.tensorUnit.unit, Simple f ∧
          ((Supplements.endUnitBraided M).braiding f f).hom = -Complex.I • 𝟙 (f ≫ f) := by
  obtain ⟨M, ⟨d⟩, -⟩ := @exists_deloopingExtension_of_isFusion.{0, 0, 1} ℂ _ _ _
    (AbelianCocycleCategory ℂ VecG.semion) _ _ _ _ (reverseBraiding _) _ _ _
  let x := delta VecG.semion VecG.genTwo
  let c : ℂˣ := -Units.mk0 Complex.I Complex.I_ne_zero
  have hx : (β_ x x).inv = -Complex.I • 𝟙 (x ⊗ x) := by
    rw [← cancel_epi (β_ x x).hom, Iso.hom_inv_id,
      HigherFusion.BraidedDeloopingSanity.braiding_gen, Linear.smul_comp, Category.id_comp,
      smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  have hf := (@extension_simple_braiding_iff _ _ _ _ _ _ _ _ _ (reverseBraiding _) _ _ d c).2
    ⟨x, VecG.single_simple _, hx⟩
  refine ⟨M, ⟨fun e => ?_⟩, hf⟩
  obtain ⟨b, hb, h⟩ := (extension_simple_braiding_iff e c).1 hf
  have hg := VecG.isGroupOfSimples_single ℂ
    (groupCohomology.mulAbelianCocycles₃.toCocycle VecG.semion)
  obtain ⟨g, ⟨i⟩⟩ := hg.exists_iso b hb
  have : Simple (b ⊗ b) := hg.simple_tensor hb hb
  have h := smul_id_injective_of_simple (b ⊗ b)
    ((VecG.braiding_self_of_iso_single VecG.semion i).symm.trans h)
  rw [VecG.semion_braid] at h
  split_ifs at h with hs
  · norm_num [c, VecG.imagUnit, Complex.ext_iff] at h
  · norm_num [c, Complex.ext_iff] at h

/-- Over the semion the lineators do not commute with the balancings through the inverse
braiding. -/
theorem not_commutesThroughInverse_semion
    {M : MonoidalBicategory (SemisimpleModuleCat.{0, 1} ℂ (AbelianCocycleCategory ℂ VecG.semion)ᴹᵒᵖ)}
    (d : RelativeDeligneTensor M) :
    ¬ CommutesThroughInverse.{0, 0, 1} d (delta VecG.semion VecG.genTwo)
      (delta VecG.semion VecG.genTwo) :=
  fun h => doubleBraiding_semion_ne_id (doubleBraiding_eq_id_of_commutesThroughInverse d _ _ h)

end Semion

end TensorCat.RelativeDeligneTensorSanity
