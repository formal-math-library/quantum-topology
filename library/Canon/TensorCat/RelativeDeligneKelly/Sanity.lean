/-
Tests for the relative Deligne–Kelly tensor product.
-/
import Canon.Lemmas.SharedLemmasB.IndCompletions.RelativeProducts
import Canon.Lemmas.TensorCat.FiniteModules.RelativeDeligne
import Canon.Lemmas.TensorCat.RelativeDeligneUnit
import Canon.TensorCat.DeligneKelly
import Canon.TensorCat.RelativeDeligneKelly
import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
import Mathlib.CategoryTheory.Monoidal.Action.End
import Mathlib.CategoryTheory.Monoidal.FunctorCategory
import Canon.Lemmas.HigherFusion.GappedBoundary.FiniteModulesKelly

namespace TensorCat.RelativeDeligneKellySanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped ZeroObject

universe w v u

section

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]

/-- A relative Deligne–Kelly tensor product has a zero object: it has an initial object, and
an initial object of a category enriched in abelian groups is a zero object. -/
theorem hasZeroObject {B : BalancedFunctor k C M N P} (h : IsRelativeDeligneKellyProduct k B) :
    HasZeroObject P := by
  have := h.hasFiniteColimits
  exact hasZeroObject_of_hasInitial_object

/-- The factorization property: every balanced functor from `M × N` to a linear category
with finite colimits is isomorphic, as a balanced functor, to the universal one followed by
a right exact linear functor. -/
theorem exists_factorization {B : BalancedFunctor k C M N P}
    (h : IsRelativeDeligneKellyProduct k B) {L : Type u} [Category.{v} L] [Preadditive L]
    [Linear k L] [HasFiniteColimits L] (F : BalancedFunctor k C M N L) :
    ∃ (G : P ⥤ L) (hG : IsRightExactLinear k G), Nonempty (B.postcomp G hG ≅ F) := by
  have := h.isEquivalence L
  exact ⟨((B.postcompFunctor L).objPreimage F).obj,
    ((B.postcompFunctor L).objPreimage F).property,
    ⟨(B.postcompFunctor L).objObjPreimageIso F⟩⟩

/-- The objects `B (m, n)` detect natural transformations: two transformations between
right exact linear functors on a relative Deligne–Kelly tensor product that agree at these
objects are equal. -/
theorem natTrans_ext {B : BalancedFunctor k C M N P} (h : IsRelativeDeligneKellyProduct k B)
    {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L] [HasFiniteColimits L]
    {G G' : P ⥤ L} (hG : IsRightExactLinear k G) (hG' : IsRightExactLinear k G')
    (θ θ' : G ⟶ G')
    (hθ : ∀ (m : M) (n : N),
      θ.app ((B.functor.obj m).obj n) = θ'.app ((B.functor.obj m).obj n)) : θ = θ' := by
  have := h.isEquivalence L
  let a : (⟨G, hG⟩ : (rightExactLinear k P L).FullSubcategory) ⟶ ⟨G', hG'⟩ :=
    ObjectProperty.homMk θ
  let a' : (⟨G, hG⟩ : (rightExactLinear k P L).FullSubcategory) ⟶ ⟨G', hG'⟩ :=
    ObjectProperty.homMk θ'
  have e : (B.postcompFunctor L).map a = (B.postcompFunctor L).map a' := by
    apply BalancedFunctor.Hom.ext
    ext m n
    exact hθ m n
  exact congrArg (fun t => t.hom) ((B.postcompFunctor L).map_injective e)

/-- Every balanced transformation between two composites of a universal balanced functor
with right exact linear functors is induced by exactly one natural transformation of these
functors. -/
theorem existsUnique_natTrans {B : BalancedFunctor k C M N P}
    (h : IsRelativeDeligneKellyProduct k B) {L : Type u} [Category.{v} L] [Preadditive L]
    [Linear k L] [HasFiniteColimits L] {G G' : P ⥤ L} (hG : IsRightExactLinear k G)
    (hG' : IsRightExactLinear k G') (β : B.postcomp G hG ⟶ B.postcomp G' hG') :
    ∃! θ : G ⟶ G', ∀ (m : M) (n : N),
      θ.app ((B.functor.obj m).obj n) = (β.natTrans.app m).app n := by
  have := h.isEquivalence L
  obtain ⟨a, ha⟩ := (B.postcompFunctor L).map_surjective
    (show (B.postcompFunctor L).obj ⟨G, hG⟩ ⟶ (B.postcompFunctor L).obj ⟨G', hG'⟩ from β)
  refine ⟨a.hom, fun m n => ?_, fun θ hθ => ?_⟩
  · rw [← ha]
    rfl
  · refine natTrans_ext h hG hG' θ a.hom fun m n => ?_
    rw [hθ, ← ha]
    rfl

/-- The universal property does not depend on the balanced functor beyond its isomorphism
class. -/
theorem of_iso {B B' : BalancedFunctor k C M N P} (φ : B ≅ B')
    (h : IsRelativeDeligneKellyProduct k B) : IsRelativeDeligneKellyProduct k B' where
  hasFiniteColimits := h.hasFiniteColimits
  isEquivalence L _ _ _ _ := by
    have := h.isEquivalence L
    exact Functor.isEquivalence_of_iso (BalancedFunctor.postcompFunctorIsoOfIso φ L)

variable {P' : Type u} [Category.{v} P'] [Preadditive P'] [Linear k P']

/-- A universal balanced functor followed by a right exact linear equivalence is
universal. -/
theorem postcomp_of_isEquivalence {B : BalancedFunctor k C M N P}
    (h : IsRelativeDeligneKellyProduct k B) (G : P ⥤ P') [G.IsEquivalence]
    (hG : IsRightExactLinear k G) : IsRelativeDeligneKellyProduct k (B.postcomp G hG) where
  hasFiniteColimits := by
    have := h.hasFiniteColimits
    exact ⟨fun J _ _ => Adjunction.hasColimitsOfShape_of_equivalence G.inv⟩
  isEquivalence L _ _ _ _ := by
    have := h.isEquivalence L
    have := precompRightExactLinear_isEquivalence G hG L
    exact Functor.isEquivalence_of_iso (B.postcompPostcompFunctorIso G hG L).symm

/-- If a universal balanced functor followed by a right exact linear functor `G` is again
universal, then `G` is an equivalence of categories. -/
theorem isEquivalence_of_postcomp {B : BalancedFunctor k C M N P}
    (h : IsRelativeDeligneKellyProduct k B) (G : P ⥤ P') (hG : IsRightExactLinear k G)
    (h' : IsRelativeDeligneKellyProduct k (B.postcomp G hG)) : G.IsEquivalence := by
  have key : ∀ (L : Type u) [Category.{v} L] [Preadditive L] [Linear k L]
      [HasFiniteColimits L], (precompRightExactLinear G hG L).IsEquivalence := by
    intro L _ _ _ _
    have := h.isEquivalence L
    have := h'.isEquivalence L
    have : (precompRightExactLinear G hG L ⋙ B.postcompFunctor L).IsEquivalence :=
      Functor.isEquivalence_of_iso (B.postcompPostcompFunctorIso G hG L)
    exact Functor.isEquivalence_of_comp_right _ (B.postcompFunctor L)
  have := h.hasFiniteColimits
  have := h'.hasFiniteColimits
  have := key P
  have := key P'
  exact isEquivalence_of_precompRightExactLinear G hG inferInstance inferInstance inferInstance

/-- The relative Deligne–Kelly tensor product is unique up to equivalence: any two universal
balanced functors out of `M × N` differ by a right exact linear equivalence between their
targets. -/
theorem exists_equivalence {B : BalancedFunctor k C M N P} {B' : BalancedFunctor k C M N P'}
    (h : IsRelativeDeligneKellyProduct k B) (h' : IsRelativeDeligneKellyProduct k B') :
    ∃ (e : P ≌ P') (he : IsRightExactLinear k e.functor),
      Nonempty (B.postcomp e.functor he ≅ B') := by
  have := h'.hasFiniteColimits
  obtain ⟨G, hG, ⟨φ⟩⟩ := exists_factorization h B'
  have : G.IsEquivalence := isEquivalence_of_postcomp h G hG (of_iso φ.symm h')
  exact ⟨G.asEquivalence, hG, ⟨φ⟩⟩

/-- A universal balanced functor into a category with a nonzero object, followed by a zero
functor, is a balanced functor that is not universal. -/
theorem not_isRelativeDeligneKellyProduct_postcomp_const {B : BalancedFunctor k C M N P}
    (h : IsRelativeDeligneKellyProduct k B) {p : P} (hp : ¬ IsZero p) {z : P} (hz : IsZero z) :
    ¬ IsRelativeDeligneKellyProduct k
      (B.postcomp ((Functor.const P).obj z) (isRightExactLinear_const_of_isZero hz)) := by
  intro h'
  have := isEquivalence_of_postcomp h _ _ h'
  refine hp ((IsZero.iff_id_eq_zero p).2 (((Functor.const P).obj z).map_injective ?_))
  exact hz.eq_of_src _ _

/-- A universal balanced functor vanishes at no pair of objects at which some balanced
functor to a linear category with finite colimits does not vanish. -/
theorem not_isZero_obj {B : BalancedFunctor k C M N P} (h : IsRelativeDeligneKellyProduct k B)
    {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L] [HasFiniteColimits L]
    (F : BalancedFunctor k C M N L) {m : M} {n : N} (hF : ¬ IsZero ((F.functor.obj m).obj n)) :
    ¬ IsZero ((B.functor.obj m).obj n) := by
  intro hB
  obtain ⟨G, hG, ⟨e⟩⟩ := exists_factorization h F
  have := hG.1
  exact hF ((G.map_isZero hB).of_iso
    (((BalancedFunctor.functorIso e).app m).app n).symm)

/-- A relative Deligne–Kelly tensor product that is an abelian category is a relative
Deligne tensor product: the linear abelian categories are among the linear categories with
finite colimits. -/
theorem isRelativeDeligneProduct_of_abelian {B : BalancedFunctor k C M N P}
    (h : IsRelativeDeligneKellyProduct k B)
    (hP : ∃ a : Abelian P, a.toPreadditive = ‹Preadditive P›) :
    IsRelativeDeligneProduct k B where
  abelian := hP
  isEquivalence L _ _ _ := h.isEquivalence L

end

section unitLaws

open scoped MonoidalLeftAction MonoidalRightAction

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C]

/-- The left unit law `C ⊠_C N ≃ N`: the action functor `C × N → N` of a left `C`-module
category `N` with finite colimits, the action being right exact and linear in each variable,
exhibits `N` as a relative Deligne–Kelly tensor product of `C` and `N` over `C`. -/
theorem isRelativeDeligneKellyProduct_ofLeftAction {N : Type u} [Category.{v} N]
    [Preadditive N] [Linear k N] [HasFiniteColimits N] [MonoidalLeftAction C N]
    (h : IsRightExactBilinear k (MonoidalLeftAction.curriedAction C N)) :
    IsRelativeDeligneKellyProduct k (BalancedFunctor.ofLeftAction k C N h) where
  hasFiniteColimits := inferInstance
  isEquivalence _ _ _ _ _ := BalancedFunctor.ofLeftAction_postcompFunctor_isEquivalence h

/-- The right unit law `M ⊠_C C ≃ M`: the action functor `M × C → M` of a right `C`-module
category `M` with finite colimits, the action being right exact and linear in each variable,
exhibits `M` as a relative Deligne–Kelly tensor product of `M` and `C` over `C`. -/
theorem isRelativeDeligneKellyProduct_ofRightAction {M : Type u} [Category.{v} M]
    [Preadditive M] [Linear k M] [HasFiniteColimits M] [MonoidalRightAction C M]
    (h : IsRightExactBilinear k (MonoidalRightAction.curriedAction C M)) :
    IsRelativeDeligneKellyProduct k (BalancedFunctor.ofRightAction k C M h) where
  hasFiniteColimits := inferInstance
  isEquivalence _ _ _ _ _ := BalancedFunctor.ofRightAction_postcompFunctor_isEquivalence h

/-- The regular bimodule: for a linear monoidal category `C` with finite colimits whose
tensor product is right exact and linear in each variable, the tensor product `C × C → C`,
balanced by the associator, exhibits `C` as the relative Deligne–Kelly tensor product of `C`
with itself over `C`. -/
theorem exists_isRelativeDeligneKellyProduct_curriedTensor [HasFiniteColimits C]
    (h : IsRightExactBilinear k (curriedTensor C)) :
    ∃ (B : BalancedFunctor k C C C C) (e : B.functor ≅ curriedTensor C),
      (∀ X Y Z : C, (B.balancing X Y Z).hom ≫ (e.hom.app X).app (Y ⊗ Z) =
        (e.hom.app (X ⊗ Y)).app Z ≫ (α_ X Y Z).hom) ∧ IsRelativeDeligneKellyProduct k B := by
  refine ⟨BalancedFunctor.ofLeftAction k C C h, Iso.refl _, fun X Y Z => ?_,
    isRelativeDeligneKellyProduct_ofLeftAction h⟩
  change (α_ X Y Z).hom ≫ 𝟙 _ = 𝟙 _ ≫ (α_ X Y Z).hom
  rw [Category.comp_id, Category.id_comp]

/-- The regular bimodule of a rigid category, such as a fusion category: if `C` is rigid with
finite colimits and its tensor product is additive and `k`-linear on morphisms, then the
tensor product `C × C → C`, balanced by the associator, exhibits `C` as the relative
Deligne–Kelly tensor product of `C` with itself over `C`. -/
theorem exists_isRelativeDeligneKellyProduct_of_rigid [HasFiniteColimits C]
    [MonoidalPreadditive C] [MonoidalLinear k C] (h : Nonempty (RigidCategory C)) :
    ∃ (B : BalancedFunctor k C C C C) (e : B.functor ≅ curriedTensor C),
      (∀ X Y Z : C, (B.balancing X Y Z).hom ≫ (e.hom.app X).app (Y ⊗ Z) =
        (e.hom.app (X ⊗ Y)).app Z ≫ (α_ X Y Z).hom) ∧ IsRelativeDeligneKellyProduct k B :=
  exists_isRelativeDeligneKellyProduct_curriedTensor
    (isRightExactBilinear_curriedTensor_of_rigid k C h)

/-- The tensor product `Vect × Vect → Vect` of finite-dimensional vector spaces, balanced by
the associator, is a relative Deligne–Kelly tensor product of `Vect` with itself over
`Vect`. -/
theorem exists_isRelativeDeligneKellyProduct_tensor_vect (k : Type w) [Field k] :
    ∃ (B : BalancedFunctor k (FGModuleCat.{w} k) (FGModuleCat.{w} k) (FGModuleCat.{w} k)
        (FGModuleCat.{w} k)) (e : B.functor ≅ curriedTensor (FGModuleCat.{w} k)),
      (∀ X Y Z : FGModuleCat.{w} k,
        (B.balancing X Y Z).hom ≫ (e.hom.app X).app (Y ⊗ Z) =
          (e.hom.app (X ⊗ Y)).app Z ≫ (α_ X Y Z).hom) ∧
        IsRelativeDeligneKellyProduct k B :=
  exists_isRelativeDeligneKellyProduct_of_rigid fgModuleCat_nonempty_rigidCategory

/-- A balanced functor `Vect × Vect → Vect` that vanishes at the pair of one-dimensional
spaces is not a relative Deligne–Kelly tensor product of `Vect` with itself over `Vect`:
the tensor product, which does not vanish there, would factor through it. -/
theorem not_isRelativeDeligneKellyProduct_of_isZero_vect (k : Type w) [Field k]
    (B : BalancedFunctor k (FGModuleCat.{w} k) (FGModuleCat.{w} k) (FGModuleCat.{w} k)
      (FGModuleCat.{w} k))
    (hB : IsZero ((B.functor.obj (𝟙_ (FGModuleCat.{w} k))).obj (𝟙_ (FGModuleCat.{w} k)))) :
    ¬ IsRelativeDeligneKellyProduct k B := by
  intro h
  obtain ⟨T, e, -, -⟩ := exists_isRelativeDeligneKellyProduct_tensor_vect k
  have : Simple (FGModuleCat.of k k) := fgModuleCat_simple_field
  refine not_isZero_obj h T (fun hT => ?_) hB
  have h1 : IsZero (𝟙_ (FGModuleCat.{w} k) ⊗ 𝟙_ (FGModuleCat.{w} k)) :=
    hT.of_iso ((e.app _).app _).symm
  exact Simple.not_isZero (FGModuleCat.of k k) (h1.of_iso (λ_ (𝟙_ (FGModuleCat.{w} k))).symm)

/-- There is a balanced functor `Vect × Vect → Vect` that is not a relative Deligne–Kelly
tensor product: one that sends every pair of spaces to a zero object. -/
theorem exists_not_isRelativeDeligneKellyProduct_vect (k : Type w) [Field k] :
    ∃ B : BalancedFunctor k (FGModuleCat.{w} k) (FGModuleCat.{w} k) (FGModuleCat.{w} k)
        (FGModuleCat.{w} k),
      (∀ X Y : FGModuleCat.{w} k, IsZero ((B.functor.obj X).obj Y)) ∧
        ¬ IsRelativeDeligneKellyProduct k B := by
  obtain ⟨T, -, -, -⟩ := exists_isRelativeDeligneKellyProduct_tensor_vect k
  refine ⟨T.postcomp ((Functor.const _).obj (0 : FGModuleCat.{w} k))
    (isRightExactLinear_const_of_isZero (isZero_zero _)), fun X Y => isZero_zero _, ?_⟩
  exact not_isRelativeDeligneKellyProduct_of_isZero_vect k _ (isZero_zero _)

end unitLaws

section overVect

open scoped MonoidalLeftAction MonoidalRightAction

variable {k : Type w} [Field k]

/-- Over vector spaces a relative Deligne–Kelly tensor product is a Deligne–Kelly tensor
product of the underlying linear categories, when `Vect` acts on both categories by functors
that are right exact and linear in each variable: every functor of two variables that is
right exact and linear in each variable then has a balancing, and every natural
transformation is balanced. -/
theorem isDeligneKellyProduct_of_vect {M : Type (w + 1)} [Category.{w} M] [Preadditive M]
    [Linear k M] [MonoidalRightAction (FGModuleCat.{w} k) M] {N : Type (w + 1)}
    [Category.{w} N] [Preadditive N] [Linear k N] [MonoidalLeftAction (FGModuleCat.{w} k) N]
    {P : Type (w + 1)} [Category.{w} P] [Preadditive P] [Linear k P]
    (hM : IsRightExactBilinear k (MonoidalRightAction.curriedAction (FGModuleCat.{w} k) M))
    (hN : IsRightExactBilinear k (MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) N))
    (B : BalancedFunctor k (FGModuleCat.{w} k) M N P) (h : IsRelativeDeligneKellyProduct k B) :
    IsDeligneKellyProduct k B.functor where
  hasFiniteColimits := h.hasFiniteColimits
  rexBifunctor := B.isRightExactBilinear
  isEquivalence L _ _ _ _ := by
    have := h.isEquivalence L
    let Φ := postcompBilinear k L B.functor B.isRightExactBilinear
    let Ψ := B.postcompFunctor L
    have hΦ : Φ.IsEquivalence := by
      refine { faithful := ⟨?_⟩, full := ⟨?_⟩, essSurj := ⟨?_⟩ }
      · intro G G' θ θ' e
        apply Ψ.map_injective
        apply BalancedFunctor.Hom.ext
        exact congrArg (fun t => t.hom) e
      · intro G G' β
        obtain ⟨θ, hθ⟩ := Ψ.map_surjective
          (show Ψ.obj G ⟶ Ψ.obj G' from
            ⟨β.hom, fun m c n =>
              FiniteModules.balancing_comm_of_natTrans hM (Ψ.obj G) (Ψ.obj G') β.hom m c n⟩)
        exact ⟨θ, ObjectProperty.hom_ext _ (congrArg (fun t => t.natTrans) hθ)⟩
      · intro Y
        let F : BalancedFunctor k (FGModuleCat.{w} k) M N L :=
          FiniteModules.vectBalancedFunctor hM hN Y.property
        exact ⟨Ψ.objPreimage F, ⟨ObjectProperty.isoMk _
          (BalancedFunctor.functorIso (Ψ.objObjPreimageIso F))⟩⟩
    exact Φ.asEquivalence.core.isEquivalence_functor

attribute [local instance] FiniteModules.vectRightAction FiniteModules.vectLeftAction in
/-- Modules over algebras: for finite-dimensional algebras `A` and `B` over `k`, the tensor product
over `k` of finitely generated modules, with values in the finitely generated modules over `A ⊗ B`,
is a relative Deligne–Kelly tensor product over vector spaces. -/
theorem isRelativeDeligneKellyProduct_tensor_modules (k : Type w) [Field k] (A B : Type w) [Ring A]
    [Ring B] [Algebra k A] [Algebra k B] [Module.Finite k A] [Module.Finite k B] :
    IsRelativeDeligneKellyProduct k (FiniteModules.tensorBalanced k A B) :=
  HigherFusion.isRelativeDeligneKellyProduct_tensorBalanced k A B

end overVect

section orthogonalActions

open scoped MonoidalLeftAction MonoidalRightAction

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]

/-- If an object `c` of `C` acts on `M` as the identity and on `N` as zero, every balanced
functor on `M × N` vanishes: `F (m, n) ≅ F (m ⊙ᵣ c, n) ≅ F (m, c ⊙ₗ n)`. -/
theorem isZero_obj_of_orthogonal_actions (F : BalancedFunctor k C M N P) {c : C}
    (hM : ∀ m : M, Nonempty (m ⊙ᵣ c ≅ m)) (hN : ∀ n : N, IsZero (c ⊙ₗ n)) (m : M) (n : N) :
    IsZero ((F.functor.obj m).obj n) := by
  obtain ⟨i⟩ := hM m
  have := (F.isRightExactBilinear.1 m).1
  exact (((F.functor.obj m).map_isZero (hN n)).of_iso (F.balancing m c n)).of_iso
    ((F.functor.mapIso i.symm).app n)

/-- If an object `c` of `C` acts on `M` as the identity and on `N` as zero, the relative
Deligne–Kelly tensor product of `M` and `N` over `C` is the zero category. -/
theorem iff_forall_isZero_of_orthogonal_actions (B : BalancedFunctor k C M N P) {c : C}
    (hM : ∀ m : M, Nonempty (m ⊙ᵣ c ≅ m)) (hN : ∀ n : N, IsZero (c ⊙ₗ n)) :
    IsRelativeDeligneKellyProduct k B ↔ Nonempty P ∧ ∀ X : P, IsZero X := by
  constructor
  · intro h
    have := h.hasFiniteColimits
    have e : 𝟙 (𝟭 P) = 0 := natTrans_ext h isRightExactLinear_id isRightExactLinear_id _ _
      fun m n => (isZero_obj_of_orthogonal_actions B hM hN m n).eq_of_src _ _
    obtain ⟨Z, -⟩ := (hasZeroObject h).zero
    exact ⟨⟨Z⟩, fun X => (IsZero.iff_id_eq_zero X).2 (congrArg (fun t => t.app X) e)⟩
  · rintro ⟨⟨X₀⟩, hP⟩
    refine ⟨⟨fun J _ _ => ⟨fun F => ⟨⟨⟨⟨X₀, ⟨fun _ => 0, fun _ _ _ => (hP _).eq_of_src _ _⟩⟩,
      ⟨fun _ => 0, fun _ _ => (hP _).eq_of_src _ _, fun _ _ _ => (hP _).eq_of_src _ _⟩⟩⟩⟩⟩⟩,
      fun L _ _ _ _ => ?_⟩
    have hG (G : (rightExactLinear k P L).FullSubcategory) (X : P) : IsZero (G.obj.obj X) := by
      have := G.property.1
      exact G.obj.map_isZero (hP X)
    refine ⟨⟨fun {G G'} θ θ' _ => ?_⟩, ⟨fun {G G'} β => ?_⟩, ⟨fun F => ?_⟩⟩
    · apply ObjectProperty.hom_ext
      ext X
      exact (hG G X).eq_of_src _ _
    · refine ⟨ObjectProperty.homMk 0, ?_⟩
      apply BalancedFunctor.Hom.ext
      ext m n
      exact (hG G _).eq_of_src _ _
    · have : HasZeroObject L := hasZeroObject_of_hasInitial_object
      have hF := isZero_obj_of_orthogonal_actions F hM hN
      exact ⟨⟨(Functor.const P).obj 0, isRightExactLinear_const_of_isZero (isZero_zero L)⟩,
        ⟨BalancedFunctor.isoMk (NatIso.ofComponents (fun m => NatIso.ofComponents
          (fun n => (isZero_zero L).iso (hF m n)) fun _ => (isZero_zero L).eq_of_src _ _)
          fun _ => by ext n; exact (isZero_zero L).eq_of_src _ _)
          fun m c n => (isZero_zero L).eq_of_src _ _⟩⟩

/-- The action matters: let pairs of finite-dimensional vector spaces act on `Vect` through
their first entry from the right and through their second entry from the left. The relative
Deligne–Kelly tensor product of `Vect` with itself over pairs is then the zero category, while
over `Vect` it is `Vect`. -/
theorem exists_isRelativeDeligneKellyProduct_forall_isZero (k : Type w) [Field k] :
    ∃ (_ : MonoidalRightAction (Discrete WalkingPair ⥤ FGModuleCat.{w} k) (FGModuleCat.{w} k))
      (_ : MonoidalLeftAction (Discrete WalkingPair ⥤ FGModuleCat.{w} k) (FGModuleCat.{w} k)),
      (∀ (V : FGModuleCat.{w} k) (X : Discrete WalkingPair ⥤ FGModuleCat.{w} k),
        V ⊙ᵣ X = V ⊗ X.obj ⟨.left⟩ ∧ X ⊙ₗ V = X.obj ⟨.right⟩ ⊗ V) ∧
      ∃ (P : Type (w + 1)) (_ : Category.{w} P) (_ : Preadditive P) (_ : Linear k P)
        (B : BalancedFunctor k (Discrete WalkingPair ⥤ FGModuleCat.{w} k) (FGModuleCat.{w} k)
          (FGModuleCat.{w} k) P),
        IsRelativeDeligneKellyProduct k B ∧ ∀ X : P, IsZero X := by
  let W := Discrete WalkingPair ⥤ FGModuleCat.{w} k
  let E (j : Discrete WalkingPair) : W ⥤ FGModuleCat.{w} k := (evaluation _ _).obj j
  let hE (j : Discrete WalkingPair) : (E j).Monoidal := Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _ }
  let := endofunctorMonoidalCategory (FGModuleCat.{w} k)
  let hR : MonoidalRightAction W (FGModuleCat.{w} k) :=
    MonoidalRightAction.actionOfMonoidalFunctorToEndofunctor
      (E ⟨.left⟩ ⋙ MonoidalRightAction.curriedAction (FGModuleCat.{w} k) (FGModuleCat.{w} k))
  let hL : MonoidalLeftAction W (FGModuleCat.{w} k) :=
    MonoidalLeftAction.actionOfMonoidalFunctorToEndofunctorMop
      (E ⟨.right⟩ ⋙ MonoidalLeftAction.curriedActionMop (FGModuleCat.{w} k) (FGModuleCat.{w} k))
  refine ⟨hR, hL, fun _ _ => ⟨rfl, rfl⟩,
    ObjectProperty.FullSubcategory fun X : FGModuleCat.{w} k => IsZero X,
    inferInstance, inferInstance, inferInstance, ?_⟩
  have hP (X : ObjectProperty.FullSubcategory fun X : FGModuleCat.{w} k => IsZero X) :
      IsZero X :=
    (IsZero.iff_id_eq_zero X).2 (ObjectProperty.hom_ext _ (X.property.eq_of_src _ _))
  let Z : ObjectProperty.FullSubcategory fun X : FGModuleCat.{w} k => IsZero X :=
    ⟨0, isZero_zero _⟩
  let B : BalancedFunctor k W (FGModuleCat.{w} k) (FGModuleCat.{w} k)
      (ObjectProperty.FullSubcategory fun X : FGModuleCat.{w} k => IsZero X) :=
    { functor := (Functor.const _).obj ((Functor.const _).obj Z)
      isRightExactBilinear := ⟨fun _ => isRightExactLinear_const_of_isZero (hP Z),
        fun _ => isRightExactLinear_const_of_isZero (hP Z)⟩
      balancing := fun _ _ _ => Iso.refl Z
      balancing_naturality := fun _ _ _ => (hP Z).eq_of_src _ _
      pentagon := fun _ _ _ _ => (hP Z).eq_of_src _ _
      triangle := fun _ _ => (hP Z).eq_of_src _ _ }
  refine ⟨B, (iff_forall_isZero_of_orthogonal_actions B (c := pair (𝟙_ _) 0)
    (fun V => ⟨ρ_ V⟩) fun V => ?_).2 ⟨⟨Z⟩, hP⟩, hP⟩
  exact (tensorRight V).map_isZero (isZero_zero _)

end orthogonalActions

section presentable

open SharedLemmasB SharedLemmasB.IndCompletions

open scoped MonoidalLeftAction MonoidalRightAction

variable {k : Type u} [Field k]
variable {C : Type (u + 1)} [Category.{u} C] [MonoidalCategory C]
  [(ObjectProperty.isFinitelyPresentable.{u} C).IsMonoidal] [IsLocallyFinitelyPresentable.{u} C]
variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
  [IsCompactRightAction C M] [IsLocallyFinitelyPresentable.{u} M]
variable {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
  [IsCompactLeftAction C N] [IsLocallyFinitelyPresentable.{u} N]
variable {Q₀ : Type (u + 1)} [Category.{u} Q₀] [Preadditive Q₀] [Linear k Q₀] [HasFiniteColimits Q₀]
variable {Q : Type (u + 1)} [Category.{u} Q] [Preadditive Q] [Linear k Q]
  [IsLocallyPresentable.{u} Q]

attribute [local instance] rightActionOnCompact leftActionOnCompact

/-- The link with the relative Deligne–Kelly tensor product of presentable categories: it is the
ind-completion of this one. When `B₀`, defined on the compact objects of `M` and `N`, is a relative
tensor product over the compact objects of `C`, its cocontinuous extension `B` with values in the
ind-completion is a relative tensor product of presentable categories over `C`. -/
theorem isRelativeDeligneKellyProduct_indCompletion
    [∀ c : C, PreservesColimitsOfSize.{u, u} (MonoidalRightAction.actionRight M c)]
    [∀ m : M, PreservesColimitsOfSize.{u, u} (MonoidalRightAction.actionLeft C m)] {K : Q₀ ⥤ Q}
    (hK : PrTensor.IsIndCompletion K) (hK' : IsRightExactLinear k K)
    {B₀ : BalancedFunctor k (Compact C) (Compact M) (Compact N) Q₀}
    (h : IsRelativeDeligneKellyProduct k B₀) {B : BalancedFunctor k C M N Q}
    (hB : PrTensor.IsCocontinuousBilinear k B.functor)
    (e : (restrictBalanced C M N Q).obj ⟨B, hB⟩ ≅ B₀.postcomp K hK') :
    PrTensor.IsRelativeDeligneKellyProduct k B :=
  isRelativeDeligneKellyProduct_of_restriction hB hK hK' e h

end presentable

end TensorCat.RelativeDeligneKellySanity
