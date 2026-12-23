/-
Tests for the relative Deligne tensor product as a universal balanced functor.
-/
import Canon.Lemmas.TensorCat.FiniteModules.RelativeDeligne
import Canon.Lemmas.TensorCat.RelativeDeligneUnit
import Canon.Lemmas.TensorCat.RigidBilinear
import Canon.Lemmas.TensorCat.Vec
import Canon.TensorCat.RelativeDeligneTensorProduct

namespace TensorCat.IsRelativeDeligneTensorProductSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction ZeroObject TensorProduct

universe w v u

section universal

variable {k : Type w} [Field k] {T : Type u} [Category.{v} T] [MonoidalCategory T]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction T M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction T N]
variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]

/-- The condition is that of `IsRelativeDeligneProduct`, the relative Deligne tensor product of
Douglas, Schommer-Pries and Snyder. -/
theorem iff_isRelativeDeligneProduct (B : BalancedFunctor k T M N P) :
    IsRelativeDeligneTensorProduct k B ↔ IsRelativeDeligneProduct k B :=
  ⟨fun h => ⟨h.1, fun L _ _ _ => h.2 L⟩, fun h => ⟨h.abelian, fun L _ _ _ => h.isEquivalence L⟩⟩

/-- The category of a relative Deligne tensor product is abelian. -/
theorem nonempty_abelian {B : BalancedFunctor k T M N P}
    (h : IsRelativeDeligneTensorProduct k B) : Nonempty (Abelian P) :=
  ⟨h.1.choose⟩

/-- The balanced functor `B` is universal: every balanced functor from `M × N` to a linear
abelian category is, up to an isomorphism of balanced functors, `B` followed by a right
exact linear functor. -/
theorem exists_factorization {B : BalancedFunctor k T M N P}
    (h : IsRelativeDeligneTensorProduct k B) {L : Type u} [Category.{v} L] [Abelian L]
    [Linear k L] (F : BalancedFunctor k T M N L) :
    ∃ (G : P ⥤ L) (hG : IsRightExactLinear k G), Nonempty (B.postcomp G hG ≅ F) := by
  have := h.2 L
  exact ⟨((B.postcompFunctor L).objPreimage F).obj,
    ((B.postcompFunctor L).objPreimage F).property,
    ⟨(B.postcompFunctor L).objObjPreimageIso F⟩⟩

/-- The factorization through `B` is unique up to isomorphism. -/
theorem factorization_unique {B : BalancedFunctor k T M N P}
    (h : IsRelativeDeligneTensorProduct k B) {L : Type u} [Category.{v} L] [Abelian L]
    [Linear k L] {G G' : P ⥤ L} (hG : IsRightExactLinear k G) (hG' : IsRightExactLinear k G')
    (e : B.postcomp G hG ≅ B.postcomp G' hG') : Nonempty (G ≅ G') := by
  have := h.2 L
  exact ⟨(rightExactLinear k P L).ι.mapIso
    ((B.postcompFunctor L).preimageIso (X := ⟨G, hG⟩) (Y := ⟨G', hG'⟩) e)⟩

/-- The relative Deligne tensor product is determined up to equivalence: two universal
balanced functors out of `M × N` differ by a right exact linear equivalence of their
targets. -/
theorem exists_equivalence {P' : Type u} [Category.{v} P'] [Preadditive P'] [Linear k P']
    {B : BalancedFunctor k T M N P} {B' : BalancedFunctor k T M N P'}
    (h : IsRelativeDeligneTensorProduct k B) (h' : IsRelativeDeligneTensorProduct k B') :
    ∃ (e : P ≌ P') (he : IsRightExactLinear k e.functor),
      Nonempty (B.postcomp e.functor he ≅ B') :=
  IsRelativeDeligneProduct.exists_equivalence ((iff_isRelativeDeligneProduct B).mp h)
    ((iff_isRelativeDeligneProduct B').mp h')

/-- A universal balanced functor does not vanish at a pair of objects at which some balanced
functor to a linear abelian category does not vanish. -/
theorem not_isZero_obj {B : BalancedFunctor k T M N P} (h : IsRelativeDeligneTensorProduct k B)
    {L : Type u} [Category.{v} L] [Abelian L] [Linear k L] (F : BalancedFunctor k T M N L)
    {m : M} {n : N} (hF : ¬ IsZero ((F.functor.obj m).obj n)) :
    ¬ IsZero ((B.functor.obj m).obj n) := by
  intro hB
  obtain ⟨G, hG, ⟨e⟩⟩ := exists_factorization h F
  have := hG.1
  exact hF ((G.map_isZero hB).of_iso (((BalancedFunctor.functorIso e).app m).app n).symm)

end universal

section unit

variable {k : Type w} [Field k] {T : Type u} [Category.{v} T] [MonoidalCategory T]
variable [Preadditive T] [Linear k T]

/-- The unit law `T ⊠_T N ≃ N`: for a left `T`-module category `N` that is abelian, with an
action that is right exact and linear in each variable, the action functor `T × N → N`,
balanced by the associativity constraint of the action, exhibits `N` as the relative Deligne
tensor product of `T` and `N`. It holds for every `T`, which tells the relative product from
the Deligne product that forgets the balancing: that one is `N` only over vector spaces. -/
theorem isRelativeDeligneTensorProduct_ofLeftAction {N : Type u} [Category.{v} N] [Abelian N]
    [Linear k N] [MonoidalLeftAction T N]
    (h : IsRightExactBilinear k (MonoidalLeftAction.curriedAction T N)) :
    IsRelativeDeligneTensorProduct k (BalancedFunctor.ofLeftAction k T N h) :=
  (iff_isRelativeDeligneProduct _).mpr (isRelativeDeligneProduct_ofLeftAction h ⟨inferInstance, rfl⟩)

end unit

section vect

/-- The tensor product of finite-dimensional vector spaces over a field `k`, as a balanced
functor for the action of the category of these spaces on itself on both sides. -/
noncomputable def tensorVect (k : Type w) [Field k] :
    BalancedFunctor k (FGModuleCat.{w} k) (FGModuleCat.{w} k) (FGModuleCat.{w} k)
      (FGModuleCat.{w} k) :=
  BalancedFunctor.ofLeftAction k (FGModuleCat.{w} k) (FGModuleCat.{w} k)
    (isRightExactBilinear_curriedTensor_of_rigid k _ fgModuleCat_nonempty_rigidCategory)

/-- The functor of two variables of `tensorVect` is the tensor product. -/
theorem tensorVect_obj_obj (X Y : FGModuleCat.{0} ℚ) :
    ((tensorVect ℚ).functor.obj X).obj Y = X ⊗ Y :=
  rfl

/-- The balancing of `tensorVect` is the associator. -/
theorem tensorVect_balancing (X Y Z : FGModuleCat.{0} ℚ) :
    (tensorVect ℚ).balancing X Y Z = α_ X Y Z :=
  rfl

/-- The tensor product of finite-dimensional rational vector spaces, balanced by the
associator, exhibits the category of these spaces as its own relative Deligne tensor square
over itself. -/
theorem isRelativeDeligneTensorProduct_tensorVect :
    IsRelativeDeligneTensorProduct ℚ (tensorVect ℚ) :=
  (iff_isRelativeDeligneProduct _).mpr (isRelativeDeligneProduct_ofLeftAction _ ⟨inferInstance, rfl⟩)

/-- A balanced functor on pairs of finite-dimensional rational vector spaces that vanishes
at the pair of one-dimensional spaces is not a relative Deligne tensor product. -/
theorem not_isRelativeDeligneTensorProduct_of_isZero
    (B : BalancedFunctor ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ)
      (FGModuleCat.{0} ℚ))
    (hB : IsZero ((B.functor.obj (𝟙_ (FGModuleCat.{0} ℚ))).obj (𝟙_ (FGModuleCat.{0} ℚ)))) :
    ¬ IsRelativeDeligneTensorProduct ℚ B := by
  intro h
  refine not_isZero_obj h (tensorVect ℚ) (fun hz => ?_) hB
  have h0 : IsZero (𝟙_ (FGModuleCat.{0} ℚ)) :=
    IsZero.of_iso hz (λ_ (𝟙_ (FGModuleCat.{0} ℚ))).symm
  rw [fgModuleCat_isZero_iff_finrank] at h0
  have h1 : Module.finrank ℚ (𝟙_ (FGModuleCat.{0} ℚ)) = 1 := Module.finrank_self ℚ
  omega

/-- Not every balanced functor into an abelian category is a relative Deligne tensor
product: the zero functor on pairs of finite-dimensional rational vector spaces is not. -/
theorem exists_not_isRelativeDeligneTensorProduct :
    ∃ B : BalancedFunctor ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ)
        (FGModuleCat.{0} ℚ), ¬ IsRelativeDeligneTensorProduct ℚ B :=
  ⟨(tensorVect ℚ).postcomp ((Functor.const _).obj (0 : FGModuleCat.{0} ℚ))
      (isRightExactLinear_const_of_isZero (isZero_zero _)),
    not_isRelativeDeligneTensorProduct_of_isZero _ (isZero_zero _)⟩

end vect

section algebras

attribute [local instance] FiniteModules.vectRightAction FiniteModules.vectLeftAction

/-- Over vector spaces: for finite-dimensional algebras `A` and `B` over a field `k`, the
finitely generated modules over `A ⊗ B` are a relative Deligne tensor product over the
finite-dimensional vector spaces of the modules over `A` and the modules over `B`, by a
balanced functor that sends the pair of regular modules to the regular module. -/
theorem exists_isRelativeDeligneTensorProduct_fgModuleCat (k : Type w) [Field k] (A B : Type w)
    [Ring A] [Ring B] [Algebra k A] [Algebra k B] [Module.Finite k A] [Module.Finite k B] :
    ∃ F : BalancedFunctor k (FGModuleCat.{w} k) (FGModuleCat.{w} A) (FGModuleCat.{w} B)
        (FGModuleCat.{w} (A ⊗[k] B)),
      Nonempty ((F.functor.obj (FGModuleCat.of A A)).obj (FGModuleCat.of B B) ≅
        FGModuleCat.of (A ⊗[k] B) (A ⊗[k] B)) ∧ IsRelativeDeligneTensorProduct k F :=
  ⟨FiniteModules.tensorBalanced k A B, ⟨FiniteModules.tensorRingIso k A B⟩,
    (iff_isRelativeDeligneProduct _).mpr
      (FiniteModules.isRelativeDeligneProduct_tensorBalanced k A B)⟩

end algebras

end TensorCat.IsRelativeDeligneTensorProductSanity
