/-
Tests for the relative Deligne–Kelly tensor product as a datum.
-/
import Canon.Lemmas.PrTensor.Bimodule
import Canon.Lemmas.PrTensor.CompactProjective
import Canon.Lemmas.PrTensor.LinearFunctorExamples
import Canon.Lemmas.PrTensor.Tensor
import Canon.PrTensor.RelativeProduct
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects

/-!
# Tests for `Canon.PrTensor.RelativeProduct`

* The unit laws: a locally presentable left module category `N` over `C` is a relative product
  `C ⊠_C N`, through its action functor; likewise `M ⊠_C C` is `M`. This holds for the module
  categories of the presentable setting, and for vector spaces it gives the tensor product.
* The universal property: factorization of cocontinuous balanced functors, natural
  transformations out of a relative product, uniqueness of the product up to equivalence.
* What fails: a universal functor on vector spaces does not vanish at the pair of lines, so
  the zero functor belongs to no relative product.
-/

namespace PrTensor.RelativeProductSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

open scoped MonoidalLeftAction MonoidalRightAction ZeroObject

universe u

/-! ### The unit laws -/

section Unit

variable {k : Type u} [Field k]
variable {C : Type (u + 1)} [Category.{u} C] [MonoidalCategory C] [Preadditive C] [Linear k C]

/-- The left unit law `C ⊠_C N ≃ N` as a relative product: a locally presentable left module
category `N`, with action cocontinuous and linear in each variable, and its action functor
`C × N → N`, balanced by the associator of the action. -/
def unitLeft (N : Type (u + 1)) [Category.{u} N] [Preadditive N] [Linear k N]
    [MonoidalLeftAction C N] (hN : IsLocallyPresentable.{u} N)
    (h : IsCocontinuousBilinear k (MonoidalLeftAction.curriedAction C N)) :
    RelativeDeligneKellyProduct k C C N :=
  ⟨N, BalancedFunctor.ofLeftAction k C N h.isRightExactBilinear,
    isRelativeDeligneKellyProduct_ofLeftAction hN h⟩

/-- The right unit law `M ⊠_C C ≃ M` as a relative product: a locally presentable right module
category `M` and its action functor `M × C → M`, balanced by the inverse associator. -/
def unitRight (M : Type (u + 1)) [Category.{u} M] [Preadditive M] [Linear k M]
    [MonoidalRightAction C M] (hM : IsLocallyPresentable.{u} M)
    (h : IsCocontinuousBilinear k (MonoidalRightAction.curriedAction C M)) :
    RelativeDeligneKellyProduct k C M C :=
  ⟨M, BalancedFunctor.ofRightAction k C M h.isRightExactBilinear,
    isRelativeDeligneKellyProduct_ofRightAction hM h⟩

/-- In the left unit law the category is `N`, the functor is the action and the balancing is the
associator of the action. -/
theorem unitLeft_apply (N : Type (u + 1)) [Category.{u} N] [Preadditive N] [Linear k N]
    [MonoidalLeftAction C N] (hN : IsLocallyPresentable.{u} N)
    (h : IsCocontinuousBilinear k (MonoidalLeftAction.curriedAction C N)) (c c' : C) (n : N) :
    (unitLeft N hN h).carrier = N ∧
      (((unitLeft N hN h).functor.functor.obj c).obj n : N) = c ⊙ₗ n ∧
      ((unitLeft N hN h).functor.balancing c c' n : ((c ⊗ c') ⊙ₗ n : N) ≅ c ⊙ₗ c' ⊙ₗ n) =
        αₗ c c' n :=
  ⟨rfl, rfl, rfl⟩

/-- In the right unit law the category is `M`, the functor is the action and the balancing is
the inverse associator of the action. -/
theorem unitRight_apply (M : Type (u + 1)) [Category.{u} M] [Preadditive M] [Linear k M]
    [MonoidalRightAction C M] (hM : IsLocallyPresentable.{u} M)
    (h : IsCocontinuousBilinear k (MonoidalRightAction.curriedAction C M)) (m : M) (c c' : C) :
    (unitRight M hM h).carrier = M ∧
      (((unitRight M hM h).functor.functor.obj m).obj c : M) = m ⊙ᵣ c ∧
      ((unitRight M hM h).functor.balancing m c c' : ((m ⊙ᵣ c) ⊙ᵣ c' : M) ≅ m ⊙ᵣ (c ⊗ c')) =
        (αᵣ m c c').symm :=
  ⟨rfl, rfl, rfl⟩

end Unit

section Presentable

variable {k : Type u} [Field k]

/-- The case of the source: over a tensor category `C` of the presentable setting, every
bimodule category `N` from `C` to `D` is a relative product `C ⊠_C N`. -/
theorem nonempty_unitLeft_bimodCatB {C D : TensCat k} (N : BimodCatB C D) :
    ∃ P : RelativeDeligneKellyProduct k C.carrier C.carrier N.carrier,
      P.carrier = N.carrier :=
  ⟨unitLeft N.carrier N.isLocallyPresentable N.leftAction_bilinear, rfl⟩

/-- The case of the source: over a tensor category `D` of the presentable setting, every
bimodule category `M` from `C` to `D` is a relative product `M ⊠_D D`. -/
theorem nonempty_unitRight_bimodCatB {C D : TensCat k} (M : BimodCatB C D) :
    ∃ P : RelativeDeligneKellyProduct k D.carrier M.carrier D.carrier,
      P.carrier = M.carrier :=
  ⟨unitRight M.carrier M.isLocallyPresentable M.rightAction_bilinear, rfl⟩

end Presentable

/-! ### The universal property -/

section Universal

variable {k : Type u} [Field k]
variable {A : Type (u + 1)} [Category.{u} A] [MonoidalCategory A]
variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
  [MonoidalRightAction A M]
variable {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction A N]

/-- A relative product is a locally presentable category, so it has all small colimits, and
its functor is cocontinuous and linear in each variable. -/
theorem isLocallyPresentable_carrier (P : RelativeDeligneKellyProduct k A M N) :
    IsLocallyPresentable.{u} P.carrier ∧ IsCocontinuousBilinear k P.functor.functor :=
  ⟨P.isUniversal.isLocallyPresentable, P.isUniversal.isCocontinuousBilinear⟩

/-- Factorization: every cocontinuous balanced functor from `M × N` to a locally presentable
category is isomorphic, as a balanced functor, to the functor of a relative product followed by
a cocontinuous linear functor. -/
theorem exists_factorization (P : RelativeDeligneKellyProduct k A M N) {E : Type (u + 1)}
    [Category.{u} E] [Preadditive E] [Linear k E] [IsLocallyPresentable.{u} E]
    (F : BalancedFunctor k A M N E) (hF : IsCocontinuousBilinear k F.functor) :
    ∃ (G : P.carrier ⥤ E) (hG : IsCocontinuousLinear k G),
      Nonempty (P.functor.postcomp G hG.isRightExactLinear ≅ F) :=
  P.isUniversal.exists_factorization F hF

/-- The equivalence is one of categories with all transformations, invertible or not: every
balanced transformation between two composites of the functor of a relative product with
cocontinuous linear functors comes from exactly one natural transformation of these. -/
theorem existsUnique_natTrans (P : RelativeDeligneKellyProduct k A M N) {E : Type (u + 1)}
    [Category.{u} E] [Preadditive E] [Linear k E] [IsLocallyPresentable.{u} E]
    {G G' : P.carrier ⥤ E} (hG : IsCocontinuousLinear k G) (hG' : IsCocontinuousLinear k G')
    (β : P.functor.postcomp G hG.isRightExactLinear ⟶
      P.functor.postcomp G' hG'.isRightExactLinear) :
    ∃! θ : G ⟶ G', ∀ (m : M) (n : N),
      θ.app ((P.functor.functor.obj m).obj n) = (β.natTrans.app m).app n :=
  P.isUniversal.existsUnique_natTrans hG hG' β

/-- Two relative products of the same module categories are equivalent, by a cocontinuous
linear equivalence that carries one balanced functor to the other. -/
theorem exists_equivalence (P P' : RelativeDeligneKellyProduct k A M N) :
    ∃ (e : P.carrier ≌ P'.carrier) (he : IsCocontinuousLinear k e.functor),
      Nonempty (P.functor.postcomp e.functor he.isRightExactLinear ≅ P'.functor) :=
  P.isUniversal.exists_equivalence P'.isUniversal

/-- The functor of a relative product vanishes at no pair of objects at which some
cocontinuous balanced functor to a locally presentable category does not vanish. -/
theorem not_isZero_obj (P : RelativeDeligneKellyProduct k A M N) {E : Type (u + 1)}
    [Category.{u} E] [Preadditive E] [Linear k E] [IsLocallyPresentable.{u} E]
    (F : BalancedFunctor k A M N E) (hF : IsCocontinuousBilinear k F.functor) {m : M} {n : N}
    (hFmn : ¬ IsZero ((F.functor.obj m).obj n)) :
    ¬ IsZero ((P.functor.functor.obj m).obj n) := by
  intro hB
  obtain ⟨G, hG, ⟨e⟩⟩ := P.isUniversal.exists_factorization F hF
  have := hG.1
  exact hFmn ((G.map_isZero hB).of_iso (((BalancedFunctor.functorIso e).app m).app n).symm)

end Universal

/-! ### Vector spaces -/

section Vect

variable (k : Type u) [Field k]

/-- Vector spaces: the relative product of `Vect` with itself over `Vect` is `Vect`, with the
tensor product of vector spaces balanced by the associator. -/
def vect : RelativeDeligneKellyProduct k (ModuleCat.{u} k) (ModuleCat.{u} k) (ModuleCat.{u} k) :=
  unitLeft (ModuleCat.{u} k) (PrTensorLemmas.isLocallyPresentable_moduleCat k)
    (isPrTensor_moduleCat k).isCocontinuousBilinear_curriedTensor

/-- The functor of `vect` is the tensor product, and its balancing is the associator. -/
theorem vect_apply (X Y Z : ModuleCat.{u} k) :
    (((vect k).functor.functor.obj X).obj Y : ModuleCat.{u} k) = X ⊗ Y ∧
      ((vect k).functor.balancing X Y Z : ((X ⊗ Y) ⊗ Z : ModuleCat.{u} k) ≅ X ⊗ Y ⊗ Z) =
        α_ X Y Z :=
  ⟨rfl, rfl⟩

/-- For every relative product of `Vect` with itself over `Vect`, the product of the two lines
is not a zero object. -/
theorem not_isZero_obj_unit_vect
    (P : RelativeDeligneKellyProduct k (ModuleCat.{u} k) (ModuleCat.{u} k) (ModuleCat.{u} k)) :
    ¬ IsZero ((P.functor.functor.obj (𝟙_ (ModuleCat.{u} k))).obj (𝟙_ (ModuleCat.{u} k))) := by
  have : IsLocallyPresentable.{u} (vect k).carrier :=
    PrTensorLemmas.isLocallyPresentable_moduleCat k
  refine not_isZero_obj P (vect k).functor (vect k).isUniversal.isCocontinuousBilinear ?_
  intro hz
  have h0 : IsZero (𝟙_ (ModuleCat.{u} k) ⊗ 𝟙_ (ModuleCat.{u} k)) := hz
  have h1 : IsZero (𝟙_ (ModuleCat.{u} k)) := h0.of_iso (λ_ (𝟙_ (ModuleCat.{u} k))).symm
  have h2 := congrArg (fun f => f.hom (1 : k)) (h1.eq_of_src (𝟙 _) 0)
  simp at h2

/-- The zero functor belongs to no relative product of `Vect` with itself over `Vect`: no
relative product sends every pair of spaces to a zero object. -/
theorem not_exists_forall_isZero_vect :
    ¬ ∃ P : RelativeDeligneKellyProduct k (ModuleCat.{u} k) (ModuleCat.{u} k)
        (ModuleCat.{u} k),
      ∀ X Y : ModuleCat.{u} k, IsZero ((P.functor.functor.obj X).obj Y) :=
  fun ⟨P, hP⟩ => not_isZero_obj_unit_vect k P (hP _ _)

/-- Every relative product of `Vect` with itself over `Vect` is equivalent to `Vect`, with the
tensor product for its functor. -/
theorem exists_equivalence_vect
    (P : RelativeDeligneKellyProduct k (ModuleCat.{u} k) (ModuleCat.{u} k) (ModuleCat.{u} k)) :
    ∃ (e : P.carrier ≌ ModuleCat.{u} k) (he : IsCocontinuousLinear k e.functor),
      Nonempty (P.functor.postcomp e.functor he.isRightExactLinear ≅ (vect k).functor) :=
  exists_equivalence P (vect k)

end Vect

end PrTensor.RelativeProductSanity
