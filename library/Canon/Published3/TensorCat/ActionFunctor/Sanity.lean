/-
Tests for the action functors of module categories.
-/
import Canon.Lemmas.TensorCat.PointedSkelBimodule
import Canon.Lemmas.TensorCat.RelativeDeligneUnit
import Canon.Published3.TensorCat.ActionFunctor
import Canon.Published3.TensorCat.BimoduleBalancedComposition
import Canon.TensorCat.TC.Adjunction

/-!
# Tests for the action functors of module categories

* The unit laws: the action functors exhibit `N` as `C ⊠_C N` and `M` as `M ⊠_C C`
  (`isRelativeDeligneProduct_left`, `isRelativeDeligneProduct_right`), also as bimodule categories
  (`exists_composite`).
* The endomorphisms of an action functor are those of the identity functor (`nonempty_end_left`,
  `nonempty_end_right`).
* For a bimodule category the isomorphisms for the outer actions are not determined by the balanced
  functor (`exists_ne`). -/

namespace Published3.ActionFunctorSanity

open CategoryTheory MonoidalCategory TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

/-- A balanced functor through which all balanced functors to its target factor uniquely has the
endomorphisms of the identity functor. -/
theorem nonempty_end {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
    {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
    {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P] (B : BalancedFunctor k C M N P)
    [(B.postcompFunctor P).IsEquivalence] : Nonempty (End B ≃ End (𝟭 P)) :=
  let e : (B.postcompFunctor P).obj ⟨𝟭 P, isRightExactLinear_id⟩ ≅ B :=
    BalancedFunctor.isoMk (Iso.refl _) fun m c n => by
      change (B.balancing m c n).hom ≫ 𝟙 _ = 𝟙 _ ≫ (B.balancing m c n).hom
      simp
  ⟨(e.conj.toEquiv.symm.trans
    (Functor.FullyFaithful.ofFullyFaithful (B.postcompFunctor P)).homEquiv.symm).trans
      (ObjectProperty.fullyFaithfulι _).homEquiv⟩

section

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [Linear k C]

section Left

variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
  (h : IsRightExactBilinear k (MonoidalLeftAction.curriedAction C N))

include h

/-- The left unit law `C ⊠_C N ≃ N`. -/
theorem isRelativeDeligneProduct_left (hN : ∃ a : Abelian N, a.toPreadditive = ‹Preadditive N›) :
    IsRelativeDeligneProduct k (balancedLeftAction k C N h) :=
  isRelativeDeligneProduct_ofLeftAction h hN

/-- The endomorphisms of the left action functor are those of the identity functor of `N`. -/
theorem nonempty_end_left : Nonempty (End (balancedLeftAction k C N h) ≃ End (𝟭 N)) :=
  have : ((balancedLeftAction k C N h).postcompFunctor N).IsEquivalence :=
    BalancedFunctor.ofLeftAction_postcompFunctor_isEquivalence h
  nonempty_end _

end Left

section Right

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
  (h : IsRightExactBilinear k (MonoidalRightAction.curriedAction C M))

include h

/-- The right unit law `M ⊠_C C ≃ M`. -/
theorem isRelativeDeligneProduct_right (hM : ∃ a : Abelian M, a.toPreadditive = ‹Preadditive M›) :
    IsRelativeDeligneProduct k (balancedRightAction k C M h) :=
  isRelativeDeligneProduct_ofRightAction h hM

/-- The endomorphisms of the right action functor are those of the identity functor of `M`. -/
theorem nonempty_end_right : Nonempty (End (balancedRightAction k C M h) ≃ End (𝟭 M)) :=
  have : ((balancedRightAction k C M h).postcompFunctor M).IsEquivalence :=
    BalancedFunctor.ofRightAction_postcompFunctor_isEquivalence h
  nonempty_end _

end Right

end

/-- The right unit law for finite bimodule categories: the right action functor presents `M` as the
composite of `M` and the regular bimodule category. -/
theorem exists_composite {k : Type w} [Field k] {A C : FinTensorCat.{w, v, u} k}
    (M : FinBimodCat k A C) :
    ∃ c : FinBimodCat.Composite M (FinBimodCat.regular C) M,
      (⟨c.functor, c.leftLinear, c.rightLinear, c.isBimoduleBalanced⟩ :
        BimoduleBalancedFunctor k A.carrier C.carrier C.carrier M.carrier C.carrier M.carrier) =
        bimoduleBalancedRightAction k C.carrier A.carrier M.carrier M.rightAction_bilinear :=
  ⟨FinBimodCat.Composite.rightUnit M, rfl⟩

open PointedSkel in
/-- On the pointed category of the group `{1, -1}` over `ℚ` there is another balanced functor of
bimodule categories with the same functor and the same balancing as the right action functor. -/
theorem exists_ne :
    ∃ F, F ≠ bimoduleBalancedRightAction ℚ (PointedSkel ℚ ℤˣ) (PointedSkel ℚ ℤˣ) (PointedSkel ℚ ℤˣ)
        (isRightExactBilinear_rightAction ℚ ℤˣ) ∧
      F.functor = (bimoduleBalancedRightAction ℚ (PointedSkel ℚ ℤˣ) (PointedSkel ℚ ℤˣ)
        (PointedSkel ℚ ℤˣ) (isRightExactBilinear_rightAction ℚ ℤˣ)).functor ∧
      HEq F.balancing (bimoduleBalancedRightAction ℚ (PointedSkel ℚ ℤˣ) (PointedSkel ℚ ℤˣ)
        (PointedSkel ℚ ℤˣ) (isRightExactBilinear_rightAction ℚ ℤˣ)).balancing := by
  refine ⟨(bimoduleBalancedRightAction ℚ (PointedSkel ℚ ℤˣ) (PointedSkel ℚ ℤˣ) (PointedSkel ℚ ℤˣ)
    (isRightExactBilinear_rightAction ℚ ℤˣ)).postcomp (twistedId signChar), fun h => ?_, rfl, ?_⟩
  · have h' := congrArg (fun F => ((F.leftLinear ⟨1⟩).δₗ ⟨-1⟩ ⟨1⟩).1) h
    change 1 * ((signChar (-1) : ℚˣ) : ℚ) = 1 at h'
    rw [signChar_neg_one] at h'
    norm_num at h'
  · exact heq_of_eq (by rfl)

end Published3.ActionFunctorSanity
