import Canon.Other.Proofs.LinkHomology.BarNatan.Dotted
import Mathlib.CategoryTheory.Linear.Yoneda
import Mathlib.CategoryTheory.Preadditive.Mat

/-!
# Bar-Natan's tautological functors

For a smoothing `O` the tautological functor takes a smoothing to the module of morphisms out of
`O` and a morphism to composition with it. It extends to formal direct sums, on which it is again
the module of morphisms out of `O`.
-/

namespace Canon.BarNatan

open CategoryTheory Opposite

universe u

variable {k : Type u} [CommRing k] {R : Set (LocalPicture k)} {n : ℕ}

namespace LocalCob

/-- The tautological functor of an object `O` of a category of cobordisms modulo local relations:
`O'` goes to the module of morphisms from `O` to `O'`, and a morphism to composition with it.

-/
noncomputable def tautologicalFunctor (O : LocalCob R n) : LocalCob R n ⥤ ModuleCat.{u} k :=
  (linearCoyoneda k (LocalCob R n)).obj (op O)

/-- A matrix of morphisms acting by composition on families of morphisms out of `O`. -/
noncomputable def matrixRightComp (O : LocalCob R n) {I J : Type} [Fintype I]
    {X : I → LocalCob R n} {Y : J → LocalCob R n} (f : ∀ i j, X i ⟶ Y j) :
    (∀ i, O ⟶ X i) →ₗ[k] ∀ j, O ⟶ Y j :=
  LinearMap.pi fun j => ∑ i, (Linear.rightComp k O (f i j)).comp (LinearMap.proj i)

@[simp] lemma matrixRightComp_apply (O : LocalCob R n) {I J : Type} [Fintype I]
    {X : I → LocalCob R n} {Y : J → LocalCob R n} (f : ∀ i j, X i ⟶ Y j) (v : ∀ i, O ⟶ X i)
    (j : J) : matrixRightComp O f v j = ∑ i, v i ≫ f i j := by
  simp [matrixRightComp]

/-- The tautological functor of `O` on formal direct sums of smoothings: a morphism from `O` into
a formal sum is a morphism into each summand, and a matrix acts on these by composition.



-/
noncomputable def tautologicalMatFunctor (O : LocalCob R n) :
    Mat_ (LocalCob R n) ⥤ ModuleCat.{u} k where
  obj M := ModuleCat.of k (∀ i, O ⟶ M.X i)
  map f := ModuleCat.ofHom (matrixRightComp O f)
  map_id M := by
    refine ModuleCat.hom_ext (LinearMap.ext fun v => funext fun j => ?_)
    refine (matrixRightComp_apply O _ v j).trans ?_
    rw [Finset.sum_eq_single j]
    · rw [Mat_.id_apply_self, Category.comp_id]; rfl
    · intro i _ hij
      rw [Mat_.id_apply_of_ne _ _ _ hij, Limits.comp_zero]
    · exact fun h => absurd (Finset.mem_univ j) h
  map_comp {M N K} f g := by
    refine ModuleCat.hom_ext (LinearMap.ext fun v => funext fun l => ?_)
    refine (matrixRightComp_apply O _ v l).trans ?_
    refine Eq.trans ?_ (matrixRightComp_apply O g (matrixRightComp O f v) l).symm
    refine Eq.trans (b := ∑ j, ∑ i, v i ≫ f i j ≫ g j l)
      ((Finset.sum_congr rfl fun i _ => ?_).trans Finset.sum_comm)
      (Finset.sum_congr rfl fun j _ => ?_)
    · exact (congrArg (v i ≫ ·) (Mat_.comp_apply f g i l)).trans (Preadditive.comp_sum _ _ _)
    · exact ((congrArg (· ≫ g j l) (matrixRightComp_apply O f v j)).trans
        ((Preadditive.sum_comp _ _ _).trans
          (Finset.sum_congr rfl fun i _ => Category.assoc _ _ _))).symm

noncomputable instance (O : LocalCob R n) : (tautologicalMatFunctor O).Additive where
  map_add {M N f g} := by
    refine ModuleCat.hom_ext (LinearMap.ext fun v => funext fun j => ?_)
    refine (matrixRightComp_apply O _ v j).trans ?_
    refine Eq.trans ?_ (congrArg₂ (· + ·) (matrixRightComp_apply O f v j)
      (matrixRightComp_apply O g v j)).symm
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Preadditive.comp_add _ _ _ (v i) (f i j) (g i j)

end LocalCob

end Canon.BarNatan
