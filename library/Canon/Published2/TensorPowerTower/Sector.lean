/-
The sector of an object on the limit algebra of the tensor powers of another.
-/
import Canon.Published2.DaggerFrame
import Canon.Published2.Sector.Class
import Canon.Published2.TensorPowerTower.Limit
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# The sector of an object on the limit algebra

An object `c` of a unitary fusion category acts on the limit algebra of the tensor powers of an
object `A`: an endomorphism `x` of `A^{⊗n}` gives the endomorphism `x ⊗ 1_c` of `A^{⊗n} ⊗ c`.  When
`A^{⊗n} ⊗ c` is a summand of a finite sum of copies of `A^{⊗n}`, a frame turns this endomorphism
into a matrix over the limit algebra.  Up to unitary equivalence the frame does not matter.

## Main definitions

* `Published2.TensorPowerTower.frameHom`: the homomorphism from the limit algebra to matrices that a
  frame gives.
* `Published2.TensorPowerTower.sector`: the sector, which is the class of these homomorphisms.
-/

universe v u

namespace Published2.TensorPowerTower

open CategoryTheory MonoidalCategory TensorCat DaggerCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [IsFusion ℂ C] [DaggerCategory C]
  [IsUnitaryFusion C] {A c : C} {ι : Type*} [Fintype ι]

/-- The **amplimorphism of a frame**.  A frame `f` of the sequence of the objects `A^{⊗n} ⊗ c` over
the powers `A^{⊗n}` gives the homomorphism of star-algebras, not necessarily unital, from the limit
algebra of `A` to matrices over it that sends `x` to the matrix with the entries
`(f a)† ∘ (x ⊗ 1_c) ∘ f b`.

See more: standard notion (Jones, DHR bimodules of quasi-local algebras and symmetric quantum cellular
automata, arXiv:2304.00068 (after Hayashi, Yamagami, 2000)) -/
def frameHom (f : ι → (powers A ⟶ (Limit.tensorRight c).obj (powers A)))
    (hf : DaggerFrame.IsFrame f) : LimitAlgebra A →⋆ₙₐ[ℂ] Matrix ι ι (LimitAlgebra A) where
  toFun x := Matrix.of fun a b => f b ≫ (Limit.tensorRight c).map x ≫ dagger (f a)
  map_zero' := Matrix.ext fun a b =>
    (congrArg (f b ≫ · ≫ dagger (f a)) ((Limit.tensorRight c).map_zero _ _)).trans (by
      rw [Limits.zero_comp, Limits.comp_zero]; rfl)
  map_add' x y := Matrix.ext fun a b =>
    (congrArg (f b ≫ · ≫ dagger (f a)) (Limit.tensorRight c).map_add).trans (by
      rw [Preadditive.add_comp, Preadditive.comp_add]; rfl)
  map_smul' r x := Matrix.ext fun a b =>
    (congrArg (f b ≫ · ≫ dagger (f a)) ((Limit.tensorRight c).map_smul r x)).trans (by
      rw [Linear.smul_comp, Linear.comp_smul]; rfl)
  map_mul' x y := Matrix.ext fun a b => by
    have h := congrArg (fun p => f b ≫ (Limit.tensorRight c).map y ≫ p ≫
      (Limit.tensorRight c).map x ≫ dagger (f a)) hf
    simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.id_comp, Category.assoc] at h
    rw [Matrix.mul_apply]
    refine Eq.trans ?_ (h.symm.trans (Finset.sum_congr rfl fun k _ => ?_))
    · exact (congrArg (f b ≫ · ≫ dagger (f a)) ((Limit.tensorRight c).map_comp y x)).trans
        (congrArg _ (Category.assoc _ _ _))
    · exact ((Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))).symm
  map_star' x := Matrix.ext fun a b => by
    refine (congrArg (f b ≫ · ≫ dagger (f a)) (Limit.tensorRight_map_dagger c x)).trans ?_
    change _ = dagger (f a ≫ (Limit.tensorRight c).map x ≫ dagger (f b))
    rw [dagger_comp, dagger_comp, dagger_dagger, Category.assoc]

/-- The **sector** of an object `c` on the limit algebra of `A`: the class of the amplimorphisms of
the frames of the sequence of the objects `A^{⊗n} ⊗ c` over the powers `A^{⊗n}`. All frames `f` give
the same class.

See more: standard notion (Jones, DHR bimodules of quasi-local algebras and symmetric quantum cellular
automata, arXiv:2304.00068 (after Hayashi, Yamagami, 2000)) -/
def sector {ι : Type} [Fintype ι] (f : ι → (powers A ⟶ (Limit.tensorRight c).obj (powers A)))
    (hf : DaggerFrame.IsFrame f) : Sector (LimitAlgebra A) :=
  Quot.mk _
    { index := ι
      toHom := (frameHom f hf).toNonUnitalAlgHom
      map_star := map_star (frameHom f hf) }

end Published2.TensorPowerTower
