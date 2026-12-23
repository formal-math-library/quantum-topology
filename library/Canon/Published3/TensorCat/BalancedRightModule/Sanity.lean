/-
Sanity checks for right module structures on balanced functors.
-/
import Canon.Lemmas.TensorCat.Dual.VectTensorator
import Canon.Published3.TensorCat.BalancedRightModule
import Canon.TensorCat.BimoduleBalancedAction

/-!
# Right module structures on balanced functors: checks

A balanced functor of bimodule categories has a right module structure; for the left action of a
bimodule category it is given by the middle associators.  The isomorphisms
`F (m, n ⊙ᵣ e) ≅ F (m, n) ⊙ᵣ e` for one `m` determine those for all `m ⊙ᵣ a`.
-/

namespace Published3.BalancedFunctor

open CategoryTheory MonoidalCategory TensorCat
open Functor.OplaxRightLinear
open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

variable {k : Type w} [Field k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction A M]
  {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction A N]
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P] {F : BalancedFunctor k A M N P}
  {E : Type u} [Category.{v} E] [MonoidalCategory E] [MonoidalRightAction E N]
  [BimoduleCategory A E N] [MonoidalRightAction E P]

/-- The isomorphisms at `m` determine those at `m ⊙ᵣ a` and at its quotients. -/
theorem lineator_eq_of_epi (s t : RightModuleStructure F E) {m m' : M} {a : A}
    (i : m ⊙ᵣ a ⟶ m') (n : N) (e : E) [Epi ((F.functor.map i).app (n ⊙ᵣ e))]
    (h : ∀ n : N, (s.rightLinear m).δᵣ n e = (t.rightLinear m).δᵣ n e) :
    (s.rightLinear m').δᵣ n e = (t.rightLinear m').δᵣ n e := by
  have h' : (s.rightLinear (m ⊙ᵣ a)).δᵣ n e = (t.rightLinear (m ⊙ᵣ a)).δᵣ n e := by
    rw [← cancel_mono ((F.balancing m a n).hom ⊵ᵣ e)]
    exact (s.balancing m a n e).symm.trans ((congrArg (fun f => (F.balancing m a (n ⊙ᵣ e)).hom ≫
      (F.functor.obj m).map (BimoduleCategory.middleAssocIso a n e).inv ≫ f) (h _)).trans
      (t.balancing m a n e))
  rw [← cancel_epi ((F.functor.map i).app (n ⊙ᵣ e))]
  exact (s.naturality i n e).trans ((congrArg (· ≫ (F.functor.map i).app n ⊵ᵣ e) h').trans
    (t.naturality i n e).symm)

/-- A balanced functor of bimodule categories has a right module structure. -/
theorem exists_of_bimoduleStructure (A' : Type u) [Category.{v} A'] [MonoidalCategory A']
    [MonoidalLeftAction A' M] [BimoduleCategory A' A M] [MonoidalLeftAction A' P]
    [BimoduleCategory A' E P] (t : F.BimoduleStructure A' E) :
    ∃ s : RightModuleStructure F E, ∀ m, s.rightLinear m = t.1.2 m :=
  ⟨{ rightLinear := t.1.2, naturality := t.2.2.1, balancing := t.2.2.2.2.2 }, fun _ => rfl⟩

/-- The left action `A × N → N` of an `A`–`E`-bimodule category has a right `E`-module structure,
given by the middle associators. -/
theorem exists_ofLeftAction [Preadditive A] [Linear k A]
    (h : IsRightExactBilinear k (MonoidalLeftAction.curriedAction A N)) :
    ∃ s : RightModuleStructure (TensorCat.BalancedFunctor.ofLeftAction k A N h) E, ∀ a n e,
      (s.rightLinear a).δᵣ n e = (BimoduleCategory.middleAssocIso a n e).inv :=
  (exists_of_bimoduleStructure A
    (TensorCat.BalancedFunctor.ofLeftAction.bimoduleStructure k A E N h)).imp
      fun s hs a n e => by rw [hs]; rfl

/-- The tensor product of finite-dimensional vector spaces has a right module structure, given by
the associators. -/
theorem exists_fgModuleCat (k : Type w) [Field k] :
    ∃ s : RightModuleStructure (TensorCat.BalancedFunctor.ofLeftAction k (FGModuleCat.{w} k)
      (FGModuleCat.{w} k) (isRightExactBilinear_curriedTensor_fgModuleCat k)) (FGModuleCat.{w} k),
      ∀ X Y Z, (s.rightLinear X).δᵣ Y Z = (α_ X Y Z).inv :=
  exists_ofLeftAction _

end Published3.BalancedFunctor
