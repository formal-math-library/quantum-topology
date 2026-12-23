import Canon.CategoryTheory.Monoidal.Fusion.ModuleCategory.InternalHom.Rigid
import Canon.Published3.ModuleCategory.InternalHomComparison
import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# Tests for the comparison maps of internal Homs

* Sets: the internal Hom from `A` to `B` is the set of functions, and the comparison map sends
  `(x, f)` to `a ↦ (x, f a)`.  It is not invertible when `x` and `a` each run through a set of two
  elements.
* The comparison map is the only morphism that evaluates as it should.  It is natural, and
  compatible with the unit and the tensor product of `C`.
* When the object acting has a dual, the comparison map is an isomorphism, the inverse of the one
  that the Yoneda lemma gives.
* It is the structure map of the module functor `Hom(m, -)` of the library.
-/

namespace Published3.InternalHomComparisonSanity

open CategoryTheory MonoidalCategory MonoidalLeftAction TensorCat

universe v₁ u₁ v₂ u₂

section Types

/-- The sets of functions are the internal Homs of the category of sets acting on itself. -/
def functionHom (A B : Type) : InternalHom Type A B where
  obj := A → B
  homEquiv _ :=
    { toFun := fun g => ↾fun z a => g (z, a)
      invFun := fun f => ↾fun p => f p.1 p.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  homEquiv_naturality _ _ := rfl

/-- Value. For sets the comparison map sends `(x, f)` to the function `a ↦ (x, f a)`. -/
theorem internalHomComparison_functionHom (X A B : Type) (x : X) (f : A → B) :
    internalHomComparison (functionHom A) X B (x, f) = fun a => (x, f a) :=
  rfl

/-- Counterexample. For sets the comparison map need not be invertible: a function from `Bool` to
`Bool × Unit` with two values does not come from one element of `Bool`. -/
theorem not_isIso_internalHomComparison_bool :
    ¬ IsIso (internalHomComparison (functionHom Bool) Bool Unit) := by
  intro h
  obtain ⟨⟨x, f⟩, hx⟩ := ((isIso_iff_bijective _).1 h).2 fun a => (a, ())
  have h0 : x = false := congrArg Prod.fst (congrFun hx false)
  have h1 : x = true := congrArg Prod.fst (congrFun hx true)
  exact Bool.false_ne_true (h0.symm.trans h1)

end Types

section General

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction C M] {m : M} (ih : ∀ n : M, InternalHom C m n)

/-- Characterisation. The comparison map is the only morphism from `c ⊗ Hom(m, n)` to
`Hom(m, c ⊙ₗ n)` that evaluates on `m` as `c` acting on the evaluation of `Hom(m, n)`. -/
theorem eq_internalHomComparison_iff (c : C) (n : M) (f : c ⊗ (ih n).obj ⟶ (ih (c ⊙ₗ n)).obj) :
    f = internalHomComparison ih c n ↔
      f ⊵ₗ m ≫ (ih (c ⊙ₗ n)).ev = (αₗ c (ih n).obj m).hom ≫ c ⊴ₗ (ih n).ev := by
  refine ⟨?_, fun hf => (ih _).hom_ext_ev (hf.trans (Ostrik.tau_ev ih c n).symm)⟩
  rintro rfl
  exact Ostrik.tau_ev ih c n

/-- Property. The comparison maps are natural in the object acting. -/
theorem internalHomComparison_naturality {c c' : C} (f : c ⟶ c') (n : M) :
    f ▷ (ih n).obj ≫ internalHomComparison ih c' n =
      internalHomComparison ih c n ≫ (ih (c' ⊙ₗ n)).homEquiv _ ((ih (c ⊙ₗ n)).ev ≫ f ⊵ₗ n) :=
  Ostrik.tau_naturality_left ih f n

/-- Property. For the unit object the comparison map is the unit constraint. -/
theorem internalHomComparison_unit (n : M) :
    internalHomComparison ih (𝟙_ C) n ≫ (ih n).homEquiv _ ((ih (𝟙_ C ⊙ₗ n)).ev ≫ (λₗ n).hom) =
      (λ_ (ih n).obj).hom :=
  (Ostrik.tau_unitality ih n).symm

/-- Property. The comparison map of a tensor product is the composite of those of the factors. -/
theorem internalHomComparison_tensor (c d : C) (n : M) :
    internalHomComparison ih (c ⊗ d) n ≫
        (ih (c ⊙ₗ d ⊙ₗ n)).homEquiv _ ((ih ((c ⊗ d) ⊙ₗ n)).ev ≫ (αₗ c d n).hom) =
      (α_ c d (ih n).obj).hom ≫ c ◁ internalHomComparison ih d n ≫
        internalHomComparison ih c (d ⊙ₗ n) :=
  Ostrik.tau_associativity ih c d n

/-- Property. When the object acting has a dual, the comparison map is an isomorphism. -/
theorem isIso_internalHomComparison (c c' : C) [ExactPairing c c'] (n : M) :
    IsIso (internalHomComparison ih c n) :=
  Ostrik.isIso_tau ih c c' n

/-- Link. Let `c` have a dual `c'`.  The bijections from the morphisms `Y ⊙ₗ m ⟶ c ⊙ₗ n` to the
morphisms `c' ⊙ₗ Y ⊙ₗ m ⟶ n`, then to the morphisms `c' ⊗ Y ⟶ Hom(m, n)` and then to the morphisms
`Y ⟶ c ⊗ Hom(m, n)`, from which the isomorphism between `Hom(m, c ⊙ₗ n)` and `c ⊗ Hom(m, n)` is
obtained by the Yoneda lemma, followed by the comparison map give the defining bijections of
`Hom(m, c ⊙ₗ n)`. -/
theorem tensorLeft_homEquiv_comp_internalHomComparison (c c' : C) [ExactPairing c c'] (n : M)
    {Y : C} (g : Y ⊙ₗ m ⟶ c ⊙ₗ n) :
    (show Y ⟶ c ⊗ (ih n).obj from ((ih n).tensorLeft c c').homEquiv Y g) ≫
      internalHomComparison ih c n = (ih (c ⊙ₗ n)).homEquiv Y g := by
  have key : ∀ t : Y ⟶ c ⊗ (ih n).obj, t ⊵ₗ m ≫ (αₗ c (ih n).obj m).hom ≫ c ⊴ₗ (ih n).ev = g →
      t ≫ internalHomComparison ih c n = (ih (c ⊙ₗ n)).homEquiv Y g := fun t ht =>
    (ih _).hom_ext_ev (by
      rw [comp_actionHomLeft, Category.assoc, (eq_internalHomComparison_iff ih c n _).1 rfl,
        (ih _).homEquiv_actionHomLeft_comp_ev, ht])
  refine key _ ?_
  rw [← InternalHom.tensorLeft_ev (ih n) c c']
  exact ((ih n).tensorLeft c c').homEquiv_actionHomLeft_comp_ev g

/-- Link. For the internal Homs that are right adjoints to the action, the comparison maps are the
structure maps of `Hom(m, -)` as a lax module functor. -/
theorem internalHomComparison_eq_μₗ [HasInternalHom C M] (c : C) (m n : M) :
    internalHomComparison (fun n =>
      ⟨(internalHomFunctor C m).obj n, fun Z => (internalHomAdjunction C m).homEquiv Z n,
        fun f g => (internalHomAdjunction C m).homEquiv_naturality_left f g⟩) c n =
      Functor.LaxLeftLinear.μₗ (internalHomFunctor C m) c n := by
  refine congrArg ((internalHomAdjunction C m).homEquiv _ _) ?_
  refine congrArg (fun t => (αₗ c ((internalHomFunctor C m).obj n) m).hom ≫ c ⊴ₗ t) ?_
  exact ((internalHomAdjunction C m).homEquiv_counit _ _ _).trans (by simp)

end General

end Published3.InternalHomComparisonSanity
