import Canon.Lemmas.HigherCat.WeakEquivalence
import Canon.Published2.GammaMonoid
import Canon.Published2.GammaSpace.SegalMaps

/-!
# Tests for the Segal maps of Γ-objects

* `segalMap_app_π`: the components.
* `isSymmetricMonoidal_iff`: symmetric monoidal n-fold Segal spaces through these Segal maps.
* `isIso_segalMap_gammaSet`, `not_isIso_segalMap_const`: they are bijective for the Γ-set of a
  commutative monoid, and not for a constant functor with two values.
-/

namespace Published2.GammaSpace.SegalMapSanity

universe u v w

open CategoryTheory Limits Opposite HigherCat GammaMonoid

/-- The components of the Segal map are the images of the Segal morphisms. -/
theorem segalMap_app_π {C : Type w} [Category.{v} C] [HasFiniteProducts C] (A : SegalGamma ⥤ C)
    (m : ℕ) (β : Fin m) :
    (segalMap C m).app A ≫ (Pi.π _ β : _ ⟶ (evaluation SegalGamma C).obj (1 : ℕ)).app A =
      A.map (SegalGamma.segalMorphism m β) := by
  rw [← NatTrans.comp_app, segalMap, Pi.lift_π]
  rfl

/-- A functor from `Γ` to n-fold Segal spaces is symmetric monoidal exactly when its Segal maps are
levelwise weak equivalences. -/
theorem isSymmetricMonoidal_iff {n : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) :
    IsSymmetricMonoidal A ↔ (∀ m : SegalGamma, IsNFoldSegal (A.obj m)) ∧
      ∀ (m : ℕ) (k : (Fin n → SimplexCategory)ᵒᵖ),
        IsWeakEquivalence (((segalMap (NUpleSimplicialSpace.{u} n) m).app A).app k) := by
  refine and_congr Iff.rfl (forall₂_congr fun m k ↦ ?_)
  let G : ((SegalGamma ⥤ NUpleSimplicialSpace.{u} n) ⥤ NUpleSimplicialSpace.{u} n) ⥤ SSet.{u} :=
    (evaluation _ _).obj A ⋙ (evaluation _ _).obj k
  let e := PreservesProduct.iso G fun _ : Fin m ↦ (evaluation _ _).obj (1 : ℕ)
  have h : ((segalMap (NUpleSimplicialSpace.{u} n) m).app A).app k ≫ e.hom =
      Pi.lift fun β : Fin m ↦ (A.map (SegalGamma.segalMorphism m β)).app k :=
    map_lift_piComparison G _ _ _
  exact ⟨fun h' ↦ .of_comp_right (isWeakEquivalence_of_isIso e.hom) (h ▸ h'),
    fun h' ↦ h ▸ h'.comp (isWeakEquivalence_of_isIso e.hom)⟩

/-- For functors to sets the Segal map is the map to the tuples of the images under the Segal
morphisms. -/
theorem isIso_segalMap_iff (A : SegalGamma ⥤ Type u) (m : ℕ) :
    IsIso ((segalMap (Type u) m).app A) ↔ Function.Bijective fun (a : A.obj m) (β : Fin m) ↦
      A.map (SegalGamma.segalMorphism m β) a := by
  let G : ((SegalGamma ⥤ Type u) ⥤ Type u) ⥤ Type u := (evaluation _ _).obj A
  let e := PreservesProduct.iso G (fun _ : Fin m ↦ (evaluation _ _).obj (1 : ℕ))
  let p := Types.productIso.{0, u} fun _ : Fin m ↦ A.obj (1 : ℕ)
  have h : (segalMap (Type u) m).app A ≫ e.hom ≫ p.hom =
      ↾fun (a : A.obj m) (β : Fin m) ↦ A.map (SegalGamma.segalMorphism m β) a := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ p.hom)
      (map_lift_piComparison G _ _ _)).trans ?_)
    refine ConcreteCategory.hom_ext _ _ fun a ↦ funext fun β ↦ ?_
    exact ConcreteCategory.congr_hom
      (Pi.lift_π (fun β : Fin m ↦ A.map (SegalGamma.segalMorphism m β)) β) a
  rw [← isIso_comp_right_iff _ (e.hom ≫ p.hom), h, isIso_iff_bijective]
  rfl

/-- The Segal maps of the Γ-set of a commutative monoid are bijective. -/
theorem isIso_segalMap_gammaSet (M : AddCommMonCat.{u}) (m : ℕ) :
    IsIso ((segalMap (Type u) m).app (gammaSet.obj M)) := by
  rw [isIso_segalMap_iff]
  have h : ∀ (a : Fin m → M) (β : Fin m),
      (gammaSet.obj M).map (SegalGamma.segalMorphism m β) a = fun _ : Fin 1 ↦ a β := fun a β ↦ by
    funext j
    obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    change (∑ i with (SegalGamma.segalMorphism m β).hom.toFun i.succ = (1 : Fin 2), a i) = a β
    refine (Finset.sum_congr ?_ fun _ _ ↦ rfl).trans (Finset.sum_singleton a β)
    ext i
    simp [SegalGamma.segalMorphism, Fin.ext_iff]
  refine ⟨fun a b h' ↦ funext fun β ↦ ?_, fun b ↦ ⟨fun β ↦ b β 0, funext fun β ↦ ?_⟩⟩
  · have := congrFun h' β
    exact congrFun ((h a β).symm.trans (this.trans (h b β))) 0
  · refine (h _ β).trans (funext fun j ↦ ?_)
    rw [Fin.fin_one_eq_zero j]

/-- For the constant functor with two values the Segal map from `⟨0⟩` is not bijective. -/
theorem not_isIso_segalMap_const :
    ¬ IsIso ((segalMap Type 0).app ((Functor.const SegalGamma).obj Bool)) := by
  rw [isIso_segalMap_iff]
  exact fun h ↦ Bool.false_ne_true (h.1 (funext fun β ↦ β.elim0))

end Published2.GammaSpace.SegalMapSanity
