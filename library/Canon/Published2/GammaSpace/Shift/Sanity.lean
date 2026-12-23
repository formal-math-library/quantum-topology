import Canon.CobordismProgram.DeloopingSpectrum
import Canon.Published2.GammaSpace.Bar
import Canon.Published2.GammaSpace.Shift

/-!
# Tests for the shift of a Γ-space
-/

namespace Published2.GammaSpace.ShiftSanity

universe u

open CategoryTheory HigherCat Simplicial Opposite

/-- The shift of the finite pointed sets themselves: `S¹ ∧ ⟨3⟩` has seven simplices in degree
two. -/
theorem card_shift_points :
    Nat.card (((shift SegalGamma.ofSimplex (inducedFunctor _ ⋙ forget Pointed ⋙ Functor.const _)).obj
      (3 : ℕ)).obj (op ⦋2⦌)) = 7 :=
  Nat.card_fin 7

/-- The diagonal is taken: the shift of a constant Γ-space, with the circle as value, has three
simplices in degree two. -/
theorem card_shift_const :
    Nat.card (((shift SegalGamma.ofSimplex ((Functor.const _).obj
      (SegalGamma.ofSimplex ⋙ inducedFunctor _ ⋙ forget Pointed))).obj (3 : ℕ)).obj (op ⦋2⦌)) = 3 :=
  Nat.card_fin 3

variable (K : SimplexCategoryᵒᵖ ⥤ SegalGamma) (A : SegalGamma ⥤ SSet.{u})

/-- The shift by `⟨1⟩` is the Γ-space itself. -/
theorem nonempty_shift_one_iso : Nonempty (shift ((Functor.const _).obj (1 : ℕ)) A ≅ A) := by
  let α : ((CategoryTheory.Prod.snd SegalGamma SimplexCategoryᵒᵖ ⋙
      (Functor.const _ : SegalGamma ⥤ _).obj (1 : ℕ)).prod'
      (CategoryTheory.Prod.fst _ _) ⋙ SegalGamma.smash).prod' (CategoryTheory.Prod.snd _ _) ≅ 𝟭 _ :=
    NatIso.ofComponents (fun p => Iso.prod (SegalGamma.oneSmashIso.app p.1) (Iso.refl p.2)) fun f =>
      Prod.ext (SegalGamma.oneSmashIso.hom.naturality f.1)
        ((Category.comp_id f.2).trans (Category.id_comp f.2).symm)
  exact ⟨Functor.curry.mapIso (Functor.isoWhiskerRight α (Functor.uncurry.obj A)) ≪≫
    (Functor.currying.unitIso.app A).symm⟩

/-- The value of the shift at `⟨1⟩` is the value of the Γ-space at `K`. -/
theorem nonempty_obj_one_iso :
    Nonempty ((shift K A).obj (1 : ℕ) ≅ K.prod' (𝟭 _) ⋙ Functor.uncurry.obj A) := by
  let α : (K ⋙ SegalGamma.smashRight.obj (1 : ℕ)).prod' (𝟭 _) ≅ K.prod' (𝟭 _) :=
    NatIso.ofComponents (fun k => Iso.prod (SegalGamma.smashRightOneIso.app (K.obj k)) (Iso.refl k)) fun f =>
      Prod.ext (SegalGamma.smashRightOneIso.hom.naturality (K.map f))
        ((Category.comp_id f).trans (Category.id_comp f).symm)
  exact ⟨Functor.isoWhiskerRight α (Functor.uncurry.obj A)⟩

/-- The circle gives the classifying space. -/
theorem nonempty_obj_one_iso_classifyingSpace :
    Nonempty ((shift SegalGamma.ofSimplex A).obj (1 : ℕ) ≅ classifyingSpace A) :=
  nonempty_obj_one_iso _ A

/-- The spheres give the levels of Segal's spectrum, when `A` is made a point at `⟨0⟩`. -/
theorem nonempty_obj_one_iso_deloopingLevel (n : ℕ) :
    Nonempty ((shift (CobordismProgram.sphereIndex n) (CobordismProgram.reducedGamma A)).obj (1 : ℕ) ≅
      CobordismProgram.deloopingLevel A n) :=
  (nonempty_obj_one_iso _ _).map fun α => α ≪≫ Functor.isoWhiskerLeft _
    (Functor.currying.counitIso.app (CobordismProgram.reducedSimplices A))

end Published2.GammaSpace.ShiftSanity
