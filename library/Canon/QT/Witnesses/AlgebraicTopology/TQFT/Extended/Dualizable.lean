import Canon.AlgebraicTopology.TQFT.Extended.Dualizable
import Canon.AlgebraicTopology.TQFT.Extended.Dualizable.Sanity
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.CategoryTheory.Bicategory.Adjunction.Cat
import Mathlib.CategoryTheory.Bicategory.SingleObj
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Canon.Lemmas.Bicategory.HasAllAdjointsChain

namespace QT.Witnesses.AlgebraicTopology.TQFT.Extended.Dualizable

open CategoryTheory CategoryTheory.Limits CategoryTheory.Bicategory MonoidalCategory

/-- The category `Vect_ℚ` of `ℚ`-vector spaces. -/
abbrev V : Type 1 := ModuleCat.{0} ℚ

/-- The biproduct functor `V × V ⥤ V`, `(A, B) ↦ A ⊕ B`. -/
noncomputable abbrev sum : V × V ⥤ V where
  obj X := X.1 ⊞ X.2
  map f := biprod.map f.1 f.2
  map_id _ := by apply biprod.hom_ext <;> simp
  map_comp _ _ := by apply biprod.hom_ext <;> simp

/-- `Δ ⊣ ⊕`: the biproduct is the product. -/
noncomputable def diagSumAdj : Functor.diag V ⊣ sum :=
  Adjunction.mkOfUnitCounit
    { unit := { app X := biprod.lift (𝟙 X) (𝟙 X)
                naturality _ _ _ := by apply biprod.hom_ext <;> (dsimp; simp) }
      counit := { app X := Prod.mkHom biprod.fst biprod.snd
                  naturality _ _ _ := by apply Prod.hom_ext <;> (dsimp; simp) }
      right_triangle := by
        refine NatTrans.ext (funext fun X => ?_)
        dsimp
        apply biprod.hom_ext <;> simp }

/-- `⊕ ⊣ Δ`: the biproduct is the coproduct. -/
noncomputable def sumDiagAdj : sum ⊣ Functor.diag V :=
  Adjunction.mkOfUnitCounit
    { unit := { app X := Prod.mkHom biprod.inl biprod.inr
                naturality _ _ _ := by apply Prod.hom_ext <;> (dsimp; simp) }
      counit := { app X := biprod.desc (𝟙 X) (𝟙 X)
                  naturality _ _ _ := by apply biprod.hom_ext' <;> (dsimp; simp) }
      left_triangle := by
        refine NatTrans.ext (funext fun X => ?_)
        dsimp
        apply biprod.hom_ext' <;> simp }

/-- The diagonal `Δ : Vect_ℚ → Vect_ℚ × Vect_ℚ`, a 1-morphism of the 2-category `Cat`. -/
abbrev diag : Cat.of V ⟶ Cat.of (V × V) :=
  (Functor.diag V).toCatHom

/-- MODEL: in `Cat`, the diagonal `Δ : Vect_ℚ → Vect_ℚ × Vect_ℚ` lies in the 2-periodic
two-sided chain of adjunctions `⋯ ⊣ ⊕ ⊣ Δ ⊣ ⊕ ⊣ Δ ⊣ ⋯` (biproducts are ambidextrous). -/
theorem diag_hasAllAdjoints : HasAllAdjoints diag :=
  HasAllAdjoints.of_chain (fun _ => diag) (fun _ => sum.toCatHom) (fun _ => diagSumAdj.toCat)
    (fun _ => sumDiagAdj.toCat) 0

/-- The commutative monoid `(ℕ, ·)` as a monoidal category with one object (tensor = product);
its delooping is the homotopy 2-category of `B²Vect_fd`. -/
instance natMonoidal : MonoidalCategory (SingleObj ℕ) where
  tensorObj _ _ := SingleObj.star ℕ
  whiskerLeft _ _ _ f := f
  whiskerRight f _ := f
  tensorHom f g := Nat.mul f g
  tensorUnit := SingleObj.star ℕ
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _
  tensorHom_def f g := Nat.mul_comm f g
  id_tensorHom_id _ _ := rfl
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ :=
    (by intros; ring : ∀ a b c d : ℕ, (c * d) * (a * b) = (c * a) * (d * b)) f₁ f₂ g₁ g₂
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality f₁ f₂ f₃ :=
    (by intros; ring : ∀ a b c : ℕ, 1 * ((a * b) * c) = (a * (b * c)) * 1) f₁ f₂ f₃
  leftUnitor_naturality f := (by intros; ring : ∀ a : ℕ, 1 * a = a * 1) f
  rightUnitor_naturality f := (by intros; ring : ∀ a : ℕ, 1 * a = a * 1) f
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl

/-- MODEL (BDSV §A.6): `Vect_fd` over `ℚ` is self-dual in `2Vect_ℚ`, with `n = 1`, `X = Y = ℚ`,
`e = 𝟙 ⊗ 𝟙` and counit `E(A, B) = A ⊗ B`. -/
noncomputable def vectSelfDualRat : TwoVect.UnitCounitData (TwoVect.VectSelfDual.vect ℚ) :=
  TwoVect.VectSelfDual.unitCounitData

end QT.Witnesses.AlgebraicTopology.TQFT.Extended.Dualizable
