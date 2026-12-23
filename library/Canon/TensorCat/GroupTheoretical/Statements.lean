/-
Module categories over graded vector spaces with twisted associator, and the recognition of
group-theoretical fusion categories by Lagrangian subcategories of their centres.
-/
import Canon.CategoryTheory.Monoidal.Module.Opposite
import Canon.TensorCat.DrinfeldCenter
import Canon.TensorCat.FusionMorita
import Canon.TensorCat.GroupTheoretical
import Canon.TensorCat.Lagrangian
import Canon.TensorCat.OppositeDualCategory
import Canon.TensorCat.RightModuleCategory
import Canon.TensorCat.VecG.ConjugateCochain
import Canon.TensorCat.VecG.TwistedGroupAlgebra

/-!
# Group-theoretical fusion categories: statements

Module categories `M(L, ψ)` over `Vec_G^ω` (Example 9.7.2 and Remark 9.7.3 of Etingof, Gelaki,
Nikshych and Ostrik) and Corollary 9.13.6 of the same book.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory groupCohomology VecG

universe w v₁ u₁ v₂ u₂

/-- For a finite group `G`, a normalized 3-cocycle `ω`, a subgroup `H` and a 2-cochain `ψ` with
`dψ = ω|_H`, the category `M(H, ψ)` of left `A(H, ψ)`-modules is a semisimple indecomposable
right module category over `Vec_G^ω`.

Catalogue: qt-thm-w-module-categories-over-vec-g-from-twisted-group
First proved or stated (we believe): Ostrik (2003), Module categories over the Drinfeld double of a finite group [preprint 2002]. -/
theorem isIndecomposable_twistedModuleCat {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
    {G : Type} [Group G] [Finite G] (ω : mulCocycles₃ G kˣ)
    (hω : IsNormalizedMulCocycle₃ ω.1) (H : Subgroup G) (ψ : H → H → kˣ)
    (hψ : IsTwistedCochain ω H ψ) :
    IsRightModuleCategory k (VecG k ω) (TwistedModuleCat ω H ψ hψ) ∧
      IsSemisimple (TwistedModuleCat ω H ψ hψ) ∧
      IsIndecomposableRightModuleCategory (VecG k ω) (TwistedModuleCat ω H ψ hψ) :=
  sorry

/-- Every indecomposable finite semisimple right module category over `Vec_G^ω` is equivalent to
some `M(H, ψ)`.

Catalogue: qt-thm-w-indecomposable-module-categories-over-vec-g-come
First proved or stated (we believe): Ostrik (2003), Module categories over the Drinfeld double of a finite group [preprint 2002]. -/
theorem exists_isRightModuleEquivalent_twistedModuleCat {k : Type w} [Field k] [IsAlgClosed k]
    {G : Type} [Group G] [Finite G] (ω : mulCocycles₃ G kˣ)
    (hω : IsNormalizedMulCocycle₃ ω.1) (M : Type u₂) [Category.{v₂} M] [Preadditive M]
    [Linear k M] [MonoidalRightAction (VecG k ω) M] [IsRightModuleCategory k (VecG k ω) M]
    [IsFiniteAbelian k M] [IsSemisimple M]
    (hM : IsIndecomposableRightModuleCategory (VecG k ω) M) :
    ∃ (H : Subgroup G) (ψ : H → H → kˣ) (hψ : IsTwistedCochain ω H ψ),
      IsRightModuleEquivalent k (VecG k ω) M (TwistedModuleCat ω H ψ hψ) :=
  sorry

/-- When two module categories `M(L, ψ)` and `M(L', ψ')` over `Vec_G^ω` are equivalent. For every
`g` the conjugate cochain `ψ_g` is admissible and normalized on `g⁻¹ L g`, its twisted group
algebra is the conjugate algebra `δ_g^* ⊗ A(L, ψ) ⊗ δ_g`, and a cochain on `g⁻¹ L g` is
cohomologous to it exactly when it gives an algebra isomorphic to that one; `M(L, ψ)` and
`M(L', ψ')` are equivalent exactly when `L' = g⁻¹ L g` and `ψ'` is cohomologous to `ψ_g` for
some `g`.

Catalogue: qt-thm-w-when-two-module-categories-m-l-over-vec-g-are-eq
First proved or stated (we believe): Natale (2017), On the equivalence of module categories over a group-theoretical fusion category; Ostrik (2003), Module categories over the Drinfeld double of a finite group [parametrization by conjugacy classes of pairs]. -/
theorem isRightModuleEquivalent_twistedModuleCat_iff {k : Type w} [Field k] [IsAlgClosed k]
    {G : Type} [Group G] [Finite G] (ω : mulCocycles₃ G kˣ)
    (hω : IsNormalizedMulCocycle₃ ω.1) (L : Subgroup G) (ψ : L → L → kˣ)
    (hψ : IsTwistedCochain ω L ψ) (hn : ∀ a : L, ψ 1 a = 1 ∧ ψ a 1 = 1) :
    (∀ g : G, ∃ hg : IsTwistedCochain ω (L.map (MulAut.conj g⁻¹).toMonoidHom)
          (conjugateCochain ω g ψ le_rfl),
        (∀ a : L.map (MulAut.conj g⁻¹).toMonoidHom, conjugateCochain ω g ψ le_rfl 1 a = 1 ∧
            conjugateCochain ω g ψ le_rfl a 1 = 1) ∧
          Nonempty (twistedGroupAlgebra ω (L.map (MulAut.conj g⁻¹).toMonoidHom)
              (conjugateCochain ω g ψ le_rfl) hg ≅
            conjugateAlgebra g (twistedGroupAlgebra ω L ψ hψ)) ∧
          ∀ (φ : L.map (MulAut.conj g⁻¹).toMonoidHom → L.map (MulAut.conj g⁻¹).toMonoidHom → kˣ)
            (hφ : IsTwistedCochain ω (L.map (MulAut.conj g⁻¹).toMonoidHom) φ),
            IsCohomologousCochain (conjugateCochain ω g ψ le_rfl) φ ↔
              Nonempty (twistedGroupAlgebra ω (L.map (MulAut.conj g⁻¹).toMonoidHom) φ hφ ≅
                conjugateAlgebra g (twistedGroupAlgebra ω L ψ hψ))) ∧
      ∀ (L' : Subgroup G) (ψ' : L' → L' → kˣ) (hψ' : IsTwistedCochain ω L' ψ'),
        (∀ a : L', ψ' 1 a = 1 ∧ ψ' a 1 = 1) →
          (IsRightModuleEquivalent k (VecG k ω) (TwistedModuleCat ω L ψ hψ)
              (TwistedModuleCat ω L' ψ' hψ') ↔
            ∃ (g : G) (hL : L' = L.map (MulAut.conj g⁻¹).toMonoidHom),
              IsCohomologousCochain (conjugateCochain ω g ψ hL.le) ψ') :=
  sorry

/-- The Drinfeld centre of a group-theoretical fusion category has a Lagrangian subcategory, for
the linear structure that the centre inherits from the category. A fusion category `C` is
group-theoretical if, for some finite group `G`, it is tensor equivalent to the dual of `Vec_G^ω`
with respect to an indecomposable finite semisimple module category, with composition as tensor
product.

Convention: `IsFusionMoritaEquivalent k (VecG k ω) Cᴹᵒᵖ` says that `C`, with its own tensor product, is tensor equivalent to the dual with composition: the notion reverses the tensor product of the dual, and `ᴹᵒᵖ` that of `C`. The module category lies in the universes of `Vec_G^ω`.

Catalogue: qt-thm-w-centre-of-a-group-theoretical-fusion-category-ha
First proved or stated (we believe): Drinfeld, Gelaki, Nikshych, Ostrik (2007), Group-theoretical properties of nilpotent modular categories. -/
theorem exists_isLagrangianSubcategory_drinfeldCenter {k : Type w} [Field k] [IsAlgClosed k]
    [CharZero k] (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C] :
    (∃ (_ : Preadditive (DrinfeldCenter C)) (_ : Linear k (DrinfeldCenter C)),
        DrinfeldCenter.IsInherited k C) ∧
      (IsGroupTheoretical k C →
        ∀ [Preadditive (DrinfeldCenter C)] [Linear k (DrinfeldCenter C)],
          DrinfeldCenter.IsInherited k C →
            ∃ E : ObjectProperty (DrinfeldCenter C), IsLagrangianSubcategory k E) ∧
      ∀ (G : Type) [Group G] [Finite G] (ω : mulCocycles₃ G kˣ),
        IsFusionMoritaEquivalent k (VecG k ω) Cᴹᵒᵖ → IsGroupTheoretical k C :=
  sorry

/-- A fusion category whose Drinfeld centre has a Lagrangian subcategory is categorically Morita
equivalent to some `Vec_G^ω`, and so is group-theoretical.

Convention: beside the Morita equivalence the module category is asserted to be finite semisimple and indecomposable, with `Vec_G^ω` carrying the opposite of the tensor product of `C*_M`, that is, tensor equivalent to `TensorCat.oppositeDualCat k C M`.

Catalogue: qt-thm-w-a-lagrangian-subcategory-of-the-centre-implies-t
First proved or stated (we believe): Drinfeld, Gelaki, Nikshych, Ostrik (2007), Group-theoretical properties of nilpotent modular categories. -/
theorem exists_vecG_dual_of_isLagrangianSubcategory {k : Type w} [Field k] [IsAlgClosed k]
    [CharZero k] (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C] :
    (∃ (_ : Preadditive (DrinfeldCenter C)) (_ : Linear k (DrinfeldCenter C)),
        DrinfeldCenter.IsInherited k C) ∧
      ∀ [Preadditive (DrinfeldCenter C)] [Linear k (DrinfeldCenter C)],
        DrinfeldCenter.IsInherited k C → ∀ E : ObjectProperty (DrinfeldCenter C),
          IsLagrangianSubcategory k E →
            (∃ (G : Type) (_ : Group G) (_ : Finite G) (ω : mulCocycles₃ G kˣ),
              IsMoritaEquivalent k C (VecG k ω) ∧
                ∃ (M : Type max u₁ v₁) (_ : Category.{v₁} M) (_ : Preadditive M)
                  (_ : Linear k M) (_ : MonoidalLeftAction C M) (_ : IsModuleCategory k C M),
                  IsFiniteAbelian k M ∧ IsSemisimple M ∧ IsIndecomposableModuleCategory C M ∧
                    IsTensorEquivalent k (VecG k ω) (oppositeDualCat k C M)) ∧
              IsGroupTheoretical k C :=
  sorry

end TensorCat
