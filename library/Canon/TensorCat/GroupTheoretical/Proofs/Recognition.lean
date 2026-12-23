/-
A Lagrangian subcategory of the centre makes a fusion category group-theoretical.
-/
import Canon.Lemmas.TensorCat.GroupTheoretical.LagrangianRecognition
import Canon.TensorCat.GroupTheoretical.Statements

/-!
# Recognition of group-theoretical fusion categories by Lagrangian subcategories

The sufficiency direction of Corollary 9.13.6 of Etingof, Gelaki, Nikshych and Ostrik.
-/

universe w v₁ u₁

open CategoryTheory MonoidalCategory groupCohomology

namespace TensorCat

/-- A fusion category whose Drinfeld centre has a Lagrangian subcategory is categorically Morita
equivalent to some `Vec_G^ω`, and so is group-theoretical.

Route: as in Proposition 9.13.5, the algebra `Fun(K)` of a Lagrangian `E ≅ Rep(K)` gives the pointed
category, here directly as a dual of `C`: a connected summand of its underlying algebra in `C` has
right modules on which `E` acts by copies of the identity
(`TensorCat.GroupTheoretical.exists_trivializing_algebra`), the dual category of these modules is
pointed as `E` is its own centralizer
(`TensorCat.GroupTheoretical.isPointed_moduleEnd_of_trivialized`) and pointed fusion categories are
`Vec_G^ω` (`TensorCat.exists_isTensorEquivalent_vecG_of_isPointed`); these are assembled in
`TensorCat.GroupTheoretical.exists_vecG_dual`. Departure: the de-equivariantization of the centre
with its faithful grading (Proposition 9.13.2) and dimension count, its equivariantization (Theorem
8.23.3) and Theorem 8.12.3 (categories with equivalent centres are Morita equivalent) are not used;
pointedness comes from the surjectivity of the centre onto the dual category and the half-braidings,
without Frobenius–Perron dimensions. -/
theorem exists_vecG_dual_of_isLagrangianSubcategory_proved {k : Type w} [Field k] [IsAlgClosed k]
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
              IsGroupTheoretical k C := by
  refine ⟨⟨inferInstance, inferInstance, DrinfeldCenter.isInherited k C⟩, ?_⟩
  intro _ _ hZ E hE
  obtain rfl := hZ.preadditive_eq
  obtain rfl := DrinfeldCenter.IsInherited.linear_eq hZ
  exact GroupTheoretical.exists_vecG_dual k C E hE

end TensorCat
