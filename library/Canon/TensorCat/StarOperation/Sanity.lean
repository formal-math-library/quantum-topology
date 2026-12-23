import Canon.Lemmas.TensorCat.KreinSpace
import Canon.Lemmas.TensorCat.VecG.DaggerModels
import Canon.Lemmas.TensorCat.VecG.Unitary
import Canon.TensorCat.StarOperation

/-!
# Tests for `∗`-operations on `ℂ`-linear categories

A `∗`-operation is conjugate-linear, involutive and reverses composition, and so fixes
identities.  On a category carrying no monoidal structure the `∗`-operations are the daggers.
On a monoidal category a dagger is a `∗`-operation exactly when it commutes with tensor products
of morphisms, and a `∗`-operation commutes with the two whiskerings.

Examples: the conjugate transpose on the matrix model of graded vector spaces (for the trivial
group, finite-dimensional Hilbert spaces as matrices), and the adjoint for the indefinite forms
on finite-dimensional Kreĭn spaces, which is not positive.  Not examples: the transpose, which is
linear; the negative of the conjugate transpose, which does not reverse composition; the adjoint
for rescaled inner products, a dagger which does not commute with tensor products: it is a
`∗`-operation when the monoidal structure is forgotten, and not one on the monoidal category.
-/

namespace TensorCat.StarOperationSanity

universe v u

open CategoryTheory MonoidalCategory DaggerCategory

section Laws

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]

/-- A `∗`-operation is conjugate-linear. -/
theorem dagger_smul_add_smul {M : Option (MonoidalCategory C)} [StarOperation C M] {X Y : C}
    (a b : ℂ) (s t : X ⟶ Y) :
    dagger (a • s + b • t) = star a • dagger s + star b • dagger t := by
  rw [map_add, map_smulₛₗ, map_smulₛₗ]
  rfl

/-- A `∗`-operation is involutive. -/
theorem dagger_dagger_eq {M : Option (MonoidalCategory C)} [StarOperation C M] {X Y : C}
    (s : X ⟶ Y) : dagger (dagger s) = s :=
  dagger_dagger s

/-- A `∗`-operation reverses composition. -/
theorem dagger_comp_eq {M : Option (MonoidalCategory C)} [StarOperation C M] {X Y Z : C}
    (t : X ⟶ Y) (s : Y ⟶ Z) : dagger (t ≫ s) = dagger s ≫ dagger t :=
  dagger_comp t s

/-- A `∗`-operation fixes identities. -/
theorem dagger_id {M : Option (MonoidalCategory C)} [StarOperation C M] (X : C) :
    dagger (𝟙 X) = 𝟙 X := by
  have h := dagger_comp (dagger (𝟙 X)) (𝟙 X)
  rw [Category.comp_id, dagger_dagger, Category.comp_id] at h
  exact h.symm

/-- On a `ℂ`-linear category carrying no monoidal structure, the `∗`-operations are the
daggers: each dagger is the dagger of exactly one `∗`-operation. -/
theorem bijective_toDaggerCategory_none :
    Function.Bijective fun S : StarOperation C none => S.toDaggerCategory := by
  refine ⟨fun S T h => ?_, fun D => ⟨{ toDaggerCategory := D, dagger_tensorHom := ?_ }, rfl⟩⟩
  · cases S
    cases T
    cases h
    rfl
  · intro m hm
    cases hm

variable [MonoidalCategory C]

/-- On a monoidal category a `∗`-operation commutes with tensor products of morphisms. -/
theorem dagger_tensorHom_eq [StarOperation C (some inferInstance)] {W X Y Z : C} (s : W ⟶ X)
    (t : Y ⟶ Z) : dagger (s ⊗ₘ t) = dagger s ⊗ₘ dagger t :=
  StarOperation.dagger_tensorHom _ rfl s t

/-- On a monoidal category a `∗`-operation commutes with whiskering on the right. -/
theorem dagger_whiskerRight [StarOperation C (some inferInstance)] {W X : C} (s : W ⟶ X)
    (Y : C) : dagger (s ▷ Y) = dagger s ▷ Y := by
  rw [← tensorHom_id, dagger_tensorHom_eq, dagger_id, tensorHom_id]

/-- On a monoidal category a `∗`-operation commutes with whiskering on the left. -/
theorem dagger_whiskerLeft [StarOperation C (some inferInstance)] (X : C) {Y Z : C}
    (t : Y ⟶ Z) : dagger (X ◁ t) = X ◁ dagger t := by
  rw [← id_tensorHom, dagger_tensorHom_eq, dagger_id, id_tensorHom]

/-- A dagger on a monoidal category is a `∗`-operation exactly when it commutes with tensor
products of morphisms. -/
theorem exists_starOperation_iff (D : DaggerCategory C) :
    (∃ S : StarOperation C (some inferInstance), S.toDaggerCategory = D) ↔
      ∀ {W X Y Z : C} (f : W ⟶ X) (g : Y ⟶ Z),
        D.dagger (f ⊗ₘ g) = D.dagger f ⊗ₘ D.dagger g := by
  constructor
  · rintro ⟨S, rfl⟩ W X Y Z f g
    exact S.dagger_tensorHom _ rfl f g
  · intro h
    refine ⟨{ toDaggerCategory := D, dagger_tensorHom := ?_ }, rfl⟩
    intro m hm W X Y Z f g
    cases hm
    exact h f g

end Laws

section VecG

open VecG

variable {G : Type} [Group G] {ω : groupCohomology.mulCocycles₃ G ℂˣ}

/-- The conjugate transpose is a `∗`-operation on the matrix model of graded vector spaces over
`ℂ`; for the trivial group these are the finite-dimensional Hilbert spaces, as matrices. -/
theorem exists_starOperation_conjTranspose :
    ∃ S : StarOperation (VecG ℂ ω) (some inferInstance),
      ∀ (X Y : VecG ℂ ω) (f : X ⟶ Y) (j : Y.ι) (i : X.ι),
        mat (S.dagger f) j i = star (mat f i j) :=
  ⟨{ dagger_tensorHom := fun m hm W X Y Z f g => by
      cases hm
      exact adjoint_tensorHom f g }, fun _ _ _ _ _ => rfl⟩

/-- The transpose, without conjugation, is not a `∗`-operation: it is linear. -/
theorem not_exists_starOperation_transpose :
    ¬ ∃ S : StarOperation (VecG ℂ ω) (some inferInstance),
      ∀ (X Y : VecG ℂ ω) (f : X ⟶ Y), mat (S.dagger f) = (mat f).transpose := by
  rintro ⟨S, hS⟩
  have h0 : S.dagger (Complex.I • 𝟙 (single ℂ ω 1)) =
      star Complex.I • S.dagger (𝟙 (single ℂ ω 1)) := map_smulₛₗ _ _ _
  have h1 := congrArg mat h0
  rw [hS, mat_smul, mat_smul, hS, Complex.star_def, Complex.conj_I] at h1
  have h2 := congrFun (congrFun h1 PUnit.unit) PUnit.unit
  rw [Matrix.transpose_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.transpose_apply,
    mat_id, Matrix.one_apply_eq, smul_eq_mul, mul_one, smul_eq_mul, mul_one] at h2
  have h3 : (2 : ℂ) * Complex.I = 0 := by linear_combination h2
  simp at h3

/-- The negative of the conjugate transpose is not a `∗`-operation: it is conjugate-linear and
involutive, but it does not reverse composition. -/
theorem not_exists_starOperation_negAdjoint :
    ¬ ∃ S : StarOperation (VecG ℂ ω) (some inferInstance),
      ∀ (X Y : VecG ℂ ω) (f : X ⟶ Y), S.dagger f = negAdjoint f := by
  rintro ⟨S, hS⟩
  exact negAdjoint_id_ne (ω := ω) 1 ((hS _ _ _).symm.trans (dagger_id (M := some inferInstance) _))

/-- The adjoint for the inner products rescaled by `dim X + 1` is a dagger, but not a
`∗`-operation on the monoidal category: it does not commute with tensor products of
morphisms. -/
theorem not_exists_starOperation_weightedAdjoint :
    ¬ ∃ S : StarOperation (VecG ℂ ω) (some inferInstance),
      ∀ (X Y : VecG ℂ ω) (f : X ⟶ Y), S.dagger f = weightedAdjoint f := by
  rintro ⟨S, hS⟩
  have h := S.dagger_tensorHom _ rfl (unitDiag (ω := ω)) (unitDiag (ω := ω))
  rw [hS, hS] at h
  exact weightedAdjoint_tensorHom_ne h

/-- The same adjoint is a `∗`-operation once the monoidal structure is forgotten: without a
tensor product only the three laws of a dagger are asked. -/
theorem exists_starOperation_none_weightedAdjoint :
    ∃ S : StarOperation (VecG ℂ ω) none,
      ∀ (X Y : VecG ℂ ω) (f : X ⟶ Y), S.dagger f = weightedAdjoint f :=
  ⟨{ dagger :=
      { toFun := weightedAdjoint
        map_add' := weightedAdjoint_add
        map_smul' := weightedAdjoint_smul }
     dagger_comp := weightedAdjoint_comp
     dagger_dagger := weightedAdjoint_weightedAdjoint
     dagger_tensorHom := fun m hm => by cases hm }, fun _ _ _ => rfl⟩

end VecG

section Krein

/-- The adjoint for the indefinite forms is a `∗`-operation on finite-dimensional Kreĭn spaces,
and it is not positive: a `∗`-operation need not be. -/
theorem exists_starOperation_kreinAdjoint :
    ∃ S : StarOperation KreinSpace (some inferInstance),
      (∀ (X Y : KreinSpace) (f : X ⟶ Y), S.dagger f = KreinSpace.kreinAdjoint f) ∧
        ∃ (X Y : KreinSpace) (f : X ⟶ Y), S.dagger f ≫ f = 0 ∧ f ≠ 0 :=
  ⟨{ dagger := KreinSpace.kreinAdjoint
     dagger_comp := KreinSpace.kreinAdjoint_comp
     dagger_dagger := KreinSpace.kreinAdjoint_kreinAdjoint
     dagger_tensorHom := fun m hm W X Y Z f g => by
      cases hm
      exact KreinSpace.kreinAdjoint_tensorHom f g }, fun _ _ _ => rfl,
    KreinSpace.exists_kreinAdjoint_comp_self_eq_zero_and_ne_zero⟩

end Krein

end TensorCat.StarOperationSanity
