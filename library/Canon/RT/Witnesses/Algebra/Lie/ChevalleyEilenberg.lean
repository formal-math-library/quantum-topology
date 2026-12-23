import Canon.Algebra.Lie.ChevalleyEilenberg

noncomputable section

open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace RT.Witnesses.Algebra.Lie.ChevalleyEilenberg

open LieAlgebra.JetSpace MvPolynomial

variable (R : Type*) [CommRing R] (C : Type*)

/-- The `y_{α,n}`-component of the translation by `f ⊗ v ∈ R[[t]] ⊗ R^C`: `f_n · v_α`. -/
def jetCoeff (α : C) (n : ℕ) : PowerSeries R ⊗[R] (C → R) →ₗ[R] R :=
  TensorProduct.lift ((LinearMap.mul R R).compl₂ (LinearMap.proj α) ∘ₗ PowerSeries.coeff n)

@[simp]
theorem jetCoeff_tmul (α : C) (n : ℕ) (f : PowerSeries R) (v : C → R) :
    jetCoeff R C α n (f ⊗ₜ v) = PowerSeries.coeff n f * v α := rfl

/-- The infinitesimal translation vector field `∑_{α,n} f_n v_α ∂/∂y_{α,n}` of `U[[t]]`. -/
def translationField :
    PowerSeries R ⊗[R] (C → R) →ₗ[R]
      Derivation R (coordinateRing R C) (coordinateRing R C) :=
  (mkDerivationEquiv R).toLinearMap ∘ₗ
    LinearMap.pi fun p : C × ℕ => Algebra.linearMap R (coordinateRing R C) ∘ₗ jetCoeff R C p.1 p.2

theorem translationField_X (x : PowerSeries R ⊗[R] (C → R)) (p : C × ℕ) :
    translationField R C x (X p) = algebraMap R (coordinateRing R C) (jetCoeff R C p.1 p.2 x) :=
  mkDerivation_X _ _ _

/-- `L₊𝔲 = R[[t]] ⊗ R^C` is abelian. -/
theorem lie_eq_zero (x y : PowerSeries R ⊗[R] (C → R)) : ⁅x, y⁆ = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => exact zero_lie (L := PowerSeries R ⊗[R] (C → R)) y
  | tmul a v =>
    induction y using TensorProduct.induction_on with
    | zero => exact lie_zero (M := PowerSeries R ⊗[R] (C → R)) (a ⊗ₜ[R] v)
    | tmul b w =>
      rw [LieAlgebra.ExtendScalars.bracket_tmul, Ring.lie_def, mul_comm v w, sub_self,
        TensorProduct.tmul_zero]
    | add y₁ y₂ h₁ h₂ => exact (lie_add (a ⊗ₜ[R] v) y₁ y₂).trans (by rw [h₁, h₂, add_zero])
  | add x₁ x₂ h₁ h₂ => exact (add_lie x₁ x₂ y).trans (by rw [h₁, h₂, add_zero])

/-- The natural action of `L₊𝔲`, `𝔲 = R^C`, on functions on the jet space `U[[t]]`, `U = 𝔾_a^C`,
by infinitesimal translations. -/
def translationAction : Action R C (PowerSeries R ⊗[R] (C → R)) where
  toLieHom :=
    { translationField R C with
      map_lie' := by
        intro x y
        change translationField R C ⁅x, y⁆ = ⁅translationField R C x, translationField R C y⁆
        rw [lie_eq_zero, map_zero]
        refine MvPolynomial.derivation_ext fun p => ?_
        rw [Derivation.zero_apply, Derivation.commutator_apply, translationField_X,
          translationField_X, Derivation.map_algebraMap, Derivation.map_algebraMap, sub_zero] }

theorem translationAction_X (x : PowerSeries R ⊗[R] (C → R)) (p : C × ℕ) :
    (translationAction R C).toLieHom x (X p) =
      algebraMap R (coordinateRing R C) (jetCoeff R C p.1 p.2 x) :=
  translationField_X R C x p

/-- The action is faithful on coordinates: `t ⊗ e_α` moves `y_{α,1}` by `1`. -/
theorem translationAction_X_tmul [DecidableEq C] (α : C) :
    (translationAction R C).toLieHom (PowerSeries.X ⊗ₜ Pi.single α 1) (X (α, 1)) = 1 := by
  rw [translationAction_X, jetCoeff_tmul]
  simp

/-- The translation action of `L₊𝔲 = ℚ[[t]] ⊗ ℚ²` on `ℚ[y_{α,n}]`, functions on `U[[t]]` for
`U = 𝔾_a²` (the unipotent radical `N₊` of `SL₂ × SL₂`, `C` its two positive roots).
See more: Frenkel, *Langlands correspondence for loop groups*, §5.6.3, p. 155 (`L₊𝔫₊` acting on
functions on `N₊[[t]]`). Catalogue: rt-con-ring-m-g-c-functions-jet-space-u-t-action-l-g -/
def jetTranslation : Action ℚ (Fin 2) (PowerSeries ℚ ⊗[ℚ] (Fin 2 → ℚ)) :=
  translationAction ℚ (Fin 2)

end RT.Witnesses.Algebra.Lie.ChevalleyEilenberg
