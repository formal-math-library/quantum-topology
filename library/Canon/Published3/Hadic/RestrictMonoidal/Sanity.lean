/-
Tests of restriction along a homomorphism of topological bialgebras.
-/
import Canon.Hadic.ModuleCategory.Sanity
import Canon.Published3.Hadic.RestrictMonoidal

/-!
# Tests of restriction along a homomorphism of topological bialgebras

* The comparison isomorphisms send `v ⊗ w` to `v ⊗ w` and `1` to `1`.
* The endomorphism `T ↦ c T` of the bialgebra `k⟦X⟧[T]`, with `T` primitive, is an example: it
  multiplies the weights by `c`.
* The endomorphism `T ↦ T²` of the algebra `k⟦X⟧[T]` does not preserve the coproduct, and
  restriction along it does not carry tensor products to tensor products.
-/

namespace Published3.RestrictMonoidalSanity

open CategoryTheory PowerSeries Hadic Hadic.TopologicallyFreeModule Hadic.ModuleCategorySanity
open scoped TensorProduct

universe u v w

section General

variable {k : Type u} [CommRing k] {A : Type v} [Ring A] [Algebra k⟦X⟧ A] {B : Type w} [Ring B]
  [Algebra k⟦X⟧ B] {Δ : A →ₐ[k⟦X⟧] completedTensor k A A} {ε : A →ₐ[k⟦X⟧] k⟦X⟧}
  {Δ' : B →ₐ[k⟦X⟧] completedTensor k B B} {ε' : B →ₐ[k⟦X⟧] k⟦X⟧}

/-- An element of `B` acts on the restriction of a module as its image in `A`. -/
theorem restrict_obj_ρ (ψ : B →ₐ[k⟦X⟧] A) (M : TopologicallyFreeModule k A) (b : B) :
    ((restrict ψ).obj M).ρ b = M.ρ (ψ b) :=
  rfl

/-- **The comparison of the tensor products** sends `v ⊗ w` to `v ⊗ w`, without terms of positive
degree. -/
theorem restrictMonoidal_μ_apply (hA : IsBialgebra k Δ ε) (hB : IsBialgebra k Δ' ε')
    (ψ : B →ₐ[k⟦X⟧] A) (hΔ : ∀ b, completedTensorMap k ψ ψ (Δ' b) = Δ (ψ b))
    (hε : ∀ b, ε (ψ b) = ε' b) (M N : TopologicallyFreeModule k A) (v : M.V) (w : N.V)
    (n : ℕ) :
    letI := monoidalCategory hA
    letI := monoidalCategory hB
    letI := restrictMonoidal hA hB ψ hΔ hε
    (Functor.LaxMonoidal.μ (restrict ψ) M N).1 n (v ⊗ₜ[k] w) = if n = 0 then v ⊗ₜ[k] w else 0 := by
  cases n <;> rfl

/-- **The comparison of the unit modules** sends `1` to `1`, without terms of positive degree. -/
theorem restrictMonoidal_ε_apply (hA : IsBialgebra k Δ ε) (hB : IsBialgebra k Δ' ε')
    (ψ : B →ₐ[k⟦X⟧] A) (hΔ : ∀ b, completedTensorMap k ψ ψ (Δ' b) = Δ (ψ b))
    (hε : ∀ b, ε (ψ b) = ε' b) (n : ℕ) :
    letI := monoidalCategory hA
    letI := monoidalCategory hB
    letI := restrictMonoidal hA hB ψ hΔ hε
    (Functor.LaxMonoidal.ε (restrict ψ)).1 n (1 : k) = if n = 0 then (1 : k) else 0 := by
  cases n <;> rfl

end General

section Polynomial

variable (k : Type u) [CommRing k]

/-- The endomorphism of the algebra `k⟦X⟧[T]` with the value `p` at `T`. -/
noncomputable abbrev substitute (p : Polynomial k⟦X⟧) : Polynomial k⟦X⟧ →ₐ[k⟦X⟧] Polynomial k⟦X⟧ :=
  Polynomial.aeval p

/-- The endomorphism `T ↦ c T` preserves the coproduct for which `T` is primitive. -/
theorem completedTensorMap_polynomialComul (c : k⟦X⟧) (p : Polynomial k⟦X⟧) :
    completedTensorMap k (substitute k (c • Polynomial.X)) (substitute k (c • Polynomial.X))
      (polynomialComul k p) = polynomialComul k (substitute k (c • Polynomial.X) p) := by
  have h : (completedTensorMap k (substitute k (c • Polynomial.X))
      (substitute k (c • Polynomial.X))).comp (polynomialComul k) =
      (polynomialComul k).comp (substitute k (c • Polynomial.X)) := by
    refine Polynomial.algHom_ext ?_
    have h₁ : tmul k (c • Polynomial.X : Polynomial k⟦X⟧) (1 : Polynomial k⟦X⟧) =
        c • tmul k Polynomial.X 1 := by
      rw [tmul, tmul, ← map_smul, TensorProduct.smul_tmul']
    have h₂ : tmul k (1 : Polynomial k⟦X⟧) (c • Polynomial.X : Polynomial k⟦X⟧) =
        c • tmul k 1 Polynomial.X := by
      rw [tmul, tmul, ← map_smul, TensorProduct.tmul_smul]
    rw [AlgHom.comp_apply, AlgHom.comp_apply, polynomialComul_X, map_add, completedTensorMap_tmul,
      completedTensorMap_tmul, Polynomial.aeval_X, map_smul, polynomialComul_X, map_one, h₁, h₂,
      smul_add]
  exact AlgHom.congr_fun h p

/-- The endomorphism `T ↦ c T` preserves the counit `T ↦ 0`. -/
theorem aeval_zero_substitute (c : k⟦X⟧) (p : Polynomial k⟦X⟧) :
    Polynomial.aeval (0 : k⟦X⟧) (substitute k (c • Polynomial.X) p) =
      Polynomial.aeval (0 : k⟦X⟧) p := by
  have h : (Polynomial.aeval (0 : k⟦X⟧)).comp (substitute k (c • Polynomial.X)) =
      Polynomial.aeval (0 : k⟦X⟧) := Polynomial.algHom_ext (by simp)
  exact AlgHom.congr_fun h p

/-- **An example**: restriction along `T ↦ c T` as a monoidal functor. -/
noncomputable example (c : k⟦X⟧) :
    letI := monoidalCategory (isBialgebra_polynomial k)
    (restrict (substitute k (c • Polynomial.X))).Monoidal :=
  restrictMonoidal _ _ _ (completedTensorMap_polynomialComul k c) (aeval_zero_substitute k c)

/-- Restriction along `T ↦ c T` multiplies the weights by `c`. -/
theorem restrict_substitute_weightModule_ρ_X (c a : k) :
    ((restrict (substitute k ((C c : k⟦X⟧) • Polynomial.X))).obj (weightModule k a)).ρ
      Polynomial.X = (weightModule k (c * a)).ρ Polynomial.X := by
  refine congrArg (algebraMap k⟦X⟧ (FormalSeries (Module.End k k))) ?_
  change Polynomial.aeval (C a) (substitute k ((C c : k⟦X⟧) • Polynomial.X) Polynomial.X) =
    Polynomial.aeval (C (c * a) : k⟦X⟧) Polynomial.X
  rw [Polynomial.aeval_X, Polynomial.aeval_X, map_smul, Polynomial.aeval_X, smul_eq_mul, ← map_mul]

end Polynomial

section Square

/-- The action of a constant scalar as a series of linear maps. -/
theorem ofSeries_algebraMap {V : Type*} [AddCommGroup V] [Module ℚ V] (r : ℚ) :
    FormalHom.ofSeries (FormalSeries.toPowerSeries
      (algebraMap ℚ⟦X⟧ (FormalSeries (Module.End ℚ V)) (C r))) =
      FormalHom.const (r • LinearMap.id) := by
  funext n
  rw [FormalSeries.algebraMap_apply, PowerSeries.map_C, FormalHom.ofSeries_apply, coeff_C]
  rfl

/-- A series of linear maps that intertwines two different scalars is zero. -/
theorem eq_zero_of_intertwines {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W]
    [Module ℚ W] {f : ℕ → (V →ₗ[ℚ] W)} {s t : ℚ} (hst : s ≠ t)
    (h : Intertwines f (algebraMap ℚ⟦X⟧ (FormalSeries (Module.End ℚ V)) (C s))
      (algebraMap ℚ⟦X⟧ (FormalSeries (Module.End ℚ W)) (C t))) (n : ℕ) : f n = 0 := by
  have h' := congrFun h n
  rw [ofSeries_algebraMap, ofSeries_algebraMap, FormalHom.comp_const, FormalHom.const_comp] at h'
  dsimp only at h'
  rw [LinearMap.comp_smul, LinearMap.smul_comp, LinearMap.comp_id, LinearMap.id_comp,
    ← sub_eq_zero, ← sub_smul, smul_eq_zero, sub_eq_zero] at h'
  exact h'.resolve_left hst

/-- The module of weight `1` over `ℚ⟦X⟧[T]`, restricted along `T ↦ T²`. -/
noncomputable abbrev squareModule : TopologicallyFreeModule ℚ (Polynomial ℚ⟦X⟧) :=
  (restrict (substitute ℚ (Polynomial.X ^ 2))).obj (weightModule ℚ 1)

/-- On the tensor square of the restricted module `T` acts by the scalar `1² + 1² = 2`. -/
theorem tensorObj_squareModule_ρ_X :
    (tensorObj (polynomialComul ℚ) squareModule squareModule).ρ Polynomial.X =
      algebraMap ℚ⟦X⟧ (FormalSeries (Module.End ℚ (ℚ ⊗[ℚ] ℚ))) (C 2) := by
  have h := monoidalStruct_tensorObj_unit_ρ (isBialgebra_polynomial ℚ)
    ((Polynomial.aeval (C 1)).comp (substitute ℚ (Polynomial.X ^ 2)))
    ((Polynomial.aeval (C 1)).comp (substitute ℚ (Polynomial.X ^ 2))) (polynomialComul_X ℚ)
  refine Eq.trans h (congrArg _ ?_)
  simp only [AlgHom.comp_apply, Polynomial.aeval_X, map_pow, map_one, one_pow, mul_one]
  rw [one_add_one_eq_two, map_ofNat]

/-- On the restriction of the tensor square of the module of weight `1` the element `T` acts by the
scalar `(1 + 1)² = 4`. -/
theorem restrict_tensorObj_ρ_X :
    ((restrict (substitute ℚ (Polynomial.X ^ 2))).obj (tensorObj (polynomialComul ℚ)
      (weightModule ℚ 1) (weightModule ℚ 1))).ρ Polynomial.X =
      algebraMap ℚ⟦X⟧ (FormalSeries (Module.End ℚ (ℚ ⊗[ℚ] ℚ))) (C 4) := by
  have h := monoidalStruct_tensorObj_unit_ρ (isBialgebra_polynomial ℚ)
    (Polynomial.aeval (C 1)) (Polynomial.aeval (C 1)) (polynomialComul_X ℚ)
  have h' : substitute ℚ (Polynomial.X ^ 2) Polynomial.X = Polynomial.X ^ 2 := Polynomial.aeval_X _
  refine (congrArg (tensorObj (polynomialComul ℚ) (weightModule ℚ 1) (weightModule ℚ 1)).ρ h').trans
    ((map_pow _ _ _).trans ((congrArg (· ^ 2) h).trans ((map_pow _ _ _).symm.trans
      (congrArg _ ?_))))
  simp only [Polynomial.aeval_X, map_one, mul_one]
  rw [map_ofNat]
  norm_num

/-- **The coproduct must be preserved**: restriction along `T ↦ T²` does not carry the tensor square
of the module of weight `1` to a tensor square. -/
theorem isEmpty_restrict_square :
    IsEmpty (tensorObj (polynomialComul ℚ) squareModule squareModule ≅
      (restrict (substitute ℚ (Polynomial.X ^ 2))).obj
        (tensorObj (polynomialComul ℚ) (weightModule ℚ 1) (weightModule ℚ 1))) := by
  refine ⟨fun e => ?_⟩
  have h := e.hom.2 Polynomial.X
  rw [tensorObj_squareModule_ρ_X, restrict_tensorObj_ρ_X] at h
  have h0 : e.hom.1 = 0 := funext (eq_zero_of_intertwines (by norm_num) h)
  have h1 : FormalHom.comp e.inv.1 e.hom.1 = FormalHom.const LinearMap.id :=
    congrArg Subtype.val e.hom_inv_id
  rw [h0, FormalHom.comp_zero] at h1
  have h2 : (0 : ℚ ⊗[ℚ] ℚ) = 1 ⊗ₜ[ℚ] 1 :=
    LinearMap.congr_fun (congrFun h1 0) ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ))
  simpa using congrArg (TensorProduct.lid ℚ ℚ) h2

end Square

end Published3.RestrictMonoidalSanity
