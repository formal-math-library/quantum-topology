/-
The bracket of the l-centre is the standard bracket of the dual group.
-/
import Canon.Lemmas.FurtherTheory.DualPoissonGroup.PoissonLie
import Canon.Lemmas.RingTheory.LaurentTaylor
import Canon.QuantumGroup.DualPoissonGroup.Proofs.Classical.BracketFormula
import Canon.QuantumGroup.DualPoissonGroup.Proofs.Translations

/-!
# Comparison of the two brackets

Let `θ` identify the regular functions of `G*` with `Z₀` so that the identity points agree and the
translations of `Z₀` act on the coefficients as the invariant fields of `G*`.  The difference of
the bracket of two coefficients and `-2l² / ζ` times the standard formula then vanishes at the
identity and is stable under translations, so it is zero.

## Main results

* `Uq.bracket_coefficientFamily`: the bracket of two coefficients.
* `Uq.exists_standardDualPoisson`: the bracket is a multiple of a standard structure.
-/

noncomputable section

open AddMonoidAlgebra LaurentCotangent InfinitesimalTranslation CartanMatrix
open scoped TensorProduct

namespace QuantumGroup

namespace Uq

universe u

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} (hC : C.IsFiniteType)

/-- The tensor moved by an invariant field, by its pairings. -/
theorem rTensor_add_lTensor_factorTensor (d : Matrix.ToLieAlgebra ℂ C.cartan) (s s' : Fin 2) :
    ((LieAlgebra.ad ℂ _ (C.factorHalfAdjoint hC s d)).rTensor _
        (factorTensor (TensorProduct.comm ℂ _ _ (C.rMatrix hC)) s s') +
      (LieAlgebra.ad ℂ _ (C.factorHalfAdjoint hC s' d)).lTensor _
        (factorTensor (TensorProduct.comm ℂ _ _ (C.rMatrix hC)) s s')) =
      -∑ i, ∑ j, C.invariantForm hC d ⁅C.someBasis hC i, C.someBasis hC j⁆ •
        (C.factorHalfAdjoint hC s (C.someDualBasis hC i) ⊗ₜ
          C.factorHalfAdjoint hC s' (C.someDualBasis hC j)) := by
  refine C.eq_of_pairTensor_eq hC fun a b => ?_
  have h : ∀ (A A' : Matrix.ToLieAlgebra ℂ C.cartan) (z),
      C.pairTensor hC a b ((LieAlgebra.ad ℂ _ A).rTensor _ z +
        (LieAlgebra.ad ℂ _ A').lTensor _ z) =
        -(C.pairTensor hC ⁅A, a⁆ b z + C.pairTensor hC a ⁅A', b⁆ z) := fun A A' z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul u v =>
      simp only [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, LieAlgebra.ad_apply, map_add,
        C.pairTensor_tmul, C.invariantForm_lie_right hC a, C.invariantForm_lie_right hC b]
      rw [C.invariantForm_lie hC A a, C.invariantForm_lie hC A' b, ← lie_skew a u, ← lie_skew b v,
        map_neg, map_neg]
      ring
    | add x y hx hy => simp only [map_add] at hx hy ⊢; linear_combination hx + hy
  have hdual : ∀ (t : Fin 2) (z : Matrix.ToLieAlgebra ℂ C.cartan) i,
      C.invariantForm hC z (C.factorHalfAdjoint hC t (C.someDualBasis hC i)) =
        (C.someBasis hC).repr (C.factorHalf hC t z) i := fun t z i => by
    rw [C.invariantForm_comm hC, C.invariantForm_factorHalfAdjoint,
      C.invariantForm_someDualBasis]
  rw [h, factorTensor, TensorProduct.comm_comm, C.pairTensor_linearised hC, map_neg, neg_inj]
  conv_lhs => rw [← (C.someBasis hC).sum_repr (C.factorHalf hC s a),
    ← (C.someBasis hC).sum_repr (C.factorHalf hC s' b)]
  simp only [sum_lie, lie_sum, smul_lie, lie_smul, map_sum, map_smul, C.pairTensor_tmul, hdual,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Finset.sum_congr rfl fun j _ => by ring

variable {ζ : ℂˣ} {l : ℕ} (hl : 1 < l) (hodd : Odd l) (hd : ∀ i, l.Coprime (C.d i))
  (hζ : IsPrimitiveRoot (ζ : ℂ) l) {w : List I} (hw : C.IsLongestWord w)
  {Δ : AddMonoidAlgebra ℂ ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) →ₐ[ℂ]
      AddMonoidAlgebra ℂ ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) ⊗[ℂ]
        AddMonoidAlgebra ℂ ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ))}
  (hε : ∀ f, contractRight (aug ℂ (Fin w.length) I (Fin w.length)).toLinearMap (Δ f) = f)
  (hP : ∀ f g, Δ ((lCenterBracket hC hl hodd hd hζ hw).bracket f g) =
      (lCenterBracket hC hl hodd hd hζ hw).tensorBracket (Δ f) (Δ g))
  (G : Fin 2 → Module.Dual ℂ (Matrix.ToLieAlgebra ℂ C.cartan) →ₗ[ℂ]
    Matrix.ToLieAlgebra ℂ C.cartan →ₗ[ℂ]
      AddMonoidAlgebra ℂ ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)))
  (hG : ∀ d s φ x, translation Δ lin_mul hε (tangentFunctional hC hl hodd hd hζ hw d) (G s φ x) =
    G s φ ⁅C.factorHalfAdjoint hC s d, x⁆)

/-- The difference of the bracket and the formula. -/
def bracketDefect (s : Fin 2) (φ : Module.Dual ℂ (Matrix.ToLieAlgebra ℂ C.cartan))
    (x : Matrix.ToLieAlgebra ℂ C.cartan) (s' : Fin 2)
    (ψ : Module.Dual ℂ (Matrix.ToLieAlgebra ℂ C.cartan)) (y : Matrix.ToLieAlgebra ℂ C.cartan) :
    AddMonoidAlgebra ℂ ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) :=
  (lCenterBracket hC hl hodd hd hζ hw).bracket (G s φ x) (G s' ψ y) -
    (-((2 : ℂ) * l * l / (ζ : ℂ))) •
      bracketFormula G (TensorProduct.comm ℂ _ _ (C.rMatrix hC)) s φ x s' ψ y

include hP hG in
/-- A translation moves the difference as the invariant field moves the coefficients. -/
theorem translation_bracketDefect (d : Matrix.ToLieAlgebra ℂ C.cartan) (s : Fin 2)
    (φ : Module.Dual ℂ (Matrix.ToLieAlgebra ℂ C.cartan)) (x : Matrix.ToLieAlgebra ℂ C.cartan)
    (s' : Fin 2) (ψ : Module.Dual ℂ (Matrix.ToLieAlgebra ℂ C.cartan))
    (y : Matrix.ToLieAlgebra ℂ C.cartan) :
    translation Δ lin_mul hε (tangentFunctional hC hl hodd hd hζ hw d)
        (bracketDefect hC hl hodd hd hζ hw G s φ x s' ψ y) =
      bracketDefect hC hl hodd hd hζ hw G s φ ⁅C.factorHalfAdjoint hC s d, x⁆ s' ψ y +
        bracketDefect hC hl hodd hd hζ hw G s φ x s' ψ ⁅C.factorHalfAdjoint hC s' d, y⁆ := by
  set e := cotangentEquiv hC hl hodd hd hζ hw with he
  set c := -((ζ : ℂ) / (2 * l * l)) with hc
  have hc0 : c ≠ 0 := by
    have : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    simp [hc, this, ζ.ne_zero]
  have ht : -((2 : ℂ) * l * l / (ζ : ℂ)) = c⁻¹ := by
    rw [hc, ← neg_inv, inv_div]
  let b := (C.someBasis hC).map e
  have hcoord : ∀ i, b.coord i =
      tangentFunctional hC hl hodd hd hζ hw (c⁻¹ • C.someDualBasis hC i) := fun i => by
    refine LinearMap.ext fun z => ?_
    rw [tangentFunctional_apply, map_smul, LinearMap.smul_apply, C.invariantForm_someDualBasis,
      smul_eq_mul, ← hc, ← mul_assoc, mul_inv_cancel₀ hc0, one_mul]
    simp [b, e]
  have hL : ∀ i j, tangentFunctional hC hl hodd hd hζ hw d
      (linBracket hC hl hodd hd hζ hw (b i) (b j)) =
        c * C.invariantForm hC d ⁅C.someBasis hC i, C.someBasis hC j⁆ := fun i j => by
    simp only [b, Module.Basis.map_apply, e]
    rw [← cotangentEquiv_lie, tangentFunctional_apply, LinearEquiv.symm_apply_apply, hc]
  have hT : ∀ i s φ x, translation Δ lin_mul hε (b.coord i) (G s φ x) =
      c⁻¹ • G s φ ⁅C.factorHalfAdjoint hC s (C.someDualBasis hC i), x⁆ := fun i s φ x => by
    rw [hcoord, hG, map_smul, smul_lie, map_smul]
  have hD := fun s φ x => hG d s φ x
  have hF := derivation_bracketFormula G (TensorProduct.comm ℂ _ _ (C.rMatrix hC))
    (translation Δ lin_mul hε (tangentFunctional hC hl hodd hd hζ hw d))
    (fun s => C.factorHalfAdjoint hC s d) hD s φ x s' ψ y
  rw [rTensor_add_lTensor_factorTensor hC d s s'] at hF
  rw [bracketDefect, map_sub, Derivation.map_smul,
    translation_bracket lin_mul Δ hε (lCenterBracket hC hl hodd hd hζ hw) hP
      (lin_lCenterBracket hC hl hodd hd hζ hw) b, hG, hG]
  simp only [hT, hL]
  simp only [map_neg, neg_neg, map_sum, map_smul, pairCoeff_tmul] at hF
  simp only [bracketDefect]
  rw [sub_sub, sub_eq_iff_eq_add] at hF
  rw [hF]
  simp only [smul_add, Finset.smul_sum, smul_smul, smul_mul_smul_comm, ht]
  have hsum : ∀ i j, c * C.invariantForm hC d ⁅C.someBasis hC i, C.someBasis hC j⁆ *
      (c⁻¹ * c⁻¹) = c⁻¹ * C.invariantForm hC d ⁅C.someBasis hC i, C.someBasis hC j⁆ := fun i j => by
    field_simp
  simp only [hsum]
  abel

variable (hε' : ∀ f, contractLeft (aug ℂ (Fin w.length) I (Fin w.length)).toLinearMap (Δ f) = f)
  (hG0 : ∀ s φ x, aug ℂ (Fin w.length) I (Fin w.length) (G s φ x) = φ x)

include hε hε' hP hG hG0 in
/-- **The bracket of two coefficients is `-2l² / ζ` times the formula.** -/
theorem bracket_eq_bracketFormula (s : Fin 2)
    (φ : Module.Dual ℂ (Matrix.ToLieAlgebra ℂ C.cartan)) (x : Matrix.ToLieAlgebra ℂ C.cartan)
    (s' : Fin 2) (ψ : Module.Dual ℂ (Matrix.ToLieAlgebra ℂ C.cartan))
    (y : Matrix.ToLieAlgebra ℂ C.cartan) :
    (lCenterBracket hC hl hodd hd hζ hw).bracket (G s φ x) (G s' ψ y) =
      (-((2 : ℂ) * l * l / (ζ : ℂ))) •
        bracketFormula G (TensorProduct.comm ℂ _ _ (C.rMatrix hC)) s φ x s' ψ y := by
  let W := Submodule.span ℂ
    {f | ∃ s φ x s' ψ y, bracketDefect hC hl hodd hd hζ hw G s φ x s' ψ y = f}
  refine sub_eq_zero.1 (eq_zero_of_stable
    (fun d => translation Δ lin_mul hε (tangentFunctional hC hl hodd hd hζ hw d))
    (fun z hz => ?_) (W := W) (fun f hf => ?_) (fun d f hf => ?_) _
    (Submodule.subset_span ⟨s, φ, x, s', ψ, y, rfl⟩))
  · refine (Module.forall_dual_apply_eq_zero_iff ℂ z).1 fun v => ?_
    obtain ⟨d, rfl⟩ := tangentFunctional_surjective hC hl hodd hd hζ hw v
    have h := hz d
    rwa [apply_translation lin_mul Δ hε hε', lin_lift] at h
  · refine (Submodule.span_le (p := LinearMap.ker
      (aug ℂ (Fin w.length) I (Fin w.length)).toLinearMap)).2 ?_ hf
    rintro _ ⟨s, φ, x, s', ψ, y, rfl⟩
    refine LinearMap.mem_ker.2 ?_
    have h : ∀ z, aug ℂ (Fin w.length) I (Fin w.length) (movedCoeff G s φ x s' ψ y z) =
        aug ℂ (Fin w.length) I (Fin w.length) (pairCoeff G s φ x s' ψ y z) := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul a b => simp [map_mul, hG0]
    simp [bracketDefect, aug_lCenterBracket hC hl hodd hd hζ hw, bracketFormula, h]
  · induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨s, φ, x, s', ψ, y, rfl⟩ := hf
      rw [translation_bracketDefect hC hl hodd hd hζ hw hε hP G hG]
      exact add_mem (Submodule.subset_span ⟨_, _, _, _, _, _, rfl⟩)
        (Submodule.subset_span ⟨_, _, _, _, _, _, rfl⟩)
    | zero => simp
    | add f g _ _ hf hg => rw [map_add]; exact add_mem hf hg
    | smul r f _ hf => rw [Derivation.map_smul]; exact W.smul_mem r hf

section Transport

variable (θ : dualGroupFunctions C.cartan ≃ₐ[ℂ]
    AddMonoidAlgebra ℂ ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)))
  (hθ0 : ∀ s φ x,
    aug ℂ (Fin w.length) I (Fin w.length) (θ (coefficientFamily C.cartan s φ x)) = φ x)
  (hθD : ∀ d s φ x,
    translation Δ lin_mul hε (tangentFunctional hC hl hodd hd hζ hw d)
        (θ (coefficientFamily C.cartan s φ x)) =
      θ (coefficientFamily C.cartan s φ ⁅C.factorHalfAdjoint hC s d, x⁆))

include hε hε' hP hθ0 hθD

/-- **The bracket of two coefficients is `-2l² / ζ` times the standard formula.** -/
theorem bracket_coefficientFamily (s : Fin 2)
    (φ : Module.Dual ℂ (Matrix.ToLieAlgebra ℂ C.cartan)) (x : Matrix.ToLieAlgebra ℂ C.cartan)
    (s' : Fin 2) (ψ : Module.Dual ℂ (Matrix.ToLieAlgebra ℂ C.cartan))
    (y : Matrix.ToLieAlgebra ℂ C.cartan) :
    (lCenterBracket hC hl hodd hd hζ hw).bracket (θ (coefficientFamily C.cartan s φ x))
        (θ (coefficientFamily C.cartan s' ψ y)) =
      (-((2 : ℂ) * l * l / (ζ : ℂ))) •
        θ (bracketFormula (coefficientFamily C.cartan) (TensorProduct.comm ℂ _ _ (C.rMatrix hC))
          s φ x s' ψ y) :=
  (bracket_eq_bracketFormula hC hl hodd hd hζ hw hε hP
      (fun i => (coefficientFamily C.cartan i).compr₂ θ.toAlgHom.toLinearMap) hθD hε' hθ0
      s φ x s' ψ y).trans
    (congrArg _ (map_bracketFormula (coefficientFamily C.cartan) θ.toAlgHom _ s φ x s' ψ y).symm)

/-- **The bracket of `Z₀` is a nonzero multiple of a standard Poisson structure of `G*`.** -/
theorem exists_standardDualPoisson :
    ∃ (Q : PoissonAlgebra ℂ (dualGroupFunctions C.cartan)) (t : ℂ),
      t ≠ 0 ∧ (∃ c, IsStandardDualPoisson C hC c Q) ∧
        ∀ f g, (lCenterBracket hC hl hodd hd hζ hw).bracket (θ f) (θ g) =
          t • θ (Q.bracket f g) := by
  set t := -((2 : ℂ) * l * l / (ζ : ℂ)) with ht
  have ht0 : t ≠ 0 := by
    have : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    simp [ht, this, ζ.ne_zero]
  set P := lCenterBracket hC hl hodd hd hζ hw
  let Q : PoissonAlgebra ℂ (dualGroupFunctions C.cartan) :=
    { bracket := (P.bracket.compl₁₂ θ.toAlgHom.toLinearMap θ.toAlgHom.toLinearMap).compr₂
        (t⁻¹ • θ.symm.toAlgHom.toLinearMap)
      bracket_self := fun a => by simp [P.bracket_self]
      jacobi := fun a b c => by
        simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.smul_apply,
          AlgHom.toLinearMap_apply, AlgEquiv.coe_toAlgHom, map_smul, LinearMap.smul_apply,
          AlgEquiv.apply_symm_apply]
        rw [P.jacobi, map_add, smul_add, smul_add]
      leibniz := fun a b c => by
        simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.smul_apply,
          AlgHom.toLinearMap_apply, AlgEquiv.coe_toAlgHom, map_mul, P.leibniz, map_add,
          AlgEquiv.symm_apply_apply, smul_mul_assoc, mul_smul_comm] }
  have hr : IsStandardRMatrix C.cartan
      (TensorProduct.comm ℂ _ _ (TensorProduct.comm ℂ _ _ (C.rMatrix hC))) := by
    rw [TensorProduct.comm_comm]
    exact C.isStandardRMatrix_rMatrix hC
  refine ⟨Q, t, ht0, ⟨_, (FurtherTheory.DualPoissonFiniteType.isStandardDualPoisson_iff hC hr Q).2
    fun s φ x s' ψ y => funext fun p => ?_⟩, fun f g => ?_⟩
  · refine .trans ?_ (coe_bracketFormula_coefficientFamily C.cartan _ s φ x s' ψ y p)
    refine congrArg (fun f : dualGroupFunctions C.cartan => (f : dualGroup C.cartan → ℂ) p) ?_
    simp only [Q, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.smul_apply,
      AlgHom.toLinearMap_apply, AlgEquiv.coe_toAlgHom, ← coefficientFamily_apply]
    rw [bracket_coefficientFamily hC hl hodd hd hζ hw hε hP hε' θ hθ0 hθD, map_smul,
      AlgEquiv.symm_apply_apply, ← ht, smul_smul, inv_mul_cancel₀ ht0, one_smul]
  · simp only [Q, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.smul_apply,
      AlgHom.toLinearMap_apply, AlgEquiv.coe_toAlgHom, map_smul, AlgEquiv.apply_symm_apply,
      smul_smul, mul_inv_cancel₀ ht0, one_smul]

end Transport

end Uq

end QuantumGroup
