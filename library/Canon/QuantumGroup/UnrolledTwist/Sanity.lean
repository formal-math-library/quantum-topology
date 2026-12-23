/-
Tests for the twist of the weight modules of the unrolled quantum group of `sl(2)`.
-/
import Canon.QuantumGroup.UnrolledTwist
import Canon.ModifiedTrace
import Canon.Lemmas.ModifiedTrace.Ribbon
import Canon.Lemmas.QuantumGroup.UnrolledDuality

/-!
# Tests for `QuantumGroup.UnrolledSl2.WeightModuleB.twist`

* The components of the twist are inverse to the ribbon operator.
* The twist satisfies the balancing axiom `θ_{X ⊗ Y} = (θ_X ⊗ θ_Y) ∘ c_{Y,X} ∘ c_{X,Y}` for the
  braiding of the weight modules and commutes with duals: it is a ribbon structure.  The
  evaluation on the other side that it induces is `v ⊗ φ ↦ φ (K ^ (1 - r) v)`, and the
  coevaluation on the other side is `1 ↦ ∑ v_i^* ⊗ K ^ (r - 1) v_i`; the two are duality
  morphisms, and morphisms of weight modules move across them as their duals.
* A pairing moved to the other order of its factors by the braiding and the twist is the pairing
  precomposed with `K ^ (1 - r)` on the moved factor.  The pairings of `V_α` with `V_{-α}` can be
  normalised so that each is obtained from the other in this way: this is Proposition 6.1 of the
  source, and at `α = 0` it says that `V_0` is self-dual with indicator `1`.
* Values: the scalar `q ^ (μ² / 2 - (r - 1) μ)` on a highest weight vector of weight `μ`, the
  scalar `q ^ ((α² - (r - 1)²) / 2)` on the module `V_α`, the scalars on the simple modules
  `S_i`, `-i` on the module `S_1` at `r = 3`, the identity on the modules `σ ^ k` for `r` not
  divisible by `4`, and `-1` on `σ` for `r = 4`.  The twist is not the identity at `r = 3`.
* Outside the source's range: at `r = 1` the operators `E` and `F` act by zero and the twist is
  the scalar `exp (π i μ² / 2)` on a weight vector of weight `μ`.
-/

namespace QuantumGroup

namespace UnrolledSl2

namespace WeightModuleB

open CategoryTheory MonoidalCategory
open scoped TensorProduct

variable {r : ℕ} [NeZero r]

/-- The ribbon operator undoes the component of the twist. -/
theorem ribbonOperator_twist_hom_app_apply (V : WeightModuleB r) (v : V.obj.V) :
    ribbonOperator V (((twist r).hom.app V).hom.1 v) = v :=
  (ribbonOperatorEquiv V).apply_symm_apply v

/-- The component of the twist undoes the ribbon operator. -/
theorem twist_hom_app_ribbonOperator_apply (V : WeightModuleB r) (v : V.obj.V) :
    ((twist r).hom.app V).hom.1 (ribbonOperator V v) = v :=
  (ribbonOperatorEquiv V).symm_apply_apply v

/-- The twist satisfies the balancing axiom for the braiding of the weight modules. -/
theorem isTwist_twist : TensorCat.IsTwist (twist r) :=
  isTwist_of_ribbonSum (twist r) fun V v => ribbonOperator_twist_hom_app_apply V v

/-- The twist is a ribbon structure: it satisfies the balancing axiom and commutes with
duals. -/
theorem isRibbon_twist : TensorCat.IsRibbon (twist r) :=
  isRibbon_of_ribbonSum (twist r) fun V v => ribbonOperator_twist_hom_app_apply V v

/-- The evaluation on the other side induced by the twist,
`d'_V = d_V ∘ c_{V,V^*} ∘ (θ_V ⊗ id)`, is `v ⊗ φ ↦ φ (K ^ (1 - r) v)`. -/
theorem twistedEvaluation_twist_apply (V : WeightModuleB r) (v : V.obj.V)
    (φ : Module.Dual ℂ V.obj.V) :
    (ModifiedTrace.twistedEvaluation (twist r) V).hom.1 (v ⊗ₜ[ℂ] φ) =
      φ ((V.obj.ρ Kinv ^ (r - 1)) v) :=
  twistedEvaluation_apply_of_ribbonSum V (twist r)
    (fun V v => ribbonOperator_twist_hom_app_apply V v) v φ

/-- Under the identification of `V^* ⊗ V` with the endomorphisms of `V`, which sends `φ ⊗ w`
to `v ↦ φ v • w`, the coevaluation on the other side `b'_V = (id ⊗ θ_V) ∘ c_{V,V^*} ∘ b_V`
of (33) sends `1` to the action of `K ^ (r - 1)`. -/
theorem dualTensorHom_twistedCoevaluation_twist (V : WeightModuleB r) :
    dualTensorHom ℂ V.obj.V V.obj.V
      ((ModifiedTrace.twistedCoevaluation (twist r) V).hom.1 (1 : ℂ)) =
      V.obj.ρ K ^ (r - 1) := by
  have hz : V ◁ ModifiedTrace.twistedCoevaluation (twist r) V ≫ (α_ V Vᘁ V).inv ≫
      ModifiedTrace.twistedEvaluation (twist r) V ▷ V = (ρ_ V).hom ≫ (λ_ V).inv := by
    rw [ModifiedTrace.twistedCoevaluation_eq_coevaluation isRibbon_twist,
      ModifiedTrace.twistedEvaluation_eq_evaluation]
    exact @ExactPairing.coevaluation_evaluation _ _ _ (Vᘁ : WeightModuleB r) V
      (TensorCat.twistedPairing (twist r) V)
  have aux : ∀ (v : V.obj.V) (t : Module.Dual ℂ V.obj.V ⊗[ℂ] V.obj.V),
      TensorProduct.map (ModifiedTrace.twistedEvaluation (twist r) V).hom.1 LinearMap.id
        ((TensorProduct.assoc ℂ V.obj.V (Module.Dual ℂ V.obj.V) V.obj.V).symm (v ⊗ₜ[ℂ] t)) =
      (1 : ℂ) ⊗ₜ[ℂ] (dualTensorHom ℂ V.obj.V V.obj.V t ((V.obj.ρ Kinv ^ (r - 1)) v)) := by
    intro v t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul ψ w =>
      rw [TensorProduct.assoc_symm_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
        twistedEvaluation_twist_apply, dualTensorHom_apply, TensorProduct.tmul_smul,
        TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    | add x y hx hy =>
      rw [TensorProduct.tmul_add, map_add, map_add, hx, hy, map_add, LinearMap.add_apply,
        TensorProduct.tmul_add]
  have key : ∀ v : V.obj.V, dualTensorHom ℂ V.obj.V V.obj.V
      ((ModifiedTrace.twistedCoevaluation (twist r) V).hom.1 (1 : ℂ))
      ((V.obj.ρ Kinv ^ (r - 1)) v) = v := by
    intro v
    have h1 := congrArg (fun f : V ⊗ 𝟙_ (WeightModuleB r) ⟶ 𝟙_ (WeightModuleB r) ⊗ V =>
      f.hom.1 (v ⊗ₜ[ℂ] (1 : ℂ))) hz
    have h2 : (V ◁ ModifiedTrace.twistedCoevaluation (twist r) V ≫ (α_ V Vᘁ V).inv ≫
        ModifiedTrace.twistedEvaluation (twist r) V ▷ V).hom.1 (v ⊗ₜ[ℂ] (1 : ℂ)) =
        TensorProduct.map (ModifiedTrace.twistedEvaluation (twist r) V).hom.1 LinearMap.id
        ((TensorProduct.assoc ℂ V.obj.V (Module.Dual ℂ V.obj.V) V.obj.V).symm
          (v ⊗ₜ[ℂ] ((ModifiedTrace.twistedCoevaluation (twist r) V).hom.1 (1 : ℂ)))) := rfl
    have h3 : ((ρ_ V).hom ≫ (λ_ V).inv).hom.1 (v ⊗ₜ[ℂ] (1 : ℂ)) = (1 : ℂ) ⊗ₜ[ℂ] v := by
      have h : ((ρ_ V).hom ≫ (λ_ V).inv).hom.1 (v ⊗ₜ[ℂ] (1 : ℂ)) =
          (TensorProduct.lid ℂ V.obj.V).symm
            (TensorProduct.rid ℂ V.obj.V (v ⊗ₜ[ℂ] (1 : ℂ))) := rfl
      rw [h, TensorProduct.rid_tmul, one_smul, TensorProduct.lid_symm_apply]
    have h4 := (h2.symm.trans h1).trans h3
    rw [aux] at h4
    have h5 := congrArg (TensorProduct.lid ℂ V.obj.V) h4
    rwa [TensorProduct.lid_tmul, TensorProduct.lid_tmul, one_smul, one_smul] at h5
  refine LinearMap.ext fun x => ?_
  have hc : Commute (V.obj.ρ Kinv) (V.obj.ρ K) := by
    rw [Commute, SemiconjBy, rho_Kinv_mul_K, rho_K_mul_Kinv]
  have hx : (V.obj.ρ Kinv ^ (r - 1)) ((V.obj.ρ K ^ (r - 1)) x) = x := by
    rw [← Module.End.mul_apply, ← hc.mul_pow, rho_Kinv_mul_K, one_pow, Module.End.one_apply]
  have h := key ((V.obj.ρ K ^ (r - 1)) x)
  rw [hx] at h
  exact h

/-- The coevaluation on the other side `b'_V = (id ⊗ θ_V) ∘ c_{V,V^*} ∘ b_V` of (33) is
`1 ↦ ∑ v_i^* ⊗ K ^ (r - 1) v_i`, for every basis `(v_i)` of `V` with dual basis `(v_i^*)`. -/
theorem twistedCoevaluation_twist_apply_one (V : WeightModuleB r) {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℂ V.obj.V) :
    (ModifiedTrace.twistedCoevaluation (twist r) V).hom.1 (1 : ℂ) =
      ∑ i, b.coord i ⊗ₜ[ℂ] (V.obj.ρ K ^ (r - 1)) (b i) := by
  classical
  have hinj : Function.Injective (dualTensorHom ℂ V.obj.V V.obj.V) :=
    (dualTensorHomEquivOfBasis b).injective
  apply hinj
  rw [dualTensorHom_twistedCoevaluation_twist, map_sum]
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.sum_apply]
  simp only [dualTensorHom_apply]
  conv_lhs => rw [← b.sum_repr x, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, Module.Basis.coord_apply]

/-- The morphisms `d'_V` and `b'_V` of (33) are duality morphisms: they satisfy the two zigzag
identities, so that `V^*` is a dual of `V` on the other side as well. -/
theorem twistedCoevaluation_comp_twistedEvaluation_twist (V : WeightModuleB r) :
    V ◁ ModifiedTrace.twistedCoevaluation (twist r) V ≫ (α_ V Vᘁ V).inv ≫
        ModifiedTrace.twistedEvaluation (twist r) V ▷ V = (ρ_ V).hom ≫ (λ_ V).inv ∧
      ModifiedTrace.twistedCoevaluation (twist r) V ▷ Vᘁ ≫ (α_ Vᘁ V Vᘁ).hom ≫
        Vᘁ ◁ ModifiedTrace.twistedEvaluation (twist r) V = (λ_ Vᘁ).hom ≫ (ρ_ Vᘁ).inv := by
  rw [ModifiedTrace.twistedCoevaluation_eq_coevaluation isRibbon_twist,
    ModifiedTrace.twistedEvaluation_eq_evaluation]
  exact ⟨@ExactPairing.coevaluation_evaluation _ _ _ (Vᘁ : WeightModuleB r) V
      (TensorCat.twistedPairing (twist r) V),
    @ExactPairing.evaluation_coevaluation _ _ _ (Vᘁ : WeightModuleB r) V
      (TensorCat.twistedPairing (twist r) V)⟩

/-- The evaluation `d'` of (33) is compatible with the duality `b`, `d`: a morphism `f` of
weight modules moves across it as its dual `f^*` with respect to `b` and `d`. -/
theorem whiskerRight_comp_twistedEvaluation_twist {V W : WeightModuleB r} (f : V ⟶ W) :
    f ▷ Wᘁ ≫ ModifiedTrace.twistedEvaluation (twist r) W =
      V ◁ fᘁ ≫ ModifiedTrace.twistedEvaluation (twist r) V :=
  TensorCat.whiskerRight_comp_twistedPairing_evaluation (twist r) f

/-- The twist multiplies a highest weight vector of weight `μ` by
`q ^ (μ² / 2 - (r - 1) μ)`. -/
theorem twist_hom_app_apply_of_E_apply_eq_zero {V : WeightModuleB r} {μ : ℂ} {v : V.obj.V}
    (hv : V.obj.ρ H v = μ • v) (hE : V.obj.ρ E v = 0) :
    ((twist r).hom.app V).hom.1 v = CGP.qPow r (μ ^ 2 / 2 - (r - 1 : ℕ) * μ) • v := by
  have h := apply_eq_smul_of_ribbonSum_apply (twist_hom_app_ribbonOperator_apply V)
    (ribbonSum_apply_of_E_apply_eq_zero hv hE)
  rw [neg_sub] at h
  exact h

/-- For a morphism `w : X ⟶ Y^*`, with pairing `B (x ⊗ y) = w x y`, the pairing
`B ∘ c_{Y,X} ∘ (θ_Y ⊗ id)` sends `y ⊗ x` to `w x (K ^ (1 - r) y)`. -/
theorem twist_whiskerRight_comp_braiding_comp_pairing_apply (X Y : WeightModuleB r)
    (w : X ⟶ (Yᘁ : WeightModuleB r)) (y : Y.obj.V) (x : X.obj.V) :
    ((twist r).hom.app Y ▷ X ≫ (β_ Y X).hom ≫ w ▷ Y ≫ ε_ Y Yᘁ).hom.1 (y ⊗ₜ[ℂ] x) =
      (show Module.Dual ℂ Y.obj.V from w.hom.1 x) ((Y.obj.ρ Kinv ^ (r - 1)) y) := by
  have h : (twist r).hom.app Y ▷ X ≫ (β_ Y X).hom ≫ w ▷ Y ≫ ε_ Y Yᘁ =
      Y ◁ w ≫ ModifiedTrace.twistedEvaluation (twist r) Y := by
    rw [ModifiedTrace.twistedEvaluation, ← BraidedCategory.braiding_naturality_right_assoc]
    exact (whisker_exchange_assoc _ _ _).symm
  rw [h]
  have h' : (Y ◁ w ≫ ModifiedTrace.twistedEvaluation (twist r) Y).hom.1 (y ⊗ₜ[ℂ] x) =
      (ModifiedTrace.twistedEvaluation (twist r) Y).hom.1
        (y ⊗ₜ[ℂ] (show Module.Dual ℂ Y.obj.V from w.hom.1 x)) := rfl
  rw [h']
  exact twistedEvaluation_twist_apply Y y _

/-- The coefficient `(-1) ^ j q ^ (j² - j α - j r)` of the pairing of `V_α` with `V_{-α}` at the
`j`-th basis vector. -/
noncomputable abbrev pairingCoeff (r : ℕ) (α : ℂ) (j : ℕ) : ℂ :=
  (-1) ^ j * CGP.qPow r ((j : ℂ) ^ 2 - j * α - j * r)

/-- For `α + β = 0` there is a morphism `V_α ⟶ V_β^*` which sends `v_j` to
`(-1) ^ j q ^ (j² - j α - j r) v_{r-1-j}^*`. -/
theorem exists_hom_typicalModule_rightDual (α β : ℂ) (h : α + β = 0) :
    ∃ w : typicalModule r α ⟶ ((typicalModule r β)ᘁ : WeightModuleB r),
      ∀ j : Fin r, w.hom.1 (Pi.single j 1) =
        pairingCoeff r α j • (LinearMap.proj j.rev : Module.Dual ℂ (Fin r → ℂ)) := by
  obtain rfl : β = -α := eq_neg_of_add_eq_zero_right h
  have hlt : r - 1 < r := Nat.sub_lt (NeZero.pos r) one_pos
  have hlast : ((r - 1 : ℕ) : ℂ) = (r : ℂ) - 1 := by
    rw [Nat.cast_sub NeZero.one_le, Nat.cast_one]
  have hH := rightDual_typicalModule_H_proj (r := r) (-α) ⟨r - 1, hlt⟩
  have hE := rightDual_typicalModule_E_proj_last (r := r) (-α) ⟨r - 1, hlt⟩
    (Nat.sub_add_cancel NeZero.one_le)
  have hH' : ((typicalModule r (-α))ᘁ : WeightModuleB r).obj.ρ H
      (LinearMap.proj ⟨r - 1, hlt⟩ : Module.Dual ℂ (Fin r → ℂ)) =
      (α + r - 1) • (LinearMap.proj ⟨r - 1, hlt⟩ : Module.Dual ℂ (Fin r → ℂ)) := by
    rw [hH]
    congr 1
    rw [hlast]
    ring
  obtain ⟨w, hw⟩ := UnrolledSl2.exists_hom_typicalModule α
    ((typicalModule r (-α))ᘁ : WeightModuleB r) hE hH'
  have key : ∀ (j : ℕ) (hj : j < r),
      (((typicalModule r (-α))ᘁ : WeightModuleB r).obj.ρ F ^ j)
          (LinearMap.proj ⟨r - 1, hlt⟩ : Module.Dual ℂ (Fin r → ℂ)) =
        pairingCoeff r α j •
          (LinearMap.proj (⟨j, hj⟩ : Fin r).rev : Module.Dual ℂ (Fin r → ℂ)) := by
    intro j
    induction j with
    | zero =>
      intro hj
      rw [pow_zero, Module.End.one_apply]
      simp only [pairingCoeff, pow_zero, one_mul, Nat.cast_zero, zero_mul, sub_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, CGP.QPow.zero, one_smul]
      congr 1
    | succ j ih =>
      intro hj
      have hi : r - (j + 2) + 1 < r := by omega
      have e1 : (⟨j, Nat.lt_of_succ_lt hj⟩ : Fin r).rev = ⟨r - (j + 2) + 1, hi⟩ :=
        Fin.ext (by simp only [Fin.val_rev]; omega)
      have e2 : (⟨j + 1, hj⟩ : Fin r).rev = ⟨r - (j + 2), Nat.lt_of_succ_lt hi⟩ :=
        Fin.ext (by simp only [Fin.val_rev])
      rw [pow_succ', Module.End.mul_apply, ih (Nat.lt_of_succ_lt hj), map_smul, e1, e2]
      have hF := rightDual_typicalModule_F_proj_succ (r := r) (-α) hi
      refine Eq.trans (congrArg (fun φ : Module.Dual ℂ (Fin r → ℂ) => pairingCoeff r α j • φ) hF) ?_
      rw [smul_smul]
      congr 1
      have he : ((r - (j + 2) + 1 : ℕ) : ℂ) = (r : ℂ) - (j + 1) := by
        rw [show r - (j + 2) + 1 = r - (j + 1) by omega, Nat.cast_sub (by omega)]
        push_cast
        ring
      have hq : CGP.qPow r ((j : ℂ) ^ 2 - j * α - j * r) *
          CGP.qPow r (-α + r - 1 - 2 * ((r : ℂ) - (j + 1))) =
          CGP.qPow r (((j + 1 : ℕ) : ℂ) ^ 2 - (j + 1 : ℕ) * α - (j + 1 : ℕ) * r) := by
        rw [← CGP.QPow.add]
        refine CGP.QPow.congr r ?_
        push_cast
        ring
      rw [he]
      change (-1 : ℂ) ^ j * CGP.qPow r ((j : ℂ) ^ 2 - j * α - j * r) *
          -CGP.qPow r (-α + r - 1 - 2 * ((r : ℂ) - (j + 1))) =
        (-1 : ℂ) ^ (j + 1) *
          CGP.qPow r (((j + 1 : ℕ) : ℂ) ^ 2 - (j + 1 : ℕ) * α - (j + 1 : ℕ) * r)
      rw [← hq, pow_succ]
      ring
  exact ⟨w, fun j => (hw j).trans (key j j.2)⟩

/-- The pairing coefficients of `V_α` and of `V_{-α}` differ by the eigenvalue of `K ^ (1 - r)`. -/
theorem pairingCoeff_mul_qPow (α : ℂ) (j : Fin r) :
    pairingCoeff r α j *
        CGP.qPow r (-(-α + r - 1 - 2 * ((j.rev : ℕ) : ℂ))) ^ (r - 1) =
      pairingCoeff r (-α) j.rev := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show (j : ℕ) + 1 ≤ r from j.2)
  have hrev : (j.rev : ℕ) = k := by
    rw [Fin.val_rev]
    omega
  have hs : ∀ n : ℕ, (-1 : ℂ) ^ n = CGP.qPow r ((n : ℂ) * r) := fun n => by
    rw [CGP.QPow.natCast_mul, CGP.qPow_cast_self (NeZero.ne r)]
  have hp : ∀ (m : ℕ) (x : ℂ), CGP.qPow r x ^ m = CGP.qPow r ((m : ℂ) * x) := fun m x =>
    (CGP.QPow.natCast_mul r m x).symm
  simp only [pairingCoeff, hrev, hs, hp, ← CGP.QPow.add]
  refine CGP.QPow.congr r ?_
  have hr : (r : ℂ) = (j : ℕ) + 1 + k := by exact_mod_cast hk
  rw [show r - 1 = (j : ℕ) + k by omega, hr]
  push_cast
  ring

/-- A morphism `V_α ⟶ V_β^*` with the values `v_j ↦ c_j v_{r-1-j}^*`, all `c_j` non-zero, is
bijective. -/
theorem bijective_of_apply_single {α β : ℂ}
    (w : typicalModule r α ⟶ ((typicalModule r β)ᘁ : WeightModuleB r)) {c : Fin r → ℂ}
    (hc : ∀ j, c j ≠ 0)
    (hw : ∀ j : Fin r, w.hom.1 (Pi.single j 1) =
      c j • (LinearMap.proj j.rev : Module.Dual ℂ (Fin r → ℂ))) :
    Function.Bijective w.hom.1 := by
  let f : (Fin r → ℂ) →ₗ[ℂ] Module.Dual ℂ (Fin r → ℂ) := w.hom.1
  have hf' : ∀ j : Fin r, f (Pi.single j 1) =
      c j • (LinearMap.proj j.rev : Module.Dual ℂ (Fin r → ℂ)) := hw
  change Function.Bijective f
  clear_value f
  have hf : ∀ (x : Fin r → ℂ) (k : Fin r), f x (Pi.single k 1) = c k.rev * x k.rev := by
    intro x k
    have key : (LinearMap.applyₗ (Pi.single k 1 : Fin r → ℂ) ∘ₗ f) =
        c k.rev • (LinearMap.proj k.rev : (Fin r → ℂ) →ₗ[ℂ] ℂ) := by
      refine (Pi.basisFun ℂ (Fin r)).ext fun i => ?_
      rw [Pi.basisFun_apply, LinearMap.comp_apply, hf']
      rcases eq_or_ne i k.rev with rfl | hi
      · simp
      · have hi' : k ≠ i.rev := fun e => hi (by rw [e, Fin.rev_rev])
        simp [hi.symm, hi'.symm]
    exact LinearMap.congr_fun key x
  have hinj : Function.Injective f := by
    intro x y hxy
    funext i
    have h1 := hf x i.rev
    rw [hxy, hf, Fin.rev_rev] at h1
    exact (mul_left_cancel₀ (hc i) h1).symm
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).1 hinj⟩

omit [NeZero r] in
/-- `K ^ (-m)` acts on the basis vector `v_j` of `V_α` by `q ^ (-(α + r - 1 - 2 j))` to the
power `m`. -/
theorem typicalModule_Kinv_pow_single (α : ℂ) (m : ℕ) (k : Fin r) :
    ((typicalModule r α).obj.ρ Kinv ^ m) (Pi.single k 1) =
      CGP.qPow r (-(α + r - 1 - 2 * ((k : ℕ) : ℂ))) ^ m • (Pi.single k 1 : Fin r → ℂ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : (typicalModule r α).obj.ρ Kinv (Pi.single k 1) =
        CGP.qPow r (-(α + r - 1 - 2 * ((k : ℕ) : ℂ))) • (Pi.single k 1 : Fin r → ℂ) := by
      refine funext fun i => ?_
      rw [highestWeightRep_Kinv_apply]
      rcases eq_or_ne i k with rfl | hi
      · simp
      · simp [hi]
    rw [pow_succ, Module.End.mul_apply, h1, map_smul, ih, smul_smul, ← pow_succ']

/-- Proposition 6.1 of the source: there is a family of isomorphisms `w_{α,β} : V_α → V_β^*`,
for `α + β = 0`, whose pairings `∩_{α,β} = d ∘ (w_{α,β} ⊗ id)` satisfy
`∩_{β,α} = ∩_{α,β} ∘ c ∘ (θ ⊗ id)`.  By naturality of the braiding this is (34),
`d ∘ (w_{β,α} ⊗ id) = d' ∘ (id ⊗ w_{α,β})`. -/
theorem exists_typicalPairing :
    ∃ w : ∀ α β : ℂ, α + β = 0 →
        (typicalModule r α ⟶ ((typicalModule r β)ᘁ : WeightModuleB r)),
      (∀ (α β : ℂ) (h : α + β = 0), Function.Bijective (w α β h).hom.1) ∧
      ∀ (α β : ℂ) (h : α + β = 0) (h' : β + α = 0),
        (w β α h' ▷ typicalModule r α ≫
            ε_ (typicalModule r α) ((typicalModule r α)ᘁ : WeightModuleB r)) =
          (twist r).hom.app (typicalModule r β) ▷ typicalModule r α ≫
            (β_ (typicalModule r β) (typicalModule r α)).hom ≫
              w α β h ▷ typicalModule r β ≫
                ε_ (typicalModule r β) ((typicalModule r β)ᘁ : WeightModuleB r) := by
  choose w hw using fun α β h => exists_hom_typicalModule_rightDual (r := r) α β h
  refine ⟨w, fun α β h => bijective_of_apply_single (w α β h) (fun j =>
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) (CGP.QPow.ne_zero r _)) (hw α β h),
    fun α β h h' => ?_⟩
  obtain rfl : β = -α := eq_neg_of_add_eq_zero_right h
  apply ObjectProperty.hom_ext
  apply Hopf.FDRep.hom_ext
  refine ((Pi.basisFun ℂ (Fin r)).tensorProduct (Pi.basisFun ℂ (Fin r))).ext fun ⟨k, j⟩ => ?_
  rw [Module.Basis.tensorProduct_apply, Pi.basisFun_apply, Pi.basisFun_apply]
  refine Eq.trans ?_ (twist_whiskerRight_comp_braiding_comp_pairing_apply
    (typicalModule r α) (typicalModule r (-α)) (w α (-α) h) (Pi.single k 1)
    (Pi.single j 1)).symm
  refine Eq.trans (show (w (-α) α h' ▷ typicalModule r α ≫
      ε_ (typicalModule r α) ((typicalModule r α)ᘁ : WeightModuleB r)).hom.1
        ((Pi.single k 1 : Fin r → ℂ) ⊗ₜ[ℂ] (Pi.single j 1 : Fin r → ℂ)) =
      (show Module.Dual ℂ (Fin r → ℂ) from (w (-α) α h').hom.1 (Pi.single k 1))
        (Pi.single j 1) from rfl) ?_
  rw [hw, hw, typicalModule_Kinv_pow_single, map_smul, LinearMap.smul_apply,
    LinearMap.smul_apply, LinearMap.proj_apply, LinearMap.proj_apply, smul_eq_mul, smul_eq_mul,
    smul_eq_mul]
  rcases eq_or_ne k j.rev with rfl | hk
  · rw [Fin.rev_rev, Pi.single_eq_same, Pi.single_eq_same, mul_one, mul_one, mul_comm,
      pairingCoeff_mul_qPow]
  · have hk' : k.rev ≠ j := fun e => hk (by rw [← e, Fin.rev_rev])
    rw [Pi.single_eq_of_ne hk', Pi.single_eq_of_ne hk.symm, mul_zero, mul_zero, mul_zero]

/-- At `r = 1`, outside the source's range `r ≥ 2`, the operators `E` and `F` act by zero on a
weight module `V`, and the twist multiplies a weight vector of weight `μ` by `q ^ (μ² / 2)`,
where `q = -1` and `q ^ x = exp (π i x)`. -/
theorem twist_one_hom_app_apply {V : WeightModuleB 1} {μ : ℂ} {v : V.obj.V}
    (hv : V.obj.ρ H v = μ • v) :
    V.obj.ρ E = 0 ∧ V.obj.ρ F = 0 ∧
      ((twist 1).hom.app V).hom.1 v = Complex.exp (Real.pi * Complex.I * (μ ^ 2 / 2)) • v := by
  have hE : V.obj.ρ E = 0 := (pow_one _).symm.trans V.property.2.2.1
  have hF : V.obj.ρ F = 0 := (pow_one _).symm.trans V.property.2.2.2
  have h := twist_hom_app_apply_of_E_apply_eq_zero hv (by rw [hE, LinearMap.zero_apply])
  rw [Nat.sub_self, Nat.cast_zero, zero_mul, sub_zero] at h
  refine ⟨hE, hF, h.trans ?_⟩
  congr 1
  rw [CGP.qPow, Nat.cast_one, div_one]

/-- The twist of the module `V_α` is the scalar `q ^ ((α² - (r - 1)²) / 2)`. -/
theorem twist_hom_app_typicalModule (α : ℂ) :
    ((twist r).hom.app (typicalModule r α)).hom.1 =
      CGP.qPow r ((α ^ 2 - ((r : ℂ) - 1) ^ 2) / 2) • (1 : Module.End ℂ (Fin r → ℂ)) := by
  refine LinearMap.pi_ext' fun j => LinearMap.ext_ring ?_
  have h := apply_eq_smul_of_ribbonSum_apply
    (twist_hom_app_ribbonOperator_apply (typicalModule r α))
    (ribbonSum_highestWeightRep_single (hwCoeff_cast_self r (α + r - 1)) le_rfl j)
  have hr : ((r - 1 : ℕ) : ℂ) = (r : ℂ) - 1 := by
    rw [Nat.cast_sub NeZero.one_le, Nat.cast_one]
  have he : -(((r - 1 : ℕ) : ℂ) * (α + r - 1) - (α + r - 1) ^ 2 / 2) =
      (α ^ 2 - ((r : ℂ) - 1) ^ 2) / 2 := by
    rw [hr]
    ring
  rw [he] at h
  simp only [LinearMap.comp_apply, LinearMap.single_apply, LinearMap.smul_apply,
    Module.End.one_apply]
  exact h

/-- The twist of the simple module `S_i` is the scalar `q ^ (i² / 2 - (r - 1) i)`. -/
theorem twist_hom_app_standardModule (i : Fin r) :
    ((twist r).hom.app (standardModule r i)).hom.1 =
      CGP.qPow r (((i : ℕ) : ℂ) ^ 2 / 2 - (r - 1 : ℕ) * (i : ℕ)) •
        (1 : Module.End ℂ (Fin (Nat.succ i) → ℂ)) := by
  refine LinearMap.pi_ext' fun j => LinearMap.ext_ring ?_
  have h := apply_eq_smul_of_ribbonSum_apply
    (twist_hom_app_ribbonOperator_apply (standardModule r i))
    (ribbonSum_highestWeightRep_single (hwCoeff_natCast_succ r i) i.2 j)
  rw [neg_sub] at h
  simp only [LinearMap.comp_apply, LinearMap.single_apply, LinearMap.smul_apply,
    Module.End.one_apply]
  exact h

/-- The twist of the one-dimensional module of weight `k r` is the scalar
`q ^ ((k r)² / 2 - (r - 1) k r)`. -/
theorem twist_hom_app_oneDimModule (k : ℤ) :
    ((twist r).hom.app (oneDimModule r k)).hom.1 =
      CGP.qPow r (((k : ℂ) * r) ^ 2 / 2 - (r - 1 : ℕ) * ((k : ℂ) * r)) •
        (1 : Module.End ℂ (Fin 1 → ℂ)) := by
  refine LinearMap.pi_ext' fun j => LinearMap.ext_ring ?_
  have h := apply_eq_smul_of_ribbonSum_apply
    (twist_hom_app_ribbonOperator_apply (oneDimModule r k))
    (ribbonSum_highestWeightRep_single (hwCoeff_intCast_mul_one (NeZero.ne r) k)
      NeZero.one_le j)
  rw [neg_sub] at h
  simp only [LinearMap.comp_apply, LinearMap.single_apply, LinearMap.smul_apply,
    Module.End.one_apply]
  exact h

/-- For `r` not divisible by `4`, the twist of the modules `σ ^ k` is the identity. -/
theorem twist_hom_app_sigmaModule (h4 : ¬ 4 ∣ r) (k : ℤ) :
    (twist r).hom.app (sigmaModule r k) = 𝟙 (sigmaModule r k) := by
  apply ObjectProperty.hom_ext
  apply Hopf.FDRep.hom_ext
  have hr1 : ((r - 1 : ℕ) : ℂ) = (r : ℂ) - 1 := by
    rw [Nat.cast_sub NeZero.one_le, Nat.cast_one]
  refine (twist_hom_app_oneDimModule _).trans ?_
  rw [hr1]
  suffices h : ∃ m : ℤ, (((if Even r then k else 2 * k : ℤ) : ℂ) * r) ^ 2 / 2 -
      ((r : ℂ) - 1) * (((if Even r then k else 2 * k : ℤ) : ℂ) * r) = 2 * r * m by
    rw [(qPow_eq_one_iff (NeZero.ne r) _).2 h, one_smul]
    rfl
  by_cases he : Even r
  · obtain ⟨s, hs⟩ := he
    have hs' : Odd s := by
      rw [← Nat.not_even_iff_odd]
      rintro ⟨t, ht⟩
      exact h4 ⟨t, by omega⟩
    obtain ⟨t, ht⟩ := hs'
    obtain ⟨c, hc⟩ := Int.even_mul_pred_self k
    refine ⟨-(2 * t * k - t * k ^ 2 - c), ?_⟩
    have hc' : (k : ℂ) * (k - 1) = c + c := by exact_mod_cast hc
    rw [if_pos ⟨s, hs⟩, hs, ht]
    push_cast
    linear_combination (2 * (2 * (t : ℂ) + 1)) * hc'
  · refine ⟨-((r - 1) * k - k ^ 2 * r), ?_⟩
    rw [if_neg he]
    push_cast
    ring

/-- At `r = 4` the twist of the module `σ`, of weight `4`, is `-1`: the condition that `4`
does not divide `r` is needed for the twist of `σ` to be trivial. -/
theorem twist_hom_app_sigmaModule_four :
    ((twist 4).hom.app (sigmaModule 4 1)).hom.1 = -1 := by
  rw [twist_hom_app_oneDimModule]
  have h : CGP.qPow 4 ((((if Even 4 then 1 else 2 * 1 : ℤ) : ℂ) * (4 : ℕ)) ^ 2 / 2 -
      ((4 - 1 : ℕ) : ℂ) * (((if Even 4 then 1 else 2 * 1 : ℤ) : ℂ) * (4 : ℕ))) = -1 := by
    rw [if_pos (by decide)]
    have h4 := CGP.qPow_neg_eq_inv (r := 4) (x := (4 : ℕ))
    rw [CGP.qPow_cast_self (r := 4) (by norm_num)] at h4
    have e : (((1 : ℤ) : ℂ) * (4 : ℕ)) ^ 2 / 2 - ((4 - 1 : ℕ) : ℂ) * (((1 : ℤ) : ℂ) * (4 : ℕ)) =
        -((4 : ℕ) : ℂ) := by
      push_cast
      norm_num
    rw [e, h4]
    norm_num
  rw [h]
  exact neg_one_smul ℂ (1 : Module.End ℂ (Fin 1 → ℂ))

/-- At `r = 3` the twist of the two-dimensional simple module `S_1` is `-i`. -/
theorem twist_hom_app_standardModule_three_one :
    ((twist 3).hom.app (standardModule 3 1)).hom.1 = (-Complex.I) • 1 := by
  rw [twist_hom_app_standardModule]
  have h : ((((1 : Fin 3) : ℕ) : ℂ)) ^ 2 / 2 - ((3 - 1 : ℕ) : ℂ) * (((1 : Fin 3) : ℕ) : ℂ) =
      -((3 : ℕ) / 2) := by
    push_cast
    norm_num
  rw [h, CGP.qPow_neg_eq_inv, qPow_cast_self_div_two (by norm_num), Complex.inv_I]

/-- At `r = 3` the twist is not the identity. -/
theorem twist_three_ne_refl : twist 3 ≠ Iso.refl (𝟭 (WeightModuleB 3)) := by
  intro h
  have h1 := twist_hom_app_standardModule_three_one
  rw [h] at h1
  have h2 : (Pi.single 0 1 : Fin (Nat.succ ((1 : Fin 3) : ℕ)) → ℂ) 0 =
      ((-Complex.I) • (1 : Module.End ℂ (Fin (Nat.succ ((1 : Fin 3) : ℕ)) → ℂ)))
        (Pi.single 0 1) 0 :=
    congrFun (LinearMap.congr_fun h1 (Pi.single 0 1)) 0
  rw [LinearMap.smul_apply, Module.End.one_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
    mul_one] at h2
  have h3 := congrArg Complex.re h2
  rw [Complex.one_re, Complex.neg_re, Complex.I_re, neg_zero] at h3
  exact one_ne_zero h3

end WeightModuleB

end UnrolledSl2

end QuantumGroup
