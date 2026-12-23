import Canon.Other.Proofs.Category.Ribbon.Pivotal
import Canon.Other.Proofs.Lemmas.Category.Rigidity.PairingComparison
import Canon.Other.Proofs.Lemmas.Category.Ribbon.PartialTrace
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.Doublet
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.OpenHopf
import Canon.Other.Proofs.Lemmas.QuantumInvariant.LeftDuality
import Canon.Other.Proofs.QuantumGroup.Unrolled.Ribbon

/-!
# The skein theory of the two-dimensional module

The module of highest weight one is isomorphic to its dual, symmetrically for the pivotal
structure of `K^(1-r)`, so that the directions of strands coloured by it do not matter. With
`a = q^(1/2)`, its braiding is `a` times the identity plus `a⁻¹` times the cup after the cap, its
circle is `-a² - a⁻²` and its twist is `-a³`.

## Main definitions

* `Canon.UnrolledWeightModule.doubletDualIso`, `doubletCap`, `doubletCup`

## Main results

* `Canon.UnrolledWeightModule.braiding_doublet`
* `Canon.UnrolledWeightModule.doubletCup_doubletCap`, `twist_doublet`
* `Canon.UnrolledWeightModule.doubletDualIso_leftEvaluation`,
  `leftCoevaluation_doubletDualIso`
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace Canon.UnrolledWeightModule

open UnrolledQuantumGroup

variable {r : ℕ} [r.AtLeastTwo]

omit [r.AtLeastTwo] in
/-- A linear map commuting with the generators is a map of modules. -/
lemma comm_of_generators {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] (A : UnrolledQuantumGroup.Carrier r →ₐ[ℂ] Module.End ℂ V)
    (B : UnrolledQuantumGroup.Carrier r →ₐ[ℂ] Module.End ℂ W) (f : V →ₗ[ℂ] W)
    (h : ∀ g ∈ ({E, F, H, K, Kinv} : Set (UnrolledQuantumGroup.Carrier r)),
      f ∘ₗ A g = B g ∘ₗ f) (u : UnrolledQuantumGroup.Carrier r) : f ∘ₗ A u = B u ∘ₗ f := by
  have hu : u ∈ Algebra.adjoin ℂ ({E, F, H, K, Kinv} : Set (UnrolledQuantumGroup.Carrier r)) :=
    adjoin_generators ▸ Algebra.mem_top
  induction hu using Algebra.adjoin_induction with
  | algebraMap c => ext v; simp [Algebra.algebraMap_eq_smul_one]
  | add a b _ _ ha hb => rw [map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, ha, hb]
  | mul a b _ _ ha hb =>
    rw [map_mul, map_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← LinearMap.comp_assoc,
      ha, LinearMap.comp_assoc, hb, ← LinearMap.comp_assoc]
  | mem g hg => exact h g hg

variable (r) in
/-- The invariant form of the two-dimensional module, as a map to the dual. -/
def doubletForm : (Fin 2 → ℂ) →ₗ[ℂ] Module.Dual ℂ (Fin 2 → ℂ) :=
  LinearMap.mk₂ ℂ (fun v w => -qPow r 1 * v 0 * w 1 + v 1 * w 0)
    (fun _ _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

omit [r.AtLeastTwo] in
lemma doubletForm_apply (v w : Fin 2 → ℂ) :
    doubletForm r v w = -qPow r 1 * v 0 * w 1 + v 1 * w 0 := rfl

omit [r.AtLeastTwo] in
lemma doubletForm_bijective : Function.Bijective (doubletForm r) := by
  have hi : Function.Injective (doubletForm r) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have h0 := LinearMap.congr_fun hv (Pi.single 1 1)
    have h1 := LinearMap.congr_fun hv (Pi.single 0 1)
    simp [doubletForm_apply, qPow_ne_zero] at h0 h1
    funext i; fin_cases i <;> assumption
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).1 hi⟩

variable (r) in
/-- The action on the two-dimensional module, on plain vectors. -/
abbrev doubletAction : UnrolledQuantumGroup.Carrier r →ₐ[ℂ] Module.End ℂ (Fin 2 → ℂ) :=
  lift doubletE doubletF (hwDiag 2 doubletWeight) (hwDiag 2 fun i => qPow r (doubletWeight i))
    (hwDiag 2 fun i => qPow r (-doubletWeight i)) (doublet_rel r)

lemma doubletForm_comm (u : UnrolledQuantumGroup.Carrier r) (v w : Fin 2 → ℂ) :
    doubletForm r (doubletAction r u v) w =
      doubletForm r v (doubletAction r (HopfAlgebra.antipode ℂ u) w) := by
  let D : UnrolledQuantumGroup.Carrier r →ₐ[ℂ] Module.End ℂ (Module.Dual ℂ (Fin 2 → ℂ)) :=
    (FinDimModule.dualModule (doublet r).obj).action
  have h : doubletForm r ∘ₗ doubletAction r u = D u ∘ₗ doubletForm r := by
    refine comm_of_generators _ _ _ (fun g hg => LinearMap.ext fun v => LinearMap.ext fun w => ?_) u
    show doubletForm r (doubletAction r g v) w =
      doubletForm r v (doubletAction r (HopfAlgebra.antipode ℂ g) w)
    have hq : qPow r (-1) * qPow r 1 = 1 := by rw [mul_comm]; exact qPow_mul_neg r 1
    rcases hg with rfl | rfl | rfl | rfl | rfl <;>
      simp [doubletForm_apply, doubletE, doubletF, doubletWeight, hwDiag_apply] <;>
      grind
  exact LinearMap.congr_fun (LinearMap.congr_fun h v) w

variable (r) in
/-- The isomorphism of the two-dimensional module with its dual. -/
def doubletDualIso : doublet r ≅ (doublet r)ᘁ :=
  ObjectProperty.isoMk _ <| FinDimModule.isoMk
    (LinearEquiv.ofBijective (doubletForm r) doubletForm_bijective).toFGModuleCatIso
    fun u => LinearMap.ext fun v => LinearMap.ext fun w => doubletForm_comm u v w

variable (r) in
/-- The cap of the two-dimensional module. -/
def doubletCap : doublet r ⊗ doublet r ⟶ 𝟙_ (UnrolledWeightModule r) :=
  (doubletDualIso r).hom ▷ doublet r ≫ ε_ (doublet r) (doublet r)ᘁ

variable (r) in
/-- The cup of the two-dimensional module. -/
def doubletCup : 𝟙_ (UnrolledWeightModule r) ⟶ doublet r ⊗ doublet r :=
  η_ (doublet r) (doublet r)ᘁ ≫ doublet r ◁ (doubletDualIso r).inv

variable (r) in
/-- The cup of the two-dimensional module, as a tensor of plain vectors. -/
def doubletTensor : (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ) :=
  (Pi.single 0 1 : Fin 2 → ℂ) ⊗ₜ[ℂ] (Pi.single 1 1 : Fin 2 → ℂ) -
    qPow r (-1) • ((Pi.single 1 1 : Fin 2 → ℂ) ⊗ₜ[ℂ] (Pi.single 0 1 : Fin 2 → ℂ))

lemma doubletCup_one : linearMap (doubletCup r) (1 : ℂ) = doubletTensor r := by
  have hη : linearMap (η_ (doublet r) (doublet r)ᘁ) (1 : ℂ) = ∑ i : Fin 2,
      (Pi.single i 1 : Fin 2 → ℂ) ⊗ₜ[ℂ] (LinearMap.proj i : Module.Dual ℂ (Fin 2 → ℂ)) := by
    show coevaluation ℂ (Fin 2 → ℂ) 1 = _
    apply ((dualTensorHomEquiv ℂ (Fin 2 → ℂ) (Fin 2 → ℂ)).injective.comp
      (TensorProduct.comm ℂ (Fin 2 → ℂ) _).injective)
    show dualTensorHom ℂ _ _ (TensorProduct.comm ℂ _ _ _) =
      dualTensorHom ℂ _ _ (TensorProduct.comm ℂ _ _ _)
    refine LinearMap.ext fun v => ?_
    simp only [coevaluation_apply_one, map_sum, TensorProduct.comm_tmul, LinearMap.sum_apply,
      dualTensorHom_apply]
    refine ((Module.Basis.ofVectorSpace ℂ (Fin 2 → ℂ)).sum_repr v).trans ?_
    ext i
    simp [Pi.single_apply, Finset.sum_apply]
  let g : Module.Dual ℂ (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) := linearMap (doubletDualIso r).inv
  have hinv : ∀ v : Fin 2 → ℂ, g (doubletForm r v) = v := fun v =>
    congrArg (fun f : doublet r ⟶ doublet r => linearMap f v) (doubletDualIso r).hom_inv_id
  have h0 : (LinearMap.proj 0 : Module.Dual ℂ (Fin 2 → ℂ)) = doubletForm r (Pi.single 1 1) := by
    refine LinearMap.ext fun w => ?_; simp [doubletForm_apply]
  have h1 : (LinearMap.proj 1 : Module.Dual ℂ (Fin 2 → ℂ)) =
      doubletForm r (-qPow r (-1) • Pi.single 0 1) := by
    refine LinearMap.ext fun w => ?_
    simp only [doubletForm_apply, LinearMap.proj_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_eq_same, Pi.single_eq_of_ne (one_ne_zero : (1 : Fin 2) ≠ 0), mul_one, mul_zero,
      zero_mul, add_zero]
    linear_combination -(w 1) * qPow_mul_neg r 1
  refine (congrArg (TensorProduct.map (LinearMap.id (M := Fin 2 → ℂ)) g) hη).trans ?_
  rw [map_sum, Fin.sum_univ_two, h0, h1, TensorProduct.map_tmul, TensorProduct.map_tmul,
    hinv, hinv, TensorProduct.tmul_smul, LinearMap.id_apply, LinearMap.id_apply, doubletTensor,
    sub_eq_add_neg]
  congr 1
  exact neg_smul (qPow r (-1))
    ((Pi.single 1 1 : Fin 2 → ℂ) ⊗ₜ[ℂ] (Pi.single 0 1 : Fin 2 → ℂ))

lemma doubletCap_comp (r : ℕ) [r.AtLeastTwo] :
    (linearMap (doubletCap r) : (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ) →ₗ[ℂ] ℂ) =
      TensorProduct.lift (doubletForm r) :=
  TensorProduct.ext' fun _ _ => rfl

/-- The circle of the two-dimensional module. -/
theorem doubletCup_doubletCap :
    doubletCup r ≫ doubletCap r =
      (-(qPow r (1 / 2)) ^ 2 - ((qPow r (1 / 2))⁻¹) ^ 2) • 𝟙 (𝟙_ (UnrolledWeightModule r)) := by
  refine ObjectProperty.hom_ext _ (FinDimModule.hom_ext (FGModuleCat.hom_ext
    (LinearMap.ext_ring ?_)))
  refine (congrArg (linearMap (doubletCap r)) doubletCup_one).trans ?_
  refine (LinearMap.congr_fun (doubletCap_comp r) (doubletTensor r)).trans ?_
  show TensorProduct.lift (doubletForm r) (doubletTensor r) =
    (-(qPow r (1 / 2)) ^ 2 - ((qPow r (1 / 2))⁻¹) ^ 2) • (1 : ℂ)
  rw [doubletTensor, map_sub, map_smul, TensorProduct.lift.tmul, TensorProduct.lift.tmul,
    doubletForm_apply, doubletForm_apply, ← qPow_neg, sq, sq, ← qPow_add, ← qPow_add]
  norm_num

lemma single_mem_weightSpace_doublet (k : Fin 2) :
    (Pi.single k 1 : Fin 2 → ℂ) ∈ weightSpace (doublet r).obj (doubletWeight k) :=
  mem_weightSpace.2
    ((LinearMap.congr_fun (lift_H _ _ _ _ _ (doublet_rel r)) _).trans (hwDiag_single _ _))

lemma rMatrixBraiding_doublet (i j : Fin 2) :
    (rMatrixBraiding (doublet r).obj (doublet r).obj :
        (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ))
        ((Pi.single i 1 : Fin 2 → ℂ) ⊗ₜ[ℂ] (Pi.single j 1 : Fin 2 → ℂ)) =
      qPow r (1 / 2) • ((Pi.single i 1 : Fin 2 → ℂ) ⊗ₜ[ℂ] (Pi.single j 1 : Fin 2 → ℂ)) +
        ((qPow r (1 / 2))⁻¹ * doubletForm r (Pi.single i 1) (Pi.single j 1)) • doubletTensor r := by
  refine (rMatrixBraiding_tmul (single_mem_weightSpace_doublet i)
    (single_mem_weightSpace_doublet j)).trans ?_
  show ∑ n ∈ Finset.range r, (rMatrixCoeff r n *
      qPow r ((doubletWeight i + 2 * n) * (doubletWeight j - 2 * n) / 2)) •
      (doubletAction r (F ^ n) (Pi.single j 1) ⊗ₜ[ℂ] doubletAction r (E ^ n) (Pi.single i 1)) = _
  obtain ⟨m, hm⟩ : ∃ m, r = m + 2 := ⟨r - 2, by have : 2 ≤ r := Nat.AtLeastTwo.prop; omega⟩
  have hz : ∀ n : ℕ, 2 ≤ n → ∀ v : Fin 2 → ℂ, doubletAction r (E ^ n) v = 0 := fun n hn v => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    have h2 : (doubletE * doubletE : Module.End ℂ (Fin 2 → ℂ)) = 0 := by
      refine LinearMap.ext fun v => ?_
      ext l; fin_cases l <;> simp [doubletE]
    rw [map_pow, lift_E, pow_add, sq, h2, zero_mul, LinearMap.zero_apply]
  rw [Finset.sum_eq_add_of_mem 0 1 (Finset.mem_range.2 (by omega)) (Finset.mem_range.2 (by omega))
    zero_ne_one fun n _ hn => by rw [hz n (by omega), TensorProduct.tmul_zero, smul_zero]]
  have e0 : doubletE (Pi.single 0 1) = 0 := by ext l; fin_cases l <;> simp [doubletE]
  have e1 : doubletE (Pi.single 1 1) = Pi.single 0 1 := by ext l; fin_cases l <;> simp [doubletE]
  have f0 : doubletF (Pi.single 0 1) = Pi.single 1 1 := by ext l; fin_cases l <;> simp [doubletF]
  have f1 : doubletF (Pi.single 1 1) = 0 := by ext l; fin_cases l <;> simp [doubletF]
  have hc : rMatrixCoeff r 1 = qPow r 1 - qPow r (-1) := by
    have := qBracket_one_ne_zero (r := r)
    simp [rMatrixCoeff, qBracket] at this ⊢
    field_simp
  fin_cases i <;> fin_cases j <;>
    simp [rMatrixCoeff_zero, hc, doubletWeight, doubletForm_apply, doubletTensor, e0, e1, f0, f1,
      ← qPow_neg, ← qPow_add, TensorProduct.zero_tmul, TensorProduct.tmul_zero] <;>
    norm_num <;> match_scalars <;> simp [sub_mul, ← qPow_add] <;> norm_num [sub_eq_add_neg]

/-- The braiding of the two-dimensional module resolves as in the Kauffman bracket. -/
theorem braiding_doublet :
    (β_ (doublet r) (doublet r)).hom = qPow r (1 / 2) • 𝟙 (doublet r ⊗ doublet r) +
      (qPow r (1 / 2))⁻¹ • (doubletCap r ≫ doubletCup r) := by
  refine ObjectProperty.hom_ext _ (FinDimModule.hom_ext (FGModuleCat.hom_ext ?_))
  refine TensorProduct.ext ((Pi.basisFun ℂ (Fin 2)).ext fun i => (Pi.basisFun ℂ (Fin 2)).ext
    fun j => ?_)
  rw [Pi.basisFun_apply, Pi.basisFun_apply]
  refine (rMatrixBraiding_doublet i j).trans ?_
  let cup : ℂ →ₗ[ℂ] (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ) := linearMap (doubletCup r)
  have hc : ∀ c : ℂ, cup c = c • doubletTensor r := fun c => by
    conv_lhs => rw [← mul_one c, ← smul_eq_mul, map_smul]
    exact congrArg (c • ·) doubletCup_one
  show _ = qPow r (1 / 2) • ((Pi.single i 1 : Fin 2 → ℂ) ⊗ₜ[ℂ] (Pi.single j 1 : Fin 2 → ℂ)) +
    (qPow r (1 / 2))⁻¹ • cup (doubletForm r (Pi.single i 1) (Pi.single j 1))
  rw [hc, smul_smul]

/-- The twist of the two-dimensional module. -/
theorem twist_doublet :
    (RibbonCategory.twist (doublet r)).hom = -(qPow r (1 / 2)) ^ 3 • 𝟙 (doublet r) := by
  let θ : Module.End ℂ (Fin 2 → ℂ) := twistOperator (doublet r).obj
  set c := qPow r ((((r - 1 : ℕ) : ℂ)) * 1 - (1 : ℂ) ^ 2 / 2) with hc
  have h0 : θ (Pi.single 0 1) = c • (Pi.single 0 1 : Fin 2 → ℂ) :=
    twistOperator_highest (doublet r).property (l := 1)
      (show (Pi.single 0 1 : Fin 2 → ℂ) ∈ weightSpace (doublet r).obj (doubletWeight 0) from
        single_mem_weightSpace_doublet 0)
      (show doubletAction r E (Pi.single 0 1) = 0 by
        ext l; fin_cases l <;> simp [doubletE])
  have hF : doubletAction r F (Pi.single 0 1) = (Pi.single 1 1 : Fin 2 → ℂ) := by
    ext l; fin_cases l <;> simp [doubletF]
  have h1 : θ (Pi.single 1 1) = c • (Pi.single 1 1 : Fin 2 → ℂ) := by
    rw [← hF]
    exact (twistOperator_action (doublet r) F _).trans
      ((congrArg (doubletAction r F) h0).trans (map_smul _ _ _))
  have hθ : ∀ v : Fin 2 → ℂ, θ v = c • v := fun v => by
    rw [show v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 by ext l; fin_cases l <;> simp,
      map_add, map_smul, map_smul, h0, h1, smul_add, smul_comm c, smul_comm c]
  have hca : c * -(qPow r (1 / 2)) ^ 3 = 1 := by
    have hr : qPow r (-(r : ℂ)) = -1 := by
      rw [qPow_neg, show qPow r (r : ℂ) = -1 by
        rw [qPow, show (Real.pi : ℂ) * Complex.I * (r : ℂ) / r = Real.pi * Complex.I by
          field_simp [NeZero.ne r]]
        exact Complex.exp_pi_mul_I]
      norm_num
    rw [hc, mul_neg, ← qPow_nat_mul r 3, ← qPow_add, Nat.cast_sub (NeZero.pos r)]
    push_cast
    rw [show ((r : ℂ) - 1) * 1 - 1 ^ 2 / 2 + 3 * (1 / 2) = (r : ℂ) by ring,
      ← neg_neg (r : ℂ), qPow_neg, hr]
    norm_num
  show (twistIso (doublet r)).hom = _
  rw [twistIso_eq_balancing]
  refine ObjectProperty.hom_ext _ (FinDimModule.hom_ext (FGModuleCat.hom_ext
    (LinearMap.ext fun v => ?_)))
  let b : Module.End ℂ (Fin 2 → ℂ) := linearMap (balancing (doublet r)).hom
  let w : Fin 2 → ℂ := v
  show b w = -(qPow r (1 / 2)) ^ 3 • w
  have hb : b (θ w) = w := balancing_twistOperator (doublet r) v
  rw [hθ, map_smul] at hb
  conv_rhs => rw [← hb, smul_smul, mul_comm, hca, one_smul]

/-- The form of the two-dimensional module is symmetric for the pivotal structure. -/
theorem doubletDualIso_leftEvaluation :
    doublet r ◁ (doubletDualIso r).hom ≫ RibbonCategory.leftEvaluation (doublet r) =
      doubletCap r := by
  refine ObjectProperty.hom_ext _ (FinDimModule.hom_ext (FGModuleCat.hom_ext ?_))
  refine TensorProduct.ext' fun v w => ?_
  let v' : Fin 2 → ℂ := v
  let w' : Fin 2 → ℂ := w
  refine Eq.trans ?_ (show doubletForm r v' w' = _ from rfl)
  rw [← pivotalEvaluation_eq_leftEvaluation]
  refine (pivotalEvaluation_tmul (doublet r) v (doubletForm r w')).trans ?_
  show doubletForm r w' (doubletAction r (Kinv ^ (r - 1)) v') = doubletForm r v' w'
  have hpow : ∀ (n : ℕ) (l : Fin 2), doubletAction r (Kinv ^ n) v' l =
      qPow r (-doubletWeight l * n) * v' l := by
    intro n l
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', map_mul, Module.End.mul_apply, lift_Kinv, hwDiag_apply, ih, ← mul_assoc,
        ← qPow_add]
      congr 2; push_cast; ring
  have hr : ∀ x : ℂ, qPow r (x + (r : ℂ)) = -qPow r x := fun x => by
    rw [qPow_add, show qPow r (r : ℂ) = -1 by
      rw [qPow, show (Real.pi : ℂ) * Complex.I * (r : ℂ) / r = Real.pi * Complex.I by
        field_simp [NeZero.ne r]]
      exact Complex.exp_pi_mul_I, mul_neg_one]
  simp only [doubletForm_apply, hpow, doubletWeight, Nat.cast_sub (NeZero.pos r)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_one]
  rw [show -(-1 : ℂ) * ((r : ℂ) - 1) = -1 + r by ring, hr,
    show -(1 : ℂ) * ((r : ℂ) - 1) = 1 + r * (-1 : ℤ) * 2 + r by push_cast; ring, hr, qPow_add r 1,
    show (r : ℂ) * (-1 : ℤ) * 2 = 2 * r * ((-1 : ℤ) : ℂ) by ring,
    (qPow_eq_one_iff (NeZero.ne r)).2 ⟨-1, rfl⟩]
  have hq : qPow r 1 * qPow r (-1) = 1 := qPow_mul_neg r 1
  linear_combination (v' 1 * w' 0) * hq

/-- The cup of the two-dimensional module is that of the other direction. -/
theorem leftCoevaluation_doubletDualIso :
    RibbonCategory.leftCoevaluation (doublet r) ≫ (doubletDualIso r).inv ▷ doublet r =
      doubletCup r := by
  let X := doublet r
  let φ := doubletDualIso r
  let p : ExactPairing X X := exactPairingCongrRight (X := X) φ
  let q : ExactPairing X X :=
    @exactPairingCongrLeft _ _ _ X Xᘁ X (RibbonCategory.leftExactPairing X) φ
  have h := coevaluation_eq_of_evaluation_eq q p
    ((show @ExactPairing.evaluation _ _ _ X X q =
      X ◁ φ.hom ≫ RibbonCategory.leftEvaluation X from rfl).trans doubletDualIso_leftEvaluation)
  rw [← RibbonCategory.leftExactPairing_coevaluation]
  exact h

end Canon.UnrolledWeightModule
