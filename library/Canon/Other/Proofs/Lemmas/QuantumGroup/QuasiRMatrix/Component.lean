import Canon.Other.Proofs.Lemmas.QuantumGroup.NegativeHalf.Commutators

/-!
# The components of the quasi-R-matrix

The canonical element of Lusztig's form moves a map to its adjoint, so the components `Θ_ν`
satisfy the recursions behind `Θ Δ(u) = Δ̄(u) Θ`.
-/

noncomputable section

open TensorProduct Finsupp

namespace Canon

variable {I : Type*} {D : CartanDatum I}

namespace NegativeHalf

variable (D) in
/-- The basis of a degree of `f` used in the canonical element. -/
def degreeBasis (ν : I →₀ ℕ) : Module.Basis
    (Module.Basis.ofVectorSpaceIndex (RatFunc ℚ) (weightSpace (D := D) ν)) (RatFunc ℚ)
    (weightSpace (D := D) ν) :=
  Module.Basis.ofVectorSpace _ _

variable (D) in
/-- The basis dual to `degreeBasis` for Lusztig's form. -/
def degreeDual (ν : I →₀ ℕ)
    (k : Module.Basis.ofVectorSpaceIndex (RatFunc ℚ) (weightSpace (D := D) ν)) :
    weightSpace (D := D) ν :=
  (LinearEquiv.ofBijective (weightFormDual D ν) (weightFormDual_bijective ν)).symm
    ((degreeBasis D ν).coord k)

/-- The canonical element as a sum over a basis and its dual. -/
lemma canonicalElement_eq_sum (ν : I →₀ ℕ) :
    canonicalElement D ν =
      ∑ k, (degreeBasis D ν k : NegativeHalf D) ⊗ₜ (degreeDual D ν k : NegativeHalf D) := by
  simp [canonicalElement, coevaluation_apply_one, map_sum, degreeBasis, degreeDual]

/-- A dual vector pairs to a coordinate. -/
lemma form_degreeDual (ν : I →₀ ℕ)
    (k : Module.Basis.ofVectorSpaceIndex (RatFunc ℚ) (weightSpace (D := D) ν))
    (y : weightSpace (D := D) ν) :
    form D (degreeDual D ν k : NegativeHalf D) y = (degreeBasis D ν).repr y k :=
  LinearMap.congr_fun (LinearEquiv.apply_symm_apply
    (LinearEquiv.ofBijective (weightFormDual D ν) (weightFormDual_bijective ν)) _) y

/-- Expansion in the basis through pairings with the dual basis. -/
lemma sum_form_smul_degreeBasis {ν : I →₀ ℕ} {y : NegativeHalf D} (hy : y ∈ weightSpace ν) :
    ∑ k, form D (degreeDual D ν k : NegativeHalf D) y •
      (degreeBasis D ν k : NegativeHalf D) = y := by
  have h := congrArg Subtype.val ((degreeBasis D ν).sum_repr ⟨y, hy⟩)
  simpa [← form_degreeDual] using h

/-- Expansion in the dual basis through pairings with the basis. -/
lemma sum_form_smul_degreeDual {ν : I →₀ ℕ} {y : NegativeHalf D} (hy : y ∈ weightSpace ν) :
    ∑ k, form D (degreeBasis D ν k : NegativeHalf D) y •
      (degreeDual D ν k : NegativeHalf D) = y := by
  suffices h : ∑ k, form D (degreeBasis D ν k : NegativeHalf D) y • degreeDual D ν k = ⟨y, hy⟩ by
    simpa using congrArg Subtype.val h
  apply (weightFormDual_bijective ν).1
  refine (degreeBasis D ν).ext fun j => ?_
  simp [weightFormDual_apply, form_degreeDual, form_comm y]
  rw [Finset.sum_eq_single j (fun x _ hx => by simp [Finsupp.single_eq_of_ne hx])
    (fun h => absurd (Finset.mem_univ j) h)]
  simp

/-- A map on the first factor of the canonical element moves to its adjoint on the second. -/
lemma map_left_canonicalElement {μ ν : I →₀ ℕ} {L M : NegativeHalf D →ₗ[RatFunc ℚ] NegativeHalf D}
    {c : RatFunc ℚ} (hL : ∀ x ∈ weightSpace μ, L x ∈ weightSpace ν)
    (hM : ∀ x ∈ weightSpace ν, M x ∈ weightSpace μ)
    (h : ∀ x y, form D (M x) y = c * form D x (L y)) :
    c • TensorProduct.map L LinearMap.id (canonicalElement D μ) =
      TensorProduct.map LinearMap.id M (canonicalElement D ν) := by
  simp only [canonicalElement_eq_sum, map_sum, map_tmul, LinearMap.id_coe, id_eq, Finset.smul_sum]
  conv_lhs =>
    arg 2; ext k
    rw [← sum_form_smul_degreeBasis (hL _ (degreeBasis D μ k).2), sum_tmul, Finset.smul_sum]
    arg 2; ext a
    rw [smul_tmul, tmul_smul, smul_smul, ← h, ← tmul_smul, form_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← tmul_sum, sum_form_smul_degreeDual (hM _ (degreeDual D ν a).2)]

/-- The canonical element is symmetric. -/
lemma comm_canonicalElement (ν : I →₀ ℕ) :
    TensorProduct.comm (RatFunc ℚ) _ _ (canonicalElement D ν) = canonicalElement D ν := by
  simp only [canonicalElement_eq_sum, map_sum, comm_tmul]
  conv_lhs =>
    arg 2; ext k
    rw [← sum_form_smul_degreeBasis (degreeDual D ν k).2, sum_tmul]
    arg 2; ext a
    rw [smul_tmul, form_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← tmul_sum, sum_form_smul_degreeBasis (degreeDual D ν a).2]

/-- In degree zero the canonical element is `1 ⊗ 1`. -/
lemma canonicalElement_zero : canonicalElement D 0 = 1 ⊗ₜ 1 := by
  have h : ∀ x ∈ weightSpace (D := D) 0, x = augmentation D x • (1 : NegativeHalf D) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w, hw, rfl⟩ := hx
      cases w with
      | nil => simp
      | cons i w => simp [wordWeight_cons] at hw
    | zero => simp
    | add a b _ _ ha hb => rw [map_add, add_smul, ← ha, ← hb]
    | smul c a _ ha => rw [map_smul, smul_assoc, ← ha]
  rw [canonicalElement_eq_sum]
  conv_lhs =>
    arg 2; ext k
    rw [h _ (degreeBasis D 0 k).2, h _ (degreeDual D 0 k).2, smul_tmul_smul]
  have e := congrArg (augmentation D) (sum_form_smul_degreeDual (one_mem_weightSpace (D := D)))
  simp only [map_sum, map_smul, map_one, form_one_right, smul_eq_mul] at e
  rw [← Finset.sum_smul, e, one_smul]

end NegativeHalf

namespace QuantumGroup

open NegativeHalf (toQuantumGroup toPositivePart canonicalElement rightSkewDerivation formWeight
  skewDerivation)

variable (D) in
/-- The image of `x ⊗ y` in `U⁻ ⊗ U⁺`. -/
def halvesMap : NegativeHalf D ⊗[RatFunc ℚ] NegativeHalf D →ₗ[RatFunc ℚ]
    QuantumGroup D.rootLattice qVar ⊗[RatFunc ℚ] QuantumGroup D.rootLattice qVar :=
  TensorProduct.map (toQuantumGroup D.rootLattice).toLinearMap (toPositivePart D).toLinearMap

variable (D) in
/-- The normalisation `∏_i (-q_i⁻¹) ^ ν_i` of the component of degree `ν`. -/
def componentScalar (ν : I →₀ ℕ) : RatFunc ℚ :=
  ν.prod fun i m => (-(((qVar ^ D.d i)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ)) ^ m

/-- A component is its scalar times the image of the canonical element. -/
lemma quasiRMatrixComponent_eq (ν : I →₀ ℕ) :
    quasiRMatrixComponent D ν = componentScalar D ν • halvesMap D (canonicalElement D ν) := rfl

/-- The component of degree zero is `1 ⊗ 1`. -/
@[simp] lemma quasiRMatrixComponent_zero : quasiRMatrixComponent D 0 = 1 ⊗ₜ 1 := by
  simp [quasiRMatrixComponent_eq, componentScalar, halvesMap, NegativeHalf.canonicalElement_zero]

/-- The scalar of a component grows by `-q_i⁻¹` with the degree. -/
lemma componentScalar_single_add (i : I) (ν : I →₀ ℕ) :
    componentScalar D (single i 1 + ν) =
      -(((qVar ^ D.d i)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) * componentScalar D ν := by
  classical
  rw [componentScalar, componentScalar, Finsupp.prod_add_index' (by simp) (by simp [pow_add]),
    Finsupp.prod_single_index (by simp), pow_one]

/-- The scalar step cancels the constants of the form and of the commutator. -/
lemma componentScalar_step (i : I) :
    -(((qVar ^ D.d i)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) *
        (((qVar ^ D.d i : (RatFunc ℚ)ˣ) : RatFunc ℚ) -
          ((qVar ^ D.d i)⁻¹ : (RatFunc ℚ)ˣ))⁻¹ * (formWeight D i)⁻¹ = 1 := by
  set u := (qVar ^ D.d i : (RatFunc ℚ)ˣ) with hu
  have h := Units.mul_inv u
  have h2 : (u : RatFunc ℚ) ^ 2 ≠ 1 := by
    rw [← Units.val_pow_eq_pow_val, ne_eq, Units.val_eq_one, hu, ← pow_mul]
    intro e
    rw [← zpow_natCast, ← zpow_zero qVar] at e
    have := qVar_zpow_injective e
    have := D.d_pos i
    omega
  have h3 : (u : RatFunc ℚ) - ((u⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) ≠ 0 := fun e => h2 (by
    linear_combination (u : RatFunc ℚ) * e + h)
  simp only [formWeight, inv_inv, ← hu]
  field_simp
  linear_combination (u : RatFunc ℚ) * h

/-- The commutator of `E_i ⊗ 1` with a component, and of `E_i ⊗ 1` with one of degree not
involving `i`. -/
lemma E_tmul_one_commutator (i : I) (ν : I →₀ ℕ) :
    ((E i : QuantumGroup D.rootLattice qVar) ⊗ₜ[RatFunc ℚ] 1) *
          quasiRMatrixComponent D (single i 1 + ν) -
        quasiRMatrixComponent D (single i 1 + ν) * (E i ⊗ₜ[RatFunc ℚ] 1) =
      quasiRMatrixComponent D ν * (Ki i ⊗ₜ[RatFunc ℚ] E i) -
        ((K (-D.rootLattice.root i) : QuantumGroup D.rootLattice qVar) ⊗ₜ[RatFunc ℚ] E i) *
          quasiRMatrixComponent D ν := by
  have key : ∀ t : NegativeHalf D ⊗[RatFunc ℚ] NegativeHalf D,
      ((E i : QuantumGroup D.rootLattice qVar) ⊗ₜ[RatFunc ℚ] 1) * halvesMap D t -
          halvesMap D t * (E i ⊗ₜ[RatFunc ℚ] 1) =
        (((qVar ^ D.d i : (RatFunc ℚ)ˣ) : RatFunc ℚ) -
            ((qVar ^ D.d i)⁻¹ : (RatFunc ℚ)ˣ))⁻¹ •
          (halvesMap D (TensorProduct.map (rightSkewDerivation i) LinearMap.id t) *
              (Ki i ⊗ₜ[RatFunc ℚ] 1) -
            ((K (-D.rootLattice.root i) : QuantumGroup D.rootLattice qVar) ⊗ₜ[RatFunc ℚ] 1) *
              halvesMap D (TensorProduct.map (skewDerivation i) LinearMap.id t)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb =>
      simp only [map_add, mul_add, add_mul, add_sub_add_comm, ha, hb, smul_add]
    | tmul x y =>
      simp [halvesMap, Algebra.TensorProduct.tmul_mul_tmul, ← sub_tmul,
        NegativeHalf.E_mul_toQuantumGroup_sub, smul_tmul']
  have hA : formWeight D i • TensorProduct.map (rightSkewDerivation (D := D) i) LinearMap.id
      (canonicalElement D (single i 1 + ν)) =
      TensorProduct.map LinearMap.id (LinearMap.mulRight _ (NegativeHalf.theta i))
        (canonicalElement D ν) :=
    NegativeHalf.map_left_canonicalElement
      (fun x hx => NegativeHalf.rightSkewDerivation_mem_weightSpace i hx)
      (fun x hx => by
        simpa [add_comm] using NegativeHalf.mul_mem_weightSpace hx
          (NegativeHalf.theta_mem_weightSpace i))
      fun x y => NegativeHalf.form_mul_theta_left i x y
  have hB : formWeight D i • TensorProduct.map (skewDerivation (D := D) i) LinearMap.id
      (canonicalElement D (single i 1 + ν)) =
      TensorProduct.map LinearMap.id (LinearMap.mulLeft _ (NegativeHalf.theta i))
        (canonicalElement D ν) :=
    NegativeHalf.map_left_canonicalElement
      (fun x hx => NegativeHalf.skewDerivation_mem_weightSpace i hx)
      (fun x hx => NegativeHalf.theta_mul_mem_weightSpace i hx)
      fun x y => NegativeHalf.form_theta_mul i x y
  have hmulR : ∀ t : NegativeHalf D ⊗[RatFunc ℚ] NegativeHalf D,
      halvesMap D (TensorProduct.map LinearMap.id (LinearMap.mulRight _ (NegativeHalf.theta i)) t) =
        halvesMap D t * (1 ⊗ₜ[RatFunc ℚ] E i) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, add_mul, ha, hb]
    | tmul x y => simp [halvesMap]
  have hmulL : ∀ t : NegativeHalf D ⊗[RatFunc ℚ] NegativeHalf D,
      halvesMap D (TensorProduct.map LinearMap.id (LinearMap.mulLeft _ (NegativeHalf.theta i)) t) =
        (1 ⊗ₜ[RatFunc ℚ] E i) * halvesMap D t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, mul_add, ha, hb]
    | tmul x y => simp [halvesMap]
  have hw : formWeight D i ≠ 0 := fun e => one_ne_zero (α := RatFunc ℚ) (by
    simpa [e] using (componentScalar_step (D := D) i).symm)
  rw [quasiRMatrixComponent_eq, quasiRMatrixComponent_eq, mul_smul_comm, smul_mul_assoc,
    ← smul_sub, key, componentScalar_single_add, (eq_inv_smul_iff₀ hw).2 hA,
    (eq_inv_smul_iff₀ hw).2 hB, map_smul, map_smul, hmulR, hmulL, smul_mul_assoc, mul_smul_comm,
    ← smul_sub, smul_smul, smul_smul, mul_assoc (halvesMap D _), ← mul_assoc (_ ⊗ₜ[RatFunc ℚ] 1)]
  simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]
  congr 1
  linear_combination componentScalar D ν * componentScalar_step (D := D) i

/-- A component whose degree does not involve `i` commutes with `E_i ⊗ 1`. -/
lemma commute_E_tmul_one (i : I) {ν : I →₀ ℕ} (hν : ν i = 0) :
    Commute ((E i : QuantumGroup D.rootLattice qVar) ⊗ₜ[RatFunc ℚ] 1)
      (quasiRMatrixComponent D ν) := by
  rw [quasiRMatrixComponent_eq, NegativeHalf.canonicalElement_eq_sum, map_sum, Finset.smul_sum]
  refine Commute.sum_right _ _ _ fun k _ => Commute.smul_right ?_ _
  have h := NegativeHalf.E_mul_toQuantumGroup_sub i (NegativeHalf.degreeBasis D ν
    k : NegativeHalf D)
  rw [NegativeHalf.rightSkewDerivation_eq_zero i hν (NegativeHalf.degreeBasis D ν k).2,
    NegativeHalf.skewDerivation_eq_zero_of_apply_eq_zero i hν
      (NegativeHalf.degreeBasis D ν k).2, map_zero, zero_mul, mul_zero, sub_zero, smul_zero,
    sub_eq_zero] at h
  simp [Commute, SemiconjBy, halvesMap, h]

variable (D) in
/-- The automorphism `a ⊗ b ↦ ω b ⊗ ω a` of `U ⊗ U`, `ω` exchanging the `E_i` and the `F_i`. -/
def swapFlip : QuantumGroup D.rootLattice qVar ⊗[RatFunc ℚ] QuantumGroup D.rootLattice qVar →ₐ[
    RatFunc ℚ] QuantumGroup D.rootLattice qVar ⊗[RatFunc ℚ] QuantumGroup D.rootLattice qVar :=
  (Algebra.TensorProduct.comm (RatFunc ℚ) _ _).toAlgHom.comp
    (Algebra.TensorProduct.map (flipHom D.rootLattice qVar) (flipHom D.rootLattice qVar))

/-- The swap composed with the flip on a pure tensor. -/
@[simp] lemma swapFlip_tmul (a b : QuantumGroup D.rootLattice qVar) :
    swapFlip D (a ⊗ₜ b) =
      flipHom D.rootLattice qVar b ⊗ₜ flipHom D.rootLattice qVar a := rfl

/-- The components are fixed by the swap composed with the flip. -/
lemma swapFlip_quasiRMatrixComponent (ν : I →₀ ℕ) :
    swapFlip D (quasiRMatrixComponent D ν) = quasiRMatrixComponent D ν := by
  rw [quasiRMatrixComponent_eq, map_smul]
  conv_rhs => rw [← NegativeHalf.comm_canonicalElement ν]
  congr 1
  generalize canonicalElement D ν = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul x y =>
    have hy : flipHom D.rootLattice qVar (toPositivePart D y) = toQuantumGroup D.rootLattice y := by
      rw [← NegativeHalf.flipHom_toQuantumGroup, flipHom_flipHom]
    simp [halvesMap, NegativeHalf.flipHom_toQuantumGroup, hy]

/-- The commutator of `1 ⊗ F_i` with a component. -/
lemma one_tmul_F_commutator (i : I) (ν : I →₀ ℕ) :
    ((1 : QuantumGroup D.rootLattice qVar) ⊗ₜ[RatFunc ℚ] F i) *
          quasiRMatrixComponent D (single i 1 + ν) -
        quasiRMatrixComponent D (single i 1 + ν) * (1 ⊗ₜ[RatFunc ℚ] F i) =
      quasiRMatrixComponent D ν *
          (F i ⊗ₜ[RatFunc ℚ] (K (-D.rootLattice.root i) : QuantumGroup D.rootLattice qVar)) -
        (F i ⊗ₜ[RatFunc ℚ] (Ki i : QuantumGroup D.rootLattice qVar)) *
          quasiRMatrixComponent D ν := by
  have h := congrArg (swapFlip D) (E_tmul_one_commutator i ν)
  simpa [swapFlip_quasiRMatrixComponent, Ki_eq] using h

/-- A component whose degree does not involve `i` commutes with `1 ⊗ F_i`. -/
lemma commute_one_tmul_F (i : I) {ν : I →₀ ℕ} (hν : ν i = 0) :
    Commute ((1 : QuantumGroup D.rootLattice qVar) ⊗ₜ[RatFunc ℚ] F i)
      (quasiRMatrixComponent D ν) := by
  have h := (commute_E_tmul_one i hν).map (swapFlip D)
  simpa [swapFlip_quasiRMatrixComponent] using h

/-- The scalar by which `K γ` moves past the negative part of degree `ν`. -/
def degreeCharacter (γ : I →₀ ℤ) (ν : I →₀ ℕ) : (RatFunc ℚ)ˣ :=
  ν.prod fun l m => (qVar ^ ((D.d l : ℤ) * D.rootLattice.coroot l γ)) ^ m

/-- Moving `K` across a degree of the negative copy gives a character. -/
lemma K_mul_toQuantumGroup_of_mem (γ : I →₀ ℤ) {ν : I →₀ ℕ} {x : NegativeHalf D}
    (hx : x ∈ NegativeHalf.weightSpace ν) :
    (K γ : QuantumGroup D.rootLattice qVar) * toQuantumGroup D.rootLattice x =
      (((degreeCharacter (D := D) γ ν)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
        (toQuantumGroup D.rootLattice x * K γ) := by
  classical
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, rfl, rfl⟩ := hx
    induction w with
    | nil => simp [degreeCharacter]
    | cons l w ih =>
      rw [List.map_cons, List.prod_cons, map_mul, NegativeHalf.toQuantumGroup_theta, ← mul_assoc,
        K_mul_F, smul_mul_assoc, mul_assoc, ih, mul_smul_comm, smul_smul, ← mul_assoc,
        ← Units.val_mul]
      congr 2
      rw [NegativeHalf.wordWeight_cons, degreeCharacter, degreeCharacter,
        Finsupp.prod_add_index' (by simp) (by simp [pow_add]),
        Finsupp.prod_single_index (by simp), pow_one, mul_inv, zpow_neg]
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, mul_add, ha, hb, add_mul, smul_add]
  | smul c a _ ha => rw [map_smul, mul_smul_comm, ha, smul_mul_assoc, smul_comm]

/-- Moving `K` across a degree of the positive copy gives a character. -/
lemma K_mul_toPositivePart_of_mem (γ : I →₀ ℤ) {ν : I →₀ ℕ} {x : NegativeHalf D}
    (hx : x ∈ NegativeHalf.weightSpace ν) :
    (K γ : QuantumGroup D.rootLattice qVar) * toPositivePart D x =
      ((degreeCharacter (D := D) γ ν : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
        (toPositivePart D x * K γ) := by
  have h := congrArg (flipHom D.rootLattice qVar) (K_mul_toQuantumGroup_of_mem (-γ) hx)
  simp only [map_mul, map_smul, flipHom_K, neg_neg, NegativeHalf.flipHom_toQuantumGroup] at h
  rw [h]
  congr 2
  simp [degreeCharacter, Finsupp.prod, inv_pow, Finset.prod_inv_distrib]

/-- The components commute with `K γ ⊗ K γ`. -/
lemma commute_K_tmul_K (γ : I →₀ ℤ) (ν : I →₀ ℕ) :
    Commute ((K γ : QuantumGroup D.rootLattice qVar) ⊗ₜ[RatFunc ℚ]
      (K γ : QuantumGroup D.rootLattice qVar)) (quasiRMatrixComponent D ν) := by
  rw [quasiRMatrixComponent_eq, NegativeHalf.canonicalElement_eq_sum, map_sum, Finset.smul_sum]
  refine Commute.sum_right _ _ _ fun k _ => Commute.smul_right ?_ _
  simp [Commute, SemiconjBy, halvesMap,
    K_mul_toQuantumGroup_of_mem γ (NegativeHalf.degreeBasis D ν k).2,
    K_mul_toPositivePart_of_mem γ (NegativeHalf.degreeDual D ν k).2, ← smul_tmul', smul_smul]

end QuantumGroup

end Canon

end
