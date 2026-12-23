import Canon.RepresentationTheory.QuantumGroup.SlTwo.TauAntiautomorphism
import Canon.RepresentationTheory.QuantumGroup.Forms
import Canon.Lemmas.QuantumGroup.BarField
import Canon.Lemmas.QuantumGroup.Uqsl2Relations

/-!
# Tests for the antiautomorphism `τ` of `U_q(sl₂)`

There is exactly one map with the properties of `IsTauAntiautomorphism`, and `tau` is that map.
It is built from the presentation of `U`: the generators' values satisfy the relations of the
opposite algebra with the scalars twisted by the bar conjugation. Its inverse is of the same
kind, with the values `q⁻¹ F K`, `q⁻¹ E K⁻¹` and `K⁻¹` on `E`, `F` and `K`. The map `tau` is not
the identity, not linear and not an involution.
-/

namespace QuantumGroup.Uqsl2.TauSanity

open QuantumGroup MulOpposite

/-- The algebra `U`, the quantum group of `sl₂` over `ℚ(q)`. -/
abbrev U : Type := Uqsl2 indeterminate

/-- The indeterminate `q` of `ℚ(q)`. -/
noncomputable abbrev qq : RatFunc ℚ := RatFunc.X

/-- The generator `E` of `U`. -/
noncomputable abbrev E : U := UqAt.gen _ 1 indeterminate (.E ())

/-- The generator `F` of `U`. -/
noncomputable abbrev F : U := UqAt.gen _ 1 indeterminate (.F ())

/-- The generator `K` of `U`. -/
noncomputable abbrev K : U := UqAt.gen _ 1 indeterminate (.K ())

/-- The generator `K⁻¹` of `U`. -/
noncomputable abbrev Kinv : U := UqAt.gen _ 1 indeterminate (.Kinv ())

/-- The unit `indeterminate` is the library's `ratParam ℚ`. -/
theorem indeterminate_eq_ratParam : indeterminate = ratParam ℚ :=
  rfl

/-- The unit `indeterminate` is `q`, and its inverse is `q⁻¹`. -/
theorem val_indeterminate :
    (indeterminate : RatFunc ℚ) = qq ∧ ((indeterminate⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) = qq⁻¹ :=
  ⟨rfl, rfl⟩

/-- The unit `q²` of `ℚ(q)`, and its inverse. -/
theorem val_indeterminate_sq :
    ((indeterminate ^ 2 : (RatFunc ℚ)ˣ) : RatFunc ℚ) = qq ^ 2 ∧
      (((indeterminate ^ 2)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) = (qq ^ 2)⁻¹ := by
  simp [indeterminate]

/-- `q` is not zero. -/
theorem qq_ne : qq ≠ 0 := RatFunc.X_ne_zero

/-- `K K⁻¹ = 1`. -/
theorem K_mul_Kinv : K * Kinv = 1 := gen_K_mul_gen_Kinv indeterminate

/-- `K⁻¹ K = 1`. -/
theorem Kinv_mul_K : Kinv * K = 1 := gen_Kinv_mul_gen_K indeterminate

/-- `K E = q² E K`. -/
theorem K_mul_E : K * E = qq ^ 2 • (E * K) := Tau.K_mul_E

/-- `K F = q⁻² F K`. -/
theorem K_mul_F : K * F = (qq ^ 2)⁻¹ • (F * K) := Tau.K_mul_F

/-- `K⁻¹ E = q⁻² E K⁻¹`. -/
theorem Kinv_mul_E : Kinv * E = (qq ^ 2)⁻¹ • (E * Kinv) := Tau.Kinv_mul_E

/-- `K⁻¹ F = q² F K⁻¹`. -/
theorem Kinv_mul_F : Kinv * F = qq ^ 2 • (F * Kinv) := Tau.Kinv_mul_F

/-- `(q - q⁻¹) (E F - F E) = K - K⁻¹`. -/
theorem E_F_rel : (qq - qq⁻¹) • (E * F - F * E) = K - Kinv :=
  sub_smul_gen_E_mul_gen_F_sub indeterminate

/-- `(a - b) y = a y - b y` in `U`. -/
theorem sub_smul_eq (a b : RatFunc ℚ) (y : U) : (a - b) • y = a • y - b • y :=
  sub_smul a b y

/-- The construction. Let `κ`, `κ'` be inverse to each other and commute with `K⁻¹`, with
`κ E = t² E κ` and `κ F = t⁻² F κ` for a scalar `t ≠ 0`. Then the assignment `E ↦ t F κ'`,
`F ↦ t E κ`, `K ↦ K⁻¹`, `K⁻¹ ↦ K` extends to a ring map from `U` to its opposite that is
semilinear for the bar conjugation. Used with `(t, κ) = (q, K)` for `τ` and `(q⁻¹, K⁻¹)` for
its inverse. -/
theorem exists_lift (t : RatFunc ℚ) (ht : t ≠ 0) (κ κ' : U) (h1 : κ * κ' = 1) (h2 : κ' * κ = 1)
    (hc : Kinv * κ = κ * Kinv) (hc' : Kinv * κ' = κ' * Kinv)
    (hE : κ * E = t ^ 2 • (E * κ)) (hF : κ * F = (t ^ 2)⁻¹ • (F * κ)) :
    ∃ T : U →+* Uᵐᵒᵖ, (∀ (f : RatFunc ℚ) (x : U), T (f • x) = ratFuncBar f • T x) ∧
      T E = op (t • (F * κ')) ∧ T F = op (t • (E * κ)) ∧ T K = op Kinv ∧ T Kinv = op K :=
  Tau.exists_lift t ht κ κ' h1 h2 hc hc' hE hF

/-- Two ring maps from `U` to its opposite that are semilinear for the bar conjugation compose
to the identity when they do so on the generators. -/
theorem unop_unop_eq_self (S T : U →+* Uᵐᵒᵖ)
    (hS : ∀ (f : RatFunc ℚ) (x : U), S (f • x) = ratFuncBar f • S x)
    (hT : ∀ (f : RatFunc ℚ) (x : U), T (f • x) = ratFuncBar f • T x)
    (h : ∀ g : Gen Unit, (S (T (UqAt.gen _ 1 indeterminate g)).unop).unop =
      UqAt.gen _ 1 indeterminate g) (x : U) : (S (T x).unop).unop = x :=
  Tau.unop_unop_eq_self S T hS hT h x

/-- Example: the map `τ` exists. -/
theorem exists_isTauAntiautomorphism : ∃ τ, IsTauAntiautomorphism τ :=
  Uqsl2.exists_isTauAntiautomorphism

section Properties

variable {τ : U → U} (h : IsTauAntiautomorphism τ)

include h

/-- `τ 1 = 1`. -/
theorem map_one_of_isTau : τ 1 = 1 := by
  obtain ⟨y, hy⟩ := h.bijective.2 1
  have h1 := h.map_mul 1 y
  rw [one_mul, hy, one_mul] at h1
  exact h1.symm

/-- `τ K⁻¹ = K`. -/
theorem map_Kinv_of_isTau : τ Kinv = K := by
  have hK : τ K = Kinv := h.map_K
  have h1 : τ Kinv * Kinv = 1 :=
    calc τ Kinv * Kinv = τ Kinv * τ K := by rw [hK]
      _ = τ (K * Kinv) := (h.map_mul K Kinv).symm
      _ = 1 := by rw [K_mul_Kinv, map_one_of_isTau h]
  calc τ Kinv = τ Kinv * (Kinv * K) := by rw [Kinv_mul_K, mul_one]
    _ = K := by rw [← mul_assoc, h1, one_mul]

/-- The value of the inverse on `E`: `τ (q⁻¹ F K) = E`, that is `τ⁻¹ E = q⁻¹ F K`. -/
theorem map_inv_E_of_isTau : τ (qq⁻¹ • (F * K)) = E := by
  rw [h.map_smul, map_inv₀, ratFuncBar_X, inv_inv, h.map_mul, h.map_K, h.map_F, mul_smul_comm,
    smul_smul, ← mul_assoc, Kinv_mul_E, smul_mul_assoc, mul_assoc, Kinv_mul_K, mul_one, smul_smul,
    ← sq, mul_inv_cancel₀ (pow_ne_zero 2 qq_ne), one_smul]

/-- The value of the inverse on `F`: `τ (q⁻¹ E K⁻¹) = F`, that is `τ⁻¹ F = q⁻¹ E K⁻¹`. -/
theorem map_inv_F_of_isTau : τ (qq⁻¹ • (E * Kinv)) = F := by
  rw [h.map_smul, map_inv₀, ratFuncBar_X, inv_inv, h.map_mul, map_Kinv_of_isTau h, h.map_E, mul_smul_comm,
    smul_smul, ← mul_assoc, K_mul_F, smul_mul_assoc, mul_assoc, K_mul_Kinv, mul_one, smul_smul,
    ← sq, mul_inv_cancel₀ (pow_ne_zero 2 qq_ne), one_smul]

/-- Antilinearity on a value: `τ (q E) = F K⁻¹`. -/
theorem map_smul_E_of_isTau : τ (qq • E) = F * Kinv := by
  rw [h.map_smul, ratFuncBar_X, h.map_E, smul_smul, inv_mul_cancel₀ qq_ne, one_smul]

/-- The inverse of `τ` is again additive, antilinear and product-reversing, with the values
`τ⁻¹ E = q⁻¹ F K`, `τ⁻¹ F = q⁻¹ E K⁻¹` and `τ⁻¹ K = K⁻¹`. -/
theorem leftInverse_of_isTau {σ : U → U} (hσ : Function.LeftInverse σ τ) :
    (∀ x y, σ (x + y) = σ x + σ y) ∧ (∀ (f : RatFunc ℚ) (x : U), σ (f • x) = ratFuncBar f • σ x) ∧
      (∀ x y, σ (x * y) = σ y * σ x) ∧ σ E = qq⁻¹ • (F * K) ∧ σ F = qq⁻¹ • (E * Kinv) ∧
        σ K = Kinv := by
  refine ⟨fun x y => ?_, fun f x => ?_, fun x y => ?_, ?_, ?_, ?_⟩
  · obtain ⟨a, rfl⟩ := h.bijective.2 x
    obtain ⟨b, rfl⟩ := h.bijective.2 y
    rw [← h.map_add, hσ, hσ, hσ]
  · obtain ⟨a, rfl⟩ := h.bijective.2 x
    have h1 : f • τ a = τ (ratFuncBar f • a) := by rw [h.map_smul, ratFuncBar_ratFuncBar]
    rw [h1, hσ, hσ]
  · obtain ⟨a, rfl⟩ := h.bijective.2 x
    obtain ⟨b, rfl⟩ := h.bijective.2 y
    rw [← h.map_mul, hσ, hσ, hσ]
  · rw [← map_inv_E_of_isTau h, hσ]
  · rw [← map_inv_F_of_isTau h, hσ]
  · rw [← map_Kinv_of_isTau h, hσ]

/-- These properties determine `τ`. -/
theorem eq_of_isTauAntiautomorphism {τ' : U → U} (h' : IsTauAntiautomorphism τ') : τ = τ' := by
  funext x
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective (RatFunc ℚ) _ x
  induction y using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, h.map_smul, h'.map_smul, map_one_of_isTau h,
      map_one_of_isTau h']
  | grade1 g =>
    cases g with
    | E i => exact h.map_E.trans h'.map_E.symm
    | F i => exact h.map_F.trans h'.map_F.symm
    | K i => exact h.map_K.trans h'.map_K.symm
    | Kinv i => exact (map_Kinv_of_isTau h).trans (map_Kinv_of_isTau h').symm
  | mul a b ha hb => rw [map_mul, h.map_mul, h'.map_mul, ha, hb]
  | add a b ha hb => rw [map_add, h.map_add, h'.map_add, ha, hb]

end Properties

/-- There is exactly one map `τ`. -/
theorem existsUnique_isTauAntiautomorphism : ∃! τ, IsTauAntiautomorphism τ := by
  obtain ⟨τ, h⟩ := exists_isTauAntiautomorphism
  exact ⟨τ, h, fun τ' h' => eq_of_isTauAntiautomorphism h' h⟩

/-- `q` is not its own bar conjugate. -/
theorem qq_sub_inv_ne : qq - qq⁻¹ ≠ 0 := fun h0 => by
  have h1 : qq ^ 2 = 1 := by
    have h2 : qq = qq⁻¹ := sub_eq_zero.1 h0
    rw [sq]
    nth_rewrite 2 [h2]
    exact mul_inv_cancel₀ qq_ne
  exact ratFunc_X_pow_ne_one two_ne_zero h1

/-- What fails: the identity of `U` is not the map `τ`. -/
theorem not_isTauAntiautomorphism_id : ¬ IsTauAntiautomorphism id := fun h => by
  have h1 : qq • (1 : U) = qq⁻¹ • (1 : U) := by
    have h2 := h.map_smul qq 1
    rwa [ratFuncBar_X] at h2
  have h3 : (qq - qq⁻¹) • (1 : U) = 0 := by rw [sub_smul_eq, h1, sub_self]
  exact qq_sub_inv_ne ((smul_one_eq_zero_iff indeterminate _).1 h3)

/-- What fails: `τ` is not linear over `ℚ(q)`, `τ (q E) ≠ q τ E`. -/
theorem map_smul_E_ne_of_isTau {τ : U → U} (h : IsTauAntiautomorphism τ) : τ (qq • E) ≠ qq • τ E :=
  fun h0 => by
  rw [map_smul_E_of_isTau h, h.map_E, smul_smul] at h0
  have h1 : F = (qq * qq) • F := by
    have h2 := congrArg (· * K) h0
    simp only [smul_mul_assoc] at h2
    rwa [mul_assoc, Kinv_mul_K, mul_one] at h2
  have h3 : (1 - qq * qq) • F = 0 := by
    rw [sub_smul_eq, one_smul, ← h1, sub_self]
  rcases smul_eq_zero.1 h3 with h4 | h4
  · refine ratFunc_X_pow_ne_one two_ne_zero ?_
    rw [sq]
    exact (sub_eq_zero.1 h4).symm
  · exact gen_F_ne_zero indeterminate h4

section Tau

/-- The map `tau` has the properties of the source's `τ`. -/
theorem isTauAntiautomorphism_tau : IsTauAntiautomorphism tau :=
  (Exists.choose_spec Uqsl2.existsUnique_isTauAntiautomorphism).1

/-- These properties determine `τ`: a map with them is `tau`. -/
theorem eq_tau {τ : U → U} (h : IsTauAntiautomorphism τ) : τ = tau :=
  eq_of_isTauAntiautomorphism h isTauAntiautomorphism_tau

/-- `τ` is bijective. -/
theorem tau_bijective : Function.Bijective tau :=
  isTauAntiautomorphism_tau.bijective

/-- `τ` is additive. -/
theorem tau_add (x y : U) : tau (x + y) = tau x + tau y :=
  isTauAntiautomorphism_tau.map_add x y

/-- `τ` is antilinear: `τ (f x) = f̄ τ x`. -/
theorem tau_smul (f : RatFunc ℚ) (x : U) : tau (f • x) = ratFuncBar f • tau x :=
  isTauAntiautomorphism_tau.map_smul f x

/-- `τ` reverses products: `τ (x y) = τ y * τ x`. -/
theorem tau_mul (x y : U) : tau (x * y) = tau y * tau x :=
  isTauAntiautomorphism_tau.map_mul x y

/-- `τ E = q F K⁻¹`. -/
theorem tau_E : tau E = qq • (F * Kinv) :=
  isTauAntiautomorphism_tau.map_E

/-- `τ F = q E K`. -/
theorem tau_F : tau F = qq • (E * K) :=
  isTauAntiautomorphism_tau.map_F

/-- `τ K = K⁻¹`. -/
theorem tau_K : tau K = Kinv :=
  isTauAntiautomorphism_tau.map_K

/-- `τ K⁻¹ = K`. -/
theorem tau_Kinv : tau Kinv = K :=
  map_Kinv_of_isTau isTauAntiautomorphism_tau

/-- `τ 1 = 1`. -/
theorem tau_one : tau 1 = 1 :=
  map_one_of_isTau isTauAntiautomorphism_tau

/-- Antilinearity on a value: `τ (q E) = F K⁻¹`, while `q τ E = q² F K⁻¹`. -/
theorem tau_smul_E : tau (qq • E) = F * Kinv :=
  map_smul_E_of_isTau isTauAntiautomorphism_tau

/-- The inverse of `τ` is additive, antilinear and product-reversing, with the values
`τ⁻¹ E = q⁻¹ F K`, `τ⁻¹ F = q⁻¹ E K⁻¹` and `τ⁻¹ K = K⁻¹`. -/
theorem leftInverse_tau {σ : U → U} (hσ : Function.LeftInverse σ tau) :
    (∀ x y, σ (x + y) = σ x + σ y) ∧ (∀ (f : RatFunc ℚ) (x : U), σ (f • x) = ratFuncBar f • σ x) ∧
      (∀ x y, σ (x * y) = σ y * σ x) ∧ σ E = qq⁻¹ • (F * K) ∧ σ F = qq⁻¹ • (E * Kinv) ∧
        σ K = Kinv :=
  leftInverse_of_isTau isTauAntiautomorphism_tau hσ

/-- What fails: `τ` is not the identity of `U`. -/
theorem tau_ne_id : tau ≠ id := fun h =>
  not_isTauAntiautomorphism_id (h ▸ isTauAntiautomorphism_tau)

/-- What fails: `τ` is not linear over `ℚ(q)`, `τ (q E) ≠ q τ E`. -/
theorem tau_smul_E_ne : tau (qq • E) ≠ qq • tau E :=
  map_smul_E_ne_of_isTau isTauAntiautomorphism_tau

/-- `τ` is not an involution: `τ (τ E) = q² E K²`. -/
theorem tau_tau_E : tau (tau E) = qq ^ 2 • (E * K * K) := by
  rw [tau_E, tau_smul, ratFuncBar_X, tau_mul, tau_Kinv, tau_F, mul_smul_comm, smul_smul,
    inv_mul_cancel₀ qq_ne, one_smul, ← mul_assoc, K_mul_E, smul_mul_assoc]

end Tau

end QuantumGroup.Uqsl2.TauSanity
