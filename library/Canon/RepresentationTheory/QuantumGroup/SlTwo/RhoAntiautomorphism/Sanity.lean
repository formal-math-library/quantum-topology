import Canon.RepresentationTheory.QuantumGroup.SlTwo.RhoAntiautomorphism
import Canon.Lemmas.QuantumGroup.BarField
import Canon.Lemmas.QuantumGroup.RatFuncInv
import Canon.Lemmas.QuantumGroup.Uqsl2Relations

/-!
# Tests for the antiautomorphism `ρ` of `U_q(sl₂)`

There is exactly one map with the properties of `IsRhoAntiautomorphism`, and `rho` is that map.
It is built from the presentation of `U`: the generators' values satisfy the relations of the
opposite algebra. The map `rho` is an involution; it fixes `K`, `K⁻¹` and the products `E F` and
`F E`. It is not the identity, it does not keep the order of products, and it differs from the
antilinear antiautomorphism `tau`: the composite of `rho` and `tau` is the bar involution `ψ`
of `U`, the antilinear ring automorphism with `ψ E = E`, `ψ F = F`, `ψ K = K⁻¹`, and
`rho = ψ ∘ tau`, `tau = ψ ∘ rho`.
-/

namespace QuantumGroup.Uqsl2.RhoSanity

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

/-- `q` is not zero. -/
theorem qq_ne : qq ≠ 0 := RatFunc.X_ne_zero

/-- `q q q⁻² = 1`. -/
theorem qq_mul_qq_mul_inv : qq * qq * (qq ^ 2)⁻¹ = 1 := Rho.qq_mul_qq_mul_inv

/-- `q² ≠ 1` in `ℚ(q)`. -/
theorem qq_sq_ne_one : qq ^ 2 ≠ 1 := ratFunc_X_pow_ne_one two_ne_zero

/-- `q` is not its own inverse. -/
theorem qq_ne_inv : qq ≠ qq⁻¹ := fun h => by
  refine qq_sq_ne_one ?_
  rw [sq]
  nth_rewrite 2 [h]
  exact mul_inv_cancel₀ qq_ne

/-- `K K⁻¹ = 1`. -/
theorem K_mul_Kinv : K * Kinv = 1 := Tau.K_mul_Kinv

/-- `K⁻¹ K = 1`. -/
theorem Kinv_mul_K : Kinv * K = 1 := Tau.Kinv_mul_K

/-- `K F = q⁻² F K`. -/
theorem K_mul_F : K * F = (qq ^ 2)⁻¹ • (F * K) := Tau.K_mul_F

/-- `K⁻¹ E K = q⁻² E`. -/
theorem Kinv_mul_E_mul_K : Kinv * E * K = (qq ^ 2)⁻¹ • E := Rho.Kinv_mul_E_mul_K

/-- `K F K⁻¹ = q⁻² F`. -/
theorem K_mul_F_mul_Kinv : K * F * Kinv = (qq ^ 2)⁻¹ • F := Rho.K_mul_F_mul_Kinv

/-- `(q K⁻¹ E) (q K F) = E F`. -/
theorem smul_Kinv_E_mul_smul_K_F : qq • (Kinv * E) * qq • (K * F) = E * F :=
  Rho.smul_Kinv_E_mul_smul_K_F

/-- `(q K F) (q K⁻¹ E) = F E`. -/
theorem smul_K_F_mul_smul_Kinv_E : qq • (K * F) * qq • (Kinv * E) = F * E :=
  Rho.smul_K_F_mul_smul_Kinv_E

/-- In the standard representation `E F` and `F E` differ: `E F ≠ F E`. -/
theorem E_mul_F_ne_F_mul_E : E * F ≠ F * E := fun h => by
  have hM := congrArg (fun M => M 0 0) (congrArg (standardMatrixHom indeterminate) h)
  simp [standardMatrixHom_gen, standardMatrix] at hM

/-- In the standard representation `E` and `q K F` differ: `E ≠ q K F`. -/
theorem E_ne_smul_K_mul_F : E ≠ qq • (K * F) := fun h => by
  have hM := congrArg (fun M => M 0 1) (congrArg (standardMatrixHom indeterminate) h)
  simp [standardMatrixHom_gen, standardMatrix] at hM

/-- `K` is not its own inverse. -/
theorem K_ne_Kinv : K ≠ Kinv :=
  gen_K_ne_gen_Kinv indeterminate qq_ne_inv

/-- Example: the map `ρ` exists. -/
theorem exists_isRhoAntiautomorphism : ∃ ρ, IsRhoAntiautomorphism ρ :=
  Uqsl2.existsUnique_isRhoAntiautomorphism.exists

/-- Two maps of `U` that are additive, semilinear for the same ring map of `ℚ(q)`, send `1` to
`1`, treat products in the same way, both reversing or both keeping the order, and agree on
`E`, `F`, `K`, `K⁻¹` are equal. -/
theorem eq_of_eq_on_generators {f g : U → U} (σ : RatFunc ℚ →+* RatFunc ℚ) (anti : Bool)
    (hf : (∀ x y, f (x + y) = f x + f y) ∧ (∀ (c : RatFunc ℚ) (x : U), f (c • x) = σ c • f x) ∧
      f 1 = 1 ∧ ∀ x y, f (x * y) = if anti then f y * f x else f x * f y)
    (hg : (∀ x y, g (x + y) = g x + g y) ∧ (∀ (c : RatFunc ℚ) (x : U), g (c • x) = σ c • g x) ∧
      g 1 = 1 ∧ ∀ x y, g (x * y) = if anti then g y * g x else g x * g y)
    (hE : f E = g E) (hF : f F = g F) (hK : f K = g K) (hKinv : f Kinv = g Kinv) : f = g :=
  Rho.eq_of_eq_on_generators σ anti hf hg hE hF hK hKinv

section Properties

variable {ρ : U → U} (h : IsRhoAntiautomorphism ρ)

include h

/-- `ρ 1 = 1`. -/
theorem map_one_of_isRho : ρ 1 = 1 := by
  obtain ⟨y, hy⟩ := h.bijective.2 1
  have h1 := h.map_mul 1 y
  rw [one_mul, hy, one_mul] at h1
  exact h1.symm

/-- `ρ K⁻¹ = K⁻¹`. -/
theorem map_Kinv_of_isRho : ρ Kinv = Kinv := by
  have hK : ρ K = K := h.map_K
  have h1 : ρ Kinv * K = 1 :=
    calc ρ Kinv * K = ρ Kinv * ρ K := by rw [hK]
      _ = ρ (K * Kinv) := (h.map_mul K Kinv).symm
      _ = 1 := by rw [K_mul_Kinv, map_one_of_isRho h]
  calc ρ Kinv = ρ Kinv * (K * Kinv) := by rw [K_mul_Kinv, mul_one]
    _ = Kinv := by rw [← mul_assoc, h1, one_mul]

/-- `ρ` fixes the product `E F`: the reversed product `ρ F * ρ E = (q K⁻¹ E) (q K F)` is `E F`
again. -/
theorem map_E_mul_F_of_isRho : ρ (E * F) = E * F := by
  rw [h.map_mul, h.map_E, h.map_F]
  exact smul_Kinv_E_mul_smul_K_F

/-- `ρ` fixes the product `F E`. -/
theorem map_F_mul_E_of_isRho : ρ (F * E) = F * E := by
  rw [h.map_mul, h.map_E, h.map_F]
  exact smul_K_F_mul_smul_Kinv_E

/-- `ρ (ρ E) = E`. -/
theorem map_map_E_of_isRho : ρ (ρ E) = E := by
  rw [h.map_E, h.map_smul, h.map_mul, h.map_K, h.map_F, smul_mul_assoc, smul_smul,
    Kinv_mul_E_mul_K, smul_smul, qq_mul_qq_mul_inv, one_smul]

/-- `ρ (ρ F) = F`. -/
theorem map_map_F_of_isRho : ρ (ρ F) = F := by
  rw [h.map_F, h.map_smul, h.map_mul, map_Kinv_of_isRho h, h.map_E, smul_mul_assoc, smul_smul,
    K_mul_F_mul_Kinv, smul_smul, qq_mul_qq_mul_inv, one_smul]

/-- Linearity on a value: `ρ (q E) = q² K F`. -/
theorem map_smul_E_of_isRho : ρ (qq • E) = qq ^ 2 • (K * F) := by
  rw [h.map_smul, h.map_E, smul_smul, sq]

/-- The data of `eq_of_eq_on_generators` for `ρ`: additive, linear, unital, product-reversing. -/
theorem data_of_isRho :
    (∀ x y, ρ (x + y) = ρ x + ρ y) ∧
      (∀ (c : RatFunc ℚ) (x : U), ρ (c • x) = (RingHom.id (RatFunc ℚ)) c • ρ x) ∧ ρ 1 = 1 ∧
      ∀ x y, ρ (x * y) = if true then ρ y * ρ x else ρ x * ρ y :=
  ⟨h.map_add, h.map_smul, map_one_of_isRho h, fun x y => (h.map_mul x y).trans (if_pos rfl).symm⟩

/-- `ρ` is an involution of `U`: applied twice it fixes every element. -/
theorem map_map_of_isRho (x : U) : ρ (ρ x) = x := by
  have hid : (fun x => ρ (ρ x)) = id := by
    refine eq_of_eq_on_generators (RingHom.id (RatFunc ℚ)) false
      ⟨fun x y => by rw [h.map_add, h.map_add], fun c x => by rw [h.map_smul, h.map_smul]; rfl,
        by rw [map_one_of_isRho h, map_one_of_isRho h], fun x y => ?_⟩
      ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, fun _ _ => rfl⟩
      (map_map_E_of_isRho h) (map_map_F_of_isRho h) ?_ ?_
    · rw [h.map_mul, h.map_mul]
      rfl
    · change ρ (ρ K) = K
      rw [h.map_K, h.map_K]
    · change ρ (ρ Kinv) = Kinv
      rw [map_Kinv_of_isRho h, map_Kinv_of_isRho h]
  exact congrFun hid x

/-- These properties determine `ρ`. -/
theorem eq_of_isRhoAntiautomorphism {ρ' : U → U} (h' : IsRhoAntiautomorphism ρ') : ρ = ρ' :=
  eq_of_eq_on_generators (RingHom.id (RatFunc ℚ)) true (data_of_isRho h) (data_of_isRho h')
    (h.map_E.trans h'.map_E.symm) (h.map_F.trans h'.map_F.symm) (h.map_K.trans h'.map_K.symm)
    ((map_Kinv_of_isRho h).trans (map_Kinv_of_isRho h').symm)

/-- What fails: `ρ` does not keep the order of products, `ρ (E F) ≠ ρ E * ρ F`. -/
theorem map_E_mul_F_ne_of_isRho : ρ (E * F) ≠ ρ E * ρ F := fun h0 => by
  rw [map_E_mul_F_of_isRho h, h.map_E, h.map_F, smul_K_F_mul_smul_Kinv_E] at h0
  exact E_mul_F_ne_F_mul_E h0

end Properties

/-- There is exactly one map `ρ`. -/
theorem existsUnique_isRhoAntiautomorphism : ∃! ρ, IsRhoAntiautomorphism ρ := by
  obtain ⟨ρ, h⟩ := exists_isRhoAntiautomorphism
  exact ⟨ρ, h, fun ρ' h' => eq_of_isRhoAntiautomorphism h' h⟩

/-- What fails: the identity of `U` is not the map `ρ`. -/
theorem not_isRhoAntiautomorphism_id : ¬ IsRhoAntiautomorphism id := fun h =>
  E_ne_smul_K_mul_F h.map_E

section Rho

/-- The map `rho` has the properties of the source's `ρ`. -/
theorem isRhoAntiautomorphism_rho : IsRhoAntiautomorphism rho :=
  (Exists.choose_spec Uqsl2.existsUnique_isRhoAntiautomorphism).1

/-- These properties determine `ρ`: a map with them is `rho`. -/
theorem eq_rho {ρ : U → U} (h : IsRhoAntiautomorphism ρ) : ρ = rho :=
  eq_of_isRhoAntiautomorphism h isRhoAntiautomorphism_rho

/-- `ρ` is bijective. -/
theorem rho_bijective : Function.Bijective rho :=
  isRhoAntiautomorphism_rho.bijective

/-- `ρ` is additive. -/
theorem rho_add (x y : U) : rho (x + y) = rho x + rho y :=
  isRhoAntiautomorphism_rho.map_add x y

/-- `ρ` is linear over `ℚ(q)`: `ρ (f x) = f ρ x`. -/
theorem rho_smul (f : RatFunc ℚ) (x : U) : rho (f • x) = f • rho x :=
  isRhoAntiautomorphism_rho.map_smul f x

/-- `ρ` reverses products: `ρ (x y) = ρ y * ρ x`. -/
theorem rho_mul (x y : U) : rho (x * y) = rho y * rho x :=
  isRhoAntiautomorphism_rho.map_mul x y

/-- `ρ E = q K F`. -/
theorem rho_E : rho E = qq • (K * F) :=
  isRhoAntiautomorphism_rho.map_E

/-- `ρ F = q K⁻¹ E`. -/
theorem rho_F : rho F = qq • (Kinv * E) :=
  isRhoAntiautomorphism_rho.map_F

/-- `ρ K = K`. -/
theorem rho_K : rho K = K :=
  isRhoAntiautomorphism_rho.map_K

/-- `ρ K⁻¹ = K⁻¹`. -/
theorem rho_Kinv : rho Kinv = Kinv :=
  map_Kinv_of_isRho isRhoAntiautomorphism_rho

/-- `ρ 1 = 1`. -/
theorem rho_one : rho 1 = 1 :=
  map_one_of_isRho isRhoAntiautomorphism_rho

/-- Linearity on a value: `ρ (q E) = q² K F`. -/
theorem rho_smul_E : rho (qq • E) = qq ^ 2 • (K * F) :=
  map_smul_E_of_isRho isRhoAntiautomorphism_rho

/-- `ρ` fixes the product `E F`. -/
theorem rho_E_mul_F : rho (E * F) = E * F :=
  map_E_mul_F_of_isRho isRhoAntiautomorphism_rho

/-- `ρ` fixes the product `F E`. -/
theorem rho_F_mul_E : rho (F * E) = F * E :=
  map_F_mul_E_of_isRho isRhoAntiautomorphism_rho

/-- `ρ` is an involution: `ρ ∘ ρ` is the identity of `U`. -/
theorem rho_rho (x : U) : rho (rho x) = x :=
  map_map_of_isRho isRhoAntiautomorphism_rho x

/-- What fails: `ρ` is not the identity of `U`. -/
theorem rho_ne_id : rho ≠ id := fun h =>
  not_isRhoAntiautomorphism_id (h ▸ isRhoAntiautomorphism_rho)

/-- What fails: `ρ` is not an algebra automorphism, `ρ (E F) ≠ ρ E * ρ F`. -/
theorem rho_E_mul_F_ne : rho (E * F) ≠ rho E * rho F :=
  map_E_mul_F_ne_of_isRho isRhoAntiautomorphism_rho

end Rho

section Tau

/-- The properties of the bar involution `ψ` of `U`: it is additive, antilinear for the bar
conjugation of `ℚ(q)`, sends `1` to `1`, keeps the order of products, and takes the values
`ψ E = E`, `ψ F = F`, `ψ K = K⁻¹` and `ψ K⁻¹ = K`. -/
def IsBarInvolution (ψ : U → U) : Prop :=
  (∀ x y, ψ (x + y) = ψ x + ψ y) ∧ (∀ (c : RatFunc ℚ) (x : U), ψ (c • x) = ratFuncBar c • ψ x) ∧
    ψ 1 = 1 ∧ (∀ x y, ψ (x * y) = ψ x * ψ y) ∧ ψ E = E ∧ ψ F = F ∧ ψ K = Kinv ∧ ψ Kinv = K

/-- The map `tau` has the properties of the source's `τ`. -/
theorem isTauAntiautomorphism_tau : IsTauAntiautomorphism tau :=
  (Exists.choose_spec Uqsl2.existsUnique_isTauAntiautomorphism).1

/-- `τ 1 = 1`. -/
theorem tau_one : tau 1 = 1 := by
  obtain ⟨y, hy⟩ := isTauAntiautomorphism_tau.bijective.2 1
  have h1 := isTauAntiautomorphism_tau.map_mul 1 y
  rw [one_mul, hy, one_mul] at h1
  exact h1.symm

/-- `τ K⁻¹ = K`. -/
theorem tau_Kinv : tau Kinv = K := by
  have hK : tau K = Kinv := isTauAntiautomorphism_tau.map_K
  have h1 : tau Kinv * Kinv = 1 :=
    calc tau Kinv * Kinv = tau Kinv * tau K := by rw [hK]
      _ = tau (K * Kinv) := (isTauAntiautomorphism_tau.map_mul K Kinv).symm
      _ = 1 := by rw [K_mul_Kinv, tau_one]
  calc tau Kinv = tau Kinv * (Kinv * K) := by rw [Kinv_mul_K, mul_one]
    _ = K := by rw [← mul_assoc, h1, one_mul]

/-- `τ (ρ E) = E`. -/
theorem tau_rho_E : tau (rho E) = E := by
  rw [rho_E, isTauAntiautomorphism_tau.map_smul, ratFuncBar_X, isTauAntiautomorphism_tau.map_mul,
    isTauAntiautomorphism_tau.map_F, isTauAntiautomorphism_tau.map_K, smul_mul_assoc, smul_smul,
    inv_mul_cancel₀ qq_ne, one_smul, mul_assoc, K_mul_Kinv, mul_one]

/-- `τ (ρ F) = F`. -/
theorem tau_rho_F : tau (rho F) = F := by
  rw [rho_F, isTauAntiautomorphism_tau.map_smul, ratFuncBar_X, isTauAntiautomorphism_tau.map_mul,
    isTauAntiautomorphism_tau.map_E, tau_Kinv, smul_mul_assoc, smul_smul, inv_mul_cancel₀ qq_ne,
    one_smul, mul_assoc, Kinv_mul_K, mul_one]

/-- The composite `τ ∘ ρ` is a bar involution of `U`. -/
theorem isBarInvolution_tau_comp_rho : IsBarInvolution fun x => tau (rho x) := by
  refine ⟨fun x y => ?_, fun c x => ?_, ?_, fun x y => ?_, tau_rho_E, tau_rho_F, ?_, ?_⟩
  · change tau (rho (x + y)) = tau (rho x) + tau (rho y)
    rw [rho_add, isTauAntiautomorphism_tau.map_add]
  · change tau (rho (c • x)) = ratFuncBar c • tau (rho x)
    rw [rho_smul, isTauAntiautomorphism_tau.map_smul]
  · change tau (rho 1) = 1
    rw [rho_one, tau_one]
  · change tau (rho (x * y)) = tau (rho x) * tau (rho y)
    rw [rho_mul, isTauAntiautomorphism_tau.map_mul]
  · change tau (rho K) = Kinv
    rw [rho_K]
    exact isTauAntiautomorphism_tau.map_K
  · change tau (rho Kinv) = K
    rw [rho_Kinv, tau_Kinv]

/-- The data of `eq_of_eq_on_generators` for a bar involution. -/
theorem data_of_isBarInvolution {ψ : U → U} (h : IsBarInvolution ψ) :
    (∀ x y, ψ (x + y) = ψ x + ψ y) ∧ (∀ (c : RatFunc ℚ) (x : U), ψ (c • x) = ratFuncBar c • ψ x) ∧
      ψ 1 = 1 ∧ ∀ x y, ψ (x * y) = if false then ψ y * ψ x else ψ x * ψ y :=
  ⟨h.1, h.2.1, h.2.2.1, fun x y => h.2.2.2.1 x y⟩

/-- There is only one bar involution of `U`: it is `τ ∘ ρ`, so `ρ = τ⁻¹ ∘ ψ`. -/
theorem tau_rho_eq_of_isBarInvolution {ψ : U → U} (h : IsBarInvolution ψ) (x : U) :
    tau (rho x) = ψ x := by
  have h' := isBarInvolution_tau_comp_rho
  exact congrFun (eq_of_eq_on_generators ratFuncBar false (data_of_isBarInvolution h')
    (data_of_isBarInvolution h) (h'.2.2.2.2.1.trans h.2.2.2.2.1.symm)
    (h'.2.2.2.2.2.1.trans h.2.2.2.2.2.1.symm) (h'.2.2.2.2.2.2.1.trans h.2.2.2.2.2.2.1.symm)
    (h'.2.2.2.2.2.2.2.trans h.2.2.2.2.2.2.2.symm)) x

/-- The bar involution is an involution: `τ ∘ ρ ∘ τ ∘ ρ` is the identity of `U`. -/
theorem tau_rho_tau_rho (x : U) : tau (rho (tau (rho x))) = x := by
  have h := isBarInvolution_tau_comp_rho
  have hadd : ∀ x y, tau (rho (x + y)) = tau (rho x) + tau (rho y) := h.1
  have hsmul : ∀ (c : RatFunc ℚ) (x : U), tau (rho (c • x)) = ratFuncBar c • tau (rho x) := h.2.1
  have hone : tau (rho 1) = 1 := h.2.2.1
  have hmul : ∀ x y, tau (rho (x * y)) = tau (rho x) * tau (rho y) := h.2.2.2.1
  have hK : tau (rho K) = Kinv := h.2.2.2.2.2.2.1
  have hKinv : tau (rho Kinv) = K := h.2.2.2.2.2.2.2
  have hid : (fun x => tau (rho (tau (rho x)))) = id := by
    refine eq_of_eq_on_generators (RingHom.id (RatFunc ℚ)) false
      ⟨fun x y => by rw [hadd, hadd], fun c x => ?_, by rw [hone, hone], fun x y => ?_⟩
      ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, fun _ _ => rfl⟩ ?_ ?_ ?_ ?_
    · rw [hsmul, hsmul, ratFuncBar_ratFuncBar]
      rfl
    · rw [hmul, hmul]
      rfl
    · rw [tau_rho_E, tau_rho_E]
      rfl
    · rw [tau_rho_F, tau_rho_F]
      rfl
    · rw [hK, hKinv]
      rfl
    · rw [hKinv, hK]
      rfl
  exact congrFun hid x

/-- `ρ = ψ ∘ τ` for the bar involution `ψ = τ ∘ ρ`. -/
theorem tau_rho_tau (x : U) : tau (rho (tau x)) = rho x := by
  have h := tau_rho_tau_rho (rho x)
  rwa [rho_rho] at h

/-- `ρ = ψ ∘ τ`: the composite of `τ` and a bar involution `ψ` of `U` is `ρ`. -/
theorem bar_tau_eq_rho {ψ : U → U} (h : IsBarInvolution ψ) (x : U) : ψ (tau x) = rho x := by
  rw [← tau_rho_eq_of_isBarInvolution h, tau_rho_tau]

/-- `τ = ψ ∘ ρ`: the composite of `ρ` and a bar involution `ψ` of `U` is `τ`. -/
theorem bar_rho_eq_tau {ψ : U → U} (h : IsBarInvolution ψ) (x : U) : ψ (rho x) = tau x := by
  rw [← tau_rho_eq_of_isBarInvolution h, rho_rho]

/-- What fails: `ρ` is not the antiautomorphism `τ`, which sends `K` to `K⁻¹`. -/
theorem rho_ne_tau : rho ≠ tau := fun h => by
  have hK : rho K = tau K := congrFun h K
  rw [rho_K, isTauAntiautomorphism_tau.map_K] at hK
  exact K_ne_Kinv hK

end Tau

end QuantumGroup.Uqsl2.RhoSanity
