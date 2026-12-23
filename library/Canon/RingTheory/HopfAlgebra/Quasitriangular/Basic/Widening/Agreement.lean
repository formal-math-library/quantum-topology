import Canon.Lemmas.Hopf.IsRibbonOfAntipode
import Canon.RingTheory.HopfAlgebra.Quasitriangular.Basic
import Mathlib.RingTheory.HopfAlgebra.Convolution

namespace HopfAlgebra

namespace QuasitriangularAgreement

open TensorProduct

variable {k : Type*} {H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]

section Printed

/-- The flip of `H ⊗ H` carries units to units. -/
theorem isUnit_comm {R : H ⊗[k] H} (hR : IsUnit R) : IsUnit (TensorProduct.comm k H H R) := by
  obtain ⟨U, rfl⟩ := hR
  have hm : ∀ x y : H ⊗[k] H, TensorProduct.comm k H H (x * y) =
      TensorProduct.comm k H H x * TensorProduct.comm k H H y := by
    intro x y
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x x' hx hx' => simp only [add_mul, map_add, hx, hx']
    | tmul a b =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add y y' hy hy' => simp only [mul_add, map_add, hy, hy']
      | tmul c d => simp [Algebra.TensorProduct.tmul_mul_tmul]
  have h1 : TensorProduct.comm k H H (1 : H ⊗[k] H) = 1 := by
    simp [Algebra.TensorProduct.one_def]
  exact ⟨⟨TensorProduct.comm k H H U, TensorProduct.comm k H H ↑U⁻¹,
    by rw [← hm, U.mul_inv, h1], by rw [← hm, U.inv_mul, h1]⟩, rfl⟩

/-- `R₂₁ R` is a unit when `R` is. -/
theorem isUnit_comm_mul {R : H ⊗[k] H} (hR : IsUnit R) :
    IsUnit (TensorProduct.comm k H H R * R) :=
  (isUnit_comm hR).mul hR

/-- The quasitriangular structure in the form given in the source: `R` is a unit of `H ⊗ H`,
`(Δ ⊗ id)(R) = R₁₃ R₂₃`, and `R` satisfies the further conditions of the definition relating it
to the coproduct. The inverse `R⁻¹` is `Ring.inverse R`.
See more: egno-tensor-categories, Definition 8.3.1. -/
def PrintedQuasitriangular (R : H ⊗[k] H) : Prop :=
  IsUnit R ∧
    Algebra.TensorProduct.map (Bialgebra.comulAlgHom k H) (AlgHom.id k H) R =
      Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft (S := k)) (AlgHom.id k H) R *
        Algebra.TensorProduct.map Algebra.TensorProduct.includeRight (AlgHom.id k H) R ∧
    (Algebra.TensorProduct.assoc (R := k) (S := k) (T := k) (A := H) (C := H) (D := H)).symm
        (Algebra.TensorProduct.map (AlgHom.id k H) (Bialgebra.comulAlgHom k H) R) =
      Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft (S := k)) (AlgHom.id k H) R *
        Algebra.TensorProduct.includeLeft (S := k) R ∧
    ∀ h : H, TensorProduct.comm k H H (Coalgebra.comul h) =
      R * Coalgebra.comul h * Ring.inverse R

/-- For a unit `R`, `Δ^op(h) R = R Δ(h)` for all `h` if and only if
`Δ^op(h) = R Δ(h) R⁻¹` for all `h`. -/
theorem comul_op_iff {R : H ⊗[k] H} (hR : IsUnit R) :
    (∀ h : H, TensorProduct.comm k H H (Coalgebra.comul h) * R = R * Coalgebra.comul h) ↔
      ∀ h : H, TensorProduct.comm k H H (Coalgebra.comul h) =
        R * Coalgebra.comul h * Ring.inverse R := by
  refine forall_congr' fun h => ⟨fun e => ?_, fun e => ?_⟩
  · rw [← e, Ring.mul_inverse_cancel_right _ _ hR]
  · rw [e, Ring.inverse_mul_cancel_right _ _ hR]

/-- The library's quasitriangular structure is the printed one. -/
theorem isQuasitriangular_iff_printed (R : H ⊗[k] H) :
    IsQuasitriangular R ↔ PrintedQuasitriangular R := by
  constructor
  · intro h
    exact ⟨h.isUnit, h.comul_left, h.comul_right, (comul_op_iff h.isUnit).mp h.comul_op⟩
  · rintro ⟨hU, hl, hr, ho⟩
    exact ⟨hU, (comul_op_iff hU).mpr ho, hl, hr⟩

/-- The ribbon structure in the form given in the source: `R` is quasitriangular and `v` is a
central unit with `Δ(v) = (v ⊗ v)(R₂₁ R)⁻¹` and `S(v) = v`. The inverse is `Ring.inverse`.
See more: egno-tensor-categories, Definition 8.11.1. -/
def PrintedRibbon (R : H ⊗[k] H) (v : H) : Prop :=
  PrintedQuasitriangular R ∧ IsUnit v ∧ v ∈ Set.center H ∧
    Coalgebra.comul v = (v ⊗ₜ[k] v) * Ring.inverse (TensorProduct.comm k H H R * R) ∧
    v = antipode k v

/-- For a unit `R`, `Δ(v) R₂₁ R = v ⊗ v` if and only if `Δ(v) = (v ⊗ v)(R₂₁ R)⁻¹`. -/
theorem comul_mul_iff {R : H ⊗[k] H} (hR : IsUnit R) (v : H) :
    Coalgebra.comul v * (TensorProduct.comm k H H R * R) = v ⊗ₜ[k] v ↔
      Coalgebra.comul v = (v ⊗ₜ[k] v) * Ring.inverse (TensorProduct.comm k H H R * R) := by
  have hu := isUnit_comm_mul hR
  refine ⟨fun e => ?_, fun e => ?_⟩
  · rw [← e, Ring.mul_inverse_cancel_right _ _ hu]
  · rw [e, Ring.inverse_mul_cancel_right _ _ hu]

/-- The library's ribbon structure is the printed one. -/
theorem isRibbon_iff_printed (R : H ⊗[k] H) (v : H) : IsRibbon R v ↔ PrintedRibbon R v := by
  constructor
  · intro h
    exact ⟨(isQuasitriangular_iff_printed R).mp h.isQuasitriangular, h.isUnit,
      Semigroup.mem_center_iff.mpr fun g => (h.commute g).eq.symm,
      (comul_mul_iff h.isQuasitriangular.isUnit v).mp h.comul_mul, h.antipode_eq.symm⟩
  · rintro ⟨hq, hv, hc, hd, hs⟩
    have hq' := (isQuasitriangular_iff_printed R).mpr hq
    exact .of_antipode_eq hq' hv (fun x => (Semigroup.mem_center_iff.mp hc x).symm)
      ((comul_mul_iff hq'.isUnit v).mpr hd) hs.symm

end Printed

section Legs

/-- `R₁₃` in `(H ⊗ H) ⊗ H`. -/
abbrev leg13 (X : H ⊗[k] H) : (H ⊗[k] H) ⊗[k] H :=
  Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft (S := k)) (AlgHom.id k H) X

/-- `R₂₃` in `(H ⊗ H) ⊗ H`. -/
abbrev leg23 (X : H ⊗[k] H) : (H ⊗[k] H) ⊗[k] H :=
  Algebra.TensorProduct.map Algebra.TensorProduct.includeRight (AlgHom.id k H) X

/-- `R₁₂` in `(H ⊗ H) ⊗ H`. -/
abbrev leg12 (X : H ⊗[k] H) : (H ⊗[k] H) ⊗[k] H := Algebra.TensorProduct.includeLeft (S := k) X

/-- `∑ ε(aᵢ) bᵢ`. -/
def counitL : H ⊗[k] H →ₗ[k] H := TensorProduct.lid k H ∘ₗ LinearMap.rTensor H Coalgebra.counit

/-- `∑ aᵢ ε(bᵢ)`. -/
def counitR : H ⊗[k] H →ₗ[k] H := TensorProduct.rid k H ∘ₗ LinearMap.lTensor H Coalgebra.counit

/-- `counitL (a ⊗ b) = ε(a) b`. -/
@[simp] theorem counitL_tmul (a b : H) :
    counitL (k := k) (a ⊗ₜ b) = Coalgebra.counit (R := k) a • b := by
  simp [counitL]

/-- `counitR (a ⊗ b) = ε(b) a`. -/
@[simp] theorem counitR_tmul (a b : H) :
    counitR (k := k) (a ⊗ₜ b) = Coalgebra.counit (R := k) b • a := by
  simp [counitR]

/-- `(ε ⊗ id) Δ(a) = a`. -/
theorem counitL_comul (a : H) : counitL (k := k) (Coalgebra.comul a) = a := by
  simp [counitL, Coalgebra.rTensor_counit_comul]

/-- `(id ⊗ ε) Δ(a) = a`. -/
theorem counitR_comul (a : H) : counitR (k := k) (Coalgebra.comul a) = a := by
  simp [counitR, Coalgebra.lTensor_counit_comul]

/-- `(x ⊗ y) ⊗ z ↦ ε(x) (y ⊗ z)`. -/
def contr1 : (H ⊗[k] H) ⊗[k] H →ₗ[k] H ⊗[k] H :=
  TensorProduct.lid k (H ⊗[k] H) ∘ₗ LinearMap.rTensor _ Coalgebra.counit ∘ₗ
    (TensorProduct.assoc k H H H).toLinearMap

/-- `contr1 ((x ⊗ y) ⊗ z) = ε(x) (y ⊗ z)`. -/
@[simp] theorem contr1_tmul (x y z : H) :
    contr1 (k := k) ((x ⊗ₜ y) ⊗ₜ z) = Coalgebra.counit (R := k) x • (y ⊗ₜ z) := by
  simp [contr1]

/-- `contr1 (X ⊗ z) = counitL X ⊗ z`. -/
theorem contr1_tmul' (x : H ⊗[k] H) (z : H) : contr1 (x ⊗ₜ[k] z) = counitL x ⊗ₜ z := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [add_tmul, map_add, hx, hy]
  | tmul a b => simp [smul_tmul']

/-- `contr1 (X₁₃ Y₂₃) = (1 ⊗ counitL X) Y`. -/
theorem contr1_leg13_mul_leg23 (X Y : H ⊗[k] H) :
    contr1 (leg13 X * leg23 Y) = (1 ⊗ₜ counitL X) * Y := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, add_mul, hx, hy, tmul_add]
  | tmul a b =>
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, mul_add, hx, hy]
    | tmul c d =>
      simp [Algebra.TensorProduct.tmul_mul_tmul, smul_tmul']

/-- `contr1 ((Δ ⊗ id) X) = X`. -/
theorem contr1_map_comul (X : H ⊗[k] H) :
    contr1 (Algebra.TensorProduct.map (Bialgebra.comulAlgHom k H) (AlgHom.id k H) X) = X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => simp [contr1_tmul', counitL_comul]

/-- `(x ⊗ y) ⊗ z ↦ ε(z) (x ⊗ y)`. -/
def contr3 : (H ⊗[k] H) ⊗[k] H →ₗ[k] H ⊗[k] H :=
  TensorProduct.rid k (H ⊗[k] H) ∘ₗ LinearMap.lTensor _ Coalgebra.counit

/-- `contr3 (X ⊗ z) = ε(z) X`. -/
@[simp] theorem contr3_tmul (x : H ⊗[k] H) (z : H) :
    contr3 (x ⊗ₜ[k] z) = Coalgebra.counit (R := k) z • x := by
  simp [contr3]

/-- `contr3 (X₁₃ Y₁₂) = (counitR X ⊗ 1) Y`. -/
theorem contr3_leg13_mul_leg12 (X Y : H ⊗[k] H) :
    contr3 (leg13 X * leg12 Y) = (counitR X ⊗ₜ 1) * Y := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, add_mul, hx, hy, add_tmul]
  | tmul a b =>
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, mul_add, hx, hy]
    | tmul c d => simp [Algebra.TensorProduct.tmul_mul_tmul, smul_tmul']

/-- `contr3` of `a ⊗ X`, reassociated, is `a ⊗ counitR X`. -/
theorem contr3_assoc_symm_tmul (a : H) (x : H ⊗[k] H) :
    contr3 ((TensorProduct.assoc k H H H).symm (a ⊗ₜ x)) = a ⊗ₜ counitR x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
  | tmul c d => simp [smul_tmul']

/-- `(A ⊗ B) ⊗ C ≃ A ⊗ (B ⊗ C)` for `H`, as in `(id ⊗ Δ) R = R₁₃ R₁₂`. -/
abbrev assocH : (H ⊗[k] H) ⊗[k] H ≃ₐ[k] H ⊗[k] (H ⊗[k] H) :=
  Algebra.TensorProduct.assoc (R := k) (S := k) (T := k) (A := H) (C := H) (D := H)

/-- The linear and the algebra associators are inverse to each other. -/
theorem assoc_assocH_symm (x : H ⊗[k] (H ⊗[k] H)) :
    TensorProduct.assoc k H H H (assocH.symm x) = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a y =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
    | tmul c d => simp

/-- `contr3 ((id ⊗ Δ) X) = X`, after reassociating. -/
theorem contr3_map_comul (X : H ⊗[k] H) :
    contr3 (assocH.symm
      (Algebra.TensorProduct.map (AlgHom.id k H) (Bialgebra.comulAlgHom k H) X)) = X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b =>
    simp only [Algebra.TensorProduct.map_tmul, Bialgebra.comulAlgHom_apply, AlgHom.coe_id, id_eq]
    exact (contr3_assoc_symm_tmul a _).trans (by rw [counitR_comul])

/-- `1 ⊗ e = 1` forces `e = 1`. -/
theorem one_tmul_eq_one {e : H} (h : (1 : H) ⊗ₜ[k] e = 1) : e = 1 := by
  have := congrArg (counitL (k := k)) h
  simpa [Algebra.TensorProduct.one_def] using this

/-- `e ⊗ 1 = 1` forces `e = 1`. -/
theorem tmul_one_eq_one {e : H} (h : e ⊗ₜ[k] (1 : H) = 1) : e = 1 := by
  have := congrArg (counitR (k := k)) h
  simpa [Algebra.TensorProduct.one_def] using this

/-- `(x ⊗ y) ⊗ z ↦ S(x) y ⊗ z`. -/
def contrS : (H ⊗[k] H) ⊗[k] H →ₗ[k] H ⊗[k] H :=
  LinearMap.rTensor H (LinearMap.mul' k H ∘ₗ LinearMap.rTensor H (antipode k))

/-- `contrS (X₁₃ Y₂₃) = (S ⊗ id)(X) Y`. -/
theorem contrS_leg13_mul_leg23 (X Y : H ⊗[k] H) :
    contrS (leg13 X * leg23 Y) = LinearMap.rTensor H (antipode k) X * Y := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, add_mul, hx, hy]
  | tmul a b =>
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, mul_add, hx, hy]
    | tmul c d => simp [contrS, Algebra.TensorProduct.tmul_mul_tmul]

/-- `contrS ((Δ ⊗ id) X) = 1 ⊗ counitL X`. -/
theorem contrS_map_comul (X : H ⊗[k] H) :
    contrS (Algebra.TensorProduct.map (Bialgebra.comulAlgHom k H) (AlgHom.id k H) X) =
      1 ⊗ₜ counitL X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, tmul_add, hy]
  | tmul a b =>
    simp [contrS, HopfAlgebra.mul_antipode_rTensor_comul_apply, Algebra.algebraMap_eq_smul_one,
      smul_tmul']

/-- `(S ⊗ S)(x)`. -/
abbrev mapSS (x : H ⊗[k] H) : H ⊗[k] H := TensorProduct.map (antipode k) (antipode k) x

/-- `S ⊗ S` reverses products in `H ⊗ H`. -/
theorem mapSS_mul (x y : H ⊗[k] H) : mapSS (x * y) = mapSS y * mapSS x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => simp only [add_mul, map_add, hx, hx', mul_add]
  | tmul a b =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [mul_add, map_add, hy, hy', add_mul]
    | tmul c d => simp [Algebra.TensorProduct.tmul_mul_tmul, antipode_mul_antidistrib]

/-- `(x ⊗ y) ⊗ z ↦ S(x) ⊗ y S(z)`. -/
def contrT : (H ⊗[k] H) ⊗[k] H →ₗ[k] H ⊗[k] H :=
  TensorProduct.map (antipode k) (LinearMap.mul' k H ∘ₗ LinearMap.lTensor H (antipode k)) ∘ₗ
    (TensorProduct.assoc k H H H).toLinearMap

/-- `contrT (X₁₃ Y₁₂) = (S ⊗ id)(Y) (S ⊗ S)(X)`. -/
theorem contrT_leg13_mul_leg12 (X Y : H ⊗[k] H) :
    contrT (leg13 X * leg12 Y) = LinearMap.rTensor H (antipode k) Y * mapSS X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, add_mul, hx, hy, mul_add]
  | tmul a b =>
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, mul_add, hx, hy, add_mul]
    | tmul c d =>
      simp [contrT, Algebra.TensorProduct.tmul_mul_tmul, antipode_mul_antidistrib]

/-- `contrT ((id ⊗ Δ) X) = S(counitR X) ⊗ 1`, after reassociating. -/
theorem contrT_map_comul (X : H ⊗[k] H) :
    contrT (assocH.symm
      (Algebra.TensorProduct.map (AlgHom.id k H) (Bialgebra.comulAlgHom k H) X)) =
      antipode k (counitR X) ⊗ₜ 1 := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, add_tmul]
  | tmul a b =>
    simp [contrT, assoc_assocH_symm, HopfAlgebra.mul_antipode_lTensor_comul_apply,
      Algebra.algebraMap_eq_smul_one,
      smul_tmul']

/-- `ε ⊗ id` is multiplicative. -/
theorem counitL_mul (x y : H ⊗[k] H) : counitL (k := k) (x * y) = counitL x * counitL y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => simp only [add_mul, map_add, hx, hx']
  | tmul a b =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [mul_add, map_add, hy, hy']
    | tmul c d =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, counitL_tmul, counitL_tmul, counitL_tmul,
        ← Bialgebra.counitAlgHom_apply, map_mul, Bialgebra.counitAlgHom_apply,
        Bialgebra.counitAlgHom_apply, smul_mul_smul_comm]

/-- `(ε ⊗ id) ∘ τ = id ⊗ ε`. -/
theorem counitL_comm (x : H ⊗[k] H) :
    counitL (k := k) (TensorProduct.comm k H H x) = counitR x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => simp

end Legs

section Calculus

/-- `a ⊗ b ↦ S(b) a`; so `gam R = ∑ S(bᵢ) aᵢ` is Drinfeld's `u`. -/
def gam : H ⊗[k] H →ₗ[k] H :=
  LinearMap.mul' k H ∘ₗ TensorProduct.map (antipode k) LinearMap.id ∘ₗ
    (TensorProduct.comm k H H).toLinearMap

/-- `Γ(a ⊗ b) = S(b) a`. -/
@[simp] theorem gam_tmul (a b : H) : gam (k := k) (a ⊗ₜ b) = antipode k b * a := by simp [gam]

/-- `a ⊗ B ↦ (S ⊗ S)(B) M (a ⊗ 1)`. -/
def psiL (M : H ⊗[k] H) : H ⊗[k] (H ⊗[k] H) →ₗ[k] H ⊗[k] H :=
  TensorProduct.lift (LinearMap.mk₂ k (fun a B => mapSS B * M * (a ⊗ₜ 1))
    (fun a a' B => by simp [add_tmul, mul_add])
    (fun r a B => by simp [← smul_tmul'])
    (fun a B B' => by simp [add_mul])
    (fun r a B => by simp []))

/-- `Ψ_M(a ⊗ B) = (S ⊗ S)(B) M (a ⊗ 1)`. -/
@[simp] theorem psiL_tmul (M : H ⊗[k] H) (a : H) (B : H ⊗[k] H) :
    psiL M (a ⊗ₜ B) = mapSS B * M * (a ⊗ₜ 1) := by simp [psiL]

/-- `a ⊗ B ↦ (S ⊗ S)(B) N (1 ⊗ a)`. -/
def psiR (N : H ⊗[k] H) : H ⊗[k] (H ⊗[k] H) →ₗ[k] H ⊗[k] H :=
  TensorProduct.lift (LinearMap.mk₂ k (fun a B => mapSS B * N * (1 ⊗ₜ a))
    (fun a a' B => by simp [tmul_add, mul_add])
    (fun r a B => by simp [])
    (fun a B B' => by simp [add_mul])
    (fun r a B => by simp []))

/-- `Ψ'_N(a ⊗ B) = (S ⊗ S)(B) N (1 ⊗ a)`. -/
@[simp] theorem psiR_tmul (N : H ⊗[k] H) (a : H) (B : H ⊗[k] H) :
    psiR N (a ⊗ₜ B) = mapSS B * N * (1 ⊗ₜ a) := by simp [psiR]

/-- `c ⊗ d ↦ (S(d) ⊗ 1) N (c ⊗ 1)`. -/
def sand (N : H ⊗[k] H) : H ⊗[k] H →ₗ[k] H ⊗[k] H :=
  TensorProduct.lift (LinearMap.mk₂ k (fun c d => (antipode k d ⊗ₜ 1) * N * (c ⊗ₜ 1))
    (fun c c' d => by simp [add_tmul, mul_add])
    (fun r c d => by simp [← smul_tmul'])
    (fun c d d' => by simp [add_tmul, add_mul])
    (fun r c d => by simp [← smul_tmul']))

/-- `sand N (c ⊗ d) = (S(d) ⊗ 1) N (c ⊗ 1)`. -/
@[simp] theorem sand_tmul (N : H ⊗[k] H) (c d : H) :
    sand N (c ⊗ₜ d) = (antipode k d ⊗ₜ 1) * N * (c ⊗ₜ 1) := by simp [sand]

/-- `c ⊗ d ↦ S(d) n ⊗ c`. -/
def lam (n : H) : H ⊗[k] H →ₗ[k] H ⊗[k] H :=
  TensorProduct.lift (LinearMap.mk₂ k (fun c d => (antipode k d * n) ⊗ₜ c)
    (fun c c' d => by simp [tmul_add])
    (fun r c d => by simp)
    (fun c d d' => by simp [add_mul, add_tmul])
    (fun r c d => by simp [smul_tmul']))

/-- `lam n (c ⊗ d) = S(d) n ⊗ c`. -/
@[simp] theorem lam_tmul (n c d : H) : lam (k := k) n (c ⊗ₜ d) = (antipode k d * n) ⊗ₜ c := by
  simp only [lam, lift.tmul]; rfl

/-- `A ⊗ b ↦ (S ⊗ S)(Δ b) M A`. -/
def omega (M : H ⊗[k] H) : (H ⊗[k] H) ⊗[k] H →ₗ[k] H ⊗[k] H :=
  TensorProduct.lift (LinearMap.mk₂ k (fun A b => mapSS (Coalgebra.comul b) * M * A)
    (fun A A' b => by simp [mul_add])
    (fun r A b => by simp [])
    (fun A b b' => by simp [add_mul])
    (fun r A b => by simp []))

/-- `Ω_M(A ⊗ b) = (S ⊗ S)(Δ b) M A`. -/
@[simp] theorem omega_tmul (M A : H ⊗[k] H) (b : H) :
    omega M (A ⊗ₜ b) = mapSS (Coalgebra.comul b) * M * A := by simp [omega]

/-- `psiL` is additive in its parameter. -/
theorem psiL_add (M M' : H ⊗[k] H) (Z : H ⊗[k] (H ⊗[k] H)) :
    psiL (M + M') Z = psiL M Z + psiL M' Z := by
  induction Z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]; abel
  | tmul a B => simp [mul_add, add_mul]

/-- `psiR` is additive in its parameter. -/
theorem psiR_add (M M' : H ⊗[k] H) (Z : H ⊗[k] (H ⊗[k] H)) :
    psiR (M + M') Z = psiR M Z + psiR M' Z := by
  induction Z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]; abel
  | tmul a B => simp [mul_add, add_mul]

/-- `sand` is additive in its parameter. -/
theorem sand_add (M M' : H ⊗[k] H) (Z : H ⊗[k] H) :
    sand (M + M') Z = sand M Z + sand M' Z := by
  induction Z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]; abel
  | tmul a B => simp [mul_add, add_mul]

/-- The flip `τ` of `H ⊗ H` is multiplicative. -/
theorem comm_mul (x y : H ⊗[k] H) :
    TensorProduct.comm k H H (x * y) = TensorProduct.comm k H H x * TensorProduct.comm k H H y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => simp only [add_mul, map_add, hx, hx']
  | tmul a b =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [mul_add, map_add, hy, hy']
    | tmul c d => simp [Algebra.TensorProduct.tmul_mul_tmul]

/-- The flip `τ` of `H ⊗ H` fixes `1`. -/
theorem comm_one : TensorProduct.comm k H H 1 = 1 := by simp [Algebra.TensorProduct.one_def]

/-- `τ ∘ (S ⊗ S) ∘ τ = S ⊗ S`. -/
theorem comm_mapSS_comm (x : H ⊗[k] H) :
    TensorProduct.comm k H H (mapSS (TensorProduct.comm k H H x)) = mapSS x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => simp

open WithConv in
/-- The antipode is an anti-homomorphism of coalgebras: `Δ ∘ S = τ ∘ (S ⊗ S) ∘ Δ`. The map
`τ ∘ (S ⊗ S) ∘ Δ = ι₂S * ι₁S` is a left convolution inverse of `Δ = ι₁ * ι₂`, and `Δ ∘ S` is a
right one. -/
theorem comul_comp_antipode :
    Coalgebra.comul ∘ₗ antipode k (A := H) = (TensorProduct.comm k H H).toLinearMap ∘ₗ
      TensorProduct.map (antipode k) (antipode k) ∘ₗ Coalgebra.comul := by
  set S := antipode k (A := H)
  let ι₁ : H →ₐ[k] H ⊗[k] H := Algebra.TensorProduct.includeLeft
  let ι₂ : H →ₐ[k] H ⊗[k] H := Algebra.TensorProduct.includeRight
  have hd : toConv (Coalgebra.comul : H →ₗ[k] H ⊗[k] H) =
      toConv ι₁.toLinearMap * toConv ι₂.toLinearMap := by
    have h : LinearMap.mul' k (H ⊗[k] H) ∘ₗ TensorProduct.map ι₁.toLinearMap ι₂.toLinearMap =
        LinearMap.id := by
      ext x y; simp [ι₁, ι₂]
    rw [LinearMap.convMul_def, ofConv_toConv, ofConv_toConv]
    congr 1
    rw [← LinearMap.comp_assoc, h, LinearMap.id_comp]
  have hG : toConv ((TensorProduct.comm k H H).toLinearMap ∘ₗ
      TensorProduct.map S S ∘ₗ Coalgebra.comul) =
      toConv (ι₂.toLinearMap ∘ₗ S) * toConv (ι₁.toLinearMap ∘ₗ S) := by
    have h : LinearMap.mul' k (H ⊗[k] H) ∘ₗ
        TensorProduct.map (ι₂.toLinearMap ∘ₗ S) (ι₁.toLinearMap ∘ₗ S) =
        (TensorProduct.comm k H H).toLinearMap ∘ₗ TensorProduct.map S S := by
      ext x y; simp [ι₁, ι₂]
    rw [LinearMap.convMul_def, ofConv_toConv, ofConv_toConv]
    congr 1
    simp only [← LinearMap.comp_assoc, h]
  have hι : ∀ ι : H →ₐ[k] H ⊗[k] H,
      toConv (ι.toLinearMap ∘ₗ S) * toConv ι.toLinearMap = 1 := by
    intro ι
    apply WithConv.ext
    have := LinearMap.algHom_comp_convMul_distrib ι (toConv S) (toConv LinearMap.id)
    rw [LinearMap.comp_id] at this
    rw [← this, LinearMap.antipode_mul_id]
    ext a
    simp
  have key : toConv ((TensorProduct.comm k H H).toLinearMap ∘ₗ
      TensorProduct.map S S ∘ₗ Coalgebra.comul) * toConv Coalgebra.comul = 1 := by
    rw [hG, hd, mul_assoc, ← mul_assoc (toConv (ι₁.toLinearMap ∘ₗ S)), hι, one_mul, hι]
  exact (toConv_injective (left_inv_eq_right_inv key LinearMap.comul_right_inv)).symm

/-- `Δ ∘ S = (S ⊗ S) ∘ Δᵒᵖ`. -/
theorem comul_antipode (x : H) : Coalgebra.comul (R := k) (antipode k x) =
    mapSS (TensorProduct.comm k H H (Coalgebra.comul x)) := by
  have h := LinearMap.congr_fun (comul_comp_antipode (k := k) (H := H)) x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h
  rw [h]
  induction (Coalgebra.comul (R := k) x) using TensorProduct.induction_on with
  | zero => simp
  | add y z hy hz => simp only [map_add] at hy hz ⊢; rw [hy, hz]
  | tmul a b => simp

/-- `Ω_M(X₁₃ Y₂₃)` in terms of `psiL` and `psiR` of `(id ⊗ Δ) X` and `(id ⊗ Δ) Y`. -/
theorem omega_leg13_mul_leg23 (M X Y : H ⊗[k] H) :
    omega M (leg13 X * leg23 Y) =
      psiR (psiL M (LinearMap.lTensor H (Coalgebra.comul (R := k)) X))
        (LinearMap.lTensor H (Coalgebra.comul (R := k)) Y) := by
  induction Y using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, mul_add, hx, hy]
  | tmul c d =>
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, add_mul, hx, hy, psiR_add]
    | tmul a b =>
      have h1 := Bialgebra.comul_mul (R := k) b d
      simp [Algebra.TensorProduct.tmul_mul_tmul, h1, mapSS_mul, mul_assoc]

/-- `Ψ_{(S ⊗ S) M}` of `X₁₃ Y₁₂` is `sand` of `(id ⊗ S)((S ⊗ id)(M) X)` at `Y`. -/
theorem psiL_assoc_leg13_mul_leg12 (M X Y : H ⊗[k] H) :
    psiL (mapSS M) (TensorProduct.assoc k H H H (leg13 X * leg12 Y)) =
      sand (LinearMap.lTensor H (antipode k) (LinearMap.rTensor H (antipode k) M * X)) Y := by
  induction Y using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, mul_add, hx, hy]
  | tmul c d =>
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, add_mul, hx, hy, mul_add, sand_add]
    | tmul a b =>
      induction M using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, add_mul, hx, hy, psiL_add, sand_add]
      | tmul m n =>
        simp [Algebra.TensorProduct.tmul_mul_tmul, antipode_mul_antidistrib, mul_assoc]

/-- `sand 1 Y = Γ(Y) ⊗ 1`. -/
theorem sand_one (Y : H ⊗[k] H) : sand 1 Y = gam Y ⊗ₜ 1 := by
  induction Y using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, add_tmul]
  | tmul c d => simp [Algebra.TensorProduct.one_def, Algebra.TensorProduct.tmul_mul_tmul]

/-- `id ⊗ Δ` on `H ⊗ H` agrees with the algebra map `id ⊗ Δ` followed by the associators. -/
theorem lTensor_comul_eq (X : H ⊗[k] H) :
    LinearMap.lTensor H (Coalgebra.comul (R := k)) X =
      TensorProduct.assoc k H H H (assocH.symm
        (Algebra.TensorProduct.map (AlgHom.id k H) (Bialgebra.comulAlgHom k H) X)) := by
  rw [assoc_assocH_symm]
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => simp

/-- `Ψ'_{n ⊗ 1}` of `X₁₃ Y₁₂` is `(1 ⊗ Γ(X)) lam n Y`. -/
theorem psiR_assoc_leg13_mul_leg12 (n : H) (X Y : H ⊗[k] H) :
    psiR (n ⊗ₜ 1) (TensorProduct.assoc k H H H (leg13 X * leg12 Y)) =
      (1 ⊗ₜ gam X) * lam n Y := by
  induction Y using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, mul_add, hx, hy]
  | tmul c d =>
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, add_mul, hx, hy, tmul_add]
    | tmul a b => simp [Algebra.TensorProduct.tmul_mul_tmul, mul_assoc]

/-- If `S²(x) u = u x` for all `x`, then `(1 ⊗ u) lam u X = τ((S ⊗ id)((S ⊗ S) X)) (u ⊗ u)`. -/
theorem one_tmul_mul_lam {u : H} (hu : ∀ x, antipode k (antipode k x) * u = u * x)
    (X : H ⊗[k] H) : (1 ⊗ₜ u) * lam u X =
      TensorProduct.comm k H H (LinearMap.rTensor H (antipode k) (mapSS X)) * (u ⊗ₜ u) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, mul_add, hx, hy, add_mul]
  | tmul a b => simp [Algebra.TensorProduct.tmul_mul_tmul, hu]

/-- `Γ(t (y ⊗ z)) = S(z) Γ(t) y`. -/
theorem gam_mul_tmul (t : H ⊗[k] H) (y z : H) :
    gam (t * (y ⊗ₜ z)) = antipode k z * gam t * y := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp [Algebra.TensorProduct.tmul_mul_tmul, antipode_mul_antidistrib, mul_assoc]
  | add x y hx hy => rw [add_mul, map_add, map_add, hx, hy, mul_add, add_mul]

/-- `Γ(τ(w) (a ⊗ b)) = S(b) μ((S ⊗ id) w) a`. -/
theorem gam_comm_mul_tmul (w : H ⊗[k] H) (a b : H) :
    gam (TensorProduct.comm k H H w * (a ⊗ₜ b)) =
      antipode k b * LinearMap.mul' k H ((antipode k).rTensor H w) * a := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul y z =>
    simp [Algebra.TensorProduct.tmul_mul_tmul, antipode_mul_antidistrib, mul_assoc]
  | add x y hx hy => rw [map_add, add_mul, map_add, hx, hy, map_add, map_add, mul_add, add_mul]

/-- `Γ(Δᵒᵖ(x) t) = ε(x) Γ(t)`. -/
theorem gam_comm_comul_mul (x : H) (t : H ⊗[k] H) :
    gam (TensorProduct.comm k H H (Coalgebra.comul x) * t) =
      Coalgebra.counit (R := k) x • gam t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [gam_comm_mul_tmul, HopfAlgebra.mul_antipode_rTensor_comul_apply, gam_tmul,
      Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc]
  | add x y hx hy => rw [mul_add, map_add, map_add, hx, hy, smul_add]

/-- `a ⊗ b ↦ S(b) u a`. -/
def umap (u : H) : H ⊗[k] H →ₗ[k] H :=
  TensorProduct.lift (LinearMap.mk₂ k (fun a b => antipode k b * u * a)
    (fun a a' b => by simp [mul_add]) (fun r a b => by simp)
    (fun a b b' => by simp [add_mul]) (fun r a b => by simp))

/-- `umap u (a ⊗ b) = S(b) u a`. -/
@[simp] theorem umap_tmul (u a b : H) : umap (k := k) u (a ⊗ₜ b) = antipode k b * u * a := by
  simp only [umap, lift.tmul]; rfl

/-- `Γ(R t) = umap (Γ R) t`. -/
theorem gam_mul_eq_umap (R t : H ⊗[k] H) : gam (R * t) = umap (gam R) t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => rw [gam_mul_tmul, umap_tmul]
  | add x y hx hy => rw [mul_add, map_add, map_add, hx, hy]

/-- `(a ⊗ b) ⊗ c ↦ S²(c) S(b) u a`. -/
def wmap (u : H) : (H ⊗[k] H) ⊗[k] H →ₗ[k] H :=
  TensorProduct.lift (LinearMap.mk₂ k (fun A c => antipode k (antipode k c) * umap u A)
    (fun A A' c => by simp [mul_add]) (fun r A c => by simp)
    (fun A c c' => by simp [add_mul]) (fun r A c => by simp))

/-- `wmap u (A ⊗ c) = S²(c) umap u A`. -/
@[simp] theorem wmap_tmul (u : H) (A : H ⊗[k] H) (c : H) :
    wmap (k := k) u (A ⊗ₜ c) = antipode k (antipode k c) * umap u A := by
  simp only [wmap, lift.tmul]; rfl

/-- `wmap u` of `a ⊗ Z`, reassociated, is `S(μ((id ⊗ S) Z)) u a`. -/
theorem wmap_assoc_symm_tmul (u a : H) (Z : H ⊗[k] H) :
    wmap u ((TensorProduct.assoc k H H H).symm (a ⊗ₜ Z)) =
      antipode k (LinearMap.mul' k H (LinearMap.lTensor H (antipode k) Z)) * u * a := by
  induction Z using TensorProduct.induction_on with
  | zero => simp
  | tmul b c => simp [antipode_mul_antidistrib, mul_assoc]
  | add x y hx hy => simp only [tmul_add, map_add, hx, hy, add_mul]

/-- `wmap u` of `(id ⊗ Δ) Y`, reassociated, is `u counitR(Y)`. -/
theorem wmap_assoc_symm_lTensor_comul (u : H) (Y : H ⊗[k] H) :
    wmap u ((TensorProduct.assoc k H H H).symm
      (LinearMap.lTensor H (Coalgebra.comul (R := k)) Y)) = u * counitR Y := by
  induction Y using TensorProduct.induction_on with
  | zero => simp
  | tmul a c =>
    rw [LinearMap.lTensor_tmul, wmap_assoc_symm_tmul, HopfAlgebra.mul_antipode_lTensor_comul_apply,
      Algebra.algebraMap_eq_smul_one, map_smul, antipode_one, counitR_tmul]
    simp
  | add x y hx hy => simp only [map_add, hx, hy, mul_add]

/-- If `Δ(v) X = v ⊗ v` for a unit `v`, then `Δ(v⁻¹) = X (v⁻¹ ⊗ v⁻¹)`. -/
theorem comul_units_inv (X : H ⊗[k] H) (V : Hˣ)
    (hv : Coalgebra.comul (R := k) (V : H) * X = (V : H) ⊗ₜ (V : H)) :
    Coalgebra.comul (R := k) (↑V⁻¹ : H) = X * ((↑V⁻¹ : H) ⊗ₜ (↑V⁻¹ : H)) := by
  have h1 : Coalgebra.comul (R := k) (↑V⁻¹ : H) * Coalgebra.comul (R := k) (V : H) = 1 := by
    rw [← Bialgebra.comul_mul, V.inv_mul, Bialgebra.comul_one]
  calc Coalgebra.comul (R := k) (↑V⁻¹ : H)
      = Coalgebra.comul (R := k) (↑V⁻¹ : H) * (((V : H) ⊗ₜ (V : H)) *
          ((↑V⁻¹ : H) ⊗ₜ (↑V⁻¹ : H))) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, V.mul_inv, ← Algebra.TensorProduct.one_def,
          mul_one]
    _ = X * ((↑V⁻¹ : H) ⊗ₜ (↑V⁻¹ : H)) := by
        rw [← hv, ← mul_assoc, ← mul_assoc, h1, one_mul]

/-- `ε(Γ X) = ε((ε ⊗ id) X)`: the counit of `∑ S(bᵢ) aᵢ` is `∑ ε(aᵢ) ε(bᵢ)`. -/
theorem counit_gam (X : H ⊗[k] H) :
    Coalgebra.counit (R := k) (gam X) = Coalgebra.counit (R := k) (counitL X) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b =>
    rw [gam_tmul, counitL_tmul, ← Bialgebra.counitAlgHom_apply, map_mul,
      Bialgebra.counitAlgHom_apply, Bialgebra.counitAlgHom_apply, counit_antipode,
      LinearMap.map_smul, smul_eq_mul, mul_comm]

end Calculus

section Drinfeld

variable {R : H ⊗[k] H}

/-- `(ε ⊗ id)(R) = 1` for a quasitriangular `R`. -/
theorem counitL_eq_one (hR : IsQuasitriangular R) : counitL R = 1 := by
  have h := congrArg contr1 hR.comul_left
  rw [contr1_map_comul, contr1_leg13_mul_leg23] at h
  apply one_tmul_eq_one (k := k)
  exact hR.isUnit.mul_right_cancel (by rw [one_mul]; exact h.symm)

/-- `(id ⊗ ε)(R) = 1` for a quasitriangular `R`. -/
theorem counitR_eq_one (hR : IsQuasitriangular R) : counitR R = 1 := by
  have h := congrArg contr3 hR.comul_right
  rw [contr3_map_comul, contr3_leg13_mul_leg12] at h
  apply tmul_one_eq_one (k := k)
  exact hR.isUnit.mul_right_cancel (by rw [one_mul]; exact h.symm)

/-- `(S ⊗ id)(R) R = 1` for a quasitriangular `R`.
See more: egno-tensor-categories, Proposition 8.9.5(i). -/
theorem rTensor_antipode_mul_self (hR : IsQuasitriangular R) :
    LinearMap.rTensor H (antipode k) R * R = 1 := by
  have h := congrArg contrS hR.comul_left
  rw [contrS_map_comul, contrS_leg13_mul_leg23, counitL_eq_one hR] at h
  exact h.symm

/-- `R (S ⊗ id)(R) = 1` for a quasitriangular `R`. -/
theorem mul_rTensor_antipode (hR : IsQuasitriangular R) :
    R * LinearMap.rTensor H (antipode k) R = 1 := by
  obtain ⟨U, hU⟩ := hR.isUnit
  have h := rTensor_antipode_mul_self hR
  have h2 : LinearMap.rTensor H (antipode k) R = ↑U⁻¹ := by
    rw [← mul_one (LinearMap.rTensor H (antipode k) R), ← U.mul_inv, ← mul_assoc, hU, h,
      one_mul]
  rw [h2, ← hU, U.mul_inv]

/-- `(S ⊗ S)(R) = R` for a quasitriangular `R`. -/
theorem mapSS_eq (hR : IsQuasitriangular R) : mapSS R = R := by
  have h := congrArg contrT hR.comul_right
  rw [contrT_map_comul, contrT_leg13_mul_leg12, counitR_eq_one hR, antipode_one] at h
  have h2 := congrArg (R * ·) h
  simp only [← mul_assoc, mul_rTensor_antipode hR, one_mul, ← Algebra.TensorProduct.one_def,
    mul_one] at h2
  exact h2.symm

/-- `Γ(R) = ∑ S(bᵢ) aᵢ` is the module's Drinfeld element. -/
theorem gam_eq (X : H ⊗[k] H) : gam X = drinfeldElement X := rfl

/-- `R Δ(Γ X) = Ω_R((Δ ⊗ id) X)`, from `Δ ∘ S = (S ⊗ S) ∘ Δᵒᵖ` and `Δᵒᵖ(h) R = R Δ(h)`. -/
theorem mul_comul_gam (hR : IsQuasitriangular R) (X : H ⊗[k] H) :
    R * Coalgebra.comul (R := k) (gam X) =
      omega R (Algebra.TensorProduct.map (Bialgebra.comulAlgHom k H) (AlgHom.id k H) X) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, mul_add, hx, hy]
  | tmul a b =>
    have h1 := Bialgebra.comul_mul (R := k) (antipode k b) a
    have h2 := hR.comul_op (antipode k b)
    rw [comul_antipode, comm_mapSS_comm] at h2
    rw [gam_tmul, h1, ← mul_assoc, comul_antipode, ← h2]
    simp

/-- `(id ⊗ Δ) R = R₁₃ R₁₂`, read in `H ⊗ (H ⊗ H)`. -/
theorem lTensor_comul_R (hR : IsQuasitriangular R) :
    LinearMap.lTensor H (Coalgebra.comul (R := k)) R =
      TensorProduct.assoc k H H H (leg13 R * leg12 R) := by
  rw [lTensor_comul_eq, hR.comul_right]

/-- `Ψ_R((id ⊗ Δ) R) = u ⊗ 1`. -/
theorem psiL_comul_R (hR : IsQuasitriangular R) :
    psiL R (LinearMap.lTensor H (Coalgebra.comul (R := k)) R) = drinfeldElement R ⊗ₜ 1 := by
  have h := psiL_assoc_leg13_mul_leg12 R R R
  rw [mapSS_eq hR] at h
  rw [lTensor_comul_R hR, h, rTensor_antipode_mul_self hR, Algebra.TensorProduct.one_def,
    LinearMap.lTensor_tmul, antipode_one, ← Algebra.TensorProduct.one_def, sand_one, gam_eq]

/-- Drinfeld: `R₂₁ R Δ(u) = u ⊗ u`, given `S²(x) u = u x`. -/
theorem comm_mul_mul_comul (hR : IsQuasitriangular R)
    (hu : ∀ x, antipode k (antipode k x) * drinfeldElement R = drinfeldElement R * x) :
    TensorProduct.comm k H H R * (R * Coalgebra.comul (drinfeldElement R)) =
      drinfeldElement R ⊗ₜ drinfeldElement R := by
  rw [← gam_eq, mul_comul_gam hR, hR.comul_left, omega_leg13_mul_leg23, psiL_comul_R hR,
    lTensor_comul_R hR, psiR_assoc_leg13_mul_leg12, gam_eq, one_tmul_mul_lam hu, mapSS_eq hR,
    ← mul_assoc, ← comm_mul, mul_rTensor_antipode hR, comm_one, one_mul]

/-- `R₂₁ R` commutes with `Δ(x)`. -/
theorem comul_mul_comm_mul (hR : IsQuasitriangular R) (x : H) :
    Coalgebra.comul (R := k) x * (TensorProduct.comm k H H R * R) =
      TensorProduct.comm k H H R * R * Coalgebra.comul x := by
  have h := congrArg (TensorProduct.comm k H H) (hR.comul_op x)
  rw [comm_mul, comm_mul, TensorProduct.comm_comm] at h
  rw [← mul_assoc, h, mul_assoc, hR.comul_op x, ← mul_assoc]

/-- `∑ S(y₂) u y₁ = ε(y) u`. -/
theorem umap_comul (hR : IsQuasitriangular R) (y : H) :
    umap (gam R) (Coalgebra.comul (R := k) y) = Coalgebra.counit (R := k) y • gam R := by
  rw [← gam_mul_eq_umap, ← hR.comul_op, gam_comm_comul_mul]

/-- The contraction `wmap u` of `(Δ ⊗ id) Y` is `S²((ε ⊗ id) Y) u`. -/
theorem wmap_rTensor_comul (hR : IsQuasitriangular R) (Y : H ⊗[k] H) :
    wmap (gam R) (LinearMap.rTensor H (Coalgebra.comul (R := k)) Y) =
      antipode k (antipode k (counitL Y)) * gam R := by
  induction Y using TensorProduct.induction_on with
  | zero => simp
  | tmul a c => simp [umap_comul hR]
  | add x y hx hy => simp only [map_add, hx, hy, add_mul]

/-- `S²(x) u = u x` for the Drinfeld element `u`.
See more: egno-tensor-categories, Proposition 8.9.5(iv). -/
theorem antipode_antipode_mul_drinfeldElement (hR : IsQuasitriangular R) (x : H) :
    antipode k (antipode k x) * drinfeldElement R = drinfeldElement R * x := by
  have h := wmap_rTensor_comul hR (Coalgebra.comul x)
  rw [← Coalgebra.coassoc_symm_apply, wmap_assoc_symm_lTensor_comul, counitL_comul,
    counitR_comul] at h
  rw [← gam_eq, h]

/-- Drinfeld: `Δ(u) R₂₁ R = u ⊗ u`.
See more: egno-tensor-categories, Proposition 8.9.5(v). -/
theorem comul_drinfeldElement_mul (hR : IsQuasitriangular R) :
    Coalgebra.comul (R := k) (drinfeldElement R) * (TensorProduct.comm k H H R * R) =
      drinfeldElement R ⊗ₜ drinfeldElement R := by
  rw [comul_mul_comm_mul hR, mul_assoc,
    comm_mul_mul_comul hR (antipode_antipode_mul_drinfeldElement hR)]

/-- `ε(u) = 1` for the Drinfeld element `u`. -/
theorem counit_drinfeldElement (hR : IsQuasitriangular R) :
    Coalgebra.counit (R := k) (drinfeldElement R) = 1 := by
  rw [← gam_eq, counit_gam, counitL_eq_one hR, Bialgebra.counit_one]

end Drinfeld

section Ribbon

variable {R : H ⊗[k] H} {v : H}

/-- A ribbon element has counit `1`: `ε(v) = 1`, as Müger and Habiro–Le print it.
See more: muger-subfactors-categories-ii, §A, p. 55, prose.
See more: habiro-le-unified-simple-lie, §2.2, prose. -/
theorem counit_eq_one_of_isRibbon (h : IsRibbon R v) : Coalgebra.counit (R := k) v = 1 := by
  have hR := h.isQuasitriangular
  have h1 := congrArg (counitL (k := k)) h.comul_mul
  rw [counitL_mul, counitL_mul, counitL_comul, counitL_comm, counitR_eq_one hR,
    counitL_eq_one hR, mul_one, mul_one, counitL_tmul] at h1
  obtain ⟨V, rfl⟩ := h.isUnit
  have h2 : algebraMap k H (Coalgebra.counit (R := k) (V : H)) = 1 := by
    have h3 := congrArg (· * (↑V⁻¹ : H)) h1
    simp only [V.mul_inv, smul_mul_assoc] at h3
    rw [Algebra.algebraMap_eq_smul_one, ← h3]
  have h4 := congrArg (Bialgebra.counitAlgHom k H) h2
  rwa [AlgHom.commutes, map_one, Algebra.algebraMap_self, RingHom.id_apply] at h4

/-- For a ribbon element `v = V` and Drinfeld's `u`, the element `κ = u v⁻¹` is group-like:
`Δ(κ) = κ ⊗ κ`. -/
theorem comul_drinfeldElement_mul_inv (V : Hˣ) (h : IsRibbon R (V : H)) :
    Coalgebra.comul (R := k) (drinfeldElement R * ↑V⁻¹) =
      (drinfeldElement R * ↑V⁻¹) ⊗ₜ (drinfeldElement R * ↑V⁻¹) := by
  rw [Bialgebra.comul_mul, comul_units_inv _ V h.comul_mul, ← mul_assoc,
    comul_drinfeldElement_mul h.isQuasitriangular, Algebra.TensorProduct.tmul_mul_tmul]

/-- For a ribbon element `v = V`, `κ = u v⁻¹` has counit `1`. -/
theorem counit_drinfeldElement_mul_inv (V : Hˣ) (h : IsRibbon R (V : H)) :
    Coalgebra.counit (R := k) (drinfeldElement R * ↑V⁻¹) = 1 := by
  have hv := counit_eq_one_of_isRibbon h
  have h1 : Coalgebra.counit (R := k) (↑V⁻¹ : H) = 1 := by
    have h2 := congrArg (Bialgebra.counitAlgHom k H) V.inv_mul
    rw [map_mul, map_one, Bialgebra.counitAlgHom_apply, Bialgebra.counitAlgHom_apply, hv,
      mul_one] at h2
    exact h2
  rw [← Bialgebra.counitAlgHom_apply, map_mul, Bialgebra.counitAlgHom_apply,
    Bialgebra.counitAlgHom_apply, counit_drinfeldElement h.isQuasitriangular, h1, one_mul]

/-- For a ribbon element `v = V`, `κ = u v⁻¹` implements the square of the antipode:
`κ a = S²(a) κ`. -/
theorem drinfeldElement_mul_inv_mul (V : Hˣ) (h : IsRibbon R (V : H)) (a : H) :
    drinfeldElement R * ↑V⁻¹ * a = antipode k (antipode k a) * (drinfeldElement R * ↑V⁻¹) := by
  have hc : Commute (↑V⁻¹ : H) a := (h.commute a).units_inv_left
  rw [mul_assoc, hc.eq, ← mul_assoc, ← antipode_antipode_mul_drinfeldElement h.isQuasitriangular,
    mul_assoc]

/-- `v² = u S(u)` for every ribbon element `v` and Drinfeld's `u = ∑ S(bᵢ) aᵢ`: `κ = u v⁻¹` is
group-like with `ε(κ) = 1`, so `κ S(κ) = 1`, and `u S(u) = κ v S(v) S(κ) = v² κ S(κ)`.
See more: muger-subfactors-categories-ii, §A, p. 55, prose.
See more: habiro-le-unified-simple-lie, §2.2, prose. -/
theorem mul_self_eq_drinfeldElement_mul_antipode (h : IsRibbon R v) :
    v * v = drinfeldElement R * antipode k (drinfeldElement R) := by
  obtain ⟨V, rfl⟩ := h.isUnit
  have hGS : drinfeldElement R * ↑V⁻¹ * antipode k (drinfeldElement R * ↑V⁻¹) = 1 := by
    have h1 := HopfAlgebra.mul_antipode_lTensor_comul_apply (R := k) (drinfeldElement R * ↑V⁻¹)
    rw [comul_drinfeldElement_mul_inv V h, LinearMap.lTensor_tmul, LinearMap.mul'_apply] at h1
    rw [h1, counit_drinfeldElement_mul_inv V h, map_one]
  have hc := (h.commute (drinfeldElement R * ↑V⁻¹)).eq
  calc (V : H) * V = V * V * (drinfeldElement R * ↑V⁻¹ *
        antipode k (drinfeldElement R * ↑V⁻¹)) := by rw [hGS, mul_one]
    _ = V * (V * (drinfeldElement R * ↑V⁻¹)) * antipode k (drinfeldElement R * ↑V⁻¹) := by
        simp only [mul_assoc]
    _ = drinfeldElement R * ↑V⁻¹ * V * (V * antipode k (drinfeldElement R * ↑V⁻¹)) := by
        rw [hc, ← mul_assoc, hc]; simp only [mul_assoc]
    _ = drinfeldElement R * ↑V⁻¹ * V * (antipode k (V : H) *
          antipode k (drinfeldElement R * ↑V⁻¹)) := by rw [h.antipode_eq]
    _ = drinfeldElement R * antipode k (drinfeldElement R) := by
        rw [← antipode_mul_antidistrib, mul_assoc (drinfeldElement R) (↑V⁻¹ : H), V.inv_mul,
          mul_one]

end Ribbon

section Lyubashenko

variable {R : H ⊗[k] H}

/-- `S ⊗ S` commutes with the flip. -/
theorem mapSS_comm (x : H ⊗[k] H) :
    mapSS (TensorProduct.comm k H H x) = TensorProduct.comm k H H (mapSS x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => simp

/-- A group-like `κ` (`Δ(κ) = κ ⊗ κ`, `ε(κ) = 1`) has `κ S(κ) = 1` and `S(κ) κ = 1`. -/
theorem mul_antipode_of_grouplike {κ : H} (hΔ : Coalgebra.comul (R := k) κ = κ ⊗ₜ[k] κ)
    (hε : Coalgebra.counit (R := k) κ = 1) :
    κ * antipode k κ = 1 ∧ antipode k κ * κ = 1 := by
  constructor
  · have h1 := HopfAlgebra.mul_antipode_lTensor_comul_apply (R := k) κ
    rwa [hΔ, LinearMap.lTensor_tmul, LinearMap.mul'_apply, hε, map_one] at h1
  · have h1 := HopfAlgebra.mul_antipode_rTensor_comul_apply (R := k) κ
    rwa [hΔ, LinearMap.rTensor_tmul, LinearMap.mul'_apply, hε, map_one] at h1

/-- A group-like `κ` has inverse `S(κ)`. -/
theorem inverse_eq_antipode_of_grouplike {κ : H}
    (hΔ : Coalgebra.comul (R := k) κ = κ ⊗ₜ[k] κ) (hε : Coalgebra.counit (R := k) κ = 1) :
    Ring.inverse κ = antipode k κ :=
  Ring.inverse_unit ⟨κ, antipode k κ, (mul_antipode_of_grouplike hΔ hε).1,
    (mul_antipode_of_grouplike hΔ hε).2⟩

/-- Lyubashenko's ribbon structure in the form given in the source: `R` is quasitriangular and
`κ` is a grouplike element with `κ² = g` and `κ a κ⁻¹ = γ²(a)` for all `a`. Here γ is the
antipode, a grouplike element is one with `Δ(κ) = κ ⊗ κ` and `ε(κ) = 1`, and g is Drinfeld's
element of his Theorem 3.1.1, built from `u₁`, so `u₁` is the module's `drinfeldElement R` and
`g = u₁ S(u₁)⁻¹`; the inverses are read as `Ring.inverse`.
See more: lyubashenko-invariants-mcg, Definition 3.2.1. -/
def LyubashenkoRibbon (R : H ⊗[k] H) (κ : H) : Prop :=
  IsQuasitriangular R ∧ Coalgebra.comul κ = κ ⊗ₜ[k] κ ∧ Coalgebra.counit (R := k) κ = 1 ∧
    κ * κ = drinfeldElement R * Ring.inverse (antipode k (drinfeldElement R)) ∧
    ∀ a : H, κ * a * Ring.inverse κ = antipode k (antipode k a)

/-- From a ribbon element `v` to Lyubashenko's datum: `κ = u v⁻¹` makes `(H, R, κ)` a ribbon
Hopf algebra in the sense of Lyubashenko's Definition 3.2.1.
See more: lyubashenko-invariants-mcg, Remark 3.2.1. -/
theorem lyubashenkoRibbon_of_isRibbon (V : Hˣ) (h : IsRibbon R (V : H)) :
    LyubashenkoRibbon R (drinfeldElement R * ↑V⁻¹) := by
  have hR := h.isQuasitriangular
  have hΔ := comul_drinfeldElement_mul_inv V h
  have hε := counit_drinfeldElement_mul_inv V h
  have hconj := drinfeldElement_mul_inv_mul V h
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = drinfeldElement R * ↑V⁻¹ := ⟨_, rfl⟩
  rw [← hκ] at hΔ hε hconj ⊢
  have hk := mul_antipode_of_grouplike hΔ hε
  have hinv := inverse_eq_antipode_of_grouplike hΔ hε
  have hu : drinfeldElement R = κ * V := by rw [hκ, mul_assoc, V.inv_mul, mul_one]
  have hSu : antipode k (drinfeldElement R) = V * antipode k κ := by
    rw [hu, antipode_mul_antidistrib, h.antipode_eq]
  have hSuinv : Ring.inverse (antipode k (drinfeldElement R)) = κ * ↑V⁻¹ := by
    rw [hSu]
    exact Ring.inverse_unit ⟨V * antipode k κ, κ * ↑V⁻¹,
      by rw [mul_assoc, ← mul_assoc (antipode k κ), hk.2, one_mul, V.mul_inv],
      by rw [mul_assoc, ← mul_assoc (↑V⁻¹ : H), V.inv_mul, one_mul, hk.1]⟩
  refine ⟨hR, hΔ, hε, ?_, fun a => ?_⟩
  · have e : κ * (V : H) * (κ * ↑V⁻¹) = κ * κ := by
      rw [mul_assoc, ← mul_assoc (V : H), (h.commute κ).eq, mul_assoc, V.mul_inv, mul_one]
    rw [hSuinv, hu, e]
  · rw [hinv, hconj a, mul_assoc, hk.1, mul_one]

/-- From Lyubashenko's datum to a ribbon element: `v = u κ⁻¹` is a ribbon element. -/
theorem isRibbon_of_lyubashenkoRibbon {κ : H} (h : LyubashenkoRibbon R κ) :
    IsRibbon R (drinfeldElement R * Ring.inverse κ) := by
  obtain ⟨hR, hΔ, hε, hg, hc⟩ := h
  have hk := mul_antipode_of_grouplike hΔ hε
  rw [inverse_eq_antipode_of_grouplike hΔ hε] at hc ⊢
  by_cases hS : IsUnit (antipode k (drinfeldElement R))
  swap
  · rw [Ring.inverse_non_unit _ hS, mul_zero] at hg
    have h1 : antipode k κ * antipode k κ * (κ * κ) = 1 := by
      rw [mul_assoc, ← mul_assoc (antipode k κ) κ κ, hk.2, one_mul, hk.2]
    rw [hg, mul_zero] at h1
    have := subsingleton_of_zero_eq_one h1
    have hT : ∀ X : H ⊗[k] H, X = 0 := fun X => by
      rw [← mul_one X, Algebra.TensorProduct.one_def, Subsingleton.elim (1 : H) 0, zero_tmul,
        mul_zero]
    exact .of_antipode_eq hR (isUnit_of_subsingleton _) (fun _ => Subsingleton.elim _ _)
      ((hT _).trans (hT _).symm) (Subsingleton.elim _ _)
  have hu : drinfeldElement R = κ * κ * antipode k (drinfeldElement R) := by
    rw [hg, Ring.inverse_mul_cancel_right _ _ hS]
  have hK : IsUnit κ := ⟨⟨κ, antipode k κ, hk.1, hk.2⟩, rfl⟩
  have huU : IsUnit (drinfeldElement R) := by
    rw [hu]; exact (hK.mul hK).mul hS
  have hS2u : antipode k (antipode k (drinfeldElement R)) = drinfeldElement R :=
    huU.mul_right_cancel (antipode_antipode_mul_drinfeldElement hR (drinfeldElement R))
  have hS2κ : antipode k (antipode k κ) = κ := by
    rw [← hc κ, mul_assoc, hk.1, mul_one]
  have hcentral : ∀ x : H, drinfeldElement R * antipode k κ * x =
      x * (drinfeldElement R * antipode k κ) := by
    intro x
    have h1 := antipode_antipode_mul_drinfeldElement hR (antipode k κ * x * κ)
    rw [← hc (antipode k κ * x * κ)] at h1
    have e : κ * (antipode k κ * x * κ) * antipode k κ = x := by
      simp only [← mul_assoc, hk.1, one_mul]
      rw [mul_assoc, hk.1, mul_one]
    rw [e] at h1
    calc drinfeldElement R * antipode k κ * x =
        drinfeldElement R * (antipode k κ * x * κ) * antipode k κ := by
          simp only [mul_assoc, hk.1, mul_one]
      _ = x * drinfeldElement R * antipode k κ := by rw [h1]
      _ = x * (drinfeldElement R * antipode k κ) := mul_assoc _ _ _
  have hΔS : Coalgebra.comul (R := k) (antipode k κ) = antipode k κ ⊗ₜ antipode k κ := by
    rw [comul_antipode, hΔ, TensorProduct.comm_tmul]
    simp only [mapSS, TensorProduct.map_tmul]
  have hconjT : ∀ X : H ⊗[k] H,
      (κ ⊗ₜ[k] κ) * X * (antipode k κ ⊗ₜ antipode k κ) = mapSS (mapSS X) := by
    intro X
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy =>
      rw [mul_add, add_mul, hx, hy]
      simp only [mapSS, map_add]
    | tmul a b => simp [Algebra.TensorProduct.tmul_mul_tmul, hc]
  have hX : mapSS (mapSS (TensorProduct.comm k H H R * R)) = TensorProduct.comm k H H R * R := by
    simp only [mapSS_mul, mapSS_comm, mapSS_eq hR]
  have hcomm : (antipode k κ ⊗ₜ antipode k κ) * (TensorProduct.comm k H H R * R) =
      (TensorProduct.comm k H H R * R) * (antipode k κ ⊗ₜ[k] antipode k κ) := by
    calc (antipode k κ ⊗ₜ antipode k κ) * (TensorProduct.comm k H H R * R) =
        (antipode k κ ⊗ₜ antipode k κ) * ((κ ⊗ₜ[k] κ) * (TensorProduct.comm k H H R * R) *
          (antipode k κ ⊗ₜ antipode k κ)) := by rw [hconjT, hX]
      _ = (TensorProduct.comm k H H R * R) * (antipode k κ ⊗ₜ[k] antipode k κ) := by
        simp only [← mul_assoc]
        rw [Algebra.TensorProduct.tmul_mul_tmul, hk.2, ← Algebra.TensorProduct.one_def, one_mul]
  refine .of_antipode_eq hR (huU.mul ⟨⟨antipode k κ, κ, hk.2, hk.1⟩, rfl⟩) hcentral ?_ ?_
  · rw [Bialgebra.comul_mul, hΔS, mul_assoc, hcomm, ← mul_assoc, comul_drinfeldElement_mul hR,
      Algebra.TensorProduct.tmul_mul_tmul]
  · have hS3 : antipode k (antipode k (antipode k (drinfeldElement R))) =
        antipode k (drinfeldElement R) := by rw [hS2u]
    rw [antipode_mul_antidistrib, hS2κ]
    calc κ * antipode k (drinfeldElement R) =
        κ * (κ * antipode k (drinfeldElement R) * antipode k κ) := by rw [hc, hS3]
      _ = κ * κ * antipode k (drinfeldElement R) * antipode k κ := by simp only [mul_assoc]
      _ = drinfeldElement R * antipode k κ := by rw [← hu]

/-- Lyubashenko's twist `ν` is the inverse of the ribbon element: for `κ = u v⁻¹` his
`ν⁻¹ = γ(R″) R′ κ⁻¹ = u κ⁻¹` is `v`, as his Remark 3.2.1 says. Concretely,
`u (u v⁻¹)⁻¹ = v` for a ribbon element `v`.
See more: lyubashenko-invariants-mcg, Remark 3.2.1. -/
theorem drinfeldElement_mul_inverse_kappa (V : Hˣ) (h : IsRibbon R (V : H)) :
    drinfeldElement R * Ring.inverse (drinfeldElement R * ↑V⁻¹) = V := by
  have hΔ := comul_drinfeldElement_mul_inv V h
  have hε := counit_drinfeldElement_mul_inv V h
  have hk := mul_antipode_of_grouplike hΔ hε
  rw [inverse_eq_antipode_of_grouplike hΔ hε]
  calc drinfeldElement R * antipode k (drinfeldElement R * ↑V⁻¹) =
      drinfeldElement R * ↑V⁻¹ * V * antipode k (drinfeldElement R * ↑V⁻¹) := by
        rw [mul_assoc (drinfeldElement R) (↑V⁻¹ : H) (V : H), V.inv_mul, mul_one]
    _ = V * (drinfeldElement R * ↑V⁻¹) * antipode k (drinfeldElement R * ↑V⁻¹) := by
        rw [(h.commute _).eq]
    _ = V := by rw [mul_assoc, hk.1, mul_one]

end Lyubashenko

end QuasitriangularAgreement

end HopfAlgebra
