import Canon.AlgebraicGeometry.DModule.Holonomic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Topology.Algebra.Order.Floor

noncomputable section

open Polynomial CategoryTheory

namespace RT.Witnesses.AlgebraicGeometry.DModule.Holonomic

/-- `∂ = d/dx` on `ℂ[x]`. -/
abbrev dEnd : Module.End ℂ ℂ[X] := (derivative : ℂ[X] →ₗ[ℂ] ℂ[X])

/-- Multiplication by `f` on `ℂ[x]`. -/
abbrev mEnd (f : ℂ[X]) : Module.End ℂ ℂ[X] := LinearMap.mulLeft ℂ f

/-- `c ↦ Σ cᵢ ∂ⁱ`. -/
def opOf : (ℕ →₀ ℂ[X]) →ₗ[ℂ] Module.End ℂ ℂ[X] :=
  Finsupp.lsum ℂ fun i => LinearMap.mulRight ℂ (dEnd ^ i) ∘ₗ (Algebra.lmul ℂ ℂ[X]).toLinearMap

theorem opOf_single (i : ℕ) (f : ℂ[X]) : opOf (Finsupp.single i f) = mEnd f * dEnd ^ i := by
  simp [opOf]; rfl

theorem mEnd_mem (f : ℂ[X]) : mEnd f ∈ Algebra.diffOp ℂ ℂ[X] :=
  Submodule.mem_iSup_of_mem 1 <| (Algebra.mem_diffOpOrderLT_succ _ _ _).2 fun b => by
    rw [Algebra.diffOpOrderLT_zero, Submodule.mem_bot]
    refine LinearMap.ext fun x => ?_
    simp [Algebra.diffOpCommutator]; ring

theorem dEnd_mem : dEnd ∈ Algebra.diffOp ℂ ℂ[X] :=
  Submodule.mem_iSup_of_mem 2 <| (Algebra.mem_diffOpOrderLT_succ _ 1 _).2 fun b =>
    (Algebra.mem_diffOpOrderLT_succ _ 0 _).2 fun c => by
      rw [Algebra.diffOpOrderLT_zero, Submodule.mem_bot]
      refine LinearMap.ext fun x => ?_
      simp [Algebra.diffOpCommutator, derivative_mul]; ring

theorem opOf_mem (c : ℕ →₀ ℂ[X]) : opOf c ∈ Algebra.diffOp ℂ ℂ[X] := by
  induction c using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact zero_mem _
  | add c d hc hd => rw [map_add]; exact add_mem hc hd
  | single i f => rw [opOf_single]; exact mul_mem (mEnd_mem f) (pow_mem dEnd_mem i)

/-- `[f ∂^{i+1}, x] = (i + 1) f ∂ⁱ`. -/
theorem commutator_X_single (i : ℕ) (f : ℂ[X]) :
    Algebra.diffOpCommutator (AlgHom.id ℂ ℂ[X]) (opOf (Finsupp.single (i + 1) f)) X =
      opOf (Finsupp.single i (((i : ℂ) + 1) • f)) := by
  refine LinearMap.ext fun p => ?_
  simp only [opOf_single, Algebra.diffOpCommutator, LinearMap.sub_apply, LinearMap.comp_apply,
    Module.End.mul_apply, LinearMap.mulLeft_apply, Module.End.pow_apply, AlgHom.coe_id, id_eq]
  rw [mul_comm X p, iterate_derivative_mul_X, Nat.add_sub_cancel, nsmul_eq_mul,
    smul_eq_C_mul]
  simp only [Nat.cast_add, Nat.cast_one, map_add, map_natCast, map_one]
  ring

theorem exists_commutator_eq (b : ℕ →₀ ℂ[X]) :
    ∃ c, Algebra.diffOpCommutator (AlgHom.id ℂ ℂ[X]) (opOf c) X = opOf b := by
  induction b using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp [Algebra.diffOpCommutator]⟩
  | add b₁ b₂ h₁ h₂ =>
    obtain ⟨c₁, hc₁⟩ := h₁
    obtain ⟨c₂, hc₂⟩ := h₂
    refine ⟨c₁ + c₂, ?_⟩
    rw [map_add, map_add, ← hc₁, ← hc₂]
    simp only [Algebra.diffOpCommutator, LinearMap.add_comp, LinearMap.comp_add]
    abel
  | single i f =>
    refine ⟨Finsupp.single (i + 1) (((i : ℂ) + 1)⁻¹ • f), ?_⟩
    rw [commutator_X_single, smul_smul, mul_inv_cancel₀ (Nat.cast_add_one_ne_zero i), one_smul]

/-- An operator commuting with `x` is multiplication by its value at `1`. -/
theorem eq_mEnd_of_commutator (Q : Module.End ℂ ℂ[X])
    (h : Algebra.diffOpCommutator (AlgHom.id ℂ ℂ[X]) Q X = 0) : Q = mEnd (Q 1) := by
  have hX (p : ℂ[X]) : Q (X * p) = X * Q p := by
    have := LinearMap.congr_fun h p
    simpa [Algebra.diffOpCommutator, sub_eq_zero] using this
  refine LinearMap.ext fun p => ?_
  induction p using Polynomial.induction_on with
  | C a =>
    rw [← mul_one (C a), ← smul_eq_C_mul, map_smul, smul_eq_C_mul]
    simp [smul_eq_C_mul, mul_comm]
  | add p q hp hq => rw [map_add, hp, hq, map_add]
  | monomial n a ih =>
    rw [pow_succ', ← mul_assoc, mul_comm (C a) X, mul_assoc, hX, ih]
    simp only [LinearMap.mulLeft_apply]
    ring

theorem mem_range_of_mem_orderLT (n : ℕ) :
    ∀ P ∈ Algebra.diffOpOrderLT (AlgHom.id ℂ ℂ[X]) n, P ∈ LinearMap.range opOf := by
  induction n with
  | zero =>
    intro P hP
    rw [Algebra.diffOpOrderLT_zero, Submodule.mem_bot] at hP
    subst hP
    exact zero_mem _
  | succ n ih =>
    intro P hP
    obtain ⟨b, hb⟩ := ih _ ((Algebra.mem_diffOpOrderLT_succ _ _ _).1 hP X)
    obtain ⟨c, hc⟩ := exists_commutator_eq b
    have h0 : Algebra.diffOpCommutator (AlgHom.id ℂ ℂ[X]) (P - opOf c) X = 0 := by
      have e : Algebra.diffOpCommutator (AlgHom.id ℂ ℂ[X]) (P - opOf c) X =
          Algebra.diffOpCommutator (AlgHom.id ℂ ℂ[X]) P X -
            Algebra.diffOpCommutator (AlgHom.id ℂ ℂ[X]) (opOf c) X := by
        simp only [Algebra.diffOpCommutator, LinearMap.sub_comp, LinearMap.comp_sub]
        abel
      rw [e, hc, ← hb, sub_self]
    refine ⟨c + Finsupp.single 0 ((P - opOf c) 1), ?_⟩
    rw [map_add, opOf_single, pow_zero, mul_one, ← eq_mEnd_of_commutator _ h0, add_sub_cancel]

/-- The Grothendieck differential operators on `ℂ[x]` are the `Σ cᵢ ∂ⁱ`. -/
theorem mem_diffOp_iff (P : Module.End ℂ ℂ[X]) :
    P ∈ Algebra.diffOp ℂ ℂ[X] ↔ P ∈ LinearMap.range opOf := by
  constructor
  · intro hP
    exact Submodule.iSup_induction _ (motive := fun P => P ∈ LinearMap.range opOf)
      (show P ∈ Algebra.diffOpAlong (AlgHom.id ℂ ℂ[X]) from hP)
      (fun n P hP => mem_range_of_mem_orderLT n P hP) (zero_mem _) (fun _ _ => add_mem)
  · rintro ⟨c, rfl⟩
    exact opOf_mem c

/-- `D_X = D(𝔸¹_ℂ)`. -/
abbrev DX : Type := Algebra.diffOp ℂ ℂ[X]

instance : Ring DX := Subalgebra.toRing _

/-- The function `f` as an operator of order `0`. -/
def mD (f : ℂ[X]) : DX := ⟨mEnd f, mEnd_mem f⟩

/-- `∂ = d/dx ∈ D_X`. -/
def dD : DX := ⟨dEnd, dEnd_mem⟩

theorem mD_eq_aeval (f : ℂ[X]) : mD f = aeval (mD X) f := by
  apply Subtype.val_injective
  rw [aeval_subalgebra_coe]
  have e (g : ℂ[X]) : mEnd g = Algebra.lmul ℂ ℂ[X] g := by
    refine LinearMap.ext fun p => ?_
    simp
  change mEnd f = aeval (mEnd X) f
  rw [e, e, aeval_algHom_apply, aeval_X_left_apply]

/-- `D_X` is generated by `x` and `∂`. -/
theorem mem_adjoin (P : DX) : P ∈ Algebra.adjoin ℂ {mD X, dD} := by
  have hm (f : ℂ[X]) : mD f ∈ Algebra.adjoin ℂ {mD X, dD} := by
    have h := aeval_mem_adjoin_singleton ℂ (mD X) (p := f)
    rw [← mD_eq_aeval] at h
    exact Algebra.adjoin_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _)) h
  have hd : dD ∈ Algebra.adjoin ℂ {mD X, dD} :=
    Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)
  have key (c : ℕ →₀ ℂ[X]) : (⟨opOf c, opOf_mem c⟩ : DX) ∈ Algebra.adjoin ℂ {mD X, dD} := by
    induction c using Finsupp.induction_linear with
    | zero =>
      have e : (⟨opOf 0, opOf_mem 0⟩ : DX) = 0 := Subtype.ext (map_zero opOf)
      rw [e]; exact zero_mem _
    | add c d hc hd =>
      have e : (⟨opOf (c + d), opOf_mem (c + d)⟩ : DX) =
          ⟨opOf c, opOf_mem c⟩ + ⟨opOf d, opOf_mem d⟩ := Subtype.ext (map_add opOf c d)
      rw [e]; exact add_mem hc hd
    | single i f =>
      have e : (⟨opOf (Finsupp.single i f), opOf_mem _⟩ : DX) = mD f * dD ^ i :=
        Subtype.ext (opOf_single i f)
      rw [e]; exact mul_mem (hm f) (pow_mem hd i)
  obtain ⟨c, hc⟩ := (mem_diffOp_iff P.1).1 P.2
  have e : P = ⟨opOf c, opOf_mem c⟩ := Subtype.ext hc.symm
  rw [e]; exact key c

/-- `∂^{i+1} x = x ∂^{i+1} + (i + 1) ∂ⁱ`. -/
theorem dD_pow_succ_mul_X (i : ℕ) :
    dD ^ (i + 1) * mD X = mD X * dD ^ (i + 1) + ((i : ℂ) + 1) • dD ^ i := by
  apply Subtype.ext
  refine LinearMap.ext fun p => ?_
  simp only [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_smul,
    mD, dD, Module.End.mul_apply, Module.End.pow_apply, LinearMap.mulLeft_apply,
    LinearMap.add_apply, LinearMap.smul_apply]
  rw [mul_comm X p, iterate_derivative_mul_X, Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_C_mul]
  simp only [Nat.cast_add, Nat.cast_one, map_add, map_natCast, map_one]
  ring

/-- `f Q = (f - f(a)) Q + f(a) Q`. -/
theorem mD_mul (a : ℂ) (f : ℂ[X]) (Q : DX) :
    mD f * Q = mD (f - C (f.eval a)) * Q + f.eval a • Q := by
  apply Subtype.ext
  refine LinearMap.ext fun p => ?_
  simp only [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_smul, mD,
    Module.End.mul_apply, LinearMap.mulLeft_apply, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_C_mul]
  ring

/-- `P ↦ (φ ↦ φ(· P))`: the left `D_X`-action on `Hom_ℂ(D_X, ℂ)` by right multiplication. -/
def ρ : DX →+* Module.End ℂ (Module.Dual ℂ DX) where
  toFun P := (LinearMap.mulRight ℂ P).dualMap
  map_one' := by ext φ Q; simp
  map_mul' P Q := by ext φ R; simp [mul_assoc]
  map_zero' := by ext φ Q; simp
  map_add' P Q := by ext φ R; simp [mul_add]

/-- `Hom_ℂ(D_X, ℂ)`, a left `D_X`-module. -/
def Jet : Type := Module.Dual ℂ DX

instance : AddCommGroup Jet := inferInstanceAs (AddCommGroup (Module.Dual ℂ DX))

instance : Module ℂ Jet := inferInstanceAs (Module ℂ (Module.Dual ℂ DX))

instance : FunLike Jet DX ℂ := inferInstanceAs (FunLike (Module.Dual ℂ DX) DX ℂ)

instance : LinearMapClass Jet ℂ DX ℂ :=
  inferInstanceAs (LinearMapClass (Module.Dual ℂ DX) ℂ DX ℂ)

instance : Module DX Jet := Module.compHom (Module.Dual ℂ DX) ρ

@[simp] theorem smul_apply (P : DX) (φ : Jet) (Q : DX) : (P • φ) Q = φ (Q * P) := rfl

@[simp] theorem add_apply (φ ψ : Jet) (Q : DX) : (φ + ψ) Q = φ Q + ψ Q := rfl

@[simp] theorem zero_apply (Q : DX) : (0 : Jet) Q = 0 := rfl

@[simp] theorem smulC_apply (c : ℂ) (φ : Jet) (Q : DX) : (c • φ) Q = c * φ Q := rfl

theorem algebraMap_smul (r : ℂ) (φ : Jet) : algebraMap ℂ DX r • φ = r • φ := by
  refine LinearMap.ext fun Q => ?_
  change φ (Q * algebraMap ℂ DX r) = r * φ Q
  rw [← Algebra.commutes, ← Algebra.smul_def, map_smul, smul_eq_mul]

/-- `φ` vanishes on `m_a D_X`: an element of `Hom_ℂ(D_X / m_a D_X, ℂ) = O_a^form`. -/
def IsFormal (a : ℂ) (φ : Jet) : Prop :=
  ∀ f : ℂ[X], f.eval a = 0 → ∀ Q : DX, φ (mD f * Q) = 0

/-- The Taylor coefficients `φ(∂ⁱ)/i!` are bounded by `C rⁱ` (positive radius of convergence). -/
def Convergent (φ : Jet) : Prop :=
  ∃ C r : ℝ, 0 ≤ C ∧ 1 ≤ r ∧ ∀ i : ℕ, ‖φ (dD ^ i)‖ ≤ C * r ^ i * i.factorial

/-- `O_a^an`: formal germs at `a` with convergent Taylor series. -/
def IsAnalytic (a : ℂ) (φ : Jet) : Prop := IsFormal a φ ∧ Convergent φ

theorem isFormal_zero (a : ℂ) : IsFormal a 0 := fun _ _ _ => rfl

theorem isFormal_add {a : ℂ} {φ ψ : Jet} (hφ : IsFormal a φ) (hψ : IsFormal a ψ) :
    IsFormal a (φ + ψ) := fun f hf Q => by simp [hφ f hf Q, hψ f hf Q]

theorem isFormal_smulC {a : ℂ} (c : ℂ) {φ : Jet} (hφ : IsFormal a φ) : IsFormal a (c • φ) :=
  fun f hf Q => by simp [hφ f hf Q]

theorem isFormal_smul {a : ℂ} (P : DX) {φ : Jet} (hφ : IsFormal a φ) : IsFormal a (P • φ) :=
  fun f hf Q => by rw [smul_apply, mul_assoc]; exact hφ f hf _

theorem convergent_zero : Convergent 0 := ⟨0, 1, le_rfl, le_rfl, fun i => by simp⟩

theorem convergent_add {φ ψ : Jet} (hφ : Convergent φ) (hψ : Convergent ψ) :
    Convergent (φ + ψ) := by
  obtain ⟨C, r, hC, hr, h⟩ := hφ
  obtain ⟨C', r', hC', hr', h'⟩ := hψ
  refine ⟨C + C', max r r', add_nonneg hC hC', hr.trans (le_max_left _ _), fun i => ?_⟩
  have e1 : r ^ i ≤ max r r' ^ i := pow_le_pow_left₀ (by linarith) (le_max_left _ _) i
  have e2 : r' ^ i ≤ max r r' ^ i := pow_le_pow_left₀ (by linarith) (le_max_right _ _) i
  have hf : (0 : ℝ) ≤ i.factorial := Nat.cast_nonneg _
  calc ‖(φ + ψ) (dD ^ i)‖ ≤ ‖φ (dD ^ i)‖ + ‖ψ (dD ^ i)‖ := by
        rw [add_apply]; exact norm_add_le _ _
    _ ≤ C * r ^ i * i.factorial + C' * r' ^ i * i.factorial := add_le_add (h i) (h' i)
    _ ≤ C * max r r' ^ i * i.factorial + C' * max r r' ^ i * i.factorial := by gcongr
    _ = (C + C') * max r r' ^ i * i.factorial := by ring

theorem convergent_smulC (c : ℂ) {φ : Jet} (hφ : Convergent φ) : Convergent (c • φ) := by
  obtain ⟨C, r, hC, hr, h⟩ := hφ
  refine ⟨‖c‖ * C, r, mul_nonneg (norm_nonneg _) hC, hr, fun i => ?_⟩
  rw [smulC_apply, norm_mul, mul_assoc, mul_assoc, ← mul_assoc C]
  exact mul_le_mul_of_nonneg_left (h i) (norm_nonneg _)

theorem formal_mD_mul {a : ℂ} {φ : Jet} (hφ : IsFormal a φ) (f : ℂ[X]) (Q : DX) :
    φ (mD f * Q) = f.eval a * φ Q := by
  rw [mD_mul a, map_add, hφ _ (by simp) Q, zero_add, map_smul, smul_eq_mul]

theorem formal_mD_X_mul {a : ℂ} {φ : Jet} (hφ : IsFormal a φ) (Q : DX) :
    φ (mD X * Q) = a * φ Q := by
  rw [formal_mD_mul hφ, eval_X]

theorem convergent_mD_X {a : ℂ} {φ : Jet} (hφ : IsFormal a φ) (hc : Convergent φ) :
    Convergent (mD X • φ) := by
  obtain ⟨C, r, hC, hr, h⟩ := hc
  refine ⟨C * (‖a‖ + 1), r, by positivity, hr, fun i => ?_⟩
  rw [smul_apply]
  rcases i with _ | i
  · rw [pow_zero, one_mul, ← mul_one (mD X), formal_mD_X_mul hφ, norm_mul]
    have := h 0
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one] at this ⊢
    nlinarith [norm_nonneg a, norm_nonneg (φ 1)]
  · rw [dD_pow_succ_mul_X, map_add, formal_mD_X_mul hφ, map_smul, smul_eq_mul]
    have h1 := h (i + 1)
    have h2 := h i
    have hri : r ^ i ≤ r ^ (i + 1) := pow_le_pow_right₀ hr (Nat.le_succ i)
    have hf : ((i + 1).factorial : ℝ) = (i + 1) * i.factorial := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hi : ‖((i : ℂ) + 1)‖ = (i : ℝ) + 1 := by
      rw [← Nat.cast_add_one, Complex.norm_natCast]; push_cast; ring
    have hfac : (0 : ℝ) ≤ i.factorial := Nat.cast_nonneg _
    have hr0 : (0 : ℝ) ≤ r ^ i := pow_nonneg (by linarith) i
    calc ‖a * φ (dD ^ (i + 1)) + ((i : ℂ) + 1) * φ (dD ^ i)‖
        ≤ ‖a‖ * ‖φ (dD ^ (i + 1))‖ + ((i : ℝ) + 1) * ‖φ (dD ^ i)‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, hi]
      _ ≤ ‖a‖ * (C * r ^ (i + 1) * (i + 1).factorial) +
            ((i : ℝ) + 1) * (C * r ^ i * i.factorial) := by
          gcongr
      _ ≤ C * (‖a‖ + 1) * r ^ (i + 1) * (i + 1).factorial := by
          rw [hf]
          have : C * r ^ i * i.factorial ≤ C * r ^ (i + 1) * i.factorial := by gcongr
          nlinarith [norm_nonneg a, mul_nonneg (mul_nonneg hC hr0) hfac]

theorem convergent_dD {φ : Jet} (hc : Convergent φ) : Convergent (dD • φ) := by
  obtain ⟨C, r, hC, hr, h⟩ := hc
  refine ⟨C * r, 2 * r, mul_nonneg hC (by linarith), by linarith, fun i => ?_⟩
  rw [smul_apply, ← pow_succ]
  have h2 : ((i : ℝ) + 1) ≤ 2 ^ i := by
    exact_mod_cast Nat.lt_two_pow_self
  have hf : ((i + 1).factorial : ℝ) = (i + 1) * i.factorial := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hfac : (0 : ℝ) ≤ i.factorial := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r ^ i := pow_nonneg (by linarith) i
  calc ‖φ (dD ^ (i + 1))‖ ≤ C * r ^ (i + 1) * (i + 1).factorial := h (i + 1)
    _ = C * r * r ^ i * ((i : ℝ) + 1) * i.factorial := by rw [hf, pow_succ]; ring
    _ ≤ C * r * r ^ i * 2 ^ i * i.factorial := by
        gcongr
    _ = C * r * (2 * r) ^ i * i.factorial := by rw [mul_pow]; ring

/-- `O_a^an` is stable under `D_X` (it is under `x` and `∂`, which generate). -/
theorem isAnalytic_smul {a : ℂ} (P : DX) {φ : Jet} (hφ : IsAnalytic a φ) :
    IsAnalytic a (P • φ) := by
  refine Algebra.adjoin_induction
    (p := fun P _ => ∀ φ : Jet, IsAnalytic a φ → IsAnalytic a (P • φ))
    (fun x hx φ hφ => ?_) (fun r φ hφ => ?_) (fun x y _ _ hx hy φ hφ => ?_)
    (fun x y _ _ hx hy φ hφ => ?_) (mem_adjoin P) φ hφ
  · rcases hx with rfl | rfl
    · exact ⟨isFormal_smul _ hφ.1, convergent_mD_X hφ.1 hφ.2⟩
    · exact ⟨isFormal_smul _ hφ.1, convergent_dD hφ.2⟩
  · rw [algebraMap_smul]
    exact ⟨isFormal_smulC r hφ.1, convergent_smulC r hφ.2⟩
  · rw [add_smul]
    exact ⟨isFormal_add (hx φ hφ).1 (hy φ hφ).1, convergent_add (hx φ hφ).2 (hy φ hφ).2⟩
  · rw [mul_smul]
    exact hx _ (hy φ hφ)

/-- `O_a^form = Hom_ℂ(D_X / m_a D_X, ℂ)`, the formal power series at `a`. -/
def formal (a : ℂ) : Submodule DX Jet where
  carrier := {φ | IsFormal a φ}
  add_mem' := isFormal_add
  zero_mem' := isFormal_zero a
  smul_mem' P _ hφ := isFormal_smul P hφ

/-- `O_a^an`: the convergent power series at `a`. -/
def analytic (a : ℂ) : Submodule DX Jet where
  carrier := {φ | IsAnalytic a φ}
  add_mem' hφ hψ := ⟨isFormal_add hφ.1 hψ.1, convergent_add hφ.2 hψ.2⟩
  zero_mem' := ⟨isFormal_zero a, convergent_zero⟩
  smul_mem' P _ hφ := isAnalytic_smul P hφ

theorem analytic_le_formal (a : ℂ) : analytic a ≤ formal a := fun _ hφ => hφ.1

theorem opOf_apply_X_pow (c : ℕ →₀ ℂ[X]) (m : ℕ) (hc : ∀ j < m, c j = 0) :
    opOf c (X ^ m) = c m * (m.factorial : ℂ[X]) := by
  simp only [opOf, Finsupp.lsum_apply, Finsupp.sum, LinearMap.sum_apply]
  rw [Finset.sum_eq_single m]
  · simp [Module.End.pow_apply, iterate_derivative_X_pow_eq_smul, Nat.descFactorial_self,
      smul_eq_C_mul, mul_comm]
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with hj | hj
    · simp [hc j hj]
    · simp [Module.End.pow_apply, iterate_derivative_eq_zero (p := (X ^ m : ℂ[X]))
        (by rw [natDegree_X_pow]; exact hj)]
  · intro hm
    simp [Finsupp.notMem_support_iff.1 hm]

/-- The `∂ⁱ` are free over `ℂ[x]`. -/
theorem opOf_injective : Function.Injective opOf := by
  refine (injective_iff_map_eq_zero _).2 fun c hc => ?_
  have key (m : ℕ) : c m = 0 := by
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      have h := LinearMap.congr_fun hc (X ^ m)
      rw [opOf_apply_X_pow c m ih, LinearMap.zero_apply] at h
      exact (mul_eq_zero.1 h).resolve_right (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m))
  exact Finsupp.ext key

/-- The normal form `P = Σ (nf P)ᵢ ∂ⁱ`. -/
def nf : DX →ₗ[ℂ] (ℕ →₀ ℂ[X]) :=
  (LinearEquiv.ofInjective opOf opOf_injective).symm.toLinearMap ∘ₗ
    (Algebra.diffOp ℂ ℂ[X]).val.toLinearMap.codRestrict (LinearMap.range opOf)
      fun P => (mem_diffOp_iff P.1).1 P.2

theorem opOf_nf (P : DX) : opOf (nf P) = P.1 := by
  have := (LinearEquiv.ofInjective opOf opOf_injective).apply_symm_apply
    ⟨P.1, (mem_diffOp_iff P.1).1 P.2⟩
  exact congrArg Subtype.val this

theorem nf_eq {P : DX} {c : ℕ →₀ ℂ[X]} (h : opOf c = P.1) : nf P = c :=
  opOf_injective ((opOf_nf P).trans h.symm)

theorem opOf_mapRange (f : ℂ[X]) (c : ℕ →₀ ℂ[X]) :
    opOf (Finsupp.mapRange (f * ·) (mul_zero f) c) = mEnd f * opOf c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd =>
    rw [Finsupp.mapRange_add (fun _ _ => mul_add f _ _), map_add, hc, hd, map_add, mul_add]
  | single i g =>
    rw [Finsupp.mapRange_single, opOf_single, opOf_single, ← mul_assoc]
    congr 1
    exact LinearMap.ext fun p => by simp

/-- The Taylor series `Σ φ(∂ⁱ)/i! tⁱ` of `φ ∈ O_a^form`, `t = x - a`. -/
def taylorSeries : Jet →ₗ[ℂ] PowerSeries ℂ where
  toFun φ := PowerSeries.mk fun i => φ (dD ^ i) / i.factorial
  map_add' φ ψ := by ext n; simp [add_div]
  map_smul' c φ := by ext n; simp [mul_div_assoc]

/-- The formal germ with `φ(∂ⁱ) = wᵢ`: `Σ cᵢ ∂ⁱ ↦ Σ cᵢ(a) wᵢ`. -/
def formalOfCoeffs (a : ℂ) (w : ℕ → ℂ) : Jet :=
  (Finsupp.lsum ℂ fun i => w i • (Polynomial.leval a : ℂ[X] →ₗ[ℂ] ℂ)) ∘ₗ nf

theorem formalOfCoeffs_apply (a : ℂ) (w : ℕ → ℂ) (P : DX) :
    formalOfCoeffs a w P = (nf P).sum fun i c => w i * c.eval a := by
  show (Finsupp.lsum ℂ fun i => w i • (Polynomial.leval a : ℂ[X] →ₗ[ℂ] ℂ)) (nf P) = _
  rw [Finsupp.lsum_apply]
  rfl

theorem nf_dD_pow (i : ℕ) : nf (dD ^ i) = Finsupp.single i 1 :=
  nf_eq (by rw [opOf_single]; simp [dD]; exact one_mul _)

theorem formalOfCoeffs_dD_pow (a : ℂ) (w : ℕ → ℂ) (i : ℕ) :
    formalOfCoeffs a w (dD ^ i) = w i := by
  rw [formalOfCoeffs_apply, nf_dD_pow, Finsupp.sum_single_index (by simp)]
  simp

theorem formalOfCoeffs_mem (a : ℂ) (w : ℕ → ℂ) : formalOfCoeffs a w ∈ formal a := by
  intro f hf Q
  have h : nf (mD f * Q) = Finsupp.mapRange (f * ·) (mul_zero f) (nf Q) :=
    nf_eq (by rw [opOf_mapRange, opOf_nf]; rfl)
  rw [formalOfCoeffs_apply, h, Finsupp.sum_mapRange_index (by simp)]
  simp [hf]

/-- Every power series is the Taylor series of a formal germ: `O_a^form → ℂ[[t]]` is onto. -/
theorem taylorSeries_surjective (a : ℂ) (F : PowerSeries ℂ) :
    ∃ φ ∈ formal a, taylorSeries φ = F := by
  refine ⟨formalOfCoeffs a fun i => i.factorial * PowerSeries.coeff i F,
    formalOfCoeffs_mem a _, ?_⟩
  ext n
  simp only [taylorSeries, LinearMap.coe_mk, AddHom.coe_mk, PowerSeries.coeff_mk,
    formalOfCoeffs_dD_pow]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast Nat.factorial_ne_zero n)

/-- A formal germ is determined by its Taylor series: `O_a^form → ℂ[[t]]` is one-to-one. -/
theorem eq_zero_of_taylorSeries_eq_zero {a : ℂ} {φ : Jet} (hφ : φ ∈ formal a)
    (h : taylorSeries φ = 0) : φ = 0 := by
  have hi (i : ℕ) : φ (dD ^ i) = 0 := by
    have := congrArg (PowerSeries.coeff i) h
    simpa [taylorSeries, Nat.factorial_ne_zero] using this
  have key (c : ℕ →₀ ℂ[X]) : φ ⟨opOf c, opOf_mem c⟩ = 0 := by
    induction c using Finsupp.induction_linear with
    | zero =>
      have e : (⟨opOf 0, opOf_mem 0⟩ : DX) = 0 := Subtype.ext (map_zero opOf)
      rw [e, map_zero]
    | add c d hc hd =>
      have e : (⟨opOf (c + d), opOf_mem (c + d)⟩ : DX) =
          ⟨opOf c, opOf_mem c⟩ + ⟨opOf d, opOf_mem d⟩ := Subtype.ext (map_add opOf c d)
      rw [e, map_add, hc, hd, add_zero]
    | single i f =>
      have e : (⟨opOf (Finsupp.single i f), opOf_mem _⟩ : DX) = mD f * dD ^ i :=
        Subtype.ext (opOf_single i f)
      rw [e, formal_mD_mul hφ, hi, mul_zero]
  refine LinearMap.ext fun P => ?_
  obtain ⟨c, hc⟩ := (mem_diffOp_iff P.1).1 P.2
  have e : P = ⟨opOf c, opOf_mem c⟩ := Subtype.ext hc.symm
  subst e
  exact key c

/-- The germ at `a` of a polynomial `f`: `Q ↦ (Q f)(a)`. -/
def polyJet (a : ℂ) (f : ℂ[X]) : Jet where
  toFun Q := (Q.1 f).eval a
  map_add' P Q := by simp
  map_smul' c P := by simp

theorem polyJet_apply (a : ℂ) (f : ℂ[X]) (Q : DX) : polyJet a f Q = (Q.1 f).eval a := rfl

theorem polyJet_dD_pow (a : ℂ) (f : ℂ[X]) (i : ℕ) :
    polyJet a f (dD ^ i) = (derivative^[i] f).eval a := by
  rw [polyJet_apply, SubmonoidClass.coe_pow]
  change ((dEnd ^ i) f).eval a = _
  rw [Module.End.pow_apply]

/-- Polynomials are convergent germs. -/
theorem polyJet_mem_analytic (a : ℂ) (f : ℂ[X]) : polyJet a f ∈ analytic a := by
  refine ⟨fun g hg Q => ?_, ?_⟩
  · rw [polyJet_apply]
    change ((mEnd g * Q.1) f).eval a = 0
    rw [Module.End.mul_apply, LinearMap.mulLeft_apply, eval_mul, hg, zero_mul]
  have hd := polyJet_dD_pow a f
  refine ⟨∑ j ∈ Finset.range (f.natDegree + 1), ‖(derivative^[j] f).eval a‖, 1,
    Finset.sum_nonneg fun _ _ => norm_nonneg _, le_rfl, fun i => ?_⟩
  rw [hd, one_pow, mul_one]
  rcases le_or_gt i f.natDegree with hi | hi
  · calc ‖(derivative^[i] f).eval a‖
        ≤ ∑ j ∈ Finset.range (f.natDegree + 1), ‖(derivative^[j] f).eval a‖ :=
          Finset.single_le_sum (f := fun j => ‖(derivative^[j] f).eval a‖)
            (fun _ _ => norm_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
      _ ≤ _ := le_mul_of_one_le_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
          (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero i))
  · rw [iterate_derivative_eq_zero hi, eval_zero, norm_zero]
    exact mul_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (Nat.cast_nonneg _)

/-- The Taylor series of the germ of `f` at `a` is `f(a + t)`. -/
theorem taylorSeries_polyJet (a : ℂ) (f : ℂ[X]) :
    taylorSeries (polyJet a f) = ((Polynomial.taylor a f : ℂ[X]) : PowerSeries ℂ) := by
  ext n
  have h := congrArg (fun g => g f) (factorial_smul_hasseDeriv (R := ℂ) (k := n))
  simp only [LinearMap.smul_apply] at h
  simp only [taylorSeries, LinearMap.coe_mk, AddHom.coe_mk, PowerSeries.coeff_mk,
    polyJet_dD_pow, Polynomial.coeff_coe, Polynomial.taylor_coeff, ← h, nsmul_eq_mul,
    eval_mul, eval_natCast]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast Nat.factorial_ne_zero n)

/-- `Σ i! tⁱ` (radius `0`) is a formal germ which is not convergent. -/
theorem formalOfCoeffs_sq_factorial_not_mem (a : ℂ) :
    formalOfCoeffs a (fun i => ((i.factorial : ℂ) ^ 2)) ∉ analytic a := by
  rintro ⟨-, C, r, hC, hr, h⟩
  have ht := (FloorSemiring.tendsto_pow_div_factorial_atTop r).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / (C + 1) by positivity))
  obtain ⟨i, hi⟩ := ht.exists
  have hb := h i
  rw [formalOfCoeffs_dD_pow, norm_pow, Complex.norm_natCast] at hb
  have hf : (0 : ℝ) < i.factorial := by exact_mod_cast Nat.factorial_pos i
  have hri : (0 : ℝ) < r ^ i := pow_pos (by linarith) i
  rw [div_lt_div_iff₀ hf (by linarith), one_mul] at hi
  nlinarith

end RT.Witnesses.AlgebraicGeometry.DModule.Holonomic
