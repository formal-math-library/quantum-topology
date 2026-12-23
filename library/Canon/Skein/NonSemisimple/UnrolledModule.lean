import Canon.RepresentationTheory.QuantumGroup.Unrolled.WeightModule
import Mathlib.CategoryTheory.Preadditive.Projective.Basic


universe u

open Complex

namespace QuantumSl2

noncomputable def oddQPow (N : ℕ) (k : ℤ) (x : ℂ) : ℂ := exp (2 * Real.pi * I * k * x / N)

noncomputable def oddQ (N : ℕ) (k : ℤ) : ℂˣ :=
  Units.mk0 (oddQPow N k 1) (show oddQPow N k 1 ≠ 0 from exp_ne_zero _)

structure OddWeightModule (N : ℕ) (k : ℤ) where
  carrier : Type u
  [instAddCommGroup : AddCommGroup carrier]
  [instModule : Module ℂ carrier]
  [instFiniteDimensional : FiniteDimensional ℂ carrier]
  ρ : Restricted ℂ (oddQ N k) N →ₐ[ℂ] Module.End ℂ carrier
  iSup_eigenspace : ⨆ μ : ℂ, (ρ (Restricted.gen .H)).eigenspace μ = ⊤
  k_eq_qPow : ∀ μ : ℂ, ∀ v ∈ (ρ (Restricted.gen .H)).eigenspace μ,
    ρ (Restricted.gen .K) v = oddQPow N k μ • v

namespace OddWeightModule

attribute [instance] instAddCommGroup instModule instFiniteDimensional

variable {N : ℕ} {k : ℤ}

instance : CoeSort (OddWeightModule.{u} N k) (Type u) := ⟨carrier⟩

def weights (M : OddWeightModule.{u} N k) : Set ℂ :=
  {μ | (M.ρ (Restricted.gen .H)).HasEigenvalue μ}

@[ext]
structure Hom (M M' : OddWeightModule.{u} N k) where
  toLinearMap : M →ₗ[ℂ] M'
  comm : ∀ a, toLinearMap ∘ₗ M.ρ a = M'.ρ a ∘ₗ toLinearMap

instance : CategoryTheory.Category (OddWeightModule.{u} N k) where
  Hom := Hom
  id M := ⟨LinearMap.id, fun a => by rw [LinearMap.id_comp, LinearMap.comp_id]⟩
  comp f g := ⟨g.toLinearMap ∘ₗ f.toLinearMap, fun a => by
    rw [LinearMap.comp_assoc, f.comm, ← LinearMap.comp_assoc, g.comm, LinearMap.comp_assoc]⟩

instance instZeroHom (M M' : OddWeightModule.{u} N k) : Zero (M ⟶ M') :=
  ⟨⟨0, fun a => by rw [LinearMap.zero_comp, LinearMap.comp_zero]⟩⟩

instance instAddHom (M M' : OddWeightModule.{u} N k) : Add (M ⟶ M') :=
  ⟨fun f g => ⟨f.toLinearMap + g.toLinearMap, fun a => by
    rw [LinearMap.add_comp, LinearMap.comp_add, f.comm, g.comm]⟩⟩

instance instNegHom (M M' : OddWeightModule.{u} N k) : Neg (M ⟶ M') :=
  ⟨fun f => ⟨-f.toLinearMap, fun a => by rw [LinearMap.neg_comp, LinearMap.comp_neg, f.comm]⟩⟩

instance instSubHom (M M' : OddWeightModule.{u} N k) : Sub (M ⟶ M') :=
  ⟨fun f g => ⟨f.toLinearMap - g.toLinearMap, fun a => by
    rw [LinearMap.sub_comp, LinearMap.comp_sub, f.comm, g.comm]⟩⟩

instance instSMulHom (M M' : OddWeightModule.{u} N k) {S : Type*} [Semiring S] [Module S M']
    [SMulCommClass ℂ S M'] [LinearMap.CompatibleSMul M' M' S ℂ] : SMul S (M ⟶ M') :=
  ⟨fun c f => ⟨c • f.toLinearMap, fun a => by
    rw [LinearMap.smul_comp, LinearMap.comp_smul, f.comm]⟩⟩

instance instAddCommGroupHom (M M' : OddWeightModule.{u} N k) : AddCommGroup (M ⟶ M') :=
  Function.Injective.addCommGroup Hom.toLinearMap (fun _ _ => Hom.ext) rfl (fun _ _ => rfl)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance instModuleHom (M M' : OddWeightModule.{u} N k) : Module ℂ (M ⟶ M') :=
  Function.Injective.module ℂ ⟨⟨Hom.toLinearMap, rfl⟩, fun _ _ => rfl⟩ (fun _ _ => Hom.ext)
    fun _ _ => rfl

instance instPreadditive : CategoryTheory.Preadditive (OddWeightModule.{u} N k) where
  add_comp _ _ _ _ _ _ := Hom.ext (LinearMap.comp_add _ _ _)
  comp_add _ _ _ _ _ _ := Hom.ext (LinearMap.add_comp _ _ _)

instance instLinear : CategoryTheory.Linear ℂ (OddWeightModule.{u} N k) where
  smul_comp _ _ _ _ _ _ := Hom.ext (LinearMap.comp_smul _ _ _)
  comp_smul _ _ _ _ _ _ := Hom.ext (LinearMap.smul_comp _ _ _)

def IsHomogeneous (M : OddWeightModule.{u} N k) (α : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) : Prop :=
  ∀ β ∈ M.weights, ((k * β : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) = α

abbrev Component (N : ℕ) (k : ℤ) (α : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) : Type (u + 1) :=
  CategoryTheory.ObjectProperty.FullSubcategory fun M : OddWeightModule.{u} N k => M.IsHomogeneous α

/-- A weight module is projective when it is a projective object of the category of weight
modules. -/
def IsProjective (M : OddWeightModule.{u} N k) : Prop :=
  CategoryTheory.Projective M

abbrev ProjectiveModule (N : ℕ) (k : ℤ) : Type (u + 1) :=
  CategoryTheory.ObjectProperty.FullSubcategory fun M : OddWeightModule.{u} N k => M.IsProjective

abbrev ProjectiveComponent (N : ℕ) (k : ℤ) (α : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) :
    Type (u + 1) :=
  CategoryTheory.ObjectProperty.FullSubcategory fun M : OddWeightModule.{u} N k =>
    CategoryTheory.Projective M ∧ M.IsHomogeneous α

def IsHighestWeight (M : OddWeightModule.{u} N k) (β : ℂ) : Prop :=
  ∃ v : M, v ≠ 0 ∧ M.ρ (Restricted.gen .E) v = 0 ∧ M.ρ (Restricted.gen .H) v = β • v ∧
    ∀ w : M, ∃ a, M.ρ a v = w

end OddWeightModule

noncomputable def oddECoeff (N : ℕ) (k : ℤ) (μ : ℂ) (m : ℕ) : ℂ :=
  (oddQPow N k m - oddQPow N k (-m)) * (oddQPow N k (μ - m + 1) - oddQPow N k (-(μ - m + 1))) /
    (oddQPow N k 1 - oddQPow N k (-1)) ^ 2

noncomputable def oddTypicalAction (N : ℕ) (k : ℤ) (μ : ℂ) :
    GeneratorH → Module.End ℂ (Fin N → ℂ)
  | .E =>
    { toFun := fun v i => if h : (i : ℕ) + 1 < N then oddECoeff N k μ (i + 1) * v ⟨i + 1, h⟩ else 0
      map_add' := fun v w => by funext i; simp only [Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun a v => by
        funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
  | .F =>
    { toFun := fun v i => if h : (i : ℕ) = 0 then 0
        else v ⟨i - 1, (Nat.sub_le _ _).trans_lt i.isLt⟩
      map_add' := fun v w => by funext i; simp only [Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun a v => by
        funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
  | .K => LinearMap.pi fun i => oddQPow N k (μ - 2 * ((i : ℕ) : ℂ)) • LinearMap.proj i
  | .Kinv => LinearMap.pi fun i => oddQPow N k (-(μ - 2 * ((i : ℕ) : ℂ))) • LinearMap.proj i
  | .H => LinearMap.pi fun i => (μ - 2 * ((i : ℕ) : ℂ)) • LinearMap.proj i

noncomputable def oddTypicalRep (N : ℕ) (k : ℤ) (μ : ℂ) :
    Restricted ℂ (oddQ N k) N →ₐ[ℂ] Module.End ℂ (Fin N → ℂ) :=
  RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ (oddTypicalAction N k μ), by
    have hadd : ∀ x y : ℂ, oddQPow N k (x + y) = oddQPow N k x * oddQPow N k y := fun x y => by
      simp only [oddQPow]; rw [← exp_add]; congr 1; ring
    have hneg : ∀ x : ℂ, oddQPow N k (-x) = (oddQPow N k x)⁻¹ := fun x => by
      simp only [oddQPow]; rw [← exp_neg]; congr 1; ring
    have hsub : ∀ x y : ℂ, oddQPow N k (x - y) = oddQPow N k x * (oddQPow N k y)⁻¹ := fun x y => by
      rw [sub_eq_add_neg, hadd, hneg]
    have hnat : ∀ m : ℕ, oddQPow N k m = oddQPow N k 1 ^ m := fun m => by
      simp only [oddQPow]; rw [← exp_nat_mul]; congr 1; ring
    have hmul2 : ∀ x : ℂ, oddQPow N k (2 * x) = oddQPow N k x ^ 2 := fun x => by
      rw [two_mul, hadd, sq]
    have hzero : oddQPow N k 0 = 1 := by simp only [oddQPow, mul_zero, zero_div, exp_zero]
    have hN : oddQPow N k N - oddQPow N k (-N) = 0 := by
      rcases eq_or_ne (N : ℂ) 0 with hr | hr
      · simp only [oddQPow, hr, neg_zero, sub_self]
      · have e1 : 2 * (Real.pi : ℂ) * I * k * N / N = k * (2 * Real.pi * I) := by
          rw [div_eq_iff hr]; ring
        have e2 : 2 * (Real.pi : ℂ) * I * k * -N / N = ((-k : ℤ) : ℂ) * (2 * Real.pi * I) := by
          rw [div_eq_iff hr]; push_cast; ring
        rw [oddQPow, oddQPow, e1, e2, exp_int_mul_two_pi_mul_I, exp_int_mul_two_pi_mul_I, sub_self]
    have hcn : oddECoeff N k μ N = 0 := by simp only [oddECoeff, hN, zero_mul, zero_div]
    have hc0 : oddECoeff N k μ 0 = 0 := by
      simp only [oddECoeff, CharP.cast_eq_zero, neg_zero, sub_self, zero_mul, zero_div]
    have hc : ∀ m : ℕ, oddECoeff N k μ (m + 1) - oddECoeff N k μ m =
        (oddQPow N k (μ - 2 * m) - oddQPow N k (-(μ - 2 * m))) /
          (oddQPow N k 1 - oddQPow N k (-1)) := by
      intro m
      rcases eq_or_ne (oddQPow N k 1 - oddQPow N k (-1)) 0 with hD | hD
      · simp only [oddECoeff, hD, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          div_zero, sub_self]
      · rw [oddECoeff, oddECoeff, ← sub_div, div_eq_div_iff (pow_ne_zero 2 hD) hD]
        simp only [hneg, hadd, hsub, hnat, hmul2, Nat.cast_add, Nat.cast_one]
        field_simp
        ring
    have hE : ∀ (v : Fin N → ℂ) (i : Fin N), oddTypicalAction N k μ .E v i =
        if h : (i : ℕ) + 1 < N then oddECoeff N k μ (i + 1) * v ⟨i + 1, h⟩ else 0 :=
      fun _ _ => rfl
    have hF : ∀ (v : Fin N → ℂ) (i : Fin N), oddTypicalAction N k μ .F v i =
        if h : (i : ℕ) = 0 then 0 else v ⟨i - 1, (Nat.sub_le _ _).trans_lt i.isLt⟩ :=
      fun _ _ => rfl
    have hH : ∀ (v : Fin N → ℂ) (i : Fin N),
        oddTypicalAction N k μ .H v i = (μ - 2 * ((i : ℕ) : ℂ)) * v i := fun _ _ => rfl
    have hK : ∀ (v : Fin N → ℂ) (i : Fin N),
        oddTypicalAction N k μ .K v i = oddQPow N k (μ - 2 * ((i : ℕ) : ℂ)) * v i := fun _ _ => rfl
    have hKi : ∀ (v : Fin N → ℂ) (i : Fin N), oddTypicalAction N k μ .Kinv v i =
        oddQPow N k (-(μ - 2 * ((i : ℕ) : ℂ))) * v i := fun _ _ => rfl
    have hEF : ∀ (v : Fin N → ℂ) (i : Fin N), oddTypicalAction N k μ .E
        (oddTypicalAction N k μ .F v) i = oddECoeff N k μ (i + 1) * v i := by
      intro v i
      rw [hE]
      split_ifs with h
      · rw [hF]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, add_tsub_cancel_right,
          Fin.eta]
      · rw [show (i : ℕ) + 1 = N by have := i.isLt; omega, hcn, zero_mul]
    have hFE : ∀ (v : Fin N → ℂ) (i : Fin N), oddTypicalAction N k μ .F
        (oddTypicalAction N k μ .E v) i = oddECoeff N k μ i * v i := by
      intro v i
      rw [hF]
      split_ifs with h
      · rw [h, hc0, zero_mul]
      · rw [hE]
        simp only [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h), Fin.is_lt, ↓reduceDIte,
          Fin.eta]
    have hEpow : ∀ (j : ℕ) (v : Fin N → ℂ) (i : Fin N), N ≤ (i : ℕ) + j →
        (oddTypicalAction N k μ .E ^ j) v i = 0 := by
      intro j
      induction j with
      | zero => intro v i hi; exact absurd i.isLt (by omega)
      | succ j ih =>
        intro v i hi
        rw [pow_succ', Module.End.mul_apply, hE]
        split_ifs with h
        · rw [ih _ ⟨_, h⟩ (show N ≤ (i : ℕ) + 1 + j by omega), mul_zero]
        · rfl
    have hFpow : ∀ (j : ℕ) (v : Fin N → ℂ) (i : Fin N), (i : ℕ) < j →
        (oddTypicalAction N k μ .F ^ j) v i = 0 := by
      intro j
      induction j with
      | zero => intro v i hi; exact absurd hi (Nat.not_lt_zero _)
      | succ j ih =>
        intro v i hi
        rw [pow_succ', Module.End.mul_apply, hF]
        split_ifs with h
        · rfl
        · exact ih _ _ (show (i : ℕ) - 1 < j by omega)
    intro x y hxy
    cases hxy <;> simp only [map_mul, map_sub, map_smul, map_neg, map_pow, map_one, map_zero,
      FreeAlgebra.lift_ι_apply]
    · refine LinearMap.ext fun v => funext fun i => ?_
      simp only [Module.End.mul_apply, hH, hK]; ring
    · refine LinearMap.ext fun v => funext fun i => ?_
      simp only [Module.End.mul_apply, hH, hKi]; ring
    · refine LinearMap.ext fun v => funext fun i => ?_
      simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, hE, hH, Nat.cast_add, Nat.cast_one]
      split_ifs <;> ring
    · refine LinearMap.ext fun v => funext fun i => ?_
      simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.neg_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, hF, hH]
      split_ifs with h
      · ring
      · rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr h), Nat.cast_one]; ring
    · refine LinearMap.ext fun v => funext fun i => ?_
      simp only [Module.End.mul_apply, Module.End.one_apply, hK, hKi]
      rw [← mul_assoc, ← hadd, add_neg_cancel, hzero, one_mul]
    · refine LinearMap.ext fun v => funext fun i => ?_
      simp only [Module.End.mul_apply, Module.End.one_apply, hK, hKi]
      rw [← mul_assoc, ← hadd, neg_add_cancel, hzero, one_mul]
    · refine LinearMap.ext fun v => funext fun i => ?_
      simp only [Module.End.mul_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, hE, hK,
        hKi, Nat.cast_add, Nat.cast_one, oddQ, Units.val_mk0]
      split_ifs
      · rw [show ∀ a b c w : ℂ, a * (b * (c * w)) = a * c * (b * w) from fun _ _ _ _ => by ring,
          ← hadd, ← hmul2]
        congr 2; ring
      · ring
    · refine LinearMap.ext fun v => funext fun i => ?_
      simp only [Module.End.mul_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, hF, hK,
        hKi, Units.val_inv_eq_inv_val, oddQ, Units.val_mk0]
      split_ifs with h
      · ring
      · rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr h), Nat.cast_one, ← mul_assoc, ← hadd,
          ← hneg, ← hmul2]
        congr 2; ring
    · refine LinearMap.ext fun v => funext fun i => ?_
      simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, hEF, hFE, hK, hKi, Units.val_inv_eq_inv_val, oddQ,
        Units.val_mk0]
      rw [← sub_mul, hc, hneg 1]
      ring
    · exact LinearMap.ext fun v => funext fun i => hEpow N v i (by have := i.isLt; omega)
    · exact LinearMap.ext fun v => funext fun i => hFpow N v i (by have := i.isLt; omega)⟩

namespace OddWeightModule

/-- The module `V_α` over the unrolled quantum group of `sl₂` at `q = exp(2πik/N)`, for every
`α : ℂ`: the space `ℂᴺ` with basis `v₀, …, v_{N-1}`, on which `H vᵢ = (α/k + N - 1 - 2i) vᵢ`,
`F vᵢ = vᵢ₊₁` (and `F v_{N-1} = 0`), `E vᵢ = [i][α/k + N - i] vᵢ₋₁` (and `E v₀ = 0`), where
`[x] = (q^x - q^{-x})/(q - q⁻¹)`, and `K^{±1} vᵢ = q^{±(α/k + N - 1 - 2i)} vᵢ`.

The name follows the generic case. No condition is put on `α`, so this is `V_α` also at the special
values of `α` where it is reducible, such as `typical 3 1 1`.

See more: korinman-stated-skein-survey p.41
Convention: `N` and `k` are not restricted: `qˣ` is `exp(2πikx/N)`, which is `1` for `N = 0`, the quotient `α/k` is `0` for `k = 0`, and the coefficient of `E` is `0` when `q = q⁻¹`, all three by division by zero; none of these occurs for `N ≥ 3` odd and `k` coprime to `N`, the case of the source. -/
noncomputable abbrev typical (N : ℕ) (k : ℤ) (α : ℂ) : OddWeightModule.{0} N k where
  carrier := Fin N → ℂ
  ρ := oddTypicalRep N k (α / k + N - 1)
  iSup_eigenspace := by
    refine eq_top_iff.mpr fun v _ => ?_
    rw [pi_eq_sum_univ v]
    refine sum_mem fun j _ => Submodule.smul_mem _ _ ?_
    refine Submodule.mem_iSup_of_mem (α / k + N - 1 - 2 * ((j : ℕ) : ℂ))
      (Module.End.mem_eigenspace_iff.mpr ?_)
    funext l
    by_cases hjl : j = l <;>
      simp only [oddTypicalRep, Restricted.gen, RingQuot.liftAlgHom_mkAlgHom_apply,
        FreeAlgebra.lift_ι_apply, oddTypicalAction, hjl, LinearMap.pi_apply,
        LinearMap.smul_apply, LinearMap.coe_proj, Function.eval, ↓reduceIte, smul_eq_mul, mul_one,
        mul_zero, Pi.smul_apply]
  k_eq_qPow := by
    intro ν v hv
    rw [Module.End.mem_eigenspace_iff] at hv
    funext l
    have hl := congr_fun hv l
    simp only [oddTypicalRep, Restricted.gen, RingQuot.liftAlgHom_mkAlgHom_apply,
      FreeAlgebra.lift_ι_apply, Pi.smul_apply, smul_eq_mul] at hl ⊢
    change (α / k + N - 1 - 2 * ((l : ℕ) : ℂ)) * v l = ν * v l at hl
    change oddQPow N k (α / k + N - 1 - 2 * ((l : ℕ) : ℂ)) * v l = oddQPow N k ν * v l
    rcases eq_or_ne (v l) 0 with h0 | h0
    · rw [h0, mul_zero, mul_zero]
    · rw [mul_right_cancel₀ h0 hl]

end OddWeightModule

end QuantumSl2
