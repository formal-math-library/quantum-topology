import Canon.RingTheory.HopfAlgebra.Spherical
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.RingTheory.TensorProduct.Maps

universe u

open Complex TensorProduct

namespace QuantumSl2

/-- The power `q ^ x = exp (π i x / r)` of `q = exp (π i / r)`, for a complex exponent `x`.

See more: bcgp-non-semisimple-tqft p.6
Convention: any natural number `r` is allowed; at `r = 0`, outside the sources' range `r ≥ 2`, the quotient is `0` and the value is `1`. -/
noncomputable def qPow (r : ℕ) (x : ℂ) : ℂ := exp (Real.pi * I * x / r)

noncomputable def qBracket (r : ℕ) (x : ℂ) : ℂ := qPow r x - qPow r (-x)

noncomputable def qRootUnit (r : ℕ) : ℂˣ := Units.mk0 (qPow r 1) (show qPow r 1 ≠ 0 from exp_ne_zero _)

theorem isPrimitiveRoot_qRootUnit {r : ℕ} (hr : r ≠ 0) :
    IsPrimitiveRoot ((qRootUnit r : ℂˣ) : ℂ) (2 * r) := by
  have hpow (l : ℕ) : ((qRootUnit r : ℂˣ) : ℂ) ^ l = exp ((Real.pi * l / r : ℝ) * I) := by
    rw [qRootUnit, Units.val_mk0, qPow, ← exp_nat_mul]
    congr 1
    push_cast
    ring
  refine IsPrimitiveRoot.mk_of_lt _ (by omega) ?_ fun l hl0 hl h => ?_
  · rw [hpow]
    have hr' : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr
    rw [show (Real.pi * ((2 * r : ℕ) : ℝ) / r : ℝ) = 2 * Real.pi by push_cast; field_simp]
    push_cast
    exact exp_two_pi_mul_I
  · rw [hpow] at h
    have hre := congrArg Complex.re h
    rw [exp_ofReal_mul_I_re, one_re] at hre
    have hr0 : (0 : ℝ) < r := by exact_mod_cast Nat.pos_of_ne_zero hr
    have hlt : Real.pi * l / r < 2 * Real.pi := by
      rw [div_lt_iff₀ hr0]
      have : (l : ℝ) < 2 * r := by exact_mod_cast hl
      nlinarith [Real.pi_pos]
    have hpos : 0 < Real.pi * l / r := by
      have : (0 : ℝ) < l := by exact_mod_cast hl0
      positivity
    have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith) hlt).mp hre
    linarith

structure WeightModule (r : ℕ) where
  carrier : Type u
  [instAddCommGroup : AddCommGroup carrier]
  [instModule : Module ℂ carrier]
  [instFiniteDimensional : FiniteDimensional ℂ carrier]
  ρ : Restricted ℂ (qRootUnit r) r →ₐ[ℂ] Module.End ℂ carrier
  iSup_eigenspace : ⨆ μ : ℂ, (ρ (Restricted.gen .H)).eigenspace μ = ⊤
  k_eq_qPow : ∀ μ : ℂ, ∀ v ∈ (ρ (Restricted.gen .H)).eigenspace μ,
    ρ (Restricted.gen .K) v = qPow r μ • v

namespace WeightModule

attribute [instance] instAddCommGroup instModule instFiniteDimensional

variable {r : ℕ}

instance : CoeSort (WeightModule.{u} r) (Type u) := ⟨carrier⟩

def weights (M : WeightModule.{u} r) : Set ℂ :=
  {μ | (M.ρ (Restricted.gen .H)).HasEigenvalue μ}

@[ext]
structure Hom (M N : WeightModule.{u} r) where
  toLinearMap : M →ₗ[ℂ] N
  comm : ∀ a, toLinearMap ∘ₗ M.ρ a = N.ρ a ∘ₗ toLinearMap

instance : CategoryTheory.Category (WeightModule.{u} r) where
  Hom := Hom
  id M := ⟨LinearMap.id, fun a => by rw [LinearMap.id_comp, LinearMap.comp_id]⟩
  comp f g := ⟨g.toLinearMap ∘ₗ f.toLinearMap, fun a => by
    rw [LinearMap.comp_assoc, f.comm, ← LinearMap.comp_assoc, g.comm, LinearMap.comp_assoc]⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

instance instZeroHom (M N : WeightModule.{u} r) : Zero (M ⟶ N) :=
  ⟨⟨0, fun a => by rw [LinearMap.zero_comp, LinearMap.comp_zero]⟩⟩

instance instAddHom (M N : WeightModule.{u} r) : Add (M ⟶ N) :=
  ⟨fun f g => ⟨f.toLinearMap + g.toLinearMap, fun a => by
    rw [LinearMap.add_comp, LinearMap.comp_add, f.comm, g.comm]⟩⟩

instance instNegHom (M N : WeightModule.{u} r) : Neg (M ⟶ N) :=
  ⟨fun f => ⟨-f.toLinearMap, fun a => by rw [LinearMap.neg_comp, LinearMap.comp_neg, f.comm]⟩⟩

instance instSubHom (M N : WeightModule.{u} r) : Sub (M ⟶ N) :=
  ⟨fun f g => ⟨f.toLinearMap - g.toLinearMap, fun a => by
    rw [LinearMap.sub_comp, LinearMap.comp_sub, f.comm, g.comm]⟩⟩

instance instSMulHom (M N : WeightModule.{u} r) {S : Type*} [Semiring S] [Module S N]
    [SMulCommClass ℂ S N] [LinearMap.CompatibleSMul N N S ℂ] : SMul S (M ⟶ N) :=
  ⟨fun c f => ⟨c • f.toLinearMap, fun a => by
    rw [LinearMap.smul_comp, LinearMap.comp_smul, f.comm]⟩⟩

instance instAddCommGroupHom (M N : WeightModule.{u} r) : AddCommGroup (M ⟶ N) :=
  Function.Injective.addCommGroup Hom.toLinearMap (fun _ _ => Hom.ext) rfl (fun _ _ => rfl)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance instModuleHom (M N : WeightModule.{u} r) : Module ℂ (M ⟶ N) :=
  Function.Injective.module ℂ ⟨⟨Hom.toLinearMap, rfl⟩, fun _ _ => rfl⟩ (fun _ _ => Hom.ext)
    fun _ _ => rfl

instance instPreadditive : CategoryTheory.Preadditive (WeightModule.{u} r) where
  add_comp _ _ _ _ _ _ := Hom.ext (LinearMap.comp_add _ _ _)
  comp_add _ _ _ _ _ _ := Hom.ext (LinearMap.add_comp _ _ _)

instance instLinear : CategoryTheory.Linear ℂ (WeightModule.{u} r) where
  smul_comp _ _ _ _ _ _ := Hom.ext (LinearMap.comp_smul _ _ _)
  comp_smul _ _ _ _ _ _ := Hom.ext (LinearMap.smul_comp _ _ _)

def IsHomogeneous (M : WeightModule.{u} r) (α : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) : Prop :=
  ∀ μ ∈ M.weights, (μ : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = α

abbrev Component (r : ℕ) (α : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) : Type (u + 1) :=
  CategoryTheory.ObjectProperty.FullSubcategory fun M : WeightModule.{u} r => M.IsHomogeneous α

/-- The tensor product of weight modules: the restricted unrolled quantum group acts on `M ⊗ N`
through the coproduct `Δ E = 1 ⊗ E + E ⊗ K`, `Δ F = K⁻¹ ⊗ F + F ⊗ 1`, `Δ K = K ⊗ K`,
`Δ H = H ⊗ 1 + 1 ⊗ H` of Costantino, Geer and Patureau-Mirand.

See more: bcgp-non-semisimple-tqft p.6
Convention: `Δ` is no choice: `HopfStructure` fixes its values on the generators to those of CGP, so for `r ≥ 2` it has exactly one term, `Restricted.hopfStructureExpPi r`, built in a file that imports this one and hence passed as an argument. Outside `r ≥ 2` it has at most one term. -/
noncomputable def tensorObj (Δ : Restricted.HopfStructure ℂ (qRootUnit r) r)
    (M N : WeightModule.{u} r) : WeightModule.{u} r :=
  let ρ : Restricted ℂ (qRootUnit r) r →ₐ[ℂ] Module.End ℂ (M ⊗[ℂ] N) :=
    Module.endTensorEndAlgHom.comp ((Algebra.TensorProduct.map M.ρ N.ρ).comp Δ.comul)
  have hpure : ∀ μ ν : ℂ, ∀ v ∈ (M.ρ (Restricted.gen .H)).eigenspace μ,
      ∀ w ∈ (N.ρ (Restricted.gen .H)).eigenspace ν, v ⊗ₜ w ∈
        (ρ (Restricted.gen .H)).eigenspace (μ + ν) ⊓
          (ρ (Restricted.gen .K)).eigenspace (qPow r (μ + ν)) := by
    intro μ ν v hv w hw
    have hK := M.k_eq_qPow μ v hv
    have hK' := N.k_eq_qPow ν w hw
    rw [Module.End.mem_eigenspace_iff] at hv hw
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, Module.End.mem_eigenspace_iff.mpr ?_⟩
    · simp only [ρ, AlgHom.comp_apply, Δ.comul_H, map_add, Algebra.TensorProduct.map_tmul,
        map_one, Module.endTensorEndAlgHom_apply, LinearMap.add_apply,
        AlgebraTensorModule.map_tmul, Module.End.one_apply, hv, hw, smul_tmul', tmul_smul,
        add_smul]
    · have hadd : qPow r (μ + ν) = qPow r μ * qPow r ν := by
        simp only [qPow]; rw [← exp_add]; congr 1; ring
      simp only [ρ, AlgHom.comp_apply, Δ.comul_K, Algebra.TensorProduct.map_tmul,
        Module.endTensorEndAlgHom_apply, AlgebraTensorModule.map_tmul, hK, hK', hadd,
        smul_tmul', tmul_smul, mul_smul]
      rw [smul_comm]
  have htop : ⨆ l : ℂ, (ρ (Restricted.gen .H)).eigenspace l ⊓
      (ρ (Restricted.gen .K)).eigenspace (qPow r l) = ⊤ := by
    refine eq_top_iff.mpr ?_
    rw [← TensorProduct.span_tmul_eq_top, Submodule.span_le]
    rintro _ ⟨v, w, rfl⟩
    have hv : v ∈ ⨆ μ, (M.ρ (Restricted.gen .H)).eigenspace μ :=
      M.iSup_eigenspace ▸ Submodule.mem_top
    have hw : w ∈ ⨆ ν, (N.ρ (Restricted.gen .H)).eigenspace ν :=
      N.iSup_eigenspace ▸ Submodule.mem_top
    refine Submodule.iSup_induction _ (motive := fun v => v ⊗ₜ w ∈ _) hv (fun μ v hv => ?_)
      (by rw [zero_tmul]; exact zero_mem _) fun v v' h h' => by rw [add_tmul]; exact add_mem h h'
    refine Submodule.iSup_induction _ (motive := fun w => v ⊗ₜ w ∈ _) hw
      (fun ν w hw => Submodule.mem_iSup_of_mem (μ + ν) (hpure μ ν v hv w hw))
      (by rw [tmul_zero]; exact zero_mem _) fun w w' h h' => by rw [tmul_add]; exact add_mem h h'
  { carrier := M ⊗[ℂ] N
    ρ := ρ
    iSup_eigenspace := top_unique (htop.ge.trans (iSup_mono fun _ => inf_le_left))
    k_eq_qPow := by
      intro l x hx
      have hx' : x ∈ ⨆ l : ℂ, (ρ (Restricted.gen .H)).eigenspace l ⊓
          (ρ (Restricted.gen .K)).eigenspace (qPow r l) := htop ▸ Submodule.mem_top
      rw [iSup_split_single _ l, Submodule.mem_sup] at hx'
      obtain ⟨a, ha, b, hb, rfl⟩ := hx'
      have hbE : b ∈ (ρ (Restricted.gen .H)).eigenspace l := by
        simpa only [add_sub_cancel_left] using sub_mem hx ha.1
      have hle : (⨆ (j) (_ : j ≠ l), (ρ (Restricted.gen .H)).eigenspace j ⊓
          (ρ (Restricted.gen .K)).eigenspace (qPow r j)) ≤
          ⨆ (j) (_ : j ≠ l), (ρ (Restricted.gen .H)).eigenspace j :=
        iSup₂_mono fun _ _ => inf_le_left
      obtain rfl := Submodule.disjoint_def.mp
        ((Module.End.eigenspaces_iSupIndep (ρ (Restricted.gen .H))) l) b hbE (hle hb)
      rw [add_zero]
      exact Module.End.mem_eigenspace_iff.mp ha.2 }

/-- The tensor product `f ⊗ g` of two morphisms of weight modules, `v ⊗ w ↦ f v ⊗ g w`, between
the tensor products of weight modules.

See more: bcgp-non-semisimple-tqft p.6
Convention: `Δ` is no choice: `HopfStructure` fixes its values on the generators to those of CGP, so for `r ≥ 2` it has exactly one term, `Restricted.hopfStructureExpPi r`, built in a file that imports this one and hence passed as an argument. Outside `r ≥ 2` it has at most one term. -/
noncomputable def tensorHom (Δ : Restricted.HopfStructure ℂ (qRootUnit r) r)
    {M M' N N' : WeightModule.{u} r} (f : M ⟶ M') (g : N ⟶ N') :
    tensorObj Δ M N ⟶ tensorObj Δ M' N' :=
  ⟨TensorProduct.map f.toLinearMap g.toLinearMap, fun a => by
    show TensorProduct.map f.toLinearMap g.toLinearMap ∘ₗ
        Module.endTensorEndAlgHom (Algebra.TensorProduct.map M.ρ N.ρ (Δ.comul a)) =
      Module.endTensorEndAlgHom (Algebra.TensorProduct.map M'.ρ N'.ρ (Δ.comul a)) ∘ₗ
        TensorProduct.map f.toLinearMap g.toLinearMap
    induction Δ.comul a using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.comp_zero, LinearMap.zero_comp]
    | tmul x y =>
      refine TensorProduct.ext' fun m n => ?_
      simp only [Algebra.TensorProduct.map_tmul, Module.endTensorEndAlgHom_apply,
        LinearMap.comp_apply, AlgebraTensorModule.map_tmul, TensorProduct.map_tmul]
      rw [← LinearMap.comp_apply f.toLinearMap, f.comm, ← LinearMap.comp_apply g.toLinearMap,
        g.comm, LinearMap.comp_apply, LinearMap.comp_apply]
    | add x y hx hy => simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, hx, hy]⟩

open Classical in
noncomputable def highestWeight (M : WeightModule.{u} r) : ℂ :=
  if h : ∃ μ ∈ M.weights, ∀ ν ∈ M.weights, ν.re ≤ μ.re then h.choose else 0

open Classical in
noncomputable def lowestWeight (M : WeightModule.{u} r) : ℂ :=
  if h : ∃ μ ∈ M.weights, ∀ ν ∈ M.weights, μ.re ≤ ν.re then h.choose else 0

end WeightModule

noncomputable def eCoeff (r : ℕ) (μ : ℂ) (m : ℕ) : ℂ :=
  qBracket r m * qBracket r (μ - m + 1) / qBracket r 1 ^ 2

theorem qBracket_one_ne_zero (r : ℕ) [r.AtLeastTwo] : qBracket r 1 ≠ 0 := by
  have hr2 : 2 ≤ r := Nat.AtLeastTwo.prop
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hr2' : (2 : ℝ) ≤ r := by exact_mod_cast hr2
  have hs : 0 < Real.sin (Real.pi / r) :=
    Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hr0)
      (div_lt_self Real.pi_pos (by linarith))
  have e : qBracket r 1 = 2 * (Real.sin (Real.pi / r) : ℂ) * I := by
    have h1 : (Real.pi : ℂ) * I * 1 / r = ((Real.pi / r : ℝ) : ℂ) * I := by push_cast; ring
    have h2 : (Real.pi : ℂ) * I * (-1) / r = ((-(Real.pi / r) : ℝ) : ℂ) * I := by push_cast; ring
    rw [qBracket, qPow, qPow, h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  rw [e]
  exact mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast hs.ne')) I_ne_zero

noncomputable def highestWeightAction (r : ℕ) (μ : ℂ) (n : ℕ) :
    GeneratorH → Module.End ℂ (Fin n → ℂ)
  | .E =>
    { toFun := fun v i => if h : (i : ℕ) + 1 < n then eCoeff r μ (i + 1) * v ⟨i + 1, h⟩ else 0
      map_add' := fun v w => by funext i; simp only [Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun a v => by
        funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
  | .F =>
    { toFun := fun v i => if h : (i : ℕ) = 0 then 0
        else v ⟨i - 1, (Nat.sub_le _ _).trans_lt i.isLt⟩
      map_add' := fun v w => by funext i; simp only [Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun a v => by
        funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
  | .K => LinearMap.pi fun i => qPow r (μ - 2 * ((i : ℕ) : ℂ)) • LinearMap.proj i
  | .Kinv => LinearMap.pi fun i => qPow r (-(μ - 2 * ((i : ℕ) : ℂ))) • LinearMap.proj i
  | .H => LinearMap.pi fun i => (μ - 2 * ((i : ℕ) : ℂ)) • LinearMap.proj i

noncomputable def highestWeightRep (r : ℕ) [r.AtLeastTwo] (μ : ℂ) (n : ℕ) (hn : n ≤ r)
    (h : ∃ k : ℤ, (n : ℂ) = k * r ∨ μ - n + 1 = k * r) :
    Restricted ℂ (qRootUnit r) r →ₐ[ℂ] Module.End ℂ (Fin n → ℂ) :=
  RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ (highestWeightAction r μ n), by
    have hadd : ∀ x y : ℂ, qPow r (x + y) = qPow r x * qPow r y := fun x y => by
      simp only [qPow]; rw [← exp_add]; congr 1; ring
    have hneg : ∀ x : ℂ, qPow r (-x) = (qPow r x)⁻¹ := fun x => by
      simp only [qPow]; rw [← exp_neg]; congr 1; ring
    have hsub : ∀ x y : ℂ, qPow r (x - y) = qPow r x * (qPow r y)⁻¹ := fun x y => by
      rw [sub_eq_add_neg, hadd, hneg]
    have hnat : ∀ m : ℕ, qPow r m = qPow r 1 ^ m := fun m => by
      simp only [qPow]; rw [← exp_nat_mul]; congr 1; ring
    have hmul2 : ∀ x : ℂ, qPow r (2 * x) = qPow r x ^ 2 := fun x => by rw [two_mul, hadd, sq]
    have hzero : qPow r 0 = 1 := by simp only [qPow, mul_zero, zero_div, exp_zero]
    have hQ : qPow r 1 ≠ 0 := exp_ne_zero _
    have hκ : qPow r μ ≠ 0 := exp_ne_zero _
    have hkr : ∀ k : ℤ, qBracket r (k * r) = 0 := by
      intro k
      have hr2 : 2 ≤ r := Nat.AtLeastTwo.prop
      have hr : (r : ℂ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
      have e : (Real.pi : ℂ) * I * ((k : ℂ) * r) / r =
          Real.pi * I * (-((k : ℂ) * r)) / r + k * (2 * Real.pi * I) := by
        rw [div_add' _ _ _ hr]; congr 1; ring
      rw [qBracket, sub_eq_zero, qPow, qPow, e, exp_add, exp_int_mul_two_pi_mul_I, mul_one]
    have hcn : eCoeff r μ n = 0 := by
      obtain ⟨k, hk | hk⟩ := h <;> simp only [eCoeff, hk, hkr, zero_mul, mul_zero, zero_div]
    have hc0 : eCoeff r μ 0 = 0 := by
      simp only [eCoeff, qBracket, CharP.cast_eq_zero, neg_zero, sub_self, zero_mul, zero_div]
    have hc : ∀ m : ℕ,
        eCoeff r μ (m + 1) - eCoeff r μ m = qBracket r (μ - 2 * m) / qBracket r 1 := by
      intro m
      have hD : qBracket r 1 ≠ 0 := qBracket_one_ne_zero r
      rw [eCoeff, eCoeff, ← sub_div, div_eq_div_iff (pow_ne_zero 2 hD) hD]
      simp only [qBracket, hneg, hadd, hsub, hnat, hmul2, Nat.cast_add, Nat.cast_one]
      field_simp
      ring
    have hE : ∀ (v : Fin n → ℂ) (i : Fin n), highestWeightAction r μ n .E v i =
        if h : (i : ℕ) + 1 < n then eCoeff r μ (i + 1) * v ⟨i + 1, h⟩ else 0 := fun _ _ => rfl
    have hF : ∀ (v : Fin n → ℂ) (i : Fin n), highestWeightAction r μ n .F v i =
        if h : (i : ℕ) = 0 then 0 else v ⟨i - 1, (Nat.sub_le _ _).trans_lt i.isLt⟩ :=
      fun _ _ => rfl
    have hH : ∀ (v : Fin n → ℂ) (i : Fin n),
        highestWeightAction r μ n .H v i = (μ - 2 * ((i : ℕ) : ℂ)) * v i := fun _ _ => rfl
    have hK : ∀ (v : Fin n → ℂ) (i : Fin n),
        highestWeightAction r μ n .K v i = qPow r (μ - 2 * ((i : ℕ) : ℂ)) * v i := fun _ _ => rfl
    have hKi : ∀ (v : Fin n → ℂ) (i : Fin n), highestWeightAction r μ n .Kinv v i =
        qPow r (-(μ - 2 * ((i : ℕ) : ℂ))) * v i := fun _ _ => rfl
    have hEF : ∀ (v : Fin n → ℂ) (i : Fin n), highestWeightAction r μ n .E
        (highestWeightAction r μ n .F v) i = eCoeff r μ (i + 1) * v i := by
      intro v i
      rw [hE]
      split_ifs with h
      · rw [hF]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, add_tsub_cancel_right,
          Fin.eta]
      · rw [show (i : ℕ) + 1 = n by have := i.isLt; omega, hcn, zero_mul]
    have hFE : ∀ (v : Fin n → ℂ) (i : Fin n), highestWeightAction r μ n .F
        (highestWeightAction r μ n .E v) i = eCoeff r μ i * v i := by
      intro v i
      rw [hF]
      split_ifs with h
      · rw [h, hc0, zero_mul]
      · rw [hE]
        simp only [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h), Fin.is_lt, ↓reduceDIte,
          Fin.eta]
    have hEpow : ∀ (k : ℕ) (v : Fin n → ℂ) (i : Fin n), n ≤ (i : ℕ) + k →
        (highestWeightAction r μ n .E ^ k) v i = 0 := by
      intro k
      induction k with
      | zero => intro v i hi; exact absurd i.isLt (by omega)
      | succ k ih =>
        intro v i hi
        rw [pow_succ', Module.End.mul_apply, hE]
        split_ifs with h
        · rw [ih _ ⟨_, h⟩ (show n ≤ (i : ℕ) + 1 + k by omega), mul_zero]
        · rfl
    have hFpow : ∀ (k : ℕ) (v : Fin n → ℂ) (i : Fin n), (i : ℕ) < k →
        (highestWeightAction r μ n .F ^ k) v i = 0 := by
      intro k
      induction k with
      | zero => intro v i hi; exact absurd hi (Nat.not_lt_zero _)
      | succ k ih =>
        intro v i hi
        rw [pow_succ', Module.End.mul_apply, hF]
        split_ifs with h
        · rfl
        · exact ih _ _ (show (i : ℕ) - 1 < k by omega)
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
        hKi, Nat.cast_add, Nat.cast_one, qRootUnit, Units.val_mk0]
      split_ifs
      · rw [show ∀ a b c w : ℂ, a * (b * (c * w)) = a * c * (b * w) from fun _ _ _ _ => by ring,
          ← hadd, ← hmul2]
        congr 2; ring
      · ring
    · refine LinearMap.ext fun v => funext fun i => ?_
      simp only [Module.End.mul_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, hF, hK,
        hKi, Units.val_inv_eq_inv_val, qRootUnit, Units.val_mk0]
      split_ifs with h
      · ring
      · rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr h), Nat.cast_one, ← mul_assoc, ← hadd,
          ← hneg, ← hmul2]
        congr 2; ring
    · refine LinearMap.ext fun v => funext fun i => ?_
      simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, hEF, hFE, hK, hKi, Units.val_inv_eq_inv_val, qRootUnit,
        Units.val_mk0]
      rw [← sub_mul, hc, qBracket, qBracket, hneg 1]
      ring
    · exact LinearMap.ext fun v => funext fun i => hEpow r v i (by have := i.isLt; omega)
    · exact LinearMap.ext fun v => funext fun i => hFpow r v i (by have := i.isLt; omega)⟩

namespace WeightModule

noncomputable def ofHighestWeight (r : ℕ) [r.AtLeastTwo] (μ : ℂ) (n : ℕ) (hn : n ≤ r)
    (h : ∃ k : ℤ, (n : ℂ) = k * r ∨ μ - n + 1 = k * r) : WeightModule.{0} r where
  carrier := Fin n → ℂ
  ρ := highestWeightRep r μ n hn h
  iSup_eigenspace := by
    refine eq_top_iff.mpr fun v _ => ?_
    rw [pi_eq_sum_univ v]
    refine sum_mem fun j _ => Submodule.smul_mem _ _ ?_
    refine Submodule.mem_iSup_of_mem (μ - 2 * ((j : ℕ) : ℂ))
      (Module.End.mem_eigenspace_iff.mpr ?_)
    funext l
    by_cases hjl : j = l <;>
      simp only [highestWeightRep, Restricted.gen, RingQuot.liftAlgHom_mkAlgHom_apply,
        FreeAlgebra.lift_ι_apply, highestWeightAction, hjl, LinearMap.pi_apply,
        LinearMap.smul_apply, LinearMap.coe_proj, Function.eval, ↓reduceIte, smul_eq_mul, mul_one,
        mul_zero, Pi.smul_apply]
  k_eq_qPow := by
    intro ν v hv
    rw [Module.End.mem_eigenspace_iff] at hv
    funext l
    have hl := congr_fun hv l
    simp only [highestWeightRep, Restricted.gen, RingQuot.liftAlgHom_mkAlgHom_apply,
      FreeAlgebra.lift_ι_apply, Pi.smul_apply, smul_eq_mul] at hl ⊢
    change (μ - 2 * ((l : ℕ) : ℂ)) * v l = ν * v l at hl
    change qPow r (μ - 2 * ((l : ℕ) : ℂ)) * v l = qPow r ν * v l
    rcases eq_or_ne (v l) 0 with h0 | h0
    · rw [h0, mul_zero, mul_zero]
    · rw [mul_right_cancel₀ h0 hl]

noncomputable def standardSimple (r : ℕ) [r.AtLeastTwo] (i : Fin r) : WeightModule.{0} r :=
  ofHighestWeight r (i : ℕ) ((i : ℕ) + 1) i.isLt ⟨0, Or.inr (by push_cast; ring)⟩

noncomputable def oneDim (r : ℕ) [r.AtLeastTwo] (k : ℤ) : WeightModule.{0} r :=
  ofHighestWeight r (k * r) 1 (Nat.one_le_iff_ne_zero.mpr (NeZero.ne r))
    ⟨k, Or.inr (by push_cast; ring)⟩

noncomputable def standardSimpleShift (r : ℕ) [r.AtLeastTwo] (i : Fin r) (k : ℤ) :
    WeightModule.{0} r :=
  ofHighestWeight r ((i : ℕ) + k * r) ((i : ℕ) + 1) i.isLt ⟨k, Or.inr (by push_cast; ring)⟩

end WeightModule

def typicalColours (r : ℕ) : Set ℂ :=
  (Set.range ((↑) : ℤ → ℂ))ᶜ ∪ {α | ∃ k : ℤ, α = k * r}

def weightSetH (r : ℕ) : Finset ℤ :=
  Finset.image (fun j : ℕ => 2 * (j : ℤ) - ((r : ℤ) - 1)) (Finset.range r)

def rPrime (r : ℕ) : ℕ := if r % 2 = 1 then r else r / 2

namespace WeightModule

noncomputable def typical (r : ℕ) [r.AtLeastTwo] (α : ℂ) (_hα : α ∈ typicalColours r) :
    WeightModule.{0} r :=
  ofHighestWeight r (α + r - 1) r le_rfl ⟨1, Or.inl (by push_cast; ring)⟩

noncomputable def sigmaPow (r : ℕ) [r.AtLeastTwo] (k : ℤ) : WeightModule.{0} r :=
  ofHighestWeight r (2 * k * rPrime r) 1 (Nat.one_le_iff_ne_zero.mpr (NeZero.ne r))
    ⟨if r % 2 = 1 then 2 * k else k, Or.inr (by
      unfold rPrime
      split_ifs with hr
      · push_cast; ring
      · have e : ((r / 2 : ℕ) : ℂ) * 2 = r := by
          exact_mod_cast Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero (by omega))
        push_cast
        linear_combination (k : ℂ) * e)⟩

end WeightModule

/-- The normalisation `(-1) ^ (r - 1) ∏ {j} / {β + r - j}`, the product over `1 ≤ j ≤ r - 1`.

See more: bcgp-non-semisimple-tqft p.7
Convention: it is written for every complex `β` and natural `r`; where a bracket in the denominator vanishes, outside the page's domain (an integer `β` that is no multiple of `r`), the field's `0⁻¹ = 0` makes the value `0`. -/
noncomputable def normalization (r : ℕ) (β : ℂ) : ℂ :=
  (-1) ^ (r - 1) * ∏ j ∈ Finset.Icc 1 (r - 1), qBracket r j / qBracket r (β + r - j)

end QuantumSl2
