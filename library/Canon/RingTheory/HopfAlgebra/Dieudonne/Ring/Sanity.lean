import Canon.RingTheory.HopfAlgebra.Dieudonne.Ring
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller

noncomputable section

universe u

open CategoryTheory Limits DieudonneRing

namespace DieudonneRing

variable {p : ℕ} [Fact p.Prime] {κ : Type u} [CommRing κ] [CharP κ p]

variable (p κ) in
/-- The action of `D_κ` on `κ`: `λ ↦ λ₀ ·`, `F ↦ x ↦ x^p`, `V ↦ 0`. -/
def frobRep : DieudonneRing p κ →+* Module.End ℤ κ :=
  lift ((Algebra.lmul ℤ κ).toRingHom.comp WittVector.constantCoeff)
    (frobenius κ p).toAddMonoidHom.toIntLinearMap 0
    (by rw [mul_zero]; ext x; simp [Module.End.natCast_apply])
    (by rw [zero_mul]; ext x; simp [Module.End.natCast_apply])
    (fun c => by
      ext x
      simp [Module.End.mul_apply, Algebra.coe_lmul_eq_mul, frobenius_def, mul_pow,
        WittVector.coeff_frobenius_charP])
    (fun c => by simp)

/-- `κ_F`: the `D_κ`-module `κ` with `F` the Frobenius and `V = 0`. -/
def KF (_p : ℕ) (κ : Type u) : Type u := κ

instance : AddCommGroup (KF p κ) := inferInstanceAs (AddCommGroup κ)

instance : Module (DieudonneRing p κ) (KF p κ) := Module.compHom κ (frobRep p κ)

/-- `V` acts by `0` on `κ_F`. -/
theorem KF.V_smul (x : KF p κ) : V p κ • x = 0 := by
  change frobRep p κ (V p κ) x = 0
  rw [show frobRep p κ (V p κ) = 0 from lift_V_apply _ _ _ _ _ _ _]
  rfl

/-- `F` acts by the Frobenius on `κ_F`. -/
theorem KF.F_smul (x : KF p κ) : F p κ • x = (frobenius κ p x : κ) := by
  change frobRep p κ (F p κ) x = _
  rw [show frobRep p κ (F p κ) = _ from lift_F_apply _ _ _ _ _ _ _]
  rfl

/-- `λ` acts by `λ₀` on `κ_F`. -/
theorem KF.ι_smul (c : WittVector p κ) (x : KF p κ) :
    ι c • x = (fun y : κ => c.coeff 0 * y) x := by
  change frobRep p κ (ι c) x = _
  rw [show frobRep p κ (ι c) = _ from lift_ι_apply _ _ _ _ _ _ _ _]
  rfl

variable (p κ) in
/-- The element `1` of `κ_F`. -/
def kfOne : KF p κ := (1 : κ)

/-- `φ(τ(x)) = τ(x^p)`.
Catalogue: ht-not-ring-of-p-typical-witt-vectors. -/
theorem frobenius_teichmuller (x : κ) :
    WittVector.frobenius (WittVector.teichmuller p x) = WittVector.teichmuller p (x ^ p) := by
  ext n
  rw [WittVector.coeff_frobenius_charP]
  rcases n with _ | n
  · rw [WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero]
  · rw [WittVector.teichmuller_coeff_pos (p := p) _ _ n.succ_pos,
      WittVector.teichmuller_coeff_pos (p := p) _ _ n.succ_pos,
      zero_pow (Fact.out : p.Prime).ne_zero]

/-- For `κ = 𝔽_p` (`φ = id`), the Dieudonné ring is commutative.
Catalogue: ht-def-dieudonn-ring. -/
theorem mul_comm_zmod (x y : DieudonneRing p (ZMod p)) : x * y = y * x := by
  let g : Gen p (ZMod p) → DieudonneRing p (ZMod p) := fun a =>
    RingQuot.mkAlgHom ℤ (Rel p (ZMod p)) (FreeAlgebra.ι ℤ a)
  have hc (c : WittVector p (ZMod p)) : Commute (g .F) (g (.coeff c)) := by
    have := RingQuot.mkAlgHom_rel ℤ (Rel.F_mul_coeff (p := p) (κ := ZMod p) c)
    rwa [map_mul, map_mul, WittVector.frobenius_zmodp] at this
  have hv (c : WittVector p (ZMod p)) : Commute (g (.coeff c)) (g .V) := by
    have := RingQuot.mkAlgHom_rel ℤ (Rel.coeff_mul_V (p := p) (κ := ZMod p) c)
    rwa [map_mul, map_mul, WittVector.frobenius_zmodp] at this
  have hFV : Commute (g .F) (g .V) := by
    have h1 := RingQuot.mkAlgHom_rel ℤ (Rel.F_mul_V (p := p) (κ := ZMod p))
    have h2 := RingQuot.mkAlgHom_rel ℤ (Rel.V_mul_F (p := p) (κ := ZMod p))
    rw [map_mul] at h1 h2
    exact h1.trans h2.symm
  have hcc (c c' : WittVector p (ZMod p)) : Commute (g (.coeff c)) (g (.coeff c')) := by
    change ι c * ι c' = ι c' * ι c
    rw [← map_mul, ← map_mul, mul_comm]
  have hg (a b : Gen p (ZMod p)) : Commute (g a) (g b) := by
    rcases a with c | _ | _ <;> rcases b with c' | _ | _
    · exact hcc c c'
    · exact (hc c).symm
    · exact hv c
    · exact hc c'
    · exact Commute.refl _
    · exact hFV
    · exact (hv c').symm
    · exact hFV.symm
    · exact Commute.refl _
  have key (a : FreeAlgebra ℤ (Gen p (ZMod p))) (b : Gen p (ZMod p)) :
      Commute (RingQuot.mkAlgHom ℤ (Rel p (ZMod p)) a) (g b) := by
    induction a using FreeAlgebra.induction with
    | grade0 r => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_left r _
    | grade1 a => exact hg a b
    | mul a a' ha ha' => rw [map_mul]; exact ha.mul_left ha'
    | add a a' ha ha' => rw [map_add]; exact ha.add_left ha'
  refine Commute.eq ?_
  obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective ℤ (Rel p (ZMod p)) x
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective ℤ (Rel p (ZMod p)) y
  change Commute (RingQuot.mkAlgHom ℤ (Rel p (ZMod p)) x)
    (RingQuot.mkAlgHom ℤ (Rel p (ZMod p)) y)
  induction y using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact (Algebra.commute_algebraMap_left r _).symm
  | grade1 b => exact key x b
  | mul a a' ha ha' => rw [map_mul]; exact ha.mul_right ha'
  | add a a' ha ha' => rw [map_add]; exact ha.add_right ha'

/-- `D_{𝔽_p}` is not the zero ring: it acts on `κ_F`.
Catalogue: ht-def-dieudonn-ring. -/
theorem nontrivial_zmod : Nontrivial (DieudonneRing p (ZMod p)) :=
  (frobRep p (ZMod p)).domain_nontrivial

/-- `κ_F` (`V = 0`) is `V`-nilpotent.
Catalogue: ht-def-v-nilpotent-dieudonn-module. -/
theorem isVNilpotent_KF : IsVNilpotent p κ (KF p κ) :=
  fun x => ⟨1, by rw [pow_one, KF.V_smul]⟩

/-- `κ_F` is an object of `LMod^Nil_{D_κ/p}`: `V`-nilpotent and killed by `p`.
Catalogue: ht-def-dieudonn-ring-mod-p-n-and-its-category-of-v-nilpotent-module. -/
theorem KF_mem_lModNilModP_one :
    ∃ X : LModNilModP p κ 1, X.obj = ModuleCat.of (DieudonneRing p κ) (KF p κ) :=
  ⟨⟨ModuleCat.of _ (KF p κ), fun x => by rw [pow_one, ← F_mul_V, mul_smul, KF.V_smul, smul_zero],
    isVNilpotent_KF⟩, rfl⟩

/-- For `κ` nontrivial, `κ_F` is not an object of `LMod^Nil_{D_κ/p⁰}` (`p⁰ = 1` kills only `0`).
Catalogue: ht-def-dieudonn-ring-mod-p-n-and-its-category-of-v-nilpotent-module. -/
theorem KF_not_mem_lModNilModP_zero [Nontrivial κ] :
    ¬ ∃ X : LModNilModP p κ 0, X.obj = ModuleCat.of (DieudonneRing p κ) (KF p κ) := by
  rintro ⟨⟨N, hN⟩, rfl⟩
  have h := hN.1 (kfOne p κ)
  rw [pow_zero, one_smul] at h
  exact one_ne_zero (α := κ) h

/-- Multiplication `κ_F × κ_F → κ_F` is not a pairing
(`F μ(x, Vy) = 0 ≠ x^p y = μ(Fx, y)`).
Catalogue: ht-def-pairing-of-dieudonn-modules. -/
theorem not_exists_pairing_mul_KF :
    ¬ ∃ μ : Pairing p (ZMod p) (KF p (ZMod p)) (KF p (ZMod p)) (KF p (ZMod p)),
      ∀ x y : ZMod p, μ.toFun x y = (x * y : ZMod p) := by
  rintro ⟨μ, hμ⟩
  have h := μ.F_smul_V_right (1 : ZMod p) (1 : ZMod p)
  change frobRep p (ZMod p) (F p (ZMod p)) (μ.toFun (kfOne p (ZMod p))
    (frobRep p (ZMod p) (V p (ZMod p)) 1)) =
      μ.toFun (frobRep p (ZMod p) (F p (ZMod p)) 1) (kfOne p (ZMod p)) at h
  rw [show frobRep p (ZMod p) (V p (ZMod p)) = 0 from lift_V_apply _ _ _ _ _ _ _,
    show frobRep p (ZMod p) (F p (ZMod p)) = _ from lift_F_apply _ _ _ _ _ _ _] at h
  simp [hμ, kfOne] at h

/-- The induced map is `(x, ȳ) ↦ μ(x, y)`.
Catalogue: ht-con-induced-map-on-v-torsion-and-f-coinvariants-from-a-pairing. -/
theorem Pairing.vTorsionCoinv_mk {M M' M'' : Type*} [AddCommGroup M]
    [Module (DieudonneRing p κ) M] [AddCommGroup M'] [Module (DieudonneRing p κ) M']
    [AddCommGroup M''] [Module (DieudonneRing p κ) M''] (μ : Pairing p κ M M' M'')
    (x : (DistribSMul.toAddMonoidHom M (V p κ)).ker) (y : M') :
    (μ.vTorsionCoinv x (QuotientAddGroup.mk y) : M'') = μ.toFun x y := rfl

/-- Naturality in the target: for a `D_κ`-linear `g : M'' → N`, the map induced by `g ∘ μ` is
`g` composed with the map induced by `μ`.
Catalogue: ht-con-induced-map-on-v-torsion-and-f-coinvariants-from-a-pairing. -/
theorem Pairing.vTorsionCoinv_compr₂ {M M' M'' N : Type*} [AddCommGroup M]
    [Module (DieudonneRing p κ) M] [AddCommGroup M'] [Module (DieudonneRing p κ) M']
    [AddCommGroup M''] [Module (DieudonneRing p κ) M''] [AddCommGroup N]
    [Module (DieudonneRing p κ) N] (μ : Pairing p κ M M' M'')
    (g : M'' →ₗ[DieudonneRing p κ] N) (x : (DistribSMul.toAddMonoidHom M (V p κ)).ker)
    (y : M' ⧸ (DistribSMul.toAddMonoidHom M' (F p κ)).range) :
    ((μ.compr₂ g).vTorsionCoinv x y : N) = g (μ.vTorsionCoinv x y) := by
  induction y using QuotientAddGroup.induction_on
  rfl

section Tensor

variable {M M' M'' : Type*} [AddCommGroup M] [Module (DieudonneRing p κ) M] [AddCommGroup M']
  [Module (DieudonneRing p κ) M'] [AddCommGroup M''] [Module (DieudonneRing p κ) M'']

/-- Every pairing factors through `μ₀` by a `D_κ`-linear map.
Catalogue: ht-con-universal-pairing-tensor-product-of-dieudonn-modules. -/
theorem exists_tensor_lift (μ : Pairing p κ M M' M'') :
    ∃ f : Tensor p κ M M' →ₗ[DieudonneRing p κ] M'',
      ∀ x y, f ((tensorPairing p κ M M').toFun x y) = μ.toFun x y := by
  refine ⟨Submodule.liftQ _ (Finsupp.linearCombination (DieudonneRing p κ)
    fun xy : M × M' => μ.toFun xy.1 xy.2) ?_, fun x y => ?_⟩
  · rw [Submodule.span_le]
    rintro _ h
    cases h <;>
      simp [map_add, μ.map_smul_left, μ.map_smul_right, μ.V_smul, μ.F_smul_V_right,
        μ.F_smul_V_left]
  · change Finsupp.linearCombination _ _ (Finsupp.single (x, y) 1) = _
    simp

/-- `D_κ`-linear maps out of `M ⊗~ M'` agreeing on `μ₀` are equal.
Catalogue: ht-con-universal-pairing-tensor-product-of-dieudonn-modules. -/
theorem tensor_hom_ext {f g : Tensor p κ M M' →ₗ[DieudonneRing p κ] M''}
    (h : ∀ x y, f ((tensorPairing p κ M M').toFun x y) =
      g ((tensorPairing p κ M M').toFun x y)) :
    f = g := by
  refine Submodule.linearMap_qext _ (Finsupp.lhom_ext fun xy d => ?_)
  have : (Finsupp.single xy d : (M × M') →₀ DieudonneRing p κ) =
      d • Finsupp.single xy 1 := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  simp only [LinearMap.comp_apply, this, map_smul]
  congr 1
  exact h xy.1 xy.2

/-- The braiding is symmetric: the inverse of `M ⊗~ M' ≅ M' ⊗~ M` is `M' ⊗~ M ≅ M ⊗~ M'`.
Catalogue: ht-con-symmetric-monoidal-structure-on-dieudonn-modules-with-unit-w. -/
theorem Tensor.comm_symm : (Tensor.comm M M' : Tensor p κ M M' ≃ₗ[DieudonneRing p κ] _).symm =
    Tensor.comm M' M :=
  rfl

end Tensor

section Unit

variable [PerfectRing κ p]

/-- `F = pφ` on the unit: `F · 1 = p`.
Catalogue: ht-con-symmetric-monoidal-structure-on-dieudonn-modules-with-unit-w. -/
theorem F_smul_unitOne : F p κ • unitOne p κ = ((p : WittVector p κ) : UnitModule p κ) := by
  change unitAction p κ (F p κ) (1 : WittVector p κ) = (p : WittVector p κ)
  simp only [unitAction]
  rw [lift_F_apply]
  simp [Module.End.mul_apply, Module.End.natCast_apply]

/-- `V = φ⁻¹` on the unit: `V · 1 = 1` (so the unit is not `V`-nilpotent).
Catalogue: ht-con-symmetric-monoidal-structure-on-dieudonn-modules-with-unit-w. -/
theorem V_smul_unitOne : V p κ • unitOne p κ = unitOne p κ := by
  change unitAction p κ (V p κ) (1 : WittVector p κ) = (1 : WittVector p κ)
  simp only [unitAction]
  rw [lift_V_apply]
  simp

/-- The unit `W(𝔽_p)` is not `V`-nilpotent (`V^n · 1 = 1`).
Catalogue: ht-def-v-nilpotent-dieudonn-module. -/
theorem not_isVNilpotent_unitModule : ¬ IsVNilpotent p (ZMod p) (UnitModule p (ZMod p)) := by
  intro h
  obtain ⟨n, hn⟩ := h (unitOne p (ZMod p))
  have hV (m : ℕ) : V p (ZMod p) ^ m • unitOne p (ZMod p) = unitOne p (ZMod p) := by
    induction m with
    | zero => rw [pow_zero, one_smul]
    | succ m ih => rw [pow_succ, mul_smul, V_smul_unitOne, ih]
  exact one_ne_zero (show (1 : WittVector p (ZMod p)) = 0 from (hV n).symm.trans hn)

/-- For `κ` perfect with `a^p ≠ a`, `D_κ` is not commutative: `F` does not commute with `τ(a)`.
Catalogue: ht-def-dieudonn-ring. -/
theorem F_mul_ι_teichmuller_ne {κ : Type u} [Field κ] [CharP κ p] [PerfectRing κ p] (a : κ)
    (ha : a ^ p ≠ a) :
    F p κ * ι (WittVector.teichmuller p a) ≠ ι (WittVector.teichmuller p a) * F p κ := by
  intro h
  have h' := congrArg (fun r => unitAction p κ r 1) h
  simp only [map_mul, Module.End.mul_apply, unitAction_ι, unitAction_F, mul_one, map_one] at h'
  rw [frobenius_teichmuller, mul_comm (WittVector.teichmuller p a)] at h'
  have hp : (p : WittVector p κ) ≠ 0 := by
    intro h0
    have := WittVector.coeff_p_one (p := p) (R := κ)
    rw [h0, WittVector.zero_coeff] at this
    exact zero_ne_one this
  have := congrArg (fun w => WittVector.coeff w 0) (mul_left_cancel₀ hp h')
  simp only [WittVector.teichmuller_coeff_zero] at this
  exact ha this

/-- `W(κ)/pⁿ` is killed by `pⁿ`.
Catalogue: ht-def-dieudonn-ring-mod-p-n-and-its-category-of-v-nilpotent-module. -/
theorem unitModuleModP_killed (n : ℕ) (y : UnitModuleModP p κ n) :
    (p : DieudonneRing p κ) ^ n • y = 0 := by
  induction y using Submodule.Quotient.induction_on with | H x => ?_
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span ⟨x, rfl⟩

/-- `W(κ)/p⁰` is zero.
Catalogue: ht-def-dieudonn-ring-mod-p-n-and-its-category-of-v-nilpotent-module. -/
theorem subsingleton_unitModuleModP_zero : Subsingleton (UnitModuleModP p κ 0) :=
  have h (z : UnitModuleModP p κ 0) : z = 0 :=
    (one_smul (DieudonneRing p κ) z).symm.trans
      ((congrArg (· • z) (pow_zero (p : DieudonneRing p κ)).symm).trans (unitModuleModP_killed 0 z))
  ⟨fun y y' => (h y).trans (h y').symm⟩

/-- `W(𝔽_p)/p` is not zero: by the unitor of `LMod_{D/p}` it would make `κ_F ≅ W(𝔽_p)/p ⊗~ κ_F`
zero.
Catalogue: ht-def-dieudonn-ring-mod-p-n-and-its-category-of-v-nilpotent-module. -/
theorem nontrivial_unitModuleModP_one : Nontrivial (UnitModuleModP p (ZMod p) 1) := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  have hKF : ∀ x : KF p (ZMod p), (p : DieudonneRing p (ZMod p)) ^ 1 • x = 0 := fun x => by
    rw [pow_one, ← F_mul_V, mul_smul, KF.V_smul, smul_zero]
  have hT : (LinearMap.id : Tensor p (ZMod p) (UnitModuleModP p (ZMod p) 1) (KF p (ZMod p)) →ₗ[_] _)
      = 0 := Tensor.ext fun c y => by
    rw [LinearMap.id_apply, LinearMap.zero_apply, Subsingleton.elim c 0, map_zero,
      AddMonoidHom.zero_apply]
  have h1 := (Tensor.lidModP p (ZMod p) hKF).apply_symm_apply (kfOne p (ZMod p))
  rw [show (Tensor.lidModP p (ZMod p) hKF).symm (kfOne p (ZMod p)) = 0 from
    LinearMap.congr_fun hT _, map_zero] at h1
  exact one_ne_zero (α := ZMod p) h1.symm

end Unit

/-- `D_κ/p⁰` is the zero ring.
Catalogue: ht-def-dieudonn-ring-mod-p-n-and-its-category-of-v-nilpotent-module. -/
theorem subsingleton_modP_zero : Subsingleton (ModP p κ 0) := by
  refine subsingleton_of_zero_eq_one ?_
  have := RingQuot.mkRingHom_rel (r := fun a b : DieudonneRing p κ =>
    a = (p : DieudonneRing p κ) ^ 0 ∧ b = 0) ⟨rfl, rfl⟩
  rw [pow_zero, map_one, map_zero] at this
  exact this.symm

/-- `D_{𝔽_p}/p` is not the zero ring (it acts on `κ_F`, where `p = 0`).
Catalogue: ht-def-dieudonn-ring-mod-p-n-and-its-category-of-v-nilpotent-module. -/
theorem nontrivial_modP_one : Nontrivial (ModP p (ZMod p) 1) := by
  let ρ : ModP p (ZMod p) 1 →+* Module.End ℤ (ZMod p) :=
    RingQuot.lift ⟨frobRep p (ZMod p), by
    rintro _ _ ⟨rfl, rfl⟩
    ext x
    simp [Module.End.natCast_apply]⟩
  exact ρ.domain_nontrivial

section Field

variable (k : Type u) [Field k] [CharP k p] [PerfectRing k p]

/-- `σ` on `K/A` is induced by `σ` on `K`.
Catalogue: ht-con-duality-of-d-modules-and-the-dieudonn-module-m-n-for-n-in-n. -/
theorem frobeniusQuot_mk (x : FractionRing (WittVector p k)) :
    frobeniusQuot p k (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (WittVector.FractionRing.frobenius p k x) := rfl

/-- The dual of the zero module is zero.
Catalogue: ht-con-duality-of-d-modules-and-the-dieudonn-module-m-n-for-n-in-n. -/
theorem subsingleton_dual_punit (d : Dual p k PUnit.{u + 1}) : Subsingleton d.dual := by
  refine ⟨fun χ χ' => ?_⟩
  obtain ⟨χ₀, -, h⟩ := d.existsUnique 0 (fun _ _ => by simp)
  have hz : ∀ χ, d.eval χ = 0 := fun χ => AddMonoidHom.ext fun m => by
    rw [Subsingleton.elim m 0, map_zero, AddMonoidHom.zero_apply]
  exact (h χ (hz χ)).trans (h χ' (hz χ')).symm

/-- On the dual `κ_F* = Mod_A(κ_F, K/A)` constructed by `dualOf`, `F` acts by `0`:
`(Fχ)(m) = σ(χ(Vm))` and `V = 0` on `κ_F`.
Catalogue: ht-con-duality-of-d-modules-and-the-dieudonn-module-m-n-for-n-in-n. -/
theorem F_smul_dualOf_KF (χ : (dualOf p k (KF p k)).dual) : F p k • χ = 0 := by
  apply (dualOf p k (KF p k)).existsUnique ((dualOf p k (KF p k)).eval (F p k • χ))
    (fun c m => (dualOf p k (KF p k)).eval_smul_right c _ m) |>.unique rfl
  ext m
  rw [(dualOf p k (KF p k)).eval_F, KF.V_smul, map_zero, map_zero, map_zero,
    AddMonoidHom.zero_apply]

end Field

end DieudonneRing

end
