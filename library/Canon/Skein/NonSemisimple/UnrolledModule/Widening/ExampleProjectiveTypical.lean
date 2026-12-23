import Canon.Skein.NonSemisimple.UnrolledModule
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Lagrange


universe u

open Complex Polynomial

namespace QuantumSl2.OddWeightModule.ExampleProjectiveTypical

variable {N : ℕ} {k : ℤ}


theorem qpow_add (x y : ℂ) : oddQPow N k (x + y) = oddQPow N k x * oddQPow N k y := by
  simp only [oddQPow]; rw [← exp_add]; congr 1; ring

theorem qpow_neg (x : ℂ) : oddQPow N k (-x) = (oddQPow N k x)⁻¹ := by
  simp only [oddQPow]; rw [← exp_neg]; congr 1; ring

theorem qpow_ne_zero (x : ℂ) : oddQPow N k x ≠ 0 := exp_ne_zero _

theorem coeff_step (μ : ℂ) (m : ℕ) :
    oddECoeff N k μ (m + 1) = oddECoeff N k μ m +
      (oddQPow N k 1 - (oddQPow N k 1)⁻¹)⁻¹ *
        (oddQPow N k (μ - 2 * (m : ℂ)) - (oddQPow N k (μ - 2 * (m : ℂ)))⁻¹) := by
  have hne : ∀ x, oddQPow N k x ≠ 0 := qpow_ne_zero
  have hnat : ∀ m : ℕ, oddQPow N k m = oddQPow N k 1 ^ m := fun m => by
    simp only [oddQPow]; rw [← exp_nat_mul]; congr 1; ring
  have hsub : ∀ x y : ℂ, oddQPow N k (x - y) = oddQPow N k x * (oddQPow N k y)⁻¹ := fun x y => by
    rw [sub_eq_add_neg, qpow_add, qpow_neg]
  have hmul2 : ∀ x : ℂ, oddQPow N k (2 * x) = oddQPow N k x ^ 2 := fun x => by
    rw [two_mul, qpow_add, sq]
  rcases eq_or_ne (oddQPow N k 1 - (oddQPow N k 1)⁻¹) 0 with hD | hD
  · simp only [oddECoeff, qpow_neg, hD, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      div_zero, inv_zero, zero_mul, add_zero]
  · rw [oddECoeff, oddECoeff]
    simp only [qpow_neg, qpow_add, hsub, hnat, hmul2, Nat.cast_add, Nat.cast_one]
    field_simp
    ring

theorem coeff_zero (μ : ℂ) : oddECoeff N k μ 0 = 0 := by
  simp only [oddECoeff, CharP.cast_eq_zero, neg_zero, sub_self, zero_mul, zero_div]


theorem mk_ι (g : GeneratorH) :
    RingQuot.mkAlgHom ℂ (RestrictedRel ℂ (oddQ N k) N) (FreeAlgebra.ι ℂ g) = Restricted.gen g :=
  rfl

theorem H_F (M : OddWeightModule.{u} N k) (v : M) :
    M.ρ (Restricted.gen .H) (M.ρ (Restricted.gen .F) v) =
      M.ρ (Restricted.gen .F) (M.ρ (Restricted.gen .H) v) -
        (2 : ℂ) • M.ρ (Restricted.gen .F) v := by
  have h := congrArg (fun a => M.ρ a v)
    (RingQuot.mkAlgHom_rel ℂ (RestrictedRel.hF (k := ℂ) (q := oddQ N k) (r := N)))
  simp only [map_sub, map_mul, map_neg, map_smul, mk_ι, Module.End.mul_apply,
    LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.smul_apply] at h
  rw [← sub_eq_zero] at h ⊢
  convert h using 1
  abel

theorem H_E (M : OddWeightModule.{u} N k) (v : M) :
    M.ρ (Restricted.gen .H) (M.ρ (Restricted.gen .E) v) =
      M.ρ (Restricted.gen .E) (M.ρ (Restricted.gen .H) v) +
        (2 : ℂ) • M.ρ (Restricted.gen .E) v := by
  have h := congrArg (fun a => M.ρ a v)
    (RingQuot.mkAlgHom_rel ℂ (RestrictedRel.hE (k := ℂ) (q := oddQ N k) (r := N)))
  simp only [map_sub, map_mul, map_smul, mk_ι, Module.End.mul_apply,
    LinearMap.sub_apply, LinearMap.smul_apply] at h
  rw [← sub_eq_zero] at h ⊢
  convert h using 1
  abel

theorem E_F (M : OddWeightModule.{u} N k) (v : M) :
    M.ρ (Restricted.gen .E) (M.ρ (Restricted.gen .F) v) =
      M.ρ (Restricted.gen .F) (M.ρ (Restricted.gen .E) v) +
        (oddQPow N k 1 - (oddQPow N k 1)⁻¹)⁻¹ •
          (M.ρ (Restricted.gen .K) v - M.ρ (Restricted.gen .Kinv) v) := by
  have h := congrArg (fun a => M.ρ a v)
    (RingQuot.mkAlgHom_rel ℂ (RestrictedRel.eF (k := ℂ) (q := oddQ N k) (r := N)))
  have hq : ((oddQ N k : ℂˣ) : ℂ) - (((oddQ N k)⁻¹ : ℂˣ) : ℂ) =
      oddQPow N k 1 - (oddQPow N k 1)⁻¹ := by
    rw [Units.val_inv_eq_inv_val]; rfl
  simp only [map_sub, map_mul, map_smul, mk_ι, Module.End.mul_apply,
    LinearMap.sub_apply, LinearMap.smul_apply] at h
  rw [hq] at h
  rw [← h]
  abel

theorem Kinv_K (M : OddWeightModule.{u} N k) (v : M) :
    M.ρ (Restricted.gen .Kinv) (M.ρ (Restricted.gen .K) v) = v := by
  have h := congrArg (fun a => M.ρ a v)
    (RingQuot.mkAlgHom_rel ℂ (RestrictedRel.kinvK (k := ℂ) (q := oddQ N k) (r := N)))
  simpa only [map_mul, map_one, mk_ι, Module.End.mul_apply, Module.End.one_apply] using h

theorem E_pow (M : OddWeightModule.{u} N k) : M.ρ (Restricted.gen .E) ^ N = 0 := by
  have h := congrArg M.ρ
    (RingQuot.mkAlgHom_rel ℂ (RestrictedRel.ePow (k := ℂ) (q := oddQ N k) (r := N)))
  simpa only [map_pow, map_zero, mk_ι] using h

theorem F_pow (M : OddWeightModule.{u} N k) : M.ρ (Restricted.gen .F) ^ N = 0 := by
  have h := congrArg M.ρ
    (RingQuot.mkAlgHom_rel ℂ (RestrictedRel.fPow (k := ℂ) (q := oddQ N k) (r := N)))
  simpa only [map_pow, map_zero, mk_ι] using h


theorem K_of_weight (M : OddWeightModule.{u} N k) {l : ℂ} {v : M}
    (hv : M.ρ (Restricted.gen .H) v = l • v) :
    M.ρ (Restricted.gen .K) v = oddQPow N k l • v :=
  M.k_eq_qPow l v (Module.End.mem_eigenspace_iff.mpr hv)

theorem Kinv_of_weight (M : OddWeightModule.{u} N k) {l : ℂ} {v : M}
    (hv : M.ρ (Restricted.gen .H) v = l • v) :
    M.ρ (Restricted.gen .Kinv) v = (oddQPow N k l)⁻¹ • v := by
  have h := Kinv_K M v
  rw [K_of_weight M hv, map_smul] at h
  calc M.ρ (Restricted.gen .Kinv) v
      = (oddQPow N k l)⁻¹ • (oddQPow N k l • M.ρ (Restricted.gen .Kinv) v) := by
        rw [smul_smul, inv_mul_cancel₀ (qpow_ne_zero l), one_smul]
    _ = _ := by rw [h]

theorem H_F_of_weight (M : OddWeightModule.{u} N k) {l : ℂ} {v : M}
    (hv : M.ρ (Restricted.gen .H) v = l • v) :
    M.ρ (Restricted.gen .H) (M.ρ (Restricted.gen .F) v) =
      (l - 2) • M.ρ (Restricted.gen .F) v := by
  rw [H_F, hv, map_smul, sub_smul]

theorem H_E_of_weight (M : OddWeightModule.{u} N k) {l : ℂ} {v : M}
    (hv : M.ρ (Restricted.gen .H) v = l • v) :
    M.ρ (Restricted.gen .H) (M.ρ (Restricted.gen .E) v) =
      (l + 2) • M.ρ (Restricted.gen .E) v := by
  rw [H_E, hv, map_smul, add_smul]

theorem E_F_of_weight (M : OddWeightModule.{u} N k) {l : ℂ} {v : M}
    (hv : M.ρ (Restricted.gen .H) v = l • v) :
    M.ρ (Restricted.gen .E) (M.ρ (Restricted.gen .F) v) =
      M.ρ (Restricted.gen .F) (M.ρ (Restricted.gen .E) v) +
        ((oddQPow N k 1 - (oddQPow N k 1)⁻¹)⁻¹ * (oddQPow N k l - (oddQPow N k l)⁻¹)) • v := by
  rw [E_F, K_of_weight M hv, Kinv_of_weight M hv, ← sub_smul, smul_smul]

theorem E_F_one (M : OddWeightModule.{u} N k) {μ : ℂ} {x : M}
    (hx : M.ρ (Restricted.gen .H) x = μ • x) (hE : M.ρ (Restricted.gen .E) x = 0) :
    M.ρ (Restricted.gen .E) (M.ρ (Restricted.gen .F) x) = oddECoeff N k μ 1 • x := by
  rw [E_F_of_weight M hx, hE, map_zero, zero_add, show (1 : ℕ) = 0 + 1 from rfl, coeff_step,
    coeff_zero, zero_add]
  simp only [CharP.cast_eq_zero, mul_zero, sub_zero]

theorem E_F_two (M : OddWeightModule.{u} N k) {μ : ℂ} {x : M}
    (hx : M.ρ (Restricted.gen .H) x = μ • x) (hE : M.ρ (Restricted.gen .E) x = 0) :
    M.ρ (Restricted.gen .E) (M.ρ (Restricted.gen .F) (M.ρ (Restricted.gen .F) x)) =
      oddECoeff N k μ 2 • M.ρ (Restricted.gen .F) x := by
  rw [E_F_of_weight M (H_F_of_weight M hx), E_F_one M hx hE, map_smul,
    show (2 : ℕ) = 1 + 1 from rfl, coeff_step (N := N) (k := k) μ 1, add_smul, Nat.cast_one,
    mul_one]


theorem ext_of_weight (M : OddWeightModule.{u} N k) {A B : Module.End ℂ M}
    (h : ∀ l ∈ M.weights, ∀ v : M, M.ρ (Restricted.gen .H) v = l • v → A v = B v) : A = B := by
  refine LinearMap.ext fun v => ?_
  have hv : v ∈ ⨆ μ : ℂ, (M.ρ (Restricted.gen .H)).eigenspace μ :=
    M.iSup_eigenspace ▸ Submodule.mem_top
  refine Submodule.iSup_induction _ (motive := fun v => A v = B v) hv ?_ ?_ ?_
  · intro l w hw
    by_cases h0 : w = 0
    · rw [h0, map_zero, map_zero]
    · exact h l (Module.End.hasEigenvalue_of_hasEigenvector ⟨hw, h0⟩) w
        (Module.End.mem_eigenspace_iff.mp hw)
  · rw [map_zero, map_zero]
  · intro x y hx hy
    rw [map_add, map_add, hx, hy]

theorem aeval_of_weight (M : OddWeightModule.{u} N k) (p : ℂ[X]) {l : ℂ} {v : M}
    (hv : M.ρ (Restricted.gen .H) v = l • v) :
    aeval (M.ρ (Restricted.gen .H)) p v = p.eval l • v := by
  by_cases h0 : v = 0
  · rw [h0, map_zero, smul_zero]
  · exact Module.End.aeval_apply_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hv, h0⟩

noncomputable def wset (M : OddWeightModule.{u} N k) (μ : ℂ) : Finset ℂ :=
  insert μ (Module.End.finite_hasEigenvalue (M.ρ (Restricted.gen .H))).toFinset

theorem mem_wset_self (M : OddWeightModule.{u} N k) (μ : ℂ) : μ ∈ wset M μ :=
  Finset.mem_insert_self _ _

theorem mem_wset (M : OddWeightModule.{u} N k) (μ : ℂ) {l : ℂ} (hl : l ∈ M.weights) :
    l ∈ wset M μ :=
  Finset.mem_insert_of_mem ((Set.Finite.mem_toFinset _).mpr hl)

theorem K_eq_aeval (M : OddWeightModule.{u} N k) (s : Finset ℂ) (hs : ∀ l ∈ M.weights, l ∈ s) :
    M.ρ (Restricted.gen .K) =
      aeval (M.ρ (Restricted.gen .H)) (Lagrange.interpolate s id (oddQPow N k)) := by
  refine ext_of_weight M fun l hl v hv => ?_
  rw [K_of_weight M hv, aeval_of_weight M _ hv]
  congr 1
  exact (Lagrange.eval_interpolate_at_node _ (Set.injOn_id _) (hs l hl)).symm

theorem K_sub_mem (M : OddWeightModule.{u} N k) (R : Submodule ℂ M)
    (hR : ∀ a, ∀ y ∈ R, M.ρ a y ∈ R) (μ : ℂ) (v : M)
    (hv : M.ρ (Restricted.gen .H) v - μ • v ∈ R) :
    M.ρ (Restricted.gen .K) v - oddQPow N k μ • v ∈ R := by
  set p := Lagrange.interpolate (wset M μ) id (oddQPow N k) with hp
  have hpμ : p.eval μ = oddQPow N k μ :=
    Lagrange.eval_interpolate_at_node _ (Set.injOn_id _) (mem_wset_self M μ)
  have hK := K_eq_aeval M (wset M μ) fun l hl => mem_wset M μ hl
  set g := (p - C (p.eval μ)) /ₘ (X - C μ)
  have hg : (X - C μ) * g = p - C (p.eval μ) := mul_divByMonic_eq_iff_isRoot.mpr (by simp)
  have key : aeval (M.ρ (Restricted.gen .H)) (p - C (p.eval μ)) =
      aeval (M.ρ (Restricted.gen .H)) g *
        (M.ρ (Restricted.gen .H) - algebraMap ℂ (Module.End ℂ M) μ) := by
    rw [← hg, mul_comm, map_mul, map_sub, aeval_X, aeval_C]
  have h2 := LinearMap.congr_fun key v
  simp only [map_sub, aeval_C, Module.End.mul_apply, LinearMap.sub_apply,
    Module.algebraMap_end_apply] at h2
  rw [hK, ← hpμ, h2, ← map_sub, Polynomial.aeval_algHom_apply]
  exact hR _ _ hv


noncomputable def quotRep (M : OddWeightModule.{u} N k) (R : Submodule ℂ M)
    (hR : ∀ a, ∀ y ∈ R, M.ρ a y ∈ R) :
    Restricted ℂ (oddQ N k) N →ₐ[ℂ] Module.End ℂ (M ⧸ R) where
  toFun a := R.mapQ R (M.ρ a) fun y hy => hR a y hy
  map_one' := by ext y; simp
  map_mul' a b := by ext y; simp [Module.End.mul_apply]
  map_zero' := by ext y; simp
  map_add' a b := by ext y; simp
  commutes' r := by ext y; simp [Module.algebraMap_end_apply]

noncomputable def quot (M : OddWeightModule.{u} N k) (R : Submodule ℂ M)
    (hR : ∀ a, ∀ y ∈ R, M.ρ a y ∈ R) : OddWeightModule.{u} N k where
  carrier := M ⧸ R
  ρ := quotRep M R hR
  iSup_eigenspace := by
    refine eq_top_iff.mpr fun z _ => ?_
    obtain ⟨y, rfl⟩ := R.mkQ_surjective z
    have hy : y ∈ ⨆ μ : ℂ, (M.ρ (Restricted.gen .H)).eigenspace μ :=
      M.iSup_eigenspace ▸ Submodule.mem_top
    refine Submodule.iSup_induction _ (motive := fun y => R.mkQ y ∈
      ⨆ μ : ℂ, ((quotRep M R hR) (Restricted.gen .H)).eigenspace μ) hy ?_ ?_ ?_
    · intro μ v hv
      refine Submodule.mem_iSup_of_mem μ (Module.End.mem_eigenspace_iff.mpr ?_)
      change R.mkQ (M.ρ (Restricted.gen .H) v) = μ • R.mkQ v
      rw [Module.End.mem_eigenspace_iff.mp hv, map_smul]
    · rw [map_zero]; exact zero_mem _
    · intro a b ha hb; rw [map_add]; exact add_mem ha hb
  k_eq_qPow := by
    intro μ z hz
    obtain ⟨v, rfl⟩ := R.mkQ_surjective z
    rw [Module.End.mem_eigenspace_iff] at hz
    change R.mkQ (M.ρ (Restricted.gen .H) v) = μ • R.mkQ v at hz
    change R.mkQ (M.ρ (Restricted.gen .K) v) = oddQPow N k μ • R.mkQ v
    rw [← map_smul, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at hz ⊢
    exact K_sub_mem M R hR μ v hz

theorem range_stable {M₁ M₂ : OddWeightModule.{u} N k} (e : M₁ ⟶ M₂) (a) :
    ∀ y ∈ LinearMap.range e.toLinearMap, M₂.ρ a y ∈ LinearMap.range e.toLinearMap := by
  rintro _ ⟨x, rfl⟩
  exact ⟨M₁.ρ a x, LinearMap.congr_fun (e.comm a) x⟩

theorem surjective_of_epi {M₁ M₂ : OddWeightModule.{u} N k} (e : M₁ ⟶ M₂)
    [CategoryTheory.Epi e] : Function.Surjective e.toLinearMap := by
  have hR := range_stable e
  let π : M₂ ⟶ quot M₂ (LinearMap.range e.toLinearMap) hR :=
    ⟨(LinearMap.range e.toLinearMap).mkQ, fun a => by ext y; rfl⟩
  have h : CategoryTheory.CategoryStruct.comp e π = CategoryTheory.CategoryStruct.comp e 0 :=
    Hom.ext (LinearMap.ext fun x => by
    change (LinearMap.range e.toLinearMap).mkQ (e.toLinearMap x) = 0
    exact (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range_self _ x))
  have h2 := (CategoryTheory.cancel_epi e).mp h
  intro y
  have h3 := congrArg (fun f : M₂ ⟶ quot M₂ (LinearMap.range e.toLinearMap) hR =>
    f.toLinearMap y) h2
  change (LinearMap.range e.toLinearMap).mkQ y = 0 at h3
  exact (Submodule.Quotient.mk_eq_zero _).mp h3

theorem hom_aeval {M₁ M₂ : OddWeightModule.{u} N k} (e : M₁ ⟶ M₂) (p : ℂ[X]) (x : M₁) :
    e.toLinearMap (aeval (M₁.ρ (Restricted.gen .H)) p x) =
      aeval (M₂.ρ (Restricted.gen .H)) p (e.toLinearMap x) := by
  have h := LinearMap.congr_fun (e.comm (aeval (Restricted.gen .H) p)) x
  rwa [LinearMap.comp_apply, LinearMap.comp_apply, ← Polynomial.aeval_algHom_apply,
    ← Polynomial.aeval_algHom_apply] at h

theorem weight_surj {M₁ M₂ : OddWeightModule.{u} N k} (e : M₁ ⟶ M₂)
    (he : Function.Surjective e.toLinearMap) {μ : ℂ} {y : M₂}
    (hy : M₂.ρ (Restricted.gen .H) y = μ • y) :
    ∃ x : M₁, M₁.ρ (Restricted.gen .H) x = μ • x ∧ e.toLinearMap x = y := by
  obtain ⟨x₀, rfl⟩ := he y
  set π := Lagrange.interpolate (wset M₁ μ) id (fun l => if l = μ then (1 : ℂ) else 0)
  have hπμ : π.eval μ = 1 := by
    have h := Lagrange.eval_interpolate_at_node (fun l => if l = μ then (1 : ℂ) else 0)
      (Set.injOn_id _) (mem_wset_self M₁ μ)
    exact h.trans (if_pos rfl)
  refine ⟨aeval (M₁.ρ (Restricted.gen .H)) π x₀, ?_, ?_⟩
  · have key : (M₁.ρ (Restricted.gen .H) - algebraMap ℂ (Module.End ℂ M₁) μ) *
        aeval (M₁.ρ (Restricted.gen .H)) π = 0 := by
      refine ext_of_weight M₁ fun l hl v hv => ?_
      have hl' : π.eval l = if l = μ then (1 : ℂ) else 0 :=
        Lagrange.eval_interpolate_at_node (fun l => if l = μ then (1 : ℂ) else 0)
          (Set.injOn_id _) (mem_wset M₁ μ hl)
      rw [Module.End.mul_apply, aeval_of_weight M₁ π hv, LinearMap.zero_apply, map_smul,
        LinearMap.sub_apply, hv, Module.algebraMap_end_apply, hl']
      by_cases h : l = μ
      · subst h; simp
      · simp [h]
    have h2 := LinearMap.congr_fun key x₀
    rw [Module.End.mul_apply, LinearMap.sub_apply, Module.algebraMap_end_apply,
      LinearMap.zero_apply, sub_eq_zero] at h2
    exact h2
  · rw [hom_aeval, aeval_of_weight M₂ π hy, hπμ, one_smul]

theorem comm_of_gen {M₁ M₂ : OddWeightModule.{u} N k} (φ : M₁ →ₗ[ℂ] M₂)
    (h : ∀ g, φ ∘ₗ M₁.ρ (Restricted.gen g) = M₂.ρ (Restricted.gen g) ∘ₗ φ) (a) :
    φ ∘ₗ M₁.ρ a = M₂.ρ a ∘ₗ φ := by
  obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective ℂ (RestrictedRel ℂ (oddQ N k) N) a
  induction x using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, AlgHom.commutes]
    ext v
    simp [Module.algebraMap_end_apply]
  | grade1 g => exact h g
  | mul a b ha hb =>
    simp only [map_mul, Module.End.mul_eq_comp]
    rw [← LinearMap.comp_assoc, ha, LinearMap.comp_assoc, hb, LinearMap.comp_assoc]
  | add a b ha hb =>
    simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, ha, hb]

theorem hom_gen {M₁ M₂ : OddWeightModule.{u} N k} (e : M₁ ⟶ M₂) (g : GeneratorH) (v : M₁) :
    e.toLinearMap (M₁.ρ (Restricted.gen g) v) = M₂.ρ (Restricted.gen g) (e.toLinearMap v) :=
  LinearMap.congr_fun (e.comm _) v


theorem typ_gen (α : ℂ) (g : GeneratorH) :
    (typical N k α).ρ (Restricted.gen g) = oddTypicalAction N k (α / k + N - 1) g := by
  simp only [Restricted.gen, oddTypicalRep, RingQuot.liftAlgHom_mkAlgHom_apply,
    FreeAlgebra.lift_ι_apply]

theorem typ_H_apply (α : ℂ) (v : Fin N → ℂ) (i : Fin N) :
    (typical N k α).ρ (Restricted.gen .H) v i = (α / k + N - 1 - 2 * ((i : ℕ) : ℂ)) * v i := by
  rw [typ_gen]; rfl

theorem typ_weights (α : ℂ) :
    (typical N k α).weights = {β | ∃ i : Fin N, β = α / k + N - 1 - 2 * ((i : ℕ) : ℂ)} := by
  ext β
  constructor
  · intro hβ
    obtain ⟨v, hv⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hβ
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv.2
    have h := congr_fun hv.apply_eq_smul i
    rw [typ_H_apply, Pi.smul_apply, smul_eq_mul] at h
    exact ⟨i, (mul_right_cancel₀ hi h).symm⟩
  · rintro ⟨i, rfl⟩
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := (Pi.single i 1 : Fin N → ℂ)) ⟨?_, ?_⟩
    · rw [Module.End.mem_eigenspace_iff]
      funext l
      rw [typ_H_apply, Pi.smul_apply, smul_eq_mul]
      by_cases h : l = i
      · subst h; rfl
      · simp [h]
    · intro h
      have : (Pi.single i 1 : Fin N → ℂ) i = 0 := congr_fun h i
      simp at this

theorem typ_isHomogeneous (α : ℂ) (hk : k ≠ 0) :
    (typical N k α).IsHomogeneous (α : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) := by
  intro β hβ
  rw [typ_weights] at hβ
  obtain ⟨i, rfl⟩ := hβ
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  refine ⟨-(k * ((N : ℤ) - 1 - 2 * (i : ℕ))), ?_⟩
  have hk' : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have e : (k : ℂ) * (α / k) = α := by rw [← mul_div_assoc, mul_div_cancel_left₀ α hk']
  rw [zsmul_eq_mul, mul_one]
  push_cast
  linear_combination e

section Three

variable (α : ℂ) (v : Fin 3 → ℂ)

theorem t_E0 : (typical 3 k α).ρ (Restricted.gen .E) v 0 =
    oddECoeff 3 k (α / k + ((3 : ℕ) : ℂ) - 1) 1 * v 1 := by
  rw [typ_gen]; rfl

theorem t_E1 : (typical 3 k α).ρ (Restricted.gen .E) v 1 =
    oddECoeff 3 k (α / k + ((3 : ℕ) : ℂ) - 1) 2 * v 2 := by
  rw [typ_gen]; rfl

theorem t_E2 : (typical 3 k α).ρ (Restricted.gen .E) v 2 = 0 := by
  rw [typ_gen]; rfl

theorem t_F0 : (typical 3 k α).ρ (Restricted.gen .F) v 0 = 0 := by
  rw [typ_gen]; rfl

theorem t_F1 : (typical 3 k α).ρ (Restricted.gen .F) v 1 = v 0 := by
  rw [typ_gen]; rfl

theorem t_F2 : (typical 3 k α).ρ (Restricted.gen .F) v 2 = v 1 := by
  rw [typ_gen]; rfl

theorem t_H0 : (typical 3 k α).ρ (Restricted.gen .H) v 0 =
    (α / k + ((3 : ℕ) : ℂ) - 1) * v 0 := by
  rw [typ_H_apply]; congr 1; simp

theorem t_H1 : (typical 3 k α).ρ (Restricted.gen .H) v 1 =
    (α / k + ((3 : ℕ) : ℂ) - 1 - 2) * v 1 := by
  rw [typ_H_apply]; congr 1; simp

theorem t_H2 : (typical 3 k α).ρ (Restricted.gen .H) v 2 =
    (α / k + ((3 : ℕ) : ℂ) - 1 - 2 - 2) * v 2 := by
  rw [typ_H_apply]; congr 1
  change _ - 2 * ((2 : ℕ) : ℂ) = _
  push_cast; ring

theorem t_K0 : (typical 3 k α).ρ (Restricted.gen .K) v 0 =
    oddQPow 3 k (α / k + ((3 : ℕ) : ℂ) - 1) * v 0 := by
  rw [typ_gen]
  change oddQPow 3 k (_ - 2 * ((0 : ℕ) : ℂ)) * v 0 = _
  congr 2; push_cast; ring

theorem t_K1 : (typical 3 k α).ρ (Restricted.gen .K) v 1 =
    oddQPow 3 k (α / k + ((3 : ℕ) : ℂ) - 1 - 2) * v 1 := by
  rw [typ_gen]
  change oddQPow 3 k (_ - 2 * ((1 : ℕ) : ℂ)) * v 1 = _
  congr 2; push_cast; ring

theorem t_K2 : (typical 3 k α).ρ (Restricted.gen .K) v 2 =
    oddQPow 3 k (α / k + ((3 : ℕ) : ℂ) - 1 - 2 - 2) * v 2 := by
  rw [typ_gen]
  change oddQPow 3 k (_ - 2 * ((2 : ℕ) : ℂ)) * v 2 = _
  congr 2; push_cast; ring

theorem t_Ki0 : (typical 3 k α).ρ (Restricted.gen .Kinv) v 0 =
    (oddQPow 3 k (α / k + ((3 : ℕ) : ℂ) - 1))⁻¹ * v 0 := by
  rw [typ_gen]
  change oddQPow 3 k (-(_ - 2 * ((0 : ℕ) : ℂ))) * v 0 = _
  rw [qpow_neg]; congr 3; push_cast; ring

theorem t_Ki1 : (typical 3 k α).ρ (Restricted.gen .Kinv) v 1 =
    (oddQPow 3 k (α / k + ((3 : ℕ) : ℂ) - 1 - 2))⁻¹ * v 1 := by
  rw [typ_gen]
  change oddQPow 3 k (-(_ - 2 * ((1 : ℕ) : ℂ))) * v 1 = _
  rw [qpow_neg]; congr 3; push_cast; ring

theorem t_Ki2 : (typical 3 k α).ρ (Restricted.gen .Kinv) v 2 =
    (oddQPow 3 k (α / k + ((3 : ℕ) : ℂ) - 1 - 2 - 2))⁻¹ * v 2 := by
  rw [typ_gen]
  change oddQPow 3 k (-(_ - 2 * ((2 : ℕ) : ℂ))) * v 2 = _
  rw [qpow_neg]; congr 3; push_cast; ring

end Three

theorem typical_three_projective (α : ℂ)
    (hc : oddECoeff 3 k (α / k + ((3 : ℕ) : ℂ) - 1) 1 *
      oddECoeff 3 k (α / k + ((3 : ℕ) : ℂ) - 1) 2 ≠ 0) :
    CategoryTheory.Projective (typical 3 k α) := by
  constructor
  intro Z Y f e _
  have E0 := t_E0 (k := k) α
  have E1 := t_E1 (k := k) α
  have E2 := t_E2 (k := k) α
  have F0 := t_F0 (k := k) α
  have F1 := t_F1 (k := k) α
  have F2 := t_F2 (k := k) α
  have H0 := t_H0 (k := k) α
  have H1 := t_H1 (k := k) α
  have H2 := t_H2 (k := k) α
  have K0 := t_K0 (k := k) α
  have K1 := t_K1 (k := k) α
  have K2 := t_K2 (k := k) α
  have Ki0 := t_Ki0 (k := k) α
  have Ki1 := t_Ki1 (k := k) α
  have Ki2 := t_Ki2 (k := k) α
  generalize α / k + ((3 : ℕ) : ℂ) - 1 = μ at hc E0 E1 H0 H1 H2 K0 K1 K2 Ki0 Ki1 Ki2
  set v₀ : Fin 3 → ℂ := Pi.single 0 1 with hv₀
  have hv₀H : (typical 3 k α).ρ (Restricted.gen .H) v₀ = μ • v₀ := by
    funext i
    fin_cases i
    · show (typical 3 k α).ρ (Restricted.gen .H) v₀ 0 = μ * v₀ 0
      rw [H0]
    · show (typical 3 k α).ρ (Restricted.gen .H) v₀ 1 = μ * v₀ 1
      rw [H1, hv₀]; simp
    · show (typical 3 k α).ρ (Restricted.gen .H) v₀ 2 = μ * v₀ 2
      rw [H2, hv₀]; simp
  have hv₀E : (typical 3 k α).ρ (Restricted.gen .E) v₀ = 0 := by
    funext i
    fin_cases i
    · show (typical 3 k α).ρ (Restricted.gen .E) v₀ 0 = 0
      rw [E0, hv₀]; simp
    · show (typical 3 k α).ρ (Restricted.gen .E) v₀ 1 = 0
      rw [E1, hv₀]; simp
    · show (typical 3 k α).ρ (Restricted.gen .E) v₀ 2 = 0
      rw [E2]
  set y := f.toLinearMap v₀ with hy
  have hyH : Y.ρ (Restricted.gen .H) y = μ • y := by
    rw [hy, ← hom_gen f, hv₀H, map_smul]
  have hyE : Y.ρ (Restricted.gen .E) y = 0 := by
    rw [hy, ← hom_gen f, hv₀E, map_zero]
  obtain ⟨x, hxH, hxe⟩ := weight_surj e (surjective_of_epi e) hyH
  have hw : Z.ρ (Restricted.gen .H) (Z.ρ (Restricted.gen .E) (Z.ρ (Restricted.gen .E)
      (Z.ρ (Restricted.gen .F) (Z.ρ (Restricted.gen .F) x)))) =
      μ • Z.ρ (Restricted.gen .E) (Z.ρ (Restricted.gen .E)
        (Z.ρ (Restricted.gen .F) (Z.ρ (Restricted.gen .F) x))) := by
    rw [H_E_of_weight Z (H_E_of_weight Z (H_F_of_weight Z (H_F_of_weight Z hxH)))]
    congr 1; ring
  have hE3 : ∀ w : Z, Z.ρ (Restricted.gen .E) (Z.ρ (Restricted.gen .E)
      (Z.ρ (Restricted.gen .E) w)) = 0 := fun w => by
    have h := LinearMap.congr_fun (E_pow Z) w
    simpa only [pow_succ, pow_zero, Module.End.mul_apply, Module.End.one_apply,
      LinearMap.zero_apply] using h
  have hF3 : ∀ w : Z, Z.ρ (Restricted.gen .F) (Z.ρ (Restricted.gen .F)
      (Z.ρ (Restricted.gen .F) w)) = 0 := fun w => by
    have h := LinearMap.congr_fun (F_pow Z) w
    simpa only [pow_succ, pow_zero, Module.End.mul_apply, Module.End.one_apply,
      LinearMap.zero_apply] using h
  set c := oddECoeff 3 k μ 1 * oddECoeff 3 k μ 2 with hc'
  set x' := c⁻¹ • Z.ρ (Restricted.gen .E) (Z.ρ (Restricted.gen .E)
    (Z.ρ (Restricted.gen .F) (Z.ρ (Restricted.gen .F) x))) with hx'
  have hx'H : Z.ρ (Restricted.gen .H) x' = μ • x' := by
    rw [hx', map_smul, hw, smul_comm]
  have hx'E : Z.ρ (Restricted.gen .E) x' = 0 := by
    rw [hx', map_smul, hE3, smul_zero]
  have hex' : e.toLinearMap x' = y := by
    rw [hx', map_smul, hom_gen, hom_gen, hom_gen, hom_gen, hxe, E_F_two Y hyH hyE, map_smul,
      E_F_one Y hyH hyE, smul_smul, smul_smul, mul_assoc, mul_comm (oddECoeff 3 k μ 2), ← hc',
      inv_mul_cancel₀ hc, one_smul]
  have hZ1 := E_F_one Z hx'H hx'E
  have hZ2 := E_F_two Z hx'H hx'E
  have hZH1 := H_F_of_weight Z hx'H
  have hZH2 := H_F_of_weight Z hZH1
  let φ : (Fin 3 → ℂ) →ₗ[ℂ] Z :=
    { toFun := fun v => v 0 • x' + v 1 • Z.ρ (Restricted.gen .F) x' +
        v 2 • Z.ρ (Restricted.gen .F) (Z.ρ (Restricted.gen .F) x')
      map_add' := fun v w => by simp only [Pi.add_apply, add_smul]; abel
      map_smul' := fun a v => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, smul_add] }
  have hφ : ∀ w : Fin 3 → ℂ, φ w = w 0 • x' + w 1 • Z.ρ (Restricted.gen .F) x' +
      w 2 • Z.ρ (Restricted.gen .F) (Z.ρ (Restricted.gen .F) x') := fun w => rfl
  refine ⟨⟨φ, comm_of_gen (M₁ := typical 3 k α) (M₂ := Z) φ
    fun g => LinearMap.ext fun v => ?_⟩, ?_⟩
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, hφ, hφ]
    cases g
    · rw [E0, E1, E2]
      simp only [map_add, map_smul, hx'E, hZ1, hZ2]
      module
    · rw [F0, F1, F2]
      simp only [map_add, map_smul, hF3]
      module
    · rw [K0, K1, K2]
      simp only [map_add, map_smul, K_of_weight Z hx'H, K_of_weight Z hZH1, K_of_weight Z hZH2]
      module
    · rw [Ki0, Ki1, Ki2]
      simp only [map_add, map_smul, Kinv_of_weight Z hx'H, Kinv_of_weight Z hZH1,
        Kinv_of_weight Z hZH2]
      module
    · rw [H0, H1, H2]
      simp only [map_add, map_smul, hx'H, hZH1, hZH2]
      module
  · refine Hom.ext (LinearMap.ext fun v => ?_)
    have hv : v = v 0 • v₀ + v 1 • (typical 3 k α).ρ (Restricted.gen .F) v₀ +
        v 2 • (typical 3 k α).ρ (Restricted.gen .F) ((typical 3 k α).ρ (Restricted.gen .F) v₀) := by
      funext i
      fin_cases i
      · show v 0 = v 0 * v₀ 0 + v 1 * (typical 3 k α).ρ (Restricted.gen .F) v₀ 0 +
          v 2 * (typical 3 k α).ρ (Restricted.gen .F) ((typical 3 k α).ρ (Restricted.gen .F) v₀) 0
        rw [F0, F0, hv₀]; simp
      · show v 1 = v 0 * v₀ 1 + v 1 * (typical 3 k α).ρ (Restricted.gen .F) v₀ 1 +
          v 2 * (typical 3 k α).ρ (Restricted.gen .F) ((typical 3 k α).ρ (Restricted.gen .F) v₀) 1
        rw [F1, F1, F0, hv₀]; simp
      · show v 2 = v 0 * v₀ 2 + v 1 * (typical 3 k α).ρ (Restricted.gen .F) v₀ 2 +
          v 2 * (typical 3 k α).ρ (Restricted.gen .F) ((typical 3 k α).ρ (Restricted.gen .F) v₀) 2
        rw [F2, F2, F1, hv₀]; simp
    have hL : e.toLinearMap (φ v) = v 0 • y + v 1 • Y.ρ (Restricted.gen .F) y +
        v 2 • Y.ρ (Restricted.gen .F) (Y.ρ (Restricted.gen .F) y) := by
      rw [hφ]; simp only [map_add, map_smul, hom_gen, hex']
    have hR : f.toLinearMap v = v 0 • y + v 1 • Y.ρ (Restricted.gen .F) y +
        v 2 • Y.ρ (Restricted.gen .F) (Y.ρ (Restricted.gen .F) y) := by
      conv_lhs => rw [hv]
      rw [map_add, map_add, map_smul, map_smul, map_smul,
        hom_gen f .F ((typical 3 k α).ρ (Restricted.gen .F) v₀), hom_gen f .F v₀, ← hy]
    change e.toLinearMap (φ v) = f.toLinearMap v
    rw [hL, hR]

theorem qpow_three_sub_ne {x : ℂ} (hx : ∀ n : ℤ, 2 * x ≠ 3 * n) :
    oddQPow 3 1 x - oddQPow 3 1 (-x) ≠ 0 := by
  intro h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp (sub_eq_zero.mp h)
  apply hx n
  apply mul_left_cancel₀ Complex.two_pi_I_ne_zero
  push_cast at hn
  linear_combination 3 * hn

theorem coeff_third_ne_zero :
    oddECoeff 3 1 ((1 / 3 : ℂ) / ((1 : ℤ) : ℂ) + ((3 : ℕ) : ℂ) - 1) 1 *
      oddECoeff 3 1 ((1 / 3 : ℂ) / ((1 : ℤ) : ℂ) + ((3 : ℕ) : ℂ) - 1) 2 ≠ 0 := by
  have hD : oddQPow 3 1 1 - oddQPow 3 1 (-1) ≠ 0 := qpow_three_sub_ne fun n h => by
    have h' : ((2 : ℤ) : ℂ) = ((3 * n : ℤ) : ℂ) := by push_cast; linear_combination h
    have := Int.cast_injective h'
    omega
  refine mul_ne_zero (div_ne_zero (mul_ne_zero ?_ ?_) (pow_ne_zero 2 hD))
    (div_ne_zero (mul_ne_zero ?_ ?_) (pow_ne_zero 2 hD))
  · exact qpow_three_sub_ne fun n h => by
      have h' : ((2 : ℤ) : ℂ) = ((3 * n : ℤ) : ℂ) := by push_cast at h ⊢; linear_combination h
      have := Int.cast_injective h'
      omega
  · exact qpow_three_sub_ne fun n h => by
      have h' : ((14 : ℤ) : ℂ) = ((9 * n : ℤ) : ℂ) := by
        push_cast at h ⊢; linear_combination 3 * h
      have := Int.cast_injective h'
      omega
  · exact qpow_three_sub_ne fun n h => by
      have h' : ((4 : ℤ) : ℂ) = ((3 * n : ℤ) : ℂ) := by push_cast at h ⊢; linear_combination h
      have := Int.cast_injective h'
      omega
  · exact qpow_three_sub_ne fun n h => by
      have h' : ((8 : ℤ) : ℂ) = ((9 * n : ℤ) : ℂ) := by
        push_cast at h ⊢; linear_combination 3 * h
      have := Int.cast_injective h'
      omega

theorem typical_third_projective : CategoryTheory.Projective (typical 3 1 (1 / 3)) :=
  typical_three_projective (k := 1) (1 / 3) coeff_third_ne_zero

theorem exists_projectiveComponent_finrank_three :
    ∃ X : ProjectiveComponent.{0} 3 1 ((1 / 3 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)),
      Module.finrank ℂ X.obj = 3 :=
  ⟨⟨typical 3 1 (1 / 3), typical_third_projective, typ_isHomogeneous (1 / 3) one_ne_zero⟩,
    Module.finrank_fin_fun ℂ⟩

end QuantumSl2.OddWeightModule.ExampleProjectiveTypical
