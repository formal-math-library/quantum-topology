import Canon.Geometry.Hyperbolic.Kleinian.Nodes
import Mathlib.NumberTheory.Modular
import Mathlib.NumberTheory.ModularForms.ArithmeticSubgroups
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction
import Mathlib.Analysis.Complex.UpperHalfPlane.FixedPoints
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Instances.AddCircle.Real
import Canon.Geometry.Hyperbolic.Kleinian.Nodes.Sanity


noncomputable section

open Set Topology TopologicalSpace Matrix Hyperboloid OrbifoldWithBoundary

namespace QT.Witnesses.Geometry.Hyperbolic.Kleinian.Nodes

local notation "𝕄" => Matrix (Fin (3 + 1)) (Fin (3 + 1)) ℝ
local notation "𝔾" => GL (Fin (3 + 1)) ℝ
local notation "𝕍" => Fin (3 + 1) → ℝ
local notation "𝕏" => EuclideanHalfSpace 3


def reflDiag : Fin (3 + 1) → ℝ := ![1, -1, 1, 1]

def reflMat : 𝕄 := Matrix.diagonal reflDiag

theorem reflMat_mul_self : reflMat * reflMat = 1 := by
  rw [reflMat, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  ext i
  fin_cases i <;> simp [reflDiag]

def refl : 𝔾 := ⟨reflMat, reflMat, reflMat_mul_self, reflMat_mul_self⟩

theorem refl_mul_self : refl * refl = 1 := Units.ext reflMat_mul_self

theorem refl_ne_one : refl ≠ 1 := by
  intro h
  have := congrArg (fun g : 𝔾 => (g : 𝕄) 1 1) h
  simp [refl, reflMat, reflDiag] at this
  norm_num at this

def rvec (v : 𝕍) : 𝕍 := fun i => reflDiag i * v i

@[simp] theorem rvec_zero (v : 𝕍) : rvec v 0 = v 0 := by simp [rvec, reflDiag]
@[simp] theorem rvec_one (v : 𝕍) : rvec v 1 = -v 1 := by simp [rvec, reflDiag]
@[simp] theorem rvec_two (v : 𝕍) : rvec v 2 = v 2 := by simp [rvec, reflDiag]
@[simp] theorem rvec_three (v : 𝕍) : rvec v 3 = v 3 := by simp [rvec, reflDiag]

theorem rvec_smul (c : ℝ) (v : 𝕍) : rvec (c • v) = c • rvec v := by
  ext i; simp [rvec]; ring

theorem rvec_rvec (v : 𝕍) : rvec (rvec v) = v := by
  ext i; fin_cases i <;> simp

theorem refl_mulVec (v : 𝕍) : ((refl : 𝔾) : 𝕄) *ᵥ v = rvec v := by
  ext i; simp [refl, reflMat, mulVec_diagonal, rvec]

theorem minkowskiForm_self (v : 𝕍) :
    minkowskiForm v v = -v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
  simp [minkowskiForm, Fin.sum_univ_three]
  ring

theorem minkowskiForm_rvec (v : 𝕍) : minkowskiForm (rvec v) (rvec v) = minkowskiForm v v := by
  simp [minkowskiForm_self]

def reflGroup : Subgroup 𝔾 where
  carrier := {g | g = 1 ∨ g = refl}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl) <;> simp [refl_mul_self]
  inv_mem' := by
    rintro a (rfl | rfl)
    · simp
    · simp [inv_eq_of_mul_eq_one_right refl_mul_self]

theorem mem_reflGroup {g : 𝔾} : g ∈ reflGroup ↔ g = 1 ∨ g = refl := Iff.rfl

instance : Finite reflGroup :=
  (Set.Finite.subset (Set.toFinite ({1, refl} : Set 𝔾)) fun _ hg => hg).to_subtype

instance : DiscreteTopology reflGroup := inferInstance

theorem reflGroup_isometry :
    ∀ g ∈ reflGroup, ∀ x, ((g : 𝔾) : 𝕄) *ᵥ x ∈ upperSheet 3 ↔ x ∈ upperSheet 3 := by
  rintro g (rfl | rfl) x
  · simp
  · rw [refl_mulVec]
    simp only [upperSheet, Set.mem_ofPred_eq, minkowskiForm_rvec, rvec_zero]

theorem det_refl : (GeneralLinearGroup.det refl : ℝ) = -1 := by
  simp [GeneralLinearGroup.val_det_apply, refl, reflMat, det_diagonal, Fin.prod_univ_four,
    reflDiag]

abbrev reflPlus : Subgroup (isometryGroup 3) := reflGroup.subgroupOf (isometryGroup 3)

theorem limitSet_reflPlus : limitSet reflPlus = ∅ := by
  have hrange : (Set.range fun γ : reflPlus => kleinProjection
      ((((γ : isometryGroup 3) : 𝔾) : 𝕄) *ᵥ Pi.single 0 1)) ⊆ {0} := by
    rintro _ ⟨γ, rfl⟩
    have h1 : ((γ : isometryGroup 3) : 𝔾) = 1 := by
      rcases Subgroup.mem_subgroupOf.mp γ.2 with h | h
      · exact h
      · exfalso
        obtain ⟨-, hdet⟩ := (γ : isometryGroup 3).2
        rw [h, det_refl] at hdet
        norm_num at hdet
    dsimp only
    rw [h1, Set.mem_singleton_iff]
    ext i
    simp [kleinProjection]
  rw [limitSet, Set.eq_empty_iff_forall_notMem]
  rintro x ⟨hx, hcl⟩
  have : x ∈ ({0} : Set _) := closure_minimal hrange isClosed_singleton hcl
  rw [Set.mem_singleton_iff] at this
  subst this
  simp at hx

theorem domain_reflPlus : domainOfDiscontinuity reflPlus = Metric.sphere 0 1 := by
  rw [domainOfDiscontinuity, limitSet_reflPlus, Set.sdiff_empty]

abbrev cone : Set 𝕍 := kleinianCone reflPlus

theorem mem_cone {v : 𝕍} :
    v ∈ cone ↔ minkowskiForm v v < 0 ∨ (v ≠ 0 ∧ minkowskiForm v v = 0) := by
  refine ⟨fun h => h.imp_right fun h => ⟨h.1, h.2.1⟩, fun h => h.imp_right fun h => ?_⟩
  refine ⟨h.1, h.2, ?_⟩
  rw [domain_reflPlus, mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
  have hq := h.2
  rw [minkowskiForm_self] at hq
  have h0 : v 0 ≠ 0 := by
    intro h0
    apply h.1
    have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
    have h2 : v 2 = 0 := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
    have h3 : v 3 = 0 := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
    ext i; fin_cases i <;> simp [h0, h1, h2, h3]
  simp [kleinProjection, Fin.sum_univ_three, div_pow]
  field_simp
  linarith

theorem minkowskiForm_nonpos {v : 𝕍} (hv : v ∈ cone) : minkowskiForm v v ≤ 0 := by
  rcases mem_cone.mp hv with h | h
  · exact h.le
  · exact h.2.le

theorem ne_zero_zero {v : 𝕍} (hv : v ∈ cone) : v 0 ≠ 0 := by
  intro h0
  have hq := minkowskiForm_nonpos hv
  rw [minkowskiForm_self, h0] at hq
  have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
  have h2 : v 2 = 0 := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
  have h3 : v 3 = 0 := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
  have hv0 : v = 0 := by ext i; fin_cases i <;> simp [h0, h1, h2, h3]
  rcases mem_cone.mp hv with h | h
  · rw [hv0] at h; simp [minkowskiForm] at h
  · exact h.1 hv0

abbrev X : Type := kleinianQuotient reflGroup

def Rel (v w : cone) : Prop :=
  ∃ γ ∈ reflGroup, ∃ c : ℝ, c ≠ 0 ∧ ((γ : 𝔾) : 𝕄) *ᵥ v.1 = c • w.1

theorem rel_iff {v w : cone} : Rel v w ↔ ∃ c : ℝ, c ≠ 0 ∧ (v.1 = c • w.1 ∨ rvec v.1 = c • w.1) := by
  constructor
  · rintro ⟨γ, (rfl | rfl), c, hc, h⟩
    · exact ⟨c, hc, Or.inl (by simpa using h)⟩
    · exact ⟨c, hc, Or.inr (by rwa [refl_mulVec] at h)⟩
  · rintro ⟨c, hc, h | h⟩
    · exact ⟨1, Or.inl rfl, c, hc, by simpa using h⟩
    · exact ⟨refl, Or.inr rfl, c, hc, by rwa [refl_mulVec]⟩

theorem equivalence_rel : Equivalence Rel := by
  refine ⟨fun v => rel_iff.2 ⟨1, one_ne_zero, Or.inl (one_smul _ _).symm⟩, ?_, ?_⟩
  · intro v w h
    obtain ⟨c, hc, h | h⟩ := rel_iff.1 h
    · exact rel_iff.2 ⟨c⁻¹, inv_ne_zero hc, Or.inl (by rw [h, smul_smul, inv_mul_cancel₀ hc,
        one_smul])⟩
    · refine rel_iff.2 ⟨c⁻¹, inv_ne_zero hc, Or.inr ?_⟩
      rw [← rvec_rvec v.1, h, rvec_smul, smul_smul, inv_mul_cancel₀ hc, one_smul]
  · intro u v w h₁ h₂
    obtain ⟨c, hc, h | h⟩ := rel_iff.1 h₁ <;> obtain ⟨d, hd, h' | h'⟩ := rel_iff.1 h₂
    · exact rel_iff.2 ⟨c * d, mul_ne_zero hc hd, Or.inl (by rw [h, h', smul_smul])⟩
    · refine rel_iff.2 ⟨c * d, mul_ne_zero hc hd, Or.inr ?_⟩
      rw [h, rvec_smul, h', smul_smul]
    · refine rel_iff.2 ⟨c * d, mul_ne_zero hc hd, Or.inr ?_⟩
      rw [h, h', smul_smul]
    · refine rel_iff.2 ⟨c * d, mul_ne_zero hc hd, Or.inl ?_⟩
      rw [← rvec_rvec u.1, h, rvec_smul, h', smul_smul]

theorem mk_eq_mk_iff {v w : cone} : (Quot.mk _ v : X) = Quot.mk _ w ↔
    ∃ c : ℝ, c ≠ 0 ∧ (v.1 = c • w.1 ∨ rvec v.1 = c • w.1) := by
  constructor
  · intro h
    exact rel_iff.1 (equivalence_rel.eqvGen_iff.1 (Quot.eqvGen_exact h))
  · intro h
    exact Quot.sound (rel_iff.2 h)


def inv3 (v : 𝕍) : Fin 3 → ℝ := ![|v 1 / v 0|, v 2 / v 0, v 3 / v 0]

theorem inv3_smul {c : ℝ} (hc : c ≠ 0) (v : 𝕍) : inv3 (c • v) = inv3 v := by
  ext i
  fin_cases i <;> simp [inv3, mul_div_mul_left _ _ hc]

theorem inv3_rvec (v : 𝕍) : inv3 (rvec v) = inv3 v := by
  ext i
  fin_cases i <;> simp [inv3, neg_div]

def invX : X → Fin 3 → ℝ :=
  Quot.lift (fun v : cone => inv3 v.1) fun v w h => by
    obtain ⟨γ, hγ, c, hc, h⟩ := h
    rcases hγ with rfl | rfl
    · simp only [Units.val_one, one_mulVec] at h
      rw [h, inv3_smul hc]
    · rw [refl_mulVec] at h
      rw [← inv3_rvec v.1, h, inv3_smul hc]

theorem continuous_invX : Continuous invX := by
  refine continuous_quot_lift _ ?_
  refine continuous_pi fun i => ?_
  have h0 : ∀ v : cone, v.1 0 ≠ 0 := fun v => ne_zero_zero v.2
  fin_cases i
  · exact ((continuous_apply 1).comp continuous_subtype_val |>.div
      ((continuous_apply 0).comp continuous_subtype_val) h0).abs
  · exact (continuous_apply 2).comp continuous_subtype_val |>.div
      ((continuous_apply 0).comp continuous_subtype_val) h0
  · exact (continuous_apply 3).comp continuous_subtype_val |>.div
      ((continuous_apply 0).comp continuous_subtype_val) h0

theorem injective_invX : Function.Injective invX := by
  rintro ⟨v⟩ ⟨w⟩ h
  have h1 := congrFun h 0
  have h2 := congrFun h 1
  have h3 := congrFun h 2
  simp only [invX, inv3] at h1 h2 h3
  simp at h1 h2 h3
  have hv := ne_zero_zero v.2
  have hw := ne_zero_zero w.2
  have hc : v.1 0 / w.1 0 ≠ 0 := div_ne_zero hv hw
  refine mk_eq_mk_iff.2 ⟨v.1 0 / w.1 0, hc, ?_⟩
  rcases abs_eq_abs.mp h1 with h1 | h1
  · left
    ext i
    fin_cases i <;> simp
    · field_simp
    · field_simp at h1 ⊢; linarith
    · field_simp at h2 ⊢; linarith
    · field_simp at h3 ⊢; linarith
  · right
    ext i
    fin_cases i <;> simp
    · field_simp
    · field_simp at h1 ⊢; linarith
    · field_simp at h2 ⊢; linarith
    · field_simp at h3 ⊢; linarith

instance : T2Space X := T2Space.of_injective_continuous injective_invX continuous_invX


def sq3 (x : 𝕏) : ℝ := x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2

theorem continuous_coord (i : Fin 3) : Continuous fun x : 𝕏 => x.1 i :=
  (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val

theorem continuous_sq3 : Continuous sq3 := by
  unfold sq3
  have := continuous_coord 0
  have := continuous_coord 1
  have := continuous_coord 2
  fun_prop

def ψ (ε : ℝ) (x : 𝕏) : 𝕍 := ![(1 + sq3 x) / 2, x.1 1, x.1 2, ε * (sq3 x - 1) / 2]

theorem minkowskiForm_ψ {ε : ℝ} (hε : ε * ε = 1) (x : 𝕏) :
    minkowskiForm (ψ ε x) (ψ ε x) = -x.1 0 ^ 2 := by
  rw [minkowskiForm_self]
  simp [ψ, sq3]
  linear_combination ((x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 - 1) ^ 2 / 4) * hε

theorem ψ_sub {ε : ℝ} (hε : ε * ε = 1) (x : 𝕏) : ψ ε x 0 - ε * ψ ε x 3 = 1 := by
  simp [ψ]
  linear_combination (-(sq3 x - 1) / 2) * hε

theorem ψ_mem {ε : ℝ} (hε : ε * ε = 1) (x : 𝕏) : ψ ε x ∈ cone := by
  rw [mem_cone, minkowskiForm_ψ hε]
  rcases (x.2 : 0 ≤ x.1 0).lt_or_eq with h | h
  · left; nlinarith
  · right
    refine ⟨fun h0 => ?_, by rw [← h]; ring⟩
    have := congrFun h0 0
    simp [ψ, sq3] at this
    nlinarith [sq_nonneg (x.1 0), sq_nonneg (x.1 1), sq_nonneg (x.1 2)]

def pε (ε : ℝ) (hε : ε * ε = 1) (x : 𝕏) : X := Quot.mk _ ⟨ψ ε x, ψ_mem hε x⟩

def φ (ε : ℝ) (v : 𝕍) : 𝕏 :=
  ⟨WithLp.toLp 2 ![√(-minkowskiForm v v) / |v 0 - ε * v 3|, v 1 / (v 0 - ε * v 3),
    v 2 / (v 0 - ε * v 3)], by simp; positivity⟩

@[simp] theorem φ_zero (ε : ℝ) (v : 𝕍) :
    (φ ε v).1 0 = √(-minkowskiForm v v) / |v 0 - ε * v 3| := by simp [φ]
@[simp] theorem φ_one (ε : ℝ) (v : 𝕍) : (φ ε v).1 1 = v 1 / (v 0 - ε * v 3) := by simp [φ]
@[simp] theorem φ_two (ε : ℝ) (v : 𝕍) : (φ ε v).1 2 = v 2 / (v 0 - ε * v 3) := by simp [φ]

theorem ext𝕏 {x y : 𝕏} (h0 : x.1 0 = y.1 0) (h1 : x.1 1 = y.1 1) (h2 : x.1 2 = y.1 2) :
    x = y := by
  apply Subtype.ext
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem φ_ψ {ε : ℝ} (hε : ε * ε = 1) (x : 𝕏) : φ ε (ψ ε x) = x := by
  have ht := ψ_sub hε x
  refine ext𝕏 ?_ ?_ ?_
  · rw [φ_zero, minkowskiForm_ψ hε, ht, neg_neg, Real.sqrt_sq x.2]; simp
  · rw [φ_one, ht, div_one]; simp [ψ]
  · rw [φ_two, ht, div_one]; simp [ψ]

theorem φ_smul {ε c : ℝ} (hc : c ≠ 0) (v : 𝕍) : φ ε (c • v) = φ ε v := by
  have hmk : minkowskiForm (c • v) (c • v) = c ^ 2 * minkowskiForm v v := by
    simp only [minkowskiForm_self, Pi.smul_apply, smul_eq_mul]; ring
  refine ext𝕏 ?_ ?_ ?_
  · rw [φ_zero, φ_zero, hmk]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [show -(c ^ 2 * minkowskiForm v v) = c ^ 2 * -minkowskiForm v v by ring,
      Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs,
      show c * v 0 - ε * (c * v 3) = c * (v 0 - ε * v 3) by ring, abs_mul,
      mul_div_mul_left _ _ (abs_ne_zero.mpr hc)]
  · rw [φ_one, φ_one]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [show c * v 0 - ε * (c * v 3) = c * (v 0 - ε * v 3) by ring, mul_div_mul_left _ _ hc]
  · rw [φ_two, φ_two]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [show c * v 0 - ε * (c * v 3) = c * (v 0 - ε * v 3) by ring, mul_div_mul_left _ _ hc]

def σfun (x : 𝕏) : 𝕏 := ⟨WithLp.toLp 2 ![x.1 0, -x.1 1, x.1 2], by simpa using x.2⟩

@[simp] theorem σfun_zero (x : 𝕏) : (σfun x).1 0 = x.1 0 := by simp [σfun]
@[simp] theorem σfun_one (x : 𝕏) : (σfun x).1 1 = -x.1 1 := by simp [σfun]
@[simp] theorem σfun_two (x : 𝕏) : (σfun x).1 2 = x.1 2 := by simp [σfun]

theorem σfun_σfun (x : 𝕏) : σfun (σfun x) = x := ext𝕏 (by simp) (by simp) (by simp)

theorem continuous_σfun : Continuous σfun := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
  fin_cases i
  · exact continuous_coord 0
  · exact (continuous_coord 1).neg
  · exact continuous_coord 2

def σH : 𝕏 ≃ₜ 𝕏 where
  toFun := σfun
  invFun := σfun
  left_inv := σfun_σfun
  right_inv := σfun_σfun
  continuous_toFun := continuous_σfun
  continuous_invFun := continuous_σfun

theorem sq3_σfun (x : 𝕏) : sq3 (σfun x) = sq3 x := by simp [sq3]

theorem φ_rvec (ε : ℝ) (v : 𝕍) : φ ε (rvec v) = σfun (φ ε v) := by
  refine ext𝕏 ?_ ?_ ?_
  · simp [minkowskiForm_rvec]
  · simp [neg_div]
  · simp

theorem ψ_φ {ε : ℝ} (hε : ε * ε = 1) {v : 𝕍} (hq : minkowskiForm v v ≤ 0)
    (ht : v 0 - ε * v 3 ≠ 0) : v = (v 0 - ε * v 3) • ψ ε (φ ε v) := by
  have hsq : √(-minkowskiForm v v) ^ 2 = -minkowskiForm v v := Real.sq_sqrt (by linarith)
  have hs : sq3 (φ ε v) = (v 0 + ε * v 3) / (v 0 - ε * v 3) := by
    simp only [sq3, φ_zero, φ_one, φ_two, div_pow, sq_abs, hsq]
    rw [minkowskiForm_self, ← add_div, ← add_div,
      div_eq_div_iff (pow_ne_zero 2 ht) ht]
    linear_combination ((v 0 - ε * v 3) * v 3 ^ 2) * hε
  have hti : (v 0 - ε * v 3) * (v 0 - ε * v 3)⁻¹ = 1 := mul_inv_cancel₀ ht
  ext i
  fin_cases i
  · simp [ψ, hs, div_eq_mul_inv]
    linear_combination (-(v 0 + ε * v 3) / 2) * hti
  · simp [ψ, div_eq_mul_inv]
    linear_combination (-v 1) * hti
  · simp [ψ, div_eq_mul_inv]
    linear_combination (-v 2) * hti
  · simp [ψ, hs, div_eq_mul_inv]
    linear_combination (-v 3) * hε + (-ε * (v 0 + ε * v 3) / 2) * hti

theorem pε_eq_iff {ε : ℝ} (hε : ε * ε = 1) (v : cone) (u : 𝕏) :
    (Quot.mk _ v : X) = pε ε hε u ↔
      v.1 0 - ε * v.1 3 ≠ 0 ∧ (φ ε v.1 = u ∨ φ ε (rvec v.1) = u) := by
  rw [pε, mk_eq_mk_iff]
  constructor
  · rintro ⟨c, hc, h | h⟩
    · refine ⟨?_, Or.inl ?_⟩
      · rw [h]; simp only [Pi.smul_apply, smul_eq_mul]
        rw [show c * ψ ε u 0 - ε * (c * ψ ε u 3) = c * (ψ ε u 0 - ε * ψ ε u 3) by ring,
          ψ_sub hε, mul_one]
        exact hc
      · rw [h, φ_smul hc, φ_ψ hε]
    · have h0 := congrFun h 0
      have h3 := congrFun h 3
      simp only [rvec_zero, rvec_three, Pi.smul_apply, smul_eq_mul] at h0 h3
      refine ⟨?_, Or.inr ?_⟩
      · rw [h0, h3]
        rw [show c * ψ ε u 0 - ε * (c * ψ ε u 3) = c * (ψ ε u 0 - ε * ψ ε u 3) by ring,
          ψ_sub hε, mul_one]
        exact hc
      · rw [h, φ_smul hc, φ_ψ hε]
  · rintro ⟨ht, h | h⟩
    · exact ⟨_, ht, Or.inl (h ▸ ψ_φ hε (minkowskiForm_nonpos v.2) ht)⟩
    · refine ⟨_, ht, Or.inr ?_⟩
      rw [← h]
      have := ψ_φ hε (v := rvec v.1) (by rw [minkowskiForm_rvec]; exact minkowskiForm_nonpos v.2)
        (by simpa using ht)
      simpa using this

theorem pε_eq_pε_iff {ε : ℝ} (hε : ε * ε = 1) (x y : 𝕏) :
    pε ε hε x = pε ε hε y ↔ y = x ∨ y = σfun x := by
  rw [pε, pε_eq_iff hε]
  simp only [ψ_sub hε, ne_eq, one_ne_zero, not_false_eq_true, true_and]
  rw [φ_ψ hε, φ_rvec, φ_ψ hε]
  constructor
  · rintro (h | h)
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  · rintro (h | h)
    · exact Or.inl h.symm
    · exact Or.inr h.symm

theorem pε_σfun {ε : ℝ} (hε : ε * ε = 1) (x : 𝕏) : pε ε hε (σfun x) = pε ε hε x :=
  ((pε_eq_pε_iff hε x (σfun x)).2 (Or.inr rfl)).symm

theorem continuous_ψ (ε : ℝ) : Continuous (ψ ε) := by
  refine continuous_pi fun i => ?_
  have := continuous_sq3
  have := continuous_coord 1
  have := continuous_coord 2
  fin_cases i <;> simp [ψ] <;> fun_prop

theorem continuous_pε {ε : ℝ} (hε : ε * ε = 1) : Continuous (pε ε hε) :=
  continuous_quot_mk.comp ((continuous_ψ ε).subtype_mk _)

theorem continuousOn_φ (ε : ℝ) :
    ContinuousOn (fun v : cone => φ ε v.1) {v | v.1 0 - ε * v.1 3 ≠ 0} := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
  have hv : ∀ j, Continuous fun v : {v : cone | v.1 0 - ε * v.1 3 ≠ 0} => v.1.1 j :=
    fun j => (continuous_apply j).comp (continuous_subtype_val.comp continuous_subtype_val)
  have ht : ∀ v : {v : cone | v.1 0 - ε * v.1 3 ≠ 0}, v.1.1 0 - ε * v.1.1 3 ≠ 0 := fun v => v.2
  have hq : Continuous fun v : {v : cone | v.1 0 - ε * v.1 3 ≠ 0} =>
      minkowskiForm v.1.1 v.1.1 := by
    simp only [minkowskiForm_self]
    have := hv 0; have := hv 1; have := hv 2; have := hv 3
    fun_prop
  have htc : Continuous fun v : {v : cone | v.1 0 - ε * v.1 3 ≠ 0} =>
      v.1.1 0 - ε * v.1.1 3 := by
    have := hv 0; have := hv 3
    fun_prop
  fin_cases i
  · exact (hq.neg.sqrt).div htc.abs fun v => abs_ne_zero.mpr (ht v)
  · exact (hv 1).div htc ht
  · exact (hv 2).div htc ht

theorem continuousOn_φ_rvec (ε : ℝ) :
    ContinuousOn (fun v : cone => φ ε (rvec v.1)) {v | v.1 0 - ε * v.1 3 ≠ 0} := by
  have : (fun v : cone => φ ε (rvec v.1)) = σfun ∘ fun v : cone => φ ε v.1 := by
    ext1 v; exact φ_rvec ε v.1
  rw [this]
  exact continuous_σfun.comp_continuousOn (continuousOn_φ ε)

theorem isOpenMap_pε {ε : ℝ} (hε : ε * ε = 1) : IsOpenMap (pε ε hε) := by
  intro U hU
  rw [← isQuotientMap_quot_mk.isOpen_preimage]
  set O : Set cone := {v | v.1 0 - ε * v.1 3 ≠ 0}
  have hO : IsOpen O := by
    refine isOpen_ne_fun ?_ continuous_const
    exact ((continuous_apply 0).comp continuous_subtype_val).sub
      (continuous_const.mul ((continuous_apply 3).comp continuous_subtype_val))
  have : Quot.mk _ ⁻¹' (pε ε hε '' U) = (O ∩ (fun v : cone => φ ε v.1) ⁻¹' U) ∪
      (O ∩ (fun v : cone => φ ε (rvec v.1)) ⁻¹' U) := by
    ext v
    simp only [mem_preimage, mem_image, mem_union, mem_inter_iff]
    constructor
    · rintro ⟨u, hu, h⟩
      obtain ⟨ht, h' | h'⟩ := (pε_eq_iff hε v u).1 h.symm
      · exact Or.inl ⟨ht, h' ▸ hu⟩
      · exact Or.inr ⟨ht, h' ▸ hu⟩
    · rintro (⟨ht, h⟩ | ⟨ht, h⟩)
      · exact ⟨_, h, ((pε_eq_iff hε v _).2 ⟨ht, Or.inl rfl⟩).symm⟩
      · exact ⟨_, h, ((pε_eq_iff hε v _).2 ⟨ht, Or.inr rfl⟩).symm⟩
  rw [this]
  exact ((continuousOn_φ ε).isOpen_inter_preimage hO hU).union
    ((continuousOn_φ_rvec ε).isOpen_inter_preimage hO hU)

theorem one_mul_one : (1 : ℝ) * 1 = 1 := by norm_num

theorem neg_one_mul_neg_one : (-1 : ℝ) * -1 = 1 := by norm_num


def invGroup {S : Type*} [TopologicalSpace S] (τ : S ≃ₜ S) (hτ : τ * τ = 1) :
    Subgroup (S ≃ₜ S) where
  carrier := {1, τ}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl) <;> simp [hτ]
  inv_mem' := by
    rintro a (rfl | rfl) <;> simp [inv_eq_of_mul_eq_one_right hτ]

theorem mem_invGroup {S : Type*} [TopologicalSpace S] {τ : S ≃ₜ S} {hτ : τ * τ = 1}
    {g : S ≃ₜ S} : g ∈ invGroup τ hτ ↔ g = 1 ∨ g = τ := Iff.rfl

instance {S : Type*} [TopologicalSpace S] (τ : S ≃ₜ S) (hτ : τ * τ = 1) :
    Finite (invGroup τ hτ) :=
  ((Set.finite_singleton τ).insert 1).to_subtype

open Classical in
def invHom {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S'] (τ : S ≃ₜ S)
    (hτ : τ * τ = 1) (hτ1 : τ ≠ 1) (τ' : S' ≃ₜ S') (hτ' : τ' * τ' = 1) :
    invGroup τ hτ →* invGroup τ' hτ' where
  toFun g := if (g : S ≃ₜ S) = 1 then 1 else ⟨τ', Or.inr rfl⟩
  map_one' := by simp
  map_mul' := by
    rintro ⟨a, rfl | rfl⟩ ⟨b, rfl | rfl⟩ <;> apply Subtype.ext <;> simp [hτ, hτ1, hτ']

theorem invHom_one {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S'] (τ : S ≃ₜ S)
    (hτ : τ * τ = 1) (hτ1 : τ ≠ 1) (τ' : S' ≃ₜ S') (hτ' : τ' * τ' = 1) (x : S') :
    (invHom τ hτ hτ1 τ' hτ' ⟨1, Or.inl rfl⟩ : S' ≃ₜ S') x = x := by
  simp [invHom]

theorem invHom_τ {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S'] (τ : S ≃ₜ S)
    (hτ : τ * τ = 1) (hτ1 : τ ≠ 1) (τ' : S' ≃ₜ S') (hτ' : τ' * τ' = 1) (x : S') :
    (invHom τ hτ hτ1 τ' hτ' ⟨τ, Or.inr rfl⟩ : S' ≃ₜ S') x = τ' x := by
  simp [invHom, hτ1]

structure InvOpen where
  S : Opens 𝕏
  inv : ∀ x ∈ S, σfun x ∈ S
  mem : (⟨WithLp.toLp 2 ![0, 1, 0], by simp⟩ : 𝕏) ∈ S

def InvOpen.σS (S : InvOpen) : S.S ≃ₜ S.S where
  toFun x := ⟨σfun x, S.inv x x.2⟩
  invFun x := ⟨σfun x, S.inv x x.2⟩
  left_inv x := Subtype.ext (σfun_σfun x)
  right_inv x := Subtype.ext (σfun_σfun x)
  continuous_toFun := (continuous_σfun.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_σfun.comp continuous_subtype_val).subtype_mk _

theorem InvOpen.σS_mul_self (S : InvOpen) : S.σS * S.σS = 1 :=
  Homeomorph.ext fun x => Subtype.ext (σfun_σfun x)

theorem InvOpen.σS_ne_one (S : InvOpen) : S.σS ≠ 1 := by
  intro h
  have := congrArg (fun x : S.S => x.1.1 1) (DFunLike.congr_fun h ⟨_, S.mem⟩)
  simp [InvOpen.σS] at this
  norm_num at this

theorem InvOpen.interior_fixed (S : InvOpen) : interior {x : S.S | S.σS x = x} = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro y hy
  set W : Set 𝕏 := Subtype.val '' interior {x : S.S | S.σS x = x}
  have hW : IsOpen W := S.S.isOpen.isOpenMap_subtype_val _ isOpen_interior
  have hfix : ∀ z ∈ W, z.1 1 = 0 := by
    rintro _ ⟨z, hz, rfl⟩
    have hz' : z ∈ {x : S.S | S.σS x = x} := interior_subset hz
    have hz'' : S.σS z = z := hz'
    have := congrArg (fun x : S.S => x.1.1 1) hz''
    simp [InvOpen.σS] at this
    linarith
  let f : ℝ → 𝕏 := fun t => ⟨y.1.1 + t • EuclideanSpace.single 1 1, by
    simpa using y.1.2⟩
  have hf : Continuous f :=
    (continuous_const.add (continuous_id.smul continuous_const)).subtype_mk _
  have hy1 : y.1.1 1 = 0 := hfix _ ⟨y, hy, rfl⟩
  have hpre : f ⁻¹' W = {0} := by
    ext t
    simp only [mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro ht
      have := hfix _ ht
      simpa [f, hy1] using this
    · rintro rfl
      have : f 0 = y.1 := by ext1; simp [f]
      rw [this]
      exact ⟨y, hy, rfl⟩
  exact not_isOpen_singleton (0 : ℝ) (hpre ▸ hW.preimage hf)

def chart (S : InvOpen) (ε : ℝ) (hε : ε * ε = 1) :
    OrbifoldChart (continuousGroupoid 𝕏) X where
  source := S.S
  group := invGroup S.σS S.σS_mul_self
  finite_group := inferInstance
  group_mem g hg := by
    rcases hg with rfl | rfl
    · exact ⟨OpenPartialHomeomorph.ofSet S.S S.S.isOpen,
        mem_groupoid_of_pregroupoid.2 ⟨trivial, trivial⟩, rfl, fun _ => rfl⟩
    · refine ⟨σH.toOpenPartialHomeomorph.restrOpen S.S S.S.isOpen,
        mem_groupoid_of_pregroupoid.2 ⟨trivial, trivial⟩, by simp, fun _ => rfl⟩
  interior_fixedPoints g hg hne := by
    rcases hg with rfl | rfl
    · exact absurd rfl hne
    · exact S.interior_fixed
  proj x := pε ε hε x
  continuous_proj := (continuous_pε hε).comp continuous_subtype_val
  isOpenMap_proj := (isOpenMap_pε hε).comp S.S.isOpen.isOpenMap_subtype_val
  proj_eq_proj_iff x y := by
    rw [pε_eq_pε_iff hε]
    constructor
    · rintro (h | h)
      · exact ⟨1, Or.inl rfl, Subtype.ext h.symm⟩
      · exact ⟨S.σS, Or.inr rfl, Subtype.ext h.symm⟩
    · rintro ⟨g, (rfl | rfl), rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl

def chartHom (S S' : InvOpen) {ε ε' : ℝ} (hε : ε * ε = 1) (hε' : ε' * ε' = 1)
    (e : OpenPartialHomeomorph 𝕏 𝕏) (he : e.source = S.S) (hmap : ∀ x ∈ S.S, e x ∈ S'.S)
    (hσ : ∀ x ∈ S.S, e (σfun x) = σfun (e x)) (hp : ∀ x ∈ S.S, pε ε' hε' (e x) = pε ε hε x) :
    (chart S ε hε).Hom id (chart S' ε' hε') where
  toFun x := ⟨e x, hmap x x.2⟩
  mem := ⟨e, mem_groupoid_of_pregroupoid.2 ⟨trivial, trivial⟩, he, fun _ => rfl⟩
  hom := invHom S.σS S.σS_mul_self S.σS_ne_one S'.σS S'.σS_mul_self
  map_apply g x := by
    rcases g with ⟨g, rfl | rfl⟩
    · exact (invHom_one S.σS S.σS_mul_self S.σS_ne_one S'.σS S'.σS_mul_self _).symm
    · exact (Subtype.ext (hσ x x.2)).trans
        (invHom_τ S.σS S.σS_mul_self S.σS_ne_one S'.σS S'.σS_mul_self _).symm
  proj_apply x := hp x x.2

def chartId (S : InvOpen) {ε : ℝ} (hε : ε * ε = 1) : (chart S ε hε).Hom id (chart S ε hε) :=
  chartHom S S hε hε (OpenPartialHomeomorph.ofSet S.S S.S.isOpen) rfl (fun x hx => hx)
    (fun _ _ => rfl) (fun _ _ => rfl)


def topOpen : InvOpen := ⟨⊤, fun _ _ => trivial, trivial⟩

def puncOpen : InvOpen where
  S := ⟨{x | sq3 x ≠ 0}, isOpen_ne_fun continuous_sq3 continuous_const⟩
  inv x hx := by simpa [sq3_σfun] using hx
  mem := by show sq3 _ ≠ 0; simp [sq3]

def invFun' (x : 𝕏) : 𝕏 := ⟨(sq3 x)⁻¹ • x.1, by
  simp only [PiLp.smul_apply, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.2 (by unfold sq3; positivity)) x.2⟩

@[simp] theorem invFun'_apply (x : 𝕏) (i : Fin 3) : (invFun' x).1 i = (sq3 x)⁻¹ * x.1 i := by
  simp [invFun']

theorem sq3_invFun' (x : 𝕏) : sq3 (invFun' x) = (sq3 x)⁻¹ := by
  rcases eq_or_ne (sq3 x) 0 with h | h
  · simp only [sq3, invFun'_apply] at h ⊢
    rw [h]; simp
  · simp only [sq3, invFun'_apply] at h ⊢
    field_simp

theorem invFun'_invFun' {x : 𝕏} (hx : sq3 x ≠ 0) : invFun' (invFun' x) = x := by
  refine ext𝕏 ?_ ?_ ?_ <;> simp only [invFun'_apply, sq3_invFun', inv_inv] <;> field_simp

theorem continuousOn_invFun' : ContinuousOn invFun' {x | sq3 x ≠ 0} := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (((continuous_sq3.comp continuous_subtype_val).inv₀ fun x => x.2).smul
    (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _

def inversion : OpenPartialHomeomorph 𝕏 𝕏 where
  toFun := invFun'
  invFun := invFun'
  source := {x | sq3 x ≠ 0}
  target := {x | sq3 x ≠ 0}
  map_source' x hx := by simpa [sq3_invFun'] using hx
  map_target' x hx := by simpa [sq3_invFun'] using hx
  left_inv' x hx := invFun'_invFun' hx
  right_inv' x hx := invFun'_invFun' hx
  open_source := isOpen_ne_fun continuous_sq3 continuous_const
  open_target := isOpen_ne_fun continuous_sq3 continuous_const
  continuousOn_toFun := continuousOn_invFun'
  continuousOn_invFun := continuousOn_invFun'

theorem invFun'_σfun (x : 𝕏) : invFun' (σfun x) = σfun (invFun' x) :=
  ext𝕏 (by simp [sq3_σfun]) (by simp [sq3_σfun]) (by simp [sq3_σfun])

theorem pε_neg_invFun' {x : 𝕏} (hx : sq3 x ≠ 0) :
    pε (-1) neg_one_mul_neg_one (invFun' x) = pε 1 one_mul_one x := by
  refine mk_eq_mk_iff.2 ⟨(sq3 x)⁻¹, inv_ne_zero hx, Or.inl ?_⟩
  ext i
  fin_cases i <;> simp [ψ, sq3_invFun'] <;> field_simp <;> ring

def chartP : OrbifoldChart (continuousGroupoid 𝕏) X := chart topOpen 1 one_mul_one

def chartM : OrbifoldChart (continuousGroupoid 𝕏) X := chart topOpen (-1) neg_one_mul_neg_one

def chartE : OrbifoldChart (continuousGroupoid 𝕏) X := chart puncOpen 1 one_mul_one

def homEP : chartE.Hom id chartP :=
  chartHom puncOpen topOpen _ _ (OpenPartialHomeomorph.ofSet puncOpen.S puncOpen.S.isOpen) rfl
    (fun _ _ => trivial) (fun _ _ => rfl) (fun _ _ => rfl)

def homEM : chartE.Hom id chartM :=
  chartHom puncOpen topOpen _ _ inversion rfl (fun _ _ => trivial)
    (fun x _ => invFun'_σfun x) (fun _ hx => pε_neg_invFun' hx)

theorem pε_one_zero_notMem {x : 𝕏} (hx : sq3 x = 0) (y : 𝕏) :
    pε (-1) neg_one_mul_neg_one y ≠ pε 1 one_mul_one x := by
  intro h
  have := ((pε_eq_iff neg_one_mul_neg_one ⟨_, ψ_mem one_mul_one x⟩ y).1 h.symm).1
  apply this
  simp [ψ, hx]
  ring

def atlasSet : Set (OrbifoldChart (continuousGroupoid 𝕏) X) := {chartP, chartM, chartE}

theorem mem_rangeE_of_PM {x : X} (hP : x ∈ range chartP.proj) (hM : x ∈ range chartM.proj) :
    x ∈ range chartE.proj := by
  obtain ⟨u, rfl⟩ := hP
  obtain ⟨w, hw⟩ := hM
  have hu : sq3 u.1 ≠ 0 := fun h => pε_one_zero_notMem h w.1 hw
  exact ⟨⟨u.1, by simpa [chartE, chart, puncOpen] using hu⟩, rfl⟩

theorem compat_E (c d : OrbifoldChart (continuousGroupoid 𝕏) X) (x : X)
    (hx : x ∈ range chartE.proj) (hc : Nonempty (chartE.Hom id c))
    (hd : Nonempty (chartE.Hom id d)) :
    ∃ e ∈ atlasSet, x ∈ range e.proj ∧ Nonempty (e.Hom id c) ∧ Nonempty (e.Hom id d) :=
  ⟨chartE, Or.inr (Or.inr rfl), hx, hc, hd⟩

def halfBall : OrbifoldWithBoundary 3 X where
  atlas := atlasSet
  t2Space := inferInstance
  covers x := by
    induction x using Quot.ind with
    | mk v =>
    by_cases h : v.1 0 - 1 * v.1 3 = 0
    · have hM : v.1 0 - -1 * v.1 3 ≠ 0 := by
        intro h'
        exact ne_zero_zero v.2 (by linarith)
      exact ⟨chartM, Or.inr (Or.inl rfl), ⟨φ (-1) v.1, by simp [chartM, chart, topOpen]⟩,
        ((pε_eq_iff neg_one_mul_neg_one v _).2 ⟨hM, Or.inl rfl⟩).symm⟩
    · exact ⟨chartP, Or.inl rfl, ⟨φ 1 v.1, by simp [chartP, chart, topOpen]⟩,
        ((pε_eq_iff one_mul_one v _).2 ⟨h, Or.inl rfl⟩).symm⟩
  compatible c hc d hd := by
    intro x ⟨hxc, hxd⟩
    rcases hc with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl
    · exact ⟨chartP, Or.inl rfl, hxc, ⟨chartId _ _⟩, ⟨chartId _ _⟩⟩
    · exact compat_E _ _ x (mem_rangeE_of_PM hxc hxd) ⟨homEP⟩ ⟨homEM⟩
    · exact compat_E _ _ x hxd ⟨homEP⟩ ⟨chartId _ _⟩
    · exact compat_E _ _ x (mem_rangeE_of_PM hxd hxc) ⟨homEM⟩ ⟨homEP⟩
    · exact ⟨chartM, Or.inr (Or.inl rfl), hxc, ⟨chartId _ _⟩, ⟨chartId _ _⟩⟩
    · exact compat_E _ _ x hxd ⟨homEM⟩ ⟨chartId _ _⟩
    · exact compat_E _ _ x hxc ⟨chartId _ _⟩ ⟨homEP⟩
    · exact compat_E _ _ x hxc ⟨chartId _ _⟩ ⟨homEM⟩
    · exact ⟨chartE, Or.inr (Or.inr rfl), hxc, ⟨chartId _ _⟩, ⟨chartId _ _⟩⟩


theorem stab_refl_iff (v : cone) : (∃ c : ℝ, c ≠ 0 ∧ rvec v.1 = c • v.1) ↔ v.1 1 = 0 := by
  constructor
  · rintro ⟨c, -, h⟩
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [rvec_zero, rvec_one, Pi.smul_apply, smul_eq_mul] at h0 h1
    have hc : c = 1 := by
      have := ne_zero_zero v.2
      exact (mul_right_cancel₀ this (by linarith : c * v.1 0 = 1 * v.1 0))
    subst hc
    linarith
  · intro h
    refine ⟨1, one_ne_zero, ?_⟩
    ext i
    fin_cases i <;> simp [h]

theorem coord_one_iff {ε : ℝ} (hε : ε * ε = 1) {v : cone} {u : 𝕏}
    (h : (Quot.mk _ v : X) = pε ε hε u) : u.1 1 = 0 ↔ v.1 1 = 0 := by
  obtain ⟨ht, h | h⟩ := (pε_eq_iff hε v u).1 h
  · rw [← h, φ_one, div_eq_zero_iff]; simp [ht]
  · rw [← h, φ_one, div_eq_zero_iff]; simp [ht]

abbrev stab (v : cone) : Type :=
  {γ : reflGroup // ∃ c : ℝ, c ≠ 0 ∧ ((γ : 𝔾) : 𝕄) *ᵥ v.1 = c • v.1}

theorem card_isotropy_chart (S : InvOpen) {ε : ℝ} (hε : ε * ε = 1) (v : cone)
    (u : (chart S ε hε).source) (hu : (chart S ε hε).proj u = Quot.mk _ v) :
    Nat.card ((chart S ε hε).isotropy u) = Nat.card (stab v) := by
  have key : S.σS u = u ↔ v.1 1 = 0 := by
    rw [← coord_one_iff hε hu.symm]
    constructor
    · intro h
      have := congrArg (fun x : S.S => x.1.1 1) h
      simp [InvOpen.σS] at this
      linarith
    · intro h
      exact Subtype.ext (ext𝕏 (by simp [InvOpen.σS]) (by simp [InvOpen.σS, h])
        (by simp [InvOpen.σS]))
  symm
  let f : stab v → (chart S ε hε).isotropy u := fun γ =>
    if h : ((γ.1 : 𝔾)) = 1 then 1 else
      ⟨S.σS, Or.inr rfl, key.2 ((stab_refl_iff v).1 (by
        obtain ⟨c, hc, hγ⟩ := γ.2
        have hr : (γ.1 : 𝔾) = refl := (γ.1.2).resolve_left h
        rw [hr, refl_mulVec] at hγ
        exact ⟨c, hc, hγ⟩))⟩
  refine Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
  · rintro ⟨⟨a, ha⟩, ha'⟩ ⟨⟨b, hb⟩, hb'⟩ hab
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · rfl
    · exfalso
      simp only [f, refl_ne_one, dite_true, dite_false] at hab
      exact S.σS_ne_one (congrArg Subtype.val hab).symm
    · exfalso
      simp only [f, refl_ne_one, dite_true, dite_false] at hab
      exact S.σS_ne_one (congrArg Subtype.val hab)
    · rfl
  · rintro ⟨g, hg, hgu⟩
    rcases hg with rfl | rfl
    · exact ⟨⟨1, ⟨1, one_ne_zero, by simp⟩⟩, by simp [f]; rfl⟩
    · have hv : v.1 1 = 0 := key.1 hgu
      obtain ⟨c, hc, hrc⟩ := (stab_refl_iff v).2 hv
      refine ⟨⟨⟨refl, Or.inr rfl⟩, ⟨c, hc, by rw [refl_mulVec]; exact hrc⟩⟩, ?_⟩
      simp only [f, refl_ne_one, dite_false]

theorem card_isotropy (x : X) (v : cone) (hx : x = Quot.mk _ v) :
    Nat.card (halfBall.isotropyGroup x) = Nat.card (stab v) := by
  obtain ⟨hc, hu⟩ := (halfBall.covers x).choose_spec
  have hproj := hu.choose_spec
  rw [OrbifoldAtlas.isotropyGroup]
  revert hproj
  generalize (halfBall.covers x).choose_spec.2.choose = u
  revert u
  generalize (halfBall.covers x).choose = c at hc ⊢
  intro u hproj
  rcases hc with rfl | rfl | rfl
  · exact card_isotropy_chart _ _ v u (hproj.trans hx)
  · exact card_isotropy_chart _ _ v u (hproj.trans hx)
  · exact card_isotropy_chart _ _ v u (hproj.trans hx)

theorem isCyclic_of_card_le_two' (K : Type*) [Group K] [Finite K] (hK : Nat.card K ≤ 2) :
    IsCyclic K := by
  have h0 : 0 < Nat.card K := Nat.card_pos
  interval_cases h : Nat.card K
  · exact @isCyclic_of_subsingleton _ _ (Finite.card_le_one_iff_subsingleton.mp h.le)
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact isCyclic_of_prime_card h

theorem nonempty_mulEquiv_of_card_eq {G H : Type*} [Group G] [Group H] [Finite G]
    (h : Nat.card G = Nat.card H) (h2 : Nat.card G ≤ 2) : Nonempty (G ≃* H) := by
  have : Finite H := Nat.finite_of_card_ne_zero (h ▸ (Nat.card_pos (α := G)).ne')
  have := isCyclic_of_card_le_two' G h2
  have := isCyclic_of_card_le_two' H (h ▸ h2)
  exact ⟨mulEquivOfCyclicCardEq h⟩

theorem card_reflGroup_le : Nat.card reflGroup ≤ 2 := by
  have e : Nat.card reflGroup = Nat.card (({1, refl} : Set 𝔾)) := rfl
  rw [e, Nat.card_coe_set_eq]
  exact (Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])

theorem nonempty_rayStabilizer_mulEquiv (v : cone) :
    Nonempty (rayStabilizer reflGroup v.1 ≃* halfBall.isotropyGroup (Quot.mk _ v : X)) := by
  have hc : Nat.card (rayStabilizer reflGroup v.1) = Nat.card (stab v) := rfl
  refine nonempty_mulEquiv_of_card_eq (hc.trans (card_isotropy _ v rfl).symm) ?_
  rw [hc]
  exact (Finite.card_subtype_le _).trans card_reflGroup_le


def halfBallKleinian : KleinianStructure halfBall where
  group := reflGroup
  isometry := reflGroup_isometry
  discreteTopology := inferInstance
  homeo := Homeomorph.refl X
  isotropy v := nonempty_rayStabilizer_mulEquiv v

def sigmaHomeo : (Σ _ : Unit, X) ≃ₜ ((∅ : Set X)ᶜ : Set X) where
  toFun a := ⟨a.2, by simp⟩
  invFun x := ⟨(), x.1⟩
  left_inv a := by rcases a with ⟨⟨⟩, x⟩; rfl
  right_inv x := rfl
  continuous_toFun := (continuous_sigma fun _ => continuous_id).subtype_mk fun _ => by simp
  continuous_invFun := continuous_sigmaMk.comp continuous_subtype_val

def halfBallKleinianWithNodes : KleinianStructureWithNodes halfBall where
  nodes := ∅
  isNode := by simp
  ι := Unit
  finite_ι := inferInstance
  nonempty_ι := inferInstance
  group _ := reflGroup
  isometry _ := reflGroup_isometry
  discreteTopology _ := inferInstance
  homeo := sigmaHomeo
  isotropy _ v := nonempty_rayStabilizer_mulEquiv v
  horoball x hx := absurd hx (by rw [frontier_empty]; exact Set.notMem_empty x)


namespace Gamma2Model

open MeasureTheory UpperHalfPlane
open scoped MatrixGroups Pointwise ENNReal

def toPGL2 : SL(2, ℤ) →* PGL(2, ℝ) :=
  ProjGenLinGroup.mk.comp (SpecialLinearGroup.mapGL ℝ)

theorem toPGL2_smul (g : SL(2, ℤ)) (z : ℍ) : toPGL2 g • z = g • z := by
  simp only [toPGL2, MonoidHom.coe_comp, Function.comp_apply, pglMk_smul]
  rfl

def gamma2 : Subgroup PGL(2, ℝ) := (CongruenceSubgroup.Gamma 2).map toPGL2

abbrev slZ : Subgroup SL(2, ℝ) := (SpecialLinearGroup.map (Int.castRingHom ℝ)).range

def slZToPGL (δ : slZ) : PGL(2, ℝ) := ProjGenLinGroup.mk (SpecialLinearGroup.mapGL ℝ δ.1)

theorem mapGL_map (g : SL(2, ℤ)) :
    SpecialLinearGroup.mapGL ℝ (SpecialLinearGroup.map (Int.castRingHom ℝ) g) =
      SpecialLinearGroup.mapGL ℝ g := by
  ext i j; simp

theorem slZ_smul (g : SL(2, ℤ)) (z : ℍ) :
    (⟨SpecialLinearGroup.map (Int.castRingHom ℝ) g, g, rfl⟩ : slZ) • z = g • z := by
  change SpecialLinearGroup.mapGL ℝ (SpecialLinearGroup.map (Int.castRingHom ℝ) g) • z =
    SpecialLinearGroup.mapGL ℝ g • z
  rw [mapGL_map]

instance : ProperlyDiscontinuousSMul gamma2 ℍ where
  finite_disjoint_inter_image {K L} hK hL := by
    have hS := ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := slZ) hK hL
    refine ((hS.image slZToPGL).preimage Subtype.val_injective.injOn).subset ?_
    rintro ⟨γ, g, hg, rfl⟩ hγ
    refine ⟨⟨_, g, rfl⟩, ?_, ?_⟩
    · have : (fun z : ℍ => (⟨_, g, rfl⟩ : slZ) • z) =
          fun z => (⟨toPGL2 g, g, hg, rfl⟩ : gamma2) • z := by
        funext z; rw [slZ_smul, Subgroup.smul_def, toPGL2_smul]
      simp only [Set.mem_ofPred_eq] at hγ ⊢
      rwa [this]
    · simp [slZToPGL, toPGL2, mapGL_map]

instance : ContinuousConstSMul gamma2 ℍ where
  continuous_const_smul γ := by
    obtain ⟨g, -, hg⟩ := γ.2
    have : (fun z : ℍ => γ • z) = fun z => g • z := by
      funext z; rw [Subgroup.smul_def, ← hg, toPGL2_smul]
    rw [this]
    exact continuous_const_smul (SpecialLinearGroup.mapGL ℝ g)

theorem odd_of_cast {x : ℤ} (h : (x : ZMod 2) = 1) : x % 2 = 1 := by
  have := (ZMod.intCast_eq_intCast_iff' x 1 2).mp (by simpa using h)
  omega

theorem even_of_cast {x : ℤ} (h : (x : ZMod 2) = 0) : x % 2 = 0 := by
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd x 2).mp h
  omega

theorem det_mapGL (g : SL(2, ℤ)) : (SpecialLinearGroup.mapGL ℝ g).val.det = 1 :=
  (SpecialLinearGroup.map (Int.castRingHom ℝ) g).2

theorem eq_one_of_smul_eq (γ : gamma2) (z : ℍ) (h : γ • z = z) : γ = 1 := by
  obtain ⟨γ, g, hg, rfl⟩ := γ
  rw [Subgroup.smul_def, toPGL2_smul] at h
  change SpecialLinearGroup.mapGL ℝ g • z = z at h
  have hdet : 0 < (SpecialLinearGroup.mapGL ℝ g).val.det := by rw [det_mapGL]; norm_num
  by_cases hc : SpecialLinearGroup.mapGL ℝ g ∈ Subgroup.center _
  · exact Subtype.ext (ProjGenLinGroup.mk_eq_one.mpr hc)
  exfalso
  have hell := isElliptic_of_exists_smul_eq_self hdet hc ⟨z, h⟩
  rw [SetLike.mem_coe, CongruenceSubgroup.Gamma_mem] at hg
  obtain ⟨h00, h01, h10, h11⟩ := hg
  have a := odd_of_cast h00
  have b := even_of_cast h01
  have c := even_of_cast h10
  have d := odd_of_cast h11
  have hd : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.2; rwa [Matrix.det_fin_two] at this
  have hdisc : ((g 0 0 + g 1 1 : ℤ) : ℝ) ^ 2 < 4 := by
    have h2 := hell
    rw [GeneralLinearGroup.IsElliptic, Matrix.IsElliptic, Matrix.discr_fin_two, det_mapGL,
      Matrix.trace_fin_two] at h2
    push_cast
    simpa [SpecialLinearGroup.mapGL] using h2
  have hdisc' : (g 0 0 + g 1 1) ^ 2 < 4 := by exact_mod_cast hdisc
  have h1 : g 0 0 + g 1 1 = 0 := by
    have : -2 < g 0 0 + g 1 1 ∧ g 0 0 + g 1 1 < 2 := by constructor <;> nlinarith
    omega
  obtain ⟨k, hk⟩ : ∃ k, g 0 0 = 2 * k + 1 := ⟨g 0 0 / 2, by omega⟩
  obtain ⟨m, hm⟩ : ∃ m, g 0 1 = 2 * m := ⟨g 0 1 / 2, by omega⟩
  obtain ⟨n, hn⟩ : ∃ n, g 1 0 = 2 * n := ⟨g 1 0 / 2, by omega⟩
  have h11' : g 1 1 = -(2 * k + 1) := by omega
  rw [hk, hm, hn, h11'] at hd
  have : 4 * (k * k + k + m * n) = -2 := by linear_combination -hd
  omega


def R00 : Fin 6 → ℤ := ![1, 0, 1, 0, 1, 1]
def R01 : Fin 6 → ℤ := ![0, -1, 1, -1, -1, 0]
def R10 : Fin 6 → ℤ := ![0, 1, 0, 1, 1, 1]
def R11 : Fin 6 → ℤ := ![1, 0, 1, 1, 0, 1]
def B00 : Fin 6 → ZMod 2 := ![1, 0, 1, 0, 1, 1]
def B01 : Fin 6 → ZMod 2 := ![0, 1, 1, 1, 1, 0]
def B10 : Fin 6 → ZMod 2 := ![0, 1, 0, 1, 1, 1]
def B11 : Fin 6 → ZMod 2 := ![1, 0, 1, 1, 0, 1]

theorem cast_R (i : Fin 6) : ((R00 i : ℤ) : ZMod 2) = B00 i ∧ ((R01 i : ℤ) : ZMod 2) = B01 i ∧
    ((R10 i : ℤ) : ZMod 2) = B10 i ∧ ((R11 i : ℤ) : ZMod 2) = B11 i := by
  fin_cases i <;> simp [R00, R01, R10, R11, B00, B01, B10, B11]

def rep (i : Fin 6) : SL(2, ℤ) :=
  ⟨!![R00 i, R01 i; R10 i, R11 i], by
    rw [Matrix.det_fin_two_of]; fin_cases i <;> simp [R00, R01, R10, R11]⟩

theorem coe_rep (i : Fin 6) :
    (rep i : Matrix (Fin 2) (Fin 2) ℤ) = !![R00 i, R01 i; R10 i, R11 i] := rfl

theorem key_exists : ∀ a b c d : ZMod 2, a * d - b * c = 1 → ∃ i : Fin 6,
    B00 i * a + B01 i * c = 1 ∧ B00 i * b + B01 i * d = 0 ∧
    B10 i * a + B11 i * c = 0 ∧ B10 i * b + B11 i * d = 1 := by
  unfold B00 B01 B10 B11; decide

theorem key_inj : ∀ i j : Fin 6, B00 i = B00 j → B01 i = B01 j → B10 i = B10 j →
    B11 i = B11 j → i = j := by
  unfold B00 B01 B10 B11; decide

theorem coe_mul_SL (h g : SL(2, ℤ)) : ((h * g : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
    (h : Matrix (Fin 2) (Fin 2) ℤ) * (g : Matrix (Fin 2) (Fin 2) ℤ) := rfl

theorem exists_rep (g : SL(2, ℤ)) : ∃ i, rep i * g ∈ CongruenceSubgroup.Gamma 2 := by
  have hd : (g : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * (g : Matrix (Fin 2) (Fin 2) ℤ) 1 1 -
      (g : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * (g : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 1 := by
    have := g.2; rwa [Matrix.det_fin_two] at this
  have hd' := congrArg (Int.cast : ℤ → ZMod 2) hd
  push_cast at hd'
  obtain ⟨i, h1, h2, h3, h4⟩ := key_exists _ _ _ _ hd'
  obtain ⟨c1, c2, c3, c4⟩ := cast_R i
  refine ⟨i, CongruenceSubgroup.Gamma_mem.mpr ?_⟩
  simp only [coe_mul_SL, coe_rep, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, Int.cast_add, Int.cast_mul, c1, c2, c3, c4]
  exact ⟨h1, h2, h3, h4⟩

theorem cast_mul_of_mem {h : SL(2, ℤ)} (hh : h ∈ CongruenceSubgroup.Gamma 2) (g : SL(2, ℤ))
    (a b : Fin 2) : ((((h * g : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) a b : ℤ) : ZMod 2) =
      ((g : Matrix (Fin 2) (Fin 2) ℤ) a b : ZMod 2) := by
  obtain ⟨h00, h01, h10, h11⟩ := CongruenceSubgroup.Gamma_mem.mp hh
  rw [coe_mul_SL, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases a <;> simp [h00, h01, h10, h11]

theorem rep_eq_of_mem {h : SL(2, ℤ)} (hh : h ∈ CongruenceSubgroup.Gamma 2) {i j : Fin 6}
    (hij : h * rep i = rep j ∨ h * rep i = -rep j) : i = j := by
  have key : ∀ a b : Fin 2, (((rep i : Matrix (Fin 2) (Fin 2) ℤ) a b : ℤ) : ZMod 2) =
      ((rep j : Matrix (Fin 2) (Fin 2) ℤ) a b : ZMod 2) := by
    intro a b
    rw [← cast_mul_of_mem hh]
    rcases hij with e | e <;> rw [e]
    rw [SpecialLinearGroup.coe_neg, Matrix.neg_apply, Int.cast_neg, ZMod.neg_eq_self_mod_two]
  obtain ⟨a1, a2, a3, a4⟩ := cast_R i
  obtain ⟨b1, b2, b3, b4⟩ := cast_R j
  have k1 := key 0 0; have k2 := key 0 1; have k3 := key 1 0; have k4 := key 1 1
  simp only [coe_rep, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one] at k1 k2 k3 k4
  exact key_inj i j (by rw [← a1, ← b1, k1]) (by rw [← a2, ← b2, k2]) (by rw [← a3, ← b3, k3])
    (by rw [← a4, ← b4, k4])


theorem volume_eq_zero_of_coe {s : Set ℍ} (h : volume ((↑) '' s : Set ℂ) = 0) :
    volume s = 0 := by
  rw [volume_eq_lintegral]; exact setLIntegral_measure_zero _ _ h

theorem volume_re_eq (c : ℝ) : volume {w : ℂ | w.re = c} = 0 := by
  have hm := Complex.volume_preserving_equiv_real_prod
  have : {w : ℂ | w.re = c} = Complex.measurableEquivRealProd ⁻¹' ({c} ×ˢ univ) := by
    ext w; simp [Complex.measurableEquivRealProd]
  rw [this, hm.measure_preimage
    (measurableSet_singleton c |>.prod MeasurableSet.univ).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]

theorem volume_fd_diff : volume (ModularGroup.fd \ ModularGroup.fdo) = 0 := by
  apply volume_eq_zero_of_coe
  refine measure_mono_null (t := Metric.sphere 0 1 ∪ {w : ℂ | w.re = 1 / 2} ∪
    {w : ℂ | w.re = -(1 / 2)}) ?_ ?_
  · rintro _ ⟨z, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
    simp only [ModularGroup.fdo, Set.mem_ofPred_eq, not_and_or, not_lt] at h3
    rcases h3 with h3 | h3
    · left; left
      have h' : ‖(z : ℂ)‖ ^ 2 = 1 := by
        rw [← Complex.normSq_eq_norm_sq]; exact le_antisymm h3 h1
      have h0 := norm_nonneg (z : ℂ)
      have : ‖(z : ℂ)‖ = 1 := le_antisymm (by nlinarith) (by nlinarith)
      simpa using this
    · have : |z.re| = 1 / 2 := le_antisymm h2 h3
      rcases abs_eq (by norm_num : (0:ℝ) ≤ 1 / 2) |>.mp this with h | h
      · left; right; simpa using h
      · right; simpa using h
  · exact measure_union_null (measure_union_null (Measure.addHaar_sphere _ _ _)
      (volume_re_eq _)) (volume_re_eq _)

theorem smul_set_SL (g : SL(2, ℤ)) (s : Set ℍ) :
    g • s = (SpecialLinearGroup.mapGL ℝ g : GL (Fin 2) ℝ) • s := rfl

theorem volume_smul_SL (g : SL(2, ℤ)) (s : Set ℍ) : volume (g • s) = volume s := by
  rw [smul_set_SL, measure_smul]

theorem volume_smul_fd_inter {g : SL(2, ℤ)} (h1 : g ≠ 1) (hm1 : g ≠ -1) :
    volume (g • ModularGroup.fd ∩ ModularGroup.fd) = 0 := by
  refine measure_mono_null (t := (ModularGroup.fd \ ModularGroup.fdo) ∪
    g • (ModularGroup.fd \ ModularGroup.fdo)) ?_
    (measure_union_null volume_fd_diff (by rw [volume_smul_SL]; exact volume_fd_diff))
  rintro w ⟨⟨z, hz, rfl⟩, hw⟩
  by_cases hwo : g • z ∈ ModularGroup.fdo
  · by_cases hzo : z ∈ ModularGroup.fdo
    · rcases ModularGroup.eq_one_or_neg_one_of_mem_fdo_mem_fdo hzo hwo with h | h
      · exact absurd h h1
      · exact absurd h hm1
    · exact Or.inr ⟨z, ⟨hz, hzo⟩, rfl⟩
  · exact Or.inl ⟨hw, hwo⟩


theorem lintegral_Ici_lt_top :
    ∫⁻ y in Ici (1 / 2 : ℝ), (((1 / ‖y‖₊) ^ 2 : NNReal) : ℝ≥0∞) < ∞ := by
  have hI : IntegrableOn (fun t : ℝ => t ^ (-2 : ℝ)) (Ioi (1 / 4)) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)
  refine lt_of_le_of_lt ?_ hI.setLIntegral_lt_top
  refine le_trans (lintegral_mono_set (Ici_subset_Ioi.mpr (by norm_num : (1 / 4 : ℝ) < 1 / 2)))
    ?_
  refine setLIntegral_mono' measurableSet_Ioi fun y hy => ?_
  have hy0 : 0 < y := lt_trans (by norm_num) (mem_Ioi.mp hy)
  rw [Real.rpow_neg hy0.le, ← ENNReal.ofReal_coe_nnreal]
  apply le_of_eq
  congr 1
  simp [Real.nnnorm_of_nonneg hy0.le]

theorem volume_fd_lt_top : volume ModularGroup.fd < ∞ := by
  rw [volume_eq_lintegral]
  have hsub : ((↑) '' ModularGroup.fd : Set ℂ) ⊆
      Complex.measurableEquivRealProd ⁻¹' (Icc (-(1 / 2)) (1 / 2) ×ˢ Ici (1 / 2)) := by
    rintro _ ⟨z, ⟨h1, h2⟩, rfl⟩
    have hre := abs_le.mp h2
    have him : 1 / 2 ≤ z.im := by
      have := z.im_pos
      have : (1:ℝ) ≤ z.re * z.re + z.im * z.im := by simpa [Complex.normSq_apply] using h1
      nlinarith
    simp only [Complex.measurableEquivRealProd, mem_preimage, mem_prod, mem_Icc, mem_Ici]
    exact ⟨hre, him⟩
  refine lt_of_le_of_lt (lintegral_mono_set hsub) ?_
  have e := Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage_emb
    Complex.measurableEquivRealProd.measurableEmbedding
    (fun p : ℝ × ℝ => (((1 / ‖p.2‖₊) ^ 2 : NNReal) : ℝ≥0∞))
    (Icc (-(1 / 2)) (1 / 2) ×ˢ Ici (1 / 2))
  refine lt_of_le_of_lt (le_of_eq e) ?_
  rw [Measure.volume_eq_prod, setLIntegral_prod _ (Measurable.aemeasurable (by fun_prop))]
  dsimp only
  rw [setLIntegral_const, Real.volume_Icc]
  exact ENNReal.mul_lt_top lintegral_Ici_lt_top ENNReal.ofReal_lt_top


theorem gamma2_smul (γ : gamma2) : ∃ h ∈ CongruenceSubgroup.Gamma 2, γ.1 = toPGL2 h ∧
    ∀ z : ℍ, γ • z = h • z := by
  obtain ⟨γ, h, hh, rfl⟩ := γ
  exact ⟨h, hh, rfl, fun z => by rw [Subgroup.smul_def, toPGL2_smul]⟩

theorem gamma2_smul_set (γ : gamma2) : ∃ h ∈ CongruenceSubgroup.Gamma 2, γ.1 = toPGL2 h ∧
    ∀ s : Set ℍ, γ • s = h • s := by
  obtain ⟨h, hh, e, he⟩ := gamma2_smul γ
  refine ⟨h, hh, e, fun s => ?_⟩
  ext z; simp only [mem_smul_set, he]

def fd2 : Set ℍ := ⋃ i, rep i • ModularGroup.fd

theorem isClosed_fd2 : IsClosed fd2 :=
  isClosed_iUnion_of_finite fun i => by
    rw [smul_set_SL]; exact ModularGroup.isClosed_fd.smul _

theorem volume_fd2_lt_top : volume fd2 < ∞ := by
  refine lt_of_le_of_lt (measure_iUnion_le _) ?_
  simp only [volume_smul_SL, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  exact ENNReal.mul_lt_top (by simp) volume_fd_lt_top

theorem toPGL2_neg_one : toPGL2 (-1) = 1 := by
  rw [toPGL2, MonoidHom.coe_comp, Function.comp_apply, ProjGenLinGroup.mk_eq_one,
    Subgroup.mem_center_iff]
  intro g
  ext i j
  simp

theorem qmp_gamma2 (γ : gamma2) :
    Measure.QuasiMeasurePreserving ((γ • ·) : ℍ → ℍ) volume volume := by
  obtain ⟨h, -, -, he⟩ := gamma2_smul γ
  have hf : ((γ • ·) : ℍ → ℍ) = ((SpecialLinearGroup.mapGL ℝ h : GL (Fin 2) ℝ) • ·) :=
    funext he
  rw [hf]
  have hm : Measurable ((SpecialLinearGroup.mapGL ℝ h : GL (Fin 2) ℝ) • · : ℍ → ℍ) :=
    (continuous_const_smul _).measurable
  refine ⟨hm, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
  rw [Measure.map_apply hm hs, measure_preimage_smul]
  exact h0

theorem isFundamentalDomain_fd2 : IsFundamentalDomain gamma2 fd2 volume := by
  refine IsFundamentalDomain.mk'' isClosed_fd2.measurableSet.nullMeasurableSet
    (Filter.Eventually.of_forall fun z => ?_) (fun γ hγ => ?_) qmp_gamma2
  · obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd z
    obtain ⟨i, hi⟩ := exists_rep g
    refine ⟨⟨toPGL2 (rep i * g), _, hi, rfl⟩, mem_iUnion.mpr ⟨i, g • z, hg, ?_⟩⟩
    rw [Subgroup.smul_def, toPGL2_smul, mul_smul]
  · obtain ⟨h, hh, e, he⟩ := gamma2_smul_set γ
    rw [MeasureTheory.AEDisjoint, he, fd2, smul_set_iUnion, iUnion_inter]
    refine measure_iUnion_null fun i => ?_
    rw [inter_iUnion]
    refine measure_iUnion_null fun j => ?_
    rw [smul_smul]
    by_cases h1 : (rep j)⁻¹ * (h * rep i) = 1
    · exfalso
      have hij := (inv_mul_eq_one.mp h1).symm
      obtain rfl := rep_eq_of_mem hh (Or.inl hij)
      have : h = 1 := by simpa using hij
      exact hγ (Subtype.ext (by rw [e, this, map_one]; rfl))
    by_cases h2 : (rep j)⁻¹ * (h * rep i) = -1
    · exfalso
      have hij : h * rep i = -rep j := by rw [inv_mul_eq_iff_eq_mul.mp h2, mul_neg_one]
      obtain rfl := rep_eq_of_mem hh (Or.inr hij)
      have : h = -1 := mul_right_cancel (hij.trans (neg_one_mul _).symm)
      exact hγ (Subtype.ext (by rw [e, this]; exact toPGL2_neg_one))
    have := volume_smul_fd_inter h1 h2
    rw [← volume_smul_SL (rep j), smul_set_inter, smul_smul, mul_inv_cancel_left] at this
    exact this


local notation "𝔼" => EuclideanSpace ℝ (Fin 2)

abbrev Q2 : Type := Quotient (MulAction.orbitRel gamma2 ℍ)

instance : T2Space Q2 := t2Space_of_properlyDiscontinuousSMul_of_t2Space

def trivChart (d : OpenPartialHomeomorph 𝔼 Q2) : OrbifoldChart (continuousGroupoid 𝔼) Q2 where
  source := ⟨d.source, d.open_source⟩
  group := ⊥
  finite_group := inferInstance
  group_mem g hg := by
    rw [Subgroup.mem_bot] at hg
    subst hg
    exact ⟨OpenPartialHomeomorph.ofSet d.source d.open_source,
      mem_groupoid_of_pregroupoid.2 ⟨trivial, trivial⟩, rfl, fun _ => rfl⟩
  interior_fixedPoints g hg hne := absurd (Subgroup.mem_bot.mp hg) hne
  proj x := d x
  continuous_proj := d.continuousOn.comp_continuous continuous_subtype_val fun x => x.2
  isOpenMap_proj := d.isOpenEmbedding_restrict.isOpenMap
  proj_eq_proj_iff x y := by
    constructor
    · intro h; exact ⟨1, one_mem _, Subtype.ext (d.injOn x.2 y.2 h)⟩
    · rintro ⟨g, hg, rfl⟩; rw [Subgroup.mem_bot.mp hg]; rfl

def trivHom (d d' : OpenPartialHomeomorph 𝔼 Q2) (e : OpenPartialHomeomorph 𝔼 𝔼)
    (he : e.source = d.source) (hmap : ∀ x ∈ d.source, e x ∈ d'.source)
    (hp : ∀ x ∈ d.source, d' (e x) = d x) : (trivChart d).Hom id (trivChart d') where
  toFun x := ⟨e x, hmap x x.2⟩
  mem := ⟨e, mem_groupoid_of_pregroupoid.2 ⟨trivial, trivial⟩, he, fun _ => rfl⟩
  hom := 1
  map_apply g x := by
    have : (g : (trivChart d).source ≃ₜ (trivChart d).source) = 1 := Subgroup.mem_bot.mp g.2
    rw [this]; rfl
  proj_apply x := hp x x.2

def atlasSet2 : Set (OrbifoldChart (continuousGroupoid 𝔼) Q2) := range trivChart

theorem compatible2 (d₁ d₂ : OpenPartialHomeomorph 𝔼 Q2) :
    OrbifoldChart.Compatible atlasSet2 (trivChart d₁) (trivChart d₂) := by
  rintro x ⟨⟨y₁, rfl⟩, ⟨y₂, hy₂⟩⟩
  have hs : IsOpen (d₁.source ∩ d₁ ⁻¹' d₂.target) := d₁.isOpen_inter_preimage d₂.open_target
  set d₃ := d₁.restrOpen _ hs with hd₃
  have hsrc : d₃.source = d₁.source ∩ d₁ ⁻¹' d₂.target := by
    rw [hd₃, OpenPartialHomeomorph.restrOpen_source, ← inter_assoc, inter_self]
  have hy₁ : (y₁ : 𝔼) ∈ d₃.source := by
    rw [hsrc]
    refine ⟨y₁.2, ?_⟩
    show d₁ y₁ ∈ d₂.target
    have : d₂ y₂ = d₁ y₁ := hy₂
    rw [← this]; exact d₂.map_source y₂.2
  refine ⟨trivChart d₃, ⟨d₃, rfl⟩, ⟨⟨y₁, hy₁⟩, rfl⟩, ⟨trivHom d₃ d₁
    (OpenPartialHomeomorph.ofSet d₃.source d₃.open_source) rfl
    (fun x hx => (hsrc ▸ hx).1) (fun x hx => rfl)⟩, ⟨trivHom d₃ d₂ (d₃.trans d₂.symm) ?_
    (fun x hx => d₂.map_target (hsrc ▸ hx).2) (fun x hx => d₂.right_inv (hsrc ▸ hx).2)⟩⟩
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
  refine inter_eq_left.mpr fun x hx => ?_
  exact (hsrc ▸ hx).2

theorem freeStab (z : ℍ) : MulAction.stabilizer gamma2 z = ⊥ :=
  (Subgroup.eq_bot_iff_forall _).mpr fun γ hγ => eq_one_of_smul_eq γ z hγ

def jH : OpenPartialHomeomorph ℍ 𝔼 :=
  (Complex.orthonormalBasisOneI.repr.toHomeomorph.isOpenEmbedding.comp
    isOpenEmbedding_coe).toOpenPartialHomeomorph _

theorem covers2 (x : Q2) : ∃ c ∈ atlasSet2, x ∈ range c.proj := by
  obtain ⟨z, rfl⟩ := Quotient.mk_surjective x
  have hcov := isCoveringMapOn_quotientMk_of_properlyDiscontinuousSMul (G := gamma2) (E := ℍ)
  have hz : Quotient.mk _ z ∈ (Quotient.mk (MulAction.orbitRel gamma2 ℍ)) ''
      {e | MulAction.stabilizer gamma2 e = ⊥} := ⟨z, freeStab z, rfl⟩
  obtain ⟨e, hze, he⟩ := hcov.isLocalHomeomorphOn z hz
  refine ⟨trivChart (jH.symm.trans e), ⟨_, rfl⟩, ⟨⟨jH z, ?_⟩, ?_⟩⟩
  · show jH z ∈ (jH.symm.trans e).source
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨jH.map_source (by simp [jH]), ?_⟩
    show jH.symm (jH z) ∈ e.source
    rw [jH.left_inv (by simp [jH])]; exact hze
  · show e (jH.symm (jH z)) = _
    rw [jH.left_inv (by simp [jH]), ← he]

def atlas2 : Orbifold 2 Q2 where
  atlas := atlasSet2
  t2Space := inferInstance
  covers := covers2
  compatible := by rintro _ ⟨d₁, rfl⟩ _ ⟨d₂, rfl⟩; exact compatible2 d₁ d₂

end Gamma2Model


open Gamma2Model in
def sigmaHomeoQ2 : (Σ _ : Unit, Q2) ≃ₜ ((∅ : Set Q2)ᶜ : Set Q2) where
  toFun a := ⟨a.2, by simp⟩
  invFun x := ⟨(), x.1⟩
  left_inv a := by rcases a with ⟨⟨⟩, x⟩; rfl
  right_inv x := rfl
  continuous_toFun := (continuous_sigma fun _ => continuous_id).subtype_mk fun _ => by simp
  continuous_invFun := continuous_sigmaMk.comp continuous_subtype_val

open Gamma2Model in
theorem isotropy_atlas2_eq_one (x : Q2) (g : atlas2.isotropyGroup x) : g = 1 := by
  obtain ⟨d, hd⟩ := (atlas2.covers x).choose_spec.1
  have hb : ∀ c : OrbifoldChart (continuousGroupoid (EuclideanSpace ℝ (Fin 2))) Q2,
      trivChart d = c → ∀ h ∈ c.group, h = 1 := by
    rintro _ rfl h hh; exact Subgroup.mem_bot.mp hh
  exact Subtype.ext (hb _ hd _ g.2.1)

open Gamma2Model in
def isoStabQ2 (z : UpperHalfPlane) (x : Q2) :
    MulAction.stabilizer gamma2 z ≃* atlas2.isotropyGroup x where
  toFun _ := 1
  invFun _ := 1
  left_inv g := Subtype.ext (by
    have := eq_one_of_smul_eq g.1 z g.2
    simp [this])
  right_inv g := (isotropy_atlas2_eq_one x g).symm
  map_mul' _ _ := (mul_one 1).symm

open Gamma2Model in
def gamma2HyperbolicStructure : Orbifold.HyperbolicStructureWithNodes atlas2 where
  nodes := ∅
  isSuborbifold_nodes := ⟨by norm_num, fun x hx => absurd hx (Set.notMem_empty x)⟩
  isCompact_nodes := isCompact_empty
  ι := Unit
  finite_ι := inferInstance
  group _ := gamma2
  properlyDiscontinuousSMul _ := inferInstance
  finite_area _ := ⟨fd2, isFundamentalDomain_fd2, by
    have h := volume_fd2_lt_top.ne
    rwa [← ComplementaryLemmas.lintegral_inv_im_sq] at h⟩
  homeo := sigmaHomeoQ2
  isotropy _ z := ⟨isoStabQ2 z _⟩

end QT.Witnesses.Geometry.Hyperbolic.Kleinian.Nodes


open Filter KleinianNodesSanity

namespace QT.Witnesses.Geometry.Hyperbolic.Kleinian.Nodes

namespace CuspModel

local notation "𝕄" => Matrix (Fin (3 + 1)) (Fin (3 + 1)) ℝ
local notation "𝔾" => GL (Fin (3 + 1)) ℝ
local notation "𝕍" => Fin (3 + 1) → ℝ


def transMat (n : ℝ) : 𝕄 :=
  !![1 + n ^ 2 / 2, n, 0, -(n ^ 2 / 2); n, 1, 0, -n; 0, 0, 1, 0; n ^ 2 / 2, n, 0, 1 - n ^ 2 / 2]

theorem transMat_mul (a b : ℝ) : transMat a * transMat b = transMat (a + b) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [transMat, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

theorem transMat_zero : transMat 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [transMat]

def trans (n : ℝ) : 𝔾 :=
  ⟨transMat n, transMat (-n), by rw [transMat_mul, add_neg_cancel, transMat_zero],
    by rw [transMat_mul, neg_add_cancel, transMat_zero]⟩

theorem trans_zero : trans 0 = 1 := Units.ext transMat_zero

def transHom : Multiplicative ℤ →* 𝔾 where
  toFun n := trans ((Multiplicative.toAdd n : ℤ) : ℝ)
  map_one' := by simpa using trans_zero
  map_mul' a b := Units.ext (by simp [trans, transMat_mul])

def cuspZ : Subgroup 𝔾 := transHom.range

theorem mem_cuspZ {g : 𝔾} : g ∈ cuspZ ↔ ∃ n : ℤ, trans n = g :=
  ⟨fun ⟨n, hn⟩ => ⟨Multiplicative.toAdd n, hn⟩, fun ⟨n, hn⟩ => ⟨Multiplicative.ofAdd n, hn⟩⟩

theorem trans_mem (n : ℤ) : trans n ∈ cuspZ := mem_cuspZ.2 ⟨n, rfl⟩

theorem transMat_mulVec (n : ℝ) (v : 𝕍) : transMat n *ᵥ v =
    ![v 0 + n * v 1 + n ^ 2 / 2 * (v 0 - v 3), v 1 + n * (v 0 - v 3), v 2,
      v 3 + n * v 1 + n ^ 2 / 2 * (v 0 - v 3)] := by
  ext i; fin_cases i <;> simp [transMat, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

theorem minkowskiForm_trans (n : ℝ) (v : 𝕍) :
    minkowskiForm (transMat n *ᵥ v) (transMat n *ᵥ v) = minkowskiForm v v := by
  rw [transMat_mulVec, minkowskiForm_eq, minkowskiForm_eq]; simp; ring

theorem trans_upperSheet (n : ℝ) {v : 𝕍} (hv : v ∈ upperSheet 3) :
    transMat n *ᵥ v ∈ upperSheet 3 := by
  obtain ⟨h1, h0⟩ := hv
  refine ⟨by rw [minkowskiForm_trans]; exact h1, ?_⟩
  rw [minkowskiForm_eq] at h1
  rw [transMat_mulVec]
  simp only [Matrix.cons_val_zero]
  have hb : 0 < v 0 - v 3 := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 0 - v 3)]
  have key : (v 0 + n * v 1 + n ^ 2 / 2 * (v 0 - v 3)) * (v 0 - v 3) =
      ((v 0 - v 3) * n + v 1) ^ 2 / 2 + (v 0 ^ 2 - v 1 ^ 2 / 2 - v 0 * v 3) := by ring
  have : 0 < (v 0 + n * v 1 + n ^ 2 / 2 * (v 0 - v 3)) * (v 0 - v 3) := by
    rw [key]; nlinarith [sq_nonneg ((v 0 - v 3) * n + v 1), sq_nonneg (v 2), sq_nonneg (v 0 - v 3)]
  exact pos_of_mul_pos_left this hb.le

theorem trans_neg_mulVec (n : ℝ) (v : 𝕍) : transMat (-n) *ᵥ (transMat n *ᵥ v) = v := by
  rw [mulVec_mulVec, transMat_mul, neg_add_cancel, transMat_zero, one_mulVec]

theorem trans_upperSheet_iff (n : ℝ) (v : 𝕍) :
    transMat n *ᵥ v ∈ upperSheet 3 ↔ v ∈ upperSheet 3 :=
  ⟨fun h => trans_neg_mulVec n v ▸ trans_upperSheet (-n) h, trans_upperSheet n⟩

theorem det_transMat (n : ℝ) : (transMat n).det = 1 := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, transMat, Matrix.submatrix, Fin.succAbove]
  ring

theorem trans_mem_iso (n : ℝ) : trans n ∈ isometryGroup 3 :=
  ⟨fun x => trans_upperSheet_iff n x, by
    rw [GeneralLinearGroup.val_det_apply]; show 0 < (transMat n).det
    rw [det_transMat]; exact one_pos⟩

theorem cuspZ_le : cuspZ ≤ isometryGroup 3 := by
  rintro g hg; obtain ⟨n, rfl⟩ := mem_cuspZ.1 hg; exact trans_mem_iso n



def ePt : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]

theorem kp_apply (v : 𝕍) (i : Fin 3) : kleinProjection v i = v i.succ / v 0 := rfl

theorem kp_smul {c : ℝ} (hc : c ≠ 0) (v : 𝕍) : kleinProjection (c • v) = kleinProjection v := by
  ext i; simp only [kp_apply, Pi.smul_apply, smul_eq_mul]; exact mul_div_mul_left _ _ hc

theorem norm_sq_eq (p : EuclideanSpace ℝ (Fin 3)) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
  simp

theorem mem_sphere_iff' (p : EuclideanSpace ℝ (Fin 3)) :
    p ∈ Metric.sphere 0 1 ↔ p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1 := by
  rw [mem_sphere_zero_iff_norm, ← norm_sq_eq]
  constructor
  · intro h; rw [h, one_pow]
  · intro h; nlinarith [norm_nonneg p, sq_nonneg (‖p‖ - 1), sq_nonneg (‖p‖ + 1)]

theorem kp_mem_sphere_iff {v : 𝕍} (h0 : v 0 ≠ 0) :
    kleinProjection v ∈ Metric.sphere 0 1 ↔ minkowskiForm v v = 0 := by
  rw [mem_sphere_iff', kp_apply, kp_apply, kp_apply, minkowskiForm_eq]
  simp only [div_pow]
  have : v 0 ^ 2 ≠ 0 := pow_ne_zero 2 h0
  constructor
  · intro h; field_simp at h; simp at h; linarith
  · intro h; field_simp; simp; linarith

theorem ePt_mem_sphere : ePt ∈ Metric.sphere 0 1 := by
  rw [mem_sphere_iff']; simp [ePt]

def horoC : Set (EuclideanSpace ℝ (Fin 3)) := {p | p 1 = 0 ∧ 1 - p 0 ^ 2 - p 2 ^ 2 = (1 - p 2) ^ 2}

theorem isClosed_horoC : IsClosed horoC := by
  have h : ∀ i : Fin 3, Continuous fun p : EuclideanSpace ℝ (Fin 3) => p i := fun i =>
    (EuclideanSpace.proj i).continuous
  exact (isClosed_eq (h 1) continuous_const).inter
    (isClosed_eq (by fun_prop) (by fun_prop))

theorem trans_e0 (n : ℝ) : transMat n *ᵥ Pi.single 0 1 = ![1 + n ^ 2 / 2, n, 0, n ^ 2 / 2] := by
  rw [transMat_mulVec]; ext i; fin_cases i <;> simp

theorem kp_trans_e0 (n : ℝ) : kleinProjection (transMat n *ᵥ Pi.single 0 1) =
    WithLp.toLp 2 ![n / (1 + n ^ 2 / 2), 0, n ^ 2 / 2 / (1 + n ^ 2 / 2)] := by
  rw [trans_e0]; ext i; fin_cases i <;> simp [kp_apply]

theorem kp_trans_e0_mem (n : ℝ) : kleinProjection (transMat n *ᵥ Pi.single 0 1) ∈ horoC := by
  rw [kp_trans_e0]
  have : (1 + n ^ 2 / 2 : ℝ) ≠ 0 := by positivity
  refine ⟨by simp, ?_⟩
  simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  field_simp; ring

theorem eq_ePt_of_mem {p : EuclideanSpace ℝ (Fin 3)} (hs : p ∈ Metric.sphere 0 1) (hc : p ∈ horoC) :
    p = ePt := by
  rw [mem_sphere_iff'] at hs
  obtain ⟨h1, h2⟩ := hc
  have h3 : p 2 = 1 := by nlinarith [sq_nonneg (1 - p 2)]
  have h4 : p 0 = 0 := by nlinarith [sq_nonneg (p 0)]
  ext i; fin_cases i <;> simp [ePt, h1, h3, h4]

theorem tendsto_kp : Tendsto (fun k : ℕ => kleinProjection (transMat ((k : ℝ) + 1) *ᵥ
    Pi.single 0 1)) atTop (𝓝 ePt) := by
  have hg : Continuous fun s : ℝ => (WithLp.toLp 2
      ![2 * s / (2 * s ^ 2 + 1), 0, 1 / (2 * s ^ 2 + 1)] : EuclideanSpace ℝ (Fin 3)) := by
    have hd : ∀ s : ℝ, 2 * s ^ 2 + 1 ≠ 0 := fun s => by positivity
    refine (PiLp.continuous_toLp 2 _).comp ?_
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact (by fun_prop : Continuous fun s : ℝ => 2 * s).div (by fun_prop) hd
    · exact continuous_const
    · exact continuous_const.div (by fun_prop) hd
  have h0 : (WithLp.toLp 2 ![2 * (0 : ℝ) / (2 * 0 ^ 2 + 1), 0, 1 / (2 * 0 ^ 2 + 1)] :
      EuclideanSpace ℝ (Fin 3)) = ePt := by
    ext i; fin_cases i <;> simp [ePt]
  have := (hg.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  rw [h0] at this
  refine this.congr fun k => ?_
  rw [Function.comp_apply, kp_trans_e0]
  have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hk2 : (1 + ((k : ℝ) + 1) ^ 2 / 2) ≠ 0 := by positivity
  ext i; fin_cases i <;> simp <;> field_simp

theorem limitSet_cuspZ : limitSet (cuspZ.subgroupOf (isometryGroup 3)) = {ePt} := by
  apply Subset.antisymm
  · rintro p ⟨hs, hc⟩
    refine eq_ePt_of_mem hs ((isClosed_horoC.closure_subset_iff.2 ?_) hc)
    rintro _ ⟨γ, rfl⟩
    obtain ⟨n, hn⟩ := mem_cuspZ.1 (Subgroup.mem_subgroupOf.1 γ.2)
    show kleinProjection ((((γ : isometryGroup 3) : 𝔾) : 𝕄) *ᵥ Pi.single 0 1) ∈ horoC
    rw [← hn]; exact kp_trans_e0_mem n
  · rintro p rfl
    refine ⟨ePt_mem_sphere, mem_closure_of_tendsto tendsto_kp (Eventually.of_forall fun k => ?_)⟩
    have hm : trans ((k : ℤ) + 1 : ℤ) ∈ isometryGroup 3 := trans_mem_iso _
    refine ⟨⟨⟨trans ((k : ℤ) + 1 : ℤ), hm⟩, Subgroup.mem_subgroupOf.2 (trans_mem _)⟩, ?_⟩
    simp [trans]



abbrev Kc : Set 𝕍 := kleinianCone (cuspZ.subgroupOf (isometryGroup 3))

theorem domain_cuspZ :
    domainOfDiscontinuity (cuspZ.subgroupOf (isometryGroup 3)) = Metric.sphere 0 1 \ {ePt} := by
  rw [domainOfDiscontinuity, limitSet_cuspZ]

def bh (v : 𝕍) : ℝ := v 0 - v 3

def cx (v : 𝕍) : ℝ := v 1 / bh v

def cy (v : 𝕍) : ℝ := v 2 / bh v

def cτ (v : 𝕍) : ℝ := -minkowskiForm v v / bh v ^ 2

def ψ (x y τ : ℝ) : 𝕍 := ![(1 + x ^ 2 + y ^ 2 + τ) / 2, x, y, (x ^ 2 + y ^ 2 + τ - 1) / 2]

theorem bh_ψ (x y τ : ℝ) : bh (ψ x y τ) = 1 := by simp [bh, ψ]; ring

theorem minkowskiForm_ψ (x y τ : ℝ) : minkowskiForm (ψ x y τ) (ψ x y τ) = -τ := by
  rw [minkowskiForm_eq]; simp [ψ]; ring

theorem cx_ψ (x y τ : ℝ) : cx (ψ x y τ) = x := by rw [cx, bh_ψ, div_one]; simp [ψ]

theorem cy_ψ (x y τ : ℝ) : cy (ψ x y τ) = y := by rw [cy, bh_ψ, div_one]; simp [ψ]

theorem cτ_ψ (x y τ : ℝ) : cτ (ψ x y τ) = τ := by rw [cτ, bh_ψ, minkowskiForm_ψ]; simp

theorem ψ_mem (x y : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) : ψ x y τ ∈ Kc := by
  rcases hτ.lt_or_eq with h | h
  · left; rw [minkowskiForm_ψ]; linarith
  · right
    subst h
    have h0 : ψ x y 0 0 ≠ 0 := by simp [ψ]; positivity
    refine ⟨fun h' => h0 (by rw [h']; rfl), by rw [minkowskiForm_ψ]; simp, ?_⟩
    rw [domain_cuspZ]
    refine ⟨(kp_mem_sphere_iff h0).2 (by rw [minkowskiForm_ψ]; simp), fun he => ?_⟩
    have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) (mem_singleton_iff.1 he)
    have hp : (1 + x ^ 2 + y ^ 2 + 0) / 2 ≠ 0 := by positivity
    simp only [kp_apply] at h2
    simp [ψ, ePt] at h2
    field_simp at h2
    linarith

theorem minkowskiForm_nonpos {v : 𝕍} (hv : v ∈ Kc) : minkowskiForm v v ≤ 0 := by
  rcases hv with h | ⟨_, h, _⟩ <;> linarith

theorem bh_ne_zero {v : 𝕍} (hv : v ∈ Kc) : bh v ≠ 0 := by
  intro hb
  have h03 : v 0 = v 3 := by simp only [bh] at hb; linarith
  have hm : minkowskiForm v v = v 1 ^ 2 + v 2 ^ 2 := by rw [minkowskiForm_eq, h03]; ring
  rcases hv with h | ⟨hne, h, hd⟩
  · rw [hm] at h; nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]
  · rw [hm] at h
    have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]
    have h2 : v 2 = 0 := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]
    have h0 : v 0 ≠ 0 := by
      intro h0; apply hne; ext i; fin_cases i <;> simp [h0, h1, h2, ← h03]
    rw [domain_cuspZ] at hd
    apply hd.2
    rw [mem_singleton_iff]
    ext i; fin_cases i <;> simp [kp_apply, ePt, h1, h2, ← h03, h0]

theorem cτ_nonneg {v : 𝕍} (hv : v ∈ Kc) : 0 ≤ cτ v :=
  div_nonneg (neg_nonneg.2 (minkowskiForm_nonpos hv)) (sq_nonneg _)

theorem eq_smul_ψ {v : 𝕍} (hv : v ∈ Kc) : v = bh v • ψ (cx v) (cy v) (cτ v) := by
  have hb := bh_ne_zero hv
  simp only [bh] at hb
  ext i; fin_cases i <;> simp [ψ, cx, cy, cτ, minkowskiForm_eq, bh] <;> field_simp <;> ring

theorem bh_smul (c : ℝ) (v : 𝕍) : bh (c • v) = c * bh v := by simp [bh]; ring

theorem cx_smul {c : ℝ} (hc : c ≠ 0) (v : 𝕍) : cx (c • v) = cx v := by
  simp only [cx, bh_smul, Pi.smul_apply, smul_eq_mul]; exact mul_div_mul_left _ _ hc

theorem cy_smul {c : ℝ} (hc : c ≠ 0) (v : 𝕍) : cy (c • v) = cy v := by
  simp only [cy, bh_smul, Pi.smul_apply, smul_eq_mul]; exact mul_div_mul_left _ _ hc

theorem cτ_smul {c : ℝ} (hc : c ≠ 0) (v : 𝕍) : cτ (c • v) = cτ v := by
  have : minkowskiForm (c • v) (c • v) = c ^ 2 * minkowskiForm v v := by
    simp only [minkowskiForm_eq, Pi.smul_apply, smul_eq_mul]; ring
  simp only [cτ, bh_smul, this, mul_pow, ← mul_neg]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 hc)

theorem transMat_ψ (n x y τ : ℝ) : transMat n *ᵥ ψ x y τ = ψ (x + n) y τ := by
  rw [transMat_mulVec]; ext i; fin_cases i <;> simp [ψ] <;> ring

theorem trans_eq {v : 𝕍} (hv : v ∈ Kc) (n : ℝ) :
    transMat n *ᵥ v = bh v • ψ (cx v + n) (cy v) (cτ v) := by
  conv_lhs => rw [eq_smul_ψ hv]
  rw [mulVec_smul, transMat_ψ]



abbrev Hb : Type := {z : ℂ // 0 ≤ z.im}

abbrev S1 : Type := AddCircle (1 : ℝ)

def hbar (v : Kc) : Hb := ⟨(cy v.1 : ℂ) + (cτ v.1 : ℂ) * Complex.I, by simpa using cτ_nonneg v.2⟩

def Φ (v : Kc) : S1 × Hb := (((cx v.1 : ℝ) : S1), hbar v)

def σt (p : ℝ × Hb) : Kc := ⟨ψ p.1 p.2.1.re p.2.1.im, ψ_mem _ _ p.2.2⟩

theorem Φ_σt : Φ ∘ σt = Prod.map ((↑) : ℝ → S1) id := by
  funext p
  refine Prod.ext (by simp [Φ, σt, cx_ψ]) (Subtype.ext ?_)
  apply Complex.ext <;> simp [Φ, hbar, σt, cy_ψ, cτ_ψ]

theorem continuous_coordK (i : Fin (3 + 1)) : Continuous fun v : Kc => v.1 i :=
  (continuous_apply i).comp continuous_subtype_val

theorem continuous_bhK : Continuous fun v : Kc => bh v.1 :=
  (continuous_coordK 0).sub (continuous_coordK 3)

theorem continuous_cx : Continuous fun v : Kc => cx v.1 :=
  (continuous_coordK 1).div continuous_bhK fun v => bh_ne_zero v.2

theorem continuous_cy : Continuous fun v : Kc => cy v.1 :=
  (continuous_coordK 2).div continuous_bhK fun v => bh_ne_zero v.2

theorem continuous_cτ : Continuous fun v : Kc => cτ v.1 := by
  have hm : (fun v : Kc => minkowskiForm v.1 v.1) = fun v : Kc =>
      -(v.1 0 * v.1 0) + v.1 1 * v.1 1 + v.1 2 * v.1 2 + v.1 3 * v.1 3 :=
    funext fun v => minkowskiForm_eq _ _
  have hmc : Continuous fun v : Kc => minkowskiForm v.1 v.1 := by
    rw [hm]
    have h := continuous_coordK
    exact ((((h 0).mul (h 0)).neg.add ((h 1).mul (h 1))).add ((h 2).mul (h 2))).add
      ((h 3).mul (h 3))
  exact hmc.neg.div (continuous_bhK.pow 2) fun v => pow_ne_zero 2 (bh_ne_zero v.2)

theorem continuous_Φ : Continuous Φ := by
  refine ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_cx).prodMk ?_
  exact ((Complex.continuous_ofReal.comp continuous_cy).add
    ((Complex.continuous_ofReal.comp continuous_cτ).mul continuous_const)).subtype_mk _

theorem continuous_σt : Continuous σt := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  have h1 : Continuous fun p : ℝ × Hb => p.2.1.re :=
    Complex.continuous_re.comp (continuous_subtype_val.comp continuous_snd)
  have h2 : Continuous fun p : ℝ × Hb => p.2.1.im :=
    Complex.continuous_im.comp (continuous_subtype_val.comp continuous_snd)
  fin_cases i <;> simp [ψ] <;> fun_prop

theorem coe_add_int (x : ℝ) (n : ℤ) : ((x + n : ℝ) : S1) = (x : S1) := by
  exact (QuotientAddGroup.eq_iff_sub_mem).2 ⟨n, by simp⟩


abbrev Q : Type := kleinianQuotient cuspZ

theorem Φ_eq_of_rel {v w : Kc} {γ : 𝔾} (hγ : γ ∈ cuspZ) {c : ℝ} (hc : c ≠ 0)
    (h : (γ : 𝕄) *ᵥ v.1 = c • w.1) : Φ v = Φ w := by
  obtain ⟨n, rfl⟩ := mem_cuspZ.1 hγ
  have e : ((trans n : 𝔾) : 𝕄) *ᵥ v.1 = transMat n *ᵥ v.1 := rfl
  rw [e, trans_eq v.2] at h
  have hb := bh_ne_zero v.2
  have hx : cx w.1 = cx v.1 + n := by rw [← cx_smul hc, ← h, cx_smul hb, cx_ψ]
  have hy : cy w.1 = cy v.1 := by rw [← cy_smul hc, ← h, cy_smul hb, cy_ψ]
  have hτ : cτ w.1 = cτ v.1 := by rw [← cτ_smul hc, ← h, cτ_smul hb, cτ_ψ]
  refine Prod.ext ?_ (Subtype.ext ?_)
  · show ((cx v.1 : ℝ) : S1) = ((cx w.1 : ℝ) : S1)
    rw [hx, coe_add_int]
  · show (cy v.1 : ℂ) + (cτ v.1 : ℂ) * Complex.I = (cy w.1 : ℂ) + (cτ w.1 : ℂ) * Complex.I
    rw [hy, hτ]

def F : Q → S1 × Hb := Quot.lift Φ fun _ _ ⟨_, hγ, _, hc, h⟩ => Φ_eq_of_rel hγ hc h

theorem F_injective : Function.Injective F := by
  intro a b hab
  induction a using Quot.ind with | mk v => ?_
  induction b using Quot.ind with | mk w => ?_
  change Φ v = Φ w at hab
  obtain ⟨k, hk⟩ := (QuotientAddGroup.eq_iff_sub_mem).1 (congrArg Prod.fst hab)
  have h2 := congrArg (fun p : S1 × Hb => p.2.1) hab
  have hy : cy v.1 = cy w.1 := by simpa [Φ, hbar] using congrArg Complex.re h2
  have hτ : cτ v.1 = cτ w.1 := by simpa [Φ, hbar] using congrArg Complex.im h2
  have hxw : cx v.1 + ((-k : ℤ) : ℝ) = cx w.1 := by
    have hk' : (k : ℝ) = cx v.1 - cx w.1 := by simpa using hk
    push_cast; linarith
  have hbw := bh_ne_zero w.2
  refine Quot.sound ⟨trans ((-k : ℤ) : ℝ), trans_mem _, bh v.1 / bh w.1,
    div_ne_zero (bh_ne_zero v.2) hbw, ?_⟩
  have e : ((trans ((-k : ℤ) : ℝ) : 𝔾) : 𝕄) *ᵥ v.1 = transMat ((-k : ℤ) : ℝ) *ᵥ v.1 := rfl
  rw [e, trans_eq v.2, hxw, hy, hτ]
  rw [show (bh v.1 / bh w.1) • w.1 = (bh v.1 / bh w.1) • (bh w.1 • ψ (cx w.1) (cy w.1) (cτ w.1))
    from congrArg _ (eq_smul_ψ w.2), smul_smul, div_mul_cancel₀ _ hbw]

theorem F_surjective : Function.Surjective F := by
  rintro ⟨θ, z⟩
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
  refine ⟨Quot.mk _ (σt (x, z)), ?_⟩
  change (Φ ∘ σt) (x, z) = _
  rw [Φ_σt]; rfl

theorem isQuotientMap_Φ : IsQuotientMap Φ := by
  refine IsQuotientMap.of_comp continuous_σt continuous_Φ ?_
  rw [Φ_σt]
  exact IsOpenMap.isQuotientMap (QuotientAddGroup.isOpenMap_coe.prodMap IsOpenMap.id)
    ((AddCircle.continuous_mk' 1).prodMap continuous_id)
    (QuotientAddGroup.mk_surjective.prodMap Function.surjective_id)

theorem isQuotientMap_F : IsQuotientMap F :=
  IsQuotientMap.of_comp continuous_quot_mk (continuous_quot_lift _ continuous_Φ) isQuotientMap_Φ

def qHomeo : Q ≃ₜ S1 × Hb where
  toEquiv := Equiv.ofBijective F ⟨F_injective, F_surjective⟩
  continuous_toFun := isQuotientMap_F.continuous
  continuous_invFun := by
    refine isQuotientMap_F.continuous_iff.2 ?_
    have : (Equiv.ofBijective F ⟨F_injective, F_surjective⟩).symm ∘ F = id :=
      funext fun x => Equiv.ofBijective_symm_apply_apply _ _ x
    exact this ▸ continuous_id

theorem qHomeo_mk (v : Kc) : qHomeo (Quot.mk _ v) = Φ v := rfl

theorem rayStab_eq_one (v : Kc) (g : rayStabilizer cuspZ v.1) : g = 1 := by
  rcases g with ⟨⟨γ, hγ⟩, hmem⟩
  obtain ⟨c, hc, h⟩ := hmem
  obtain ⟨n, rfl⟩ := mem_cuspZ.1 hγ
  have e : ((trans n : 𝔾) : 𝕄) *ᵥ v.1 = transMat n *ᵥ v.1 := rfl
  rw [e, trans_eq v.2] at h
  have hx := congrArg cx h
  rw [cx_smul (bh_ne_zero v.2), cx_ψ, cx_smul hc] at hx
  have hn : n = 0 := by exact_mod_cast (show (n : ℝ) = 0 by linarith)
  subst hn
  apply Subtype.ext; apply Subtype.ext
  simp [trans_zero]



abbrev Dk : Type := {w : ℂ // ‖w‖ ≤ 1}

def dOne : Dk := ⟨1, by simp⟩

theorem add_I_ne_zero (z : Hb) : z.1 + Complex.I ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this
  linarith [z.2]

theorem norm_sub_I_le (z : Hb) : ‖z.1 - Complex.I‖ ≤ ‖z.1 + Complex.I‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  simp
  nlinarith [z.2]

def cayF (z : Hb) : ℂ := (z.1 - Complex.I) / (z.1 + Complex.I)

def cay (z : Hb) : Dk := ⟨cayF z, by
  rw [cayF, norm_div, div_le_one (norm_pos_iff.2 (add_I_ne_zero z))]; exact norm_sub_I_le z⟩

theorem cayF_ne_one (z : Hb) : cayF z ≠ 1 := by
  intro h
  rw [cayF, div_eq_one_iff_eq (add_I_ne_zero z)] at h
  have := congrArg Complex.im h
  simp at this
  linarith

def cayInvF (w : ℂ) : ℂ := Complex.I * (1 + w) / (1 - w)

theorem cayInvF_im_nonneg {w : ℂ} (hw : ‖w‖ ≤ 1) : 0 ≤ (cayInvF w).im := by
  have h1 : w.re ^ 2 + w.im ^ 2 ≤ 1 := by
    have := (sq_le_one_iff₀ (norm_nonneg w)).2 hw
    rw [Complex.sq_norm, Complex.normSq_apply] at this; nlinarith
  have : (cayInvF w).im = (1 - (w.re ^ 2 + w.im ^ 2)) / Complex.normSq (1 - w) := by
    simp [cayInvF, Complex.div_im]; ring
  rw [this]
  exact div_nonneg (by linarith) (Complex.normSq_nonneg _)

theorem sub_ne_zero_of_ne {w : Dk} (hw : w ≠ dOne) : 1 - w.1 ≠ 0 := by
  intro h; apply hw; apply Subtype.ext; simp [dOne]; linear_combination -h

theorem cayInvF_cayF (z : Hb) : cayInvF (cayF z) = z.1 := by
  have hz := add_I_ne_zero z
  have h1 : 1 - cayF z ≠ 0 := sub_ne_zero.2 (Ne.symm (cayF_ne_one z))
  rw [cayInvF, div_eq_iff h1]
  simp only [cayF]
  field_simp
  ring

theorem cayF_cayInvF {w : ℂ} (hw : 1 - w ≠ 0) :
    (cayInvF w - Complex.I) / (cayInvF w + Complex.I) = w := by
  have hu : cayInvF w + Complex.I = 2 * Complex.I / (1 - w) := by
    rw [cayInvF]; field_simp; ring
  have hu' : cayInvF w + Complex.I ≠ 0 := by
    rw [hu]; exact div_ne_zero (by simp) hw
  rw [div_eq_iff hu', hu, cayInvF]
  field_simp
  ring

theorem continuous_cayF : Continuous cayF :=
  (continuous_subtype_val.sub continuous_const).div (continuous_subtype_val.add continuous_const)
    add_I_ne_zero

def cayH : Hb ≃ₜ {w : Dk // w ≠ dOne} where
  toFun z := ⟨cay z, fun h => cayF_ne_one z (congrArg Subtype.val h)⟩
  invFun w := ⟨cayInvF w.1.1, cayInvF_im_nonneg w.1.2⟩
  left_inv z := Subtype.ext (cayInvF_cayF z)
  right_inv w := Subtype.ext (Subtype.ext (cayF_cayInvF (sub_ne_zero_of_ne w.2)))
  continuous_toFun := (continuous_cayF.subtype_mk _).subtype_mk _
  continuous_invFun := by
    have hv : Continuous fun w : {w : Dk // w ≠ dOne} => w.1.1 :=
      continuous_subtype_val.comp continuous_subtype_val
    exact ((continuous_const.mul (continuous_const.add hv)).div (continuous_const.sub hv)
      fun w => sub_ne_zero_of_ne w.2).subtype_mk _

abbrev X : Type := S1 × Dk

def nodes : Set X := univ ×ˢ {dOne}

theorem isClosed_nodes : IsClosed nodes := isClosed_univ.prod isClosed_singleton

theorem mem_nodes_compl {p : X} : p ∈ nodesᶜ ↔ p.2 ≠ dOne := by simp [nodes]

def complH : (S1 × {w : Dk // w ≠ dOne}) ≃ₜ (nodesᶜ : Set X) where
  toFun p := ⟨(p.1, p.2.1), mem_nodes_compl.2 p.2.2⟩
  invFun x := (x.1.1, ⟨x.1.2, mem_nodes_compl.1 x.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  continuous_invFun := (continuous_fst.comp continuous_subtype_val).prodMk
    ((continuous_snd.comp continuous_subtype_val).subtype_mk _)

def homeoN : (Σ _ : Unit, Q) ≃ₜ (nodesᶜ : Set X) :=
  (sigmaUnitHomeo Q).trans (qHomeo.trans (((Homeomorph.refl S1).prodCongr cayH).trans complH))

theorem homeoN_mk (v : Kc) :
    (homeoN ⟨(), Quot.mk _ v⟩ : X) = (((cx v.1 : ℝ) : S1), cay (hbar v)) := rfl



local notation "𝕏" => EuclideanHalfSpace 3

def tChart (d : OpenPartialHomeomorph 𝕏 X) : OrbifoldChart (continuousGroupoid 𝕏) X where
  source := ⟨d.source, d.open_source⟩
  group := ⊥
  finite_group := inferInstance
  group_mem g hg := by
    rw [Subgroup.mem_bot] at hg
    subst hg
    exact ⟨OpenPartialHomeomorph.ofSet d.source d.open_source,
      mem_groupoid_of_pregroupoid.2 ⟨trivial, trivial⟩, rfl, fun _ => rfl⟩
  interior_fixedPoints g hg hne := absurd (Subgroup.mem_bot.mp hg) hne
  proj x := d x
  continuous_proj := d.continuousOn.comp_continuous continuous_subtype_val fun x => x.2
  isOpenMap_proj := d.isOpenEmbedding_restrict.isOpenMap
  proj_eq_proj_iff x y := by
    constructor
    · intro h; exact ⟨1, one_mem _, Subtype.ext (d.injOn x.2 y.2 h)⟩
    · rintro ⟨g, hg, rfl⟩; rw [Subgroup.mem_bot.mp hg]; rfl

def tHom (d d' : OpenPartialHomeomorph 𝕏 X) (e : OpenPartialHomeomorph 𝕏 𝕏)
    (he : e.source = d.source) (hmap : ∀ x ∈ d.source, e x ∈ d'.source)
    (hp : ∀ x ∈ d.source, d' (e x) = d x) : (tChart d).Hom id (tChart d') where
  toFun x := ⟨e x, hmap x x.2⟩
  mem := ⟨e, mem_groupoid_of_pregroupoid.2 ⟨trivial, trivial⟩, he, fun _ => rfl⟩
  hom := 1
  map_apply g x := by
    have : (g : (tChart d).source ≃ₜ (tChart d).source) = 1 := Subgroup.mem_bot.mp g.2
    rw [this]; rfl
  proj_apply x := hp x x.2

def atlasSetX : Set (OrbifoldChart (continuousGroupoid 𝕏) X) := range tChart

theorem compatibleX (d₁ d₂ : OpenPartialHomeomorph 𝕏 X) :
    OrbifoldChart.Compatible atlasSetX (tChart d₁) (tChart d₂) := by
  rintro x ⟨⟨y₁, rfl⟩, ⟨y₂, hy₂⟩⟩
  have hs : IsOpen (d₁.source ∩ d₁ ⁻¹' d₂.target) := d₁.isOpen_inter_preimage d₂.open_target
  set d₃ := d₁.restrOpen _ hs with hd₃
  have hsrc : d₃.source = d₁.source ∩ d₁ ⁻¹' d₂.target := by
    rw [hd₃, OpenPartialHomeomorph.restrOpen_source, ← inter_assoc, inter_self]
  have hy₁ : (y₁ : 𝕏) ∈ d₃.source := by
    rw [hsrc]
    refine ⟨y₁.2, ?_⟩
    show d₁ y₁ ∈ d₂.target
    have : d₂ y₂ = d₁ y₁ := hy₂
    rw [← this]; exact d₂.map_source y₂.2
  refine ⟨tChart d₃, ⟨d₃, rfl⟩, ⟨⟨y₁, hy₁⟩, rfl⟩, ⟨tHom d₃ d₁
    (OpenPartialHomeomorph.ofSet d₃.source d₃.open_source) rfl
    (fun x hx => (hsrc ▸ hx).1) (fun x hx => rfl)⟩, ⟨tHom d₃ d₂ (d₃.trans d₂.symm) ?_
    (fun x hx => d₂.map_target (hsrc ▸ hx).2) (fun x hx => d₂.right_inv (hsrc ▸ hx).2)⟩⟩
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
  refine inter_eq_left.mpr fun x hx => ?_
  exact (hsrc ▸ hx).2

def halfE : 𝕏 ≃ₜ ℝ × Hb where
  toFun x := (x.1 1, ⟨(x.1 2 : ℂ) + (x.1 0 : ℂ) * Complex.I, by simpa using x.2⟩)
  invFun p := ⟨WithLp.toLp 2 ![p.2.1.im, p.1, p.2.1.re], by simpa using p.2.2⟩
  left_inv x := by
    apply Subtype.ext; ext i; fin_cases i <;> simp
  right_inv p := by
    refine Prod.ext (by simp) (Subtype.ext (Complex.ext (by simp) (by simp)))
  continuous_toFun := by
    have h : ∀ i : Fin 3, Continuous fun x : 𝕏 => x.1 i := fun i =>
      (EuclideanSpace.proj i).continuous.comp continuous_subtype_val
    exact (h 1).prodMk (((Complex.continuous_ofReal.comp (h 2)).add
      ((Complex.continuous_ofReal.comp (h 0)).mul continuous_const)).subtype_mk _)
  continuous_invFun := by
    refine ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)).subtype_mk _
    have h1 : Continuous fun p : ℝ × Hb => p.2.1.re :=
      Complex.continuous_re.comp (continuous_subtype_val.comp continuous_snd)
    have h2 : Continuous fun p : ℝ × Hb => p.2.1.im :=
      Complex.continuous_im.comp (continuous_subtype_val.comp continuous_snd)
    fin_cases i
    · exact h2
    · exact continuous_fst
    · exact h1

def negD : Dk ≃ₜ Dk where
  toFun w := ⟨-w.1, by simpa using w.2⟩
  invFun w := ⟨-w.1, by simpa using w.2⟩
  left_inv w := Subtype.ext (neg_neg _)
  right_inv w := Subtype.ext (neg_neg _)
  continuous_toFun := continuous_subtype_val.neg.subtype_mk fun w => by simpa using w.2
  continuous_invFun := continuous_subtype_val.neg.subtype_mk fun w => by simpa using w.2

theorem isOpenEmbedding_cay :
    IsOpenEmbedding (fun z : Hb => ((cayH z : {w : Dk // w ≠ dOne}) : Dk)) :=
  (isOpen_ne (x := dOne)).isOpenEmbedding_subtypeVal.comp cayH.isOpenEmbedding

instance : Nonempty Hb := ⟨⟨0, le_rfl⟩⟩

theorem coversX (p : X) : ∃ c ∈ atlasSetX, p ∈ range c.proj := by
  obtain ⟨θ, w⟩ := p
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective θ
  obtain ⟨e₁, ha, he₁⟩ := AddCircle.isLocalHomeomorph_coe (1 : ℝ) a
  obtain ⟨g, hg, z, hz⟩ : ∃ g : Hb → Dk, IsOpenEmbedding g ∧ ∃ z, g z = w := by
    by_cases hw : w = dOne
    · refine ⟨fun z => negD (cayH z), negD.isOpenEmbedding.comp isOpenEmbedding_cay,
        ⟨0, le_rfl⟩, ?_⟩
      subst hw
      apply Subtype.ext
      show -cayF ⟨0, le_rfl⟩ = 1
      simp [cayF]
    · exact ⟨_, isOpenEmbedding_cay, cayH.symm ⟨w, hw⟩, by simp⟩
  set e₂ := hg.toOpenPartialHomeomorph g
  set d := halfE.toOpenPartialHomeomorph.trans (e₁.prod e₂)
  have hx : halfE.symm (a, z) ∈ d.source := by
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨trivial, ?_⟩
    show halfE (halfE.symm (a, z)) ∈ (e₁.prod e₂).source
    rw [Homeomorph.apply_symm_apply]
    exact ⟨ha, trivial⟩
  refine ⟨tChart d, ⟨d, rfl⟩, ⟨⟨_, hx⟩, ?_⟩⟩
  show (e₁.prod e₂) (halfE (halfE.symm (a, z))) = _
  rw [Homeomorph.apply_symm_apply]
  show (e₁ a, g z) = _
  rw [← he₁, hz]

def solidTorus : OrbifoldWithBoundary 3 X where
  atlas := atlasSetX
  t2Space := inferInstance
  covers := coversX
  compatible := by rintro _ ⟨d₁, rfl⟩ _ ⟨d₂, rfl⟩; exact compatibleX d₁ d₂

theorem isotropy_eq_one (x : X) (g : solidTorus.isotropyGroup x) : g = 1 := by
  obtain ⟨d, hd⟩ := (solidTorus.covers x).choose_spec.1
  have hb : ∀ c : OrbifoldChart (continuousGroupoid 𝕏) X,
      tChart d = c → ∀ h ∈ c.group, h = 1 := by
    rintro _ rfl h hh; exact Subgroup.mem_bot.mp hh
  exact Subtype.ext (hb _ hd _ g.2.1)

def isoStab (v : Kc) (x : X) : rayStabilizer cuspZ v.1 ≃* solidTorus.isotropyGroup x where
  toFun _ := 1
  invFun _ := 1
  left_inv g := (rayStab_eq_one v g).symm
  right_inv g := (isotropy_eq_one x g).symm
  map_mul' _ _ := (mul_one 1).symm



instance discreteTopology_cuspZ : DiscreteTopology cuspZ := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro g
  obtain ⟨n, hn⟩ := mem_cuspZ.1 g.2
  have hc : Continuous fun g : cuspZ => ((g : 𝔾) : 𝕄) 1 0 :=
    (Units.continuous_val.comp continuous_subtype_val).matrix_elem 1 0
  have hg : ((g : 𝔾) : 𝕄) 1 0 = n := by rw [← hn]; simp [trans, transMat]
  convert (Metric.isOpen_ball (x := (n : ℝ)) (ε := 1 / 2)).preimage hc using 1
  ext g'
  obtain ⟨m, hm⟩ := mem_cuspZ.1 g'.2
  have hm' : ((g' : 𝔾) : 𝕄) 1 0 = m := by rw [← hm]; simp [trans, transMat]
  simp only [mem_singleton_iff, mem_preimage, Metric.mem_ball, Real.dist_eq, hm']
  constructor
  · intro h
    have : (m : ℝ) = n := by rw [← hm', h, hg]
    rw [this]; norm_num
  · intro h
    have h' := abs_lt.1 h
    have h1 : m < n + 1 := by exact_mod_cast (show (m : ℝ) < n + 1 by linarith)
    have h2 : n < m + 1 := by exact_mod_cast (show (n : ℝ) < m + 1 by linarith)
    have : m = n := by omega
    apply Subtype.ext; rw [← hm, ← hn, this]

theorem trans_one_ne : trans 1 ≠ 1 := by
  intro h
  have := congrArg (fun g : 𝔾 => (g : 𝕄) 1 0) h
  simp [trans, transMat] at this

theorem not_isOpen_dOne : ¬ IsOpen ({dOne} : Set Dk) := by
  intro h
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp h dOne rfl
  obtain ⟨t, ht, ht1, htε⟩ : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ t < ε := by
    have h1 := min_le_left 1 ε
    have h2 := min_le_right 1 ε
    have h3 := lt_min one_pos hε
    exact ⟨min 1 ε / 2, by linarith, by linarith, by linarith⟩
  have hw : ‖((1 - t : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
  have hmem := hball (show (⟨((1 - t : ℝ) : ℂ), hw⟩ : Dk) ∈ Metric.ball dOne ε by
    rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm]
    show ‖((1 - t : ℝ) : ℂ) - 1‖ < ε
    rw [show ((1 - t : ℝ) : ℂ) - 1 = ((-t : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_neg, abs_of_pos ht]
    exact htε)
  have := congrArg (fun w : Dk => w.1.re) (mem_singleton_iff.1 hmem)
  simp [dOne] at this
  linarith

theorem frontier_nodes : frontier nodes = nodes := by
  have hi : interior nodes = ∅ := by
    rw [nodes, interior_prod_eq]
    rcases subset_singleton_iff_eq.1 (interior_subset (s := ({dOne} : Set Dk))) with h | h
    · rw [h, prod_empty]
    · exact absurd (h ▸ isOpen_interior) not_isOpen_dOne
  rw [frontier, hi, sdiff_empty, isClosed_nodes.closure_eq]

theorem dist_cay_le (z : Hb) : dist (cay z) dOne ≤ 2 / (z.1.im + 1) := by
  rw [Subtype.dist_eq, dist_eq_norm]
  have hz := add_I_ne_zero z
  have e : cayF z - 1 = -2 * Complex.I / (z.1 + Complex.I) := by rw [cayF]; field_simp; ring
  show ‖cayF z - 1‖ ≤ _
  rw [e, norm_div, show ‖-2 * Complex.I‖ = 2 by simp]
  have hle : z.1.im + 1 ≤ ‖z.1 + Complex.I‖ :=
    calc z.1.im + 1 = (z.1 + Complex.I).im := by simp
      _ ≤ |(z.1 + Complex.I).im| := le_abs_self _
      _ ≤ ‖z.1 + Complex.I‖ := Complex.abs_im_le_norm _
  exact div_le_div_of_nonneg_left (by norm_num) (by linarith [z.2]) hle

theorem horoball_dist {v : Kc} (hv : v.1 ∈ upperSheet 3) {ε : ℝ}
    (hlt : -minkowskiForm v.1 cuspVec < min 1 (ε / 2)) : dist (cay (hbar v)) dOne < ε := by
  have e : -minkowskiForm v.1 cuspVec = bh v.1 := by
    rw [minkowskiForm_eq]; simp [cuspVec, bh]; ring
  have hb : 0 < bh v.1 := by have := cuspHeight_pos hv; rwa [cuspHeight, e] at this
  rw [e] at hlt
  have hb1 : bh v.1 < 1 := lt_of_lt_of_le hlt (min_le_left _ _)
  have hb2 : bh v.1 < ε / 2 := lt_of_lt_of_le hlt (min_le_right _ _)
  have him : (hbar v).1.im = 1 / bh v.1 ^ 2 := by
    simp only [hbar, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, Complex.I_re, mul_one, mul_zero, zero_add, add_zero, cτ, hv.1]
    ring
  refine lt_of_le_of_lt (dist_cay_le _) ?_
  rw [him, div_lt_iff₀ (by positivity)]
  have h3 : 2 * bh v.1 ^ 2 < ε := by nlinarith
  have h4 : 2 < ε * (1 / bh v.1 ^ 2) := by
    rw [mul_one_div, lt_div_iff₀ (by positivity)]; linarith
  nlinarith

end CuspModel

open CuspModel

/-- The hypothesis `P` of a function on proofs of `P`. -/
abbrev Premise {P : Prop} {Q : P → Sort*} (_ : ∀ h : P, Q h) : Prop := P

/-- The cusped structure on the solid torus. That the circle `nodes` satisfies the condition `isNode`
of `KleinianStructureWithNodes` is a hypothesis here and is not proved; all other conditions are. -/
def cuspSolidTorus
    (hnodes : Premise (fun h => KleinianStructureWithNodes.mk (A := solidTorus) (ι := Unit)
      (nonempty_ι := ⟨()⟩) (finite_ι := inferInstance) (nodes := nodes) (isNode := h))) :
    KleinianStructureWithNodes solidTorus where
  nodes := nodes
  isNode := hnodes
  ι := Unit
  finite_ι := inferInstance
  nonempty_ι := inferInstance
  group _ := cuspZ
  isometry _ g hg x := by obtain ⟨n, rfl⟩ := mem_cuspZ.1 hg; exact trans_upperSheet_iff n x
  discreteTopology _ := discreteTopology_cuspZ
  homeo := homeoN
  isotropy _ v := ⟨isoStab v _⟩
  horoball x hx := by
    have hxN : x ∈ nodes := frontier_nodes ▸ hx
    refine ⟨(), cuspVec, trans 1, by simpa using trans_mem 1, trans_one_ne, ⟨3, ?_⟩, ?_, ?_, ?_,
      ?_⟩
    · show (transMat 1 - 1) ^ 3 = 0
      rw [one_eq_fin_four]
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [transMat, pow_succ, Matrix.mul_apply, Fin.sum_univ_succ]
    · show transMat 1 *ᵥ cuspVec = cuspVec
      rw [transMat_mulVec]; ext i; fin_cases i <;> simp [cuspVec]
    · simp [minkowskiForm_eq, cuspVec]
    · simp [cuspVec]
    intro U hU
    have hN : nodes ⊆ connectedComponentIn nodes x :=
      (isPreconnected_univ.prod isPreconnected_singleton).subset_connectedComponentIn hxN le_rfl
    obtain ⟨W, hWo, hNW, hWU⟩ := mem_nhdsSet_iff_exists.mp (nhdsSet_mono hN hU)
    obtain ⟨a, b, -, hbo, ha, hb0, hab⟩ :=
      generalized_tube_lemma isCompact_univ isCompact_singleton hWo hNW
    obtain ⟨ε, hε, hεb⟩ := Metric.isOpen_iff.mp hbo dOne (hb0 rfl)
    refine ⟨min 1 (ε / 2), lt_min one_pos (half_pos hε), fun v hv hlt => ?_⟩
    show (homeoN ⟨(), Quot.mk _ v⟩ : CuspModel.X) ∈ U
    rw [homeoN_mk]
    exact hWU (hab ⟨ha (mem_univ _), hεb (horoball_dist hv hlt)⟩)

end QT.Witnesses.Geometry.Hyperbolic.Kleinian.Nodes
