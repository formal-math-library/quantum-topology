/-
Tests for the Gaudin elements.
-/
import Canon.KZ.Equations
import Canon.Published2.KZ.Gaudin
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Tests for the Gaudin elements

The Gaudin elements of all sites commute when the `T_ab` satisfy the infinitesimal braid relations,
as the transpositions do in the group algebra of a symmetric group. Their sum is zero, and their sum
weighted with the points is the sum of the `T_ab` over the pairs of sites. The
Knizhnik–Zamolodchikov equations say that the partial derivatives of a solution are its images under
the Gaudin elements of the operators `t_ab`, up to the factor of the equations.
-/

namespace Published2.KZ.GaudinSanity

variable {ι k A : Type*} [Field k] [Ring A] [Algebra k A] (T : ι → ι → A) (z : ι → k)

/-- The site itself contributes nothing. -/
theorem gaudin_insert_self [DecidableEq ι] (S : Finset ι) (a : ι) :
    gaudin T z (insert a S) a = gaudin T z S a := by
  by_cases h : a ∈ S
  · rw [Finset.insert_eq_of_mem h]
  · rw [gaudin, Finset.sum_insert h, sub_self, inv_zero, zero_smul, zero_add, gaudin]

/-- If `T_ab = T_ba`, the Gaudin elements of all sites have the sum zero. -/
theorem sum_gaudin (hT : ∀ a b, T a b = T b a) (S : Finset ι) :
    ∑ a ∈ S, gaudin T z S a = 0 := by
  simp only [gaudin]
  rw [← Finset.sum_product']
  refine Finset.sum_involution (fun p _ => p.swap) (fun p _ => ?_) (fun p _ hp h => hp ?_)
    (fun p hp => ?_) fun p _ => p.swap_swap
  · rw [Prod.fst_swap, Prod.snd_swap, hT p.2 p.1, ← neg_sub (z p.1), inv_neg, neg_smul,
      add_neg_cancel]
  · rw [← h, Prod.fst_swap, Prod.snd_swap]
    have : p.2 = p.1 := congrArg Prod.fst h
    rw [this, sub_self, inv_zero, zero_smul]
  · rw [Finset.mem_product] at hp ⊢
    exact hp.symm

/-- If `T_ab = T_ba` and the points are distinct, the sum of the elements `z_a H_a`, for the Gaudin
elements `H_a` of all sites, is the sum of the `T_ab` over the pairs of sites. -/
theorem sum_smul_gaudin [LinearOrder ι] (hT : ∀ a b, T a b = T b a) {S : Finset ι}
    (hz : Set.InjOn z S) :
    ∑ a ∈ S, z a • gaudin T z S a = ∑ p ∈ S ×ˢ S with p.1 < p.2, T p.1 p.2 := by
  let f : ι × ι → A := fun p => z p.1 • (z p.1 - z p.2)⁻¹ • T p.1 p.2
  have h0 : ∑ a ∈ S, z a • gaudin T z S a = ∑ p ∈ S ×ˢ S, f p := by
    simp only [gaudin, Finset.smul_sum, f]
    exact (Finset.sum_product' S S fun a b => z a • (z a - z b)⁻¹ • T a b).symm
  have h1 : ∑ p ∈ S ×ˢ S with ¬ p.1 < p.2, f p = ∑ p ∈ S ×ˢ S with p.1 < p.2, f p.swap := by
    rw [← Finset.sum_subset (s₁ := {p ∈ S ×ˢ S | p.2 < p.1})]
    · refine Finset.sum_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_ ?_ <;> simp +contextual
    · exact fun p hp => Finset.mem_filter.2
        ⟨(Finset.mem_filter.1 hp).1, (Finset.mem_filter.1 hp).2.not_gt⟩
    · intro p hp hp'
      rw [Finset.mem_filter] at hp hp'
      have h : p.1 = p.2 := le_antisymm (not_lt.1 fun h => hp' ⟨hp.1, h⟩) (not_lt.1 hp.2)
      simp only [f]
      rw [h, sub_self, inv_zero, zero_smul, smul_zero]
  rw [h0, ← Finset.sum_filter_add_sum_filter_not _ fun p => p.1 < p.2, h1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
  rw [Finset.mem_product] at hp1
  have h : z p.1 - z p.2 ≠ 0 := sub_ne_zero.2 fun h => hp2.ne (hz hp1.1 hp1.2 h)
  simp only [f, Prod.fst_swap, Prod.snd_swap]
  rw [hT p.2 p.1, smul_smul, smul_smul, ← add_smul, ← neg_sub (z p.1) (z p.2), inv_neg, mul_neg,
    ← sub_eq_add_neg, ← sub_mul, mul_inv_cancel₀ h, one_smul]

/-- Under the infinitesimal braid relations the Gaudin elements of sites at distinct points
commute. -/
theorem commute_gaudin (hT : ∀ a b, T a b = T b a)
    (h₁ : ∀ a b c d, a ≠ b → c ≠ d → a ≠ c → a ≠ d → b ≠ c → b ≠ d → Commute (T a b) (T c d))
    (h₂ : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → Commute (T a b) (T a c + T b c))
    {S : Finset ι} (hz : Set.InjOn z S) {a b : ι} (ha : a ∈ S) (hb : b ∈ S) :
    Commute (gaudin T z S a) (gaudin T z S b) := by
  classical
  rcases eq_or_ne a b with rfl | hab
  · exact Commute.refl _
  let B : A →ₗ[k] A →ₗ[k] A := LinearMap.mul k A - (LinearMap.mul k A).flip
  have hB : ∀ x y, Commute x y → B x y = 0 := fun x y h => sub_eq_zero.2 h.eq
  have hneg : ∀ x y, B x y = -B y x := fun x y => (neg_sub (y * x) (x * y)).symm
  refine sub_eq_zero.1 (?_ : B (gaudin T z S a) (gaudin T z S b) = 0)
  obtain ⟨R, hR, hbR, haR⟩ : ∃ R : Finset ι, S = insert a (insert b R) ∧ b ∉ R ∧ a ∉ insert b R :=
    ⟨(S.erase a).erase b, by
      rw [Finset.insert_erase (Finset.mem_erase.2 ⟨hab.symm, hb⟩), Finset.insert_erase ha],
      Finset.notMem_erase _ _, by
      rw [Finset.insert_erase (Finset.mem_erase.2 ⟨hab.symm, hb⟩)]
      exact Finset.notMem_erase _ _⟩
  have haR' : a ∉ R := fun h => haR (Finset.mem_insert_of_mem h)
  have e1 : gaudin T z S a = (z a - z b)⁻¹ • T a b + ∑ c ∈ R, (z a - z c)⁻¹ • T a c := by
    rw [hR, gaudin_insert_self, gaudin, Finset.sum_insert hbR]
  have e2 : gaudin T z S b = (z b - z a)⁻¹ • T a b + ∑ c ∈ R, (z b - z c)⁻¹ • T b c := by
    rw [hR, Finset.insert_comm, gaudin_insert_self, gaudin, Finset.sum_insert haR', hT b a]
  have e0 : B ((z a - z b)⁻¹ • T a b) ((z b - z a)⁻¹ • T a b) = 0 :=
    hB _ _ (((Commute.refl _).smul_left _).smul_right _)
  rw [e1, e2, LinearMap.map_add₂, map_add, map_add, e0, zero_add, map_sum, LinearMap.map_sum₂,
    LinearMap.map_sum₂, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun c hc => ?_
  have hca : a ≠ c := fun h => haR' (h ▸ hc)
  have hcb : b ≠ c := fun h => hbR (h ▸ hc)
  have hcS : c ∈ S := by rw [hR]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hc)
  have hzab : z a - z b ≠ 0 := sub_ne_zero.2 fun h => hab (hz ha hb h)
  have hzac : z a - z c ≠ 0 := sub_ne_zero.2 fun h => hca (hz ha hcS h)
  have hzbc : z b - z c ≠ 0 := sub_ne_zero.2 fun h => hcb (hz hb hcS h)
  have e3 : B ((z a - z c)⁻¹ • T a c) (∑ d ∈ R, (z b - z d)⁻¹ • T b d) =
      B ((z a - z c)⁻¹ • T a c) ((z b - z c)⁻¹ • T b c) := by
    rw [map_sum, Finset.sum_eq_single_of_mem c hc]
    exact fun d hd hdc => hB _ _ (((h₁ a c b d hca (fun h => hbR (h ▸ hd)) hab
      (fun h => haR' (h ▸ hd)) hcb.symm hdc.symm).smul_left _).smul_right _)
  have r1 : B (T a b) (T b c) = B (T a c) (T a b) := by
    have := hB _ _ (h₂ a b c hab hcb hca)
    rw [map_add, add_comm, add_eq_zero_iff_eq_neg, ← hneg] at this
    exact this
  have r2 : B (T a c) (T b c) = -B (T a c) (T a b) := by
    have := hB _ _ (h₂ a c b hca hcb.symm hab)
    rw [map_add, add_comm, add_eq_zero_iff_eq_neg, hT c b] at this
    exact this
  rw [e3]
  simp only [map_smul, LinearMap.smul_apply, r1, r2, smul_smul, smul_neg, ← neg_smul, ← add_smul]
  convert zero_smul k _
  rw [← neg_sub (z a) (z b), inv_neg]
  field_simp
  ring

/-- Example. The Gaudin elements of the transpositions, in the group algebra of the symmetric group
of the sites, commute. -/
theorem commute_gaudin_swap [DecidableEq ι] {S : Finset ι} (hz : Set.InjOn z S) {a b : ι}
    (ha : a ∈ S) (hb : b ∈ S) :
    Commute (gaudin (fun c d => MonoidAlgebra.of k (Equiv.Perm ι) (Equiv.swap c d)) z S a)
      (gaudin (fun c d => MonoidAlgebra.of k (Equiv.Perm ι) (Equiv.swap c d)) z S b) := by
  refine commute_gaudin _ z (fun c d => by rw [Equiv.swap_comm]) ?_ ?_ hz ha hb
  · intro a b c d hab hcd hac had hbc hbd
    refine Commute.map ?_ (MonoidAlgebra.of k (Equiv.Perm ι))
    rw [Commute, SemiconjBy, Equiv.mul_swap_eq_swap_mul, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm,
      Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm]
  · intro a b c hab hbc hac
    have e1 : Equiv.swap a b * Equiv.swap a c = Equiv.swap b c * Equiv.swap a b := by
      rw [Equiv.mul_swap_eq_swap_mul, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
    have e2 : Equiv.swap a b * Equiv.swap b c = Equiv.swap a c * Equiv.swap a b := by
      rw [Equiv.mul_swap_eq_swap_mul, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
    rw [Commute, SemiconjBy, mul_add, add_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul, e1, e2,
      add_comm]

open scoped TensorProduct in
/-- The Knizhnik–Zamolodchikov equations: the partial derivative of a solution in the direction of
the point `z_a` is its image under the Gaudin element of `a`, up to the factor `ħ / 2πi`. -/
theorem isSolutionOn_iff {n : ℕ} {𝔤 V : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [AddCommGroup V]
    [Module ℂ V] [LieRingModule 𝔤 V] [LieModule ℂ 𝔤 V] (ħ : ℂ) (t : 𝔤 ⊗[ℂ] 𝔤)
    (U : Set (Fin n → ℂ)) (F : (Fin n → ℂ) → ⨂[ℂ]^n V) :
    _root_.KZ.IsSolutionOn V ħ t U F ↔ IsOpen U ∧ (∀ z ∈ U, Function.Injective z) ∧
      ∀ φ : Module.Dual ℂ (⨂[ℂ]^n V), AnalyticOnNhd ℂ (fun z => φ (F z)) U ∧
        ∀ z ∈ U, ∀ a : Fin n, deriv (fun w => φ (F (Function.update z a w))) (z a) =
          φ ((ħ / (2 * Real.pi * Complex.I)) •
            gaudin (_root_.KZ.leg V t) z (Finset.univ.erase a) a (F z)) := by
  simp only [_root_.KZ.IsSolutionOn, gaudin, LinearMap.sum_apply, LinearMap.smul_apply]

end Published2.KZ.GaudinSanity
