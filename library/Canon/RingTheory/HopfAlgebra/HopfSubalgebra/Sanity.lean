import Canon.RingTheory.HopfAlgebra.HopfSubalgebra
import Canon.RingTheory.HopfAlgebra.QuasiHopf.Associator
import Canon.Lemmas.Hopf.Sweedler
import Canon.Lemmas.Hopf.SubalgebraHopf
import Mathlib.RingTheory.HopfAlgebra.GroupLike
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Tests for Hopf subalgebras

The trivial ones, the group algebra of a subgroup, `k[g]` inside Sweedler's algebra, and three
subalgebras that fail: one only at the comultiplication, one only at the antipode, one a left
coideal. A Hopf subalgebra carries the restricted Hopf algebra structure, and for trivial
reassociator it is the same thing as a quasi-Hopf subalgebra.
-/

noncomputable section

open TensorProduct Coalgebra

namespace HopfAlgebra.HopfSubalgebraSanity

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]

/-- The whole algebra is a Hopf subalgebra. -/
theorem isHopfSubalgebra_top : IsHopfSubalgebra (⊤ : Subalgebra k H) where
  comul_mem x _ := by
    have hv : Function.Surjective (⊤ : Subalgebra k H).val := fun y => ⟨⟨y, Algebra.mem_top⟩, rfl⟩
    exact Algebra.TensorProduct.map_surjective (f := (⊤ : Subalgebra k H).val)
      (g := (⊤ : Subalgebra k H).val) hv hv _
  antipode_mem _ _ := Algebra.mem_top

/-- The scalars `k · 1` form a Hopf subalgebra. -/
theorem isHopfSubalgebra_bot : IsHopfSubalgebra (⊥ : Subalgebra k H) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩ <;> obtain ⟨c, rfl⟩ := Algebra.mem_bot.1 hx
  · rw [Bialgebra.comul_algebraMap]; exact Subalgebra.algebraMap_mem _ c
  · rw [Algebra.algebraMap_eq_smul_one, map_smul, HopfAlgebra.antipode_one]
    exact Subalgebra.smul_mem _ (one_mem _) c

/-- For a group homomorphism `f : L → G` the image of `k[L]` in `k[G]` is a Hopf subalgebra; for
the inclusion of a subgroup this is the group algebra of the subgroup. -/
theorem isHopfSubalgebra_range_mapDomain {L G : Type*} [Group L] [Group G] (f : L →* G) :
    IsHopfSubalgebra (MonoidAlgebra.mapDomainAlgHom k k f).range := by
  constructor
  · rintro _ ⟨a, rfl⟩
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp only [map_zero]; exact zero_mem _
    | add a b ha hb => simp only [map_add] at ha hb ⊢; exact add_mem ha hb
    | single g r =>
      have hs : ∀ s : k, MonoidAlgebra.single (f g) s ∈
          (MonoidAlgebra.mapDomainAlgHom k k f).range :=
        fun s => ⟨MonoidAlgebra.single g s, by simp⟩
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [show MonoidAlgebra.mapDomainAlgHom k k f (MonoidAlgebra.single g r) =
        MonoidAlgebra.single (f g) r by simp, MonoidAlgebra.comul_single]
      exact ⟨(⟨_, hs 1⟩ : (MonoidAlgebra.mapDomainAlgHom k k f).range) ⊗ₜ ⟨_, hs r⟩, by simp⟩
  · rintro _ ⟨a, rfl⟩
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp only [map_zero]; exact zero_mem _
    | add a b ha hb => simp only [map_add] at ha hb ⊢; exact add_mem ha hb
    | single g r => exact ⟨MonoidAlgebra.single g⁻¹ r, by simp⟩

/-- A Hopf subalgebra is a Hopf algebra whose comultiplication, counit and antipode are the
restrictions of those of `H`. -/
theorem IsHopfSubalgebra.exists_hopfAlgebra {K : Subalgebra k H} (hK : IsHopfSubalgebra K) :
    ∃ (Δ : K →ₐ[k] K ⊗[k] K) (ε : K →ₐ[k] k) (S : K →ₗ[k] K),
      (∀ x : K, Algebra.TensorProduct.map K.val K.val (Δ x) = comul (R := k) (x : H) ∧
        ε x = counit (R := k) (x : H) ∧ (S x : H) = antipode k (x : H)) ∧
      TensorProduct.assoc k K K K ∘ₗ Δ.toLinearMap.rTensor K ∘ₗ Δ.toLinearMap =
        Δ.toLinearMap.lTensor K ∘ₗ Δ.toLinearMap ∧
      ε.toLinearMap.rTensor K ∘ₗ Δ.toLinearMap = TensorProduct.mk k k K 1 ∧
      ε.toLinearMap.lTensor K ∘ₗ Δ.toLinearMap = (TensorProduct.mk k K k).flip 1 ∧
      ∀ x : K, LinearMap.mul' k K (S.rTensor K (Δ x)) = algebraMap k K (ε x) ∧
        LinearMap.mul' k K (S.lTensor K (Δ x)) = algebraMap k K (ε x) := by
  have hΔ : ∀ x : K, comul (R := k) (x : H) ∈ (K.tensorVal (K := k)).range := fun x => by
    obtain ⟨y, hy⟩ := hK.comul_mem x x.2
    refine ⟨y, ?_⟩
    rw [← hy]
    clear hy
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add a b ha hb => simp only [map_add, ha, hb]
  have hε : ∀ x : K, counit (R := k) (x : H) ∈ (algebraMap k k).range := fun x => ⟨_, rfl⟩
  have hS : ∀ x : K, antipode k (x : H) ∈ K := fun x => hK.antipode_mem x x.2
  refine ⟨K.comulOfFractionRing hΔ, K.counitOfFractionRing hε, K.antipodeOfFractionRing hS,
    fun x => ⟨?_, K.algebraMap_counitOfFractionRing hε x, K.coe_antipodeOfFractionRing hS x⟩,
    K.coassocOfFractionRing hΔ, K.rTensor_counit_comp_comulOfFractionRing hΔ hε,
    K.lTensor_counit_comp_comulOfFractionRing hΔ hε,
    fun x => ⟨LinearMap.congr_fun
      (K.hopfAlgebraOfFractionRing hΔ hε hS).mul_antipode_rTensor_comul x, LinearMap.congr_fun
      (K.hopfAlgebraOfFractionRing hΔ hε hS).mul_antipode_lTensor_comul x⟩⟩
  rw [← K.tensorVal_comulOfFractionRing hΔ x]
  generalize K.comulOfFractionRing hΔ x = y
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add a b ha hb => simp [ha, hb]

/-- The group-like elements generate a Hopf subalgebra. -/
theorem isHopfSubalgebra_adjoin_groupLike :
    IsHopfSubalgebra (Algebra.adjoin k {g : H | IsGroupLikeElem k g}) := by
  set K := Algebra.adjoin k {g : H | IsGroupLikeElem k g}
  constructor
  · intro x hx
    have : x ∈ (Algebra.TensorProduct.map K.val K.val).range.comap (Bialgebra.comulAlgHom k H) := by
      refine Algebra.adjoin_le (fun g hg => ?_) hx
      refine ⟨(⟨g, Algebra.subset_adjoin hg⟩ : K) ⊗ₜ ⟨g, Algebra.subset_adjoin hg⟩, ?_⟩
      simp [(show IsGroupLikeElem k g from hg).comul_eq_tmul_self]
    exact this
  · intro x hx
    -- the words in group-like elements are group-like, so they span `K`
    have hspan : x ∈ Submodule.span k {g : H | IsGroupLikeElem k g} := by
      have h := Algebra.adjoin_eq_span k {g : H | IsGroupLikeElem k g}
      have hx' : x ∈ Subalgebra.toSubmodule K := hx
      rw [h] at hx'
      refine Submodule.span_mono (fun g hg => ?_) hx'
      exact Submonoid.closure_le (S := groupLikeSubmonoid k H) |>.2 (fun a ha => ha) hg
    clear hx
    induction hspan using Submodule.span_induction with
    | zero => simpa using zero_mem K
    | add a b _ _ ha hb => simpa using add_mem ha hb
    | smul c a _ ha => simpa using Subalgebra.smul_mem K ha c
    | mem g hg => exact Algebra.subset_adjoin (IsGroupLikeElem.antipode hg)

/-- With trivial reassociator and `α = β = 1`, quasi-Hopf subalgebras are Hopf subalgebras. -/
theorem isHopfSubalgebra_iff_isQuasiHopfSubalgebra (K : Subalgebra k H) (S : H →ₐ[k] Hᵐᵒᵖ)
    (hS : ∀ x, (S x).unop = antipode k x) :
    IsHopfSubalgebra K ↔
      (Bialgebra.toQuasiBialgebraStruct k H).IsQuasiHopfSubalgebra S 1 1 K := by
  refine ⟨fun h => ⟨h.comul_mem, fun x hx => (hS x).symm ▸ h.antipode_mem x hx, ?_, ?_,
    one_mem K, one_mem K⟩, fun h => ⟨h.1, fun x hx => hS x ▸ h.2.1 x hx⟩⟩
  · exact one_mem _
  · rw [show (Bialgebra.toQuasiBialgebraStruct k H).assoc = 1 from rfl, inv_one]
    exact one_mem _

section Sweedler

open Hopf Hopf.Sweedler

/-- `k[g] = span{1, g}` in Sweedler's algebra. -/
def groupPart : Subalgebra ℚ (Sweedler ℚ) where
  carrier := {a | a.coeffX = 0 ∧ a.coeffGX = 0}
  mul_mem' {a b} ha hb := by simp_all [Sweedler.mul_coeffX, Sweedler.mul_coeffGX]
  add_mem' {a b} ha hb := by simp_all
  algebraMap_mem' r := by simp [Algebra.algebraMap_eq_smul_one]

/-- The three-dimensional subalgebra `span{1, x, g x}`. -/
def radicalPart : Subalgebra ℚ (Sweedler ℚ) where
  carrier := {a | a.coeffG = 0}
  mul_mem' {a b} ha hb := by simp_all [Sweedler.mul_coeffG]
  add_mem' {a b} ha hb := by simp_all
  algebraMap_mem' r := by simp [Algebra.algebraMap_eq_smul_one]

/-- The left coideal subalgebra `span{1, g x}`. -/
def coidealPart : Subalgebra ℚ (Sweedler ℚ) where
  carrier := {a | a.coeffG = 0 ∧ a.coeffX = 0}
  mul_mem' {a b} ha hb := by simp_all [Sweedler.mul_coeffG, Sweedler.mul_coeffX]
  add_mem' {a b} ha hb := by simp_all
  algebraMap_mem' r := by simp [Algebra.algebraMap_eq_smul_one]

/-- `k[g]` is a Hopf subalgebra of Sweedler's algebra. -/
theorem isHopfSubalgebra_groupPart : IsHopfSubalgebra groupPart := by
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · have hg : (g : Sweedler ℚ) ∈ groupPart := by
      show (g : Sweedler ℚ).coeffX = 0 ∧ (g : Sweedler ℚ).coeffGX = 0
      simp
    rw [Sweedler.comul_apply a]
    simp only [ha.1, ha.2, zero_smul, add_zero]
    exact ⟨a.coeffOne • ((1 : groupPart) ⊗ₜ 1) + a.coeffG • (⟨g, hg⟩ ⊗ₜ ⟨g, hg⟩),
      by simp⟩
  · show (antipode ℚ a).coeffX = 0 ∧ (antipode ℚ a).coeffGX = 0
    simp [Sweedler.antipode_apply, ha.1, ha.2]

/-- A proper Hopf subalgebra exists: `k[g]` is neither `⊥` nor `⊤`. -/
theorem groupPart_ne : groupPart ≠ ⊥ ∧ groupPart ≠ ⊤ := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hg : (g : Sweedler ℚ) ∈ groupPart := by
      show (g : Sweedler ℚ).coeffX = 0 ∧ (g : Sweedler ℚ).coeffGX = 0
      simp
    rw [h, Algebra.mem_bot] at hg
    obtain ⟨c, hc⟩ := hg
    simpa [Algebra.algebraMap_eq_smul_one] using congrArg Sweedler.coeffG hc
  · have hx : (x : Sweedler ℚ) ∈ groupPart := h ▸ Algebra.mem_top
    simpa using hx.1

/-- The comultiplication `Δ x = x ⊗ g + 1 ⊗ x` forces `g` into every Hopf subalgebra that
contains `x`. -/
theorem g_mem_of_x_mem {K : Subalgebra ℚ (Sweedler ℚ)} (hK : IsHopfSubalgebra K)
    (hx : (x : Sweedler ℚ) ∈ K) : (g : Sweedler ℚ) ∈ K := by
  by_contra hg
  obtain ⟨φ, hφg, hφK⟩ :=
    Submodule.exists_dual_map_eq_bot_of_notMem (p := Subalgebra.toSubmodule K) hg inferInstance
  have hzero : ∀ a ∈ K, φ a = 0 := fun a ha => by
    have := Submodule.mem_map_of_mem (f := φ) (show a ∈ Subalgebra.toSubmodule K from ha)
    rwa [hφK, Submodule.mem_bot] at this
  obtain ⟨y, hy⟩ := hK.comul_mem x hx
  have h0 : ∀ z, tensorCoeff coeffXLin φ (Algebra.TensorProduct.map K.val K.val z) = 0 := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [tensorCoeff, hzero b b.2]
    | add a b ha hb => simp [ha, hb]
  have h1 := h0 y
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hy
  rw [hy] at h1
  exact hφg (by simpa [tensorCoeff, coeffXLin] using h1)

/-- `span{1, x, g x}` is stable under the antipode. -/
theorem antipode_mem_radicalPart {a : Sweedler ℚ} (ha : a ∈ radicalPart) :
    antipode ℚ a ∈ radicalPart := by
  replace ha : a.coeffG = 0 := ha
  show (antipode ℚ a).coeffG = 0
  simp [Sweedler.antipode_apply, ha]

/-- `span{1, x, g x}` is not a Hopf subalgebra. -/
theorem not_isHopfSubalgebra_radicalPart : ¬ IsHopfSubalgebra radicalPart := fun h => by
  have := g_mem_of_x_mem h (show (x : Sweedler ℚ).coeffG = 0 by simp)
  exact absurd (show (g : Sweedler ℚ).coeffG = 0 from this) (by simp)

/-- A left coideal subalgebra need not be a Hopf subalgebra. -/
theorem not_isHopfSubalgebra_coidealPart :
    (∀ a ∈ coidealPart, comul (R := ℚ) a ∈
      LinearMap.range (coidealPart.val.toLinearMap.lTensor (Sweedler ℚ))) ∧
      ¬ IsHopfSubalgebra coidealPart := by
  refine ⟨fun a ha => ?_, fun h => ?_⟩
  · have hgx : (gx : Sweedler ℚ) ∈ coidealPart := by
      show (gx : Sweedler ℚ).coeffG = 0 ∧ (gx : Sweedler ℚ).coeffX = 0
      simp
    rw [Sweedler.comul_apply a]
    simp only [ha.1, ha.2, zero_smul, add_zero]
    exact ⟨a.coeffOne • ((1 : Sweedler ℚ) ⊗ₜ (1 : coidealPart)) +
      a.coeffGX • ((gx : Sweedler ℚ) ⊗ₜ (1 : coidealPart) + g ⊗ₜ ⟨gx, hgx⟩), by simp⟩
  · have := (h.antipode_mem gx (show (gx : Sweedler ℚ).coeffG = 0 ∧
      (gx : Sweedler ℚ).coeffX = 0 by simp)).2
    simp [Sweedler.antipode_apply] at this

end Sweedler

/-- The group elements lying in a Hopf subalgebra of a group algebra are closed under
inversion. -/
theorem single_inv_mem {G : Type*} [Group G] {K : Subalgebra k (MonoidAlgebra k G)}
    (hK : IsHopfSubalgebra K) {g : G} (hg : MonoidAlgebra.single g 1 ∈ K) :
    MonoidAlgebra.single g⁻¹ 1 ∈ K := by
  simpa using hK.antipode_mem _ hg

/-- The polynomial subalgebra `k[t] ⊆ k[t, t⁻¹]` is closed under the comultiplication but not
under the antipode. -/
theorem not_isHopfSubalgebra_polynomial :
    let K := (MonoidAlgebra.mapDomainAlgHom ℚ ℚ
      (AddMonoidHom.toMultiplicative (Nat.castAddMonoidHom ℤ))).range
    (∀ a ∈ K, comul (R := ℚ) a ∈ (Algebra.TensorProduct.map K.val K.val).range) ∧
      ¬ IsHopfSubalgebra K := by
  intro K
  set f : Multiplicative ℕ →* Multiplicative ℤ :=
    AddMonoidHom.toMultiplicative (Nat.castAddMonoidHom ℤ)
  refine ⟨?_, fun h => ?_⟩
  · rintro _ ⟨a, rfl⟩
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp only [map_zero]; exact zero_mem _
    | add a b ha hb => simp only [map_add] at ha hb ⊢; exact add_mem ha hb
    | single g r =>
      have hs : ∀ s : ℚ, MonoidAlgebra.single (f g) s ∈ K :=
        fun s => ⟨MonoidAlgebra.single g s, by simp [f]⟩
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [show MonoidAlgebra.mapDomainAlgHom ℚ ℚ f (MonoidAlgebra.single g r) =
        MonoidAlgebra.single (f g) r by simp [f], MonoidAlgebra.comul_single]
      exact ⟨(⟨_, hs 1⟩ : K) ⊗ₜ ⟨_, hs r⟩, by simp⟩
  · obtain ⟨a, ha⟩ := h.antipode_mem (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) 1)
      ⟨MonoidAlgebra.single (Multiplicative.ofAdd 1) 1, by simp⟩
    have hc := congrArg (fun y => y.coeff (Multiplicative.ofAdd (-1 : ℤ))) ha
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MonoidAlgebra.antipode_single] at hc
    rw [show (MonoidAlgebra.mapDomainAlgHom ℚ ℚ f a).coeff (Multiplicative.ofAdd (-1 : ℤ)) = 0
      from Finsupp.mapDomain_of_notMem_range a.coeff _ (by
        rintro ⟨n, hn⟩
        have := congrArg Multiplicative.toAdd hn
        simp [f] at this)] at hc
    simp at hc

end HopfAlgebra.HopfSubalgebraSanity

end
