/-
Tests for realizations of generalized Cartan matrices.
-/
import Mathlib
import Canon.Lemmas.QuantumGroup.CartanRank
import Canon.QuantumGroup.Realization

/-!
# Tests for `QuantumGroup.Realization`

* First properties: finite dimension, the dimension formula, the value `2` of a simple root on
  its coroot, symmetry of `d i * root j (coroot i)`, existence of fundamental weights and of
  dual vectors, the simple reflections are involutions, their values on fundamental weights.
* Every Cartan matrix on a finite index set has a realization (`nonempty_realization`), and any
  two realizations are isomorphic (`exists_linearEquiv`).
* Examples: `𝔰𝔩₂` on a line and affine `A₁⁽¹⁾` on a three-dimensional space; non-examples in
  the wrong dimension.
-/

namespace QuantumGroup

namespace Realization

open Module

section General

variable {I : Type*} [Fintype I] {C : CartanDatum I} {h : Type*} [AddCommGroup h] [Module ℂ h]

/-- The space of a realization is finite dimensional. -/
theorem finiteDimensional (Rz : Realization C h) : FiniteDimensional ℂ h := by
  have h1 : Module.rank ℂ h ≤ ((2 * Fintype.card I : ℕ) : Cardinal) := by
    rw [← Rz.rank_add_rank]
    exact le_self_add
  exact Module.rank_lt_aleph0_iff.mp (lt_of_le_of_lt h1 Cardinal.natCast_lt_aleph0)

/-- The dimension formula `dim h + rank A = 2 |I|` in natural numbers. -/
theorem finrank_add_rank (Rz : Realization C h) :
    Module.finrank ℂ h + (C.cartan.map (Int.cast : ℤ → ℂ)).rank = 2 * Fintype.card I := by
  have := Rz.finiteDimensional
  have h1 := Rz.rank_add_rank
  rw [← Module.finrank_eq_rank ℂ h] at h1
  exact_mod_cast h1

/-- When the Cartan matrix is nonsingular (finite type), the dimension of `h` is the number of
simple roots. -/
theorem finrank_eq_card_of_det_ne_zero [DecidableEq I] (Rz : Realization C h)
    (hdet : (C.cartan.map (Int.cast : ℤ → ℂ)).det ≠ 0) :
    Module.finrank ℂ h = Fintype.card I := by
  have h1 := Rz.finrank_add_rank
  rw [Matrix.rank_of_det_ne_zero hdet] at h1
  omega

/-- A simple root takes the value `2` on its own coroot. -/
theorem root_apply_coroot_self (Rz : Realization C h) (i : I) : Rz.root i (Rz.coroot i) = 2 := by
  rw [Rz.root_coroot, C.cartan_diag]
  norm_num

/-- The numbers `d i * root j (coroot i)`, the values `(α_i | α_j)` of the invariant form on
the simple roots, are symmetric in `i` and `j`. -/
theorem d_mul_root_coroot_symm (Rz : Realization C h) (i j : I) :
    (C.d i : ℂ) * Rz.root j (Rz.coroot i) = (C.d j : ℂ) * Rz.root i (Rz.coroot j) := by
  rw [Rz.root_coroot, Rz.root_coroot]
  exact_mod_cast C.symm i j

/-- The simple reflection `s_i` of the dual of `h`: `γ ↦ γ - γ (coroot i) • root i`. -/
noncomputable def reflection (Rz : Realization C h) (i : I) :
    Module.Dual ℂ h →ₗ[ℂ] Module.Dual ℂ h :=
  LinearMap.id - (LinearMap.applyₗ (Rz.coroot i)).smulRight (Rz.root i)

/-- The simple reflections are involutions. -/
theorem reflection_involutive (Rz : Realization C h) (i : I) :
    Function.Involutive (Rz.reflection i) := by
  intro γ
  simp only [reflection, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smulRight_apply,
    LinearMap.applyₗ_apply_apply, map_sub, map_smul, Rz.root_apply_coroot_self]
  module

/-- A simple reflection negates its simple root. -/
theorem reflection_root_self (Rz : Realization C h) (i : I) :
    Rz.reflection i (Rz.root i) = -Rz.root i := by
  simp only [reflection, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smulRight_apply,
    LinearMap.applyₗ_apply_apply, Rz.root_apply_coroot_self]
  module

/-- Fundamental weights exist: linear forms `ω j` with `ω j (coroot i) = δ i j`. -/
theorem exists_fundamentalWeight [DecidableEq I] (Rz : Realization C h) :
    ∃ ω : I → Module.Dual ℂ h, ∀ i j, ω j (Rz.coroot i) = if i = j then 1 else 0 := by
  have hinj := linearIndependent_iff_injective_finsuppLinearCombination.mp
    Rz.linearIndependent_coroot
  obtain ⟨g, hg⟩ := (Finsupp.linearCombination ℂ Rz.coroot).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hinj)
  refine ⟨fun j => (Finsupp.lapply j).comp g, fun i j => ?_⟩
  have h1 : g (Rz.coroot i) = Finsupp.single i 1 := by
    have := LinearMap.congr_fun hg (Finsupp.single i 1)
    simpa using this
  simp [h1, Finsupp.single_apply]

/-- The value of a simple reflection on fundamental weights `ω`: `s_i (ω j) = ω j - root j` if
`i = j`, and `s_i (ω j) = ω j` otherwise. -/
theorem reflection_fundamentalWeight [DecidableEq I] (Rz : Realization C h)
    (ω : I → Module.Dual ℂ h) (hω : ∀ i j, ω j (Rz.coroot i) = if i = j then 1 else 0)
    (i j : I) : Rz.reflection i (ω j) = if i = j then ω j - Rz.root j else ω j := by
  simp only [reflection, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smulRight_apply,
    LinearMap.applyₗ_apply_apply, hω]
  split_ifs with hij
  · subst hij
    simp
  · simp

/-- For fundamental weights `ω`, the form `∑ i, a i j • ω i - root j` vanishes on all simple
coroots, so it is fixed by every simple reflection. -/
theorem sum_cartan_smul_fundamentalWeight_sub_root [DecidableEq I] (Rz : Realization C h)
    (ω : I → Module.Dual ℂ h) (hω : ∀ i j, ω j (Rz.coroot i) = if i = j then 1 else 0)
    (j k : I) : (∑ i, (C.cartan i j : ℂ) • ω i - Rz.root j) (Rz.coroot k) = 0 := by
  simp [LinearMap.sub_apply, LinearMap.coe_sum, Finset.sum_apply, hω, Rz.root_coroot]

/-- The map `x ↦ (root j x)_j` from `h` to `ℂ^I`. -/
noncomputable def rootMap (Rz : Realization C h) : h →ₗ[ℂ] (I → ℂ) :=
  LinearMap.pi fun j => Rz.root j

/-- The map `v ↦ ∑ i, v i • coroot i` from `ℂ^I` to `h`. -/
noncomputable def corootMap (Rz : Realization C h) : (I → ℂ) →ₗ[ℂ] h :=
  Fintype.linearCombination ℂ Rz.coroot

/-- The simple roots, being linearly independent, separate: `x ↦ (root j x)_j` is onto. -/
theorem rootMap_surjective (Rz : Realization C h) : Function.Surjective Rz.rootMap := by
  classical
  have := Rz.finiteDimensional
  rw [← LinearMap.range_eq_top]
  by_contra hne
  obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
  apply hf0
  have hzero : ∑ j, f (Pi.single j 1) • Rz.root j = 0 := by
    ext x
    have hx : f (Rz.rootMap x) = 0 := hf (LinearMap.mem_range_self Rz.rootMap x)
    have hρ : Rz.rootMap x = ∑ j, Rz.root j x • (Pi.single j (1 : ℂ) : I → ℂ) := by
      ext l
      simp [rootMap, Finset.sum_apply, Pi.single_apply]
    rw [hρ, map_sum] at hx
    simp only [map_smul, smul_eq_mul] at hx
    simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.zero_apply]
    rw [← hx]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hc := Fintype.linearIndependent_iff.mp Rz.linearIndependent_root _ hzero
  apply LinearMap.pi_ext
  intro j c
  have : (Pi.single j c : I → ℂ) = c • Pi.single j (1 : ℂ) := by
    ext l
    simp [Pi.single_apply]
  rw [this, map_smul, hc j]
  simp

/-- The simple coroots are linearly independent: `v ↦ ∑ i, v i • coroot i` is injective. -/
theorem corootMap_injective (Rz : Realization C h) : Function.Injective Rz.corootMap := by
  intro v w hvw
  have := Fintype.linearIndependent_iff.mp Rz.linearIndependent_coroot (v - w) (by
    have h0 : Rz.corootMap (v - w) = 0 := by rw [map_sub, hvw, sub_self]
    simpa [corootMap, Fintype.linearCombination_apply] using h0)
  ext i
  exact sub_eq_zero.mp (this i)

/-- The composite `ℂ^I → h → ℂ^I` is the transpose of the Cartan matrix. -/
theorem rootMap_corootMap (Rz : Realization C h) :
    Rz.rootMap ∘ₗ Rz.corootMap = (C.cartan.map (Int.cast : ℤ → ℂ)).transpose.mulVecLin := by
  classical
  apply LinearMap.pi_ext
  intro i c
  ext j
  simp [rootMap, corootMap, Fintype.linearCombination_apply, Rz.root_coroot, Pi.single_apply]

/-- A realization is the direct sum of the span of its coroots and a lift of a complement `N`
of the column space of the transposed Cartan matrix. -/
theorem exists_linearEquiv_prod (Rz : Realization C h) (N : Submodule ℂ (I → ℂ))
    (hN : IsCompl (LinearMap.range (C.cartan.map (Int.cast : ℤ → ℂ)).transpose.mulVecLin) N) :
    ∃ Ψ : ((I → ℂ) × N) ≃ₗ[ℂ] h, (∀ v, Ψ (v, 0) = Rz.corootMap v) ∧
      ∀ v n, Rz.rootMap (Ψ (v, n)) =
        (C.cartan.map (Int.cast : ℤ → ℂ)).transpose.mulVecLin v + n := by
  classical
  have hfd := Rz.finiteDimensional
  obtain ⟨g, hg⟩ := Rz.rootMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr Rz.rootMap_surjective)
  let Ψ₀ : ((I → ℂ) × N) →ₗ[ℂ] h := Rz.corootMap.coprod (g ∘ₗ N.subtype)
  have hρ : ∀ v n, Rz.rootMap (Ψ₀ (v, n)) =
      (C.cartan.map (Int.cast : ℤ → ℂ)).transpose.mulVecLin v + n := by
    intro v n
    have h1 : Rz.rootMap (Rz.corootMap v) =
        (C.cartan.map (Int.cast : ℤ → ℂ)).transpose.mulVecLin v :=
      LinearMap.congr_fun Rz.rootMap_corootMap v
    have h2 : Rz.rootMap (g n) = n := LinearMap.congr_fun hg n
    simp [Ψ₀, h1, h2]
  have hinj : Function.Injective Ψ₀ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨v, n⟩ h0
    have h1 := hρ v n
    rw [h0, map_zero] at h1
    have hn : (n : I → ℂ) ∈ LinearMap.range
        (C.cartan.map (Int.cast : ℤ → ℂ)).transpose.mulVecLin := by
      have : (n : I → ℂ) = (C.cartan.map (Int.cast : ℤ → ℂ)).transpose.mulVecLin (-v) := by
        rw [map_neg]
        exact eq_neg_of_add_eq_zero_right h1.symm
      rw [this]
      exact LinearMap.mem_range_self _ _
    have hn0 : (n : I → ℂ) = 0 := by
      have := Submodule.mem_inf.mpr ⟨hn, n.2⟩
      rwa [hN.inf_eq_bot, Submodule.mem_bot] at this
    have hn0' : n = 0 := Subtype.ext hn0
    subst hn0'
    have hv : Rz.corootMap v = 0 := by simpa [Ψ₀] using h0
    have hv0 : v = 0 := Rz.corootMap_injective (by rw [hv, map_zero])
    simp [hv0]
  have hdim : Module.finrank ℂ ((I → ℂ) × N) = Module.finrank ℂ h := by
    have h1 := Rz.finrank_add_rank
    have h2 := Submodule.finrank_add_eq_of_isCompl hN
    have h3 : Module.finrank ℂ (LinearMap.range
        (C.cartan.map (Int.cast : ℤ → ℂ)).transpose.mulVecLin) =
        (C.cartan.map (Int.cast : ℤ → ℂ)).rank := by
      rw [← Matrix.rank_transpose]
      rfl
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card]
    rw [Module.finrank_fintype_fun_eq_card, h3] at h2
    omega
  refine ⟨Ψ₀.linearEquivOfInjective hinj hdim, fun v => ?_, fun v n => ?_⟩
  · simp [Ψ₀]
  · simpa using hρ v n

/-- **Uniqueness of realizations.**  Two realizations of the same Cartan matrix are isomorphic:
there is a linear isomorphism of the underlying spaces that matches the simple coroots and the
simple roots. -/
theorem exists_linearEquiv {h' : Type*} [AddCommGroup h'] [Module ℂ h'] (Rz : Realization C h)
    (Rz' : Realization C h') :
    ∃ φ : h ≃ₗ[ℂ] h', (∀ i, φ (Rz.coroot i) = Rz'.coroot i) ∧
      ∀ i x, Rz'.root i (φ x) = Rz.root i x := by
  classical
  obtain ⟨N, hN⟩ := Submodule.exists_isCompl
    (LinearMap.range (C.cartan.map (Int.cast : ℤ → ℂ)).transpose.mulVecLin)
  obtain ⟨Ψ, hΨ1, hΨ2⟩ := Rz.exists_linearEquiv_prod N hN
  obtain ⟨Ψ', hΨ'1, hΨ'2⟩ := Rz'.exists_linearEquiv_prod N hN
  refine ⟨Ψ.symm.trans Ψ', fun i => ?_, fun i x => ?_⟩
  · have h1 : Rz.coroot i = Ψ (Pi.single i 1, 0) := by
      rw [hΨ1]
      simp [corootMap, Fintype.linearCombination_apply, Pi.single_apply]
    have h2 : Rz'.coroot i = Ψ' (Pi.single i 1, 0) := by
      rw [hΨ'1]
      simp [corootMap, Fintype.linearCombination_apply, Pi.single_apply]
    rw [h1, h2]
    simp
  · obtain ⟨⟨v, n⟩, rfl⟩ := Ψ.surjective x
    have h1 := congrFun (hΨ2 v n) i
    have h2 := congrFun (hΨ'2 v n) i
    simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    have e1 : Rz.root i (Ψ (v, n)) = Rz.rootMap (Ψ (v, n)) i := rfl
    have e2 : Rz'.root i (Ψ' (v, n)) = Rz'.rootMap (Ψ' (v, n)) i := rfl
    rw [e1, e2, h1, h2]

/-- Dual vectors to the simple roots exist: vectors `x i` of `h` with `root j (x i) = δ i j`. -/
theorem exists_dual_vector [DecidableEq I] (Rz : Realization C h) :
    ∃ x : I → h, ∀ i j, Rz.root j (x i) = if i = j then 1 else 0 := by
  choose x hx using fun i => Rz.rootMap_surjective (Pi.single i 1)
  refine ⟨x, fun i j => ?_⟩
  have := congrFun (hx i) j
  simpa [rootMap, Pi.single_apply, eq_comm] using this

end General

section Existence

variable {I : Type*} [Fintype I]

/-- **Existence of realizations.**  Every Cartan matrix on a finite index set has a
realization, on the space `ℂ^I × (ker A)*`. -/
theorem nonempty_realization (C : CartanDatum I) :
    Nonempty (Realization C ((I → ℂ) ×
      Module.Dual ℂ (LinearMap.ker (C.cartan.map (Int.cast : ℤ → ℂ)).mulVecLin))) := by
  classical
  set A : Matrix I I ℂ := C.cartan.map (Int.cast : ℤ → ℂ) with hA
  set K := LinearMap.ker A.mulVecLin with hK
  obtain ⟨π, hπ⟩ := K.subtype.exists_leftInverse_of_injective K.ker_subtype
  have hπK : ∀ c (hc : c ∈ K), π c = ⟨c, hc⟩ := fun c hc =>
    LinearMap.congr_fun hπ ⟨c, hc⟩
  refine ⟨{
    root := fun j => LinearMap.coprod ((LinearMap.proj j).comp A.transpose.mulVecLin)
      (Module.Dual.eval ℂ K (π (Pi.single j 1)))
    coroot := fun i => (Pi.single i 1, 0)
    linearIndependent_root := ?_
    linearIndependent_coroot := ?_
    root_coroot := ?_
    rank_add_rank := ?_ }⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    have hcK : c ∈ K := by
      rw [hK, LinearMap.mem_ker]
      ext i
      have := LinearMap.congr_fun hc (Pi.single i 1, 0)
      simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, LinearMap.coprod_apply,
        LinearMap.comp_apply, LinearMap.proj_apply, map_zero, add_zero, smul_eq_mul,
        LinearMap.zero_apply, Matrix.mulVecLin_apply, Matrix.mulVec_single_one] at this
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply]
      rw [← this]
      exact Finset.sum_congr rfl fun j _ => by simp [Matrix.col_apply, mul_comm]
    have hπc : π c = 0 := by
      rw [← Module.forall_dual_apply_eq_zero_iff ℂ]
      intro f
      have := LinearMap.congr_fun hc (0, f)
      simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, LinearMap.coprod_apply,
        map_zero, zero_add, smul_eq_mul, LinearMap.zero_apply, Module.Dual.eval_apply] at this
      have hcsum : c = ∑ j, c j • (Pi.single j (1 : ℂ) : I → ℂ) := by
        ext l
        simp [Finset.sum_apply, Pi.single_apply]
      rw [hcsum, map_sum, map_sum]
      simpa using this
    rw [hπK c hcK] at hπc
    have : c = 0 := congrArg Subtype.val hπc
    intro i
    rw [this]
    rfl
  · rw [Fintype.linearIndependent_iff]
    intro c hc i
    have := congrFun (congrArg Prod.fst hc) i
    simpa [Prod.fst_sum, Finset.sum_apply, Pi.single_apply] using this
  · intro i j
    simp [hA]
  · have hfin : Module.finrank ℂ ((I → ℂ) × Module.Dual ℂ K) + A.rank = 2 * Fintype.card I := by
      have h1 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
      rw [Module.finrank_fintype_fun_eq_card, ← hK] at h1
      have h2 : A.rank = Module.finrank ℂ (LinearMap.range A.mulVecLin) := rfl
      rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Subspace.dual_finrank_eq, h2]
      omega
    rw [← Module.finrank_eq_rank ℂ]
    exact_mod_cast hfin

end Existence

section Examples

/-- The realization of `𝔰𝔩₂`: `h = ℂ`, with simple coroot `1` and simple root `x ↦ 2 x`. -/
noncomputable def sl2 : Realization (CartanDatum.typeA 1) ℂ where
  root := fun _ => (2 : ℂ) • LinearMap.id
  coroot := fun _ => 1
  linearIndependent_root := by
    rw [linearIndependent_unique_iff]
    intro h0
    have := LinearMap.congr_fun h0 1
    simp at this
  linearIndependent_coroot := by
    rw [linearIndependent_unique_iff]
    exact one_ne_zero
  root_coroot := by
    intro i j
    fin_cases i
    fin_cases j
    simp [CartanDatum.typeA, CartanDatum.ofSymm, CartanMatrix.A]
  rank_add_rank := by
    rw [CartanDatum.rank_typeA_one, Module.rank_self]
    norm_num

/-- The realization of affine `A₁⁽¹⁾` on `ℂ³`: the simple coroots are the first two basis
vectors and the simple roots are the linear forms `(2, -2, 1)` and `(-2, 2, 0)`. -/
noncomputable def affineA1 : Realization CartanDatum.affineA1 (Fin 3 → ℂ) where
  root := ![(2 : ℂ) • LinearMap.proj 0 - (2 : ℂ) • LinearMap.proj 1 + LinearMap.proj 2,
    (2 : ℂ) • LinearMap.proj 1 - (2 : ℂ) • LinearMap.proj 0]
  coroot := ![Pi.single 0 1, Pi.single 1 1]
  linearIndependent_root := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h2 := LinearMap.congr_fun hc (Pi.single 2 1)
    have h0 := LinearMap.congr_fun hc (Pi.single 0 1)
    simp [Fin.sum_univ_two] at h2 h0
    intro i
    fin_cases i
    · simpa using h2
    · simp [h2] at h0
      simpa using h0
  linearIndependent_coroot := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    simp [Fin.sum_univ_two] at h0 h1
    intro i
    fin_cases i
    · simpa using h0
    · simpa using h1
  root_coroot := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [CartanDatum.affineA1, CartanDatum.ofSymm]
  rank_add_rank := by
    rw [CartanDatum.rank_affineA1, rank_fin_fun]
    norm_num

/-- In the realization of `𝔰𝔩₂` the simple root takes the value `2` on the simple coroot. -/
theorem sl2_root_coroot : sl2.root 0 (sl2.coroot 0) = 2 := by
  simp [sl2]

/-- The Cartan matrix of `𝔰𝔩₂` has a realization on a line. -/
theorem nonempty_realization_sl2 : Nonempty (Realization (CartanDatum.typeA 1) ℂ) :=
  ⟨sl2⟩

/-- The Cartan matrix of `𝔰𝔩₂` has no realization on a plane: the dimension must be `1`. -/
theorem isEmpty_realization_sl2_plane :
    IsEmpty (Realization (CartanDatum.typeA 1) (Fin 2 → ℂ)) := by
  refine ⟨fun Rz => ?_⟩
  have h := Rz.finrank_add_rank
  rw [CartanDatum.rank_typeA_one] at h
  simp at h

/-- The affine Cartan matrix `A₁⁽¹⁾` has a realization on a three-dimensional space. -/
theorem nonempty_realization_affineA1 :
    Nonempty (Realization CartanDatum.affineA1 (Fin 3 → ℂ)) :=
  ⟨affineA1⟩

/-- The affine Cartan matrix `A₁⁽¹⁾` has no realization on a plane, although a plane has room
for two linearly independent coroots: the dimension must be `2 * 2 - 1 = 3`. -/
theorem isEmpty_realization_affineA1_plane :
    IsEmpty (Realization CartanDatum.affineA1 (Fin 2 → ℂ)) := by
  refine ⟨fun Rz => ?_⟩
  have h := Rz.finrank_add_rank
  rw [CartanDatum.rank_affineA1] at h
  simp at h

/-- Every realization of the affine Cartan matrix `A₁⁽¹⁾` has dimension `3`. -/
theorem finrank_of_affineA1 {h : Type*} [AddCommGroup h] [Module ℂ h]
    (Rz : Realization CartanDatum.affineA1 h) : Module.finrank ℂ h = 3 := by
  have h1 := Rz.finrank_add_rank
  rw [CartanDatum.rank_affineA1] at h1
  simp at h1
  omega

/-- In the affine realization the two simple roots are not opposite, although their
restrictions to the span of the coroots are: the third coordinate separates them. -/
theorem affineA1_root_add_ne_zero : affineA1.root 0 + affineA1.root 1 ≠ 0 := by
  intro h0
  have := LinearMap.congr_fun h0 (Pi.single 2 1)
  simp [affineA1] at this

end Examples

end Realization

end QuantumGroup
