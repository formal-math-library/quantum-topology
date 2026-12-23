/-
Tests for the weight lattice of a realization.
-/
import Mathlib
import Canon.Lemmas.QuantumGroup.CartanDatum
import Canon.Lemmas.QuantumGroup.RealizationStandard
import Canon.Lemmas.QuantumGroup.WeightRootDatum
import Canon.QuantumGroup.WeightLattice
import Canon.QuantumGroup.RootDatum
import Canon.Lemmas.QuantumGroup.RootDatumWeightLattice

/-!
# Tests for `QuantumGroup.Realization.weightLattice`

* The simple roots and the fundamental weights are weights; a multiple `c • ω j` of a
  fundamental weight is a weight exactly when `c` is an integer; the weight lattice is stable
  under the simple reflections.
* Modulo the forms that vanish on all simple coroots, every weight is an integer combination
  of fundamental weights; for a nonsingular Cartan matrix the weight lattice is the free
  abelian group on the fundamental weights.
* Values for `𝔰𝔩₂`, for type `B₂` and for affine `A₁⁽¹⁾`, where the weight lattice contains a
  complex line.
* Integrality on the simple coroots is what the quantum group needs of its torus lattice: the
  weight lattice carries exactly one lattice datum with the simple roots as distinguished
  elements and the pairings `(α_i | γ) = d i * γ (coroot i)`; there `(α_i | α_i) = 2 * d i`, and
  the integer coordinates `γ ↦ (γ (coroot i))_i` map it onto the coordinate weight datum
  `LatticeDatum.weightLattice C`, injectively for a nonsingular Cartan matrix.
-/

namespace QuantumGroup

namespace Realization

open Module

section General

variable {I : Type*} [Fintype I] {C : CartanDatum I} {h : Type*} [AddCommGroup h] [Module ℂ h]

/-- The simple roots are weights: the root lattice lies in the weight lattice. -/
theorem root_mem_weightLattice (Rz : Realization C h) (i : I) :
    Rz.root i ∈ Rz.weightLattice :=
  fun j => ⟨C.cartan j i, Rz.root_coroot j i⟩

/-- Fundamental weights are weights. -/
theorem fundamentalWeight_mem_weightLattice [DecidableEq I] (Rz : Realization C h)
    (ω : I → Module.Dual ℂ h) (hω : ∀ i j, ω j (Rz.coroot i) = if i = j then 1 else 0) (j : I) :
    ω j ∈ Rz.weightLattice := by
  intro i
  by_cases hij : i = j
  · exact ⟨1, by simp [hω, hij]⟩
  · exact ⟨0, by simp [hω, hij]⟩

/-- A complex multiple `c • ω j` of a fundamental weight is a weight exactly when `c` is an
integer. -/
theorem smul_fundamentalWeight_mem_weightLattice_iff [DecidableEq I] (Rz : Realization C h)
    (ω : I → Module.Dual ℂ h) (hω : ∀ i j, ω j (Rz.coroot i) = if i = j then 1 else 0) (j : I)
    (c : ℂ) : c • ω j ∈ Rz.weightLattice ↔ ∃ n : ℤ, c = n := by
  constructor
  · intro hc
    obtain ⟨n, hn⟩ := hc j
    exact ⟨n, by simpa [hω] using hn⟩
  · rintro ⟨n, rfl⟩
    have := Rz.weightLattice.zsmul_mem (Rz.fundamentalWeight_mem_weightLattice ω hω j) n
    rwa [← Int.cast_smul_eq_zsmul ℂ] at this

/-- The weight lattice is stable under the simple reflections
`γ ↦ γ - γ (coroot i) • root i`. -/
theorem reflection_mem_weightLattice (Rz : Realization C h) (i : I) {γ : Module.Dual ℂ h}
    (hγ : γ ∈ Rz.weightLattice) : γ - γ (Rz.coroot i) • Rz.root i ∈ Rz.weightLattice := by
  obtain ⟨n, hn⟩ := hγ i
  rw [hn, Int.cast_smul_eq_zsmul ℂ]
  exact Rz.weightLattice.sub_mem hγ (Rz.weightLattice.zsmul_mem (Rz.root_mem_weightLattice i) n)

/-- Every weight differs from an integer combination of fundamental weights by a form that
vanishes on all simple coroots. -/
theorem exists_sub_sum_fundamentalWeight_apply_coroot [DecidableEq I] (Rz : Realization C h)
    (ω : I → Module.Dual ℂ h) (hω : ∀ i j, ω j (Rz.coroot i) = if i = j then 1 else 0)
    {γ : Module.Dual ℂ h} (hγ : γ ∈ Rz.weightLattice) :
    ∃ n : I → ℤ, ∀ i, (γ - ∑ j, n j • ω j) (Rz.coroot i) = 0 := by
  choose n hn using hγ
  refine ⟨n, fun i => ?_⟩
  simp [LinearMap.sub_apply, LinearMap.coe_sum, Finset.sum_apply, hω, hn]

/-- For a nonsingular Cartan matrix the simple coroots span `h`, so a linear form that
vanishes on all of them is zero. -/
theorem eq_zero_of_apply_coroot_eq_zero [DecidableEq I] (Rz : Realization C h)
    (hdet : (C.cartan.map (Int.cast : ℤ → ℂ)).det ≠ 0) {γ : Module.Dual ℂ h}
    (hγ : ∀ i, γ (Rz.coroot i) = 0) : γ = 0 := by
  have hfd : FiniteDimensional ℂ h := by
    have h1 : Module.rank ℂ h ≤ ((2 * Fintype.card I : ℕ) : Cardinal) := by
      rw [← Rz.rank_add_rank]
      exact le_self_add
    exact Module.rank_lt_aleph0_iff.mp (lt_of_le_of_lt h1 Cardinal.natCast_lt_aleph0)
  have hdim : Module.finrank ℂ h = Fintype.card I := by
    have h1 := Rz.rank_add_rank
    rw [← Module.finrank_eq_rank ℂ h, Matrix.rank_of_det_ne_zero hdet] at h1
    have h2 : Module.finrank ℂ h + Fintype.card I = 2 * Fintype.card I := by exact_mod_cast h1
    omega
  have hspan : Submodule.span ℂ (Set.range Rz.coroot) = ⊤ :=
    Rz.linearIndependent_coroot.span_eq_top_of_card_eq_finrank' hdim.symm
  apply LinearMap.ext_on_range hspan
  intro i
  simpa using hγ i

/-- For a nonsingular Cartan matrix (finite type) the weight lattice is the group of integer
combinations of the fundamental weights. -/
theorem mem_weightLattice_iff_of_det_ne_zero [DecidableEq I] (Rz : Realization C h)
    (hdet : (C.cartan.map (Int.cast : ℤ → ℂ)).det ≠ 0) (ω : I → Module.Dual ℂ h)
    (hω : ∀ i j, ω j (Rz.coroot i) = if i = j then 1 else 0) (γ : Module.Dual ℂ h) :
    γ ∈ Rz.weightLattice ↔ ∃ n : I → ℤ, γ = ∑ j, n j • ω j := by
  constructor
  · intro hγ
    obtain ⟨n, hn⟩ := Rz.exists_sub_sum_fundamentalWeight_apply_coroot ω hω hγ
    exact ⟨n, sub_eq_zero.mp (Rz.eq_zero_of_apply_coroot_eq_zero hdet hn)⟩
  · rintro ⟨n, rfl⟩
    exact Rz.weightLattice.sum_mem fun j _ =>
      Rz.weightLattice.zsmul_mem (Rz.fundamentalWeight_mem_weightLattice ω hω j) (n j)

end General

section LatticeDatum

variable {I : Type*} [Fintype I] {C : CartanDatum I} {h : Type*} [AddCommGroup h] [Module ℂ h]

/-- The weight lattice carries exactly one lattice datum whose distinguished elements are the
simple roots and whose pairings are `γ ↦ d i * γ (coroot i)`: these are integers because a
weight has integer values on the simple coroots. -/
theorem existsUnique_rootDatum (Rz : Realization C h) :
    ∃! R : RootDatum C Rz.weightLattice,
      (∀ i, (R.root i : Module.Dual ℂ h) = Rz.root i) ∧
      ∀ i (γ : Rz.weightLattice),
        ((R.pairing i γ : ℤ) : ℂ) = (C.d i : ℂ) * γ.1 (Rz.coroot i) :=
  ⟨Rz.rootDatum, ⟨Rz.coe_rootDatum_root, Rz.rootDatum_pairing_cast⟩,
    fun R hR => Rz.eq_rootDatum R hR.1 hR.2⟩

/-- `(α_i | α_i) = 2 * d i`. -/
theorem rootDatum_pairing_root_self (Rz : Realization C h) (i : I) :
    RootDatum.pairing Rz.rootDatum i (RootDatum.root Rz.rootDatum i) = 2 * (C.d i : ℤ) := by
  rw [Rz.rootDatum.pairing_root, C.cartan_diag, mul_comm]

/-- The pairing is symmetric on the simple roots: `(α_i | α_j) = (α_j | α_i)`. -/
theorem rootDatum_pairing_root_symm (Rz : Realization C h) (i j : I) :
    RootDatum.pairing Rz.rootDatum i (RootDatum.root Rz.rootDatum j) =
      RootDatum.pairing Rz.rootDatum j (RootDatum.root Rz.rootDatum i) := by
  rw [Rz.rootDatum.pairing_root, Rz.rootDatum.pairing_root]
  exact C.symm j i

/-- The pairing with the `i`-th simple root of a fundamental weight `ω j` is `d i` for
`i = j` and `0` otherwise. -/
theorem rootDatum_pairing_fundamentalWeight [DecidableEq I] (Rz : Realization C h)
    (ω : I → Rz.weightLattice)
    (hω : ∀ i j, (ω j).1 (Rz.coroot i) = if i = j then 1 else 0) (i j : I) :
    RootDatum.pairing Rz.rootDatum i (ω j) = if i = j then (C.d i : ℤ) else 0 := by
  apply Int.cast_injective (α := ℂ)
  rw [rootDatum_pairing_cast, hω]
  split_ifs <;> simp

/-- The simple reflection `s_i γ = γ - γ (coroot i) • α_i` negates the pairing with `α_i`. -/
theorem rootDatum_pairing_reflection (Rz : Realization C h) (i : I) (γ : Rz.weightLattice) :
    RootDatum.pairing Rz.rootDatum i (γ - Rz.corootValue i γ • RootDatum.root Rz.rootDatum i) =
      -RootDatum.pairing Rz.rootDatum i γ := by
  rw [map_sub, map_zsmul, rootDatum_pairing_root_self]
  have h1 : Rz.rootDatum.pairing i γ = (C.d i : ℤ) * Rz.corootValue i γ := by
    simp [rootDatum]
  rw [h1, smul_eq_mul]
  ring

/-- The integer coordinates `γ ↦ (γ (coroot j))_j` carry the simple roots in the weight lattice
to the simple roots of the coordinate weight datum `LatticeDatum.weightLattice C`. -/
theorem corootValue_root (Rz : Realization C h) (i : I) :
    (fun j => Rz.corootValue j (RootDatum.root Rz.rootDatum i)) =
      RootDatum.root (RootDatum.weightLattice C) i := by
  funext j
  apply Int.cast_injective (α := ℂ)
  rw [corootValue_cast, coe_rootDatum_root, Rz.root_coroot]
  rfl

/-- The integer coordinates are compatible with the pairings on the weight lattice and on the
coordinate weight datum `LatticeDatum.weightLattice C`. -/
theorem weightLattice_pairing_corootValue (Rz : Realization C h) (i : I)
    (γ : Rz.weightLattice) :
    RootDatum.pairing (RootDatum.weightLattice C) i (fun j => Rz.corootValue j γ) =
      RootDatum.pairing Rz.rootDatum i γ := by
  rw [LatticeDatum.weightLattice_pairing]
  simp [rootDatum]

/-- Every integer vector is the coordinate vector of a weight. -/
theorem exists_corootValue_eq (Rz : Realization C h) (n : I → ℤ) :
    ∃ γ : Rz.weightLattice, ∀ i, Rz.corootValue i γ = n i := by
  classical
  have hinj := linearIndependent_iff_injective_finsuppLinearCombination.mp
    Rz.linearIndependent_coroot
  obtain ⟨g, hg⟩ := (Finsupp.linearCombination ℂ Rz.coroot).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hinj)
  have hgc : ∀ i, g (Rz.coroot i) = Finsupp.single i 1 := by
    intro i
    have := LinearMap.congr_fun hg (Finsupp.single i 1)
    simpa using this
  let γ : Module.Dual ℂ h := ∑ j, (n j : ℂ) • (Finsupp.lapply j).comp g
  have hγ : ∀ i, γ (Rz.coroot i) = n i := by
    intro i
    simp [γ, LinearMap.coe_sum, Finset.sum_apply, hgc, Finsupp.single_apply]
  refine ⟨⟨γ, fun i => ⟨n i, hγ i⟩⟩, fun i => ?_⟩
  apply Int.cast_injective (α := ℂ)
  rw [corootValue_cast]
  exact hγ i

/-- For a nonsingular Cartan matrix (finite type) a weight is determined by its integer
coordinates, so the weight lattice is then isomorphic to the coordinate weight datum. -/
theorem eq_of_corootValue_eq [DecidableEq I] (Rz : Realization C h)
    (hdet : (C.cartan.map (Int.cast : ℤ → ℂ)).det ≠ 0) {γ δ : Rz.weightLattice}
    (hγδ : ∀ i, Rz.corootValue i γ = Rz.corootValue i δ) : γ = δ := by
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply Rz.eq_zero_of_apply_coroot_eq_zero hdet
  intro i
  rw [LinearMap.sub_apply, ← corootValue_cast, ← corootValue_cast, hγδ i, sub_self]

end LatticeDatum

section Examples

/-- The coordinate forms are fundamental weights of the standard realization of a nonsingular
Cartan matrix. -/
theorem proj_apply_coroot_ofDetNeZero {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)
    (hdet : (C.cartan.map (Int.cast : ℤ → ℂ)).det ≠ 0) (i j : I) :
    (LinearMap.proj j : Module.Dual ℂ (I → ℂ)) ((ofDetNeZero C hdet).coroot i) =
      if i = j then 1 else 0 := by
  simp [Pi.single_apply, eq_comm]

/-- For `𝔰𝔩₂` the simple root is twice the fundamental weight. -/
theorem root_sl2 :
    (ofDetNeZero (CartanDatum.typeA 1) det_typeA_one_ne_zero).root 0 =
      (2 : ℂ) • (LinearMap.proj 0 : Module.Dual ℂ (Fin 1 → ℂ)) := by
  refine LinearMap.ext fun x => ?_
  rw [ofDetNeZero_root_apply]
  simp [CartanDatum.typeA, CartanDatum.ofSymm, CartanMatrix.A]

/-- For `𝔰𝔩₂` half the simple root is a weight (the fundamental weight). -/
theorem half_root_mem_weightLattice_sl2 :
    (1 / 2 : ℂ) • (ofDetNeZero (CartanDatum.typeA 1) det_typeA_one_ne_zero).root 0 ∈
      (ofDetNeZero (CartanDatum.typeA 1) det_typeA_one_ne_zero).weightLattice := by
  rw [root_sl2, smul_smul]
  norm_num
  exact fundamentalWeight_mem_weightLattice _ _
    (proj_apply_coroot_ofDetNeZero _ det_typeA_one_ne_zero) 0

/-- For `𝔰𝔩₂` a quarter of the simple root is not a weight. -/
theorem quarter_root_not_mem_weightLattice_sl2 :
    (1 / 4 : ℂ) • (ofDetNeZero (CartanDatum.typeA 1) det_typeA_one_ne_zero).root 0 ∉
      (ofDetNeZero (CartanDatum.typeA 1) det_typeA_one_ne_zero).weightLattice := by
  rw [root_sl2, smul_smul, smul_fundamentalWeight_mem_weightLattice_iff _ _
    (proj_apply_coroot_ofDetNeZero _ det_typeA_one_ne_zero) 0]
  rintro ⟨n, hn⟩
  have h2 : ((2 * n : ℤ) : ℂ) = 1 := by
    push_cast
    rw [← hn]
    norm_num
  have h3 : 2 * n = 1 := by exact_mod_cast h2
  omega

/-- For `𝔰𝔩₂` the weight lattice is infinite cyclic, generated by the fundamental weight. -/
theorem weightLattice_sl2 :
    (ofDetNeZero (CartanDatum.typeA 1) det_typeA_one_ne_zero).weightLattice =
      AddSubgroup.zmultiples (LinearMap.proj 0 : Module.Dual ℂ (Fin 1 → ℂ)) := by
  ext γ
  rw [mem_weightLattice_iff_of_det_ne_zero _ det_typeA_one_ne_zero _
    (proj_apply_coroot_ofDetNeZero _ det_typeA_one_ne_zero), AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨n 0, by simp⟩
  · rintro ⟨k, rfl⟩
    exact ⟨fun _ => k, by simp⟩

/-- In type `B₂`, where the second symmetrizer is `2`, half the second fundamental weight is
not a weight, although its pairing `d i * γ (coroot i)` with every simple root is an
integer. -/
theorem half_fundamentalWeight_not_mem_weightLattice_typeB2 :
    (1 / 2 : ℂ) • (LinearMap.proj 1 : Module.Dual ℂ (Fin 2 → ℂ)) ∉
      (ofDetNeZero CartanDatum.typeB2 det_typeB2_ne_zero).weightLattice := by
  rw [smul_fundamentalWeight_mem_weightLattice_iff _ _
    (proj_apply_coroot_ofDetNeZero _ det_typeB2_ne_zero) 1]
  rintro ⟨n, hn⟩
  have h2 : ((2 * n : ℤ) : ℂ) = 1 := by
    push_cast
    rw [← hn]
    norm_num
  have h3 : 2 * n = 1 := by exact_mod_cast h2
  omega

/-- In affine type `A₁⁽¹⁾` the weight lattice contains a complex line: every multiple of the
third coordinate form, which vanishes on both simple coroots, is a weight. -/
theorem smul_proj_mem_weightLattice_affineSpace (c : ℂ) :
    c • (LinearMap.proj 2 : Module.Dual ℂ (Fin 3 → ℂ)) ∈ affineSpace.weightLattice := by
  intro i
  refine ⟨0, ?_⟩
  fin_cases i <;> simp [affineSpace]

/-- For `𝔰𝔩₂` the pairing of the simple root with the fundamental weight is `1` and with itself
is `2`. -/
theorem rootDatum_pairing_sl2
    (ω : (ofDetNeZero (CartanDatum.typeA 1) det_typeA_one_ne_zero).weightLattice)
    (hω : ω.1 = LinearMap.proj 0) :
    RootDatum.pairing (ofDetNeZero (CartanDatum.typeA 1) det_typeA_one_ne_zero).rootDatum 0 ω =
      1 ∧
    RootDatum.pairing (ofDetNeZero (CartanDatum.typeA 1) det_typeA_one_ne_zero).rootDatum 0
      (RootDatum.root (ofDetNeZero (CartanDatum.typeA 1) det_typeA_one_ne_zero).rootDatum 0) =
        2 := by
  constructor
  · apply Int.cast_injective (α := ℂ)
    rw [rootDatum_pairing_cast, ofDetNeZero_coroot, hω]
    simp [CartanDatum.typeA, CartanDatum.ofSymm]
  · rw [rootDatum_pairing_root_self]
    simp [CartanDatum.typeA, CartanDatum.ofSymm]

/-- In type `B₂` the pairing of the long simple root with its fundamental weight is the
symmetrizer `2`, not `1`, and the two simple roots pair to `-2` in either order. -/
theorem rootDatum_pairing_typeB2
    (ω : (ofDetNeZero CartanDatum.typeB2 det_typeB2_ne_zero).weightLattice)
    (hω : ω.1 = LinearMap.proj 1) :
    RootDatum.pairing (ofDetNeZero CartanDatum.typeB2 det_typeB2_ne_zero).rootDatum 1 ω = 2 ∧
    RootDatum.pairing (ofDetNeZero CartanDatum.typeB2 det_typeB2_ne_zero).rootDatum 0
      (RootDatum.root (ofDetNeZero CartanDatum.typeB2 det_typeB2_ne_zero).rootDatum 1) = -2 ∧
    RootDatum.pairing (ofDetNeZero CartanDatum.typeB2 det_typeB2_ne_zero).rootDatum 1
      (RootDatum.root (ofDetNeZero CartanDatum.typeB2 det_typeB2_ne_zero).rootDatum 0) = -2 := by
  refine ⟨?_, ?_, ?_⟩
  · apply Int.cast_injective (α := ℂ)
    rw [rootDatum_pairing_cast, ofDetNeZero_coroot, hω]
    simp [CartanDatum.typeB2]
  · rw [LatticeDatum.pairing_root]
    simp [CartanDatum.typeB2, CartanMatrix.B]
  · rw [LatticeDatum.pairing_root]
    simp [CartanDatum.typeB2, CartanMatrix.B]

end Examples

end Realization

end QuantumGroup
