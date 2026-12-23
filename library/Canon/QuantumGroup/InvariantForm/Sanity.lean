/-
Tests for invariant bilinear forms of a realization.
-/
import Mathlib
import Canon.Lemmas.QuantumGroup.RealizationStandard
import Canon.Lemmas.QuantumGroup.WeightRootDatum
import Canon.Lemmas.QuantumInvariant.WeightForm
import Canon.QuantumGroup.Realization.Sanity
import Canon.QuantumGroup.InvariantForm
import Canon.QuantumGroup.RootDatum

/-!
# Tests for `QuantumGroup.Realization.InvariantForm`

* Values: `(γ | α_i) = d i * γ (coroot i)`, `(α_i | α_j) = d i * a i j`, `(α_i | α_i) = 2 * d i`;
  the simple reflection is the orthogonal reflection in `α_i`.
* The pairings with the simple roots are the same for all invariant forms, so whatever is
  built from them does not depend on the form.
* A symmetric bilinear form with `(α_i | γ) = d i * γ (coroot i)` is automatically invariant
  under the simple reflections and nondegenerate (`InvariantForm.ofSymm`).
* Every realization has an invariant form (`nonempty_invariantForm`); for a nonsingular Cartan
  matrix it is unique, and for affine `A₁⁽¹⁾` it is not.
* On the weight lattice the pairings `(α_i | γ)` are integers, and they make it a lattice
  datum in exactly one way, the same for all invariant forms.
* Links with the forms of a Cartan datum in coordinates: the pairing `CartanDatum.form` of the
  root lattice with the weight lattice, and, in the standard realization of a nonsingular
  Cartan matrix, the rational form `CartanDatum.weightForm` on weights.
* Examples: the form of `𝔰𝔩₂`; in type `A₂` the square lengths and pairings of the simple roots
  and of the fundamental weights; in type `B₂ = C₂` the orthonormal elements `e₁`, `e₂` with
  simple roots `e₁ - e₂` and `2 e₂`.  Non-examples: the zero form, twice an invariant form.
-/

namespace QuantumGroup

namespace Realization

namespace InvariantFormSanity

open Module

section General

variable {I : Type*} [Fintype I] {C : CartanDatum I} {h : Type*} [AddCommGroup h] [Module ℂ h]

/-- The pairing with a simple root on the right: `(γ | α_i) = d i * γ (coroot i)`. -/
theorem form_root_right {Rz : Realization C h} (B : Rz.InvariantForm) (i : I)
    (γ : Module.Dual ℂ h) : B.form γ (Rz.root i) = (C.d i : ℂ) * γ (Rz.coroot i) := by
  rw [B.isSymm.eq, B.form_root]

/-- On the simple roots the form is the symmetrized Cartan matrix:
`(α_i | α_j) = d i * a i j`. -/
theorem form_root_root {Rz : Realization C h} (B : Rz.InvariantForm) (i j : I) :
    B.form (Rz.root i) (Rz.root j) = (C.d i : ℂ) * (C.cartan i j : ℂ) := by
  rw [B.form_root, Rz.root_coroot]

/-- On the simple roots the form is the pairing `i · j` of the Cartan datum. -/
theorem form_root_root_eq_pairing {Rz : Realization C h} (B : Rz.InvariantForm) (i j : I) :
    B.form (Rz.root i) (Rz.root j) = (C.pairing i j : ℂ) := by
  rw [form_root_root, CartanDatum.pairing]
  push_cast
  rfl

/-- `(α_i | α_i) = 2 * d i`. -/
theorem form_root_self {Rz : Realization C h} (B : Rz.InvariantForm) (i : I) :
    B.form (Rz.root i) (Rz.root i) = 2 * (C.d i : ℂ) := by
  rw [form_root_root, C.cartan_diag]
  push_cast
  ring

/-- A simple root is not isotropic. -/
theorem form_root_self_ne_zero {Rz : Realization C h} (B : Rz.InvariantForm) (i : I) :
    B.form (Rz.root i) (Rz.root i) ≠ 0 := by
  rw [form_root_self]
  have := C.d_pos i
  have h2 : (C.d i : ℂ) ≠ 0 := by exact_mod_cast this.ne'
  exact mul_ne_zero two_ne_zero h2

/-- The simple reflection is the orthogonal reflection in the simple root:
`γ - γ (coroot i) • α_i = γ - (2 * (α_i | γ) / (α_i | α_i)) • α_i`. -/
theorem reflection_eq {Rz : Realization C h} (B : Rz.InvariantForm) (i : I)
    (γ : Module.Dual ℂ h) :
    γ - γ (Rz.coroot i) • Rz.root i =
      γ - (2 * B.form (Rz.root i) γ / B.form (Rz.root i) (Rz.root i)) • Rz.root i := by
  have h2 : (C.d i : ℂ) ≠ 0 := by exact_mod_cast (C.d_pos i).ne'
  rw [form_root_self, B.form_root]
  congr 2
  field_simp

/-- The pairings with the simple roots do not depend on the invariant form. -/
theorem form_root_eq {Rz : Realization C h} (B B' : Rz.InvariantForm) (i : I)
    (γ : Module.Dual ℂ h) : B.form (Rz.root i) γ = B'.form (Rz.root i) γ := by
  rw [B.form_root, B'.form_root]

/-- The form is not zero, when there is a simple root at all. -/
theorem form_ne_zero [Nonempty I] {Rz : Realization C h} (B : Rz.InvariantForm) :
    B.form ≠ 0 := by
  intro h0
  obtain ⟨i⟩ := ‹Nonempty I›
  apply form_root_self_ne_zero B i
  rw [h0]
  rfl

/-- Twice an invariant form is not the form of an invariant form: the normalisation
`(α_i | α_i) = 2 * d i` is part of the notion. -/
theorem form_ne_two_smul [Nonempty I] {Rz : Realization C h} (B B' : Rz.InvariantForm) :
    B'.form ≠ (2 : ℂ) • B.form := by
  intro h0
  obtain ⟨i⟩ := ‹Nonempty I›
  have h1 := form_root_self B' i
  rw [h0, LinearMap.smul_apply, LinearMap.smul_apply, form_root_self B i] at h1
  have h2 : (C.d i : ℂ) ≠ 0 := by exact_mod_cast (C.d_pos i).ne'
  apply h2
  have h3 : (2 : ℂ) * (2 * (C.d i : ℂ)) = 2 * (C.d i : ℂ) := by simpa using h1
  linear_combination (1 / 2 : ℂ) * h3

end General

section Redundancy

variable {I : Type*} [Fintype I] {C : CartanDatum I} {h : Type*} [AddCommGroup h] [Module ℂ h]

/-- A linear form that vanishes on all simple coroots is a combination of the simple roots.
This is where the dimension of a realization enters. -/
theorem exists_eq_sum_root_of_apply_coroot_eq_zero (Rz : Realization C h)
    {γ : Module.Dual ℂ h} (hγ : ∀ i, γ (Rz.coroot i) = 0) :
    ∃ c : I → ℂ, γ = ∑ j, c j • Rz.root j := by
  classical
  obtain ⟨N, hN⟩ := Submodule.exists_isCompl
    (LinearMap.range (C.cartan.map (Int.cast : ℤ → ℂ)).transpose.mulVecLin)
  obtain ⟨Ψ, hΨ1, hΨ2⟩ := Rz.exists_linearEquiv_prod N hN
  let P : (I → ℂ) →ₗ[ℂ] N := N.projectionOnto _ hN.symm
  let φ : (I → ℂ) →ₗ[ℂ] ℂ := γ ∘ₗ Ψ.toLinearMap ∘ₗ LinearMap.inr ℂ (I → ℂ) N ∘ₗ P
  have hφ : ∀ w : I → ℂ, φ w = ∑ j, w j * φ (Pi.single j 1) := by
    intro w
    have hw : w = ∑ j, w j • (Pi.single j (1 : ℂ) : I → ℂ) := by
      ext l
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hw]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
  refine ⟨fun j => φ (Pi.single j 1), ?_⟩
  apply LinearMap.ext
  intro x
  obtain ⟨⟨v, n⟩, rfl⟩ := Ψ.surjective x
  have hroot : ∀ j, Rz.root j (Ψ (v, n)) =
      ((C.cartan.map (Int.cast : ℤ → ℂ)).transpose.mulVecLin v + n) j := by
    intro j
    exact congrFun (hΨ2 v n) j
  have hP : P ((C.cartan.map (Int.cast : ℤ → ℂ)).transpose.mulVecLin v + n) = n := by
    rw [map_add]
    have h1 : P ((C.cartan.map (Int.cast : ℤ → ℂ)).transpose.mulVecLin v) = 0 :=
      Submodule.projectionOnto_apply_right hN.symm
        ⟨_, LinearMap.mem_range_self _ v⟩
    have h2 : P (n : I → ℂ) = n := Submodule.projectionOnto_apply_left hN.symm n
    rw [h1, h2, zero_add]
  have hsplit : γ (Ψ (v, n)) = γ (Ψ ((0 : I → ℂ), n)) := by
    have h1 : ((v, n) : (I → ℂ) × N) = (v, 0) + (0, n) := by simp
    rw [h1, map_add, map_add, hΨ1]
    have h2 : γ (Rz.corootMap v) = 0 := by
      simp [corootMap, Fintype.linearCombination_apply, map_sum, hγ]
    rw [h2, zero_add]
  rw [hsplit]
  simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  have h3 : ∑ j, φ (Pi.single j 1) * Rz.root j (Ψ (v, n)) =
      φ ((C.cartan.map (Int.cast : ℤ → ℂ)).transpose.mulVecLin v + n) := by
    rw [hφ ((C.cartan.map (Int.cast : ℤ → ℂ)).transpose.mulVecLin v + n)]
    exact Finset.sum_congr rfl fun j _ => by rw [hroot j, mul_comm]
  rw [h3]
  simp only [φ, LinearMap.comp_apply, hP]
  rfl

/-- A symmetric bilinear form with `(α_i | γ) = d i * γ (coroot i)` is invariant under the
simple reflections: that clause of the notion follows from the others. -/
theorem form_reflection_of_symm (Rz : Realization C h)
    (f : LinearMap.BilinForm ℂ (Module.Dual ℂ h)) (hsymm : f.IsSymm)
    (hroot : ∀ i γ, f (Rz.root i) γ = (C.d i : ℂ) * γ (Rz.coroot i)) (i : I)
    (γ δ : Module.Dual ℂ h) :
    f (γ - γ (Rz.coroot i) • Rz.root i) (δ - δ (Rz.coroot i) • Rz.root i) = f γ δ := by
  have h1 : f γ (Rz.root i) = (C.d i : ℂ) * γ (Rz.coroot i) := by rw [hsymm.eq, hroot]
  have h2 : Rz.root i (Rz.coroot i) = 2 := Rz.root_apply_coroot_self i
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hroot,
    h1, h2]
  ring

/-- A symmetric bilinear form with `(α_i | γ) = d i * γ (coroot i)` is nondegenerate: that
clause of the notion follows from the others, by the dimension of a realization. -/
theorem nondegenerate_of_symm (Rz : Realization C h)
    (f : LinearMap.BilinForm ℂ (Module.Dual ℂ h)) (hsymm : f.IsSymm)
    (hroot : ∀ i γ, f (Rz.root i) γ = (C.d i : ℂ) * γ (Rz.coroot i)) : f.Nondegenerate := by
  have hfd := Rz.finiteDimensional
  rw [LinearMap.BilinForm.Nondegenerate, hsymm.isRefl.nondegenerate_iff_separatingLeft]
  intro γ hγ
  have hd : ∀ i, (C.d i : ℂ) ≠ 0 := fun i => by exact_mod_cast (C.d_pos i).ne'
  have hγ0 : ∀ i, γ (Rz.coroot i) = 0 := by
    intro i
    have h1 := hγ (Rz.root i)
    rw [hsymm.eq, hroot] at h1
    exact (mul_eq_zero.mp h1).resolve_left (hd i)
  obtain ⟨c, rfl⟩ := exists_eq_sum_root_of_apply_coroot_eq_zero Rz hγ0
  have hzero : ∑ j, (c j * (C.d j : ℂ)) • Rz.coroot j = 0 := by
    rw [← Module.forall_dual_apply_eq_zero_iff ℂ]
    intro δ
    have h1 := hγ δ
    rw [map_sum, LinearMap.sum_apply] at h1
    rw [map_sum, ← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, map_smul, LinearMap.smul_apply, hroot, smul_eq_mul, smul_eq_mul]
    ring
  have hc := Fintype.linearIndependent_iff.mp Rz.linearIndependent_coroot _ hzero
  have hc0 : ∀ j, c j = 0 := fun j => (mul_eq_zero.mp (hc j)).resolve_right (hd j)
  simp [hc0]

/-- The invariant form with a given symmetric bilinear form `f` such that
`f (α_i) γ = d i * γ (coroot i)`. -/
noncomputable def ofSymm (Rz : Realization C h) (f : LinearMap.BilinForm ℂ (Module.Dual ℂ h))
    (hsymm : f.IsSymm) (hroot : ∀ i γ, f (Rz.root i) γ = (C.d i : ℂ) * γ (Rz.coroot i)) :
    Rz.InvariantForm where
  form := f
  isSymm := hsymm
  nondegenerate := nondegenerate_of_symm Rz f hsymm hroot
  form_reflection := form_reflection_of_symm Rz f hsymm hroot
  form_root := hroot

end Redundancy

section Existence

variable {I : Type*} [Fintype I] {C : CartanDatum I} {h : Type*} [AddCommGroup h] [Module ℂ h]

/-- **Existence of invariant forms** (Kac, Infinite dimensional Lie algebras, Theorem 2.2).
Every realization has an invariant form.  With coordinates `g` on the dual of `h` such that
`g (α_j)` is the `j`-th coordinate vector, one such form is
`(γ | δ) = ∑ i, d i * (g γ i * δ (coroot i) + γ (coroot i) * g δ i)
  - ∑ i j, d i * a i j * g γ i * g δ j`. -/
theorem nonempty_invariantForm (Rz : Realization C h) : Nonempty Rz.InvariantForm := by
  classical
  have hinj : LinearMap.ker (Fintype.linearCombination ℂ Rz.root) = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro v w hvw
    have h0 : ∑ j, (v - w) j • Rz.root j = 0 := by
      have h1 : Fintype.linearCombination ℂ Rz.root (v - w) = 0 := by rw [map_sub, hvw, sub_self]
      simpa [Fintype.linearCombination_apply] using h1
    have := Fintype.linearIndependent_iff.mp Rz.linearIndependent_root (v - w) h0
    ext i
    exact sub_eq_zero.mp (this i)
  obtain ⟨g, hg⟩ := (Fintype.linearCombination ℂ Rz.root).exists_leftInverse_of_injective hinj
  have hgr : ∀ j, g (Rz.root j) = Pi.single j 1 := by
    intro j
    have h1 := LinearMap.congr_fun hg (Pi.single j 1)
    simpa [Fintype.linearCombination_apply, Pi.single_apply] using h1
  let G : I → Module.Dual ℂ (Module.Dual ℂ h) := fun i => LinearMap.proj i ∘ₗ g
  let E : I → Module.Dual ℂ (Module.Dual ℂ h) := fun i => Module.Dual.eval ℂ h (Rz.coroot i)
  let f : LinearMap.BilinForm ℂ (Module.Dual ℂ h) :=
    ∑ i, (C.d i : ℂ) • (LinearMap.BilinForm.linMulLin (G i) (E i) +
        LinearMap.BilinForm.linMulLin (E i) (G i)) -
      ∑ i, ∑ j, ((C.d i : ℂ) * (C.cartan i j : ℂ)) • LinearMap.BilinForm.linMulLin (G i) (G j)
  have hf : ∀ γ δ : Module.Dual ℂ h, f γ δ =
      ∑ i, (C.d i : ℂ) * (g γ i * δ (Rz.coroot i) + γ (Rz.coroot i) * g δ i) -
        ∑ i, ∑ j, (C.d i : ℂ) * (C.cartan i j : ℂ) * (g γ i * g δ j) := by
    intro γ δ
    simp only [f, G, E, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.add_apply, LinearMap.BilinForm.linMulLin_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, Module.Dual.eval_apply, smul_eq_mul]
  have hsymm : ∀ i j : I, (C.d j : ℂ) * (C.cartan j i : ℂ) = (C.d i : ℂ) * (C.cartan i j : ℂ) :=
    fun i j => by exact_mod_cast C.symm j i
  refine ⟨ofSymm Rz f ⟨fun γ δ => ?_⟩ fun k γ => ?_⟩
  · rw [hf, hf]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hsymm i j]
      ring
  · rw [hf, hgr]
    have h1 : ∑ i, (C.d i : ℂ) * ((Pi.single k (1 : ℂ) : I → ℂ) i * γ (Rz.coroot i) +
        Rz.root k (Rz.coroot i) * g γ i) =
        (C.d k : ℂ) * γ (Rz.coroot k) + ∑ i, (C.d i : ℂ) * (C.cartan i k : ℂ) * g γ i := by
      simp only [mul_add, Finset.sum_add_distrib, Rz.root_coroot]
      congr 1
      · simp [Pi.single_apply]
      · exact Finset.sum_congr rfl fun i _ => by ring
    have h2 : ∑ i, ∑ j, (C.d i : ℂ) * (C.cartan i j : ℂ) *
        ((Pi.single k (1 : ℂ) : I → ℂ) i * g γ j) =
        ∑ j, (C.d k : ℂ) * (C.cartan k j : ℂ) * g γ j := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hik
        simp [hik]
      · intro hk
        exact absurd (Finset.mem_univ k) hk
    rw [h1, h2]
    have h3 : ∑ i, (C.d i : ℂ) * (C.cartan i k : ℂ) * g γ i =
        ∑ j, (C.d k : ℂ) * (C.cartan k j : ℂ) * g γ j :=
      Finset.sum_congr rfl fun i _ => by rw [hsymm k i]
    rw [h3]
    ring

end Existence

section Uniqueness

variable {I : Type*} [Fintype I] {C : CartanDatum I} {h : Type*} [AddCommGroup h] [Module ℂ h]

/-- For a nonsingular Cartan matrix (finite type) the simple roots span the dual of `h`, so
the invariant form is unique. -/
theorem form_eq_of_det_ne_zero [DecidableEq I] {Rz : Realization C h}
    (hdet : (C.cartan.map (Int.cast : ℤ → ℂ)).det ≠ 0) (B B' : Rz.InvariantForm) :
    B.form = B'.form := by
  have hfd := Rz.finiteDimensional
  have hdim : Fintype.card I = Module.finrank ℂ (Module.Dual ℂ h) := by
    rw [Subspace.dual_finrank_eq, Rz.finrank_eq_card_of_det_ne_zero hdet]
  have hspan : Submodule.span ℂ (Set.range Rz.root) = ⊤ :=
    Rz.linearIndependent_root.span_eq_top_of_card_eq_finrank' hdim
  apply LinearMap.ext_on_range hspan
  intro i
  apply LinearMap.ext
  intro γ
  exact form_root_eq B B' i γ

end Uniqueness

section LatticeDatum

variable {I : Type*} [Fintype I] {C : CartanDatum I} {h : Type*} [AddCommGroup h] [Module ℂ h]

/-- On the weight lattice the pairings `(α_i | γ)` are integers. -/
theorem exists_int_eq_form_root {Rz : Realization C h} (B : Rz.InvariantForm) (i : I)
    (γ : Rz.weightLattice) : ∃ n : ℤ, B.form (Rz.root i) γ.1 = n := by
  obtain ⟨m, hm⟩ := γ.2 i
  refine ⟨(C.d i : ℤ) * m, ?_⟩
  rw [B.form_root, hm]
  push_cast
  rfl

/-- The weight lattice carries exactly one lattice datum whose distinguished elements are the
simple roots and whose pairings are the values `γ ↦ (α_i | γ)` of an invariant form.  It is the
datum `Realization.rootDatum`, whatever the invariant form: the quantized enveloping algebra
with torus `K γ`, `γ` in the weight lattice, does not depend on the choice of the form. -/
theorem existsUnique_rootDatum_form {Rz : Realization C h} (B : Rz.InvariantForm) :
    ∃! R : RootDatum C Rz.weightLattice,
      (∀ i, (R.root i : Module.Dual ℂ h) = Rz.root i) ∧
      ∀ i (γ : Rz.weightLattice), ((R.pairing i γ : ℤ) : ℂ) = B.form (Rz.root i) γ.1 :=
  ⟨Rz.rootDatum,
    ⟨Rz.coe_rootDatum_root,
      fun i γ => (Rz.rootDatum_pairing_cast i γ).trans (B.form_root i γ.1).symm⟩,
    fun R hR => Rz.eq_rootDatum R hR.1 fun i γ => (hR.2 i γ).trans (B.form_root i γ.1)⟩

end LatticeDatum

section Links

variable {I : Type*} [Fintype I] {C : CartanDatum I} {h : Type*} [AddCommGroup h] [Module ℂ h]

/-- The pairing of a combination `∑ i, β i • α_i` of the simple roots with a weight `γ` is the
coordinate pairing `CartanDatum.form` of the root lattice with the weight lattice, at the
coordinates `γ (coroot i)` of `γ`. -/
theorem form_sum_root_eq_form {Rz : Realization C h} (B : Rz.InvariantForm) (β : I → ℤ)
    (γ : Rz.weightLattice) :
    B.form (∑ i, (β i : ℂ) • Rz.root i) γ.1 =
      ((C.form β fun i => Rz.corootValue i γ : ℤ) : ℂ) := by
  rw [map_sum, LinearMap.sum_apply, CartanDatum.form]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, LinearMap.smul_apply, B.form_root, corootValue_cast, smul_eq_mul]

/-- In the standard realization of a nonsingular Cartan matrix, with weights given by their
integer coordinates `x`, `y` on the coordinate forms, every invariant form is the form with
Gram matrix `diag d * a⁻¹`: multiplied by the determinant of the Cartan matrix it is the
integer `CartanDatum.scaledWeightForm x y`. -/
theorem index_mul_form_eq_scaledWeightForm [DecidableEq I] (C : CartanDatum I)
    (hdet : (C.cartan.map (Int.cast : ℤ → ℂ)).det ≠ 0)
    (B : (ofDetNeZero C hdet).InvariantForm) (x y : I → ℤ) :
    (C.index : ℂ) * B.form (∑ i, (x i : ℂ) • LinearMap.proj i)
        (∑ i, (y i : ℂ) • LinearMap.proj i) =
      (C.scaledWeightForm x y : ℂ) := by
  have hy : ∀ i, ∑ j, C.cartan i j * (C.cartan.adjugate.mulVec y) j = C.cartan.det * y i := by
    intro i
    have h1 := congrFun (congrArg (fun M : Matrix I I ℤ => M.mulVec y)
      (Matrix.mul_adjugate C.cartan)) i
    simp only [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply,
      smul_eq_mul] at h1
    exact h1
  have hcomb : (C.index : ℂ) • ∑ i, (y i : ℂ) • (LinearMap.proj i : Module.Dual ℂ (I → ℂ)) =
      ∑ j, ((C.cartan.adjugate.mulVec y) j : ℂ) • (ofDetNeZero C hdet).root j := by
    apply LinearMap.ext
    intro v
    simp only [LinearMap.smul_apply, LinearMap.coe_sum, Finset.sum_apply, LinearMap.proj_apply,
      smul_eq_mul, ofDetNeZero_root_apply, CartanDatum.index]
    rw [Finset.mul_sum]
    have h2 : ∀ j, ((C.cartan.adjugate.mulVec y) j : ℂ) * ∑ i, (C.cartan i j : ℂ) * v i =
        ∑ i, (C.cartan i j : ℂ) * ((C.cartan.adjugate.mulVec y) j : ℂ) * v i := by
      intro j
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [Finset.sum_congr rfl fun j _ => h2 j, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul]
    have h4 : ∑ j, (C.cartan i j : ℂ) * ((C.cartan.adjugate.mulVec y) j : ℂ) =
        (C.cartan.det : ℂ) * (y i : ℂ) := by
      exact_mod_cast congrArg (Int.cast : ℤ → ℂ) (hy i)
    rw [h4]
    ring
  rw [← smul_eq_mul, ← LinearMap.map_smul, hcomb, map_sum]
  have h5 : ∀ j, B.form (∑ i, (x i : ℂ) • LinearMap.proj i)
      (((C.cartan.adjugate.mulVec y) j : ℂ) • (ofDetNeZero C hdet).root j) =
      (x j : ℂ) * (C.d j : ℂ) * ((C.cartan.adjugate.mulVec y) j : ℂ) := by
    intro j
    rw [map_smul, form_root_right, ofDetNeZero_coroot, smul_eq_mul]
    simp [Pi.single_apply]
    ring
  rw [Finset.sum_congr rfl fun j _ => h5 j, CartanDatum.scaledWeightForm]
  simp only [dotProduct]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Matrix.mulVec_mulVec]
  simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
  ring

/-- For a nonsingular Cartan matrix with a symmetrizer equal to `1`, as for the datum of a
simple Lie algebra, the invariant form of the standard realization is, in the integer
coordinates of the weights, the rational form `CartanDatum.weightForm` in which the short roots
have square length `2`. -/
theorem form_eq_weightForm [DecidableEq I] (C : CartanDatum I)
    (hdet : (C.cartan.map (Int.cast : ℤ → ℂ)).det ≠ 0) (hd : ∃ i, C.d i = 1)
    (B : (ofDetNeZero C hdet).InvariantForm) (x y : I → ℤ) :
    B.form (∑ i, (x i : ℂ) • LinearMap.proj i) (∑ i, (y i : ℂ) • LinearMap.proj i) =
      ((C.weightForm x y : ℚ) : ℂ) := by
  have hD : (C.index : ℂ) ≠ 0 := by
    rw [CartanDatum.index, Int.cast_det]
    exact hdet
  rw [C.weightForm_eq_div hd]
  push_cast
  rw [eq_div_iff hD, mul_comm]
  exact index_mul_form_eq_scaledWeightForm C hdet B x y

end Links

section Examples

/-- The invariant form of `𝔰𝔩₂`, on the dual of the line: `(γ | δ) = γ 1 * δ 1 / 2`. -/
noncomputable def sl2Form : sl2.InvariantForm :=
  ofSymm sl2
    ((1 / 2 : ℂ) • LinearMap.BilinForm.linMulLin (Module.Dual.eval ℂ ℂ 1)
      (Module.Dual.eval ℂ ℂ 1))
    ⟨fun γ δ => by
      simp only [LinearMap.smul_apply, LinearMap.BilinForm.linMulLin_apply,
        Module.Dual.eval_apply, smul_eq_mul]
      ring⟩
    (fun i γ => by
      simp only [LinearMap.smul_apply, LinearMap.BilinForm.linMulLin_apply,
        Module.Dual.eval_apply, smul_eq_mul, sl2, LinearMap.id_apply, CartanDatum.typeA,
        CartanDatum.ofSymm]
      push_cast
      ring)

/-- The values of the invariant form of `𝔰𝔩₂`. -/
theorem sl2Form_apply (γ δ : Module.Dual ℂ ℂ) : sl2Form.form γ δ = γ 1 * δ 1 / 2 := by
  simp only [sl2Form, ofSymm, LinearMap.smul_apply, LinearMap.BilinForm.linMulLin_apply,
    Module.Dual.eval_apply, smul_eq_mul]
  ring

/-- In `𝔰𝔩₂` the simple root has square length `2` and the fundamental weight, the identity
of the line, has square length `1 / 2`. -/
theorem sl2Form_root_root : sl2Form.form (sl2.root 0) (sl2.root 0) = 2 ∧
    sl2Form.form LinearMap.id LinearMap.id = 1 / 2 := by
  constructor
  · rw [sl2Form_apply]
    simp [sl2]
  · rw [sl2Form_apply]
    simp

/-- Every invariant form of `𝔰𝔩₂` is `(γ | δ) = γ 1 * δ 1 / 2`. -/
theorem sl2_form_eq (B : sl2.InvariantForm) (γ δ : Module.Dual ℂ ℂ) :
    B.form γ δ = γ 1 * δ 1 / 2 := by
  have hdet : ((CartanDatum.typeA 1).cartan.map (Int.cast : ℤ → ℂ)).det ≠ 0 := by
    simp [CartanDatum.typeA, CartanDatum.ofSymm, CartanMatrix.A, Matrix.det_unique]
  rw [form_eq_of_det_ne_zero hdet B sl2Form, sl2Form_apply]

/-- The form `(γ | δ) = γ 1 * δ 1` on the dual of the line is not the invariant form of
`𝔰𝔩₂`: it gives the simple root square length `4`. -/
theorem sl2_form_ne_linMulLin (B : sl2.InvariantForm) :
    B.form ≠ LinearMap.BilinForm.linMulLin (Module.Dual.eval ℂ ℂ 1) (Module.Dual.eval ℂ ℂ 1) := by
  intro h0
  have h1 := sl2_form_eq B LinearMap.id LinearMap.id
  rw [h0] at h1
  simp only [LinearMap.BilinForm.linMulLin_apply, Module.Dual.eval_apply,
    LinearMap.id_apply] at h1
  norm_num at h1

/-- Type `A₂`, the Cartan matrix with rows `(2, -1)` and `(-1, 2)` and `d₁ = d₂ = 1`: for every
realization and every invariant form the simple roots have square length `2` and pair to
`-1`. -/
theorem form_root_typeA_two {h : Type*} [AddCommGroup h] [Module ℂ h]
    (Rz : Realization (CartanDatum.typeA 2) h) (B : Rz.InvariantForm) :
    B.form (Rz.root 0) (Rz.root 0) = 2 ∧ B.form (Rz.root 0) (Rz.root 1) = -1 ∧
      B.form (Rz.root 1) (Rz.root 0) = -1 ∧ B.form (Rz.root 1) (Rz.root 1) = 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [form_root_root] <;>
    simp [CartanDatum.typeA, CartanDatum.ofSymm, CartanMatrix.A]

/-- Type `A₂`: elements `ω₁`, `ω₂` with `α₁ = 2 ω₁ - ω₂` and `α₂ = 2 ω₂ - ω₁` are fundamental
weights, and for every invariant form `(ω₁ | ω₁) = (ω₂ | ω₂) = 2 / 3` and
`(ω₁ | ω₂) = 1 / 3`: the form on the fundamental weights is the inverse of the Cartan
matrix. -/
theorem form_fundamentalWeight_typeA_two {h : Type*} [AddCommGroup h] [Module ℂ h]
    (Rz : Realization (CartanDatum.typeA 2) h) (B : Rz.InvariantForm) (ω₁ ω₂ : Module.Dual ℂ h)
    (h₁ : Rz.root 0 = (2 : ℂ) • ω₁ - ω₂) (h₂ : Rz.root 1 = (2 : ℂ) • ω₂ - ω₁) :
    (ω₁ (Rz.coroot 0) = 1 ∧ ω₁ (Rz.coroot 1) = 0 ∧ ω₂ (Rz.coroot 0) = 0 ∧
      ω₂ (Rz.coroot 1) = 1) ∧
    B.form ω₁ ω₁ = 2 / 3 ∧ B.form ω₁ ω₂ = 1 / 3 ∧ B.form ω₂ ω₂ = 2 / 3 := by
  obtain ⟨h00, h01, h10, h11⟩ := form_root_typeA_two Rz B
  have e₁ : ω₁ = (2 / 3 : ℂ) • Rz.root 0 + (1 / 3 : ℂ) • Rz.root 1 := by
    rw [h₁, h₂]
    module
  have e₂ : ω₂ = (1 / 3 : ℂ) • Rz.root 0 + (2 / 3 : ℂ) • Rz.root 1 := by
    rw [h₁, h₂]
    module
  have c00 : Rz.root 0 (Rz.coroot 0) = 2 := by
    rw [Rz.root_coroot]
    simp [CartanDatum.typeA, CartanDatum.ofSymm, CartanMatrix.A]
  have c01 : Rz.root 1 (Rz.coroot 0) = -1 := by
    rw [Rz.root_coroot]
    simp [CartanDatum.typeA, CartanDatum.ofSymm, CartanMatrix.A]
  have c10 : Rz.root 0 (Rz.coroot 1) = -1 := by
    rw [Rz.root_coroot]
    simp [CartanDatum.typeA, CartanDatum.ofSymm, CartanMatrix.A]
  have c11 : Rz.root 1 (Rz.coroot 1) = 2 := by
    rw [Rz.root_coroot]
    simp [CartanDatum.typeA, CartanDatum.ofSymm, CartanMatrix.A]
  rw [e₁, e₂]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, h00,
    h01, h10, h11, c00, c01, c10, c11]
  norm_num

/-- Type `B₂ = C₂`, the Cartan matrix with rows `(2, -2)` and `(-1, 2)` and symmetrizers
`(1, 2)`, as for `𝔰𝔭₄`: elements `e₁`, `e₂` for which the short simple root is `e₁ - e₂` and
the long one `2 e₂` are orthonormal for every invariant form. -/
theorem form_orthonormal_typeB2 {h : Type*} [AddCommGroup h] [Module ℂ h]
    (Rz : Realization CartanDatum.typeB2 h) (B : Rz.InvariantForm) (e₁ e₂ : Module.Dual ℂ h)
    (h₁ : Rz.root 0 = e₁ - e₂) (h₂ : Rz.root 1 = (2 : ℂ) • e₂) :
    B.form e₁ e₁ = 1 ∧ B.form e₁ e₂ = 0 ∧ B.form e₂ e₁ = 0 ∧ B.form e₂ e₂ = 1 := by
  have h00 : B.form (Rz.root 0) (Rz.root 0) = 2 := by
    rw [form_root_root]
    simp [CartanDatum.typeB2, CartanMatrix.B]
  have h01 : B.form (Rz.root 0) (Rz.root 1) = -2 := by
    rw [form_root_root]
    simp [CartanDatum.typeB2, CartanMatrix.B]
  have h10 : B.form (Rz.root 1) (Rz.root 0) = -2 := by
    rw [form_root_root]
    simp [CartanDatum.typeB2, CartanMatrix.B]
  have h11 : B.form (Rz.root 1) (Rz.root 1) = 4 := by
    rw [form_root_root]
    simp [CartanDatum.typeB2, CartanMatrix.B]
    norm_num
  have f₂ : e₂ = (1 / 2 : ℂ) • Rz.root 1 := by
    rw [h₂]
    module
  have f₁ : e₁ = Rz.root 0 + (1 / 2 : ℂ) • Rz.root 1 := by
    rw [h₁, h₂]
    module
  rw [f₁, f₂]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, h00,
    h01, h10, h11]
  norm_num

/-- A bilinear form on the dual of `ℂ³` that satisfies the conditions for affine `A₁⁽¹⁾`,
with a free parameter `a`: in the coordinates of the dual basis its matrix has rows
`(a, a, 1)`, `(a, a + 1 / 2, 1)`, `(1, 1, 0)`. -/
noncomputable def affineA1Bilin (a : ℂ) : LinearMap.BilinForm ℂ (Module.Dual ℂ (Fin 3 → ℂ)) :=
  a • LinearMap.BilinForm.linMulLin
      (Module.Dual.eval ℂ (Fin 3 → ℂ) (Pi.single 0 1 + Pi.single 1 1))
      (Module.Dual.eval ℂ (Fin 3 → ℂ) (Pi.single 0 1 + Pi.single 1 1)) +
    (1 / 2 : ℂ) • LinearMap.BilinForm.linMulLin (Module.Dual.eval ℂ (Fin 3 → ℂ) (Pi.single 1 1))
      (Module.Dual.eval ℂ (Fin 3 → ℂ) (Pi.single 1 1)) +
    LinearMap.BilinForm.linMulLin
      (Module.Dual.eval ℂ (Fin 3 → ℂ) (Pi.single 0 1 + Pi.single 1 1))
      (Module.Dual.eval ℂ (Fin 3 → ℂ) (Pi.single 2 1)) +
    LinearMap.BilinForm.linMulLin (Module.Dual.eval ℂ (Fin 3 → ℂ) (Pi.single 2 1))
      (Module.Dual.eval ℂ (Fin 3 → ℂ) (Pi.single 0 1 + Pi.single 1 1))

/-- The values of `affineA1Bilin a`. -/
theorem affineA1Bilin_apply (a : ℂ) (γ δ : Module.Dual ℂ (Fin 3 → ℂ)) :
    affineA1Bilin a γ δ =
      a * (γ (Pi.single 0 1 + Pi.single 1 1) * δ (Pi.single 0 1 + Pi.single 1 1)) +
        1 / 2 * (γ (Pi.single 1 1) * δ (Pi.single 1 1)) +
        γ (Pi.single 0 1 + Pi.single 1 1) * δ (Pi.single 2 1) +
        γ (Pi.single 2 1) * δ (Pi.single 0 1 + Pi.single 1 1) := by
  simp only [affineA1Bilin, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.BilinForm.linMulLin_apply, Module.Dual.eval_apply, smul_eq_mul]

/-- For every value of the parameter, `affineA1Bilin a` is the form of an invariant form of
the realization of affine `A₁⁽¹⁾`. -/
noncomputable def affineA1Form (a : ℂ) : affineA1.InvariantForm :=
  ofSymm affineA1 (affineA1Bilin a)
    ⟨fun γ δ => by
      rw [affineA1Bilin_apply, affineA1Bilin_apply]
      ring⟩
    (fun i γ => by
      rw [affineA1Bilin_apply]
      fin_cases i
      · simp [affineA1, CartanDatum.affineA1, CartanDatum.ofSymm, map_add]
      · simp [affineA1, CartanDatum.affineA1, CartanDatum.ofSymm, map_add])

/-- For a singular Cartan matrix the invariant form is not unique: the forms of affine
`A₁⁽¹⁾` with parameters `0` and `1` differ on the first coordinate form. -/
theorem affineA1Form_zero_ne_one : (affineA1Form 0).form ≠ (affineA1Form 1).form := by
  intro h0
  have h1 := LinearMap.congr_fun (LinearMap.congr_fun h0 (LinearMap.proj 0)) (LinearMap.proj 0)
  simp only [affineA1Form, ofSymm, affineA1Bilin_apply] at h1
  simp at h1

end Examples

end InvariantFormSanity

end Realization

end QuantumGroup
