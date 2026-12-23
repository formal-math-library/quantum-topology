import Canon.RepresentationTheory.Coxeter.TitsForm

open Module CoxeterMatrix Finsupp

namespace CoxeterMatrix.TitsForm.Sanity

lemma kappa_coe (n : ℕ) : kappa n = 2 * Real.cos (Real.pi / n) := by
  simp [kappa]

lemma entryENat_of_eq {B : Type*} {M : CoxeterMatrix B} {i j : B} {n : ℕ} (h : M i j = n)
    (hn : n ≠ 0) : M.entryENat i j = n := by
  simp [entryENat, h, hn]

lemma entryENat_comm {B : Type*} (M : CoxeterMatrix B) (i j : B) :
    M.entryENat j i = M.entryENat i j := by
  simp only [entryENat, M.symmetric j i]

lemma kappa_entryENat_self {B : Type*} (M : CoxeterMatrix B) (s : B) :
    kappa (M.entryENat s s) = -2 := by
  rw [entryENat_of_eq (M.diagonal s) one_ne_zero, kappa_coe]
  simp [Real.cos_pi]

lemma titsForm_single {B : Type*} (M : CoxeterMatrix B) (s t : B) (a b : ℝ) :
    M.titsForm (single s a) (single t b) = a * (b * -(kappa (M.entryENat s t) / 2)) := by
  simp [titsForm, linearCombination_single, smul_eq_mul]

lemma sumVector_singleton {B : Type*} (s : B) : sumVector {s} = single s (1 : ℝ) := by
  simp [sumVector]

lemma sumVector_pair {B : Type*} {s t : B} (h : s ≠ t) :
    sumVector {s, t} = single s (1 : ℝ) + single t 1 := by
  simp only [sumVector, finsum_mem_pair h]

lemma titsForm_sumVector_pair {B : Type*} (M : CoxeterMatrix B) {s t : B} (h : s ≠ t) :
    M.titsForm (sumVector {s, t}) (sumVector {s, t}) = 2 - kappa (M.entryENat s t) := by
  simp only [sumVector_pair h, map_add, LinearMap.add_apply, titsForm_single,
    kappa_entryENat_self, entryENat_comm M s t]
  ring

/-- The folding `𝒮 = {{0, 2}, {1}}` of `A₃`. -/
abbrev foldA3 : Set (Set (Fin 3)) := {{0, 2}, {1}}

lemma A3_entry02 : (CoxeterMatrix.A 3).entryENat 0 2 = (2 : ℕ) :=
  entryENat_of_eq (by decide) (by decide)

lemma A3_entry10 : (CoxeterMatrix.A 3).entryENat 1 0 = (3 : ℕ) :=
  entryENat_of_eq (by decide) (by decide)

lemma A3_entry12 : (CoxeterMatrix.A 3).entryENat 1 2 = (3 : ℕ) :=
  entryENat_of_eq (by decide) (by decide)

lemma A3_sumVectorNorm02 : (CoxeterMatrix.A 3).sumVectorNorm {0, 2} = √2 := by
  rw [sumVectorNorm, titsForm_sumVector_pair _ (by decide), A3_entry02, kappa_coe]
  norm_num [Real.cos_pi_div_two]

lemma unitSumVector_A3_02 : (CoxeterMatrix.A 3).unitSumVector {0, 2} =
    (√2)⁻¹ • (single 0 1 + single 2 1) := by
  rw [unitSumVector, A3_sumVectorNorm02, sumVector_pair (by decide)]

/-- `κ_2 = 0`, `κ_3 = 1`, `κ_4 = √2`, `κ_6 = √3`, `κ_∞ = 2`.
Catalogue: rt-not-coxeter-gram-matrix-coefficient-2cos. -/
theorem kappa_test :
    kappa 2 = 0 ∧ kappa 3 = 1 ∧ kappa 4 = √2 ∧ kappa 6 = √3 ∧ kappa ⊤ = 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [kappa, Real.cos_pi_div_two, Real.cos_pi_div_three, Real.cos_pi_div_four,
      Real.cos_pi_div_six] <;> ring

/-- Degenerate (diagonal) entry: `κ_1 = 2 cos π = -2`.
Catalogue: rt-not-coxeter-gram-matrix-coefficient-2cos. -/
theorem kappa_one : kappa 1 = -2 := by
  simp [kappa, Real.cos_pi]

/-- `(e_s, e_s) = 1` for every Coxeter matrix.
Catalogue: rt-con-tits-form-coxeter-group. -/
theorem titsForm_single_self {B : Type*} (M : CoxeterMatrix B) (s : B) :
    M.titsForm (single s 1) (single s 1) = 1 := by
  simp only [titsForm, linearCombination_single, one_smul, kappa_entryENat_self]; norm_num

/-- Agreement: `(e_s, e_t)` is half the geometric Cartan entry `-2 cos(π / m_st)`.
Catalogue: rt-con-tits-form-coxeter-group. -/
theorem titsForm_eq_geometricCartanMatrix {B : Type*} (M : CoxeterMatrix B) (s t : B) :
    M.titsForm (single s 1) (single t 1) = M.geometricCartanMatrix s t / 2 := by
  simp only [titsForm, linearCombination_single, one_smul]
  rw [geometricCartanMatrix, Matrix.of_apply]
  by_cases h : M s t = 0
  · simp [h, entryENat, kappa]
  · rw [if_neg h, entryENat_of_eq rfl h, kappa_coe]; ring

/-- Commuting generators (`m = 2`, the dihedral matrix `I 0`) are orthogonal.
Catalogue: rt-con-tits-form-coxeter-group. -/
theorem titsForm_I0 : (CoxeterMatrix.I 0).titsForm (single 0 1) (single 1 1) = 0 := by
  rw [titsForm_single, entryENat_of_eq (n := 2) (by decide) (by decide), kappa_coe]
  norm_num [Real.cos_pi_div_two]

/-- Agreement: the geometric
reflection is Lusztig's `σ_s(e_t) = e_t + κ_{m_{s,t}} e_s`.
Catalogue: rt-con-reflection-representation-coxeter-group. -/
theorem geometricReflection_single {B : Type*} (M : CoxeterMatrix B) (s t : B) :
    M.geometricReflection s (single t 1) = single t 1 + kappa (M.entryENat s t) • single s 1 := by
  have h : M.geometricCartanMatrix t s = -kappa (M.entryENat s t) := by
    have := titsForm_eq_geometricCartanMatrix M t s
    rw [titsForm_single, entryENat_comm] at this; linarith
  simp [geometricReflection, geometricRoot, preReflection_apply, linearCombination_single, h,
    sub_eq_add_neg]

/-- Lusztig: `ψ_I = √♯I · κ_4⁻¹ = 1` for `I = {s, t}` with `m_{st} = 3`.
Catalogue: rt-con-normalized-vector-e-i-attached-i-s. -/
theorem sumVectorNorm_I1 : (CoxeterMatrix.I 1).sumVectorNorm {0, 1} = 1 := by
  rw [sumVectorNorm, titsForm_sumVector_pair _ (by decide),
    entryENat_of_eq (n := 3) (by decide) (by decide), kappa_coe]
  norm_num [Real.cos_pi_div_three]

/-- Lusztig: `ψ_I = √(♯I (1 - κ_4 / 2)) = √(2 - √2)` for `I = {s, t}` with `m_{st} = 4`.
Catalogue: rt-con-normalized-vector-e-i-attached-i-s. -/
theorem sumVectorNorm_I2 : (CoxeterMatrix.I 2).sumVectorNorm {0, 1} = √(2 - √2) := by
  rw [sumVectorNorm, titsForm_sumVector_pair _ (by decide),
    entryENat_of_eq (n := 4) (by decide) (by decide), kappa_coe]
  norm_num [Real.cos_pi_div_four]
  congr 1; ring

/-- Normalisation: `(e_I, e_I) = 1` for `I = {s, t}` with `m_{st} = 2` (`ψ_I = √2`).
Catalogue: rt-con-normalized-vector-e-i-attached-i-s. -/
theorem titsForm_unitSumVector_I0 :
    (CoxeterMatrix.I 0).titsForm ((CoxeterMatrix.I 0).unitSumVector {0, 1})
      ((CoxeterMatrix.I 0).unitSumVector {0, 1}) = 1 := by
  have h2 : (CoxeterMatrix.I 0).titsForm (sumVector {0, 1}) (sumVector {0, 1}) = 2 := by
    rw [titsForm_sumVector_pair _ (by decide), entryENat_of_eq (n := 2) (by decide) (by decide),
      kappa_coe]
    norm_num [Real.cos_pi_div_two]
  simp only [unitSumVector, sumVectorNorm, map_smul, LinearMap.smul_apply, smul_eq_mul, h2]
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  have hpos : (0 : ℝ) < √2 := by positivity
  field_simp
  linarith

/-- `e_{{s}} = e_s`.
Catalogue: rt-con-normalized-vector-e-i-attached-i-s. -/
theorem unitSumVector_singleton {B : Type*} (M : CoxeterMatrix B) (s : B) :
    M.unitSumVector {s} = single s 1 := by
  simp [unitSumVector, sumVectorNorm, sumVector_singleton, titsForm_single_self]

lemma titsForm_single_comm {B : Type*} (M : CoxeterMatrix B) (s : B) (v : B →₀ ℝ) :
    M.titsForm v (single s 1) = M.titsForm (single s 1) v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp only [map_add, LinearMap.add_apply, hv, hw]
  | single t a => rw [titsForm_single, titsForm_single, entryENat_comm]; ring

/-- Agreement: the geometric reflection `σ_s` is the orthogonal reflection `g_{{s}}` in `e_s`
for the Tits form, for every Coxeter matrix and every `s`.
Catalogue: rt-con-reflection-representation-coxeter-group. -/
theorem geometricReflection_eq_foldedReflection {B : Type*} (M : CoxeterMatrix B) (s : B) :
    M.geometricReflection s = M.foldedReflection {s} := by
  refine (Finsupp.basisSingleOne (R := ℝ)).ext fun t ↦ ?_
  rw [Finsupp.coe_basisSingleOne, geometricReflection_single, foldedReflection,
    preReflection_apply, unitSumVector_singleton, LinearMap.smul_apply, titsForm_single]
  module

/-- Isometry at the generators: `(σ_s v, σ_s v') = (v, v')` for the Tits form.
Catalogue: rt-con-reflection-representation-coxeter-group. -/
theorem titsForm_geometricReflection {B : Type*} (M : CoxeterMatrix B) (s : B)
    (v v' : B →₀ ℝ) :
    M.titsForm (M.geometricReflection s v) (M.geometricReflection s v') = M.titsForm v v' := by
  rw [geometricReflection_eq_foldedReflection, foldedReflection, unitSumVector_singleton]
  simp only [preReflection_apply, LinearMap.smul_apply, smul_eq_mul, map_sub, map_smul,
    LinearMap.sub_apply, titsForm_single_self, titsForm_single_comm]
  ring

/-- Folding `A₃` onto `B₂`: `g_{{1}}(e_{{0,2}}) = e_{{0,2}} + κ_4 e_{{1}}`, `κ_4 = √2`.
Catalogue: rt-con-modified-reflection-representation-w-span-e-i. -/
theorem foldedReflection_A3 : (CoxeterMatrix.A 3).foldedReflection {1}
    ((CoxeterMatrix.A 3).unitSumVector {0, 2}) =
      (CoxeterMatrix.A 3).unitSumVector {0, 2} + √2 • (CoxeterMatrix.A 3).unitSumVector {1} := by
  rw [foldedReflection, preReflection_apply, LinearMap.smul_apply, smul_eq_mul,
    unitSumVector_singleton, unitSumVector_A3_02]
  have hc : (CoxeterMatrix.A 3).titsForm (single 1 1) ((√2)⁻¹ • (single 0 1 + single 2 1)) =
      -(√2)⁻¹ := by
    simp only [map_smul, map_add, titsForm_single, A3_entry10, A3_entry12, kappa_coe,
      smul_eq_mul]
    norm_num [Real.cos_pi_div_three]
  have hs : 2 * -(√2)⁻¹ = -√2 := by
    have : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
    have hpos : (0 : ℝ) < √2 := by positivity
    field_simp; linarith
  rw [hc, hs, neg_smul, sub_neg_eq_add]

/-- `g_I(e_I) = -e_I` for `I = {0, 2}` in the folding of `A₃` (`(e_I, e_I) = 1`).
Catalogue: rt-con-modified-reflection-representation-w-span-e-i. -/
theorem foldedReflection_A3_self : (CoxeterMatrix.A 3).foldedReflection {0, 2}
    ((CoxeterMatrix.A 3).unitSumVector {0, 2}) = -(CoxeterMatrix.A 3).unitSumVector {0, 2} := by
  have hc : (CoxeterMatrix.A 3).titsForm ((CoxeterMatrix.A 3).unitSumVector {0, 2})
      ((CoxeterMatrix.A 3).unitSumVector {0, 2}) = 1 := by
    have h2 := titsForm_sumVector_pair (CoxeterMatrix.A 3) (s := 0) (t := 2) (by decide)
    rw [A3_entry02, kappa_coe, sumVector_pair (by decide)] at h2
    norm_num [Real.cos_pi_div_two] at h2
    rw [unitSumVector_A3_02]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt zero_le_two]; norm_num; linarith
  rw [foldedReflection, preReflection_apply, LinearMap.smul_apply, smul_eq_mul, hc]; module

/-- `g_I` acts on `Ē` by `-1` on `e_I` (`I = {0, 2}` in the folding of `A₃`).
Catalogue: rt-con-modified-reflection-representation-w-span-e-i. -/
theorem foldedReflectionOn_A3_self (hI : ({0, 2} : Set (Fin 3)) ∈ foldA3)
    (hv : (CoxeterMatrix.A 3).unitSumVector {0, 2} ∈ (CoxeterMatrix.A 3).foldedSpan foldA3) :
    (CoxeterMatrix.A 3).foldedReflectionOn foldA3 ⟨_, hI⟩ ⟨_, hv⟩ = -⟨_, hv⟩ := by
  apply Subtype.ext
  simp only [foldedReflectionOn, LinearMap.coe_restrict_apply, Submodule.coe_neg]
  exact foldedReflection_A3_self

/-- Non-instance: `Ē` is spanned by the `e_I`, not by all `e_s`, `s ∈ I ∈ 𝒮`: `e_0 ∉ Ē`.
Catalogue: rt-con-modified-reflection-representation-w-span-e-i. -/
theorem single_zero_not_mem_foldedSpan :
    single 0 (1 : ℝ) ∉ (CoxeterMatrix.A 3).foldedSpan foldA3 := by
  let f : (Fin 3 →₀ ℝ) →ₗ[ℝ] ℝ := lapply 0 - lapply 2
  have hle : (CoxeterMatrix.A 3).foldedSpan foldA3 ≤ LinearMap.ker f := by
    rw [foldedSpan, Submodule.span_le]
    rintro _ ⟨I, hI, rfl⟩
    rcases hI with rfl | rfl
    · simp [f, unitSumVector, sumVector_pair (show (0 : Fin 3) ≠ 2 by decide)]
    · simp [f, unitSumVector, sumVector_singleton]
  intro h
  have := hle h
  simp [f] at this

/-- The generator `g_I` of `W'` acts on `Ē` by the modified reflection `g_I`.
Catalogue: rt-con-modified-reflection-representation-w-span-e-i. -/
theorem foldedRepresentation_generator {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (τ : MulAut W)
    (hunit : ∀ I, IsUnit (M.foldedReflectionOn (cs.finiteOrbitParabolics τ) I))
    (hrel : ∀ r ∈ cs.foldedRelations τ, FreeGroup.lift (fun I ↦ (hunit I).unit) r = 1)
    (I : cs.finiteOrbitParabolics τ) :
    cs.foldedRepresentation τ hunit hrel (cs.foldedGenerator τ I) =
      M.foldedReflectionOn (cs.finiteOrbitParabolics τ) I := by
  change ((PresentedGroup.toGroup hrel (PresentedGroup.of I) :
    (End ℝ (M.foldedSpan (cs.finiteOrbitParabolics τ)))ˣ) :
      End ℝ (M.foldedSpan (cs.finiteOrbitParabolics τ))) = _
  rw [PresentedGroup.toGroup.of, IsUnit.unit_spec]

end CoxeterMatrix.TitsForm.Sanity
