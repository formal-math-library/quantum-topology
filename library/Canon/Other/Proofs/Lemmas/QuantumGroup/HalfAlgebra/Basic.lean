import Canon.Other.Proofs.Lemmas.QuantumGroup.SkewSerre
import Canon.Other.Proofs.Lemmas.QuantumGroup.Serre
import Canon.Other.Proofs.Lemmas.QuantumGroup.Triangular.Model
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Set.Finite.List
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Twists, skew derivations and degrees on the half of a quantum group

The algebra `Pos D q` on generators `theta D q i` with the quantum Serre relations, over any field.

## Main definitions

* `Pos.twist γ`: the automorphism `θ_l ↦ q ^ (γ, α_l) θ_l`.
* `Pos.leftDeriv i`, `Pos.rightDeriv i`: the two skew derivations with `θ_l ↦ δ_il`.
* `Pos.degreePart ν`: the span of the monomials of degree `ν`, with the projection
  `Pos.degreeProj ν`.
-/

noncomputable section

open Finsupp MulOpposite

namespace Canon.CartanDatum

variable {I : Type*} (D : CartanDatum I) {k : Type*} [CommRing k] (q : kˣ)
  {A : Type*} [Ring A] [Algebra k A]

/-- The quantum Serre element is invariant under `q ↦ q⁻¹`. -/
lemma quantumSerre_inv_param (x : I → A) (i j : I) :
    D.quantumSerre q⁻¹ x i j = D.quantumSerre q x i j := by
  simp only [quantumSerre, inv_pow, qBinom_inv]

end Canon.CartanDatum

namespace Canon.RootDatum.TriangularModel.Pos

variable {I : Type*} {D : CartanDatum I} {k : Type*} [Field k] {q : kˣ}

/-- The quotient map onto the half is surjective. -/
lemma posMk_surjective : Function.Surjective (posMk D q) :=
  RingQuot.mkAlgHom_surjective k (posRel D q)

variable {A : Type*} [Ring A] [Algebra k A]

/-- Elements of an algebra that satisfy the Serre relations give a homomorphism from the half. -/
def lift (x : I → A) (h : ∀ ⦃i j⦄, i ≠ j → D.quantumSerre q x i j = 0) : Pos D q →ₐ[k] A :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k x, fun a b hab => by
    obtain ⟨i, j, hij, rfl, rfl⟩ := hab
    rw [map_zero, D.map_quantumSerre]
    simpa using h hij⟩

@[simp] lemma lift_theta (x : I → A) (h : ∀ ⦃i j⦄, i ≠ j → D.quantumSerre q x i j = 0) (i : I) :
    lift x h (theta D q i) = x i :=
  (RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _).trans (by simp)

/-- Two homomorphisms out of the half that agree on the generators are equal. -/
lemma hom_ext {φ ψ : Pos D q →ₐ[k] A} (h : ∀ i, φ (theta D q i) = ψ (theta D q i)) : φ = ψ :=
  RingQuot.ringQuot_ext' k φ ψ (FreeAlgebra.hom_ext (funext h))

/-- Induction on an element of the half. -/
lemma induction {motive : Pos D q → Prop}
    (algebraMap : ∀ r, motive (algebraMap k (Pos D q) r)) (theta : ∀ i, motive (theta D q i))
    (mul : ∀ a b, motive a → motive b → motive (a * b))
    (add : ∀ a b, motive a → motive b → motive (a + b)) (x : Pos D q) : motive x := by
  obtain ⟨a, rfl⟩ := posMk_surjective x
  induction a using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact algebraMap r
  | grade1 i => exact theta i
  | mul a b ha hb => rw [map_mul]; exact mul _ _ ha hb
  | add a b ha hb => rw [map_add]; exact add _ _ ha hb

/-! ### Twists -/

variable (D q) in
/-- The automorphism that multiplies `θ_l` by `q ^ (γ, α_l)`. -/
def twist (γ : I →₀ ℤ) : Pos D q →ₐ[k] Pos D q :=
  lift (fun l => ((q ^ D.form γ (single l 1) : kˣ) : k) • theta D q l) fun i j h => by
    rw [D.quantumSerre_smul_family, quantumSerre_theta q h, smul_zero]

@[simp] lemma twist_theta (γ : I →₀ ℤ) (l : I) :
    twist D q γ (theta D q l) = ((q ^ D.form γ (single l 1) : kˣ) : k) • theta D q l :=
        lift_theta _ _ l

lemma twist_twist (γ δ : I →₀ ℤ) (x : Pos D q) :
    twist D q γ (twist D q δ x) = twist D q (γ + δ) x :=
  AlgHom.congr_fun (φ₁ := (twist D q γ).comp (twist D q δ)) (hom_ext fun l => by
    simp [smul_smul, zpow_add, mul_comm]) x

@[simp] lemma twist_zero (x : Pos D q) : twist D q 0 x = x :=
  AlgHom.congr_fun (φ₂ := AlgHom.id k _) (hom_ext fun l => by simp) x

variable (D q) in
/-- The anti-automorphism that fixes every generator, as a homomorphism to the opposite
algebra. -/
def revHom : Pos D q →ₐ[k] (Pos D q)ᵐᵒᵖ :=
  lift (fun l => op (theta D q l)) fun i j h => by
    rw [D.quantumSerre_op, quantumSerre_theta q h, smul_zero, op_zero]

variable (D q) in
/-- The anti-automorphism that fixes every generator. -/
def rev : Pos D q →ₗ[k] Pos D q :=
  (opLinearEquiv k).symm.toLinearMap ∘ₗ (revHom D q).toLinearMap

@[simp] lemma rev_theta (l : I) : rev D q (theta D q l) = theta D q l := by simp [rev, revHom]

@[simp] lemma rev_one : rev D q (1 : Pos D q) = 1 := by simp [rev]

@[simp] lemma rev_mul (x y : Pos D q) : rev D q (x * y) = rev D q y * rev D q x := by simp [rev]

@[simp] lemma rev_algebraMap (r : k) : rev D q (algebraMap k _ r) = algebraMap k _ r := by
  simp [rev]

@[simp] lemma rev_rev (x : Pos D q) : rev D q (rev D q x) = x := by
  induction x using induction with
  | algebraMap r => simp
  | theta i => simp
  | mul a b ha hb => simp [ha, hb]
  | add a b ha hb => simp [ha, hb]

lemma twist_rev (γ : I →₀ ℤ) (x : Pos D q) :
    twist D q γ (rev D q x) = rev D q (twist D q γ x) := by
  induction x using induction with
  | algebraMap r => simp
  | theta i => simp
  | mul a b ha hb => simp [ha, hb]
  | add a b ha hb => simp [ha, hb]

/-! ### Skew derivations -/

open scoped Classical in
variable (D q) in
/-- The representation by upper triangular matrices that encodes the left skew derivation. -/
def skewHom (i : I) : Pos D q →ₐ[k] Matrix (Fin 2) (Fin 2) (Pos D q) :=
  lift (fun l => skewMatrix ((q ^ D.dot i l : kˣ) : k) (if l = i then 1 else 0) (theta D q l))
    fun a b h => by
      have e := D.quantumSerre_skewMatrix q⁻¹ i (theta D q) h
      rw [D.quantumSerre_inv_param, D.quantumSerre_inv_param, quantumSerre_theta q h,
        smul_zero] at e
      simp only [inv_zpow, zpow_neg, inv_inv] at e
      rw [e]
      ext u v
      fin_cases u <;> fin_cases v <;> rfl

lemma skewHom_entries (i : I) (x : Pos D q) :
    skewHom D q i x 1 0 = 0 ∧ skewHom D q i x 1 1 = x ∧
      skewHom D q i x 0 0 = twist D q (single i 1) x := by
  induction x using induction with
  | algebraMap r => simp [Matrix.algebraMap_matrix_apply]
  | theta l => simp [skewHom, skewMatrix]
  | mul a b ha hb => simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb]
  | add a b ha hb => simp [ha, hb]

variable (D q) in
/-- The skew derivation with `θ_l ↦ δ_il` and `a * b ↦ ∂a * b + σa * ∂b`, where `σ` is the twist
by `α_i`. -/
def leftDeriv (i : I) : Pos D q →ₗ[k] Pos D q where
  toFun x := skewHom D q i x 0 1
  map_add' x y := by simp
  map_smul' c x := by simp

variable (D q) in
/-- The skew derivation with `θ_l ↦ δ_il` and `a * b ↦ a * ∂b + ∂a * σb`. -/
def rightDeriv (i : I) : Pos D q →ₗ[k] Pos D q := rev D q ∘ₗ leftDeriv D q i ∘ₗ rev D q

lemma leftDeriv_theta [DecidableEq I] (i l : I) :
    leftDeriv D q i (theta D q l) = if l = i then 1 else 0 := by
  by_cases h : l = i <;> simp [leftDeriv, skewHom, skewMatrix, h]

@[simp] lemma leftDeriv_algebraMap (i : I) (r : k) :
    leftDeriv D q i (algebraMap k _ r) = 0 := by
  simp [leftDeriv, Matrix.algebraMap_matrix_apply]

@[simp] lemma leftDeriv_one (i : I) : leftDeriv D q i (1 : Pos D q) = 0 := by
  simpa using leftDeriv_algebraMap (q := q) (D := D) i 1

lemma leftDeriv_mul (i : I) (a b : Pos D q) :
    leftDeriv D q i (a * b) =
      leftDeriv D q i a * b + twist D q (single i 1) a * leftDeriv D q i b := by
  simp [leftDeriv, Matrix.mul_apply, Fin.sum_univ_two, skewHom_entries, add_comm]

lemma rightDeriv_theta [DecidableEq I] (i l : I) :
    rightDeriv D q i (theta D q l) = if l = i then 1 else 0 := by
  by_cases h : l = i <;> simp [rightDeriv, leftDeriv_theta, h]

@[simp] lemma rightDeriv_algebraMap (i : I) (r : k) :
    rightDeriv D q i (algebraMap k _ r) = 0 := by
  simp [rightDeriv]

@[simp] lemma rightDeriv_one (i : I) : rightDeriv D q i (1 : Pos D q) = 0 := by
  simp [rightDeriv]

lemma rightDeriv_mul (i : I) (a b : Pos D q) :
    rightDeriv D q i (a * b) =
      a * rightDeriv D q i b + rightDeriv D q i a * twist D q (single i 1) b := by
  simp [rightDeriv, leftDeriv_mul, twist_rev]

lemma twist_leftDeriv (γ : I →₀ ℤ) (i : I) (x : Pos D q) :
    leftDeriv D q i (twist D q γ x) =
      ((q ^ D.form γ (single i 1) : kˣ) : k) • twist D q γ (leftDeriv D q i x) := by
  classical
  induction x using induction with
  | algebraMap r => simp
  | theta l => by_cases h : l = i <;> simp [leftDeriv_theta, h]
  | mul a b ha hb =>
    simp only [map_mul, leftDeriv_mul, map_add, smul_add, ha, hb, smul_mul_assoc, mul_smul_comm]
    rw [twist_twist, twist_twist, add_comm γ]
  | add a b ha hb => simp [ha, hb]

lemma twist_rightDeriv (γ : I →₀ ℤ) (i : I) (x : Pos D q) :
    rightDeriv D q i (twist D q γ x) =
      ((q ^ D.form γ (single i 1) : kˣ) : k) • twist D q γ (rightDeriv D q i x) := by
  simp [rightDeriv, ← twist_rev, twist_leftDeriv]

/-- The left and right skew derivations commute. -/
lemma leftDeriv_rightDeriv (i j : I) (x : Pos D q) :
    leftDeriv D q i (rightDeriv D q j x) = rightDeriv D q j (leftDeriv D q i x) := by
  classical
  induction x using induction with
  | algebraMap r => simp
  | theta l =>
    rw [rightDeriv_theta, leftDeriv_theta]
    split_ifs <;> simp
  | mul a b ha hb =>
    simp only [leftDeriv_mul, rightDeriv_mul, map_add, twist_leftDeriv, twist_rightDeriv, ha, hb,
      smul_mul_assoc, mul_smul_comm]
    rw [D.form_comm (single j 1) (single i 1)]
    module
  | add a b ha hb => simp [ha, hb]

variable (D q) in
/-- The coefficient of degree zero. -/
def counit : Pos D q →ₐ[k] k :=
  lift 0 fun i j _ => by simp [CartanDatum.quantumSerre]

@[simp] lemma counit_theta (i : I) : counit D q (theta D q i) = 0 := lift_theta _ _ i

@[simp] lemma counit_twist (γ : I →₀ ℤ) (x : Pos D q) :
    counit D q (twist D q γ x) = counit D q x :=
  AlgHom.congr_fun (φ₁ := (counit D q).comp (twist D q γ)) (hom_ext fun l => by simp) x

@[simp] lemma counit_rev (x : Pos D q) : counit D q (rev D q x) = counit D q x := by
  induction x using induction with
  | algebraMap r => simp
  | theta i => simp
  | mul a b ha hb => simp [ha, hb, mul_comm]
  | add a b ha hb => simp [ha, hb]

lemma counit_rightDeriv (i : I) (x : Pos D q) :
    counit D q (rightDeriv D q i x) = counit D q (leftDeriv D q i x) := by
  classical
  induction x using induction with
  | algebraMap r => simp
  | theta l => simp [leftDeriv_theta, rightDeriv_theta]
  | mul a b ha hb => simp [leftDeriv_mul, rightDeriv_mul, ha, hb, add_comm]
  | add a b ha hb => simp [ha, hb]

instance : Nontrivial (Pos D q) := (counit D q).toRingHom.domain_nontrivial

/-! ### Degrees -/

/-- The degree of a word. -/
def wordDegree (w : List I) : I →₀ ℤ := (w.map fun i => single i 1).sum

@[simp] lemma wordDegree_nil : wordDegree ([] : List I) = 0 := rfl

@[simp] lemma wordDegree_cons (i : I) (w : List I) :
    wordDegree (i :: w) = single i 1 + wordDegree w := by simp [wordDegree]

@[simp] lemma wordDegree_append (v w : List I) :
    wordDegree (v ++ w) = wordDegree v + wordDegree w := by simp [wordDegree]

lemma wordDegree_nonneg : ∀ w : List I, 0 ≤ wordDegree w
  | [] => le_rfl
  | i :: w => by
    rw [wordDegree_cons]
    exact add_nonneg (single_nonneg.2 zero_le_one) (wordDegree_nonneg w)

lemma wordDegree_reverse (w : List I) : wordDegree w.reverse = wordDegree w := by
  induction w with
  | nil => rfl
  | cons i w ih => simp [ih, add_comm]

variable (D q) in
/-- The span of the monomials of degree `ν`. -/
def degreePart (ν : I →₀ ℤ) : Submodule k (Pos D q) :=
  Submodule.span k {x | ∃ w : List I, wordDegree w = ν ∧ (w.map (theta D q)).prod = x}

lemma word_mem_degreePart (w : List I) : (w.map (theta D q)).prod ∈ degreePart D q (wordDegree w) :=
  Submodule.subset_span ⟨w, rfl, rfl⟩

lemma one_mem_degreePart : (1 : Pos D q) ∈ degreePart D q 0 := word_mem_degreePart []

lemma theta_mem_degreePart (i : I) : theta D q i ∈ degreePart D q (single i 1) := by
  simpa using word_mem_degreePart (D := D) (q := q) [i]

lemma mul_mem_degreePart {μ ν : I →₀ ℤ} {x y : Pos D q} (hx : x ∈ degreePart D q μ)
    (hy : y ∈ degreePart D q ν) : x * y ∈ degreePart D q (μ + ν) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨v, rfl, rfl⟩ := hx
      obtain ⟨w, rfl, rfl⟩ := hy
      simpa using word_mem_degreePart (D := D) (q := q) (v ++ w)
    | zero => simp
    | add a b _ _ ha hb => simpa [mul_add] using add_mem ha hb
    | smul c a _ ha => simpa using Submodule.smul_mem _ c ha
  | zero => simp
  | add a b _ _ ha hb => simpa [add_mul] using add_mem ha hb
  | smul c a _ ha => simpa using Submodule.smul_mem _ c ha

lemma degreePart_eq_bot {ν : I →₀ ℤ} (h : ¬0 ≤ ν) : degreePart D q ν = ⊥ := by
  rw [degreePart, Submodule.span_eq_bot]
  rintro _ ⟨w, rfl, rfl⟩
  exact absurd (wordDegree_nonneg w) h

lemma iSup_degreePart : ⨆ ν, degreePart D q ν = ⊤ := by
  refine eq_top_iff.2 fun x hx => ?_
  clear hx
  suffices H : ∀ y ∈ ⨆ ν, degreePart D q ν, x * y ∈ ⨆ ν, degreePart D q ν by
    simpa using H 1 (Submodule.mem_iSup_of_mem 0 one_mem_degreePart)
  induction x using induction with
  | algebraMap r => intro y hy; rw [← Algebra.smul_def]; exact Submodule.smul_mem _ r hy
  | theta i =>
    intro y hy
    induction hy using Submodule.iSup_induction' with
    | mem ν y hy =>
      exact Submodule.mem_iSup_of_mem _ (mul_mem_degreePart (theta_mem_degreePart i) hy)
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
  | mul a b ha hb => intro y hy; rw [mul_assoc]; exact ha _ (hb _ hy)
  | add a b ha hb => intro y hy; rw [add_mul]; exact add_mem (ha _ hy) (hb _ hy)

/-- Linear maps agree when they do so on every degree. -/
lemma linearMap_ext_degree {N : Type*} [AddCommMonoid N] [Module k N] {f g : Pos D q →ₗ[k] N}
    (h : ∀ ν, ∀ x ∈ degreePart D q ν, f x = g x) : f = g :=
  LinearMap.ext fun x =>
    (iSup_le h : ⨆ ν, degreePart D q ν ≤ LinearMap.eqLocus f g) (by rw [iSup_degreePart]; trivial)

lemma twist_of_mem {ν : I →₀ ℤ} {x : Pos D q} (hx : x ∈ degreePart D q ν) (γ : I →₀ ℤ) :
    twist D q γ x = ((q ^ D.form γ ν : kˣ) : k) • x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, rfl, rfl⟩ := hx
    induction w with
    | nil => simp
    | cons i w ih => simp [ih, smul_smul, zpow_add, mul_comm]
  | zero => simp
  | add a b _ _ ha hb => simp [ha, hb]
  | smul c a _ ha => simp [ha, smul_smul, mul_comm]

lemma leftDeriv_mem {ν : I →₀ ℤ} {x : Pos D q} (hx : x ∈ degreePart D q ν) (i : I) :
    leftDeriv D q i x ∈ degreePart D q (ν - single i 1) := by
  classical
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, rfl, rfl⟩ := hx
    induction w with
    | nil => simp
    | cons l w ih =>
      rw [List.map_cons, List.prod_cons, leftDeriv_mul, leftDeriv_theta, wordDegree_cons]
      refine add_mem ?_ ?_
      · split_ifs with h
        · subst h
          simpa using word_mem_degreePart (D := D) (q := q) w
        · simp
      · have := mul_mem_degreePart (Submodule.smul_mem _
          ((q ^ D.form (single i 1) (single l 1) : kˣ) : k) (theta_mem_degreePart l)) ih
        rw [twist_theta]
        rwa [add_sub_assoc]
  | zero => simp
  | add a b _ _ ha hb => simpa using add_mem ha hb
  | smul c a _ ha => simpa using Submodule.smul_mem _ c ha

lemma rev_mem {ν : I →₀ ℤ} {x : Pos D q} (hx : x ∈ degreePart D q ν) :
    rev D q x ∈ degreePart D q ν := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, rfl, rfl⟩ := hx
    have e : rev D q ((w.map (theta D q)).prod) = (w.reverse.map (theta D q)).prod := by
      induction w with
      | nil => simp
      | cons i w ih => simp [ih]
    rw [e, ← wordDegree_reverse]
    exact word_mem_degreePart _
  | zero => simp
  | add a b _ _ ha hb => simpa using add_mem ha hb
  | smul c a _ ha => simpa using Submodule.smul_mem _ c ha

lemma rightDeriv_mem {ν : I →₀ ℤ} {x : Pos D q} (hx : x ∈ degreePart D q ν) (i : I) :
    rightDeriv D q i x ∈ degreePart D q (ν - single i 1) :=
  rev_mem (leftDeriv_mem (rev_mem hx) i)

variable (D q) in
/-- The homomorphism that records degrees. -/
def degreeHom : Pos D q →ₐ[k] AddMonoidAlgebra (Pos D q) (I →₀ ℤ) :=
  lift (fun l => AddMonoidAlgebra.single (single l 1) (theta D q l)) fun i j h => by
    have e : D.quantumSerre q
        (fun l => AddMonoidAlgebra.single (single l (1 : ℤ)) (theta D q l)) i j =
        AddMonoidAlgebra.single (((1 - D.a i j).toNat : ℤ) • single i 1 + single j 1)
          (D.quantumSerre q (theta D q) i j) := by
      simp only [CartanDatum.quantumSerre, ← AddMonoidAlgebra.singleAddHom_apply, map_sum]
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [Finset.mem_range] at hs
      simp only [AddMonoidAlgebra.singleAddHom_apply, AddMonoidAlgebra.single_pow,
        AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.smul_single]
      congr 1
      rw [add_right_comm, ← add_smul, Nat.sub_add_cancel (by omega), natCast_zsmul]
    rw [e, quantumSerre_theta q h, AddMonoidAlgebra.single_zero]

lemma degreeHom_of_mem {ν : I →₀ ℤ} {x : Pos D q} (hx : x ∈ degreePart D q ν) :
    degreeHom D q x = AddMonoidAlgebra.single ν x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, rfl, rfl⟩ := hx
    induction w with
    | nil => simp [AddMonoidAlgebra.one_def]
    | cons i w ih =>
      rw [List.map_cons, List.prod_cons, map_mul, ih, degreeHom, lift_theta,
        AddMonoidAlgebra.single_mul_single, wordDegree_cons]
  | zero => simp
  | add a b _ _ ha hb => simp [ha, hb, AddMonoidAlgebra.single_add]
  | smul c a _ ha => simp [ha, AddMonoidAlgebra.smul_single]

variable (D q) in
/-- The component of degree `ν`. -/
def degreeProj (ν : I →₀ ℤ) : Pos D q →ₗ[k] Pos D q where
  toFun x := (degreeHom D q x).coeff ν
  map_add' x y := by simp
  map_smul' c x := by simp

lemma degreeProj_of_mem {ν : I →₀ ℤ} {x : Pos D q} (hx : x ∈ degreePart D q ν) :
    degreeProj D q ν x = x := by
  simp [degreeProj, degreeHom_of_mem hx]

lemma degreeProj_of_mem_ne {μ ν : I →₀ ℤ} {x : Pos D q} (hx : x ∈ degreePart D q μ)
    (h : μ ≠ ν) : degreeProj D q ν x = 0 := by
  simp [degreeProj, degreeHom_of_mem hx, Finsupp.single_eq_of_ne' h]

lemma degreeProj_mem (ν : I →₀ ℤ) (x : Pos D q) : degreeProj D q ν x ∈ degreePart D q ν := by
  refine (iSup_le fun μ y hy => ?_ :
    ⨆ μ, degreePart D q μ ≤ (degreePart D q ν).comap (degreeProj D q ν))
    (by rw [iSup_degreePart]; trivial)
  rcases eq_or_ne μ ν with rfl | h
  · rwa [Submodule.mem_comap, degreeProj_of_mem hy]
  · simp [degreeProj_of_mem_ne hy h]

lemma degreeProj_mul {ν : I →₀ ℤ} {x : Pos D q} (hx : x ∈ degreePart D q ν) (η : I →₀ ℤ)
    (y : Pos D q) : degreeProj D q η (y * x) = degreeProj D q (η - ν) y * x := by
  refine LinearMap.congr_fun (linearMap_ext_degree (f := degreeProj D q η ∘ₗ LinearMap.mulRight k x)
    (g := LinearMap.mulRight k x ∘ₗ degreeProj D q (η - ν)) fun μ z hz => ?_) y
  have hzx := mul_mem_degreePart hz hx
  rcases eq_or_ne μ (η - ν) with rfl | h
  · rw [sub_add_cancel] at hzx
    simp [degreeProj_of_mem hz, degreeProj_of_mem hzx]
  · have h' : μ + ν ≠ η := fun e => h (eq_sub_of_add_eq e)
    simp [degreeProj_of_mem_ne hz h, degreeProj_of_mem_ne hzx h']

lemma degreePart_zero : degreePart D q 0 = Submodule.span k {(1 : Pos D q)} := by
  refine le_antisymm (Submodule.span_le.2 ?_) (by simp [one_mem_degreePart])
  rintro _ ⟨w, hw, rfl⟩
  cases w with
  | nil => exact Submodule.mem_span_singleton_self _
  | cons i w =>
    exfalso
    have := congrArg (fun z : I →₀ ℤ => z i) hw
    have h2 := wordDegree_nonneg w i
    simp at this h2
    omega

instance finiteDimensional_degreePart (ν : I →₀ ℤ) :
    FiniteDimensional k (degreePart D q ν) := by
  classical
  refine FiniteDimensional.span_of_finite k (Set.Finite.subset
    (((List.finite_length_le ν.support (ν.sum fun _ n => n).toNat).image fun w =>
      w.map Subtype.val).image fun w => (w.map (theta D q)).prod) ?_)
  rintro _ ⟨w, hw, rfl⟩
  have hmem : ∀ l ∈ w, l ∈ ν.support := fun l hl => by
    obtain ⟨w₁, w₂, rfl⟩ := List.append_of_mem hl
    rw [mem_support_iff, ← hw, wordDegree_append, wordDegree_cons]
    have h1 := wordDegree_nonneg w₁ l
    have h2 := wordDegree_nonneg w₂ l
    simp at h1 h2 ⊢
    omega
  have hlen : ∀ w : List I, (wordDegree w).sum (fun _ n => n) = w.length := fun w => by
    induction w with
    | nil => simp
    | cons l w ih =>
      rw [wordDegree_cons, sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        sum_single_index rfl, ih]
      simp [add_comm]
  refine ⟨w, ⟨w.attach.map fun l => ⟨l.1, hmem l.1 l.2⟩, ?_, by simp [List.map_map,
    Function.comp_def]⟩, rfl⟩
  show (w.attach.map _).length ≤ _
  rw [List.length_map, List.length_attach, ← hw, hlen]
  simp

end Canon.RootDatum.TriangularModel.Pos

end
