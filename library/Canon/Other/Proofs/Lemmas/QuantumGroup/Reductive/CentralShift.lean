import Canon.Other.Proofs.Lemmas.QuantumGroup.Reductive.Restriction
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylDenominator
import Canon.Other.Proofs.QuantumGroup.IntegralRepresentation
import Canon.Other.Proofs.QuantumGroup.RootDatum.Reductive
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# A positive definite shift of a braiding form

A braiding form of a reductive root datum is positive on the span of the roots, but may be
indefinite on the weights on which every coroot vanishes. Shifting a weight by such a central
weight, linearly in it, makes the form positive definite.

## Main statements

* `Canon.RootDatum.exists_root_functional`: a functional that grows along every simple root.
* `Canon.RootDatum.IsBraidingForm.exists_central_shift`
-/

noncomputable section

open Finsupp Matrix Module

namespace Canon

variable {I : Type*} {D : CartanDatum I} {X : Type*} [AddCommGroup X] {R : RootDatum D X}

/-- In finite type some integral functional takes a fixed positive multiple of `2 d d_i` at the
simple root `α_i`. -/
theorem RootDatum.exists_root_functional (R : RootDatum D X) (hD : D.IsFiniteType) (d : ℕ) :
    ∃ (f : X →ₗ[ℤ] ℤ) (M : ℤ), 0 < M ∧ ∀ i, f (R.root i) = M * (2 * (d * D.d i)) := by
  obtain ⟨m, hm, hsurj⟩ := hD.exists_smul_eq_rootHom
  obtain ⟨p, hp⟩ := hsurj (fun _ => 2 * m)
  refine ⟨linearCombination ℤ (fun j => ((d * D.d j : ℤ)) • R.coroot j) p, m * m,
    mul_self_pos.2 hm, fun i => ?_⟩
  have key : ∀ p : I →₀ ℤ, linearCombination ℤ (fun j => ((d * D.d j : ℤ)) • R.coroot j) p
      (R.root i) = d * D.d i * D.weightLattice.rootHom p i := fun p => by
    induction p using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, Pi.add_apply, ha, hb, mul_add]
    | single j n =>
      rw [linearCombination_single, D.weightLattice.rootHom_single]
      have := D.symmetrizable j i
      simp only [LinearMap.smul_apply, smul_eq_mul, R.coroot_root, Pi.smul_apply,
        CartanDatum.weightLattice]
      linear_combination (n * (d : ℤ)) * this
  rw [key, hp]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

namespace RootDatum.IsBraidingForm

variable {d : ℕ} {b : X →ₗ[ℤ] X →ₗ[ℤ] ℤ} (hb : R.IsBraidingForm d b)

include hb in
/-- The form against a combination of roots. -/
theorem rootHom_left (p : I →₀ ℤ) (μ : X) :
    b (R.rootHom p) μ = d * linearCombination ℤ (fun i => (D.d i : ℤ) * R.coroot i μ) p := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add a a' ha ha' => simp only [map_add, LinearMap.add_apply, ha, ha', mul_add]
  | single i n =>
    rw [R.rootHom_single, map_smul, LinearMap.smul_apply, hb.root_left, linearCombination_single]
    simp only [smul_eq_mul]
    ring

include hb in
/-- On combinations of roots the form is `d` times that of the Cartan datum. -/
theorem rootHom_rootHom (p p' : I →₀ ℤ) :
    b (R.rootHom p) (R.rootHom p') = d * D.form p p' := by
  induction p' using Finsupp.induction_linear with
  | zero => simp
  | add a a' ha ha' => simp only [map_add, ha, ha', mul_add]
  | single j n =>
    rw [R.rootHom_single, map_smul, hb.rootHom_left, smul_eq_mul]
    induction p using Finsupp.induction_linear with
    | zero => simp
    | add a a' ha ha' => simp only [map_add, LinearMap.add_apply, mul_add, ha, ha']
    | single i m =>
      rw [linearCombination_single, D.form_single, CartanDatum.dot, R.coroot_root]
      simp only [smul_eq_mul]
      ring

end RootDatum.IsBraidingForm

/-- Every functional has a non-zero multiple, by one fixed number, in the image of the form. -/
theorem exists_smul_mem_range_of_injective {b : X →ₗ[ℤ] X →ₗ[ℤ] ℤ} (hbn : Function.Injective b)
    [Module.Free ℤ X] [Module.Finite ℤ X] :
    ∃ N : ℤ, 0 < N ∧ ∀ φ : X →ₗ[ℤ] ℤ, ∃ x, b x = N • φ := by
  classical
  let e := Module.Free.chooseBasis ℤ X
  set B : Matrix _ _ ℤ := Matrix.of fun i j => b (e i) (e j) with hB
  have hmul : ∀ (v : Module.Free.ChooseBasisIndex ℤ X → ℤ) j,
      b (e.equivFun.symm v) (e j) = (v ᵥ* B) j := fun v j => by
    rw [e.equivFun_symm_apply]
    simp [Matrix.vecMul, dotProduct, hB]
  have hdet : B.det ≠ 0 := fun h => by
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h
    have : b (e.equivFun.symm v) = 0 := e.ext fun j => by rw [hmul, hv0]; rfl
    exact hv (e.equivFun.symm.injective ((hbn (this.trans (map_zero b).symm)).trans
      (map_zero _).symm))
  refine ⟨B.det * B.det, mul_self_pos.2 hdet, fun φ =>
    ⟨e.equivFun.symm ((B.det • fun j => φ (e j)) ᵥ* B.adjugate), e.ext fun j => ?_⟩⟩
  rw [hmul, Matrix.vecMul_vecMul, Matrix.adjugate_mul, Matrix.vecMul_smul, Matrix.vecMul_one]
  simp [mul_assoc]

/-- A non-degenerate braiding form of a reductive root datum becomes positive definite, and stays
symmetric, after a shift linear in the weight by weights on which every coroot vanishes. -/
theorem RootDatum.IsBraidingForm.exists_central_shift {d : ℕ} {b : X →ₗ[ℤ] X →ₗ[ℤ] ℤ}
    (hb : R.IsBraidingForm d b) (hbn : Function.Injective b) (hR : R.IsReductive) :
    ∃ c : X →ₗ[ℤ] X, (∀ i x, R.coroot i (c x) = 0) ∧
      (∀ x y, b (x + c x) y = b (y + c y) x) ∧ ∀ x, x ≠ 0 → 0 < b (x + c x) x := by
  classical
  have := hR.free
  have := hR.finite
  have hD := hR.finiteType
  obtain ⟨m, hm, hsurj⟩ := hD.exists_smul_eq_rootHom
  choose p hp using fun x => hsurj (WeightRepresentation.corootValues R x)
  let π : X →ₗ[ℤ] I →₀ ℤ :=
    { toFun := p
      map_add' := fun x y => hD.rootHom_injective (by rw [map_add, hp, hp, hp, map_add, smul_add])
      map_smul' := fun r x => hD.rootHom_injective (by
        rw [RingHom.id_apply, map_smul, hp, hp, map_smul, smul_comm]) }
  let Z : X →ₗ[ℤ] X := m • LinearMap.id - R.rootHom ∘ₗ π
  have hZdef : ∀ x, Z x = m • x - R.rootHom (π x) := fun x => rfl
  have hZ : ∀ i x, R.coroot i (Z x) = 0 := fun i x => by
    have h₁ := congrFun (WeightRepresentation.corootValues_rootHom (R := R) (π x)) i
    rw [WeightRepresentation.corootValues_apply] at h₁
    have h₂ : D.weightLattice.rootHom (π x) i = m • R.coroot i x := congrFun (hp x) i
    rw [hZdef, map_sub, map_smul, h₁, h₂, sub_self]
  have hZroot : ∀ i, Z (R.root i) = 0 := fun i => by
    have h : π (R.root i) = single i m := hD.rootHom_injective (by
      change D.weightLattice.rootHom (p _) = _
      rw [hp, D.weightLattice.rootHom_single, WeightRepresentation.corootValues_root])
    rw [hZdef, h, R.rootHom_single, sub_self]
  have horth : ∀ q x, b (R.rootHom q) (Z x) = 0 := fun q x => by
    rw [hb.rootHom_left]
    simp [hZ, linearCombination_apply]
  have hsplit : ∀ x, m * (m * b x x) = d * D.form (π x) (π x) + b (Z x) (Z x) := fun x => by
    have e : m • x = R.rootHom (π x) + Z x := by rw [hZdef]; abel
    calc m * (m * b x x) = b (m • x) (m • x) := by simp
      _ = _ := by
        rw [e]
        simp only [map_add, LinearMap.add_apply, hb.symm (Z x) (R.rootHom (π x)), horth,
          hb.rootHom_rootHom]
        ring
  obtain ⟨N, hN, hrange⟩ := exists_smul_mem_range_of_injective hbn
  let e := Module.Free.chooseBasis ℤ X
  set C : ℤ := ∑ i, ∑ j, |b (e i) (e j)| with hC
  let E : X →ₗ[ℤ] X →ₗ[ℤ] ℤ := LinearMap.mk₂ ℤ (fun z z' => e.equivFun z ⬝ᵥ e.equivFun z')
    (fun _ _ _ => by simp [add_dotProduct])
    (fun _ _ _ => by simp [dotProduct, Finset.mul_sum, mul_assoc])
    (fun _ _ _ => by simp [dotProduct_add])
    (fun _ _ _ => by simp [dotProduct, Finset.mul_sum, mul_left_comm])
  have hEnn : ∀ z, 0 ≤ E z z := fun z => Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hEpos : ∀ z, z ≠ 0 → 0 < E z z := fun z hz => by
    refine (hEnn z).lt_of_ne fun h => hz (e.equivFun.injective ?_)
    rw [map_zero]
    exact funext fun k => mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg
      fun l _ => mul_self_nonneg (e.equivFun z l)).1 h.symm k (Finset.mem_univ k))
  have hbound : ∀ z, -(C * E z z) ≤ b z z := fun z => by
    have hexp : b z z = ∑ i, ∑ j, e.equivFun z i * (e.equivFun z j * b (e i) (e j)) := by
      conv_lhs => rw [← e.sum_equivFun z]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hexp, hC, Finset.sum_mul, neg_le, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have hle : ∀ k, e.equivFun z k * e.equivFun z k ≤ E z z := fun k =>
      Finset.single_le_sum (f := fun k => e.equivFun z k * e.equivFun z k)
        (fun l _ => mul_self_nonneg _) (Finset.mem_univ k)
    have h₁ : |e.equivFun z i * e.equivFun z j| ≤ E z z := by
      have h₃ := hle i
      have h₄ := hle j
      have h₅ := mul_self_nonneg (e.equivFun z i - e.equivFun z j)
      have h₆ := mul_self_nonneg (e.equivFun z i + e.equivFun z j)
      exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
    calc -(e.equivFun z i * (e.equivFun z j * b (e i) (e j)))
        ≤ |e.equivFun z i * e.equivFun z j * b (e i) (e j)| := by
          rw [← mul_assoc]; exact neg_le_abs _
      _ ≤ |b (e i) (e j)| * E z z := by
          rw [abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_left h₁ (abs_nonneg _)
  set t : ℤ := C + 1 with ht
  choose u hu using fun x => hrange (t • (E (Z x)).comp Z)
  let c : X →ₗ[ℤ] X :=
    { toFun := u
      map_add' := fun x y => hbn (by
        rw [map_add, hu, hu, hu, map_add, map_add, LinearMap.add_comp, smul_add, smul_add])
      map_smul' := fun r x => hbn (by
        rw [RingHom.id_apply, map_smul, hu, hu, map_smul, map_smul, LinearMap.smul_comp,
          smul_comm t, smul_comm N]) }
  have hc : ∀ x y, b (c x) y = N * (t * E (Z x) (Z y)) := fun x y => by
    change b (u x) y = _
    simpa using LinearMap.congr_fun (hu x) y
  refine ⟨c, fun i x => ?_, fun x y => ?_, fun x hx => ?_⟩
  · have h := hb.root_left i (c x)
    rw [hb.symm, hc, hZroot] at h
    simp only [map_zero, mul_zero] at h
    rcases mul_eq_zero.1 h.symm with h' | h'
    · exact absurd h' (by exact_mod_cast hb.pos.ne')
    · exact (mul_eq_zero.1 h').resolve_left (by exact_mod_cast (D.d_pos i).ne')
  · rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hc, hc, hb.symm x y,
      show E (Z x) (Z y) = E (Z y) (Z x) from dotProduct_comm _ _]
  · rw [map_add, LinearMap.add_apply, hc]
    have h₀ := hsplit x
    have hC0 : 0 ≤ C := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
    have hform : 0 ≤ D.form (π x) (π x) := by
      rcases eq_or_ne (π x) 0 with h | h
      · simp [h]
      · exact (hD.2 _ h).le
    have hd : (0 : ℤ) < d := by exact_mod_cast hb.pos
    have hmm : 1 ≤ m * m := mul_self_pos.2 hm
    refine pos_of_mul_pos_right (b := b x x + N * (t * E (Z x) (Z x))) ?_ (mul_self_nonneg m)
    rw [mul_add, mul_assoc m m (b x x), h₀]
    rcases eq_or_ne (Z x) 0 with hz | hz
    · have hπ : π x ≠ 0 := fun h => by
        rw [hZdef, h, map_zero, sub_zero] at hz
        exact hx (smul_right_injective X hm (hz.trans (smul_zero m).symm))
      have := mul_pos hd (hD.2 _ hπ)
      simp only [hz, map_zero, mul_zero, add_zero]
      exact this
    · have h₁ := hbound (Z x)
      have h₂ := hEpos _ hz
      have h₃ : t * E (Z x) (Z x) ≤ m * m * (N * (t * E (Z x) (Z x))) := by
        rw [← mul_assoc (m * m) N]
        exact le_mul_of_one_le_left (mul_nonneg (by omega) h₂.le)
          (one_le_mul_of_one_le_of_one_le hmm hN)
      rw [ht] at h₃ ⊢
      nlinarith [mul_nonneg hd.le hform]

end Canon

end
