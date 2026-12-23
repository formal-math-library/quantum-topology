import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylDenominator
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Antisymmetric elements of the group ring of the weight lattice

An element that changes sign under every simple reflection and whose only strictly dominant term is
`e^t` is the alternating sum of `t`.
-/

noncomputable section

open Finsupp

namespace Canon

lemma RootDatum.reflection_reflection {I : Type*} {D : CartanDatum I} {X : Type*} [AddCommGroup X]
    (R : RootDatum D X) (i : I) (x : X) : R.reflection i (R.reflection i x) = x :=
  (R.reflection i).symm_apply_apply x

namespace CartanDatum

variable {I : Type*} {D : CartanDatum I}

/-- A simple reflection of the weight lattice has determinant `-1`. -/
lemma det_weightLattice_reflection [Finite I] (D : CartanDatum I) (i : I) :
    (LinearEquiv.det (D.weightLattice.reflection i) : ℤ) = -1 := by
  classical
  cases nonempty_fintype I
  rw [LinearEquiv.coe_det, ← LinearMap.det_toMatrix']
  have e : LinearMap.toMatrix' (D.weightLattice.reflection i).toLinearMap =
      1 + Matrix.replicateCol Unit (fun k => -D.a k i) *
        Matrix.replicateRow Unit (Pi.single i (1 : ℤ)) := by
    ext k l
    rw [LinearMap.toMatrix'_apply]
    show D.weightLattice.reflection i (Pi.single l 1) k = _
    rw [RootDatum.reflection_apply]
    show (Pi.single l 1 : I → ℤ) k - (Pi.single l 1 : I → ℤ) i * D.a k i = _
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.replicateCol_apply,
      Matrix.replicateRow_apply, Finset.univ_unique, Finset.sum_singleton, Matrix.one_apply,
      Pi.single_apply]
    by_cases hk : k = l
    · subst hk
      by_cases hi : i = k
      · subst hi; simp; ring
      · simp [hi, Ne.symm hi]
    · by_cases hi : i = l
      · subst hi; simp [hk]
      · simp [hk, hi, Ne.symm hi]
  rw [e, Matrix.det_one_add_replicateCol_mul_replicateRow]
  simp [D.a_self]

lemma coeff_apply_of_antisymmetric [Finite I] {x : AddMonoidAlgebra ℤ (I → ℤ)}
    (hx : ∀ i μ, x.coeff (D.weightLattice.reflection i μ) = -x.coeff μ)
    {g : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)} (hg : g ∈ D.weightLattice.weylGroup) (μ : I → ℤ) :
    x.coeff (g μ) = (LinearEquiv.det g : ℤ) * x.coeff μ := by
  induction hg using Subgroup.closure_induction generalizing μ with
  | mem g hg =>
    obtain ⟨i, rfl⟩ := hg
    rw [det_weightLattice_reflection, hx, neg_one_mul]
  | one => simp
  | mul a b _ _ ha hb =>
    rw [LinearEquiv.mul_apply, ha, hb, map_mul, Units.val_mul, mul_assoc]
  | inv a _ ha =>
    have e := ha (a⁻¹ μ)
    rw [← LinearEquiv.mul_apply, mul_inv_cancel, LinearEquiv.coe_one, id] at e
    rw [e, map_inv, Int.units_inv_eq_self, ← mul_assoc, ← Units.val_mul, Int.units_mul_self,
      Units.val_one, one_mul]

/-- An antisymmetric element supported below `t`, with coefficient one at `t` and no other
strictly dominant term, is the alternating sum of `t`. -/
lemma IsFiniteType.eq_alternatingSum (h : D.IsFiniteType) {x : AddMonoidAlgebra ℤ (I → ℤ)}
    {t : I → ℤ} (ht : ∀ i, 0 < t i)
    (hx : ∀ i μ, x.coeff (D.weightLattice.reflection i μ) = -x.coeff μ) (h1 : x.coeff t = 1)
    (hbelow : ∀ μ, x.coeff μ ≠ 0 → ∃ η, 0 ≤ η ∧ μ = t - D.weightLattice.rootHom η)
    (hmax : ∀ μ, x.coeff μ ≠ 0 → (∀ i, 0 < μ i) → μ = t) :
    x = D.alternatingSum t := by
  classical
  have := h.1
  have := h.finite_weightLattice_weylGroup
  cases nonempty_fintype D.weightLattice.weylGroup
  have orbit : ∀ (N : ℕ) (η : I →₀ ℤ), 0 ≤ η → (η.sum fun _ n => n).toNat = N →
      x.coeff (t - D.weightLattice.rootHom η) ≠ 0 →
      ∃ g ∈ D.weightLattice.weylGroup, g t = t - D.weightLattice.rootHom η := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
    intro η hη hN hne
    set μ := t - D.weightLattice.rootHom η with hμ
    by_cases hdom : ∀ i, 0 < μ i
    · exact ⟨1, one_mem _, (hmax μ hne hdom).symm⟩
    obtain ⟨i, hi⟩ := not_forall.1 hdom
    have hs : D.weightLattice.reflection i μ = μ - μ i • D.weightLattice.root i :=
      RootDatum.reflection_apply _ _ _
    have hsne : x.coeff (D.weightLattice.reflection i μ) ≠ 0 := by rwa [hx, neg_ne_zero]
    have hneg : μ i < 0 := by
      refine lt_of_le_of_ne (not_lt.1 hi) fun h0 => hne ?_
      have e := hx i μ
      rw [hs, h0, zero_smul, sub_zero] at e
      omega
    obtain ⟨η', hη', e⟩ := hbelow _ hsne
    obtain rfl : η' = η + single i (μ i) := h.rootHom_injective (sub_right_injective (b := t) (by
      show t - _ = t - _
      rw [← e, hs, map_add, RootDatum.rootHom_single, hμ, sub_sub]))
    have hlt : ((η + single i (μ i)).sum fun _ n => n).toNat < N := by
      have h0 : 0 ≤ (η + single i (μ i)).sum fun _ n => n :=
        Finset.sum_nonneg fun j _ => hη' j
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), sum_single_index rfl] at h0 ⊢
      omega
    obtain ⟨g, hg, hgt⟩ := ih _ hlt _ hη' rfl (e ▸ hsne)
    refine ⟨D.weightLattice.reflection i * g, mul_mem (Subgroup.subset_closure ⟨i, rfl⟩) hg, ?_⟩
    rw [LinearEquiv.mul_apply, hgt, ← e, RootDatum.reflection_reflection]
  refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun ν => ?_)
  rw [alternatingSum, finsum_eq_sum_of_fintype, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply]
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hν : ∃ g : D.weightLattice.weylGroup, g.1 t = ν
  · obtain ⟨g, rfl⟩ := hν
    rw [coeff_apply_of_antisymmetric hx g.2, h1, mul_one, Finset.sum_eq_single g]
    · simp
    · intro w _ hw
      refine if_neg fun e => hw ?_
      refine (inv_mul_eq_one.1 (Subtype.ext (h.eq_one_of_apply_eq_self
        (g⁻¹ * w).2 ht ?_))).symm
      rw [Subgroup.coe_mul, Subgroup.coe_inv, LinearEquiv.mul_apply, e, ← LinearEquiv.mul_apply,
        inv_mul_cancel, LinearEquiv.coe_one, id]
    · simp
  · rw [Finset.sum_eq_zero fun w _ => if_neg fun e => hν ⟨w, e⟩]
    by_contra hne
    obtain ⟨η, hη, rfl⟩ := hbelow ν hne
    obtain ⟨g, hg, e⟩ := orbit _ η hη rfl hne
    exact hν ⟨⟨g, hg⟩, e⟩

end CartanDatum

end Canon
