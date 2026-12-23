import Canon.Other.Proofs.Lemmas.QuantumGroup.Alcove.Walls
import Canon.Other.Proofs.Lemmas.QuantumGroup.CoordinateSL.TorusCharacterWeyl
import Canon.Other.Proofs.Lemmas.QuantumGroup.TranslationFold
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeightNorm

/-!
# The extremal term of a fusion product

Let `ν` and `μ = ν + w κ` be weights of a fundamental alcove, with `κ` dominant and `w` in the Weyl
group. The alternating sum over the affine Weyl group of the multiplicities in `V(κ) ⊗ V(ν)` at
the orbit of `μ` is one: no other point of the orbit of `ν + ρ` is as near to `μ + ρ` as `ν + ρ`,
while no weight of `V(κ)` is longer than `w κ`.

## Main statements

* `Canon.CartanDatum.IsWeylCharacter.weightExponent_self_le`
* `Canon.CartanDatum.IsSimple.affineAlternatingSum_tensorMultiplicity_extremal`
-/

noncomputable section

open Finsupp

namespace Canon.CartanDatum

variable {I : Type} [Fintype I] {D : CartanDatum I}

/-- The weights of a Weyl character are no longer than its weight. -/
theorem IsWeylCharacter.weightExponent_self_le {l : I → ℤ} {χ : AddMonoidAlgebra ℤ (I → ℤ)}
    (hχ : D.IsWeylCharacter l χ) {z : I → ℤ} (hz : χ.coeff z ≠ 0) :
    D.weightExponent z z ≤ D.weightExponent l l := by
  have hle := hχ.1.weightForm_self_le_of_below hχ.2.1 (P := fun μ => χ.coeff μ ≠ 0)
    (fun μ i hμ => by
      rwa [coeff_apply_of_invariant (fun i => hχ.weightTransport_eq i)
        (Subgroup.subset_closure ⟨i, rfl⟩)])
    (fun μ hμ => by
      obtain ⟨η, hη, e⟩ := hχ.coeff_self_and_below.2 μ hμ
      exact ⟨η, hη, by rw [e, sub_add_cancel]⟩) hz
  have := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (α := ℚ) D.weightDenominator)
  rw [← weightExponent_cast, ← weightExponent_cast] at this
  exact_mod_cast this

/-- For weights `ν` and `ν + w κ` of a fundamental alcove the alternating sum over the affine Weyl
group of the multiplicities in `V(κ) ⊗ V(ν)` is one at `ν + w κ`. -/
theorem IsSimple.affineAlternatingSum_tensorMultiplicity_extremal (h : D.IsSimple) {l : ℕ}
    {μ ν κ : I → ℤ} (hκ : D.weightLattice.IsDominant κ)
    (hν : ν ∈ D.fundamentalAlcove (reducedOrder l)) (hμ : μ ∈ D.fundamentalAlcove (reducedOrder l))
    {w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)} (hw : w ∈ D.weightLattice.weylGroup) (e : μ = ν + w κ) :
    D.affineAlternatingSum l μ (D.tensorMultiplicity κ ν) = 1 := by
  classical
  have := h.1.finite_weightLattice_weylGroup
  cases nonempty_fintype D.weightLattice.weylGroup
  set x := ν + D.weylVector with hx
  set p := μ + D.weylVector with hp
  -- the walls of the alcove
  obtain ⟨w₀, hw₀, j₀, hiff, -, -⟩ := h.exists_walls l
  let W : Option I → (I → ℤ) ≃ₗ[ℤ] (I → ℤ) := fun v => v.elim w₀ fun _ => 1
  let iv : Option I → I := fun v => v.elim j₀ id
  let c : Option I → ℤ := fun v => v.elim (-(D.translationMultiple l j₀ : ℤ)) fun _ => 0
  have hW : ∀ v, W v ∈ D.weightLattice.weylGroup := by
    rintro (_ | i)
    exacts [hw₀, one_mem _]
  have hc : ∀ v, (D.translationMultiple l (iv v) : ℤ) ∣ c v := by
    rintro (_ | i)
    exacts [(dvd_refl _).neg_right, dvd_zero _]
  have hin : ∀ z : I → ℤ, (∀ v, c v < W v z (iv v)) ↔
      z - D.weylVector ∈ D.fundamentalAlcove (reducedOrder l) := fun z => by
    rw [hiff]
    exact ⟨fun hz => ⟨fun i => hz (some i), hz none⟩, fun hz v => v.rec hz.2 hz.1⟩
  have hbd : ∀ z : I → ℤ, (∀ v, c v < W v z (iv v)) →
      ∀ v ∈ D.weightLattice.weylGroup, ∀ i, |v z i| < D.translationMultiple l i :=
    fun z hz v hv i => by
      have := h.abs_apply_lt_translationMultiple ((hin z).1 hz) hv i
      rwa [sub_add_cancel] at this
  have hxin : ∀ v, c v < W v x (iv v) := (hin x).2 (by rwa [hx, add_sub_cancel_right])
  have hpin : ∀ v, c v < W v p (iv v) := (hin p).2 (by rwa [hp, add_sub_cancel_right])
  have huniq : ∀ a ∈ D.affineWeylGroup l, (∀ v, c v < W v (a x) (iv v)) → a = 1 :=
    fun a ha hay => h.1.eq_one_of_mem_affineWeylGroup_of_abs_lt (x := x) (y := a x)
      (fun i => hxin (some i)) (fun i => hay (some i)) (hbd x hxin) (hbd _ hay) ha rfl
  set χ := D.weylCharacter κ with hχdef
  have hχ : D.IsWeylCharacter κ χ := h.1.weylCharacter_spec hκ
  -- the weight `w κ` is the only one that meets the class of `μ + ρ`
  have honly : ∀ (v : D.weightLattice.weylGroup) (z : I → ℤ), χ.coeff z ≠ 0 →
      z + v.1 x - p ∈ D.affineTranslations l → v = 1 ∧ z = w κ := by
    intro v z hz ht
    set b := AffineEquiv.constVAdd ℤ (I → ℤ) (-(z + v.1 x - p)) * v.1.toAffineEquiv with hb
    have hbm : b ∈ D.affineWeylGroup l :=
      mul_mem (D.constVAdd_mem_affineWeylGroup (neg_mem ht))
        (D.toAffineEquiv_mem_affineWeylGroup v.2)
    have hbx : b x - p = (-1 : ℤ) • z := by
      show -(z + v.1 x - p) + v.1 x - p = _
      module
    have hxp : x - p = (-1 : ℤ) • w κ := by
      rw [hx, hp, e]
      module
    obtain ⟨hle, heq⟩ := h.1.weightExponent_sub_le_of_walls hW hc hxin huniq
      (fun v => (hpin v).le) hbm
    rw [hbx, hxp] at hle heq
    simp only [weightExponent_zsmul_left, weightExponent_zsmul_right,
      h.1.weightExponent_weylGroup hw] at hle heq
    have hmem := heq (le_antisymm (by linarith [hχ.weightExponent_self_le hz]) hle)
    have hempty : {r | ∃ v, W v p (iv v) = c v ∧
        r = D.wallReflection (W v) (iv v) (c v)} = (∅ : Set ((I → ℤ) ≃ᵃ[ℤ] (I → ℤ))) :=
      Set.eq_empty_iff_forall_notMem.2 fun r ⟨v, hv, _⟩ => (hpin v).ne' hv
    rw [hempty, Subgroup.closure_empty, Subgroup.mem_bot] at hmem
    have hv : v.1 = 1 := by
      have hl : b.linear = v.1 := LinearEquiv.ext fun y => rfl
      rw [← hl, hmem]
      rfl
    refine ⟨Subtype.ext hv, ?_⟩
    rw [hmem, AffineEquiv.coe_one, id_eq, hxp] at hbx
    simpa using hbx.symm
  rw [h.1.affineAlternatingSum_tensorMultiplicity κ (fun i => by
    have := hν.1 i
    change 0 < ν i + 1 at this
    show 0 ≤ ν i
    omega), ← hx, ← hp, ← hχdef]
  have hexp : χ * D.alternatingSum x = ∑ z ∈ χ.coeff.support, ∑ v : D.weightLattice.weylGroup,
      AddMonoidAlgebra.single (z + v.1 x) (χ.coeff z * (LinearEquiv.det v.1 : ℤ)) := by
    conv_lhs => rw [← χ.sum_coeff_single]
    rw [alternatingSum, finsum_eq_sum_of_fintype, Finsupp.sum, Finset.sum_mul]
    simp only [Finset.mul_sum, AddMonoidAlgebra.single_mul_single]
  have hone : χ.coeff (w κ) = 1 := by
    rw [coeff_apply_of_invariant (fun i => hχ.weightTransport_eq i) hw]
    exact hχ.coeff_self_and_below.1
  rw [hexp, map_sum, Finset.sum_eq_single (w κ)]
  · rw [map_sum, Finset.sum_eq_single (1 : D.weightLattice.weylGroup)]
    · have hT : w κ + (1 : D.weightLattice.weylGroup).1 x - p ∈ D.affineTranslations l := by
        rw [show w κ + (1 : D.weightLattice.weylGroup).1 x - p = 0 by
          show w κ + x - p = 0
          rw [hx, hp, e]; abel]
        exact zero_mem _
      rw [translationSum_single, if_pos hT, hone]
      simp
    · intro v _ hv
      rw [translationSum_single, if_neg fun ht => hv (honly v _ (by rw [hone]; simp) ht).1]
    · simp
  · intro z hz hne
    rw [map_sum]
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [translationSum_single, if_neg fun ht => hne (honly v z (mem_support_iff.1 hz) ht).2]
  · intro hn
    exact absurd (mem_support_iff.2 (by rw [hone]; simp)) hn

end Canon.CartanDatum

end
