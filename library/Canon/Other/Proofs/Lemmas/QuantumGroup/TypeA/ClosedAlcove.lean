import Canon.Other.Proofs.Lemmas.QuantumGroup.Alcove.Walls
import Canon.Other.Proofs.Lemmas.QuantumGroup.LinkedWeylModule
import Canon.Other.Proofs.Lemmas.QuantumGroup.QuantumDimensionFormula
import Canon.Other.Proofs.Lemmas.QuantumGroup.RMatrixEveryParameter.Monodromy
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylCharacterTypeA
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The closed alcove of type A

In type `A m` let `ℓ` be the order of `ζ²`, greater than `m`. The dominant weights `n` with
`∑ i, n i + m ≤ ℓ` are those of the closure of the fundamental alcove. Such a weight is alone in
its orbit among the dominant weights below it, so its Weyl module is simple and tilting, and the
trace of `K_{2ρ}` on it vanishes exactly on the upper wall `∑ i, n i + m = ℓ`.

## Main statements

* `Canon.CartanDatum.TypeA.eq_of_mem_affineWeylGroup_of_sum_le`
* `Canon.LusztigSpecialisation.TypeA.isSimpleModule_weylModule_of_sum_add_le`
* `Canon.LusztigSpecialisation.TypeA.isHighestWeightTilting_weylModule_of_sum_add_le`
* `Canon.LusztigSpecialisation.TypeA.trace_pivotalElement_weylModule_eq_zero_iff`
-/

noncomputable section

open Finsupp

namespace Canon.CartanDatum

namespace TypeA

variable {m : ℕ}

/-- The coordinates of the projection of a tuple add up to the difference of its ends. -/
lemma sum_proj (x : Fin (m + 1) → ℤ) : ∑ j, proj x j = x 0 - x (Fin.last m) := by
  have h := proj_eq_iff.1 (proj_sect (proj x)) 0
  have h0 : sect (proj x) 0 = ∑ j, proj x j := by
    simp [sect]
  have hl : sect (proj x) (Fin.last m) = 0 := by
    show (∑ j : Fin m, if (Fin.last m : ℕ) ≤ j then proj x j else 0) = 0
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [if_neg]
    simp
  rw [h0, hl] at h
  linarith

/-- The tuple over a weight with non-negative coordinates has entries between zero and their
sum. -/
lemma sect_nonneg_le {z : Fin m → ℤ} (hz : ∀ i, 0 ≤ z i) (p : Fin (m + 1)) :
    0 ≤ sect z p ∧ sect z p ≤ ∑ i, z i := by
  show 0 ≤ (∑ j : Fin m, if (p : ℕ) ≤ j then z j else 0) ∧
    (∑ j : Fin m, if (p : ℕ) ≤ j then z j else 0) ≤ ∑ i, z i
  exact ⟨Finset.sum_nonneg fun i _ => by split_ifs <;> simp [hz i],
    Finset.sum_le_sum fun i _ => by split_ifs <;> simp [hz i]⟩

/-- On a weight with non-negative coordinates every coordinate of every conjugate is bounded by
their sum. -/
lemma abs_weylGroup_apply_le {z : Fin m → ℤ} (hz : ∀ i, 0 ≤ z i)
    {w : (Fin m → ℤ) ≃ₗ[ℤ] (Fin m → ℤ)} (hw : w ∈ (typeA m).weightLattice.weylGroup) (i : Fin m) :
    |w z i| ≤ ∑ i, z i := by
  obtain ⟨σ, rfl⟩ : w ∈ (act (m := m)).range := by rwa [range_act]
  rw [← proj_sect z, act_proj, proj_apply, proj_sect]
  exact abs_sub_le_of_nonneg_of_le (sect_nonneg_le hz _).1 (sect_nonneg_le hz _).2
    (sect_nonneg_le hz _).1 (sect_nonneg_le hz _).2

/-- On a weight with non-negative coordinates the coordinates of every conjugate add up to at
most their sum. -/
lemma abs_sum_weylGroup_le {z : Fin m → ℤ} (hz : ∀ i, 0 ≤ z i)
    {w : (Fin m → ℤ) ≃ₗ[ℤ] (Fin m → ℤ)} (hw : w ∈ (typeA m).weightLattice.weylGroup) :
    |∑ i, w z i| ≤ ∑ i, z i := by
  obtain ⟨σ, rfl⟩ : w ∈ (act (m := m)).range := by rwa [range_act]
  rw [← proj_sect z, act_proj, sum_proj, proj_sect]
  exact abs_sub_le_of_nonneg_of_le (sect_nonneg_le hz _).1 (sect_nonneg_le hz _).2
    (sect_nonneg_le hz _).1 (sect_nonneg_le hz _).2

/-- The coordinates of a simple root add up to a non-negative number. -/
lemma sum_weightLattice_root_nonneg (j : Fin m) :
    0 ≤ ∑ i, (typeA m).weightLattice.root j i := by
  have h : proj (root j) = (typeA m).weightLattice.root j := by
    funext i
    show _ = CartanMatrix.A m i j
    simp only [root, proj_apply, Pi.sub_apply, Pi.single_apply, CartanMatrix.A, Matrix.of_apply,
      Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> omega
  rw [← h, sum_proj]
  have := j.isLt
  simp only [root, Pi.sub_apply, Pi.single_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ,
    Fin.val_zero, Fin.val_last]
  split_ifs <;> first | omega | contradiction

/-- A weight above another one in the root order has the greater sum of coordinates. -/
lemma sum_rootHom_nonneg {x : Fin m →₀ ℤ} (hx : 0 ≤ x) :
    0 ≤ ∑ i, (typeA m).weightLattice.rootHom x i := by
  simp only [RootDatum.rootHom, linearCombination_apply, Finsupp.sum_fintype, zero_smul,
    implies_true, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_nonneg fun j _ => by
    rw [← Finset.mul_sum]
    exact mul_nonneg (hx j) (sum_weightLattice_root_nonneg j)

/-- The symmetrisers of type `A` have greatest common divisor one. -/
lemma symmetriserGcd_typeA [NeZero m] : (typeA m).symmetriserGcd = 1 :=
  Nat.dvd_one.1 ((typeA m).symmetriserGcd_dvd 0)

/-- The function of the upper wall, minus the sum of the coordinates, is a coordinate of a
conjugate. -/
lemma exists_weylGroup_apply_zero_eq [NeZero m] :
    ∃ w ∈ (typeA m).weightLattice.weylGroup, ∀ z : Fin m → ℤ, w z 0 = -∑ i, z i := by
  set σ : Equiv.Perm (Fin (m + 1)) :=
    Equiv.swap 1 (Fin.last m) * Equiv.swap 0 (Fin.last m) with hσ
  have h1 : (0 : Fin (m + 1)) ≠ 1 := by simp
  have h2 : (0 : Fin (m + 1)) ≠ Fin.last m := by simp [Fin.ext_iff, (NeZero.ne m).symm]
  have h3 : σ.symm (0 : Fin m).castSucc = Fin.last m := by
    rw [Equiv.symm_apply_eq]
    simp [hσ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]
  have h4 : σ.symm (0 : Fin m).succ = 0 := by
    rw [Equiv.symm_apply_eq, Fin.succ_zero_eq_one']
    simp [hσ, Equiv.Perm.mul_apply]
  refine ⟨act σ, range_act.le ⟨σ, rfl⟩, fun z => ?_⟩
  rw [← proj_sect z, act_proj, sum_proj, proj_apply]
  simp only [Function.comp_apply, h3, h4, neg_sub]

/-- Two strictly dominant weights of the closed alcove conjugate under the affine Weyl group are
equal. -/
theorem eq_of_mem_affineWeylGroup_of_sum_le [NeZero m] {l : ℕ} (hl : m < reducedOrder l)
    {x y : Fin m → ℤ} (hx : ∀ i, 0 < x i) (hxl : ∑ i, x i ≤ reducedOrder l) (hy : ∀ i, 0 < y i)
    (hyl : ∑ i, y i ≤ reducedOrder l) {a : (Fin m → ℤ) ≃ᵃ[ℤ] (Fin m → ℤ)}
    (ha : a ∈ (typeA m).affineWeylGroup l) (e : a x = y) : x = y := by
  set D := typeA m
  have hD : D.IsFiniteType := isFiniteType
  obtain ⟨w₀, hw₀, htop⟩ := exists_weylGroup_apply_zero_eq (m := m)
  let W : Option (Fin m) → (Fin m → ℤ) ≃ₗ[ℤ] (Fin m → ℤ) := fun v => v.elim w₀ fun _ => 1
  let i : Option (Fin m) → Fin m := fun v => v.elim 0 id
  let c : Option (Fin m) → ℤ := fun v => v.elim (-(reducedOrder l : ℤ)) fun _ => 0
  have hW : ∀ v, W v ∈ D.weightLattice.weylGroup := by
    rintro (_ | j)
    · exact hw₀
    · exact one_mem _
  have hc : ∀ v, (D.translationMultiple l (i v) : ℤ) ∣ c v := by
    rintro (_ | j)
    · simp [c, i, D, translationMultiple_typeA]
    · exact dvd_zero _
  have hwall : ∀ z : Fin m → ℤ, ((∀ v, c v < W v z (i v)) ↔
      (∀ j, 0 < z j) ∧ ∑ j, z j < reducedOrder l) := fun z => by
    simp [W, i, c, Option.forall, htop, and_comm]
  have hwall' : ∀ z : Fin m → ℤ, (∀ j, 0 < z j) → (∑ j, z j) ≤ reducedOrder l →
      ∀ v, c v ≤ W v z (i v) := by
    rintro z hz hzl (_ | j)
    · simpa [W, i, c, htop] using hzl
    · exact (hz j).le
  have hρ : (∀ j, 0 < D.weylVector j) ∧ ∑ j, D.weylVector j < reducedOrder l := by
    simpa [weylVector] using hl
  have habs : ∀ z : Fin m → ℤ, (∀ j, 0 < z j) → ∑ j, z j < reducedOrder l →
      ∀ w ∈ D.weightLattice.weylGroup, ∀ j, |w z j| < D.translationMultiple l j :=
    fun z hz hzl w hw j => by
      rw [translationMultiple_typeA]
      exact (abs_weylGroup_apply_le (fun i => (hz i).le) hw j).trans_lt hzl
  have huniq : ∀ b ∈ D.affineWeylGroup l, (∀ v, c v < W v (b D.weylVector) (i v)) → b = 1 :=
    fun b hb hin => hD.eq_one_of_mem_affineWeylGroup_of_abs_lt hρ.1 ((hwall _).1 hin).1
      (habs _ hρ.1 hρ.2) (habs _ ((hwall _).1 hin).1 ((hwall _).1 hin).2) hb rfl
  -- the distance from the interior point `ρ`
  set E : (Fin m → ℤ) → ℤ := fun z => D.weightExponent z z
  obtain ⟨hle₁, heq⟩ := hD.weightExponent_sub_le_of_walls hW hc ((hwall _).2 hρ) huniq
    (hwall' x hx hxl) (inv_mem ha)
  have hle₂ := (hD.weightExponent_sub_le_of_walls hW hc ((hwall _).2 hρ) huniq
    (hwall' y hy hyl) ha).1
  have e₁ : E (a⁻¹ D.weylVector - x) = E (D.weylVector - y) := by
    rw [← e]
    conv_rhs => rw [← a.apply_symm_apply D.weylVector]
    exact (hD.weightExponent_sub_affineWeylGroup ha _ _).symm
  have e₂ : E (a D.weylVector - y) = E (D.weylVector - x) := by
    rw [← e]
    exact hD.weightExponent_sub_affineWeylGroup ha _ _
  have hfix : ∀ b ∈ Subgroup.closure
      {r | ∃ v, W v x (i v) = c v ∧ r = D.wallReflection (W v) (i v) (c v)}, b x = x := by
    intro b hb
    induction hb using Subgroup.closure_induction with
    | mem r hr =>
      obtain ⟨v, hv, rfl⟩ := hr
      rw [wallReflection_apply, hv, sub_self, zero_smul, sub_zero]
    | one => rfl
    | mul b d _ _ hb hd => exact (congrArg b hd).trans hb
    | inv b _ hb => exact (congrArg b.symm hb.symm).trans (b.symm_apply_apply x)
  have hinv : a⁻¹ x = x := hfix _ (heq (le_antisymm
    (e₁.trans_le (hle₂.trans_eq e₂)) hle₁))
  calc x = a (a⁻¹ x) := (a.apply_symm_apply x).symm
    _ = y := by rw [hinv, e]

/-- Inside the upper wall the Weyl product does not vanish. -/
theorem weylProduct_ne_zero_of_sum_lt {k : Type*} [Field k] {ζ : kˣ} {x : Fin m → ℤ}
    (hx : ∀ i, 0 < x i) (hxl : ∑ i, x i < orderOf (ζ ^ 2)) :
    (typeA m).weylProduct ζ x ≠ 0 := fun h => by
  obtain ⟨β, ⟨⟨g, hg, j, hj⟩, hβ⟩, hdvd⟩ := isFiniteType.weylProduct_eq_zero_iff x |>.1 h
  obtain ⟨w, hw, -, hp⟩ := exists_weight_companion hg
  have hwi : (typeA m).weightPairing x β = w⁻¹ x j := by
    conv_lhs => rw [← hj, show x = w (w⁻¹ x) from (w.apply_symm_apply x).symm, hp]
    simp [weightPairing, typeA]
  have hpos : 0 < (typeA m).weightPairing x β := by
    have hβ0 : β ≠ 0 := fun e => by
      rw [e] at hj
      simp at hj
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hβ0
    rw [weightPairing, linearCombination_apply,
      Finsupp.sum_fintype _ _ fun i => by simp]
    refine Finset.sum_pos' (fun i _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩
    · exact mul_nonneg (hβ i) (mul_nonneg (Int.natCast_nonneg _) (hx i).le)
    · exact mul_pos (lt_of_le_of_ne (hβ i) (Ne.symm hi)) (by simpa [typeA] using hx i)
  have hlt := (abs_weylGroup_apply_le (fun i => (hx i).le) (inv_mem hw) j).trans_lt hxl
  rw [← hwi, abs_of_pos hpos] at hlt
  exact hlt.not_ge (Int.le_of_dvd hpos hdvd)

end TypeA

end Canon.CartanDatum

namespace Canon.LusztigSpecialisation.TypeA

open CartanDatum CartanDatum.TypeA

variable {m : ℕ} [NeZero m]

section

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {ζ : kˣ} {n : Fin m → ℕ}

/-- The Weyl module of a weight of the closed alcove of type A is simple. -/
theorem isSimpleModule_weylModule_of_sum_add_le (hl : m < orderOf (ζ ^ 2))
    (hn : ∑ i, n i + m ≤ orderOf (ζ ^ 2)) :
    IsSimpleModule (LusztigSpecialisation (typeA m) ζ) (WeylModule (typeA m) ζ n) := by
  have hD : (typeA m).IsFiniteType := CartanDatum.TypeA.isFiniteType
  obtain ⟨s₀, hs₀⟩ := IsAlgClosed.exists_pow_nat_eq (ζ : k) (typeA m).weightDenominator_pos
  have hs0 : s₀ ≠ 0 := fun e => ζ.ne_zero
    (by rw [← hs₀, e, zero_pow (typeA m).weightDenominator_pos.ne'])
  have hs : Units.mk0 s₀ hs0 ^ (typeA m).weightDenominator = ζ := Units.ext (by simpa using hs₀)
  obtain ⟨word, hword⟩ := hD.exists_isLongestWord
  have := fun ν => finiteDimensional_weylModule (ζ := ζ) (n := ν) hD
  refine isSimpleModule_weylModule_of_linked (word := word) hD n hs
    (fun ν => exists_isRMatrixAction_commute_monodromy hD hword hs (isTypeOne_weylModule _ ζ n)
      (isTypeOne_weylModule _ ζ ν)) ?_
  rintro μ x hμ hx hxe ⟨a, ha, e⟩
  rw [symmetriserGcd_typeA, pow_one] at ha
  have hr : reducedOrder (orderOf ζ) = orderOf (ζ ^ 2) := (orderOf_pow' ζ two_ne_zero).symm
  have hμ0 : ∀ i, 0 ≤ μ i := hμ
  have hsum : ∑ i, μ i + m ≤ (orderOf (ζ ^ 2) : ℤ) := by
    have h1 := congrArg (fun z : Fin m → ℤ => ∑ i, z i) hxe
    simp only [Pi.add_apply, Finset.sum_add_distrib] at h1
    have h2 := sum_rootHom_nonneg hx
    have h3 : (∑ i, (n i : ℤ)) + m ≤ orderOf (ζ ^ 2) := by exact_mod_cast hn
    linarith
  refine (add_right_cancel (eq_of_mem_affineWeylGroup_of_sum_le (hr.symm ▸ hl)
    (fun i => by simp [CartanDatum.weylVector]) ?_
    (fun i => by simp [CartanDatum.weylVector]; linarith [hμ0 i])
    ?_ ha e)).symm
  · simp [CartanDatum.weylVector, Finset.sum_add_distrib, hr]
    exact_mod_cast hn
  · simpa [CartanDatum.weylVector, Finset.sum_add_distrib, hr] using hsum

/-- The Weyl module of a weight of the closed alcove of type A is the indecomposable tilting
module of its highest weight. -/
theorem isHighestWeightTilting_weylModule_of_sum_add_le (hl : m < orderOf (ζ ^ 2))
    (hn : ∑ i, n i + m ≤ orderOf (ζ ^ 2)) :
    IsHighestWeightTilting (typeA m) ζ (WeylModule (typeA m) ζ n) n := by
  refine isHighestWeightTilting_weylModule_of_isSimpleModule CartanDatum.TypeA.isFiniteType n
    (isSimpleModule_weylModule_of_sum_add_le hl hn) fun p ⟨w, hw, hp⟩ =>
      isSimpleModule_weylModule_of_sum_add_le hl (le_trans ?_ hn)
  have h : |∑ i, w (fun i => (n i : ℤ)) i| ≤ ∑ i, (n i : ℤ) :=
    abs_sum_weylGroup_le (fun i => Int.natCast_nonneg _) hw
  have e : ∑ i, (p i : ℤ) = -∑ i, w (fun i => (n i : ℤ)) i := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      have := congrFun hp i
      simpa using this.symm
  have h' : (∑ i, (p i : ℤ)) ≤ ∑ i, (n i : ℤ) := e ▸ (neg_le_abs _).trans h
  have : ∑ i, p i ≤ ∑ i, n i := by exact_mod_cast h'
  omega

end

variable {k : Type*} [Field k] [CharZero k] {ζ : kˣ} {n : Fin m → ℕ}

/-- In the closed alcove of type A the trace of `K_{2ρ}` on a Weyl module vanishes exactly on the
upper wall. -/
theorem trace_pivotalElement_weylModule_eq_zero_iff (hl : m < orderOf (ζ ^ 2))
    (hn : ∑ i, n i + m ≤ orderOf (ζ ^ 2)) :
    LinearMap.trace k (WeylModule (typeA m) ζ n)
        (Algebra.lsmul k k (WeylModule (typeA m) ζ n) (pivotalElement (typeA m) ζ)) = 0 ↔
      ∑ i, n i + m = orderOf (ζ ^ 2) := by
  have hD : (typeA m).IsFiniteType := CartanDatum.TypeA.isFiniteType
  have hw := trace_pivotalElement_mul_weylProduct ζ hD n
  have hρ : (typeA m).weylProduct ζ (typeA m).weylVector ≠ 0 :=
    weylProduct_ne_zero_of_sum_lt (fun i => by simp [CartanDatum.weylVector])
      (by simpa [CartanDatum.weylVector] using hl)
  set x : Fin m → ℤ := (fun i => (n i : ℤ)) + (typeA m).weylVector with hxdef
  have hx : ∀ i, 0 < x i := fun i => by simp [hxdef, CartanDatum.weylVector]
  have hxs : ∑ i, x i = ((∑ i, n i + m : ℕ) : ℤ) := by
    simp [hxdef, CartanDatum.weylVector, Finset.sum_add_distrib]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine hn.eq_or_lt.resolve_right fun hlt => weylProduct_ne_zero_of_sum_lt (ζ := ζ) hx
      (by rw [hxs]; exact_mod_cast hlt) ?_
    rw [← hw, h, zero_mul]
  · refine (mul_eq_zero.1 (hw.trans ?_)).resolve_right hρ
    obtain ⟨w, hw, htop⟩ := exists_weylGroup_apply_zero_eq (m := m)
    refine hD.weylProduct_eq_zero_of_dvd_apply symmetriserGcd_typeA hw (i := 0) ?_
    rw [translationMultiple_typeA, show reducedOrder (orderOf ζ) = orderOf (ζ ^ 2) from
      (orderOf_pow' ζ two_ne_zero).symm]
    rw [htop, hxs, h, dvd_neg]

end Canon.LusztigSpecialisation.TypeA

end
