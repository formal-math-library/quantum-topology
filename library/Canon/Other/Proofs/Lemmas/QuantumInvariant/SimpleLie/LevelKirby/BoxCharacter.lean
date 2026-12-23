import Canon.Other.Proofs.Lemmas.QuantumGroup.Alcove.CharacterMatrix
import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelModularity
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.LevelKirby.Root

/-!
# The Kirby colour at the root of a level has the character of the alcove

The box of weights of the colour `Ω_g(ζ)` is, shifted by `ρ`, a system of residues modulo
`2 ℓ N`, and these multiples have trivial character at the root of the level `ℓ`. A sum over the
box is therefore a multiple of the sum over the quotient by the trivial weights, which folds onto
the fundamental alcove.

## Main results

* `Canon.CartanDatum.card_mul_sum_box`
* `Canon.CartanDatum.IsNormalisedSimple.exists_kirbyCandidate_levelCharacter`
-/

noncomputable section

namespace Canon.CartanDatum

open LusztigSpecialisation

section Box

variable {I : Type*} [Fintype I] {D : CartanDatum I} {k : Type*} [Field k] {s : kˣ}

/-- The sum of a function invariant under the trivial weights over a full box of residues is, up to
the order of the quotient, the sum over the quotient times the number of points of the box. -/
lemma card_mul_sum_box [Fintype ((I → ℤ) ⧸ D.trivialWeights s)] [DecidableEq I] {B : ℕ}
    [NeZero B] (hB : s ^ B = 1) (F : (I → ℤ) → k)
    (hFt : ∀ y, ∀ t ∈ D.trivialWeights s, F (y + t) = F y) :
    (Fintype.card ((I → ℤ) ⧸ D.trivialWeights s) : k) *
        ∑ w ∈ Fintype.piFinset fun _ : I => Finset.range B,
          F ((fun i => (w i : ℤ)) + D.weylVector) =
      (B : k) ^ Fintype.card I * ∑ q : (I → ℤ) ⧸ D.trivialWeights s, F q.out := by
  classical
  have hmod : ∀ y z : I → ℤ, (∀ i, (y i : ZMod B) = z i) → F y = F z := fun y z h => by
    have hd : ∀ i, (B : ℤ) ∣ y i - z i := fun i =>
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by rw [Int.cast_sub, h i, sub_self])
    choose n hn using hd
    rw [show y = z + (B : ℤ) • n from funext fun i => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← hn i]; ring]
    exact hFt _ _ (zsmul_mem_trivialWeights hB n)
  set G : (I → ZMod B) → k := fun g => F fun i => ((g i).val : ℤ) with hG
  have hbox : ∑ w ∈ Fintype.piFinset (fun _ : I => Finset.range B),
      F ((fun i => (w i : ℤ)) + D.weylVector) = ∑ g, G g := by
    refine Finset.sum_nbij' (fun w i => (((w i : ℤ) + 1 : ℤ) : ZMod B))
      (fun g i => (g i - 1).val) (fun _ _ => Finset.mem_univ _)
      (fun g _ => Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (ZMod.val_lt _))
      (fun w hw => funext fun i => ?_) (fun g _ => funext fun i => ?_) fun w _ => ?_
    · have := Finset.mem_range.1 (Fintype.mem_piFinset.1 hw i)
      simp [ZMod.val_natCast, Nat.mod_eq_of_lt this]
    · simp
    · refine hmod _ _ fun i => ?_
      simp [weylVector]
  have houter : ∀ g : I → ZMod B,
      ∑ q : (I → ℤ) ⧸ D.trivialWeights s, F ((fun i => ((g i).val : ℤ)) + q.out) =
        ∑ q : (I → ℤ) ⧸ D.trivialWeights s, F q.out := fun g => by
    refine Fintype.sum_equiv
      (Equiv.addLeft (QuotientAddGroup.mk fun i => ((g i).val : ℤ))) _ _ fun q => ?_
    obtain ⟨t, ht⟩ := QuotientAddGroup.mk_out_eq_add (D.trivialWeights s)
      ((fun i => ((g i).val : ℤ)) + q.out)
    rw [QuotientAddGroup.mk_add, QuotientAddGroup.out_eq'] at ht
    rw [Equiv.coe_addLeft, ht, hFt _ _ t.2]
  have hinner : ∀ q : (I → ℤ) ⧸ D.trivialWeights s,
      ∑ g : I → ZMod B, F ((fun i => ((g i).val : ℤ)) + q.out) = ∑ g, G g := fun q => by
    refine Fintype.sum_equiv (Equiv.addRight fun i => (q.out i : ZMod B)) _ _ fun g => ?_
    refine hmod _ _ fun i => ?_
    simp
  calc (Fintype.card ((I → ℤ) ⧸ D.trivialWeights s) : k) * _
      = ∑ q : (I → ℤ) ⧸ D.trivialWeights s, ∑ g : I → ZMod B,
          F ((fun i => ((g i).val : ℤ)) + q.out) := by
        rw [hbox, Finset.sum_congr rfl fun q _ => hinner q, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
    _ = _ := by
        rw [Finset.sum_comm, Finset.sum_congr rfl fun g _ => houter g, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, ZMod.card, Nat.cast_pow]

end Box

variable {I : Type} [Fintype I] {D : CartanDatum I} {ℓ : ℕ}

/-- **The Kirby colour at the root of a level.** At the weights of the fundamental alcove plus `ρ`
its character is a non-zero multiple of that of the sum over the alcove of the Weyl modules, each
times its quantum dimension. -/
theorem IsNormalisedSimple.exists_kirbyCandidate_levelCharacter
    (hD : D.IsNormalisedSimple) (hℓd : D.lacingNumber ∣ ℓ)
    (hℓ : D.lacingNumber * D.dualCoxeterNumber ≤ ℓ)
    [Fintype {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ}] :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ b : {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ},
      (D.kirbyCandidate (D.kirbyLevelRoot ℓ)).sum (fun w a => a * D.levelCharacter ℓ w b.1) =
        c * ∑ n : {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ},
          D.levelCharacter ℓ n.1 0 * D.levelCharacter ℓ n.1 b.1 := by
  classical
  have hfin : D.IsFiniteType := hD.1.1
  obtain ⟨φ, hφ⟩ := hD.1.exists_isHighestShortRoot
  obtain ⟨i₀, hi₀'⟩ := exists_form_eq_two_mul_d hφ.mem_positiveRoots
  have hi₀ : D.d i₀ = 1 := by
    have := hD.2 φ hφ.1
    rw [hi₀'] at this
    omega
  have hℓ0 : 0 < ℓ :=
    lt_of_lt_of_le (Nat.mul_pos hfin.lacingNumber_mem.1 (Nat.succ_pos _)) hℓ
  set ζ := D.quantumParameter (D.kirbyLevelRoot ℓ) with hζdef
  set s := D.rMatrixRoot (D.kirbyLevelRoot ℓ) with hsdef
  set ρ := D.weylVector with hρ
  have hsζ : s ^ D.weightDenominator = ζ := hfin.rMatrixRoot_pow _
  have hs : IsPrimitiveRoot s (2 * (ℓ * D.weightDenominator)) := by
    rw [hsdef, hfin.rMatrixRoot_kirbyLevelRoot]
    exact D.isPrimitiveRoot_levelRoot hℓ0
  have hord : orderOf (ζ ^ 2) = ℓ := by
    rw [hζdef, quantumParameter, ← pow_mul, mul_comm D.connectionIndex 2,
      orderOf_kirbyLevelRoot_pow hfin.connectionIndex_pos.ne' hℓ0.ne']
  let A : Set (I → ℕ) := {n | (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ}
  let _ : Fintype A := ‹Fintype {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ}›
  have hz : (fun i => ((0 : I → ℕ) i : ℤ)) = (0 : I → ℤ) := funext fun _ => Nat.cast_zero
  have hρρ : D.alternatingCharacter s ρ ρ ≠ 0 :=
    hD.alternatingCharacter_weylVector_ne_zero hi₀ hℓd hℓ0 hs (A := A) (fun n => Iff.rfl)
      (hD.1.zero_mem_fundamentalAlcove hℓd hℓ)
  set χ : (I → ℕ) → (I → ℤ) → ℂ := fun w x => weightedCharacterSum D ζ (WeylModule D ζ w) s x
  have hweyl : ∀ (w : I → ℕ) x, χ w x * D.alternatingCharacter s x ρ =
      D.alternatingCharacter s x ((fun i => (w i : ℤ)) + ρ) :=
    fun w x => weightedCharacterSum_mul_alternatingCharacter hfin w s x
  have hdim : ∀ w, D.weylQuantumDimension ζ w = χ w ρ := fun w => by
    have := finite_weylModule_of_isFiniteType (ζ := ζ) hfin w
    exact trace_pivotalElement_eq_weightedCharacterSum hfin hsζ (isTypeOne_weylModule D ζ w)
  -- the box has `(2 ℓ N) ^ |I|` points, and `2 ℓ N` is a multiple of the order of `s`
  have hr : orderOf (D.kirbyLevelRoot ℓ ^ (2 * D.connectionIndex)) = ℓ :=
    orderOf_kirbyLevelRoot_pow hfin.connectionIndex_pos.ne' hℓ0.ne'
  set B := 2 * ℓ * D.connectionIndex with hBdef
  have : NeZero B := ⟨by have := hfin.connectionIndex_pos; positivity⟩
  have hB : s ^ B = 1 := by
    obtain ⟨e, he⟩ := hfin.weightDenominator_dvd_connectionIndex
    rw [hBdef, he, show 2 * ℓ * (D.weightDenominator * e) =
      2 * (ℓ * D.weightDenominator) * e by ring, pow_mul, hs.pow_eq_one, one_pow]
  have := finite_quotient_trivialWeights (D := D)
    (isOfFinOrder_iff_pow_eq_one.2 ⟨B, Nat.pos_of_ne_zero (NeZero.ne B), hB⟩)
  cases nonempty_fintype ((I → ℤ) ⧸ D.trivialWeights s)
  have hQ : (Fintype.card ((I → ℤ) ⧸ D.trivialWeights s) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hW : (Nat.card D.weightLattice.weylGroup : ℂ) ≠ 0 := by
    have := hfin.finite_weightLattice_weylGroup
    exact Nat.cast_ne_zero.2 Nat.card_pos.ne'
  refine ⟨(B : ℂ) ^ Fintype.card I * Nat.card D.weightLattice.weylGroup /
      Fintype.card ((I → ℤ) ⧸ D.trivialWeights s), ?_, fun b => ?_⟩
  · exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne B))) hW) hQ
  set x := (fun i => (b.1 i : ℤ)) + ρ with hx
  have hxρ : D.alternatingCharacter s x ρ ≠ 0 := by
    rw [hfin.alternatingCharacter_comm, hx, ← hweyl b.1 ρ, ← hdim]
    exact mul_ne_zero (trace_pivotalElement_weylModule_ne_zero hD.1 hD.symmetriserGcd_eq_one
      (by rw [hord]; exact b.2)) hρρ
  have hχ : ∀ w, χ w ρ * χ w x * (D.alternatingCharacter s ρ ρ * D.alternatingCharacter s x ρ) =
      D.alternatingCharacter s ρ ((fun i => (w i : ℤ)) + ρ) *
        D.alternatingCharacter s x ((fun i => (w i : ℤ)) + ρ) := fun w => by
    rw [← hweyl w ρ, ← hweyl w x]
    ring
  set F : (I → ℤ) → ℂ := fun y =>
    D.alternatingCharacter s ρ y * D.alternatingCharacter s x y with hF
  have hFt : ∀ y, ∀ t ∈ D.trivialWeights s, F (y + t) = F y := fun y t ht => by
    simp only [hF, hfin.alternatingCharacter_add_right _ _ ht]
  have hfold := hfin.sum_quotient_eq_card_mul (s := s)
    (fun a : A => (fun i => (a.1 i : ℤ)) + ρ)
    (fun a a' w hw h => by
      obtain ⟨e, rfl⟩ := hD.eq_and_eq_one_of_sub_mem_trivialWeights hi₀ hℓd hs a.2 a'.2 hw h
      exact ⟨Subtype.ext (funext fun i => by exact_mod_cast congrFun e i), rfl⟩)
    (fun y => (hD.alternatingCharacter_eq_zero_or_exists hi₀ hℓd hℓ0 hs y).imp_right
      fun ⟨n, hn, h⟩ => ⟨⟨n, hn⟩, h⟩)
    F hFt
    (fun w hw y => by
      simp only [hF, hfin.alternatingCharacter_apply_right _ _ hw]
      rcases Int.units_eq_one_or (LinearEquiv.det w) with e | e <;> simp [e])
    fun y hy => by simp [hF, hy]
  have hbox := card_mul_sum_box (D := D) hB F hFt
  rw [hfold] at hbox
  refine mul_right_cancel₀ (mul_ne_zero hρρ hxρ) ?_
  have hsum : (D.kirbyCandidate (D.kirbyLevelRoot ℓ)).sum
      (fun w a => a * D.levelCharacter ℓ w b.1) =
      ∑ w ∈ Fintype.piFinset (fun _ : I => Finset.range B), χ w ρ * χ w x := by
    rw [kirbyCandidate, hr, ← hBdef,
      ← Finsupp.sum_finsetSum_index (by simp) (by intros; ring)]
    exact Finset.sum_congr rfl fun w _ => by
      rw [Finsupp.sum_single_index (zero_mul _), hdim]; rfl
  rw [hsum, Finset.sum_mul, Finset.sum_congr rfl fun w _ => hχ w, mul_assoc, Finset.sum_mul]
  rw [div_mul_eq_mul_div, eq_div_iff hQ, mul_comm _ (Fintype.card _ : ℂ), hbox, mul_assoc]
  congr 2
  refine Finset.sum_congr rfl fun n _ => ?_
  show F _ = _
  rw [show D.levelCharacter ℓ n.1 0 = χ n.1 ρ by
    simp only [levelCharacter, hz, zero_add]; rfl]
  exact (hχ n.1).symm

end Canon.CartanDatum

end
