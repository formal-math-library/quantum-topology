import Canon.Subfactor.SmallIndex.Proofs.GroupSpin.Commutant
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# The projections of the characters in the spin model of translations

In the spin tower of the action of `ZMod n` on itself by translations, every character gives a
fixed projection of the level `2` of trace `n⁻¹`: the spectral projection of the circulant
operators at the first site. A non-trivial character gives one other than the Jones projection.

## Main definitions

* `Subfactor.GroupSpin.translation n`: the translations of `ZMod n`, as permutations of `Fin n`.
* `Subfactor.GroupSpin.charProj ψ`: the projection of a character.

## Main result

* `Subfactor.GroupSpin.exists_projection_translation`: a projection of trace `n⁻¹` in the
  relative commutant of level `0` in level `2`, other than the Jones projection.
-/

open scoped TensorProduct

universe u

namespace Subfactor

namespace GroupSpin

open TensorTower

variable {n : ℕ} [NeZero n]

/-- The translations of `Fin n`, as an action of the cyclic group. -/
noncomputable def translation (n : ℕ) [NeZero n] :
    Multiplicative (ZMod n) →* Equiv.Perm (Fin n) where
  toFun g := ((ZMod.finEquiv n).toEquiv.trans (Equiv.addLeft g.toAdd)).trans
    (ZMod.finEquiv n).toEquiv.symm
  map_one' := by ext x; simp
  map_mul' g h := by ext x; simp

/-- The value of a translation. -/
theorem translation_apply (g : Multiplicative (ZMod n)) (x : Fin n) :
    translation n g x = (ZMod.finEquiv n).symm (g.toAdd + ZMod.finEquiv n x) := rfl

/-- The circulant operator at the first site with the shift `d`. -/
noncomputable def circulant (d : ZMod n) : TensorTower n :=
  ∑ x : ZMod n, siteUnit 0 ((ZMod.finEquiv n).symm x) ((ZMod.finEquiv n).symm (x + d))

/-- Circulant operators multiply by adding the shifts. -/
theorem circulant_mul (d e : ZMod n) : circulant d * circulant e = circulant (d + e) := by
  unfold circulant
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum, Finset.sum_eq_single (x + d)]
  · rw [siteUnit_mul_siteUnit_same, add_assoc]
  · intro y _ hy
    rw [siteUnit_mul_siteUnit_of_ne]
    exact fun h => hy ((ZMod.finEquiv n).symm.injective h).symm
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The adjoint of a circulant operator. -/
theorem star_circulant (d : ZMod n) : star (circulant d) = circulant (-d) := by
  unfold circulant
  rw [star_sum, ← Equiv.sum_comp (Equiv.addRight d)
    fun x : ZMod n => siteUnit 0 ((ZMod.finEquiv n).symm x) ((ZMod.finEquiv n).symm (x + -d))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [star_siteUnit, Equiv.coe_addRight, add_neg_cancel_right]

/-- The trace of a circulant operator. -/
theorem tr_circulant (d : ZMod n) :
    TensorTower.tr (circulant d) = if d = 0 then 1 else 0 := by
  unfold circulant
  rw [map_sum]
  have h : ∀ k l : Fin n, TensorTower.tr (siteUnit 0 k l) = if k = l then (n : ℂ)⁻¹ else 0 :=
    fun k l => by
      rw [← mul_one (siteUnit 0 k l), tr_siteUnit_mul (T := ∅) (Finset.notMem_empty 0) k l
        (one_mem _), TensorTower.tr_one, mul_one]
  simp only [h, EmbeddingLike.apply_eq_iff_eq, left_eq_add]
  split_ifs
  · rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.2 (NeZero.ne n))]
  · exact Finset.sum_const_zero

/-- The translations fix the circulant operators. -/
theorem permute_circulant (g : Multiplicative (ZMod n)) (d : ZMod n) :
    permute (translation n g) (circulant d) = circulant d := by
  unfold circulant
  simp only [map_sum, permute_siteUnit, translation_apply, RingEquiv.apply_symm_apply, ← add_assoc]
  exact Equiv.sum_comp (Equiv.addLeft g.toAdd)
    fun x : ZMod n => siteUnit 0 ((ZMod.finEquiv n).symm x) ((ZMod.finEquiv n).symm (x + d))

/-- The projection of a character. -/
noncomputable def charProj (ψ : AddChar (ZMod n) ℂ) : TensorTower n :=
  (n : ℂ)⁻¹ • ∑ d : ZMod n, ψ d • circulant d

/-- The projection of a character is a fixed point of level `2`. -/
theorem charProj_mem_fixedSpin (ψ : AddChar (ZMod n) ℂ) :
    charProj ψ ∈ fixedSpin (translation n) 2 := by
  refine FixedTower.mem_level.2 ⟨?_, fun g => ?_⟩
  · rw [show (2 : ℕ) = 2 * 1 from rfl, spinLevel_even]
    exact SMulMemClass.smul_mem _ (sum_mem fun d _ => SMulMemClass.smul_mem _
      (sum_mem fun x _ => siteUnit_mem_level Nat.zero_lt_one _ _))
  · unfold charProj
    simp only [map_smul, map_sum, permute_circulant]

/-- The trace of the projection of a character. -/
theorem tr_charProj (ψ : AddChar (ZMod n) ℂ) : TensorTower.tr (charProj ψ) = (n : ℂ)⁻¹ := by
  unfold charProj
  rw [map_smul, map_sum, Finset.sum_eq_single (0 : ZMod n)]
  · rw [map_smul, tr_circulant, if_pos rfl, AddChar.map_zero_eq_one, one_smul, smul_eq_mul,
      mul_one]
  · intro d _ hd
    rw [map_smul, tr_circulant, if_neg hd, smul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The projection of a character is a projection. -/
theorem isStarProjection_charProj (ψ : AddChar (ZMod n) ℂ) :
    IsStarProjection (charProj ψ) := by
  constructor
  · show charProj ψ * charProj ψ = charProj ψ
    have key : (∑ d : ZMod n, ψ d • circulant d) * ∑ d : ZMod n, ψ d • circulant d =
        (n : ℂ) • ∑ d : ZMod n, ψ d • circulant d := by
      rw [Finset.sum_mul]
      have h : ∀ d : ZMod n, ψ d • circulant d * ∑ e : ZMod n, ψ e • circulant e =
          ∑ e : ZMod n, ψ e • circulant e := by
        intro d
        rw [Finset.mul_sum]
        simp only [smul_mul_smul_comm, circulant_mul, ← AddChar.map_add_eq_mul]
        exact Equiv.sum_comp (Equiv.addLeft d) fun e => ψ e • circulant e
      simp only [h, Finset.sum_const, Finset.card_univ, ZMod.card, ← Nat.cast_smul_eq_nsmul ℂ]
    unfold charProj
    rw [smul_mul_smul_comm, key, smul_smul, mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 (NeZero.ne n)), mul_one]
  · show star (charProj ψ) = charProj ψ
    unfold charProj
    rw [star_smul, star_sum, Complex.star_def, map_inv₀, Complex.conj_natCast]
    congr 1
    simp only [star_smul, star_circulant, Complex.star_def, ← AddChar.map_neg_eq_conj]
    exact Equiv.sum_comp (Equiv.neg _) fun d => ψ d • circulant d

/-- A non-trivial character does not give the Jones projection. -/
theorem charProj_ne_spinJones_one {ψ : AddChar (ZMod n) ℂ} {a : ZMod n} (ha : ψ a ≠ 1) :
    charProj ψ ≠ spinJones n 1 := by
  rw [show (1 : ℕ) = 2 * 0 + 1 from rfl, spinJones_even]
  intro h
  set i := (ZMod.finEquiv n).symm 0 with hi
  set j := (ZMod.finEquiv n).symm a with hj
  have h1 := congrArg (fun z => siteUnit (n := n) 0 i i * z * siteUnit 0 j i) h
  have e1 : siteUnit (n := n) 0 i i * charProj ψ * siteUnit 0 j i =
      ((n : ℂ)⁻¹ * ψ a) • siteUnit 0 i i := by
    simp only [charProj, circulant, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul,
      Finset.smul_sum]
    rw [Finset.sum_eq_single a, Finset.sum_eq_single (0 : ZMod n)]
    · rw [zero_add, ← hi, ← hj, siteUnit_mul_siteUnit_same, siteUnit_mul_siteUnit_same, smul_smul]
    · intro x _ hx
      rw [hi, siteUnit_mul_siteUnit_of_ne 0
        (fun e => hx ((ZMod.finEquiv n).symm.injective e).symm), zero_mul, smul_zero, smul_zero]
    · intro h'; exact absurd (Finset.mem_univ _) h'
    · intro d _ hd
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hx : x = 0
      · subst hx
        rw [zero_add, ← hi, siteUnit_mul_siteUnit_same, hj, siteUnit_mul_siteUnit_of_ne 0
          (fun e => hd ((ZMod.finEquiv n).symm.injective e)), smul_zero, smul_zero]
      · rw [hi, siteUnit_mul_siteUnit_of_ne 0
          (fun e => hx ((ZMod.finEquiv n).symm.injective e).symm), zero_mul, smul_zero, smul_zero]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  have e2 : siteUnit (n := n) 0 i i * avgProj 0 * siteUnit 0 j i =
      (n : ℂ)⁻¹ • siteUnit 0 i i := by
    simp [avgProj, Finset.mul_sum, Finset.sum_mul, siteUnit_mul_siteUnit]
  rw [e1, e2] at h1
  have htr : TensorTower.tr (siteUnit (n := n) 0 i i) = (n : ℂ)⁻¹ := by
    rw [← mul_one (siteUnit 0 i i), tr_siteUnit_mul (T := ∅) (Finset.notMem_empty 0) i i
      (one_mem _), if_pos rfl, TensorTower.tr_one, mul_one]
  have h2 := congrArg TensorTower.tr h1
  rw [map_smul, map_smul, htr, smul_eq_mul, smul_eq_mul] at h2
  have hn : ((n : ℂ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 (NeZero.ne n))
  refine ha (mul_left_cancel₀ hn ?_)
  rw [mul_right_cancel₀ hn h2, mul_one]

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {R P : VonNeumannAlgebra H}
  {α : Multiplicative (ZMod n) →* (R.toStarSubalgebra ≃⋆ₐ[ℂ] R.toStarSubalgebra)}

/-- **A projection of trace `n⁻¹` other than the Jones projection** in the relative commutant of
level `0` in level `2` of the tower of the fixed points of an outer action of `ZMod n`. -/
theorem exists_projection_translation (hn : 1 < n) (hα : IsOuterAction R α) (hR : R.IsIIOneFactor)
    (hP : IsFixedPointAlgebra R α Set.univ P) {τ : (H →L[ℂ] H) → ℂ} (hτ : R.IsTrace τ) :
    ∃ q ∈ relativeCommutant (level (translation n) α 0) (level (translation n) α 2),
      IsStarProjection q ∧ jonesTrace hτ n q = (n : ℂ)⁻¹ ∧ q ≠ jones R n 1 := by
  have : Fact (1 < n) := ⟨hn⟩
  have h1 : (ZMod.stdAddChar : AddChar (ZMod n) ℂ) 1 ≠ 1 := fun h =>
    one_ne_zero (ZMod.injective_stdAddChar (h.trans (AddChar.map_zero_eq_one _).symm))
  refine ⟨toAmbient R n (charProj ZMod.stdAddChar), ?_, (isStarProjection_charProj _).map _,
    ?_, fun h => charProj_ne_spinJones_one h1 (toAmbient_injective hτ h)⟩
  · rw [relativeCommutant_level_zero hα hR hP 2]
    exact StarSubalgebra.mem_map.2 ⟨_, charProj_mem_fixedSpin _, rfl⟩
  · rw [toAmbient_apply]
    show JonesAmplification.ampTr TensorTower.tr (JonesAmplification.traceFunctional hτ)
      (charProj ZMod.stdAddChar ⊗ₜ[ℂ] 1) = _
    rw [JonesAmplification.ampTr_tmul, tr_charProj, JonesAmplification.traceFunctional_one,
      mul_one]

end GroupSpin

end Subfactor
