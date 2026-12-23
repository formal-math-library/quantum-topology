import Canon.Other.Proofs.Lemmas.QuantumGroup.AlternatingCharacter
import Canon.Other.Proofs.Lemmas.QuantumGroup.TypeA.ClosedAlcove
import Canon.Other.Proofs.Lemmas.QuantumGroup.TypeA.Normalised
import Canon.Other.Proofs.Lemmas.QuantumInvariant.PeriodicTorus.LevelSum
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.LevelKirby.BoxCharacter
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.LevelKirby.ModelValue

/-!
# The values of the level of `SU(n)` on integer vectors

With a weight `a` read as the integer vector `levelVector a`, the quantum dimensions, the twists and
the values of the Hopf link at the level `k` are quotients of alternating pairings at `r = k + n`
and exponentials of the traceless form.

## Main results

* `Canon.CartanDatum.suQuantumDimension_eq`, `Canon.CartanDatum.suTwistValue_eq`,
  `Canon.CartanDatum.suHopfValue_eq`
-/

noncomputable section

open Finset

namespace Canon

variable {m : ℕ}

theorem levelPairing_neg_neg (r : ℕ) (u v : Fin (m + 1) → ℤ) :
    levelPairing r (-u) v = levelPairing r u (-v) := by
  refine sum_congr rfl fun σ _ => ?_
  rw [show (-v) ∘ ⇑σ = -(v ∘ ⇑σ) from rfl, tracelessForm_neg_left, tracelessForm_comm u (-_),
    tracelessForm_neg_left, tracelessForm_comm _ u]

namespace CartanDatum

open LusztigSpecialisation TypeA

variable {k : ℕ}

theorem proj_staircaseWeight : proj (staircaseWeight (m + 1)) = (typeA m).weylVector := by
  funext j
  show staircaseWeight (m + 1) j.castSucc - staircaseWeight (m + 1) j.succ = 1
  simp only [staircaseWeight, Fin.val_castSucc, Fin.val_succ]
  push_cast
  ring

theorem proj_levelVector_eq_add (a : Fin m → ℕ) :
    proj (levelVector a) = (fun i => (a i : ℤ)) + (typeA m).weylVector :=
  (proj_levelVector a).trans rfl

variable [NeZero m]

/-- The form of type `A` is the traceless form. -/
theorem weightExponent_proj (x y : Fin (m + 1) → ℤ) :
    ((typeA m).weightExponent (proj x) (proj y) : ℚ) =
      (typeA m).weightDenominator * tracelessForm x y := by
  have hD : (typeA m).IsFiniteType := isFiniteType
  set v : Fin (m + 1) → ℤ := fun i => (m + 1 : ℕ) * y i - ∑ l, y l with hv
  have hv0 : ∑ i, v i = 0 := by simp [v, sum_sub_distrib, ← mul_sum]
  set P : ℕ → ℤ := fun t => ∑ i : Fin (m + 1), if (i : ℕ) < t then v i else 0
  set z : Fin m →₀ ℤ := Finsupp.equivFunOnFinite.symm fun j => P ((j : ℕ) + 1)
  have hz : ∀ j : Fin m, z j = P ((j : ℕ) + 1) := fun _ => rfl
  have hv' : ∀ l, ∑ j, z j * TypeA.root j l = v l := fun l => by
    have h1 : ∑ j : Fin m, (if j.castSucc = l then z j else 0) = P ((l : ℕ) + 1) := by
      induction l using Fin.lastCases with
      | last =>
        simp only [Fin.castSucc_ne_last, if_false, sum_const_zero, Fin.val_last, P, Fin.is_lt,
          if_true, hv0]
      | cast t => simp [hz]
    have h2 : ∑ j : Fin m, (if j.succ = l then z j else 0) = P (l : ℕ) := by
      induction l using Fin.cases with
      | zero => simp [Fin.succ_ne_zero, P]
      | succ t => simp [hz]
    have h3 : P ((l : ℕ) + 1) - P (l : ℕ) = v l := by
      simp only [P, ← sum_sub_distrib]
      rw [Fintype.sum_eq_single l fun i hi => by
        have : (i : ℕ) ≠ l := fun e => hi (Fin.ext e)
        split_ifs <;> omega]
      simp
    rw [← h3, ← h1, ← h2, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp only [TypeA.root, Pi.sub_apply, Pi.single_apply, eq_comm (a := l)]
    split_ifs <;> simp
  have hproj : ∀ (w : Fin (m + 1) → ℤ) (j : Fin m), proj w j = ∑ l, TypeA.root j l *
      w l := fun w j => by
    simp [proj_apply, TypeA.root, sub_mul, sum_sub_distrib, Pi.single_apply]
  have hroot : (typeA m).weightLattice.rootHom z = proj v := by
    funext i
    rw [RootDatum.rootHom, Finsupp.linearCombination_apply,
      Finsupp.sum_fintype z (fun j (c : ℤ) => c • (typeA m).weightLattice.root j)
        (fun j => zero_smul ℤ _), Finset.sum_apply, hproj]
    calc ∑ j, (z j • (typeA m).weightLattice.root j) i
        = ∑ j, z j * ∑ l, TypeA.root i l * TypeA.root j l := by
          refine sum_congr rfl fun j _ => ?_
          rw [sum_root_mul]
          show z j * CartanMatrix.A m i j = z j * (((1 : ℕ) : ℤ) * CartanMatrix.A m i j)
          simp
      _ = ∑ l, TypeA.root i l * ∑ j, z j * TypeA.root j l := by
          simp only [mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun l _ => sum_congr rfl fun j _ => by ring
      _ = _ := by simp only [hv']
  have hpair : (typeA m).weightPairing (proj x) z = ∑ i, x i * v i := by
    rw [weightPairing, Finsupp.linearCombination_apply,
      Finsupp.sum_fintype _ _ fun j => by simp]
    calc ∑ j, z j • ((((typeA m).d j : ℕ) : ℤ) * proj x j)
        = ∑ l, x l * ∑ j, z j * TypeA.root j l := by
          simp only [mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun j _ => ?_
          show z j * (((1 : ℕ) : ℤ) * proj x j) = _
          rw [Nat.cast_one, one_mul, hproj, mul_sum]
          exact sum_congr rfl fun l _ => by ring
      _ = _ := by simp only [hv']
  have h := hD.gcd_mul_weightExponent_rootHom (proj x) z
  rw [symmetriserGcd_typeA, Nat.cast_one, one_mul, hroot, hpair,
    show proj v = ((m + 1 : ℕ) : ℤ) • proj y from funext fun j => by
      simp only [proj_apply, v, Pi.smul_apply, smul_eq_mul]
      ring, weightExponent_zsmul_right] at h
  have h' := congrArg (fun t : ℤ => (t : ℚ)) h
  refine mul_left_cancel₀ (show ((m + 1 : ℕ) : ℚ) ≠ 0 by positivity) ?_
  push_cast at h'
  rw [mul_left_comm, ← Int.cast_natCast (R := ℚ) (m + 1), ← tracelessForm_smul_right,
      show ((m + 1 : ℕ) : ℤ) • y = v + fun _ => ∑ l, y l
    from funext
        fun i => by simp [v], tracelessForm_add_right, tracelessForm_comm x (fun _ => ∑ l, y l),
    tracelessForm_const, add_zero, tracelessForm_of_sum_eq_zero x hv0]
  push_cast
  exact h'

/-- The root of the R-matrix at the level is the root of the level, `exp (πi / (r L))`. -/
theorem val_rMatrixRoot_suLevelRoot_zpow (e : ℤ) :
    ((((typeA m).rMatrixRoot (suLevelRoot (m + 1) k)) ^ e : ℂˣ) : ℂ) =
      expPiI (e / (((k + (m + 1) : ℕ) : ℚ) * (typeA m).weightDenominator)) := by
  rw [Units.val_zpow_eq_zpow_val, rMatrixRoot, ← weightDenominator_eq_connectionIndex,
    Nat.div_self (typeA m).weightDenominator_pos, pow_one, expPiI_apply]
  show Complex.exp _ ^ e = _
  rw [← Complex.exp_int_mul]
  congr 1
  show (e : ℂ) * (Real.pi * Complex.I /
    (((k + (m + 1) : ℕ) : ℂ) * ((typeA m).weightDenominator : ℂ))) = _
  push_cast
  ring

omit [NeZero m] in
theorem quantumParameter_suLevelRoot :
    (typeA m).rMatrixRoot (suLevelRoot (m + 1) k) ^ (typeA m).weightDenominator =
      (typeA m).quantumParameter (suLevelRoot (m + 1) k) :=
  isFiniteType.rMatrixRoot_pow _

theorem kirbyLevelRoot_typeA :
    (typeA m).kirbyLevelRoot (k + (m + 1)) = suLevelRoot (m + 1) k := by
  refine Units.ext ?_
  show Complex.exp _ = ((typeA m).levelRoot (k + (m + 1)) : ℂ)
  rw [levelRoot, Units.val_mk0, TypeA.weightDenominator_eq_connectionIndex]

/-- The characters at the level are exponentials of the form. -/
theorem monodromyCharacter_proj (x y : Fin (m + 1) → ℤ) :
    (typeA m).monodromyCharacter ((typeA m).rMatrixRoot (suLevelRoot (m + 1) k)) (proj x)
        (.ofAdd (proj y)) = expPiI (2 * tracelessForm x y / (k + (m + 1) : ℕ)) := by
  show ((((typeA m).rMatrixRoot (suLevelRoot (m + 1) k)) ^ _ : ℂˣ) : ℂ) = _
  rw [val_rMatrixRoot_suLevelRoot_zpow, symmetriserGcd_typeA]
  congr 1
  simp only [Nat.cast_one, one_mul, toAdd_ofAdd, Int.cast_mul, Int.cast_ofNat, weightExponent_proj]
  have hL : ((typeA m).weightDenominator : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.2 (typeA m).weightDenominator_pos.ne'
  field_simp

/-- The alternating sums at the level are alternating pairings. -/
theorem alternatingCharacter_proj (x y : Fin (m + 1) → ℤ) :
    (typeA m).alternatingCharacter ((typeA m).rMatrixRoot (suLevelRoot (m + 1) k)) (proj x)
        (proj y) = levelPairing (k + (m + 1)) x (-y) := by
  let e : Equiv.Perm (Fin (m + 1)) → (typeA m).weightLattice.weylGroup :=
    fun σ => ⟨act σ, by rw [← range_act]; exact ⟨σ, rfl⟩⟩
  have he : Function.Bijective e :=
    ⟨fun σ τ h => act_injective (congrArg Subtype.val h), fun w => by
      obtain ⟨σ, hσ⟩ : w.1 ∈ (act (m := m)).range := by rw [range_act]; exact w.2
      exact ⟨σ, Subtype.ext hσ⟩⟩
  rw [alternatingCharacter, ← finsum_comp e he, finsum_eq_sum_of_fintype, levelPairing,
    ← Equiv.sum_comp (Equiv.inv _)]
  refine sum_congr rfl fun σ _ => ?_
  simp only [Equiv.inv_apply, e, det_act, Equiv.Perm.sign_inv, act_proj,
    monodromyCharacter_proj]
  congr 2
  rw [show (-y) ∘ ⇑σ = -(y ∘ ⇑σ) from rfl, tracelessForm_comm x (-_), tracelessForm_neg_left,
    tracelessForm_comm _ x, Equiv.Perm.inv_def, Equiv.symm_symm]
  ring

omit [NeZero m] in
theorem levelPairing_staircase_self_ne_zero :
    levelPairing (k + (m + 1)) (staircaseWeight (m + 1)) (staircaseWeight (m + 1)) ≠ 0 := by
  refine levelPairing_staircase_ne_zero (by omega) fun i j h => Fin.ext ?_
  have := Int.eq_zero_of_abs_lt_dvd h (by
    have := i.isLt
    have := j.isLt
    rw [abs_lt]
    simp only [staircaseWeight]
    omega)
  simp only [staircaseWeight] at this
  omega

omit [NeZero m] in
theorem levelPairing_levelVector_ne_zero {a : Fin m → ℕ} (ha : a ∈ levelWeights (m + 1) k) :
    levelPairing (k + (m + 1)) (levelVector a) (staircaseWeight (m + 1)) ≠ 0 := by
  refine levelPairing_staircase_ne_zero (by omega) fun i j h => ?_
  have h1 := levelVector_mem_Ico ha i
  have h2 := levelVector_mem_Ico ha j
  exact (strictAnti_levelVector a).injective (sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd h (by
    rw [abs_lt]
    omega)))

/-- The character of a weight of the level. -/
theorem weightedCharacterSum_mul_levelPairing (a : Fin m → ℕ) (x : Fin (m + 1) → ℤ) :
    weightedCharacterSum (typeA m) ((typeA m).quantumParameter (suLevelRoot (m + 1) k))
        (WeylModule (typeA m) ((typeA m).quantumParameter (suLevelRoot (m + 1) k)) a)
        ((typeA m).rMatrixRoot (suLevelRoot (m + 1) k)) (proj x) *
      ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin (m + 1))) : ℂ) *
        levelPairing (k + (m + 1)) x (staircaseWeight (m + 1))) =
      levelPairing (k + (m + 1)) x (-levelVector a) := by
  rw [← levelPairing_neg_staircase, ← alternatingCharacter_proj, ← alternatingCharacter_proj,
    proj_staircaseWeight, proj_levelVector_eq_add]
  exact weightedCharacterSum_mul_alternatingCharacter isFiniteType a _ _

/-- The quantum dimension is the quotient of the pairings with the staircase. -/
theorem suQuantumDimension_eq (a : Fin m → ℕ) :
    suQuantumDimension (m + 1) k a =
      levelPairing (k + (m + 1)) (levelVector a) (staircaseWeight (m + 1)) /
        levelPairing (k + (m + 1)) (staircaseWeight (m + 1)) (staircaseWeight (m + 1)) := by
  have := finite_weylModule_of_isFiniteType
    (ζ := (typeA m).quantumParameter (suLevelRoot (m + 1) k)) isFiniteType a
  have e : suQuantumDimension (m + 1) k a = weightedCharacterSum (typeA m)
      ((typeA m).quantumParameter (suLevelRoot (m + 1) k))
      (WeylModule (typeA m) ((typeA m).quantumParameter (suLevelRoot (m + 1) k)) a)
      ((typeA m).rMatrixRoot (suLevelRoot (m + 1) k)) (typeA m).weylVector := by
    have e' := trace_pivotalElement_eq_weightedCharacterSum (D := typeA m) isFiniteType
      (quantumParameter_suLevelRoot (k := k))
      (isTypeOne_weylModule (typeA m) ((typeA m).quantumParameter (suLevelRoot (m + 1) k)) a)
    exact e'
  have h := weightedCharacterSum_mul_levelPairing (k := k) a (staircaseWeight (m + 1))
  rw [proj_staircaseWeight, ← e, ← levelPairing_neg_neg, levelPairing_comm _ (-_),
    levelPairing_neg_staircase, mul_left_comm] at h
  rw [eq_div_iff levelPairing_staircase_self_ne_zero]
  exact mul_left_cancel₀ (Int.cast_ne_zero.2 (Units.ne_zero _)) h

/-- The twist is the exponential of the form. -/
theorem suTwistValue_eq (a : Fin m → ℕ) :
    suTwistValue (m + 1) k a = expPiI ((tracelessForm (levelVector a) (levelVector a) -
      tracelessForm (staircaseWeight (m + 1)) (staircaseWeight (m + 1))) /
        (k + (m + 1) : ℕ)) := by
  set u := levelVector a
  set δ := staircaseWeight (m + 1)
  show ((((typeA m).rMatrixRoot (suLevelRoot (m + 1) k)) ^ weylTwistExponent (typeA m) a : ℂˣ) : ℂ)
    = _
  rw [val_rMatrixRoot_suLevelRoot_zpow]
  congr 1
  have h2 := two_mul_weightExponent_weylVector (D := typeA m) isFiniteType
    fun i => (a i : ℤ)
  have he : weylTwistExponent (typeA m) a =
      (typeA m).weightExponent (proj u) (proj u) - (typeA m).weightExponent (proj δ) (proj δ) := by
    rw [weylTwistExponent, symmetriserGcd_typeA, proj_levelVector_eq_add, proj_staircaseWeight,
      weightExponent_add_left, weightExponent_add_right, weightExponent_add_right,
      weightExponent_comm (typeA m).weylVector fun i => (a i : ℤ)]
    rw [symmetriserGcd_typeA] at h2
    push_cast at h2 ⊢
    linarith
  rw [he, Int.cast_sub, weightExponent_proj, weightExponent_proj]
  have hL : ((typeA m).weightDenominator : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.2 (typeA m).weightDenominator_pos.ne'
  field_simp

/-- The value of the Hopf link is a pairing over that of the staircase with itself. -/
theorem suHopfValue_eq (a b : Fin m → ℕ) :
    suHopfValue (m + 1) k a b = (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin (m + 1))) : ℂ) *
      levelPairing (k + (m + 1)) (levelVector a) (-levelVector b) /
        levelPairing (k + (m + 1)) (staircaseWeight (m + 1)) (staircaseWeight (m + 1)) := by
  set ε := (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin (m + 1))) : ℂ)
  have hε : ε * ε = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin (m + 1)))) with e | e
      <;> simp [ε, e]
  have h := weightedCharacterSum_mul_levelPairing (k := k) a (levelVector b)
  rw [proj_levelVector_eq_add, ← levelPairing_neg_neg, levelPairing_comm _ (-_)] at h
  show (typeA m).levelCharacter (k + (m + 1)) a b * suQuantumDimension (m + 1) k b = _
  have hχ : ∀ ζ : ℂˣ, ζ = suLevelRoot (m + 1) k →
      weightedCharacterSum (typeA m) ((typeA m).quantumParameter ζ)
        (WeylModule (typeA m) ((typeA m).quantumParameter ζ) a) ((typeA m).rMatrixRoot ζ)
        ((fun i => (b i : ℤ)) + (typeA m).weylVector) = _ := fun ζ e => by subst e; rfl
  rw [levelCharacter, hχ _ kirbyLevelRoot_typeA, suQuantumDimension_eq, ← h, mul_left_comm ε,
    ← mul_assoc ε ε, hε, one_mul, ← mul_div_assoc]

end CartanDatum

end Canon

end
