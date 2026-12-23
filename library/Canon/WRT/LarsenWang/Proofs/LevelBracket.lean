/-
The even Kirby bracket of the model link of a star of chains at the root of the level.
-/
import Canon.Bridge.Proofs.QuantumLie.EvenColourBracket
import Canon.Bridge.Proofs.WRT.StarSurgery.Chain
import Canon.Lemmas.WRT.SO3Star.Independence
import Canon.Other.Proofs.Lemmas.Braid.Labelled.Closure
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SeifertModel.ColourSum
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.LevelKirby.ModelSum
import Canon.WRT.LarsenWang.Proofs.EvenLineTrace

/-!
# The even Kirby bracket of a star at the root of the level

At an odd level `k` with `r = k + 2` prime let `z` be the root of the level of `SU(2)`.  Then `-z²`
is a primitive `r`-th root of unity, and the bracket at `z` of the model link of a star of chains
with every component in the even colours is the sum `WRT.SO3Star.starSum` of its character.

## Main results

* `WRT.SO3Star.isPrimitiveRoot_neg_suLevelRoot_sq`
* `WRT.SO3Star.bracketEval_evenKirbyBracket_eq_starSum`
-/

noncomputable section

open Finset Canon Canon.CartanDatum

namespace WRT.SO3Star

variable {k : ℕ}

/-- The square of the root of the level is a primitive root of order `2 r`. -/
theorem suLevelRoot_sq_eq (k : ℕ) :
    ((suLevelRoot 2 k : ℂˣ) : ℂ) ^ 2 = expPiI (1 / (k + 2 : ℕ)) := by
  rw [coe_suLevelRoot_two, ← Complex.exp_nat_mul, expPiI_apply]
  congr 1
  push_cast
  field_simp

/-- The number `-z²` is a primitive root of order `r`. -/
theorem isPrimitiveRoot_neg_suLevelRoot_sq (hk : Odd k) [Fact (k + 2).Prime] :
    IsPrimitiveRoot (-((suLevelRoot 2 k : ℂˣ) : ℂ) ^ 2) (k + 2) := by
  have hz : IsPrimitiveRoot (((suLevelRoot 2 k : ℂˣ) : ℂ) ^ 2) (2 * (k + 2)) := by
    rw [coe_suLevelRoot_two, ← Complex.exp_nat_mul]
    convert Complex.isPrimitiveRoot_exp (2 * (k + 2)) (by omega) using 2
    push_cast
    field_simp
  generalize ((suLevelRoot 2 k : ℂˣ) : ℂ) ^ 2 = w at hz ⊢
  have hne : -w ≠ 1 := fun h =>
    hz.pow_ne_one_of_pos_of_lt (l := 2) two_ne_zero (by omega) (by rw [← neg_sq, h, one_pow])
  have hpow : (-w) ^ (k + 2) = 1 := by
    have h := (hz.pow (by omega) (mul_comm 2 (k + 2))).eq_neg_one_of_two_right
    rw [neg_pow, h]
    obtain ⟨j, rfl⟩ := hk
    rw [show (-1 : ℂ) ^ (2 * j + 1 + 2) = -1 from Odd.neg_one_pow ⟨j + 1, by omega⟩]
    norm_num
  have h := orderOf_eq_prime hpow hne
  exact h ▸ IsPrimitiveRoot.orderOf (-w)

variable [Fact (k + 2).Prime] (hk : Odd k)

/-- The kernel of the level is the difference of the character, with a sign. -/
theorem levelKernel_one_zero_eq (n : ℕ) :
    levelKernel 1 0 (k + 2) n =
      (-1) ^ n * charSine (rootChar (isPrimitiveRoot_neg_suLevelRoot_sq hk)) (n : ZMod (k + 2)) := by
  have h : ∀ m : ℤ, expPiI ((m : ℚ) / (k + 2 : ℕ)) =
      (-1) ^ m * rootChar (isPrimitiveRoot_neg_suLevelRoot_sq hk) (m : ZMod (k + 2)) := fun m => by
    rw [rootChar_intCast, ← mul_zpow, neg_one_mul, neg_neg, suLevelRoot_sq_eq,
      ← AddChar.map_zsmul_eq_zpow, zsmul_eq_mul, mul_one_div]
  have h1 := h (n : ℤ)
  have h2 := h (-(n : ℤ))
  rw [levelKernel_one_zero, show ((n : ℤ) : ℚ) = (n : ℚ) from Int.cast_natCast n] at *
  simp only [Int.cast_neg, Int.cast_natCast, zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one]
    at h1 h2
  rw [h1, h2, charSine, mul_sub]

/-- The twist of an even colour at the level. -/
theorem suTwistValue_two_even (c : ℤ) (i : ℕ) :
    suTwistValue 2 k (fun _ => 2 * i) ^ c =
      twist (rootChar (isPrimitiveRoot_neg_suLevelRoot_sq hk)) c ((2 * i + 1 : ℕ) : ZMod (k + 2)) := by
  have h2 : (2 : ZMod (k + 2)) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod (k + 2)) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd two_pos h'
    obtain ⟨j, rfl⟩ := hk
    omega
  have e : (c : ZMod (k + 2)) * 2⁻¹ * (((2 * i + 1 : ℕ) : ZMod (k + 2)) ^ 2 - 1) =
      ((c * (2 * i * (i + 1)) : ℤ) : ZMod (k + 2)) := by
    push_cast
    field_simp
    ring
  rw [twist, e, rootChar_intCast, suTwistValue_two,
    show c * (2 * (i : ℤ) * (i + 1)) = 2 * (c * (i * (i + 1))) by ring,
    zpow_mul (-((suLevelRoot 2 k : ℂˣ) : ℂ) ^ 2), ← zpow_mul]
  rw [show (-((suLevelRoot 2 k : ℂˣ) : ℂ) ^ 2) ^ (2 : ℤ) = ((suLevelRoot 2 k : ℂˣ) : ℂ) ^ (4 : ℤ) by
    simp only [zpow_ofNat, neg_sq, ← pow_mul], ← zpow_mul]
  congr 1
  push_cast
  ring

variable {L : SpatialFramedLink} {cs : List (List ℤ)}
  {e : Fin (seifertStrands cs 0) ≃ Fin L.numComponents}

open BraidLine CableFormula BraidGroup Sl2Level LusztigSpecialisation in
/-- The value of a star in the even colours is its sum over colours. -/
theorem IsLinkColourValue.eq_starSum (hL : L.IsSeifertModel cs 0 e) {x : ℂ}
    (hx : (typeA 1).IsLinkColourValue (suLevelRoot 2 k) L
      (fun _ => RankOneBridge.evenColour k (suLevelRoot 2 k)) x) :
    x = starSum (rootChar (isPrimitiveRoot_neg_suLevelRoot_sq hk)) cs := by
  classical
  set z := suLevelRoot 2 k with hz
  set ψ := rootChar (isPrimitiveRoot_neg_suLevelRoot_sq hk) with hψ
  have hfin : (typeA 1).IsFiniteType := TypeA.isFiniteType
  have := isModularCategory_integer_of_odd hk
  have : Finite (SimpleClass (integer k).prop.FullSubcategory) :=
    Finite.of_equiv _ (integerClassEquiv k)
  have := isFiniteSemisimpleSpherical_of_isFusionCategory ℂ (C := (integer k).prop.FullSubcategory)
  let wt : Fin (k / 2 + 1) → Fin 1 → ℕ := fun i _ => 2 * (i : ℕ)
  let col : (Fin 1 → ℕ) → Fin (k / 2 + 1) := fun a =>
    ⟨min (a 0 / 2) (k / 2), Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hcol : ∀ i, col (wt i) = i := fun i => Fin.ext (by simp [col, wt]; omega)
  have hsub : (RankOneBridge.evenColour k z).support ⊆ univ.image wt :=
    RankOneBridge.support_evenColour_subset k z
  set W := piecesWord 0 (seifertPieces cs 0) with hW
  obtain ⟨w, hw, hwl⟩ := exists_word_seifertBraid cs 0
  obtain ⟨hq, hr, -⟩ := quantumParameter_suLevelRoot_two k
  have hconv : ∀ (q s : ℂˣ), q = param k → s = (typeA 1).levelRoot (k + 2) →
      ∀ (b : Fin (seifertStrands cs 0) → Fin (k / 2 + 1)) (y : ℂ),
      IsColouredInvariant (typeA 1) q s (fun p => WeylModule (typeA 1) q (wt (b p)))
        (seifertBraid cs 0) id y → y = lineTrace ℂ integerObj (List.ofFn b) W := by
    rintro _ _ rfl rfl b y hy
    have htop : top (List.ofFn (id : Fin (seifertStrands cs 0) → _)) (natLetters w.reverse) =
        List.ofFn id := by
      rw [hwl]
      exact top_piecesWord_seifertPieces cs 0 id
    refine (eq_lineTrace_of_isColouredInvariant id b htop (hw.symm ▸ hy)).trans ?_
    rw [hW, ← hwl]
    rfl
  have hv : ∀ g ∈ Fintype.piFinset fun _ : Fin (seifertStrands cs 0) => univ.image wt,
      IsColouredInvariant (typeA 1) ((typeA 1).quantumParameter z) ((typeA 1).rMatrixRoot z)
        (fun p => WeylModule (typeA 1) ((typeA 1).quantumParameter z) (g p)) (seifertBraid cs 0) id
        (lineTrace ℂ integerObj (List.ofFn fun p => col (g p)) W) := fun g hg => by
    simp only [Fintype.mem_piFinset, mem_image, mem_univ, true_and] at hg
    choose b hb using hg
    obtain rfl : (fun p => wt (b p)) = g := funext hb
    obtain ⟨y, hy⟩ := exists_isColouredInvariant_weylModule (fun p => wt (b p)) hfin
      (hfin.rMatrixRoot_pow z) (seifertBraid cs 0) id fun p => by
        obtain ⟨φ, hφ, hcl⟩ := hL.1
        exact e.injective ((hcl.apply_eq_iff _ p).2
          (Equiv.Perm.SameCycle.refl _ _).apply_left)
    simp only [hcol]
    exact hconv _ _ hq hr b y hy ▸ hy
  rw [CartanDatum.IsLinkColourValue.eq_sum_of_isSeifertModel hfin hL hx fun g hg =>
      hv g (Fintype.piFinset_subset _ _ (fun _ => hsub) hg),
    sum_subset (Fintype.piFinset_subset _ _ fun _ => hsub) fun g _ hg' => by
      simp only [Fintype.mem_piFinset, not_forall, Finsupp.notMem_support_iff] at hg'
      obtain ⟨p, hp⟩ := hg'
      rw [prod_eq_zero (mem_univ p) hp, zero_mul, zero_mul],
    Fintype.piFinset_image, sum_image fun a _ b _ hab =>
      funext fun j => RankOneBridge.injective_evenWeight k (congrFun hab j), Fintype.piFinset_univ]
  -- dimensions, Hopf links and the sum of a chain
  have hK : ∀ m : ℕ, levelKernel 1 0 (k + 2) (m : ℤ) =
      (-1) ^ m * charSine ψ (m : ZMod (k + 2)) := fun m => levelKernel_one_zero_eq hk m
  have hodd : ∀ i : ℕ, levelKernel 1 0 (k + 2) ((2 * i + 1 : ℕ) : ℤ) =
      -charSine ψ ((2 * i + 1 : ℕ) : ZMod (k + 2)) := fun i => by
    rw [hK, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_mul]
  have hK1 : levelKernel 1 0 (k + 2) 1 = -charSine ψ 1 := by simpa using hodd 0
  have h1 : charSine ψ 1 ≠ 0 := fun h => levelKernel_one_ne_zero k (by rw [hK1, h, neg_zero])
  have hdim : ∀ a : Fin (k / 2 + 1), qdim ℂ (integerObj a) =
      charSine ψ ((2 * (a : ℕ) + 1 : ℕ) : ZMod (k + 2)) / charSine ψ 1 := fun a => by
    have h := suQuantumDimension_two_mul (k := k) fun _ => 2 * (a : ℕ)
    rw [show (((2 * (a : ℕ) : ℕ) : ℤ) + 1) = ((2 * (a : ℕ) + 1 : ℕ) : ℤ) by push_cast; rfl,
      hodd, hK1] at h
    rw [qdim_integerObj_eq_suQuantumDimension, eq_div_iff h1]
    linear_combination -h
  have hhopf : ∀ a b : Fin (k / 2 + 1), hopfLinkScalar ℂ (integerObj b) (integerObj a) =
      charSine ψ (((2 * (b : ℕ) + 1 : ℕ) : ZMod (k + 2)) *
        ((2 * (a : ℕ) + 1 : ℕ) : ZMod (k + 2))) / charSine ψ 1 := fun a b => by
    have h := suHopfValue_two_mul (k := k) (fun _ => 2 * (a : ℕ)) fun _ => 2 * (b : ℕ)
    rw [show (((2 * (b : ℕ) : ℕ) : ℤ) + 1) * (((2 * (a : ℕ) : ℕ) : ℤ) + 1) =
        ((2 * (2 * (a : ℕ) * b + a + b) + 1 : ℕ) : ℤ) by push_cast; ring, hodd, hK1] at h
    rw [hopfLinkScalar_integerObj, eq_div_iff h1, ← Nat.cast_mul,
      show (2 * (b : ℕ) + 1) * (2 * (a : ℕ) + 1) = 2 * (2 * (a : ℕ) * b + a + b) + 1 by ring]
    linear_combination -h
  have hm : k / 2 + 1 = (k + 2 - 1) / 2 := by
    obtain ⟨m, rfl⟩ := hk
    omega
  have key := BraidLine.sum_lineTrace_piecesWord_seifertPieces (k := ℂ)
    (isSplittingFamily_integerObj (k := k)) (fun a => suTwistValue 2 k (wt a))
    (fun c b => chainSum ψ c ((2 * (b : ℕ) + 1 : ℕ) : ZMod (k + 2)))
    (fun b => by rw [chainSum, hdim])
    (fun c cs' b => by
      rw [chainSum, ← (finCongr hm).sum_comp]
      refine sum_congr rfl fun a _ => ?_
      rw [hhopf, suTwistValue_two_even hk]
      rfl) cs 0
  refine Eq.trans ?_ (key.trans ?_)
  · refine sum_congr rfl fun g _ => ?_
    have hC : ∀ p, RankOneBridge.evenColour k z (fun _ => 2 * (g p : ℕ)) = qdim ℂ (integerObj (g p)) := fun p => by
      rw [RankOneBridge.evenColour_apply, qdim_integerObj, (quantumParameter_suLevelRoot_two k).2.2]
    simp only [hC, prod_mul_distrib]
    have hpow : ∀ u : ℂˣ, ∀ f : Fin (seifertStrands cs 0) → ℤ,
        ((u ^ ∑ p, f p : ℂˣ) : ℂ) = ∏ p, ((u ^ f p : ℂˣ) : ℂ) := fun u f => by
      rw [← Units.coe_prod]
      refine congrArg _ ?_
      induction (univ : Finset (Fin (seifertStrands cs 0))) using Finset.induction_on with
      | empty => simp
      | insert a t ha ih => rw [sum_insert ha, prod_insert ha, zpow_add, ih]
    rw [hpow]
    refine congrArg₂ (· * ·) (congrArg (_ * ·) (prod_congr rfl fun p _ => ?_))
      (congrArg (fun f => lineTrace ℂ integerObj (List.ofFn f) W) (funext fun p => hcol (g p)))
    rw [suTwistValue, ← Units.val_zpow_eq_zpow_val, mul_comm, zpow_mul]
  · rw [starSum, ← (finCongr hm).sum_comp]
    refine sum_congr rfl fun b _ => ?_
    simp only [Nat.mul_zero, pow_zero, mul_one, hdim]
    rfl

/-- **The bracket of a star in the even colours.** -/
theorem bracketEval_evenKirbyBracket_eq_starSum (hL : L.IsSeifertModel cs 0 e) {D : LinkDiagram}
    (hD : D.RepresentsFramed L) :
    bracketEval (suLevelRoot 2 k) (D.evenKirbyBracket (k + 2)) =
      starSum (rootChar (isPrimitiveRoot_neg_suLevelRoot_sq hk)) cs := by
  obtain ⟨x, hx⟩ := exists_isLinkColourValue TypeA.isFiniteType (suLevelRoot 2 k) L
    fun _ => RankOneBridge.evenColour k (suLevelRoot 2 k)
  rw [← IsLinkColourValue.eq_starSum hk hL hx]
  obtain ⟨-, n, β, f, hl, hβ⟩ := hx
  exact (RankOneBridge.eq_bracketEval_evenKirbyBracket_of_isColourValue hk hβ hl.isFramedClosure
    hD).symm

end WRT.SO3Star
