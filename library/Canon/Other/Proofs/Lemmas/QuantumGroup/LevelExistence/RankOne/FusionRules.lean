import Canon.Other.Proofs.Lemmas.Category.Fusion.ClassOfTotal
import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelExistence.RankOne.Tilting
import Canon.Other.Proofs.Lemmas.QuantumGroup.RankOne.Quotient

/-!
# The fusion rules of `SU(2)_k`

In the Grothendieck ring the class of weight one times the class of weight `j` is the sum of the
classes of weights `j - 1` and `j + 1`, the weight `k + 1` counting as zero. So the class of weight
`a` times that of weight `b` has integer coefficients computed by a recursion in `a`.

## Main definitions and results

* `Canon.Sl2Level.fusionVector`: the coefficients.
* `Canon.Sl2Level.weightClass_mul`, `Canon.Sl2Level.multiplicity_simpleObj_tensor`.
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits

namespace Canon.Sl2Level

open LusztigSpecialisation

variable {k : ℕ}

/-- The class of weight `j` in the Grothendieck ring, zero beyond `k + 1`. -/
def weightClass (k j : ℕ) : GrothendieckRing ℂ (Sl2Level k) :=
  if h : j < k + 2 then GrothendieckRing.classOf ℂ ((proj k).obj (weyl k j h)) else 0

/-- Up to the level the class of weight `j` is that of the simple object. -/
theorem weightClass_eq (a : Fin (k + 1)) :
    weightClass k a = GrothendieckRing.classOf ℂ (simpleObj k a) :=
  dif_pos _

/-- The weight zero gives the unit. -/
theorem weightClass_zero (k : ℕ) : weightClass k 0 = 1 := by
  rw [weightClass, dif_pos (Nat.succ_pos _), GrothendieckRing.one_eq_classOf]
  exact GrothendieckRing.classOf_congr ℂ
    ((proj k).mapIso (ObjectProperty.isoMk _ (rankOneWeylZeroIso (param k))))

/-- The weight `k + 1` gives zero. -/
theorem weightClass_top (k : ℕ) : weightClass k (k + 1) = 0 := by
  rw [weightClass, dif_pos (Nat.lt_succ_self _)]
  refine GrothendieckRing.classOf_of_isZero ℂ ((IsZero.iff_id_eq_zero _).2
    ((((proj k).map_id _).symm.trans ((NegligibleQuotient.map_eq_map_iff _ 0).2 ?_)).trans
      ((proj k).map_zero _ _)))
  rw [sub_zero]
  exact isNegligible_id_weyl_top k

/-- Weight one times weight `j + 1` is weight `j` plus weight `j + 2`. -/
theorem weightClass_one_mul {j : ℕ} (hj : j + 2 ≤ k + 1) :
    weightClass k 1 * weightClass k (j + 1) = weightClass k j + weightClass k (j + 2) := by
  rw [weightClass, weightClass, weightClass, weightClass, dif_pos (by omega), dif_pos (by omega),
    dif_pos (by omega), dif_pos (by omega), ← GrothendieckRing.classOf_tensor]
  obtain ⟨i₀, p₀, i₂, p₂, h₀, h₂, htot⟩ :=
    exists_clebschGordan (ζ := param k) (j := j) fun m hm => qNat_param_ne_zero m (by omega)
  let P : Tilting k := weyl k 1 (by omega) ⊗ weyl k (j + 1) (by omega)
  let a₀ : P ⟶ weyl k j (by omega) := ObjectProperty.homMk p₀
  let b₀ : weyl k j (by omega) ⟶ P := ObjectProperty.homMk i₀
  let a₂ : P ⟶ weyl k (j + 2) (by omega) := ObjectProperty.homMk p₂
  let b₂ : weyl k (j + 2) (by omega) ⟶ P := ObjectProperty.homMk i₂
  exact GrothendieckRing.classOf_eq_add_of_total ℂ ((proj k).map b₀) ((proj k).map a₀)
    ((proj k).map b₂) ((proj k).map a₂)
    (((proj k).map_comp _ _).symm.trans (congrArg (proj k).map (ObjectProperty.hom_ext _ h₀)))
    (((proj k).map_comp _ _).symm.trans (congrArg (proj k).map (ObjectProperty.hom_ext _ h₂)))
    ((congrArg₂ (· + ·) ((proj k).map_comp a₀ b₀).symm ((proj k).map_comp a₂ b₂).symm).trans
      (((proj k).map_add).symm.trans
        (congrArg (proj k).map (ObjectProperty.hom_ext _ htot))))

/-- The coefficient of weight `c` in weight one times a combination `v` of the weights up to
`k`. -/
def stepVector (k : ℕ) (v : ℕ → ℤ) (c : ℕ) : ℤ :=
  if c ≤ k then (if c = 0 then 0 else v (c - 1)) + if c + 1 ≤ k then v (c + 1) else 0 else 0

/-- The coefficients of the weights up to `k` in weight `a` times weight `b`. -/
def fusionVector (k : ℕ) : ℕ → ℕ → ℕ → ℤ
  | 0, b, c => if c = b then 1 else 0
  | 1, b, c => stepVector k (fun d => if d = b then 1 else 0) c
  | a + 2, b, c => stepVector k (fusionVector k (a + 1) b) c - fusionVector k a b c

/-- Weight one times weight `d` at most `k`, written with `stepVector`. -/
theorem weightClass_one_mul_eq_sum {d : ℕ} (hd : d ≤ k) :
    weightClass k 1 * weightClass k d =
      ∑ c : Fin (k + 1), stepVector k (fun e => if e = d then 1 else 0) c • weightClass k c := by
  have key : ∀ e : ℕ, (∑ c : Fin (k + 1), (if (c : ℕ) = e then (1 : ℤ) else 0) • weightClass k c) =
      if e ≤ k then weightClass k e else 0 := fun e => by
    split_ifs with he
    · rw [Finset.sum_eq_single (⟨e, by omega⟩ : Fin (k + 1))]
      · simp
      · intro c _ hc
        rw [if_neg (fun h => hc (Fin.ext h)), zero_smul]
      · simp
    · exact Finset.sum_eq_zero fun c _ => by rw [if_neg (by omega), zero_smul]
  have split : ∀ c : Fin (k + 1), stepVector k (fun e => if e = d then 1 else 0) c =
      (if (c : ℕ) = d + 1 then 1 else 0) + if 1 ≤ d ∧ (c : ℕ) = d - 1 then 1 else 0 := fun c => by
    simp only [stepVector, if_pos (Nat.lt_succ_iff.1 c.2)]
    split_ifs <;> omega
  simp only [split, add_smul, Finset.sum_add_distrib, key]
  rcases d with _ | j
  · rw [weightClass_zero, mul_one, Finset.sum_eq_zero fun c _ => by simp, add_zero]
    split_ifs with h
    · rfl
    · obtain rfl : k = 0 := by omega
      exact weightClass_top 0
  · rw [weightClass_one_mul (by omega)]
    simp only [le_add_iff_nonneg_left, Nat.zero_le, true_and, Nat.add_sub_cancel, key,
      if_pos (show j ≤ k by omega)]
    rw [add_comm]
    congr 1
    split_ifs with h
    · rfl
    · rw [show j + 1 + 1 = k + 1 by omega, weightClass_top]

/-- The fusion rules: weight `a` times weight `b` in the Grothendieck ring. -/
theorem weightClass_mul : ∀ (a : ℕ) {b : ℕ}, a ≤ k + 1 → b ≤ k →
    weightClass k a * weightClass k b =
      ∑ c : Fin (k + 1), fusionVector k a b c • weightClass k c
  | 0, b, _, hb => by
    rw [weightClass_zero, one_mul, Finset.sum_eq_single (⟨b, by omega⟩ : Fin (k + 1))]
    · simp [fusionVector]
    · intro c _ hc
      rw [fusionVector, if_neg (fun h => hc (Fin.ext h)), zero_smul]
    · simp
  | 1, b, _, hb => weightClass_one_mul_eq_sum hb
  | a + 2, b, ha, hb => by
    have e : weightClass k (a + 2) =
        weightClass k 1 * weightClass k (a + 1) - weightClass k a := by
      rw [weightClass_one_mul ha, add_sub_cancel_left]
    rw [e, sub_mul, mul_assoc, weightClass_mul (a + 1) (by omega) hb,
      weightClass_mul a (by omega) hb, Finset.mul_sum]
    simp only [mul_smul_comm, weightClass_one_mul_eq_sum (Nat.lt_succ_iff.1 (Fin.is_lt _)),
      Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_smul, ← sub_smul, fusionVector]
    congr 2
    simp only [stepVector, if_pos (Nat.lt_succ_iff.1 c.2), mul_add, Finset.sum_add_distrib]
    congr 1
    · rcases eq_or_ne (c : ℕ) 0 with h | h
      · simp [h]
      · rw [if_neg h, Finset.sum_eq_single (⟨c - 1, by omega⟩ : Fin (k + 1))]
        · simp [h]
        · intro d _ hd
          rw [if_neg h, if_neg (fun e => hd (Fin.ext e.symm)), mul_zero]
        · simp
    · by_cases h : (c : ℕ) + 1 ≤ k
      · rw [if_pos h, Finset.sum_eq_single (⟨c + 1, by omega⟩ : Fin (k + 1))]
        · simp [h]
        · intro d _ hd
          rw [if_pos h, if_neg (fun e => hd (Fin.ext e.symm)), mul_zero]
        · simp
      · simp [h]

/-- The multiplicity of the simple object of weight `c` in the product of those of weights `a`
and `b`. -/
theorem multiplicity_simpleObj_tensor (a b c : Fin (k + 1)) :
    haveI := (isSplittingFamily k).simple c
    (multiplicity ℂ (simpleObj k a ⊗ simpleObj k b) (SimpleClass.mk (simpleObj k c)) : ℤ) =
      fusionVector k a b c := by
  have hs := isSplittingFamily k
  have : ∀ d, Simple (simpleObj k d) := hs.simple
  rw [← GrothendieckRing.repr_classOf, GrothendieckRing.classOf_tensor, ← weightClass_eq,
    ← weightClass_eq, weightClass_mul a a.2.le (Nat.lt_succ_iff.1 b.2), map_sum,
    Finsupp.finsetSum_apply, Finset.sum_eq_single c]
  · rw [map_zsmul, weightClass_eq, GrothendieckRing.classOf_simple]
    simp
  · intro d _ hd
    rw [map_zsmul, weightClass_eq, GrothendieckRing.classOf_simple, Module.Basis.repr_self,
      Finsupp.smul_apply, Finsupp.single_eq_of_ne, smul_zero]
    exact fun h => (hs.isEmpty_iso hd).false (SimpleClass.mk_eq_mk_iff.1 h.symm).some
  · simp

end Canon.Sl2Level

end
