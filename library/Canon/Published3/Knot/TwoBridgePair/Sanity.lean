/-
Tests for the pairs of meridians of a two-bridge knot.
-/
import Canon.Lemmas.Links3.CharacterVariety.TwistKnot
import Canon.Published3.Knot.TwoBridgeGroup
import Canon.Published3.Knot.TwoBridgePair

/-!
# Tests for the pairs of meridians of a two-bridge knot

* A pair is characterised by the relation and by the homomorphisms from the group.
* The two meridians are conjugate, and a homomorphism to the integers sends both to `1`. So a finite
  group has no such pair.
* Examples: the generator of the infinite cyclic group, taken twice, is a pair for the unknot; the
  meridians of a twist knot are a pair, and for the figure-eight knot the word is that of `b(5, 3)`.
-/

namespace Published3.TwoBridgePairSanity

open FreeGroup (of)

variable {G : Type*} [Group G] {w : FreeGroup (Fin 2)} {a b : G}

/-- Two elements satisfy the relation exactly when all its consequences hold for them. -/
theorem twoBridgeRelation_iff : TwoBridgeRelation w a b ↔
    Subgroup.normalClosure {w * of 0 * (of 1 * w)⁻¹} ≤ (FreeGroup.lift ![a, b]).ker := by
  rw [← Subgroup.normalClosure_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe,
    MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one, TwoBridgeRelation]
  simp

/-- Property. Two elements are a pair exactly when they generate the group, satisfy the relation,
and can be sent to any two elements of a group that satisfy the relation. -/
theorem isTwoBridgePair_iff : IsTwoBridgePair w a b ↔ Subgroup.closure {a, b} = ⊤ ∧
    TwoBridgeRelation w a b ∧ ∀ (H : Type) [Group H] (x y : H), TwoBridgeRelation w x y →
      ∃ f : G →* H, f a = x ∧ f b = y := by
  have hgen : Function.Surjective (FreeGroup.lift ![a, b]) ↔ Subgroup.closure {a, b} = ⊤ := by
    rw [← MonoidHom.range_eq_top, FreeGroup.range_lift_eq_closure, Matrix.range_cons,
      Matrix.range_cons, Matrix.range_empty, Set.union_empty]
    rfl
  rw [IsTwoBridgePair, hgen]
  refine and_congr_right fun h => ⟨fun hk => ⟨twoBridgeRelation_iff.2 hk.ge, fun H _ x y hxy => ?_⟩,
    fun ⟨h1, h2⟩ => le_antisymm (fun γ hγ => ?_) (twoBridgeRelation_iff.1 h1)⟩
  · have hf := MonoidHom.liftOfRightInverse_comp_apply (FreeGroup.lift ![a, b]) _
      (Function.rightInverse_surjInv (hgen.2 h))
      ⟨FreeGroup.lift ![x, y], hk.le.trans (twoBridgeRelation_iff.1 hxy)⟩
    exact ⟨_, by simpa using hf (of 0), by simpa using hf (of 1)⟩
  · have hmk : FreeGroup.lift ![PresentedGroup.of 0, .of 1] =
        PresentedGroup.mk {w * of 0 * (of 1 * w)⁻¹} :=
      FreeGroup.ext_hom _ _ fun i => by fin_cases i <;> simp [PresentedGroup.of]
    obtain ⟨f, ha, hb⟩ := h2 (PresentedGroup {w * of 0 * (of 1 * w)⁻¹}) (.of 0) (.of 1)
      (twoBridgeRelation_iff.2 (by
        rw [hmk]
        exact (QuotientGroup.ker_mk' _).ge))
    rw [← PresentedGroup.mk_eq_one_iff, ← hmk]
    have hf : f.comp (FreeGroup.lift ![a, b]) = FreeGroup.lift ![PresentedGroup.of 0, .of 1] :=
      FreeGroup.ext_hom _ _ fun i => by fin_cases i <;> simp [ha, hb]
    rw [← hf, MonoidHom.comp_apply, hγ, map_one]

/-- Property. The two meridians are conjugate. -/
theorem isConj (h : IsTwoBridgePair w a b) : IsConj a b :=
  isConj_iff.2 ⟨FreeGroup.lift ![a, b] w, mul_inv_eq_iff_eq_mul.2 (isTwoBridgePair_iff.1 h).2.1⟩

/-- Property. Some homomorphism to the integers sends both meridians to `1`. -/
theorem exists_hom_int (h : IsTwoBridgePair w a b) :
    ∃ f : G →* Multiplicative ℤ, f a = .ofAdd 1 ∧ f b = .ofAdd 1 :=
  (isTwoBridgePair_iff.1 h).2.2 _ _ _ (mul_comm _ _)

/-- Non-example. A finite group has no such pair. -/
theorem not_isTwoBridgePair_of_finite [Finite G] : ¬ IsTwoBridgePair w a b := by
  intro h
  obtain ⟨f, hf, -⟩ := exists_hom_int h
  obtain ⟨n, hn, hna⟩ := (isOfFinOrder_of_finite a).exists_pow_eq_one
  have h1 := congrArg Multiplicative.toAdd (congrArg f hna)
  simp [hf] at h1
  exact hn.ne' h1

/-- Example. The generator of an infinite cyclic group, taken twice, for the unknot. -/
theorem isTwoBridgePair_unknot :
    IsTwoBridgePair 1 (Multiplicative.ofAdd (1 : ℤ)) (Multiplicative.ofAdd 1) := by
  refine isTwoBridgePair_iff.2 ⟨?_, rfl, fun H _ x y h => ⟨zpowersHom H x, ?_, ?_⟩⟩
  · rw [Set.pair_eq_singleton, ← Subgroup.zpowers_eq_closure, Subgroup.eq_top_iff']
    exact fun m => ⟨m.toAdd, by simp [← ofAdd_zsmul]⟩
  · simp
  · simpa [TwoBridgeRelation] using h

/-- Non-example. The square of the generator does not generate the infinite cyclic group. -/
theorem not_isTwoBridgePair_ofAdd_two :
    ¬ IsTwoBridgePair 1 (Multiplicative.ofAdd (2 : ℤ)) (Multiplicative.ofAdd 2) := by
  intro h
  have h1 := (isTwoBridgePair_iff.1 h).1
  rw [Set.pair_eq_singleton, ← Subgroup.zpowers_eq_closure, Subgroup.eq_top_iff'] at h1
  obtain ⟨m, hm⟩ := h1 (.ofAdd 1)
  have h2 := congrArg Multiplicative.toAdd hm
  simp at h2
  omega

/-- Example. The two meridians of a twist knot. -/
theorem isTwoBridgePair_twistKnot (n : ℤ) :
    IsTwoBridgePair (TwistKnot.word ^ n) (TwistKnot.a n) (TwistKnot.b n) := by
  have h : FreeGroup.lift ![TwistKnot.a n, TwistKnot.b n] = PresentedGroup.mk _ :=
    FreeGroup.ext_hom _ _ fun i => by fin_cases i <;> simp <;> rfl
  rw [IsTwoBridgePair, h]
  exact ⟨PresentedGroup.mk_surjective _, QuotientGroup.ker_mk' _⟩

/-- Link. The word of the figure-eight knot is that of the two-bridge knot `b(5, 3)`. -/
theorem word_eq_twoBridgeWord : TwistKnot.word = twoBridgeWord 5 3 :=
  rfl

end Published3.TwoBridgePairSanity
