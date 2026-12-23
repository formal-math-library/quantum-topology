/-
Tests of the crystal attached to a crystal basis of the negative part, and of `B(∞)`.
-/
import Canon.Published3.Crystal.InfinityCrystal
import Canon.Lemmas.Crystal.CrystalImage
import Canon.Lemmas.Crystal.Infinity
import Canon.Published3.Crystal.KashiwaraCrystal

/-!
# The crystal `B(∞)`, tested

On the crystal attached to a crystal basis `(L, B)` the values are read on representatives: for a
member `b` of `B`, represented by an element `x` of `L` of degree `ν`, the weight is `-∑ ν_i α_i`,
the operators send `b` to the classes of `ẽ_i x` and `f̃_i x`, and `ε_i(b)` is the largest `k` for
which `ẽ_i ^ k x` is not in `q L`.  The crystal is upper normal.  In `B(∞)` the class of `1`
generates the crystal, and the class of the divided power `θ_i^(n)` has weight `-n α_i`, `ε_i = n`
and `φ_i = -n`; so `B(∞)` is not lower normal when there is an index.
-/

namespace Published3.InfinityCrystalSanity

open QuantumGroup QuantumGroup.LusztigAlgebraB BasisCrystal
open scoped Pointwise

variable {I P : Type*} [AddCommGroup P] {C : CartanDatum I}
  {L : Submodule Crystal.regularAtZero (LusztigAlgebraB C)}
  {B : Set (↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L))}

/-- The number `ε_i(b)` is the largest `k` for which `ẽ_i ^ k x` is not in `q L`, where `x` is any
element of `L` with class `b`. -/
theorem isGreatest_epsilon (h : IsCrystalBasis C L B) (i : I) (b : B) (x : L)
    (hx : Submodule.Quotient.mk x = b.1) :
    IsGreatest {k : ℕ | (kashiwaraE C i ^ k) (x : LusztigAlgebraB C) ∉ (RatFunc.X : RatFunc ℚ) • L}
      (epsilon h i b) := by
  have h1 := isGreatest_pow_apply_ne_zero (onClasses (kashiwaraE C i) (h.stable_e i)) (x := b.1)
    (fun h0 => h.zero_notMem (h0 ▸ b.2)) (exists_pow_onClasses_eq_zero h i b)
  have h2 : {k : ℕ | (onClasses (kashiwaraE C i) (h.stable_e i) ^ k) b.1 ≠ 0} =
      {k : ℕ | (kashiwaraE C i ^ k) (x : LusztigAlgebraB C) ∉ (RatFunc.X : RatFunc ℚ) • L} := by
    ext k
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← hx, onClasses_pow_mk, ne_eq,
      Submodule.Quotient.mk_eq_zero]
    rfl
  rw [h2] at h1
  rw [epsilon, h2]
  exact h1

/-- A member of `B` represented by an element of degree `ν` has weight `-∑ ν_i α_i`. -/
theorem crystal_wt (h : IsCrystalBasis C L B) (W : WeightLattice C P) (b : B) (ν : I →₀ ℕ) (x : L)
    (hν : (x : LusztigAlgebraB C) ∈ weightSpace C ν) (hx : Submodule.Quotient.mk x = b.1) :
    (crystal h W).wt b = -ν.sum fun i k => k • W.root i := by
  rw [← degree_eq h hν hx]
  rfl

/-- The operator `ẽ_i` of the crystal sends `b` to `b'` when `b'` is the class of `ẽ_i x`, for an
element `x` of `L` with class `b`. -/
theorem crystal_e_eq_some_iff (h : IsCrystalBasis C L B) (W : WeightLattice C P) (i : I) (b b' : B)
    (x : L) (hx : Submodule.Quotient.mk x = b.1) :
    (crystal h W).e i b = some b' ↔
      Submodule.Quotient.mk (⟨kashiwaraE C i x, h.stable_e i x x.2⟩ : L) = b'.1 := by
  rw [← onClasses_mk, hx]
  exact within_eq_some_iff B

/-- The operator `ẽ_i` of the crystal sends `b` to `0` when `ẽ_i x` lies in `q L`, for an element
`x` of `L` with class `b`. -/
theorem crystal_e_eq_none_iff (h : IsCrystalBasis C L B) (W : WeightLattice C P) (i : I) (b : B)
    (x : L) (hx : Submodule.Quotient.mk x = b.1) :
    (crystal h W).e i b = none ↔ kashiwaraE C i x ∈ (RatFunc.X : RatFunc ℚ) • L := by
  have h1 : onClasses (kashiwaraE C i) (h.stable_e i) b.1 = 0 ↔
      kashiwaraE C i x ∈ (RatFunc.X : RatFunc ℚ) • L := by
    rw [← hx, onClasses_mk, Submodule.Quotient.mk_eq_zero]
    rfl
  refine (within_eq_none_iff B).trans (Iff.trans ?_ h1)
  exact ⟨(onClasses_stable_e_mem_or h i b).resolve_left, fun h0 => h0 ▸ h.zero_notMem⟩

/-- The operator `f̃_i` of the crystal sends `b` to the class of `f̃_i x`, for an element `x` of `L`
with class `b`; it never takes the value `0`. -/
theorem crystal_f (h : IsCrystalBasis C L B) (W : WeightLattice C P) (i : I) (b : B) (x : L)
    (hx : Submodule.Quotient.mk x = b.1) :
    ∃ b' : B, (crystal h W).f i b = some b' ∧
      Submodule.Quotient.mk (⟨kashiwaraF C i x, h.stable_f i x x.2⟩ : L) = b'.1 := by
  refine ⟨⟨_, onClasses_stable_f_mem h i b⟩, (within_eq_some_iff B).mpr rfl, ?_⟩
  rw [← onClasses_mk, hx]

/-- The crystal attached to a crystal basis is upper normal: `ε_i(b)` is the largest `k` for which
`ẽ_i ^ k b` is not `0`, for the operator `ẽ_i` of the crystal. -/
theorem isUpperNormal_crystal (h : IsCrystalBasis C L B) (W : WeightLattice C P) :
    (crystal h W).IsUpperNormal := by
  have key : ∀ (i : I) (k : ℕ) (b : B),
      (crystal h W).eIter i k b = none ↔
        (onClasses (kashiwaraE C i) (h.stable_e i) ^ k) b.1 = 0 := by
    intro i k
    induction k with
    | zero => exact fun b => iff_of_false (by simp) fun h0 => h.zero_notMem (h0 ▸ b.2)
    | succ k ih =>
      intro b
      rw [AbstractCrystal.eIter_succ', pow_succ, Module.End.mul_apply]
      cases hb : (crystal h W).e i b with
      | none =>
        refine iff_of_true rfl ?_
        rw [(onClasses_stable_e_mem_or h i b).resolve_left ((within_eq_none_iff B).mp hb), map_zero]
      | some b' =>
        rw [(within_eq_some_iff B).mp hb]
        exact ih b'
  refine AbstractCrystal.isUpperNormal_of_exists_nat _ fun i b => ⟨epsilon h i b, rfl, ?_, ?_⟩
  all_goals
    have h1 := isGreatest_pow_apply_ne_zero (onClasses (kashiwaraE C i) (h.stable_e i)) (x := b.1)
      (fun h0 => h.zero_notMem (h0 ▸ b.2)) (exists_pow_onClasses_eq_zero h i b)
  · exact (key i _ b).not.mpr h1.1
  · by_contra h2
    exact absurd (h1.2 ((key i _ b).not.mp h2)) (Nat.not_succ_le_self _)

/-! ### The crystal `B(∞)` -/

variable (C) in
/-- The member of `B(∞)` that is the class of the divided power `θ_i^(n)`. -/
noncomputable def powerClass (i : I) (n : ℕ) : LusztigAlgebraB.crystal C :=
  ⟨Submodule.Quotient.mk ⟨_, dividedPower_theta_mem_monomialSpan C i n⟩,
    (mk_mem_crystal_iff C _).mpr (mk_dividedPower_theta_mem_monomialResidues C i n)⟩

/-- The class of `θ_i^(n)` has weight `-n α_i` in `B(∞)`. -/
theorem infinity_wt_powerClass (W : WeightLattice C P) (i : I) (n : ℕ) :
    (infinity W).wt (powerClass C i n) = -(n • W.root i) := by
  have h := crystal_wt (IntegrableModule.RootForm.loopOutput C).lusztigIsCrystalBasis W
    (powerClass C i n) _ ⟨_, dividedPower_theta_mem_monomialSpan C i n⟩
    (dividedPower_theta_mem_weightSpace C _ i n) rfl
  rwa [Finsupp.sum_single_index (h := fun j k => k • W.root j) (zero_smul ℕ _)] at h

/-- In `B(∞)` the operator `f̃_i` sends the class of `θ_i^(n)` to that of `θ_i^(n + 1)`. -/
theorem infinity_f_powerClass (W : WeightLattice C P) (i : I) (n : ℕ) :
    (infinity W).f i (powerClass C i n) = some (powerClass C i (n + 1)) := by
  obtain ⟨b, hb, hx⟩ := crystal_f (IntegrableModule.RootForm.loopOutput C).lusztigIsCrystalBasis W i
    (powerClass C i n) ⟨_, dividedPower_theta_mem_monomialSpan C i n⟩ rfl
  refine hb.trans (congrArg some (Subtype.ext (hx.symm.trans (congrArg _ (Subtype.ext ?_)))))
  exact kashiwaraF_dividedPower C i n

/-- In `B(∞)` every operator `ẽ_i` sends the class of `1` to `0`. -/
theorem infinity_e_one (W : WeightLattice C P) (i j : I) :
    (infinity W).e j (powerClass C i 0) = none := by
  have h := (congrArg (kashiwaraE C j) (dividedPower_theta_zero C i)).trans (kashiwaraE_one C j)
  exact (crystal_e_eq_none_iff _ W j _ ⟨_, dividedPower_theta_mem_monomialSpan C i 0⟩ rfl).mpr
    (h ▸ zero_mem _)

/-- The class of `θ_i^(n)` in `B(∞)` has `ε_i = n` and `φ_i = -n`. -/
theorem infinity_ε_φ_powerClass (W : WeightLattice C P) (i : I) (n : ℕ) :
    (infinity W).ε i (powerClass C i n) = ((n : ℤ) : WithBot ℤ) ∧
      (infinity W).φ i (powerClass C i n) = ((-n : ℤ) : WithBot ℤ) := by
  have hε : (infinity W).ε i (powerClass C i n) = ((n : ℤ) : WithBot ℤ) := by
    induction n with
    | zero =>
      exact ((isUpperNormal_crystal _ W).e_eq_none_iff i _).mp (infinity_e_one W i i)
    | succ n ih =>
      rw [(infinity W).ε_of_f i _ _ (infinity_f_powerClass W i n), ih]
      rfl
  refine ⟨hε, ?_⟩
  rw [(infinity W).φ_eq_ε_add, hε, infinity_wt_powerClass, map_neg, map_nsmul, W.coroot_root,
    C.cartan_diag, ← WithBot.coe_add]
  congr 1
  rw [nsmul_eq_mul]
  ring

/-- When there is an index, `B(∞)` is not lower normal: `φ_i` is `0` on the class of `1`, which
`f̃_i` does not send to `0`. -/
theorem not_isLowerNormal_infinity (W : WeightLattice C P) (i : I) :
    ¬ (infinity W).IsLowerNormal := fun h => by
  have h1 := (h.f_eq_none_iff i (powerClass C i 0)).mpr (infinity_ε_φ_powerClass W i 0).2
  rw [infinity_f_powerClass] at h1
  exact absurd h1 (by simp)

/-- Every member of `B(∞)` is obtained from the class of `1` by the operators `f̃_i`. -/
theorem infinity_generatedBy (W : WeightLattice C P) (u : LusztigAlgebraB.crystal C)
    (x : crystalLattice C) (hx : (x : LusztigAlgebraB C) = 1) (hu : Submodule.Quotient.mk x = u.1) :
    (infinity W).generatedBy u = Set.univ := by
  have key : ∀ l : List I, ∃ b ∈ (infinity W).generatedBy u, ∃ y : crystalLattice C,
      (y : LusztigAlgebraB C) = (l.map (kashiwaraF C)).prod 1 ∧ Submodule.Quotient.mk y = b.1 := by
    intro l
    induction l with
    | nil => exact ⟨u, (infinity W).self_mem_generatedBy u, x, hx, hu⟩
    | cons i l ih =>
      obtain ⟨b, hb, y, hy, hyb⟩ := ih
      obtain ⟨b', hb', hyb'⟩ := crystal_f _ W i b y hyb
      refine ⟨b', (infinity W).f_mem_generatedBy hb hb', _, ?_, hyb'⟩
      rw [List.map_cons, List.prod_cons, Module.End.mul_apply, ← hy]
  refine Set.eq_univ_of_forall fun b => ?_
  obtain ⟨-, l, y, hy, hyb⟩ := b.2
  obtain ⟨b', hb', z, hz, hzb⟩ := key l
  have h : b' = b :=
    Subtype.ext (hzb.symm.trans ((congrArg _ (Subtype.ext (hz.trans hy.symm))).trans hyb))
  exact h ▸ hb'

/-- The crystal satisfies the conditions of `IsInfinityCrystal`, which single out `B(∞)` among the
abstract crystals. -/
theorem isInfinityCrystal_infinity (W : WeightLattice C P) :
    IsInfinityCrystal W (infinity W) := by
  have h := (IntegrableModule.RootForm.loopOutput C).lusztigIsCrystalBasis
  refine ⟨isUpperNormal_crystal h W, fun b => b.1, ⟨Subtype.val_injective, Subtype.range_coe,
    fun i b x hx => ⟨⟨⟨kashiwaraE C i x, h.stable_e i x x.2⟩, rfl, ?_⟩, ?_⟩⟩,
    fun b x ν hx hν => crystal_wt h W b ν x hν hx⟩
  · cases hb : (infinity W).e i b with
    | none =>
      have h1 := (crystal_e_eq_none_iff h W i b x hx).mp hb
      exact ((Submodule.Quotient.mk_eq_zero (Submodule.comap (crystalLattice C).subtype
        ((RatFunc.X : RatFunc ℚ) • crystalLattice C))).mpr h1).symm
    | some b' => exact ((crystal_e_eq_some_iff h W i b b' x hx).mp hb).symm
  · obtain ⟨b', hb, hx'⟩ := crystal_f h W i b x hx
    exact ⟨_, rfl, (congrArg (fun o => Option.elim o 0 Subtype.val) hb).trans hx'.symm⟩

end Published3.InfinityCrystalSanity
