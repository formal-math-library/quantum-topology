import Canon.RepresentationTheory.QuantumGroup.RootOfUnity.Representation

noncomputable section

namespace RankOneSetupWidening

open RootPairing

/-- Auxiliary: `ℤˣ = {1, -1}`.
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §11.1.
Catalogue: rt-con-rank-one-translation-setup. -/
theorem units_int_cases (u : ℤˣ) : u = 1 ∨ u = -1 := Int.units_eq_one_or u

/-- Auxiliary: multiplication `ℤ × ℤ → ℤ` is a perfect pairing.
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §11.1.
Catalogue: rt-con-rank-one-translation-setup. -/
theorem isPerfPair_mul_int : (LinearMap.mul ℤ ℤ).IsPerfPair where
  bijective_left := ⟨fun a b h => by
      simpa only [LinearMap.mul_apply_apply, mul_one] using LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring (by simp only [LinearMap.mul_apply_apply, mul_one])⟩⟩
  bijective_right := ⟨fun a b h => by
      simpa only [LinearMap.flip_mul, LinearMap.mul_apply_apply, mul_one] using
        LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring
      (by simp only [LinearMap.flip_mul, LinearMap.mul_apply_apply, mul_one])⟩⟩

/-- The embedding `ℤˣ ↪ ℤ`, `u ↦ c u`, for `c ≠ 0`.
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §11.1.
Catalogue: rt-con-rank-one-translation-setup. -/
def unitsScale (c : ℤ) (hc : c ≠ 0) : ℤˣ ↪ ℤ :=
  ⟨fun u => c * u, fun _ _ h => Units.ext (mul_left_cancel₀ hc h)⟩

/-- The value of `unitsScale`.
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §11.1.
Catalogue: rt-con-rank-one-translation-setup. -/
@[simp] theorem unitsScale_apply (c : ℤ) (hc : c ≠ 0) (u : ℤˣ) : unitsScale c hc u = c * u := rfl

/-- The root datum of `SL₂`: `X = Y = ℤ`, roots `±2`, coroots `±1`, indexed by `ℤˣ`.
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §11.1.
Catalogue: rt-con-rank-one-translation-setup. -/
def sl2 : RootPairing ℤˣ ℤ ℤ ℤ where
  toLinearMap := LinearMap.mul ℤ ℤ
  isPerfPair_toLinearMap := isPerfPair_mul_int
  root := unitsScale 2 two_ne_zero
  coroot := unitsScale 1 one_ne_zero
  root_coroot_two u := by rcases units_int_cases u with rfl | rfl <;> simp only [unitsScale_apply,
      Units.val_one, mul_one, LinearMap.mul_apply_apply, Units.val_neg, Int.reduceNeg, mul_neg,
      map_neg, LinearMap.neg_apply, neg_neg]
  reflectionPerm _ := Equiv.neg ℤˣ
  reflectionPerm_root u v := by
    rcases units_int_cases u with rfl | rfl <;> rcases units_int_cases v with rfl | rfl <;>
      simp only [unitsScale_apply, Units.val_one, mul_one, LinearMap.mul_apply_apply,
        Int.zsmul_eq_mul, Int.reduceMul, Int.reduceSub, Equiv.neg_apply, Units.val_neg,
        Int.reduceNeg, mul_neg, map_neg, LinearMap.neg_apply, neg_mul, sub_neg_eq_add,
        Int.reduceAdd, neg_neg]
  reflectionPerm_coroot u v := by
    rcases units_int_cases u with rfl | rfl <;> rcases units_int_cases v with rfl | rfl <;>
      simp only [unitsScale_apply, Units.val_one, mul_one, LinearMap.mul_apply_apply,
        Int.zsmul_eq_mul, Int.reduceSub, Equiv.neg_apply, Units.val_neg, Int.reduceNeg, mul_neg,
        sub_neg_eq_add, Int.reduceAdd, neg_neg, map_neg, LinearMap.neg_apply]

/-- The roots of `sl2`: `root u = 2 u`.
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §11.1.
Catalogue: rt-con-rank-one-translation-setup. -/
theorem sl2_root (u : ℤˣ) : sl2.root u = 2 * u := by simp only [sl2, unitsScale_apply]

/-- The base `{α}`, `α = 2`, of `sl2`.
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §11.1.
Catalogue: rt-con-rank-one-translation-setup. -/
def sl2Base : sl2.Base where
  support := {1}
  linearIndepOn_root := by
    rw [Finset.coe_singleton]; exact LinearIndepOn.singleton (by simp only [sl2, unitsScale_apply,
        Units.val_one, mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true])
  linearIndepOn_coroot := by
    rw [Finset.coe_singleton]; exact LinearIndepOn.singleton (by simp only [sl2, unitsScale_apply,
        Units.val_one, mul_one, ne_eq, one_ne_zero, not_false_eq_true])
  root_mem_or_neg_mem u := by
    rcases units_int_cases u with rfl | rfl
    · exact Or.inl (AddSubmonoid.subset_closure ⟨1, by simp only [Finset.coe_singleton,
        Set.mem_singleton_iff], rfl⟩)
    · exact Or.inr (AddSubmonoid.subset_closure ⟨1, by simp only [Finset.coe_singleton,
        Set.mem_singleton_iff], by simp only [sl2, unitsScale_apply, Units.val_one, mul_one,
        Units.val_neg, Int.reduceNeg, mul_neg, neg_neg]⟩)
  coroot_mem_or_neg_mem u := by
    rcases units_int_cases u with rfl | rfl
    · exact Or.inl (AddSubmonoid.subset_closure ⟨1, by simp only [Finset.coe_singleton,
        Set.mem_singleton_iff], rfl⟩)
    · exact Or.inr (AddSubmonoid.subset_closure ⟨1, by simp only [Finset.coe_singleton,
        Set.mem_singleton_iff], by simp only [sl2, unitsScale_apply, Units.val_one, mul_one,
        Units.val_neg, Int.reduceNeg, mul_neg, neg_neg]⟩)

/-- The simple root `α = 2` is positive.
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §11.1.
Catalogue: rt-con-rank-one-translation-setup. -/
theorem sl2Base_isPos_one : sl2Base.IsPos 1 := by
  rw [Base.isPos_iff,
    Base.height_one_of_mem_support (b := sl2Base) (i := 1) (Finset.mem_singleton_self 1)]
  norm_num

/-- The grading of an algebra `U` placed in degree `0`: `U_0 = U`, `U_ν = 0` for `ν ≠ 0`.
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §11.1.
Catalogue: rt-con-rank-one-translation-setup. -/
def degZero (R U : Type*) [CommRing R] [Ring U] [Algebra R U] (ν : ℤ) : Submodule R U :=
  if ν = 0 then ⊤ else ⊥

/-- An algebra placed in degree `0` is the internal direct sum of its graded pieces.
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §11.1.
Catalogue: rt-con-rank-one-translation-setup. -/
theorem degZero_isInternal (R U : Type*) [CommRing R] [Ring U] [Algebra R U] :
    DirectSum.IsInternal (degZero R U) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · intro i
    by_cases hi : i = 0
    · subst hi
      have h : (⨆ j, ⨆ (_ : j ≠ 0), degZero R U j) = ⊥ :=
        iSup₂_eq_bot.2 fun j hj => by simp [degZero, hj]
      rw [h]
      exact disjoint_bot_right
    · simp [degZero, hi]
  · exact eq_top_iff.2 (le_iSup_of_le 0 (by simp [degZero]))

/-- The decomposition of an algebra placed in degree `0`.
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §11.1.
Catalogue: rt-con-rank-one-translation-setup. -/
instance degZero_decomposition (R U : Type*) [CommRing R] [Ring U] [Algebra R U] :
    DirectSum.Decomposition (degZero R U) :=
  (degZero_isInternal R U).chooseDecomposition

/-- An algebra placed in degree `0` is a graded monoid.
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §11.1.
Catalogue: rt-con-rank-one-translation-setup. -/
instance degZero_gradedMonoid (R U : Type*) [CommRing R] [Ring U] [Algebra R U] :
    SetLike.GradedMonoid (degZero R U) where
  one_mem := by simp [degZero]
  mul_mem := by
    intro i j a b ha hb
    by_cases hi : i = 0
    · by_cases hj : j = 0
      · simp [degZero, hi, hj]
      · simp only [degZero, hj, if_false, Submodule.mem_bot] at hb
        simp [hb]
    · simp only [degZero, hi, if_false, Submodule.mem_bot] at ha
      simp [ha]

/-- An algebra placed in degree `0` is a graded algebra.
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §11.1.
Catalogue: rt-con-rank-one-translation-setup. -/
instance degZero_gradedAlgebra (R U : Type*) [CommRing R] [Ring U] [Algebra R U] :
    GradedAlgebra (degZero R U) :=
  { degZero_gradedMonoid R U, degZero_decomposition R U with }

/-- The weight spaces of `L = ℚ²`: `L_1 = ℚ × 0`, `L_{-1} = 0 × ℚ`, `L_ν = 0` otherwise.
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §11.1.
Catalogue: rt-con-rank-one-translation-setup. -/
def natWt (ν : ℤ) : Submodule ℚ (ℚ × ℚ) :=
  if ν = 1 then LinearMap.range (LinearMap.inl ℚ ℚ ℚ)
  else if ν = -1 then LinearMap.range (LinearMap.inr ℚ ℚ ℚ) else ⊥

/-- `ℚ² = L_1 ⊕ L_{-1}`.
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §11.1.
Catalogue: rt-con-rank-one-translation-setup. -/
theorem natWt_isInternal : DirectSum.IsInternal natWt := by
  have hle : ∀ i j : ℤ, j ≠ i → i = 1 ∨ i = -1 → natWt j ≤ natWt (-i) := by
    intro i j hji hi
    unfold natWt
    rcases hi with rfl | rfl <;> split_ifs <;>
      first | (exfalso; omega) | exact le_rfl | exact bot_le
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · intro i
    by_cases hi : i = 1 ∨ i = -1
    · refine Disjoint.mono_right (iSup₂_le fun j hj => hle i j hj hi) ?_
      rcases hi with rfl | rfl
      · simpa [natWt] using LinearMap.disjoint_inl_inr
      · simpa [natWt] using (LinearMap.disjoint_inl_inr (R := ℚ) (M := ℚ) (M₂ := ℚ)).symm
    · rw [not_or] at hi
      simp [natWt, hi.1, hi.2]
  · refine eq_top_iff.2 ?_
    rw [← LinearMap.sup_range_inl_inr]
    exact sup_le (le_iSup_of_le 1 (by simp [natWt])) (le_iSup_of_le (-1) (by simp [natWt]))

/-- The decomposition `ℚ² = L_1 ⊕ L_{-1}`.
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §11.1.
Catalogue: rt-con-rank-one-translation-setup. -/
instance natWt_decomposition : DirectSum.Decomposition natWt :=
  natWt_isInternal.chooseDecomposition

/-- `U = ℚ × ℚ`, placed in degree `0` and acting diagonally, keeps each weight space of `ℚ²`.
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §11.1.
Catalogue: rt-con-rank-one-translation-setup. -/
instance diag_gradedSMul : SetLike.GradedSMul (degZero ℚ (ℚ × ℚ)) natWt where
  smul_mem := by
    intro i j a x ha hx
    by_cases hi : i = 0
    · subst hi
      rw [vadd_eq_add, zero_add]
      unfold natWt at hx ⊢
      split_ifs at hx ⊢ with h1 h2
      · obtain ⟨c, rfl⟩ := hx
        exact ⟨a.1 * c, by ext <;> simp⟩
      · obtain ⟨c, rfl⟩ := hx
        exact ⟨a.2 * c, by ext <;> simp⟩
      · rw [Submodule.mem_bot] at hx ⊢
        simp [hx]
    · simp only [degZero, hi, if_false, Submodule.mem_bot] at ha
      simp [ha]

/-- The characters of `u⁰ = U = ℚ × ℚ`: `pr₂` on the weight `-1`, `pr₁` otherwise.
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §11.1.
Catalogue: rt-con-rank-one-translation-setup. -/
def diagChar (ν : ℤ) : (⊤ : Subalgebra ℚ (ℚ × ℚ)) →ₐ[ℚ] ℚ :=
  if ν = -1 then (AlgHom.snd ℚ ℚ ℚ).comp (⊤ : Subalgebra ℚ (ℚ × ℚ)).val
  else (AlgHom.fst ℚ ℚ ℚ).comp (⊤ : Subalgebra ℚ (ℚ × ℚ)).val

/-- `u⁰ = ℚ × ℚ` acts on `L_ν` through `diagChar ν`.
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §11.1.
Catalogue: rt-con-rank-one-translation-setup. -/
theorem natWt_isWeightGrading :
    Module.IsWeightGrading (⊤ : Subalgebra ℚ (ℚ × ℚ)) diagChar natWt := by
  intro ν x hx h
  unfold natWt at hx
  unfold diagChar
  split_ifs at hx ⊢
  all_goals first
    | (exfalso; omega)
    | (obtain ⟨c, rfl⟩ := hx; ext <;> simp)

/-- `L_1 = ℚ × 0` is one-dimensional.
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §11.1.
Catalogue: rt-con-rank-one-translation-setup. -/
theorem finrank_natWt_one : Module.finrank ℚ (natWt 1) = 1 := by
  rw [show natWt 1 = LinearMap.range (LinearMap.inl ℚ ℚ ℚ) by simp [natWt],
    LinearMap.finrank_range_of_inj LinearMap.inl_injective, Module.finrank_self]

/-- The instance: the §11 data for `SL₂`, `p = 3`, situation (A), `β = α`, `λ = 0`, `μ = 1`, over
`U = ℚ × ℚ` placed in degree `0` and acting diagonally on `L = ℚ²` (weights `±1`), `e = (1, 0)`.
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §11.1.
Catalogue: rt-con-rank-one-translation-setup. -/
def diagSetup :
    sl2Base.RankOneTranslationSetup (degZero ℚ (ℚ × ℚ)) ⊤ diagChar 3 (ℚ × ℚ) where
  β := 1
  isPos := sl2Base_isPos_one
  lam := 0
  mu := 1
  rankOne := false
  facet h := absurd h Bool.false_ne_true
  wt := natWt
  compatible := natWt_isWeightGrading
  extremal := by
    refine ⟨?_, 1, fun ν' hν' => ?_⟩
    · intro h
      have hm : ((1 : ℚ), (0 : ℚ)) ∈ natWt (1 - 0) := by simp [natWt]
      rw [h, Submodule.mem_bot] at hm
      simp at hm
    · rw [one_smul, sub_zero]
      unfold natWt at hν'
      split_ifs at hν' with h1 h2
      · subst h1; simp
      · subst h2
        exact AddSubmonoid.subset_closure ⟨1, by simp [sl2Base], by rw [sl2_root]; rfl⟩
      · exact absurd rfl hν'
  finrank_wt := finrank_natWt_one
  e := (1, 0)
  e_mem := by simp [natWt]
  e_ne_zero := by simp

/-- The orbits of the instance are `({λ}, {μ}) = ({0}, {1})` (situation (A)).
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §11.1.
Catalogue: rt-con-rank-one-translation-setup. -/
theorem diagSetup_orbits : diagSetup.orbits = ({0}, {1}) := rfl

/-- The instance is not degenerate: `μ ≠ λ`.
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §11.1.
Catalogue: rt-con-rank-one-translation-setup. -/
theorem diagSetup_mu_ne_lam : diagSetup.mu ≠ diagSetup.lam := by
  show (1 : ℤ) ≠ 0
  norm_num

/-- The dropped assumption fails at the instance: the piece of `U` of degree `β` is `0`, so `U`
has no nonzero root vector `E_β`, which the quantum group of the print has in that degree.
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p, §11.1.
Catalogue: rt-con-rank-one-translation-setup. -/
theorem diagSetup_no_rootVector :
    ∀ a ∈ degZero ℚ (ℚ × ℚ) (sl2.root diagSetup.β), a = 0 := by
  intro a ha
  have h2 : sl2.root diagSetup.β ≠ 0 := by
    show sl2.root 1 ≠ 0
    rw [sl2_root]
    norm_num
  simpa [degZero, h2] using ha

end RankOneSetupWidening
