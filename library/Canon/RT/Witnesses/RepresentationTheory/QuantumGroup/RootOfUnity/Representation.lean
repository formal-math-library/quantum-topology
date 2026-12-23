import Canon.RepresentationTheory.QuantumGroup.RootOfUnity.Representation
import Mathlib.LinearAlgebra.Eigenspace.Basic


noncomputable section

open CategoryTheory

namespace RT.Witnesses.RepresentationTheory.QuantumGroup.RootOfUnity.Representation

open RootPairing

lemma units_int_cases (u : ℤˣ) : u = 1 ∨ u = -1 := Int.units_eq_one_or u

lemma isPerfPair_mul_int : (LinearMap.mul ℤ ℤ).IsPerfPair where
  bijective_left := ⟨fun a b h => by
      simpa only [LinearMap.mul_apply_apply, mul_one] using LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring (by simp only [LinearMap.mul_apply_apply, mul_one])⟩⟩
  bijective_right := ⟨fun a b h => by
      simpa only [LinearMap.flip_mul, LinearMap.mul_apply_apply, mul_one] using
        LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring
      (by simp only [LinearMap.flip_mul, LinearMap.mul_apply_apply, mul_one])⟩⟩

def unitsScale (c : ℤ) (hc : c ≠ 0) : ℤˣ ↪ ℤ :=
  ⟨fun u => c * u, fun _ _ h => Units.ext (mul_left_cancel₀ hc h)⟩

@[simp] lemma unitsScale_apply (c : ℤ) (hc : c ≠ 0) (u : ℤˣ) : unitsScale c hc u = c * u := rfl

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

lemma sl2_root (u : ℤˣ) : sl2.root u = 2 * u := by simp only [sl2, unitsScale_apply]

lemma sl2_coroot' (u : ℤˣ) (x : ℤ) : sl2.coroot' u x = x * u := by simp only [sl2,
    LinearMap.flip_apply, unitsScale_apply, one_mul, LinearMap.mul_apply_apply]

lemma sl2_pairing (u v : ℤˣ) : sl2.pairing u v = 2 * u * v := by
  rw [← root_coroot_eq_pairing]; simp only [sl2, unitsScale_apply, one_mul,
      LinearMap.mul_apply_apply, mul_assoc]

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

lemma sl2Base_isPos_one : sl2Base.IsPos 1 := by
  rw [Base.isPos_iff,
    Base.height_one_of_mem_support (b := sl2Base) (i := 1) (Finset.mem_singleton_self 1)]
  norm_num

lemma sl2Base_not_isPos_neg_one : ¬ sl2Base.IsPos (-1) := by
  rw [Base.isPos_iff, Base.height_eq_sum (b := sl2Base) (f := fun _ => -1) ?_] <;>
    simp only [sl2, sl2Base, Int.reduceNeg, Finset.sum_neg_distrib, Finset.sum_const,
        Finset.card_singleton, Int.nsmul_eq_mul, Nat.cast_one, mul_one, Int.neg_pos, Int.reduceLT,
        not_false_eq_true, unitsScale_apply, Units.val_neg, Units.val_one, mul_neg,
        Int.zsmul_eq_mul, neg_mul, one_mul, Finset.sum_singleton]

lemma sl2Base_isPos_iff (u : ℤˣ) : sl2Base.IsPos u ↔ u = 1 := by
  rcases units_int_cases u with rfl | rfl
  · exact iff_of_true sl2Base_isPos_one rfl
  · exact iff_of_false sl2Base_not_isPos_neg_one (by decide)

lemma sl2Base_filter_isPos {d : DecidablePred sl2Base.IsPos} :
    @Finset.filter ℤˣ sl2Base.IsPos d Finset.univ = {1} := by
  ext u
  rw [Finset.mem_filter, sl2Base_isPos_iff, Finset.mem_singleton]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

lemma sl2_rhoPairing (u : ℤˣ) : sl2Base.rhoPairing u = u := by
  rw [Base.rhoPairing, sl2Base_filter_isPos, Finset.sum_singleton, sl2_pairing]
  rcases units_int_cases u with rfl | rfl <;> norm_num

lemma sl2_shiftedPairing (μ : ℤ) (u : ℤˣ) : sl2Base.shiftedPairing μ u = (μ + 1) * u := by
  rw [Base.shiftedPairing, sl2_coroot', sl2_rhoPairing]; ring

lemma sl2_reflection_apply (u : ℤˣ) (x : ℤ) : sl2.reflection u x = -x := by
  rw [reflection_apply, sl2_coroot', sl2_root, smul_eq_mul]
  rcases units_int_cases u with rfl | rfl <;> simp <;> ring


def natWt (ν : ℤ) : Submodule ℚ (ℚ × ℚ) :=
  if ν = 1 then LinearMap.range (LinearMap.inl ℚ ℚ ℚ)
  else if ν = -1 then LinearMap.range (LinearMap.inr ℚ ℚ ℚ) else ⊥

def natE : Module.End ℚ (ℚ × ℚ) := (LinearMap.inl ℚ ℚ ℚ).comp (LinearMap.snd ℚ ℚ ℚ)


def natCartan : Subalgebra ℚ (Module.End ℚ (ℚ × ℚ)) := (Algebra.lmul ℚ (ℚ × ℚ)).range

def natCartanEquiv : (ℚ × ℚ) ≃ₐ[ℚ] natCartan :=
  AlgEquiv.ofInjective _ (Algebra.lmul_injective (R := ℚ) (A := ℚ × ℚ))

def natChar (ν : ℤ) : natCartan →ₐ[ℚ] ℚ :=
  if ν = -1 then (AlgHom.snd ℚ ℚ ℚ).comp natCartanEquiv.symm.toAlgHom
  else (AlgHom.fst ℚ ℚ ℚ).comp natCartanEquiv.symm.toAlgHom

lemma natCartan_elim (h : natCartan) : h = natCartanEquiv (natCartanEquiv.symm h) := by simp

theorem natWt_isWeightGrading : Module.IsWeightGrading natCartan natChar natWt := by
  intro ν x hx h
  rw [natCartan_elim h]
  generalize natCartanEquiv.symm h = a
  have hcoe : ((natCartanEquiv a : natCartan) : Module.End ℚ (ℚ × ℚ)) = Algebra.lmul ℚ _ a :=
    AlgEquiv.ofInjective_apply _ _ a
  rw [Module.End.smul_def, hcoe]
  unfold natWt at hx
  unfold natChar
  split_ifs at hx ⊢
  all_goals first
    | (exfalso; omega)
    | (obtain ⟨c, rfl⟩ := hx; ext <;> simp)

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

instance natWt_decomposition : DirectSum.Decomposition natWt :=
  natWt_isInternal.chooseDecomposition

def natDeg (ν : ℤ) : Submodule ℚ (Module.End ℚ (ℚ × ℚ)) where
  carrier := {a | ∀ j, ∀ x ∈ natWt j, a x ∈ natWt (ν + j)}
  add_mem' ha hb j x hx := Submodule.add_mem _ (ha j x hx) (hb j x hx)
  zero_mem' _ _ _ := Submodule.zero_mem _
  smul_mem' c _ ha j x hx := Submodule.smul_mem _ c (ha j x hx)

instance natDeg_gradedSMul : SetLike.GradedSMul natDeg natWt where
  smul_mem _ _ _ _ ha hx := ha _ _ hx

lemma natE_mem_natDeg_two : natE ∈ natDeg 2 := by
  intro j x hx
  unfold natWt at hx ⊢
  split_ifs at hx ⊢ <;> first
    | (exfalso; omega)
    | (rw [Submodule.mem_bot] at hx; subst hx; simp)
    | (obtain ⟨c, rfl⟩ := hx; exact ⟨c, by simp [natE]⟩)
    | (obtain ⟨c, rfl⟩ := hx; simp [natE])

instance natDeg_gradedMonoid : SetLike.GradedMonoid natDeg where
  one_mem j x hx := by simpa using hx
  mul_mem i j a b ha hb k x hx := by
    rw [add_assoc]
    exact ha _ _ (hb k x hx)

def natP₁ : Module.End ℚ (ℚ × ℚ) := (LinearMap.inl ℚ ℚ ℚ).comp (LinearMap.fst ℚ ℚ ℚ)

def natP₂ : Module.End ℚ (ℚ × ℚ) := (LinearMap.inr ℚ ℚ ℚ).comp (LinearMap.snd ℚ ℚ ℚ)

def natH : Module.End ℚ (ℚ × ℚ) := natP₁ - natP₂

lemma natH_apply_of_mem {j : ℤ} {x : ℚ × ℚ} (hx : x ∈ natWt j) : natH x = (j : ℚ) • x := by
  unfold natWt at hx
  split_ifs at hx with h1 h2
  · subst h1; obtain ⟨c, rfl⟩ := hx; ext <;> simp [natH, natP₁, natP₂]
  · subst h2; obtain ⟨c, rfl⟩ := hx; ext <;> simp [natH, natP₁, natP₂]
  · rw [Submodule.mem_bot] at hx; subst hx; simp

def natAdH : Module.End ℚ (Module.End ℚ (ℚ × ℚ)) :=
  LinearMap.mulLeft ℚ natH - LinearMap.mulRight ℚ natH

lemma natDeg_le_eigenspace (ν : ℤ) : natDeg ν ≤ Module.End.eigenspace natAdH (ν : ℚ) := by
  intro a ha
  rw [Module.End.mem_eigenspace_iff]
  have key : ∀ x ∈ ⨆ j, natWt j, natAdH a x = ((ν : ℚ) • a) x := by
    intro x hx
    induction hx using Submodule.iSup_induction' with
    | mem j x hx =>
      simp only [natAdH, LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
        Module.End.mul_apply, natH_apply_of_mem hx, natH_apply_of_mem (ha j x hx), map_smul,
        LinearMap.smul_apply]
      push_cast
      rw [add_smul, add_sub_cancel_right]
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  exact LinearMap.ext fun x => key x (natWt_isInternal.submodule_iSup_eq_top ▸ Submodule.mem_top)

lemma natP₁_add_natP₂ : natP₁ + natP₂ = 1 := by
  ext <;> simp [natP₁, natP₂]

lemma natP₁_mul_mem (a : Module.End ℚ (ℚ × ℚ)) : natP₁ * a * natP₁ ∈ natDeg 0 := by
  intro j x hx
  unfold natWt at hx ⊢
  split_ifs at hx ⊢ <;> first
    | (exfalso; omega)
    | (rw [Submodule.mem_bot] at hx; subst hx; simp)
    | (obtain ⟨c, rfl⟩ := hx; exact ⟨_, rfl⟩)
    | (obtain ⟨c, rfl⟩ := hx; simp [natP₁, Prod.mk_zero_zero])

lemma natP₂_mul_mem (a : Module.End ℚ (ℚ × ℚ)) : natP₂ * a * natP₂ ∈ natDeg 0 := by
  intro j x hx
  unfold natWt at hx ⊢
  split_ifs at hx ⊢ <;> first
    | (exfalso; omega)
    | (rw [Submodule.mem_bot] at hx; subst hx; simp)
    | (obtain ⟨c, rfl⟩ := hx; exact ⟨_, rfl⟩)
    | (obtain ⟨c, rfl⟩ := hx; simp [natP₂, Prod.mk_zero_zero])

lemma natP₁_mul_natP₂_mem (a : Module.End ℚ (ℚ × ℚ)) : natP₁ * a * natP₂ ∈ natDeg 2 := by
  intro j x hx
  unfold natWt at hx ⊢
  split_ifs at hx ⊢ <;> first
    | (exfalso; omega)
    | (rw [Submodule.mem_bot] at hx; subst hx; simp)
    | (obtain ⟨c, rfl⟩ := hx; exact ⟨_, rfl⟩)
    | (obtain ⟨c, rfl⟩ := hx; simp [natP₁, natP₂, Prod.mk_zero_zero])

lemma natP₂_mul_natP₁_mem (a : Module.End ℚ (ℚ × ℚ)) : natP₂ * a * natP₁ ∈ natDeg (-2) := by
  intro j x hx
  unfold natWt at hx ⊢
  split_ifs at hx ⊢ <;> first
    | (exfalso; omega)
    | (rw [Submodule.mem_bot] at hx; subst hx; simp)
    | (obtain ⟨c, rfl⟩ := hx; exact ⟨_, rfl⟩)
    | (obtain ⟨c, rfl⟩ := hx; simp [natP₁, natP₂, Prod.mk_zero_zero])

theorem natDeg_isInternal : DirectSum.IsInternal natDeg := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (((Module.End.eigenspaces_iSupIndep natAdH).comp Int.cast_injective).mono
      natDeg_le_eigenspace) ?_
  refine eq_top_iff.2 fun a _ => ?_
  have ha : a = natP₁ * a * natP₁ + natP₂ * a * natP₂ + natP₁ * a * natP₂ + natP₂ * a * natP₁ :=
    calc a = (natP₁ + natP₂) * a * (natP₁ + natP₂) := by rw [natP₁_add_natP₂, one_mul, mul_one]
      _ = _ := by simp only [add_mul, mul_add]; abel
  rw [ha]
  exact add_mem (add_mem (add_mem (Submodule.mem_iSup_of_mem 0 (natP₁_mul_mem a))
    (Submodule.mem_iSup_of_mem 0 (natP₂_mul_mem a)))
    (Submodule.mem_iSup_of_mem 2 (natP₁_mul_natP₂_mem a)))
    (Submodule.mem_iSup_of_mem (-2) (natP₂_mul_natP₁_mem a))

instance natDeg_decomposition : DirectSum.Decomposition natDeg :=
  natDeg_isInternal.chooseDecomposition

instance natDeg_gradedAlgebra : GradedAlgebra natDeg :=
  { natDeg_gradedMonoid, natDeg_decomposition with }

lemma finrank_natWt_one : Module.finrank ℚ (natWt 1) = 1 := by
  rw [show natWt 1 = LinearMap.range (LinearMap.inl ℚ ℚ ℚ) by simp [natWt],
    LinearMap.finrank_range_of_inj LinearMap.inl_injective, Module.finrank_self]

def sl2Setup :
    sl2Base.RankOneTranslationSetup natDeg natCartan natChar 3 (ℚ × ℚ) where
  β := 1
  isPos := sl2Base_isPos_one
  lam := 0
  mu := 1
  rankOne := true
  facet _ n := by
    simp only [sl2_shiftedPairing, Units.val_one, mul_one, Nat.cast_ofNat]
    omega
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

end RT.Witnesses.RepresentationTheory.QuantumGroup.RootOfUnity.Representation
