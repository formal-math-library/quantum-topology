import Canon.Other.Proofs.Category.ObjectGrading
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.Subobjects
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.TypicalTrace

/-!
# The modules `V_α` outside the integers and the semisimple degrees

For `α` not an integer `V_α` is projective. A module without integral weights is the
sum of such modules, spanned by its vectors killed by `E`, and the projective modules carry the
modified trace of the typical modules.
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits
open scoped TensorProduct

namespace Canon.UnrolledWeightModule

open UnrolledQuantumGroup

variable {r : ℕ} [r.AtLeastTwo] {α : ℂ} {X Y : UnrolledWeightModule r}

lemma eq_of_linearMap_eq {f g : X ⟶ Y} (h : linearMap f = linearMap g) : f = g :=
  ObjectProperty.hom_ext _ (FinDimModule.hom_ext (FGModuleCat.hom_ext h))

lemma isIso_of_bijective {f : X ⟶ Y} (h : Function.Bijective (linearMap f)) : IsIso f := by
  let e : X.obj ≅ Y.obj := FinDimModule.isoMk
    (LinearEquiv.ofBijective (linearMap f) h).toFGModuleCatIso
    fun u => LinearMap.ext fun x => linearMap_comm f u x
  let e' : X ≅ Y := ObjectProperty.isoMk _ e
  have : f = e'.hom := eq_of_linearMap_eq rfl
  rw [this]
  infer_instance

lemma modifiedDim_ne_zero (hα : α ∈ typicalParameters r) : modifiedDim r α ≠ 0 := fun h => by
  have e := modifiedDim_mul_sum hα 0
  rw [h, zero_mul, mul_zero, qPow_zero, mul_one] at e
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
    (Nat.cast_ne_zero.2 (NeZero.ne r)) e.symm

lemma highestWeightModule_Kinv (v : Fin r → ℂ) :
    (highestWeightModule r α).obj.action Kinv v =
      hwDiag r (fun i => qPow r (-hwWeight r α i)) v :=
  LinearMap.congr_fun (lift_Kinv _ _ _ _ _ (hw_rel r α)) v

lemma hwCoeff_ne_zero (hα : α ∈ typicalParameters r) {i : ℕ} (h0 : 0 < i) (hi : i < r) :
    hwCoeff r α i ≠ 0 := by
  refine mul_ne_zero (div_ne_zero (qBracket_natCast_ne_zero h0 hi) qBracket_one_ne_zero)
    (div_ne_zero ?_ qBracket_one_ne_zero)
  rw [ne_eq, qBracket_eq_zero_iff (NeZero.ne r)]
  rintro ⟨n, hn⟩
  rcases hα with hα | ⟨k, hk⟩
  · exact hα (r * n - r + i) (by push_cast; linear_combination hn)
  · have : (r : ℤ) ∣ i := ⟨k + 1 - n, by
      have e : ((i : ℤ) : ℂ) = (((r : ℤ) * (k + 1 - n) : ℤ) : ℂ) := by
        push_cast; linear_combination -hn + hk
      exact_mod_cast e⟩
    exact absurd (Int.le_of_dvd (by exact_mod_cast h0) this) (by exact_mod_cast hi.not_ge)

lemma loweringCoeff_hwWeight (j : ℕ) :
    loweringCoeff r (hwWeight r α (0 : ℕ)) j = hwCoeff r α (j + 1) := by
  rw [loweringCoeff, hwCoeff, hwWeight, eq_div_of_mul_eq qBracket_one_ne_zero
    ((mul_comm _ _).trans (qBracket_one_mul_qNat (r := r) (j + 1)))]
  push_cast
  ring_nf

omit [r.AtLeastTwo] in
lemma hwE_single_zero (hr : 0 < r) : hwE r α (Pi.single ⟨0, hr⟩ 1) = 0 := by
  funext k
  by_cases hk : (k : ℕ) + 1 < r
  · simp [hwE_apply _ _ k hk]
  · exact hwE_apply_last _ _ k (by omega)

omit [r.AtLeastTwo] in
lemma hwE_single_succ (j : ℕ) (hj : j + 1 < r) :
    hwE r α (Pi.single ⟨j + 1, hj⟩ 1) =
      hwCoeff r α (j + 1) • (Pi.single ⟨j, by omega⟩ 1 : Fin r → ℂ) := by
  funext ⟨k, hk⟩
  by_cases hk' : k + 1 < r
  · rw [hwE_apply _ _ k hk']
    by_cases q : k = j
    · subst q; simp
    · simp [Fin.ext_iff, q]
  · rw [hwE_apply_last _ _ ⟨k, hk⟩ (by dsimp; omega)]
    simp [Fin.ext_iff, show k ≠ j by omega]

/-- The linear map that sends the `i`-th standard vector of `V_α` to `F ^ i h`. -/
def highestLinearMap (h : X.obj) : (Fin r → ℂ) →ₗ[ℂ] X.obj :=
  (Pi.basisFun ℂ (Fin r)).constr ℂ fun i => X.obj.action (F ^ (i : ℕ)) h

lemma highestLinearMap_single (h : X.obj) (i : Fin r) :
    highestLinearMap h (Pi.single i 1) = X.obj.action (F ^ (i : ℕ)) h := by
  rw [highestLinearMap, ← Pi.basisFun_apply, Module.Basis.constr_basis]

lemma highestLinearMap_comm {h : X.obj} (hh : h ∈ weightSpace X.obj (hwWeight r α (0 : ℕ)))
    (hE : X.obj.action E h = 0) (u : UnrolledQuantumGroup.Carrier r) :
    highestLinearMap h ∘ₗ (highestWeightModule r α).obj.action u =
      X.obj.action u ∘ₗ highestLinearMap h := by
  have hu : u ∈ Algebra.adjoin ℂ ({E, F, H, K, Kinv} : Set (UnrolledQuantumGroup.Carrier r)) :=
    adjoin_generators (r := r) ▸ Algebra.mem_top
  have hF : ∀ i : ℕ, X.obj.action (F ^ i) h ∈ weightSpace X.obj (hwWeight r α i) := fun i => by
    rw [show hwWeight r α i = hwWeight r α (0 : ℕ) - 2 * i by
      rw [hwWeight, hwWeight]; push_cast; ring]
    exact F_pow_mem_weightSpace hh i
  induction hu using Algebra.adjoin_induction with
  | algebraMap c =>
    rw [AlgHom.commutes, AlgHom.commutes]
    exact LinearMap.ext fun v => map_smul (highestLinearMap h) c v
  | add a b _ _ ha hb =>
    rw [map_add, map_add, LinearMap.add_comp, ← ha, ← hb]
    exact LinearMap.comp_add _ _ _
  | mul a b _ _ ha hb =>
    rw [map_mul, map_mul]
    exact LinearMap.ext fun v =>
      (LinearMap.congr_fun ha ((highestWeightModule r α).obj.action b v)).trans
        (congrArg (X.obj.action a) (LinearMap.congr_fun hb v))
  | mem g hg =>
    refine (Pi.basisFun ℂ (Fin r)).ext fun i => ?_
    rw [Pi.basisFun_apply]
    show highestLinearMap h ((highestWeightModule r α).obj.action g (Pi.single i 1 : Fin r → ℂ)) =
      X.obj.action g (highestLinearMap h (Pi.single i 1))
    rw [highestLinearMap_single]
    rcases hg with rfl | rfl | rfl | rfl | rfl
    · refine (congrArg (highestLinearMap h) (highestWeightModule_E _)).trans ?_
      obtain ⟨_ | j, hi⟩ := i
      · rw [hwE_single_zero hi, map_zero]
        show 0 = X.obj.action E (X.obj.action (F ^ 0) h)
        rw [pow_zero, map_one, Module.End.one_apply, hE]
      · rw [hwE_single_succ j hi, map_smul, highestLinearMap_single]
        exact ((E_F_pow_highest X.property hh hE j).trans
          (by rw [loweringCoeff_hwWeight])).symm
    · refine (congrArg (highestLinearMap h) (highestWeightModule_F _)).trans ?_
      rw [← Module.End.mul_apply, ← map_mul, ← pow_succ']
      obtain ⟨j, hi⟩ := i
      by_cases hj : j + 1 < r
      · rw [hwF_single_of_lt j hj, highestLinearMap_single]
      · rw [show hwF r (Pi.single (⟨j, hi⟩ : Fin r) 1) = 0 from funext fun k => ?_, map_zero,
          F_pow_eq_zero (show r ≤ j + 1 by omega), map_zero, LinearMap.zero_apply]
        obtain ⟨_ | k, hk⟩ := k
        · exact hwF_apply_zero _ _ rfl
        · rw [hwF_apply_succ _ k hk]; simp [Fin.ext_iff, show k ≠ j by omega]
    · refine (congrArg (highestLinearMap h) ((highestWeightModule_H _).trans
        (hwDiag_single _ i))).trans ?_
      rw [map_smul, highestLinearMap_single, mem_weightSpace.1 (hF i)]
    · refine (congrArg (highestLinearMap h) ((LinearMap.congr_fun (lift_K _ _ _ _ _ (hw_rel r α))
        _).trans (hwDiag_single _ i))).trans ?_
      rw [map_smul, highestLinearMap_single, X.property.2 _ _ (hF i)]
    · refine (congrArg (highestLinearMap h) ((highestWeightModule_Kinv _).trans
        (hwDiag_single _ i))).trans ?_
      rw [map_smul, highestLinearMap_single, X.property.action_Kinv (hF i)]

/-- The morphism out of `V_α` given by a vector of weight `α + r - 1` killed by `E`. -/
def highestMap (h : X.obj) (hh : h ∈ weightSpace X.obj (hwWeight r α (0 : ℕ)))
    (hE : X.obj.action E h = 0) : highestWeightModule r α ⟶ X :=
  ObjectProperty.homMk ⟨FGModuleCat.ofHom (highestLinearMap h), highestLinearMap_comm hh hE⟩

lemma highestMap_single (h : X.obj) (hh : h ∈ weightSpace X.obj (hwWeight r α (0 : ℕ)))
    (hE : X.obj.action E h = 0) (i : Fin r) :
    linearMap (highestMap h hh hE) (Pi.single i 1 : Fin r → ℂ) =
      X.obj.action (F ^ (i : ℕ)) h :=
  highestLinearMap_single h i

/-- A morphism out of `V_α` with `α` not an integer is zero or injective. -/
lemma injective_of_ne_zero (hα : α ∈ typicalParameters r) {f : highestWeightModule r α ⟶ X}
    (hf : f ≠ 0) :
    Function.Injective (linearMap f) := by
  refine LinearMap.ker_eq_bot.1 ((Submodule.eq_bot_iff _).2 fun x hx => ?_)
  by_contra hx0
  set e : Fin r → ℂ := Pi.single ⟨0, NeZero.pos r⟩ 1
  -- some vector killed by `E` in the kernel, hence the highest one
  obtain ⟨w, hw, hw0, hwE⟩ : ∃ w : Fin r → ℂ, linearMap f w = 0 ∧ w ≠ 0 ∧
      (highestWeightModule r α).obj.action E w = (0 : Fin r → ℂ) := by
    classical
    have hex : ∃ n, (highestWeightModule r α).obj.action (E ^ n) x = 0 :=
      ⟨r, by rw [E_pow, map_zero, LinearMap.zero_apply]⟩
    obtain ⟨n, hn⟩ : ∃ n, Nat.find hex = n + 1 := by
      refine Nat.exists_eq_succ_of_ne_zero fun h0 => hx0 ?_
      have := Nat.find_spec hex
      rwa [h0, pow_zero, map_one, Module.End.one_apply] at this
    refine ⟨(highestWeightModule r α).obj.action (E ^ n) x,
      LinearMap.mem_ker.1 (action_mem_ker f _ _ hx), Nat.find_min hex (by omega), ?_⟩
    refine (LinearMap.congr_fun
      (map_mul (highestWeightModule r α).obj.action E (E ^ n)) x).symm.trans ?_
    rw [← pow_succ', ← hn]
    exact Nat.find_spec hex
  have hz : ∀ i : Fin r, 0 < (i : ℕ) → w i = 0 := fun ⟨i, hi⟩ h0 => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
    have h := congrFun ((highestWeightModule_E w).symm.trans hwE) ⟨j, by omega⟩
    rw [hwE_apply _ _ j hi] at h
    exact (mul_eq_zero.1 h).resolve_left (hwCoeff_ne_zero hα j.succ_pos hi)
  have hwe : w = w ⟨0, NeZero.pos r⟩ • e := funext fun i => by
    by_cases h : i = ⟨0, NeZero.pos r⟩
    · subst h; simp [e]
    · show w i = w _ * e i
      rw [show e i = 0 from Pi.single_eq_of_ne h _, mul_zero,
        hz i (Nat.pos_of_ne_zero fun q => h (Fin.ext q))]
  refine hf (hom_ext_highest ?_)
  have h0 : w ⟨0, NeZero.pos r⟩ • linearMap f e = 0 :=
    (map_smul (linearMap f) _ e).symm.trans ((congrArg (linearMap f) hwe.symm).trans hw)
  refine ((smul_eq_zero.1 h0).resolve_left fun q => hw0 ?_)
  rw [hwe, q, zero_smul]

/-- `V_α` is projective when `E` kills none of its lower vectors. -/
theorem projective_highestWeightModule_of_hwCoeff
    (hα : ∀ i, 0 < i → i < r → hwCoeff r α i ≠ 0) :
    Projective (highestWeightModule r α) where
  factors {Z Y} f e he := by
    set v : Fin r → ℂ := Pi.single ⟨0, NeZero.pos r⟩ 1
    set l := hwWeight r α (0 : ℕ)
    have hv : linearMap f v ∈ weightSpace Y.obj l :=
      mem_weightSpace.2 ((linearMap_comm f H v).symm.trans ((congrArg (linearMap f)
        (mem_weightSpace.1 (single_mem_weightSpace α ⟨0, NeZero.pos r⟩))).trans (map_smul _ _ _)))
    have hvE : Y.obj.action E (linearMap f v) = 0 :=
      (linearMap_comm f E v).symm.trans ((congrArg (linearMap f)
        ((congrArg (fun w => (highestWeightModule r α).obj.action w v) (pow_one E).symm).trans
          (E_pow_single_zero α one_pos))).trans (map_zero _))
    obtain ⟨x₀, hx₀⟩ := surjective_of_epi e (linearMap f v)
    classical
    set P : Module.End ℂ Z.obj :=
      eigenMap (Z.obj.action H) fun ν => if ν = l then 1 else 0 with hP
    have hPw : P x₀ ∈ weightSpace Z.obj l ∧ linearMap e (P x₀) = linearMap f v := by
      refine ⟨?_, ?_⟩
      · refine Submodule.iSup_induction _ (motive := fun z => P z ∈ weightSpace Z.obj l)
          (Z.property.1 ▸ Submodule.mem_top : x₀ ∈ ⨆ ν, weightSpace Z.obj ν) (fun ν y hy => ?_)
          (by simp) fun a b ha hb => by rw [map_add]; exact add_mem ha hb
        rw [hP, eigenMap_apply (mem_weightSpace.1 hy)]
        split_ifs with h
        · subst h; simpa using hy
        · simp
      · have key : linearMap e ∘ₗ P =
            (eigenMap (Y.obj.action H) fun ν => if ν = l then 1 else 0) ∘ₗ linearMap e :=
          linearMap_ext_of_iSup Z.property.1 fun ν y hy => by
            have hey : linearMap e y ∈ weightSpace Y.obj ν := mem_weightSpace.2 ((linearMap_comm e
              H y).symm.trans ((congrArg (linearMap e) (mem_weightSpace.1 hy)).trans
                (map_smul _ _ _)))
            rw [LinearMap.comp_apply, LinearMap.comp_apply, hP,
              eigenMap_apply (mem_weightSpace.1 hy), eigenMap_apply (mem_weightSpace.1 hey),
              map_smul]
        refine (LinearMap.congr_fun key x₀).trans ?_
        rw [LinearMap.comp_apply, hx₀, eigenMap_apply (mem_weightSpace.1 hv), if_pos rfl, one_smul]
    obtain ⟨m, hm⟩ : ∃ m, r = m + 1 := ⟨r - 1, by have := NeZero.pos r; omega⟩
    have hl : ∀ j, j < r → ∃ c : ℂ, c ≠ 0 ∧
        Y.obj.action (E ^ j) (Y.obj.action (F ^ j) (linearMap f v)) = c • linearMap f v := by
      intro j
      induction j with
      | zero => exact fun _ => ⟨1, one_ne_zero, by simp⟩
      | succ j ih =>
        intro hj
        obtain ⟨c, hc, e⟩ := ih (by omega)
        refine ⟨loweringCoeff r l j * c,
          mul_ne_zero (by rw [loweringCoeff_hwWeight]; exact hα (j + 1) j.succ_pos hj) hc, ?_⟩
        rw [pow_succ (E : UnrolledQuantumGroup.Carrier r), map_mul, Module.End.mul_apply,
          E_F_pow_highest Y.property hv hvE, map_smul, e, smul_smul]
    obtain ⟨c, hc, hcY⟩ := hl m (by omega)
    set h' : Z.obj := c⁻¹ • Z.obj.action (E ^ m) (Z.obj.action (F ^ m) (P x₀)) with hh'
    have hw' : h' ∈ weightSpace Z.obj l := by
      refine Submodule.smul_mem _ _ ?_
      have := E_pow_mem_weightSpace (F_pow_mem_weightSpace hPw.1 m) m
      rwa [sub_add_cancel] at this
    have hE' : Z.obj.action E h' = 0 := by
      rw [hh', map_smul, ← Module.End.mul_apply, ← map_mul, ← pow_succ',
        E_pow_eq_zero (show r ≤ m + 1 by omega), map_zero, LinearMap.zero_apply, smul_zero]
    have he' : linearMap e h' = linearMap f v := by
      rw [hh', map_smul, linearMap_comm, linearMap_comm, hPw.2, hcY, inv_smul_smul₀ hc]
    refine ⟨highestMap h' hw' hE', hom_ext_highest ?_⟩
    refine (congrArg (linearMap e) (highestMap_single h' hw' hE' ⟨0, NeZero.pos r⟩)).trans ?_
    show linearMap e (Z.obj.action (F ^ 0) h') = _
    rw [pow_zero, map_one, Module.End.one_apply, he']

/-- For a typical `α` the module `V_α` is projective. -/
theorem projective_highestWeightModule_of_mem_typical (hα : α ∈ typicalParameters r) :
    Projective (highestWeightModule r α) :=
  projective_highestWeightModule_of_hwCoeff fun _ h0 hi => hwCoeff_ne_zero hα h0 hi

/-- For `α` not an integer `V_α` is projective. -/
theorem projective_highestWeightModule (hα : ∀ n : ℤ, α ≠ n) :
    Projective (highestWeightModule r α) :=
  projective_highestWeightModule_of_mem_typical (.inl hα)

/-- For `α` an integral multiple of `r`, as for `α = 0`, `V_α` is projective. -/
theorem projective_highestWeightModule_of_mul (k : ℤ) :
    Projective (highestWeightModule r ((k : ℂ) * r)) :=
  projective_highestWeightModule_of_mem_typical (.inr ⟨k, rfl⟩)

/-- Modules of a degree outside the integers have no integral weight. -/
theorem noIntegralWeight_of_weightDegree {g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hg : g ∉ Set.range fun n : ℤ =>
      (QuotientAddGroup.mk (n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
    (hX : weightDegree g X) : NoIntegralWeight X.obj := fun n =>
  by_contra fun h => hg ⟨n, hX n h⟩

/-- The linear map that sends `(c i) i` to the sum of the images of `c i` under the maps given by
the vectors `v i`. -/
def highestSum {ι : Type*} [Fintype ι] (v : ι → X.obj) : (ι → Fin r → ℂ) →ₗ[ℂ] X.obj :=
  ∑ i, highestLinearMap (v i) ∘ₗ LinearMap.proj i

lemma highestSum_apply {ι : Type*} [Fintype ι] (v : ι → X.obj) (c : ι → Fin r → ℂ) :
    highestSum v c = ∑ i, ∑ j : Fin r, c i j • X.obj.action (F ^ (j : ℕ)) (v i) := by
  simp only [highestSum, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [highestLinearMap, Module.Basis.constr_apply_fintype]
  simp [Pi.basisFun_equivFun]

/-- Linearly independent vectors of non-integral weights killed by `E` generate independent
copies of the modules `V_α`. -/
lemma injective_highestSum {ι : Type*} [Fintype ι] {v : ι → X.obj} (hv : LinearIndependent ℂ v)
    {l : ι → ℂ} (hl : ∀ i, v i ∈ weightSpace X.obj (l i))
    (hlE : ∀ i, X.obj.action E (v i) = 0) (hlint : ∀ i (k : ℤ), l i ≠ k) :
    Function.Injective (highestSum v) := by
  refine LinearMap.ker_eq_bot.1 ((Submodule.eq_bot_iff _).2 fun c hc => ?_)
  rw [LinearMap.mem_ker, highestSum_apply] at hc
  by_contra hc0
  obtain ⟨i₀, j₀, h0⟩ : ∃ i j, c i j ≠ 0 := by
    by_contra! h; exact hc0 (funext fun i => funext (h i))
  set S := (Finset.univ : Finset (Fin r)).filter fun j => ∃ i, c i j ≠ 0
  have hS : S.Nonempty := ⟨j₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, i₀, h0⟩⟩
  set J := S.max' hS
  choose d hd hdv using fun i =>
    exists_E_pow_F_pow_highest X.property (hl i) (hlE i) (hlint i) J J.isLt
  have h1 := congrArg (X.obj.action (E ^ (J : ℕ))) hc
  rw [map_sum, map_zero] at h1
  have h2 : ∀ i, X.obj.action (E ^ (J : ℕ)) (∑ j : Fin r,
      c i j • X.obj.action (F ^ (j : ℕ)) (v i)) = (c i J * d i) • v i := fun i => by
    rw [map_sum, Finset.sum_eq_single J]
    · rw [map_smul, hdv i, smul_smul]
    · intro j _ hj
      rcases lt_or_gt_of_ne hj with h | h
      · rw [map_smul, E_pow_F_pow_highest_of_lt X.property (hl i) (hlE i) h, smul_zero]
      · rw [show c i j = 0 from by_contra fun q => not_lt.2 (Finset.le_max' S j
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, i, q⟩)) h, zero_smul, map_zero]
    · simp
  simp only [h2] at h1
  obtain ⟨i, hi⟩ := (Finset.mem_filter.1 (Finset.max'_mem S hS)).2
  exact hi ((mul_eq_zero.1 (Fintype.linearIndependent_iff.1 hv _ h1 i)).resolve_right (hd i))

/-- A module without integral weights is generated by its weight vectors killed by `E`. -/
lemma surjective_highestSum (hw : NoIntegralWeight X.obj) {b : Set X.obj}
    (hspan : Submodule.span ℂ b =
      Submodule.span ℂ {h | ∃ l, h ∈ weightSpace X.obj l ∧ X.obj.action E h = 0})
    {ι : Type*} [Fintype ι] (e : b ≃ ι) :
    Function.Surjective (highestSum fun i => (e.symm i : X.obj)) := by
  classical
  set v : ι → X.obj := fun i => (e.symm i : X.obj)
  have hmem : ∀ h ∈ {h | ∃ l, h ∈ weightSpace X.obj l ∧ X.obj.action E h = 0}, ∀ j < r,
      X.obj.action (F ^ j) h ∈ LinearMap.range (highestSum v) := fun h hh j hj => by
    have : h ∈ (LinearMap.range (highestSum v)).comap (X.obj.action (F ^ j)) := by
      refine Submodule.span_le.2 ?_ (hspan ▸ Submodule.subset_span hh)
      intro x hx
      refine ⟨Pi.single (e ⟨x, hx⟩) (Pi.single ⟨j, hj⟩ 1), ?_⟩
      rw [highestSum_apply, Finset.sum_eq_single (e ⟨x, hx⟩)]
      · rw [Finset.sum_eq_single ⟨j, hj⟩]
        · simp [v]
        · intro k _ hk; simp [hk]
        · simp
      · intro k _ hk; simp [hk]
      · simp
    exact this
  intro x
  induction (X.property.1 ▸ Submodule.mem_top : x ∈ ⨆ ν, weightSpace X.obj ν) using
      Submodule.iSup_induction' with
  | zero => exact ⟨0, map_zero _⟩
  | add p q _ _ hp hq =>
    obtain ⟨c, rfl⟩ := hp; obtain ⟨c', rfl⟩ := hq; exact ⟨c + c', map_add _ _ _⟩
  | mem μ y hy =>
    obtain ⟨h, hh, rfl⟩ := exists_highest_decomposition X.property hw r μ y hy
      (by rw [E_pow, map_zero, LinearMap.zero_apply])
    exact Submodule.sum_mem _ fun j hj =>
      hmem _ ⟨_, (hh j).1, (hh j).2⟩ j (Finset.mem_range.1 hj)

/-- Highest vectors that generate `X` freely under the powers of `F` exhibit it as the sum of
their modules. -/
theorem exists_bicone_of_bijective_highestSum {n : ℕ} {v : Fin n → X.obj} {a : Fin n → ℂ}
    (hl' : ∀ i, v i ∈ weightSpace X.obj (hwWeight r (a i) (0 : ℕ)))
    (hlE : ∀ i, X.obj.action E (v i) = 0) (hbij : Function.Bijective (highestSum v)) :
    ∃ B : Bicone (fun i => highestWeightModule r (a i)),
      Nonempty B.IsBilimit ∧ Nonempty (X ≅ B.pt) := by
  let ι : ∀ i, highestWeightModule r (a i) ⟶ X := fun i => highestMap (v i) (hl' i) (hlE i)
  let Φ : (Fin n → Fin r → ℂ) →ₗ[ℂ] X.obj := highestSum v
  let Ψ := LinearEquiv.ofBijective Φ hbij
  have hΦι : ∀ (c : Fin n → Fin r → ℂ) (u : UnrolledQuantumGroup.Carrier r),
      X.obj.action u (Φ c) =
        Φ fun i => ((highestWeightModule r (a i)).obj.action u (c i) : Fin r → ℂ) := fun c u => by
    refine (congrArg _ (LinearMap.sum_apply _ _ _)).trans ((map_sum _ _ _).trans
      (Eq.trans ?_ (LinearMap.sum_apply _ _ _).symm))
    exact Finset.sum_congr rfl fun i _ =>
      (LinearMap.congr_fun (highestLinearMap_comm (hl' i) (hlE i) u) (c i)).symm
  let π : ∀ i, X ⟶ highestWeightModule r (a i) := fun i =>
    ObjectProperty.homMk ⟨FGModuleCat.ofHom (LinearMap.proj i ∘ₗ Ψ.symm.toLinearMap), fun u =>
      LinearMap.ext fun x => by
        obtain ⟨c, rfl⟩ := Ψ.surjective x
        show Ψ.symm (X.obj.action u (Φ c)) i = _
        exact (congrFun ((congrArg Ψ.symm (hΦι c u)).trans (Ψ.symm_apply_apply _)) i).trans
          (congrArg (fun d : Fin n → Fin r → ℂ =>
            ((highestWeightModule r (a i)).obj.action u (d i) : Fin r → ℂ))
            (Ψ.symm_apply_apply c).symm)⟩
  have hιπ : ∀ i j (y : Fin r → ℂ),
      Ψ.symm (highestLinearMap (v i) y) j = (Pi.single i y : Fin n → Fin r → ℂ) j := fun i j y => by
    rw [show highestLinearMap (v i) y = Ψ (Pi.single i y) from ?_,
      LinearEquiv.symm_apply_apply]
    show _ = Φ (Pi.single i y)
    simp only [Φ, highestSum, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk]) (by simp), Pi.single_eq_same]
  let B : Bicone fun i => highestWeightModule r (a i) :=
    { pt := X, π := π, ι := ι
      ι_π := fun i j => by
        split_ifs with h
        · subst h
          exact eq_of_linearMap_eq (LinearMap.ext fun y =>
            (hιπ i i y).trans (Pi.single_eq_same (M := fun _ : Fin n => Fin r → ℂ) i y))
        · exact eq_of_linearMap_eq (LinearMap.ext fun y =>
            (hιπ i j y).trans
              (Pi.single_eq_of_ne (M := fun _ : Fin n => Fin r → ℂ) (Ne.symm h) y)) }
  refine ⟨B, ⟨isBilimitOfTotal B (eq_of_linearMap_eq ?_)⟩, ⟨Iso.refl _⟩⟩
  refine LinearMap.ext fun x => ?_
  obtain ⟨c, rfl⟩ := Ψ.surjective x
  show linearMap (∑ i, π i ≫ ι i) (Φ c) = Φ c
  rw [show linearMap (∑ i, π i ≫ ι i) = ∑ i, linearMap (π i ≫ ι i) from
    map_sum (AddMonoidHom.mk' (fun f : X ⟶ X => linearMap f) fun _ _ => rfl) _ _,
    LinearMap.sum_apply]
  conv_rhs => simp only [Φ, highestSum, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.proj_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  show highestLinearMap (v i) (Ψ.symm (Ψ c) i) = _
  rw [LinearEquiv.symm_apply_apply]

/-- A module without integral weights is a sum of modules `V_α` with `α` not an integer, whose
weights are weights of the module. -/
theorem exists_decomposition_highestWeightModule (hw : NoIntegralWeight X.obj) :
    ∃ (n : ℕ) (a : Fin n → ℂ),
      (∀ i, (∀ k : ℤ, a i ≠ k) ∧ ∀ μ,
        weightSpace (highestWeightModule r (a i)).obj μ ≠ ⊥ → weightSpace X.obj μ ≠ ⊥) ∧
      ∃ B : Bicone (fun i => highestWeightModule r (a i)),
        Nonempty B.IsBilimit ∧ Nonempty (X ≅ B.pt) := by
  classical
  set s : Set X.obj := {h | ∃ l, h ∈ weightSpace X.obj l ∧ X.obj.action E h = 0}
  obtain ⟨b, hbs, hspan, hli⟩ := exists_linearIndependent ℂ s
  have : Finite b := LinearIndependent.finite hli
  have : Fintype b := Fintype.ofFinite b
  set n := Fintype.card b
  set v : Fin n → X.obj := fun i => ((Fintype.equivFin b).symm i : X.obj)
  have hv : LinearIndependent ℂ v := hli.comp _ (Fintype.equivFin b).symm.injective
  have hvs : ∀ i, v i ∈ s := fun i => hbs ((Fintype.equivFin b).symm i).2
  choose l hl hlE using hvs
  set a : Fin n → ℂ := fun i => l i - r + 1
  have hl' : ∀ i, v i ∈ weightSpace X.obj (hwWeight r (a i) (0 : ℕ)) := fun i => by
    rw [show hwWeight r (a i) (0 : ℕ) = l i by simp only [hwWeight, a]; push_cast; ring]
    exact hl i
  have hlint : ∀ i (k : ℤ), l i ≠ k := fun i => hw.ne_intCast (hl i) (hv.ne_zero i)
  have hbij : Function.Bijective (highestSum v) :=
    ⟨injective_highestSum hv hl hlE hlint, surjective_highestSum hw hspan (Fintype.equivFin b)⟩
  obtain ⟨B, hB⟩ := exists_bicone_of_bijective_highestSum hl' hlE hbij
  refine ⟨n, a, fun i => ⟨fun k h => hlint i (k + r - 1)
    (by simp only [a] at h; push_cast; linear_combination h), fun μ hμ => ?_⟩, B, hB⟩
  -- the weights of the summand are weights of the module
  obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff _).1 hμ
  refine (Submodule.ne_bot_iff _).2
    ⟨linearMap (highestMap (v i) (hl' i) (hlE i)) y, ?_, fun h => hy0 ?_⟩
  · exact mem_weightSpace.2 ((linearMap_comm (highestMap (v i) (hl' i) (hlE i)) H y).symm.trans
      ((congrArg (linearMap (highestMap (v i) (hl' i) (hlE i))) (mem_weightSpace.1 hy)).trans
        (map_smul _ _ _)))
  · have e : ∀ z : Fin r → ℂ, highestLinearMap (v i) z = 0 → z = 0 := fun z hz => by
      have hz' : highestSum v (Pi.single i z) = highestLinearMap (v i) z := by
        simp only [highestSum, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
        rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk]) (by simp), Pi.single_eq_same]
      exact (Pi.single_eq_same (M := fun _ : Fin n => Fin r → ℂ) i z).symm.trans
        (congrFun (hbij.1 ((hz'.trans hz).trans (map_zero _).symm)) i)
    exact e y h

/-- A module without integral weights whose endomorphisms are scalars is some `V_α`. -/
theorem exists_iso_highestWeightModule [HasScalarEnd_o ℂ X] (hX : NoIntegralWeight X.obj) :
    ∃ α : ℂ, (∀ n : ℤ, α ≠ n) ∧ Nonempty (X ≅ highestWeightModule r α) := by
  obtain ⟨n, a, ha, B, ⟨hB⟩, ⟨e⟩⟩ := exists_decomposition_highestWeightModule hX
  have := hasScalarEnd_of_iso e.symm
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · have h : (1 : ℂ) • 𝟙 B.pt = (0 : ℂ) • 𝟙 B.pt := hB.isLimit.hom_ext fun j => j.as.elim0
    exact absurd (HasScalarEnd_o.bijective_smul_id.1 h) one_ne_zero
  set i : Fin n := ⟨0, hn⟩
  obtain ⟨c, hc⟩ := (HasScalarEnd_o.bijective_smul_id (k := ℂ) (X := B.pt)).2 (B.π i ≫ B.ι i)
  have h1 : B.ι i ≫ B.π i = 𝟙 _ := bicone_ι_π_self B i
  have hc1 : c = 1 := by
    have := hasScalarEnd_highestWeightModule (r := r) (a i)
    refine (HasScalarEnd_o.bijective_smul_id (k := ℂ) (X := highestWeightModule r (a i))).1 ?_
    have h2 := congrArg (fun g => B.ι i ≫ g ≫ B.π i) hc
    simpa [Linear.smul_comp, Linear.comp_smul, h1, reassoc_of% h1] using h2
  refine ⟨a i, (ha i).1, ⟨e ≪≫ { hom := B.π i, inv := B.ι i, hom_inv_id := ?_, inv_hom_id := h1 }⟩⟩
  exact hc.symm.trans ((congrArg (· • 𝟙 B.pt) hc1).trans (one_smul _ _))

/-- The degrees outside the integers are semisimple. -/
theorem isSemisimpleSubcategory_weightDegree {g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hg : g ∉ Set.range fun n : ℤ =>
      (QuotientAddGroup.mk (n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) :
    IsSemisimpleSubcategory ℂ (weightDegree (r := r) g) where
  exists_decomposition X hX := by
    obtain ⟨n, a, ha, h⟩ :=
      exists_decomposition_highestWeightModule (noIntegralWeight_of_weightDegree hg hX)
    exact ⟨n, _, fun i => ⟨hasScalarEnd_highestWeightModule (a i),
      fun μ hμ => hX μ ((ha i).2 μ hμ)⟩, h⟩
  hom_eq_zero {V W} _ _ hV hW hVW f := by
    by_contra hf
    obtain ⟨a, ha, ⟨e⟩⟩ :=
      exists_iso_highestWeightModule (noIntegralWeight_of_weightDegree hg hV)
    obtain ⟨b, -, ⟨e'⟩⟩ :=
      exists_iso_highestWeightModule (noIntegralWeight_of_weightDegree hg hW)
    have h0 : e.inv ≫ f ≫ e'.hom ≠ 0 := fun h => hf ((cancel_mono e'.hom).1
      ((cancel_epi e.inv).1 (by rw [h, zero_comp, comp_zero])))
    have hinj := injective_of_ne_zero (.inl ha) h0
    have := isIso_of_bijective ⟨hinj, (LinearMap.injective_iff_surjective
      (f := (linearMap (e.inv ≫ f ≫ e'.hom) : (Fin r → ℂ) →ₗ[ℂ] (Fin r → ℂ)))).1 hinj⟩
    exact hVW.false (e ≪≫ asIso (e.inv ≫ f ≫ e'.hom) ≪≫ e'.symm)

/-! ### The trace on projective modules -/

open ModifiedTraceConstruction

/-- A projective module lies in the ideal of the typical modules. -/
theorem generated_of_projective (P : UnrolledWeightModule r) [Projective P] :
    rightIdealGeneratedBy (idealGenerator r) P := by
  set J := idealGenerator r
  let q : J ⊗ ((Jᘁ : UnrolledWeightModule r) ⊗ P) ⟶ P :=
    (α_ J Jᘁ P).inv ≫ pivotalEvaluation J ▷ P ≫ (λ_ P).hom
  have hq : Function.Surjective (linearMap q) := by
    intro x
    set o : Fin r := ⟨0, NeZero.pos r⟩
    have hk := action_Kinv_pow J.property (single_mem_weightSpace Complex.I o) (r - 1)
    set c : ℂ := qPow r (-(((r - 1 : ℕ) : ℂ) * hwWeight r Complex.I o))
    have hev : linearMap (pivotalEvaluation J) ((Pi.single o 1 : Fin r → ℂ) ⊗ₜ[ℂ]
        (LinearMap.proj o : Module.Dual ℂ (Fin r → ℂ))) = c := by
      refine (pivotalEvaluation_tmul J _ _).trans ?_
      refine (congrArg (LinearMap.proj o : Module.Dual ℂ (Fin r → ℂ)) hk).trans ?_
      show c * (Pi.single o 1 : Fin r → ℂ) o = c
      simp
    refine ⟨(Pi.single o 1 : Fin r → ℂ) ⊗ₜ[ℂ]
      ((LinearMap.proj o : Module.Dual ℂ (Fin r → ℂ)) ⊗ₜ[ℂ] (c⁻¹ • x)), ?_⟩
    show linearMap (pivotalEvaluation J) ((Pi.single o 1 : Fin r → ℂ) ⊗ₜ[ℂ]
      (LinearMap.proj o : Module.Dual ℂ (Fin r → ℂ))) • (c⁻¹ • x) = x
    exact (congrArg (fun z : ℂ => z • (c⁻¹ • x)) hev).trans
      (smul_inv_smul₀ (qPow_ne_zero _ _) x)
  have := epi_of_surjective hq
  exact ⟨_, ⟨{ i := Projective.factorThru (𝟙 P) q, r := q
               retract := Projective.factorThru_comp _ _ }⟩⟩

variable (r) in
/-- The typical trace on the projective modules. -/
def projectiveTrace (P : UnrolledWeightModule r) (h : Projective P) : (P ⟶ P) →ₗ[ℂ] ℂ :=
  typicalTrace r P (generated_of_projective P)

lemma isModifiedTrace_projectiveTrace :
    IsModifiedTrace ℂ (fun P : UnrolledWeightModule r => Projective P) (projectiveTrace r) where
  cyclic _ _ g h := isModifiedTrace_typicalTrace.cyclic _ _ g h
  right_partial _ _ f := isModifiedTrace_typicalTrace.right_partial _ _ f
  left_partial _ _ f := isModifiedTrace_typicalTrace.left_partial _ _ f

lemma projectiveTrace_highestWeightModule (hα : α ∈ typicalParameters r)
    (h : Projective (highestWeightModule r α)) :
    projectiveTrace r _ h (𝟙 _) = modifiedDim r α :=
  typicalTrace_highestWeightModule hα _

lemma projectiveTrace_ne_zero :
    ∃ (P : UnrolledWeightModule r) (h : Projective P) (f : P ⟶ P), projectiveTrace r P h f ≠ 0 := by
  have hI : ∀ n : ℤ, Complex.I ≠ n := fun n h => by simpa using congrArg Complex.im h
  refine ⟨_, projective_highestWeightModule hI, 𝟙 _, ?_⟩
  rw [projectiveTrace_highestWeightModule (Or.inl hI)]
  exact modifiedDim_ne_zero (Or.inl hI)

end Canon.UnrolledWeightModule
