import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.Fusion
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.Periodicity
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.WeightShift
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.SphereCircle

/-!
# The algebra of a sphere collar

A sphere that is crossed by the strands `V_a`, `σ^n` upward and `V_c` downward carries, after a
surgery, a circle with a Kirby colour round them. Here are the values of that circle, the
morphisms between the unit and the bundle, and the decomposition of a module of non-integral degree
into duals of strands `V_b`.

## Main results

* `Canon.UnrolledWeightModule.sum_encircle_periodicity_dualPair`: the value of the circle, and
  `sum_encircle_periodicity_dualPair_shift` its dependence on the degree of the circle.
* `Canon.UnrolledWeightModule.sum_encircle_periodicity_dualPair_eq_zero`: the vanishing.
* `Canon.UnrolledWeightModule.hom_periodicity_dualPair_unit_eq_zero`,
  `exists_eq_smul_pivotalEvaluation`: the morphisms from the bundle to the unit.
* `Canon.UnrolledWeightModule.exists_decomposition_rightDual_of_weightDegree`: the decomposition.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace Canon.UnrolledWeightModule

open UnrolledQuantumGroup SlicedTangle

variable {r : ℕ} [r.AtLeastTwo] {a b c α : ℂ}

/-! ### The circle round the bundle -/

/-- A periodicity object comes out of a circle with a Kirby colour as the scalar `q^(2 r' n α)`. -/
theorem sum_encircle_periodicity_tensor (α : ℂ) (n : ℤ) (X : UnrolledWeightModule r) :
    ((kirbyColour r α).sum fun U z => z • encircle U ((periodicity r).obj ⟨n⟩ ⊗ X)) =
      qPow r (2 * halfOrder r * n * α) •
        ((periodicity r).obj ⟨n⟩ ◁ ((kirbyColour r α).sum fun U z => z • encircle U X)) := by
  rw [kirbyColour_sum, kirbyColour_sum, whiskerLeft_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MonoidalLinear.whiskerLeft_smul, smul_comm]
  refine congrArg _ ?_
  set g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) := QuotientAddGroup.mk α
  have hdeg : weightDegree g (highestWeightModule r (α + r - 1 - 2 * (i : ℂ))) :=
    weightDegree_highestWeightModule (QuotientAddGroup.eq.2
      (AddSubgroup.mem_zmultiples_iff.2 ⟨(i : ℤ) + 1 - r, by simp [hwWeight]; ring⟩))
  set m : ℤ := if Even r then n else 2 * n
  show encircle _ (lineModule r m ⊗ X) = _ • (lineModule r m ◁ encircle _ X)
  rw [encircle_lineModule_tensor hdeg, qPow_mul_intCast_eq m g.out_eq', periodicity_weight]
  push_cast
  ring_nf
  rfl

/-- A circle with a Kirby colour round `σ^n` and a typical strand in both directions is a multiple
of the evaluation followed by the coevaluation. -/
theorem sum_encircle_periodicity_dualPair (ha : a ∈ typicalParameters r) (hα : ∀ k : ℤ, α ≠ k)
    (n : ℤ) :
    ((kirbyColour r α).sum fun U z =>
        z • encircle U ((periodicity r).obj ⟨n⟩ ⊗ dualPair r a a)) =
      (qPow r (2 * halfOrder r * n * α) * pairFusionScalar r a) •
        ((periodicity r).obj ⟨n⟩ ◁ (pivotalEvaluation (highestWeightModule r a) ≫
          η_ (highestWeightModule r a) (highestWeightModule r a)ᘁ)) := by
  rw [sum_encircle_periodicity_tensor, sum_kirbyColour_encircle _ hα
    fun b hb => sum_modifiedDim_encircle_dualPair ha hb, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    MonoidalLinear.whiskerLeft_smul, smul_smul]
  rfl

/-- The circle changes by `q^(2 r' n β)` when `β` is added to its degree. -/
theorem sum_encircle_periodicity_dualPair_shift (ha : a ∈ typicalParameters r)
    (hα : ∀ k : ℤ, α ≠ k) {β : ℂ} (hαβ : ∀ k : ℤ, α + β ≠ k) (n : ℤ) :
    ((kirbyColour r (α + β)).sum fun U z =>
        z • encircle U ((periodicity r).obj ⟨n⟩ ⊗ dualPair r a a)) =
      qPow r (2 * halfOrder r * n * β) • ((kirbyColour r α).sum fun U z =>
        z • encircle U ((periodicity r).obj ⟨n⟩ ⊗ dualPair r a a)) := by
  rw [sum_encircle_periodicity_dualPair ha hα, sum_encircle_periodicity_dualPair ha hαβ,
    smul_smul, ← mul_assoc, ← qPow_add]
  ring_nf

omit [r.AtLeastTwo] in
/-- `r` divides `2 m` exactly if `r'` divides `m`. -/
lemma dvd_two_mul_iff_halfOrder_dvd {m : ℤ} :
    (r : ℤ) ∣ 2 * m ↔ (halfOrder r : ℤ) ∣ m := by
  rw [halfOrder]
  split_ifs with hr
  · obtain ⟨s, rfl⟩ := hr
    rw [show (s + s) / 2 = s by omega]
    push_cast
    rw [← two_mul]
    exact Int.mul_dvd_mul_iff_left two_ne_zero
  · exact ⟨(Int.isCoprime_iff_nat_coprime.2 (by
        simpa [Int.natAbs_natCast, Nat.coprime_two_right] using
          Nat.not_even_iff_odd.1 hr)).dvd_of_dvd_mul_left, fun h => h.mul_left 2⟩

/-- The circle vanishes if the parameters differ by no multiple of `2 r'`. -/
theorem sum_encircle_periodicity_dualPair_eq_zero (hc : c ∈ typicalParameters r)
    (hα : ∀ k : ℤ, α ≠ k) {m : ℤ} (hac : a - c = 2 * m) (hm : ¬(halfOrder r : ℤ) ∣ m) (n : ℤ) :
    ((kirbyColour r α).sum fun U z =>
        z • encircle U ((periodicity r).obj ⟨n⟩ ⊗ dualPair r a c)) = 0 := by
  rw [sum_encircle_periodicity_tensor, sum_kirbyColour_encircle _ hα fun b hb =>
    sum_modifiedDim_encircle_dualPair_of_ne hc hb hac (dvd_two_mul_iff_halfOrder_dvd.not.2 hm),
    smul_zero, MonoidalPreadditive.whiskerLeft_zero, smul_zero]

/-! ### Morphisms between the unit and the bundle -/

/-- A morphism from the unit to `V ⊗ V*` is a multiple of the coevaluation. -/
theorem exists_eq_smul_coevaluation (x : 𝟙_ (UnrolledWeightModule r) ⟶ dualPair r a a) :
    ∃ z : ℂ, x = z • η_ (highestWeightModule r a) (highestWeightModule r a)ᘁ := by
  set V := highestWeightModule r a
  set g := (tensorRightHomEquiv (𝟙_ _) V (Vᘁ : UnrolledWeightModule r) V).symm x
  obtain ⟨z, hz⟩ := (hasScalarEnd_highestWeightModule (r := r) a).bijective_smul_id.2
    ((λ_ V).inv ≫ g)
  refine ⟨z, ?_⟩
  have hg : g = z • (λ_ V).hom := by
    rw [← Category.comp_id (λ_ V).hom, ← Linear.comp_smul]
    exact ((Iso.inv_comp_eq _).1 hz.symm)
  refine ((tensorRightHomEquiv (𝟙_ _) V (Vᘁ : UnrolledWeightModule r) V).apply_symm_apply
    x).symm.trans ?_
  show (ρ_ (𝟙_ (UnrolledWeightModule r))).inv ≫ 𝟙_ _ ◁ η_ V (Vᘁ : UnrolledWeightModule r) ≫
    (α_ _ _ _).inv ≫ g ▷ _ = _
  rw [hg, MonoidalLinear.smul_whiskerRight]
  simp only [Linear.comp_smul]
  refine congrArg _ ?_
  monoidal

/-- From `V_a` to `σ^n ⊗ V_c`, with `c` typical, there is no morphism but zero unless
`a = c + 2 r' n`. -/
theorem hom_periodicity_tensor_eq_zero_of_ne (hc : c ∈ typicalParameters r) {n : ℤ}
    (h : a ≠ c + 2 * halfOrder r * n)
    (f : highestWeightModule r a ⟶ (periodicity r).obj ⟨n⟩ ⊗ highestWeightModule r c) : f = 0 := by
  set m : ℤ := if Even r then n else 2 * n with hm
  have hm0 : a - c ≠ (m : ℂ) * r := fun e => h (by
    rw [hm, periodicity_weight] at e
    push_cast at e
    linear_combination e)
  set v : Fin r → ℂ := Pi.single ⟨0, NeZero.pos r⟩ 1
  refine hom_ext_highest ?_
  let L := lineModule r m
  let V := highestWeightModule r c
  set o : L.obj := show ℂ from 1
  set t : (L ⊗ V).obj := linearMap f v
  let φ : (L ⊗ V).obj →ₗ[ℂ] V.obj := (TensorProduct.lid ℂ V.obj).toLinearMap
  set y : V.obj := φ t
  have hφ : ∀ z : V.obj, φ (o ⊗ₜ[ℂ] z) = z := fun z => one_smul ℂ z
  have ht : t = o ⊗ₜ[ℂ] y := ((TensorProduct.lid ℂ V.obj).symm_apply_apply t).symm
  suffices hy : y = 0 by
    show t = 0
    rw [ht, hy, TensorProduct.tmul_zero]
  -- the vector `y` has weight `a + r - 1 - m r` and is killed by `E`
  have hyH : y ∈ weightSpace V.obj (hwWeight r a (0 : ℕ) - (m : ℂ) * r) := by
    refine mem_weightSpace.2 ?_
    have h : (L ⊗ V).obj.action H (o ⊗ₜ[ℂ] y) = hwWeight r a (0 : ℕ) • (o ⊗ₜ[ℂ] y) := by
      rw [← ht]
      exact mem_weightSpace.1
        (linearMap_mem_weightSpace f (single_mem_weightSpace a ⟨0, NeZero.pos r⟩))
    have hH : (L ⊗ V).obj.action H (o ⊗ₜ[ℂ] y) =
        o ⊗ₜ[ℂ] V.obj.action H y + ((m : ℂ) * r) • (o ⊗ₜ[ℂ] y) := by
      show FinDimModule.tensorAction L.obj V.obj H (o ⊗ₜ[ℂ] y) = _
      rw [FinDimModule.tensorAction_eq_pairAction, comul_H, map_add, LinearMap.add_apply,
        FinDimModule.pairAction_tmul, FinDimModule.pairAction_tmul, map_one, map_one,
        Module.End.one_apply, Module.End.one_apply,
        mem_weightSpace.1 (mem_weightSpace_lineModule m o), add_comm]
      rfl
    rw [hH] at h
    have h' := congrArg φ h
    rw [map_add, map_smul, map_smul, hφ, hφ] at h'
    rw [sub_smul]
    exact eq_sub_of_add_eq h'
  have hyE : V.obj.action E y = 0 := by
    have h : (L ⊗ V).obj.action E (o ⊗ₜ[ℂ] y) = 0 := by
      rw [← ht]
      refine (linearMap_comm f E v).symm.trans ((congrArg (linearMap f) ?_).trans (map_zero _))
      exact (highestWeightModule_E _).trans (hwE_single_zero (NeZero.pos r))
    rw [action_E_tmul, lineModule_action_E, TensorProduct.zero_tmul, add_zero] at h
    exact (hφ _).symm.trans ((congrArg φ h).trans (map_zero φ))
  refine funext fun i => ?_
  obtain ⟨_ | j, hj⟩ := i
  · refine apply_eq_zero_of_mem_weightSpace hyH fun h => hm0 ?_
    simp only [hwWeight] at h
    linear_combination h
  · have h := congrFun ((highestWeightModule_E (y : Fin r → ℂ)).symm.trans hyE) ⟨j, by omega⟩
    exact (mul_eq_zero.1 ((hwE_apply _ _ j hj).symm.trans h)).resolve_left (mul_ne_zero (div_ne_zero
      (qBracket_natCast_ne_zero j.succ_pos hj) qBracket_one_ne_zero)
      (div_ne_zero (qBracket_add_sub_ne_zero hc j.succ_pos hj) qBracket_one_ne_zero))

/-- From `σ^n ⊗ V_a` to a typical `V_c` there is no morphism but zero unless `c = a + 2 r' n`. -/
theorem hom_from_periodicity_tensor_eq_zero (hc : c ∈ typicalParameters r) {n : ℤ}
    (h : c ≠ a + 2 * halfOrder r * n)
    (f : (periodicity r).obj ⟨n⟩ ⊗ highestWeightModule r a ⟶ highestWeightModule r c) : f = 0 := by
  set k : ℤ := if Even r then n else 2 * n with hk
  suffices key : ∀ f' : lineModule r k ⊗ highestWeightModule r a ⟶ highestWeightModule r c,
      f' = 0 from key f
  clear f
  intro f
  let d : lineModule r (-k) ⊗ lineModule r k ≅ 𝟙_ (UnrolledWeightModule r) :=
    lineModuleTensorIso (-k) k ≪≫ eqToIso (by rw [neg_add_cancel]) ≪≫ lineModuleZeroIso
  let d' : lineModule r k ⊗ lineModule r (-k) ≅ 𝟙_ (UnrolledWeightModule r) :=
    lineModuleTensorIso k (-k) ≪≫ eqToIso (by rw [add_neg_cancel]) ≪≫ lineModuleZeroIso
  have hneg : lineModule r (-k) = (periodicity r).obj ⟨-n⟩ :=
    congrArg (lineModule r) (by rw [hk]; split_ifs <;> ring)
  let g : highestWeightModule r a ⟶ (periodicity r).obj ⟨-n⟩ ⊗ highestWeightModule r c :=
    (λ_ _).inv ≫ d.inv ▷ _ ≫ (α_ _ _ _).hom ≫ lineModule r (-k) ◁ f ≫ eqToHom hneg ▷ _
  have hg : g = 0 := hom_periodicity_tensor_eq_zero_of_ne hc (fun e => h (by
    rw [e]; push_cast; ring)) g
  have hf : lineModule r (-k) ◁ f = 0 := by
    simp only [g] at hg
    rw [← cancel_epi ((λ_ _).inv ≫ d.inv ▷ _ ≫ (α_ _ _ _).hom),
      ← cancel_mono (eqToHom hneg ▷ highestWeightModule r c)]
    simpa using hg
  have key : (lineModule r k ⊗ lineModule r (-k)) ◁ f = 0 := by
    rw [MonoidalCategory.tensor_whiskerLeft, hf, MonoidalPreadditive.whiskerLeft_zero]
    simp
  have hd := (whisker_exchange d'.hom f).symm
  rw [key, Limits.zero_comp, MonoidalCategory.id_whiskerLeft] at hd
  rw [← cancel_epi (d'.hom ▷ _ ≫ (λ_ _).hom), ← cancel_mono (λ_ _).inv]
  simpa using hd

/-- The bundle `σ^n ⊗ (V_a ⊗ V_c*)`, with `c` typical, maps to the unit by zero only, unless
`c = a + 2 r' n`. -/
theorem hom_periodicity_dualPair_unit_eq_zero (hc : c ∈ typicalParameters r) {n : ℤ}
    (h : c ≠ a + 2 * halfOrder r * n)
    (x : (periodicity r).obj ⟨n⟩ ⊗ dualPair r a c ⟶ 𝟙_ (UnrolledWeightModule r)) : x = 0 := by
  set e := tensorRightHomEquiv ((periodicity r).obj ⟨n⟩ ⊗ highestWeightModule r a)
    ((highestWeightModule r c)ᘁ : UnrolledWeightModule r)
    (((highestWeightModule r c)ᘁ : UnrolledWeightModule r))ᘁ (𝟙_ (UnrolledWeightModule r))
  have hx : e ((α_ _ _ _).hom ≫ x) = 0 := by
    rw [← cancel_mono ((λ_ _).hom ≫
      (PivotalCategory.pivotalIso (highestWeightModule r c)).inv), Limits.zero_comp]
    exact hom_from_periodicity_tensor_eq_zero hc h _
  have hx' := (e.symm_apply_apply ((α_ _ _ _).hom ≫ x)).symm
  rw [hx] at hx'
  rw [← cancel_epi (α_ ((periodicity r).obj ⟨n⟩) (highestWeightModule r a)
    ((highestWeightModule r c)ᘁ : UnrolledWeightModule r)).hom, Limits.comp_zero]
  exact hx'.trans (by simp [e, tensorRightHomEquiv])

/-- A morphism from `V ⊗ V*` to the unit is a multiple of the pivotal evaluation. -/
theorem exists_eq_smul_pivotalEvaluation (x : dualPair r a a ⟶ 𝟙_ (UnrolledWeightModule r)) :
    ∃ z : ℂ, x = z • pivotalEvaluation (highestWeightModule r a) := by
  set V := highestWeightModule r a
  set e := tensorRightHomEquiv V (Vᘁ : UnrolledWeightModule r)
    ((Vᘁ : UnrolledWeightModule r))ᘁ (𝟙_ (UnrolledWeightModule r))
  obtain ⟨z, hz⟩ := (hasScalarEnd_highestWeightModule (r := r) a).bijective_smul_id.2
    (e x ≫ (λ_ _).hom ≫ (PivotalCategory.pivotalIso V).inv)
  refine ⟨z, ?_⟩
  have he : e x = z • ((PivotalCategory.pivotalIso V).hom ≫ (λ_ _).inv) := by
    rw [← cancel_mono ((λ_ _).hom ≫ (PivotalCategory.pivotalIso V).inv), ← hz]
    simp only [Linear.smul_comp, Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id]
    rfl
  refine (e.symm_apply_apply x).symm.trans ?_
  rw [he]
  show (z • ((PivotalCategory.pivotalIso V).hom ≫ (λ_ _).inv)) ▷ _ ≫ (α_ _ _ _).hom ≫
    𝟙_ (UnrolledWeightModule r) ◁ ε_ (Vᘁ : UnrolledWeightModule r) _ ≫ (ρ_ _).hom = _
  rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, pivotalEvaluation]
  refine congrArg _ ?_
  monoidal

/-- A morphism that fixes the pivotal evaluation fixes all morphisms from the bundle to the
unit. -/
theorem periodicity_whiskerLeft_comp_eq_self (ha : a ∈ typicalParameters r)
    {h : dualPair r a a ⟶ dualPair r a a}
    (hh : h ≫ pivotalEvaluation (highestWeightModule r a) = pivotalEvaluation _) {n : ℤ}
    (x : (periodicity r).obj ⟨n⟩ ⊗ dualPair r a a ⟶ 𝟙_ (UnrolledWeightModule r)) :
    ((periodicity r).obj ⟨n⟩ ◁ h) ≫ x = x := by
  by_cases hn : n = 0
  · subst hn
    obtain ⟨e⟩ := periodicity_obj_zero (r := r)
    obtain ⟨z, hz⟩ := exists_eq_smul_pivotalEvaluation ((λ_ _).inv ≫ e.inv ▷ _ ≫ x)
    rw [← cancel_epi (e.inv ▷ dualPair r a a), ← cancel_epi (λ_ (dualPair r a a)).inv,
      ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc, hz, Linear.comp_smul, hh]
  · rw [hom_periodicity_dualPair_unit_eq_zero ha (fun e => hn ?_) x, Limits.comp_zero]
    have h' : ((halfOrder r * n : ℤ) : ℂ) = 0 := by
      push_cast
      linear_combination (-1 / 2 : ℂ) * e
    exact (mul_eq_zero.1 (Int.cast_eq_zero.1 h')).resolve_left
      (by exact_mod_cast (halfOrder_pos (r := r)).ne')

/-! ### The bundle as a list of strands -/

/-- The strands `V_a` and `σ^n` downward and `V_c` upward are `σ^(-n) ⊗ (V_c ⊗ V_a*)`. -/
theorem nonempty_endsObject_periodicity_down (a c : ℂ) (n : ℤ) :
    Nonempty (endsObject id [(highestWeightModule r a, false), ((periodicity r).obj ⟨n⟩, false),
        (highestWeightModule r c, true)] ≅ (periodicity r).obj ⟨-n⟩ ⊗ dualPair r c a) := by
  obtain ⟨d⟩ := nonempty_lineModule_rightDual (r := r) (if Even r then n else 2 * n)
  exact ⟨whiskerLeftIso _ (whiskerLeftIso _ (ρ_ _)) ≪≫ β_ _ _ ≪≫ α_ _ _ _ ≪≫
    whiskerRightIso (d ≪≫ eqToIso (congrArg (lineModule r) (by split_ifs <;> ring))) _⟩

/-- A sum of circles round strands is conjugate to that round an isomorphic object. -/
theorem sum_eval_encircling_conj {l : List (TangleEnd (UnrolledWeightModule r))}
    {W : UnrolledWeightModule r} (e : endsObject id l ≅ W) (Ω : UnrolledWeightModule r →₀ ℂ) :
    (Ω.sum fun U z => z • (encircling true l U :
      SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) _ _).eval id
        (fun _ _ f => f)) =
      e.hom ≫ (Ω.sum fun U z => z • encircle U W) ≫ e.inv := by
  simp only [Finsupp.sum, Preadditive.sum_comp, Preadditive.comp_sum, Linear.smul_comp,
    Linear.comp_smul]
  refine Finset.sum_congr rfl fun U _ => congrArg _ ?_
  rw [← Category.assoc, encircle_natural, Category.assoc, e.hom_inv_id, Category.comp_id,
    eval_encircling]
  rfl

/-! ### Shifts and decompositions -/

/-- The dual of a strand shifted by `-2 r' n` is the dual strand times `σ^n`. -/
theorem nonempty_rightDual_periodicity_iso (ha : ∀ k : ℤ, a ≠ k) (n : ℤ) :
    Nonempty (((highestWeightModule r (a - 2 * halfOrder r * n))ᘁ : UnrolledWeightModule r) ≅
      (periodicity r).obj ⟨n⟩ ⊗ ((highestWeightModule r a)ᘁ : UnrolledWeightModule r)) := by
  obtain ⟨e⟩ := nonempty_iso_rightDual (r := r) ha
  obtain ⟨f⟩ := nonempty_iso_rightDual (r := r) (j := a - 2 * halfOrder r * n)
    fun k h => ha (k + 2 * halfOrder r * n) (by push_cast; linear_combination h)
  obtain ⟨g⟩ := nonempty_lineModule_tensor_iso (r := r) (α := -a)
    (.inl fun k h => ha (-k) (by push_cast; linear_combination -h)) (if Even r then n else 2 * n)
  exact ⟨f.symm ≪≫ eqToIso (congrArg _ (by rw [periodicity_weight]; push_cast; ring)) ≪≫ g ≪≫
    whiskerLeftIso _ e⟩

omit [r.AtLeastTwo] in
lemma degree_ne_intCast (ha : ∀ k : ℤ, a ≠ k) (k : ℤ) :
    (QuotientAddGroup.mk (hwWeight r a (0 : ℕ)) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) ≠
      QuotientAddGroup.mk (k : ℂ) := fun h => by
  obtain ⟨j, hj⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 h)
  simp only [zsmul_eq_mul, hwWeight] at hj
  exact ha (k - r + 1 - 2 * j) (by push_cast at hj ⊢; linear_combination hj)

/-- A module of the opposite degree is a sum of duals of modules `V_b` with `b - a` an even
integer. -/
theorem exists_decomposition_rightDual_of_weightDegree (ha : ∀ k : ℤ, a ≠ k)
    {X : UnrolledWeightModule r}
    (hX : weightDegree (r := r) (-QuotientAddGroup.mk (hwWeight r a (0 : ℕ))) X) :
    ∃ (N : ℕ) (b : Fin N → ℂ)
      (π : ∀ i, X ⟶ ((highestWeightModule r (b i))ᘁ : UnrolledWeightModule r))
      (ι : ∀ i, ((highestWeightModule r (b i))ᘁ : UnrolledWeightModule r) ⟶ X),
      (∀ i, (∀ k : ℤ, b i ≠ k) ∧ (∃ m : ℤ, b i - a = 2 * m) ∧ ι i ≫ π i = 𝟙 _) ∧
        ∑ i, π i ≫ ι i = 𝟙 X := by
  obtain ⟨N, b, π, ι, hb, htot⟩ := exists_retracts (fun k h => degree_ne_intCast ha (-k) (by
    rw [Int.cast_neg, QuotientAddGroup.mk_neg, ← h, neg_neg])) hX
  have hne : ∀ i (k : ℤ), -b i ≠ k := fun i k h =>
    (hb i).1 (-k) (by push_cast; linear_combination -h)
  have he : ∀ i, Nonempty (highestWeightModule r (b i) ≅
      ((highestWeightModule r (-b i))ᘁ : UnrolledWeightModule r)) := fun i => by
    obtain ⟨e⟩ := nonempty_iso_rightDual (r := r) (hne i)
    exact ⟨eqToIso (congrArg _ (neg_neg _).symm) ≪≫ e⟩
  refine ⟨N, fun i => -b i, fun i => π i ≫ (he i).some.hom, fun i => (he i).some.inv ≫ ι i,
    fun i => ⟨hne i, ?_, by simp [reassoc_of% (hb i).2.2]⟩, by simpa using htot⟩
  have h := (hb i).2.1
  rw [← QuotientAddGroup.mk_neg] at h
  obtain ⟨j, hj⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 h)
  simp only [zsmul_eq_mul, hwWeight] at hj
  exact ⟨(r : ℤ) - 1 + j, by push_cast at hj ⊢; linear_combination -hj⟩

end Canon.UnrolledWeightModule

end
