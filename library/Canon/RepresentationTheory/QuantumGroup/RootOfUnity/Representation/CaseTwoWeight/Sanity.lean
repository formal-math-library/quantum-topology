import Canon.RepresentationTheory.QuantumGroup.RootOfUnity.Representation.CaseTwoWeight
import Mathlib.Algebra.MonoidAlgebra.Grading

noncomputable section

namespace CaseTwoWeightSanity

open RootPairing

/-- `ℤˣ = {1, -1}`. -/
theorem units_int_cases (u : ℤˣ) : u = 1 ∨ u = -1 := Int.units_eq_one_or u

/-- Multiplication `ℤ × ℤ → ℤ` is a perfect pairing. -/
theorem isPerfPair_mul_int : (LinearMap.mul ℤ ℤ).IsPerfPair where
  bijective_left := ⟨fun a b h => by
      simpa only [LinearMap.mul_apply_apply, mul_one] using LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring (by simp only [LinearMap.mul_apply_apply, mul_one])⟩⟩
  bijective_right := ⟨fun a b h => by
      simpa only [LinearMap.flip_mul, LinearMap.mul_apply_apply, mul_one] using
        LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring
      (by simp only [LinearMap.flip_mul, LinearMap.mul_apply_apply, mul_one])⟩⟩

/-- `u ↦ c u`, `ℤˣ ↪ ℤ`, for `c ≠ 0`. -/
def unitsScale (c : ℤ) (hc : c ≠ 0) : ℤˣ ↪ ℤ :=
  ⟨fun u => c * u, fun _ _ h => Units.ext (mul_left_cancel₀ hc h)⟩

/-- The value of `unitsScale`. -/
@[simp] theorem unitsScale_apply (c : ℤ) (hc : c ≠ 0) (u : ℤˣ) : unitsScale c hc u = c * u := rfl

/-- The root datum of `SL₂`: `X = Y = ℤ`, roots `±2`, coroots `±1`, indexed by `ℤˣ`. -/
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

/-- `⟨x, u^∨⟩ = x u` in `sl2`. -/
theorem sl2_coroot' (u : ℤˣ) (x : ℤ) : sl2.coroot' u x = x * u := by simp only [sl2,
    LinearMap.flip_apply, unitsScale_apply, one_mul, LinearMap.mul_apply_apply]

/-- The pairing of `x ∈ X` with the coroot `u^∨` is `x u` (simp normal form). -/
@[simp] theorem sl2_toLinearMap_coroot (x : ℤ) (u : ℤˣ) :
    sl2.toLinearMap x (sl2.coroot u) = x * u := by
  simp only [sl2, unitsScale_apply, one_mul, LinearMap.mul_apply_apply]

/-- `⟨u, v^∨⟩ = 2 u v` in `sl2`. -/
theorem sl2_pairing (u v : ℤˣ) : sl2.pairing u v = 2 * u * v := by
  rw [← root_coroot_eq_pairing]; simp only [sl2, unitsScale_apply, one_mul,
      LinearMap.mul_apply_apply, mul_assoc]

/-- The base `{α}`, `α = 2`, of `sl2`. -/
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

/-- The integers `d_α` of `SL₂`: `d_{±α} = 1`. -/
def sl2Symmetriser : sl2.RootSymmetriser :=
  { d := fun _ ↦ 1
    symm := fun u v ↦ by simp only [sl2_pairing, Nat.cast_one, one_mul]; ring
    exists_one := fun u ↦ ⟨u, by rw [pairing_same]; norm_num, rfl⟩ }

/-- The simple root `α` as an element of the base. -/
def simpleRoot : sl2Base.support := ⟨1, Finset.mem_singleton_self 1⟩

/-- The unit `2` of `ℚ`. -/
def two : ℚˣ := Units.mk0 2 two_ne_zero

/-- The monomial `K_α^n` of `U⁰ = ℚ[K_α^{±1}]`. -/
def kPow (n : ℤ) : AddMonoidAlgebra ℚ (sl2Base.support →₀ ℤ) :=
  AddMonoidAlgebra.single (Finsupp.single simpleRoot n) 1

/-- `(3α, -2) = 3 · d_α · ⟨-2, α^∨⟩ = -6`: linear in `r`, the coroot applied to the weight (not
`⟨α, μ^∨⟩`, not `0`). -/
theorem cartanExponent_sl2 :
    sl2Base.cartanExponent sl2Symmetriser (-2) (Finsupp.single simpleRoot 3) = -6 := by
  simp [Base.cartanExponent, sl2Symmetriser, simpleRoot]

/-- `χ_1(K_α) = ζ = 2`: `K_α` acts on the weight space `M_1` by `ζ^{d_α ⟨1, α^∨⟩} = 2`. -/
theorem weightCharacter_one_K : sl2Base.weightCharacter sl2Symmetriser two 1 (kPow 1) = 2 := by
  rw [kPow, Base.weightCharacter_single]
  simp [Base.cartanExponent, sl2Symmetriser, simpleRoot, two]

/-- `χ_{-1}(K_α² + K_α⁻¹) = 2^{-2} + 2 = 9/4`: evaluated on a non-monomial. -/
theorem weightCharacter_negOne_sum :
    sl2Base.weightCharacter sl2Symmetriser two (-1) (kPow 2 + kPow (-1)) = 9 / 4 := by
  rw [map_add, kPow, kPow, Base.weightCharacter_single, Base.weightCharacter_single]
  simp [Base.cartanExponent, sl2Symmetriser, simpleRoot, two]
  norm_num

/-- Non-example: the print's character is not the augmentation, `χ_1 ≠ π` (`K_α` acts on `M_1`
by `2`, not by `1`). -/
theorem weightCharacter_ne_augmentation :
    sl2Base.weightCharacter sl2Symmetriser two 1 ≠ Base.cartanAugmentation := by
  intro h
  have h1 : sl2Base.weightCharacter sl2Symmetriser two 1 (kPow 1) =
      Base.cartanAugmentation (kPow 1) := by rw [h]
  rw [weightCharacter_one_K, kPow, Base.cartanAugmentation_single] at h1
  norm_num at h1

/-- `1̃(K_α) = 2 K_α ≠ K_α`: the shift is not the identity at a weight with `⟨μ, α^∨⟩ = 1`. -/
theorem cartanShift_one_K :
    sl2Base.cartanShift sl2Symmetriser two 1 (kPow 1) = (2 : ℚ) • kPow 1 ∧
      sl2Base.cartanShift sl2Symmetriser two 1 (kPow 1) ≠ kPow 1 := by
  have h : sl2Base.cartanShift sl2Symmetriser two 1 (kPow 1) = (2 : ℚ) • kPow 1 := by
    rw [kPow, Base.cartanShift_single]
    simp [Base.cartanExponent, sl2Symmetriser, simpleRoot, two]
  refine ⟨h, ?_⟩
  rw [h]
  intro h2
  have h3 := congrArg (Base.cartanAugmentation (b := sl2Base) (k := ℚ)) h2
  rw [map_smul, kPow, Base.cartanAugmentation_single] at h3
  norm_num at h3

/-- `π(K_α² + K_α⁻¹) = 2`: every monomial goes to `1`. -/
theorem cartanAugmentation_sum :
    (Base.cartanAugmentation (b := sl2Base) (k := ℚ)) (kPow 2 + kPow (-1)) = 2 := by
  rw [map_add, kPow, kPow, Base.cartanAugmentation_single, Base.cartanAugmentation_single]
  norm_num

/-- AJS 2.1(D): `μ ↦ μ̃` is a homomorphism of groups, `(μ + ν)~ = μ̃ ∘ ν̃`. -/
theorem cartanShift_add {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} (b : P.Base) (d : P.RootSymmetriser) {k : Type*} [Field k]
    (ζ : kˣ) (μ ν : M) :
    b.cartanShift d ζ (μ + ν) = (b.cartanShift d ζ μ).comp (b.cartanShift d ζ ν) := by
  refine AlgHom.ext fun x => ?_
  induction x using AddMonoidAlgebra.induction_on with
  | of r =>
    rw [AlgHom.comp_apply, AddMonoidAlgebra.of_apply, Base.cartanShift_single,
      Base.cartanShift_single, map_smul, Base.cartanShift_single, smul_smul]
    congr 1
    simp [Base.cartanExponent, zpow_add, mul_add, Finsupp.linearCombination_apply,
      Finsupp.sum_add, mul_comm]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | smul c x hx => rw [map_smul, map_smul, hx]

/-- `U⁰ = ℚ[K_α^{±1}]` for `sl2`. -/
abbrev Cartan : Type := AddMonoidAlgebra ℚ (sl2Base.support →₀ ℤ)

/-- The weight spaces of a line concentrated in the weight `1`: `L_1 = ℚ`, else `0`. -/
def lineWt (μ : ℤ) : Submodule ℚ ℚ := if μ = 1 then ⊤ else ⊥

/-- `ℚ` as a `U⁰`-module through an algebra map `φ : U⁰ → ℚ`. -/
abbrev lineModule (φ : Cartan →ₐ[ℚ] ℚ) : Module Cartan ℚ := Module.compHom ℚ φ.toRingHom

/-- The line of weight `1` on which `U⁰` acts through the print's `χ_1` (`K_α` by `2`) satisfies
the printed `(D)`. -/
theorem isCaseTwo_line_weightCharacter :
    letI := lineModule (sl2Base.weightCharacter sl2Symmetriser two 1)
    Module.IsCaseTwoWeightGrading sl2Base sl2Symmetriser two (AlgHom.id ℚ Cartan) lineWt := by
  let _ := lineModule (sl2Base.weightCharacter sl2Symmetriser two 1)
  intro μ x hx s
  by_cases h : μ = 1
  · subst h
    rfl
  · have hx0 : x = 0 := by simpa [lineWt, h] using hx
    subst hx0
    simp

/-- Non-example: the same line with `U⁰` acting through `π` (`K_α` by `1`) fails the printed
`(D)`: on the weight `1`, `K_α` must act by `ζ^{d_α ⟨1, α^∨⟩} = 2`. -/
theorem not_isCaseTwo_line_augmentation :
    letI := lineModule (Base.cartanAugmentation (b := sl2Base) (k := ℚ))
    ¬ Module.IsCaseTwoWeightGrading sl2Base sl2Symmetriser two (AlgHom.id ℚ Cartan) lineWt := by
  let _ := lineModule (Base.cartanAugmentation (b := sl2Base) (k := ℚ))
  intro H
  have h := H 1 1 (by simp [lineWt]) (kPow 1)
  change Base.cartanAugmentation (kPow 1) * 1 =
    sl2Base.weightCharacter sl2Symmetriser two 1 (kPow 1) * 1 at h
  rw [weightCharacter_one_K, kPow, Base.cartanAugmentation_single] at h
  norm_num at h

/-- The standing predicate, its character free, admits that line: with `χ ≡ π` the Cartan part
acts trivially on `L_1`. With `not_isCaseTwo_line_augmentation` this separates the two. -/
theorem isWeightGrading_line_augmentation :
    letI := lineModule (Base.cartanAugmentation (b := sl2Base) (k := ℚ))
    Module.IsWeightGrading (⊤ : Subalgebra ℚ Cartan)
      (fun _ => (Base.cartanAugmentation (b := sl2Base) (k := ℚ)).comp
        (⊤ : Subalgebra ℚ Cartan).val) lineWt := by
  let _ := lineModule (Base.cartanAugmentation (b := sl2Base) (k := ℚ))
  intro μ x _ h
  rfl

/-- `U⁰` graded in degree `0` alone (`X = ℤ`). -/
abbrev cartanDeg : ℤ → Submodule ℚ Cartan :=
  AddMonoidAlgebra.gradeBy ℚ ⇑(0 : (sl2Base.support →₀ ℤ) →+ ℤ)

/-- `ℚ = ⊕_μ lineWt μ`. -/
theorem lineWt_isInternal : DirectSum.IsInternal lineWt := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · intro i
    by_cases hi : i = 1
    · subst hi
      have h : (⨆ (j : ℤ) (_ : j ≠ 1), lineWt j) = ⊥ := by
        simp only [iSup_eq_bot]
        intro j hj
        simp [lineWt, hj]
      rw [h]
      exact disjoint_bot_right
    · simp [lineWt, hi]
  · exact eq_top_iff.2 (le_iSup_of_le 1 (by simp [lineWt]))

/-- The decomposition `ℚ = ⊕_μ lineWt μ`. -/
instance lineWt_decomposition : DirectSum.Decomposition lineWt :=
  lineWt_isInternal.chooseDecomposition

/-- The line of weight `1`, `U⁰` acting through `φ`, as an object of `GradedModuleCat`
over `(U⁰, cartanDeg)`. -/
def lineObj (φ : Cartan →ₐ[ℚ] ℚ) : GradedModuleCat.{0} cartanDeg :=
  letI : Module Cartan ℚ := lineModule φ
  haveI hst : IsScalarTower ℚ Cartan ℚ := ⟨fun c s x => by
    show φ (c • s) * x = c * (φ s * x)
    rw [map_smul, smul_eq_mul, mul_assoc]⟩
  { carrier := ℚ
    isScalarTower := hst
    grading := lineWt
    gradedSMul := ⟨by
      intro i j a x ha hx
      by_cases hi : i = 0
      · subst hi
        rw [zero_vadd]
        exact (lineWt j).smul_mem (φ a) hx
      · have ha0 : a = 0 := by
          rw [← AddMonoidAlgebra.coeff_eq_zero, ← Finsupp.support_eq_empty]
          refine Finset.eq_empty_of_forall_notMem fun m hm => hi ?_
          simpa using (ha m hm).symm
        subst ha0
        rw [zero_smul]
        exact zero_mem _⟩
    finite := Module.Finite.of_restrictScalars_finite ℚ Cartan ℚ }

/-- The line of weight `1` with `K_α` acting by `2` lies in `caseTwoWeightGraded`. -/
theorem lineObj_weightCharacter_mem :
    GradedModuleCat.caseTwoWeightGraded sl2Base sl2Symmetriser two cartanDeg
      (AlgHom.id ℚ Cartan) (lineObj (sl2Base.weightCharacter sl2Symmetriser two 1)) :=
  isCaseTwo_line_weightCharacter

/-- Non-example: the line of weight `1` with `K_α` acting by `1` does not. -/
theorem lineObj_augmentation_not_mem :
    ¬ GradedModuleCat.caseTwoWeightGraded sl2Base sl2Symmetriser two cartanDeg
      (AlgHom.id ℚ Cartan) (lineObj Base.cartanAugmentation) :=
  not_isCaseTwo_line_augmentation

/-- The separating fact: the standing `weightGraded`, at `u⁰ = U⁰` and the free character
`χ ≡ π`, contains the object that `caseTwoWeightGraded` excludes. -/
theorem lineObj_augmentation_weightGraded :
    GradedModuleCat.weightGraded cartanDeg (⊤ : Subalgebra ℚ Cartan)
        (fun _ => (Base.cartanAugmentation (b := sl2Base) (k := ℚ)).comp
          (⊤ : Subalgebra ℚ Cartan).val) (lineObj Base.cartanAugmentation) ∧
      ¬ GradedModuleCat.caseTwoWeightGraded sl2Base sl2Symmetriser two cartanDeg
        (AlgHom.id ℚ Cartan) (lineObj Base.cartanAugmentation) :=
  ⟨isWeightGrading_line_augmentation, lineObj_augmentation_not_mem⟩

/-- The bridge at work: `weightGraded` at `u⁰ = U⁰` and the print's character holds for the line
on which `K_α` acts by `2`. -/
theorem lineObj_weightGraded_printed :
    GradedModuleCat.weightGraded cartanDeg (AlgHom.id ℚ Cartan).range
      (fun μ => (sl2Base.weightCharacter sl2Symmetriser two μ).comp
        (AlgEquiv.ofInjective (AlgHom.id ℚ Cartan) Function.injective_id).symm.toAlgHom)
      (lineObj (sl2Base.weightCharacter sl2Symmetriser two 1)) :=
  (GradedModuleCat.weightGraded_iff_caseTwoWeightGraded sl2Base sl2Symmetriser two cartanDeg
    (AlgHom.id ℚ Cartan) Function.injective_id _).2 lineObj_weightCharacter_mem

/-- An object of `C_k` (Case 2, `sl2`, `ζ = 2`): the line `ℚ` of weight `1`, `U = U⁰` graded in
degree `0`, `K_α` acting by `χ_1(K_α) = 2`. Not degenerate: its weight space `L_1` is `ℚ ≠ 0` and
`K_α` acts on it by `2 ≠ 1`. -/
def lineC : sl2Base.CaseTwoCategory sl2Symmetriser two cartanDeg (AlgHom.id ℚ Cartan) :=
  letI : Module Cartan ℚ := lineModule (sl2Base.weightCharacter sl2Symmetriser two 1)
  { carrier := ℚ
    smulCommClass := ⟨fun s c x => by
      show sl2Base.weightCharacter sl2Symmetriser two 1 s * (c * x) =
        c * (sl2Base.weightCharacter sl2Symmetriser two 1 s * x)
      ring⟩
    algebraMap_smul := fun c x => by
      show sl2Base.weightCharacter sl2Symmetriser two 1 (algebraMap ℚ Cartan c) * x = c * x
      rw [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
    grading := lineWt
    iSupIndep_grading := lineWt_isInternal.submodule_iSupIndep
    iSup_grading_eq_top := lineWt_isInternal.submodule_iSup_eq_top
    smul_mem := by
      intro μ ν a ha x hx
      by_cases hν : ν = 0
      · subst hν
        rw [add_zero]
        exact (lineWt μ).smul_mem (sl2Base.weightCharacter sl2Symmetriser two 1 a) hx
      · have ha0 : a = 0 := by
          rw [← AddMonoidAlgebra.coeff_eq_zero, ← Finsupp.support_eq_empty]
          refine Finset.eq_empty_of_forall_notMem fun m hm => hν ?_
          simpa using (ha m hm).symm
        subst ha0
        rw [zero_smul]
        exact zero_mem _
    weight_smul := by
      intro μ x hx s
      by_cases h : μ = 1
      · subst h
        show sl2Base.weightCharacter sl2Symmetriser two 1 s * x = _
        rw [Base.weightCharacter_eq_comp]
        rfl
      · have hx0 : x = 0 := by simpa [lineWt, h] using hx
        subst hx0
        simp }

/-- The printed sentence at work: in `lineC`, `K_α` acts on `1 ∈ L_1` as `2`, and so not as the
identity. -/
theorem lineC_K_smul :
    (AlgHom.id ℚ Cartan) (kPow 1) • (show lineC.carrier from (1 : ℚ)) =
      (2 : ℚ) • (show lineC.carrier from (1 : ℚ)) := by
  have h := Base.CaseTwoCategory.smul_single sl2Base sl2Symmetriser two lineC 1
    (show lineC.carrier from (1 : ℚ)) (by show (1 : ℚ) ∈ lineWt 1; simp [lineWt])
    (Finsupp.single simpleRoot 1)
  rw [kPow, h]
  congr 1
  simp [Base.cartanExponent, sl2Symmetriser, simpleRoot, two]

/-- In every object of `C_k` for `sl2`, `ζ = 2`, `K_α⁻¹` acts on the weight space `M_{-3}` by
`ζ^{3} = 8`: the exponent is `-d_α ⟨-3, α^∨⟩ = 3`. -/
theorem caseTwoCategory_Kinv_smul {U : Type*} [Ring U] [Algebra ℚ U] {𝒜 : ℤ → Submodule ℚ U}
    {j : Cartan →ₐ[ℚ] U} (L : sl2Base.CaseTwoCategory sl2Symmetriser two 𝒜 j) (m : L.carrier)
    (hm : m ∈ L.grading (-3)) : j (kPow (-1)) • m = (8 : ℚ) • m := by
  rw [kPow, Base.CaseTwoCategory.smul_single sl2Base sl2Symmetriser two L (-3) m hm]
  congr 1
  simp [Base.cartanExponent, sl2Symmetriser, simpleRoot, two]
  norm_num

end CaseTwoWeightSanity
