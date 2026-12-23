import Canon.AlgebraicTopology.HQFT.CrossedAlgebra.Hermitian
import Mathlib.Data.Complex.BigOperators
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.LinearAlgebra.Finsupp.Span
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Trace

noncomputable section

open CategoryTheory CrossedGroupAlgebra

namespace QT.Witnesses.AlgebraicTopology.HQFT.CrossedAlgebra.Hermitian

variable {π : Type*} [Group π]

variable (π) in
/-- The canonical form of `ℂ[π]`: `η(x, y)` is the coefficient of `1` in `x y`. -/
def groupRingForm : LinearMap.BilinForm ℂ (MonoidAlgebra ℂ π) :=
  (LinearMap.mul ℂ (MonoidAlgebra ℂ π)).compr₂
    ((Finsupp.lapply 1).comp (MonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap)

/-- Unfolding of `groupRingForm`. -/
theorem groupRingForm_apply (x y : MonoidAlgebra ℂ π) :
    groupRingForm π x y = (x * y).coeff 1 :=
  rfl

/-- `η(c α, d β) = c d` if `α β = 1`, else `0`. -/
theorem groupRingForm_single [DecidableEq π] (α β : π) (c d : ℂ) :
    groupRingForm π (MonoidAlgebra.single α c) (MonoidAlgebra.single β d) =
      if α * β = 1 then c * d else 0 := by
  rw [groupRingForm_apply, MonoidAlgebra.single_mul_single, MonoidAlgebra.coeff_single,
    Finsupp.single_apply]

/-- An element of `Lα` is a multiple of `α`. -/
theorem exists_eq_single {α : π} {x : MonoidAlgebra ℂ π}
    (hx : x ∈ MonoidAlgebra.grade ℂ (A := ℂ) π α) : ∃ c : ℂ, x = MonoidAlgebra.single α c := by
  obtain ⟨c, rfl⟩ := LinearMap.mem_range.1 hx
  exact ⟨c, rfl⟩

omit [Group π] in
/-- `α ↦ single α c` is injective. -/
theorem lsingle_injective (α : π) :
    Function.Injective (MonoidAlgebra.lsingle (R := ℂ) (S := ℂ) α) :=
  (MonoidAlgebra.coeffLinearEquiv ℂ (S := ℂ) (M := π)).symm.injective.comp
    (Finsupp.single_injective α)

/-- `Lα ≅ ℂ`. -/
def gradeEquiv (α : π) : ℂ ≃ₗ[ℂ] MonoidAlgebra.grade ℂ (A := ℂ) π α :=
  LinearEquiv.ofInjective _ (lsingle_injective α)

/-- Each piece `Lα` is a line. -/
theorem finrank_grade (α : π) : Module.finrank ℂ (MonoidAlgebra.grade ℂ (A := ℂ) π α) = 1 := by
  rw [← (gradeEquiv α).finrank_eq, Module.finrank_self]

/-- `ℂ[π]`, graded by `ℂ · α`, is a π-algebra. -/
theorem isGroupGradedAlgebra : IsGroupGradedAlgebra (MonoidAlgebra.grade ℂ (A := ℂ) π) := by
  let f : (π →₀ ℂ) →ₗ[ℂ] MonoidAlgebra ℂ π :=
    (MonoidAlgebra.coeffLinearEquiv ℂ (S := ℂ) (M := π)).symm.toLinearMap
  have hrange : ∀ α : π, MonoidAlgebra.grade ℂ (A := ℂ) π α =
      (LinearMap.range (Finsupp.lsingle (R := ℂ) (M := ℂ) α)).map f :=
    fun α => LinearMap.range_comp _ _
  refine
    { independent := ?_
      iSup_eq_top := ?_
      one_mem := LinearMap.mem_range.2 ⟨1, rfl⟩
      mul_mem := fun α β x y hx hy => ?_
      projective := fun α => Module.Projective.of_equiv (gradeEquiv α)
      finite := fun α => Module.Finite.equiv (gradeEquiv α) }
  · rw [show MonoidAlgebra.grade ℂ (A := ℂ) π = _ from funext hrange]
    exact f.iSupIndep_map (MonoidAlgebra.coeffLinearEquiv ℂ).symm.injective
      (iSupIndep_range_lsingle π ℂ ℂ)
  · rw [iSup_congr hrange, ← Submodule.map_iSup, Finsupp.iSup_lsingle_range, Submodule.map_top,
      LinearMap.range_eq_top]
    exact (MonoidAlgebra.coeffLinearEquiv ℂ (S := ℂ) (M := π)).symm.surjective
  · obtain ⟨a, rfl⟩ := exists_eq_single hx
    obtain ⟨b, rfl⟩ := exists_eq_single hy
    exact LinearMap.mem_range.2 ⟨a * b, by simp⟩

/-- `ℂ[π]` with `η(α, β) = δ_{αβ, 1}` is a Frobenius π-algebra. -/
theorem isGroupGradedFrobenius :
    IsGroupGradedFrobenius (MonoidAlgebra.grade ℂ (A := ℂ) π) (groupRingForm π) := by
  classical
  refine
    { toIsGroupGradedAlgebra := isGroupGradedAlgebra
      isSymm := ⟨fun x y => ?_⟩
      orthogonal := fun α β hαβ a ha b hb => ?_
      isPerfPair := fun α => ?_
      assoc := fun a b c => by rw [groupRingForm_apply, groupRingForm_apply, mul_assoc] }
  · induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x x' hx hx' => simp [hx, hx']
    | single α c =>
      induction y using MonoidAlgebra.induction_linear with
      | zero => simp
      | add y y' hy hy' => simp [hy, hy']
      | single β d =>
        rw [groupRingForm_single, groupRingForm_single, mul_comm d c]
        exact if_congr mul_eq_one_comm rfl rfl
  · obtain ⟨c, rfl⟩ := exists_eq_single ha
    obtain ⟨d, rfl⟩ := exists_eq_single hb
    rw [groupRingForm_single, if_neg hαβ]
  · have hmul : Function.Bijective (LinearMap.mul ℂ ℂ) := by
      refine ⟨fun a b hab => ?_, fun g => ⟨g 1, LinearMap.ext_ring (by simp)⟩⟩
      simpa using LinearMap.congr_fun hab 1
    have := LinearMap.IsPerfPair.of_bijective _ hmul
    refine LinearMap.IsPerfPair.congr (LinearMap.mul ℂ ℂ) (gradeEquiv α).symm
      (gradeEquiv α⁻¹).symm _ ?_
    ext
    change groupRingForm π (MonoidAlgebra.single α 1) (MonoidAlgebra.single α⁻¹ 1) = 1 * 1
    rw [groupRingForm_single, if_pos (mul_inv_cancel α)]

/-- The conjugation action on a basis multiple: `φ_β(c α) = c β α β⁻¹`. -/
theorem action_single (β α : π) (c : ℂ) :
    groupAlgebraAction ℂ ℂ π β (MonoidAlgebra.single α c) =
      MonoidAlgebra.single (β * α * β⁻¹) c := by
  simp [groupAlgebraAction, MulAut.conj_apply]

/-- Coefficients of `φ_β(x)`. -/
theorem action_coeff (β : π) (x : MonoidAlgebra ℂ π) (u : π) :
    (groupAlgebraAction ℂ ℂ π β x).coeff u = x.coeff (β⁻¹ * u * β) := by
  simp [groupAlgebraAction, MulAut.conj_symm_apply]

/-- The trace of an endomorphism of the line `Lα` acting as the scalar `k` is `k`. -/
theorem projectiveTrace_grade (α : π) (k : ℂ)
    [Module.Finite ℂ (MonoidAlgebra.grade ℂ (A := ℂ) π α)]
    [Module.Projective ℂ (MonoidAlgebra.grade ℂ (A := ℂ) π α)]
    (f : MonoidAlgebra.grade ℂ (A := ℂ) π α →ₗ[ℂ] MonoidAlgebra.grade ℂ (A := ℂ) π α)
    (hf : f = k • LinearMap.id) :
    LinearMap.projectiveTrace ℂ (MonoidAlgebra.grade ℂ (A := ℂ) π α) f = k := by
  rw [LinearMap.projectiveTrace, ← LinearMap.trace_eq_contract', hf, map_smul,
    LinearMap.trace_id, finrank_grade, Nat.cast_one, smul_eq_mul, mul_one]

/-- `ℂ[π]` with the conjugation action is a crossed π-algebra (Turaev, §3.2). -/
theorem isCrossedGroupAlgebra :
    IsCrossedGroupAlgebra (MonoidAlgebra.grade ℂ (A := ℂ) π) (groupRingForm π)
      (groupAlgebraAction ℂ ℂ π) where
  toIsGroupGradedFrobenius := isGroupGradedFrobenius
  map_mem β α x hx := by
    obtain ⟨c, rfl⟩ := exists_eq_single hx
    rw [action_single]
    exact LinearMap.mem_range.2 ⟨c, rfl⟩
  form_map β a b := by
    rw [groupRingForm_apply, groupRingForm_apply, ← map_mul, action_coeff]
    simp
  map_eq_self β x hx := by
    obtain ⟨c, rfl⟩ := exists_eq_single hx
    rw [action_single, mul_inv_cancel_right]
  map_mul_eq α β x y hx hy := by
    obtain ⟨a, rfl⟩ := exists_eq_single hx
    obtain ⟨b, rfl⟩ := exists_eq_single hy
    rw [action_single, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
      inv_mul_cancel_right, mul_comm a b]
  trace_eq α β c hc _ _ _ _ h₁ h₂ := by
    obtain ⟨k, rfl⟩ := exists_eq_single hc
    rw [projectiveTrace_grade α k _ ?_, projectiveTrace_grade β k _ ?_]
    · ext ⟨x, hx⟩ : 1
      obtain ⟨d, rfl⟩ := exists_eq_single hx
      apply Subtype.ext
      change groupAlgebraAction ℂ ℂ π α⁻¹
          (MonoidAlgebra.single (α * β * α⁻¹ * β⁻¹) k * MonoidAlgebra.single β d) =
        k • MonoidAlgebra.single β d
      rw [MonoidAlgebra.single_mul_single, action_single, MonoidAlgebra.smul_single,
        smul_eq_mul]
      congr 1
      group
    · ext ⟨x, hx⟩ : 1
      obtain ⟨d, rfl⟩ := exists_eq_single hx
      apply Subtype.ext
      change MonoidAlgebra.single (α * β * α⁻¹ * β⁻¹) k *
          groupAlgebraAction ℂ ℂ π β (MonoidAlgebra.single α d) =
        k • MonoidAlgebra.single α d
      rw [action_single, MonoidAlgebra.single_mul_single, MonoidAlgebra.smul_single,
        smul_eq_mul]
      congr 1
      group

/-- Coefficients of `ā`: `ā_u = conj a_{u⁻¹}`. -/
theorem groupRingStar_coeff (a : MonoidAlgebra ℂ π) (u : π) :
    (groupRingStar ℂ π a).coeff u = star (a.coeff u⁻¹) :=
  rfl

/-- `(c u)̄ = c̄ u⁻¹`. -/
theorem groupRingStar_single (u : π) (c : ℂ) :
    groupRingStar ℂ π (MonoidAlgebra.single u c) = MonoidAlgebra.single u⁻¹ (star c) := by
  classical
  ext v
  rw [groupRingStar_coeff, MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single,
    Finsupp.single_apply, Finsupp.single_apply]
  by_cases h : u = v⁻¹
  · rw [if_pos h, if_pos (by rw [h, inv_inv])]
  · rw [if_neg h, if_neg (fun e => h (by rw [← e, inv_inv])), star_zero]

/-- The involution `Σ k_u u ↦ Σ k̄_u u⁻¹` is a Hermitian structure on `ℂ[π]` (Turaev, §6.2). -/
theorem isHermitianStructure :
    IsHermitianStructure (MonoidAlgebra.grade ℂ (A := ℂ) π) (groupRingForm π)
      (groupAlgebraAction ℂ ℂ π) (groupRingStar ℂ π) where
  bar_bar a := by
    ext u
    rw [groupRingStar_coeff, groupRingStar_coeff, inv_inv, star_star]
  bar_mul a b := by
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a a' ha ha' => simp [add_mul, mul_add, ha, ha']
    | single u c =>
      induction b using MonoidAlgebra.induction_linear with
      | zero => simp
      | add b b' hb hb' => simp [add_mul, mul_add, hb, hb']
      | single v d =>
        rw [MonoidAlgebra.single_mul_single, groupRingStar_single, groupRingStar_single,
          groupRingStar_single, MonoidAlgebra.single_mul_single, mul_inv_rev, star_mul]
  bar_action β a := by
    ext u
    rw [groupRingStar_coeff, action_coeff, action_coeff, groupRingStar_coeff]
    congr 2
    group
  form_bar a b := by
    have hm : ∀ x y : MonoidAlgebra ℂ π,
        groupRingStar ℂ π (x * y) = groupRingStar ℂ π y * groupRingStar ℂ π x := by
      intro x y
      induction x using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x x' hx hx' => simp [add_mul, mul_add, hx, hx']
      | single u c =>
        induction y using MonoidAlgebra.induction_linear with
        | zero => simp
        | add y y' hy hy' => simp [add_mul, mul_add, hy, hy']
        | single v d =>
          rw [MonoidAlgebra.single_mul_single, groupRingStar_single, groupRingStar_single,
            groupRingStar_single, MonoidAlgebra.single_mul_single, mul_inv_rev, star_mul]
    rw [groupRingForm_apply, ← hm, groupRingStar_coeff, inv_one, ← groupRingForm_apply,
      isGroupGradedFrobenius.isSymm.eq]
  bar_mem α x hx := by
    obtain ⟨c, rfl⟩ := exists_eq_single hx
    rw [groupRingStar_single]
    exact LinearMap.mem_range.2 ⟨star c, rfl⟩

/-- `η(a, ā) = Σ_u |a_u|²`. -/
theorem groupRingForm_bar_self (a : MonoidAlgebra ℂ π) :
    groupRingForm π a (groupRingStar ℂ π a) =
      ((a.coeff.sum fun _ r => Complex.normSq r : ℝ) : ℂ) := by
  rw [groupRingForm_apply, MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum, Finsupp.sum,
    Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [groupRingStar_coeff, mul_one, inv_inv, Complex.star_def, Complex.mul_conj]

/-- `ℂ[π]` is a unitary crossed π-algebra: `η(a, ā) = Σ_u |a_u|² > 0` for `a ≠ 0`. -/
theorem isUnitaryCrossedGroupAlgebra :
    IsUnitaryCrossedGroupAlgebra (MonoidAlgebra.grade ℂ (A := ℂ) π) (groupRingForm π)
      (groupAlgebraAction ℂ ℂ π) (groupRingStar ℂ π) where
  toIsCrossedGroupAlgebra := isCrossedGroupAlgebra
  toIsHermitianStructure := isHermitianStructure
  form_bar_pos a ha := by
    rw [groupRingForm_bar_self, Complex.ofReal_re, Finsupp.sum]
    have hs : a.coeff.support.Nonempty := by
      rw [Finsupp.support_nonempty_iff]
      exact fun h => ha (MonoidAlgebra.coeff_injective (by rw [h]; rfl))
    exact Finset.sum_pos (fun u hu => Complex.normSq_pos.2 (Finsupp.mem_support_iff.1 hu)) hs

/-- Model: the complex group ring `ℂ[D₃]` of the dihedral group of order 6, graded by `ℂ · α`,
with `η(α, β) = δ_{αβ, 1}`, conjugation action and involution `Σ k_u u ↦ Σ k̄_u u⁻¹`, is a
Hermitian structure (Turaev, HQFTs in dimension 2, §6.2). -/
theorem dihedral3_hermitianStructure :
    IsHermitianStructure (MonoidAlgebra.grade ℂ (A := ℂ) (DihedralGroup 3))
      (groupRingForm (DihedralGroup 3)) (groupAlgebraAction ℂ ℂ (DihedralGroup 3))
      (groupRingStar ℂ (DihedralGroup 3)) :=
  isHermitianStructure

/-- Model: the complex group ring `ℂ[D₃]` is a Hermitian crossed `D₃`-algebra
(Turaev, HQFTs in dimension 2, §6.2). -/
theorem dihedral3_hermitian :
    IsHermitianCrossedGroupAlgebra (MonoidAlgebra.grade ℂ (A := ℂ) (DihedralGroup 3))
      (groupRingForm (DihedralGroup 3)) (groupAlgebraAction ℂ ℂ (DihedralGroup 3))
      (groupRingStar ℂ (DihedralGroup 3)) :=
  isUnitaryCrossedGroupAlgebra.toIsHermitianCrossedGroupAlgebra

/-- Model: the complex group ring `ℂ[D₃]` is a unitary crossed `D₃`-algebra,
`η(a, ā) = Σ_u |a_u|²` (Turaev, HQFTs in dimension 2, §6.2). -/
theorem dihedral3_unitary :
    IsUnitaryCrossedGroupAlgebra (MonoidAlgebra.grade ℂ (A := ℂ) (DihedralGroup 3))
      (groupRingForm (DihedralGroup 3)) (groupAlgebraAction ℂ ℂ (DihedralGroup 3))
      (groupRingStar ℂ (DihedralGroup 3)) :=
  isUnitaryCrossedGroupAlgebra

/-- Model: the complex group ring `ℂ[D₃]` as an object of `HQ2(D₃)`
(Turaev, HQFTs in dimension 2, §6.2). -/
def dihedral3Obj : HermitianCrossedGroupAlgebraCat.{0} (DihedralGroup 3) ℂ where
  carrier := MonoidAlgebra ℂ (DihedralGroup 3)
  grading := MonoidAlgebra.grade ℂ (A := ℂ) (DihedralGroup 3)
  form := groupRingForm (DihedralGroup 3)
  action := groupAlgebraAction ℂ ℂ (DihedralGroup 3)
  isCrossed := isCrossedGroupAlgebra
  bar := groupRingStar ℂ (DihedralGroup 3)
  isHermitian := isHermitianStructure

/-- `ℂ[D₃]` is an object of `UQ2(D₃)`. -/
theorem dihedral3Obj_isUnitary : dihedral3Obj.IsUnitary :=
  isUnitaryCrossedGroupAlgebra

/-- The sign character of `D₃`: `+1` on rotations, `-1` on reflections. -/
def dihedral3Sign : DihedralGroup 3 →* ℤˣ where
  toFun
    | .r _ => 1
    | .sr _ => -1
  map_one' := rfl
  map_mul' x y := by cases x <;> cases y <;> rfl

/-- `u ↦ χ(u) u` as a monoid map `π → ℂ[π]`, for a sign character `χ : π →* ℤˣ`. -/
def twistMonoidHom (χ : π →* ℤˣ) : π →* MonoidAlgebra ℂ π where
  toFun u := MonoidAlgebra.single u ((χ u : ℤ) : ℂ)
  map_one' := by rw [map_one, Units.val_one, Int.cast_one, MonoidAlgebra.one_def]
  map_mul' u v := by
    rw [MonoidAlgebra.single_mul_single, map_mul, Units.val_mul, Int.cast_mul]

/-- The algebra endomorphism `Σ k_u u ↦ Σ χ(u) k_u u` of `ℂ[π]`. -/
def twist (χ : π →* ℤˣ) : MonoidAlgebra ℂ π →ₐ[ℂ] MonoidAlgebra ℂ π :=
  MonoidAlgebra.lift ℂ (MonoidAlgebra ℂ π) π (twistMonoidHom χ)

/-- `twist χ (c u) = c χ(u) u`. -/
theorem twist_single (χ : π →* ℤˣ) (u : π) (c : ℂ) :
    twist χ (MonoidAlgebra.single u c) = MonoidAlgebra.single u (c * ((χ u : ℤ) : ℂ)) := by
  rw [twist, MonoidAlgebra.lift_single]
  change c • MonoidAlgebra.single u ((χ u : ℤ) : ℂ) = _
  rw [MonoidAlgebra.smul_single, smul_eq_mul]

/-- A sign character is invariant under inversion. -/
theorem sign_inv (χ : π →* ℤˣ) (u : π) : χ u⁻¹ = χ u := by
  rw [map_inv, Int.units_inv_eq_self]

/-- Twisting by a sign character is a morphism of `HQ2(π)` from `ℂ[π]` to itself: it preserves
the grading, `η`, the action and the involution. -/
theorem twist_map_form (χ : π →* ℤˣ) (x y : MonoidAlgebra ℂ π) :
    groupRingForm π (twist χ x) (twist χ y) = groupRingForm π x y := by
  classical
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | single u c =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | single v d =>
      rw [twist_single, twist_single, groupRingForm_single, groupRingForm_single]
      split_ifs with h
      · have e : v = u⁻¹ := eq_inv_of_mul_eq_one_right h
        subst e
        rw [sign_inv, mul_mul_mul_comm, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self,
          Units.val_one, Int.cast_one, mul_one]
      · rfl

/-- The sign-character twist of `ℂ[π]` as a morphism of crossed π-algebras. -/
def twistCrossedHom (χ : π →* ℤˣ) :
    CrossedGroupAlgebraCat.Hom
      (⟨MonoidAlgebra ℂ π, MonoidAlgebra.grade ℂ (A := ℂ) π, groupRingForm π,
        groupAlgebraAction ℂ ℂ π, isCrossedGroupAlgebra⟩ : CrossedGroupAlgebraCat π ℂ)
      ⟨MonoidAlgebra ℂ π, MonoidAlgebra.grade ℂ (A := ℂ) π, groupRingForm π,
        groupAlgebraAction ℂ ℂ π, isCrossedGroupAlgebra⟩ where
  hom := twist χ
  map_mem α x hx := by
    obtain ⟨c, rfl⟩ := exists_eq_single hx
    rw [twist_single]
    exact LinearMap.mem_range.2 ⟨_, rfl⟩
  map_form x y := twist_map_form χ x y
  map_action β x := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x x' hx hx' => simp only [map_add, hx, hx']
    | single u c =>
      rw [action_single, twist_single, twist_single, action_single, map_mul, map_mul,
        sign_inv, mul_comm (χ β), mul_assoc (χ u), Int.units_mul_self, mul_one]

/-- Twisting by a sign character commutes with `Σ k_u u ↦ Σ k̄_u u⁻¹`. -/
theorem twist_bar (χ : π →* ℤˣ) (x : MonoidAlgebra ℂ π) :
    twist χ (groupRingStar ℂ π x) = groupRingStar ℂ π (twist χ x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, hx, hx']
  | single u c =>
    rw [groupRingStar_single, twist_single, twist_single, groupRingStar_single, sign_inv,
      star_mul', star_intCast]

/-- Model: twisting `ℂ[D₃]` by the sign character, `Σ k_u u ↦ Σ sgn(u) k_u u`, is a
(non-identity) endomorphism of `ℂ[D₃]` in `HQ2(D₃)` (Turaev, HQFTs in dimension 2, §6.1–6.2). -/
def dihedral3Hom : HermitianCrossedGroupAlgebraCat.Hom dihedral3Obj dihedral3Obj where
  toHom := twistCrossedHom dihedral3Sign
  map_bar x := twist_bar dihedral3Sign x

/-- The sign twist of `ℂ[D₃]` is not the identity: it sends the reflection `s` to `-s`. -/
theorem dihedral3Hom_ne_id : dihedral3Hom.toHom.hom ≠ AlgHom.id ℂ _ := by
  intro h
  have e := congrArg (fun f : MonoidAlgebra ℂ (DihedralGroup 3) →ₐ[ℂ] _ =>
    (f (MonoidAlgebra.single (DihedralGroup.sr 0) 1)).coeff (DihedralGroup.sr 0)) h
  change (twist dihedral3Sign (MonoidAlgebra.single (DihedralGroup.sr 0) 1)).coeff _ = _ at e
  rw [twist_single] at e
  change (MonoidAlgebra.single (DihedralGroup.sr 0) ((1 : ℂ) * (((-1 : ℤˣ) : ℤ) : ℂ))).coeff
      (DihedralGroup.sr (0 : ZMod 3)) =
    (MonoidAlgebra.single (DihedralGroup.sr 0) (1 : ℂ)).coeff (DihedralGroup.sr 0) at e
  norm_num [MonoidAlgebra.coeff_single] at e

end QT.Witnesses.AlgebraicTopology.HQFT.CrossedAlgebra.Hermitian
