import Canon.RepresentationTheory.Modular.GradedForm.SForm
import Mathlib.Algebra.MonoidAlgebra.Grading
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.PowerSeries.Basic

open CategoryTheory DirectSum Polynomial LaurentPolynomial
open scoped TensorProduct

namespace RT.Witnesses.RepresentationTheory.Modular.GradedForm.SForm

/-- The scalar ring `A = ℚ[X]`. -/
local notation "S" => ℚ[X]
/-- The localisation `A^∅ = ℚ[T,T⁻¹]`. -/
local notation "L" => ℚ[T;T⁻¹]

/-- The grading of `ℚ[X]` with `X` in degree `2`: degree `2n` (`n ≥ 0`) is `ℚ · Xⁿ`, odd and
negative degrees are `0`. -/
noncomputable def xGrading (n : ℤ) : Submodule ℚ S :=
  if 0 ≤ n ∧ Even n then ℚ ∙ (X : S) ^ (n / 2).toNat else ⊥

/-- The degree map `n ↦ 2n` (`T^n` has degree `2n`, as `deg X = 2`). -/
def deg : ℤ →+ ℤ := AddMonoidHom.mulLeft 2

/-- The grading of `ℚ[T,T⁻¹]`: degree `i` is spanned by the `T^n` with `2n = i`. -/
noncomputable def lGrading (i : ℤ) : AddSubgroup L :=
  (AddMonoidAlgebra.gradeBy ℚ deg i).toAddSubgroup

/-- The grading of `ℚ[T,T⁻¹]` is a direct sum decomposition. -/
noncomputable instance lDecomposition : Decomposition lGrading :=
  IsInternal.chooseDecomposition _ (AddMonoidAlgebra.gradeBy.isInternal deg)

theorem coeff_decompose (x : L) (i m : ℤ) :
    ((decompose lGrading x i : L)).coeff m = if 2 * m = i then x.coeff m else 0 := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [decompose_add, DirectSum.add_apply, AddSubgroup.coe_add, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, hx, hy, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    split_ifs <;> simp
  | single k r =>
    have hk : AddMonoidAlgebra.single k r ∈ lGrading (2 * k) :=
      AddMonoidAlgebra.single_mem_gradeBy _ _ _
    by_cases hi : 2 * k = i
    · rw [← hi, decompose_of_mem_same _ hk, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs <;> first | rfl | omega
    · rw [decompose_of_mem_ne _ hk hi, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs <;> first | rfl | omega

theorem coeff_smul (p : S) {x : L} (hx : ∀ n < 0, x.coeff n = 0) :
    (∀ n < 0, (p • x).coeff n = 0) ∧ (p • x).coeff 0 = p.coeff 0 * x.coeff 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    refine ⟨fun n hn => ?_, ?_⟩
    · rw [add_smul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp.1 n hn, hq.1 n hn,
        add_zero]
    · rw [add_smul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp.2, hq.2,
        Polynomial.coeff_add, add_mul]
  | monomial k a =>
    have e : ∀ y : L, (Polynomial.monomial k a) • y = AddMonoidAlgebra.single (k : ℤ) a * y :=
      fun y => by
        show toLaurent _ * y = _
        rw [Polynomial.toLaurent_C_mul_T, single_eq_C_mul_T]
    refine ⟨fun n hn => ?_, ?_⟩
    · rw [e, AddMonoidAlgebra.coeff_single_mul_apply, hx _ (by omega), mul_zero]
    · rw [e, AddMonoidAlgebra.coeff_single_mul_apply, Polynomial.coeff_monomial]
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · rw [if_neg (by omega), hx _ (by omega), mul_zero, zero_mul]

/-- The lattice `{(a, b) ∈ ℚ[X]² : a ≡ b mod X}` (`cong`) resp. `ℚ[X]²` inside `ℚ[T,T⁻¹]²`. -/
def pairSub (cong : Bool) : Submodule S (L × L) where
  carrier := {v | (∀ n < 0, v.1.coeff n = 0) ∧ (∀ n < 0, v.2.coeff n = 0) ∧
    (cong = true → v.1.coeff 0 = v.2.coeff 0)}
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  add_mem' {v w} hv hw := ⟨fun n hn => by simp [AddMonoidAlgebra.coeff_add, hv.1 n hn, hw.1 n hn],
    fun n hn => by simp [AddMonoidAlgebra.coeff_add, hv.2.1 n hn, hw.2.1 n hn],
    fun hc => by simp [AddMonoidAlgebra.coeff_add, hv.2.2 hc, hw.2.2 hc]⟩
  smul_mem' p v hv := by
    obtain ⟨h1, h2⟩ := coeff_smul p hv.1
    obtain ⟨h3, h4⟩ := coeff_smul p hv.2.1
    exact ⟨h1, h3, fun hc => by simp only [Prod.smul_fst, Prod.smul_snd, h2, h4, hv.2.2 hc]⟩

/-- The ungraded `A₁` object of `K(Ω,ℚ[X])`: `M(λ) = ℚ[T,T⁻¹]`, `M(λ,β) = pairSub cong`. -/
noncomputable def pairObj (cong : Bool) :
    CombinatorialObject.{0} S (fun _ : Unit => (X : S)) (fun _ : Unit => (not : Bool → Bool)) where
  obj _ := L
  bijective_smul _ _ := Function.bijective_iff_has_inverse.2 ⟨fun y => T (-1) * y,
    fun y => by
      show T (-1) * (toLaurent X * y) = y
      rw [toLaurent_X, ← mul_assoc, ← T_add]; simp,
    fun y => by
      show toLaurent X * (T (-1) * y) = y
      rw [toLaurent_X, ← mul_assoc, ← T_add]; simp⟩
  sub _ _ := pairSub cong
  map_smul_sub _ _ _ hγ := absurd (Subsingleton.elim _ _) hγ
  sub_le_ker_snd l _ hl := absurd hl (Bool.not_ne_self l)

/-- Witness: the `A₁` object `Z` of `K(Ω,ℚ[X])` (AJS §§14.5, 15.2): `M(λ) = ℚ[T,T⁻¹]` for both
weights of `Ω = {λ, s·λ}`, `M(λ,β) = {(a, b) ∈ ℚ[X]² : a ≡ b mod X}`, `h_β = X`. -/
noncomputable def zObj :
    CombinatorialObject.{0} S (fun _ : Unit => (X : S)) (fun _ : Unit => (not : Bool → Bool)) :=
  pairObj true

/-- Witness: the inclusion `Z → P` of `K(Ω,ℚ[X])` (identity on each `M(λ)`), from the `A₁` object
`Z` into the split object `P` with `P(λ,β) = ℚ[X]²`. -/
noncomputable def zObjHom : CombinatorialObject.Hom (pairObj true) (pairObj false) where
  app _ := LinearMap.id
  map_sub _ _ _ hx := ⟨hx.1, hx.2.1, fun h => absurd h Bool.false_ne_true⟩

theorem smul_mem_lGrading {i j : ℤ} {a : S} (ha : a ∈ xGrading j) {x : L}
    (hx : x ∈ lGrading i) : a • x ∈ lGrading (j + i) := by
  unfold xGrading at ha
  split_ifs at ha with hj
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
    obtain ⟨r, rfl⟩ := hj.2
    have e : (c • (X : S) ^ ((r + r) / 2).toNat) • x =
        AddMonoidAlgebra.single (((r + r) / 2).toNat : ℤ) c * x := by
      show toLaurent _ * x = _
      rw [Polynomial.smul_eq_C_mul, Polynomial.C_mul_X_pow_eq_monomial,
        Polynomial.toLaurent_C_mul_T, single_eq_C_mul_T]
    rw [e]
    have hs : AddMonoidAlgebra.single (((r + r) / 2).toNat : ℤ) c ∈
        AddMonoidAlgebra.gradeBy ℚ deg (r + r) := by
      have hd : r + r = deg (((r + r) / 2).toNat : ℤ) := by
        simp only [deg, AddMonoidHom.coe_mulLeft]; omega
      have := AddMonoidAlgebra.single_mem_gradeBy (R := ℚ) deg (((r + r) / 2).toNat : ℤ) c
      rwa [← hd] at this
    exact (SetLike.GradedMul.mul_mem hs hx : _ ∈ AddMonoidAlgebra.gradeBy ℚ deg (r + r + i))
  · rw [(Submodule.mem_bot ℚ).1 ha, zero_smul]; exact zero_mem _

/-- The graded `A₁` object of `K̃(Ω,ℚ[X])` on `pairObj cong`. -/
noncomputable def pairGraded (cong : Bool) :
    GradedCombinatorialObject.{0} xGrading (fun _ : Unit => (X : S))
      (fun _ : Unit => (not : Bool → Bool)) where
  toCombinatorialObject := pairObj cong
  grading _ := lGrading
  decomposition _ := lDecomposition
  gradedSMul _ := ⟨fun _ _ _ _ ha hx => smul_mem_lGrading ha hx⟩
  homogeneous_sub _ _ x hx i := ⟨fun n hn => by
      erw [coeff_decompose]; split_ifs <;> simp [hx.1 n hn],
    fun n hn => by erw [coeff_decompose]; split_ifs <;> simp [hx.2.1 n hn],
    fun hc => by erw [coeff_decompose, coeff_decompose, hx.2.2 hc]⟩

/-- Witness: the graded `A₁` object `Z̃` of `K̃(Ω,ℚ[X])` (AJS §15.2), `ℚ[X]` graded with `X` in
degree `2`: `Z̃(λ) = ℚ[T,T⁻¹]` with `T^n` in degree `2n`, `Z̃(λ,β) = {(a, b) : a ≡ b mod X}`. -/
noncomputable def zGraded :
    GradedCombinatorialObject.{0} xGrading (fun _ : Unit => (X : S))
      (fun _ : Unit => (not : Bool → Bool)) :=
  pairGraded true

/-- Witness: the graded inclusion `Z̃ → P̃` of `K̃(Ω,ℚ[X])` (AJS §15.2), degree-preserving. -/
noncomputable def zGradedHom :
    GradedCombinatorialObject.Hom (pairGraded true) (pairGraded false) where
  toHom := zObjHom
  map_grading _ _ _ hx := hx

/-- `A(k)` for `k = ℚ`: the completion `ℚ⟦X⟧` of `S_k = ℚ[X]` at `(X)`. -/
local notation "Ak" => PowerSeries ℚ

/-- Witness: the `ℚ[X]`-form `(Z, id)` of `Z_{ℚ⟦X⟧}` in `K(Ω,ℚ⟦X⟧)` (AJS §15.5). -/
noncomputable def zForm :
    CombinatorialObject.Form Ak (fun _ : Unit => (X : S)) (zObj.baseChange Ak) :=
  ⟨zObj, Iso.refl _⟩

/-- Witness: the graded `ℚ[X]`-form `(Z̃, id)` of `Z_{ℚ⟦X⟧}` (AJS §15.5). -/
noncomputable def zGradedForm :
    CombinatorialObject.GradedForm Ak xGrading (zObj.baseChange Ak) :=
  ⟨zGraded, Iso.refl _⟩

/-- The families `V_Ω M_i` allowed in §15.9: `M_{ℚ⟦X⟧}(λ)/M_i(λ)` flat over `ℚ⟦X⟧`. -/
def flatAdm : Set (∀ l, Submodule Ak ((zObj.baseChange Ak).obj l)) :=
  {N | ∀ l, Module.Flat Ak ((zObj.baseChange Ak).obj l ⧸ N l)}

/-- The terms `0 ⊂ Z̃_1 ⊂ Z̃`, `Z̃_1` the family `(0 at λ, everything at s·λ)`. -/
noncomputable def filtTerm (i : Fin 3) (l : Bool) : Submodule S (zGradedForm.obj.obj l) :=
  if i.val ≤ (if l then 0 else 1) then ⊥ else ⊤

theorem filtTerm_cases (i : Fin 3) (l : Bool) : filtTerm i l = ⊥ ∨ filtTerm i l = ⊤ := by
  unfold filtTerm; split_ifs <;> simp

/-- Witness: the permissible filtration `0 ⊂ Z̃_1 ⊂ Z̃` of the graded form `Z̃` (AJS §15.9), with
`Z̃_1(s·λ) = Z̃(s·λ)`, `Z̃_1(λ) = 0`. -/
noncomputable def zFiltration :
    CombinatorialObject.GradedForm.PermissibleFiltration zGradedForm flatAdm 2 where
  term := filtTerm
  mono i j hij l := by
    unfold filtTerm
    have : i.val ≤ j.val := hij
    split_ifs <;> first | exact le_rfl | exact bot_le | exact le_top | omega
  term_zero := funext fun l => by unfold filtTerm; cases l <;> simp
  term_last := funext fun l => by unfold filtTerm; cases l <;> simp [Fin.last]
  map_smul_term i l γ := by
    rcases filtTerm_cases i l with h | h <;> rw [h]
    · exact Submodule.map_bot _
    · rw [Submodule.map_top]
      exact LinearMap.range_eq_top.2 ((zGradedForm.obj.bijective_smul l γ).2)
  isHomogeneous i l n x hx := by
    rcases filtTerm_cases i l with h | h <;> rw [h] at hx ⊢
    · rw [(Submodule.mem_bot S).1 hx, decompose_zero]; exact zero_mem _
    · exact Submodule.mem_top
  mem_adm i l := by
    show Module.Flat Ak (_ ⧸ ((filtTerm i l).baseChange Ak).map LinearMap.id)
    rw [Submodule.map_id]
    have : Module.Flat S (zGradedForm.obj.obj l) :=
      IsLocalization.flat (R := S) L (Submonoid.powers (X : S))
    rcases filtTerm_cases i l with h | h <;> rw [h]
    · rw [Submodule.baseChange_bot]
      exact Module.Flat.of_linearEquiv (Submodule.quotEquivOfEqBot _ rfl)
    · rw [Submodule.baseChange_top]
      have : Subsingleton (Ak ⊗[S] zGradedForm.obj.obj l ⧸
          (⊤ : Submodule Ak (Ak ⊗[S] zGradedForm.obj.obj l))) :=
        Submodule.Quotient.subsingleton_iff.2 rfl
      infer_instance

end RT.Witnesses.RepresentationTheory.Modular.GradedForm.SForm
