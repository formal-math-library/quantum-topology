import Canon.AlgebraicGeometry.DModule.CharacteristicVariety
import Canon.AlgebraicGeometry.DModule.CharacteristicVariety.Sanity

noncomputable section

open MvPolynomial DModule DModule.Sanity

namespace RT.Witnesses.AlgebraicGeometry.DModule.CharacteristicVariety

variable (k : Type) [Field k] [CharZero k]

/-- The evaluation `k[x, ξ] → k[x]` at the zero section, `x ↦ x`, `ξ ↦ 0`. -/
def zeroSectionRestrict : CotangentCoordRing k 1 →ₐ[k] MvPolynomial (Fin 1) k :=
  aeval (Sum.elim X 0)

/-- `gr_0 F = F^0 / 0 ≅ k[x]` for the filtration `F^j = O_X`. -/
def gradedZeroEquiv : (topFiltration k).gradedPiece 0 ≃+ MvPolynomial (Fin 1) k where
  toFun := QuotientAddGroup.lift _ (AddSubgroup.subtype _) fun m hm => by
    rw [AddSubgroup.mem_addSubgroupOf] at hm
    exact hm
  invFun a := QuotientAddGroup.mk ⟨a, AddSubgroup.mem_top a⟩
  left_inv x := by
    induction x using QuotientAddGroup.induction_on with
    | H m => rfl
  right_inv _ := rfl
  map_add' := map_add _

omit [CharZero k] in
/-- The graded pieces `gr_{l+1} F = O_X / O_X` vanish. -/
theorem gradedPiece_succ_subsingleton (l : ℕ) :
    Subsingleton ((topFiltration k).gradedPiece (l + 1)) := by
  refine ⟨fun x y => ?_⟩
  induction x using QuotientAddGroup.induction_on with
  | H m =>
    induction y using QuotientAddGroup.induction_on with
    | H m' =>
      rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
      exact AddSubgroup.mem_top _

/-- `gr F ≅ k[x]`, concentrated in degree `0`. -/
def associatedGradedEquiv : (topFiltration k).associatedGraded ≃+ MvPolynomial (Fin 1) k where
  toFun x := gradedZeroEquiv k (x 0)
  invFun a := DirectSum.of (fun l => (topFiltration k).gradedPiece l) 0
    ((gradedZeroEquiv k).symm a)
  left_inv x := by
    refine DirectSum.ext fun l => ?_
    rcases l with _ | l
    · simp [DirectSum.of_eq_same]
    · have := gradedPiece_succ_subsingleton k l
      exact Subsingleton.elim _ _
  right_inv a := by simp
  map_add' x y := by simp

/-- The action of `k[x, ξ]` on `gr F ≅ k[x]`: `f` acts by multiplication by `f(x, 0)`. -/
def symbolAct : CotangentCoordRing k 1 →+* AddMonoid.End (topFiltration k).associatedGraded where
  toFun f := (((associatedGradedEquiv k).symm : MvPolynomial (Fin 1) k →+ _).comp
    (AddMonoidHom.mulLeft (zeroSectionRestrict k f))).comp (associatedGradedEquiv k)
  map_one' := AddMonoidHom.ext fun x =>
    show (associatedGradedEquiv k).symm (zeroSectionRestrict k 1 * associatedGradedEquiv k x) =
      x by simp
  map_mul' f g := AddMonoidHom.ext fun x =>
    show (associatedGradedEquiv k).symm (zeroSectionRestrict k (f * g) *
        associatedGradedEquiv k x) =
      (associatedGradedEquiv k).symm (zeroSectionRestrict k f * associatedGradedEquiv k
        ((associatedGradedEquiv k).symm (zeroSectionRestrict k g * associatedGradedEquiv k x)))
      by simp [mul_assoc]
  map_zero' := AddMonoidHom.ext fun x =>
    show (associatedGradedEquiv k).symm (zeroSectionRestrict k 0 * associatedGradedEquiv k x) =
      0 by simp
  map_add' f g := AddMonoidHom.ext fun x =>
    show (associatedGradedEquiv k).symm (zeroSectionRestrict k (f + g) *
        associatedGradedEquiv k x) =
      (associatedGradedEquiv k).symm (zeroSectionRestrict k f * associatedGradedEquiv k x) +
        (associatedGradedEquiv k).symm (zeroSectionRestrict k g * associatedGradedEquiv k x)
      by simp [add_mul]

omit [CharZero k] in
/-- `f · x = f(x, 0) · x` under `gr F ≅ k[x]`. -/
theorem symbolAct_apply (f : CotangentCoordRing k 1) (x : (topFiltration k).associatedGraded) :
    symbolAct k f x =
      (associatedGradedEquiv k).symm (zeroSectionRestrict k f * associatedGradedEquiv k x) :=
  rfl

omit [CharZero k] in
/-- `gr F ≅ k[x]` on the degree-`0` summand. -/
theorem associatedGradedEquiv_of_zero (m : (topFiltration k).gradedPiece 0) :
    associatedGradedEquiv k (DirectSum.of (fun l => (topFiltration k).gradedPiece l) 0 m) =
      gradedZeroEquiv k m := by
  simp [associatedGradedEquiv, DirectSum.of_eq_same]

omit [CharZero k] in
/-- An operator of order `≤ 0` is multiplication by `P(1)`. -/
theorem apply_eq_mul_of_order_zero (P : Module.End k (MvPolynomial (Fin 1) k))
    (hP : P ∈ Algebra.diffOpOrderLT (AlgHom.id k (MvPolynomial (Fin 1) k)) (0 + 1))
    (m : MvPolynomial (Fin 1) k) : P m = m * P 1 := by
  have h := congrArg (fun Q => Q 1) ((Submodule.mem_bot _).1
    ((Algebra.mem_diffOpOrderLT_succ _ _ _).1 hP m))
  simpa [Algebra.diffOpCommutator, sub_eq_zero] using h

/-- The `gr D_X = k[x, ξ]`-module structure on `gr O_X` for the good filtration `F^j = O_X` of
`O_X` on `𝔸¹`: `gr O_X = k[x]` in degree `0`, `x` acting by `x` and `ξ = σ_1(∂)` by `0`, so that
`Supp(gr O_X)` is the zero section of `T*𝔸¹` (Bernstein, §8). -/
def symbolModule_affineLine : SymbolModule (topFiltration k) where
  act := symbolAct k
  act_symbol i P hP j m := by
    rcases j with _ | j
    · rcases i with _ | i
      · apply (associatedGradedEquiv k).injective
        induction m using QuotientAddGroup.induction_on with
        | H m =>
          have hσ : zeroSectionRestrict k (symbol k 1 0 P) =
              (P : Module.End k (MvPolynomial (Fin 1) k)) 1 := by
            rw [symbol_one]
            simp [zeroSectionRestrict, aeval_rename, aeval_X_left_apply]
          rw [symbolAct_apply, AddEquiv.apply_symm_apply, associatedGradedEquiv_of_zero, hσ]
          show (P : Module.End k (MvPolynomial (Fin 1) k)) 1 * (m : MvPolynomial (Fin 1) k) =
            P • (m : MvPolynomial (Fin 1) k)
          rw [Subalgebra.smul_def, Module.End.smul_def,
            apply_eq_mul_of_order_zero k _ hP (m : MvPolynomial (Fin 1) k), mul_comm]
      · have : Subsingleton ((topFiltration k).gradedPiece (i + 1 + 0)) :=
          gradedPiece_succ_subsingleton k i
        have hσ : zeroSectionRestrict k (symbol k 1 (i + 1) P) = 0 := by
          rw [symbol_one]
          simp [zeroSectionRestrict]
        rw [Subsingleton.elim (Algebra.DModuleFiltration.symbolAction _ P hP 0 m) 0, map_zero]
        rw [symbolAct_apply, hσ, zero_mul, map_zero]
    · have := gradedPiece_succ_subsingleton k j
      have : Subsingleton ((topFiltration k).gradedPiece (i + (j + 1))) :=
        gradedPiece_succ_subsingleton k (i + j)
      rw [Subsingleton.elim m 0]
      simp only [map_zero]

/-- The symbol module of `O_X` on `𝔸¹_ℚ` for `F^j = O_X`: `gr O_X = ℚ[x]`, `ξ` acting by `0`
(Bernstein, §8). -/
def symbolModule_affineLine_rat : SymbolModule (topFiltration ℚ) :=
  symbolModule_affineLine ℚ

end RT.Witnesses.AlgebraicGeometry.DModule.CharacteristicVariety
