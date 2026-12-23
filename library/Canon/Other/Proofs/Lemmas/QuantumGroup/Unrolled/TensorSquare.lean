import Canon.Other.Proofs.Category.AmbidextrousObject
import Canon.Other.Proofs.Lemmas.Category.Ribbon.PartialTrace
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.TypicalModules
import Canon.Other.Proofs.QuantumGroup.Unrolled.Ribbon

/-!
# The square of a module `V_α` with non-real parameter

In `V_α ⊗ V_α` a vector killed by `E` is fixed by its coordinates at `v₀ ⊗ v_j`, so there is at
most one such vector of each weight up to scalars. The endomorphisms of the square therefore
commute, and `V_α` is ambidextrous.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace Canon.UnrolledWeightModule

open UnrolledQuantumGroup

variable {r : ℕ} [r.AtLeastTwo] {α : ℂ}

omit [r.AtLeastTwo] in
lemma hwWeight_im (α : ℂ) (i : ℕ) : (hwWeight r α i).im = α.im := by simp [hwWeight]

lemma hwCoeff_ne_zero_of_im (hα : α.im ≠ 0) {i : ℕ} (h0 : 0 < i) (hi : i < r) :
    hwCoeff r α i ≠ 0 := by
  refine mul_ne_zero (div_ne_zero (qBracket_natCast_ne_zero h0 hi) qBracket_one_ne_zero)
    (div_ne_zero ?_ qBracket_one_ne_zero)
  rw [ne_eq, qBracket_eq_zero_iff (NeZero.ne r)]
  rintro ⟨n, hn⟩
  exact hα (by simpa using congrArg Complex.im hn)

variable (r α) in
/-- The square of `V_α`. -/
abbrev square : UnrolledWeightModule r := highestWeightModule r α ⊗ highestWeightModule r α

lemma highestWeightModule_K (v : Fin r → ℂ) :
    (highestWeightModule r α).obj.action K v =
      hwDiag r (fun i => qPow r (hwWeight r α i)) v :=
  LinearMap.congr_fun (lift_K _ _ _ _ _ (hw_rel r α)) v

variable (α) in
/-- The coordinates of a vector of `V_α ⊗ V_α` in the standard vectors. -/
def coord (i j : Fin r) : (square r α).obj →ₗ[ℂ] ℂ :=
  TensorProduct.lift ((LinearMap.mul ℂ ℂ).compl₁₂
    (LinearMap.proj i : (highestWeightModule r α).obj →ₗ[ℂ] ℂ)
    (LinearMap.proj j : (highestWeightModule r α).obj →ₗ[ℂ] ℂ))

lemma coord_tmul (i j : Fin r) (x y : (highestWeightModule r α).obj) :
    coord α i j (x ⊗ₜ[ℂ] y) = (x : Fin r → ℂ) i * (y : Fin r → ℂ) j := rfl

omit [r.AtLeastTwo] in
lemma eq_zero_of_coord_aux (t : (Fin r → ℂ) ⊗[ℂ] (Fin r → ℂ))
    (h : ∀ i j, TensorProduct.lift ((LinearMap.mul ℂ ℂ).compl₁₂
      (LinearMap.proj i : (Fin r → ℂ) →ₗ[ℂ] ℂ) (LinearMap.proj j : (Fin r → ℂ) →ₗ[ℂ] ℂ)) t = 0) :
    t = 0 := by
  let b := (Pi.basisFun ℂ (Fin r)).tensorProduct (Pi.basisFun ℂ (Fin r))
  have e : ∀ p : Fin r × Fin r, b.coord p =
      TensorProduct.lift ((LinearMap.mul ℂ ℂ).compl₁₂
        (LinearMap.proj p.1 : (Fin r → ℂ) →ₗ[ℂ] ℂ) (LinearMap.proj p.2 : (Fin r → ℂ) →ₗ[ℂ] ℂ)) :=
            fun p =>
    TensorProduct.ext' fun x y => by
      obtain ⟨i, j⟩ := p
      rw [Module.Basis.coord_apply, Module.Basis.tensorProduct_repr_tmul_apply]
      exact mul_comm (y j) (x i)
  refine b.repr.injective (Finsupp.ext fun p => ?_)
  rw [map_zero, Finsupp.zero_apply]
  exact (LinearMap.congr_fun (e p) t).trans (h p.1 p.2)

lemma eq_zero_of_coord {t : (square r α).obj} (h : ∀ i j, coord α i j t = 0) : t = 0 :=
  eq_zero_of_coord_aux (r := r) t h

lemma square_E_tmul (x y : (highestWeightModule r α).obj) :
    (square r α).obj.action E (x ⊗ₜ[ℂ] y) =
      (x ⊗ₜ[ℂ] (highestWeightModule r α).obj.action E y +
        (highestWeightModule r α).obj.action E x ⊗ₜ[ℂ]
          (highestWeightModule r α).obj.action K y) := by
  show FinDimModule.tensorAction _ _ E (x ⊗ₜ[ℂ] y) = _
  simp only [FinDimModule.tensorAction, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, comul_E,
    map_add, Algebra.TensorProduct.map_tmul, Module.endTensorEndAlgHom_apply, map_one,
    LinearMap.add_apply, TensorProduct.AlgebraTensorModule.map_tmul, Module.End.one_apply]

lemma square_H_tmul (x y : (highestWeightModule r α).obj) :
    (square r α).obj.action H (x ⊗ₜ[ℂ] y) =
      ((highestWeightModule r α).obj.action H x ⊗ₜ[ℂ] y +
        x ⊗ₜ[ℂ] (highestWeightModule r α).obj.action H y) := by
  show FinDimModule.tensorAction _ _ H (x ⊗ₜ[ℂ] y) = _
  simp only [FinDimModule.tensorAction, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, comul_H,
    map_add, Algebra.TensorProduct.map_tmul, Module.endTensorEndAlgHom_apply, map_one,
    LinearMap.add_apply, TensorProduct.AlgebraTensorModule.map_tmul, Module.End.one_apply]

omit [r.AtLeastTwo] in
lemma coord_E_aux (i : ℕ) (hi : i + 1 < r) (j : Fin r) (x y : Fin r → ℂ) :
    x ⟨i, by omega⟩ * hwE r α y j +
        hwE r α x ⟨i, by omega⟩ * hwDiag r (fun k => qPow r (hwWeight r α k)) y j =
      (if h : (j : ℕ) + 1 < r then hwCoeff r α (j + 1) * (x ⟨i, by omega⟩ * y ⟨j + 1, h⟩)
        else 0) +
        hwCoeff r α (i + 1) * qPow r (hwWeight r α j) * (x ⟨i + 1, hi⟩ * y j) := by
  rw [hwE_apply _ _ i hi, hwDiag_apply]
  split_ifs with h
  · rw [hwE_apply _ _ j h]; ring
  · rw [hwE_apply_last _ _ j (by omega)]; ring

/-- The coordinates of `E t` in one row determine the next row. -/
lemma coord_E (i : ℕ) (hi : i + 1 < r) (j : Fin r) (t : (square r α).obj) :
    coord α ⟨i, by omega⟩ j ((square r α).obj.action E t) =
      (if h : (j : ℕ) + 1 < r then
          hwCoeff r α (j + 1) * coord α ⟨i, by omega⟩ ⟨j + 1, h⟩ t else 0) +
        hwCoeff r α (i + 1) * qPow r (hwWeight r α j) * coord α ⟨i + 1, hi⟩ j t := by
  refine TensorProduct.induction_on (motive := fun u : (square r α).obj =>
    coord α ⟨i, by omega⟩ j ((square r α).obj.action E u) =
      (if h : (j : ℕ) + 1 < r then
          hwCoeff r α (j + 1) * coord α ⟨i, by omega⟩ ⟨j + 1, h⟩ u else 0) +
        hwCoeff r α (i + 1) * qPow r (hwWeight r α j) * coord α ⟨i + 1, hi⟩ j u) t ?_ ?_ ?_
  · split_ifs <;> simp only [map_zero, mul_zero, add_zero]
  · intro x y
    refine (congrArg (coord α _ j) (square_E_tmul x y)).trans ((map_add _ _ _).trans ?_)
    rw [coord_tmul, coord_tmul, congrFun (highestWeightModule_E y) j,
      congrFun (highestWeightModule_E x) _, congrFun (highestWeightModule_K y) j]
    exact coord_E_aux i hi j x y
  · intro a b ha hb
    refine ((congrArg (coord α _ j) (map_add _ a b)).trans (map_add _ _ _)).trans ?_
    rw [ha, hb]
    split_ifs <;> simp only [map_add] <;> ring

lemma coord_H (i j : Fin r) (t : (square r α).obj) :
    coord α i j ((square r α).obj.action H t) =
      (hwWeight r α i + hwWeight r α j) * coord α i j t := by
  refine TensorProduct.induction_on (motive := fun u : (square r α).obj =>
    coord α i j ((square r α).obj.action H u) =
      (hwWeight r α i + hwWeight r α j) * coord α i j u) t ?_ ?_ ?_
  · simp only [map_zero, mul_zero]
  · intro x y
    refine (congrArg (coord α i j) (square_H_tmul x y)).trans ((map_add _ _ _).trans ?_)
    rw [coord_tmul, coord_tmul, coord_tmul, congrFun (highestWeightModule_H x) i,
      congrFun (highestWeightModule_H y) j]
    exact (congrArg₂ (fun a b => a * (y : Fin r → ℂ) j + (x : Fin r → ℂ) i * b)
      (hwDiag_apply _ (x : Fin r → ℂ) i) (hwDiag_apply _ (y : Fin r → ℂ) j)).trans (by ring)
  · intro a b ha hb
    exact ((congrArg (coord α i j) (map_add _ a b)).trans (map_add _ _ _)).trans
      (by rw [ha, hb, map_add, mul_add])

/-- A vector killed by `E` whose first row of coordinates vanishes is zero. -/
lemma eq_zero_of_firstRow (hα : α.im ≠ 0)
    {t : (square r α).obj}
    (hE : (square r α).obj.action E t = 0)
    (h : ∀ j, coord α ⟨0, NeZero.pos r⟩ j t = 0) : t = 0 := by
  have rows : ∀ i (hi : i < r) j, coord α ⟨i, hi⟩ j t = 0 := by
    intro i
    induction i with
    | zero => exact fun _ => h
    | succ i ih =>
      intro hi j
      have e := coord_E i hi j t
      rw [hE, map_zero] at e
      simp only [ih (by omega), mul_zero, dite_eq_ite, ite_self, zero_add] at e
      exact (mul_eq_zero.1 e.symm).resolve_left
        (mul_ne_zero (hwCoeff_ne_zero_of_im hα i.succ_pos hi) (qPow_ne_zero _ _))
  exact eq_zero_of_coord fun i j => rows i i.isLt j

/-- Two vectors of one weight killed by `E` are proportional. -/
lemma exists_smul_of_highest (hα : α.im ≠ 0) {l : ℂ}
    {s t : (square r α).obj}
    (hs : s ∈ weightSpace (square r α).obj l)
    (hsE : (square r α).obj.action E s = 0) (hs0 : s ≠ 0)
    (ht : t ∈ weightSpace (square r α).obj l)
    (htE : (square r α).obj.action E t = 0) :
    ∃ x : ℂ, t = x • s := by
  set o : Fin r := ⟨0, NeZero.pos r⟩
  obtain ⟨j, hj⟩ : ∃ j, coord α o j s ≠ 0 := by
    by_contra! h; exact hs0 (eq_zero_of_firstRow hα hsE h)
  refine ⟨coord α o j t / coord α o j s, sub_eq_zero.1 (eq_zero_of_firstRow hα ?_ fun i => ?_)⟩
  · rw [map_sub, map_smul, htE, hsE, smul_zero, sub_zero]
  · rw [map_sub, map_smul, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; rw [div_mul_cancel₀ _ hj, sub_self]
    · have row : ∀ u ∈ weightSpace (square r α).obj l,
          ∀ k : Fin r, (hwWeight r α o + hwWeight r α k) * coord α o k u = l * coord α o k u := by
        intro u hu k
        rw [← coord_H, mem_weightSpace.1 hu, map_smul, smul_eq_mul]
      have hl : l = hwWeight r α o + hwWeight r α j := (mul_right_cancel₀ hj (row s hs j)).symm
      have hz : ∀ u ∈ weightSpace (square r α).obj l,
          coord α o i u = 0 := fun u hu => by
        have e := row u hu i
        rw [hl] at e
        exact (mul_eq_mul_right_iff.1 e).resolve_left fun e' =>
          hij (hwWeight_injective α (add_left_cancel e'))
      rw [hz t ht, hz s hs, mul_zero, sub_zero]

lemma noIntegralWeight_square (hα : α.im ≠ 0) :
    NoIntegralWeight (square r α).obj := by
  intro n
  refine (Submodule.eq_bot_iff _).2 fun t ht => eq_zero_of_coord fun i j => ?_
  have e := coord_H i j t
  rw [mem_weightSpace.1 ht, map_smul, smul_eq_mul] at e
  refine (mul_eq_mul_right_iff.1 e).resolve_left fun e' => hα ?_
  have h := congrArg Complex.im e'
  simp only [Complex.intCast_im, Complex.add_im, hwWeight_im] at h
  linarith

/-- The endomorphisms of `V_α ⊗ V_α` commute when `α` is not real. -/
theorem comp_comm_square (hα : α.im ≠ 0)
    (f g : square r α ⟶ square r α) : f ≫ g = g ≫ f := by
  refine ObjectProperty.hom_ext _ (FinDimModule.hom_ext (FGModuleCat.hom_ext ?_))
  refine ext_highest (square r α).property (noIntegralWeight_square hα) fun l h hh hE j _ => ?_
  show linearMap g (linearMap f ((square r α).obj.action (F ^ j) h)) =
    linearMap f (linearMap g ((square r α).obj.action (F ^ j) h))
  rw [linearMap_comm f, linearMap_comm g, linearMap_comm g, linearMap_comm f]
  refine congrArg _ ?_
  by_cases h0 : h = 0
  · simp [h0]
  have key : ∀ φ : square r α ⟶ square r α, ∃ x : ℂ, linearMap φ h = x • h := fun φ =>
    exists_smul_of_highest hα hh hE h0
      (mem_weightSpace.2 (by rw [← linearMap_comm φ, mem_weightSpace.1 hh, map_smul]))
      (by rw [← linearMap_comm φ, hE, map_zero])
  obtain ⟨x, hx⟩ := key f
  obtain ⟨y, hy⟩ := key g
  rw [hx, hy, map_smul, map_smul, hx, hy, smul_smul, smul_smul, mul_comm]

/-- `V_α` is ambidextrous when `α` is not real. -/
theorem isAmbidextrous_highestWeightModule (hα : α.im ≠ 0) :
    IsAmbidextrous ℂ (highestWeightModule r α) where
  hasScalarEnd := hasScalarEnd_highestWeightModule α
  partialTrace_eq f := by
    rw [leftPartialTrace_eq_rightPartialTrace, comp_comm_square hα f, Iso.inv_hom_id_assoc]

end Canon.UnrolledWeightModule
