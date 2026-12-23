import Canon.Other.Proofs.Manifold.FirstHomology
import Canon.Other.Proofs.Skein.LoopClass

/-!
# The elements represented by a closed curve

They form one conjugacy class, and the curve run backwards represents their inverses.
-/

open CategoryTheory
open scoped unitInterval

namespace Canon.LoopRepresents

variable {X : Type*} [TopologicalSpace X] {x₀ : X} {γ : ℝ → X} {g g' : FundamentalGroup X x₀}

/-- Two elements represented by one curve are conjugate. -/
theorem isConj (h : LoopRepresents γ g) (h' : LoopRepresents γ g') : IsConj g g' := by
  obtain ⟨ℓ, p, hℓ, rfl⟩ := h
  obtain ⟨ℓ', q, hℓ', rfl⟩ := h'
  obtain rfl : ℓ = ℓ' := Path.ext (funext fun t => (hℓ t).trans (hℓ' t).symm)
  refine isConj_iff.mpr ⟨FundamentalGroup.fromPath (.mk (p.trans q.symm)), ?_⟩
  simp only [FundamentalGroup.mul_def, FundamentalGroup.inv_def,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
  set P : FundamentalGroupoid.mk x₀ ⟶ FundamentalGroupoid.mk (γ 0) :=
    Path.Homotopic.Quotient.mk p
  set Q : FundamentalGroupoid.mk x₀ ⟶ FundamentalGroupoid.mk (γ 0) :=
    Path.Homotopic.Quotient.mk q
  set L : FundamentalGroupoid.mk (γ 0) ⟶ FundamentalGroupoid.mk (γ 0) :=
    Path.Homotopic.Quotient.mk ℓ
  show Groupoid.inv (P ≫ Groupoid.inv Q) ≫ ((P ≫ L) ≫ Groupoid.inv P) ≫ (P ≫ Groupoid.inv Q) =
    (Q ≫ L) ≫ Groupoid.inv Q
  simp [Groupoid.inv_eq_inv, IsIso.inv_comp]

/-- A conjugate of a represented element is represented. -/
theorem of_isConj (h : LoopRepresents γ g) (hg : IsConj g g') : LoopRepresents γ g' := by
  obtain ⟨ℓ, p, hℓ, rfl⟩ := h
  obtain ⟨c, rfl⟩ := isConj_iff.mp hg
  obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective c
  refine ⟨ℓ, q.symm.trans p, hℓ, ?_⟩
  simp only [FundamentalGroup.mul_def, FundamentalGroup.inv_def,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
  set P : FundamentalGroupoid.mk x₀ ⟶ FundamentalGroupoid.mk (γ 0) :=
    Path.Homotopic.Quotient.mk p
  set Q : FundamentalGroupoid.mk x₀ ⟶ FundamentalGroupoid.mk x₀ :=
    Path.Homotopic.Quotient.mk q
  set L : FundamentalGroupoid.mk (γ 0) ⟶ FundamentalGroupoid.mk (γ 0) :=
    Path.Homotopic.Quotient.mk ℓ
  show Groupoid.inv Q ≫ ((P ≫ L) ≫ Groupoid.inv P) ≫ Q =
    ((Groupoid.inv Q ≫ P) ≫ L) ≫ Groupoid.inv (Groupoid.inv Q ≫ P)
  simp [Groupoid.inv_eq_inv, IsIso.inv_comp]

/-- The curve run backwards represents the inverse. -/
theorem reverse (h : LoopRepresents γ g) (hp : Function.Periodic γ 1) :
    LoopRepresents (fun t => γ (-t)) g⁻¹ := by
  obtain ⟨ℓ, p, hℓ, rfl⟩ := h
  have e : γ (-0) = γ 0 := by simp
  refine ⟨ℓ.symm.cast e e, p.cast rfl e, fun t => ?_, ?_⟩
  · have := hp (-(t : ℝ))
    simp only [Path.cast_coe, Path.symm_apply, Function.comp, hℓ, unitInterval.coe_symm_eq]
    rw [← this]
    ring_nf
  · have hh : (((p.cast rfl e).trans (ℓ.symm.cast e e)).trans (p.cast rfl e).symm) =
        ((p.trans ℓ.symm).trans p.symm) := by
      ext t
      simp only [Path.trans_apply, Path.cast_coe, Path.symm_apply, Function.comp]
    rw [hh]
    simp only [FundamentalGroup.inv_def, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm]
    set P : FundamentalGroupoid.mk x₀ ⟶ FundamentalGroupoid.mk (γ 0) :=
      Path.Homotopic.Quotient.mk p
    set L : FundamentalGroupoid.mk (γ 0) ⟶ FundamentalGroupoid.mk (γ 0) :=
      Path.Homotopic.Quotient.mk ℓ
    show Groupoid.inv ((P ≫ L) ≫ Groupoid.inv P) =
      (P ≫ Groupoid.inv L) ≫ Groupoid.inv P
    simp [Groupoid.inv_eq_inv, IsIso.inv_comp]

/-- The curve that runs once round a closed curve on the circle represents its class. -/
theorem of_curveClass {X : Type*} [TopologicalSpace X] (γ : C(Circle, X)) :
    LoopRepresents (fun t : ℝ => γ (Circle.exp (2 * Real.pi * t))) (curveClass γ) := by
  have e : γ (Circle.exp (2 * Real.pi * 0)) = γ 1 := by simp
  refine ⟨(circlePath.map γ.continuous).cast e e, (Path.refl (γ 1)).cast rfl e, fun t => rfl, ?_⟩
  set m := circlePath.map γ.continuous
  have hh : ((((Path.refl (γ 1)).cast rfl e).trans (m.cast e e)).trans
      ((Path.refl (γ 1)).cast rfl e).symm) =
        ((Path.refl (γ 1)).trans m).trans (Path.refl (γ 1)) := by
    ext t
    simp only [Path.trans_apply, Path.cast_coe, Path.symm_apply, Function.comp]
    split_ifs <;> rfl
  rw [hh]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_refl,
    Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_refl]
  rfl

/-- A continuous map carries the represented elements to represented ones. -/
theorem mapOfEq {Y : Type*} [TopologicalSpace Y] {y₀ : Y} (h : LoopRepresents γ g) (f : C(X, Y))
    (hy : f x₀ = y₀) : LoopRepresents (f ∘ γ) (FundamentalGroup.mapOfEq f hy g) := by
  obtain ⟨ℓ, p, hℓ, rfl⟩ := h
  subst hy
  refine ⟨ℓ.map f.continuous, p.map f.continuous, fun t => congrArg f (hℓ t), ?_⟩
  rw [FundamentalGroup.mapOfEq_apply]
  show (Path.Homotopic.Quotient.map (.mk _) f).cast _ _ = _
  rw [← Path.Homotopic.Quotient.mk_map]
  simp only [Path.map_trans, Path.map_symm]
  rfl

/-- Transport along a path keeps the elements that a free loop represents. -/
theorem mulEquivOfPath {y : X} (h : LoopRepresents γ g) (c : Path x₀ y) :
    LoopRepresents γ (FundamentalGroup.fundamentalGroupMulEquivOfPath c g) := by
  obtain ⟨ℓ, p, hℓ, rfl⟩ := h
  refine ⟨ℓ, c.symm.trans p, hℓ, ?_⟩
  show FundamentalGroup.fromPath (.mk (c.symm.trans (((p.trans ℓ).trans p.symm).trans c))) = _
  refine congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.2 ?_)
  rw [Path.trans_symm, Path.symm_symm]
  exact ((Path.Homotopic.refl _).hcomp (Path.Homotopic.trans_assoc _ _ _)).trans
    (((Path.Homotopic.trans_assoc _ _ _).symm).trans
      (((Path.Homotopic.trans_assoc _ _ _).symm).hcomp (Path.Homotopic.refl _)))

end Canon.LoopRepresents
