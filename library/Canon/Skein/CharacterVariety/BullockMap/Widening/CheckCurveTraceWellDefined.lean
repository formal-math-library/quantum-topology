import Canon.Skein.CharacterVariety.BullockMap


noncomputable section

open scoped MatrixGroups

namespace CurveTraceWellDefined

open Skein

section Group

variable {π : Type*} [Group π] (G : Subgroup SL(2, ℂ))

theorem negTraceCharacter_conj (a t : π) :
    negTraceCharacter π G (a * t * a⁻¹) = negTraceCharacter π G t := by
  funext x
  refine Quotient.inductionOn x fun ρ => ?_
  have key (g y : SL(2, ℂ)) : ((g * y * g⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ).trace =
      (y : Matrix (Fin 2) (Fin 2) ℂ).trace := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm,
      ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel_left]
  simp only [negTraceCharacter, Quotient.lift_mk]
  rw [map_mul, map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, key]

theorem negTraceCharacter_inv (t : π) :
    negTraceCharacter π G t⁻¹ = negTraceCharacter π G t := by
  funext x
  refine Quotient.inductionOn x fun ρ => ?_
  simp [negTraceCharacter, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two,
    Matrix.trace_fin_two, add_comm]

end Group

variable {X : Type} [TopologicalSpace X] [PathConnectedSpace X] (G : Subgroup SL(2, ℂ))

omit [PathConnectedSpace X] in
theorem conjugatedLoop_class_eq {x y : X} (ℓ : Path y y) (p q : Path x y) :
    FundamentalGroup.Concat.mk ((p.trans ℓ).trans p.symm) =
      FundamentalGroup.Concat.mk (p.trans q.symm) *
        FundamentalGroup.Concat.mk ((q.trans ℓ).trans q.symm) *
          (FundamentalGroup.Concat.mk (p.trans q.symm))⁻¹ := by
  have cancel : ∀ {a b c : X} (Q : Path.Homotopic.Quotient a b)
      (R : Path.Homotopic.Quotient b c), Q.symm.trans (Q.trans R) = R := fun Q R => by
    rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans]
  rw [FundamentalGroup.Concat.mk_mul_mk, FundamentalGroup.Concat.inv_mk,
    FundamentalGroup.Concat.mk_mul_mk]
  unfold FundamentalGroup.Concat.mk
  congr 2
  simp only [Path.trans_symm, Path.symm_symm, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc, cancel]

theorem negTraceCharacter_freeLoopClass_eq (γ : C(Circle, X))
    (p : Path (PathConnectedSpace.nonempty (X := X)).some (γ 1)) :
    negTraceCharacter (PathConnectedSpace.FundamentalGroup X) G (freeLoopClass γ) =
      negTraceCharacter (PathConnectedSpace.FundamentalGroup X) G
        (FundamentalGroup.Concat.mk ((p.trans (Canon.Skein.loopPath γ)).trans p.symm)) := by
  rw [freeLoopClass, conjugatedLoop_class_eq _ _ p, negTraceCharacter_conj]

theorem negTraceCharacter_freeLoopClass_reverse (γ : C(Circle, X)) :
    negTraceCharacter (PathConnectedSpace.FundamentalGroup X) G
        (freeLoopClass (γ.comp ⟨fun z => z⁻¹, continuous_inv⟩)) =
      negTraceCharacter (PathConnectedSpace.FundamentalGroup X) G (freeLoopClass γ) := by
  have key : ∀ (y : X), y = γ 1 → ∀ ℓ : Path y y, (∀ t, ℓ t = (Canon.Skein.loopPath γ).symm t) →
      ∀ p : Path (PathConnectedSpace.nonempty (X := X)).some y,
      negTraceCharacter (PathConnectedSpace.FundamentalGroup X) G
        (FundamentalGroup.Concat.mk ((p.trans ℓ).trans p.symm)) =
      negTraceCharacter (PathConnectedSpace.FundamentalGroup X) G (freeLoopClass γ) := by
    intro y hy ℓ hℓ p
    subst hy
    obtain rfl : ℓ = (Canon.Skein.loopPath γ).symm := Path.ext (funext hℓ)
    rw [negTraceCharacter_freeLoopClass_eq G γ p, ← negTraceCharacter_inv,
      FundamentalGroup.Concat.inv_mk]
    congr 1
    unfold FundamentalGroup.Concat.mk
    congr 2
    simp only [Path.trans_symm, Path.symm_symm, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc]
  refine key _ (by simp) _ (fun t => ?_) _
  show γ (Circle.exp (2 * Real.pi * t))⁻¹ =
    γ (Circle.exp (2 * Real.pi * (unitInterval.symm t : ℝ)))
  congr 1
  refine (eq_inv_of_mul_eq_one_left ?_).symm
  rw [← Circle.exp_add, unitInterval.coe_symm_eq,
    show 2 * Real.pi * (1 - (t : ℝ)) + 2 * Real.pi * t = 2 * Real.pi by ring, Circle.exp_two_pi]

theorem negTraceCharacter_freeLoopClass_of_homotopic {γ₀ γ₁ : C(Circle, X)}
    (h : γ₀.Homotopic γ₁) :
    negTraceCharacter (PathConnectedSpace.FundamentalGroup X) G (freeLoopClass γ₀) =
      negTraceCharacter (PathConnectedSpace.FundamentalGroup X) G (freeLoopClass γ₁) := by
  obtain ⟨F⟩ := h
  have hmap : ∀ γ : C(Circle, X), Canon.Skein.loopPath γ =
      (Canon.Skein.loopPath (ContinuousMap.id Circle)).map γ.continuous := fun γ => by
    ext t
    rfl
  have hsq := Path.Homotopic.map_trans_evalAt F (Canon.Skein.loopPath (ContinuousMap.id Circle))
  rw [← hmap, ← hmap] at hsq
  change ((Canon.Skein.loopPath γ₀).trans (F.evalAt 1)).Homotopic
    ((F.evalAt 1).trans (Canon.Skein.loopPath γ₁)) at hsq
  have hq := Path.Homotopic.Quotient.eq.2 hsq
  rw [negTraceCharacter_freeLoopClass_eq G γ₁
    ((PathConnectedSpace.somePath _ (γ₀ 1)).trans (F.evalAt 1)), freeLoopClass]
  congr 1
  unfold FundamentalGroup.Concat.mk
  congr 2
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.trans_symm] at hq ⊢
  generalize Path.Homotopic.Quotient.mk (Canon.Skein.loopPath γ₀) = L₀ at hq ⊢
  rw [show L₀ = ((Path.Homotopic.Quotient.mk (F.evalAt 1)).trans
      (Path.Homotopic.Quotient.mk (Canon.Skein.loopPath γ₁))).trans
        (Path.Homotopic.Quotient.mk (F.evalAt 1)).symm by
    rw [← hq, Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl]]
  simp only [Path.Homotopic.Quotient.trans_assoc]

end CurveTraceWellDefined
