/-
The contraction of the middle line of two flat tangles as a map of bimodules.
-/
import Canon.Khovanov.ArcAlgebra.Bimodule
import Canon.Lemmas.Khovanov.ArcAlgebra.ComposeLaws

/-!
# The contraction as a map of bimodules

For flat tangles `b` and `a` that can be composed, contracting the middle line gives a map from the
tensor product of the bimodules `F(b)` and `F(a)` over the arc algebra `Hᵐ` of the middle points to
the bimodule `F(b a)` of the composite.

## Main definitions

* `Published3.Khovanov.contraction hs h`: the map `ψ' : F(b) ⊗ F(a) → F(b a)`.
-/

open CategoryTheory TangleB RightGradedModuleCat KhovanovArc

namespace Published3.Khovanov

variable {k m n : ℕ} {D₂ : PD (2 * m) (2 * k)} {D₁ : PD (2 * n) (2 * m)} {s₂ : D₂.State}
  {s₁ : D₁.State} {s : (D₂.stack D₁).State}

/-- Khovanov's map `ψ` on the tensor product of the bimodules of two flat tangles over the arc
algebra of the middle points. -/
noncomputable def contractionFun (hs : s = Fin.append s₂ s₁) :
    BalancedTensorProduct (ArcAlgebra m) (resolutionBimodule D₂ s₂).carrier
        (resolutionBimodule D₁ s₁).carrier →+
      (resolutionBimodule (D₂.stack D₁) s).carrier :=
  BalancedTensorProduct.lift (AddMonoidHom.mk' (fun x => (composeMap hs x).toAddMonoidHom)
      fun x y => congrArg LinearMap.toAddMonoidHom (map_add (composeMap hs) x y))
    (composeMap_balanced hs)

/-- The map commutes with the action of the arc algebra of the top points. -/
theorem contractionFun_smul (hs : s = Fin.append s₂ s₁) (a : ArcAlgebra k)
    (x : BalancedTensorProduct (ArcAlgebra m) (resolutionBimodule D₂ s₂).carrier
      (resolutionBimodule D₁ s₁).carrier) :
    contractionFun hs (GradedBimodule.leftAct _ _ a x) = a • contractionFun hs x :=
  DFunLike.congr_fun (GradedBimodule.balanced_ext
    (f := (contractionFun hs).comp (GradedBimodule.leftAct _ _ a))
    (g := (DistribSMul.toAddMonoidHom _ a).comp (contractionFun hs))
    (composeMap_leftMul hs a)) x

/-- The map commutes with the action of the arc algebra of the bottom points. -/
theorem contractionFun_op_smul (hs : s = Fin.append s₂ s₁) (a : (ArcAlgebra n)ᵐᵒᵖ)
    (x : BalancedTensorProduct (ArcAlgebra m) (resolutionBimodule D₂ s₂).carrier
      (resolutionBimodule D₁ s₁).carrier) :
    contractionFun hs (GradedBimodule.rightAct a x) = a • contractionFun hs x :=
  DFunLike.congr_fun (GradedBimodule.balanced_ext
    (f := (contractionFun hs).comp (GradedBimodule.rightAct a))
    (g := (DistribSMul.toAddMonoidHom _ a).comp (contractionFun hs))
    fun x y => composeMap_rightMul hs x y a.unop) x

/-- Khovanov's map `ψ' : F(b) ⊗ F(a) → F(b a)` of graded `Hᵏ`-`Hⁿ`-bimodules, for the flat tangles
`b = D₂(s₂)` and `a = D₁(s₁)`, which are resolutions of two diagrams that can be stacked; the
tensor product is over the arc algebra `Hᵐ` of the middle points.  It sends `x ⊗ y` to `ψ (x, y)`,
which contracts the middle line by the minimal cobordism from `d W(d)` to vertical segments where
the middle matchings of `x` and `y` are both `d`, and is zero where they differ.

See more: khovanov-functor-valued-tangles p.24
Convention: `b a` is the resolution `s` of the stacked diagram that restricts to `s₂` and `s₁`; the two factors may be shifted, as the bimodules in the complex of a tangle are, and their shifts `{i}` and `{j}` add up. -/
noncomputable def contraction {i j l : ℤ} (hs : s = Fin.append s₂ s₁) (h : i + j = l) :
    ((GradedBimodule.tensorOver (ArcAlgebra.grading k) (ArcAlgebra.grading m)
        (ArcAlgebra.grading n) ℤ).obj ((resolutionBimodule D₂ s₂).shift i)).obj
      ((resolutionBimodule D₁ s₁).shift j) ⟶ (resolutionBimodule (D₂.stack D₁) s).shift l :=
  ⟨contractionFun hs, contractionFun_smul hs, contractionFun_op_smul hs, fun z x hx => by
    induction hx using AddSubgroup.closure_induction with
    | mem _ hx =>
      obtain ⟨c, d, x, hx, y, hy, rfl, rfl⟩ := hx
      have hxy := bilinearOfCoeff_mem (κ := composeCoeff hs)
        (fun _ _ _ => degree_of_composeCoeff_ne_zero hs) hx hy
      rw [sub_add_sub_comm, h] at hxy
      exact hxy
    | zero => exact (map_zero (contractionFun hs)).symm ▸ zero_mem _
    | add x y _ _ hx hy => exact (map_add (contractionFun hs) x y).symm ▸ add_mem hx hy
    | neg x _ hx => exact (map_neg (contractionFun hs) x).symm ▸ neg_mem hx⟩

end Published3.Khovanov
