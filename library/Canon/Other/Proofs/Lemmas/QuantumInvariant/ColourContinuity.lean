import Canon.Other.Proofs.Lemmas.Knot.Tangle.MapColoursMoves
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.AnalyticColour
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.TypicalModules
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.MiddleLinear
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationContinuity
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationMapColours
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Renormalised values are continuous in the colours

When the colours and coupons of a closed diagram vary continuously with a parameter and it is cut
at a colour on which the trace varies continuously, so do its renormalised values. The trace does
so on a fixed projective module and on the modules `V_α` at a non-integral parameter.

## Main results

* `Canon.UnrolledWeightModule.continuousAt_projectiveTrace_const`
* `Canon.UnrolledWeightModule.continuousAt_projectiveTrace_highestWeightModule`
* `Canon.UnrolledWeightModule.continuousAt_projectiveValue`
-/

noncomputable section

open CategoryTheory MonoidalCategory Filter
open scoped Topology

namespace Canon.UnrolledWeightModule

open SlicedTangle RenormalizedInvariant

variable {r : ℕ} [r.AtLeastTwo] {A : Type*} [TopologicalSpace A] {a₀ : A}

open scoped Classical in
/-- The trace is continuous on endomorphisms of a fixed module. -/
theorem continuousAt_projectiveTrace_const {ι : Type} [Fintype ι] {P : UnrolledWeightModule r}
    (b : Module.Basis ι ℂ P.obj) {T : A → (P ⟶ P)}
    (h : IsContinuousMorphism a₀ (fun _ => b) (fun _ => b) T) :
    ContinuousAt (fun a => if hP : Projective P then projectiveTrace r P hP (T a) else 0) a₀ := by
  by_cases hP : Projective P
  · simp only [dif_pos hP]
    let M : (P ⟶ P) →ₗ[ℂ] ι → ι → ℂ :=
      { toFun := fun f i j => b.repr (linearMap f (b i)) j
        map_add' := fun f g => funext₂ fun i j =>
          congrFun (congrArg DFunLike.coe (map_add b.repr _ _)) j
        map_smul' := fun c f => funext₂ fun i j =>
          congrFun (congrArg DFunLike.coe (map_smul b.repr c _)) j }
    have hM : Function.Injective M := fun f g e =>
      ObjectProperty.hom_ext _ (FinDimModule.hom_ext (FGModuleCat.hom_ext
        (b.ext fun i => b.repr.injective (Finsupp.ext fun j => congrFun (congrFun e i) j))))
    obtain ⟨L, hL⟩ := M.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hM)
    have e : ∀ a, projectiveTrace r P hP (T a) =
        (projectiveTrace r P hP ∘ₗ L) (M (T a)) := fun a =>
      congrArg (projectiveTrace r P hP) (LinearMap.congr_fun hL (T a)).symm
    simp only [e]
    exact (LinearMap.continuous_of_finiteDimensional (projectiveTrace r P hP ∘ₗ
        L)).continuousAt.comp
      (continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => h i j)
  · simp only [dif_neg hP]
    exact continuousAt_const

open scoped Classical in
/-- The trace is continuous on endomorphisms of `V_α` where `α` is not integral. -/
theorem continuousAt_projectiveTrace_highestWeightModule {α : A → ℂ} (hα : ContinuousAt α a₀)
    (hint : ∀ m : ℤ, α a₀ ≠ m)
    {T : ∀ a, highestWeightModule r (α a) ⟶ highestWeightModule r (α a)}
    (h : IsContinuousMorphism a₀
      (fun _ => (Pi.basisFun ℂ (Fin r) : Module.Basis (Fin r) ℂ (Fin r → ℂ)))
      (fun _ => (Pi.basisFun ℂ (Fin r) : Module.Basis (Fin r) ℂ (Fin r → ℂ))) T) :
    ContinuousAt (fun a => if hP : Projective (highestWeightModule r (α a)) then
      projectiveTrace r _ hP (T a) else 0) a₀ := by
  let i : Fin r := ⟨0, NeZero.pos r⟩
  let c : A → ℂ := fun a =>
    (Pi.basisFun ℂ (Fin r)).repr (linearMap (T a) (Pi.basisFun ℂ (Fin r) i)) i
  have hc : ContinuousAt c a₀ := h i i
  have hT : ∀ a, T a = c a • 𝟙 _ := fun a => by
    obtain ⟨x, hx⟩ := (hasScalarEnd_highestWeightModule (r := r) (α a)).bijective_smul_id.2 (T a)
    have hxc : c a = x := by
      simp only [c, ← hx]
      show (Pi.basisFun ℂ (Fin r)).repr (x • Pi.basisFun ℂ (Fin r) i) i = x
      simp
    exact hxc ▸ hx.symm
  have hev : ∀ᶠ a in 𝓝 a₀, ∀ m : ℤ, α a ≠ m := by
    have ho : IsOpen {z : ℂ | ∀ m : ℤ, z ≠ m} := by
      simpa [Set.compl_ofPred, Set.range, eq_comm] using Complex.isClosed_range_intCast.isOpen_compl
    exact hα.eventually (ho.mem_nhds hint)
  refine (hc.fun_mul ((analyticAt_modifiedDim (r := r) analyticAt_id hint).continuousAt.comp
    hα)).congr ?_
  filter_upwards [hev] with a ha
  have hP := projective_highestWeightModule (r := r) ha
  rw [dif_pos hP, hT a, map_smul, projectiveTrace_highestWeightModule (Or.inl ha), smul_eq_mul]
  rfl

variable (σ : A → UnrolledWeightModule r → UnrolledWeightModule r)
  (g : ∀ a, ∀ {s t : List (TangleEnd (UnrolledWeightModule r))},
    CouponColour (UnrolledWeightModule r) s t → CouponColour (UnrolledWeightModule r)
      (s.map (Prod.map (σ a) _root_.id)) (t.map (Prod.map (σ a) _root_.id)))
  {ι : UnrolledWeightModule r → Type} [∀ V, Fintype (ι V)]
  {b : ∀ a V, Module.Basis (ι V) ℂ (σ a V).obj}

open scoped Classical in
/-- If colours and coupons of a closed diagram vary continuously and some line meets a colour
that is projective near the parameter and on which the trace is continuous, then the renormalised
values are continuous. -/
theorem continuousAt_projectiveValue (hb : ∀ V, IsContinuousColour a₀ (σ · V) (b · V))
    (hg : ∀ {s t} (box : CouponColour (UnrolledWeightModule r) s t),
      IsContinuousMorphism a₀ (fun a => endsBasis (F := id ∘ σ a) (b a) s)
        (fun a => endsBasis (F := id ∘ σ a) (b a) t)
        fun a => pullCoupon id (σ a) (fun _ _ f => f) (g a) box)
    {d : ClosedRibbonGraphDiagram (UnrolledWeightModule r)} {V : UnrolledWeightModule r}
    (hV : HasEdgeColouredIn d (· = V)) (hP : ∀ᶠ a in 𝓝 a₀, Projective (σ a V))
    (htr : ∀ T : ∀ a, σ a V ⟶ σ a V, IsContinuousMorphism a₀ (b · V) (b · V) T →
      ContinuousAt (fun a => if h : Projective (σ a V) then projectiveTrace r _ h (T a) else 0) a₀)
    {x : A → ℂ}
    (hx : ∀ᶠ a in 𝓝 a₀, IsProjectiveRenormalizedValue r (d.mapColours (σ a) (g a)) (x a)) :
    ContinuousAt x a₀ := by
  obtain ⟨_, rfl, T, hT⟩ := exists_isCuttingPresentation d hV
  let Tm : ∀ a, SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      [(σ a _, true)] [(σ a _, true)] := fun a => T.mapColours (σ a) (g a)
  have hev : IsContinuousMorphism a₀ (b · _) (b · _) fun a => cutEndomorphism (Tm a) := by
    have he := isContinuousMorphism_evalPath (Φ := fun a => id ∘ σ a)
      (G := fun a => pullCoupon id (σ a) (fun _ _ f => f) (g a)) hb T.slices T.isPath
      fun _ _ {_ _} box _ => hg box
    refine (isContinuousMorphism_rightUnitor_inv.comp (he.comp
      (isContinuousMorphism_rightUnitor (bX := (b · _))))).congr fun a i => ?_
    have key : (Tm a).eval id (fun _ _ f => f) =
        evalPath (id ∘ σ a) (pullCoupon id (σ a) (fun _ _ f => f) (g a)) T.slices T.isPath :=
      ((evalPath_mapColours id (σ a) (fun _ _ f => f) (g a) T.isPath).trans
        ((Category.id_comp _).trans (Category.comp_id _))).symm
    simp only [cutEndomorphism, key]
    rfl
  refine (htr _ hev).congr ?_
  filter_upwards [hP, hx] with a ha hxa
  rw [dif_pos ha]
  refine isLevelValue_unique isModifiedTrace_typicalTrace
    (isLevelValue_of_isProjectiveRenormalizedValue ⟨projectiveTrace r,
      isModifiedTrace_projectiveTrace, fun α hα h => projectiveTrace_highestWeightModule hα h,
      _, ha, Tm a, ?_, rfl⟩) (isLevelValue_of_isProjectiveRenormalizedValue hxa)
  have hc : (Tm a).closeUp = T.closeUp.mapColours (σ a) (g a) :=
    SlicedTangle.ext (by
      simp [Tm, closeUp, SlicedTangle.mapColours, SlicedTangle.comp, ofGenerator,
        SlicedTangle.whiskerRight, map_mapColours_whisker (σ a) (g a), Generator.mapColours,
        Slice.mapColours, TangleEnd.flip])
  show Equivalent (Tm a).closeUp _
  rw [hc]
  exact Equivalent.mapColours (σ a) (g a) hT

end Canon.UnrolledWeightModule

end
