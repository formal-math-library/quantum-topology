import Canon.GroupTheory.Coxeter.Graph
import Canon.RepresentationTheory.Coxeter.ReflectionRepresentation


open Module

namespace CoxeterMatrix

variable {B : Type*} (M : CoxeterMatrix B)

noncomputable def kappa (m : ℕ∞) : ℝ :=
  if m = ⊤ then 2 else 2 * Real.cos (Real.pi / m.toNat)

noncomputable def titsForm : LinearMap.BilinForm ℝ (B →₀ ℝ) :=
  Finsupp.linearCombination ℝ fun s ↦
    Finsupp.linearCombination ℝ fun s' ↦ -(kappa (M.entryENat s s') / 2)

noncomputable def sumVector (I : Set B) : B →₀ ℝ :=
  ∑ᶠ s ∈ I, Finsupp.single s 1

noncomputable def sumVectorNorm (I : Set B) : ℝ :=
  √(M.titsForm (sumVector I) (sumVector I))

noncomputable def unitSumVector (I : Set B) : B →₀ ℝ :=
  (M.sumVectorNorm I)⁻¹ • sumVector I

noncomputable def foldedSpan (𝒮 : Set (Set B)) : Submodule ℝ (B →₀ ℝ) :=
  Submodule.span ℝ (M.unitSumVector '' 𝒮)

noncomputable def foldedReflection (I : Set B) : End ℝ (B →₀ ℝ) :=
  preReflection (M.unitSumVector I) ((2 : ℝ) • M.titsForm (M.unitSumVector I))

noncomputable def foldedReflectionOn (𝒮 : Set (Set B)) (I : 𝒮) :
    End ℝ (M.foldedSpan 𝒮) :=
  (M.foldedReflection I).restrict fun v hv ↦ by
    rw [foldedReflection, preReflection_apply]
    exact Submodule.sub_mem _ hv (Submodule.smul_mem _ _ (Submodule.subset_span (by aesop)))

end CoxeterMatrix

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

noncomputable def foldedRepresentation (τ : MulAut W)
    (hunit : ∀ I, IsUnit (M.foldedReflectionOn (cs.finiteOrbitParabolics τ) I))
    (hrel : ∀ r ∈ cs.foldedRelations τ, FreeGroup.lift (fun I ↦ (hunit I).unit) r = 1) :
    Representation ℝ (cs.FoldedGroup τ) (M.foldedSpan (cs.finiteOrbitParabolics τ)) :=
  (Units.coeHom _).comp (PresentedGroup.toGroup hrel)

end CoxeterSystem
