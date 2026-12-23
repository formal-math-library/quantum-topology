import Canon.RepresentationTheory.Soergel.Diagrammatic.ColorRemoval
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

universe u

open Module CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace CoxeterMatrix.Realization

variable {B : Type u} {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [AddCommGroup h]
  [Module k h] [Module.Free k h] [Module.Finite k h]
  {B₂ : Type*} {M₂ : CoxeterMatrix B₂} {h₂ : Type*} [AddCommGroup h₂] [Module k h₂]
  [Module.Free k h₂] [Module.Finite k h₂]

/-- A box `f` in the leftmost region of the empty diagram is the box `f`. -/
theorem SoergelGenerators.boxSMul_id_unit {P : M.Realization k h} {C : Type*} [Category C]
    [MonoidalCategory C] [Preadditive C] [Linear k C] (G : P.SoergelGenerators C)
    (f : SymmetricAlgebra k (Dual k h)) :
    G.boxSMul f (𝟙 (𝟙_ C)) = G.box f := by
  simp [SoergelGenerators.boxSMul, whiskerRight_id, unitors_equal, unitors_inv_equal]

/-- `ι` reads the closed graph with one box `f ∈ R₁` as the closed graph with one box `φ(f)`. -/
theorem GeneratorFunctor.mapGraph_box {P : M.Realization k h} {P₂ : M₂.Realization k h₂}
    {C₁ C₂ : Type*} [Category C₁] [MonoidalCategory C₁] [Preadditive C₁] [Linear k C₁]
    [Category C₂] [MonoidalCategory C₂] [Preadditive C₂] [Linear k C₂]
    {G₁ : P.SoergelGenerators C₁} {G₂ : P₂.SoergelGenerators C₂} {e : B → B₂}
    {φ : SymmetricAlgebra k (Dual k h) →ₐ[k] SymmetricAlgebra k (Dual k h₂)}
    (ι : GeneratorFunctor G₁ G₂ e φ) (f : SymmetricAlgebra k (Dual k h)) :
    ι.mapGraph (x := []) (y := []) (G₁.box f : 𝟙_ C₁ ⟶ 𝟙_ C₁) = G₂.box (φ f) := by
  simp only [GeneratorFunctor.mapGraph, SoergelGenerators.mapWordIso, Iso.symm_inv,
    Iso.symm_hom, Functor.Monoidal.εIso_hom, Functor.Monoidal.εIso_inv]
  exact ι.map_box f

section Inclusion

variable {P : M.Realization k h} {P₂ : M₂.Realization k h₂} {W W₂ : Type*} [Group W]
  [Group W₂] {cs : CoxeterSystem M W} {cs₂ : CoxeterSystem M₂ W₂}
  {D₁ : P.DiagrammaticHeckeModel cs} {D₂ : P₂.DiagrammaticHeckeModel cs₂} {e : B ↪ B₂}
  {ψ : Dual k h →ₗ[k] Dual k h₂} {hM : ∀ s t, M₂ (e s) (e t) = M s t}
  {hψ : ∀ s, ψ (P.root s) = P₂.root (e s)}
  {hψ' : ∀ s x, ψ x (P₂.coroot (e s)) = x (P.coroot s)}

/-- Every closed graph `f ∈ R₂` (a box on the empty boundary) has a colour removal, for any
`f ∈ R₂`, whether or not `f` comes from `R₁`: colours are removed after base change. -/
theorem DiagrammaticHeckeModel.Inclusion.nonempty_colorRemoval_box
    (ι : D₁.Inclusion D₂ e ψ hM hψ hψ') (f : SymmetricAlgebra k (Dual k h₂)) :
    Nonempty (ι.ColorRemoval (x := []) (y := []) (D₂.gens.box f : 𝟙_ D₂.C ⟶ 𝟙_ D₂.C)) :=
  ⟨⟨[(f, 𝟙 _)], by
    have h₁ : ι.mapGraph (x := []) (y := []) (𝟙 _) = 𝟙 _ := by
      rw [GeneratorFunctor.mapGraph, CategoryTheory.Functor.map_id, Category.id_comp,
        Iso.inv_hom_id]
    rw [List.map_singleton, List.sum_singleton, h₁]
    exact (D₂.gens.boxSMul_id_unit f).symm⟩⟩

/-- A graph `φ : B_{e(x)} → B_{e(y)}` has a colour removal exactly when it lies in the `k`-span
of the graphs `f · ι(ψ)` (`f ∈ R₂` a box in the leftmost region, `ψ` a graph of `D_{S₁}`). -/
theorem DiagrammaticHeckeModel.Inclusion.nonempty_colorRemoval_iff
    (ι : D₁.Inclusion D₂ e ψ hM hψ hψ') {x y : List B}
    (φ : ((x.map e).map D₂.gens.obj).foldr (· ⊗ ·) (𝟙_ D₂.C) ⟶
      ((y.map e).map D₂.gens.obj).foldr (· ⊗ ·) (𝟙_ D₂.C)) :
    Nonempty (ι.ColorRemoval φ) ↔ φ ∈ Submodule.span k
      {χ | ∃ (f : SymmetricAlgebra k (Dual k h₂))
        (g : (x.map D₁.gens.obj).foldr (· ⊗ ·) (𝟙_ D₁.C) ⟶
          (y.map D₁.gens.obj).foldr (· ⊗ ·) (𝟙_ D₁.C)),
        χ = D₂.gens.boxSMul f (ι.mapGraph g)} := by
  constructor
  · rintro ⟨c⟩
    rw [c.eq]
    refine list_sum_mem fun χ hχ ↦ ?_
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hχ
    exact Submodule.subset_span ⟨p.1, p.2, rfl⟩
  · intro hφ
    induction hφ using Submodule.span_induction with
    | mem χ hχ =>
      obtain ⟨f, g, rfl⟩ := hχ
      exact ⟨⟨[(f, g)], by simp⟩⟩
    | zero => exact ⟨⟨[], by simp⟩⟩
    | add χ₁ χ₂ _ _ h₁ h₂ =>
      obtain ⟨c₁⟩ := h₁
      obtain ⟨c₂⟩ := h₂
      exact ⟨⟨c₁.terms ++ c₂.terms, by
        rw [List.map_append, List.sum_append, ← c₁.eq, ← c₂.eq]⟩⟩
    | smul a χ hmem hχ =>
      obtain ⟨⟨terms, rfl⟩⟩ := hχ
      clear hmem
      have key : ∀ (f : SymmetricAlgebra k (Dual k h₂))
          (g : (x.map D₁.gens.obj).foldr (· ⊗ ·) (𝟙_ D₁.C) ⟶
            (y.map D₁.gens.obj).foldr (· ⊗ ·) (𝟙_ D₁.C)),
          a • D₂.gens.boxSMul f (ι.mapGraph g) = D₂.gens.boxSMul f (ι.mapGraph (a • g)) := by
        intro f g
        simp [SoergelGenerators.boxSMul, GeneratorFunctor.mapGraph,
          CategoryTheory.Functor.map_smul]
      refine ⟨⟨terms.map fun p ↦ (p.1, a • p.2), ?_⟩⟩
      induction terms with
      | nil => simp
      | cons p t ih => simp only [List.map_cons, List.sum_cons, smul_add, ih, key]

end Inclusion

end CoxeterMatrix.Realization

