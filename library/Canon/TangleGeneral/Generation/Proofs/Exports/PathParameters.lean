import Canon.TangleGeneral.Generation.Proofs.BirthPath
import Canon.TangleGeneral.Generation.Proofs.Exports

/-!
# The parameters of a cell of paths, factored out

The cell times parameters times an edge is the cell times the edge, times the parameters, and its
boundary relative to the two ends of the paths is the boundary of the cell times the edge, times
the parameters.  So what is attached along the former is attached along an inclusion that is free
of the parameters, tensored with them.

## Main definitions and results

* `TangleGeneral.Generation.relBoundaryPathsIso`: the relative boundary with parameters factored
  out.
* `TangleGeneral.Generation.IsAttached.pathParameters`: an attachment of paths, with the
  parameters factored out.
-/

open CategoryTheory MonoidalCategory Limits Simplicial Opposite
open TangleGeneral.Local (Diagram Sub IsLocal)

noncomputable section

namespace TangleGeneral.Generation

variable {N : ℕ}

/-- An attachment transports along an isomorphism of the maps attached along. -/
theorem IsAttached.of_iso {A B A' B' V W : Diagram N} {i : A ⟶ B} {b : A ⟶ V} {c : B ⟶ W}
    {j : V ⟶ W} (h : IsAttached i b c j) {i' : A' ⟶ B'} (eA : A' ≅ A) (eB : B' ≅ B)
    (w : i' ≫ eB.hom = eA.hom ≫ i) : IsAttached i' (eA.hom ≫ b) (eB.hom ≫ c) j := by
  refine ⟨by rw [Category.assoc, h.comm, reassoc_of% w], ?_⟩
  have e : pushout.desc j (eB.hom ≫ c) (by rw [Category.assoc, h.comm, reassoc_of% w]) =
      pushout.map (eA.hom ≫ b) i' b i (𝟙 V) eB.hom eA.hom (Category.comp_id _) w ≫
        pushout.desc j c h.comm := by
    refine pushout.hom_ext ?_ ?_
    · rw [pushout.inl_desc, pushout.inl_desc_assoc, Category.assoc, pushout.inl_desc,
        Category.id_comp]
    · rw [pushout.inr_desc, pushout.inr_desc_assoc, Category.assoc, pushout.inr_desc]
  exact e ▸ (Local.isLocal_of_isIso (pushout.map (eA.hom ≫ b) i' b i (𝟙 V) eB.hom eA.hom
    (Category.comp_id _) w)).comp h.isLocal_desc

variable (a : Fin N → SimplexCategory) (S : SSet.{0})

/-- The cell times the edge times parameters is the cell times the paths of parameters. -/
def cellPathsIso :
    (HigherCat.representable.{0} a ⋙ tensorRight Δ[1]) ⋙ tensorRight S ≅
      HigherCat.representable.{0} a ⋙ tensorRight (S ⊗ Δ[1]) :=
  NatIso.ofComponents
    (fun _ ↦ α_ _ _ _ ≪≫ whiskerLeftIso _ (β_ Δ[1] S))
    fun _ ↦ rfl

variable {S} in
/-- The ends of the paths are the simplices over the boundary of the edge. -/
theorem mem_pathEnds_iff_mem_boundary {l : SimplexCategoryᵒᵖ} (y : (S ⊗ Δ[1]).obj l) :
    y ∈ (pathEnds S).obj l ↔ y.2 ∈ (SSet.boundary 1).obj l := by
  rw [BirthPath.mem_pathEnds_iff]
  change _ ↔ ¬ Function.Surjective (SSet.stdSimplex.asOrderHom y.2)
  refine ⟨fun ⟨e, he⟩ h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨j, hj⟩ := h (1 - e)
    rw [he] at hj
    revert hj
    fin_cases e <;> decide
  · simp only [Function.Surjective, not_forall, not_exists] at h
    obtain ⟨e, he⟩ := h
    exact ⟨1 - e, fun j ↦ by
      have := he j
      revert this
      generalize SSet.stdSimplex.asOrderHom y.2 j = v
      fin_cases e <;> fin_cases v <;> decide⟩

/-- The boundary of the cell times the edge, times parameters, in the boundary relative to the
ends of the paths. -/
def relBoundaryPathsHom :
    (relBoundary a (SSet.boundary 1)).toDiagram ⋙ tensorRight S ⟶
      (relBoundary a (pathEnds S)).toDiagram :=
  Sub.lift (Functor.whiskerRight (relBoundary a (SSet.boundary 1)).ι (tensorRight S) ≫
    (cellPathsIso a S).hom) _ fun z ↦ z.1.2.imp id (mem_pathEnds_iff_mem_boundary _).2

instance : IsIso (relBoundaryPathsHom a S) :=
  Sub.isIso_lift (Functor.whiskerRight (relBoundary a (SSet.boundary 1)).ι (tensorRight S) ≫
    (cellPathsIso a S).hom) (relBoundary a (pathEnds S))
    (fun z ↦ z.1.2.imp id (mem_pathEnds_iff_mem_boundary _).2)
    (fun {_ _} _ _ e ↦ Prod.ext (Subtype.ext (Prod.ext (congrArg Prod.fst e :)
      (congrArg (fun w ↦ w.2.2) e :))) (congrArg (fun w ↦ w.2.1) e :))
    fun z h ↦ ⟨(⟨(z.1, z.2.2), h.imp id (mem_pathEnds_iff_mem_boundary z.2).1⟩, z.2.1), rfl⟩

/-- **The boundary relative to the ends of the paths** is the boundary of the cell times the
edge, times the parameters. -/
def relBoundaryPathsIso :
    (relBoundary a (SSet.boundary 1)).toDiagram ⋙ tensorRight S ≅
      (relBoundary a (pathEnds S)).toDiagram :=
  asIso (relBoundaryPathsHom a S)

variable {a S}

/-- **An attachment of paths with the parameters factored out**: what is attached along the
boundary relative to the ends of the paths is attached along the boundary of the cell times the
edge, tensored with the parameters. -/
theorem IsAttached.pathParameters {V W : Diagram N} {b : (relBoundary a (pathEnds S)).toDiagram ⟶ V}
    {c : HigherCat.representable.{0} a ⋙ tensorRight (S ⊗ Δ[1]) ⟶ W} {j : V ⟶ W}
    (h : IsAttached (relBoundary a (pathEnds S)).ι b c j) :
    IsAttached (Functor.whiskerRight (relBoundary a (SSet.boundary 1)).ι (tensorRight S))
      ((relBoundaryPathsIso a S).hom ≫ b) ((cellPathsIso a S).hom ≫ c) j :=
  h.of_iso (relBoundaryPathsIso a S) (cellPathsIso a S) rfl

end TangleGeneral.Generation
