import Canon.Lemmas.Links2.ManifoldSpace.Origin
import Canon.Published2.ManifoldSpace.Stabilise
import Canon.Published2.ManifoldSpace.Steps

/-!
# Tests for the structure maps of the spectra of spaces of submanifolds

The scanning maps commute with the structure maps. On affine planes these are the maps of Thom
spaces that add the new coordinate to the vector of a plane. No submanifold is lost, and the origin
of `ℝ^N` goes to the loop of all points of the new axis.
-/

namespace Published2.ManifoldSpace.StepsSanity

open CategoryTheory Opposite Set
open scoped Simplicial unitInterval

universe v

section General

variable {Y Y' : Type v} [TopologicalSpace Y] [TopologicalSpace Y'] {N k m q : ℕ} {n : ℕ∞} {d : ℕ}
  {ξ : Y → Submodule ℝ (EuclideanSpace ℝ (Fin N))}
  {ξ' : Y' → Submodule ℝ (EuclideanSpace ℝ (Fin (N + 1)))} {j : C(Y, Y')}

/-- Scanning in `ℝ^N` and then the structure map is the same as stabilisation and then scanning in
`ℝ^(N + 1)`, along one axis more. -/
theorem scanning_comp_structureMap (h : k + m = N) (h' : k + (m + 1) = N + 1)
    (hj : ∀ y, ξ' (j y) = (ξ y).map (EuclideanSpace.stageInclusion N).toLinearMap) :
    Functor.whiskerLeft SimplexCategory.toTop₀.op (scanning n d h.le ξ) ≫
        loopSpaceInclusion (G' := subspace n d univ ξ univ) (fun _ _ _ _ => mem_univ _) _ m ≫
          structureMap n d j hj (mem_univ _) (mem_univ _) (fun _ _ _ => mem_univ _) m =
      Functor.whiskerLeft SimplexCategory.toTop₀.op (stabilise n d k j hj ≫ scanning n d h'.le ξ') ≫
        loopSpaceInclusion (G' := subspace n d univ ξ' univ) (fun _ _ _ _ => mem_univ _) _
          (m + 1) := by
  ext P W
  refine FamilyLoops.LoopFamily.ext (Subtype.ext (StructuredFamily.ext (funext fun p => ?_)))
  exact scanned_image_scanned h h' j (W.1.member p.1) p.2

/-- The structure map of the affine planes is the restriction of that of all manifolds. -/
theorem structureMap_comp_loopSpaceInclusion
    (hj : ∀ y, ξ' (j y) = (ξ y).map (EuclideanSpace.stageInclusion N).toLinearMap) :
    structureMap n d j hj (mem_insert _ _) (mem_insert _ _) (scanned_image_mem_affinePlanes hj) q ≫
        loopSpaceInclusion (G' := subspace n d univ ξ' univ) (fun _ _ _ _ => mem_univ _) _ (q + 1) =
      loopSpaceInclusion (G' := subspace n d univ ξ univ) (fun _ _ _ _ => mem_univ _) _ q ≫
        structureMap n d j hj (mem_univ _) (mem_univ _) (fun _ _ _ => mem_univ _) q :=
  rfl

variable {S : Set (Set (EuclideanSpace ℝ (Fin N) × Y))}
  {S' : Set (Set (EuclideanSpace ℝ (Fin (N + 1)) × Y'))} {hS : ∅ ∈ S} {hS' : ∅ ∈ S'}
  {P : SimplexCategoryᵒᵖ}

/-- On affine planes the structure map adds the new coordinate to the vector of the plane. This is
the map of Thom spaces `S¹ ∧ Th(ξ) → Th(ξ')`. -/
theorem member_structureMap_of_eq_affinePlane
    (hj : ∀ y, ξ' (j y) = (ξ y).map (EuclideanSpace.stageInclusion N).toLinearMap)
    (h : ∀ W ∈ S, ∀ t : Fin 1 → I,
      scanned le_rfl (Prod.map (EuclideanSpace.stageInclusion N) j '' W) t ∈ S')
    (W : (loopSpace (subspace n d univ ξ S) (fun _ => hS) q).obj P)
    (p : SimplexCategory.toTop₀.obj P.unop)
    (t : Fin (q + 1) → I) (ht : ¬ (t (Fin.last q) = 0 ∨ t (Fin.last q) = 1)) (y : Y)
    (v : EuclideanSpace ℝ (Fin N))
    (hW : StructuredFamily.member (FamilyLoops.LoopFamily.family W).1 (p, fun i => t i.castSucc) =
      affinePlane ξ y v) :
    StructuredFamily.member (FamilyLoops.LoopFamily.family
        ((structureMap n d j hj hS hS' h q).app P W)).1 (p, t) =
      affinePlane ξ' (j y) (EuclideanSpace.stageInclusion N v +
        EuclideanSpace.single (Fin.last N) (position (t (Fin.last q)))) := by
  refine Eq.trans ?_ (scanned_image_affinePlane hj y v (t := fun _ => t (Fin.last q))
    fun ⟨_, h⟩ => ht h)
  rw [← hW]
  rfl

/-- In the middle of the new coordinate a manifold is only stabilised. -/
theorem member_structureMap_snoc
    (hj : ∀ y, ξ' (j y) = (ξ y).map (EuclideanSpace.stageInclusion N).toLinearMap)
    (h : ∀ W ∈ S, ∀ t : Fin 1 → I,
      scanned le_rfl (Prod.map (EuclideanSpace.stageInclusion N) j '' W) t ∈ S')
    (W : (loopSpace (subspace n d univ ξ S) (fun _ => hS) q).obj P)
    (p : SimplexCategory.toTop₀.obj P.unop) (t : Fin q → I) :
    StructuredFamily.member (FamilyLoops.LoopFamily.family
        ((structureMap n d j hj hS hS' h q).app P W)).1
        (p, Fin.snoc t (⟨1 / 2, by norm_num, by norm_num⟩ : I)) =
      Prod.map (EuclideanSpace.stageInclusion N) j ''
        StructuredFamily.member (FamilyLoops.LoopFamily.family W).1 (p, t) := by
  let c : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have h1 : (fun _ : Fin 1 => c) ∉ Cube.boundary (Fin 1) := by
    rintro ⟨i, hi | hi⟩ <;> norm_num [c, Subtype.ext_iff] at hi
  have h2 (A : Set (EuclideanSpace ℝ (Fin (N + 1)) × Y')) :
      scanned (k := N) le_rfl A (fun _ : Fin 1 => c) = A := by
    ext z
    refine (and_iff_right h1).trans ?_
    simp [displacement, position, c]
  have h3 : (fun i : Fin q => Fin.snoc (α := fun _ => I) t c i.castSucc) = t :=
    funext fun i => Fin.snoc_castSucc _ _ i
  have h4 : (fun _ : Fin 1 => Fin.snoc (α := fun _ => I) t c (Fin.last q)) = fun _ => c :=
    funext fun _ => Fin.snoc_last _ _
  refine Eq.trans ?_ (h2 _)
  rw [← h4]
  nth_rw 2 [← h3]
  rfl

/-- The structure maps lose no manifold. -/
theorem injective_structureMap
    (hj : ∀ y, ξ' (j y) = (ξ y).map (EuclideanSpace.stageInclusion N).toLinearMap)
    (h : ∀ W ∈ S, ∀ t : Fin 1 → I,
      scanned le_rfl (Prod.map (EuclideanSpace.stageInclusion N) j '' W) t ∈ S')
    (hj' : Function.Injective j) :
    Function.Injective ((structureMap n d j hj hS hS' h q).app P) := by
  intro W W' hW
  refine FamilyLoops.LoopFamily.ext (Subtype.ext (StructuredFamily.ext (funext fun z =>
    ((EuclideanSpace.stageInclusion N).injective.prodMap hj').image_injective ?_)))
  have h1 := member_structureMap_snoc (hS := hS) (hS' := hS') hj h W z.1 z.2
  rw [hW] at h1
  exact h1.symm.trans (member_structureMap_snoc hj h W' z.1 z.2)

end General

/-- The origin of `ℝ^N` is a manifold, and the structure map takes it to the loop of all points of
the new axis. -/
theorem exists_mem_structureMap_iff (n : ℕ∞) (N : ℕ) :
    ∃ W : (loopSpace (subspace n 0 univ
      (fun _ : PUnit => (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin N)))) univ)
        (fun _ => mem_univ ∅) 0).obj (op ⦋0⦌), ∀ p t x,
        x ∈ StructuredFamily.member (FamilyLoops.LoopFamily.family
          ((structureMap n 0 (ξ' := fun _ => ⊥) (ContinuousMap.id PUnit)
            (fun _ => (Submodule.map_bot _).symm) (mem_univ ∅) (mem_univ ∅)
              (fun _ _ _ => mem_univ _) 0).app (op ⦋0⦌) W)).1 (p, t) ↔
          ¬ (t 0 = 0 ∨ t 0 = 1) ∧ x.1 = EuclideanSpace.single (Fin.last N) (position (t 0)) := by
  refine ⟨⟨⟨⟨fun _ => {(0, PUnit.unit)}, isStructuredFamily_origin n N⟩, fun _ => trivial⟩,
    Subtype.ext (StructuredFamily.ext (funext fun p => p.2.2.elim fun i _ => i.elim0))⟩,
    fun p t x => ?_⟩
  refine mem_scanned_image.trans (and_congr_right fun _ => ?_)
  simp [Prod.ext_iff]

end Published2.ManifoldSpace.StepsSanity
