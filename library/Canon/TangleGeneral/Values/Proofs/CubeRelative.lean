import Canon.TangleGeneral.Values.Proofs.EdgeEnds
import Canon.TangleGeneral.Values.Proofs.Exports.Classes

/-!
# Extension relative to the boundary of the cube

An extension from a shape to a larger one which holds in every plane, for components kept by maps
of planes, holds in a Segal target complete in its last direction from the cube times the smaller
shape, together with the boundary of the cube times the larger, to the cube times the larger.

## Main results

* `TangleGeneral.Values.extendsOver_cubeWith`: extension relative to the boundary of the cube.
-/

open CategoryTheory Simplicial Opposite HigherCat
open CobordismGeneral.Generation (cubeFaces cubeWith cubeWith_le cubeWith_zero
  cubeFaces_le_cubeWith)
open CobordismGeneral.Values (consIndex isNFoldSegal_consIndex satisfiesCSS_consIndex)
open CobordismLow.Local (pairIndex)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

/-- The identification of maps out of cubes over shapes commutes with maps of targets. -/
theorem cubeShapeMaps_postcomp (j : ℕ) {p : Fin 2 → SimplexCategory} (s : Faces p)
    {C C' : Local.Diagram (j + 2)} (φ : C ⟶ C') :
    mapSpace.postcomp (shape (cubeFaces j s)).toDiagram φ ≫ (cubeShapeMaps j s C').hom =
      (cubeShapeMaps j s C).hom ≫
        mapSpace.postcomp _ (Functor.whiskerLeft (planeIndex j).op φ) := by
  change _ ≫ mapSpace.precomp (cubeShapeIso j s).hom C' ≫ (cubeMaps j _ C').hom =
    (_ ≫ _) ≫ _
  rw [Category.assoc, ← cubeMaps_postcomp]
  rfl

/-- Maps out of the longer cube over a shape are read one direction at a time. -/
theorem cubeShapeMaps_succ (j : ℕ) {p : Fin 2 → SimplexCategory} (s : Faces p)
    (C : Local.Diagram (j + 3)) :
    (cubeShapeMaps (j + 1) s C).hom = consShapeMaps (cubeFaces j s) C ≫
      (cubeShapeMaps j s ((consIndex ⦋1⦌ (j + 2)).op ⋙ C)).hom := by
  change mapSpace.precomp ((spread ⦋1⦌ (j + 2)).map (cubeShapeIso j s).hom ≫
      (consShapeIso _).hom) C ≫ (spreadMaps ⦋1⦌ _ C).hom ≫ (cubeMaps j _ _).hom =
    (_ ≫ _) ≫ mapSpace.precomp (cubeShapeIso j s).hom _ ≫ _
  rw [Canon.mapSpace.precomp_comp, Category.assoc, Category.assoc, ← Category.assoc
    (spreadMaps ⦋1⦌ _ C).hom, spreadMaps_precomp, Category.assoc]

variable {s t : Faces pairIndex}

/-- The relative faces one direction up are the edge times the relative faces with the ends. -/
theorem cubeWith_succ (j : ℕ) :
    cubeWith (j + 1) t s = endsWith (cubeWith j t s) (cubeFaces j t) := by
  have h : ∀ S : Finset (Fin 2),
      ¬((0 : Fin 2) ∈ S ∧ (1 : Fin 2) ∈ S) ↔ S ⊆ {0} ∨ S ⊆ {1} := by decide
  refine SetLike.ext fun G ↦ ⟨fun hG ↦ ?_, fun hG ↦ ?_⟩
  · rcases hG.2 with hs | he | he
    · exact Or.inl (Or.inl ⟨hG.1, Or.inl hs⟩)
    · exact ((h (G.1 0)).1 he).elim (fun e ↦ Or.inl (Or.inr ⟨hG.1, e⟩))
        fun e ↦ Or.inr ⟨hG.1, e⟩
    · exact Or.inl (Or.inl ⟨hG.1, Or.inr he⟩)
  · rcases hG with (hs | he) | he
    · exact ⟨hs.1, hs.2.imp_right Or.inr⟩
    · exact ⟨he.1, Or.inr (Or.inl ((h (G.1 0)).2 (Or.inl he.2)))⟩
    · exact ⟨he.1, Or.inr (Or.inl ((h (G.1 0)).2 (Or.inr he.2)))⟩

/-- **An extension in every plane holds relative to the boundary of the cube.** -/
theorem extendsOver_cubeWith (hst : s ≤ t)
    {T : ∀ Y : Local.Diagram 2, IsPlane Y → Set (SSet.π₀ (mapSpace (shape s).toDiagram Y))}
    (hT : ∀ {Y Y' : Local.Diagram 2} (φ : Y ⟶ Y') (hY : IsPlane Y) (hY' : IsPlane Y'),
      ∀ c ∈ T Y hY, SSet.mapπ₀ (mapSpace.postcomp _ φ) c ∈ T Y' hY')
    (h : ∀ (Y : Local.Diagram 2) (hY : IsPlane Y), Local.ExtendsOver Y (T Y hY) (shapeMap hst))
    (j : ℕ) {C : Local.Diagram (j + 2)} (hf : Canon.IsInjectivelyFibrant C) (hS : IsNFoldSegal C)
    (hC : SatisfiesCSS C (Fin.last (j + 1))) (hY : IsPlane (plane j C)) :
    Local.ExtendsOver C
      (SSet.mapπ₀ (cubeReading j (cubeFaces_le_cubeWith j hst) C) ⁻¹' T _ hY)
      (shapeMap (cubeWith_le j t s)) := by
  induction j with
  | zero =>
    have key : ∀ (V : Faces pairIndex) (_ : V = s) (hs : s ≤ V) (hV : V ≤ t),
        Local.ExtendsOver C (SSet.mapπ₀ (cubeReading 0 hs C) ⁻¹' T _ hY) (shapeMap hV) := by
      rintro V rfl hs hV
      refine (h _ hY).mono fun c hc ↦ ?_
      obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective c
      have hc' : SSet.π₀.mk ((cubeReading 0 hs C).app _ y) ∈ T _ hY :=
        (SSet.mapπ₀_mk (cubeReading 0 hs C) y).symm ▸ hc
      exact hc'
    exact key _ (cubeWith_zero hst) _ _
  | succ j ih =>
    have hY₀ : IsPlane (plane j ((consIndex ⦋0⦌ (j + 2)).op ⋙ C)) :=
      isPlane_plane (isInjectivelyFibrant_consIndex hf _) (isNFoldSegal_consIndex hS _)
        (satisfiesCSS_consIndex hC _)
    have step := extendsOver_endsWith hf (cubeWith_le j t s) 
      (ih (isInjectivelyFibrant_consIndex hf ⦋1⦌) (isNFoldSegal_consIndex hS ⦋1⦌)
        (satisfiesCSS_consIndex hC ⦋1⦌) hY)
      (ih (isInjectivelyFibrant_consIndex hf ⦋0⦌) (isNFoldSegal_consIndex hS ⦋0⦌)
        (satisfiesCSS_consIndex hC ⦋0⦌) hY₀)
      fun x c hc ↦ by
        obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective c
        have hy := hT (Functor.whiskerLeft (planeIndex j).op (Functor.whiskerRight
          (NatTrans.op (consIndexMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ x) (j + 2))) C))
          _ hY₀ _ hc
        rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, cubeReading, ← NatTrans.comp_app_apply,
          Category.assoc, ← cubeShapeMaps_postcomp] at hy
        rw [SSet.mapπ₀_mk, Set.mem_preimage, SSet.mapπ₀_mk, cubeReading,
          ← NatTrans.comp_app_apply]
        exact hy
    have key : ∀ (V : Faces _) (_ : V = endsWith (cubeWith j t s) (cubeFaces j t))
        (hs : cubeFaces (j + 1) s ≤ V) (hV : V ≤ cubeFaces (j + 1) t),
        Local.ExtendsOver C (SSet.mapπ₀ (cubeReading (j + 1) hs C) ⁻¹' T _ hY)
          (shapeMap hV) := by
      rintro V rfl hs hV
      refine step.mono fun c hc ↦ ?_
      obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective c
      have e : mapSpace.precomp (shapeMap (consFaces_le_endsWith (cubeWith j t s)
            (cubeFaces j t))) C ≫ consShapeMaps (cubeWith j t s) C ≫
              cubeReading j (cubeFaces_le_cubeWith j hst) _ = cubeReading (j + 1) hs C := by
        rw [cubeReading, cubeReading, cubeShapeMaps_succ, ← Category.assoc (consShapeMaps _ C),
          consShapeMaps_precomp, Category.assoc, ← Category.assoc,
          ← Canon.mapSpace.precomp_comp]
        rfl
      rw [Set.mem_preimage, SSet.mapπ₀_mk, ← e] at hc
      rw [Local.mk_mem_classesOver, Set.mem_preimage, SSet.mapπ₀_mk, Set.mem_preimage,
        SSet.mapπ₀_mk]
      exact hc
    exact key _ (cubeWith_succ j) _ _

end TangleGeneral.Values
