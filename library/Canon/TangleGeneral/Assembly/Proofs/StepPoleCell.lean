import Canon.TangleGeneral.Assembly.Proofs.StepCapFibre
import Canon.TangleGeneral.Values.Proofs.Hemispheres.SphereValue
import Canon.TangleGeneral.Values.Proofs.Pointed.CubeCover

/-!
# The boundary of the cell over the boundary sphere

The boundary of a cap read from a theory on the labelled sphere is, as a map out of the boundary of
the cell, restriction along one member: on the top of the square the whole sphere in the window of
the long edge, and empty tangles with these intervals on the other sides.

## Main definitions

* `TangleGeneral.Values.replaceOn`: a map changed on a part where it agrees on the overlap.
* `TangleGeneral.Values.sphereMember c m`: the member on the boundary of the cell.

## Main results

* `TangleGeneral.Values.cellBoundary_sphereBoundary`: **the boundary is restriction along it.**
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HigherBord HigherTangle
open TangleGeneral.Local TangleGeneral.Labels TangleGeneral.Slices
open CobordismLow.DimensionTwo (DualPart.cellIndex)
open CobordismLow.Local (pairIndex cornerBoundary)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

section Replace

variable {N : ℕ} {W A : Local.Diagram N} (S : Local.Sub W) (G : W ⟶ A) (p : A ⟶ A)
  (R : Local.Sub W)
  (hR : ∀ {d : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ} (z : (W.obj d).obj l),
    S.Mem z ∨ R.Mem z)
  (hfix : ∀ {d : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ} (z : (W.obj d).obj l),
    S.Mem z → R.Mem z → (p.app d).app l ((G.app d).app l z) = (G.app d).app l z)

open Classical in
/-- The values of a map changed on a part. -/
def replaceValue {d : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (z : (W.obj d).obj l) : (A.obj d).obj l :=
  if S.Mem z then (p.app d).app l ((G.app d).app l z) else (G.app d).app l z

variable {S G p R} in
/-- On the overlap they are the given ones. -/
theorem replaceValue_of_mem (hfix : ∀ {d : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
      (z : (W.obj d).obj l), S.Mem z → R.Mem z →
        (p.app d).app l ((G.app d).app l z) = (G.app d).app l z)
    {d : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ} (z : (W.obj d).obj l)
    (hz : R.Mem z) : replaceValue S G p z = (G.app d).app l z := by
  unfold replaceValue
  split_ifs with h
  exacts [hfix z h hz, rfl]

/-- **A map changed on a part**, when the change fixes it on a part which covers the rest. -/
def replaceOn : W ⟶ A where
  app d :=
    { app := fun l ↦ ↾fun z ↦ replaceValue S G p z
      naturality := fun l l' f ↦ ConcreteCategory.hom_ext _ _ fun z ↦ by
        change replaceValue S G p ((W.obj d).map f z) = (A.obj d).map f (replaceValue S G p z)
        by_cases h : S.Mem z
        · rw [replaceValue, replaceValue, if_pos h, if_pos (S.mem_map f h),
            NatTrans.naturality_apply, NatTrans.naturality_apply]
        · rw [replaceValue_of_mem hfix _ ((hR z).resolve_left h),
            replaceValue_of_mem hfix _ (R.mem_map f ((hR z).resolve_left h)),
            NatTrans.naturality_apply] }
  naturality d d' a := by
    ext l z
    change replaceValue S G p ((W.map a).app l z) = (A.map a).app l (replaceValue S G p z)
    have hG : (G.app d').app l ((W.map a).app l z) = (A.map a).app l ((G.app d).app l z) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (G.naturality a) l) z
    by_cases h : S.Mem z
    · rw [replaceValue, replaceValue, if_pos h, if_pos (S.mem_app a h), hG]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (p.naturality a) l) _
    · rw [replaceValue_of_mem hfix _ ((hR z).resolve_left h),
        replaceValue_of_mem hfix _ (R.mem_app a ((hR z).resolve_left h)), hG]

end Replace

/-- On its part a map changed on a part is the changed one. -/
theorem homOfLE_replaceOn {N : ℕ} {V A : Local.Diagram N} {S₀ T₀ : Local.Sub V} (h : S₀ ≤ T₀)
    {G : V ⟶ A} {p : A ⟶ A} {R : Local.Sub T₀.toDiagram}
    (hR : ∀ {d : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
      (z : (T₀.toDiagram.obj d).obj l), (Sub.preimage T₀.ι S₀).Mem z ∨ R.Mem z)
    (hfix : ∀ {d : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
      (z : (T₀.toDiagram.obj d).obj l), (Sub.preimage T₀.ι S₀).Mem z → R.Mem z →
        (p.app d).app l (((T₀.ι ≫ G).app d).app l z) = ((T₀.ι ≫ G).app d).app l z) :
    Sub.homOfLE h ≫ replaceOn (Sub.preimage T₀.ι S₀) (T₀.ι ≫ G) p R hR hfix = S₀.ι ≫ G ≫ p :=
  NatTrans.ext (funext fun _ ↦ SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun z ↦
    if_pos z.2)

/-- The square over the long edge of the triangle. -/
abbrev squareLongEdge : op (DualPart.cellIndex 2 0) ⟶ op (DualPart.cellIndex 1 1) :=
  Quiver.Hom.op fun j ↦ match j with
    | 0 => SimplexCategory.δ (1 : Fin 3)
    | 1 => SimplexCategory.const ⦋1⦌ ⦋0⦌ 0

/-- The top of the square. -/
abbrev squareTop : op (DualPart.cellIndex 1 1) ⟶ op (DualPart.cellIndex 1 0) :=
  Quiver.Hom.op fun j ↦ match j with
    | 0 => 𝟙 ⦋1⦌
    | 1 => SimplexCategory.const ⦋0⦌ ⦋1⦌ 1

/-- The top of the square over the long edge is the long edge. -/
theorem squareLongEdge_top : squareLongEdge ≫ squareTop = triangleEdge 1 :=
  Quiver.Hom.unop_inj (funext fun i ↦ match i with
    | 0 => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun (_ : Fin 2) ↦ rfl))
    | 1 => SimplexCategory.isTerminalZero.hom_ext _ _)

/-- The top of the square of the corner is the long edge of the triangle. -/
theorem squareFace_top : squareFace ≫ squareTop = topTriangle ≫ triangleEdge 1 :=
  Quiver.Hom.unop_inj (funext fun i ↦ match i with
    | 0 => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun (x : Fin 2) ↦ by
        fin_cases x <;> rfl))
    | 1 => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun (_ : Fin 1) ↦ rfl)))

variable {J : (Fin 2 → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}

/-- The top of the square is in the boundary. -/
theorem squareTop_mem (a : ((mapSpace.corep (op (DualPart.cellIndex 1 0))).obj J).obj l) :
    (faceTrace cornerBoundary squareFace squareFace_mem).Mem (l := l)
      (((mapSpace.corepMap squareTop).app J).app l a) := by
  change labelledFace (squareFace ≫ squareTop ≫ a) ∈ cornerBoundary
  rw [← Category.assoc, squareFace_top, Category.assoc]
  exact cornerBoundary.lower (labelledFace_comp_le topTriangle _) topTriangle_mem_cornerBoundary

/-- The top of the square, as a face of the boundary, is the long edge of the triangle. -/
theorem faceTraceMap_squareTop :
    Sub.lift (mapSpace.corepMap squareTop) (faceTrace cornerBoundary squareFace squareFace_mem)
        (fun a ↦ squareTop_mem a) ≫ faceTraceMap cornerBoundary squareFace squareFace_mem =
      mapSpace.corepMap (triangleEdge 1) ≫
        faceMap topTriangle topTriangle_mem_cornerBoundary := by
  ext d l a
  exact Subtype.ext ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ a) squareFace_top).trans (Category.assoc _ _ _)))

/-- The boundary of the square is its base and its top. -/
theorem mem_base_or_top (a : ((mapSpace.corep (op (DualPart.cellIndex 1 1))).obj J).obj l)
    (ha : (faceTrace cornerBoundary squareFace squareFace_mem).Mem a) :
    (faceTrace cornerBase squareFace squareFace_mem).Mem a ∨
      ∃ b, ((mapSpace.corepMap squareTop).app J).app l b = a := by
  change labelledFace (squareFace ≫ a) ∈ cornerBase ∨ _
  by_cases h : ({1, 3} : Finset (Fin 4)) ⊆ (labelledFace (squareFace ≫ a)).1 0 ∧
      ({1} : Finset (Fin 3)) ⊆ (labelledFace (squareFace ≫ a)).1 1
  · obtain ⟨⟨⟨-, hb⟩, -⟩, hbd⟩ := ha
    obtain ⟨b, hb'⟩ := exists_topEdge_comp (lo := 1) (hi := 3) (by decide) (squareFace ≫ a)
      (fun v hv ↦ by
        obtain ⟨q, hq⟩ := (mem_labelledFace_iff _ 0 v).1 hv
        exact hq ▸ (by decide : ∀ u : Fin 2,
          (SimplexCategory.mkOfLe (n := 3) 1 3 (Fin.le_last 1)).toOrderHom u ∈
            ({1, 3} : Finset (Fin 4))) _)
      ((by decide : ∀ s : Finset (Fin 3), s ⊆ {0, 1} → {1} ⊆ s → ¬({0, 1} ⊆ s) → s ⊆ {1}) _ hb
        h.2 fun e ↦ hbd ⟨zero_mem_labelledFace _, h.1, e⟩)
    refine Or.inr ⟨b, squareFace_comp_injective _ _ ?_⟩
    refine Eq.trans ?_ hb'
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ b) ?_)
    exact Quiver.Hom.unop_inj (funext fun i ↦ match i with
      | 0 => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun (_ : Fin 2) ↦ rfl))
      | 1 => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun (_ : Fin 1) ↦ rfl)))
  · have h₂ : (2 : Fin 4) ∉ (labelledFace (squareFace ≫ a)).1 0 := fun e ↦ by
      obtain ⟨q, hq⟩ := (mem_labelledFace_iff _ 0 _).1 e
      exact (by decide : ∀ v : Fin 2,
        (SimplexCategory.mkOfLe (n := 3) 1 3 (Fin.le_last 1)).toOrderHom v ≠ 2) _ hq
    have hs : labelledFace (squareFace ≫ a) ∈ CobordismLow.Local.cornerSides :=
      ⟨ha, fun e ↦ h e.2⟩
    exact Or.inl ⟨⟨hs, fun e ↦ h₂ (e.2.1 (Finset.mem_insert_self _ _))⟩, hs,
      fun e ↦ h₂ (e.2.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))⟩

/-- The top of the square is injective. -/
theorem squareTop_injective :
    Function.Injective (((mapSpace.corepMap squareTop).app J).app l) := fun _ _ e ↦
  Quiver.Hom.unop_inj (funext fun i ↦ match i with
    | 0 => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun q ↦
        congrArg (fun f ↦ (f.unop 0).toOrderHom q) e))
    | 1 => SimplexCategory.isTerminalZero.hom_ext _ _)

/-- The base of the top is at the outer vertices of the triangle. -/
theorem outerVertices_of_base (a : ((mapSpace.corep (op (DualPart.cellIndex 1 0))).obj J).obj l)
    (ha : (Sub.preimage (mapSpace.corepMap squareTop)
      (faceTrace cornerBase squareFace squareFace_mem)).Mem a) :
    outerVertices.Mem (((mapSpace.corepMap (triangleEdge 1)).app J).app l a) := by
  have h : labelledFace (squareFace ≫ squareTop ≫ a) ∈ outerBase :=
    baseTrace_le_outer _ ha
  rw [← Category.assoc, squareFace_top, Category.assoc] at h
  obtain ⟨i, b, hb⟩ := (faceTrace_outer_top (l := l) (triangleEdge 1 ≫ a)).1 h
  match i, hb with
  | 0, hb => exact Or.inl ⟨b, hb⟩
  | 1, hb => exact Or.inr ⟨b, hb⟩

section Generic

variable {i : ℕ} {X : Local.Diagram (i + 2)} {x : NUpleSimplicialSpace.Obj X} {M M' : SSet.{0}}
  {A : Local.Diagram (i + 2)} {r : M ⟶ mapSpace A X}

/-- Boundaries with a triangle read through a cube are read on the top of the square through the
cube over the long edge. -/
theorem precomp_squareTop_basedEmb
    {g : M ⟶ mapSpace (shape cornerBoundary).toDiagram (basedPlane i X x)}
    {e : M ⟶ mapSpace (mapSpace.corep (op (DualPart.cellIndex 2 0))) (basedPlane i X x)}
    (hg : g ≫ mapSpace.precomp (faceMap topTriangle topTriangle_mem_cornerBoundary) _ = e)
    {h : (cube i).obj (mapSpace.corep (op (DualPart.cellIndex 2 0))) ⟶ A}
    (he : e ≫ basedEmb i X x _ = r ≫ mapSpace.precomp h X) :
    g ≫ mapSpace.precomp (faceTraceMap cornerBoundary squareFace squareFace_mem) _ ≫
        mapSpace.precomp (Sub.lift (mapSpace.corepMap squareTop)
          (faceTrace cornerBoundary squareFace squareFace_mem) (fun a ↦ squareTop_mem a)) _ ≫
        basedEmb i X x _ =
      r ≫ mapSpace.precomp ((cube i).map (mapSpace.corepMap (triangleEdge 1)) ≫ h) X := by
  rw [← Category.assoc (mapSpace.precomp _ _), ← mapSpace.precomp_comp, faceTraceMap_squareTop,
    mapSpace.precomp_comp, Category.assoc, reassoc_of% hg, ← basedEmb_precomp, reassoc_of% he,
    ← mapSpace.precomp_comp]

/-- The boundary of the cell, from based sides given by restriction along a member. -/
theorem cellBoundary_of_sides
    {g : M ⟶ mapSpace (shape cornerBoundary).toDiagram (basedPlane i X x)}
    {hg : g ≫ mapSpace.precomp (shapeMap (outerBase_le_left.trans
        (CobordismLow.Local.cornerLeft_le.trans CobordismLow.Local.cornerSides_le)))
          (basedPlane i X x) =
      SSet.const (constVertex (shape outerBase).toDiagram (basedPoint i X x))}
    {t : M ⟶ basedWithin (cubeSides_mono i baseTrace_le) X x}
    (ht : boundarySquare g hg ≫ (cubeWithinIso i baseTrace_le X x).hom = t)
    {h : (cubeSides i (faceTrace cornerBoundary squareFace squareFace_mem)).toDiagram ⟶ A}
    (hr : t ≫ pullback.fst _ _ = r ≫ mapSpace.precomp h X) :
    cellBoundary g hg = r ≫ mapSpace.precomp (squareBoundary i ≫ h) X := by
  rw [cellBoundary, traceToBoundary, ← Category.assoc, ht, ← Category.assoc, hr, Category.assoc,
    ← mapSpace.precomp_comp]

end Generic

variable (c m : ℕ)

/-- The whole sphere, on the cube over the square. -/
def sphereSquare : (cube (c + 1 + m)).obj (mapSpace.corep (op (DualPart.cellIndex 1 1))) ⟶
    forgetTime (c + 1) (m + 1) ⋙ Labelled (pathStart (spherePlane c (m + 1))) :=
  (cube (c + 1 + m)).map (mapSpace.corepMap squareLongEdge) ≫
    cubeElement (c + 1 + m) (sphereElement c m)

/-- On the top it is the sphere on the long edge. -/
theorem cube_squareTop_sphereSquare :
    (cube (c + 1 + m)).map (mapSpace.corepMap squareTop) ≫ sphereSquare c m =
      (cube (c + 1 + m)).map (mapSpace.corepMap (triangleEdge 1)) ≫
        cubeElement (c + 1 + m) (sphereElement c m) := by
  rw [sphereSquare, ← Category.assoc, ← Functor.map_comp, ← squareLongEdge_top]
  refine congrArg (fun f ↦ (cube (c + 1 + m)).map f ≫ _) ?_
  ext d l a
  exact (Category.assoc squareLongEdge squareTop a).symm

/-- Empty tangles on the intervals. -/
abbrev emptiedSphere :
    forgetTime (c + 1) (m + 1) ⋙ Labelled (pathStart (spherePlane c (m + 1))) ⟶
      forgetTime (c + 1) (m + 1) ⋙ Labelled (pathStart (spherePlane c (m + 1))) :=
  sphereIntervals c m ≫ emptySphereSlices c m

/-- The whole sphere is empty on the sides of the cube over the outer vertices. -/
theorem emptiedSphere_cubeElement {d : (Fin (c + 1 + m + 2) → SimplexCategory)ᵒᵖ}
    {l : SimplexCategoryᵒᵖ}
    (w : (((cube (c + 1 + m)).obj (mapSpace.corep (op (DualPart.cellIndex 2 0)))).obj d).obj l)
    (hw : (cubeSides (c + 1 + m) outerVertices).Mem w) :
    ((emptiedSphere c m).app d).app l
        (((cubeElement (c + 1 + m) (sphereElement c m)).app d).app l w) =
      ((cubeElement (c + 1 + m) (sphereElement c m)).app d).app l w := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
    (sphere_sides_to_base c m) d) l) ⟨w, hw⟩
  simp only [NatTrans.comp_app] at h ⊢
  exact h

/-- On the base of the top it is empty. -/
theorem emptiedSphere_sphereSquare {d : (Fin (c + 1 + m + 2) → SimplexCategory)ᵒᵖ}
    {l : SimplexCategoryᵒᵖ}
    (w : (((cube (c + 1 + m)).obj (mapSpace.corep (op (DualPart.cellIndex 1 1)))).obj d).obj l)
    (hz : (cubeSides (c + 1 + m) (faceTrace cornerBase squareFace squareFace_mem)).Mem w)
    (hy : (Sub.range ((cube (c + 1 + m)).map (mapSpace.corepMap squareTop))).Mem w) :
    ((emptiedSphere c m).app d).app l (((sphereSquare c m).app d).app l w) =
      ((sphereSquare c m).app d).app l w := by
  obtain ⟨y, rfl⟩ := hy
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
    (cube_squareTop_sphereSquare c m) d) l) y
  refine ((congrArg (((emptiedSphere c m).app d).app l) e).trans ?_).trans e.symm
  exact emptiedSphere_cubeElement c m _ (cubeSides_mem (c + 1 + m)
    (mapSpace.corepMap (triangleEdge 1)) (S := outerVertices)
    (fun a ha ↦ outerVertices_of_base a ha) y
    ((cubeSides_preimage_map_iff (c + 1 + m) _ y).2 hz))

/-- **The member on the sides of the cube over the square.** -/
def sphereSides :
    (cubeSides (c + 1 + m) (faceTrace cornerBoundary squareFace squareFace_mem)).toDiagram ⟶
      forgetTime (c + 1) (m + 1) ⋙ Labelled (pathStart (spherePlane c (m + 1))) :=
  replaceOn
    (Sub.preimage (cubeSides (c + 1 + m) _).ι
      (cubeSides (c + 1 + m) (faceTrace cornerBase squareFace squareFace_mem)))
    ((cubeSides (c + 1 + m) _).ι ≫ sphereSquare c m) (emptiedSphere c m)
    (Sub.preimage (cubeSides (c + 1 + m) _).ι
      (Sub.range ((cube (c + 1 + m)).map (mapSpace.corepMap squareTop))))
    (fun z ↦ cubeSides_cover_map (c + 1 + m) _ mem_base_or_top z.1 z.2)
    (fun z hz hz' ↦ emptiedSphere_sphereSquare c m z.1 hz hz')

/-- On the top the member is the sphere on the long edge. -/
theorem lift_squareTop_sphereSides :
    Sub.lift ((cube (c + 1 + m)).map (mapSpace.corepMap squareTop))
        (cubeSides (c + 1 + m) (faceTrace cornerBoundary squareFace squareFace_mem))
        (fun y ↦ cubeSides_map_mem (c + 1 + m) _ (fun a ↦ squareTop_mem a) y) ≫ sphereSides c m =
      (cube (c + 1 + m)).map (mapSpace.corepMap (triangleEdge 1)) ≫
        cubeElement (c + 1 + m) (sphereElement c m) := by
  rw [← cube_squareTop_sphereSquare]
  ext d l y
  exact replaceValue_of_mem
    (R := Sub.preimage (cubeSides (c + 1 + m) _).ι
      (Sub.range ((cube (c + 1 + m)).map (mapSpace.corepMap squareTop))))
    (fun z hz hz' ↦ emptiedSphere_sphereSquare c m z.1 hz hz') _ ⟨y, rfl⟩

/-- **The member on the boundary of the cell.** -/
def sphereMember :
    HigherCat.representableBoundary.{0} (HigherCat.cellIndex (c + 1 + m + 2) (c + 1 + m + 2)) ⟶
      forgetTime (c + 1) (m + 1) ⋙ Labelled (pathStart (spherePlane c (m + 1))) :=
  squareBoundary (c + 1 + m) ≫ sphereSides c m

variable (X : Local.Diagram (c + 1 + m + 2)) (x : NUpleSimplicialSpace.Obj X)

/-- The boundaries of caps read from the sphere are based on the bottom and the outer sides. -/
theorem sphereBoundary_base :
    sphereBoundary c m X x ≫ mapSpace.precomp (shapeMap (outerBase_le_left.trans
        (CobordismLow.Local.cornerLeft_le.trans CobordismLow.Local.cornerSides_le)))
          (basedPlane (c + 1 + m) X x) =
      SSet.const (constVertex (shape outerBase).toDiagram (basedPoint (c + 1 + m) X x)) :=
  faceLift_base _ _ _ _ (eq_const_outer_top _ (sphereValue_base c m X x))

/-- The triangle of the boundary is the value at the split sphere. -/
theorem sphereBoundary_faceMap :
    sphereBoundary c m X x ≫
        mapSpace.precomp (faceMap topTriangle topTriangle_mem_cornerBoundary) _ =
      basedReading outerVertices (cubeElement (c + 1 + m) (sphereElement c m)) _
        (sphere_sides_to_base c m) X x :=
  (cancel_mono (mapSpace.evalCorep _ _).hom).1
    ((Category.assoc _ _ _).trans (boundaryReading_faceEval _))

/-- The member as a map out of the sides, based over the base. -/
def sphereTrace : basedSphere c m X x ⟶
    basedWithin (cubeSides_mono (c + 1 + m) baseTrace_le) X x :=
  pullback.map _ _ _ _ (mapSpace.precomp (sphereSides c m) X) (𝟙 _)
    (mapSpace.precomp ((cubeSides (c + 1 + m)
      (faceTrace cornerBase squareFace squareFace_mem)).ι ≫ sphereSquare c m ≫
        sphereIntervals c m) X)
    (by
      rw [← mapSpace.precomp_comp, ← mapSpace.precomp_comp]
      refine congrArg (mapSpace.precomp · X) ?_
      exact Eq.trans (by simp only [emptiedSphere, Category.assoc])
        (homOfLE_replaceOn (cubeSides_mono (c + 1 + m) baseTrace_le)
          (G := sphereSquare c m) (p := emptiedSphere c m)
          (R := Sub.preimage (cubeSides (c + 1 + m) _).ι
            (Sub.range ((cube (c + 1 + m)).map (mapSpace.corepMap squareTop))))
          (fun z ↦ cubeSides_cover_map (c + 1 + m) _ mem_base_or_top z.1 z.2)
          (fun z hz hz' ↦ emptiedSphere_sphereSquare c m z.1 hz hz')).symm)
    (by rw [Category.id_comp, const_constVertex_precomp])

/-- Its maps are restriction along the member. -/
theorem sphereTrace_fst :
    sphereTrace c m X x ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ mapSpace.precomp (sphereSides c m) X :=
  pullback.lift_fst _ _ _

/-- The based sides of the boundary read from the sphere are those of the member. -/
theorem boundarySquare_sphereBoundary :
    boundarySquare (sphereBoundary c m X x) (sphereBoundary_base c m X x) ≫
      (cubeWithinIso (c + 1 + m) baseTrace_le X x).hom = sphereTrace c m X x := by
  have : IsIso (withinRestrict (mapSpace.corepMap squareTop) baseTrace_le
      (fun a ↦ squareTop_mem a)
      (S := Sub.preimage (mapSpace.corepMap squareTop)
        (faceTrace cornerBase squareFace squareFace_mem))
      (fun _ ↦ Iff.rfl) (basedPlane (c + 1 + m) X x) (basedPoint (c + 1 + m) X x)) :=
    isIso_withinRestrict _ _ _ _ _ _ mem_base_or_top (fun {_ _} ↦ squareTop_injective)
  have := isIso_withinRestrict_cube (c + 1 + m) (mapSpace.corepMap squareTop) baseTrace_le
    (fun a ↦ squareTop_mem a) X x
  refine (cancel_mono (withinRestrict ((cube (c + 1 + m)).map (mapSpace.corepMap squareTop))
    (cubeSides_mono (c + 1 + m) baseTrace_le)
    (fun z ↦ cubeSides_map_mem (c + 1 + m) _ (fun a ↦ squareTop_mem a) z)
    (fun z ↦ cubeSides_preimage_map_iff (c + 1 + m) _ z) X x)).1 ?_
  rw [Category.assoc, ← cubeWithinIso_withinRestrict (c + 1 + m) (mapSpace.corepMap squareTop)
    baseTrace_le (fun a ↦ squareTop_mem a) X x]
  refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  simp only [withinRestrict, pullback.map, Category.assoc, cubeBasedIso_hom_fst,
    pullback.lift_fst, pullback.lift_fst_assoc]
  rw [← Category.assoc (sphereTrace c m X x), sphereTrace_fst, Category.assoc]
  rw [← Category.assoc (boundarySquare _ _),
    show boundarySquare (sphereBoundary c m X x) (sphereBoundary_base c m X x) ≫
        pullback.fst (mapSpace.precomp (Sub.homOfLE baseTrace_le) (basedPlane (c + 1 + m) X x))
          (SSet.const (constVertex (faceTrace cornerBase squareFace squareFace_mem).toDiagram
            (basedPoint (c + 1 + m) X x))) =
      sphereBoundary c m X x ≫ mapSpace.precomp (faceTraceMap cornerBoundary squareFace
        squareFace_mem) (basedPlane (c + 1 + m) X x) from pullback.lift_fst _ _ _, Category.assoc]
  refine (precomp_squareTop_basedEmb (sphereBoundary_faceMap c m X x)
    (basedReading_basedEmb _ _ _ _ X x)).trans ?_
  rw [← mapSpace.precomp_comp]
  refine congrArg (fun f ↦ pullback.fst _ _ ≫ mapSpace.precomp f X) ?_
  exact (lift_squareTop_sphereSides c m).symm

/-- **The boundary of the cell read from the sphere is restriction along the member.** -/
theorem cellBoundary_sphereBoundary :
    cellBoundary (sphereBoundary c m X x) (sphereBoundary_base c m X x) =
      pullback.fst _ _ ≫ mapSpace.precomp (sphereMember c m) X :=
  cellBoundary_of_sides (boundarySquare_sphereBoundary c m X x) (sphereTrace_fst c m X x)

end TangleGeneral.Values
