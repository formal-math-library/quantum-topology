import Canon.TangleGeneral.Assembly.Proofs.StepPoleCell
import Canon.TangleGeneral.Values.Proofs.Pointed.CornerGlue
import Canon.TangleGeneral.Assembly.Proofs.StepCornerLifts
import Canon.TangleGeneral.Assembly.Proofs.StepMemberPaths

/-!
# The boundary of the corner over the boundary sphere

The corner flattens onto the triangle on its top, so the boundary of a cap read from a theory on
the labelled sphere is, as a map out of the cube over the boundary of the corner, restriction along
one member: the split sphere on the triangle, and empty tangles with these intervals on the bottom
and the outer sides.  A homotopy of members gives a homotopy of boundaries of the corner, over
that of boundaries of the cell when its restriction to the sides of the square is over one there.

## Main definitions

* `TangleGeneral.Values.sphereCornerMember c m`: the member.
* `TangleGeneral.Values.cornerPath`: the homotopy of boundaries of the corner.

## Main results

* `TangleGeneral.Values.sphereBoundary_basedEmb`: **the boundary is restriction along the member.**
* `TangleGeneral.Values.cornerPath_restrict`: over the homotopy of boundaries of the cell.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat HigherBord HigherTangle
open TangleGeneral.Local TangleGeneral.Labels TangleGeneral.Slices
open CobordismLow.DimensionTwo (DualPart.cellIndex)
open CobordismLow.Local (pairIndex cornerBoundary)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

/-- **The corner flattened onto the triangle on its top.** -/
abbrev cornerFlat : op (DualPart.cellIndex 2 0) ⟶ op pairIndex :=
  Quiver.Hom.op fun i ↦ match i with
    | 0 => SimplexCategory.σ (0 : Fin 3)
    | 1 => SimplexCategory.const ⦋2⦌ ⦋0⦌ 0

/-- On the triangle it is the identity. -/
theorem cornerFlat_topTriangle : cornerFlat ≫ topTriangle = 𝟙 _ :=
  Quiver.Hom.unop_inj (funext fun i ↦ match i with
    | 0 => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun (x : Fin 3) ↦ by
        fin_cases x <;> rfl))
    | 1 => SimplexCategory.isTerminalZero.hom_ext _ _)

/-- The bottom and the outer sides, in the boundary of the corner. -/
abbrev outerPart : Local.Sub (shape cornerBoundary).toDiagram :=
  Sub.preimage (shape cornerBoundary).ι (shape outerBase)

/-- The outer part of the triangle is at its outer vertices. -/
theorem preimage_topTriangle_outerPart :
    Sub.preimage (faceMap topTriangle topTriangle_mem_cornerBoundary) outerPart ≤
      outerVertices := by
  intro d l a h
  obtain ⟨i, b, hb⟩ := (faceTrace_outer_top (l := l) a).1 h
  match i, hb with
  | 0, hb => exact Or.inl ⟨b, hb⟩
  | 1, hb => exact Or.inr ⟨b, hb⟩

/-- The boundary of the corner is its outer part and the triangle. -/
theorem mem_outerPart_or_topTriangle {d : (Fin 2 → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (z : ((shape cornerBoundary).toDiagram.obj d).obj l) :
    outerPart.Mem z ∨
      ∃ y, ((faceMap topTriangle topTriangle_mem_cornerBoundary).app d).app l y = z :=
  (mem_outerBase_or_topTriangle z.1 z.2).imp id fun ⟨a, ha⟩ ↦ ⟨a, Subtype.ext ha⟩

section Cube

variable (j : ℕ) {W W' : Local.Diagram 2} (φ : W' ⟶ W) {S : Local.Sub W}

/-- The cube over a covered diagram is covered. -/
theorem cube_cover (hcover : ∀ {d : (Fin 2 → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
      (z : (W.obj d).obj l), S.Mem z ∨ ∃ y, (φ.app d).app l y = z)
    {d : (Fin (j + 2) → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (z : (((cube j).obj W).obj d).obj l) :
    (cubeSides j S).Mem z ∨ ∃ y, (((cube j).map φ).app d).app l y = z := by
  induction j with
  | zero => exact hcover z
  | succ j ih =>
    rcases ih z.2 with h | ⟨y, hy⟩
    · exact Or.inl (Or.inr h)
    · exact Or.inr ⟨(z.1, y), Prod.ext rfl hy⟩

end Cube

/-- Families of maps out of a covered diagram agree as soon as they agree on the cover. -/
theorem hom_ext_of_cover {N : ℕ} {W B : Local.Diagram N} (S : Local.Sub W) (φ : B ⟶ W)
    (hcover : ∀ {d : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ} (z : (W.obj d).obj l),
      S.Mem z ∨ ∃ y, (φ.app d).app l y = z)
    {Y : Local.Diagram N} {M : SSet.{0}} {g g' : M ⟶ mapSpace W Y}
    (hS : g ≫ mapSpace.precomp S.ι Y = g' ≫ mapSpace.precomp S.ι Y)
    (hφ : g ≫ mapSpace.precomp φ Y = g' ≫ mapSpace.precomp φ Y) : g = g' := by
  ext l x
  refine NatTrans.ext (funext fun d ↦ SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_)
  obtain ⟨w, q⟩ := z
  rcases hcover w with h | ⟨y, rfl⟩
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      (ConcreteCategory.congr_hom (NatTrans.congr_app hS l) x) d) m)
      ((⟨w, h⟩, q) : ((S.toDiagram ⋙ tensorRight _).obj d).obj m)
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      (ConcreteCategory.congr_hom (NatTrans.congr_app hφ l) x) d) m)
      ((y, q) : ((B ⋙ tensorRight _).obj d).obj m)

/-- Homotopies of members over a homotopy on a part restrict to its homotopy of maps. -/
theorem restrict_precompHomotopy {N : ℕ} {B B' C A : Local.Diagram N} {X : Local.Diagram N}
    {M₀ : SSet.{0}} (p : M₀ ⟶ mapSpace A X) (u : C ⟶ B) (v : C ⟶ B')
    (M : B ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ A) (P : B' ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ A)
    (h : Functor.whiskerRight u (tensorRight Δ[1]) ≫ M =
      Functor.whiskerRight v (tensorRight Δ[1]) ≫ P) :
    (p ▷ Δ[1] ≫ mapSpace.precompHomotopy M X) ≫ mapSpace.precomp u X =
      (p ▷ Δ[1] ≫ mapSpace.precompHomotopy P X) ≫ mapSpace.precomp v X := by
  rw [Category.assoc, Category.assoc, precompHomotopy_precomp, precompHomotopy_precomp, h]

variable (c m : ℕ)

/-- The whole sphere, on the cube over the boundary of the corner. -/
def sphereFlat : (cube (c + 1 + m)).obj (shape cornerBoundary).toDiagram ⟶
    forgetTime (c + 1) (m + 1) ⋙ Labelled (pathStart (spherePlane c (m + 1))) :=
  (cube (c + 1 + m)).map ((shape cornerBoundary).ι ≫ mapSpace.corepMap cornerFlat) ≫
    cubeElement (c + 1 + m) (sphereElement c m)

/-- On the triangle it is the split sphere. -/
theorem cube_topTriangle_sphereFlat :
    (cube (c + 1 + m)).map (faceMap topTriangle topTriangle_mem_cornerBoundary) ≫ sphereFlat c m =
      cubeElement (c + 1 + m) (sphereElement c m) := by
  rw [sphereFlat, ← Category.assoc, ← Functor.map_comp,
    show faceMap topTriangle topTriangle_mem_cornerBoundary ≫ (shape cornerBoundary).ι ≫
        mapSpace.corepMap cornerFlat = 𝟙 _ from ?_, CategoryTheory.Functor.map_id, Category.id_comp]
  ext d l a
  exact (Category.assoc cornerFlat topTriangle a).symm.trans
    ((congrArg (· ≫ a) cornerFlat_topTriangle).trans (Category.id_comp a))

/-- It is empty where the triangle meets the outer part. -/
theorem emptiedSphere_sphereFlat {d : (Fin (c + 1 + m + 2) → SimplexCategory)ᵒᵖ}
    {l : SimplexCategoryᵒᵖ}
    (w : (((cube (c + 1 + m)).obj (shape cornerBoundary).toDiagram).obj d).obj l)
    (hz : (cubeSides (c + 1 + m) outerPart).Mem w)
    (hy : (Sub.range ((cube (c + 1 + m)).map
      (faceMap topTriangle topTriangle_mem_cornerBoundary))).Mem w) :
    ((emptiedSphere c m).app d).app l (((sphereFlat c m).app d).app l w) =
      ((sphereFlat c m).app d).app l w := by
  obtain ⟨y, rfl⟩ := hy
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
    (cube_topTriangle_sphereFlat c m) d) l) y
  refine ((congrArg (((emptiedSphere c m).app d).app l) e).trans ?_).trans e.symm
  exact emptiedSphere_cubeElement c m y (cubeSides_mono (c + 1 + m)
    preimage_topTriangle_outerPart y ((cubeSides_preimage_map_iff (c + 1 + m) _ y).2 hz))

/-- **The member on the cube over the boundary of the corner.** -/
def sphereCornerMember : (cube (c + 1 + m)).obj (shape cornerBoundary).toDiagram ⟶
    forgetTime (c + 1) (m + 1) ⋙ Labelled (pathStart (spherePlane c (m + 1))) :=
  replaceOn (cubeSides (c + 1 + m) outerPart) (sphereFlat c m) (emptiedSphere c m)
    (Sub.range ((cube (c + 1 + m)).map (faceMap topTriangle topTriangle_mem_cornerBoundary)))
    (cube_cover (c + 1 + m) _ mem_outerPart_or_topTriangle)
    (fun z hz hz' ↦ emptiedSphere_sphereFlat c m z hz hz')

/-- On the triangle it is the split sphere. -/
theorem cube_topTriangle_sphereCornerMember :
    (cube (c + 1 + m)).map (faceMap topTriangle topTriangle_mem_cornerBoundary) ≫
        sphereCornerMember c m =
      cubeElement (c + 1 + m) (sphereElement c m) := by
  rw [← cube_topTriangle_sphereFlat]
  refine NatTrans.ext (funext fun d ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun y ↦ ?_)
  exact replaceValue_of_mem
    (R := Sub.range ((cube (c + 1 + m)).map
      (faceMap topTriangle topTriangle_mem_cornerBoundary)))
    (fun z hz hz' ↦ emptiedSphere_sphereFlat c m z hz hz') _ ⟨y, rfl⟩

/-- On the outer part it is empty. -/
theorem cubeSides_sphereCornerMember :
    (cubeSides (c + 1 + m) outerPart).ι ≫ sphereCornerMember c m =
      ((cubeSides (c + 1 + m) outerPart).ι ≫ sphereFlat c m ≫ sphereIntervals c m) ≫
        emptySphereSlices c m := by
  refine NatTrans.ext (funext fun d ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun w ↦ ?_)
  exact if_pos w.2

variable (X : Local.Diagram (c + 1 + m + 2)) (x : NUpleSimplicialSpace.Obj X)

/-- The boundaries read from the sphere are constant on the outer part. -/
theorem sphereBoundary_outerPart :
    sphereBoundary c m X x ≫ mapSpace.precomp outerPart.ι (basedPlane (c + 1 + m) X x) =
      SSet.stdSimplex.isTerminalObj₀.from _ ≫
        (SSet.const (constVertex outerPart.toDiagram (basedPoint (c + 1 + m) X x)) :
          Δ[0] ⟶ _) := by
  rw [show outerPart.ι = Sub.lift (outerPart.ι ≫ (shape cornerBoundary).ι) (shape outerBase)
      (fun z ↦ z.2) ≫ shapeMap outerBase_le_boundary from rfl, mapSpace.precomp_comp,
    ← Category.assoc, sphereBoundary_base, SSet.const_comp, precomp_constVertex, SSet.comp_const]

/-- **The boundary of a cap read from the sphere is restriction along the member.** -/
theorem sphereBoundary_basedEmb :
    sphereBoundary c m X x ≫ basedEmb (c + 1 + m) X x _ =
      pullback.fst _ _ ≫ mapSpace.precomp (sphereCornerMember c m) X := by
  refine hom_ext_of_cover (cubeSides (c + 1 + m) outerPart)
    ((cube (c + 1 + m)).map (faceMap topTriangle topTriangle_mem_cornerBoundary))
    (cube_cover (c + 1 + m) _ mem_outerPart_or_topTriangle) ?_ ?_
  · let κ₀ : Δ[0] ⟶ mapSpace (forgetTime (c + 1) (m + 1) ⋙ IntN ((c + 1) + (m + 1))) X :=
      SSet.const (constVertex _ x)
    have h : sphereBoundary c m X x ≫ basedEmb (c + 1 + m) X x _ =
        pullback.lift (sphereBoundary c m X x) (SSet.stdSimplex.isTerminalObj₀.from _)
            (sphereBoundary_outerPart c m X x) ≫
          (cubeBasedIso (c + 1 + m) outerPart X x).hom ≫ pullback.fst _ _ := by
      rw [cubeBasedIso_hom_fst, pullback.lift_fst_assoc]
    rw [h, Category.assoc, Category.assoc, Category.assoc,
      pullback.condition (f := mapSpace.precomp (cubeSides (c + 1 + m) outerPart).ι X),
      ← mapSpace.precomp_comp, cubeSides_sphereCornerMember, mapSpace.precomp_comp,
      ← Category.assoc (pullback.fst (mapSpace.precomp (emptySphereSlices c m) X) κ₀),
      pullback.condition (f := mapSpace.precomp (emptySphereSlices c m) X) (g := κ₀),
      Category.assoc]
    simp only [κ₀, SSet.const_comp, SSet.comp_const, precomp_constVertex]
  · refine (Category.assoc _ _ _).trans ((congrArg (sphereBoundary c m X x ≫ ·)
      (basedEmb_precomp (c + 1 + m) X x _)).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ basedEmb (c + 1 + m) X x _) (sphereBoundary_faceMap c m X x)).trans
          ((basedReading_basedEmb _ _ _ _ X x).trans ?_))))
    exact ((congrArg (pullback.fst _ _ ≫ ·)
      ((congrArg (mapSpace.precomp · X) (cube_topTriangle_sphereCornerMember c m).symm).trans
        (mapSpace.precomp_comp _ _ X))).trans (Category.assoc _ _ _).symm)

variable
  (M : (cube (c + 1 + m)).obj (shape cornerBoundary).toDiagram ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
    forgetTime (c + 1) (m + 1) ⋙ Labelled (pathStart (spherePlane c (m + 1))))

/-- **The homotopy of boundaries of the corner** given by a homotopy of members. -/
def cornerPath : basedSphere c m X x ⊗ Δ[1] ⟶
    mapSpace ((cube (c + 1 + m)).obj (shape cornerBoundary).toDiagram) X :=
  pullback.fst _ _ ▷ Δ[1] ≫ mapSpace.precompHomotopy M X

variable {M}

/-- Over the homotopy of boundaries of the cell, when the homotopy of members is over that
there. -/
theorem cornerPath_restrict
    {P : HigherCat.representableBoundary.{0}
        (HigherCat.cellIndex (c + 1 + m + 2) (c + 1 + m + 2)) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
      forgetTime (c + 1) (m + 1) ⋙ Labelled (pathStart (spherePlane c (m + 1)))}
    (hM : Functor.whiskerRight ((cube (c + 1 + m)).map
        (faceTraceMap cornerBoundary squareFace squareFace_mem)) (tensorRight Δ[1]) ≫ M =
      Functor.whiskerRight (sidesInBoundary (c + 1 + m)) (tensorRight Δ[1]) ≫ P) :
    cornerPath c m X x M ≫ mapSpace.precomp ((cube (c + 1 + m)).map
        (faceTraceMap cornerBoundary squareFace squareFace_mem)) X =
      ((pullback.fst (mapSpace.precomp (emptySphereSlices c m) X)
          (SSet.const (constVertex _ x) : Δ[0] ⟶ _)) ▷ Δ[1] ≫ mapSpace.precompHomotopy P X) ≫
        mapSpace.precomp (sidesInBoundary (c + 1 + m)) X := by
  exact restrict_precompHomotopy _ _ _ M P hM

/-- Its start is restriction along the start of the homotopy of members. -/
theorem ι₀_cornerPath
    {start : (cube (c + 1 + m)).obj (shape cornerBoundary).toDiagram ⟶
      forgetTime (c + 1) (m + 1) ⋙ Labelled (pathStart (spherePlane c (m + 1)))}
    (h₀ : ∀ d, SSet.ι₀ ≫ M.app d = start.app d) :
    SSet.ι₀ ≫ cornerPath c m X x M = pullback.fst _ _ ≫ mapSpace.precomp start X := by
  rw [cornerPath, SSet.ι₀_comp_assoc, mapSpace.ι₀_precompHomotopy h₀]

/-- **Its end is the boundary of a cap read from the sphere**, when the homotopy of members ends
at the member. -/
theorem ι₁_cornerPath (h₁ : ∀ d, SSet.ι₁ ≫ M.app d = (sphereCornerMember c m).app d) :
    SSet.ι₁ ≫ cornerPath c m X x M =
      sphereBoundary c m X x ≫ basedEmb (c + 1 + m) X x _ := by
  rw [cornerPath, SSet.ι₁_comp_assoc, mapSpace.ι₁_precompHomotopy h₁, sphereBoundary_basedEmb]

end TangleGeneral.Values

end
