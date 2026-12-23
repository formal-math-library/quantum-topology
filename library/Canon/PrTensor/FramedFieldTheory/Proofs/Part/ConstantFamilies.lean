/-
Families of pointed simplices with constant edges.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.Family
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PointedCategory

/-!
# Families with constant edges

The pointed object of a vertex of a family of pointed simplices depends only on the family of its
edges and of the paths at their starts. So at a vertex where both are pulled back it is the image
of the pointed object of the pulled back family.

## Main results

* `BraidedDualizability.FFT.SimplexFamily.pointedObj_chain_eq`
* `BraidedDualizability.FFT.SimplexFamily.pointedObj_chain_comap`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace BraidedDualizability.FFT.SimplexFamily

variable {Y : SimplicialObject (SimplicialObject SSet.{u})} {e : levelPoint Y 0}
  {K K' : SSet.{u}} {n m : ℕ}

/-- Pointed objects with the same object and the same edge are equal. -/
theorem pointedObj_ext {W : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}
    {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {a : MarkedBicat h} {P Q : PointedObj a}
    (ho : P.obj = Q.obj) (hp : P.point.edge = Q.point.edge) : P = Q := by
  obtain ⟨o, p⟩ := P
  obtain ⟨o', p'⟩ := Q
  obtain rfl : o = o' := ho
  obtain rfl : p = p' := markedArr_ext hp
  rfl

/-- The pointed object of a vertex depends only on its edge and the path at the start of that. -/
theorem pointedObj_chain_eq (A : SimplexFamily Y e K n) (B : SimplexFamily Y e K m)
    (h : IsMarked (pinnedMark (powerSpace K Y))) (v : Fin (n + 1)) (w : Fin (m + 1))
    (he : A.edge v = B.edge w) (hs : A.start v = B.start w) :
    (⟨(A.pointed h).chain.obj v, (A.pointed h).chain.point v⟩ :
        PointedObj (h := h) ⟨familyPoint (SSet.const e : K ⟶ _)⟩) =
      ⟨(B.pointed h).chain.obj w, (B.pointed h).chain.point w⟩ := by
  have ht : A.target v = B.target w := congrArg (· ≫ vertexMap Y (1 : Fin 2)) he
  refine pointedObj_ext ?_ ?_
  · refine congrArg MarkedBicat.mk ?_
    exact (markOf_levelMap_pinnedPowerPoint A.simplex A.target A.path A.path_zero A.path_one
      v).trans ((congrArg familyPoint ht).trans
        (markOf_levelMap_pinnedPowerPoint B.simplex B.target B.path B.path_zero B.path_one
          w).symm)
  · exact pinnedPowerPoint_congr (h₀ := A.pointPaths_zero v) (h₁ := A.pointPaths_one v)
      (h₀' := B.pointPaths_zero w) (h₁' := B.pointPaths_one w) he
      (congrArg (fun t => ![SSet.const e, t]) ht)
      (congrArg₂ (fun s t => ![s, t ≫ pathSpace.const _]) hs ht)

/-- A family pulled back along a map of parameters. -/
def comap (A : SimplexFamily Y e K n) (κ : K' ⟶ K) : SimplexFamily Y e K' n where
  simplex := κ ≫ A.simplex
  edge v := κ ≫ A.edge v
  path v := κ ≫ A.path v
  start v := κ ≫ A.start v
  path_zero v := by rw [Category.assoc, Category.assoc, A.path_zero]
  path_one v := by rw [Category.assoc, Category.assoc, A.path_one]
  start_zero v := by rw [Category.assoc, Category.assoc, A.start_zero]
  start_one v := by rw [Category.assoc, ← A.start_one, SSet.comp_const]

/-- A family corresponds to what it pulls back to. -/
theorem isImage_comap (A : SimplexFamily Y e K n) (κ : K' ⟶ K) :
    A.IsImage (A.comap κ) (𝟙 Y) κ (𝟙 _) where
  base := rfl
  simplex := by simp [comap]
  edge v := by
    simp [comap]
  path v := by
    simp [comap]
  start v := by
    simp [comap]

variable {hr : ∀ a, IsSegalSpace ((powerSpace K Y).obj a)}
  {hc : ∀ b, IsSegalSpace (powerSpace K Y ⋙ (evaluation _ _).obj b)}
  {hr' : ∀ a, IsSegalSpace ((powerSpace K' Y).obj a)}
  {hc' : ∀ b, IsSegalSpace (powerSpace K' Y ⋙ (evaluation _ _).obj b)}

/-- The base object of a pulled back family. -/
theorem mapPoint_spaceMap_base (κ : K' ⟶ K) :
    mapPoint (spaceMap (𝟙 Y) κ) (familyPoint (SSet.const e : K ⟶ _)) =
      familyPoint (SSet.const e : K' ⟶ _) := by
  refine Eq.trans (congrArg (((ihom K').map _).app (op ⦋0⦌)) (familyPoint_pre κ _)) ?_
  refine (familyPoint_comp _ _).trans (congrArg familyPoint ?_)
  rw [SSet.comp_const, SSet.const_comp]
  rfl

/-- **At a vertex with pulled back edge, the pointed object is the image of that of the family.** -/
theorem pointedObj_chain_comap (A : SimplexFamily Y e K n) (B : SimplexFamily Y e K' m)
    (κ : K' ⟶ K) (v : Fin (n + 1)) (w : Fin (m + 1))
    (he : B.edge w = κ ≫ A.edge v) (hs : B.start w = κ ≫ A.start v) :
    (mapPointed (pinnedMarkMap (spaceMap (𝟙 Y) κ) hr hc hr' hc')
        (a := (⟨familyPoint (SSet.const e : K ⟶ _)⟩ : MarkedBicat (isMarked_pinned hr hc)))
        (a' := (⟨familyPoint (SSet.const e : K' ⟶ _)⟩ : MarkedBicat (isMarked_pinned hr' hc')))
        (congrArg MarkedBicat.mk (mapPoint_spaceMap_base κ))).obj
        ⟨(A.pointed (isMarked_pinned hr hc)).chain.obj v,
          (A.pointed (isMarked_pinned hr hc)).chain.point v⟩ =
      ⟨(B.pointed (isMarked_pinned hr' hc')).chain.obj w,
        (B.pointed (isMarked_pinned hr' hc')).chain.point w⟩ := by
  have him := (PointedSimplex.chain_image (A.pointed (isMarked_pinned hr hc)) _ _).trans
    (congrArg PointedSimplex.chain (pointed_image (hr := hr) (hc := hc) (hr' := hr') (hc' := hc')
      (isImage_comap A κ)))
  refine Eq.trans ?_ (pointedObj_chain_eq (A.comap κ) B (isMarked_pinned hr' hc') v w he.symm
    hs.symm)
  refine pointedObj_ext ?_ ?_
  · exact congrArg (fun C => ChainData.obj C v) him
  · exact congrArg (fun C => (ChainData.point C v).edge) him

end BraidedDualizability.FFT.SimplexFamily

end
