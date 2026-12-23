/-
The classes of 1-morphisms of the homotopy bicategory of a complete space.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.AdjointPairs
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.MarkedComparison
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.CellValues
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Pointed.Products

/-!
# Classes of 1-morphisms between marks of objects

In a complete space every 1-morphism of the homotopy bicategory between the marks of two objects
is the image of an arrow, unique up to paths. Its class is a morphism of the homotopy category. It
depends only on the isomorphism class of the 1-morphism, carries composites to composites and
commutes with maps of complete spaces, and every isomorphism is the class of an equivalence.

* `BraidedDualizability.FramedPart.markedClass`: the class.
* `BraidedDualizability.FramedPart.markedClass_comp`, `markedClass_map`: functoriality.
* `BraidedDualizability.FramedPart.nonempty_iso_of_markedClass_eq`: classes detect isomorphisms.
* `BraidedDualizability.FramedPart.exists_equivalence_markedClass`: isomorphisms are classes.
-/

noncomputable section

universe v

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

namespace BraidedDualizability.FramedPart

open Reading

variable {n : ℕ} {X : NUpleSimplicialSpace.{v} (n + 2)} (hX : IsCompleteNFoldSegal X)
  {a b c : levelHomotopyBicat hX.1.1} {x y z : X.Obj}

/-- A 1-morphism between marks of objects is the image of an arrow. -/
theorem exists_classArrow (hx : markedObj hX x = a) (hy : markedObj hX y = b) (f : a ⟶ b) :
    ∃ g : (X.homSpace x y).Obj, ∀ f' : markedObj hX x ⟶ markedObj hX y, f'.edge = f.edge →
      Nonempty ((markedHom hX x y).obj (hoCat.mk g) ≅ f') := by
  subst hx hy
  have := essSurj_markedHom hX x y
  obtain ⟨g, hg⟩ := hoCat.mk_bijective.2 ((markedHom hX x y).objPreimage f)
  refine ⟨g, fun f' h => ?_⟩
  obtain rfl := FFT.markedArr_ext h
  exact ⟨(markedHom hX x y).mapIso (eqToIso hg) ≪≫ (markedHom hX x y).objObjPreimageIso _⟩

/-- The class of a 1-morphism between marks of objects. -/
def markedClass (hx : markedObj hX x = a) (hy : markedObj hX y = b) (f : a ⟶ b) :
    hoCat.mk x ⟶ hoCat.mk y :=
  hoCat.homMk (exists_classArrow hX hx hy f).choose

/-- An arrow whose image is isomorphic to the 1-morphism has its class. -/
theorem markedClass_eq_homMk (hx : markedObj hX x = a) (hy : markedObj hX y = b) {f : a ⟶ b}
    {f' : markedObj hX x ⟶ markedObj hX y} (he : f'.edge = f.edge) {g : (X.homSpace x y).Obj}
    (i : (markedHom hX x y).obj (hoCat.mk g) ≅ f') : markedClass hX hx hy f = hoCat.homMk g := by
  obtain ⟨j⟩ := (exists_classArrow hX hx hy f).choose_spec f' he
  exact FFT.homMk_eq_of_hom_iso (markedComparison hX) (j ≪≫ i.symm)

/-- The class is that of an arrow with an isomorphic image. -/
theorem exists_markedClass_eq (hx : markedObj hX x = a) (hy : markedObj hX y = b) (f : a ⟶ b) :
    ∃ g : (X.homSpace x y).Obj, markedClass hX hx hy f = hoCat.homMk g ∧
      ∀ f' : markedObj hX x ⟶ markedObj hX y, f'.edge = f.edge →
        Nonempty ((markedHom hX x y).obj (hoCat.mk g) ≅ f') :=
  ⟨_, rfl, (exists_classArrow hX hx hy f).choose_spec⟩

/-- Isomorphic 1-morphisms have one class. -/
theorem markedClass_congr (hx : markedObj hX x = a) (hy : markedObj hX y = b) {f f' : a ⟶ b}
    (i : f ≅ f') : markedClass hX hx hy f = markedClass hX hx hy f' := by
  subst hx hy
  obtain ⟨g, hg, h⟩ := exists_markedClass_eq hX rfl rfl f'
  obtain ⟨j⟩ := h f' rfl
  exact (markedClass_eq_homMk hX rfl rfl rfl (j ≪≫ i.symm)).trans hg.symm

/-- The class of a composite is the composite of the classes. -/
theorem markedClass_comp (hx : markedObj hX x = a) (hy : markedObj hX y = b)
    (hz : markedObj hX z = c) (f : a ⟶ b) (g : b ⟶ c) :
    markedClass hX hx hz (f ≫ g) = markedClass hX hx hy f ≫ markedClass hX hy hz g := by
  subst hx hy hz
  obtain ⟨u, hu, h⟩ := exists_markedClass_eq hX rfl rfl f
  obtain ⟨w, hw, h'⟩ := exists_markedClass_eq hX rfl rfl g
  obtain ⟨i⟩ := h f rfl
  obtain ⟨j⟩ := h' g rfl
  obtain ⟨r, hr, ⟨e⟩⟩ := FFT.exists_hom_comp_iso (markedComparison hX) u w
  rw [hu, hw, ← hr]
  exact markedClass_eq_homMk hX rfl rfl rfl
    (e ≪≫ Bicategory.whiskerRightIso i _ ≪≫ Bicategory.whiskerLeftIso _ j)

/-- The class of an identity is the identity. -/
theorem markedClass_id (hx : markedObj hX x = a) : markedClass hX hx hx (𝟙 a) = 𝟙 _ := by
  subst hx
  obtain ⟨i⟩ := nonempty_iso_id_markedHom_idHom hX x
  rw [markedClass_eq_homMk hX rfl rfl rfl i, hoCat.homMk_idHom]

/-- The class of an equivalence, as an isomorphism. -/
def markedClassIso (hx : markedObj hX x = a) (hy : markedObj hX y = b)
    (u : Bicategory.Equivalence a b) : hoCat.mk x ≅ hoCat.mk y where
  hom := markedClass hX hx hy u.hom
  inv := markedClass hX hy hx u.inv
  hom_inv_id := by
    rw [← markedClass_comp, markedClass_congr hX hx hx u.unit.symm, markedClass_id]
  inv_hom_id := by
    rw [← markedClass_comp, markedClass_congr hX hy hy u.counit, markedClass_id]

/-- 1-morphisms with one class are isomorphic. -/
theorem nonempty_iso_of_markedClass_eq (hx : markedObj hX x = a) (hy : markedObj hX y = b)
    {f f' : a ⟶ b} (h : markedClass hX hx hy f = markedClass hX hx hy f') : Nonempty (f ≅ f') := by
  subst hx hy
  obtain ⟨g, hg, hf⟩ := exists_markedClass_eq hX rfl rfl f
  obtain ⟨g', hg', hf'⟩ := exists_markedClass_eq hX rfl rfl f'
  obtain ⟨i⟩ := hf f rfl
  obtain ⟨i'⟩ := hf' f' rfl
  obtain ⟨j⟩ := Reading.nonempty_iso_of_homMk_eq hX ((hg.symm.trans h).trans hg')
  exact ⟨i.symm ≪≫ (markedHom hX _ _).mapIso j ≪≫ i'⟩

/-- The class depends only on the objects and the edge. -/
theorem eqToHom_comp_markedClass {x' : X.Obj} (e : x' = x) {a' : levelHomotopyBicat hX.1.1}
    {hx : markedObj hX x = a} {hy : markedObj hX y = b} (hx' : markedObj hX x' = a') {f : a ⟶ b}
    {f' : a' ⟶ b} (he : f'.edge = f.edge) :
    eqToHom (congrArg hoCat.mk e) ≫ markedClass hX hx hy f = markedClass hX hx' hy f' := by
  subst e hx hy hx'
  obtain rfl := FFT.markedArr_ext he
  exact Category.id_comp _

/-- Every isomorphism is the class of an equivalence. -/
theorem exists_equivalence_markedClass (hx : markedObj hX x = a) (hy : markedObj hX y = b)
    (i : hoCat.mk x ≅ hoCat.mk y) :
    ∃ u : Bicategory.Equivalence a b, markedClassIso hX hx hy u = i := by
  subst hx hy
  obtain ⟨g, hg, w, ⟨η⟩, ⟨ε⟩⟩ := exists_invertible_markedHom hX i
  refine ⟨Bicategory.Equivalence.mkOfAdjointifyCounit η ε, Iso.ext ?_⟩
  exact (markedClass_eq_homMk hX rfl rfl rfl (Iso.refl _)).trans hg

/-- Maps of complete spaces carry classes to classes. -/
theorem markedClass_map {X' : NUpleSimplicialSpace.{v} (n + 2)} (hX' : IsCompleteNFoldSegal X')
    (φ : X ⟶ X') {a' b' : levelHomotopyBicat hX'.1.1} (hx : markedObj hX x = a)
    (hy : markedObj hX y = b) (hx' : markedObj hX' (objMap φ x) = a')
    (hy' : markedObj hX' (objMap φ y) = b') {f : a ⟶ b} {f' : a' ⟶ b'}
    (he : f'.edge = mapPoint (Bridge.pinnedMap (cellsMap 1 φ)) f.edge) :
    markedClass hX' hx' hy' f' = (hoCat.map φ).map (markedClass hX hx hy f) := by
  subst hx hy hx' hy'
  obtain ⟨g, hg, h⟩ := exists_markedClass_eq hX rfl rfl f
  obtain ⟨i⟩ := h f rfl
  let F := pinnedMarkMap (cellsMap 1 φ) (fun a => hX.1.1.isSegalSpace_cells_row (by omega) a)
    (fun b => hX.1.1.isSegalSpace_cells_column one_pos (by omega) b)
    (fun a => hX'.1.1.isSegalSpace_cells_row (by omega) a)
    (fun b => hX'.1.1.isSegalSpace_cells_column one_pos (by omega) b)
  let j : ((markedHom hX x y).obj (hoCat.mk g)).point ≅ f.point :=
    ⟨i.hom, i.inv, i.hom_inv_id, i.inv_hom_id⟩
  have : IsIso (F.cell j.hom) :=
    (isMarked_levelCells hX.1.1).isPinned.isIso_mapCell (isMarked_levelCells hX'.1.1).isPinned
      F.space _
  refine (markedClass_eq_homMk hX' rfl rfl rfl (g := objMap (homSpaceMap φ x y) g) (f' := f')
    (isoOfCell (eqToIso (congrArg HoPoint.mk (mapPoint_edge_markedHom hX hX' φ g).symm) ≪≫
      @asIso _ _ _ _ (F.cell j.hom) this ≪≫ eqToIso (congrArg HoPoint.mk he.symm)))).trans ?_
  rw [hg, hoCat.map_map_homMk]

end BraidedDualizability.FramedPart

end
