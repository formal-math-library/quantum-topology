/-
Valid and good marked cells form components.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.BrFusPart.Part.Invariance
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PathMarkEdges
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.Predicates

/-!
# Valid and good marked cells form components

Along an edge of the marked space the cells are cells of paths and the pointings of their sides
are the two ends of pointings of paths. These are valid and good at both ends alike, so the valid
marked 1-cells and the good marked 2-cells are made of components.

* `BraidedDualizability.RigidField.validMarked_congr`, `goodMarked_congr`.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

noncomputable section

universe u v w

open CategoryTheory Bicategory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace PrTensor
open CobordismLow.DimensionTwo.DualPart

namespace BraidedDualizability.FramedPart

/- The marked space is a marked part of a 4-fold space: its dimension is `4` and that of the
general lemmas is `2 + 2`. So the pointings of faces are stated for any space equal to a marked
part. -/

section Named

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)}
  {e : (A.obj (0 : ℕ)).Obj} {Q : SegalGamma ⥤ SSet.{u}} {τ : Q ⟶ pointFibre A e}
  (hA : ∀ m, IsNUpleSegal (A.obj m))
  (hp : ∀ x, IsCovering ((markingsProj (readingMarks (τ := τ) hA)).app x))
  {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)}
  (hC : C = markedPart (repointed A (pointingTarget τ))
    (markingsProj (readingMarks (τ := τ) hA)))
  {m : SegalGamma}

/-- The pointing of a face of a point of a space that is the marked part. -/
def faceArrow {K : Fin (n + 2) → SimplexCategory} (w : ((C.obj m).obj (op K)) _⦋0⦌)
    (v : Fin ((K 1).len + 1)) (i j : Fin ((K 0).len + 1)) (hij : i ≤ j) :
    HoArrow ((pinned ((A.obj m).cells 1)) _⦋1⦌) :=
  markArrow (x := ((m, op (K 0)), op ⦋0⦌)) hA (cellMark hp (hC ▸ w) v) FFT.pointVertexZero i j hij

end Named

section Four

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 4}
  {e : (A.obj (0 : ℕ)).Obj} {Q : SegalGamma ⥤ SSet.{u}} {τ : Q ⟶ pointFibre A e}
  (hA : ∀ m, IsNUpleSegal (A.obj m))
  (hp : ∀ x, IsCovering ((markingsProj (readingMarks (τ := τ) hA)).app x))
  {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 4}
  (hC : C = markedPart (n := 2) (repointed A (pointingTarget τ))
    (markingsProj (readingMarks (τ := τ) hA)))
  {m : SegalGamma}

/-- The pointing of a face at dimension four. -/
def faceArrowFour {K : Fin 4 → SimplexCategory} (w : ((C.obj m).obj (op K)) _⦋0⦌)
    (v : Fin ((K 1).len + 1)) (i j : Fin ((K 0).len + 1)) (hij : i ≤ j) :
    HoArrow ((pinned ((A.obj m).cells 1)) _⦋1⦌) :=
  faceArrow (n := 2) hA hp hC w v i j hij

end Four

end BraidedDualizability.FramedPart

namespace BraidedDualizability.RigidField

open Reading LevelOne FramedPart

/-- A property of vertices that is the same at both ends of every edge is one of components. -/
theorem iff_of_π₀_mk_eq {X : SSet.{u}} {p : X _⦋0⦌ → Prop}
    (hp : ∀ E : X _⦋1⦌, p (X.δ 1 E) ↔ p (X.δ 0 E)) {x y : X _⦋0⦌}
    (h : SSet.π₀.mk x = SSet.π₀.mk y) : p x ↔ p y :=
  iff_of_eq (congrArg (SSet.π₀.lift p fun _ _ e => propext
    ((Iff.of_eq (congrArg p e.src_eq.symm)).trans
      ((hp e.edge).trans (Iff.of_eq (congrArg p e.tgt_eq))))) h)

/-- The initial end of an edge is a face. -/
theorem yonedaEquiv_intervalVertex_zero {X : SSet.{u}} (E : X _⦋1⦌) :
    SSet.yonedaEquiv (intervalVertex 0 ≫ SSet.yonedaEquiv.symm E) = X.δ 1 E := by
  rw [intervalVertex, ← SSet.stdSimplex.δ_one_eq_const, SSet.stdSimplex.δ_comp_yonedaEquiv_symm,
    Equiv.apply_symm_apply]

/-- The final end of an edge is a face. -/
theorem yonedaEquiv_intervalVertex_one {X : SSet.{u}} (E : X _⦋1⦌) :
    SSet.yonedaEquiv (intervalVertex 1 ≫ SSet.yonedaEquiv.symm E) = X.δ 0 E := by
  rw [intervalVertex, ← SSet.stdSimplex.δ_zero_eq_const, SSet.stdSimplex.δ_comp_yonedaEquiv_symm,
    Equiv.apply_symm_apply]

/-- The face at the second vertex is the first vertex. -/
theorem δ_one_eq_const_zero :
    SimplexCategory.δ (1 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 := by
  ext i
  fin_cases i
  rfl

/-- The face at the first vertex is the second vertex. -/
theorem δ_zero_eq_const_one :
    SimplexCategory.δ (0 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 := by
  ext i
  fin_cases i
  rfl

/-- An edge, pushed along two maps, is the image of its simplex. -/
theorem yonedaEquiv_symm_comp_comp {X Y Z : SSet.{u}} (E : X _⦋1⦌) (f : X ⟶ Y) (g : Y ⟶ Z) :
    SSet.yonedaEquiv ((SSet.yonedaEquiv.symm E ≫ f) ≫ g) = (f ≫ g).app (op ⦋1⦌) E := by
  rw [Category.assoc, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]

/-- Along an edge of a space of markings over faces the markings of a face are the ends of a
marked edge over the face's edge. -/
theorem exists_cellMark_markedEdge {n : ℕ} {J : Type w} [Category.{v} J]
    {B : J ⥤ NUpleSimplicialSpace.{u} (n + 2)}
    {F : (simplices (rowObjects B)).Elements ⥤ Type u}
    (hp : ∀ x, IsCovering ((markingsProj F).app x)) {j : J} {K : Fin (n + 2) → SimplexCategory}
    (E : (((markedPart B (markingsProj F)).obj j).obj (op K)) _⦋1⦌) (v : Fin ((K 1).len + 1)) :
    ∃ (z : (simplices (rowObjects B)).obj ((j, op (K 0)), op ⦋1⦌))
      (t : Marks _ F ((j, op (K 0)), op ⦋1⦌) z),
      z = SSet.yonedaEquiv
          ((SSet.yonedaEquiv.symm E ≫ ((markedPartι B (markingsProj F)).app j).app (op K)) ≫
            (B.obj j).map (markFace K v).op) ∧
        cellMark hp ((((markedPart B (markingsProj F)).obj j).obj (op K)).δ 1 E) v =
          (markedSimplices F).map (Prod.mkHom (𝟙 (j, op (K 0)))
            (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) ⟨z, t⟩ ∧
        cellMark hp ((((markedPart B (markingsProj F)).obj j).obj (op K)).δ 0 E) v =
          (markedSimplices F).map (Prod.mkHom (𝟙 (j, op (K 0)))
            (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) ⟨z, t⟩ := by
  obtain ⟨⟨z, t⟩, ht, ht₁, ht₀⟩ := exists_cellMark_edge hp E v
  exact ⟨z, t,
    Eq.trans (show z = _ from ht) (yonedaEquiv_symm_comp_comp E _ _).symm,
    ht₁.symm.trans (congrArg (fun θ => (markedSimplices F).map (Prod.mkHom _ θ) ⟨z, t⟩)
      (congrArg Quiver.Hom.op δ_one_eq_const_zero)),
    ht₀.symm.trans (congrArg (fun θ => (markedSimplices F).map (Prod.mkHom _ θ) ⟨z, t⟩)
      (congrArg Quiver.Hom.op δ_zero_eq_const_one))⟩

/-- At an index of cells the markings of a face are the ends of a marked edge over the edge of
the face, which is written as in `faceElement`. -/
theorem exists_cellMark_faceEdge {n a b : ℕ} {J : Type w} [Category.{v} J]
    {B : J ⥤ NUpleSimplicialSpace.{u} (n + 1 + 1)}
    {F : (simplices (rowObjects B)).Elements ⥤ Type u}
    (hp : ∀ x, IsCovering ((markingsProj F).app x)) {j : J}
    (E : (((markedPart B (markingsProj F)).obj j).obj (op (cellIndex n ⦋a⦌ ⦋b⦌))) _⦋1⦌)
    (v : Fin (b + 1)) (s : Δ[1] ⟶ (B.obj j).obj (op (cellIndex n ⦋a⦌ ⦋b⦌)))
    (hs : s = SSet.yonedaEquiv.symm E ≫ ((markedPartι B (markingsProj F)).app j).app
      (op (cellIndex n ⦋a⦌ ⦋b⦌))) :
    ∃ t : Marks _ F ((j, op ⦋a⦌), op ⦋1⦌) (SSet.yonedaEquiv
        (s ≫ (B.obj j).map (markFace (cellIndex n ⦋a⦌ ⦋b⦌) v).op :
            Δ[1] ⟶ (rowObjects B).obj (j, op ⦋a⦌))),
      cellMark hp ((((markedPart B (markingsProj F)).obj j).obj
          (op (cellIndex n ⦋a⦌ ⦋b⦌))).δ 1 E) v ≍
        (markedSimplices F).map (Prod.mkHom (𝟙 (j, op ⦋a⦌))
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) ⟨_, t⟩ ∧
      cellMark hp ((((markedPart B (markingsProj F)).obj j).obj
          (op (cellIndex n ⦋a⦌ ⦋b⦌))).δ 0 E) v ≍
        (markedSimplices F).map (Prod.mkHom (𝟙 (j, op ⦋a⦌))
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) ⟨_, t⟩ := by
  subst hs
  obtain ⟨z, t, hz, h₀, h₁⟩ := exists_cellMark_markedEdge hp E v
  subst hz
  exact ⟨t, heq_of_eq h₀, heq_of_eq h₁⟩

/-- The marking at an end of a marked edge of simplices, read at that end. The index of the
marking need only be equal to `⦋1⦌`. -/
theorem markArrow_end {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)}
    {e : (A.obj (0 : ℕ)).Obj} {Q : SegalGamma ⥤ SSet.{u}} {τ : Q ⟶ pointFibre A e}
    (hA : ∀ m, IsNUpleSegal (A.obj m)) {m : SegalGamma}
    (z : (simplices (rowObjects (repointed A (pointingTarget τ)))).obj ((m, op ⦋1⦌), op ⦋1⦌))
    (u : Marks _ (readingMarks (τ := τ) hA) ((m, op ⦋1⦌), op ⦋1⦌) z) (i : Fin 2)
    {c : SimplexCategory} (hc : c = ⦋1⦌)
    {t : ((markings (readingMarks (τ := τ) hA)).obj (m, op c)) _⦋0⦌}
    {w w' : Fin (c.len + 1)} {hw : w ≤ w'} (hw₀ : (w : ℕ) = 0) (hw₁ : (w' : ℕ) = 1)
    (ht : t ≍ (markedSimplices (readingMarks (τ := τ) hA)).map
      (Prod.mkHom (𝟙 (m, op ⦋1⦌)) (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op) ⟨z, u⟩) :
    markArrow (x := ((m, op c), op ⦋0⦌)) hA t FFT.pointVertexZero w w' hw =
      markArrow hA ⟨z, u⟩ (SSet.stdSimplex.obj₀Equiv.symm i) (0 : Fin 2) 1 (Fin.zero_le _) := by
  subst hc
  obtain rfl := eq_of_heq ht
  obtain rfl : w = 0 := Fin.ext hw₀
  obtain rfl : w' = 1 := Fin.ext hw₁
  exact markArrow_intervalVertex hA z u i 0 1 hw

/-- The markings of a face along an edge of marked cells are the ends of a pointing of paths. -/
theorem exists_cellMark_pointing {n b : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)}
    {e : (A.obj (0 : ℕ)).Obj} {Q : SegalGamma ⥤ SSet.{u}} {τ : Q ⟶ pointFibre A e}
    (hA : ∀ m, IsNUpleSegal (A.obj m))
    (hc : ∀ x, IsCovering ((markingsProj (readingMarks (τ := τ) hA)).app x)) {m : SegalGamma}
    (E : (((markedPart (repointed A (pointingTarget τ))
      (markingsProj (readingMarks (τ := τ) hA))).obj m).obj (op (cellIndex n ⦋1⦌ ⦋b⦌))) _⦋1⦌)
    (v : Fin (b + 1)) (T : Q ⟶ A ⋙ objectSpace (n + 1)) (hT : T = pointingTarget τ)
    (ι : markedPart (repointed A (pointingTarget τ))
      (markingsProj (readingMarks (τ := τ) hA)) ⟶ repointed A T)
    (hι : HEq ι (markedPartι (repointed A (pointingTarget τ))
      (markingsProj (readingMarks (τ := τ) hA))))
    (s : Δ[1] ⟶ ((repointed A T).obj m).obj (op (cellIndex n ⦋1⦌ ⦋b⦌)))
    (hs : s = SSet.yonedaEquiv.symm E ≫ (ι.app m).app (op (cellIndex n ⦋1⦌ ⦋b⦌)))
    {x y z : MarkedBicat (pathsMarked (cellsRows hA m) (cellsColumns hA m))}
    (p : MarkedArr (pathsMarked (cellsRows hA m) (cellsColumns hA m)) x y)
    (q : MarkedArr (pathsMarked (cellsRows hA m) (cellsColumns hA m)) x z)
    (f : MarkedArr (pathsMarked (cellsRows hA m) (cellsColumns hA m)) y z)
    (hp : p.edge = pointPathPin (s ≫ repointedObjectMap 0 ≫ τ.app m))
    (hq : q.edge = pointPathPin (s ≫ repointedObjectMap 1 ≫ τ.app m))
    (hf : f.edge = rowAt (SimplexCategory.const ⦋0⦌ ⦋b⦌ v) (repointedPathPin s)) :
    ∃ π : FFT.Pointing p q f,
      markArrow (x := ((m, op (cellIndex n ⦋1⦌ ⦋b⦌ 0)), op ⦋0⦌)) hA (cellMark hc
          ((((markedPart (repointed A (pointingTarget τ))
            (markingsProj (readingMarks (τ := τ) hA))).obj m).obj
              (op (cellIndex n ⦋1⦌ ⦋b⦌))).δ 1 E) v) FFT.pointVertexZero (0 : Fin 2) 1
          (Fin.zero_le _) =
        HoPoint.arrow (FFT.mapPointing (endMarkMap (cellsRows hA m) (cellsColumns hA m) 0) π) ∧
      markArrow (x := ((m, op (cellIndex n ⦋1⦌ ⦋b⦌ 0)), op ⦋0⦌)) hA (cellMark hc
          ((((markedPart (repointed A (pointingTarget τ))
            (markingsProj (readingMarks (τ := τ) hA))).obj m).obj
              (op (cellIndex n ⦋1⦌ ⦋b⦌))).δ 0 E) v) FFT.pointVertexZero (0 : Fin 2) 1
          (Fin.zero_le _) =
        HoPoint.arrow (FFT.mapPointing (endMarkMap (cellsRows hA m) (cellsColumns hA m) 1) π) := by
  subst hT
  obtain rfl := eq_of_heq hι
  with_reducible have H := exists_cellMark_faceEdge hc E v s hs
  refine H.elim fun u h => ?_
  with_reducible have hπ := exists_pointing_of_marking hA s v u p q f hp hq hf
  refine hπ.elim fun π hπ => ⟨π, ?_, ?_⟩
  · refine Eq.trans
      (markArrow_end hA _ u 0 (c := cellIndex n ⦋1⦌ ⦋b⦌ 0) rfl rfl rfl h.1) ?_
    with_reducible exact (hπ 0).symm
  · refine Eq.trans
      (markArrow_end hA _ u 1 (c := cellIndex n ⦋1⦌ ⦋b⦌ 0) rfl rfl rfl h.2) ?_
    with_reducible exact (hπ 1).symm

section Named

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)}
  {e : (A.obj (0 : ℕ)).Obj} {Q : SegalGamma ⥤ SSet.{u}} {τ : Q ⟶ pointFibre A e}
  (hA : ∀ m, IsNUpleSegal (A.obj m))
  (hp : ∀ x, IsCovering ((markingsProj (readingMarks (τ := τ) hA)).app x))
  {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)}
  (hC : C = markedPart (repointed A (pointingTarget τ))
    (markingsProj (readingMarks (τ := τ) hA)))
  {m : SegalGamma}

/-- The markings of a face along an edge of cells, over any names of the marked part,
are the ends of a pointing of paths. -/
theorem exists_faceArrow_pointing {b : ℕ}
    (E : ((C.obj m).obj (op (cellIndex n ⦋1⦌ ⦋b⦌))) _⦋1⦌) (v : Fin (b + 1))
    (T : Q ⟶ A ⋙ objectSpace (n + 1)) (hT : T = pointingTarget τ) (ι : C ⟶ repointed A T)
    (hι : HEq ι (markedPartι (repointed A (pointingTarget τ))
      (markingsProj (readingMarks (τ := τ) hA))))
    (s : Δ[1] ⟶ ((repointed A T).obj m).obj (op (cellIndex n ⦋1⦌ ⦋b⦌)))
    (hs : s = SSet.yonedaEquiv.symm E ≫ (ι.app m).app (op (cellIndex n ⦋1⦌ ⦋b⦌)))
    {x y z : MarkedBicat (pathsMarked (cellsRows (n := n) hA m) (cellsColumns (n := n) hA m))}
    (p : MarkedArr (pathsMarked (cellsRows (n := n) hA m) (cellsColumns (n := n) hA m)) x y)
    (q : MarkedArr (pathsMarked (cellsRows (n := n) hA m) (cellsColumns (n := n) hA m)) x z)
    (f : MarkedArr (pathsMarked (cellsRows (n := n) hA m) (cellsColumns (n := n) hA m)) y z)
    (hpe : p.edge = pointPathPin (s ≫ repointedObjectMap 0 ≫ τ.app m))
    (hqe : q.edge = pointPathPin (s ≫ repointedObjectMap 1 ≫ τ.app m))
    (hfe : f.edge = rowAt (SimplexCategory.const ⦋0⦌ ⦋b⦌ v) (repointedPathPin s)) :
    ∃ π : FFT.Pointing p q f,
      faceArrow hA hp hC (K := cellIndex n ⦋1⦌ ⦋b⦌)
          (((C.obj m).obj (op (cellIndex n ⦋1⦌ ⦋b⦌))).δ 1 E) v (0 : Fin 2) 1 (Fin.zero_le _) =
        HoPoint.arrow (FFT.mapPointing (endMarkMap (cellsRows hA m) (cellsColumns hA m) 0) π) ∧
      faceArrow hA hp hC (K := cellIndex n ⦋1⦌ ⦋b⦌)
          (((C.obj m).obj (op (cellIndex n ⦋1⦌ ⦋b⦌))).δ 0 E) v (0 : Fin 2) 1 (Fin.zero_le _) =
        HoPoint.arrow (FFT.mapPointing (endMarkMap (cellsRows hA m) (cellsColumns hA m) 1) π) := by
  subst hC
  exact exists_cellMark_pointing hA hp E v T hT ι hι s hs p q f hpe hqe hfe

end Named

section Four

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 4}
  {e : (A.obj (0 : ℕ)).Obj} {Q : SegalGamma ⥤ SSet.{u}} {τ : Q ⟶ pointFibre A e}
  (hA : ∀ m, IsNUpleSegal (A.obj m))
  (hp : ∀ x, IsCovering ((markingsProj (readingMarks (τ := τ) hA)).app x))
  {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 4}
  (hC : C = markedPart (n := 2) (repointed A (pointingTarget τ))
    (markingsProj (readingMarks (τ := τ) hA)))
  {m : SegalGamma}

/-- The markings of a face along an edge of cells, over any names of the marked part of a 4-fold
space, are the ends of a pointing of paths. -/
theorem exists_faceArrowFour_pointing {b : ℕ}
    (E : ((C.obj m).obj (op (cellIndex 2 ⦋1⦌ ⦋b⦌))) _⦋1⦌) (v : Fin (b + 1))
    (T : Q ⟶ A ⋙ objectSpace (2 + 1)) (hT : T = pointingTarget τ) (ι : C ⟶ repointed A T)
    (hι : HEq ι (markedPartι (n := 2) (repointed A (pointingTarget τ))
      (markingsProj (readingMarks (τ := τ) hA))))
    (s : Δ[1] ⟶ ((repointed A T).obj m).obj (op (cellIndex 2 ⦋1⦌ ⦋b⦌)))
    (hs : s = SSet.yonedaEquiv.symm E ≫ (ι.app m).app (op (cellIndex 2 ⦋1⦌ ⦋b⦌)))
    {x y z : MarkedBicat (pathsMarked (cellsRows (n := 2) hA m) (cellsColumns (n := 2) hA m))}
    (p : MarkedArr (pathsMarked (cellsRows (n := 2) hA m) (cellsColumns (n := 2) hA m)) x y)
    (q : MarkedArr (pathsMarked (cellsRows (n := 2) hA m) (cellsColumns (n := 2) hA m)) x z)
    (f : MarkedArr (pathsMarked (cellsRows (n := 2) hA m) (cellsColumns (n := 2) hA m)) y z)
    (hpe : p.edge = pointPathPin (s ≫ repointedObjectMap 0 ≫ τ.app m))
    (hqe : q.edge = pointPathPin (s ≫ repointedObjectMap 1 ≫ τ.app m))
    (hfe : f.edge = rowAt (SimplexCategory.const ⦋0⦌ ⦋b⦌ v) (repointedPathPin s)) :
    ∃ π : FFT.Pointing p q f,
      faceArrowFour hA hp hC (K := cellIndex 2 ⦋1⦌ ⦋b⦌)
          (((C.obj m).obj (op (cellIndex 2 ⦋1⦌ ⦋b⦌))).δ 1 E) v (0 : Fin 2) 1 (Fin.zero_le _) =
        HoPoint.arrow (FFT.mapPointing (endMarkMap (cellsRows hA m) (cellsColumns hA m) 0) π) ∧
      faceArrowFour hA hp hC (K := cellIndex 2 ⦋1⦌ ⦋b⦌)
          (((C.obj m).obj (op (cellIndex 2 ⦋1⦌ ⦋b⦌))).δ 0 E) v (0 : Fin 2) 1 (Fin.zero_le _) =
        HoPoint.arrow (FFT.mapPointing (endMarkMap (cellsRows hA m) (cellsColumns hA m) 1) π) := by
  unfold faceArrowFour
  with_reducible exact
    exists_faceArrow_pointing (n := 2) hA hp hC E v T hT ι hι s hs p q f hpe hqe hfe

end Four

/-- The image of a pointing under a map of markings is its image under the pseudofunctor. -/
theorem arrow_mapPointing {W W' : SimplicialObject (SimplicialObject SSet.{u})} {S S' : Type u}
    {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {σ' : W' _⦋0⦌ ⟶ discreteSpace S'}
    {h' : IsMarked σ'} (F : MarkMap h h') {x y z : MarkedBicat h} {p : x ⟶ y} {q : x ⟶ z}
    {f : y ⟶ z} (π : FFT.Pointing p q f) :
    HoPoint.arrow (FFT.mapPointing F π) = HoPoint.arrow (imagePointing F.pseudofunctor π) :=
  rfl

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {e : (A.obj (0 : ℕ)).Obj}
  {hP : BrTensPresentation.IsStrictAtUnitTwo P e} {R : SubBrTens k}

section Congr

variable {b x y x' y' : levelHomotopyBicat P.complete.1.1}
  (hb : labelObj P (markedComparison P.complete) (vectObj P (markedComparison P.complete)) = b)
  (hx : x = x') (hy : y = y') {p : b ⟶ x} {q : b ⟶ y}
  {p' : labelObj P (markedComparison P.complete) (vectObj P (markedComparison P.complete)) ⟶ x'}
  {q' : labelObj P (markedComparison P.complete) (vectObj P (markedComparison P.complete)) ⟶ y'}
  (hp : p.edge = p'.edge) (hq : q.edge = q'.edge)

include hx hy hp hq

/-- A pointing given by its arrow is valid exactly when it is. -/
theorem exists_isValid_arrow_iff {f : x ⟶ y} {π : q ⟶ p ≫ f}
    {c : levelPoint (pinned ((A.obj (1 : ℕ)).cells 1)) 1} (hc : f.edge = c)
    {α : HoArrow ((pinned ((A.obj (1 : ℕ)).cells 1)) _⦋1⦌)} (hα : HoPoint.arrow π = α) :
    (∃ f' : x' ⟶ y', f'.edge = c ∧ ∃ π' : q' ⟶ p' ≫ f',
        HoPoint.arrow π' = α ∧ IsValid P (markedComparison P.complete) R π') ↔
      IsValidFrom P (markedComparison P.complete) R hb π := by
  subst hb hx hy hc hα
  obtain rfl := FFT.markedArr_ext hp
  obtain rfl := FFT.markedArr_ext hq
  constructor
  · rintro ⟨f', hf, π', hπ, h⟩
    obtain rfl := FFT.markedArr_ext hf
    obtain rfl : π' = π := HoPoint.arrow_injective hπ
    exact h
  · intro h
    exact ⟨f, rfl, π, rfl, h⟩

/-- A 2-morphism and pointings given by their arrows are good exactly when they are. -/
theorem exists_isGood_arrow_iff {f g : x ⟶ y} {μ : f ⟶ g} {π : q ⟶ p ≫ f} {σ : q ⟶ p ≫ g}
    {γ α β : HoArrow ((pinned ((A.obj (1 : ℕ)).cells 1)) _⦋1⦌)} (hγ : HoPoint.arrow μ = γ)
    (hα : HoPoint.arrow π = α) (hβ : HoPoint.arrow σ = β) :
    (∃ (f' g' : x' ⟶ y') (μ' : f' ⟶ g') (π' : q' ⟶ p' ≫ f') (σ' : q' ⟶ p' ≫ g'),
        HoPoint.arrow μ' = γ ∧ HoPoint.arrow π' = α ∧ HoPoint.arrow σ' = β ∧
          IsGood P (markedComparison P.complete) R π' σ' (p' ◁ μ')) ↔
      IsGoodFrom P (markedComparison P.complete) R hb π σ (p ◁ μ) := by
  subst hb hx hy hγ hα hβ
  obtain rfl := FFT.markedArr_ext hp
  obtain rfl := FFT.markedArr_ext hq
  constructor
  · rintro ⟨f', g', μ', π', σ', hμ, hπ, hσ, h⟩
    obtain rfl : f' = f := FFT.markedArr_ext (congrArg HoArrow.src hμ)
    obtain rfl : g' = g := FFT.markedArr_ext (congrArg HoArrow.tgt hμ)
    obtain rfl : μ' = μ := HoPoint.arrow_injective hμ
    obtain rfl : π' = π := HoPoint.arrow_injective hπ
    obtain rfl : σ' = σ := HoPoint.arrow_injective hσ
    exact h
  · intro h
    exact ⟨f, g, μ, π, σ, rfl, rfl, rfl, h⟩

end Congr

variable {hA : IsSymmetricMonoidal A}

/-- The cell of the pointed space along an edge of marked cells. -/
abbrev underEdge {b : ℕ}
    (E : (((markedSpace P hP R hA).obj (1 : ℕ)).obj (op (cellIndex 2 ⦋1⦌ ⦋b⦌))) _⦋1⦌) :
    Δ[1] ⟶ ((pointed P hP R).obj (1 : ℕ)).obj (op (cellIndex 2 ⦋1⦌ ⦋b⦌)) :=
  SSet.yonedaEquiv.symm E ≫
    ((markedSpaceι P hP R hA).app (1 : ℕ)).app (op (cellIndex 2 ⦋1⦌ ⦋b⦌))

variable {b : ℕ} (E : (((markedSpace P hP R hA).obj (1 : ℕ)).obj (op (cellIndex 2 ⦋1⦌ ⦋b⦌))) _⦋1⦌)

/-- The end of an edge of marked cells. -/
abbrev edgeEnd (i : Fin 2) :
    (((markedSpace P hP R hA).obj (1 : ℕ)).obj (op (cellIndex 2 ⦋1⦌ ⦋b⦌))) _⦋0⦌ :=
  SSet.yonedaEquiv (intervalVertex i ≫ SSet.yonedaEquiv.symm E)

theorem underCell_edgeEnd (i : Fin 2) :
    underCell P hP R hA (edgeEnd E i) = SSet.yonedaEquiv (intervalVertex i ≫ underEdge E) :=
  (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv (Category.assoc _ _ _))

/-- The ends are the faces. -/
theorem edgeEnd_zero_one :
    edgeEnd E 0 = (((markedSpace P hP R hA).obj (1 : ℕ)).obj _).δ 1 E ∧
      edgeEnd E 1 = (((markedSpace P hP R hA).obj (1 : ℕ)).obj _).δ 0 E :=
  ⟨yonedaEquiv_intervalVertex_zero E, yonedaEquiv_intervalVertex_one E⟩

/-- The pointing of a face of a marked cell is that of the face over the name of the marked
space. -/
theorem markClassAt_eq_faceArrowFour {j : SegalGamma} {K : Fin 4 → SimplexCategory}
    (w : (((markedSpace P hP R hA).obj j).obj (op K)) _⦋0⦌) (v : Fin ((K 1).len + 1))
    (i l : Fin ((K 0).len + 1)) (hil : i ≤ l) :
    markClassAt P hP R hA w v i l hil =
      faceArrowFour (C := markedSpace P hP R hA) (fun m => (hA.1 m).1)
        (isCovering_pointedMarks P hP R hA) rfl w v i l hil := rfl

/-- **The pointings along an edge are the ends of a pointing of paths.** -/
theorem exists_pathPointing (v : Fin (b + 1)) :
    ∃ π : pathPoint P (vertexFamily (underEdge E) 1) ⟶ pathPoint P (vertexFamily (underEdge E) 0) ≫
        pathArr (underEdge E) (SimplexCategory.const ⦋0⦌ ⦋b⦌ v),
      ∀ i : Fin 2, markClassAt P hP R hA (edgeEnd E i) v (0 : Fin 2) 1 (Fin.zero_le _) =
        HoPoint.arrow (imagePointing (endFunctor P i) π) := by
  have hA' : ∀ m, IsNUpleSegal (A.obj m) := fun m => (hA.1 m).1
  have h1 := @exists_faceArrowFour_pointing A _ _ _ hA'
    (isCovering_pointedMarks P hP R hA) (markedSpace P hP R hA) rfl _ _ E v
    (pointSpaceTarget P hP R)
  have h2 := h1 rfl (markedSpaceι P hP R hA) HEq.rfl (underEdge E) (by with_reducible rfl)
    (pathPoint P (vertexFamily (underEdge E) 0))
    (pathPoint P (vertexFamily (underEdge E) 1))
    (pathArr (underEdge E) (SimplexCategory.const ⦋0⦌ ⦋b⦌ v))
  have h3 := h2 rfl rfl rfl
  refine h3.elim fun π h => ⟨π, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
  · rw [(edgeEnd_zero_one E).1]
    refine (markClassAt_eq_faceArrowFour (K := FramedPart.cellIndex 2 ⦋1⦌ ⦋b⦌) _ v (0 : Fin 2) 1
      (Fin.zero_le _)).trans (Eq.trans ?_ (Eq.trans h.1 ?_))
    · with_reducible rfl
    · exact arrow_mapPointing (endMarkMap (levelRows P) (levelColumns P) _) π
  · rw [(edgeEnd_zero_one E).2]
    refine (markClassAt_eq_faceArrowFour (K := FramedPart.cellIndex 2 ⦋1⦌ ⦋b⦌) _ v (0 : Fin 2) 1
      (Fin.zero_le _)).trans (Eq.trans ?_ (Eq.trans h.2 ?_))
    · with_reducible rfl
    · exact arrow_mapPointing (endMarkMap (levelRows P) (levelColumns P) _) π

/-- A class of 1-cells, read at the index of cells. -/
abbrev arrCells {C : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
    (V : Set (((C.obj (1 : ℕ)).obj (op arrShape)) _⦋0⦌)) :
    Set (((C.obj (1 : ℕ)).obj (op (cellIndex 2 ⦋1⦌ ⦋0⦌))) _⦋0⦌) := V

/-- A class of 2-cells, read at the index of cells. -/
abbrev squareCells {C : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
    (V : Set (((C.obj (1 : ℕ)).obj (op squareShape)) _⦋0⦌)) :
    Set (((C.obj (1 : ℕ)).obj (op (cellIndex 2 ⦋1⦌ ⦋1⦌))) _⦋0⦌) := V

/-- A class of 1-cells is made of components when it is the same at both ends of every edge. -/
theorem arr_congr_of_ends {C : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
    {V : Set (((C.obj (1 : ℕ)).obj (op arrShape)) _⦋0⦌)}
    (h : ∀ E : ((C.obj (1 : ℕ)).obj (op (cellIndex 2 ⦋1⦌ ⦋0⦌))) _⦋1⦌,
      ((C.obj (1 : ℕ)).obj _).δ 1 E ∈ arrCells V ↔ ((C.obj (1 : ℕ)).obj _).δ 0 E ∈ arrCells V)
    (z z' : ((C.obj (1 : ℕ)).obj (op arrShape)) _⦋0⦌) (hz : SSet.π₀.mk z = SSet.π₀.mk z')
    (hm : z ∈ V) : z' ∈ V :=
  (iff_of_π₀_mk_eq (p := fun w => w ∈ V) h hz).1 hm

/-- A class of 2-cells is made of components when it is the same at both ends of every edge. -/
theorem square_congr_of_ends {C : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
    {V : Set (((C.obj (1 : ℕ)).obj (op squareShape)) _⦋0⦌)}
    (h : ∀ E : ((C.obj (1 : ℕ)).obj (op (cellIndex 2 ⦋1⦌ ⦋1⦌))) _⦋1⦌,
      ((C.obj (1 : ℕ)).obj _).δ 1 E ∈ squareCells V ↔
        ((C.obj (1 : ℕ)).obj _).δ 0 E ∈ squareCells V)
    (z z' : ((C.obj (1 : ℕ)).obj (op squareShape)) _⦋0⦌) (hz : SSet.π₀.mk z = SSet.π₀.mk z')
    (hm : z ∈ V) : z' ∈ V :=
  (iff_of_π₀_mk_eq (p := fun w => w ∈ V) h hz).1 hm

/-- The valid marked 1-cells, indexed as cells. -/
abbrev validEnds : Set ((((markedSpace P hP R hA).obj (1 : ℕ)).obj
    (op (cellIndex 2 ⦋1⦌ ⦋0⦌))) _⦋0⦌) :=
  arrCells (C := markedSpace P hP R hA) (validMarked P hP R hA)

/-- The good marked 2-cells, indexed as cells. -/
abbrev goodEnds : Set ((((markedSpace P hP R hA).obj (1 : ℕ)).obj
    (op (cellIndex 2 ⦋1⦌ ⦋1⦌))) _⦋0⦌) :=
  squareCells (C := markedSpace P hP R hA) (goodMarked P hP R hA)

/-- Valid marked 1-cells, over a named cell. -/
theorem mem_validMarked_iff_underCell
    {w : (((markedSpace P hP R hA).obj (1 : ℕ)).obj (op (cellIndex 2 ⦋1⦌ ⦋0⦌))) _⦋0⦌}
    {z : (((pointed P hP R).obj (1 : ℕ)).obj (op (cellIndex 2 ⦋1⦌ ⦋0⦌))) _⦋0⦌}
    (h : underCell P hP R hA (K := cellIndex 2 ⦋1⦌ ⦋0⦌) w = z) :
    w ∈ validEnds ↔
      ∃ f : vertexEnd P hP R z 0 ⟶ vertexEnd P hP R z 1, f.edge = repointedPin z ∧
        ∃ π : unitArr P hP (vertexPointAt P hP R z 1) ⟶
            unitArr P hP (vertexPointAt P hP R z 0) ≫ f,
          HoPoint.arrow π =
              markClassAt P hP R hA (K := cellIndex 2 ⦋1⦌ ⦋0⦌) w (0 : Fin 1) (0 : Fin 2) 1
                (Fin.zero_le _) ∧
            IsValid P (markedComparison P.complete) R π := by
  subst h
  exact Iff.rfl

/-- Good marked 2-cells, over a named cell. -/
theorem mem_goodMarked_iff_underCell
    {w : (((markedSpace P hP R hA).obj (1 : ℕ)).obj (op (cellIndex 2 ⦋1⦌ ⦋1⦌))) _⦋0⦌}
    {z : (((pointed P hP R).obj (1 : ℕ)).obj (op (cellIndex 2 ⦋1⦌ ⦋1⦌))) _⦋0⦌}
    (h : underCell P hP R hA (K := cellIndex 2 ⦋1⦌ ⦋1⦌) w = z) :
    w ∈ goodEnds ↔
      ∃ (f f' : vertexEnd P hP R z 0 ⟶ vertexEnd P hP R z 1) (μ : f ⟶ f')
        (π : unitArr P hP (vertexPointAt P hP R z 1) ⟶
          unitArr P hP (vertexPointAt P hP R z 0) ≫ f)
        (σ : unitArr P hP (vertexPointAt P hP R z 1) ⟶
          unitArr P hP (vertexPointAt P hP R z 0) ≫ f'),
        HoPoint.arrow μ = HoArrow.ofEdge (repointedPin z) ∧
          HoPoint.arrow π =
              markClassAt P hP R hA (K := cellIndex 2 ⦋1⦌ ⦋1⦌) w (0 : Fin 2) (0 : Fin 2) 1
                (Fin.zero_le _) ∧
            HoPoint.arrow σ =
              markClassAt P hP R hA (K := cellIndex 2 ⦋1⦌ ⦋1⦌) w (1 : Fin 2) (0 : Fin 2) 1
                (Fin.zero_le _) ∧
            IsGood P (markedComparison P.complete) R π σ
              (unitArr P hP (vertexPointAt P hP R z 0) ◁ μ) := by
  subst h
  exact Iff.rfl

/-- An end of an edge of marked 1-cells is valid exactly when the pointing of paths is. -/
theorem edgeEnd_mem_validMarked_iff
    (E : (((markedSpace P hP R hA).obj (1 : ℕ)).obj (op (cellIndex 2 ⦋1⦌ ⦋0⦌))) _⦋1⦌)
    {π : pathPoint P (vertexFamily (underEdge E) 1) ⟶ pathPoint P (vertexFamily (underEdge E) 0) ≫
      pathArr (underEdge E) (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0)} (i : Fin 2)
    (hπ : markClassAt P hP R hA (edgeEnd E i) (0 : Fin 1) (0 : Fin 2) 1 (Fin.zero_le _) =
      HoPoint.arrow (imagePointing (endFunctor P i) π)) :
    edgeEnd E i ∈ validEnds ↔
      IsValidFrom P (markedComparison P.complete) R
        ((labelObj_eq_baseVertex P hP).trans (endFunctor_obj_constObj i _).symm)
        (imagePointing (endFunctor P i) π) := by
  let s := underEdge E
  let z := SSet.yonedaEquiv (intervalVertex i ≫ s)
  have hf : ((endFunctor P i).map (pathArr s (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0))).edge =
      repointedPin z := by
    refine (congrArg (mapPoint _) ?_).trans (imageAt_repointedPathPin s i)
    show rowAt _ (repointedPathPin s) = _
    rw [rowAt, SimplexCategory.const_eq_id, op_id, CategoryTheory.Functor.map_id]
    rfl
  refine Iff.trans ?_ (exists_isValid_arrow_iff (R := R)
    ((labelObj_eq_baseVertex P hP).trans (endFunctor_obj_constObj i _).symm)
    (endFunctor_obj_vertexTarget s i 0) (endFunctor_obj_vertexTarget s i 1)
    (p' := unitArr P hP (vertexPointAt P hP R z 0)) (q' := unitArr P hP (vertexPointAt P hP R z 1))
    (edge_map_pathPoint s i 0) (edge_map_pathPoint s i 1) hf hπ.symm)
  exact mem_validMarked_iff_underCell (underCell_edgeEnd E i)

/-- An end of an edge of marked 2-cells is good exactly when the pointings of paths are. -/
theorem edgeEnd_mem_goodMarked_iff
    (E : (((markedSpace P hP R hA).obj (1 : ℕ)).obj (op (cellIndex 2 ⦋1⦌ ⦋1⦌))) _⦋1⦌)
    {π : pathPoint P (vertexFamily (underEdge E) 1) ⟶ pathPoint P (vertexFamily (underEdge E) 0) ≫
      pathArr (underEdge E) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)}
    {σ : pathPoint P (vertexFamily (underEdge E) 1) ⟶ pathPoint P (vertexFamily (underEdge E) 0) ≫
      pathArr (underEdge E) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)} (i : Fin 2)
    (hπ : markClassAt P hP R hA (edgeEnd E i) (0 : Fin 2) (0 : Fin 2) 1 (Fin.zero_le _) =
      HoPoint.arrow (imagePointing (endFunctor P i) π))
    (hσ : markClassAt P hP R hA (edgeEnd E i) (1 : Fin 2) (0 : Fin 2) 1 (Fin.zero_le _) =
      HoPoint.arrow (imagePointing (endFunctor P i) σ)) :
    edgeEnd E i ∈ goodEnds ↔
      IsGoodFrom P (markedComparison P.complete) R
        ((labelObj_eq_baseVertex P hP).trans (endFunctor_obj_constObj i _).symm)
        (imagePointing (endFunctor P i) π) (imagePointing (endFunctor P i) σ)
        ((endFunctor P i).map (pathPoint P (vertexFamily (underEdge E) 0)) ◁
          (endFunctor P i).map₂ (pathCell (underEdge E))) := by
  let s := underEdge E
  let z := SSet.yonedaEquiv (intervalVertex i ≫ s)
  refine Iff.trans ?_ (exists_isGood_arrow_iff (R := R)
    ((labelObj_eq_baseVertex P hP).trans (endFunctor_obj_constObj i _).symm)
    (endFunctor_obj_vertexTarget s i 0) (endFunctor_obj_vertexTarget s i 1)
    (p' := unitArr P hP (vertexPointAt P hP R z 0)) (q' := unitArr P hP (vertexPointAt P hP R z 1))
    (edge_map_pathPoint s i 0) (edge_map_pathPoint s i 1) (arrow_map₂_pathCell s i) hπ.symm
    hσ.symm)
  exact mem_goodMarked_iff_underCell (underCell_edgeEnd E i)

/-- **Valid marked 1-cells form components.** -/
theorem validMarked_congr (z z' : (((markedSpace P hP R hA).obj (1 : ℕ)).obj (op arrShape)) _⦋0⦌)
    (hz : SSet.π₀.mk z = SSet.π₀.mk z') (h : z ∈ validMarked P hP R hA) :
    z' ∈ validMarked P hP R hA :=
  arr_congr_of_ends (C := markedSpace P hP R hA) (fun E => by
    obtain ⟨π, hπ⟩ := exists_pathPointing E (0 : Fin 1)
    rw [← (edgeEnd_zero_one E).1, ← (edgeEnd_zero_one E).2]
    exact (edgeEnd_mem_validMarked_iff E 0 (hπ 0)).trans
      ((isValidFrom_endMarkMap_iff 0 1 (labelObj_eq_baseVertex P hP) π).trans
        (edgeEnd_mem_validMarked_iff E 1 (hπ 1)).symm)) z z' hz h

/-- **Good marked 2-cells form components.** -/
theorem goodMarked_congr
    (z z' : (((markedSpace P hP R hA).obj (1 : ℕ)).obj (op squareShape)) _⦋0⦌)
    (hz : SSet.π₀.mk z = SSet.π₀.mk z') (h : z ∈ goodMarked P hP R hA) :
    z' ∈ goodMarked P hP R hA :=
  square_congr_of_ends (C := markedSpace P hP R hA) (fun E => by
    obtain ⟨π, hπ⟩ := exists_pathPointing E (0 : Fin 2)
    obtain ⟨σ, hσ⟩ := exists_pathPointing E (1 : Fin 2)
    rw [← (edgeEnd_zero_one E).1, ← (edgeEnd_zero_one E).2]
    exact (edgeEnd_mem_goodMarked_iff E 0 (hπ 0) (hσ 0)).trans
      ((isGoodFrom_endMarkMap_iff 0 1 (labelObj_eq_baseVertex P hP) π σ _).trans
        (edgeEnd_mem_goodMarked_iff E 1 (hπ 1) (hσ 1)).symm)) z z' hz h

end BraidedDualizability.RigidField

end
