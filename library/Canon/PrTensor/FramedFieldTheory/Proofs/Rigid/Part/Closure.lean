/-
Composites of valid marked 1-cells and good marked 2-cells.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.MarkRestrict
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.MarkValue
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.MarkedTriangles
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.Predicates

/-!
# Composites of valid and good marked cells

The faces of a cell of the marked space have the pointings of its rows, read at the images of
their vertices. So the faces of a triangle are pointed by one marked triangle and those of a cell
between triangles by two, and composites of valid marked 1-cells are valid, composites of good
marked 2-cells good.

* `BraidedDualizability.RigidField.restrictCell`, `arrCell`, `squareCell`: restricted cells.
* `BraidedDualizability.RigidField.markClassAt_restrict`: the pointings of restricted cells.
* `BraidedDualizability.RigidField.Closed.validMarked_comp`, `goodMarked_comp_zero`,
  `goodMarked_comp_one`: the composites.
* `BraidedDualizability.RigidField.arr_comp_of_arrCell`, `square_comp_zero_of_squareCell`,
  `square_comp_one_of_squareCell`: the composites as laws of classes of cells.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

noncomputable section

universe u

open CategoryTheory Bicategory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace PrTensor
open CobordismLow.DimensionTwo.DualPart

namespace BraidedDualizability.RigidField

open Reading LevelOne FramedPart

/-- A restricted cell at `⟨1⟩`. -/
abbrev restrictCell (C : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4) {a b a' b' : ℕ}
    (θ : (⦋a'⦌ : SimplexCategory) ⟶ ⦋a⦌) (χ : (⦋b'⦌ : SimplexCategory) ⟶ ⦋b⦌)
    (z : ((C.obj (1 : ℕ)).obj (op (cellIndex 2 ⦋a⦌ ⦋b⦌))) _⦋0⦌) :
    ((C.obj (1 : ℕ)).obj (op (cellIndex 2 ⦋a'⦌ ⦋b'⦌))) _⦋0⦌ :=
  ((C.obj (1 : ℕ)).map ((cellIndexFunctor 1 4).map (Prod.mkHom θ χ)).op).app (op ⦋0⦌) z

/-- A 1-cell cut out of a cell at `⟨1⟩`. -/
abbrev arrCell (C : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4) {a b : ℕ}
    (θ : (⦋1⦌ : SimplexCategory) ⟶ ⦋a⦌) (χ : (⦋0⦌ : SimplexCategory) ⟶ ⦋b⦌)
    (z : ((C.obj (1 : ℕ)).obj (op (cellIndex 2 ⦋a⦌ ⦋b⦌))) _⦋0⦌) :
    ((C.obj (1 : ℕ)).obj (op arrShape)) _⦋0⦌ :=
  restrictCell C θ χ z

/-- A 2-cell cut out of a cell at `⟨1⟩`. -/
abbrev squareCell (C : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4) {a b : ℕ}
    (θ : (⦋1⦌ : SimplexCategory) ⟶ ⦋a⦌) (χ : (⦋1⦌ : SimplexCategory) ⟶ ⦋b⦌)
    (z : ((C.obj (1 : ℕ)).obj (op (cellIndex 2 ⦋a⦌ ⦋b⦌))) _⦋0⦌) :
    ((C.obj (1 : ℕ)).obj (op squareShape)) _⦋0⦌ :=
  restrictCell C θ χ z

/-- A restriction is the image along the map of indices of cells. -/
theorem restrictCell_eq_map (C : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4) {a b a' b' : ℕ}
    (θ : (⦋a'⦌ : SimplexCategory) ⟶ ⦋a⦌) (χ : (⦋b'⦌ : SimplexCategory) ⟶ ⦋b⦌)
    (z : ((C.obj (1 : ℕ)).obj (op (cellIndex 2 ⦋a⦌ ⦋b⦌))) _⦋0⦌) :
    restrictCell C θ χ z = ((C.obj (1 : ℕ)).map
      (Quiver.Hom.op (V := Fin 4 → SimplexCategory) (X := cellIndex 2 ⦋a'⦌ ⦋b'⦌)
        (Y := cellIndex 2 ⦋a⦌ ⦋b⦌) ((cellIndexFunctor 1 4).map (Prod.mkHom θ χ)))).app
          (op ⦋0⦌) z :=
  rfl

/-- A law of composites of cut-out 1-cells is one of the faces of triangles. -/
theorem arr_comp_of_arrCell {C : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
    {V : Set (((C.obj (1 : ℕ)).obj (op arrShape)) _⦋0⦌)}
    (h : ∀ z, let face : Fin 3 → ((C.obj (1 : ℕ)).obj (op arrShape)) _⦋0⦌ := fun j =>
        arrCell C (a := 2) (b := 0) (SimplexCategory.δ j) (𝟙 ⦋0⦌) z
      face 2 ∈ V → face 0 ∈ V → face 1 ∈ V)
    (z : ((C.obj (1 : ℕ)).obj (op (cellIndex 2 ⦋2⦌ ⦋0⦌))) _⦋0⦌) :
    let face : Fin 3 → ((C.obj (1 : ℕ)).obj (op arrShape)) _⦋0⦌ := fun j =>
      ((C.obj (1 : ℕ)).map ((cellIndexFunctor 1 4).map
        (Prod.mkHom (SimplexCategory.δ j) (𝟙 ⦋0⦌))).op).app (op ⦋0⦌) z
    face 2 ∈ V → face 0 ∈ V → face 1 ∈ V :=
  h z

/-- A law of horizontal composites of cut-out 2-cells is one of the faces of triangles. -/
theorem square_comp_zero_of_squareCell {C : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
    {G : Set (((C.obj (1 : ℕ)).obj (op squareShape)) _⦋0⦌)}
    (h : ∀ z, let face : Fin 3 → ((C.obj (1 : ℕ)).obj (op squareShape)) _⦋0⦌ := fun j =>
        squareCell C (a := 2) (b := 1) (SimplexCategory.δ j) (𝟙 ⦋1⦌) z
      face 2 ∈ G → face 0 ∈ G → face 1 ∈ G)
    (z : ((C.obj (1 : ℕ)).obj (op (cellIndex 2 ⦋2⦌ ⦋1⦌))) _⦋0⦌) :
    let face : Fin 3 → ((C.obj (1 : ℕ)).obj (op squareShape)) _⦋0⦌ := fun j =>
      ((C.obj (1 : ℕ)).map ((cellIndexFunctor 1 4).map
        (Prod.mkHom (SimplexCategory.δ j) (𝟙 ⦋1⦌))).op).app (op ⦋0⦌) z
    face 2 ∈ G → face 0 ∈ G → face 1 ∈ G :=
  h z

/-- A law of vertical composites of cut-out 2-cells is one of the faces of triangles. -/
theorem square_comp_one_of_squareCell {C : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
    {G : Set (((C.obj (1 : ℕ)).obj (op squareShape)) _⦋0⦌)}
    (h : ∀ z, let face : Fin 3 → ((C.obj (1 : ℕ)).obj (op squareShape)) _⦋0⦌ := fun j =>
        squareCell C (a := 1) (b := 2) (𝟙 ⦋1⦌) (SimplexCategory.δ j) z
      face 2 ∈ G → face 0 ∈ G → face 1 ∈ G)
    (z : ((C.obj (1 : ℕ)).obj (op (cellIndex 2 ⦋1⦌ ⦋2⦌))) _⦋0⦌) :
    let face : Fin 3 → ((C.obj (1 : ℕ)).obj (op squareShape)) _⦋0⦌ := fun j =>
      ((C.obj (1 : ℕ)).map ((cellIndexFunctor 1 4).map
        (Prod.mkHom (𝟙 ⦋1⦌) (SimplexCategory.δ j))).op).app (op ⦋0⦌) z
    face 2 ∈ G → face 0 ∈ G → face 1 ∈ G :=
  h z

section Indices

/- The marked space is a part with indices in `Fin (2 + 2)`, and its cells are used with indices in
`Fin 4`. The laws of restriction are moved between the two for a variable space. -/

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
  {C : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} (2 + 2)} {j : SegalGamma}
  {c : ∀ K : Fin (2 + 2) → SimplexCategory, ((C.obj j).obj (op K)) _⦋0⦌ →
    ∀ (_ : Fin ((K 1).len + 1)) (i l : Fin ((K 0).len + 1)), i ≤ l →
      HoArrow ((pinned ((A.obj j).cells 1)) _⦋1⦌)}

/-- A law of restrictions for indices in `Fin (2 + 2)` holds for indices in `Fin 4`. -/
theorem restriction_fourIndices
    (h : ∀ (K K' : Fin (2 + 2) → SimplexCategory) (w : ((C.obj j).obj (op K)) _⦋0⦌) (f : K' ⟶ K),
      (∀ l : Fin 2, zeroVertex (fun l : Fin 2 => K' l.succ.succ) l ≫ f l.succ.succ =
        zeroVertex (fun l : Fin 2 => K l.succ.succ) l) → ∀ v i l hil,
      c K' (((C.obj j).map f.op).app (op ⦋0⦌) w) v i l hil =
        c K w ((f 1).toOrderHom v) ((f 0).toOrderHom i) ((f 0).toOrderHom l)
          ((f 0).toOrderHom.monotone hil))
    {K K' : Fin 4 → SimplexCategory}
    (w : ((C.obj j).obj (Opposite.op (α := Fin 4 → SimplexCategory) K)) _⦋0⦌) (f : K' ⟶ K)
    (hf : ∀ l : Fin 2, zeroVertex (fun l : Fin 2 => K' l.succ.succ) l ≫ f l.succ.succ =
      zeroVertex (fun l : Fin 2 => K l.succ.succ) l) (v i l) (hil) :
    c K' (((C.obj j).map (Quiver.Hom.op (V := Fin 4 → SimplexCategory) f)).app (op ⦋0⦌) w) v i l
        hil =
      c K w ((f 1).toOrderHom v) ((f 0).toOrderHom i) ((f 0).toOrderHom l)
        ((f 0).toOrderHom.monotone hil) :=
  h K K' w f hf v i l hil

/-- Marked simplices over rows of cells with indices in `Fin (2 + 2)` are ones over rows of cells
with indices in `Fin 4`, for any name of the target of the points. -/
theorem markedFace_fourIndices {e : (A.obj (0 : ℕ)).Obj} {Q : SegalGamma ⥤ SSet.{u + 1}}
    {τ : Q ⟶ pointFibre A e} {T₀ T : Q ⟶ A ⋙ objectSpace 3} (hT : T₀ = T)
    {ι₀ : C ⟶ repointed A T₀} {ι : C ⟶ repointed A T} (hι : HEq ι₀ ι)
    {hA : ∀ m, IsNUpleSegal (A.obj m)} {a b : ℕ} (v : Fin (b + 1))
    (h : ∀ z : ((C.obj j).obj (op (cellIndex 2 ⦋a⦌ ⦋b⦌))) _⦋0⦌,
      ∃ (S : FFT.PointedSimplex (cellsMarked hA j) a) (y : S.chain.Marking),
        S.simplex = (((pinned ((A.obj j).cells 1)).obj (op ⦋a⦌)).map
            (SimplexCategory.const ⦋0⦌ ⦋b⦌ v).op).app (op ⦋0⦌)
          (repointedPin (((ι₀.app j).app (op (cellIndex 2 ⦋a⦌ ⦋b⦌))).app (op ⦋0⦌) z)) ∧
        (∀ i, S.point i = pointEdge ((τ.app j).app (op ⦋0⦌) (repointedObject
          (((ι₀.app j).app (op (cellIndex 2 ⦋a⦌ ⦋b⦌))).app (op ⦋0⦌) z) i))) ∧
        ∀ i l hil, HoPoint.arrow (y.pointing i l hil) = c (cellIndex 2 ⦋a⦌ ⦋b⦌) z v i l hil)
    (z : ((C.obj j).obj
      (Opposite.op (α := Fin 4 → SimplexCategory) (cellIndex 2 ⦋a⦌ ⦋b⦌))) _⦋0⦌) :
    ∃ (S : FFT.PointedSimplex (cellsMarked hA j) a) (y : S.chain.Marking),
      S.simplex = (((pinned ((A.obj j).cells 1)).obj (op ⦋a⦌)).map
          (SimplexCategory.const ⦋0⦌ ⦋b⦌ v).op).app (op ⦋0⦌)
        (repointedPin (((ι.app j).app
          (Opposite.op (α := Fin 4 → SimplexCategory) (cellIndex 2 ⦋a⦌ ⦋b⦌))).app (op ⦋0⦌) z)) ∧
      (∀ i, S.point i = pointEdge ((τ.app j).app (op ⦋0⦌) (repointedObject
        (((ι.app j).app
          (Opposite.op (α := Fin 4 → SimplexCategory) (cellIndex 2 ⦋a⦌ ⦋b⦌))).app (op ⦋0⦌) z)
          i))) ∧
      ∀ i l hil, HoPoint.arrow (y.pointing i l hil) = c (cellIndex 2 ⦋a⦌ ⦋b⦌) z v i l hil := by
  subst hT
  obtain rfl := eq_of_heq hι
  exact h z

end Indices

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {e : (A.obj (0 : ℕ)).Obj}
  {hP : BrTensPresentation.IsStrictAtUnitTwo P e} {R : SubBrTens k} {hA : IsSymmetricMonoidal A}

/-- The cell under a restricted point is the restricted cell under it. -/
theorem underCell_map {K K' : Fin 4 → SimplexCategory}
    (w : (((markedSpace P hP R hA).obj (1 : ℕ)).obj (op K)) _⦋0⦌) (f : K' ⟶ K) :
    underCell P hP R hA ((((markedSpace P hP R hA).obj (1 : ℕ)).map f.op).app (op ⦋0⦌) w) =
      (((pointed P hP R).obj (1 : ℕ)).map f.op).app (op ⦋0⦌) (underCell P hP R hA w) :=
  congrArg (fun t => t.app (op ⦋0⦌) w) (((markedSpaceι P hP R hA).app (1 : ℕ)).naturality f.op)

variable {a b a' b' : ℕ}
  (w : (((markedSpace P hP R hA).obj (1 : ℕ)).obj (op (cellIndex 2 ⦋a⦌ ⦋b⦌))) _⦋0⦌)
  (θ : (⦋a'⦌ : SimplexCategory) ⟶ ⦋a⦌) (χ : (⦋b'⦌ : SimplexCategory) ⟶ ⦋b⦌)

/-- The cell under a restricted cell is the restricted cell under it. -/
theorem underCell_restrict :
    underCell P hP R hA (K := cellIndex 2 ⦋a'⦌ ⦋b'⦌)
        (restrictCell (markedSpace P hP R hA) θ χ w) =
      restrictPoint θ χ (underCell P hP R hA (K := cellIndex 2 ⦋a⦌ ⦋b⦌) w) :=
  ((congrArg (underCell P hP R hA (K := cellIndex 2 ⦋a'⦌ ⦋b'⦌))
    (restrictCell_eq_map (markedSpace P hP R hA) θ χ w)).trans
      (underCell_map (K := cellIndex 2 ⦋a⦌ ⦋b⦌) (K' := cellIndex 2 ⦋a'⦌ ⦋b'⦌) w _)).trans rfl

omit w in
/-- The pointings of a restricted point are those of the point at the images of its vertices. -/
theorem markClassAt_map {K K' : Fin 4 → SimplexCategory}
    (w : (((markedSpace P hP R hA).obj (1 : ℕ)).obj (op K)) _⦋0⦌) (f : K' ⟶ K)
    (hf : ∀ l : Fin 2, zeroVertex (fun l : Fin 2 => K' l.succ.succ) l ≫ f l.succ.succ =
      zeroVertex (fun l : Fin 2 => K l.succ.succ) l)
    (v' : Fin ((K' 1).len + 1)) (i j : Fin ((K' 0).len + 1)) (hij : i ≤ j) :
    markClassAt P hP R hA ((((markedSpace P hP R hA).obj (1 : ℕ)).map f.op).app (op ⦋0⦌) w)
        v' i j hij =
      markClassAt P hP R hA w ((f 1).toOrderHom v') ((f 0).toOrderHom i) ((f 0).toOrderHom j)
        ((f 0).toOrderHom.monotone hij) := by
  delta markClassAt
  exact restriction_fourIndices
    (C := markedPart (n := 2) (repointed (n := 2 + 1) A (pointingTarget (pointSpaceι P hP R)))
      (markingsProj (readingMarks (τ := pointSpaceι P hP R) fun m => (hA.1 m).1)))
    (j := ((1 : ℕ) : SegalGamma))
    (c := fun K z v i l hil => markArrow (x := ((((1 : ℕ) : SegalGamma), op (K 0)), op ⦋0⦌))
      (fun m => (hA.1 m).1) (cellMark (isCovering_markingsProj
        (isTransported_readingMarks fun m => (hA.1 m).1)) z v) FFT.pointVertexZero i l hil)
    (fun K K' z g hg v i l hil => markArrow_cellMark_map (n := 2) _ _ z g hg v i l hil)
    w f hf v' i j hij

/-- **The pointings of a restricted cell are those of the cell at the images of its vertices.** -/
theorem markClassAt_restrict (v' : Fin (b' + 1)) (i j : Fin (a' + 1)) (hij : i ≤ j) :
    markClassAt P hP R hA (K := cellIndex 2 ⦋a'⦌ ⦋b'⦌) (restrictCell (markedSpace P hP R hA) θ χ w)
        v' i j hij =
      markClassAt P hP R hA (K := cellIndex 2 ⦋a⦌ ⦋b⦌) w (χ.toOrderHom v')
        (θ.toOrderHom i) (θ.toOrderHom j) (θ.toOrderHom.monotone hij) :=
  (congrArg (fun y => markClassAt P hP R hA (K := cellIndex 2 ⦋a'⦌ ⦋b'⦌) y v' i j hij)
    (restrictCell_eq_map (markedSpace P hP R hA) θ χ w)).trans
      (markClassAt_map (K := cellIndex 2 ⦋a⦌ ⦋b⦌) (K' := cellIndex 2 ⦋a'⦌ ⦋b'⦌) w _
        (fun _ => SimplexCategory.isTerminalZero.hom_ext _ _) v' i j hij)

/-- The point at a vertex of a restricted cell. -/
theorem vertexPointAt_restrict (i : Fin (a' + 1)) :
    vertexPointAt P hP R (a := a') (b := b') (underCell P hP R hA
        (K := cellIndex 2 ⦋a'⦌ ⦋b'⦌) (restrictCell (markedSpace P hP R hA) θ χ w)) i =
      vertexPointAt P hP R (a := a) (b := b)
        (underCell P hP R hA (K := cellIndex 2 ⦋a⦌ ⦋b⦌) w) (θ.toOrderHom i) :=
  congrArg (((pointSpaceι P hP R).app (1 : ℕ)).app (op ⦋0⦌))
    ((congrArg (fun z => repointedObject z i) (underCell_restrict w θ χ)).trans
      (repointedObject_restrictPoint θ χ _ i))

/-- The pinned cell of a restricted cell. -/
theorem repointedPin_restrict :
    repointedPin (a := a') (b := b') (underCell P hP R hA
        (K := cellIndex 2 ⦋a'⦌ ⦋b'⦌) (restrictCell (markedSpace P hP R hA) θ χ w)) =
      (((pinned ((A.obj (1 : ℕ)).cells 1)).map θ.op).app (op ⦋b'⦌)).app (op ⦋0⦌)
        ((((pinned ((A.obj (1 : ℕ)).cells 1)).obj (op ⦋a⦌)).map χ.op).app (op ⦋0⦌)
          (repointedPin (a := a) (b := b)
            (underCell P hP R hA (K := cellIndex 2 ⦋a⦌ ⦋b⦌) w))) :=
  (congrArg repointedPin (underCell_restrict w θ χ)).trans (repointedPin_restrictPoint θ χ _)

/-- A valid marked 1-cell, read between named points. -/
theorem mem_validMarked_iff
    {w : (((markedSpace P hP R hA).obj (1 : ℕ)).obj (op arrShape)) _⦋0⦌}
    {p q : ((pointFibre A e).obj (1 : ℕ)) _⦋0⦌}
    (hp : vertexPointAt P hP R (underCell P hP R hA (K := arrShape) w) 0 = p)
    (hq : vertexPointAt P hP R (underCell P hP R hA (K := arrShape) w) 1 = q)
    {x : levelPoint (pinned ((A.obj (1 : ℕ)).cells 1)) 1}
    (hx : repointedPin (underCell P hP R hA (K := arrShape) w) = x)
    {M : HoArrow ((pinned ((A.obj (1 : ℕ)).cells 1)) _⦋1⦌)}
    (hM : markClassAt P hP R hA (K := arrShape) w (0 : Fin 1) (0 : Fin 2) 1 (Fin.zero_le _) = M) :
    w ∈ validMarked P hP R hA ↔
      ∃ f : (⟨pointEnd p⟩ : levelHomotopyBicat P.complete.1.1) ⟶ ⟨pointEnd q⟩, f.edge = x ∧
        ∃ π : unitArr P hP q ⟶ unitArr P hP p ≫ f, HoPoint.arrow π = M ∧
          IsValid P (markedComparison P.complete) R π := by
  subst hp hq hx hM
  exact Iff.rfl

/-- A good marked 2-cell, read between named points. -/
theorem mem_goodMarked_iff_exists
    {w : (((markedSpace P hP R hA).obj (1 : ℕ)).obj (op squareShape)) _⦋0⦌}
    {p q : ((pointFibre A e).obj (1 : ℕ)) _⦋0⦌}
    (hp : vertexPointAt P hP R (underCell P hP R hA (K := squareShape) w) 0 = p)
    (hq : vertexPointAt P hP R (underCell P hP R hA (K := squareShape) w) 1 = q)
    {x : (((pinned ((A.obj (1 : ℕ)).cells 1)) _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (hx : repointedPin (underCell P hP R hA (K := squareShape) w) = x)
    {M M' : HoArrow ((pinned ((A.obj (1 : ℕ)).cells 1)) _⦋1⦌)}
    (hM : markClassAt P hP R hA (K := squareShape) w (0 : Fin 2) (0 : Fin 2) 1 (Fin.zero_le _) = M)
    (hM' : markClassAt P hP R hA (K := squareShape) w (1 : Fin 2) (0 : Fin 2) 1 (Fin.zero_le _) =
      M') :
    w ∈ goodMarked P hP R hA ↔
      ∃ (f f' : (⟨pointEnd p⟩ : levelHomotopyBicat P.complete.1.1) ⟶ ⟨pointEnd q⟩) (μ : f ⟶ f')
        (π : unitArr P hP q ⟶ unitArr P hP p ≫ f) (σ : unitArr P hP q ⟶ unitArr P hP p ≫ f'),
          HoPoint.arrow μ = HoArrow.ofEdge x ∧ HoPoint.arrow π = M ∧ HoPoint.arrow σ = M' ∧
            IsGood P (markedComparison P.complete) R π σ (unitArr P hP p ◁ μ) := by
  subst hp hq hx hM hM'
  exact Iff.rfl

omit θ χ in
/-- The marking of a face of a cell as a marked simplex over a row of its pinned cell. -/
theorem exists_markedFace (v : Fin (b + 1)) :
    ∃ (T : FFT.PointedSimplex (cellsMarked (fun m => (hA.1 m).1) (1 : ℕ)) a)
      (y : T.chain.Marking),
      T.simplex = (((pinned ((A.obj (1 : ℕ)).cells 1)).obj (op ⦋a⦌)).map
          (SimplexCategory.const ⦋0⦌ ⦋b⦌ v).op).app (op ⦋0⦌)
        (repointedPin (a := a) (b := b)
          (underCell P hP R hA (K := cellIndex 2 ⦋a⦌ ⦋b⦌) w)) ∧
      (∀ i, T.point i = pointEdge (vertexPointAt P hP R (a := a) (b := b)
        (underCell P hP R hA (K := cellIndex 2 ⦋a⦌ ⦋b⦌) w) i)) ∧
      ∀ i j hij, HoPoint.arrow (y.pointing i j hij) =
        markClassAt P hP R hA (K := cellIndex 2 ⦋a⦌ ⦋b⦌) w v i j hij := by
  delta underCell markClassAt vertexPointAt
  exact markedFace_fourIndices
    (C := markedPart (n := 2) (repointed (n := 2 + 1) A (pointingTarget (pointSpaceι P hP R)))
      (markingsProj (readingMarks (τ := pointSpaceι P hP R) fun m => (hA.1 m).1)))
    (j := ((1 : ℕ) : SegalGamma))
    (c := fun K z v i l hil => markArrow (x := ((((1 : ℕ) : SegalGamma), op (K 0)), op ⦋0⦌))
      (fun m => (hA.1 m).1) (cellMark (isCovering_markingsProj
        (isTransported_readingMarks fun m => (hA.1 m).1)) z v) FFT.pointVertexZero i l hil)
    (hA := fun m => (hA.1 m).1) (τ := pointSpaceι P hP R)
    (T₀ := pointingTarget (pointSpaceι P hP R))
    (T := pointSpaceTarget P hP R) rfl (ι₀ := markedPartι (n := 2) _ _)
    (ι := markedSpaceι P hP R hA) HEq.rfl v
    (fun z => exists_markedSimplex_face (n := 2) (fun m => (hA.1 m).1) _ z v) w

omit θ χ in
/-- The long side of a marked triangle with valid short sides is valid. -/
theorem Closed.validMarked_comp (hC : Closed P (markedComparison P.complete) R)
    (z : (((markedSpace P hP R hA).obj (1 : ℕ)).obj (op (cellIndex 2 ⦋2⦌ ⦋0⦌))) _⦋0⦌) :
    let face : Fin 3 → (((markedSpace P hP R hA).obj (1 : ℕ)).obj (op arrShape)) _⦋0⦌ := fun j =>
      arrCell (markedSpace P hP R hA) (a := 2) (b := 0) (SimplexCategory.δ j) (𝟙 ⦋0⦌) z
    face 2 ∈ validMarked P hP R hA → face 0 ∈ validMarked P hP R hA →
      face 1 ∈ validMarked P hP R hA := by
  intro face h₂ h₀
  obtain ⟨T, y, hT, hpt, hy⟩ := exists_markedFace (a := 2) (b := 0) z 0
  have hface (j : Fin 3) := mem_validMarked_iff (P := P) (hP := hP) (R := R) (hA := hA)
    (w := arrCell (markedSpace P hP R hA) (a := 2) (b := 0) (SimplexCategory.δ j) (𝟙 ⦋0⦌) z)
    (vertexPointAt_restrict (a := 2) (b := 0) z (SimplexCategory.δ j) (𝟙 ⦋0⦌) 0)
    (vertexPointAt_restrict (a := 2) (b := 0) z (SimplexCategory.δ j) (𝟙 ⦋0⦌) 1)
    (repointedPin_restrict (a := 2) (b := 0) z (SimplexCategory.δ j) (𝟙 ⦋0⦌))
    (markClassAt_restrict (a := 2) (b := 0) z (SimplexCategory.δ j) (𝟙 ⦋0⦌) 0 0 1 (Fin.zero_le _))
  have e : (𝟙 ⦋0⦌ : (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌) = SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 :=
    SimplexCategory.isTerminalZero.hom_ext _ _
  obtain ⟨f, hf, π, eπ, hπ⟩ := (hface 2).1 h₂
  obtain ⟨g, hg, ρ, eρ, hρ⟩ := (hface 0).1 h₀
  rw [e, ← hT] at hf hg
  obtain ⟨f₁, π₁, hf₁, hπ₁, h₁⟩ := hC.exists_isValid_triangle T y (hpt 0) (hpt 1) (hpt 2)
    (hf.trans (levelMap_δ_two_self _)) (hg.trans (levelMap_δ_zero_self _))
    (eπ.trans (hy 0 1 (by decide)).symm) (eρ.trans (hy 1 2 (by decide)).symm) hπ hρ
  refine (hface 1).2 ⟨f₁, ?_, π₁, hπ₁.trans (hy 0 2 (by decide)), h₁⟩
  rw [e, ← hT]
  exact hf₁.trans (levelMap_δ_one_self _).symm

omit θ χ in
/-- A marked 2-cell between triangles with two good sides has the third side good. -/
theorem Closed.goodMarked_comp_zero (hC : Closed P (markedComparison P.complete) R)
    (z : (((markedSpace P hP R hA).obj (1 : ℕ)).obj (op (cellIndex 2 ⦋2⦌ ⦋1⦌))) _⦋0⦌) :
    let face : Fin 3 → (((markedSpace P hP R hA).obj (1 : ℕ)).obj (op squareShape)) _⦋0⦌ := fun j =>
      squareCell (markedSpace P hP R hA) (a := 2) (b := 1) (SimplexCategory.δ j) (𝟙 ⦋1⦌) z
    face 2 ∈ goodMarked P hP R hA → face 0 ∈ goodMarked P hP R hA →
      face 1 ∈ goodMarked P hP R hA := by
  intro face h₂ h₀
  obtain ⟨T, y, hT, hpt, hy⟩ := exists_markedFace (a := 2) (b := 1) z 0
  obtain ⟨T', y', hT', hpt', hy'⟩ := exists_markedFace (a := 2) (b := 1) z 1
  have hface (j : Fin 3) := mem_goodMarked_iff_exists (P := P) (hP := hP) (R := R) (hA := hA)
    (w := squareCell (markedSpace P hP R hA) (a := 2) (b := 1) (SimplexCategory.δ j) (𝟙 ⦋1⦌) z)
    (vertexPointAt_restrict (a := 2) (b := 1) z (SimplexCategory.δ j) (𝟙 ⦋1⦌) 0)
    (vertexPointAt_restrict (a := 2) (b := 1) z (SimplexCategory.δ j) (𝟙 ⦋1⦌) 1)
    (repointedPin_restrict (a := 2) (b := 1) z (SimplexCategory.δ j) (𝟙 ⦋1⦌))
    (markClassAt_restrict (a := 2) (b := 1) z (SimplexCategory.δ j) (𝟙 ⦋1⦌) 0 0 1 (Fin.zero_le _))
    (markClassAt_restrict (a := 2) (b := 1) z (SimplexCategory.δ j) (𝟙 ⦋1⦌) 1 0 1 (Fin.zero_le _))
  obtain ⟨f, f', φ, π, π', eφ, eπ, eπ', hφ⟩ := (hface 2).1 h₂
  obtain ⟨g, g', ψ, ρ, ρ', eψ, eρ, eρ', hψ⟩ := (hface 0).1 h₀
  simp only [op_id, CategoryTheory.Functor.map_id] at eφ eψ
  obtain ⟨f₁, f₂, ν, π₁, π₂, eν, h₁, h₁', hν⟩ := hC.exists_isGood_triangles
    (G := repointedPin (underCell P hP R hA (K := cellIndex 2 ⦋2⦌ ⦋1⦌) z)) T T' y y' hT hT'
    (fun i => (hpt' i).trans (hpt i).symm) (hpt 0) (hpt 1) (hpt 2) eφ eψ
    (eπ.trans (hy 0 1 (by decide)).symm) (eπ'.trans (hy' 0 1 (by decide)).symm)
    (eρ.trans (hy 1 2 (by decide)).symm) (eρ'.trans (hy' 1 2 (by decide)).symm) hφ hψ
  refine (hface 1).2 ⟨f₁, f₂, ν, π₁, π₂, ?_, h₁.trans (hy 0 2 (by decide)),
    h₁'.trans (hy' 0 2 (by decide)), hν⟩
  simp only [op_id, CategoryTheory.Functor.map_id]
  exact eν

omit θ χ in
/-- Stacked good marked 2-cells compose. -/
theorem Closed.goodMarked_comp_one (hC : Closed P (markedComparison P.complete) R)
    (z : (((markedSpace P hP R hA).obj (1 : ℕ)).obj (op (cellIndex 2 ⦋1⦌ ⦋2⦌))) _⦋0⦌) :
    let face : Fin 3 → (((markedSpace P hP R hA).obj (1 : ℕ)).obj (op squareShape)) _⦋0⦌ := fun j =>
      squareCell (markedSpace P hP R hA) (a := 1) (b := 2) (𝟙 ⦋1⦌) (SimplexCategory.δ j) z
    face 2 ∈ goodMarked P hP R hA → face 0 ∈ goodMarked P hP R hA →
      face 1 ∈ goodMarked P hP R hA := by
  intro face h₂ h₀
  have hface (j : Fin 3) := mem_goodMarked_iff_exists (P := P) (hP := hP) (R := R) (hA := hA)
    (w := squareCell (markedSpace P hP R hA) (a := 1) (b := 2) (𝟙 ⦋1⦌) (SimplexCategory.δ j) z)
    (vertexPointAt_restrict (a := 1) (b := 2) z (𝟙 ⦋1⦌) (SimplexCategory.δ j) 0)
    (vertexPointAt_restrict (a := 1) (b := 2) z (𝟙 ⦋1⦌) (SimplexCategory.δ j) 1)
    (repointedPin_restrict (a := 1) (b := 2) z (𝟙 ⦋1⦌) (SimplexCategory.δ j))
    (markClassAt_restrict (a := 1) (b := 2) z (𝟙 ⦋1⦌) (SimplexCategory.δ j) 0 0 1 (Fin.zero_le _))
    (markClassAt_restrict (a := 1) (b := 2) z (𝟙 ⦋1⦌) (SimplexCategory.δ j) 1 0 1 (Fin.zero_le _))
  obtain ⟨f, f', φ, π, π', eφ, eπ, eπ', hφ⟩ := (hface 2).1 h₂
  obtain ⟨g, g', ψ, ρ, ρ', eψ, eρ, eρ', hψ⟩ := (hface 0).1 h₀
  simp only [op_id, CategoryTheory.Functor.map_id] at eφ eψ
  obtain ⟨χ', eχ, hχ⟩ := hC.exists_isGood_stack
    (t := repointedPin (underCell P hP R hA (K := cellIndex 2 ⦋1⦌ ⦋2⦌) z)) eφ eψ
    (eπ'.trans eρ.symm) hφ hψ
  refine (hface 1).2 ⟨f, g', χ', π, ρ', ?_, eπ, eρ', hχ⟩
  simp only [op_id, CategoryTheory.Functor.map_id]
  exact eχ

end BraidedDualizability.RigidField

end
