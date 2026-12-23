/-
The first direction of a marked part and its rows of markings.
-/
import Canon.Lemmas.HigherCat.SegalSpaceInvariance
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.MarkedPart

/-!
# The rows of markings

The levels of a marked part in the first direction, at `0` in the others, are equivalent to the
rows of markings by the map keeping the marking, naturally in the diagram. So these rows are
Segal spaces when the marked part is one.

## Main definitions and results

* `BraidedDualizability.FramedPart.markRow`, `markRowMap`, `isWeakEquivalence_markRowMap`
* `markRowMap_naturality`, `isSegalSpace_markRow`
-/

universe u v w

open CategoryTheory Simplicial Opposite HigherCat Limits

noncomputable section

namespace BraidedDualizability.FramedPart

variable {n : ℕ} {J : Type w} [Category.{v} J] (M : J × SimplexCategoryᵒᵖ ⥤ SSet.{u})

/-- The row of markings at an object. -/
abbrev markRow (j : J) : SimplicialObject SSet.{u} :=
  Prod.sectR j SimplexCategoryᵒᵖ ⋙ M

/-- The map of rows of markings along a morphism. -/
def markRowHom {j j' : J} (f : j ⟶ j') : markRow M j ⟶ markRow M j' where
  app a := M.map (Prod.mkHom f (𝟙 a))
  naturality a b φ := by
    refine (M.map_comp _ _).symm.trans (Eq.trans ?_ (M.map_comp _ _))
    exact congrArg M.map (Prod.ext ((Category.id_comp f).trans (Category.comp_id f).symm)
      ((Category.comp_id φ).trans (Category.id_comp φ).symm))

/-- The powers of the markings, as the target of the markings at the vertices. -/
abbrev marksTarget : J ⥤ NUpleSimplicialSpace.{u} (n + 2) :=
  Functor.curry.obj (((M ⋙ Functor.const _) ⋙ vertexPowers n) ⋙ joinFirst n) ⋙ joinFirst (n + 1)

/-- The structure maps of the powers of the markings at a vertex. -/
theorem marksTarget_map_π (j : J) {K L : (Fin (n + 2) → SimplexCategory)ᵒᵖ} (f : K ⟶ L)
    (v : Fin ((L.unop 1).len + 1)) :
    ((marksTarget (n := n) M).obj j).map f ≫
        vertexPower.π (op (L.unop 1)) (M.obj (j, op (L.unop 0))) v =
      vertexPower.π (op (K.unop 1)) (M.obj (j, op (K.unop 0))) ((f.unop 1).toOrderHom v) ≫
        M.map (Prod.mkHom (𝟙 j) (f.unop 0).op) :=
  rfl

variable {M} (B : J ⥤ NUpleSimplicialSpace.{u} (n + 2)) (p : M ⟶ rowObjects B)

/-- The index `(a, 0, …, 0)`. -/
abbrev rowIndex (a : SimplexCategoryᵒᵖ) : (Fin (n + 2) → SimplexCategory)ᵒᵖ :=
  op ((sliceFunctor 0 (zeroIndex (n + 2))).obj a.unop)

/-- The marking of a point of the marked part at `(a, 0, …, 0)`. -/
def markRowApp (j : J) (a : SimplexCategoryᵒᵖ) :
    (((markedPart B p).obj j).slice 0 (zeroIndex (n + 2))).obj a ⟶ M.obj (j, a) :=
  ((markedPartMarks B p).app j).app (rowIndex a) ≫ vertexPower.π (op ⦋0⦌) (M.obj (j, a)) 0

/-- The markings at the vertices are natural. -/
theorem map_markedPartMarks_π (j : J) {K L : (Fin (n + 2) → SimplexCategory)ᵒᵖ} (f : K ⟶ L)
    (v : Fin ((L.unop 1).len + 1)) :
    ((markedPart B p).obj j).map f ≫ ((markedPartMarks B p).app j).app L ≫
        vertexPower.π (op (L.unop 1)) (M.obj (j, op (L.unop 0))) v =
      (((markedPartMarks B p).app j).app K ≫
        vertexPower.π (op (K.unop 1)) (M.obj (j, op (K.unop 0))) ((f.unop 1).toOrderHom v)) ≫
        M.map (Prod.mkHom (𝟙 j) (f.unop 0).op) := by
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (((markedPartMarks B p).app j).naturality f)).trans ?_)
  exact (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (marksTarget_map_π M j f v)).trans (Category.assoc _ _ _).symm)

/-- The markings are natural in the first direction. -/
theorem markRowApp_map (j : J) {a b : SimplexCategoryᵒᵖ} (φ : a ⟶ b) :
    (((markedPart B p).obj j).slice 0 (zeroIndex (n + 2))).map φ ≫ markRowApp B p j b =
      markRowApp B p j a ≫ M.map (Prod.mkHom (𝟙 j) φ) := by
  exact map_markedPartMarks_π B p j ((sliceFunctor 0 (zeroIndex (n + 2))).op.map φ) 0

/-- The map from the first direction of the marked part to the row of markings. -/
def markRowMap (j : J) :
    ((markedPart B p).obj j).slice 0 (zeroIndex (n + 2)) ⟶ markRow M j where
  app a := markRowApp B p j a
  naturality _ _ φ := markRowApp_map B p j φ

/-- The markings are natural in the diagram. -/
theorem markRowApp_naturality {j j' : J} (f : j ⟶ j') (a : SimplexCategoryᵒᵖ) :
    ((markedPart B p).map f).app (op ((sliceFunctor 0 (zeroIndex (n + 2))).obj a.unop)) ≫
        markRowApp B p j' a = markRowApp B p j a ≫ M.map (Prod.mkHom f (𝟙 a)) := by
  have h := congrArg (fun t => NatTrans.app t
    (op ((sliceFunctor 0 (zeroIndex (n + 2))).obj a.unop))) ((markedPartMarks B p).naturality f)
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ vertexPower.π (op ⦋0⦌) (M.obj (j', a)) 0) h).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) rfl) |>.trans (Category.assoc _ _ _).symm))

/-- The maps to the rows are natural in the diagram. -/
theorem markRowMap_naturality {j j' : J} (f : j ⟶ j') :
    Functor.whiskerLeft (sliceFunctor 0 (zeroIndex (n + 2))).op ((markedPart B p).map f) ≫
        markRowMap B p j' = markRowMap B p j ≫ markRowHom M f := by
  exact NatTrans.ext (funext fun a => markRowApp_naturality B p f a)

/-- The markings at the index of a vertex are an equivalence. -/
theorem isWeakEquivalence_repointedMarks_app (j : J) (a : SimplexCategoryᵒᵖ)
    (k : Fin (n + 1) → SimplexCategory) (hk : k = (consFunctor n).obj (⦋0⦌, zeroIndex n)) :
    IsWeakEquivalence (((repointedMarks (rows B) p).app (j, a)).app (op k)) := by
  subst hk
  obtain ⟨w, hw, -, e⟩ := exists_markedObjects (B := B) (p := p) j a
  refine IsWeakEquivalence.of_comp_left hw ?_
  have := isIso_vertexPower_π_zero (M.obj (j, a))
  have hl : IsIso (vertexPower.lift (op ⦋0⦌) fun _ => 𝟙 (M.obj (j, a))) :=
    ⟨vertexPower.π (op ⦋0⦌) _ 0, vertexPower.lift_π _ _, by
      rw [← cancel_mono (vertexPower.π (op ⦋0⦌) (M.obj (j, a)) 0), Category.assoc,
        vertexPower.lift_π, Category.comp_id, Category.id_comp]⟩
  exact (congrArg IsWeakEquivalence e).mpr (@isWeakEquivalence_of_isIso _ _ _ hl)

/-- **The map to the row of markings is an equivalence.** -/
theorem isWeakEquivalence_markRowMap (j : J) (a : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence ((markRowMap B p j).app a) := by
  have h := isWeakEquivalence_repointedMarks_app B p j a
    (fun i => (rowIndex (n := n) a).unop i.succ) (funext fun i => Fin.cases rfl (fun _ => rfl) i)
  have := isIso_vertexPower_π_zero (M.obj (j, a))
  exact h.comp (isWeakEquivalence_of_isIso (vertexPower.π (op ⦋0⦌) (M.obj (j, a)) 0))

/-- A row of markings of a marked part that is a Segal space is one. -/
theorem isSegalSpace_markRow (j : J)
    (h : IsSegalSpace (((markedPart B p).obj j).slice 0 (zeroIndex (n + 2))))
    (hM : ∀ a, SSet.KanComplex (M.obj (j, a))) : IsSegalSpace (markRow M j) :=
  (isSegalSpace_iff_of_isWeakEquivalence (markRowMap B p j)
    (fun _ => isWeakEquivalence_markRowMap B p j _) h.1 (fun _ => hM _)).1 h

end BraidedDualizability.FramedPart

end
