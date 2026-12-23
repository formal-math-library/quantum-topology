/-
Cells of the pointed space over good 2-morphisms.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.BrFusPart.Part.Identities
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.EdgeClass
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.RepointedEdges
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.RepointedLifts

/-!
# Cells of the pointed space over good 2-morphisms

A class of arrows of pinned 1-cells of the pointed space between new objects whose image is a
good 2-morphism of the presented space has a good 2-cell in its component: the class is an edge
between isomorphisms, the reading of this edge is the reading of a 2-cell with exactly these
objects, and good 2-morphisms stay good after conjugation by isomorphisms.

* `BraidedDualizability.RigidField.pointedArr`: the point at an object, with its target named.
* `BraidedDualizability.RigidField.exists_pointed_square`: squares over classes of arrows.
* `BraidedDualizability.RigidField.exists_good_square`: good 2-cells over good 2-morphisms.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

noncomputable section

universe u

open CategoryTheory Bicategory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace PrTensor
open CobordismLow.DimensionTwo.DualPart

namespace BraidedDualizability.RigidField

open Reading LevelOne FramedPart

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {e : (A.obj (0 : ℕ)).Obj}
  {hP : BrTensPresentation.IsStrictAtUnitTwo P e} {R : SubBrTens k}

variable (P hP R) in
/-- The projection of the pointed space. -/
abbrev pointedι : pointed P hP R ⟶ A :=
  repointedι (n := 2 + 1) A (pointSpaceTarget P hP R)

/-- The vertex of the point fibre of an object of the pointed space at `⟨1⟩`. -/
abbrev objectPointAt (q : ((pointSpace P hP R).obj (1 : ℕ)) _⦋0⦌) :
    ((pointFibre A e).obj (1 : ℕ)) _⦋0⦌ :=
  ((pointSpaceι P hP R).app (1 : ℕ)).app (op ⦋0⦌) q

/-- The 1-morphism out of the unit at an object, with a given name of its target. -/
abbrev pointedArr (q : ((pointSpace P hP R).obj (1 : ℕ)) _⦋0⦌)
    {x : levelHomotopyBicat P.complete.1.1} (hx : x = ⟨pointEnd (objectPointAt q)⟩) :
    labelObj P (markedComparison P.complete) (vectObj P (markedComparison P.complete)) ⟶ x where
  edge := pointEdge (objectPointAt q)
  start_eq := (unitArr P hP (objectPointAt q)).start_eq
  end_eq := (unitArr P hP (objectPointAt q)).end_eq.trans (congrArg MarkedBicat.mark hx).symm

/-- The point at an object is a point. -/
theorem isPoint_pointedArr (q : ((pointSpace P hP R).obj (1 : ℕ)) _⦋0⦌)
    {x : levelHomotopyBicat P.complete.1.1} (hx : x = ⟨pointEnd (objectPointAt q)⟩) :
    IsPoint P (markedComparison P.complete) R (pointedArr q hx) := by
  subst hx
  have h := (mem_range_pointSpaceι P hP R).1 ⟨q, rfl⟩ (𝟙 _)
  rwa [CategoryTheory.Functor.map_id] at h

section Pointings

variable {q₀ q₁ : ((pointSpace P hP R).obj (1 : ℕ)) _⦋0⦌}
  {x y : levelHomotopyBicat P.complete.1.1} (hx : x = ⟨pointEnd (objectPointAt q₀)⟩)
  (hy : y = ⟨pointEnd (objectPointAt q₁)⟩)

/-- A valid cell with given objects has a valid pointing between their points. -/
theorem exists_valid_pointing {z : (((pointed P hP R).obj (1 : ℕ)).obj (op arrShape)) _⦋0⦌}
    (h : IsValidCell P hP R z) (h₀ : repointedObject z 0 = q₀) (h₁ : repointedObject z 1 = q₁)
    (f : x ⟶ y) (hf : f.edge = repointedPin z) :
    ∃ π : pointedArr q₁ hy ⟶ pointedArr q₀ hx ≫ f,
      IsValid P (markedComparison P.complete) R π := by
  subst h₀ h₁ hx hy
  obtain ⟨f₀, hf₀, π, hπ⟩ := h
  obtain rfl : f₀ = f := FFT.markedArr_ext (hf₀.trans hf.symm)
  exact ⟨π, hπ⟩

/-- A cell over a validly pointed 1-morphism is valid. -/
theorem isValidCell_of_pointing {z : (((pointed P hP R).obj (1 : ℕ)).obj (op arrShape)) _⦋0⦌}
    (h₀ : repointedObject z 0 = q₀) (h₁ : repointedObject z 1 = q₁) (f : x ⟶ y)
    (hf : f.edge = repointedPin z) (π : pointedArr q₁ hy ⟶ pointedArr q₀ hx ≫ f)
    (hπ : IsValid P (markedComparison P.complete) R π) : IsValidCell P hP R z := by
  subst h₀ h₁ hx hy
  exact ⟨f, hf, π, hπ⟩

/-- A square over a good 2-morphism is good. -/
theorem isGoodCell_of_pointings {z : (((pointed P hP R).obj (1 : ℕ)).obj (op squareShape)) _⦋0⦌}
    (h₀ : repointedObject z 0 = q₀) (h₁ : repointedObject z 1 = q₁) {f f' : x ⟶ y} (μ : f ⟶ f')
    (hμ : HoPoint.arrow μ = HoArrow.ofEdge (repointedPin z))
    (π : pointedArr q₁ hy ⟶ pointedArr q₀ hx ≫ f) (σ : pointedArr q₁ hy ⟶ pointedArr q₀ hx ≫ f')
    (h : IsGood P (markedComparison P.complete) R π σ (pointedArr q₀ hx ◁ μ)) :
    IsGoodCell P hP R z := by
  subst h₀ h₁ hx hy
  exact ⟨f, f', μ, π, σ, hμ, h⟩

end Pointings

/-- A good 2-morphism whiskered by a point stays good after conjugation by isomorphisms. -/
theorem exists_isGood_whiskerLeft_conj {B : Type*} [Bicategory B]
    {C₀ : Comparison P.complete B} {x y : B} {p : labelObj P C₀ (vectObj P C₀) ⟶ x}
    {q : labelObj P C₀ (vectObj P C₀) ⟶ y} {f f' g g' : x ⟶ y} {π : q ⟶ p ≫ f}
    {σ : q ⟶ p ≫ f'} {μ : f ⟶ f'} (h : IsGood P C₀ R π σ (p ◁ μ)) (i : g ≅ f) (j : f' ≅ g') :
    ∃ (π' : q ⟶ p ≫ g) (σ' : q ⟶ p ≫ g'),
      IsGood P C₀ R π' σ' (p ◁ (i.hom ≫ μ ≫ j.hom)) := by
  refine ⟨π ≫ (whiskerLeftIso p i).inv, σ ≫ (whiskerLeftIso p j).hom, ?_⟩
  have := (h.iso_comp (whiskerLeftIso p i)).comp_iso (whiskerLeftIso p j)
  simpa using this

/-- The rows of the 1-cells of the pointed space are Segal spaces. -/
theorem isSegalSpace_pointed_row (hA : IsSymmetricMonoidal A) (a : SimplexCategoryᵒᵖ) :
    IsSegalSpace ((((pointed P hP R).obj (1 : ℕ)).cells 1).obj a) :=
  have := kanComplex_pointSpace P hP R hA (1 : ℕ)
  (isNUpleSegal_repointed (g := pointSpaceTarget P hP R) (hA.1 (1 : ℕ)).1).isSegalSpace_cells_row
    (by omega) a

/-- The columns of the 1-cells of the pointed space are Segal spaces. -/
theorem isSegalSpace_pointed_column (hA : IsSymmetricMonoidal A) (b : SimplexCategoryᵒᵖ) :
    IsSegalSpace ((((pointed P hP R).obj (1 : ℕ)).cells 1) ⋙ (CategoryTheory.evaluation _ _).obj b) :=
  have := kanComplex_pointSpace P hP R hA (1 : ℕ)
  (isNUpleSegal_repointed (g := pointSpaceTarget P hP R) (hA.1 (1 : ℕ)).1).isSegalSpace_cells_column
    one_pos (by omega) b

/-- The length of indices of a 4-fold space, as the statements on re-pointed spaces spell it. -/
theorem two_add_one_add_one : 2 + 1 + 1 = 4 := rfl

/-- Squares of the pointed space over classes of arrows between new objects. -/
theorem exists_pointed_square (hA : IsSymmetricMonoidal A)
    {x y : HoPoint ((isMarked_pinned (isSegalSpace_pointed_row (P := P) (hP := hP) (R := R) hA)
      (isSegalSpace_pointed_column hA)).isPinned.segal 1)} (m : x ⟶ y)
    {q : Fin 2 → ((pointSpace P hP R).obj (1 : ℕ)) _⦋0⦌}
    (hu : ∀ i, marksOf x.point i = objectVertex (pointSpaceTarget P hP R) (1 : ℕ) (q i)) :
    ∃ (w : (((pointed P hP R).obj (1 : ℕ)).obj (op squareShape)) _⦋0⦌)
      (s t : HoPoint ((isMarked_pinned
        (fun a => P.complete.1.1.isSegalSpace_cells_row (j := 1) (by omega) a)
        (fun b => P.complete.1.1.isSegalSpace_cells_column (j := 1) one_pos (by omega) b)
          ).isPinned.segal 1))
      (μ₀ : s ⟶ t)
      (i : (HoPoint.map ((pinnedMap (Bridge.cellsMap 1 ((pointedι P hP R).app (1 : ℕ)))).app
        (op ⦋1⦌))).obj x ≅ s)
      (i' : t ≅ (HoPoint.map ((pinnedMap (Bridge.cellsMap 1 ((pointedι P hP R).app (1 : ℕ)))).app
        (op ⦋1⦌))).obj y),
      SSet.π₀.mk w = underlyingCell (x := x.point) (y := y.point) m ∧
        (∀ l, repointedObject w l = q l) ∧
        HoPoint.arrow μ₀ = HoArrow.ofEdge (repointedPin w) ∧
        (HoPoint.map ((pinnedMap (Bridge.cellsMap 1 ((pointedι P hP R).app (1 : ℕ)))).app
          (op ⦋1⦌))).map m = i.hom ≫ μ₀ ≫ i'.hom ∧
        (∀ l, marksOf s.point l = objectMark (pointSpaceTarget P hP R) (1 : ℕ) (q l)) ∧
        ∀ l, marksOf t.point l = objectMark (pointSpaceTarget P hP R) (1 : ℕ) (q l) := by
  have := kanComplex_pointSpace P hP R hA (1 : ℕ)
  have key := @exists_repointed_square 2 _ _ A _ (pointSpaceTarget P hP R) (1 : ℕ)
  revert x y m q hu
  unfold pointedι pointed squareShape at *
  -- spell the number of directions of the spaces as `4`, that of the re-pointed objects stays
  dsimp +instances only [two_add_one_add_one] at key ⊢
  intro x y m q hu
  exact @key _ (hA.1 (1 : ℕ)).1 (isSegalSpace_pointed_row hA) (isSegalSpace_pointed_column hA)
    (fun a => P.complete.1.1.isSegalSpace_cells_row (by omega) a)
    (fun b => P.complete.1.1.isSegalSpace_cells_column one_pos (by omega) b) x y m q hu

/-- **Good 2-cells over good 2-morphisms.** A class of arrows of pinned 1-cells between new
objects over a good 2-morphism has a good 2-cell in its component. -/
theorem exists_good_square (hA : IsSymmetricMonoidal A)
    {u v : levelPoint (pinned (((pointed P hP R).obj (1 : ℕ)).cells 1)) 1}
    (m : SSet.π₀ (mapSpace ((pinned (((pointed P hP R).obj (1 : ℕ)).cells 1)).obj (op ⦋1⦌)) u v))
    {q : Fin 2 → ((pointSpace P hP R).obj (1 : ℕ)) _⦋0⦌}
    (hu : ∀ i, marksOf u i = objectVertex (pointSpaceTarget P hP R) (1 : ℕ) (q i))
    {x y : levelHomotopyBicat P.complete.1.1} (hx : x = ⟨pointEnd (objectPointAt (q 0))⟩)
    (hy : y = ⟨pointEnd (objectPointAt (q 1))⟩) {f f' : x ⟶ y} (μ : f ⟶ f')
    (hμ : HoArrow.map ((pinnedMap (Bridge.cellsMap 1
      ((pointedι P hP R).app (1 : ℕ)))).app (op ⦋1⦌))
        (⟨u, v, m⟩ : HoArrow _) = HoPoint.arrow μ)
    {π : pointedArr (q 1) hy ⟶ pointedArr (q 0) hx ≫ f}
    {σ : pointedArr (q 1) hy ⟶ pointedArr (q 0) hx ≫ f'}
    (h : IsGood P (markedComparison P.complete) R π σ (pointedArr (q 0) hx ◁ μ)) :
    ∃ w : (((pointed P hP R).obj (1 : ℕ)).obj (op squareShape)) _⦋0⦌,
      SSet.π₀.mk w = underlyingCell m ∧ IsGoodCell P hP R w := by
  obtain ⟨w, s, t, μ₀, i, i', hw, hq, hμ₀, hm, hs, ht⟩ :=
    exists_pointed_square hA (x := ⟨u⟩) (y := ⟨v⟩) m hu
  refine ⟨w, hw, ?_⟩
  obtain ⟨fe, fs, ft⟩ := f
  obtain rfl : _ = fe := congrArg HoArrow.src hμ
  obtain ⟨fe', fs', ft'⟩ := f'
  obtain rfl : _ = fe' := congrArg HoArrow.tgt hμ
  let s' : x ⟶ y := ⟨s.point,
    (marksOf_levelMap (SimplexCategory.δ (1 : Fin 2)) _ 0).trans
      ((hs 0).trans ((objectMark_pointSpaceTarget _).trans (congrArg MarkedBicat.mark hx).symm)),
    (marksOf_levelMap (SimplexCategory.δ (0 : Fin 2)) _ 0).trans
      ((hs 1).trans ((objectMark_pointSpaceTarget _).trans (congrArg MarkedBicat.mark hy).symm))⟩
  let t' : x ⟶ y := ⟨t.point,
    (marksOf_levelMap (SimplexCategory.δ (1 : Fin 2)) _ 0).trans
      ((ht 0).trans ((objectMark_pointSpaceTarget _).trans (congrArg MarkedBicat.mark hx).symm)),
    (marksOf_levelMap (SimplexCategory.δ (0 : Fin 2)) _ 0).trans
      ((ht 1).trans ((objectMark_pointSpaceTarget _).trans (congrArg MarkedBicat.mark hy).symm))⟩
  let a : (⟨_, fs, ft⟩ : x ⟶ y) ≅ s' := isoOfCell i
  let b : t' ≅ (⟨_, fs', ft'⟩ : x ⟶ y) := isoOfCell i'
  let ν : s' ⟶ t' := μ₀
  have hμ' : μ = a.hom ≫ ν ≫ b.hom :=
    HoPoint.arrow_injective (hμ.symm.trans (congrArg HoPoint.arrow hm))
  obtain ⟨π', σ', h'⟩ := exists_isGood_whiskerLeft_conj h a.symm b.symm
  refine isGoodCell_of_pointings hx hy (hq 0) (hq 1) ν hμ₀ π' σ' ?_
  have hν' : a.symm.hom ≫ μ ≫ b.symm.hom = ν := by rw [hμ']; simp
  rwa [hν'] at h'

end BraidedDualizability.RigidField

end
