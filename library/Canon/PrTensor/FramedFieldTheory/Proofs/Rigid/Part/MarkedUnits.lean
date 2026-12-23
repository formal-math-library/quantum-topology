/-
Identities of the marked space of pointed cells.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.BrFusPart.Part.Identities
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.MarkMapComposites
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.Closure
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.PartRange

/-!
# Identities of the marked space

The marking of the identity of an object is the unit pointing of its point, which is valid, and
the identity of a valid marked 1-cell is good at the pointing of that cell. So the classes of
valid and good marked cells contain the identities.

* `BraidedDualizability.RigidField.Closed.validMarked_id`, `goodMarked_id`: the identities.
* `BraidedDualizability.RigidField.cellUnits_markedSpace`: the classes have the units.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

noncomputable section

universe u

open CategoryTheory Bicategory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace PrTensor
open CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink

namespace BraidedDualizability.RigidField

open Reading LevelOne FramedPart

/-- The laws of identities, on cells cut out of cells. -/
theorem cellUnits_of_restrictCell {C : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
    {V : Set (((C.obj (1 : ℕ)).obj (op arrShape)) _⦋0⦌)}
    {G : Set (((C.obj (1 : ℕ)).obj (op squareShape)) _⦋0⦌)}
    (hV : ∀ z, arrCell C (a := 0) (b := 0) (SimplexCategory.σ (0 : Fin 1)) (𝟙 ⦋0⦌) z ∈ V)
    (hG : ∀ z, arrCell C (a := 1) (b := 0) (𝟙 ⦋1⦌) (𝟙 ⦋0⦌) z ∈ V →
      squareCell C (a := 1) (b := 0) (𝟙 ⦋1⦌) (SimplexCategory.σ (0 : Fin 1)) z ∈ G) :
    CellUnits C V G where
  obj_unit x := by
    rw [hom_zeroIndex_ext (toZero arrShape) (cellIndexMap 2 (SimplexCategory.σ (0 : Fin 1))
      (𝟙 ⦋0⦌) ≫ toZero (cellIndex 2 ⦋0⦌ ⦋0⦌)), ← map_map_point]
    exact hV _
  arr_unit z hz := hG z (by
    have e : (C.obj (1 : ℕ)).map ((cellIndexFunctor 1 4).map
        (Prod.mkHom (𝟙 (⦋1⦌ : SimplexCategory)) (𝟙 (⦋0⦌ : SimplexCategory)))).op = 𝟙 _ := by
      rw [← prod_id, CategoryTheory.Functor.map_id, op_id, CategoryTheory.Functor.map_id]
    change (((C.obj (1 : ℕ)).map ((cellIndexFunctor 1 4).map
      (Prod.mkHom (𝟙 (⦋1⦌ : SimplexCategory)) (𝟙 (⦋0⦌ : SimplexCategory)))).op).app
        (op ⦋0⦌) z) ∈ V
    rw [e]
    exact hz)

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {e : (A.obj (0 : ℕ)).Obj}
  {hP : BrTensPresentation.IsStrictAtUnitTwo P e} {R : SubBrTens k} {hA : IsSymmetricMonoidal A}

/-- **The identity of an object is a valid marked 1-cell.** -/
theorem Closed.validMarked_id (hC : Closed P (markedComparison P.complete) R)
    (z : (((markedSpace P hP R hA).obj (1 : ℕ)).obj (op (cellIndex 2 ⦋0⦌ ⦋0⦌))) _⦋0⦌) :
    arrCell (markedSpace P hP R hA) (a := 0) (b := 0) (SimplexCategory.σ (0 : Fin 1)) (𝟙 ⦋0⦌) z ∈
      validMarked P hP R hA := by
  obtain ⟨T, y, hT, hpt, hy⟩ := exists_markedFace (a := 0) (b := 0) z 0
  let q := vertexPointAt P hP R (a := 0) (b := 0)
    (underCell P hP R hA (K := cellIndex 2 ⦋0⦌ ⦋0⦌) z) 0
  obtain ⟨-, f, c, hf, hc, -⟩ :=
    FFT.PointedSimplex.exists_unit_pointing T y (p := unitArr P hP q) (hpt 0).symm
  refine (mem_validMarked_iff (p := q) (q := q) (w := arrCell (markedSpace P hP R hA)
      (a := 0) (b := 0) (SimplexCategory.σ (0 : Fin 1)) (𝟙 ⦋0⦌) z)
    ((vertexPointAt_restrict (a := 0) (b := 0) (a' := 1) (b' := 0) z
      (SimplexCategory.σ (0 : Fin 1)) (𝟙 ⦋0⦌) 0).trans
      (congrArg (vertexPointAt P hP R (a := 0) (b := 0)
        (underCell P hP R hA (K := cellIndex 2 ⦋0⦌ ⦋0⦌) z)) (Subsingleton.elim (α := Fin 1) _ 0)))
    ((vertexPointAt_restrict (a := 0) (b := 0) (a' := 1) (b' := 0) z
      (SimplexCategory.σ (0 : Fin 1)) (𝟙 ⦋0⦌) 1).trans
      (congrArg (vertexPointAt P hP R (a := 0) (b := 0)
        (underCell P hP R hA (K := cellIndex 2 ⦋0⦌ ⦋0⦌) z)) (Subsingleton.elim (α := Fin 1) _ 0)))
    (repointedPin_restrict (a := 0) (b := 0) (a' := 1) (b' := 0) z
      (SimplexCategory.σ (0 : Fin 1)) (𝟙 ⦋0⦌))
    (markClassAt_restrict (a := 0) (b := 0) (a' := 1) (b' := 0) z
      (SimplexCategory.σ (0 : Fin 1)) (𝟙 ⦋0⦌) 0 0 1
      (Fin.zero_le _))).2 ⟨f, ?_, _, hc.trans (hy 0 0 le_rfl),
        (hC.isValid_rightUnitor (isPoint_vertexPointAt _ 0)).comp_iso (whiskerLeftIso _ c)⟩
  refine hf.trans ((congrArg (edgeOf _ · 0 0) hT).trans ?_)
  rw [show (𝟙 ⦋0⦌ : (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌) = SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 from
    SimplexCategory.isTerminalZero.hom_ext _ _]
  exact congrArg (fun θ => levelMap θ _) (SimplexCategory.isTerminalZero.hom_ext _ _)

/-- **The identity of a valid marked 1-cell is a good marked 2-cell.** -/
theorem goodMarked_id
    (z : (((markedSpace P hP R hA).obj (1 : ℕ)).obj (op (cellIndex 2 ⦋1⦌ ⦋0⦌))) _⦋0⦌)
    (hz : arrCell (markedSpace P hP R hA) (a := 1) (b := 0) (𝟙 ⦋1⦌) (𝟙 ⦋0⦌) z ∈
      validMarked P hP R hA) :
    squareCell (markedSpace P hP R hA) (a := 1) (b := 0) (𝟙 ⦋1⦌)
      (SimplexCategory.σ (0 : Fin 1)) z ∈ goodMarked P hP R hA := by
  obtain ⟨f, hf, π, hπ, h⟩ := (mem_validMarked_iff (w := arrCell (markedSpace P hP R hA)
      (a := 1) (b := 0) (𝟙 ⦋1⦌) (𝟙 ⦋0⦌) z)
    (vertexPointAt_restrict (a := 1) (b := 0) z (𝟙 ⦋1⦌) (𝟙 ⦋0⦌) 0)
    (vertexPointAt_restrict (a := 1) (b := 0) z (𝟙 ⦋1⦌) (𝟙 ⦋0⦌) 1)
    (repointedPin_restrict (a := 1) (b := 0) z (𝟙 ⦋1⦌) (𝟙 ⦋0⦌))
    (markClassAt_restrict (a := 1) (b := 0) z (𝟙 ⦋1⦌) (𝟙 ⦋0⦌) 0 0 1 (Fin.zero_le _))).1 hz
  have hv : ∀ v : Fin 2,
      markClassAt P hP R hA (K := cellIndex 2 ⦋1⦌ ⦋0⦌) z
          ((SimplexCategory.σ (0 : Fin 1)).toOrderHom v) (0 : Fin 2) 1 (Fin.zero_le _) =
        markClassAt P hP R hA (K := cellIndex 2 ⦋1⦌ ⦋0⦌) z (0 : Fin 1) (0 : Fin 2) 1
          (Fin.zero_le _) := fun v =>
    congrArg (fun i => markClassAt P hP R hA (K := cellIndex 2 ⦋1⦌ ⦋0⦌) z i (0 : Fin 2) 1
      (Fin.zero_le _)) (Subsingleton.elim (α := Fin 1) _ _)
  refine (mem_goodMarked_iff_exists (w := squareCell (markedSpace P hP R hA)
      (a := 1) (b := 0) (𝟙 ⦋1⦌) (SimplexCategory.σ (0 : Fin 1)) z)
    (vertexPointAt_restrict (a := 1) (b := 0) (a' := 1) (b' := 1) z (𝟙 ⦋1⦌)
      (SimplexCategory.σ (0 : Fin 1)) 0)
    (vertexPointAt_restrict (a := 1) (b := 0) (a' := 1) (b' := 1) z (𝟙 ⦋1⦌)
      (SimplexCategory.σ (0 : Fin 1)) 1)
    (repointedPin_restrict (a := 1) (b := 0) (a' := 1) (b' := 1) z (𝟙 ⦋1⦌)
      (SimplexCategory.σ (0 : Fin 1)))
    (markClassAt_restrict (a := 1) (b := 0) (a' := 1) (b' := 1) z (𝟙 ⦋1⦌)
      (SimplexCategory.σ (0 : Fin 1)) 0 0 1
      (Fin.zero_le _))
    (markClassAt_restrict (a := 1) (b := 0) (a' := 1) (b' := 1) z (𝟙 ⦋1⦌)
      (SimplexCategory.σ (0 : Fin 1)) 1 0 1
      (Fin.zero_le _))).2 ⟨f, f, 𝟙 f, π, π, ?_, hπ.trans (hv 0).symm, hπ.trans (hv 1).symm, ?_⟩
  · rw [op_id, CategoryTheory.Functor.map_id] at hf ⊢
    rw [op_id, CategoryTheory.Functor.map_id] at hf
    refine Eq.trans ?_ (HoArrow.id_eq_ofEdge _)
    exact (HoPoint.arrow_id _).trans (congrArg HoArrow.id hf)
  · rw [Bicategory.whiskerLeft_id]
    exact h.isGood_id

/-- **The classes of valid and good marked cells contain the identities.** -/
theorem cellUnits_markedSpace (hC : Closed P (markedComparison P.complete) R) :
    CellUnits (markedSpace P hP R hA) (validMarked P hP R hA) (goodMarked P hP R hA) :=
  cellUnits_of_restrictCell hC.validMarked_id goodMarked_id

end BraidedDualizability.RigidField

end
