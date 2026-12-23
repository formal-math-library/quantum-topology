/-
Pointings of the pinned edges between new objects as markings of vertices.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.ReadingClassMap

/-!
# Markings of vertices with two objects

A marking of a coherent chain of length one is its pointing from the first object to the second.
So a marking of a vertex of the level `(1, 0, …, 0)` of a change of objects is a pointing of its
pinned edge between the pinned edges of its two new objects; at a degenerate vertex it is the
pointing of the identity, moved to the degenerate edge.

## Main results

* `BraidedDualizability.FFT.ChainData.bijective_pointing_one`
* `BraidedDualizability.FramedPart.existsUnique_valueMarking_pointing`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace BraidedDualizability.FFT

variable {W : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ}

namespace ChainData

/-- A marking of a coherent chain of length one is its pointing between the two objects. -/
theorem bijective_pointing_one {P : ChainData h 1} (hP : P.IsCoherent) :
    Function.Bijective fun y : P.Marking ↦ y.pointing 0 1 (Fin.zero_le _) := by
  refine ⟨fun y y' e ↦ Marking.ext (funext fun i ↦ funext fun j ↦ funext fun hij ↦ ?_),
    fun π ↦ ?_⟩
  · match i, j, hij with
    | 0, 0, _ => exact (y.pointing_unit 0).trans (y'.pointing_unit 0).symm
    | 0, 1, _ => exact e
    | 1, 0, hij => exact absurd hij (by decide)
    | 1, 1, _ => exact (y.pointing_unit 1).trans (y'.pointing_unit 1).symm
  · let F : ∀ i j (hij : i ≤ j), Pointing (P.point i) (P.point j) (P.arr i j hij) :=
      fun i j hij ↦ match i, j, hij with
        | 0, 0, _ => moveTo (idPointing (P.point 0)) (P.unit 0).hom
        | 0, 1, _ => π
        | 1, 0, hij => absurd hij (by decide)
        | 1, 1, _ => moveTo (idPointing (P.point 1)) (P.unit 1).hom
    refine ⟨{ pointing := F, pointing_unit := fun i ↦ ?_,
              pointing_comp := fun i j l hij hjl ↦ ?_ }, rfl⟩
    · match i with
      | 0 => rfl
      | 1 => rfl
    · match i, j, l, hij, hjl with
      | 0, 0, 0, _, _ =>
        exact (hP.compPointing_unit_left (moveTo (idPointing (P.point 0)) (P.unit 0).hom)).symm
      | 0, 0, 1, _, _ => exact (hP.compPointing_unit_left π).symm
      | 0, 1, 0, _, hjl => exact absurd hjl (by decide)
      | 0, 1, 1, _, _ => exact (hP.compPointing_unit_right π).symm
      | 1, 0, _, hij, _ => exact absurd hij (by decide)
      | 1, 1, 0, _, hjl => exact absurd hjl (by decide)
      | 1, 1, 1, _, _ =>
        exact (hP.compPointing_unit_left (moveTo (idPointing (P.point 1)) (P.unit 1).hom)).symm

end ChainData

/-- Equal edges join equal marks. -/
theorem markedBicat_eq {a b a' b' : MarkedBicat h} {p : MarkedArr h a b} {p' : MarkedArr h a' b'}
    (e : p.edge = p'.edge) : a = a' ∧ b = b' :=
  ⟨congrArg MarkedBicat.mk
      (p.start_eq.symm.trans ((congrArg (fun t ↦ markOf σ (startOf t)) e).trans p'.start_eq)),
    congrArg MarkedBicat.mk
      (p.end_eq.symm.trans ((congrArg (fun t ↦ markOf σ (endOf t)) e).trans p'.end_eq))⟩

/-- Pointings between equal edges correspond by their arrows. -/
theorem existsUnique_pointing_arrow {a b c a' b' c' : MarkedBicat h} {p : MarkedArr h a b}
    {q : MarkedArr h a c} {f : MarkedArr h b c} {p' : MarkedArr h a' b'} {q' : MarkedArr h a' c'}
    {f' : MarkedArr h b' c'} (ep : p.edge = p'.edge) (eq : q.edge = q'.edge)
    (ef : f.edge = f'.edge) (π : Pointing p q f) :
    ∃! π' : Pointing p' q' f', HoPoint.arrow π' = HoPoint.arrow π := by
  obtain ⟨rfl, rfl⟩ := markedBicat_eq ep
  obtain ⟨-, rfl⟩ := markedBicat_eq eq
  obtain rfl := markedArr_ext ep
  obtain rfl := markedArr_ext eq
  obtain rfl := markedArr_ext ef
  exact ⟨π, rfl, fun _ e ↦ HoPoint.arrow_injective e⟩

/-- A pointing of the edge of a pointed simplex of length one is that of exactly one marking. -/
theorem PointedSimplex.existsUnique_marking_arrow (P : PointedSimplex h 1)
    {a b c : MarkedBicat h} {p : MarkedArr h a b} {q : MarkedArr h a c} {f : MarkedArr h b c}
    (hp : P.point 0 = p.edge) (hq : P.point 1 = q.edge) (hf : P.simplex = f.edge)
    (π : Pointing p q f) :
    ∃! y : P.chain.Marking,
      HoPoint.arrow π = HoPoint.arrow (y.pointing 0 1 (Fin.zero_le _)) := by
  obtain ⟨π', hπ, -⟩ := existsUnique_pointing_arrow (p' := P.chain.point 0) (q' := P.chain.point 1)
    (f' := P.chain.arr 0 1 (Fin.zero_le _)) hp.symm hq.symm
    (hf.symm.trans (CobordismLow.DimensionTwo.DualPart.edgeOf_self _).symm) π
  obtain ⟨y, hy⟩ := (ChainData.bijective_pointing_one P.isCoherent_chain).2 π'
  exact ⟨y, hπ.symm.trans (congrArg _ hy.symm), fun y' h' ↦
    (ChainData.bijective_pointing_one P.isCoherent_chain).1
      ((HoPoint.arrow_injective (h'.symm.trans hπ.symm)).trans hy.symm)⟩

end BraidedDualizability.FFT

namespace BraidedDualizability.FramedPart

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} {e : (A.obj (0 : ℕ)).Obj}
  {Q : SegalGamma ⥤ SSet.{u}} {τ : Q ⟶ pointFibre A e} {m : SegalGamma}
  (x : (simplices (rowObjects (repointed A (pointingTarget τ)))).obj ((m, op ⦋1⦌), op ⦋0⦌))
  (hA : ∀ m, IsNUpleSegal (A.obj m)) {b X Y : MarkedBicat (cellsMarked hA m)} {p₀ : b ⟶ X}
  {p₁ : b ⟶ Y} {f : X ⟶ Y}

/-- **A pointing of the pinned edge of a vertex is that of one marking.** -/
theorem existsUnique_valueMarking_pointing
    (hp₀ : p₀.edge = pointEdge ((τ.app m).app (op ⦋0⦌) (repointedObject (rowCell x) 0)))
    (hp₁ : p₁.edge = pointEdge ((τ.app m).app (op ⦋0⦌) (repointedObject (rowCell x) 1)))
    (hf : f.edge = repointedPin (rowCell x)) (π : p₁ ⟶ p₀ ≫ f) :
    ∃! y : (readingMarks hA).obj (vertexElement x), HoPoint.arrow π =
      HoPoint.arrow ((valueMarking x hA y).pointing 0 1 (Fin.zero_le _)) :=
  (bijective_valueMarking x hA).existsUnique_iff.1
    ((valueSimplex x hA).existsUnique_marking_arrow ((valueSimplex_point x hA 0).trans hp₀.symm)
      ((valueSimplex_point x hA 1).trans hp₁.symm)
      ((valueSimplex_simplex x hA).trans hf.symm) π)

end BraidedDualizability.FramedPart

end
