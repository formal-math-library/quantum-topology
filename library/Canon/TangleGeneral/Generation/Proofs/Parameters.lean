import Canon.TangleGeneral.Generation.Proofs.Turn
import Canon.HigherCat.ExtendedSingular

/-!
# The parameters of the extrema and of the pairs of framed curves

An extremum of a framed curve has as parameter its turn, a pair of a minimum and a maximum a turn
and a sign. The simplices of parameters are the continuous families of them over extended
simplices, which is how families of tangles are parametrised, and a family of curves with a chosen
horizontal point in each member reads one. The readings commute with pullbacks and with selections
of intervals.

## Main definitions

* `TangleGeneral.Generation.turnSet`: the simplicial set of turns.
* `TangleGeneral.Generation.signedTurnSet`: the simplicial set of turns with signs.
* `TangleGeneral.Generation.readTurn`: the simplex of turns at chosen horizontal points.

## Main results

* `TangleGeneral.Generation.map_readTurn`: readings commute with pullbacks.
* `TangleGeneral.Generation.readTurn_reindex`: readings commute with selections of intervals.
-/

open CategoryTheory Metric unitInterval HigherTangle HigherBord HigherCat

noncomputable section

namespace TangleGeneral.Generation

/-- **The simplicial set of turns**: continuous families over extended simplices. -/
abbrev turnSet (r k : ℕ) : SSet.{0} :=
  ContinuousMap.yonedaPresheaf extSimplexTop (Turn r k)

/-- **The simplicial set of turns with signs.** -/
abbrev signedTurnSet (r k : ℕ) : SSet.{0} :=
  ContinuousMap.yonedaPresheaf extSimplexTop (Turn r k × Bool)

variable {r k l m : ℕ} {K K' : Fin (k + 1) → ℕ} {z : TangSimplex r k 1 K l}

/-- The horizontal points of a pullback, among those of the family. -/
def spatialHorizontal (f : Fin m.succ → Fin l.succ) :
    C(HorizontalPoint (z.spatial f), HorizontalPoint z) :=
  ⟨fun p => ⟨spatialPoint f p.1, (tangentLift_zero_horizontal_iff z (spatialPoint f p.1)).1
      (tangentLift_spatial z f p.1 0 ▸ (tangentLift_zero_horizontal_iff _ p.1).2 p.2)⟩,
    ((spatialPoint f).continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- The horizontal points of a selection of intervals, among those of the family. -/
def reindexHorizontal (g : ∀ i : Fin (k + 1), Fin (K' i).succ →o Fin (K i).succ) :
    C(HorizontalPoint (z.reindex g), HorizontalPoint z) :=
  ⟨fun p => ⟨reindexPoint g p.1, (tangentLift_zero_horizontal_iff z (reindexPoint g p.1)).1
      (tangentLift_reindex z g p.1 0 ▸ (tangentLift_zero_horizontal_iff _ p.1).2 p.2)⟩,
    ((reindexPoint g).continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- Turns do not change under pullbacks. -/
theorem turnAt_spatial (f : Fin m.succ → Fin l.succ) (p : HorizontalPoint (z.spatial f)) :
    turnAt (z.spatial f) p = turnAt z (spatialHorizontal f p) :=
  Subtype.ext (ContinuousMap.ext fun t => tangentLift_spatial z f p.1 t)

/-- Turns do not change under selections of intervals. -/
theorem turnAt_reindex (g : ∀ i : Fin (k + 1), Fin (K' i).succ →o Fin (K i).succ)
    (p : HorizontalPoint (z.reindex g)) :
    turnAt (z.reindex g) p = turnAt z (reindexHorizontal g p) :=
  Subtype.ext (ContinuousMap.ext fun t => tangentLift_reindex z g p.1 t)

variable (z) in
/-- **The simplex of turns at chosen horizontal points.** -/
def readTurn (p : C(ExtSimplex l, HorizontalPoint z)) :
    (turnSet r k).obj (Opposite.op (SimplexCategory.mk l)) :=
  show C(ExtSimplex l, Turn r k) from (turnAt z).comp p

variable (z) in
/-- The simplex of turns with signs at chosen horizontal points with chosen signs. -/
def readSignedTurn (p : C(ExtSimplex l, HorizontalPoint z)) (b : C(ExtSimplex l, Bool)) :
    (signedTurnSet r k).obj (Opposite.op (SimplexCategory.mk l)) :=
  show C(ExtSimplex l, Turn r k × Bool) from ((turnAt z).comp p).prodMk b

/-- **Readings commute with pullbacks.** -/
theorem map_readTurn (φ : SimplexCategory.mk m ⟶ SimplexCategory.mk l)
    (p : C(ExtSimplex l, HorizontalPoint z))
    (p' : C(ExtSimplex m, HorizontalPoint (z.spatial φ.toOrderHom)))
    (h : ∀ s, spatialHorizontal φ.toOrderHom (p' s) = p (ExtSimplex.map φ.toOrderHom s)) :
    (turnSet r k).map φ.op (readTurn z p) = readTurn (z.spatial φ.toOrderHom) p' :=
  ContinuousMap.ext fun s =>
    (congrArg (turnAt z) (h s)).symm.trans (turnAt_spatial φ.toOrderHom (p' s)).symm

/-- Readings with signs commute with pullbacks. -/
theorem map_readSignedTurn (φ : SimplexCategory.mk m ⟶ SimplexCategory.mk l)
    (p : C(ExtSimplex l, HorizontalPoint z)) (b : C(ExtSimplex l, Bool))
    (p' : C(ExtSimplex m, HorizontalPoint (z.spatial φ.toOrderHom))) (b' : C(ExtSimplex m, Bool))
    (h : ∀ s, spatialHorizontal φ.toOrderHom (p' s) = p (ExtSimplex.map φ.toOrderHom s))
    (hb : ∀ s, b' s = b (ExtSimplex.map φ.toOrderHom s)) :
    (signedTurnSet r k).map φ.op (readSignedTurn z p b) =
      readSignedTurn (z.spatial φ.toOrderHom) p' b' :=
  ContinuousMap.ext fun s => Prod.ext
    ((congrArg (turnAt z) (h s)).symm.trans (turnAt_spatial φ.toOrderHom (p' s)).symm) (hb s).symm

/-- **Readings commute with selections of intervals.** -/
theorem readTurn_reindex (g : ∀ i : Fin (k + 1), Fin (K' i).succ →o Fin (K i).succ)
    (p : C(ExtSimplex l, HorizontalPoint z)) (p' : C(ExtSimplex l, HorizontalPoint (z.reindex g)))
    (h : ∀ s, reindexHorizontal g (p' s) = p s) :
    readTurn (z.reindex g) p' = readTurn z p :=
  ContinuousMap.ext fun s => (turnAt_reindex g (p' s)).trans (congrArg (turnAt z) (h s))

/-- Readings with signs commute with selections of intervals. -/
theorem readSignedTurn_reindex (g : ∀ i : Fin (k + 1), Fin (K' i).succ →o Fin (K i).succ)
    (p : C(ExtSimplex l, HorizontalPoint z)) (p' : C(ExtSimplex l, HorizontalPoint (z.reindex g)))
    (b : C(ExtSimplex l, Bool)) (h : ∀ s, reindexHorizontal g (p' s) = p s) :
    readSignedTurn (z.reindex g) p' b = readSignedTurn z p b :=
  ContinuousMap.ext fun s =>
    Prod.ext ((turnAt_reindex g (p' s)).trans (congrArg (turnAt z) (h s))) rfl

end TangleGeneral.Generation
