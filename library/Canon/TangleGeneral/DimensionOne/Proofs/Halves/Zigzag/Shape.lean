import Canon.TangleGeneral.DimensionOne.Proofs.Halves.Zigzag.Points
import Canon.TangleGeneral.Generation.Proofs.BirthPath

/-!
# The zigzag on the shape of a birth

Without straightening the stages at the times along the edge are, in the selected standard
intervals of the long cell, marked curves over the shape of a birth: at the start their horizontal
points are minima and marked maxima, and on the sides there is none.  With parameters whose turns
have smooth starts they give a map into the curves with only extrema.

## Main definitions

* `TangleGeneral.DimensionOne.shapeData`: the stages at the times along the edge.
* `TangleGeneral.DimensionOne.zigzagShape`: the map of the shape with parameters.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherTangle HigherCat
open SSet.stdSimplex (asOrderHom)
open TangleGeneral.Generation
open TangleGeneral.Local (Sub nonSpanning)

noncomputable section

namespace TangleGeneral.DimensionOne

variable {k : ℕ} {S : SSet.{0}} (ι : S ⟶ signedTurnSet 0 k)
  (hι : BirthPath.HasSmoothStarts ι)

/-- The stages at the times along the edge, without straightening. -/
def shapeData {L : SimplexCategoryᵒᵖ} (z : (S ⊗ Δ[1]).obj L) : StageData k L.unop.len where
  toData := BirthPath.pathData ι hι z
  straight _ := 0
  smooth_straight := contDiff_const

/-- Over an end of the edge the time is that end. -/
theorem time_shapeData {L : SimplexCategoryᵒᵖ} (u : S.obj L) {w : (Δ[1] : SSet.{0}).obj L}
    {e : Fin 2} (h : ∀ j, asOrderHom w j = e) (s : ExtSimplex L.unop.len) :
    (shapeData ι hι (u, w)).time s.1 = (e : ℕ) := by
  change edgeTime L.unop _ s.1 = _
  rw [show SSet.stdSimplex.objEquiv w = SimplexCategory.const L.unop ⦋1⦌ e from
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext h)), edgeTime_const]

variable {K : (Fin (k + 1) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
  {g : K.unop ⟶ longCell k} {w : (Δ[1] : SSet.{0}).obj L}
  (hz : (birthShape k).Mem (K := K) (l := L) (ULift.up g, w)) (u : S.obj L)

include hz in
/-- **The stages are placed on the shape.** -/
theorem isPlaced_shapeData : ((shapeData ι hι (u, w)).curve fun i ↦
    (longIntervals k L.unop.len i).reindex (g i).toOrderHom).IsPlaced := by
  refine (shapeData ι hι (u, w)).isPlaced_long _ (fun _ ↦ le_rfl) ?_
  rcases hz with ⟨h, -⟩ | ⟨h, -⟩
  · exact Or.inl fun s ↦ (time_shapeData ι hι u h s).trans (by simp)
  · exact Or.inr h

/-- The marked curves of a simplex of the shape. -/
def shapeMember : MarkedSimplex (fun i ↦ (K.unop i).len) L.unop.len :=
  (shapeData ι hι (u, w)).marked (isPlaced_shapeData ι hι hz u)

/-- A side off the end selects a single interval in some direction. -/
theorem exists_single {g : K.unop ⟶ longCell k} (h : AvoidsMiddle g)
    (hn : (nonSpanning (longCell k)).Mem (K := K) (l := L) (ULift.up g)) :
    ∃ i, (g i).toOrderHom 0 = (g i).toOrderHom (Fin.last _) := by
  obtain ⟨i, hi⟩ := hn
  change (g i).toOrderHom 0 ≠ 0 ∨ (g i).toOrderHom (Fin.last _) ≠ Fin.last _ at hi
  refine ⟨i, Fin.ext ?_⟩
  have h₁ := ((g i).toOrderHom 0).isLt
  have h₂ := ((g i).toOrderHom (Fin.last _)).isLt
  have h₃ : ((g i).toOrderHom 0 : ℕ) ≤ (g i).toOrderHom (Fin.last _) :=
    (g i).toOrderHom.monotone (Fin.zero_le _)
  simp only [Fin.ne_iff_vne, Fin.val_zero, Fin.val_last] at hi
  cases i using Fin.lastCases with
  | cast i =>
    have := len_longCell_castSucc k i
    omega
  | last =>
    have := len_longCell_last k
    have h₄ := h 0
    have h₅ := h (Fin.last _)
    change ((g (Fin.last k)).toOrderHom 0 : ℕ) ≠ 1 at h₄
    change ((g (Fin.last k)).toOrderHom (Fin.last _) : ℕ) ≠ 1 at h₅
    omega

/-- **On the shape the horizontal points are minima and marked maxima.** -/
theorem hasPoints_shapeMember : (shapeMember ι hι hz u).HasPoints extremumPoint := by
  rcases hz with ⟨h, -⟩ | ⟨h, he | hn⟩
  · exact (shapeData ι hι (u, w)).hasPoints_extremum _ fun s ↦
      (time_shapeData ι hι u h s).trans (by simp)
  · intro x hx hh
    exact ((shapeData ι hι (u, w)).hasPoints_noPoint _
      (fun s ↦ (time_shapeData ι hι u he s).trans (by simp)) x hx hh).elim
  · intro x hx hh
    obtain ⟨i, hi⟩ := exists_single h hn
    refine (hasPoints_noPoint_of_single (isPlaced_shapeData ι hι (Or.inr ⟨h, Or.inr hn⟩) u) _ rfl
      ⟨i, fun s ↦ le_of_eq ?_⟩ x hx hh).elim
    change (longIntervals k _ i).b ((g i).toOrderHom (Fin.last _)) s =
      (longIntervals k _ i).b ((g i).toOrderHom 0) s
    rw [hi]

/-- The marked curves commute with maps of simplices of parameters. -/
theorem shapeMember_spatial {L' : SimplexCategoryᵒᵖ} (f : L ⟶ L')
    (hz' : (birthShape k).Mem (K := K) (l := L') (ULift.up g, (Δ[1] : SSet.{0}).map f w)) :
    shapeMember ι hι hz' (S.map f u) = (shapeMember ι hι hz u).spatial f.unop.toOrderHom :=
  (shapeData ι hι (u, w)).marked_spatial (shapeData ι hι (S.map f u, (Δ[1] : SSet.{0}).map f w))
    f.unop.toOrderHom (isPlaced_shapeData ι hι hz u) (isPlaced_shapeData ι hι hz' (S.map f u))
    (fun s ↦ congrArg (fun b : C(ExtSimplex L'.unop.len, Turn 0 k × Bool) ↦ b s)
      (NatTrans.naturality_apply ι f u))
    (fun s ↦ edgeTime_comp f.unop _ s) fun _ ↦ rfl

/-- The marked curves commute with further selections. -/
theorem shapeMember_reindex {K' : (Fin (k + 1) → SimplexCategory)ᵒᵖ} (a : K ⟶ K')
    (hz' : (birthShape k).Mem (K := K') (l := L) (ULift.up (a.unop ≫ g), w)) :
    shapeMember ι hι hz' u =
      (shapeMember ι hι hz u).reindex fun i ↦ (a.unop i).toOrderHom :=
  ((shapeData ι hι (u, w)).marked_reindex (fun i ↦ (a.unop i).toOrderHom)
    (isPlaced_shapeData ι hι hz u) (isPlaced_shapeData ι hι hz' u)).symm

/-- **The zigzag on the shape of a birth, with parameters.** -/
def zigzagShape : (birthShape k).toDiagram ⋙ tensorRight S ⟶ (maximaCurves k).toDiagram where
  app K :=
    { app := fun L ↦ TypeCat.ofHom fun z ↦
        ⟨shapeMember ι hι (K := K) (L := L) (g := ULift.down z.1.1.1) (w := z.1.1.2) z.1.2 z.2,
          hasPoints_shapeMember ι hι _ _⟩
      naturality := fun L L' f ↦ by
        ext z : 3
        exact Subtype.ext (shapeMember_spatial ι hι (g := ULift.down z.1.1.1) (w := z.1.1.2)
          z.1.2 z.2 f ((birthShape k).mem_map f z.1.2)) }
  naturality K K' a := by
    ext L z : 4
    exact Subtype.ext (shapeMember_reindex ι hι (g := ULift.down z.1.1.1) (w := z.1.1.2)
      z.1.2 z.2 a ((birthShape k).mem_app a z.1.2))

end TangleGeneral.DimensionOne
