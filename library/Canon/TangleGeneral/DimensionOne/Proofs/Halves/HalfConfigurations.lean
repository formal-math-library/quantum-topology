import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.Boundary
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.CellPoints
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.ShapePieces
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.Source
import Canon.TangleGeneral.DimensionOne.Proofs.Origin

/-!
# The halves of a zigzag as configurations with margins

Over a family of turns with signs the lower half of a zigzag is a minimum a quarter of the signed
direction from the origin and a strand half of it to the other side; the upper half is a maximum
and a strand at the opposite points, at the end of the edge.  A selection of intervals keeps the
points in its boxes.  Outside the interiors of the halves nothing is left or the time misses an
end.

## Main definitions

* `TangleGeneral.DimensionOne.halfPair`: the two points of a half, with standard intervals.
* `TangleGeneral.DimensionOne.halfConfigurations k`: the map of the halves to their source.

## Main results

* `TangleGeneral.DimensionOne.toColouredSpread_halfPair`: the curves, colours and radii.
* `TangleGeneral.DimensionOne.mem_halfFaces_halfConfigurations`: the overlap lands in the faces.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherTangle
open TangleGeneral.DimensionZero
open TangleGeneral.Generation (Turn)
open TangleGeneral.Labels (LabelledSimplex)
open TangleGeneral.Local (Sub)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.DimensionOne

variable {k l m : ℕ}

variable (γ : C(ExtSimplex l, Turn 0 k × Bool))
  (hγ : ExtSimplex.IsSmooth fun s ↦ Generation.startVector (γ s).1) (b : Bool)

/-- The place of a point of a half along the direction: the extremum for `e = true`. -/
def halfPlace (b e sgn : Bool) : ℝ :=
  (if e then 1 / 4 else -(1 / 2)) * signOf b * signOf sgn

/-- A point of a half moving with the turn and the sign. -/
def halfCurve (e : Bool) : ExtCurve (k + 0) l where
  toFun s i := halfPlace b e (γ s).2 * Generation.startVector (γ s).1 (Sum.inr i.castSucc)
  smooth := by
    obtain ⟨G, hG, hG'⟩ := hγ
    have := ExtSimplex.preconnectedSpace l
    refine ⟨fun y i ↦ halfPlace b e (γ (ExtSimplex.vertex 0)).2 * G y (Sum.inr i.castSucc),
      contDiff_pi.2 fun i ↦ contDiff_const.mul ((contDiff_euclidean.1 hG) _), fun s ↦ funext
        fun i ↦ ?_⟩
    change halfPlace b e (γ (ExtSimplex.vertex 0)).2 * _ = halfPlace b e (γ s).2 * _
    rw [show (γ (ExtSimplex.vertex 0)).2 = (γ s).2 from
      PreconnectedSpace.constant inferInstance (continuous_snd.comp γ.continuous), hG' s]

/-- The colour and radius of a point of a half. -/
def halfColour (e : Bool) : C(ExtSimplex l, HalfColour × ℝ) :=
  ⟨fun s ↦ if e then (Sum.inr b, 1 / 4) else (Sum.inl (γ s).2, 1 / 8), by
    cases e
    · exact (continuous_inl.comp (continuous_snd.comp γ.continuous)).prodMk continuous_const
    · exact continuous_const⟩

/-- The starting direction of a turn has unit length in the space. -/
theorem sum_startVector_sq (B : Turn 0 k) :
    ∑ i : Fin (k + 0), Generation.startVector B (Sum.inr i.castSucc) ^ 2 = 1 := by
  have h := norm_eq_of_mem_sphere (B.1 0)
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fintype.sum_sum_type, Fin.sum_univ_castSucc,
    B.2.1] at h
  simpa [Generation.startVector, Turn.start] using h

/-- A point of a half is within one half of the origin in every coordinate. -/
theorem abs_halfCurve_le (e : Bool) (s : ExtSimplex l) (i : Fin (k + 0)) :
    |(halfCurve γ hγ b e).toFun s i| ≤ if e then 1 / 4 else 1 / 2 := by
  have h : |Generation.startVector (γ s).1 (Sum.inr i.castSucc)| ≤ 1 :=
    abs_start_le (γ s).1 i.castSucc
  refine (abs_mul _ _).trans_le ((mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans ?_)
  rw [halfPlace]
  cases e <;> cases b <;> cases (γ s).2 <;> simp [signOf, abs_of_pos]

/-- A point of a half avoids the standard intervals. -/
theorem abs_halfCurve_lt_one (e : Bool) (s : ExtSimplex l) (i : Fin (k + 0)) :
    |(halfCurve γ hγ b e).toFun s i| < 1 :=
  (abs_halfCurve_le γ hγ b e s i).trans_lt (by split_ifs <;> norm_num)

/-- The two points of a half are three quarters apart. -/
theorem sqrt_sum_halfCurve (s : ExtSimplex l) :
    Real.sqrt (∑ i, ((halfCurve γ hγ b true).toFun s i -
      (halfCurve γ hγ b false).toFun s i) ^ 2) = 3 / 4 := by
  have e : ∀ i, ((halfCurve γ hγ b true).toFun s i - (halfCurve γ hγ b false).toFun s i) ^ 2 =
      (3 / 4) ^ 2 * Generation.startVector (γ s).1 (Sum.inr i.castSucc) ^ 2 := fun i ↦ by
    change (halfPlace b true (γ s).2 * _ - halfPlace b false (γ s).2 * _) ^ 2 = _
    cases b <;> cases (γ s).2 <;> simp [halfPlace, signOf] <;> ring
  rw [Finset.sum_congr rfl fun i _ ↦ e i, ← Finset.mul_sum, sum_startVector_sq, mul_one,
    Real.sqrt_sq (by norm_num)]

/-- The two points of a half are distinct. -/
theorem halfCurve_injective {e e' : Bool} (s : ExtSimplex l)
    (h : (halfCurve γ hγ b e).toFun s = (halfCurve γ hγ b e').toFun s) : e = e' := by
  have hd := sqrt_sum_halfCurve γ hγ b s
  cases e <;> cases e' <;> first | rfl | (rw [h] at hd; norm_num at hd)

/-- The two points of a half. -/
def halfPoints : CubePoints k l Bool where
  curve := halfCurve γ hγ b
  abs_lt := abs_halfCurve_lt_one γ hγ b
  injective s _ _ h := halfCurve_injective γ hγ b s h

/-- **The value at the cell**: the configuration of the two points of a half. -/
def halfPair : LabelledSimplex (withRadius (halfPlanes k)) (fun i ↦ (unitShape k i).len) l :=
  cellPoints (halfPoints γ hγ b) (halfColour γ b)

/-- **The curves, colours and radii at the cell.** -/
theorem toColouredSpread_halfPair :
    toColouredSpread (halfPair γ hγ b) =
      cubeColoured (halfPoints γ hγ b) (halfColour γ b) :=
  toColouredSpread_ofColouredSpread _ _ _

/-- A half has margins. -/
theorem hasMargins_halfPair :
    HasMargins (halfPair γ hγ b).I (toColouredSpread (halfPair γ hγ b)) := by
  rw [toColouredSpread_halfPair]
  have hr : ∀ e s, (halfColour γ b e s).2 = if e then 1 / 4 else 1 / 8 := fun e s ↦ by
    cases e <;> rfl
  refine ⟨fun x hx ↦ ?_, fun x hx s ↦ ?_, fun x hx s ↦ ?_, fun x hx s i j ↦ ?_,
    fun x hx y hy hne s ↦ ?_⟩ <;> obtain ⟨e, rfl⟩ := mem_cubeColoured.1 hx
  · rw [funext (hr e)]
    exact ExtSimplex.isSmooth_const _
  · rw [hr]
    split_ifs <;> norm_num
  · rw [hr]
    split_ifs <;> norm_num
  · rw [hr]
    have h := abs_le.1 (abs_halfCurve_le γ hγ b e s i)
    change _ < |_ - (standardIntervals 1 l).a j s| ∧ _ < |_ - (standardIntervals 1 l).b j s|
    simp only [standardIntervals, halfPoints, lt_abs]
    fin_cases j <;> cases e <;>
      norm_num at h ⊢ <;> constructor <;> first | (left; linarith) | (right; linarith)
  · obtain ⟨e', rfl⟩ := mem_cubeColoured.1 hy
    rw [hr, hr]
    have hd := sqrt_sum_halfCurve γ hγ b s
    cases e <;> cases e'
    · exact absurd rfl hne
    · rw [Finset.sum_congr rfl fun i _ ↦ sub_sq_comm _ _]
      refine lt_of_lt_of_eq ?_ hd.symm
      norm_num
    · refine lt_of_lt_of_eq ?_ hd.symm
      norm_num
    · exact absurd rfl hne

/-- A half pulls back to the half of the pulled back turns and signs. -/
theorem halfPair_spatial (f : Fin (m + 1) → Fin (l + 1)) :
    (halfPair γ hγ b).spatial f =
      halfPair (γ.comp ⟨ExtSimplex.map f, ExtSimplex.continuous_map f⟩) (hγ.comp_map f) b := by
  refine (cellPoints_spatial _ _ f).trans
    (cellPoints_congr (fun e ↦ ⟨e, rfl, ?_⟩) fun e ↦ ⟨e, rfl⟩)
  cases e <;> rfl

/-- Selected directions of the space in the cell, as one interval each. -/
def selectSpace {K : Fin (k + (0 + 1)) → SimplexCategory}
    (g : K ⟶ HigherCat.cellIndex (k + (0 + 1)) (k + (0 + 1))) :
    (fun i : Fin (k + 0) ↦ K i.castSucc) ⟶ unitShape k :=
  fun i ↦ SimplexCategory.Hom.mk (select g i.castSucc)

/-- Where the half is on the edge: the lower at its start, the upper at its end. -/
abbrev halfEdge (b : Bool) : Fin 2 :=
  if b then 0 else 1

variable (k) in
/-- **The configurations of the halves**, over the turns with signs. -/
def halfConfigurations :
    halfPieces k ⋙ tensorRight (signedTurns k) ⟶ halfSource k ⋙ tensorRight Δ[1] where
  app K :=
    { app := fun L ↦ TypeCat.ofHom fun z ↦
        ((⟨((halfPair (Generation.signedTurnsVal z.2) z.2.2 z.1.1).reindex
              fun i ↦ (selectSpace z.1.2.down i).toOrderHom :
            LabelledSimplex (withRadius (halfPlanes k))
              (fun i : Fin (k + 0) ↦ (K.unop i.castSucc).len) L.unop.len),
            (hasMargins_halfPair _ _ _).reindex (selectSpace z.1.2.down)⟩,
          ULift.up (SimplexCategory.Hom.mk (select z.1.2.down (Fin.last (k + 0))))),
        (SSet.const (X := (halfPieces k).obj K)
          (SSet.stdSimplex.obj₀Equiv.symm (halfEdge z.1.1))).app L z.1)
      naturality := fun L L' f ↦ by
        ext z : 3
        refine Prod.ext (Prod.ext (Subtype.ext ?_) rfl) rfl
        refine Eq.trans ?_ (LabelledSimplex.spatial_reindex f.unop.toOrderHom _ _).symm
        exact congrArg (LabelledSimplex.reindex _)
          (halfPair_spatial _ _ _ f.unop.toOrderHom).symm }
  naturality K K' a := by
    ext L z : 4
    refine Prod.ext (Prod.ext (Subtype.ext ?_) rfl) rfl
    refine Eq.trans ?_ (LabelledSimplex.reindex_comp
      (fun i ↦ (selectSpace z.1.2.down i).toOrderHom) (fun i ↦ (a.unop i.castSucc).toOrderHom)
      (halfPair (Generation.signedTurnsVal z.2) z.2.2 z.1.1)).symm
    exact congrArg (fun g ↦ LabelledSimplex.reindex g _) (funext fun i ↦ rfl)

/-- A selection missing an end of a direction of the space leaves no point of a half. -/
theorem not_mem_box_halfPair {K : Fin (k + (0 + 1)) → SimplexCategory}
    (g : K ⟶ HigherCat.cellIndex (k + (0 + 1)) (k + (0 + 1))) (i : Fin (k + 0))
    (hi : ¬ Function.Surjective (g i.castSucc).toOrderHom) {x : Total 0 (k + 0) l}
    (hx : x ∈ (halfPair γ hγ b).M) :
    ¬ x.2 ∈ boxFamily fun j ↦
      (standardIntervals 1 l).reindex (selectSpace g j).toOrderHom := by
  intro hbox
  obtain ⟨e', e⟩ := (mem_cellPoints_M (a := withRadius (halfPlanes k)) _ _ _).1 hx
  have hlen := len_cellTop i.castSucc
  have hconst : select g i.castSucc 0 = select g i.castSucc (Fin.last _) := by
    by_contra hne
    refine hi fun y ↦ ?_
    have hle : (select g i.castSucc 0 : ℕ) ≤ select g i.castSucc (Fin.last _) :=
      (select g i.castSucc).monotone (Fin.zero_le _)
    have h0 := (select g i.castSucc 0).isLt
    have h1 := (select g i.castSucc (Fin.last _)).isLt
    have hne' := Fin.val_ne_of_ne hne
    have hy := y.isLt
    by_cases hy0 : (y : ℕ) = 0
    · exact ⟨0, Fin.ext (by change (select g i.castSucc 0 : ℕ) = y; omega)⟩
    · exact ⟨Fin.last _, Fin.ext (by
        change (select g i.castSucc (Fin.last _) : ℕ) = y; omega)⟩
  obtain ⟨h1, h2⟩ := hbox i
  change (standardIntervals 1 l).a (select g i.castSucc 0) x.2.2 < _ at h1
  change _ < (standardIntervals 1 l).b (select g i.castSucc (Fin.last _)) x.2.2 at h2
  rw [← hconst] at h2
  rw [e] at h1 h2
  change _ < (halfCurve γ hγ b e').toFun _ _ at h1
  exact not_mem_standardIntervals (select g i.castSucc 0) x.2.2
    (abs_halfCurve_lt_one γ hγ b e' x.2.2 i) ⟨h1.le, h2.le⟩

/-- **The overlap of the halves lands in the faces**, over all turns and signs. -/
theorem mem_halfFaces_halfConfigurations {K : (Fin (k + 1) → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ} {z : ((halfPieces k ⋙ tensorRight (signedTurns k)).obj K).obj L}
    (hz : (halfOverlap k).Mem z.1) :
    (halfFaces k).Mem ((((halfConfigurations k).app K).app L z)).1 := by
  obtain ⟨⟨b, ⟨g⟩⟩, γ⟩ := z
  rcases hz with ⟨-, hz⟩ | ⟨hz, -⟩
  · rcases hz with ⟨i, hi⟩ | hz
    · refine Or.inr fun q ↦ absurd q.2 fun hq ↦ not_mem_box_halfPair _ _ b g i (fun hs ↦ hi ?_)
        hq.1 hq.2
      intro y
      have hy := y.isLt
      have hlen := len_longCell_castSucc k i
      obtain ⟨x, hx⟩ := hs ⟨y, by rw [len_cellTop]; omega⟩
      refine ⟨x, Fin.ext ?_⟩
      change ((g i.castSucc).toOrderHom x : ℕ) + halfShift k b i.castSucc = (y : ℕ)
      rw [hx, halfShift, if_neg fun h ↦ (Fin.castSucc_lt_last i).ne h.1, add_zero]
    · refine Or.inl fun hs ↦ ?_
      obtain ⟨x, hx⟩ := hs 0
      obtain ⟨y, hy⟩ := hs 1
      have h := congrArg Fin.val (hz x y)
      have hx' : ((g (Fin.last k)).toOrderHom x : ℕ) = 0 := congrArg Fin.val hx
      have hy' : ((g (Fin.last k)).toOrderHom y : ℕ) = 1 := congrArg Fin.val hy
      change ((g (Fin.last k)).toOrderHom x : ℕ) + _ =
        ((g (Fin.last k)).toOrderHom y : ℕ) + _ at h
      omega
  · refine Or.inl fun hs ↦ ?_
    obtain ⟨x, hx⟩ := hs (if b then 1 else 0)
    refine hz x ?_
    change ((g (Fin.last k)).toOrderHom x : ℕ) + halfShift k b (Fin.last k) = 1
    have hx' : ((g (Fin.last k)).toOrderHom x : ℕ) = ((if b then 1 else 0 : Fin 2) : ℕ) :=
      congrArg Fin.val hx
    rw [hx', halfShift]
    cases b <;> simp

end TangleGeneral.DimensionOne
