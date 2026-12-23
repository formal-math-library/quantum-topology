import Canon.TangleGeneral.DimensionOne.Proofs.Halves.HalfConfigurations
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.StandardValue
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.Zigzag.HalfMembers
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.Zigzag.HalfPieces

/-!
# The zigzag in the two halves of the shape

At the time zero, before the straightening, the stage in a half of the long cell is the drawing of
the configuration of the two points of the half, an extremum and a strand, moved up by four in the
upper half.  So on the halves the zigzag is the drawing of their configurations.

## Main results

* `TangleGeneral.DimensionOne.marked_eq_shiftedMember`: a half of the zigzag.
* `TangleGeneral.DimensionOne.whiskerRight_zigzagShape_halves`: the zigzag on the two halves.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Real Set HigherBord HigherTangle
open TangleGeneral.Generation
open TangleGeneral.DimensionZero
open TangleGeneral.Labels (LabelledSimplex points)
open HigherCat (cellIndex)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.DimensionOne

variable {k : ℕ}

/-- The inverse of a move at a value. -/
theorem inv_eq_of_toFun_eq {d l : ℕ} (φ : BoxMove d l) {i : Fin d} {s : ExtSimplex l} {t u : ℝ}
    (h : φ.toFun i s t = u) : φ.inv i s u = t :=
  le_antisymm (not_lt.1 fun hl ↦ ((φ.lt_inv_iff i s u t).1 hl).ne h)
    (not_lt.1 fun hl ↦ ((φ.inv_lt_iff i s u t).1 hl).ne' h)

variable {l : SimplexCategory} (D : StageData k l.len)
  (u : (smoothSignedTurnSet 0 k : SSet.{0}).obj (op l))
  (hD : ∀ s, D.turns s = signedTurnsVal u s)
  (hT : ∀ s : ExtSimplex l.len, D.time s.1 = 0)
  (hW : ∀ s : ExtSimplex l.len, D.straight s.1 ≤ 0) (b : Bool)
  {σ : LabelledSimplex (withRadius (halfPlanes k))
    (fun i : Fin (k + 0) ↦ (cellIndex (k + 1) (k + 1) i.castSucc).len) l.len}
  (hm : HasMargins (K := fun i ↦ cellIndex (k + 1) (k + 1) i.castSucc) σ.I (toColouredSpread σ))
  (hσI : ∀ i : Fin (k + 0),
    σ.I i = standardIntervals (cellIndex (k + 1) (k + 1) i.castSucc).len l.len)
  (hσM : ∀ x, x ∈ σ.M ↔
    ∃ e, x.2.1 = (halfCurve (signedTurnsVal u) u.2 b e).toFun x.2.2)
  (hσl : ∀ e (q : points σ.M),
    (fun i ↦ q.1.1 (Sum.inr i)) = (halfCurve (signedTurnsVal u) u.2 b e).toFun q.1.2 →
      σ.label q = halfColour (signedTurnsVal u) b e q.1.2)
  (ψ : cellIndex (k + 1) (k + 1) (Fin.last k) ⟶ ⦋1⦌)
  (hψ : ∀ j, (ψ.toOrderHom j : ℕ) = j)
  (φ : l ⟶ ⦋1⦌) (hφ : ∀ s : ExtSimplex l.len, edgeTime l φ s.1 = if b then 0 else 1)

include hσl in
/-- A point at one of the two places of a half has its colour and radius. -/
theorem isHalfPoint_of_eq (p : HalfPoint σ) (s : ExtSimplex l.len) (e : Bool)
    (he : p.1.toFun s = (halfCurve (signedTurnsVal u) u.2 b e).toFun s) :
    IsHalfPoint hm (signedTurnsOf u) u.2 (signsOf u) b p e s := by
  have hc := hσl e ⟨curvePoint p.1 s, mem_sections.1 p.2 s⟩ he
  refine ⟨funext fun i ↦ ?_, ?_, ?_⟩
  · rw [pointCentre_apply, he]
    change halfPlace b e (signsOf u s) * _ = _
    rw [halfPlace, halfSign, ← mul_assoc, Pi.smul_apply, smul_eq_mul]
    exact congrArg (_ * ·) (start_turnMember (signedTurnsOf u) u.2 s i)
  · rw [← fst_sectionColour p s, show sectionColour (K := fun i ↦ cellIndex (k + 1) (k + 1)
      i.castSucc) σ p.1 p.2 s = _ from hc]
    cases e <;> rfl
  · rw [pointRadius_apply, show sectionColour (K := fun i ↦ cellIndex (k + 1) (k + 1)
      i.castSucc) σ p.1 p.2 s = _ from hc]
    cases e <;> rfl

include hσI hψ in
/-- The intervals of a half before the move are standard. -/
theorem halfIntervals_eq_standard :
    halfIntervals (σ := σ) (halfInterval l.len ψ) =
      fun i ↦ standardIntervals (cellIndex (k + 1) (k + 1) i).len l.len := by
  funext i
  induction i using Fin.lastCases with
  | last => simp [halfIntervals, halfInterval_eq_standardIntervals ψ hψ]
  | cast i => simp [halfIntervals, hσI]

include hD hT hW hσI hσM hσl hψ hφ in
/-- **A half of the zigzag is the drawing of its configuration.** -/
theorem marked_eq_shiftedMember
    (hI : (D.curve fun i ↦
      (longIntervals k l.len i).reindex (halfSelection k b i).toOrderHom).IsPlaced) :
    D.marked hI = shiftedMember hm ψ φ u := by
  have hmove : ∀ i s t, (timeShift k l φ).toFun i s t =
      t - if i = Fin.last k then 2 * (1 - signOf b) else 0 := fun i s t ↦ by
    cases i using Fin.lastCases with
    | cast i => rw [timeShift_toFun_castSucc, if_neg (Fin.castSucc_lt_last i).ne, sub_zero]
    | last =>
      rw [timeShift_toFun_last, hφ, if_pos rfl]
      cases b <;> norm_num [signOf]
  refine marked_eq_halfMember (b := b) (halfInterval l.len ψ) (halfInterval_ne_zero ψ) D
    (ContinuousMap.ext hD) hT hW (timeShift k l φ) hmove hI ?_ (fun z hz ↦ ?_)
    (fun e s ↦ ⟨⟨halfCurve (signedTurnsVal u) u.2 b e, mem_sections.2 fun _ ↦ (hσM _).2 ⟨e, rfl⟩⟩,
      isHalfPoint_of_eq u b hm hσl _ s e rfl⟩)
    fun p s ↦ ?_
  · rw [halfIntervals_eq_standard hσI ψ hψ]
    have key : ∀ i (j : Fin ((cellIndex (k + 1) (k + 1) i).len + 1)) (c : ℝ) s,
        (timeShift k l φ).inv i s (4 * (j : ℝ) + c) =
          4 * ((((j : ℕ) + halfShift k b i : ℕ)) : ℝ) + c := fun i j c s ↦ by
      refine inv_eq_of_toFun_eq _ ?_
      rw [hmove]
      cases b <;> by_cases h : i = Fin.last k <;> simp [halfShift, signOf, h] <;> ring
    exact funext fun i ↦ IntSimplex.ext (funext fun j ↦ funext fun s ↦ key i j (-3) s)
      (funext fun j ↦ funext fun s ↦ key i j (-1) s)
  · rw [halfIntervals_eq_standard hσI ψ hψ] at hz
    obtain ⟨h₁, h₂⟩ := hz (Fin.last k)
    simp only [standardIntervals, Fin.val_zero, Fin.val_last,
      show (cellIndex (k + 1) (k + 1) (Fin.last k)).len = 1 by simp [cellIndex]] at h₁ h₂
    norm_num at h₁ h₂
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  · obtain ⟨e, he⟩ := (hσM _).1 (mem_sections.1 p.2 s)
    exact ⟨e, isHalfPoint_of_eq u b hm hσl p s e he⟩

include hD hT hW in
/-- **The zigzag in a half is the value of its configuration drawn.** -/
theorem marked_eq_halfReading
    (hI : (D.curve fun i ↦
      (longIntervals k l.len i).reindex (halfSelection k b i).toOrderHom).IsPlaced) :
    D.marked hI = (((overParameter (halfConfigurations k) ≫ halfReading k).app
      (op (cellIndex (k + 1) (k + 1)))).app (op l)
        ((⟨b, ULift.up (𝟙 (cellIndex (k + 1) (k + 1)))⟩, u) :
          ((halfPieces k ⋙ tensorRight (signedTurns k)).obj _).obj (op l))).1 := by
  set g := selectSpace (𝟙 (cellIndex (k + 1) (k + 1)))
  refine marked_eq_shiftedMember D u hD hT hW b
    (σ := (halfPair (signedTurnsVal u) u.2 b).reindex fun i ↦ (g i).toOrderHom)
    ((hasMargins_halfPair _ _ _).reindex g) (fun i ↦ ?_) (fun x ↦ ?_) (fun e q hq ↦ ?_)
    (SimplexCategory.Hom.mk (select (𝟙 (cellIndex (k + 1) (k + 1))) (Fin.last (k + 0))))
    (fun _ ↦ rfl) (SimplexCategory.const l ⦋1⦌ (halfEdge b)) (fun s ↦ ?_) hI
  · exact IntSimplex.ext (funext fun _ ↦ funext fun _ ↦ rfl)
      (funext fun _ ↦ funext fun _ ↦ rfl)
  · refine ⟨fun h ↦ (mem_cellPoints_M _ _ x).1 h.1, fun h ↦ ⟨(mem_cellPoints_M _ _ x).2 h,
      fun i ↦ ?_⟩⟩
    obtain ⟨e, he⟩ := h
    obtain ⟨h₁, h₂⟩ := abs_lt.1 (abs_halfCurve_lt_one (signedTurnsVal u) u.2 b e x.2.2 i)
    show 4 * ((0 : ℕ) : ℝ) - 3 < x.2.1 i ∧
      x.2.1 i < 4 * (((cellIndex (k + 1) (k + 1) i.castSucc).len : ℕ) : ℝ) - 1
    rw [show (cellIndex (k + 1) (k + 1) i.castSucc).len = 1 from len_cellTop i.castSucc, he]
    norm_num
    constructor <;> linarith
  · exact cellPoints_label _ _ ⟨q.1, q.2.1⟩ hq
  · rw [edgeTime_const]
    cases b <;> simp [halfEdge]

variable (k) in
/-- **On the halves the zigzag is the drawing of their configurations.** -/
theorem whiskerRight_zigzagShape_halves :
    Functor.whiskerRight (Local.Sub.lift (halfPiecesMap k) (birthShape k)
        fun w ↦ birthShapeSplit_le k _ (mem_birthShapeSplit_halfPieces w))
          (tensorRight (signedTurns k)) ≫
        zigzagShape (smoothSignedTurnSet 0 k).ι
          (BirthPath.hasSmoothStarts_smoothSignedTurnSet k) =
      overParameter (halfConfigurations k) ≫ halfReading k :=
  zigzagShape_halves_eq_of_cell k fun L b u ↦
    Subtype.ext (marked_eq_halfReading (l := L.unop)
      (shapeData (smoothSignedTurnSet 0 k).ι (BirthPath.hasSmoothStarts_smoothSignedTurnSet k) _)
      u (fun _ ↦ rfl) (fun s ↦ (time_shapeData _ _ u (e := 0) (fun _ ↦ rfl) s).trans (by simp))
      (fun _ ↦ le_rfl) b _)

end TangleGeneral.DimensionOne
