import Canon.TangleGeneral.Generation.Proofs.Attached
import Canon.TangleGeneral.Generation.Proofs.Slots
import Canon.TangleGeneral.Higher.Proofs.Cap.Turns.Smooth
import Canon.TangleGeneral.Higher.Proofs.Members.Marks

/-!
# The map of the cell of caps

For families of paths of frames with smooth starts the bowls give a map of the cell times
these families into the marked tangles of the step of index zero, and the boundary of the cell
goes to the tangles without critical points of the height.

## Main definitions

* `TangleGeneral.Higher.capMember`: the bowl of a family with a smooth start.
* `TangleGeneral.Higher.capMap`: the map of the cell with parameters.

## Main results

* `TangleGeneral.Higher.capMap_mem`: the values lie in the first step.
* `TangleGeneral.Higher.capMap_mem_of_isOnBoundary`: the boundary lies in the bottom.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherBord HigherTangle
open TangleGeneral.Continuous
open TangleGeneral.Generation (cellWith IsOnBoundary)
open TangleGeneral.Labels (baseMap)
open scoped ContDiff unitInterval

noncomputable section

namespace TangleGeneral.Higher

variable {k n l : ℕ}

/-- The lengths of the cell of a cap. -/
abbrev capLengths (k n : ℕ) : Fin (k + (n + 1)) → ℕ :=
  fun i ↦ (cellIndex (k + n + 1) (k + n + 1) i).len

/-- They are all one. -/
theorem capLengths_eq (i : Fin (k + (n + 1))) : capLengths k n i = 1 := by
  have h := i.isLt
  simp [capLengths, cellIndex, show (i : ℕ) < k + n + 1 from h]

/-- **The bowl of a family with a smooth start**, in the cell. -/
def capMember {L : SimplexCategoryᵒᵖ} (x : (smoothFrameSet k n : SSet.{0}).obj L) :
    TangSimplex 0 k (n + 1) (capLengths k n) L.unop.len :=
  Member.bowlTangle (contDiff_frameDir x) (frameTurn x.1) (injective_frameTurn x.1)
    (frameTurn_zero x.1) (frameTurn_one x.1) fun i ↦ (capLengths_eq i).le

/-- Bowls with the same turns are equal. -/
theorem Member.bowlTangle_congr {kk : Fin (k + (n + 1)) → ℕ}
    {dir dir' : (Fin (l + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)}
    {hdir : ContDiff ℝ ∞ dir} {hdir' : ContDiff ℝ ∞ dir'}
    {turn turn' : C(ExtSimplex l × I, (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ))}
    {hinj : ∀ q, Function.Injective (turn q)} {hinj' : ∀ q, Function.Injective (turn' q)}
    {h0 : ∀ s : ExtSimplex l, turn (s, 0) = (horizontalIncl k n).comp (dir s.1)}
    {h0' : ∀ s : ExtSimplex l, turn' (s, 0) = (horizontalIncl k n).comp (dir' s.1)}
    {h1 : ∀ s : ExtSimplex l, turn (s, 1) = lastFrame k n}
    {h1' : ∀ s : ExtSimplex l, turn' (s, 1) = lastFrame k n} (hkk : ∀ i, kk i ≤ 1)
    (h : turn = turn') :
    bowlTangle hdir turn hinj h0 h1 hkk = bowlTangle hdir' turn' hinj' h0' h1' hkk := by
  subst h
  have hd : ∀ s : ExtSimplex l, dir s.1 = dir' s.1 := fun s ↦ ContinuousLinearMap.ext fun v ↦ by
    have e := congrArg (horizontal k n)
      (DFunLike.congr_fun ((h0 s).symm.trans (h0' s)) v)
    simpa using e
  refine Higher.Sheet.tangle_congr (bowl hdir turn hinj h0 h1).sheet
    (C' := (bowl hdir' turn hinj' h0' h1').sheet) (fun τ s ↦ ?_) (funext fun q ↦ ?_) _ _
  · show horizontalIncl k n (dir s.1 τ) + bowlHeight dir (τ, s.1) • lastUnit k n =
      horizontalIncl k n (dir' s.1 τ) + bowlHeight dir' (τ, s.1) • lastUnit k n
    simp [bowlHeight, hd]
  · have hs : (bowl hdir turn hinj h0 h1).slope (q.1.1, q.1.2.1) =
        (bowl hdir' turn hinj' h0' h1').slope (q.1.1, q.1.2.1) :=
      ContinuousLinearMap.ext fun v ↦ by simp [slope_bowl, hd]
    show (bowl hdir turn hinj h0 h1).lineAt _ = (bowl hdir' turn hinj' h0' h1').lineAt _
    simp only [lineAt, hs]
    show turn _ + _ = turn _ + _
    simp [bowl, ofFrame, hd, toSimplex_val]

/-- The bowls commute with maps of vertices. -/
theorem capMember_map {L L' : SimplexCategoryᵒᵖ} (a : L ⟶ L')
    (x : (smoothFrameSet k n : SSet.{0}).obj L) :
    capMember ((smoothFrameSet k n : SSet.{0}).map a x) =
      (capMember x).spatial a.unop.toOrderHom :=
  ((Member.bowlTangle_spatial (contDiff_frameDir x) (frameTurn x.1) (injective_frameTurn x.1)
      (frameTurn_zero x.1) (frameTurn_one x.1) (fun i ↦ (capLengths_eq i).le)
      a.unop.toOrderHom).trans
    (Member.bowlTangle_congr
      (dir' := frameDir ((smoothFrameSet k n : SSet.{0}).map a x).1)
      (hdir' := contDiff_frameDir ((smoothFrameSet k n : SSet.{0}).map a x))
      (turn' := frameTurn ((smoothFrameSet k n : SSet.{0}).map a x).1)
      (hinj' := injective_frameTurn _) (h0' := frameTurn_zero _) (h1' := frameTurn_one _)
      (fun i ↦ (capLengths_eq i).le) (ContinuousMap.ext fun _ ↦ rfl))).symm

/-- **The map of the cell with parameters into framed tangles by bowls.** -/
def capTang : cellWith (k + n) (smoothFrameSet k n : SSet.{0}) ⟶ Tang 0 k (n + 1) where
  app K :=
    { app := fun L ↦ TypeCat.ofHom fun z ↦
        (capMember z.2).reindex fun i ↦ (z.1.down i).toOrderHom
      naturality := fun L L' a ↦ by
        ext z
        change (capMember ((smoothFrameSet k n : SSet.{0}).map a z.2)).reindex _ =
          ((capMember z.2).reindex _).spatial a.unop.toOrderHom
        rw [capMember_map, TangSimplex.spatial_reindex]
        rfl }
  naturality K K' a := by
    ext L z
    exact (TangSimplex.reindex_comp (k' := fun i : Fin (k + (n + 1)) ↦ (K.unop i).len)
      (k'' := fun i : Fin (k + (n + 1)) ↦ (K'.unop i).len)
      (fun i : Fin (k + (n + 1)) ↦ (z.1.down i).toOrderHom)
      (fun i : Fin (k + (n + 1)) ↦ (a.unop i).toOrderHom) (capMember z.2)).symm

variable (v : Mark k n)

/-- **The map of the cell into marked tangles by bowls with a constant mark.** -/
def capMap : cellWith (k + n) (smoothFrameSet k n : SSet.{0}) ⟶
    markedTangles (k := k) (n := n + 1) (baseMap 0 k (n + 1)) (Mark k n) :=
  capTang ≫ constMark k (n + 1) v

variable {K : (Fin (k + n + 1) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
  (z : ((cellWith (k + n) (smoothFrameSet k n : SSet.{0})).obj K).obj L)

/-- **The values lie in the first step.** -/
theorem capMap_mem :
    (markedSub (filtrationCondition k n 1) (baseMap 0 k (n + 1))).Mem
      (((capMap v).app K).app L z) := by
  have h := (markedSub (filtrationCondition k n 1) (baseMap 0 k (n + 1))).mem_app
    (d := op (cellIndex (k + n + 1) (k + n + 1))) z.1.down.op
    (Member.bowlTangle_constMark_mem (k := k) (n := n)
      (d := op (cellIndex (k + n + 1) (k + n + 1))) (L := L)
      (contDiff_frameDir z.2) _ (injective_frameTurn _) (frameTurn_zero _) (frameTurn_one _)
      (fun i ↦ (capLengths_eq i).le) v)
  convert h using 1
  have e := congrArg (fun t ↦ NatTrans.app t L) ((constMark k (n + 1) v).naturality z.1.down.op)
  exact ConcreteCategory.congr_hom e (capMember z.2)

/-- In a direction which does not reach both ends of the cell one interval is selected. -/
theorem eq_of_not_surjective {a : ℕ} {i : Fin (k + (n + 1))}
    (g : Fin (a + 1) →o Fin (capLengths k n i + 1)) (hg : ¬ Function.Surjective g) :
    g 0 = g (Fin.last _) := by
  refine Fin.ext (by_contra fun hne ↦ hg fun y ↦ ?_)
  have h₁ := (g 0).isLt
  have h₂ := (g (Fin.last _)).isLt
  have h₃ := y.isLt
  have h₄ : (g 0 : ℕ) ≤ g (Fin.last _) := g.monotone (Fin.zero_le _)
  have h₅ := capLengths_eq (k := k) (n := n) i
  rcases (show (y : ℕ) = g 0 ∨ (y : ℕ) = g (Fin.last _) by omega) with h | h
  exacts [⟨_, Fin.ext h.symm⟩, ⟨_, Fin.ext h.symm⟩]

/-- **The boundary of the cell lies in the bottom.** -/
theorem capMap_mem_of_isOnBoundary
    (h : IsOnBoundary (cellIndex (k + n + 1) (k + n + 1)) z.1.down) :
    (markedSub (filtrationCondition k n 0) (baseMap 0 k (n + 1))).Mem
      (((capMap v).app K).app L z) := by
  rw [IsOnBoundary, mem_representableBoundaryPresheaf_iff] at h
  obtain ⟨i, hi⟩ := h
  exact Member.bowlTangle_reindex_constMark_mem (k := k) (n := n)
    (d := op (cellIndex (k + n + 1) (k + n + 1))) (L := L)
    (contDiff_frameDir z.2) _ (injective_frameTurn _) (frameTurn_zero _) (frameTurn_one _)
    (fun i ↦ (capLengths_eq i).le) v z.1.down.op (eq_of_not_surjective (i := i) _ hi)

end TangleGeneral.Higher
