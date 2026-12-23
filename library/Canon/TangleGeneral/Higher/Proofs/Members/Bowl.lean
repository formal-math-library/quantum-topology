import Canon.Tangle.Higher.Point
import Canon.TangleGeneral.Higher.Proofs.Members.Frame
import Canon.TangleGeneral.Higher.Proofs.Members.Sheet

/-!
# Bowls

A horizontal plane with a turn carries a bowl: four times the square of the distance from the
origin.  In the standard intervals with at most one gap the bowl is placed, the origin is its only
point with zero differential of the height, and this point lies on none of the faces of the cell.

## Main definitions

* `TangleGeneral.Higher.bowlHeight`, `Member.bowl`: the bowl over a turning frame.
* `TangleGeneral.Higher.Member.bowlTangle`: its tangles in the cell.

## Main results

* `TangleGeneral.Higher.Member.slope_bowl_eq_zero_iff`: the only critical point is the origin.
* `TangleGeneral.Higher.Member.point_bowl_not_mem_face`: it lies on no face.
* `TangleGeneral.Higher.Member.bowlTangle_spatial`: naturality in the simplex.
-/

open Set HigherBord HigherTangle ContinuousLinearMap
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

variable {k n l : ℕ} {dir : (Fin (l + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)}

/-- The height of the bowl over a frame. -/
def bowlHeight (dir : (Fin (l + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ))
    (q : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ)) : ℝ :=
  4 * ∑ i, dir q.2 q.1 i ^ 2

/-- It is smooth. -/
theorem contDiff_bowlHeight (hdir : ContDiff ℝ ∞ dir) : ContDiff ℝ ∞ (bowlHeight dir) :=
  contDiff_const.mul (ContDiff.sum fun i _ => ((contDiff_apply ℝ ℝ i).comp
    ((hdir.comp contDiff_snd).clm_apply contDiff_fst)).pow 2)

namespace Member

variable (hdir : ContDiff ℝ ∞ dir)
  (turn : C(ExtSimplex l × unitInterval, (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)))
  (hinj : ∀ q, Function.Injective (turn q))
  (h0 : ∀ s : ExtSimplex l, turn (s, 0) = (horizontalIncl k n).comp (dir s.1))
  (h1 : ∀ s : ExtSimplex l, turn (s, 1) = lastFrame k n)

/-- **The bowl over a turning frame.** -/
def bowl : Member k n l :=
  ofFrame dir hdir (bowlHeight dir) (contDiff_bowlHeight hdir) turn hinj h0 h1

/-- The differential of the height of a bowl. -/
theorem slope_bowl (q : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ)) (v : Fin (n + 1) → ℝ) :
    (bowl hdir turn hinj h0 h1).slope q v = 8 * ∑ i, dir q.2 q.1 i * dir q.2 v i := by
  have hp : HasFDerivAt (fun τ : Fin (n + 1) → ℝ => (τ, q.2))
      (ContinuousLinearMap.inl ℝ (Fin (n + 1) → ℝ) (Fin (l + 1) → ℝ)) q.1 :=
    (hasFDerivAt_id q.1).prodMk (hasFDerivAt_const q.2 q.1)
  have h₁ : HasFDerivAt (fun τ => bowlHeight dir (τ, q.2))
      ((bowl hdir turn hinj h0 h1).slope q) q.1 :=
    HasFDerivAt.comp (g := bowlHeight dir) q.1
      (((contDiff_bowlHeight hdir).differentiable (by simp) q).hasFDerivAt :
        HasFDerivAt (bowlHeight dir) (fderiv ℝ (bowlHeight dir) q) (q.1, q.2)) hp
  have h₂ := (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + n) => ℝ) i).comp
      (dir q.2)).hasFDerivAt (x := q.1)).pow 2).const_mul 4
  rw [h₁.unique h₂]
  simp [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **The only critical point of a bowl is the origin.** -/
theorem slope_bowl_eq_zero_iff (τ : Fin (n + 1) → ℝ) (s : ExtSimplex l) :
    (bowl hdir turn hinj h0 h1).slope (τ, s.1) = 0 ↔ τ = 0 := by
  refine ⟨fun h => ?_, fun h => ContinuousLinearMap.ext fun v => by simp [slope_bowl, h]⟩
  have h' := slope_bowl hdir turn hinj h0 h1 (τ, s.1) τ
  rw [h, zero_apply, zero_eq_mul, or_iff_right (by norm_num)] at h'
  refine injective_of_horizontalIncl (h0 s ▸ hinj (s, 0)) (?_ : dir s.1 τ = dir s.1 0)
  rw [map_zero]
  funext i
  simpa using (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (dir s.1 τ j)).1 h' i
    (Finset.mem_univ i)

/-- The origin is on the bowl. -/
@[simp]
theorem point_bowl_zero (σ : Fin (l + 1) → ℝ) :
    (bowl hdir turn hinj h0 h1).point (0, σ) = 0 := by
  simp [point, bowl, ofFrame, bowlHeight]

variable {kk : Fin (k + (n + 1)) → ℕ} (hkk : ∀ i, kk i ≤ 1)

include hkk in
/-- In the cell the horizontal coordinates of a bowl are within one of the origin. -/
theorem abs_dir_lt_one {τ : Fin (n + 1) → ℝ} {s : ExtSimplex l}
    (hbox : ((bowl hdir turn hinj h0 h1).sheet.path (τ, s.1), s) ∈
      boxFamily fun i => standardIntervals (kk i) l) (i : Fin (k + n)) :
    |dir s.1 τ i| < 1 := by
  have h : (bowl hdir turn hinj h0 h1).sheet.path (τ, s.1) (Fin.last (k + n)) <
      4 * (kk (Fin.last (k + n)) : ℝ) - 1 := (hbox (Fin.last (k + n))).2
  rw [show (bowl hdir turn hinj h0 h1).sheet.path (τ, s.1) (Fin.last (k + n)) =
    bowlHeight dir (τ, s.1) from sheet_path_last _ _] at h
  have hk : (kk (Fin.last (k + n)) : ℝ) ≤ 1 := Nat.cast_le_one.2 (hkk _)
  have h' : 4 * ∑ i, dir s.1 τ i ^ 2 < 4 * (kk (Fin.last (k + n)) : ℝ) - 1 := h
  have hle : dir s.1 τ i ^ 2 ≤ ∑ i, dir s.1 τ i ^ 2 :=
    Finset.single_le_sum (f := fun i => dir s.1 τ i ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)
  rw [← sq_lt_one_iff_abs_lt_one]
  linarith

include hkk in
/-- The intervals of the cell are away from the middle. -/
theorem lt_a_or_b_lt (i : Fin (k + (n + 1))) (j : Fin (kk i + 1)) (s : ExtSimplex l) {x : ℝ}
    (hx : |x| < 1) : x < (standardIntervals (kk i) l).a j s ∨
      (standardIntervals (kk i) l).b j s < x := by
  obtain ⟨hx₁, hx₂⟩ := abs_lt.1 hx
  have hj : (j : ℕ) = 0 ∨ (j : ℕ) = 1 := by have := hkk i; omega
  rcases hj with hj | hj
  · exact Or.inr (by simp [standardIntervals, hj]; linarith)
  · exact Or.inl (by simp [standardIntervals, hj]; linarith)

include hkk in
/-- **The bowl is placed in the cell.** -/
theorem isPlaced_bowl :
    (bowl hdir turn hinj h0 h1).sheet.IsPlaced fun i => standardIntervals (kk i) l := by
  refine isPlaced_sheet _ (fun τ s hbox i j => lt_a_or_b_lt hkk _ j s ?_)
    fun τ s _ he j => ?_
  · exact abs_dir_lt_one hdir turn hinj h0 h1 hkk hbox i
  · obtain rfl := (slope_bowl_eq_zero_iff hdir turn hinj h0 h1 τ s).1 he
    refine lt_a_or_b_lt hkk _ j s ?_
    simp [bowl, ofFrame, bowlHeight]

/-- **The tangles of a bowl in the cell.** -/
def bowlTangle : TangSimplex 0 k (n + 1) kk l :=
  (bowl hdir turn hinj h0 h1).sheet.tangle (isPlaced_bowl hdir turn hinj h0 h1 hkk)

include hkk in
/-- **The critical point lies on no face of the cell**: in a direction in which only one interval
is selected the box does not contain it. -/
theorem point_bowl_not_mem_face {kk' : Fin (k + (n + 1)) → ℕ}
    (g : ∀ i, Fin (kk' i + 1) →o Fin (kk i + 1)) {i : Fin (k + (n + 1))}
    (hg : g i 0 = g i (Fin.last _)) (τ : Fin (n + 1) → ℝ) (s : ExtSimplex l)
    (he : (bowl hdir turn hinj h0 h1).slope (τ, s.1) = 0) :
    ((bowl hdir turn hinj h0 h1).point (τ, s.1), s) ∉
      boxFamily fun i => (standardIntervals (kk i) l).reindex (g i) := fun hbox => by
  obtain rfl := (slope_bowl_eq_zero_iff hdir turn hinj h0 h1 τ s).1 he
  rw [point_bowl_zero] at hbox
  obtain ⟨ha, hb⟩ := hbox i
  change (standardIntervals (kk i) l).a (g i 0) s < 0 at ha
  change 0 < (standardIntervals (kk i) l).b (g i (Fin.last _)) s at hb
  rw [← hg] at hb
  rcases lt_a_or_b_lt hkk i (g i 0) s (x := 0) (by simp) with h | h <;> linarith

/-- **The tangles of bowls commute with maps of vertices.** -/
theorem bowlTangle_spatial {m : ℕ} (f : Fin (m + 1) → Fin (l + 1)) :
    (bowlTangle hdir turn hinj h0 h1 hkk).spatial f =
      bowlTangle (dir := fun σ => dir (ExtSimplex.pushforward f σ))
        (hdir.comp (ExtSimplex.pushforward f).contDiff)
        (turn.comp ⟨fun q => (ExtSimplex.map f q.1, q.2),
          ((ExtSimplex.continuous_map f).comp continuous_fst).prodMk continuous_snd⟩)
        (fun _ => hinj _) (fun s => h0 (ExtSimplex.map f s))
        (fun s => h1 (ExtSimplex.map f s)) hkk := by
  rw [bowlTangle, Higher.Sheet.tangle_spatial]
  refine Higher.Sheet.tangle_congr ((bowl hdir turn hinj h0 h1).sheet.spatial f)
    (C' := (bowl (dir := fun σ => dir (ExtSimplex.pushforward f σ))
    (hdir.comp (ExtSimplex.pushforward f).contDiff)
    (turn.comp ⟨fun q => (ExtSimplex.map f q.1, q.2),
      ((ExtSimplex.continuous_map f).comp continuous_fst).prodMk continuous_snd⟩)
    (fun _ => hinj _) (fun s => h0 (ExtSimplex.map f s))
    (fun s => h1 (ExtSimplex.map f s))).sheet) (fun _ _ => rfl) (funext fun q => ?_) _ _
  refine ((bowl hdir turn hinj h0 h1).lineAt_spatial f (q.1.1, q.1.2, q.2)).symm.trans ?_
  exact (congrFun (lineAt_ofFrame_spatial dir hdir (bowlHeight dir) (contDiff_bowlHeight hdir)
    turn hinj h0 h1 f) (q.1.1, q.1.2, q.2)).symm

end Member

end TangleGeneral.Higher
