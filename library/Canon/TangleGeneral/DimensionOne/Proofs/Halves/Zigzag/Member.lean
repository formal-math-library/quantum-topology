import Canon.TangleGeneral.DimensionOne.Proofs.Halves.Zigzag.Family
import Canon.TangleGeneral.Generation.Proofs.BirthPath.Naturality

/-!
# The marked members of the stages

In intervals in which they are placed, the families of stages give marked families of curves.
The marks are the starts of the turns times a function of the horizontal coordinate: on the zigzag
a cutoff about each extremum with the sign of the turn at a maximum, and the sign alone once
straightened.  These commute with maps of vertices.

## Main definitions

* `TangleGeneral.DimensionOne.zigCutoff`: the cutoffs about the two extrema.
* `TangleGeneral.DimensionOne.StageData.marked`: the marked families.

## Main results

* `TangleGeneral.DimensionOne.StageData.marked_spatial`: naturality.
-/

open Real Set TangleGeneral.Generation HigherBord HigherTangle
open scoped ContDiff Topology

noncomputable section

namespace TangleGeneral.DimensionOne

/-- **The cutoffs about the two extrema** at the horizontal coordinate `a`, for the sign `σ`. -/
def zigCutoff (σ a : ℝ) : ℝ :=
  max 0 (1 - 16 * (a - 1 / 4) ^ 2) * σ + max 0 (1 - 16 * (a + 1 / 4) ^ 2)

/-- Outside the two extrema the cutoffs vanish. -/
theorem zigCutoff_eq_zero {σ a : ℝ} (h : a = 0 ∨ 1 / 2 ≤ |a|) : zigCutoff σ a = 0 := by
  rcases h with rfl | h
  · norm_num [zigCutoff]
  · rcases le_abs.1 h with h | h
    · rw [zigCutoff, max_eq_left (by nlinarith), max_eq_left (by nlinarith), zero_mul, add_zero]
    · rw [zigCutoff, max_eq_left (by nlinarith), max_eq_left (by nlinarith), zero_mul, add_zero]

variable {k l m : ℕ}

namespace StageData

variable (D : StageData k l)

/-- The factor of the mark at a point. -/
def markFactor (q : (Fin (k + 1) → ℝ) × ExtSimplex l) : ℝ :=
  (1 - smoothTransition (2 * D.straight q.2.1)) * (1 - smoothTransition (3 * D.time q.2.1)) *
      zigCutoff D.sign (D.member.along (q.1, q.2.1) / max (1 / 2) (D.stage q.2.1).span) +
    smoothTransition (2 * D.straight q.2.1) * D.sign

/-- The factor is continuous. -/
theorem continuous_markFactor : Continuous D.markFactor := by
  have hs : Continuous fun q : (Fin (k + 1) → ℝ) × ExtSimplex l ↦ q.2.1 :=
    continuous_subtype_val.comp continuous_snd
  have ht : Continuous fun q : (Fin (k + 1) → ℝ) × ExtSimplex l ↦ D.time q.2.1 :=
    D.smooth_time.continuous.comp hs
  have hw : Continuous fun q : (Fin (k + 1) → ℝ) × ExtSimplex l ↦
      smoothTransition (2 * D.straight q.2.1) :=
    smoothTransition.continuous.comp (continuous_const.mul (D.smooth_straight.continuous.comp hs))
  have hσ : Continuous fun q : (Fin (k + 1) → ℝ) × ExtSimplex l ↦ (D.stage q.2.1).span :=
    contDiff_stage.2.2.2.2.2.continuous.comp
      (D.contDiff_stagePoint.continuous.comp hs)
  have ha : Continuous fun q : (Fin (k + 1) → ℝ) × ExtSimplex l ↦
      D.member.along (q.1, q.2.1) / max (1 / 2) (D.stage q.2.1).span :=
    (D.member.continuous_along.comp (continuous_fst.prodMk hs)).div
      (continuous_const.max hσ) fun q ↦ (lt_max_of_lt_left one_half_pos).ne'
  have hz : Continuous (zigCutoff D.sign) :=
    ((continuous_const.max (continuous_const.sub (continuous_const.mul
      ((continuous_id.sub continuous_const).pow 2)))).mul continuous_const).add
      (continuous_const.max (continuous_const.sub (continuous_const.mul
        ((continuous_id.add continuous_const).pow 2))))
  exact (((continuous_const.sub hw).mul (continuous_const.sub (smoothTransition.continuous.comp
    (continuous_const.mul ht)))).mul (hz.comp ha)).add (hw.mul continuous_const)

/-- The mark at a point. -/
def markAtPoint (q : (Fin (k + 1) → ℝ) × ExtSimplex l) : Fin (k + 1) → ℝ :=
  D.markFactor q • Fin.snoc (α := fun _ ↦ ℝ) (D.dir q.2.1) 0

variable {kk : Fin (k + 1) → ℕ} {I : ∀ i, IntSimplex (kk i) l}

/-- **The marked families of stages.** -/
def marked (hI : (D.curve I).IsPlaced) : MarkedSimplex kk l where
  toTangSimplex := (D.curve I).tangle hI
  mark := ⟨fun q ↦ D.markAtPoint (fun i ↦ q.1.1 (Sum.inr i), q.1.2), by
    have h : Continuous D.markAtPoint := D.continuous_markFactor.smul
      ((D.contDiff_dir.continuous.comp
        (continuous_subtype_val.comp continuous_snd)).finSnoc continuous_const)
    exact h.comp ((continuous_pi fun i ↦ (PiLp.continuous_apply 2 _ _).comp
      (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_snd.comp continuous_subtype_val))⟩

/-- Equal intervals give equal marked families. -/
theorem marked_congr {I' : ∀ i, IntSimplex (kk i) l} (e : I = I') (hI : (D.curve I).IsPlaced)
    (hI' : (D.curve I').IsPlaced) : D.marked hI = D.marked hI' := by
  subst e
  rfl

/-- **Selecting intervals.** -/
theorem marked_reindex {kk' : Fin (k + 1) → ℕ} (g : ∀ i, Fin (kk' i + 1) →o Fin (kk i + 1))
    (hI : (D.curve I).IsPlaced) (hI' : (D.curve fun i ↦ (I i).reindex (g i)).IsPlaced) :
    (D.marked hI).reindex g = D.marked hI' :=
  MarkedSimplex.ext_mark ((D.curve I).tangle_reindex g hI) fun _ _ _ ↦ rfl

variable (D' : StageData k m) (f : Fin (m + 1) → Fin (l + 1))

/-- **The marked families commute with maps of vertices.** -/
theorem marked_spatial (hI : (D.curve I).IsPlaced)
    (hI' : (D'.curve fun i ↦ (I i).spatial f).IsPlaced)
    (hB : ∀ s, D'.turns s = D.turns (ExtSimplex.map f s))
    (hT : ∀ s : ExtSimplex m, D'.time s.1 = D.time (ExtSimplex.map f s).1)
    (hW : ∀ s : ExtSimplex m, D'.straight s.1 = D.straight (ExtSimplex.map f s).1) :
    D'.marked hI' = (D.marked hI).spatial f := by
  have hdir : ∀ s : ExtSimplex m, D'.dir s.1 = D.dir (ExtSimplex.map f s).1 := fun s ↦
    funext fun i ↦ by rw [D'.dir_val, D.dir_val, hB]
  have hsign : D'.sign = D.sign := by
    rw [D'.sign_eq (ExtSimplex.vertex 0), hB, ← D.sign_eq]
  have hstage : ∀ s : ExtSimplex m, D'.stage s.1 = D.stage (ExtSimplex.map f s).1 := fun s ↦ by
    simp only [stage, hT, hW]
  have hp : ∀ (τ : ℝ) (s : ExtSimplex m),
      D'.path (τ, s.1) = D.path (τ, (ExtSimplex.map f s).1) := fun τ s ↦ by
    simp only [path, acrossAt, heightAt, offset, hdir, hsign, hstage, hW]
  have hM : (D'.curve fun i ↦ (I i).spatial f).carrier =
      (fun x : Total 0 (k + 1) m ↦ ((x.1, x.2.1, ExtSimplex.map f x.2.2) : Total 0 (k + 1) l)) ⁻¹'
        (D.curve I).carrier := by
    ext x
    refine and_congr Iff.rfl (exists_congr fun v ↦ and_congr Iff.rfl ?_)
    show x.2.1 = D'.path (v, x.2.2.1) ↔ x.2.1 = D.path (v, (ExtSimplex.map f x.2.2).1)
    rw [hp]
  have hturn : ∀ (s : ExtSimplex m) t, D'.member.turn (s, t) =
      D.member.turn (ExtSimplex.map f s, t) := fun s t ↦
    funext fun i ↦ congrArg (fun p : Turn 0 k × Bool ↦
      ((p.1.1 t : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) (Sum.inr i))) (hB s)
  refine MarkedSimplex.ext_mark (TangSimplex.ext_framing (PBordSimplex.ext rfl hM)
    fun s v hv hv' t ↦ ?_) fun q _ _ ↦ ?_
  · refine Curve.normalPlane_congr
      (hv := (D'.curve fun i ↦ (I i).spatial f).boxVector_line_ne_zero (q := (v, s)) hv t)
      (hw := (D.curve I).boxVector_line_ne_zero (q := (v, ExtSimplex.map f s)) hv' t)
      (congrArg boxVector ?_)
    obtain ⟨-, he⟩ := (D'.curve fun i ↦ (I i).spatial f).coord_spec
      (x := (fun i ↦ v (Sum.inl i), fun i ↦ v (Sum.inr i), s)) hv
    set τ := (D'.curve fun i ↦ (I i).spatial f).coord (fun i ↦ v (Sum.inr i), s)
    have hc : (D.curve I).coord (fun i ↦ v (Sum.inr i), ExtSimplex.map f s) = τ := by
      rw [show (fun i ↦ v (Sum.inr i)) = D.path (τ, (ExtSimplex.map f s).1) from
        he.trans (hp τ s)]
      exact (D.curve I).coord_path (s := ExtSimplex.map f s) trivial
    show D'.turning.line D'.member (τ, s, t) = D.turning.line D.member
      ((D.curve I).coord (fun i ↦ v (Sum.inr i), ExtSimplex.map f s), ExtSimplex.map f s, t)
    rw [hc]
    simp only [PlanarTurning.line, PlanarTurning.direction, turning, clockArg, thresholdAt, climb,
      DimensionOne.startVector, hstage, hsign, hturn,
      show D'.member.dir s.1 = D.member.dir (ExtSimplex.map f s).1 from hdir s]
  · show D'.markAtPoint (_, q.2) = D.markAtPoint (_, ExtSimplex.map f q.2)
    simp only [markAtPoint, markFactor, hW, hT, hsign, hdir, hstage, Member.along_val,
      show D'.member.dir q.2.1 = D.member.dir (ExtSimplex.map f q.2).1 from hdir q.2]
    rfl

end StageData

end TangleGeneral.DimensionOne
