import Canon.Other.Proofs.Lemmas.Skein.BandModel.Layout

/-!
# Walks along the bands of a band graph

A walk is a list of sides of bands, each read as a step from its square to the square at the other
side of the band, in which every step starts where the one before ends. The middle line of a
band, continued to the middle points of its squares, is the range of a path.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Skein.BandModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {o : ManifoldOrientation I F}

namespace BandData

variable (G : BandData F)

/-- The middle line of a band continued to the middle points of its squares. -/
def edgeTrace (e : Fin G.numEdges) : Set F := G.edgePoint e '' Icc (-1) (G.length e + 1)

/-- A walk from one square to another. -/
inductive IsWalk : Fin G.numVertices → List (Fin G.numEdges × Bool) → Fin G.numVertices → Prop
  | nil (v : Fin G.numVertices) : IsWalk v [] v
  | cons (d : Fin G.numEdges × Bool) {l : List (Fin G.numEdges × Bool)} {w : Fin G.numVertices}
      (h : IsWalk (G.sideSquare (d.1, !d.2)) l w) : IsWalk (G.sideSquare d) (d :: l) w

variable {G}

omit [TopologicalSpace F] in
/-- Walks are composed by appending. -/
theorem IsWalk.append {u v w : Fin G.numVertices} {l m : List (Fin G.numEdges × Bool)}
    (h : G.IsWalk u l v) (h' : G.IsWalk v m w) : G.IsWalk u (l ++ m) w := by
  induction h with
  | nil => exact h'
  | cons d _ ih => exact .cons d (ih h')

omit [TopologicalSpace F] in
/-- A single step is a walk. -/
theorem isWalk_singleton (d : Fin G.numEdges × Bool) :
    G.IsWalk (G.sideSquare d) [d] (G.sideSquare (d.1, !d.2)) :=
  .cons d (.nil _)

omit [TopologicalSpace F] in
/-- The reverse of a walk is a walk. -/
theorem IsWalk.reverse {v w : Fin G.numVertices} {l : List (Fin G.numEdges × Bool)}
    (h : G.IsWalk v l w) : G.IsWalk w (l.reverse.map fun d => (d.1, !d.2)) v := by
  induction h with
  | nil v => exact .nil v
  | cons d _ ih =>
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
    simpa using ih.append (isWalk_singleton (d.1, !d.2))

end BandData

variable {G : BandData F} (hG : IsBandGraph o G)
include hG

/-- The middle line of a band is continuous. -/
theorem continuousOn_edgePoint (e : Fin G.numEdges) :
    ContinuousOn (G.edgePoint e) (Icc (-1) (G.length e + 1)) := by
  have hl := hG.one_le_length e
  have hline : ∀ (a b : ℝ) (f : Plane → F) (s : Set Plane) (q : ℝ → Plane), ContinuousOn f s →
      Continuous q → MapsTo q (Icc a b) s → ContinuousOn (fun t => f (q t)) (Icc a b) :=
    fun a b f s q hf hq hm => hf.comp hq.continuousOn hm
  have hq : ∀ (k : Fin 4) (u : ℝ → ℝ), Continuous u →
      Continuous fun t => quarterTurn k !₂[u t, 0] := fun k u hu => by
    fin_cases k <;> simp only [quarterTurn] <;> refine (PiLp.continuous_toLp _ _).comp ?_ <;>
      refine continuous_pi fun i => ?_ <;> fin_cases i <;> simp <;> fun_prop
  have hbox : ∀ (k : Fin 4) {u : ℝ}, |u| < 3 → quarterTurn k !₂[u, 0] ∈ vertexBox := fun k u hu i =>
    by fin_cases k <;> fin_cases i <;> simp [quarterTurn, abs_neg, hu]
  have hstrip : ∀ {t : ℝ}, t ∈ Icc 0 (G.length e) → (!₂[t, 0] : Plane) ∈ bandBox (G.length e) :=
    fun ht => ⟨by simpa using lt_of_lt_of_le (by norm_num) ht.1,
      by simpa using lt_of_le_of_lt ht.2 (by linarith), by simp⟩
  rw [← Icc_union_Icc_eq_Icc (show (-1 : ℝ) ≤ 0 by norm_num) (show 0 ≤ G.length e + 1 by linarith),
    ← Icc_union_Icc_eq_Icc (show (0 : ℝ) ≤ G.length e by linarith)
      (show G.length e ≤ G.length e + 1 by linarith)]
  refine ContinuousOn.union_of_isClosed ?_ (ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc
    isClosed_Icc) isClosed_Icc (isClosed_Icc.union isClosed_Icc)
  · refine (hline _ _ _ _ (fun t => quarterTurn (G.srcSide e) !₂[1 + t, 0])
      (hG.disc_patch (G.src e)).smooth.continuousOn (hq _ _ (by fun_prop)) fun t ht => hbox _
        (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)).congr fun t ht => ?_
    rcases ht.2.lt_or_eq with h | rfl
    · simp [BandData.edgePoint, h]
    · rw [BandData.edgePoint, if_neg (lt_irrefl 0), if_pos (by linarith),
        hG.band_start e _ (hstrip ⟨le_rfl, by linarith⟩) (by norm_num)]
      simp [outPort]
  · refine (hline _ _ _ _ (fun t => (!₂[t, 0] : Plane)) (hG.band_patch e).smooth.continuousOn
      ((PiLp.continuous_toLp _ _).comp (continuous_pi fun i => by
        fin_cases i <;> simp <;> fun_prop)) fun t ht => hstrip ht).congr fun t ht => ?_
    simp [BandData.edgePoint, not_lt.2 ht.1, ht.2]
  · refine (hline _ _ _ _ (fun t => quarterTurn (G.tgtSide e) !₂[1 + (G.length e - t), 0])
      (hG.disc_patch (G.tgt e)).smooth.continuousOn (hq _ _ (by fun_prop)) fun t ht => hbox _
        (abs_lt.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩)).congr fun t ht => ?_
    rcases ht.1.lt_or_eq with h | rfl
    · simp [BandData.edgePoint, not_lt.2 (show (0 : ℝ) ≤ t by linarith), not_le.2 h]
    · rw [BandData.edgePoint, if_neg (by linarith), if_pos le_rfl,
        hG.band_end e _ (hstrip ⟨by linarith, le_rfl⟩) (by simp)]
      simp [inPort]

/-- A band is followed by a path along its middle line. -/
theorem exists_edgePath (e : Fin G.numEdges) :
    ∃ γ : Path (G.center (G.src e)) (G.center (G.tgt e)),
      (∀ t : unitInterval, γ t = G.edgePoint e (-1 + (G.length e + 2) * t)) ∧
      range γ ⊆ G.edgeTrace e := by
  have hl := hG.one_le_length e
  have hm : ∀ t : unitInterval, -1 + (G.length e + 2) * (t : ℝ) ∈ Icc (-1) (G.length e + 1) :=
    fun t => ⟨by nlinarith [t.2.1], by nlinarith [t.2.2]⟩
  refine ⟨⟨⟨fun t => G.edgePoint e (-1 + (G.length e + 2) * t),
      (continuousOn_edgePoint hG e).comp_continuous (by fun_prop) hm⟩, ?_, ?_⟩,
    fun t => rfl, range_subset_iff.2 fun t => mem_image_of_mem _ (hm t)⟩
  · have h0 : !₂[(0 : ℝ), 0] = (0 : Plane) := by ext i; fin_cases i <;> simp
    have hq : ∀ k, quarterTurn k (0 : Plane) = 0 := fun k => by
      fin_cases k <;> ext i <;> fin_cases i <;> simp [quarterTurn]
    simp [BandData.edgePoint, BandData.center, h0, hq]
  · have h0 : !₂[(0 : ℝ), 0] = (0 : Plane) := by ext i; fin_cases i <;> simp
    have hq : ∀ k, quarterTurn k (0 : Plane) = 0 := fun k => by
      fin_cases k <;> ext i <;> fin_cases i <;> simp [quarterTurn]
    show G.edgePoint e (-1 + (G.length e + 2) * 1) = G.center (G.tgt e)
    rw [show -1 + (G.length e + 2) * (1 : ℝ) = G.length e + 1 by ring, BandData.edgePoint,
      if_neg (by linarith), if_neg (by linarith)]
    simp [BandData.center, h0, hq]

end Canon.Skein.BandModel
