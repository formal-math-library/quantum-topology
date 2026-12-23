/-
Tests for the relations between n-webs.
-/
import Canon.Skein.SLn.Relations
import Canon.Lemmas.SLnSkein.RelatorExamples
import Canon.Lemmas.SLnSkein.HalfEdges
import Canon.Lemmas.SLnSkein.SinkSourceWebs
import Canon.Lemmas.SLnSkein.BetweenArcs
import Canon.Lemmas.SLnSkein.BraidCrossings
import Canon.Lemmas.SLnSkein.InteriorStates
import Canon.Lemmas.SLnSkein.Reversal
import Canon.Lemmas.SLnSkein.ReversedCap
import Canon.Lemmas.SLnSkein.TurnWebs
import Canon.Lemmas.SLnSkein.TwistWeb
import Canon.Lemmas.SLnSkein.TwistedCircle
import Canon.Lemmas.SLnSkein.TwistSign
import Canon.Lemmas.SLnSkein.WallSign
import Canon.Lemmas.SLnSkein.WallExpansions
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Tests for the relations between `n`-webs

* Real relators: the trivial circle of the thickened plane with its value `(-1)^(n-1) [n]`, the
  same with a full twist and, for `n = 2`, a crossing, a twist and a sink next to a source in the
  plane; the trivial arc at the wall of the thickened half-plane with its value `δ c_i`, an arc
  turning back in front of the wall and, for `n = 2`, a vertex next to the wall and a crossing next
  to it.
* What fails: a web alone is no relator, the relators of a twist and of an arc at the wall are no
  relators for the opposite orientation, webs in a move agree outside it, an arc whose ends are
  separated on their wall by the end of another is no trivial arc, and the coefficient of the
  empty web in a relator can only be `0` or one of these values; for `n = 2` these are `q + q⁻¹`
  and `v⁵`, `-v`.
* Values: the constants `c_i` for `n = 2, 3`, and for `n = 3` those of all other relations.
* The braids of the sink–source relation: their crossings are all positive, like `crossing 1` and
  unlike `crossing (-1)`, and are as many as the inversions, the fewest possible.
* Grading: all webs of an interior relation have the same end points with the same states.
* Symmetry: traversing all webs of a wall relator backwards gives a wall relator.
* Consistency: for `n = 2` the relations of a vertex and of a crossing next to the wall multiply a
  vertex by the inverse of the value of a twist when its edges cross, and those of a vertex and of
  an arc give a source and a sink joined by two arcs the value of a circle; for every `n` the
  constants `c_i` give a circle that touches the wall its value `(-1)^(n-1) [n]`.
-/

noncomputable section

namespace Skein.SLnRelationsSanity

open Skein.FramedWeb Skein.WebPicture Set
open scoped Manifold ContDiff

/-- The oriented plane. -/
abbrev planeOr : Manifold.Orientation (𝓡 2) (EuclideanSpace ℝ (Fin 2)) :=
  Manifold.Orientation.euclidean 2

theorem isOrientedBall_planeSplit : IsOrientedBall (thickenedOrientation planeOr) planeSplit :=
  ⟨contMDiff_splitEuclidean, preserves_splitEuclidean, injective_splitEuclidean.injOn⟩

/-- The circle and the empty web form a move in a ball. -/
theorem isBallMove_unknot (n : ℕ) :
    IsBallMove planeOr ![unknotWeb n, (∅ : FramedWeb (𝓡 2) (EuclideanSpace ℝ (Fin 2)) n)]
      ![unknot, ∅] fun _ => ∅ := by
  obtain ⟨h₁, hsub⟩ := unknotWeb_picture n
  have hout : ∀ i, (![unknotWeb n, (∅ : FramedWeb (𝓡 2) (EuclideanSpace ℝ (Fin 2)) n)] i).frames \
      pairsOver (planeSplit '' standardBall) = ∅ := fun i => by
    fin_cases i
    · exact sdiff_eq_empty.2 hsub
    · exact empty_sdiff _
  refine ⟨planeSplit, isOrientedBall_planeSplit, fun i => ?_, 
    fun i j => ⟨by rw [hout, hout], ?_, ?_⟩⟩
  · fin_cases i
    · refine ⟨h₁, ?_, fun k => ?_⟩
      · show (∅ : Set _) ∩ _ = _
        simp
      · show (∅ : Set _) ∩ _ = _
        simp
    · refine ⟨?_, ?_, fun k => ?_⟩
      · show (∅ : Set _) ∩ _ = _
        simp
      · show (∅ : Set _) ∩ _ = _
        simp
      · show (∅ : Set _) ∩ _ = _
        simp
  · fin_cases i <;> fin_cases j <;> rfl
  · intro k
    fin_cases i <;> fin_cases j <;> rfl

theorem isOrientedHalfDisc_id :
    IsOrientedHalfDisc halfPlaneOrientation (id : EuclideanHalfSpace 2 → EuclideanHalfSpace 2) :=
  ⟨contMDiff_id, Manifold.Orientation.Preserves.id _, injOn_id _, mem_boundary_halfPlane⟩

/-- The arc and the empty web form a move at the wall, for every two states. -/
theorem isWallMove_cap {n : ℕ} (i j : Fin n) :
    IsWallMove halfPlaneOrientation
      ![capWeb i j, (∅ : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n)] ![capAtWall true, ∅]
      (fun _ => ∅) ![wallStates ![i, j], fun _ => ∅] := by
  obtain ⟨h₁, h₂, hsub, hst⟩ := capWeb_picture i j
  refine ⟨id, id, isOrientedHalfDisc_id, ⟨contDiff_id, fun h => by simp⟩, fun m => ?_,
    fun m m' => ⟨?_, ?_, fun k => ?_⟩, fun m p hp => ?_⟩
  · fin_cases m
    · exact ⟨h₁, by rw [show (![capWeb i j, ∅] : Fin 2 → _) ⟨0, by norm_num⟩ = capWeb i j from rfl,
        vertices_capWeb]; simp, h₂⟩
    · refine ⟨?_, ?_, fun k => ?_⟩
      · show (∅ : Set _) ∩ _ = _
        simp
      · show (∅ : Set _) ∩ _ = _
        simp
      · show (∅ : Set _) ∩ _ = _
        simp
  · have hout : ∀ m, (![capWeb i j, (∅ : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n)] m).frames \
        pairsOver (Prod.map id id '' standardHalfBall) = ∅ := fun m => by
      fin_cases m
      · exact sdiff_eq_empty.2 hsub
      · exact empty_sdiff _
    rw [hout, hout]
  · have hv : ∀ m, (![capWeb i j, (∅ : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n)] m).vertices =
        ∅ := fun m => by
      fin_cases m
      · exact vertices_capWeb i j
      · rfl
    rw [hv, hv]
  · have hs : ∀ m, (![capWeb i j, (∅ : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n)] m).states k \
        (Prod.map id id '' standardHalfBall) = ∅ := fun m => by
      fin_cases m
      · exact sdiff_eq_empty.2 (hst k)
      · exact empty_sdiff _
    rw [hs, hs]
  · obtain ⟨⟨x, hx, rfl⟩, hout⟩ := hp
    fin_cases m
    · exact absurd (hsub hx) hout
    · exact hx.elim

/-- The trivial circle minus `(-1)^(n-1) [n]` times the empty web is a relator. -/
theorem unknot_mem (n : ℕ) (R : Type) [CommRing R] (p : Rˣ) :
    Finsupp.single (unknotWeb n) 1 - Finsupp.single ∅ ((-1) ^ (n - 1) *
        ∑ k ∈ Finset.range n, (((p ^ n) ^ ((n : ℤ) - 1 - 2 * k) : Rˣ) : R)) ∈
      interiorRelators n planeOr p :=
  Or.inl (Or.inr ⟨_, isBallMove_unknot n, rfl⟩)

/-- For `n = 2` the trivial circle has the value `-(q + q⁻¹)`, `q = p²`. -/
theorem unknot_mem_two (R : Type) [CommRing R] (p : Rˣ) :
    Finsupp.single (unknotWeb 2) 1 + Finsupp.single ∅ ((p : R) ^ 2 + ((p⁻¹ : Rˣ) : R) ^ 2) ∈
      interiorRelators 2 planeOr p := by
  convert! unknot_mem 2 R p using 1
  rw [sub_eq_add_neg, ← Finsupp.single_neg]
  congr 2
  simp [Finset.sum_range_succ, pow_two]

/-- For `n = 3` the trivial circle has the value `q² + 1 + q⁻²`, `q = p³`. -/
theorem unknot_mem_three (R : Type) [CommRing R] (p : Rˣ) :
    Finsupp.single (unknotWeb 3) 1 -
        Finsupp.single ∅ ((p : R) ^ 6 + 1 + ((p⁻¹ : Rˣ) : R) ^ 6) ∈
      interiorRelators 3 planeOr p := by
  convert! unknot_mem 3 R p using 1
  congr 2
  simp [Finset.sum_range_succ, ← pow_mul]

/-- The arc at the wall minus `δ c_i` times the empty web is a relator. -/
theorem cap_mem {n : ℕ} (i j : Fin n) (R : Type) [CommRing R] (v : Rˣ) :
    Finsupp.single (capWeb i j) 1 -
        Finsupp.single ∅ (if i = Fin.rev j then (arcConstant n v i : R) else 0) ∈
      wallRelators n halfPlaneOrientation v :=
  Or.inl (Or.inl (Or.inr ⟨true, i, j, _, isWallMove_cap i j, rfl⟩))

/-- For `n = 2` the arcs have the values `-v⁵` for the states `(0, 1)`, `v` for `(1, 0)` and `0`
for equal states. -/
theorem cap_mem_two (R : Type) [CommRing R] (v : Rˣ) :
    Finsupp.single (capWeb (0 : Fin 2) 1) 1 + Finsupp.single ∅ ((v : R) ^ 5) ∈
        wallRelators 2 halfPlaneOrientation v ∧
      Finsupp.single (capWeb (1 : Fin 2) 0) 1 - Finsupp.single ∅ (v : R) ∈
        wallRelators 2 halfPlaneOrientation v ∧
      Finsupp.single (capWeb (0 : Fin 2) 0) 1 ∈ wallRelators 2 halfPlaneOrientation v := by
  refine ⟨?_, ?_, ?_⟩
  · convert! cap_mem (0 : Fin 2) 1 R v using 1
    rw [sub_eq_add_neg, ← Finsupp.single_neg]
    congr 2
    rw [if_pos (by decide)]
    simp [arcConstant]
    ring
  · convert! cap_mem (1 : Fin 2) 0 R v using 1
    congr 2
    rw [if_pos (by decide)]
    simp [arcConstant]
  · convert! cap_mem (0 : Fin 2) 0 R v using 1
    rw [if_neg (by decide)]
    simp

/-- The relations do not fix the orientation of a strand: for `n = 2` the arc running from the
higher end to the lower one has the same value `-v⁵` for the states `(0, 1)`. -/
theorem cap_mem_reversed (R : Type) [CommRing R] (v : Rˣ) :
    Finsupp.single (revCapWeb (0 : Fin 2) 1) 1 - Finsupp.single ∅ ((arcConstant 2 v 0 : Rˣ) : R) ∈
      wallRelators 2 halfPlaneOrientation v := by
  refine Or.inl (Or.inl (Or.inr ⟨false, 0, 1, ![revCapWeb 0 1, ∅], ?_,
    by rw [if_pos (by decide)]; rfl⟩))
  have himg : (Prod.map id id : EuclideanHalfSpace 2 × ℝ → _) '' standardHalfBall =
      standardHalfBall := by rw [Prod.map_id, image_id]
  have hmap : tangentPairMap (J := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (Prod.map id id : EuclideanHalfSpace 2 × ℝ → _) = id := by
    funext x
    rw [Prod.map_id]
    refine Sigma.ext rfl (heq_of_eq ?_)
    simp only [tangentPairMap, mfderiv_id]
    rfl
  have hsub : capAtWall false ⊆ pairsOver standardHalfBall := fun x hx => by
    have h := capAtWall_subset (show (⟨x.1, -x.2.1, x.2.2⟩ : TangentPair _ _) ∈ capAtWall true
      from hx)
    exact h
  have hst : ∀ k, wallStates ![(0 : Fin 2), 1] k ⊆ standardHalfBall := fun k => by
    simpa only [← states_capWeb, himg] using (capWeb_picture (0 : Fin 2) 1).2.2.2 k
  refine ⟨id, id, isOrientedHalfDisc_id, ⟨contDiff_id, fun h => by simp⟩, fun m => ?_,
    fun m m' => ⟨?_, ?_, fun k => ?_⟩, fun m p hp => ?_⟩
  · fin_cases m
    · show (revCapWeb (0 : Fin 2) 1).HasPicture _ _ (capAtWall false) ∅ (wallStates ![0, 1])
      refine ⟨?_, by simp [vertices_revCapWeb], fun k => ?_⟩
      · rw [himg, hmap, image_id, frames_revCapWeb]
      · rw [himg, Prod.map_id, image_id, states_revCapWeb]
    · exact ⟨by show (∅ : Set _) ∩ _ = _; simp, by show (∅ : Set _) ∩ _ = _; simp,
        fun k => by show (∅ : Set _) ∩ _ = _; simp⟩
  · have hout : ∀ m, (![revCapWeb (0 : Fin 2) 1, ∅] m).frames \
        pairsOver (Prod.map id id '' standardHalfBall) = ∅ := fun m => by
      rw [himg]
      fin_cases m
      · exact sdiff_eq_empty.2 ((frames_revCapWeb (0 : Fin 2) 1).trans_subset hsub)
      · exact empty_sdiff _
    rw [hout, hout]
  · have hv : ∀ m, (![revCapWeb (0 : Fin 2) 1, ∅] m).vertices = ∅ := fun m => by
      fin_cases m
      · exact vertices_revCapWeb (0 : Fin 2) 1
      · rfl
    rw [hv, hv]
  · have hs : ∀ m, (![revCapWeb (0 : Fin 2) 1, ∅] m).states k \
        (Prod.map id id '' standardHalfBall) = ∅ := fun m => by
      rw [himg]
      fin_cases m
      · exact sdiff_eq_empty.2 ((congrFun (states_revCapWeb (0 : Fin 2) 1) k).trans_subset (hst k))
      · exact empty_sdiff _
    rw [hs, hs]
  · obtain ⟨⟨x, hx, rfl⟩, hout⟩ := hp
    fin_cases m
    · exact absurd (himg.symm ▸ hsub ((frames_revCapWeb (0 : Fin 2) 1) ▸ hx)) hout
    · exact hx.elim

/-- Webs that agree outside a region have the same states there: the arcs with the states `(0, 1)`
and `(1, 0)` do not agree outside the empty set, though they have the same framed points. -/
theorem not_agreeOutside_states :
    (capWeb (n := 2) 0 1).frames = (capWeb (n := 2) 1 0).frames ∧
      ¬ AgreeOutside ∅ (capWeb (n := 2) 0 1) (capWeb 1 0) := by
  refine ⟨(frames_capWeb 0 1).trans (frames_capWeb 1 0).symm, fun ⟨_, _, h⟩ => ?_⟩
  have h0 := h 0
  rw [sdiff_empty, sdiff_empty, states_capWeb, states_capWeb] at h0
  obtain ⟨m, hm, he⟩ := h0 ▸ (show wallPoint (strandPos 2 0) ∈
    wallStates ![(0 : Fin 2), 1] 0 from ⟨0, rfl, rfl⟩)
  fin_cases m
  · simp at hm
  · have := congrArg Prod.snd he
    simp [wallPoint, strandPos] at this
    norm_num at this

/-- The values of `c_k` for `n = 2` and `n = 3`. -/
theorem arcConstant_values (R : Type) [CommRing R] (v : Rˣ) :
    arcConstant 2 v 0 = -v ^ 5 ∧ arcConstant 2 v 1 = v ∧ arcConstant 3 v 0 = v ^ 14 ∧
      arcConstant 3 v 1 = -v ^ 8 ∧ arcConstant 3 v 2 = v ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [arcConstant, ← pow_mul, ← pow_add, ← pow_succ']

/-- The crossings and the parallel strands, closed up, form a move in a ball. -/
theorem isBallMove_crossing :
    IsBallMove planeOr crossingWebs ![crossing 1, crossing (-1), parallel] fun _ => ∅ := by
  obtain ⟨e₀, e₁, e₂⟩ := crossingPictures_eq
  have hN := isEdgePair_pair (b := -1 / 2) (h := -1) (Or.inr ⟨rfl, by norm_num⟩)
  have hP := isEdgePair_pair (b := -1 / 2) (h := 1) (Or.inr ⟨rfl, one_ne_zero⟩)
  have h0 := isEdgePair_pair (b := 1 / 2) (h := 0) (Or.inl rfl)
  obtain ⟨fP, vP, oP⟩ := planeWeb_picture hP (Or.inr rfl) (by norm_num)
  obtain ⟨fN, vN, -⟩ := planeWeb_picture hN (Or.inr rfl) (by norm_num)
  obtain ⟨f0, v0, -⟩ := planeWeb_picture h0 (Or.inl rfl) (by norm_num)
  have hout : ∀ i, (crossingWebs i).frames \ pairsOver (planeSplit '' standardBall) =
      (planeWeb hP).frames \ pairsOver (planeSplit '' standardBall) := fun i => by
    fin_cases i
    · rfl
    · exact (oP hN (Or.inr rfl) (by norm_num)).symm
    · exact (oP h0 (Or.inl rfl) (by norm_num)).symm
  have hv : ∀ i, (crossingWebs i).vertices = (planeWeb hP).vertices := fun i => by
    fin_cases i
    · rfl
    · exact (vertices_planeWeb hN).trans (vertices_planeWeb hP).symm
    · exact (vertices_planeWeb h0).trans (vertices_planeWeb hP).symm
  have hs : ∀ i k, (crossingWebs i).states k = ∅ := fun i k => by
    fin_cases i
    · exact states_planeWeb hP k
    · exact states_planeWeb hN k
    · exact states_planeWeb h0 k
  refine ⟨planeSplit, isOrientedBall_planeSplit, fun i => ⟨?_, ?_, fun k => ?_⟩,
    fun i j => ⟨by rw [hout, hout], by rw [hv, hv], fun k => by rw [hs, hs]⟩⟩
  · fin_cases i
    · exact fP.trans (by rw [← e₀]; rfl)
    · exact fN.trans (by rw [← e₁]; rfl)
    · exact f0.trans (by rw [← e₂]; rfl)
  · rw [hv, vP]
    simp
  · rw [hs]
    simp

/-- For `n = 2` a crossing gives `p X₊ - p⁻¹ X₋ - (p² - p⁻²) ‖`. -/
theorem crossing_mem (R : Type) [CommRing R] (p : Rˣ) :
    Finsupp.single (crossingWebs 0) (p : R) - Finsupp.single (crossingWebs 1) ((p⁻¹ : Rˣ) : R) -
        Finsupp.single (crossingWebs 2) (((p ^ 2 : Rˣ) : R) - (((p ^ 2)⁻¹ : Rˣ) : R)) ∈
      interiorRelators 2 planeOr p :=
  Or.inl (Or.inl (Or.inl ⟨_, isBallMove_crossing, rfl⟩))

/-- The twisted and the straight strand, closed up, form a move in a ball. -/
theorem isBallMove_twist :
    IsBallMove planeOr twistWebs ![twist, straight] fun _ => ∅ := by
  obtain ⟨hP, hV, hO⟩ := twistWebs_picture
  refine ⟨planeSplit, isOrientedBall_planeSplit, fun i => ⟨hP i, ?_, fun k => ?_⟩,
    fun i j => ⟨hO i j, ?_, fun k => ?_⟩⟩
  · rw [hV]
    simp
  · rw [states_twistWebs]
    simp
  · rw [vertices_twistWebs, vertices_twistWebs]
  · rw [states_twistWebs, states_twistWebs]

/-- For `n = 2` a full positive twist of the framing has the value `-p³`. -/
theorem twist_mem (R : Type) [CommRing R] (p : Rˣ) :
    Finsupp.single (twistWebs 0) 1 + Finsupp.single (twistWebs 1) ((p : R) ^ 3) ∈
      interiorRelators 2 planeOr p := by
  have h : _ ∈ interiorRelators 2 planeOr p :=
    Or.inl (Or.inl (Or.inr ⟨twistWebs, isBallMove_twist, rfl⟩))
  convert! h using 1
  rw [sub_eq_add_neg, ← Finsupp.single_neg]
  congr 2
  simp

/-- For every `n` the trivial circle with and without a full turn of the framing form a move in a
ball, in polar coordinates. -/
theorem isBallMove_twistedCircle (n : ℕ) :
    IsBallMove planeOr ![twistedCircleWeb n, unknotWeb n] ![twist, straight] fun _ => ∅ := by
  obtain ⟨h0, h1, ho⟩ := twistedCircleWeb_picture n
  have he : (∅ : Set (EuclideanSpace ℝ (Fin 2) × ℝ)) ∩ polarBall '' standardBall =
      polarBall '' (∅ ∩ standardBall) := by simp
  refine ⟨polarBall, isOrientedBall_polarBall, fun i => ?_, fun i j => ?_⟩
  · fin_cases i
    exacts [⟨h0, he, fun _ => he⟩, ⟨h1, he, fun _ => he⟩]
  · fin_cases i <;> fin_cases j
    exacts [⟨rfl, rfl, fun _ => rfl⟩, ⟨ho, rfl, fun _ => rfl⟩, ⟨ho.symm, rfl, fun _ => rfl⟩,
      ⟨rfl, rfl, fun _ => rfl⟩]

/-- For `n = 3` a full positive twist of the framing has the value `p⁸`. -/
theorem twist_mem_three (R : Type) [CommRing R] (p : Rˣ) :
    Finsupp.single (twistedCircleWeb 3) 1 - Finsupp.single (unknotWeb 3) ((p : R) ^ 8) ∈
      interiorRelators 3 planeOr p := by
  refine Or.inl (Or.inl (Or.inr ⟨_, isBallMove_twistedCircle 3, ?_⟩))
  norm_num

/-- The sink next to a source and the closed braids form a move in a ball. -/
theorem isBallMove_sinkSource :
    IsBallMove planeOr
      (fun i : Option (Equiv.Perm (Fin 2)) => i.elim sinkSourceWeb braidWeb)
      (fun i => i.elim (sinkSource 2) braid) (fun i => i.elim sinkSourceVertices fun _ => ∅) := by
  obtain ⟨fW, vW, sW, oW⟩ := sinkSourceWeb_picture
  refine ⟨planeSplit, isOrientedBall_planeSplit, fun i => ?_, fun i j => ?_⟩
  · rcases i with _ | σ
    · exact ⟨fW, vW, fun k => by simp [sW]⟩
    · obtain ⟨f, v, s⟩ := braidWeb_picture σ
      exact ⟨f, by simp [v], fun k => by simp [s]⟩
  · have h : ∀ i : Option (Equiv.Perm (Fin 2)),
        AgreeOutside (planeSplit '' standardBall) (i.elim sinkSourceWeb braidWeb)
          sinkSourceWeb := by
      rintro (_ | σ)
      · exact ⟨rfl, rfl, fun k => rfl⟩
      · exact ⟨(oW σ).1.symm, (oW σ).2.symm, fun k => by simp [(braidWeb_picture σ).2.2, sW]⟩
    exact ⟨(h i).1.trans (h j).1.symm, (h i).2.1.trans (h j).2.1.symm,
      fun k => ((h i).2.2 k).trans ((h j).2.2 k).symm⟩

/-- For `n = 2` a sink next to a source is `-p² ‖ + p X₊`. -/
theorem sinkSource_mem (R : Type) [CommRing R] (p : Rˣ) :
    Finsupp.single sinkSourceWeb 1 + Finsupp.single (braidWeb 1) ((p : R) ^ 2) -
        Finsupp.single (braidWeb (Equiv.swap 0 1)) (p : R) ∈
      interiorRelators 2 planeOr p := by
  have h : _ ∈ interiorRelators 2 planeOr p :=
    Or.inr ⟨sinkSourceWeb, braidWeb, isBallMove_sinkSource, rfl⟩
  convert! h using 1
  rw [show (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} by decide,
    Finset.sum_insert (by decide), Finset.sum_singleton, sub_add_eq_sub_sub,
    show Garside.Perm.invCount (1 : Equiv.Perm (Fin 2)) = 0 by decide,
    show Garside.Perm.invCount (Equiv.swap (0 : Fin 2) 1) = 1 by decide]
  rw [sub_eq_add_neg (Finsupp.single sinkSourceWeb 1), ← Finsupp.single_neg]
  congr 2
  · simp
  · simp [pow_two]

/-- Webs of the thickened half-plane that are pictures in the standard half-ball, agree outside
it and meet the wall outside it only beyond the heights `±1` form a move at the wall. -/
theorem isWallMove_id {ι : Type} {n : ℕ} {W : ι → FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n}
    {A : ι → Set (TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ))}
    {V : ι → Set (EuclideanHalfSpace 2 × ℝ)} {T : ι → Fin n → Set (EuclideanHalfSpace 2 × ℝ)}
    (hA : ∀ i, (W i).frames ∩ pairsOver standardHalfBall = A i ∩ pairsOver standardHalfBall)
    (hA' : ∀ i j, (W i).frames \ pairsOver standardHalfBall =
      (W j).frames \ pairsOver standardHalfBall)
    (hV : ∀ i, (W i).vertices ∩ standardHalfBall = V i ∩ standardHalfBall)
    (hV' : ∀ i j, (W i).vertices \ standardHalfBall = (W j).vertices \ standardHalfBall)
    (hT : ∀ i k, (W i).states k ∩ standardHalfBall = T i k ∩ standardHalfBall)
    (hT' : ∀ i j k, (W i).states k \ standardHalfBall = (W j).states k \ standardHalfBall)
    (hend : ∀ i, ∀ x ∈ (W i).frames, x.1.1 ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) →
      x.1 ∈ standardHalfBall ∨ 1 < |x.1.2|) :
    IsWallMove halfPlaneOrientation W A V T := by
  have himg : (Prod.map id id : EuclideanHalfSpace 2 × ℝ → _) '' standardHalfBall =
      standardHalfBall := by rw [Prod.map_id, image_id]
  have hmap : tangentPairMap (J := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (Prod.map id id : EuclideanHalfSpace 2 × ℝ → _) = id := by
    funext x
    rw [Prod.map_id]
    refine Sigma.ext rfl (heq_of_eq ?_)
    simp only [tangentPairMap, mfderiv_id]
    rfl
  refine ⟨id, id, isOrientedHalfDisc_id, ⟨contDiff_id, fun h => by simp⟩,
    fun i => ⟨?_, ?_, fun k => ?_⟩, fun i j => ⟨?_, ?_, fun k => ?_⟩,
    fun i p hp hb _ q hq q' hq' => ?_⟩
  · rw [himg, hmap, image_id]; exact hA i
  · rw [himg, Prod.map_id, image_id]; exact hV i
  · rw [himg, Prod.map_id, image_id]; exact hT i k
  · rw [himg]; exact hA' i j
  · rw [himg]; exact hV' i j
  · rw [himg]; exact hT' i j k
  · obtain ⟨⟨x, hx, rfl⟩, hout⟩ := hp
    rw [himg] at hout
    rw [mem_singleton_iff] at hq hq'
    subst hq hq'
    rintro ⟨h1, h2⟩
    exact absurd ((hend i x hx hb).resolve_left hout) (not_lt.2 (abs_le.2 ⟨h1, h2⟩))

/-- The webs into the sink meet the wall only in the standard half-ball. -/
theorem sunk_end {lo : ℝ} {g k : Fin 2 → ℝ → ℝ} (h : IsSinkPair lo g k) (s : Fin 2 → Fin 2)
    (hlo : 0 ≤ lo) (hsmall : lo = 0 → ∀ i, |g i 0| ≤ 3 ∧ |k i 0| ≤ 3)
    {x : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ)}
    (hx : x ∈ (halfWeb h s).frames) (hb : x.1.1 ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2)) :
    x.1 ∈ standardHalfBall := by
  rw [frames_halfWeb] at hx
  obtain ⟨i, t, ht, a, b, c, -, -, rfl⟩ := hx
  rw [mem_boundary_halfPlane] at hb
  change (halfPoint t (g i t)).1 0 = 0 at hb
  rw [coe_halfPoint (hlo.trans ht.1)] at hb
  obtain rfl : t = 0 := by simpa using hb
  obtain ⟨h₁, h₂⟩ := hsmall (le_antisymm ht.1 hlo) i
  refine ⟨fun l => ?_, abs_le.1 h₂⟩
  show |(halfPoint 0 (g i 0)).1 l| ≤ 3
  rw [coe_halfPoint le_rfl]
  fin_cases l
  · simp
  · simpa using h₁

/-- The sink at `(6, 0)` is outside the standard half-ball, the point `(1, 0)` inside. -/
theorem sinkPoints :
    ((halfPoint 6 0, 0) : EuclideanHalfSpace 2 × ℝ) ∉ standardHalfBall ∧
      ((halfPoint 1 0, 0) : EuclideanHalfSpace 2 × ℝ) ∈ standardHalfBall := by
  constructor
  · intro h
    have h := h.1 0
    change |(halfPoint 6 0).1 0| ≤ 3 at h
    rw [coe_halfPoint (by norm_num)] at h
    norm_num at h
  · refine ⟨fun l => ?_, by norm_num⟩
    show |(halfPoint 1 0).1 l| ≤ 3
    rw [coe_halfPoint zero_le_one]
    fin_cases l <;> simp

/-- The heights of two strands at the wall are small. -/
theorem abs_strandPos_two (m : Fin 2) : |strandPos 2 m| ≤ 3 := by
  fin_cases m <;> norm_num [strandPos, abs_le]

/-- The ends of two strands at the wall are in the standard half-ball. -/
theorem wallStates_subset (s : Fin 2 → Fin 2) (k : Fin 2) :
    wallStates s k ⊆ standardHalfBall := by
  rintro p ⟨m, -, rfl⟩
  have h := abs_strandPos_two m
  refine ⟨fun l => ?_, abs_le.1 h⟩
  show |(halfPoint 0 (strandPos 2 m)).1 l| ≤ 3
  rw [coe_halfPoint le_rfl]
  fin_cases l
  · simp
  · simpa using h

/-- The vertex next to the wall and the strands that end on it form a move at the wall. -/
theorem isWallMove_vertex :
    IsWallMove halfPlaneOrientation
      (fun i : Option (Equiv.Perm (Fin 2)) =>
        i.elim sunkVertex fun σ => sunkParallel fun k => σ (Fin.rev k))
      (fun i => i.elim (vertexNearWall 2 true) fun _ => wallStrands 2 true)
      (fun i => i.elim {(halfPoint 1 0, 0)} fun _ => ∅)
      (fun i => i.elim (fun _ => ∅) fun σ => wallStates fun k => σ (Fin.rev k)) := by
  obtain ⟨h6, h1⟩ := sinkPoints
  have hv : ∀ σ : Equiv.Perm (Fin 2), (sunkVertex.frames \ pairsOver standardHalfBall =
      (sunkParallel fun k => σ (Fin.rev k)).frames \ pairsOver standardHalfBall) := fun σ =>
    (sunk_frames_sdiff (fun k => σ (Fin.rev k)) fun k => σ (Fin.rev k)).2
  have hvs := fun σ : Equiv.Perm (Fin 2) => sunk_vertices_states fun k => σ (Fin.rev k)
  obtain ⟨-, -, v₀, -, -, s₀⟩ := sunk_vertices_states ![0, 0]
  have hV : ∀ i : Option (Equiv.Perm (Fin 2)), (i.elim sunkVertex
      fun σ => sunkParallel fun k => σ (Fin.rev k)).vertices \ standardHalfBall =
      {(halfPoint 6 0, 0)} := fun i => by
    rcases i with _ | σ
    · rw [Option.elim, v₀, insert_sdiff_of_mem _ h1, sdiff_eq_left.2]
      exact disjoint_singleton_left.2 h6
    · rw [Option.elim, (hvs σ).1, sdiff_eq_left.2]
      exact disjoint_singleton_left.2 h6
  have hS : ∀ (i : Option (Equiv.Perm (Fin 2))) k, (i.elim sunkVertex
      fun σ => sunkParallel fun k => σ (Fin.rev k)).states k \ standardHalfBall = ∅ :=
    fun i k => by
    rcases i with _ | σ
    · rw [Option.elim, s₀, empty_sdiff]
    · rw [Option.elim, (hvs σ).2.2.2.1]
      exact sdiff_eq_empty.2 (wallStates_subset _ k)
  refine isWallMove_id (fun i => ?_) (fun i j => ?_) (fun i => ?_)
    (fun i j => (hV i).trans (hV j).symm) (fun i k => ?_)
    (fun i j k => (hS i k).trans (hS j k).symm) fun i x hx hb => ?_
  · rcases i with _ | σ
    · exact (sunk_frames_inter ![0, 0]).2.2.2
    · exact (sunk_frames_inter fun k => σ (Fin.rev k)).2.1
  · rcases i with _ | σ <;> rcases j with _ | τ
    · rfl
    · exact hv τ
    · exact (hv σ).symm
    · exact (hv σ).symm.trans (hv τ)
  · rcases i with _ | σ
    · rw [Option.elim, v₀, insert_inter_of_mem h1, singleton_inter_of_notMem h6]
      rw [insert_empty_eq]
      exact (inter_eq_left.2 (singleton_subset_iff.2 h1)).symm
    · rw [Option.elim, (hvs σ).1, singleton_inter_of_notMem h6]
      simp
  · rcases i with _ | σ
    · rw [Option.elim, s₀]; rfl
    · rw [Option.elim, (hvs σ).2.2.2.1]; rfl
  · rcases i with _ | σ
    · exact Or.inl <| sunk_end isSinkPair_source _ zero_le_one (fun h => absurd h one_ne_zero) hx hb
    · exact Or.inl <| sunk_end (isSinkPair_wall (Or.inl rfl)) _ le_rfl 
        (fun _ i => ⟨(sinkPair_small (b := -1 / 2) (Or.inl rfl) i
        ⟨le_rfl, by norm_num⟩).1, (sinkPair_small (b := -1 / 2) (Or.inl rfl) i
        ⟨le_rfl, by norm_num⟩).2.1⟩) hx hb

/-- For `n = 2` a vertex next to the wall gives `V - v⁻⁵ P(1,0) + v⁻¹ P(0,1)`, `P(a,b)` two
strands with the states `a` below and `b` above. -/
theorem vertex_mem (R : Type) [CommRing R] (v : Rˣ) :
    Finsupp.single sunkVertex 1 -
        Finsupp.single (sunkParallel ![1, 0]) (((v ^ 5)⁻¹ : Rˣ) : R) +
        Finsupp.single (sunkParallel ![0, 1]) ((v⁻¹ : Rˣ) : R) ∈
      wallRelators 2 halfPlaneOrientation v := by
  have h : Finsupp.single sunkVertex 1 - ∑ σ : Equiv.Perm (Fin 2),
      Finsupp.single (sunkParallel fun k => σ (Fin.rev k))
        ((((v ^ (Nat.choose 2 2 * (2 * 2 + 1)))⁻¹ : Rˣ) : R) *
          (-((v ^ (2 * 2) : Rˣ) : R)) ^ Garside.Perm.invCount σ) ∈
      wallRelators 2 halfPlaneOrientation v :=
    Or.inl (Or.inl (Or.inl ⟨true, _, _, isWallMove_vertex, rfl⟩))
  convert! h using 1
  rw [show (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} by decide,
    Finset.sum_insert (by decide), Finset.sum_singleton, sub_add_eq_sub_sub]
  have h₀ : Garside.Perm.invCount (1 : Equiv.Perm (Fin 2)) = 0 := by decide
  have h₁ : Garside.Perm.invCount (Equiv.swap (0 : Fin 2) 1) = 1 := by decide
  have e₀ : (fun k : Fin 2 => (1 : Equiv.Perm (Fin 2)) (Fin.rev k)) = ![1, 0] := by decide
  have e₁ : (fun k : Fin 2 => Equiv.swap (0 : Fin 2) 1 (Fin.rev k)) = ![0, 1] := by decide
  rw [h₀, h₁, e₀, e₁, sub_eq_add_neg _ (Finsupp.single (sunkParallel ![0, 1]) _),
    ← Finsupp.single_neg]
  congr 2
  · simp
  · rw [pow_one, mul_neg, neg_neg, ← Units.val_mul]
    congr 1
    simp only [Nat.choose_self, one_mul]
    rw [eq_inv_mul_iff_mul_eq, mul_inv_eq_iff_eq_mul, ← pow_succ]

/-- The crossing next to the wall and the two pairs of strands form a move at the wall. -/
theorem isWallMove_crossing (i j : Fin 2) :
    IsWallMove halfPlaneOrientation
      ![sunkCrossing ![i, j], sunkParallel ![i, j], sunkParallel ![j, i]]
      ![crossingAtWall true, twoAtWall true true, twoAtWall true true] (fun _ => ∅)
      ![wallStates ![i, j], wallStates ![i, j], wallStates ![j, i]] := by
  obtain ⟨h6, -⟩ := sinkPoints
  obtain ⟨v₁, v₂, -, s₁, s₂, -⟩ := sunk_vertices_states ![i, j]
  obtain ⟨v₃, -, -, s₃, -, -⟩ := sunk_vertices_states ![j, i]
  have hf : ∀ m : Fin 3, (![sunkCrossing ![i, j], sunkParallel ![i, j], 
      sunkParallel ![j, i]] m).frames
      \ pairsOver standardHalfBall =
      (sunkParallel ![i, j]).frames \ pairsOver standardHalfBall := fun m => by
    fin_cases m
    · exact (sunk_frames_sdiff ![i, j] ![i, j]).1
    · rfl
    · exact (sunk_frames_sdiff ![i, j] ![j, i]).1.symm.trans
        (sunk_frames_sdiff ![i, j] ![i, j]).1
  have hv : ∀ m : Fin 3, (![sunkCrossing ![i, j], sunkParallel ![i, j],
      sunkParallel ![j, i]] m).vertices = {(halfPoint 6 0, 0)} := fun m => by
    fin_cases m
    · exact v₂
    · exact v₁
    · exact v₃
  have hs : ∀ (m : Fin 3) k, (![sunkCrossing ![i, j], sunkParallel ![i, j],
      sunkParallel ![j, i]] m).states k =
      (![wallStates ![i, j], wallStates ![i, j], wallStates ![j, i]] :
        Fin 3 → Fin 2 → Set (EuclideanHalfSpace 2 × ℝ)) m k := fun m k => by
    fin_cases m
    · exact congrFun s₂ k
    · exact congrFun s₁ k
    · exact congrFun s₃ k
  refine isWallMove_id (fun m => ?_) (fun m m' => (hf m).trans (hf m').symm) (fun m => ?_)
    (fun m m' => by rw [hv, hv]) (fun m k => by rw [hs]) (fun m m' k => ?_) fun m x hx hb => ?_
  · fin_cases m
    · exact (sunk_frames_inter _).2.2.1
    · exact (sunk_frames_inter _).1
    · exact (sunk_frames_inter _).1
  · rw [hv, singleton_inter_of_notMem h6]
    simp
  · have h : ∀ m : Fin 3, (![sunkCrossing ![i, j], sunkParallel ![i, j],
        sunkParallel ![j, i]] m).states k \ standardHalfBall = ∅ := fun m => by
      rw [hs]
      fin_cases m <;> exact sdiff_eq_empty.2 (wallStates_subset _ k)
    rw [h, h]
  · have small : ∀ {b : ℝ}, (b = -1 / 2 ∨ b = 1 / 2) → ∀ l,
        |wallPairY b l 0| ≤ 3 ∧ |wallPairZ l 0| ≤ 3 := fun hb l =>
      ⟨(sinkPair_small hb l ⟨le_rfl, by norm_num⟩).1,
        (sinkPair_small hb l ⟨le_rfl, by norm_num⟩).2.1⟩
    fin_cases m
    · exact Or.inl <| sunk_end (isSinkPair_wall (Or.inr rfl)) _ le_rfl (fun _ => small (Or.inr rfl))
        hx hb
    · exact Or.inl <| sunk_end (isSinkPair_wall (Or.inl rfl)) _ le_rfl (fun _ => small (Or.inl rfl))
        hx hb
    · exact Or.inl <| sunk_end (isSinkPair_wall (Or.inl rfl)) _ le_rfl (fun _ => small (Or.inl rfl))
        hx hb

/-- For `n = 2` a crossing next to the wall, the higher end over, with the states `i` below and
`j` above, is `v⁻²` times the combination of the pairs of strands with the states `i, j` and
`j, i`. -/
theorem crossingAtWall_mem (i j : Fin 2) (R : Type) [CommRing R] (v : Rˣ) :
    Finsupp.single (sunkCrossing ![i, j]) 1 -
        Finsupp.single (sunkParallel ![i, j]) (if j < i then ((v ^ 2)⁻¹ : Rˣ) *
          (((v ^ 4 : Rˣ) : R) - (((v ^ 4)⁻¹ : Rˣ) : R)) else 0) -
        Finsupp.single (sunkParallel ![j, i]) (if i = j then (((v ^ 2)⁻¹ * v ^ 4 : Rˣ) : R)
          else (((v ^ 2)⁻¹ : Rˣ) : R)) ∈
      wallRelators 2 halfPlaneOrientation v :=
  Or.inr ⟨true, i, j, _, isWallMove_crossing i j, rfl⟩

/-- The arc turning back and the legs form a move at the wall. -/
theorem isWallMove_capNear {n : ℕ} (k₀ : Fin n) :
    IsWallMove halfPlaneOrientation
      (fun i : Option (Fin n) => i.elim (turnWeb k₀) fun k => legsWeb k₀ ![k, Fin.rev k])
      (fun i => i.elim (capNearWall true) fun _ => twoAtWall (!true) true) (fun _ => ∅)
      (fun i => i.elim (fun _ => ∅) fun k => wallStates ![k, Fin.rev k]) := by
  have hv : ∀ i : Option (Fin n), (i.elim (turnWeb k₀)
      fun k => legsWeb k₀ ![k, Fin.rev k]).vertices = ∅ := fun i => by
    rcases i with _ | k
    · exact (states_turn_legs k₀ ![k₀, k₀] k₀).1
    · exact (states_turn_legs k₀ ![k, Fin.rev k] k).2.1
  have hs : ∀ (i : Option (Fin n)) l, (i.elim (turnWeb k₀)
      fun k => legsWeb k₀ ![k, Fin.rev k]).states l \ standardHalfBall =
      (turnWeb k₀).states l := fun i l => by
    rcases i with _ | k
    · exact (states_turn_legs k₀ ![k₀, k₀] l).2.2.1
    · exact (states_turn_legs k₀ ![k, Fin.rev k] l).2.2.2.1
  have hf : ∀ i : Option (Fin n), (i.elim (turnWeb k₀)
      fun k => legsWeb k₀ ![k, Fin.rev k]).frames \ pairsOver standardHalfBall =
      (turnWeb k₀).frames \ pairsOver standardHalfBall := fun i => by
    rcases i with _ | k
    · rfl
    · exact (frames_sdiff_turn k₀ k₀ _).symm
  refine isWallMove_id (fun i => ?_) (fun i j => (hf i).trans (hf j).symm)
    (fun i => by rw [hv]) (fun i j => by rw [hv, hv]) (fun i l => ?_)
    (fun i j l => (hs i l).trans (hs j l).symm) fun i x hx hb => ?_
  · rcases i with _ | k
    · exact frames_inter_turn k₀
    · exact frames_inter_legs k₀ _
  · rcases i with _ | k
    · show (turnWeb k₀).states l ∩ _ = ∅ ∩ _
      rw [empty_inter, ← (states_turn_legs k₀ ![k₀, k₀] l).2.2.1, sdiff_inter_self]
    · exact (states_turn_legs k₀ ![k, Fin.rev k] l).2.2.2.2
  · rcases i with _ | k
    · exact ends_turn_legs k₀ ![k₀, k₀] (Or.inl hx) hb
    · exact ends_turn_legs k₀ ![k, Fin.rev k] (Or.inr hx) hb

/-- An arc turning back in front of the wall is the sum over `k` of `c_(rev k)⁻¹` times two strands
with the states `k` below and `Fin.rev k` above, the lower one directed towards the wall. -/
theorem capNearWall_mem {n : ℕ} (k₀ : Fin n) (R : Type) [CommRing R] (v : Rˣ) :
    Finsupp.single (turnWeb k₀) 1 - ∑ k : Fin n, Finsupp.single (legsWeb k₀ ![k, Fin.rev k])
        (((arcConstant n v (Fin.rev k))⁻¹ : Rˣ) : R) ∈
      wallRelators n halfPlaneOrientation v :=
  Or.inl (Or.inr ⟨true, _, _, isWallMove_capNear k₀, rfl⟩)

/-- For `n = 2` the arc turning back is `v⁻¹ L(0,1) - v⁻⁵ L(1,0)`, `L(a,b)` two strands with the
states `a` below and `b` above. -/
theorem capNearWall_mem_two (k₀ : Fin 2) (R : Type) [CommRing R] (v : Rˣ) :
    Finsupp.single (turnWeb k₀) 1 - Finsupp.single (legsWeb k₀ ![0, 1]) ((v⁻¹ : Rˣ) : R) +
        Finsupp.single (legsWeb k₀ ![1, 0]) (((v ^ 5)⁻¹ : Rˣ) : R) ∈
      wallRelators 2 halfPlaneOrientation v := by
  convert! capNearWall_mem k₀ R v using 1
  obtain ⟨h₀, h₁, -⟩ := arcConstant_values R v
  rw [Fin.sum_univ_two, show Fin.rev (0 : Fin 2) = 1 from rfl,
    show Fin.rev (1 : Fin 2) = 0 from rfl,
    h₀, h₁, sub_add_eq_sub_sub, sub_eq_add_neg _ (Finsupp.single (legsWeb k₀ ![1, 0]) _),
    ← Finsupp.single_neg]
  congr 2
  simp

/-- Consecutiveness alone fails there: inside the standard half-ball the two webs are the two
pictures of the trivial arc, and outside it they agree. -/
theorem between_pictures_agree :
    (∀ m, (![betweenWeb, besideWeb] m).HasPicture (Prod.map id id) standardHalfBall
        (![capAtWall true, ∅] m) ∅ (![wallStates ![0, 2], fun _ => ∅] m)) ∧
      ∀ m m', AgreeOutside (Prod.map id id '' standardHalfBall) (![betweenWeb, besideWeb] m)
        (![betweenWeb, besideWeb] m') := by
  have himg : (Prod.map id id : EuclideanHalfSpace 2 × ℝ → _) '' standardHalfBall =
      standardHalfBall := by rw [Prod.map_id, image_id]
  have hmap : tangentPairMap (J := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (Prod.map id id : EuclideanHalfSpace 2 × ℝ → _) = id := by
    funext x
    rw [Prod.map_id]
    refine Sigma.ext rfl (heq_of_eq ?_)
    simp only [tangentPairMap, mfderiv_id]
    rfl
  have hd : besideWeb.frames ∩ pairsOver standardHalfBall = ∅ :=
    disjoint_iff_inter_eq_empty.1 besideWeb_frames_outside
  have hs : ∀ k, besideWeb.states k ∩ standardHalfBall = ∅ := fun k =>
    eq_empty_iff_forall_notMem.2 fun p hp => (states_besideWeb hp.1).2 hp.2
  have hsub : ∀ k : Fin 3, wallStates ![(0 : Fin 3), 2] k ⊆ standardHalfBall := fun k p hp => by
    obtain ⟨m, -, rfl⟩ := hp
    refine ⟨fun l => ?_, ?_⟩
    · show |(halfPoint 0 (strandPos 2 m)).1 l| ≤ 3
      rw [coe_halfPoint le_rfl]
      fin_cases l <;> fin_cases m <;> simp [strandPos] <;> norm_num
    · fin_cases m <;> simp [wallPoint, strandPos] <;> norm_num
  have hcap : capAtWall true ⊆ pairsOver standardHalfBall := capAtWall_subset
  have hF : ∀ m : Fin 2, (![betweenWeb, besideWeb] m).frames \ pairsOver standardHalfBall =
      besideWeb.frames \ pairsOver standardHalfBall := fun m => by
    fin_cases m
    · show betweenWeb.frames \ _ = _
      rw [frames_betweenWeb,
        union_sdiff_distrib, sdiff_eq_empty.2 hcap, empty_union]
    · rfl
  have hS : ∀ (m : Fin 2) k, (![betweenWeb, besideWeb] m).states k \ standardHalfBall =
      besideWeb.states k \ standardHalfBall := fun m k => by
    fin_cases m
    · show betweenWeb.states k \ _ = _
      rw [states_between,
        union_sdiff_distrib, sdiff_eq_empty.2 (hsub k), empty_union]
    · rfl
  refine ⟨fun m => ⟨?_, ?_, fun k => ?_⟩, fun m m' => ⟨?_, ?_, fun k => ?_⟩⟩
  · rw [himg, hmap, image_id]
    fin_cases m
    · show betweenWeb.frames ∩ _ = _
      rw [frames_betweenWeb, union_inter_distrib_right, hd, union_empty]
      rfl
    · exact hd.trans (empty_inter _).symm
  · rw [himg, Prod.map_id, image_id]
    fin_cases m <;> simp [vertices_between]
  · rw [himg, Prod.map_id, image_id]
    fin_cases m
    · show betweenWeb.states k ∩ _ = _
      rw [states_between, union_inter_distrib_right, hs, union_empty]
      rfl
    · exact (hs k).trans (empty_inter _).symm
  · rw [himg, hF, hF]
  · rw [himg]
    fin_cases m <;> fin_cases m' <;> simp [vertices_between]
  · rw [himg, hS, hS]

/-- An arc whose ends are separated on their wall by the end of another arc is no trivial arc,
whatever the pictures drawn with these ends. -/
theorem not_isWallMove_between_ends
    (A : Fin 2 → Set (TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ))) :
    ¬ IsWallMove halfPlaneOrientation ![betweenWeb, besideWeb] A (fun _ => ∅)
      ![wallStates ![0, 2], fun _ => ∅] := by
  rintro ⟨ψ, f, hψ, hf, hP, -, hN⟩
  have hmono : StrictMono f := strictMono_of_deriv_pos fun h => hf.2 h
  have hf' : ∀ a : ℝ, wallPoint a ∈ standardHalfBall → ∀ k : Fin 3,
      wallPoint a ∈ wallStates ![0, 2] k → Prod.map ψ f (wallPoint a) ∈ betweenWeb.states k :=
    fun a ha k hk => by
      have h := mem_image_of_mem (Prod.map ψ f)
        (show wallPoint a ∈ wallStates ![0, 2] k ∩ standardHalfBall from ⟨hk, ha⟩)
      have e : betweenWeb.states k ∩ Prod.map ψ f '' standardHalfBall =
          Prod.map ψ f '' (wallStates ![0, 2] k ∩ standardHalfBall) := (hP 0).2.2 k
      rw [← e] at h
      exact h.1
  have hball : ∀ a : ℝ, |a| ≤ 1 → wallPoint a ∈ standardHalfBall := fun a ha => by
    refine ⟨fun l => ?_, ?_⟩
    · show |(halfPoint 0 a).1 l| ≤ 3
      rw [coe_halfPoint le_rfl]
      fin_cases l <;> simp
      linarith
    · show a ∈ Icc (-3 : ℝ) 3
      rw [abs_le] at ha
      constructor <;> linarith
  have hend : ∀ {k : Fin 3} {p}, p ∈ betweenWeb.states k → k ≠ 1 →
      p ∈ wallStates ![0, 2] k := fun hp hk => by
    rw [states_between] at hp
    exact hp.resolve_right fun h => hk (states_besideWeb h).1
  have hlow : f (-1 / 2) = -1 / 2 := by
    have h := hend (hf' (-1 / 2) (hball _ (by norm_num [abs_le])) 0
      ⟨0, rfl, by simp [strandPos]; norm_num⟩) (by decide)
    obtain ⟨m, hm, he⟩ := h
    fin_cases m <;> simp at hm
    have h := congrArg Prod.snd he
    simp [wallPoint, strandPos] at h
    norm_num at h ⊢
    exact h
  have hhigh : f (1 / 2) = 1 / 2 := by
    have h := hend (hf' (1 / 2) (hball _ (by norm_num [abs_le])) 2
      ⟨1, rfl, by simp [strandPos]⟩) (by decide)
    obtain ⟨m, hm, he⟩ := h
    fin_cases m <;> simp at hm
    have h := congrArg Prod.snd he
    simp [wallPoint, strandPos] at h
    norm_num at h ⊢
    exact h
  have hmem : ((halfPoint 0 5, -1 / 4) : EuclideanHalfSpace 2 × ℝ) ∈ betweenWeb.states 1 := by
    rw [states_between]
    exact Or.inr mem_states_besideWeb
  have hout : ((halfPoint 0 5, -1 / 4) : EuclideanHalfSpace 2 × ℝ) ∉
      Prod.map ψ f '' standardHalfBall := fun h => by
    have h' := (hP 0).2.2 1
    obtain ⟨q, ⟨⟨m, hm, -⟩, -⟩, -⟩ := h' ▸ (show _ ∈ betweenWeb.states 1 ∩ _ from ⟨hmem, h⟩)
    fin_cases m <;> simp at hm
  have hcont : Continuous (halfPoint 0) :=
    (𝓡∂ 2).continuous_symm.comp (show Continuous fun y : ℝ =>
      (!₂[0, y] : EuclideanSpace ℝ (Fin 2)) by fun_prop)
  have hbd : ∀ x, x ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) →
      connectedComponentIn ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) x =
        (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := fun x hx => by
    have hset : (𝓡∂ 2).boundary (EuclideanHalfSpace 2) = range (halfPoint 0) := by
      ext y
      rw [mem_boundary_halfPlane]
      constructor
      · intro hy
        refine ⟨y.1 1, Subtype.ext ?_⟩
        rw [coe_halfPoint le_rfl]
        ext l
        fin_cases l <;> simp [hy]
      · rintro ⟨a, rfl⟩
        rw [coe_halfPoint le_rfl]
        simp
    exact (connectedComponentIn_subset _ _).antisymm
      ((hset ▸ isPreconnected_range hcont).subset_connectedComponentIn hx subset_rfl)
  have hp1 : halfPoint 0 5 ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := by
    rw [mem_boundary_halfPlane, coe_halfPoint le_rfl]; simp
  have hψ0 : ψ 0 ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := (hψ.2.2.2 0).2 rfl
  refine hN 0 _ ⟨?_, hout⟩ hp1 ((hbd _ hp1).trans (hbd _ hψ0).symm) _ rfl _ rfl ⟨?_, ?_⟩
  · obtain ⟨x, hx, hxp⟩ : ∃ x ∈ besideWeb.frames,
        x.1 = ((halfPoint 0 5, -1 / 4) : EuclideanHalfSpace 2 × ℝ) := by
      refine ⟨_, Or.inr (mem_iUnion.2 ⟨(0 : Fin 1), 0, ⟨le_rfl, zero_le_one⟩, 1, 1, 0, one_pos,
        one_pos, rfl⟩), ?_⟩
      simp [besideEdge, halfCurve]
      norm_num
    exact ⟨x, by rw [show (![betweenWeb, besideWeb] : Fin 2 → _) 0 = betweenWeb from rfl,
      frames_betweenWeb]; exact Or.inr hx, hxp⟩
  · have := hmono (show (-1 : ℝ) < -1 / 2 by norm_num)
    linarith
  · have := hmono (show (1 / 2 : ℝ) < 1 by norm_num)
    linarith

/-- An arc whose ends are separated on their wall by the end of another arc is no trivial arc. -/
theorem not_isWallMove_between :
    ¬ IsWallMove halfPlaneOrientation ![betweenWeb, besideWeb] ![capAtWall true, ∅] (fun _ => ∅)
      ![wallStates ![0, 2], fun _ => ∅] :=
  not_isWallMove_between_ends _

/-- Consecutiveness in the relators: for `n = 3` and `v = 2` the trivial arc with the states `0`
below and `2` above is `c₀ = 2 ^ 14` times the empty web (`arcConstant`), but no longer so when another
arc has an end between its heights: the two arcs minus `2 ^ 14` times the second are no relator,
although the two webs are those pictures inside the half-ball (`between_pictures_agree`). -/
theorem between_not_mem :
    Finsupp.single betweenWeb (1 : ℚ) - Finsupp.single besideWeb ((2 : ℚ) ^ 14) ∉
      wallRelators 3 halfPlaneOrientation (Units.mk0 (2 : ℚ) (by norm_num)) := by
  classical
  intro h
  have total := fun {x} (e : Finsupp.single betweenWeb (1 : ℚ) -
      Finsupp.single besideWeb ((2 : ℚ) ^ 14) = x) => congrArg
    (Finsupp.linearCombination ℚ fun _ : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) 3 =>
      (1 : ℚ)) e
  have hne : betweenWeb ≠ besideWeb := fun e => by
    have h₀ : wallPoint (strandPos 2 0) ∈ betweenWeb.states 0 := by
      rw [states_between]
      exact Or.inl ⟨0, rfl, rfl⟩
    rw [e] at h₀
    exact absurd (states_besideWeb h₀).1 (by decide)
  rcases h with ((⟨b, W₀, W, -, e⟩ | ⟨b, i, j, W, hW, e⟩) | ⟨b, W₀, W, -, e⟩) |
    ⟨b, i, j, W, -, e⟩
  · have he := total e
    simp only [map_sub, map_sum, Finsupp.linearCombination_single, smul_eq_mul, mul_one] at he
    have hb : ∀ σ : Equiv.Perm (Fin 3), Garside.Perm.invCount σ ≤ 3 := by decide
    have hσ : ∀ σ : Equiv.Perm (Fin 3),
        (((Units.mk0 (2 : ℚ) (by norm_num)) ^ (Nat.choose 3 2 * (2 * 3 + 1)))⁻¹ : ℚˣ) *
          (-(((Units.mk0 (2 : ℚ) (by norm_num)) ^ (2 * 3) : ℚˣ) : ℚ)) ^
            Garside.Perm.invCount σ ≤ 1 / 8 := fun σ => by
      have := hb σ
      interval_cases Garside.Perm.invCount σ <;> norm_num [Nat.choose]
    have hsum := Finset.sum_le_card_nsmul Finset.univ _ _ fun σ _ => hσ σ
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul] at hsum
    norm_num [Nat.factorial] at he hsum
    linarith
  · have hij : i = 0 ∧ j = 2 := by
      have he := total e
      fin_cases i <;> fin_cases j <;> simp [arcConstant, Fin.rev] at he ⊢
      all_goals norm_num at he
    obtain ⟨rfl, rfl⟩ := hij
    have e0 := congr($e betweenWeb)
    have e1 := congr($e besideWeb)
    have hc : (arcConstant 3 (Units.mk0 (2 : ℚ) (by norm_num)) 0 : ℚ) = 2 ^ 14 := by
      simp [arcConstant]
      norm_num
    simp only [show (0 : Fin 3) = Fin.rev 2 from rfl] at e0 e1
    simp only [show Fin.rev (2 : Fin 3) = 0 from rfl, hc] at e0 e1
    have h0 : W 0 = betweenWeb ∧ W 1 = besideWeb := by
      by_cases a : W 0 = betweenWeb <;> by_cases b : W 1 = besideWeb
      · exact ⟨a, b⟩
      all_goals
        by_cases a' : W 0 = besideWeb <;> by_cases b' : W 1 = betweenWeb <;>
          simp [a, b, a', b', hne, hne.symm] at e0 e1
      all_goals norm_num at e0
    have hW' : W = ![betweenWeb, besideWeb] := by
      funext m
      fin_cases m
      · exact h0.1
      · exact h0.2
    subst hW'
    exact not_isWallMove_between_ends _ hW
  · have he := total e
    simp [Fin.sum_univ_three, arcConstant, Fin.rev] at he
    norm_num at he
  · have he := total e
    fin_cases i <;> fin_cases j <;> simp at he <;> norm_num at he

/-- The orientation of the pictures is arbitrary in all four relations: over every oriented surface
with boundary and for every `n`, traversing all the webs of a relator backwards gives a relator. -/
theorem wallRelators_reversed {E H S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace S]
    [ChartedSpace H S] [IsManifold I ∞ S] {n : ℕ} (o : Manifold.Orientation I S) {R : Type}
    [CommRing R] (v : Rˣ) (x : FramedWeb I S n →₀ R) :
    x.mapDomain reversed ∈ wallRelators n o v ↔ x ∈ wallRelators n o v := by
  suffices h : ∀ y ∈ wallRelators n o v, y.mapDomain reversed ∈ wallRelators n o v by
    refine ⟨fun hx => ?_, h x⟩
    have hh := h _ hx
    rwa [← Finsupp.mapDomain_comp, show (reversed (I := I) (S := S) (n := n)) ∘ reversed = id from
      funext reversed_reversed, Finsupp.mapDomain_id] at hh
  rintro y (((⟨b, W₀, W, hW, rfl⟩ | ⟨b, i, j, W, hW, rfl⟩) | ⟨b, W₀, W, hW, rfl⟩) |
    ⟨b, i, j, W, hW, rfl⟩)
  · refine Or.inl (Or.inl (Or.inl ⟨!b, W₀.reversed, fun σ => (W σ).reversed, ?_, ?_⟩))
    · convert hW.reversed (A' := fun i => i.elim (vertexNearWall n !b) fun _ => wallStrands n !b)
        (fun i => by cases i <;> exact reverseDirection_oriented _ _) using 1
      funext i
      cases i <;> rfl
    · simp [Finsupp.mapDomain_sub, Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single]
  · refine Or.inl (Or.inl (Or.inr ⟨!b, i, j, fun m => (W m).reversed, ?_, ?_⟩))
    · refine hW.reversed fun m => ?_
      fin_cases m
      · exact reverseDirection_oriented _ _
      · rfl
    · simp [Finsupp.mapDomain_sub, Finsupp.mapDomain_single]
  · refine Or.inl (Or.inr ⟨!b, W₀.reversed, fun k => (W k).reversed, ?_, ?_⟩)
    · convert hW.reversed (A' := fun i => i.elim (capNearWall !b) fun _ => twoAtWall (!!b) !b)
        (fun i => by
          cases i
          · exact reverseDirection_oriented _ _
          · exact (Set.preimage_union ..).trans (congrArg₂ _ (reverseDirection_oriented _ _)
              (reverseDirection_oriented _ _))) using 1
      funext i
      cases i <;> rfl
    · simp [Finsupp.mapDomain_sub, Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single]
  · refine Or.inr ⟨!b, i, j, fun m => (W m).reversed, ?_, ?_⟩
    · refine hW.reversed fun m => ?_
      fin_cases m
      · exact reverseDirection_oriented _ _
      all_goals exact (Set.preimage_union ..).trans (congrArg₂ _ (reverseDirection_oriented _ _)
        (reverseDirection_oriented _ _))
    · simp [Finsupp.mapDomain_sub, Finsupp.mapDomain_single]

/-- An empty web and a trivial circle are no move between two empty pictures: webs in a move
agree outside the ball. -/
theorem not_isBallMove_empty_unknot (n : ℕ) :
    ¬ IsBallMove planeOr ![(∅ : FramedWeb (𝓡 2) (EuclideanSpace ℝ (Fin 2)) n), unknotWeb n]
      (fun _ => ∅) fun _ => ∅ := by
  rintro ⟨φ, -, hP, hO⟩
  have h₁ : (unknotWeb n).frames ∩ pairsOver (φ '' standardBall) = ∅ :=
    (hP 1).1.trans (by simp)
  have h₂ : (∅ : Set (TangentPair ((𝓡 2).prod 𝓘(ℝ, ℝ)) (EuclideanSpace ℝ (Fin 2) × ℝ))) =
      (unknotWeb n).frames \ pairsOver (φ '' standardBall) := (empty_sdiff _).symm.trans (hO 0 1).1
  have hne : (unknotWeb n).frames.Nonempty := by
    rw [frames_unknotWeb]
    exact ⟨_, mem_image_of_mem _ (show _ ∈ unknot from
      ⟨0, trivial, 1, 1, 0, one_pos, one_pos, rfl⟩)⟩
  obtain ⟨x, hx⟩ := hne
  by_cases hB : x ∈ pairsOver (φ '' standardBall)
  · exact eq_empty_iff_forall_notMem.1 h₁ x ⟨hx, hB⟩
  · exact eq_empty_iff_forall_notMem.1 h₂.symm x ⟨hx, hB⟩

/-- The twist relation is no relation of the oppositely oriented plane: for `n = 2` and `p = 2`
the twisted web plus `8` times the straight one is a relator for `planeOr` (`twist_mem`) only. -/
theorem twist_not_mem_neg :
    Finsupp.single (twistWebs 0) (1 : ℚ) + Finsupp.single (twistWebs 1) 8 ∉
      interiorRelators 2 (-planeOr) (Units.mk0 (2 : ℚ) (by norm_num)) := by
  classical
  intro h
  have total := fun {x} (e : Finsupp.single (twistWebs 0) (1 : ℚ) +
      Finsupp.single (twistWebs 1) 8 = x) => congrArg
    (Finsupp.linearCombination ℚ fun _ : FramedWeb (𝓡 2) (EuclideanSpace ℝ (Fin 2)) 2 =>
      (1 : ℚ)) e
  rcases h with ((⟨W, -, e⟩ | ⟨W, ⟨φ, hφ, hP, hO⟩, e⟩) | ⟨W, -, e⟩) | ⟨W₀, W, -, e⟩
  · have := total e
    simp at this
    norm_num at this
  · have e0 := congr($e (twistWebs 0))
    have e1 := congr($e (twistWebs 1))
    have hne := twistWebs_ne
    have h0 : W 0 = twistWebs 0 ∧ W 1 = twistWebs 1 := by
      by_cases a : W 0 = twistWebs 0 <;> by_cases b : W 1 = twistWebs 1
      · exact ⟨a, b⟩
      all_goals
        by_cases a' : W 0 = twistWebs 1 <;> by_cases b' : W 1 = twistWebs 0 <;>
          simp [a, b, a', b', hne, hne.symm] at e0 e1
    refine not_isOrientedBall_twistWebs hφ (fun i => ?_) (h0.1 ▸ h0.2 ▸ (hO 0 1).1)
    fin_cases i
    · exact h0.1 ▸ (hP 0).1
    · exact h0.2 ▸ (hP 1).1
  · have := total e
    simp [Finset.sum_range_succ] at this
    norm_num at this
  · have := total e
    simp [show (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} by decide,
      Finset.sum_pair (show (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 by decide),
      show Garside.Perm.invCount (Equiv.swap (0 : Fin 2) 1) = 1 by decide] at this
    norm_num at this

/-- For the oppositely oriented half-plane the trivial arc with the lower end at the larger second
coordinate is no relator: for `n = 2`, `v = 2` and the states `0` below, `1` above (`cap_mem`). -/
theorem cap_not_mem_neg :
    Finsupp.single (capWeb (n := 2) 0 1) (1 : ℚ) - Finsupp.single ∅
        ((arcConstant 2 (Units.mk0 (2 : ℚ) (by norm_num)) 0 : ℚˣ) : ℚ) ∉
      wallRelators 2 (-halfPlaneOrientation) (Units.mk0 (2 : ℚ) (by norm_num)) := by
  classical
  intro hx
  have hne : (capWeb (n := 2) 0 1 : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) 2) ≠ ∅ := fun h => by
    have := congrArg (fun W : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) 2 => W.states 0) h
    rw [states_capWeb] at this
    exact (Set.eq_empty_iff_forall_notMem.1 this) _ ⟨0, rfl, rfl⟩
  have total := fun {x} (e : Finsupp.single (capWeb (n := 2) 0 1) (1 : ℚ) - Finsupp.single ∅
      ((arcConstant 2 (Units.mk0 (2 : ℚ) (by norm_num)) 0 : ℚˣ) : ℚ) = x) => congrArg
    (Finsupp.linearCombination ℚ fun _ : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) 2 => (1 : ℚ)) e
  rcases hx with ((⟨b, W₀, W, -, e⟩ | ⟨b, i, j, W, ⟨ψ, f, hψ, hf, hP, -⟩, e⟩) |
    ⟨b, W₀, W, -, e⟩) | ⟨b, i, j, W, -, e⟩
  · have := total e
    simp [arcConstant, show (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} by
        decide, Finset.sum_pair (show (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 by decide),
      show Garside.Perm.invCount (Equiv.swap (0 : Fin 2) 1) = 1 by decide] at this
    norm_num at this
  · have e0 := congr($e (capWeb (n := 2) 0 1))
    have h0 : W 0 = capWeb (n := 2) 0 1 := by
      by_contra a
      by_cases b' : W 1 = capWeb (n := 2) 0 1 <;>
        fin_cases i <;> fin_cases j <;>
          simp [a, b', hne, arcConstant, Fin.rev] at e0 <;> norm_num at e0
    have hB : ∀ l : Fin 2, wallPoint (strandPos 2 l) ∈ standardHalfBall := fun l => by
      refine ⟨fun k => ?_, ?_⟩
      · show |(halfPoint 0 (strandPos 2 l)).1 k| ≤ 3
        rw [coe_halfPoint le_rfl]
        have := abs_strandPos_two l
        fin_cases k <;> simp [this]
      · exact abs_le.1 (abs_strandPos_two l)
    have hmem : ∀ l : Fin 2, ∃ l' : Fin 2,
        Prod.map ψ f (wallPoint (strandPos 2 l)) = wallPoint (strandPos 2 l') := fun l => by
      have h := ((hP 0).2.2 (![i, j] l)).symm.le
        (Set.mem_image_of_mem (Prod.map ψ f) ⟨⟨l, rfl, rfl⟩, hB l⟩)
      rw [h0, states_capWeb] at h
      obtain ⟨⟨l', -, h'⟩, -⟩ := h
      exact ⟨l', h'⟩
    obtain ⟨p, hp⟩ := hmem 0
    obtain ⟨q, hq⟩ := hmem 1
    have hlt : f (strandPos 2 0) < f (strandPos 2 1) :=
      strictMono_of_deriv_pos hf.2 (by norm_num [strandPos])
    rw [show f (strandPos 2 0) = strandPos 2 p from congrArg Prod.snd hp,
      show f (strandPos 2 1) = strandPos 2 q from congrArg Prod.snd hq] at hlt
    obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 1 := by
      fin_cases p <;> fin_cases q <;> simp [strandPos] at hlt ⊢
      all_goals linarith
    exact not_wallPoint_fixed hψ (by norm_num [strandPos]) hp hq
  · have := total e
    simp [Fin.sum_univ_two, arcConstant, Fin.rev] at this
    norm_num at this
  · have := total e
    fin_cases i <;> fin_cases j <;> simp [arcConstant] at this <;> norm_num at this

section Coefficient

variable {S : Type} [TopologicalSpace S]

/-- A point of a picture inside the region gives a point of the web. -/
theorem ne_empty_of_hasPicture {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H S] [IsManifold I ∞ S]
    {n : ℕ} {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type}
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {P : Type} [TopologicalSpace P]
    [ChartedSpace H' P] {W : FramedWeb I S n} {φ : P → S × ℝ} {B : Set P}
    {A : Set (TangentPair J P)} {V : Set P} {T : Fin n → Set P} (h : W.HasPicture φ B A V T)
    {x : TangentPair J P} (hx : x ∈ A) (hB : x.1 ∈ B) : W ≠ ∅ := by
  rintro rfl
  have h' : tangentPairMap (J' := I.prod 𝓘(ℝ, ℝ)) φ x ∈
      tangentPairMap φ '' (A ∩ pairsOver B) := mem_image_of_mem _ ⟨hx, hB⟩
  rw [← h.1] at h'
  exact h'.1

/-- A strand has a point over the origin inside the standard ball. -/
theorem exists_strand_point {a b h : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hh : |h| ≤ 1) :
    ∃ x ∈ strand a b h, x.1 ∈ standardBall := by
  refine ⟨_, ⟨0, trivial, 1, 1, 0, one_pos, one_pos, rfl⟩, fun k => ?_⟩
  show |(!₂[0, a + (b - a) * Real.smoothTransition ((0 + 1) / 2), h * hill 0] :
    EuclideanSpace ℝ (Fin 3)) k| ≤ 3
  have h₁ := Real.smoothTransition.nonneg ((0 + 1) / 2 : ℝ)
  have h₂ := Real.smoothTransition.le_one ((0 + 1) / 2 : ℝ)
  have h₃ : 0 ≤ hill 0 ∧ hill 0 ≤ 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  rw [abs_le] at ha hb hh
  fin_cases k
  · simp
  · simp only [abs_le]
    simp
    constructor <;> nlinarith
  · simp only [abs_le]
    simp
    constructor <;> nlinarith

theorem abs_strandPos_le {n : ℕ} (i : Fin n) : |strandPos n i| ≤ 1 := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Fin.pos i)
  have hi : (i : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  rw [strandPos, abs_div, abs_of_pos hn, div_le_one hn, abs_le]
  constructor <;> linarith [(i : ℕ).cast_nonneg (α := ℝ)]

/-- In a relator inside a ball, for `n = 2` and `p = 2` over `ℚ`, the coefficient of the empty
web is `0` or `17/4`. -/
theorem coeff_empty_interiorRelators [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] (o : Manifold.Orientation (𝓡 2) S)
    (x : FramedWeb (𝓡 2) S 2 →₀ ℚ)
    (hx : x ∈ interiorRelators 2 o (Units.mk0 (2 : ℚ) (by norm_num))) :
    x ∅ = 0 ∨ x ∅ = 17 / 4 := by
  classical
  rcases hx with ((⟨W, ⟨φ, -, hP, -⟩, rfl⟩ | ⟨W, ⟨φ, -, hP, -⟩, rfl⟩) |
    ⟨W, ⟨φ, -, hP, -⟩, rfl⟩) | ⟨W₀, W, ⟨φ, -, hP, -⟩, rfl⟩
  · have h : ∀ i, W i ≠ ∅ := fun i => by
      obtain ⟨x, hx, hB⟩ : ∃ x ∈ (![crossing 1, crossing (-1), parallel] i), 
          x.1 ∈ standardBall := by
        fin_cases i
        · obtain ⟨x, hx, hB⟩ := exists_strand_point (a := 1 / 2) (b := -1 / 2) (h := 1)
            (by norm_num [abs_le]) (by norm_num [abs_le]) (by norm_num)
          exact ⟨x, Or.inl hx, hB⟩
        · obtain ⟨x, hx, hB⟩ := exists_strand_point (a := 1 / 2) (b := -1 / 2) (h := -1)
            (by norm_num [abs_le]) (by norm_num [abs_le]) (by norm_num)
          exact ⟨x, Or.inl hx, hB⟩
        · obtain ⟨x, hx, hB⟩ := exists_strand_point (a := 1 / 2) (b := 1 / 2) (h := 0)
            (by norm_num [abs_le]) (by norm_num [abs_le]) (by norm_num)
          exact ⟨x, Or.inl hx, hB⟩
      exact ne_empty_of_hasPicture (hP i) hx hB
    exact Or.inl (by simp [(h 0).symm, (h 1).symm, (h 2).symm])
  · have h₀ : W 0 ≠ ∅ := ne_empty_of_hasPicture (hP 0)
      (show _ ∈ twist from ⟨0, trivial, 1, 1, 0, one_pos, one_pos, rfl⟩) (fun k => by
        fin_cases k <;> simp)
    have h₁ : W 1 ≠ ∅ := by
      obtain ⟨x, hx, hB⟩ := exists_strand_point (a := 0) (b := 0) (h := 0) (by simp) (by simp)
        (by simp)
      exact ne_empty_of_hasPicture (hP 1) hx hB
    exact Or.inl (by simp [h₀.symm, h₁.symm])
  · have h₀ : W 0 ≠ ∅ := ne_empty_of_hasPicture (hP 0)
      (show _ ∈ unknot from ⟨0, trivial, 1, 1, 0, one_pos, one_pos, rfl⟩) (fun k => by
        fin_cases k <;> simp [spaceCurve])
    by_cases h₁ : W 1 = ∅
    · refine Or.inr ?_
      simp [h₁, Finsupp.single_eq_of_ne h₀.symm, Finset.sum_range_succ]
      norm_num
    · exact Or.inl (by simp [h₀.symm, Ne.symm h₁])
  · have h₀ : W₀ ≠ ∅ := ne_empty_of_hasPicture (hP none)
      (show _ ∈ sinkSource 2 from Or.inl (mem_iUnion.2 ⟨0, -1 / 2, self_mem_Iic, 1, 1, 0,
        one_pos, one_pos, rfl⟩)) (fun k => by
        fin_cases k <;> norm_num [fan, spaceCurve, Real.smoothTransition.one])
    have h : ∀ σ, W σ ≠ ∅ := fun σ => by
      obtain ⟨x, hx, hB⟩ := exists_strand_point (h := ((0 : ℕ) + 1 : ℝ) / (2 : ℕ))
        (abs_strandPos_le (0 : Fin 2)) (abs_strandPos_le (σ 0)) (by norm_num)
      exact ne_empty_of_hasPicture (hP (some σ)) (mem_iUnion.2 ⟨0, hx⟩) hB
    exact Or.inl (by simp [h₀.symm, fun σ => (h σ).symm])

/-- A point of a set of oriented framed points gives one over the same place for either
orientation. -/
theorem exists_oriented_point {P : Type} [TopologicalSpace P] {E' : Type} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    [ChartedSpace H' P] (b : Bool) {A : Set (TangentPair J P)} {B : Set P}
    (h : ∃ x ∈ A, x.1 ∈ B) : ∃ x ∈ oriented b A, x.1 ∈ B := by
  obtain ⟨⟨p, v, f⟩, hx, hB⟩ := h
  cases b
  · exact ⟨⟨p, -v, f⟩, by show (⟨p, - -v, f⟩ : TangentPair J P) ∈ A; rwa [neg_neg], hB⟩
  · exact ⟨_, hx, hB⟩

/-- A strand at the wall starts in the standard half-ball. -/
theorem exists_wallStrand_point {a b h : ℝ} (ha : |a| ≤ 1) (hh : |h| ≤ 1) :
    ∃ x ∈ wallStrand a b h, x.1 ∈ standardHalfBall := by
  refine ⟨_, ⟨0, self_mem_Ici, 1, 1, 0, one_pos, one_pos, rfl⟩, fun k => ?_, ?_⟩
  · show |(halfPoint 0 (a + (b - a) * Real.smoothTransition (0 - 1))).1 k| ≤ 3
    rw [coe_halfPoint le_rfl, Real.smoothTransition.zero_of_nonpos (by norm_num)]
    rw [abs_le] at ha
    fin_cases k <;> simp [abs_le]
    constructor <;> linarith
  · show h * Real.smoothTransition (5 / 2 - 0) ∈ Icc (-3 : ℝ) 3
    rw [Real.smoothTransition.one_of_one_le (by norm_num), mul_one]
    rw [abs_le] at hh
    constructor <;> linarith

/-- In a relator at a wall, for `n = 2` and `v = 2` over `ℚ`, the coefficient of the empty web is
`0`, `32` or `-2`. -/
theorem coeff_empty_wallRelators [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    (o : Manifold.Orientation (𝓡∂ 2) S) (x : FramedWeb (𝓡∂ 2) S 2 →₀ ℚ)
    (hx : x ∈ wallRelators 2 o (Units.mk0 (2 : ℚ) (by norm_num))) :
    x ∅ = 0 ∨ x ∅ = 32 ∨ x ∅ = -2 := by
  classical
  rcases hx with ((⟨b, W₀, W, ⟨ψ, f, -, -, hP, -⟩, rfl⟩ | ⟨b, i, j, W, ⟨ψ, f, -, -, hP, -⟩, rfl⟩) |
    ⟨b, W₀, W, ⟨ψ, f, -, -, hP, -⟩, rfl⟩) | ⟨b, i, j, W, ⟨ψ, f, -, -, hP, -⟩, rfl⟩
  · have h₀ : W₀ ≠ ∅ := by
      obtain ⟨x, hx, hB⟩ := exists_oriented_point b (A := ⋃ i : Fin 2, framedPoints
          (halfCurve (fun t => t) (fun t => strandPos 2 i * fan (t - 1)) fun _ => 0) (Ici 1))
        (B := standardHalfBall) ⟨_, mem_iUnion.2 ⟨0, 1, self_mem_Ici, 1, 1, 0, one_pos, one_pos,
          rfl⟩,
          fun k => by
            show |(halfPoint 1 (strandPos 2 0 * fan (1 - 1))).1 k| ≤ 3
            rw [coe_halfPoint zero_le_one]
            fin_cases k <;> simp [fan, Real.smoothTransition.one],
          by show (0 : ℝ) ∈ Icc (-3 : ℝ) 3; norm_num⟩
      exact ne_empty_of_hasPicture (hP none) hx hB
    have h : ∀ σ, W σ ≠ ∅ := fun σ => by
      obtain ⟨x, hx, hB⟩ := exists_oriented_point b
        (A := ⋃ i : Fin 2, wallStrand (strandPos 2 i) (strandPos 2 i) (strandPos 2 i))
        (B := standardHalfBall) (by
          obtain ⟨x, hx, hB⟩ := exists_wallStrand_point (b := strandPos 2 0)
            (abs_strandPos_le (0 : Fin 2)) (abs_strandPos_le (0 : Fin 2))
          exact ⟨x, mem_iUnion.2 ⟨0, hx⟩, hB⟩)
      exact ne_empty_of_hasPicture (hP (some σ)) hx hB
    exact Or.inl (by simp [h₀.symm, fun σ => (h σ).symm])
  · have h₀ : W 0 ≠ ∅ := by
      obtain ⟨x, hx, hB⟩ := exists_oriented_point b
        (A := framedPoints (halfCurve (fun t => 1 / 4 - t ^ 2) (fun t => t) fun t => t)
          (Icc (-1 / 2) (1 / 2))) (B := standardHalfBall)
        ⟨_, ⟨0, ⟨by norm_num, by norm_num⟩, 1, 1, 0, one_pos, one_pos, rfl⟩, fun k => by
            show |(halfPoint (1 / 4 - 0 ^ 2) 0).1 k| ≤ 3
            rw [coe_halfPoint (by norm_num)]
            fin_cases k <;> norm_num [abs_le],
          by show (0 : ℝ) ∈ Icc (-3 : ℝ) 3; norm_num⟩
      exact ne_empty_of_hasPicture (hP 0) hx hB
    by_cases h₁ : W 1 = ∅
    · fin_cases i <;> fin_cases j <;>
        simp [h₁, Finsupp.single_eq_of_ne h₀.symm, arcConstant, Fin.rev]
      all_goals norm_num
    · exact Or.inl (by simp [h₀.symm, Ne.symm h₁])
  · have h₀ : W₀ ≠ ∅ := by
      obtain ⟨x, hx, hB⟩ := exists_oriented_point b (A := framedPoints
          (halfCurve (fun t => 1 + 2 * t * (Real.smoothTransition ((t + 1) / 2) - 1 / 2))
            (fun t => Real.smoothTransition ((t + 1) / 2) - 1 / 2) fun _ => 0) univ)
        (B := standardHalfBall)
        ⟨_, ⟨0, trivial, 1, 1, 0, one_pos, one_pos, rfl⟩, fun k => by
            show |(halfPoint (1 + 2 * 0 * (Real.smoothTransition ((0 + 1) / 2) - 1 / 2))
              (Real.smoothTransition ((0 + 1) / 2) - 1 / 2)).1 k| ≤ 3
            have h₁ := Real.smoothTransition.nonneg ((0 + 1) / 2 : ℝ)
            have h₂ := Real.smoothTransition.le_one ((0 + 1) / 2 : ℝ)
            rw [coe_halfPoint (by norm_num)]
            fin_cases k <;> simp [abs_le] at h₁ h₂ ⊢
            constructor <;> linarith,
          by show (0 : ℝ) ∈ Icc (-3 : ℝ) 3; norm_num⟩
      exact ne_empty_of_hasPicture (hP none) hx hB
    have h : ∀ k, W k ≠ ∅ := fun k => by
      obtain ⟨x, hx, hB⟩ := exists_oriented_point (!b)
        (exists_wallStrand_point (a := -1 / 2) (b := -1 / 2) (h := -1 / 2) (by norm_num [abs_le])
          (by norm_num [abs_le]))
      exact ne_empty_of_hasPicture (hP (some k)) (Or.inl hx) hB
    exact Or.inl (by simp [h₀.symm, fun k => (h k).symm])
  · have h : ∀ m, W m ≠ ∅ := fun m => by
      obtain ⟨x, hx, hB⟩ := exists_wallStrand_point (a := -1 / 2) (b := -1 / 2) (h := -1 / 2)
        (by norm_num [abs_le]) (by norm_num [abs_le])
      obtain ⟨y, hy, hyB⟩ := exists_wallStrand_point (a := 1 / 2) (b := -1 / 2) (h := 1 / 2)
        (by norm_num [abs_le]) (by norm_num [abs_le])
      obtain ⟨z, hz, hzB⟩ : ∃ z ∈ (![crossingAtWall b, twoAtWall b b, twoAtWall b b] m),
          z.1 ∈ standardHalfBall := by
        fin_cases m
        · exact exists_oriented_point b ⟨y, Or.inl hy, hyB⟩
        · obtain ⟨z, hz, hzB⟩ := exists_oriented_point b ⟨x, hx, hB⟩
          exact ⟨z, Or.inl hz, hzB⟩
        · obtain ⟨z, hz, hzB⟩ := exists_oriented_point b ⟨x, hx, hB⟩
          exact ⟨z, Or.inl hz, hzB⟩
      exact ne_empty_of_hasPicture (hP m) hz hzB
    exact Or.inl (by simp [(h 0).symm, (h 1).symm, (h 2).symm])

/-- The empty web alone is no relator. -/
theorem single_empty_not_mem :
    Finsupp.single (∅ : FramedWeb (𝓡 2) (EuclideanSpace ℝ (Fin 2)) 2) (1 : ℚ) ∉
      interiorRelators 2 planeOr (Units.mk0 (2 : ℚ) (by norm_num)) := fun h => by
  rcases coeff_empty_interiorRelators planeOr _ h with h | h <;> norm_num at h

end Coefficient

/-- The braid of `σ` in the sink–source relation is positive: each of its crossings has the sign
of the crossing `crossing 1` of the first relation, not that of `crossing (-1)`. -/
theorem braid_positive {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    PositiveCrossings (braid σ) ∧ PositiveCrossings (crossing 1) ∧
      ¬ PositiveCrossings (crossing (-1)) :=
  ⟨positiveCrossings_braid σ, positiveCrossings_crossing⟩

/-- The braid of `σ` has as many crossings as `σ` has inversions: it is minimal. -/
theorem braid_minimal {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (crossingPairs (braid σ)).ncard = Garside.Perm.invCount σ :=
  ncard_crossingPairs_braid σ

/-- The interior relations keep the end points with their states, so every degree on the edges. -/
theorem states_eq_of_mem_support {E H S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace S]
    [ChartedSpace H S] [IsManifold I ∞ S] (o : Manifold.Orientation I S) {n : ℕ} {R : Type*}
    [CommRing R] (p : Rˣ) {x : FramedWeb I S n →₀ R} (hx : x ∈ interiorRelators n o p)
    {W W' : FramedWeb I S n} (hW : W ∈ x.support) (hW' : W' ∈ x.support) :
    W.states = W'.states := by
  obtain ⟨W₀, h⟩ := interiorRelators_states_eq hx
  rw [h W hW, h W' hW']

/-- **A vertex absorbs a crossing.**  For `n = 2` write a vertex next to the wall in pairs of
strands, and then a positive crossing of each pair again in pairs of strands: the vertex comes back
with the factor `-q^(-3/2)`, the inverse of the value of a full positive twist (`twist_mem`). -/
theorem vertex_absorbs_crossing {R : Type} [CommRing R] [Nontrivial R] (v : Rˣ)
    {a : (Fin 2 → Fin 2) → R} {c : (Fin 2 → Fin 2) → (Fin 2 → Fin 2) → R}
    (ha : Finsupp.single sunkVertex 1 - ∑ s, Finsupp.single (sunkParallel s) (a s) ∈
      wallRelators 2 halfPlaneOrientation v)
    (hc : ∀ s, Finsupp.single (sunkCrossing s) 1 - ∑ t, Finsupp.single (sunkParallel t) (c s t) ∈
      wallRelators 2 halfPlaneOrientation v) (t : Fin 2 → Fin 2) :
    ∑ s, a s * c s t = -(((v ^ 6)⁻¹ : Rˣ) : R) * a t := by
  have hv : (v : R) ^ 4 * ((v⁻¹ : Rˣ) : R) ^ 4 = 1 := by rw [← mul_pow, Units.mul_inv, one_pow]
  simp only [vertex_expansion v ha, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, crossing_expansion v one_ne_zero (hc _),
    crossing_expansion v zero_ne_one (hc _)]
  by_cases h : t = ![1, 0]
  · subst h
    simp
    linear_combination ((v⁻¹ : Rˣ) : R) ^ 3 * hv
  · simp [h]
    split_ifs <;> ring

/-- **A source and a sink joined by two arcs are a circle.**  For `n = 2` write both vertices in
pairs of strands that end on the wall, the source below the sink; the lower strand of the source is
joined to the higher one of the sink.  The arcs have values, and the sum is that of a trivial
circle, `-(q + q⁻¹)` (`unknot_mem_two` at `p = v²`). -/
theorem joined_vertices_eq_unknot {R : Type} [CommRing R] [Nontrivial R] (v : Rˣ)
    {a : (Fin 2 → Fin 2) → R} {d : Fin 2 → Fin 2 → R}
    (ha : Finsupp.single sunkVertex 1 - ∑ s, Finsupp.single (sunkParallel s) (a s) ∈
      wallRelators 2 halfPlaneOrientation v)
    (hd : ∀ i j, Finsupp.single (capWeb i j) 1 - Finsupp.single ∅ (d i j) ∈
      wallRelators 2 halfPlaneOrientation v) :
    ∑ s, ∑ t, a s * a t * (d (s 1) (t 0) * d (s 0) (t 1)) =
      -((v : R) ^ 4 + ((v⁻¹ : Rˣ) : R) ^ 4) := by
  obtain ⟨h₀, h₁, -⟩ := arcConstant_values R v
  have hv : ∀ k : ℕ, ((v : R) * ((v⁻¹ : Rˣ) : R)) ^ k = 1 := fun k => by rw [v.mul_inv, one_pow]
  have hsum : ∀ F : (Fin 2 → Fin 2) → R, ∑ s, F s =
      F ![0, 0] + F ![0, 1] + F ![1, 0] + F ![1, 1] := fun F => by
    rw [← (finTwoArrowEquiv (Fin 2)).symm.sum_comp, Fintype.sum_prod_type]
    simp [Fin.sum_univ_two, add_assoc]
  simp [hsum, vertex_expansion v ha, cap_expansion v (hd _ _), h₀, h₁]
  linear_combination -(v : R) ^ 4 * hv 2 - ((v⁻¹ : Rˣ) : R) ^ 4 * hv 6

/-- The constants fit the value `(-1)^(n-1) [n]` of a trivial circle, at `p = v²`: an arc turning
back in front of the wall, closed by a trivial arc at the wall, is a circle. -/
theorem sum_arcConstant_eq_unknot (n : ℕ) (R : Type) [CommRing R] (v : Rˣ) :
    ∑ k : Fin n, (((arcConstant n v (Fin.rev k))⁻¹ * arcConstant n v k : Rˣ) : R) =
      (-1) ^ (n - 1) *
        ∑ k ∈ Finset.range n, ((((v ^ 2) ^ n) ^ ((n : ℤ) - 1 - 2 * k) : Rˣ) : R) := by
  rw [Finset.mul_sum, Finset.sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h₁ : n - 1 - ((Fin.rev k : Fin n) : ℕ) = k := by rw [Fin.val_rev]; omega
  have h₂ : ((n : ℤ) - 1 - 2 * k) = -(k : ℤ) + (n - 1 - (k : ℕ) : ℕ) := by omega
  have h₃ : ((-1 : Rˣ) ^ (k : ℕ))⁻¹ * (-1) ^ (n - 1 - (k : ℕ)) = (-1) ^ (n - 1) := by
    rw [inv_mul_eq_iff_eq_mul, ← pow_add, ← Nat.add_sub_of_le (show (k : ℕ) ≤ n - 1 by omega)]
    simp [pow_add, ← mul_assoc, ← mul_pow]
  rw [arcConstant, arcConstant, h₁, mul_inv_rev, mul_assoc, inv_mul_cancel_left, h₂, zpow_add,
    zpow_neg, zpow_natCast, zpow_natCast, neg_pow, neg_pow (v ^ (2 * n)) (n - 1 - k),
    mul_inv, mul_mul_mul_comm, h₃]
  simp [pow_mul]

/-- A sum over the permutations of three letters, by their number of inversions. -/
theorem sum_perm_three {M : Type*} [AddCommMonoid M] (F : Equiv.Perm (Fin 3) → ℕ → M) :
    ∑ σ, F σ (Garside.Perm.invCount σ) =
      F 1 0 + (F (Equiv.swap 0 1) 1 + F (Equiv.swap 1 2) 1) +
        (F (finRotate 3) 2 + F (finRotate 3).symm 2) + F (Equiv.swap 0 2) 3 := by
  rw [show (Finset.univ : Finset (Equiv.Perm (Fin 3))) = {1, Equiv.swap 0 1, Equiv.swap 1 2,
    finRotate 3, (finRotate 3).symm, Equiv.swap 0 2} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    show Garside.Perm.invCount (1 : Equiv.Perm (Fin 3)) = 0 by decide,
    show Garside.Perm.invCount (Equiv.swap (0 : Fin 3) 1) = 1 by decide,
    show Garside.Perm.invCount (Equiv.swap (1 : Fin 3) 2) = 1 by decide,
    show Garside.Perm.invCount (finRotate 3) = 2 by decide,
    show Garside.Perm.invCount (finRotate 3).symm = 2 by decide,
    show Garside.Perm.invCount (Equiv.swap (0 : Fin 3) 2) = 3 by decide]
  simp only [add_assoc]

section Three

variable {E H S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {R : Type*} [CommRing R]

/-- Next to the wall, `W₀` is a vertex with three edges and `W σ` is three strands that end on the
wall with the states `σ(1), σ(2), σ(3)` from the top; elsewhere all seven webs agree. -/
def IsVertexMove (o : Manifold.Orientation I S) (b : Bool) (W₀ : FramedWeb I S 3)
    (W : Equiv.Perm (Fin 3) → FramedWeb I S 3) : Prop :=
  IsWallMove o (fun i : Option (Equiv.Perm (Fin 3)) => i.elim W₀ W)
    (fun i => i.elim (vertexNearWall 3 b) fun _ => wallStrands 3 b)
    (fun i => i.elim {(halfPoint 1 0, 0)} fun _ => ∅)
    fun i => i.elim (fun _ => ∅) fun σ => wallStates fun k => σ (Fin.rev k)

/-- For `n = 3` a vertex next to the wall is, over every surface,
`v⁻²¹ P(123) - v⁻¹⁵ (P(213) + P(132)) + v⁻⁹ (P(231) + P(312)) - v⁻³ P(321)`, `P(σ)` three strands
that end on the wall with the states `σ(1), σ(2), σ(3)` from the top. -/
theorem vertex_mem_three (v : Rˣ) {b : Bool} {W₀ : FramedWeb I S 3}
    {W : Equiv.Perm (Fin 3) → FramedWeb I S 3} (hW : IsVertexMove o b W₀ W) :
    Finsupp.single W₀ 1 - (Finsupp.single (W 1) (((v⁻¹ : Rˣ) : R) ^ 21) +
        (Finsupp.single (W (Equiv.swap 0 1)) (-((v⁻¹ : Rˣ) : R) ^ 15) +
          Finsupp.single (W (Equiv.swap 1 2)) (-((v⁻¹ : Rˣ) : R) ^ 15)) +
        (Finsupp.single (W (finRotate 3)) (((v⁻¹ : Rˣ) : R) ^ 9) +
          Finsupp.single (W (finRotate 3).symm) (((v⁻¹ : Rˣ) : R) ^ 9)) +
        Finsupp.single (W (Equiv.swap 0 2)) (-((v⁻¹ : Rˣ) : R) ^ 3)) ∈ wallRelators 3 o v := by
  have c : ∀ k l : ℕ, 6 * k + l = 21 → (((v ^ 21)⁻¹ : Rˣ) : R) * (-((v ^ 6 : Rˣ) : R)) ^ k =
      (-1) ^ k * ((v⁻¹ : Rˣ) : R) ^ l := fun k l h => by
    have hk : (v : R) ^ (6 * k) * ((v⁻¹ : Rˣ) : R) ^ (6 * k) = 1 := by
      rw [← mul_pow, v.mul_inv, one_pow]
    rw [← inv_pow, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, neg_pow, ← pow_mul, ← h]
    linear_combination (-1) ^ k * ((v⁻¹ : Rˣ) : R) ^ l * hk
  refine Or.inl (Or.inl (Or.inl ⟨b, W₀, W, hW, ?_⟩))
  rw [show Nat.choose 3 2 * (2 * 3 + 1) = 21 from rfl, show 2 * 3 = 6 from rfl,
    sum_perm_three fun σ k => Finsupp.single (W σ)
      ((((v ^ 21)⁻¹ : Rˣ) : R) * (-((v ^ 6 : Rˣ) : R)) ^ k),
    c 0 21 rfl, c 1 15 rfl, c 2 9 rfl, c 3 3 rfl]
  norm_num

/-- For `n = 3` a crossing next to the wall, the strand with the higher end over, is over every
surface `v⁴ P(i, i)` for two equal states `i`, and for `i` below and `j` above `v⁻² P(j, i)` if
`i < j` and `v⁻² P(j, i) + (v⁴ - v⁻⁸) P(i, j)` if `j < i`. -/
theorem crossingAtWall_mem_three (v : Rˣ) {b : Bool} {i j : Fin 3} {W : Fin 3 → FramedWeb I S 3}
    (hW : IsWallMove o W ![crossingAtWall b, twoAtWall b b, twoAtWall b b] (fun _ => ∅)
      ![wallStates ![i, j], wallStates ![i, j], wallStates ![j, i]]) :
    (i = j → Finsupp.single (W 0) 1 - Finsupp.single (W 2) ((v : R) ^ 4) ∈ wallRelators 3 o v) ∧
      (i < j → Finsupp.single (W 0) 1 - Finsupp.single (W 2) (((v⁻¹ : Rˣ) : R) ^ 2) ∈
        wallRelators 3 o v) ∧
      (j < i → Finsupp.single (W 0) 1 -
        Finsupp.single (W 1) ((v : R) ^ 4 - ((v⁻¹ : Rˣ) : R) ^ 8) -
          Finsupp.single (W 2) (((v⁻¹ : Rˣ) : R) ^ 2) ∈ wallRelators 3 o v) := by
  have h : _ ∈ wallRelators (R := R) 3 o v := Or.inr ⟨b, i, j, W, hW, rfl⟩
  have hv : ((v⁻¹ : Rˣ) : R) ^ 2 * (v : R) ^ 2 = 1 := by rw [← mul_pow, v.inv_mul, one_pow]
  have h₁ : ((v⁻¹ : Rˣ) : R) ^ 2 * (v : R) ^ (2 * 3) = v ^ 4 := by
    linear_combination (v : R) ^ 4 * hv
  simp only [← inv_pow, Units.val_mul, Units.val_pow_eq_pow_val, mul_sub, h₁, ← pow_add] at h
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
  · simpa only [e, lt_irrefl, if_false, Finsupp.single_zero, sub_zero, if_true] using h
  · simpa only [e.not_gt, e.ne, if_false, Finsupp.single_zero, sub_zero] using h
  · simpa only [e, e.ne', if_false, if_true] using h

variable [FiniteDimensional ℝ E]

/-- For `n = 3` a crossing gives `p X₊ - p⁻¹ X₋ - (p³ - p⁻³) ‖`, over every surface. -/
theorem crossing_mem_three (p : Rˣ) {W : Fin 3 → FramedWeb I S 3}
    (hW : IsBallMove o W ![crossing 1, crossing (-1), parallel] fun _ => ∅) :
    Finsupp.single (W 0) (p : R) - Finsupp.single (W 1) ((p⁻¹ : Rˣ) : R) -
        Finsupp.single (W 2) ((p : R) ^ 3 - ((p⁻¹ : Rˣ) : R) ^ 3) ∈ interiorRelators 3 o p := by
  refine Or.inl (Or.inl (Or.inl ⟨W, hW, ?_⟩))
  rw [← inv_pow, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]

/-- For `n = 3` a sink next to a source is, over every surface,
`-p⁹ B(123) + p⁷ (B(213) + B(132)) - p⁵ (B(231) + B(312)) + p³ B(321)`, `B(σ)` the positive braid of
the permutation `σ`. -/
theorem sinkSource_mem_three (p : Rˣ) {W₀ : FramedWeb I S 3}
    {W : Equiv.Perm (Fin 3) → FramedWeb I S 3}
    (hW : IsBallMove o (fun i : Option (Equiv.Perm (Fin 3)) => i.elim W₀ W)
      (fun i => i.elim (sinkSource 3) braid) fun i => i.elim sinkSourceVertices fun _ => ∅) :
    Finsupp.single W₀ 1 - (Finsupp.single (W 1) (-(p : R) ^ 9) +
        (Finsupp.single (W (Equiv.swap 0 1)) ((p : R) ^ 7) +
          Finsupp.single (W (Equiv.swap 1 2)) ((p : R) ^ 7)) +
        (Finsupp.single (W (finRotate 3)) (-(p : R) ^ 5) +
          Finsupp.single (W (finRotate 3).symm) (-(p : R) ^ 5)) +
        Finsupp.single (W (Equiv.swap 0 2)) ((p : R) ^ 3)) ∈ interiorRelators 3 o p := by
  have c : ∀ k l : ℕ, 2 * k + l = 9 → (-((p ^ 3 : Rˣ) : R)) ^ 3 *
      (-((p ^ (-2 : ℤ) : Rˣ) : R)) ^ k = (-1) ^ (k + 1) * (p : R) ^ l := fun k l h => by
    have hk : (p : R) ^ (2 * k) * ((p⁻¹ : Rˣ) : R) ^ (2 * k) = 1 := by
      rw [← mul_pow, p.mul_inv, one_pow]
    rw [zpow_neg, ← inv_zpow, zpow_ofNat, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
      neg_pow (_ ^ 3), neg_pow (_ ^ 2), ← pow_mul, ← pow_mul, show 3 * 3 = l + 2 * k by omega]
    linear_combination (-1) ^ (k + 1) * (p : R) ^ l * hk
  refine Or.inr ⟨W₀, W, hW, ?_⟩
  rw [show (1 - ((3 : ℕ) : ℤ)) = -2 by norm_num, show Nat.choose 3 2 = 3 from rfl,
    sum_perm_three fun σ k => Finsupp.single (W σ)
      ((-((p ^ 3 : Rˣ) : R)) ^ 3 * (-((p ^ (-2 : ℤ) : Rˣ) : R)) ^ k),
    c 0 9 rfl, c 1 7 rfl, c 2 5 rfl, c 3 3 rfl]
  norm_num

end Three

end Skein.SLnRelationsSanity

end
