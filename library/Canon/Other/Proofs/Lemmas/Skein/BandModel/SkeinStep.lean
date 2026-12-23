import Canon.Other.Proofs.Lemmas.Skein.BandModel.CrossingResolution
import Canon.Other.Proofs.Lemmas.Skein.BandModel.SmoothingDiagram
import Canon.Other.Proofs.Lemmas.Skein.BandModel.Rules

/-!
# The skein relation of a band graph

The skein of a diagram with two crossing chords, one next below the other, is the sum of the skeins
of its two smoothings, times units: the Kauffman relation at the crossing, whose coefficients are
`A` and `A⁻¹` if the chords cross positively. So the diagrams of every band graph obey the rules of
the chord calculus.

## Main statements

* `Canon.Skein.BandModel.IsBandGraph.exists_diagramSkein_crossing`: the relation at a crossing.
* `Canon.Skein.BandModel.IsBandGraph.exists_diagramSkein_skein`: both orders of two crossing chords.
* `Canon.Skein.BandModel.IsBandGraph.exists_rules`: the rules of a band graph.
-/

noncomputable section

open Set Canon.ChordCalculus
open scoped ContDiff Manifold

namespace Canon.Skein.BandModel

open BandData

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  {o : ManifoldOrientation I F} (R : Type*) [CommRing R] (A : Rˣ) {G : BandData F}
  {pre post : List (Port (Fin G.numEdges) × Port (Fin G.numEdges))}
  {a b c d : Port (Fin G.numEdges)}

omit [IsManifold I ∞ F] [T2Space F] [FiniteDimensional ℝ E] [TopologicalSpace F] in
/-- A chord has the same points in either direction. -/
lemma image_chordCurve_comm (Λ : Layout (Fin G.numEdges)) (p q : Port (Fin G.numEdges)) :
    G.chordCurve Λ q p '' Icc 0 1 = G.chordCurve Λ p q '' Icc 0 1 := by
  have h : ∀ τ, G.chordCurve Λ q p τ = G.chordCurve Λ p q (1 - τ) := fun τ => by
    simp only [BandData.chordCurve]
    have h := pieceTime_reverse (-Λ.radius p) (1 + Λ.radius q) 1 (Λ.radius p) (Λ.radius q) τ
    rw [show (1 : ℝ) - (1 + Λ.radius q) = -Λ.radius q by ring, sub_neg_eq_add] at h
    rw [h, chordPath_reverse]
  rw [show G.chordCurve Λ q p = G.chordCurve Λ p q ∘ fun τ => 1 - τ from funext h, image_comp]
  simp

/-- Turning two neighbouring chords round does not change the skein. -/
lemma diagramSkein_flip_both (hG : IsBandGraph o G)
    (hl : IsState G.sideDisc (pre ++ (a, b) :: (c, d) :: post)) :
    diagramSkein o R A G (pre ++ (b, a) :: (d, c) :: post) =
      diagramSkein o R A G (pre ++ (a, b) :: (c, d) :: post) := by
  have hl' : IsState G.sideDisc (pre ++ (a, b) :: (d, c) :: post) := by
    refine hl.of_ends_perm (ends_middle_perm (((List.Perm.swap d c []).cons b).cons a))
      fun e he => ?_
    simp only [List.mem_append, List.mem_cons] at he
    rcases he with he | rfl | rfl | he
    · exact hl.disc_eq e (by simp [he])
    · exact hl.disc_eq _ (by simp)
    · exact (hl.disc_eq (c, d) (by simp)).symm
    · exact hl.disc_eq e (by simp [he])
  refine (diagramSkein_flip o R A hG pre a b _ hl').trans ?_
  simpa using diagramSkein_flip o R A hG (pre ++ [(a, b)]) c d post (by simpa using hl)

/-- A vertically framed link over the other chords, the strands, the two crossing chords outside
their square and the arcs of the first smoothing inside it has the skein of that smoothing. -/
theorem IsBandGraph.diagramSkein_eq_mk_of_image_flip (hG : IsBandGraph o G)
    (hl : IsState G.sideDisc (pre ++ (a, c) :: (b, d) :: post))
    (hx : Cross G.sidePos (a, c) (b, d)) {B : CrossingBox}
    (hB : B.IsValid (G.foot (G.turnLayout (pre ++ (a, c) :: (b, d) :: post)) a)
      (G.foot (G.turnLayout (pre ++ (a, c) :: (b, d) :: post)) c)
      (G.foot (G.turnLayout (pre ++ (a, c) :: (b, d) :: post)) b)
      (G.foot (G.turnLayout (pre ++ (a, c) :: (b, d) :: post)) d))
    {L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)} (hLv : L.IsVerticallyFramed)
    (hL : let l := pre ++ (a, c) :: (b, d) :: post
      let Λ := G.turnLayout l
      let η := G.flatHeight l [a, c, b, d] ((G.rankLayout l).level b)
      let over := fun x => (G.disc (G.sideSquare (side a)) x, heightPoint (η B.flat b x))
      let rest := Bundle.TotalSpace.proj ''
        ((⋃ p ∈ ends l, G.strandPoint I Λ l p.1 '' Icc 0 1) ∪
          ⋃ p ∈ ends (pre ++ post),
            G.routedPoint I Λ (G.heightRouting Λ l (η B.flat)) p '' Icc 0 1)
      let traces := G.chordCurve Λ a c '' Icc 0 1 ∪ G.chordCurve Λ b d '' Icc 0 1
      L.image = rest ∪ over '' (traces \ B.square ∪ B.arcs smoothingModelA)) :
    diagramSkein o R A G (pre ++ (a, d) :: (c, b) :: post) = SkeinAlgebra.mk o R A L := by
  dsimp only at hL
  obtain ⟨hm, hr⟩ := rankLayout_flip_lower (G := G) pre post (a, c) b d
  have hΛ : G.turnLayout (pre ++ (a, c) :: (d, b) :: post) =
      G.turnLayout (pre ++ (a, c) :: (b, d) :: post) := by
    simp only [turnLayout, hm, hr]
  have hperm : (ends (pre ++ (a, c) :: (b, d) :: post)).Perm
      (ends (pre ++ (a, c) :: (d, b) :: post)) :=
    ends_middle_perm (((List.Perm.swap d b []).cons c).cons a)
  have hl' : IsState G.sideDisc (pre ++ (a, c) :: (d, b) :: post) := by
    refine hl.of_ends_perm hperm fun e he => ?_
    simp only [List.mem_append, List.mem_cons] at he
    rcases he with he | rfl | rfl | he
    · exact hl.disc_eq e (by simp [he])
    · exact hl.disc_eq _ (by simp)
    · exact (hl.disc_eq (b, d) (by simp)).symm
    · exact hl.disc_eq e (by simp [he])
  refine hG.diagramSkein_eq_mk_of_image R A (B := B.flip) hl' ((cross_flip_right _ _ _ _).2 hx)
    (by rw [hΛ]; exact hB.flip) hLv ?_
  dsimp only
  have hlev : (G.rankLayout (pre ++ (a, c) :: (b, d) :: post)).level b =
      (G.rankLayout (pre ++ (a, c) :: (b, d) :: post)).level d :=
    G.rankLayout_level_eq hl (e := (b, d)) (by simp)
  have hη : G.flatHeight (pre ++ (a, c) :: (d, b) :: post) [a, c, d, b]
      ((G.rankLayout (pre ++ (a, c) :: (d, b) :: post)).level d) B.flip.flat =
      G.flatHeight (pre ++ (a, c) :: (b, d) :: post) [a, c, b, d]
        ((G.rankLayout (pre ++ (a, c) :: (b, d) :: post)).level b) B.flat := by
    funext p x
    have hmem : p ∈ [a, c, d, b] ↔ p ∈ [a, c, b, d] := by simp; tauto
    simp only [flatHeight, hr, hlev, hmem, CrossingBox.flip]
  have hηd : ∀ x, G.flatHeight (pre ++ (a, c) :: (b, d) :: post) [a, c, b, d]
        ((G.rankLayout (pre ++ (a, c) :: (b, d) :: post)).level b) B.flat d x =
      G.flatHeight (pre ++ (a, c) :: (b, d) :: post) [a, c, b, d]
        ((G.rankLayout (pre ++ (a, c) :: (b, d) :: post)).level b) B.flat b x := fun x => by
    simp [flatHeight]
  rw [hL, hΛ, hη, CrossingBox.square_flip, CrossingBox.arcs_flip, image_chordCurve_comm _ b d]
  have hstrand : G.strandPoint I (G.turnLayout (pre ++ (a, c) :: (b, d) :: post))
      (pre ++ (a, c) :: (d, b) :: post) =
      G.strandPoint I (G.turnLayout (pre ++ (a, c) :: (b, d) :: post))
        (pre ++ (a, c) :: (b, d) :: post) := by
    funext r τ
    simp only [strandPoint, strandCurve, speed, hm]
  simp only [heightRouting, hm, hstrand, hperm.mem_iff, hηd]

/-- The two smoothings of a crossing resolve the skein of its diagram, with the coefficients `A`
and `A⁻¹` if the upper chord crosses the lower one positively. -/
theorem IsBandGraph.exists_diagramSkein_crossing (hE : Module.finrank ℝ E = 2)
    (hG : IsBandGraph o G) (hl : IsState G.sideDisc (pre ++ (a, c) :: (b, d) :: post))
    (hx : Cross G.sidePos (a, c) (b, d)) :
    ∃ U V : Rˣ, diagramSkein o R A G (pre ++ (a, c) :: (b, d) :: post) =
        (U : R) • diagramSkein o R A G (pre ++ (a, d) :: (c, b) :: post) +
          (V : R) • diagramSkein o R A G (pre ++ (a, b) :: (c, d) :: post) ∧
      (0 < area (G.foot (G.turnLayout (pre ++ (a, c) :: (b, d) :: post)) c -
            G.foot (G.turnLayout (pre ++ (a, c) :: (b, d) :: post)) a)
          (G.foot (G.turnLayout (pre ++ (a, c) :: (b, d) :: post)) d -
            G.foot (G.turnLayout (pre ++ (a, c) :: (b, d) :: post)) b) →
        U = A ∧ V = A⁻¹) := by
  obtain ⟨B, hB, LA, LB, U, V, hsum, hA, hBv, himgA, himgB, hsign⟩ :=
    hG.exists_crossing_resolution R A hE hl hx
  refine ⟨U, V, ?_, hsign⟩
  rw [hG.diagramSkein_eq_mk_of_image_flip R A hl hx hB hA himgA,
    hG.diagramSkein_eq_mk_of_image R A hl hx hB hBv himgB]
  exact hsum

/-- Of two neighbouring chords that cross, each order resolves into the two smoothings. -/
theorem IsBandGraph.exists_diagramSkein_skein (hE : Module.finrank ℝ E = 2) (hG : IsBandGraph o G)
    (hl : IsState G.sideDisc (pre ++ (a, c) :: (b, d) :: post))
    (hx : Cross G.sidePos (a, c) (b, d)) : ∃ u v u' v' : Rˣ,
    diagramSkein o R A G (pre ++ (a, c) :: (b, d) :: post) =
        (u : R) • diagramSkein o R A G (pre ++ (a, b) :: (c, d) :: post) +
        (v : R) • diagramSkein o R A G (pre ++ (a, d) :: (c, b) :: post) ∧
      diagramSkein o R A G (pre ++ (b, d) :: (a, c) :: post) =
        (u' : R) • diagramSkein o R A G (pre ++ (a, b) :: (c, d) :: post) +
        (v' : R) • diagramSkein o R A G (pre ++ (a, d) :: (c, b) :: post) := by
  obtain ⟨hlB, -, hnd, -⟩ := smoothing_setup hl hx
  have hac := hl.disc_eq (a, c) (by simp)
  have hbd := hl.disc_eq (b, d) (by simp)
  have hnd' := hnd.map (key_injective (pos := G.sidePos) hG.sidePos_injective)
  have hswap := hl.perm ((List.Perm.swap (b, d) (a, c) post).append_left pre)
  have hx' : Cross G.sidePos (b, d) (a, c) := (crosses_comm (by simpa using hnd')).1 hx
  have hlA : IsState G.sideDisc (pre ++ (a, d) :: (c, b) :: post) := by
    refine hl.of_ends_perm (ends_smoothB pre post a b c d) fun e he => ?_
    have hab := disc_eq_of_cross (fun s t h => G.sideDisc_mono h) hac hbd hx
    simp only [List.mem_append, List.mem_cons] at he
    rcases he with he | rfl | rfl | he
    · exact hl.disc_eq e (by simp [he])
    · exact hab.trans hbd
    · exact hac.symm.trans hab
    · exact hl.disc_eq e (by simp [he])
  obtain ⟨U, V, hup, -⟩ := hG.exists_diagramSkein_crossing R A hE hl hx
  obtain ⟨U', V', hlow, -⟩ := hG.exists_diagramSkein_crossing R A hE hswap hx'
  refine ⟨V, U, V', U', hup.trans (add_comm _ _), ?_⟩
  rw [hlow, diagramSkein_flip_both R A hG hlB, ← diagramSkein_swap o R A hG hlA
    (not_crosses_smooth ((crosses_swap_right _ _).2 hx) (by simp_all [List.nodup_cons, eq_comm])),
    diagramSkein_flip_both R A hG (hlA.perm ((List.Perm.swap (c, b) (a, d) post).append_left pre)),
    add_comm]

/-- The skeins of the diagrams of a band graph obey the rules of the chord calculus. -/
theorem IsBandGraph.exists_rules (hE : Module.finrank ℝ E = 2) (hG : IsBandGraph o G) :
    ∃ C : Rules (Fin G.numEdges) R (SkeinAlgebra o R A),
      C.pos = G.sidePos ∧ C.disc = G.sideDisc ∧ C.val = diagramSkein o R A G :=
  ⟨hG.rules o R A hE fun _ _ _ _ _ _ hl hx => hG.exists_diagramSkein_skein R A hE hl hx,
    rfl, rfl, rfl⟩

end Canon.Skein.BandModel

end
