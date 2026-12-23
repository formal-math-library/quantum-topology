import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.PieceLift
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.PuncturePolar
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.Replace
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.Components

/-!
# Moving the ends of the arcs at a puncture

The first pieces of the arcs that end at a puncture, read in a puncture chart, are moved by a
family of paths of the plane. When these stay apart from the rest of a diagram without crossings
and from one another, the diagrams so obtained form a smooth family of diagrams without crossings.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

namespace CurveDiagram

variable (D : CurveDiagram S)

/-- The ends of arcs at a given point. -/
abbrev EndsAt (x : S.carrier) : Type := {e : D.ends // D.endPoint e = x}

/-- An arc read inwards from one of its ends. -/
def endCurve (e : D.ends) (u : ℝ) : S.carrier :=
  D.curve e.1.1 (orient (!e.1.2) u)

variable (Q : PunctureChart S)

/-- An arc read inwards from an end at the puncture, in the chart. -/
def endPath (e : D.EndsAt (Q.toFun 0)) (u : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  Q.coords (D.endCurve e.1 u)

/-- Pieces at the ends at the puncture which hold all points of the diagram near it. -/
structure HasEndPieces (R : ℝ) (ℓ : D.EndsAt (Q.toFun 0) → ℝ) : Prop where
  pos : ∀ e, 0 < ℓ e
  lt_half : ∀ e, ℓ e < 1 / 2
  mem_range : ∀ e, ∀ u ∈ Icc 0 (ℓ e), D.endCurve e.1 u ∈ range Q.toFun
  exists_piece : ∀ i, ∀ t ∈ paramDomain (D.isArc i),
    D.curve i t ∈ Q.toFun '' Metric.ball 0 R →
      ∃ e : D.EndsAt (Q.toFun 0), e.1.1.1 = i ∧ ∃ u ∈ Ico 0 (ℓ e), t = orient (!e.1.1.2) u

/-- Paths of the plane by which the pieces at the puncture may be moved. -/
structure IsEndMove (R : ℝ) (ℓ : D.EndsAt (Q.toFun 0) → ℝ)
    (z : D.EndsAt (Q.toFun 0) → ℝ → ℝ → EuclideanSpace ℝ (Fin 2)) : Prop where
  contDiffOn : ∀ e, ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => z e q.1 q.2) (univ ×ˢ Icc 0 (ℓ e))
  at_zero : ∀ e, EqOn (z e 0) (D.endPath Q e) (Icc 0 (ℓ e))
  start : ∀ e s, z e s 0 = 0
  agrees : ∀ e, ∃ δ > 0, ∀ s, EqOn (z e s) (D.endPath Q e) (Icc 0 (ℓ e) ∩ Ioi (ℓ e - δ))
  mem_ball : ∀ e s, ∀ u ∈ Icc 0 (ℓ e), ‖z e s u‖ < R ∨ z e s u = D.endPath Q e u
  deriv_ne_zero : ∀ e s, ∀ u ∈ Icc 0 (ℓ e), derivWithin (z e s) (Icc 0 (ℓ e)) u ≠ 0
  injective : ∀ e e' s, ∀ u ∈ Icc 0 (ℓ e), ∀ u' ∈ Icc 0 (ℓ e'), z e s u = z e' s u' →
    u = 0 ∧ u' = 0 ∨ e = e' ∧ u = u'
  end_direction : ∀ e e', e ≠ e' → ∀ s, ∀ r : ℝ, 0 < r →
    derivWithin (z e s) (Icc 0 (ℓ e)) 0 ≠ r • derivWithin (z e' s) (Icc 0 (ℓ e')) 0

variable (ℓ : D.EndsAt (Q.toFun 0) → ℝ)
  (z : D.EndsAt (Q.toFun 0) → ℝ → ℝ → EuclideanSpace ℝ (Fin 2))

open Classical in
/-- The new path on the piece at one side of a curve. -/
def movedPiece (i : Fin D.numCurves) (b : Bool) (s t : ℝ) : S.carrier :=
  if h : ∃ e : D.EndsAt (Q.toFun 0), e.1.1 = (i, b) then
    Q.toFun (z h.choose s (orient (!b) t))
  else D.curve i t

open Classical in
/-- The length of the piece at one side of a curve. -/
def pieceLength (i : Fin D.numCurves) (b : Bool) : ℝ :=
  if h : ∃ e : D.EndsAt (Q.toFun 0), e.1.1 = (i, b) then ℓ h.choose else 1 / 4

/-- The curves with the pieces at the puncture moved. -/
def movedCurve (i : Fin D.numCurves) (s : ℝ) : ℝ → S.carrier :=
  replacePiece (D.isArc i) (1 - D.pieceLength Q ℓ i true) (5 / 4)
    (replacePiece (D.isArc i) (-(1 / 4)) (D.pieceLength Q ℓ i false) (D.curve i)
      (D.movedPiece Q z i false s))
    (D.movedPiece Q z i true s)

variable {D Q ℓ z} {R : ℝ}

lemma endsAt_isArc (e : D.EndsAt (Q.toFun 0)) : D.isArc e.1.1.1 = true :=
  isArc_of_mem_ends e.1

lemma endsAt_ext {e e' : D.EndsAt (Q.toFun 0)} (h : e.1.1 = e'.1.1) : e = e' :=
  Subtype.ext (Subtype.ext h)

lemma endCurve_zero (e : D.EndsAt (Q.toFun 0)) : D.endCurve e.1 0 = Q.toFun 0 := by
  simpa [endCurve, orient_zero, endPoint] using e.2

lemma orient_mem_paramDomain (e : D.EndsAt (Q.toFun 0)) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    orient (!e.1.1.2) u ∈ paramDomain (D.isArc e.1.1.1) := by
  rw [endsAt_isArc e]
  exact orient_mem_Icc _ hu

lemma movedPiece_eq (e : D.EndsAt (Q.toFun 0)) (s t : ℝ) :
    D.movedPiece Q z e.1.1.1 e.1.1.2 s t = Q.toFun (z e s (orient (!e.1.1.2) t)) := by
  have h : ∃ e' : D.EndsAt (Q.toFun 0), e'.1.1 = (e.1.1.1, e.1.1.2) := ⟨e, rfl⟩
  rw [movedPiece, dif_pos h, endsAt_ext (e' := e) h.choose_spec]

lemma pieceLength_eq (e : D.EndsAt (Q.toFun 0)) :
    D.pieceLength Q ℓ e.1.1.1 e.1.1.2 = ℓ e := by
  have h : ∃ e' : D.EndsAt (Q.toFun 0), e'.1.1 = (e.1.1.1, e.1.1.2) := ⟨e, rfl⟩
  rw [pieceLength, dif_pos h, endsAt_ext (e' := e) h.choose_spec]

variable (P : D.HasEndPieces Q R ℓ) (M : D.IsEndMove Q R ℓ z)

include P

lemma pieceLength_mem (i : Fin D.numCurves) (b : Bool) :
    D.pieceLength Q ℓ i b ∈ Ioo (0 : ℝ) (1 / 2) := by
  unfold pieceLength
  split_ifs with h
  · exact ⟨P.pos _, P.lt_half _⟩
  · norm_num

include M

/-- Near an end of an interval of replacement the new path is the old one. -/
lemma movedPiece_agrees (i : Fin D.numCurves) (b : Bool) :
    ∃ δ > 0, δ ≤ 1 / 4 ∧ ∀ s, ∀ t ∈ paramDomain (D.isArc i),
      orient (!b) t ∈ Ioo (D.pieceLength Q ℓ i b - δ) (D.pieceLength Q ℓ i b) →
        D.movedPiece Q z i b s t = D.curve i t := by
  by_cases h : ∃ e : D.EndsAt (Q.toFun 0), e.1.1 = (i, b)
  · obtain ⟨e, he⟩ := h
    obtain ⟨rfl, rfl⟩ : e.1.1.1 = i ∧ e.1.1.2 = b := ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
    obtain ⟨δ, hδ, hag⟩ := M.agrees e
    refine ⟨min δ (min (ℓ e) (1 / 4)), lt_min hδ (lt_min (P.pos e) (by norm_num)),
      (min_le_right _ _).trans (min_le_right _ _), fun s t ht hu => ?_⟩
    rw [pieceLength_eq] at hu
    have h0 : 0 ≤ orient (!e.1.1.2) t := by
      linarith [hu.1, (min_le_right δ _).trans (min_le_left (ℓ e) (1 / 4))]
    rw [movedPiece_eq, hag s ⟨⟨h0, hu.2.le⟩, show ℓ e - δ < _ by
      linarith [hu.1, min_le_left δ (min (ℓ e) (1 / 4))]⟩]
    have hr := P.mem_range e _ ⟨h0, hu.2.le⟩
    rw [endPath, endCurve, orient_orient]
    rw [endCurve, orient_orient] at hr
    exact Q.coords.left_inv hr
  · exact ⟨1 / 4, by norm_num, le_rfl, fun s t _ _ => by rw [movedPiece, dif_neg h]⟩

omit P M in
/-- A loop has no piece at the puncture. -/
lemma movedPiece_of_loop {i : Fin D.numCurves} (hi : D.isArc i = false) (b : Bool) (s : ℝ) :
    D.movedPiece Q z i b s = D.curve i := funext fun t => dif_neg fun ⟨e, he⟩ => by
  have := endsAt_isArc e
  rw [he, hi] at this
  exact Bool.false_ne_true this

/-- Near the two ends of the interval of the first side the new path is the old curve. -/
lemma agrees_left (i : Fin D.numCurves) : ∃ δ > 0, ∀ s,
    ∀ u ∈ paramDomain (D.isArc i) ∩ Ioo (-(1 / 4)) (D.pieceLength Q ℓ i false),
      u ∈ Ioo (-(1 / 4)) (-(1 / 4) + δ) ∪
        Ioo (D.pieceLength Q ℓ i false - δ) (D.pieceLength Q ℓ i false) →
      D.movedPiece Q z i false s u = D.curve i u := by
  obtain ⟨δ, hδ, hδ4, hag⟩ := movedPiece_agrees P M i false
  refine ⟨δ, hδ, fun s u hu hu' => ?_⟩
  rcases hi : D.isArc i with _ | _
  · rw [movedPiece_of_loop hi]
  · have h0 : 0 ≤ u := by
      have := hu.1
      rw [hi] at this
      exact this.1
    refine hag s u hu.1 ?_
    rcases hu' with h | h
    · linarith [h.2]
    · simpa using h

/-- Near the two ends of the interval of the second side the new path is the curve already
changed at the first side. -/
lemma agrees_right (i : Fin D.numCurves) : ∃ δ > 0, ∀ s,
    ∀ u ∈ paramDomain (D.isArc i) ∩ Ioo (1 - D.pieceLength Q ℓ i true) (5 / 4),
      u ∈ Ioo (1 - D.pieceLength Q ℓ i true) (1 - D.pieceLength Q ℓ i true + δ) ∪
        Ioo (5 / 4 - δ) (5 / 4) →
      D.movedPiece Q z i true s u = replacePiece (D.isArc i) (-(1 / 4))
        (D.pieceLength Q ℓ i false) (D.curve i) (D.movedPiece Q z i false s) u := by
  obtain ⟨δ, hδ, hδ4, hag⟩ := movedPiece_agrees P M i true
  have hl := pieceLength_mem P i false
  have hr := pieceLength_mem P i true
  refine ⟨δ, hδ, fun s u hu hu' => ?_⟩
  rcases hi : D.isArc i with _ | _
  · rw [movedPiece_of_loop hi, movedPiece_of_loop hi]
    rcases offPiece_or_exists false (-(1 / 4)) (D.pieceLength Q ℓ i false) u with h | ⟨k, hk, hm⟩
    · rw [replacePiece_of_offPiece h]
    · rw [replacePiece_of_mem (by linarith [hl.2]) hk hm]
      simpa using ((D.isTransverse.periodic hi).int_mul k u).symm
  · have h1 : u ≤ 1 := by
      have := hu.1
      rw [hi] at this
      exact this.2
    rw [replacePiece_of_offPiece fun k hk hm => by
      obtain rfl := hk rfl
      simp only [Int.cast_zero, add_zero] at hm
      linarith [hm.2, hu.2.1, hl.2, hr.2]]
    refine hag s u hu.1 ?_
    rcases hu' with h | h
    · simp only [Bool.not_true, orient_false]
      exact ⟨by linarith [h.2], by linarith [h.1]⟩
    · linarith [h.1]

/-- The moved curves form a smooth family. -/
lemma contMDiffOn_movedCurve (i : Fin D.numCurves) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞
      (fun p : ℝ × ℝ => D.movedCurve Q ℓ z i p.1 p.2) (univ ×ˢ paramDomain (D.isArc i)) := by
  have hl := pieceLength_mem P i false
  have hr := pieceLength_mem P i true
  obtain ⟨δ, hδ, hagl⟩ := agrees_left P M i
  obtain ⟨δ', hδ', hagr⟩ := agrees_right P M i
  have hc : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ (fun p : ℝ × ℝ => D.curve i p.2)
      (univ ×ˢ paramDomain (D.isArc i)) :=
    (D.isTransverse.contMDiffOn i).comp contMDiff_snd.contMDiffOn fun _ h => h.2
  have hq : ∀ (b : Bool) (a a' : ℝ), (∀ u ∈ paramDomain (D.isArc i) ∩ Ioo a a',
      D.isArc i = true → orient (!b) u ∈ Icc 0 (D.pieceLength Q ℓ i b)) →
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞
        (fun p : ℝ × ℝ => D.movedPiece Q z i b p.1 p.2)
        (univ ×ˢ (paramDomain (D.isArc i) ∩ Ioo a a')) := by
    intro b a a' hmem
    by_cases h : ∃ e : D.EndsAt (Q.toFun 0), e.1.1 = (i, b)
    · obtain ⟨e, he⟩ := h
      obtain ⟨rfl, rfl⟩ : e.1.1.1 = i ∧ e.1.1.2 = b :=
        ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
      simp only [movedPiece_eq]
      have h1 := (M.contDiffOn e).comp
        (contDiff_fst.prodMk ((contDiff_orient (!e.1.1.2)).comp contDiff_snd)).contDiffOn
        (s := univ ×ˢ (paramDomain (D.isArc e.1.1.1) ∩ Ioo a a')) fun p hp =>
          ⟨trivial, by
            have := hmem p.2 hp.2 (endsAt_isArc e)
            rwa [pieceLength_eq] at this⟩
      exact Q.coords.contMDiffOn_symm_comp₂ h1 fun _ _ => trivial
    · refine (hc.mono (prod_mono_right inter_subset_left)).congr fun p _ => ?_
      rw [movedPiece, dif_neg h]
  refine contMDiffOn_replacePiece (by linarith [hr.2]) hδ'
    (fun hi s => periodic_replacePiece (by linarith [hl.2]) hi (D.isTransverse.periodic hi))
    (contMDiffOn_replacePiece (by linarith [hl.2]) hδ (fun hi _ => D.isTransverse.periodic hi)
      hc (hq false _ _ fun u hu hi => ?_) hagl) (hq true _ _ fun u hu hi => ?_) hagr
  · have := hu.1
    rw [hi] at this
    simpa using And.intro this.1 hu.2.2.le
  · have := hu.1
    rw [hi] at this
    simp only [Bool.not_true, orient_false]
    exact ⟨by linarith [this.2], by linarith [hu.2.1]⟩

/-- At each parameter a moved curve is either the old one, outside all pieces at the puncture, or
one of the new paths. -/
lemma movedCurve_cases (i : Fin D.numCurves) (s : ℝ) {t : ℝ} (ht : t ∈ paramDomain (D.isArc i)) :
    ((∀ e : D.EndsAt (Q.toFun 0), e.1.1.1 = i → ℓ e ≤ orient (!e.1.1.2) t) ∧
      D.movedCurve Q ℓ z i s t = D.curve i t ∧
      curveVelocityWithin S (D.isArc i) (D.movedCurve Q ℓ z i s) t =
        curveVelocityWithin S (D.isArc i) (D.curve i) t) ∨
    ∃ e : D.EndsAt (Q.toFun 0), e.1.1.1 = i ∧ ∃ u ∈ Ico 0 (ℓ e), t = orient (!e.1.1.2) u ∧
      D.movedCurve Q ℓ z i s t = Q.toFun (z e s u) ∧
      Q.coords.differential (D.movedCurve Q ℓ z i s t)
          (curveVelocityWithin S (D.isArc i) (D.movedCurve Q ℓ z i s) t) =
        signOf (!e.1.1.2) • derivWithin (z e s) (Icc 0 (ℓ e)) u := by
  have hsmooth : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (D.movedCurve Q ℓ z i s) (paramDomain (D.isArc i)) :=
    (contMDiffOn_movedCurve P M i).comp (f := fun t : ℝ => (s, t))
      (contMDiff_const.prodMk contMDiff_id).contMDiffOn fun _ h => ⟨trivial, h⟩
  have hl := pieceLength_mem P i false
  have hr := pieceLength_mem P i true
  rcases hi : D.isArc i with _ | _
  · refine .inl ⟨fun e he => ?_, ?_⟩
    · have := endsAt_isArc e
      rw [he, hi] at this
      exact absurd this Bool.false_ne_true
    · have hself : ∀ a a' : ℝ, a' ≤ a + 1 →
          replacePiece false a a' (D.curve i) (D.curve i) = D.curve i := by
        intro a a' ha
        funext x
        rcases offPiece_or_exists false a a' x with h | ⟨k, hk, hm⟩
        · rw [replacePiece_of_offPiece h]
        · rw [replacePiece_of_mem ha hk hm]
          simpa using (D.isTransverse.periodic hi).int_mul k x
      have e : D.movedCurve Q ℓ z i s = D.curve i := by
        rw [movedCurve, movedPiece_of_loop hi, movedPiece_of_loop hi, hi,
          hself _ _ (by linarith [hl.2]), hself _ _ (by linarith [hr.2])]
      rw [e]
      exact ⟨rfl, rfl⟩
  rw [hi] at ht hsmooth
  set c₀ := replacePiece true (-(1 / 4)) (D.pieceLength Q ℓ i false) (D.curve i)
    (D.movedPiece Q z i false s)
  have hmoved : D.movedCurve Q ℓ z i s = replacePiece true (1 - D.pieceLength Q ℓ i true) (5 / 4)
      c₀ (D.movedPiece Q z i true s) := by rw [movedCurve, hi]
  have off0 : ∀ x, D.pieceLength Q ℓ i false ≤ x →
      OffPiece true (-(1 / 4)) (D.pieceLength Q ℓ i false) x := fun x hx k hk hm => by
    obtain rfl := hk rfl
    simp only [Int.cast_zero, add_zero] at hm
    linarith [hm.2]
  have off1 : ∀ x, D.pieceLength Q ℓ i true ≤ 1 - x →
      OffPiece true (1 - D.pieceLength Q ℓ i true) (5 / 4) x := fun x hx k hk hm => by
    obtain rfl := hk rfl
    simp only [Int.cast_zero, add_zero] at hm
    linarith [hm.1]
  -- on each side the moved curve is the new path
  have side : ∀ b, ∀ x ∈ Icc (0 : ℝ) 1, orient (!b) x < D.pieceLength Q ℓ i b →
      D.movedCurve Q ℓ z i s x = D.movedPiece Q z i b s x := by
    intro b x hx hlt
    rw [hmoved]
    cases b
    · simp only [Bool.not_false, orient_true] at hlt
      rw [replacePiece_of_offPiece (off1 x (by linarith [hl.2, hr.2]))]
      simpa [c₀] using replacePiece_of_mem (isArc := true) (c := D.curve i)
        (q := D.movedPiece Q z i false s) (by linarith [hl.2]) (k := 0) (fun _ => rfl)
        (t := x) (show x + ((0 : ℤ) : ℝ) ∈ Ioo (-(1 / 4 : ℝ)) _ by
          simpa using And.intro (show -(1 / 4 : ℝ) < x by linarith [hx.1]) hlt)
    · simp only [Bool.not_true, orient_false] at hlt
      simpa using replacePiece_of_mem (isArc := true) (c := c₀)
        (q := D.movedPiece Q z i true s) (by linarith [hr.2]) (k := 0) (fun _ => rfl)
        (t := x) (show x + ((0 : ℤ) : ℝ) ∈ Ioo (1 - D.pieceLength Q ℓ i true) (5 / 4) by
          simpa using And.intro (show 1 - D.pieceLength Q ℓ i true < x by linarith)
            (show x < 5 / 4 by linarith [hx.2]))
  have hside : ∀ b, orient (!b) t < D.pieceLength Q ℓ i b →
      {x | orient (!b) x < D.pieceLength Q ℓ i b} ∩ paramDomain true ∈ 𝓝[paramDomain true] t :=
    fun b hlt => inter_mem (mem_nhdsWithin_of_mem_nhds
      ((isOpen_lt (contDiff_orient (!b)).continuous continuous_const).mem_nhds hlt))
      self_mem_nhdsWithin
  by_cases hside' : ∃ b, orient (!b) t < D.pieceLength Q ℓ i b
  · obtain ⟨b, hlt⟩ := hside'
    by_cases h : ∃ e : D.EndsAt (Q.toFun 0), e.1.1 = (i, b)
    · obtain ⟨e, he⟩ := h
      obtain ⟨rfl, rfl⟩ : e.1.1.1 = i ∧ e.1.1.2 = b :=
        ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
      have hlt' := hlt
      rw [pieceLength_eq] at hlt'
      have hu : orient (!e.1.1.2) t ∈ Ico 0 (ℓ e) := ⟨(orient_mem_Icc _ ht).1, hlt'⟩
      refine .inr ⟨e, rfl, _, hu, (orient_orient _ _).symm,
        by rw [side _ t ht hlt, movedPiece_eq], ?_⟩
      have hz : HasDerivWithinAt (z e s) (derivWithin (z e s) (Icc 0 (ℓ e)) (orient (!e.1.1.2) t))
          (Icc 0 (ℓ e)) (orient (!e.1.1.2) t) :=
        (((M.contDiffOn e).comp (contDiff_const.prodMk contDiff_id).contDiffOn
          fun x hx => ⟨trivial, hx⟩).differentiableOn (by simp) _
            (Ico_subset_Icc_self hu)).hasDerivWithinAt
      refine PlaneCoords.differential_velocity_eq hsmooth ht (by
        rw [side _ t ht hlt, movedPiece_eq]; exact mem_range_self _) ?_
      refine ((hz.scomp t (hasDerivAt_orient _ t).hasDerivWithinAt fun x hx =>
        show orient (!e.1.1.2) x ∈ Icc 0 (ℓ e) from ⟨(orient_mem_Icc _ hx.2).1, ?_⟩
          ).mono_of_mem_nhdsWithin (hside _ hlt)).congr_of_eventuallyEq ?_ ?_
      · have := hx.1
        rw [Set.mem_ofPred_eq, pieceLength_eq] at this
        exact this.le
      · filter_upwards [hside _ hlt] with x hx
        show Q.coords (D.movedCurve Q ℓ z _ s x) = _
        rw [side _ x hx.2 hx.1, movedPiece_eq, PunctureChart.coords_toFun]
        rfl
      · show Q.coords (D.movedCurve Q ℓ z _ s t) = _
        rw [side _ t ht hlt, movedPiece_eq, PunctureChart.coords_toFun]
        rfl
    · have he : ∀ x ∈ Icc (0 : ℝ) 1, orient (!b) x < D.pieceLength Q ℓ i b →
          D.movedCurve Q ℓ z i s x = D.curve i x := fun x hx hx' => by
        rw [side b x hx hx', movedPiece, dif_neg h]
      refine .inl ⟨fun e he' => ?_, he t ht hlt, ?_⟩
      · rcases eq_or_ne e.1.1.2 b with hb | hb
        · exact absurd ⟨e, Prod.ext he' hb⟩ h
        · have hb' : e.1.1.2 = !b := Bool.eq_not.2 hb
          rw [hb', Bool.not_not]
          have hle := P.lt_half e
          cases b <;> simp at hlt ⊢ <;> linarith [hl.2, hr.2]
      · have hev : D.movedCurve Q ℓ z i s =ᶠ[𝓝[paramDomain true] t] D.curve i := by
          filter_upwards [hside b hlt] with x hx using he x hx.2 hx.1
        rw [curveVelocityWithin, curveVelocityWithin, hev.mfderivWithin_eq (he t ht hlt)]
        rfl
  push Not at hside'
  have hf : D.pieceLength Q ℓ i false ≤ t := by simpa using hside' false
  have hg : D.pieceLength Q ℓ i true ≤ 1 - t := by simpa using hside' true
  refine .inl ⟨fun e he => ?_, ?_, ?_⟩
  · have := hside' e.1.1.2
    rwa [← he, pieceLength_eq] at this
  · rw [hmoved, replacePiece_of_offPiece (off1 t hg)]
    exact replacePiece_of_offPiece (off0 t hf)
  · obtain ⟨δ, hδ, hagl⟩ := agrees_left P M i
    obtain ⟨δ', hδ', hagr⟩ := agrees_right P M i
    rw [hmoved, velocity_replacePiece_of_offPiece (by linarith [hr.2]) hδ' (fun h => by simp at h)
      (by simpa [hi, c₀] using hagr s) (off1 t hg)]
    exact velocity_replacePiece_of_offPiece (by linarith [hl.2]) hδ (fun h => by simp at h)
      (by simpa [hi] using hagl s) (off0 t hf)

omit M in
/-- An end parameter on a piece at the puncture is the end of that piece. -/
lemma eq_end_of_mem_piece {e : D.EndsAt (Q.toFun 0)} {b : Bool} {u : ℝ} (hu : u ∈ Ico 0 (ℓ e))
    (h : endParam b = orient (!e.1.1.2) u) : b = e.1.1.2 ∧ u = 0 := by
  have := P.lt_half e
  cases b <;> cases hb : e.1.1.2 <;> simp [hb, endParam] at h ⊢ <;> linarith [hu.1, hu.2]

/-- An inner parameter on a piece at the puncture is not sent to it. -/
lemma movedPiece_ne_zero {e : D.EndsAt (Q.toFun 0)} (s : ℝ) {u : ℝ} (hu : u ∈ Ico 0 (ℓ e))
    (h : orient (!e.1.1.2) u ∈ innerDomain (D.isArc e.1.1.1)) : 0 < u ∧ z e s u ≠ 0 := by
  have h0 : 0 < u := by
    refine lt_of_le_of_ne hu.1 fun h0 => ?_
    rw [endsAt_isArc e, ← h0, orient_zero, Bool.not_not] at h
    cases hb : e.1.1.2 <;> simp [hb, innerDomain, endParam] at h
  refine ⟨h0, fun hz => ?_⟩
  rcases M.injective e e s u (Ico_subset_Icc_self hu) 0 ⟨le_rfl, (P.pos e).le⟩
    (hz.trans (M.start e s).symm) with ⟨h', -⟩ | ⟨-, h'⟩ <;> linarith

/-- The moved curves have no crossing. -/
lemma movedCurve_crossingless (hD : D.IsCrossingless) (s : ℝ) (i j : Fin D.numCurves) {a b : ℝ}
    (ha : a ∈ innerDomain (D.isArc i)) (hb : b ∈ innerDomain (D.isArc j))
    (h : D.movedCurve Q ℓ z i s a = D.movedCurve Q ℓ z j s b) : i = j ∧ ∃ k : ℤ, b = a + k := by
  have key : ∀ i j a b, a ∈ innerDomain (D.isArc i) →
      (∀ e : D.EndsAt (Q.toFun 0), e.1.1.1 = i → ℓ e ≤ orient (!e.1.1.2) a) →
      ∀ e : D.EndsAt (Q.toFun 0), e.1.1.1 = j → ∀ u ∈ Ico 0 (ℓ e), b = orient (!e.1.1.2) u →
        b ∈ innerDomain (D.isArc j) → D.curve i a ≠ Q.toFun (z e s u) := by
    rintro i j a b ha hold e rfl u hu rfl hb he
    rcases M.mem_ball e s u (Ico_subset_Icc_self hu) with h | h
    · obtain ⟨e', rfl, u', hu', rfl⟩ := P.exists_piece i a (innerDomain_subset _ ha)
        ⟨z e s u, by simpa using h, he.symm⟩
      have := hold e' rfl
      rw [orient_orient] at this
      linarith [hu'.2]
    · rw [h] at he
      have hc : D.curve i a = D.curve e.1.1.1 (orient (!e.1.1.2) u) :=
        he.trans (Q.coords.left_inv (P.mem_range e u (Ico_subset_Icc_self hu)))
      obtain ⟨rfl, k, hk⟩ := hD i e.1.1.1 a ha _ hb hc
      have hk0 : (k : ℝ) = 0 := by
        rw [endsAt_isArc e] at ha hb
        have h1 : |(k : ℝ)| < 1 := abs_lt.2 ⟨by linarith [ha.1, ha.2, hb.1, hb.2],
          by linarith [ha.1, ha.2, hb.1, hb.2]⟩
        rw [← Int.cast_abs] at h1
        exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
      have := hold e rfl
      rw [hk0, add_zero] at hk
      rw [← hk, orient_orient] at this
      linarith [hu.2]
  rcases movedCurve_cases P M i s (innerDomain_subset _ ha) with
    ⟨hold, hv, -⟩ | ⟨e, he, u, hu, hau, hv, -⟩
  · rcases movedCurve_cases P M j s (innerDomain_subset _ hb) with
      ⟨hold', hv', -⟩ | ⟨e', he', u', hu', hbu, hv', -⟩
    · exact hD i j a ha b hb (hv.symm.trans (h.trans hv'))
    · exact absurd (hv.symm.trans (h.trans hv')) (key i j a b ha hold e' he' u' hu' hbu hb)
  · rcases movedCurve_cases P M j s (innerDomain_subset _ hb) with
      ⟨hold', hv', -⟩ | ⟨e', he', u', hu', hbu, hv', -⟩
    · exact absurd (hv'.symm.trans (h.symm.trans hv)) (key j i b a hb hold' e he u hu hau ha)
    · subst he he' hau hbu
      have hz := Q.injective (hv.symm.trans (h.trans hv'))
      rcases M.injective e e' s u (Ico_subset_Icc_self hu) u' (Ico_subset_Icc_self hu') hz with
        ⟨h0, -⟩ | ⟨rfl, rfl⟩
      · exact absurd h0 (movedPiece_ne_zero P M s hu ha).1.ne'
      · exact ⟨rfl, 0, by simp⟩

/-- The moved curves form diagrams without crossings. -/
lemma isTransverseMulticurve_movedCurve (hD : D.IsCrossingless) (s : ℝ) :
    IsTransverseMulticurve S D.isArc (fun i => D.movedCurve Q ℓ z i s) := by
  have hsmooth : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (D.movedCurve Q ℓ z i s)
      (paramDomain (D.isArc i)) := fun i =>
    (contMDiffOn_movedCurve P M i).comp (f := fun t : ℝ => (s, t))
      (contMDiff_const.prodMk contMDiff_id).contMDiffOn fun _ h => ⟨trivial, h⟩
  have hend : ∀ b, endParam b ∈ paramDomain true := fun b => by
    cases b <;> simp [endParam, paramDomain]
  -- what the moved curve is at an end of an arc
  have hcase : ∀ i, D.isArc i = true → ∀ b,
      (D.movedCurve Q ℓ z i s (endParam b) = D.curve i (endParam b) ∧
        endVelocity S (D.movedCurve Q ℓ z i s) b = endVelocity S (D.curve i) b ∧
        D.curve i (endParam b) ≠ Q.toFun 0) ∨
      ∃ e : D.EndsAt (Q.toFun 0), e.1.1 = (i, b) ∧
        D.movedCurve Q ℓ z i s (endParam b) = Q.toFun 0 ∧
        Q.coords.differential (Q.toFun 0) (endVelocity S (D.movedCurve Q ℓ z i s) b) =
          derivWithin (z e s) (Icc 0 (ℓ e)) 0 := by
    intro i hi b
    rcases movedCurve_cases P M i s (t := endParam b) (hi ▸ hend b) with
      ⟨hold, hv, hvel⟩ | ⟨e, rfl, u, hu, hbu, hv, hd⟩
    · refine .inl ⟨hv, ?_, fun h0 => ?_⟩
      · rw [hi] at hvel
        rw [endVelocity, endVelocity, hvel]
      · have hm : (i, b) ∈ D.ends := Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩
        have hle := hold ⟨⟨(i, b), hm⟩, h0⟩ rfl
        have := P.pos ⟨⟨(i, b), hm⟩, h0⟩
        cases b <;> simp [endParam] at hle this <;> linarith
    · obtain ⟨rfl, rfl⟩ := eq_end_of_mem_piece P hu hbu
      rw [M.start e s] at hv
      refine .inr ⟨e, rfl, hv, ?_⟩
      rw [hv, hi] at hd
      rw [endVelocity, map_smul, hd, smul_smul]
      cases e.1.1.2 <;> simp [signOf]
  refine ⟨fun i hi => periodic_replacePiece (by linarith [(pieceLength_mem P i true).2]) hi
      (periodic_replacePiece (by linarith [(pieceLength_mem P i false).2]) hi
        (D.isTransverse.periodic hi)), hsmooth, fun i t ht => ?_,
    fun i hi b => ?_, fun i t ht => ?_,
    fun i j a ha b hb h hne => absurd (movedCurve_crossingless P M hD s i j ha hb h) hne,
    fun i j k r hr a ha t ht h _ => .inl (movedCurve_crossingless P M hD s i j hr ha h),
    fun i j hi hj a b h hne r hr heq => ?_⟩
  · rcases movedCurve_cases P M i s ht with ⟨-, -, hvel⟩ | ⟨e, rfl, u, hu, rfl, hv, hd⟩
    · show curveVelocityWithin S _ (D.movedCurve Q ℓ z i s) t ≠ 0
      rw [hvel]
      exact D.isTransverse.2.2.1 i t ht
    · intro h0
      rw [show curveVelocityWithin S _ (D.movedCurve Q ℓ z e.1.1.1 s) _ = 0 from h0,
        map_zero] at hd
      exact smul_ne_zero (by cases e.1.1.2 <;> simp [signOf])
        (M.deriv_ne_zero e s u (Ico_subset_Icc_self hu)) hd.symm
  · beta_reduce
    rcases hcase i hi b with ⟨hv, hvel, -⟩ | ⟨e, -, hv, -⟩
    · rw [hv, hvel]
      exact D.isTransverse.2.2.2.1 i hi b
    · rw [hv]
      exact ⟨Q.zero_mem_marked, fun hb => absurd hb
        (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _ |>.1 (Q.isInteriorPoint 0))⟩
  · beta_reduce
    rcases movedCurve_cases P M i s (innerDomain_subset _ ht) with
      ⟨-, hv, -⟩ | ⟨e, rfl, u, hu, rfl, hv, -⟩
    · rw [hv]; exact D.isTransverse.2.2.2.2.1 i t ht
    · rw [hv]
      exact ⟨Q.isInteriorPoint _, Q.notMem_marked (movedPiece_ne_zero P M s hu ht).2⟩
  · replace h : D.movedCurve Q ℓ z i s (endParam a) = D.movedCurve Q ℓ z j s (endParam b) := h
    replace heq : endVelocity S (D.movedCurve Q ℓ z i s) a =
      r • endVelocity S (D.movedCurve Q ℓ z j s) b := heq
    rcases hcase i hi a with ⟨hv, hvel, h0⟩ | ⟨e, he, hv, hd⟩ <;>
      rcases hcase j hj b with ⟨hv', hvel', h0'⟩ | ⟨e', he', hv', hd'⟩
    · exact D.isTransverse.2.2.2.2.2.2.2 i j hi hj a b (hv.symm.trans (h.trans hv')) hne r hr
        (hvel ▸ hvel' ▸ heq)
    · exact h0 (hv.symm.trans (h.trans hv'))
    · exact h0' (hv'.symm.trans (h.symm.trans hv))
    · refine M.end_direction e e' (fun hee => hne ?_) s r hr ?_
      · subst hee
        exact ⟨congrArg Prod.fst (he.symm.trans he'), congrArg Prod.snd (he.symm.trans he')⟩
      · rw [← hd, ← hd', ← map_smul, heq]

/-- Moving the ends at the puncture gives a family of diagrams. -/
theorem isFamilyFrom_movedCurve (hD : D.IsCrossingless) :
    D.IsFamilyFrom fun i s => D.movedCurve Q ℓ z i s := by
  refine ⟨contMDiffOn_movedCurve P M, fun s => isTransverseMulticurve_movedCurve P M hD s,
    fun i t ht => ?_⟩
  rcases movedCurve_cases P M i 0 ht with ⟨-, h, -⟩ | ⟨e, rfl, u, hu, rfl, h, -⟩
  · exact h
  · show D.movedCurve Q ℓ z _ 0 _ = _
    rw [h, M.at_zero e (Ico_subset_Icc_self hu)]
    exact Q.coords.left_inv (P.mem_range e u (Ico_subset_Icc_self hu))

variable (hD : D.IsCrossingless)

/-- The diagram with the pieces at the puncture moved, at time `s`. -/
def movedDiagram (s : ℝ) : CurveDiagram S :=
  ⟨D.numCurves, D.isArc, fun i => D.movedCurve Q ℓ z i s,
    isTransverseMulticurve_movedCurve P M hD s⟩

lemma isCrossingless_movedDiagram (s : ℝ) : (movedDiagram P M hD s).IsCrossingless :=
  fun i j _ ha _ hb h => movedCurve_crossingless P M hD s i j ha hb h

lemma isIsotopic_movedDiagram : D.IsIsotopic (movedDiagram P M hD 1) :=
  .rel _ _ ⟨_, isFamilyFrom_movedCurve P M hD, rfl⟩

lemma endPoint_movedDiagram (s : ℝ) (e : D.ends) :
    (movedDiagram P M hD s).endPoint e = D.endPoint e :=
  (isFamilyFrom_movedCurve P M hD).apply_endParam (isArc_of_mem_ends e) e.1.2 s

/-- The ends at the puncture of a moved diagram are those of the first one. -/
def movedEnd (s : ℝ) : D.EndsAt (Q.toFun 0) ≃ (movedDiagram P M hD s).EndsAt (Q.toFun 0) :=
  Equiv.subtypeEquivRight (q := fun e => (movedDiagram P M hD s).endPoint e = Q.toFun 0)
    fun e => iff_of_eq (congrArg (· = Q.toFun 0) (endPoint_movedDiagram P M hD s e).symm)

/-- The moved diagram runs along the new paths at the puncture. -/
lemma endCurve_movedDiagram (s : ℝ) (e : D.EndsAt (Q.toFun 0)) {u : ℝ} (hu : u ∈ Icc 0 (ℓ e)) :
    (movedDiagram P M hD s).endCurve (movedEnd P M hD s e).1 u = Q.toFun (z e s u) := by
  have hl := P.lt_half e
  show D.movedCurve Q ℓ z e.1.1.1 s (orient (!e.1.1.2) u) = _
  rcases movedCurve_cases P M e.1.1.1 s
    (orient_mem_paramDomain e ⟨hu.1, by linarith [hu.2]⟩) with
    ⟨hold, hv, -⟩ | ⟨e', he', u', hu', hau, hv, -⟩
  · have hle := hold e rfl
    rw [orient_orient] at hle
    obtain rfl : u = ℓ e := le_antisymm hu.2 hle
    obtain ⟨δ, hδ, hag⟩ := M.agrees e
    rw [hv, hag s ⟨hu, show ℓ e - δ < ℓ e by linarith⟩]
    exact (Q.coords.left_inv (P.mem_range e _ hu)).symm
  · have hb : e'.1.1.2 = e.1.1.2 := by
      have := P.lt_half e'
      cases hb : e'.1.1.2 <;> cases hb' : e.1.1.2 <;> simp [hb, hb'] at hau ⊢ <;>
        linarith [hu.1, hu.2, hu'.1, hu'.2]
    obtain rfl : e' = e := endsAt_ext (Prod.ext he' hb)
    have := congrArg (orient (!e'.1.1.2)) hau
    rw [orient_orient, orient_orient] at this
    rw [hv, this]

lemma endPath_movedDiagram (s : ℝ) (e : D.EndsAt (Q.toFun 0)) {u : ℝ} (hu : u ∈ Icc 0 (ℓ e)) :
    (movedDiagram P M hD s).endPath Q (movedEnd P M hD s e) u = z e s u := by
  rw [endPath, endCurve_movedDiagram P M hD s e hu, PunctureChart.coords_toFun]

/-- Shorter pieces of the new paths are pieces of the moved diagram when the rest of the new
paths stays away from the puncture. -/
lemma hasEndPieces_movedDiagram (s : ℝ) {R' : ℝ} {ℓ' : D.EndsAt (Q.toFun 0) → ℝ} (hR : R' ≤ R)
    (hℓ : ∀ e, 0 < ℓ' e ∧ ℓ' e ≤ ℓ e)
    (hfar : ∀ e, ∀ u ∈ Ico (ℓ' e) (ℓ e), R' ≤ ‖z e s u‖) :
    (movedDiagram P M hD s).HasEndPieces Q R' (ℓ' ∘ (movedEnd P M hD s).symm) := by
  refine ⟨fun e => (hℓ _).1, fun e => (hℓ _).2.trans_lt (P.lt_half _), fun e u hu => ?_,
    fun i t ht hx => ?_⟩
  · obtain ⟨f, rfl⟩ := (movedEnd P M hD s).surjective e
    rw [Function.comp_apply, Equiv.symm_apply_apply] at hu
    rw [endCurve_movedDiagram P M hD s f ⟨hu.1, hu.2.trans (hℓ f).2⟩]
    exact mem_range_self _
  · obtain ⟨y, hy, hyx⟩ := hx
    rcases movedCurve_cases P M i s ht with ⟨hold, hv, -⟩ | ⟨e, rfl, u, hu, rfl, hv, -⟩
    · obtain ⟨e, rfl, u, hu, rfl⟩ := P.exists_piece i t ht
        ⟨y, Metric.ball_subset_ball hR hy, hyx.trans hv⟩
      have := hold e rfl
      rw [orient_orient] at this
      linarith [hu.2]
    · obtain rfl := Q.injective (hyx.trans hv)
      refine ⟨movedEnd P M hD s e, rfl, u, ⟨hu.1, ?_⟩, rfl⟩
      rw [Function.comp_apply, Equiv.symm_apply_apply]
      by_contra hlt
      exact absurd (hfar e u ⟨not_lt.1 hlt, hu.2⟩) (not_le.2 (by simpa using hy))

/-- When the old pieces make up all of the diagram in the ball, the moved diagram has the new
paths in their place. -/
lemma image_movedDiagram (s : ℝ)
    (hball : ∀ e, ∀ u ∈ Ico 0 (ℓ e), ‖D.endPath Q e u‖ < R) :
    (movedDiagram P M hD s).image = D.image \ Q.toFun '' Metric.ball 0 R ∪
      ⋃ e, (fun u => Q.toFun (z e s u)) '' Ico 0 (ℓ e) := by
  ext x
  simp only [mem_image, mem_union, Set.mem_sdiff, mem_iUnion]
  constructor
  · rintro ⟨i, t, ht, rfl⟩
    rcases movedCurve_cases P M i s ht with ⟨hold, hv, -⟩ | ⟨e, -, u, hu, -, hv, -⟩
    · refine .inl ⟨⟨i, t, ht, hv.symm⟩, fun hx => ?_⟩
      obtain ⟨e, rfl, u, hu, rfl⟩ := P.exists_piece i t ht (by
        rw [← hv]; exact hx)
      have := hold e rfl
      rw [orient_orient] at this
      linarith [hu.2]
    · exact .inr ⟨e, u, hu, hv.symm⟩
  · rintro (⟨⟨i, t, ht, rfl⟩, hx⟩ | ⟨e, u, hu, rfl⟩)
    · rcases movedCurve_cases P M i s ht with ⟨-, hv, -⟩ | ⟨e, rfl, u, hu, rfl, -, -⟩
      · exact ⟨i, t, ht, hv⟩
      · exact absurd ⟨_, by simpa [endPath, endCurve] using hball e u hu,
          Q.coords.left_inv (P.mem_range e u (Ico_subset_Icc_self hu))⟩ hx
    · exact ⟨e.1.1.1, orient (!e.1.1.2) u,
        orient_mem_paramDomain e ⟨hu.1, by linarith [hu.2, P.lt_half e]⟩,
        endCurve_movedDiagram P M hD s e (Ico_subset_Icc_self hu)⟩

end CurveDiagram

end Canon.MarkedSurface

end
