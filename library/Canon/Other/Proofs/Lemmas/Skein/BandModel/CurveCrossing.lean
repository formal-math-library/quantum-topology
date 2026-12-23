import Canon.Other.Proofs.Lemmas.Skein.BandModel.CrossingPoint
import Canon.Other.Proofs.Lemmas.Skein.BandModel.Realisation
import Canon.Other.Proofs.Lemmas.Skein.BandModel.Winding

/-!
# The winding of a diagram under a map dual to a curve

Let two diagrams lie in a common admissible layout, the first without crossings. If a map to the
circle takes a value exactly on the projection of the first, with non-zero differential there, the
parity of the winding of the second under it is the parity of the number of crossings between the
two: their projections meet exactly once for each pair of crossing chords, and transversally.
-/

noncomputable section

open Set Function Real Canon.ChordCalculus
open scoped Manifold ContDiff Topology

namespace Canon.Skein.BandModel

open BandData

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {o : ManifoldOrientation I F} {G : BandData F} {Λ : Layout (Fin G.numEdges)}
  {l k m : List (Port (Fin G.numEdges) × Port (Fin G.numEdges))}

omit [TopologicalSpace F] in
/-- A chord of a part of a diagram has the same mate as in the diagram. -/
lemma mate_eq_of_sublist (hl : (ends l).Nodup) (hs : k.Sublist l) (hk : (ends k).Nodup)
    {p : Port (Fin G.numEdges)} (hp : p ∈ ends k) : mate l p = mate k p := by
  obtain ⟨c, hc, h⟩ := exists_chord hk hp
  obtain ⟨e₁, e₂⟩ := mate_of_mem hl (hs.subset hc)
  rcases h with rfl | rfl
  · exact e₁
  · exact e₂

omit [TopologicalSpace F] in
/-- Chords that cross lie in one square. -/
lemma sideSquare_eq_of_cross {a c b d : Port (Fin G.numEdges)}
    (hac : G.sideSquare (side c) = G.sideSquare (side a))
    (hbd : G.sideSquare (side d) = G.sideSquare (side b)) (hx : Cross G.sidePos (a, c) (b, d)) :
    G.sideSquare (side b) = G.sideSquare (side a) := by
  by_contra hne
  have hlt : ∀ u w : Port (Fin G.numEdges), G.sideSquare (side u) < G.sideSquare (side w) →
      key G.sidePos u < key G.sidePos w := fun u w h => by
    refine Prod.Lex.lt_iff.2 (.inl ?_)
    simp only [key, ofLex_toLex, sidePos]
    have := Fin.lt_def.1 h
    omega
  rcases lt_or_gt_of_ne hne with h | h
  · refine hx (iff_of_false ?_ ?_) <;> rintro (⟨h1, -⟩ | ⟨h1, -⟩)
    · exact lt_asymm h1 (hlt b a h)
    · exact lt_asymm h1 (hlt b c (hac ▸ h))
    · exact lt_asymm h1 (hlt d a (hbd ▸ h))
    · exact lt_asymm h1 (hlt d c (hac ▸ hbd ▸ h))
  · refine hx (iff_of_false ?_ ?_) <;> rintro (⟨-, h1⟩ | ⟨-, h1⟩)
    · exact lt_asymm h1 (hlt c b (hac ▸ h))
    · exact lt_asymm h1 (hlt a b h)
    · exact lt_asymm h1 (hlt c d (hac ▸ hbd ▸ h))
    · exact lt_asymm h1 (hlt a d (hbd ▸ h))

namespace BandData.IsAdmissible

variable (hΛ : G.IsAdmissible Λ l) (hl : IsState (fun s => (G.sideSquare s : ℕ)) l)
include hΛ hl

omit hΛ [IsManifold I ∞ F] [FiniteDimensional ℝ E] in
/-- A piece of a part of a diagram is the piece of the diagram. -/
lemma piece_eq_of_sublist (hs : k.Sublist l) (hk : IsState (fun s => (G.sideSquare s : ℕ)) k)
    {A B : Set (Port (Fin G.numEdges))} {p : Port (Fin G.numEdges)} (hp : p ∈ ends k) (hA : p ∈ A)
    (hB : p ∈ B) (b : Bool) (τ : ℝ) :
    G.piece I Λ k B (⟨p, hB⟩, b) τ = G.piece I Λ l A (⟨p, hA⟩, b) τ := by
  have hm := mate_eq_of_sublist (G := G) hl.nodup hs hk.nodup hp
  cases b
  · simp [piece, chordPoint, hm]
  · have hq := (hk.mate_spec hp).1
    have hsp : ∀ c, G.speed Λ l ((mate k p).1, c) = G.speed Λ k ((mate k p).1, c) := fun c => by
      simp only [speed, mate_eq_of_sublist (G := G) hl.nodup hs hk.nodup (G.mem_both hk hq c)]
    simp [piece, strandPoint, strandCurve, hm, hsp]

/-- The framed points of a part of a diagram are those of the pieces of the diagram at its
ports. -/
lemma exists_piece_eq (hG : IsBandGraph o G) (hs : k.Sublist l)
    (hk : IsState (fun s => (G.sideSquare s : ℕ)) k) {A : Set (Port (Fin G.numEdges))}
    (hAm : ∀ p ∈ ends l, p ∈ A ↔ mate l p ∉ A) (hAp : ∀ p ∈ A, partner (mate l p) ∈ A)
    {P : TangentBundle (I.prod 𝓘(ℝ)) (F × openUnitInterval)} (hP : P ∈ G.supportSet I Λ k) :
    ∃ x : A × Bool, (x.1 : Port (Fin G.numEdges)) ∈ ends k ∧
      ∃ τ ∈ Ico (0 : ℝ) 1, P = G.piece I Λ l A x τ := by
  set B : Set (Port (Fin G.numEdges)) := {p ∈ A | p ∈ ends k}
  have hkl : ∀ p ∈ ends k, p ∈ ends l := fun p hp => by
    obtain ⟨c, hc, h⟩ := List.mem_flatMap.1 hp
    exact List.mem_flatMap.2 ⟨c, hs.subset hc, h⟩
  have hmate : ∀ p ∈ ends k, mate l p = mate k p := fun p hp =>
    mate_eq_of_sublist (G := G) hl.nodup hs hk.nodup hp
  have hB : ∀ p ∈ B, p ∈ ends k := fun p hp => hp.2
  have hBm : ∀ p ∈ ends k, p ∈ B ↔ mate k p ∉ B := fun p hp => by
    rw [← hmate p hp]
    refine ⟨fun h h' => (hAm p (hkl p hp)).1 h.1 h'.1,
      fun h => ⟨(hAm p (hkl p hp)).2 fun h' => h ⟨h', ?_⟩, hp⟩⟩
    rw [hmate p hp]; exact (hk.mate_spec hp).1
  have hBp : ∀ p ∈ B, partner (mate k p) ∈ B := fun p hp =>
    ⟨hmate p hp.2 ▸ hAp p hp.1, hk.partner_mem _ (hk.mate_spec hp.2).1⟩
  have hΛk := hΛ.sublist hs
  rw [← hΛk.iUnion_piece hk hB hBm hBp] at hP
  obtain ⟨x, τ, hτ, he⟩ := mem_iUnion.1 hP
  obtain ⟨⟨⟨p, hp⟩, b⟩, τ', hτ', he'⟩ : ∃ x' : B × Bool, ∃ τ' ∈ Ico (0 : ℝ) 1,
      P = G.piece I Λ k B x' τ' := by
    rcases hτ.2.lt_or_eq with h1 | rfl
    · exact ⟨x, τ, ⟨hτ.1, h1⟩, he.symm⟩
    refine ⟨G.pieceSucc k B hBp x, 0, by simp, he.symm.trans ?_⟩
    have := piece_next (I := I) (Λs := fun _ => Λ) (fun _ => hΛk) hk hG hB hBp x 0 0 (by norm_num)
    rwa [add_zero] at this
  exact ⟨(⟨p, hp.1⟩, b), hp.2, τ', hτ', he'.trans (piece_eq_of_sublist hl hs hk hp.2 hp.1 hp b τ')⟩

/-- Where a chord is inside the circle it is on its segment and moves along it. -/
lemma exists_segment_time (hG : IsBandGraph o G) {p : Port (Fin G.numEdges)} (hp : p ∈ ends l)
    {τ : ℝ} (hτ : τ ∈ Ico (0 : ℝ) 1) (hlt : ‖G.chordCurve Λ p (mate l p) τ‖ < 3 / 4) :
    τ ∈ Ioo (0 : ℝ) 1 ∧ ∃ s ∈ Ioo (0 : ℝ) 1, G.chordCurve Λ p (mate l p) τ =
        G.foot Λ p + s • (G.foot Λ (mate l p) - G.foot Λ p) ∧
      ∃ a : ℝ, a ≠ 0 ∧ HasDerivAt (fun u => G.chordCurve Λ p (mate l p) u)
        (a • (G.foot Λ (mate l p) - G.foot Λ p)) τ := by
  have hd := hΛ.chordData hl hG hp
  have hδ := hΛ.radius_pos p hp
  have hε := hΛ.radius_pos _ (hl.mate_spec hp).1
  obtain ⟨hpos, -, -⟩ := pieceTime_spec (A := -Λ.radius p) (B := 1 + Λ.radius (mate l p))
    hδ hε (by linarith)
  set g := pieceTime (-Λ.radius p) (1 + Λ.radius (mate l p)) (Λ.radius p)
    (Λ.radius (mate l p)) with hg
  have he : ∀ u, G.chordCurve Λ p (mate l p) u = chordPath (G.foot Λ p) (G.foot Λ (mate l p))
      (G.outward p) (G.outward (mate l p)) (Λ.radius p) (Λ.radius (mate l p)) (g u) :=
    fun u => rfl
  rw [he] at hlt ⊢
  have h0 : 0 < g τ := by
    by_contra hle
    rcases (not_lt.1 hle).lt_or_eq with h | h
    · exact lt_asymm hlt (hd.norm_gt_of_neg hε h).1
    · rw [h, chordPath_segment hδ hε ⟨le_rfl, zero_le_one⟩, zero_smul, add_zero,
        hd.norm_start] at hlt
      exact lt_irrefl _ hlt
  have h1 : g τ < 1 := by
    by_contra hle
    rcases (not_lt.1 hle).lt_or_eq with h | h
    · exact lt_asymm hlt (hd.norm_gt_of_one_lt hδ h).1
    · rw [← h, chordPath_segment hδ hε ⟨zero_le_one, le_rfl⟩, one_smul, add_sub_cancel,
        hd.norm_finish] at hlt
      exact lt_irrefl _ hlt
  have hτ0 : 0 < τ := by
    rcases hτ.1.lt_or_eq with h | rfl
    · exact h
    rw [hg, pieceTime_start _ _ _ _ (by norm_num), mul_zero, add_zero] at h0
    linarith
  refine ⟨⟨hτ0, hτ.2⟩, g τ, ⟨h0, h1⟩, chordPath_segment hδ hε ⟨h0.le, h1.le⟩, deriv g τ,
    (hpos τ (Ico_subset_Icc_self hτ)).ne', ?_⟩
  have hgd : HasDerivAt g (deriv g τ) τ :=
    (differentiableAt_of_deriv_ne_zero (hpos τ (Ico_subset_Icc_self hτ)).ne').hasDerivAt
  refine HasDerivAt.congr_of_eventuallyEq
    ((hgd.smul_const (G.foot Λ (mate l p) - G.foot Λ p)).const_add (G.foot Λ p)) ?_
  filter_upwards [hgd.continuousAt.eventually_mem (Ioo_mem_nhds h0 h1)] with u hu
  rw [he, chordPath_segment hδ hε ⟨hu.1.le, hu.2.le⟩]

/-- Crossing chords meet inside the circle in independent directions, in one square. -/
lemma exists_crossing_time (hG : IsBandGraph o G) {p q : Port (Fin G.numEdges)} (hp : p ∈ ends l)
    (hq : q ∈ ends l) (hnd : [p, mate l p, q, mate l q].Nodup)
    (hx : Cross G.sidePos (p, mate l p) (q, mate l q)) :
    G.sideSquare (side p) = G.sideSquare (side q) ∧
      area (G.foot Λ (mate l p) - G.foot Λ p) (G.foot Λ (mate l q) - G.foot Λ q) ≠ 0 ∧
      ∃ σ ∈ Ico (0 : ℝ) 1, ∃ τ ∈ Ico (0 : ℝ) 1,
        G.chordCurve Λ p (mate l p) σ = G.chordCurve Λ q (mate l q) τ ∧
        ‖G.chordCurve Λ q (mate l q) τ‖ < 3 / 4 := by
  obtain ⟨hpm, -, -, -⟩ := hl.mate_spec hp
  obtain ⟨hqm, -, -, -⟩ := hl.mate_spec hq
  have hv := sideSquare_eq_of_cross (sideSquare_mate hl hp) (sideSquare_mate hl hq) hx
  refine ⟨hv.symm, ?_⟩
  have : Nonempty (Port (Fin G.numEdges)) := ⟨p⟩
  have hinj := key_injective hG.sidePos_injective
  let P := fun k => G.foot Λ (Function.invFun (key G.sidePos) k)
  have hP : ∀ u, P (key G.sidePos u) = G.foot Λ u := fun u => by
    simp only [P, Function.leftInverse_invFun hinj u]
  have hmem : ∀ u ∈ [p, mate l p, q, mate l q],
      u ∈ ends l ∧ G.sideSquare (side u) = G.sideSquare (side p) := by
    simp [hp, hpm, hq, hqm, hv, sideSquare_mate hl hp, sideSquare_mate hl hq]
  have hset : ∀ k ∈ ({key G.sidePos p, key G.sidePos (mate l p), key G.sidePos q,
      key G.sidePos (mate l q)} : Set (ℕ ×ₗ ℤ)),
      ∃ u ∈ [p, mate l p, q, mate l q], key G.sidePos u = k := by
    rintro k (rfl | rfl | rfl | rfl) <;>
      [use p; use mate l p; use q; use mate l q] <;> simp
  obtain ⟨s, hs, t, ht, he, harea⟩ := exists_meeting_of_crosses (P := P)
    (a := key G.sidePos p) (c := key G.sidePos (mate l p)) (b := key G.sidePos q)
    (d := key G.sidePos (mate l q)) (by simpa using hnd.map hinj)
    (fun x hx' y hy z hz hxy hyz => by
      obtain ⟨u, hu, rfl⟩ := hset x (by simp at hx' ⊢; tauto)
      obtain ⟨v, hv', rfl⟩ := hset y (by simp at hy ⊢; tauto)
      obtain ⟨w, hw, rfl⟩ := hset z (by simp at hz ⊢; tauto)
      rw [hP, hP, hP]
      exact hΛ.area_feet_pos hG (hmem u hu).1 (hmem v hv').1 (hmem w hw).1
        ((hmem u hu).2.trans (hmem v hv').2.symm) ((hmem v hv').2.trans (hmem w hw).2.symm) hxy hyz)
    hx
  simp only [hP] at he harea
  refine ⟨harea, ?_⟩
  have key : ∀ r ∈ ends l, ∀ s ∈ Ioo (0 : ℝ) 1, ∃ τ ∈ Ico (0 : ℝ) 1,
      G.chordCurve Λ r (mate l r) τ = G.foot Λ r + s • (G.foot Λ (mate l r) - G.foot Λ r) ∧
      ‖G.chordCurve Λ r (mate l r) τ‖ < 3 / 4 := by
    intro r hr s hs
    have hd := hΛ.chordData hl hG hr
    have hδ := hΛ.radius_pos r hr
    have hε := hΛ.radius_pos _ (hl.mate_spec hr).1
    obtain ⟨hpos, -, -⟩ := pieceTime_spec (A := -Λ.radius r) (B := 1 + Λ.radius (mate l r))
      hδ hε (by linarith)
    obtain ⟨τ, hτ, hτs⟩ : s ∈ pieceTime (-Λ.radius r) (1 + Λ.radius (mate l r))
        (Λ.radius r) (Λ.radius (mate l r)) '' Ioo 0 1 := by
      refine intermediate_value_Ioo zero_le_one (fun u hu =>
        (differentiableAt_of_deriv_ne_zero (hpos u hu).ne').continuousAt.continuousWithinAt) ?_
      rw [pieceTime_start _ _ _ _ (by norm_num), pieceTime_end _ _ _ _ (by norm_num)]
      constructor <;> linarith [hs.1, hs.2]
    have e : G.chordCurve Λ r (mate l r) τ =
        G.foot Λ r + s • (G.foot Λ (mate l r) - G.foot Λ r) := by
      rw [chordCurve, hτs, chordPath_segment hδ hε (Ioo_subset_Icc_self hs)]
    exact ⟨τ, ⟨hτ.1.le, hτ.2⟩, e, e ▸ hd.norm_segment_lt hs⟩
  obtain ⟨σ, hσ, eσ, -⟩ := key p hp s hs
  obtain ⟨τ, hτ, eτ, hlt⟩ := key q hq t ht
  exact ⟨σ, hσ, τ, hτ, by rw [eσ, eτ, he], hlt⟩

end BandData.IsAdmissible

variable [T2Space F]

/-- The winding sign of a diagram under a map that takes a value exactly on the projection of a
crossingless diagram, with non-zero differential there, is the parity of their crossings. -/
theorem IsBandGraph.windingSign_eq_neg_one_pow_crossings (hG : IsBandGraph o G)
    (hk : IsState (fun s => (G.sideSquare s : ℕ)) k) (hcl : IsCrossingless G.sidePos k)
    (hm : IsState (fun s => (G.sideSquare s : ℕ)) m)
    (hkm : IsState (fun s => (G.sideSquare s : ℕ)) (k ++ m)) (hΛ : G.IsAdmissible Λ (k ++ m))
    {q : F → Circle} (hq : MDifferentiable I 𝓘(ℝ, ℂ) fun x => (q x : ℂ)) {c : Circle}
    (hqc : ∀ x, q x = c ↔ ∃ P ∈ G.supportSet I Λ k, P.proj.1 = x)
    (hdq : ∀ x, q x = c → mfderiv I 𝓘(ℝ, ℂ) (fun y => (q y : ℂ)) x ≠ 0)
    {A : Set (Port (Fin G.numEdges))} (hA : ∀ p ∈ A, p ∈ ends (k ++ m))
    (hAm : ∀ p ∈ ends (k ++ m), p ∈ A ↔ mate (k ++ m) p ∉ A)
    (hAp : ∀ p ∈ A, partner (mate (k ++ m) p) ∈ A)
    {L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)} (hL : L.support = G.supportSet I Λ m) :
    L.windingSign (fun x => q x.1) = (-1) ^
      {z : Port (Fin G.numEdges) × Port (Fin G.numEdges) | (z.1 ∈ A ∧ z.1 ∈ ends k) ∧
        (z.2 ∈ A ∧ z.2 ∈ ends m) ∧
        Cross G.sidePos (z.1, mate (k ++ m) z.1) (z.2, mate (k ++ m) z.2)}.ncard := by
  classical
  set l := k ++ m with hldef
  have hsk : k.Sublist l := List.sublist_append_left k m
  have hsm : m.Sublist l := List.sublist_append_right k m
  have hsplit : ∀ p, p ∈ ends l ↔ p ∈ ends k ∨ p ∈ ends m := fun p => by simp [hldef]
  have hdisj : ∀ p, p ∈ ends k → p ∈ ends m → False := fun p h1 h2 => by
    have := hkm.nodup
    rw [ends_append, List.nodup_append] at this
    exact this.2.2 p h1 p h2 rfl
  have hqc' : Continuous q := Topology.IsInducing.subtypeVal.continuous_iff.2 hq.continuous
  have hmateK : ∀ p ∈ ends k, mate l p ∈ ends k := fun p hp => by
    rw [mate_eq_of_sublist (G := G) hkm.nodup hsk hk.nodup hp]; exact (hk.mate_spec hp).1
  have hmateM : ∀ p ∈ ends m, mate l p ∈ ends m := fun p hp => by
    rw [mate_eq_of_sublist (G := G) hkm.nodup hsm hm.nodup hp]; exact (hm.mate_spec hp).1
  have hnd : ∀ p p', p ∈ ends k → p' ∈ ends m → [p, mate l p, p', mate l p'].Nodup := by
    intro p p' hp hp'
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨(hkm.mate_spec ((hsplit p).2 (.inl hp))).2.2.1.symm,
      fun e => hdisj p hp (e ▸ hp'), fun e => hdisj p hp (e ▸ hmateM p' hp')⟩,
      ⟨fun e => hdisj _ (hmateK p hp) (e ▸ hp'), fun e => hdisj _ (hmateK p hp)
          (e ▸ hmateM p' hp')⟩,
      (hkm.mate_spec ((hsplit p').2 (.inr hp'))).2.2.1.symm⟩
  -- a point of the second diagram over the projection of the first is on a crossing chord
  have hmeet : ∀ (y : A × Bool) (τ : ℝ), (y.1 : Port (Fin G.numEdges)) ∈ ends m →
      τ ∈ Ico (0 : ℝ) 1 → q (G.piece I Λ l A y τ).proj.1 = c → y.2 = false ∧
        ∃ p, (p ∈ A ∧ p ∈ ends k) ∧ ∃ σ ∈ Ico (0 : ℝ) 1,
          (G.chordPoint I Λ l p σ).proj.1 = (G.chordPoint I Λ l y.1 τ).proj.1 ∧
          Cross G.sidePos (p, mate l p) (y.1, mate l y.1) ∧
          G.chordCurve Λ p (mate l p) σ = G.chordCurve Λ y.1 (mate l y.1) τ ∧
          ‖G.chordCurve Λ p (mate l p) σ‖ < 3 / 4 := by
    intro y τ hy hτ hqy
    obtain ⟨P, hP, hPy⟩ := (hqc _).1 hqy
    obtain ⟨⟨⟨p, hpA⟩, b⟩, hpk, σ, hσ, rfl⟩ := hΛ.exists_piece_eq hkm hG hsk hk hAm hAp hP
    obtain ⟨⟨p', hp'⟩, b'⟩ := y
    cases b <;> cases b' <;> simp only [piece, Bool.false_eq_true, if_false, if_true] at hPy
    · rcases hΛ.chord_chord_fst hkm hG hA hAm hpA hp' hσ hτ hPy with ⟨rfl, -⟩ | ⟨hx, -, he, hlt⟩
      · exact (hdisj p hpk hy).elim
      · exact ⟨rfl, p, ⟨hpA, hpk⟩, σ, hσ, hPy, hx, he, hlt⟩
    · exact (hΛ.chord_strand hkm hG hA hAm hpA hp' hσ hτ hPy).elim
    · exact (hΛ.chord_strand hkm hG hA hAm hp' hpA hτ hσ hPy.symm).elim
    · obtain ⟨rfl, -⟩ := hΛ.strand_strand hkm hG hA hAm hAp hpA hp' hσ hτ hPy
      exact (hdisj p hpk hy).elim
  -- where chords of the two diagrams cross the map moves along the second
  have hmove : ∀ (p p' : Port (Fin G.numEdges)) (σ τ : ℝ), (p ∈ A ∧ p ∈ ends k) → p' ∈ ends m →
      σ ∈ Ico (0 : ℝ) 1 → τ ∈ Ico (0 : ℝ) 1 → Cross G.sidePos (p, mate l p) (p', mate l p') →
      G.chordCurve Λ p (mate l p) σ = G.chordCurve Λ p' (mate l p') τ →
      ‖G.chordCurve Λ p (mate l p) σ‖ < 3 / 4 →
      ∃ w : ℂ, w ≠ 0 ∧ HasDerivAt
        (fun u => (q (G.chordPoint I Λ l p' u).proj.1 : ℂ)) w τ := by
    intro p p' σ τ hp hp' hσ hτ hx he hlt
    have hpl := (hsplit p).2 (.inl hp.2)
    have hpl' := (hsplit p').2 (.inr hp')
    obtain ⟨hv, harea, -⟩ := hΛ.exists_crossing_time hkm hG hpl hpl' (hnd p p' hp.2 hp') hx
    obtain ⟨hσ', s, -, -, a, ha, hdp⟩ := hΛ.exists_segment_time hkm hG hpl hσ hlt
    obtain ⟨-, t, -, -, b, hb, hdq'⟩ := hΛ.exists_segment_time hkm hG hpl' hτ (he ▸ hlt)
    set v := G.sideSquare (side p')
    set Φ : Plane → ℂ := fun x => (q (G.disc v x) : ℂ)
    set x₀ := G.chordCurve Λ p' (mate l p') τ
    have hx₀ : x₀ ∈ vertexBox := vertexSquare_subset_vertexBox (mem_vertexSquare_of_norm_lt
      (hΛ.norm_chordCurve_lt hkm hG hpl' ⟨by linarith [hτ.1], by linarith [hτ.2]⟩))
    have hdisc : MDifferentiableAt 𝓘(ℝ, Plane) I (G.disc v) x₀ :=
      ((hG.disc_patch v).smooth.contMDiffAt (isOpen_vertexBox.mem_nhds hx₀)).mdifferentiableAt
        (by simp)
    have hΦ : MDifferentiableAt 𝓘(ℝ, Plane) 𝓘(ℝ, ℂ) Φ x₀ := (hq _).comp x₀ hdisc
    have hΦ' : HasFDerivAt Φ (fderiv ℝ Φ x₀) x₀ :=
      (mdifferentiableAt_iff_differentiableAt.1 hΦ).hasFDerivAt
    have hqx : ∀ u ∈ Icc (0 : ℝ) 1, Φ (G.chordCurve Λ p (mate l p) u) = (c : ℂ) := by
      intro u hu
      refine congrArg (fun z : Circle => (z : ℂ)) ?_
      rw [hqc, show v = G.sideSquare (side p) from hv.symm]
      refine ⟨G.chordPoint I Λ k p u, mem_iUnion₂.2 ⟨p, hp.2, .inl ⟨u, hu, rfl⟩⟩, ?_⟩
      simp only [chordPoint, mate_eq_of_sublist (G := G) hkm.nodup hsk hk.nodup hp.2,
        verticalPoint_fst]
    have hne : fderiv ℝ Φ x₀ ≠ 0 := by
      intro h0
      have h := mfderiv_comp x₀ (g := fun y => (q y : ℂ)) (f := G.disc v) (hq _) hdisc
      rw [show (fun y => (q y : ℂ)) ∘ G.disc v = Φ from rfl, mfderiv_eq_fderiv, h0] at h
      refine hdq (G.disc v x₀) ?_ ?_
      · apply Circle.ext
        have := hqx σ (Ico_subset_Icc_self hσ)
        rwa [he] at this
      · refine ContinuousLinearMap.ext fun y => ?_
        obtain ⟨z, rfl⟩ := ((hG.disc_patch v).positive _ hx₀).bijective.2 y
        exact (DFunLike.congr_fun h z).symm
    have hzero : fderiv ℝ Φ x₀ (G.foot Λ (mate l p) - G.foot Λ p) = 0 := by
      have h1 : HasDerivAt (Φ ∘ fun u => G.chordCurve Λ p (mate l p) u)
          (fderiv ℝ Φ x₀ (a • (G.foot Λ (mate l p) - G.foot Λ p))) σ :=
        (show HasFDerivAt Φ (fderiv ℝ Φ x₀) (G.chordCurve Λ p (mate l p) σ) by
          rw [he]; exact hΦ').comp_hasDerivAt σ hdp
      have h2 := h1.unique ((hasDerivAt_const σ (c : ℂ)).congr_of_eventuallyEq
        (Filter.mem_of_superset (Ioo_mem_nhds hσ'.1 hσ'.2)
          fun u hu => hqx u (Ioo_subset_Icc_self hu)))
      rw [map_smul] at h2
      exact (smul_eq_zero.1 h2).resolve_left ha
    set d₁ := G.foot Λ (mate l p) - G.foot Λ p
    set d₂ := G.foot Λ (mate l p') - G.foot Λ p'
    refine ⟨b • fderiv ℝ Φ x₀ d₂, smul_ne_zero hb fun h2 => hne ?_, ?_⟩
    · refine ContinuousLinearMap.ext fun y => ?_
      have hy : (area d₁ d₂) • y = area y d₂ • d₁ + area d₁ y • d₂ := by
        ext i
        fin_cases i <;> simp [area] <;> ring
      have := congrArg (fderiv ℝ Φ x₀) hy
      rw [map_smul, map_add, map_smul, map_smul, hzero, h2, smul_zero, smul_zero, add_zero] at this
      exact (smul_eq_zero.1 this).resolve_left harea
    · have := hΦ'.comp_hasDerivAt τ hdq'
      rwa [map_smul] at this
  -- the link through the loops of the second diagram
  set B : Set (Port (Fin G.numEdges)) := {p ∈ A | p ∈ ends m}
  have hB : ∀ p ∈ B, p ∈ ends m := fun p hp => hp.2
  have hBm : ∀ p ∈ ends m, p ∈ B ↔ mate m p ∉ B := fun p hp => by
    rw [← mate_eq_of_sublist (G := G) hkm.nodup hsm hm.nodup hp]
    exact ⟨fun h h' => (hAm p ((hsplit p).2 (.inr hp))).1 h.1 h'.1,
      fun h => ⟨(hAm p ((hsplit p).2 (.inr hp))).2 fun h' => h ⟨h', hmateM p hp⟩, hp⟩⟩
  have hBp : ∀ p ∈ B, partner (mate m p) ∈ B := fun p hp =>
    ⟨mate_eq_of_sublist (G := G) hkm.nodup hsm hm.nodup hp.2 ▸ hAp p hp.1,
      hm.partner_mem _ (hm.mate_spec hp.2).1⟩
  have hBfin : Finite B := ((List.finite_toSet (ends m)).subset hB).to_subtype
  have hΛm := hΛ.sublist hsm
  have hfam := isPieceFamily (I := I) (Λs := fun _ => Λ) ⟨fun _ => contDiff_const,
    fun _ => contDiff_const, fun _ => contDiff_const, fun _ => contDiff_const, contDiff_const⟩
    (fun _ => hΛm) hm hG hB hBm hBp
    (Equiv.ofBijective (G.pieceSucc m B hBp) (bijective_pieceSucc hm hB hBp)) fun _ => rfl
  obtain ⟨N, r, -, hb, hsupp⟩ := hfam.exists_representatives
  set L₀ : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval) := ⟨N, _, hb 0⟩
  have hsupp₀ : L₀.support = G.supportSet I Λ m := (hsupp 0).trans (hΛm.iUnion_piece hm hB hBm hBp)
  rw [FramedLink.windingSign_eq_of_isIsotopic
    (show Continuous fun x : F × openUnitInterval => q x.1 from hqc'.comp continuous_fst)
    (FramedLink.isIsotopic_of_support_eq (hL.trans hsupp₀.symm))]
  have hdiff : ∀ i, Differentiable ℝ fun u => (q (L₀.curve i u).1 : ℂ) := fun i u =>
    mdifferentiableAt_iff_differentiableAt.1 ((hq _).comp u ((mdifferentiable_fst _).comp u
      ((L₀.isFramedLinkBand.contMDiff_proj i).mdifferentiableAt (by simp))))
  set S := {z : Port (Fin G.numEdges) × Port (Fin G.numEdges) | (z.1 ∈ A ∧ z.1 ∈ ends k) ∧
    (z.2 ∈ A ∧ z.2 ∈ ends m) ∧ Cross G.sidePos (z.1, mate l z.1) (z.2, mate l z.2)}
  have hex : ∀ p p', (p, p') ∈ S → ∃ σ τ : ℝ, σ ∈ Ico (0 : ℝ) 1 ∧ τ ∈ Ico (0 : ℝ) 1 ∧
      G.sideSquare (side p) = G.sideSquare (side p') ∧
      area (G.foot Λ (mate l p) - G.foot Λ p) (G.foot Λ (mate l p') - G.foot Λ p') ≠ 0 ∧
      G.chordCurve Λ p (mate l p) σ = G.chordCurve Λ p' (mate l p') τ ∧
      ‖G.chordCurve Λ p' (mate l p') τ‖ < 3 / 4 := by
    rintro p p' ⟨hp, hp', hx⟩
    obtain ⟨hv, harea, σ, hσ, τ, hτ, he, hlt⟩ := hΛ.exists_crossing_time hkm hG
      ((hsplit p).2 (.inl hp.2)) ((hsplit p').2 (.inr hp'.2)) (hnd p p' hp.2 hp'.2) hx
    exact ⟨σ, τ, hσ, hτ, hv, harea, he, hlt⟩
  choose! σc τc hσc hτc hvc hac hec hlc using hex
  rw [FramedLink.windingSign_eq_neg_one_pow_ncard (c := c) L₀ hdiff ?_]
  · congr 1
    refine (Set.ncard_congr (fun z _ => (G.chordPoint I Λ l z.2 (τc z.1 z.2)).proj) ?_ ?_ ?_).symm
    · rintro ⟨p, p'⟩ hz
      obtain ⟨hp, hp', -⟩ := id hz
      refine ⟨⟨G.chordPoint I Λ m p' (τc p p'), hsupp₀ ▸
        mem_iUnion₂.2 ⟨p', hp'.2, .inl ⟨_, Ico_subset_Icc_self (hτc _ _ hz), rfl⟩⟩, ?_⟩, ?_⟩
      · simp only [chordPoint, mate_eq_of_sublist (G := G) hkm.nodup hsm hm.nodup hp'.2]
      · show q _ = c
        rw [hqc]
        refine ⟨G.chordPoint I Λ k p (σc p p'), mem_iUnion₂.2 ⟨p, hp.2,
          .inl ⟨_, Ico_subset_Icc_self (hσc _ _ hz), rfl⟩⟩, ?_⟩
        simp only [chordPoint, verticalPoint_fst]
        rw [← mate_eq_of_sublist (G := G) hkm.nodup hsk hk.nodup hp.2]
        exact congrArg₂ G.disc (hvc _ _ hz) (hec _ _ hz)
    · rintro ⟨p, p'⟩ ⟨r₁, r₂⟩ hz hw heq
      obtain ⟨hp, hp', -⟩ := id hz
      obtain ⟨hr₁, hr₂, -⟩ := id hw
      obtain ⟨hpr, hττ⟩ := (hΛ.chord_chord_fst hkm hG hA hAm hp'.1 hr₂.1 (hτc _ _ hz) (hτc _ _ hw)
        (congrArg Prod.fst heq)).resolve_right fun ⟨hx, hn, he, hlt⟩ => by
        refine hΛ.height_ne hkm hG (hA _ hp'.1) (hA _ hr₂.1) hn hx (levelShare_pos hlt) ?_
        have h2 := congrArg (fun P : F × openUnitInterval => (P.2 : ℝ)) heq
        simp only [chordPoint] at h2
        rw [verticalPoint_snd _ (hΛ.chordHeight_mem (hA _ hp'.1) _) _,
          verticalPoint_snd _ (hΛ.chordHeight_mem (hA _ hr₂.1) _) _] at h2
        simpa only [chordHeight, ← he] using h2
      dsimp only at hpr hp hp' hr₁ hr₂ ⊢
      subst hpr
      have hfst : (G.chordPoint I Λ l p (σc p p')).proj.1 =
          (G.chordPoint I Λ l r₁ (σc r₁ p')).proj.1 := by
        simp only [chordPoint, verticalPoint_fst]
        exact (congrArg₂ G.disc (hvc _ _ hz) (hec _ _ hz)).trans ((congrArg
          (fun u => G.disc (G.sideSquare (side p')) (G.chordCurve Λ p' (mate l p') u)) hττ).trans
          (congrArg₂ G.disc (hvc _ _ hw) (hec _ _ hw)).symm)
      rcases hΛ.chord_chord_fst hkm hG hA hAm hp.1 hr₁.1 (hσc _ _ hz) (hσc _ _ hw) hfst with
        ⟨rfl, -⟩ | ⟨hcross, -⟩
      · rfl
      · exfalso
        obtain ⟨c₁, hc₁, e₁⟩ := exists_chord hk.nodup hp.2
        obtain ⟨c₂, hc₂, e₂⟩ := exists_chord hk.nodup hr₁.2
        refine hcl c₁ hc₁ c₂ hc₂ ?_
        rw [mate_eq_of_sublist (G := G) hkm.nodup hsk hk.nodup hp.2,
          mate_eq_of_sublist (G := G) hkm.nodup hsk hk.nodup hr₁.2] at hcross
        rcases e₁ with rfl | rfl <;> rcases e₂ with rfl | rfl <;>
          simpa only [cross_flip_left, cross_flip_right] using hcross
    · rintro x ⟨⟨P, hP, rfl⟩, hqP⟩
      rw [hsupp₀] at hP
      obtain ⟨y, hy, τ, hτ, rfl⟩ := hΛ.exists_piece_eq hkm hG hsm hm hAm hAp hP
      obtain ⟨hy2, p, hp, σ, hσ, hfst, hx, he, hlt⟩ := hmeet y τ hy hτ hqP
      obtain ⟨⟨p', hp'⟩, b⟩ := y
      obtain rfl : b = false := hy2
      have hz : (p, p') ∈ S := ⟨hp, ⟨hp', hy⟩, hx⟩
      refine ⟨(p, p'), hz, ?_⟩
      obtain ⟨hτ₀, he₀, hlt₀⟩ := And.intro (hτc _ _ hz) (And.intro (hec _ _ hz) (hlc _ _ hz))
      simp only [piece, Bool.false_eq_true, if_false]
      suffices τc p p' = τ by rw [this]
      have hpl := (hsplit p).2 (.inl hp.2)
      have hpl' := (hsplit p').2 (.inr hy)
      obtain ⟨-, s₁, -, es₁, -⟩ := hΛ.exists_segment_time hkm hG hpl hσ hlt
      obtain ⟨-, t₁, ht₁, et₁, -⟩ := hΛ.exists_segment_time hkm hG hpl' hτ (he ▸ hlt)
      obtain ⟨-, s₀, -, es₀, -⟩ := hΛ.exists_segment_time hkm hG hpl (hσc _ _ hz)
        (he₀.symm ▸ hlt₀)
      obtain ⟨-, t₀, ht₀, et₀, -⟩ := hΛ.exists_segment_time hkm hG hpl' hτ₀ hlt₀
      set d₁ := G.foot Λ (mate l p) - G.foot Λ p
      set d₂ := G.foot Λ (mate l p') - G.foot Λ p'
      have h1 : (s₁ - s₀) • d₁ = (t₁ - t₀) • d₂ := by
        have e1 := es₁.symm.trans (he.trans et₁)
        have e0 := es₀.symm.trans (he₀.trans et₀)
        have := congrArg₂ (· - ·) e1 e0
        simp only [add_sub_add_left_eq_sub] at this
        rw [sub_smul, sub_smul]
        exact this
      have h2 : t₁ = t₀ := by
        have := congrArg (area d₁) h1
        simp only [area, PiLp.smul_apply, smul_eq_mul] at this
        have h3 : (t₁ - t₀) * area d₁ d₂ = 0 := by
          simp only [area]; linear_combination -this
        exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right (hac _ _ hz))
      refine (hΛ.chord_chord_fst hkm hG hA hAm hp' hp' hτ₀ hτ
        (congrArg (G.disc (G.sideSquare (side p'))) ?_)).elim
        (fun h => h.2) (fun h => absurd h.2.1 (by simp))
      exact et₀.trans (h2 ▸ et₁.symm)
  · intro i u hu
    obtain ⟨⟨⟨p', hp'B⟩, b⟩, hz⟩ : ∃ z : B × Bool,
        z = ((Equiv.ofBijective (G.pieceSucc m B hBp) (bijective_pieceSucc hm hB hBp)) ^
          ⌊(minimalPeriod (Equiv.ofBijective (G.pieceSucc m B hBp) (bijective_pieceSucc hm hB hBp))
            (r i) : ℝ) * u⌋) (r i) := ⟨_, rfl⟩
    set succ := Equiv.ofBijective (G.pieceSucc m B hBp) (bijective_pieceSucc hm hB hBp)
    set K : ℝ := (minimalPeriod succ (r i) : ℝ)
    have hK : K ≠ 0 := Nat.cast_ne_zero.2 (IsPieceFamily.minimalPeriod_pos succ (r i)).ne'
    set τ := Int.fract (K * u)
    have hτ : τ ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    have hcur : ∀ᶠ u' in 𝓝 u, L₀.band i u' =
        G.piece I Λ l A (⟨p', hp'B.1⟩, b) (K * u' - ⌊K * u⌋) := by
      have := ((continuous_const.prodMk continuous_id).tendsto u).eventually
        (hfam.loop_eventuallyEq (r i) (0, u))
      filter_upwards [this] with u' hu'
      refine hu'.trans ?_
      show G.piece I Λ m B _ _ = _
      rw [← hz]
      exact BandData.IsAdmissible.piece_eq_of_sublist hkm hsm hm hp'B.2 hp'B.1 hp'B b _
    have hu' : q (G.piece I Λ l A (⟨p', hp'B.1⟩, b) τ).proj.1 = c := by
      have := hcur.self_of_nhds
      rw [show K * u - ⌊K * u⌋ = τ from rfl] at this
      rw [← this]
      exact hu
    obtain ⟨hb', p, hp, σ, hσ, -, hx, he, hlt⟩ := hmeet _ τ hp'B.2 hτ hu'
    obtain rfl : b = false := hb'
    obtain ⟨w, hw, hd⟩ := hmove p p' σ τ hp hp'B.2 hσ hτ hx he hlt
    have hlin : HasDerivAt (fun u' => K * u' - ⌊K * u⌋) K u :=
      (hasDerivAt_const_mul K).sub_const _
    have h := HasDerivAt.scomp u (h := fun u' => K * u' - ⌊K * u⌋) hd hlin
    rw [(h.congr_of_eventuallyEq (f₁ := fun u' => (q (L₀.curve i u').1 : ℂ)) ?_).deriv]
    · exact smul_ne_zero hK hw
    · filter_upwards [hcur] with u' hu''
      show (q (L₀.band i u').proj.1 : ℂ) = _
      rw [hu'']
      rfl

end Canon.Skein.BandModel
