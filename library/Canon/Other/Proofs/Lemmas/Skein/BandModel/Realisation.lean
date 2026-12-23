import Canon.Other.Proofs.Lemmas.Skein.BandModel.LayoutLink
import Canon.Other.Proofs.Lemmas.Skein.ChordCalculus.Basic
import Canon.Other.Proofs.Skein.SkeinAlgebra

/-!
# The skein of a chord diagram in a band graph

A chord diagram in a band graph has the skein of the link of any of its admissible layouts. The
skein of the empty diagram is one; turning a chord round, exchanging neighbouring chords that do
not cross and renaming the strands in their order change nothing; and the skein of one diagram
above another is the product.
-/

noncomputable section

open Set Real Canon.ChordCalculus
open scoped ContDiff Manifold

namespace Canon.Skein.BandModel

/-- A list of chords without repeated ends has no repeated chord. -/
lemma nodup_of_nodup_ends {α : Type*} : ∀ {l : List (α × α)}, (ends l).Nodup → l.Nodup
  | [], _ => List.nodup_nil
  | c :: r, h => by
    rw [ends_cons, List.nodup_cons, List.nodup_cons] at h
    exact List.nodup_cons.2
      ⟨fun hc => h.1 (List.mem_cons_of_mem _ (mem_ends_of_mem hc).1), nodup_of_nodup_ends h.2.2⟩

/-- The mate depends only on the unordered chords. -/
lemma mate_congr {β : Type*} {l l' : List (Port β × Port β)}
    (h : ∀ p q, ((p, q) ∈ l ∨ (q, p) ∈ l) ↔ ((p, q) ∈ l' ∨ (q, p) ∈ l')) :
    mate l = mate l' := by
  funext p
  classical
  have key : ∀ P Q : Port β → Prop, P = Q → (if h : ∃ q, P q then h.choose else p) =
      if h : ∃ q, Q q then h.choose else p := by
    rintro P Q rfl; rfl
  exact key _ _ (funext fun q => propext (h p q))

/-- An ordering condition on a list passes to a list with some chords turned round if it does not
see the turning. -/
lemma pairwise_of_forall₂ {α : Type*} {R : α → α → Prop} {P : α → α → Prop}
    (hP : ∀ x x' y y', R x x' → R y y' → P x y → P x' y') {l l' : List α}
    (h : List.Forall₂ R l l') (hl : l.Pairwise P) : l'.Pairwise P := by
  induction h with
  | nil => exact List.Pairwise.nil
  | @cons a b s t hab hst ih =>
    rw [List.pairwise_cons] at hl
    refine List.pairwise_cons.2 ⟨fun y hy => ?_, ih hl.2⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hy
    have hi' : i < s.length := hst.length_eq ▸ hi
    exact hP _ _ _ _ hab (List.forall₂_iff_get.1 hst |>.2 i hi' hi)
      (hl.1 _ (List.getElem_mem hi'))

variable {F : Type*} (G : BandData F)

namespace BandData

/-- The square at a side, as a number. -/
def sideDisc (s : Fin G.numEdges × Bool) : ℕ := G.sideSquare s

/-- Smaller places lie in squares with smaller numbers. -/
lemma sideDisc_mono {s t : Fin G.numEdges × Bool} (h : G.sidePos s ≤ G.sidePos t) :
    G.sideDisc s ≤ G.sideDisc t := by
  simp only [sidePos] at h
  simp only [sideDisc]
  omega

/-- The place of the chord at a port in a list, the uppermost being at `0`. -/
def chordIndex (l : List (Port (Fin G.numEdges) × Port (Fin G.numEdges)))
    (p : Port (Fin G.numEdges)) : ℕ :=
  l.findIdx fun c => decide (p = c.1 ∨ p = c.2)

/-- The standard layout of a list: the strand `j` of a band at the place `1/2 - 1/(j+2)`, the chord
with index `i` at the level `1/(4(i+1))`. -/
def rankLayout (l : List (Port (Fin G.numEdges) × Port (Fin G.numEdges))) :
    Layout (Fin G.numEdges) where
  pos r := 1 / 2 - 1 / ((r.2 : ℝ) + 2)
  radius p := G.width / (16 * ((p.1.2 : ℝ) + 2) * ((p.1.2 : ℝ) + 3))
  base _ := 1 / 2
  level p := 1 / (4 * ((G.chordIndex l p : ℝ) + 1))
  scale := 1

variable {G} {l m : List (Port (Fin G.numEdges) × Port (Fin G.numEdges))}
  {Λ : Layout (Fin G.numEdges)}

/-- In a list without repeated ends a chord is found at its index from either of its ports. -/
lemma chordIndex_getElem (h : (ends l).Nodup) (i : ℕ) (hi : i < l.length) :
    G.chordIndex l l[i].1 = i ∧ G.chordIndex l l[i].2 = i := by
  have key : ∀ p, (p = l[i].1 ∨ p = l[i].2) → G.chordIndex l p = i := by
    intro p hp
    refine (List.findIdx_eq hi).2 ⟨by simpa using hp, fun j hji => ?_⟩
    by_contra hn
    have hj : p = l[j].1 ∨ p = l[j].2 := by
      by_contra h'
      exact hn (by simpa using h')
    exact hji.ne (((nodup_of_nodup_ends h).getElem_inj_iff).1
      (eq_of_mem_of_mem h (List.getElem_mem _) (List.getElem_mem _) hj hp))
  exact ⟨key _ (.inl rfl), key _ (.inr rfl)⟩

namespace IsAdmissible

/-- An admissible layout of a diagram is admissible for its part. -/
lemma sublist (h : G.IsAdmissible Λ m) (hs : l.Sublist m) : G.IsAdmissible Λ l := by
  have he : ∀ p ∈ ends l, p ∈ ends m := fun p hp => by
    obtain ⟨c, hc, hpc⟩ := List.mem_flatMap.1 hp
    exact List.mem_flatMap.2 ⟨c, hs.subset hc, hpc⟩
  exact ⟨fun p hp => h.pos_le p (he p hp), fun p hp => h.radius_pos p (he p hp),
    fun p hp => h.radius_le p (he p hp), fun p hp q hq => h.separated p (he p hp) q (he q hq),
    fun c hc => h.base_eq c (hs.subset hc), fun c hc => h.level_eq c (hs.subset hc),
    fun p hp => h.base_mem p (he p hp), fun p hp => h.top_mem p (he p hp), h.scale_pos,
    h.order.sublist hs⟩

/-- An admissible layout does not see which end of a chord comes first. -/
lemma of_forall₂ (h : G.IsAdmissible Λ l)
    (hlm : List.Forall₂ (fun x y => y = x ∨ y = x.swap) l m) : G.IsAdmissible Λ m := by
  have hmem : ∀ y ∈ m, ∃ x ∈ l, y = x ∨ y = x.swap := fun y hy => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hy
    have hi' : i < l.length := hlm.length_eq ▸ hi
    exact ⟨l[i], List.getElem_mem hi', List.forall₂_iff_get.1 hlm |>.2 i hi' hi⟩
  have he : ∀ p ∈ ends m, p ∈ ends l := fun p hp => by
    obtain ⟨y, hy, hpy⟩ := List.mem_flatMap.1 hp
    obtain ⟨x, hx, rfl | rfl⟩ := hmem y hy
    · exact List.mem_flatMap.2 ⟨_, hx, hpy⟩
    · exact List.mem_flatMap.2 ⟨x, hx, by simp at hpy ⊢; exact hpy.symm⟩
  refine ⟨fun p hp => h.pos_le p (he p hp), fun p hp => h.radius_pos p (he p hp),
    fun p hp => h.radius_le p (he p hp), fun p hp q hq => h.separated p (he p hp) q (he q hq),
    fun c hc => ?_, fun c hc => ?_, fun p hp => h.base_mem p (he p hp),
    fun p hp => h.top_mem p (he p hp), h.scale_pos, ?_⟩
  · obtain ⟨x, hx, rfl | rfl⟩ := hmem c hc
    exacts [h.base_eq _ hx, (h.base_eq _ hx).symm]
  · obtain ⟨x, hx, rfl | rfl⟩ := hmem c hc
    exacts [h.level_eq _ hx, (h.level_eq _ hx).symm]
  · refine pairwise_of_forall₂ (R := fun x y => (y = x ∨ y = x.swap) ∧
      Λ.base y.1.1 = Λ.base x.1.1 ∧ Λ.level y.1 = Λ.level x.1) ?_
      (List.forall₂_iff_get.2 ⟨hlm.length_eq, fun i hi hi' => ?_⟩) h.order
    · rintro x x' y y' ⟨hx, ex, ex'⟩ ⟨hy, ey, ey'⟩ hxy hc
      rw [ex, ex', ey, ey']
      refine hxy ?_
      obtain ⟨x₁, x₂⟩ := x
      obtain ⟨y₁, y₂⟩ := y
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        simpa only [Prod.swap_prod_mk, cross_flip_left, cross_flip_right] using hc
    · have hr := List.forall₂_iff_get.1 hlm |>.2 i hi hi'
      refine ⟨hr, ?_⟩
      rcases hr with hr | hr <;> rw [hr]
      · exact ⟨rfl, rfl⟩
      · have hxl : l.get ⟨i, hi⟩ ∈ l := List.get_mem l ⟨i, hi⟩
        exact ⟨(h.base_eq _ hxl).symm, (h.level_eq _ hxl).symm⟩

/-- Exchanging two neighbouring chords that do not cross keeps a layout admissible. -/
lemma of_swap {pre post : List (Port (Fin G.numEdges) × Port (Fin G.numEdges))}
    {x y : Port (Fin G.numEdges) × Port (Fin G.numEdges)}
    (h : G.IsAdmissible Λ (pre ++ x :: y :: post)) (hyx : ¬Cross G.sidePos y x) :
    G.IsAdmissible Λ (pre ++ y :: x :: post) := by
  have hp : (pre ++ x :: y :: post).Perm (pre ++ y :: x :: post) :=
    (List.Perm.swap y x post).append_left pre
  have he : ∀ p ∈ ends (pre ++ y :: x :: post), p ∈ ends (pre ++ x :: y :: post) := fun p hp' =>
    (ends_perm hp).mem_iff.2 hp'
  refine ⟨fun p hp => h.pos_le p (he p hp), fun p hp => h.radius_pos p (he p hp),
    fun p hp => h.radius_le p (he p hp), fun p hp q hq => h.separated p (he p hp) q (he q hq),
    fun c hc => h.base_eq c (hp.mem_iff.2 hc), fun c hc => h.level_eq c (hp.mem_iff.2 hc),
    fun p hp => h.base_mem p (he p hp), fun p hp => h.top_mem p (he p hp), h.scale_pos, ?_⟩
  have ho := h.order
  simp only [List.pairwise_append, List.pairwise_cons, List.mem_cons] at ho ⊢
  refine ⟨ho.1, ⟨?_, fun b hb => ho.2.1.1 b (.inr hb), ho.2.1.2.2⟩,
    fun a ha b hb => ho.2.2 a ha b ?_⟩
  · rintro b (rfl | hb)
    · exact fun hc => absurd hc hyx
    · exact ho.2.1.2.1 b hb
  · tauto

end IsAdmissible

end BandData

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {o : ManifoldOrientation I F} {G}
  {l m : List (Port (Fin G.numEdges) × Port (Fin G.numEdges))} {Λ : Layout (Fin G.numEdges)}

open BandData

/-- The standard layout is admissible. -/
theorem IsBandGraph.isAdmissible_rankLayout (hG : IsBandGraph o G)
    (hl : IsState G.sideDisc l) : G.IsAdmissible (G.rankLayout l) l := by
  have hlev : ∀ i : ℕ, 0 < (1 : ℝ) / (4 * ((i : ℝ) + 1)) ∧
      (1 : ℝ) / (4 * ((i : ℝ) + 1)) ≤ 1 / 4 := fun i =>
    ⟨by positivity, one_div_le_one_div_of_le (by norm_num)
      (by nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])⟩
  have hw := hG.width_pos
  have hw' := hG.width_le
  refine ⟨fun p _ => ?_, fun p _ => ?_, fun p _ => ?_, fun p _ q _ _ hlt => ?_,
    fun c _ => rfl, fun c hc => ?_, fun p _ => by simp [rankLayout]; norm_num,
    fun p _ => ?_, one_pos, ?_⟩
  · have h0 : (0 : ℝ) ≤ (p.1.2 : ℝ) := Nat.cast_nonneg _
    have h1 : (1 : ℝ) / ((p.1.2 : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h2 : (0 : ℝ) ≤ 1 / ((p.1.2 : ℝ) + 2) := by positivity
    simp only [rankLayout, abs_le]
    constructor <;> linarith
  · simp only [rankLayout]; positivity
  · have h0 : (0 : ℝ) ≤ (p.1.2 : ℝ) := Nat.cast_nonneg _
    simp only [rankLayout]
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  · obtain ⟨⟨e, i⟩, b⟩ := p
    obtain ⟨⟨e', j⟩, b'⟩ := q
    simp only at hlt
    have hij : (i : ℝ) + 1 ≤ j := by exact_mod_cast hlt
    have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg _
    simp only [rankLayout]
    set A : ℝ := 1 / ((i + 2) * (i + 3)) with hA
    set B : ℝ := 1 / ((j + 2) * (j + 3)) with hB
    have hA0 : 0 < A := by positivity
    have hBA : B ≤ A := one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have hgap : A ≤ 1 / ((i : ℝ) + 2) - 1 / ((j : ℝ) + 2) := by
      have e : A = 1 / ((i : ℝ) + 2) - 1 / ((i : ℝ) + 3) := by
        rw [hA]; field_simp; ring
      have := one_div_le_one_div_of_le (show (0 : ℝ) < (i : ℝ) + 3 by positivity)
        (show (i : ℝ) + 3 ≤ (j : ℝ) + 2 by linarith)
      linarith
    have e : 4 * (G.width / (16 * ((i : ℝ) + 2) * ((i : ℝ) + 3)) +
        G.width / (16 * ((j : ℝ) + 2) * ((j : ℝ) + 3))) = G.width / 4 * (A + B) := by
      rw [hA, hB]; field_simp; ring
    rw [e, show (1 : ℝ) / 2 - 1 / ((j : ℝ) + 2) - (1 / 2 - 1 / ((i : ℝ) + 2)) =
      1 / ((i : ℝ) + 2) - 1 / ((j : ℝ) + 2) by ring]
    nlinarith [mul_le_mul_of_nonneg_left hgap hw.le]
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hc
    obtain ⟨h1, h2⟩ := chordIndex_getElem hl.nodup i hi
    simp only [rankLayout, h1, h2]
  · obtain ⟨h1, h2⟩ := hlev (G.chordIndex l p)
    simp only [rankLayout, mem_Ioo]
    constructor <;> linarith
  · refine List.pairwise_iff_getElem.2 fun i j hi hj hij _ => ⟨le_rfl, ?_⟩
    simp only [rankLayout, (chordIndex_getElem hl.nodup i hi).1,
        (chordIndex_getElem hl.nodup j hj).1]
    have hij' : (i : ℝ) < j := by exact_mod_cast hij
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

variable (o) (R : Type*) [CommRing R] (A : Rˣ)

open Classical in
/-- The skein of a chord diagram: that of a link of its standard layout. -/
def diagramSkein (G : BandData F) (l : List (Port (Fin G.numEdges) × Port (Fin G.numEdges))) :
    SkeinAlgebra o R A :=
  if h : ∃ L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval),
      L.support = G.supportSet I (G.rankLayout l) l then
    SkeinAlgebra.mk o R A h.choose
  else 0

variable [T2Space F] (hG : IsBandGraph o G)
include hG

/-- The skein of a diagram is that of the link of any admissible layout. -/
theorem diagramSkein_eq (hl : IsState G.sideDisc l) (hΛ : G.IsAdmissible Λ l)
    {L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)}
    (hL : L.support = G.supportSet I Λ l) :
    diagramSkein o R A G l = SkeinAlgebra.mk o R A L := by
  have hr := hG.isAdmissible_rankLayout hl
  have h := exists_link (I := I) hG hl hr
  rw [diagramSkein, dif_pos h]
  exact SkeinAlgebra.mk_eq_of_isIsotopic o R A
    (isIsotopic_of_isAdmissible hG hl hr hΛ h.choose_spec hL)

omit hG [T2Space F] [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- The framed points depend only on the ports and the mates. -/
lemma supportSet_congr (he : ∀ p, p ∈ ends l ↔ p ∈ ends m) (hm : mate l = mate m) :
    G.supportSet I Λ l = G.supportSet I Λ m := by
  have hc : G.chordPoint I Λ l = G.chordPoint I Λ m := by
    funext p τ
    simp only [chordPoint, hm]
  have hst : G.strandPoint I Λ l = G.strandPoint I Λ m := by
    funext r τ
    simp only [strandPoint, strandCurve, speed, hm]
  simp only [supportSet, hc, hst, he]

/-- The empty diagram has the skein one. -/
theorem diagramSkein_nil : diagramSkein o R A G [] = 1 := by
  have hs : IsState G.sideDisc ([] : List (Port (Fin G.numEdges) × Port (Fin G.numEdges))) :=
    ⟨by simp, by simp, by simp⟩
  rw [diagramSkein_eq o R A hG hs (hG.isAdmissible_rankLayout hs)
    (L := FramedLink.emptyLink _ _) ?_, SkeinAlgebra.one_eq_mk]
  simp [supportSet, FramedLink.support, FramedLink.emptyLink]

/-- Turning a chord round does not change the skein. -/
theorem diagramSkein_flip (pre : List (Port (Fin G.numEdges) × Port (Fin G.numEdges)))
    (a b : Port (Fin G.numEdges)) (post : List (Port (Fin G.numEdges) × Port (Fin G.numEdges)))
    (hs : IsState G.sideDisc (pre ++ (a, b) :: post)) :
    diagramSkein o R A G (pre ++ (b, a) :: post) = diagramSkein o R A G (pre ++ (a, b) :: post) :=
        by
  have he : (ends (pre ++ (a, b) :: post)).Perm (ends (pre ++ (b, a) :: post)) := by
    simpa using List.Perm.append_left (ends pre) (List.Perm.swap b a (ends post))
  have hs' : IsState G.sideDisc (pre ++ (b, a) :: post) := by
    refine hs.of_ends_perm he fun c hc => ?_
    simp only [List.mem_append, List.mem_cons] at hc
    rcases hc with hc | rfl | hc
    · exact hs.disc_eq c (by simp [hc])
    · exact (hs.disc_eq (a, b) (by simp)).symm
    · exact hs.disc_eq c (by simp [hc])
  have hadm := hG.isAdmissible_rankLayout hs
  obtain ⟨L, hL⟩ := exists_link (I := I) hG hs hadm
  have hadm' : G.IsAdmissible (G.rankLayout (pre ++ (a, b) :: post)) (pre ++ (b, a) :: post) :=
    hadm.of_forall₂ (List.rel_append (List.forall₂_same.2 fun x _ => .inl rfl)
      (.cons (.inr rfl) (List.forall₂_same.2 fun x _ => .inl rfl)))
  rw [diagramSkein_eq o R A hG hs hadm hL, diagramSkein_eq o R A hG hs' hadm' (L := L) ?_]
  rw [hL]
  refine supportSet_congr (fun p => he.mem_iff) (mate_congr fun p q => ?_)
  simp only [List.mem_append, List.mem_cons, Prod.mk.injEq]
  tauto

/-- Exchanging neighbouring chords that do not cross does not change the skein. -/
theorem diagramSkein_swap {pre post : List (Port (Fin G.numEdges) × Port (Fin G.numEdges))}
    {x y : Port (Fin G.numEdges) × Port (Fin G.numEdges)}
    (hs : IsState G.sideDisc (pre ++ x :: y :: post)) (hxy : ¬Cross G.sidePos x y) :
    diagramSkein o R A G (pre ++ y :: x :: post) = diagramSkein o R A G (pre ++ x :: y :: post) :=
        by
  have hp : (pre ++ x :: y :: post).Perm (pre ++ y :: x :: post) :=
    (List.Perm.swap y x post).append_left pre
  have hs' := hs.perm hp
  have hne : [x.1, x.2, y.1, y.2].Nodup := by
    refine hs.nodup.sublist ?_
    rw [ends_append, ends_cons, ends_cons]
    exact List.sublist_append_of_sublist_right (List.sublist_append_left [x.1, x.2, y.1, y.2] _)
  have hyx : ¬Cross G.sidePos y x := fun h => hxy ((crosses_comm
    (x := Prod.map (key G.sidePos) (key G.sidePos) x)
        (y := Prod.map (key G.sidePos) (key G.sidePos) y)
    (by simpa using hne.map (key_injective hG.sidePos_injective))).2 h)
  have hadm := hG.isAdmissible_rankLayout hs
  obtain ⟨L, hL⟩ := exists_link (I := I) hG hs hadm
  rw [diagramSkein_eq o R A hG hs hadm hL,
    diagramSkein_eq o R A hG hs' (hadm.of_swap hyx) (L := L) ?_]
  rw [hL]
  exact supportSet_congr (fun p => (ends_perm hp).mem_iff)
    (mate_congr fun p q => by rw [hp.mem_iff, hp.mem_iff])

omit hG [T2Space F] [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- Relabelling the strands of a diagram relabels its mates. -/
lemma mate_map {β : Type*} {l : List (Port β × Port β)} (f : β → ℕ → ℕ)
    (hl : (ends (l.map (Prod.map (relabel f) (relabel f)))).Nodup) (hl₀ : (ends l).Nodup)
    {p : Port β} (hp : p ∈ ends l) :
    mate (l.map (Prod.map (relabel f) (relabel f))) (relabel f p) = relabel f (mate l p) := by
  obtain ⟨c, hc, h⟩ := exists_chord hl₀ hp
  obtain ⟨m₁, m₂⟩ := mate_of_mem hl (List.mem_map_of_mem (f := Prod.map (relabel f) (relabel f)) hc)
  rcases h with rfl | rfl
  · exact m₁
  · exact m₂

omit hG [T2Space F] [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- The framed points of a relabelled diagram are those of the diagram in the pulled back
layout. -/
lemma supportSet_relabel (hl : IsState G.sideDisc l) (f : Fin G.numEdges → ℕ → ℕ)
    (hnd : (ends (l.map (Prod.map (relabel f) (relabel f)))).Nodup)
    (M : Layout (Fin G.numEdges)) :
    G.supportSet I M (l.map (Prod.map (relabel f) (relabel f))) = G.supportSet I
      ⟨fun r => M.pos (r.1, f r.1 r.2), fun p => M.radius (relabel f p),
        fun r => M.base (r.1, f r.1 r.2), fun p => M.level (relabel f p), M.scale⟩ l := by
  set Λ : Layout (Fin G.numEdges) :=
    ⟨fun r => M.pos (r.1, f r.1 r.2), fun p => M.radius (relabel f p),
      fun r => M.base (r.1, f r.1 r.2), fun p => M.level (relabel f p), M.scale⟩ with hΛ
  have hends : ends (l.map (Prod.map (relabel f) (relabel f))) = (ends l).map (relabel f) := by
    simp [ends, List.map_flatMap, List.flatMap_map]
  have hmate : ∀ p ∈ ends l, mate (l.map (Prod.map (relabel f) (relabel f))) (relabel f p) =
      relabel f (mate l p) := fun p hp => mate_map f hnd hl.nodup hp
  have hside : ∀ p : Port (Fin G.numEdges), side (relabel f p) = side p := fun p => rfl
  have hy : ∀ p, G.portHeight M (relabel f p) = G.portHeight Λ p := fun p => rfl
  have hfoot : ∀ p, G.foot M (relabel f p) = G.foot Λ p := fun p => by
    simp only [foot, hside, hy]
  have hout : ∀ p, G.outward (relabel f p) = G.outward p := fun p => by simp only [outward, hside]
  have hrad : ∀ p : Port (Fin G.numEdges), M.radius (relabel f p) = Λ.radius p := fun p => rfl
  have hbase : ∀ p : Port (Fin G.numEdges), M.base (relabel f p).1 = Λ.base p.1 := fun p => rfl
  have hlevel : ∀ p, M.level (relabel f p) = Λ.level p := fun p => rfl
  have hspeed : ∀ p ∈ ends l,
      G.speed M (l.map (Prod.map (relabel f) (relabel f))) (relabel f p) = G.speed Λ l p :=
    fun p hp => by simp only [speed, hmate p hp, hfoot, hrad]
  have hchord : ∀ p ∈ ends l,
      G.chordPoint I M (l.map (Prod.map (relabel f) (relabel f))) (relabel f p) =
        G.chordPoint I Λ l p := fun p hp => by
    funext τ
    simp only [chordPoint, chordHeight, chordCurve, hmate p hp, hfoot, hout, hrad, hside, hbase,
      hlevel]
    rfl
  have hstrand : ∀ p ∈ ends l,
      G.strandPoint I M (l.map (Prod.map (relabel f) (relabel f))) (relabel f p).1 =
        G.strandPoint I Λ l p.1 := fun p hp => by
    funext τ
    have h1 := hspeed _ (G.mem_both hl hp false)
    have h2 := hspeed _ (G.mem_both hl hp true)
    simp only [relabel] at h1 h2
    simp only [strandPoint, strandCurve, relabel, h1, h2]
    simp only [hΛ]
  simp only [supportSet]
  ext v
  simp only [mem_iUnion, hends, List.mem_map]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, hv⟩
    rw [hchord p hp, hstrand p hp] at hv
    exact ⟨p, hp, hv⟩
  · rintro ⟨p, hp, hv⟩
    refine ⟨_, ⟨p, hp, rfl⟩, ?_⟩
    rwa [hchord p hp, hstrand p hp]

omit [T2Space F] in
/-- Renaming the strands of each band in their order keeps the crossings. -/
lemma cross_relabel (hl : IsState G.sideDisc l) (f : Fin G.numEdges → ℕ → ℕ)
    (hf : ∀ b, StrictMonoOn (f b) {j | ((b, j), false) ∈ ends l})
    {x : Port (Fin G.numEdges) × Port (Fin G.numEdges)} (hx : x ∈ l)
    {y : Port (Fin G.numEdges) × Port (Fin G.numEdges)} (hy : y ∈ l) :
    Cross G.sidePos (Prod.map (relabel f) (relabel f) x) (Prod.map (relabel f) (relabel f) y) ↔
      Cross G.sidePos x y := by
  have hmem : ∀ {r : Fin G.numEdges × ℕ} {b : Bool}, (r, b) ∈ ends l →
      r.2 ∈ {j | ((r.1, j), false) ∈ ends l} := fun {r b} h => G.mem_both hl h false
  have hlt : ∀ p ∈ ends l, ∀ q ∈ ends l,
      key G.sidePos (relabel f p) < key G.sidePos (relabel f q) ↔
        key G.sidePos p < key G.sidePos q := by
    rintro ⟨⟨e, i⟩, b⟩ hp ⟨⟨e', j⟩, b'⟩ hq
    simp only [key, side, relabel, Prod.Lex.toLex_lt_toLex]
    refine or_congr Iff.rfl (and_congr_right fun heq => ?_)
    obtain ⟨rfl, rfl⟩ : e = e' ∧ b = b' := Prod.mk.inj (hG.sidePos_injective heq)
    cases b <;> simp [(hf e).lt_iff_lt (hmem hp) (hmem hq), (hf e).lt_iff_lt (hmem hq) (hmem hp)]
  obtain ⟨a₁, a₂⟩ := mem_ends_of_mem hx
  obtain ⟨b₁, b₂⟩ := mem_ends_of_mem hy
  simp only [Cross, Crosses, Between, Prod.map_fst, Prod.map_snd, hlt _ a₁ _ b₁, hlt _ b₁ _ a₂,
    hlt _ a₂ _ b₁, hlt _ b₁ _ a₁, hlt _ a₁ _ b₂, hlt _ b₂ _ a₂, hlt _ a₂ _ b₂, hlt _ b₂ _ a₁]

/-- Renaming the strands of each band in their order does not change the skein. -/
theorem diagramSkein_relabel (hl : IsState G.sideDisc l) (f : Fin G.numEdges → ℕ → ℕ)
    (hf : ∀ b, StrictMonoOn (f b) {j | ((b, j), false) ∈ ends l}) :
    diagramSkein o R A G (l.map (Prod.map (relabel f) (relabel f))) = diagramSkein o R A G l := by
  set g : Port (Fin G.numEdges) × Port (Fin G.numEdges) → _ := Prod.map (relabel f) (relabel f)
  have hends : ends (l.map g) = (ends l).map (relabel f) := by
    simp [ends, g, List.map_flatMap, List.flatMap_map]
  have hmem : ∀ {r : Fin G.numEdges × ℕ} {b : Bool}, (r, b) ∈ ends l →
      r.2 ∈ {j | ((r.1, j), false) ∈ ends l} := fun {r b} h => by
    cases b
    · exact h
    · exact hl.partner_mem _ h
  have hinj : ∀ p ∈ ends l, ∀ q ∈ ends l, relabel f p = relabel f q → p = q := by
    rintro ⟨⟨e, i⟩, b⟩ hp ⟨⟨e', j⟩, b'⟩ hq h
    simp only [relabel, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, h⟩, rfl⟩ := h
    obtain rfl : i = j := (hf e).injOn (hmem hp) (hmem hq) h
    rfl
  have hnd : (ends (l.map g)).Nodup := hends ▸ hl.nodup.map_on hinj
  have hs : IsState G.sideDisc (l.map g) := by
    refine ⟨hnd, fun p hp => ?_, fun c hc => ?_⟩
    · rw [hends, List.mem_map] at hp ⊢
      obtain ⟨q, hq, rfl⟩ := hp
      exact ⟨partner q, hl.partner_mem q hq, rfl⟩
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
      exact hl.disc_eq d hd
  obtain ⟨M, hadm⟩ : ∃ M, G.IsAdmissible M (l.map g) := ⟨_, hG.isAdmissible_rankLayout hs⟩
  obtain ⟨L, hL⟩ := exists_link (I := I) hG hs hadm
  let Λ : Layout (Fin G.numEdges) :=
    ⟨fun r => M.pos (r.1, f r.1 r.2), fun p => M.radius (relabel f p),
      fun r => M.base (r.1, f r.1 r.2), fun p => M.level (relabel f p), M.scale⟩
  have hin : ∀ p ∈ ends l, relabel f p ∈ ends (l.map g) := fun p hp =>
    hends ▸ List.mem_map_of_mem hp
  have hcross := fun x hx y hy => cross_relabel o hG hl f hf (x := x) hx (y := y) hy
  have hΛ : G.IsAdmissible Λ l :=
    ⟨fun p hp => hadm.pos_le _ (hin p hp), fun p hp => hadm.radius_pos _ (hin p hp),
      fun p hp => hadm.radius_le _ (hin p hp),
      fun p hp q hq e hlt => hadm.separated _ (hin p hp) _ (hin q hq) e (by
        obtain ⟨⟨b, i⟩, c⟩ := p
        obtain ⟨⟨b', j⟩, c'⟩ := q
        obtain rfl : b = b' := e
        exact hf b (hmem hp) (hmem hq) hlt),
      fun c hc => hadm.base_eq _ (List.mem_map_of_mem hc),
      fun c hc => hadm.level_eq _ (List.mem_map_of_mem hc),
      fun p hp => hadm.base_mem _ (hin p hp), fun p hp => hadm.top_mem _ (hin p hp),
      hadm.scale_pos, by
        refine (List.pairwise_map.1 hadm.order).imp_of_mem fun {x y} hx hy h hc => ?_
        exact h ((hcross x hx y hy).2 hc)⟩
  rw [diagramSkein_eq o R A hG hs hadm hL, diagramSkein_eq o R A hG hl hΛ (L := L) ?_]
  rw [hL]
  exact supportSet_relabel hl f hnd M

omit hG [T2Space F] [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- An affine push of the thickening acts on a vertical point through its height and length. -/
lemma tangentMap_vmap_verticalPoint (J : Subinterval) (x : F) {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1)
    (w : ℝ) :
    tangentMap (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (J.vmap F) (verticalPoint I x z w) =
      verticalPoint I x (J.lo + (J.hi - J.lo) * z) ((J.hi - J.lo) * w) := by
  have hz' : J.lo + (J.hi - J.lo) * z ∈ Ioo (0 : ℝ) 1 := (J.toFun ⟨z, hz⟩).2
  unfold verticalPoint
  rw [dif_pos hz, dif_pos hz']
  exact tangentMap_vmap_vertical J x ⟨z, hz⟩ w

/-- The skein of one diagram above another is the product of their skeins. -/
theorem diagramSkein_append (hl : IsState G.sideDisc l) (hm : IsState G.sideDisc m)
    (hlm : IsState G.sideDisc (l ++ m)) :
    diagramSkein o R A G (l ++ m) = diagramSkein o R A G l * diagramSkein o R A G m := by
  classical
  have hadm := hG.isAdmissible_rankLayout hlm
  set Λ := G.rankLayout (l ++ m)
  have hΛl := hadm.sublist (List.sublist_append_left l m)
  have hΛm := hadm.sublist (List.sublist_append_right l m)
  obtain ⟨L, hL⟩ := exists_link (I := I) hG hl hΛl
  obtain ⟨K, hK⟩ := exists_link (I := I) hG hm hΛm
  rw [diagramSkein_eq o R A hG hl hΛl hL, diagramSkein_eq o R A hG hm hΛm hK,
    SkeinAlgebra.mk_mul_mk]
  let up : Fin G.numEdges × ℕ → Prop := fun r => (r, false) ∈ ends l
  have hnd : (ends l ++ ends m).Nodup := ends_append l m ▸ hlm.nodup
  have hup : ∀ p ∈ ends l, up p.1 := fun p hp => G.mem_both hl hp false
  have hdown : ∀ p ∈ ends m, ¬up p.1 := fun p hp h =>
    List.disjoint_of_nodup_append hnd h (G.mem_both hm hp false)
  let M : Layout (Fin G.numEdges) :=
    ⟨Λ.pos, Λ.radius, fun r => if up r then 1 / 2 + Λ.base r / 2 else Λ.base r / 2,
      fun p => Λ.level p / 2, Λ.scale / 2⟩
  have hdisj : ∀ c ∈ l, ∀ d ∈ m, c ≠ d := fun c hc d hd e =>
    List.disjoint_of_nodup_append hnd (mem_ends_of_mem hc).1 (e ▸ (mem_ends_of_mem hd).1)
  have hbase : ∀ c ∈ l ++ m, up c.1.1 ↔ up c.2.1 := fun c hc => by
    rcases List.mem_append.1 hc with hc | hc
    · exact iff_of_true (hup _ (mem_ends_of_mem hc).1) (hup _ (mem_ends_of_mem hc).2)
    · exact iff_of_false (hdown _ (mem_ends_of_mem hc).1) (hdown _ (mem_ends_of_mem hc).2)
  have hM : G.IsAdmissible M (l ++ m) := by
    refine ⟨hadm.pos_le, hadm.radius_pos, hadm.radius_le, hadm.separated, fun c hc => ?_,
      fun c hc => by simp only [M, hadm.level_eq c hc], fun p hp => ?_, fun p hp => ?_,
      half_pos hadm.scale_pos, ?_⟩
    · simp only [M, hbase c hc, hadm.base_eq c hc]
    · obtain ⟨h1, h2⟩ := hadm.base_mem p hp
      simp only [M, mem_Ioo]
      split_ifs <;> constructor <;> linarith
    · obtain ⟨h1, h2⟩ := hadm.top_mem p hp
      simp only [M, mem_Ioo]
      split_ifs <;> constructor <;> linarith
    · refine List.pairwise_append.2 ⟨?_, ?_, fun x hx y hy hc => ?_⟩
      · refine hΛl.order.imp_of_mem fun {x y} hx hy h hc => ?_
        obtain ⟨h1, h2⟩ := h hc
        simp only [M, if_pos (hup _ (mem_ends_of_mem hx).1), if_pos (hup _ (mem_ends_of_mem hy).1)]
        constructor <;> linarith
      · refine hΛm.order.imp_of_mem fun {x y} hx hy h hc => ?_
        obtain ⟨h1, h2⟩ := h hc
        simp only [M, if_neg (hdown _ (mem_ends_of_mem hx).1),
          if_neg (hdown _ (mem_ends_of_mem hy).1)]
        constructor <;> linarith
      · obtain ⟨h1, h2⟩ := (List.pairwise_append.1 hadm.order).2.2 x hx y hy hc
        simp only [M, if_pos (hup _ (mem_ends_of_mem hx).1),
          if_neg (hdown _ (mem_ends_of_mem hy).1)]
        constructor <;> linarith
  refine diagramSkein_eq o R A hG hlm hM ?_
  -- the stack is the diagram with its two halves in the two halves of the thickening
  have part : ∀ (n : List (Port (Fin G.numEdges) × Port (Fin G.numEdges))) (J : Subinterval),
      IsState G.sideDisc n → G.IsAdmissible Λ n → (∀ c ∈ n, c ∈ l ++ m) →
      J.hi - J.lo = 1 / 2 → (∀ p ∈ ends n, M.base p.1 = J.lo + Λ.base p.1 / 2) →
      tangentMap (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (J.vmap F) '' G.supportSet I Λ n =
        ⋃ p ∈ ends n, G.chordPoint I M (l ++ m) p '' Icc 0 1 ∪
          G.strandPoint I M (l ++ m) p.1 '' Icc 0 1 := by
    intro n J hn hΛn hsub hJ hb
    have hmate : ∀ p ∈ ends n, mate (l ++ m) p = mate n p := fun p hp => by
      obtain ⟨c, hc, h⟩ := exists_chord hn.nodup hp
      obtain ⟨m₁, m₂⟩ := mate_of_mem hlm.nodup (hsub c hc)
      rcases h with rfl | rfl
      exacts [m₁, m₂]
    simp only [supportSet, image_iUnion, image_union, image_image]
    refine iUnion₂_congr fun p hp => congr (congrArg _ ?_) ?_
    · refine image_congr fun τ _ => ?_
      rw [chordPoint, tangentMap_vmap_verticalPoint J _ (hΛn.chordHeight_mem hp _), hJ, chordPoint,
        hmate p hp]
      have hc : ∀ q, G.chordCurve M p q = G.chordCurve Λ p q := fun q => rfl
      rw [hc, chordHeight, chordHeight, hb p hp]
      simp only [M]
      congr 1
      · ring
      · ring
    · refine image_congr fun τ _ => ?_
      have h1 : G.speed M (l ++ m) (p.1, false) = G.speed Λ n (p.1, false) := by
        simp only [speed, hmate _ (G.mem_both hn hp false)]; rfl
      have h2 : G.speed M (l ++ m) (p.1, true) = G.speed Λ n (p.1, true) := by
        simp only [speed, hmate _ (G.mem_both hn hp true)]; rfl
      rw [strandPoint, tangentMap_vmap_verticalPoint J _ (hΛn.base_mem p hp), hJ, strandPoint,
        strandCurve, strandCurve, h1, h2, hb p hp]
      simp only [M]
      congr 1
      · ring
      · ring
  have e₁ := part l upperHalf hl hΛl (fun c hc => List.mem_append_left _ hc)
    (by simp only [upperHalf]; norm_num) fun p hp => by simp [M, hup p hp, upperHalf]
  have e₂ := part m lowerHalf hm hΛm (fun c hc => List.mem_append_right _ hc)
    (by simp only [lowerHalf]; norm_num) fun p hp => by simp [M, hdown p hp, lowerHalf]
  rw [← raise_eq_vmap] at e₁
  rw [← lower_eq_vmap] at e₂
  rw [FramedLink.stack, FramedLink.support_union, FramedLink.support_map, FramedLink.support_map,
    hL, hK, e₁, e₂]
  simp only [supportSet, ends_append, List.mem_append, iUnion_or, iUnion_union_distrib]
  exact union_union_union_comm ..

end Canon.Skein.BandModel
