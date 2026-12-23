import Canon.Other.Proofs.Lemmas.Skein.BandModel.Walk
import Canon.Other.Proofs.Lemmas.Skein.Layers.BandStrip

/-!
# The two sides of a middle line

Next to every continued middle line of a band graph there are two connected regions that meet no
middle line and no middle point of a square, and together with the line they are a neighbourhood
of each of its points other than the ends.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein.BandModel

namespace BandData

variable {F : Type*} (G : BandData F)

/-- The middle lines and the middle points of the squares. -/
def skeleton : Set F := range G.center ∪ ⋃ e, G.edgeTrace e

/-- The region of the strip of a band on one side of its middle line, narrowing in the squares. -/
def sideCell (e : Fin G.numEdges) (above : Bool) : Set Plane :=
  {p | -1 < p 0 ∧ p 0 < G.length e + 1 ∧ (0 < bif above then p 1 else -p 1) ∧
    |p 1| < 1 / 2 ∧ |p 1| < 1 + p 0 ∧ |p 1| < G.length e + 1 - p 0}

/-- A side region is convex. -/
lemma convex_sideCell (e : Fin G.numEdges) (above : Bool) : Convex ℝ (G.sideCell e above) := by
  rintro p ⟨p1, p2, p3, p4, p5, p6⟩ q ⟨q1, q2, q3, q4, q5, q6⟩ a b ha hb hab
  have hmix : ∀ {x y : ℝ}, 0 < x → 0 < y → 0 < a * x + b * y := fun hx hy =>
    convex_Ioi (0 : ℝ) (mem_Ioi.2 hx) (mem_Ioi.2 hy) ha hb hab
  have habs : |a * p 1 + b * q 1| ≤ a * |p 1| + b * |q 1| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have e0 : (a • p + b • q) 0 = a * p 0 + b * q 0 := rfl
  have e1 : (a • p + b • q) 1 = a * p 1 + b * q 1 := rfl
  obtain rfl : b = 1 - a := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [e0, e1]
  · nlinarith [hmix (sub_pos.2 p1) (sub_pos.2 q1)]
  · nlinarith [hmix (sub_pos.2 p2) (sub_pos.2 q2)]
  · cases above <;> simp only [cond_true, cond_false] at p3 q3 ⊢
    · linarith [hmix p3 q3]
    · exact hmix p3 q3
  · nlinarith [hmix (sub_pos.2 p4) (sub_pos.2 q4)]
  · nlinarith [hmix (sub_pos.2 p5) (sub_pos.2 q5)]
  · nlinarith [hmix (sub_pos.2 p6) (sub_pos.2 q6)]

/-- A side region lies in the strip and off the middle line. -/
lemma sideCell_subset {e : Fin G.numEdges} {above : Bool} :
    G.sideCell e above ⊆ G.strip e ∩ {p | p 1 ≠ 0} := by
  rintro p ⟨h1, h2, h3, h4, -, -⟩
  refine ⟨⟨⟨h1.le, h2.le⟩, h4.le⟩, fun h => ?_⟩
  cases above <;> simp [h] at h3

end BandData

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {o : ManifoldOrientation I F} {G : BandData F}

omit [TopologicalSpace F] in
/-- A point strictly between the axes of a turned frame is no point of an axis. -/
private lemma quarterTurn_ne {k k' : Fin 4} {u v u' : ℝ} (hv : v ≠ 0) (hvu : |v| < u) :
    quarterTurn k !₂[u, v] ≠ quarterTurn k' !₂[u', 0] := by
  intro h
  have h0 := congrArg (fun p : Plane => p 0) h
  have h1 := congrArg (fun p : Plane => p 1) h
  obtain ⟨a, b⟩ := abs_lt.1 hvu
  fin_cases k <;> fin_cases k' <;> simp [quarterTurn] at h0 h1 <;>
    first
      | exact hv h1
      | exact hv h0
      | linarith

/-- A side region meets no middle line and no middle point. -/
lemma IsBandGraph.mapsTo_sideCell (hG : IsBandGraph o G) (e : Fin G.numEdges) (above : Bool) :
    MapsTo (G.stripMap e) (G.sideCell e above) G.skeletonᶜ := by
  rintro p hp hT
  obtain ⟨hs, hp1⟩ := G.sideCell_subset hp
  obtain ⟨-, -, -, h12, hl0, hl1⟩ := hp
  have hl := hG.one_le_length e
  have hm : (0 ≤ p 0 ∧ p 0 ≤ G.length e) → p ∈ bandBox (G.length e) := fun h =>
    ⟨by linarith [h.1], by linarith [h.2], hs.2.trans_lt (by norm_num)⟩
  have hw : ∀ x : ℝ, |G.width * x| ≤ |x| := fun x => by
    rw [abs_mul, abs_of_pos hG.width_pos]
    exact mul_le_of_le_one_left (abs_nonneg _) (hG.width_le.trans (by norm_num))
  have hwp : G.width * p 1 ≠ 0 := mul_ne_zero hG.width_pos.ne' hp1
  -- in a square the point is between the axes
  have hsq : ∀ v z, z ∈ vertexSquare → (∃ k u, z = quarterTurn k !₂[u, 0]) →
      G.stripMap e p ≠ G.disc v z := by
    rintro v z hz ⟨k, u, rfl⟩ h
    by_cases h0 : p 0 ≤ 0
    · rw [hG.stripMap_eq_disc hs (b := false) h0] at h
      exact quarterTurn_ne hwp (show |G.width * p 1| < 1 + p 0 from (hw _).trans_lt hl0)
        (hG.square_eq (hG.endPort_mem hs (b := false) h0) hz h).2
    by_cases h1 : G.length e ≤ p 0
    · rw [hG.stripMap_eq_disc hs (b := true) h1] at h
      exact quarterTurn_ne (v := -(G.width * p 1)) (neg_ne_zero.2 hwp)
        (show |-(G.width * p 1)| < 1 + (G.length e - p 0) by
          rw [abs_neg]; linarith [(hw (p 1))])
        (hG.square_eq (hG.endPort_mem hs (b := true) h1) hz h).2
    have hmb := hm ⟨by linarith, by linarith⟩
    rw [hG.stripMap_eq_band hmb] at h
    rcases hG.band_square e v p hmb ⟨_, hz, h.symm⟩ with ⟨h', -⟩ | ⟨h', -⟩
    exacts [h0 h', h1 h']
  rcases hT with ⟨v, hv⟩ | hT
  · refine hsq v 0 (by simp [vertexSquare]) ⟨0, 0, ?_⟩ hv.symm
    ext i; fin_cases i <;> simp [quarterTurn]
  obtain ⟨e', he'⟩ := mem_iUnion.1 hT
  obtain ⟨t, ht, he'⟩ := he'
  rw [G.edgePoint_eq_stripMap] at he'
  have hl' := hG.one_le_length e'
  have hts : (!₂[t, 0] : Plane) ∈ G.strip e' := ⟨by simpa using ht, by simp⟩
  by_cases ht0 : t ≤ 0
  · rw [hG.stripMap_eq_disc hts (b := false) (by simpa using ht0)] at he'
    refine hsq _ _ (hG.endPort_mem hts (b := false) (by simpa using ht0))
      ⟨G.srcSide e', 1 + t, ?_⟩ he'.symm
    simp [BandData.endPort, outPort]
  by_cases ht1 : G.length e' ≤ t
  · rw [hG.stripMap_eq_disc hts (b := true) (by simpa using ht1)] at he'
    refine hsq _ _ (hG.endPort_mem hts (b := true) (by simpa using ht1))
      ⟨G.tgtSide e', 1 + (G.length e' - t), ?_⟩ he'.symm
    simp [BandData.endPort, inPort]
  have hmt : (!₂[t, 0] : Plane) ∈ bandBox (G.length e') :=
    ⟨by simp; linarith, by simp; linarith, by simp⟩
  rw [hG.stripMap_eq_band hmt] at he'
  by_cases h0 : p 0 ≤ 0
  · rw [hG.stripMap_eq_disc hs (b := false) h0] at he'
    rcases hG.band_square e' _ _ hmt ⟨_, hG.endPort_mem hs (b := false) h0, he'.symm⟩ with
      ⟨h', -⟩ | ⟨h', -⟩ <;> simp at h'
    exacts [ht0 h', ht1 h']
  by_cases h1 : G.length e ≤ p 0
  · rw [hG.stripMap_eq_disc hs (b := true) h1] at he'
    rcases hG.band_square e' _ _ hmt ⟨_, hG.endPort_mem hs (b := true) h1, he'.symm⟩ with
      ⟨h', -⟩ | ⟨h', -⟩ <;> simp at h'
    exacts [ht0 h', ht1 h']
  have hmb := hm ⟨by linarith, by linarith⟩
  rw [hG.stripMap_eq_band hmb] at he'
  by_cases hee : e' = e
  · subst hee
    exact hp1 (by simpa using (congrArg (fun q : Plane => q 1)
      ((hG.band_patch e').injOn hmt hmb he')).symm)
  · exact (hG.band_disjoint hee).notMem_of_mem_left (mem_image_of_mem _ hmt)
      (he' ▸ mem_image_of_mem _ hmb)

/-- A continued middle line with its two sides is a neighbourhood of each point between its
ends. -/
lemma IsBandGraph.image_sideCell_mem_nhds [I.Boundaryless] (hG : IsBandGraph o G)
    (e : Fin G.numEdges) {t : ℝ} (ht : t ∈ Ioo (-1) (G.length e + 1)) :
    G.stripMap e '' (G.sideCell e true ∪ G.sideCell e false ∪
        {p | p 0 ∈ Icc (-1) (G.length e + 1) ∧ p 1 = 0}) ∈ 𝓝 (G.edgePoint e t) := by
  have hl := hG.one_le_length e
  have hw := hG.width_pos
  set D := G.sideCell e true ∪ G.sideCell e false ∪
    {p | p 0 ∈ Icc (-1) (G.length e + 1) ∧ p 1 = 0}
  set O : Set Plane := {p | -1 < p 0 ∧ p 0 < G.length e + 1 ∧ |p 1| < 1 / 2 ∧
    |p 1| < 1 + p 0 ∧ |p 1| < G.length e + 1 - p 0}
  have hOD : O ⊆ D := by
    rintro p ⟨h1, h2, h3, h4, h5⟩
    rcases lt_trichotomy (p 1) 0 with h | h | h
    · exact .inl (.inr ⟨h1, h2, by simpa using h, h3, h4, h5⟩)
    · exact .inr ⟨⟨h1.le, h2.le⟩, h⟩
    · exact .inl (.inl ⟨h1, h2, h, h3, h4, h5⟩)
  have hOs : O ⊆ G.strip e := fun p hp => ⟨⟨hp.1.le, hp.2.1.le⟩, hp.2.2.1.le⟩
  have hc0 : Continuous fun p : Plane => p 0 := by fun_prop
  have hc1 : Continuous fun p : Plane => |p 1| := by fun_prop
  have hO : IsOpen O := (isOpen_lt continuous_const hc0).inter <|
    (isOpen_lt hc0 continuous_const).inter <| (isOpen_lt hc1 continuous_const).inter <|
      (isOpen_lt hc1 (continuous_const.add hc0)).inter
        (isOpen_lt hc1 (continuous_const.sub hc0))
  have htO : (!₂[t, 0] : Plane) ∈ O :=
    ⟨by simpa using ht.1, by simpa using ht.2, by simp, by simp; linarith [ht.1],
      by simp; linarith [ht.2]⟩
  have hopen : ∀ {s : Set Plane} {f : Plane → F}, IsOpen s → IsPositivePatch o s f → ∀ {z},
      z ∈ s → ∀ {U : Set Plane}, U ∈ 𝓝 z → f '' U ∈ 𝓝 (f z) := fun hs hf z hz U hU => by
    rw [← (map_nhds_and_contMDiffAt_invFunOn hs hf.smooth hf.injOn hz
      (hf.positive z hz).bijective).1]
    exact image_mem_map hU
  rw [G.edgePoint_eq_stripMap]
  by_cases hmid : -(1 / 2) < t ∧ t < G.length e + 1 / 2
  · have hm : (!₂[t, 0] : Plane) ∈ bandBox (G.length e) :=
      ⟨by simpa using hmid.1, by simpa using hmid.2, by simp⟩
    rw [hG.stripMap_eq_band hm]
    refine mem_of_superset (hopen (isOpen_bandBox _) (hG.band_patch e) hm
      (inter_mem (hO.mem_nhds htO) ((isOpen_bandBox _).mem_nhds hm))) ?_
    rintro _ ⟨p, ⟨hp, hpb⟩, rfl⟩
    exact ⟨p, hOD hp, hG.stripMap_eq_band hpb⟩
  -- near the ends the strip is a straight piece of a square
  obtain ⟨b, hb⟩ : ∃ b, bif b then G.length e < t else t < 0 := by
    rcases not_and_or.1 hmid with h | h
    exacts [⟨false, by simp; linarith [not_lt.1 h]⟩, ⟨true, by simp; linarith [not_lt.1 h]⟩]
  set O' : Set Plane := O ∩ {p | bif b then G.length e < p 0 else p 0 < 0}
  have hO' : IsOpen O' := hO.inter (by
    cases b
    exacts [isOpen_lt hc0 continuous_const, isOpen_lt continuous_const hc0])
  let k : Fin 4 := bif b then G.tgtSide e else G.srcSide e
  let g : Plane → Plane := fun z => bif b then
    !₂[G.length e + 1 - quarterTurn (-k) z 0, -(quarterTurn (-k) z 1 / G.width)]
    else !₂[quarterTurn (-k) z 0 - 1, quarterTurn (-k) z 1 / G.width]
  have hgc : Continuous g := by
    have hq : ∀ i, Continuous fun z => quarterTurn (-k) z i := fun i => by
      generalize -k = j
      fin_cases j <;> fin_cases i <;> simp [quarterTurn] <;> fun_prop
    cases b <;> simp only [g, cond_true, cond_false] <;>
      refine (PiLp.continuous_toLp _ _).comp (continuous_pi fun i => ?_) <;> fin_cases i
    exacts [(hq 0).sub continuous_const, (hq 1).div_const _, continuous_const.sub (hq 0),
      ((hq 1).div_const _).neg]
  have hinv : ∀ (j : Fin 4) (z : Plane), quarterTurn (-j) (quarterTurn j z) = z ∧
      quarterTurn j (quarterTurn (-j) z) = z := fun j z => by
    fin_cases j <;> constructor <;> ext i <;> fin_cases i <;> simp [quarterTurn]
  have hright : ∀ z, G.endPort e b (g z) = z := fun z => by
    have h := (hinv k z).2
    cases b <;> simp only [g, k, cond_true, cond_false, BandData.endPort, outPort, inPort] at h ⊢
    · conv_rhs => rw [← h]
      congr 1
      ext i; fin_cases i <;> simp
      field_simp
    · conv_rhs => rw [← h]
      congr 1
      ext i; fin_cases i
      · simp; ring
      · simp; field_simp
  have hleft : g (G.endPort e b !₂[t, 0]) = !₂[t, 0] := by
    cases b <;> simp only [g, k, cond_true, cond_false, BandData.endPort, outPort, inPort,
      (hinv _ _).1] <;> ext i <;> fin_cases i
      <;> simp
    all_goals ring
  have htO' : (!₂[t, 0] : Plane) ∈ O' := ⟨htO, by cases b <;> simpa using hb⟩
  have hbeyond : ∀ p ∈ O', bif b then G.length e ≤ p 0 else p 0 ≤ 0 := fun p hp => by
    cases b <;> simpa using (show _ from le_of_lt hp.2)
  rw [hG.stripMap_eq_disc (hOs htO) (hbeyond _ htO')]
  refine mem_of_superset (hopen isOpen_vertexBox (hG.disc_patch _)
    (vertexSquare_subset_vertexBox (hG.endPort_mem (hOs htO) (hbeyond _ htO')))
    ((hO'.preimage hgc).mem_nhds (by rw [mem_preimage, hleft]; exact htO'))) ?_
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨g z, hOD hz.1, by rw [hG.stripMap_eq_disc (hOs hz.1) (hbeyond _ hz), hright]⟩

end Canon.Skein.BandModel
