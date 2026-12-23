import Canon.Other.Proofs.Lemmas.Skein.BandModel.LayoutLink
import Canon.Other.Proofs.Lemmas.Skein.Layers.AvoidingGraph
import Canon.Other.Proofs.Lemmas.Skein.Layers.BesideChart
import Canon.Other.Proofs.Lemmas.Skein.Layers.ChartPath

/-!
# A band continued into its squares

A band and the straight strips that continue it to the middle points of its two squares are the
image of one strip of the plane, which meets a point beside the middle line of a band only there.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Skein.BandModel

namespace BandData

variable {F : Type*} (G : BandData F)

/-- The end of a continued band at the middle point of one of its squares. -/
def endPoint (e : Fin G.numEdges) (b : Bool) : Plane := !₂[bif b then G.length e + 1 else -1, 0]

/-- The coordinates of a point of a continued band in one of its squares. -/
def endPort (e : Fin G.numEdges) (b : Bool) (p : Plane) : Plane :=
  bif b then inPort (G.tgtSide e) G.width (G.length e) p else outPort (G.srcSide e) G.width p

/-- A band continued into its squares. -/
def stripMap (e : Fin G.numEdges) (p : Plane) : F :=
  if p 0 < 0 then G.disc (G.src e) (G.endPort e false p)
  else if p 0 ≤ G.length e then G.band e p
  else G.disc (G.tgt e) (G.endPort e true p)

/-- The strip of a continued band, half as wide as the band. -/
def strip (e : Fin G.numEdges) : Set Plane :=
  {p | p 0 ∈ Icc (-1) (G.length e + 1) ∧ |p 1| ≤ 1 / 2}

/-- The part of the strip around the middle line. -/
def middleStrip (e : Fin G.numEdges) : Set Plane := G.strip e ∩ {p | |p 1| ≤ 1 / 8}

/-- The strip is convex. -/
lemma convex_strip (e : Fin G.numEdges) : Convex ℝ (G.strip e) := by
  intro p hp q hq a b ha hb hab
  refine ⟨?_, abs_le.2 ?_⟩
  · simpa using convex_Icc _ _ hp.1 hq.1 ha hb hab
  · simpa using convex_Icc (-(1 / 2) : ℝ) (1 / 2) (abs_le.1 hp.2) (abs_le.1 hq.2) ha hb hab

/-- The middle strip is convex. -/
lemma convex_middleStrip (e : Fin G.numEdges) : Convex ℝ (G.middleStrip e) := by
  refine (G.convex_strip e).inter fun p hp q hq a b ha hb hab => ?_
  refine mem_ofPred.2 (abs_le.2 ?_)
  simpa using convex_Icc (-(1 / 8) : ℝ) (1 / 8) (abs_le.1 hp) (abs_le.1 hq) ha hb hab

/-- A continued band leads to the middle points of its squares. -/
lemma endPort_endPoint (e : Fin G.numEdges) (b : Bool) : G.endPort e b (G.endPoint e b) = 0 := by
  have h : ∀ k, quarterTurn k !₂[(0 : ℝ), 0] = 0 := fun k => by
    fin_cases k <;> ext i <;> fin_cases i <;> simp [quarterTurn]
  cases b <;> simp [endPort, endPoint, inPort, outPort, h]

/-- The middle line continued is the middle of the strip. -/
lemma edgePoint_eq_stripMap (e : Fin G.numEdges) (t : ℝ) :
    G.edgePoint e t = G.stripMap e !₂[t, 0] := by
  simp [edgePoint, stripMap, endPort, inPort, outPort]

/-- The coordinates in a square depend continuously on the point. -/
lemma continuous_endPort (e : Fin G.numEdges) (b : Bool) : Continuous (G.endPort e b) := by
  have hq : ∀ (k : Fin 4) (u v : Plane → ℝ), Continuous u → Continuous v →
      Continuous fun p => quarterTurn k !₂[u p, v p] := fun k u v hu hv => by
    fin_cases k <;> simp only [quarterTurn] <;> refine (PiLp.continuous_toLp _ _).comp ?_ <;>
      refine continuous_pi fun i => ?_ <;> fin_cases i <;> simp <;> fun_prop
  cases b <;> exact hq _ _ _ (by fun_prop) (by fun_prop)

end BandData

open BandData

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {o : ManifoldOrientation I F} {G : BandData F} (hG : IsBandGraph o G)
include hG

/-- Beyond the end of a band a point of the strip lies in the square. -/
lemma IsBandGraph.endPort_mem {e : Fin G.numEdges} {p : Plane} (hp : p ∈ G.strip e) {b : Bool}
    (hb : bif b then G.length e ≤ p 0 else p 0 ≤ 0) : G.endPort e b p ∈ vertexSquare := by
  obtain ⟨⟨h0, h1⟩, h2⟩ := hp
  have hw : |G.width * p 1| ≤ 1 := by
    rw [abs_mul, abs_of_pos hG.width_pos]
    nlinarith [hG.width_le, abs_nonneg (p 1)]
  have hk : ∀ (k : Fin 4) (u v : ℝ), |u| ≤ 1 → |v| ≤ 1 → quarterTurn k !₂[u, v] ∈ vertexSquare :=
    fun k u v hu hv i => by fin_cases k <;> fin_cases i <;> simp [quarterTurn, hu, hv]
  cases b
  · simp only [cond_false] at hb
    exact hk _ _ _ (abs_le.2 ⟨by linarith, by linarith⟩) hw
  · simp only [cond_true] at hb
    exact hk _ _ _ (abs_le.2 ⟨by linarith, by linarith⟩) (by rwa [abs_neg])

/-- Beyond the end of a band the continued band is in the chart of the square. -/
lemma IsBandGraph.stripMap_eq_disc {e : Fin G.numEdges} {p : Plane} (hp : p ∈ G.strip e)
    {b : Bool} (hb : bif b then G.length e ≤ p 0 else p 0 ≤ 0) :
    G.stripMap e p = G.disc (G.sideSquare (e, b)) (G.endPort e b p) := by
  have hl := hG.one_le_length e
  have hy : |p 1| < 1 := hp.2.trans_lt (by norm_num)
  cases b
  · simp only [cond_false] at hb
    rcases hb.lt_or_eq with h | h
    · simp [stripMap, h, sideSquare]
    · rw [stripMap, if_neg (by linarith), if_pos (by linarith),
        hG.band_start e p ⟨by linarith, by linarith, hy⟩ (by linarith)]
      rfl
  · simp only [cond_true] at hb
    rcases hb.lt_or_eq with h | h
    · simp [stripMap, not_le.2 h, not_lt.2 (show 0 ≤ p 0 by linarith), sideSquare]
    · rw [stripMap, if_neg (by linarith), if_pos (by linarith),
        hG.band_end e p ⟨by linarith, by linarith, hy⟩ (by linarith)]
      rfl

/-- On its box the continued band is the band. -/
lemma IsBandGraph.stripMap_eq_band {e : Fin G.numEdges} {p : Plane}
    (hp : p ∈ bandBox (G.length e)) : G.stripMap e p = G.band e p := by
  have hl := hG.one_le_length e
  rcases lt_or_ge (p 0) 0 with h | h
  · rw [stripMap, if_pos h, hG.band_start e p hp (by linarith)]
    rfl
  rcases le_or_gt (p 0) (G.length e) with h' | h'
  · rw [stripMap, if_neg (by linarith), if_pos h']
  · rw [stripMap, if_neg (by linarith), if_neg (by linarith), hG.band_end e p hp (by linarith)]
    rfl

/-- A continued band is continuous. -/
lemma IsBandGraph.continuousOn_stripMap (e : Fin G.numEdges) :
    ContinuousOn (G.stripMap e) (G.strip e) := by
  have hl := hG.one_le_length e
  have hcl : IsClosed (G.strip e) :=
    (isClosed_Icc.preimage (by fun_prop : Continuous fun p : Plane => p 0)).inter
      (isClosed_le (by fun_prop : Continuous fun p : Plane => |p 1|) continuous_const)
  have hside : ∀ b, ContinuousOn (G.stripMap e)
      (G.strip e ∩ {p | bif b then G.length e ≤ p 0 else p 0 ≤ 0}) := fun b =>
    ((hG.disc_patch (G.sideSquare (e, b))).smooth.continuousOn.comp
      (G.continuous_endPort e b).continuousOn fun p hp =>
        vertexSquare_subset_vertexBox (hG.endPort_mem hp.1 hp.2)).congr
      fun p hp => hG.stripMap_eq_disc hp.1 hp.2
  have hmid : ContinuousOn (G.stripMap e) (G.strip e ∩ {p | 0 ≤ p 0 ∧ p 0 ≤ G.length e}) := by
    have hsub : G.strip e ∩ {p | 0 ≤ p 0 ∧ p 0 ≤ G.length e} ⊆ bandBox (G.length e) := fun p hp =>
      ⟨by linarith [hp.2.1], by linarith [hp.2.2], hp.1.2.trans_lt (by norm_num)⟩
    exact ((hG.band_patch e).smooth.continuousOn.mono hsub).congr
      fun p hp => hG.stripMap_eq_band (hsub hp)
  have hclosed : ∀ b, IsClosed {p : Plane | bif b then G.length e ≤ p 0 else p 0 ≤ 0} := fun b => by
    cases b
    exacts [isClosed_le (by fun_prop) continuous_const, isClosed_le continuous_const (by fun_prop)]
  have hmidc : IsClosed (G.strip e ∩ {p | 0 ≤ p 0 ∧ p 0 ≤ G.length e}) :=
    hcl.inter (show IsClosed ((fun p : Plane => p 0) ⁻¹' Icc 0 (G.length e)) from
      isClosed_Icc.preimage (by fun_prop))
  have h0 := (hside false).union_of_isClosed hmid (hcl.inter (hclosed false)) hmidc
  refine (h0.union_of_isClosed (hside true) ((hcl.inter (hclosed false)).union hmidc)
    (hcl.inter (hclosed true))).mono fun p hp => ?_
  rcases le_total (p 0) 0 with h | h
  · exact .inl (.inl ⟨hp, h⟩)
  rcases le_total (p 0) (G.length e) with h' | h'
  · exact .inl (.inr ⟨hp, h, h'⟩)
  · exact .inr ⟨hp, h'⟩

/-- A point in two squares has the same coordinates in the same square. -/
lemma IsBandGraph.square_eq {v v' : Fin G.numVertices} {x x' : Plane} (hx : x ∈ vertexSquare)
    (hx' : x' ∈ vertexSquare) (h : G.disc v x = G.disc v' x') : v = v' ∧ x = x' := by
  obtain rfl : v = v' := by
    by_contra hne
    exact (hG.disc_disjoint hne).notMem_of_mem_left
      (mem_image_of_mem _ (vertexSquare_subset_vertexBox hx))
      (h ▸ mem_image_of_mem _ (vertexSquare_subset_vertexBox hx'))
  exact ⟨rfl, (hG.disc_patch v).injOn (vertexSquare_subset_vertexBox hx)
    (vertexSquare_subset_vertexBox hx') h⟩

variable {e : Fin G.numEdges} {q : ℝ} (hq : q ∈ Icc (1 / 8) (G.length e - 1 / 8)) (above : Bool)
include hq

/-- The point beside the middle line of a band is in no square. -/
lemma IsBandGraph.disc_ne_sidePoint (v : Fin G.numVertices) {z : Plane} (hz : z ∈ vertexSquare) :
    G.disc v z ≠ G.sidePoint e q above := fun h => by
  have hm : (!₂[q, sideHeight above] : Plane) ∈ bandBox (G.length e) :=
    ⟨by simp; linarith [hq.1], by simp; linarith [hq.2], by cases above <;> norm_num [sideHeight]⟩
  rcases hG.band_square e v _ hm ⟨z, hz, h⟩ with ⟨h', -⟩ | ⟨h', -⟩ <;> simp at h' <;>
    linarith [hq.1, hq.2]

/-- A continued band meets the point beside a middle line only there. -/
lemma IsBandGraph.stripMap_ne_sidePoint {e' : Fin G.numEdges} {p : Plane} (hp : p ∈ G.strip e')
    (hne : e' = e → p ≠ !₂[q, sideHeight above]) :
    G.stripMap e' p ≠ G.sidePoint e q above := fun h => by
  by_cases h0 : p 0 < 0
  · rw [hG.stripMap_eq_disc hp (b := false) h0.le] at h
    exact hG.disc_ne_sidePoint hq above _ (hG.endPort_mem hp (b := false) h0.le) h
  by_cases h1 : G.length e' < p 0
  · rw [hG.stripMap_eq_disc hp (b := true) h1.le] at h
    exact hG.disc_ne_sidePoint hq above _ (hG.endPort_mem hp (b := true) h1.le) h
  have hm : p ∈ bandBox (G.length e') :=
    ⟨by linarith, by linarith, hp.2.trans_lt (by norm_num)⟩
  have hm' : (!₂[q, sideHeight above] : Plane) ∈ bandBox (G.length e) :=
    ⟨by simp; linarith [hq.1], by simp; linarith [hq.2], by cases above <;> norm_num [sideHeight]⟩
  rw [hG.stripMap_eq_band hm, sidePoint] at h
  by_cases he : e' = e
  · subst he
    exact hne rfl ((hG.band_patch e').injOn hm hm' h)
  · exact (hG.band_disjoint he).notMem_of_mem_left (mem_image_of_mem _ hm)
      (h ▸ mem_image_of_mem _ hm')

/-- The middle strips avoid the point beside a middle line. -/
lemma IsBandGraph.mapsTo_middleStrip (e' : Fin G.numEdges) :
    MapsTo (G.stripMap e') (G.middleStrip e') {G.sidePoint e q above}ᶜ := fun p hp =>
  hG.stripMap_ne_sidePoint hq above hp.1 fun _ h => by
    have h2 : |p 1| ≤ 1 / 8 := hp.2
    rw [h] at h2
    cases above <;> norm_num [sideHeight] at h2

/-- The squares avoid the point beside a middle line. -/
lemma IsBandGraph.mapsTo_vertexSquare (v : Fin G.numVertices) :
    MapsTo (G.disc v) vertexSquare {G.sidePoint e q above}ᶜ := fun _ hz =>
  hG.disc_ne_sidePoint hq above v hz

/-- The middle points of the squares in the surface without the point beside a middle line. -/
lemma IsBandGraph.val_center (c : ({G.sidePoint e q above}ᶜ : Set F)) (v : Fin G.numVertices) :
    ((G.avoiding c).center v : F) = G.disc v 0 :=
  G.val_avoiding_center (hG.disc_ne_sidePoint hq above v (by simp [vertexSquare]))

/-- A point of the strip beyond an end of a band is joined to the middle point of the square by a
path that lies both in the strip and in the square. -/
lemma IsBandGraph.exists_endPath (c : ({G.sidePoint e q above}ᶜ : Set F)) {e' : Fin G.numEdges}
    {K : Set Plane} (hK : Convex ℝ K) (hKs : K ⊆ G.strip e')
    (hKm : MapsTo (G.stripMap e') K {G.sidePoint e q above}ᶜ) {b : Bool} {z : Plane} (hz : z ∈ K)
    (hzb : bif b then G.length e' ≤ z 0 else z 0 ≤ 0) (hend : G.endPoint e' b ∈ K)
    {A : ({G.sidePoint e q above}ᶜ : Set F)} (hA : (A : F) = G.stripMap e' z) :
    ∃ κ : Path A ((G.avoiding c).center (G.sideSquare (e', b))),
      IsChartPath (G.stripMap e') K z (G.endPoint e' b) κ ∧
      IsChartPath (G.disc (G.sideSquare (e', b))) vertexSquare (G.endPort e' b z) 0 κ := by
  set K' := K ∩ {p | bif b then G.length e' ≤ p 0 else p 0 ≤ 0} with hK'def
  have hK' : Convex ℝ K' := hK.inter (by
    cases b
    exacts [convex_halfSpace_le (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 2 => ℝ) 0).isLinear _,
      convex_halfSpace_ge (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 2 => ℝ) 0).isLinear _])
  have hsub : K' ⊆ K := inter_subset_left
  have hend' : G.endPoint e' b ∈ K' := ⟨hend, by cases b <;> simp [endPoint]⟩
  obtain ⟨κ, hκ⟩ := IsChartPath.exists_path (a := A)
    (b := (G.avoiding c).center (G.sideSquare (e', b))) hK'
    ((hG.continuousOn_stripMap e').mono (hsub.trans hKs)) (hKm.mono_left hsub)
    (show z ∈ K' from ⟨hz, hzb⟩) hend' hA (by
      rw [hG.val_center hq above c, hG.stripMap_eq_disc (hKs hend) hend'.2, endPort_endPoint])
  refine ⟨κ, hκ.mono hsub, ?_⟩
  have h := hκ.comp (Θ' := G.disc (G.sideSquare (e', b))) (g := G.endPort e' b)
    (G.continuous_endPort e' b).continuousOn
    (fun p hp => hG.endPort_mem (hKs hp.1) hp.2) fun p hp => hG.stripMap_eq_disc (hKs hp.1) hp.2
  rwa [endPort_endPoint] at h

end Canon.Skein.BandModel
