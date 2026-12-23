import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.SlideAdmissible

/-!
# Strands that are graphs over a strip of levels

Over a closed strip of a band strands may be the graphs of finitely many places and framing
vectors as functions of the level. Replacing these functions by others that agree with them outside
a smaller strip reshapes the strands.
-/

noncomputable section

open Set Filter Bundle Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

/-- Places and framing vectors of `N` strands as functions of the level. -/
structure GraphData (N : ℕ) where
  /-- The place of a strand at a level. -/
  place : Fin N → ℝ → ℂ
  /-- The framing vector of a strand at a level. -/
  vector : Fin N → ℝ → ℝ × ℂ

namespace GraphData

variable {N : ℕ}

/-- Smooth data of disjoint strands at heights in the unit interval, framed transversally, over
the levels in `Icc a c`. -/
structure IsProper (G : GraphData N) (a c : ℝ) : Prop where
  contDiff_place : ∀ j, ContDiff ℝ ∞ (G.place j)
  contDiff_vector : ∀ j, ContDiff ℝ ∞ (G.vector j)
  injective : ∀ x ∈ Icc a c, Injective fun j => G.place j x
  height_mem : ∀ j, ∀ x ∈ Icc a c, (G.place j x).im ∈ Ioo (0 : ℝ) 1
  residual_ne : ∀ j, ∀ x ∈ Icc a c, residual 1 (deriv (G.place j) x) (G.vector j x) ≠ 0

/-- The coordinates of the point of the strand `j` at the level `x`. -/
def coordsAt (G : GraphData N) (j : Fin N) (x : ℝ) : (ℝ × ℂ) × (ℝ × ℂ) :=
  ((x, G.place j x), G.vector j x)

/-- The data agree outside the levels in `Icc a' c'`. -/
def AgreeOutside (G G' : GraphData N) (a' c' : ℝ) : Prop :=
  ∀ j x, x ∉ Icc a' c' → G'.coordsAt j x = G.coordsAt j x

end GraphData

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {n m N : ℕ}

/-- Over the strip the strands are exactly the graphs of the data. -/
structure IsGraphOn (b : LevelBand F) (a c : ℝ) (γ : Strands F n m) (G : GraphData N) : Prop where
  covered : ∀ k, ∀ s ∈ times k, (γ k s).proj.1 ∈ b.strip a c →
    (coordVelocity b (γ k) s).1 ≠ 0 ∧
      ∃ j, b.coords (γ k s) = G.coordsAt j (b.level (γ k s).proj.1)
  hit : ∀ j, ∀ x ∈ Icc a c, ∃ k, ∃ s ∈ times k,
    (γ k s).proj.1 ∈ b.range ∧ b.coords (γ k s) = G.coordsAt j x

open scoped Classical in
/-- A framed point on one of the graphs of `G` over the strip goes to the point of the same graph
of `G'` at its level. -/
def reshape (b : LevelBand F) (a c : ℝ) (G G' : GraphData N) (p : FramedPoint F) : FramedPoint F :=
  if h : p.proj.1 ∈ b.strip a c ∧ ∃ j, (b.coords p).1.2 = G.place j (b.level p.proj.1) then
    b.point (G'.coordsAt h.2.choose (b.level p.proj.1))
  else p

variable {b : LevelBand F} {a c a' c' : ℝ} {G G' : GraphData N} {γ : Strands F n m}

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- Points off the strip stay. -/
lemma reshape_of_notMem [IsManifold (𝓡∂ 2) ∞ F] {p : FramedPoint F}
    (hp : p.proj.1 ∉ b.strip a c) : reshape b a c G G' p = p :=
  dif_neg fun h => hp h.1

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- A point of a graph goes to the corresponding point. -/
lemma reshape_of_mem (hG : G.IsProper a c) {p : FramedPoint F} (hp : p.proj.1 ∈ b.strip a c)
    {j : Fin N} (hj : (b.coords p).1.2 = G.place j (b.level p.proj.1)) :
    reshape b a c G G' p = b.point (G'.coordsAt j (b.level p.proj.1)) := by
  have h : p.proj.1 ∈ b.strip a c ∧ ∃ j, (b.coords p).1.2 = G.place j (b.level p.proj.1) :=
    ⟨hp, j, hj⟩
  rw [reshape, dif_pos h,
    hG.injective _ (b.mem_strip.1 hp).2 (h.2.choose_spec.symm.trans hj)]

namespace IsGraphOn

variable (hγ : IsGraphOn b a c γ G) (hG : G.IsProper a c)
include hγ hG

/-- Where the strands run over the strip their reshaped points are given by the new data. -/
lemma coords_reshape {k : Fin n ⊕ Fin m} {s : ℝ} (hs : s ∈ times k)
    (hm : (γ k s).proj.1 ∈ b.strip a c) :
    ∃ j, b.coords (γ k s) = G.coordsAt j (b.level (γ k s).proj.1) ∧
      reshape b a c G G' (γ k s) = b.point (G'.coordsAt j (b.level (γ k s).proj.1)) ∧
      b.coords (reshape b a c G G' (γ k s)) = G'.coordsAt j (b.level (γ k s).proj.1) := by
  obtain ⟨-, j, hj⟩ := hγ.covered k s hs hm
  have he := reshape_of_mem (G' := G') hG hm (congrArg (fun e => e.1.2) hj)
  exact ⟨j, hj, he, by rw [he, b.coords_point]⟩

/-- Reshaping keeps the points over a strip at their level. -/
lemma reshape_mem_strip_iff {k : Fin n ⊕ Fin m} {s u v : ℝ} (hs : s ∈ times k) :
    (reshape b a c G G' (γ k s)).proj.1 ∈ b.strip u v ↔ (γ k s).proj.1 ∈ b.strip u v := by
  by_cases hm : (γ k s).proj.1 ∈ b.strip a c
  · obtain ⟨j, -, he, -⟩ := hγ.coords_reshape hG (G' := G') hs hm
    rw [he]
    obtain ⟨hr, -⟩ := b.mem_strip.1 hm
    simp [LevelBand.mem_strip, hr, b.proj_point, LevelBand.thick, GraphData.coordsAt,
      LevelBand.level_toFun, show b.toFun (b.level (γ k s).proj.1, (G'.place j
        (b.level (γ k s).proj.1)).re) ∈ b.range from ⟨_, rfl⟩]
  · rw [reshape_of_notMem hm]

/-- Data that agree outside a strip leave the points outside it. -/
lemma reshape_eq_self (hGG' : G.AgreeOutside G' a' c') {k : Fin n ⊕ Fin m} {s : ℝ}
    (hs : s ∈ times k) (hm : (γ k s).proj.1 ∉ b.strip a' c') :
    reshape b a c G G' (γ k s) = γ k s := by
  by_cases h : (γ k s).proj.1 ∈ b.strip a c
  · obtain ⟨j, hj, he, -⟩ := hγ.coords_reshape hG (G' := G') hs h
    obtain ⟨hr, -⟩ := b.mem_strip.1 h
    rw [he, hGG' j _ (fun hx => hm (b.mem_strip.2 ⟨hr, hx⟩)), ← hj, b.point_coords hr]
  · exact reshape_of_notMem h

/-- Strictly inside the strip one graph reshapes a strand near one of its times. -/
lemma eventually_coords {k : Fin n ⊕ Fin m} {s : ℝ} (hT : IsTangle γ) (hs : s ∈ times k)
    (hm : (γ k s).proj.1 ∈ b.range) (hlev : b.level (γ k s).proj.1 ∈ Ioo a c) :
    ∃ j, s ∈ innerTimes k ∧ b.coords (γ k s) = G.coordsAt j (b.level (γ k s).proj.1) ∧
      ∀ᶠ u in 𝓝 s, u ∈ times k ∧ (γ k u).proj.1 ∈ b.strip a c ∧
        b.coords (γ k u) = G.coordsAt j (b.level (γ k u).proj.1) := by
  have hin := hT.mem_innerTimes hs (b.isInteriorPoint hm)
  obtain ⟨-, j, hj⟩ := hγ.covered k s hs (b.mem_strip.2 ⟨hm, Ioo_subset_Icc_self hlev⟩)
  refine ⟨j, hin, hj, ?_⟩
  have hd := b.contDiffAt_coords_comp (hT.contMDiffAt hin) hm
  have hlevc : ContinuousAt (fun u => b.level (γ k u).proj.1) s := hd.continuousAt.fst.fst
  have hne : ∀ᶠ u in 𝓝 s, ∀ i, i ≠ j →
      (b.coords (γ k u)).1.2 ≠ G.place i (b.level (γ k u).proj.1) := by
    refine eventually_all.2 fun i => ?_
    by_cases hi : i = j
    · exact .of_forall fun u h => absurd hi h
    · refine (((hd.continuousAt.fst.snd.sub ((hG.contDiff_place i).continuous.continuousAt.comp
        hlevc)).eventually_ne ?_)).mono fun u hu _ h => hu (sub_eq_zero.2 h)
      intro h
      exact hi (hG.injective _ (Ioo_subset_Icc_self hlev)
        ((sub_eq_zero.1 h).symm.trans (congrArg (fun e => e.1.2) hj)))
  filter_upwards [hne, (isOpen_innerTimes k).mem_nhds hin,
    hlevc.eventually_mem (Icc_mem_nhds hlev.1 hlev.2),
    (continuous_fst.continuousAt.comp (contMDiffAt_proj_comp (hT.contMDiffAt hin)).continuousAt
      ).eventually_mem (b.isOpen_range.mem_nhds hm)] with u hu hui hul hur
  have hmu : (γ k u).proj.1 ∈ b.strip a c := b.mem_strip.2 ⟨hur, hul⟩
  obtain ⟨-, i, hi⟩ := hγ.covered k u (innerTimes_subset_times k hui) hmu
  obtain rfl : i = j := by_contra fun h => hu i h (congrArg (fun e => e.1.2) hi)
  exact ⟨innerTimes_subset_times _ hui, hmu, hi⟩

end IsGraphOn

end Canon.Skein
