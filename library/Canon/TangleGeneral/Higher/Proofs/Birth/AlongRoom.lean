import Canon.TangleGeneral.Higher.Proofs.Birth.AlongMember

/-!
# The family of members contracted along their axis

Where every member has a chart, a chart of a part of the family gives the contracted family over
the positions whose points of the axis it holds: there the contracted points are those of the
contracted chart.  When the members are straight and their axes reach through the boxes, at scale
`1` the points in the boxes stay.

## Main definitions

* `TangleGeneral.Higher.IsAlongRoom p σ J ζ`: straight members with axes through the boxes.

## Main results

* `TangleGeneral.Higher.IsBirthChart.mem_alongSet_iff`: **the contracted family in a chart.**
* `TangleGeneral.Higher.IsAlongRoom.shrink_mem`: the shrunk points stay in the span.
* `TangleGeneral.Higher.IsAlongRoom.holdsAxis`: an axis through the span can be contracted.
* `TangleGeneral.Higher.IsAlongRoom.alongSet_of_eq_one`: at scale `1` the points stay.
-/

open Set Filter HigherBord
open CobordismGeneral.Generation
open scoped ContDiff Topology

noncomputable section

-- The Hessians are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n l : ℕ} {p : Fin (n + 1)} {K K' : Fin (k + (n + 1)) → ℕ}
  {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l}

/-- **Room to contract along the axis**: the new boxes are in the old ones, the centres lie in the
span of the new intervals along the axis, and every member is straight in the old boxes over an
axis which reaches through that span. -/
structure IsAlongRoom (p : Fin (n + 1)) (σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l)
    (J : ∀ i, IntSimplex (K' i) l) (ζ : (Fin (l + 1) → ℝ) → ℝ) : Prop where
  /-- The new boxes are in the old ones. -/
  box : boxFamily J ⊆ boxFamily σ.I
  /-- The centres are in the span. -/
  centre : ∀ s : ExtSimplex l,
    ζ s.1 ∈ Ioo ((J (axisDir k n)).a 0 s) ((J (axisDir k n)).b (Fin.last _) s)
  /-- The members are straight over axes through the span. -/
  exists_chart : ∀ s, ∃ dom φ F sh,
    IsBirthChart (l := 0) p (memberOverPoint σ.M s) dom φ F sh ∧
      (∀ X ∈ Ioo ((J (axisDir k n)).a 0 s) ((J (axisDir k n)).b (Fin.last _) s),
        (Pi.single p X, pointParam) ∈ dom) ∧
      (∀ x, (x, pointParam) ∈ dom → φ (x, pointParam) = alongPoint p φ F 0 1 (x, pointParam)) ∧
      ∀ x, (Pi.single p (x p), pointParam) ∈ dom →
        (alongPoint p φ F 0 1 (x, pointParam), s) ∈ boxFamily σ.I →
        (x, pointParam) ∈ dom

/-- **Room restricts along maps of vertices.** -/
theorem IsAlongRoom.spatial {J : ∀ i, IntSimplex (K' i) l} {ζ : (Fin (l + 1) → ℝ) → ℝ}
    (h : IsAlongRoom p σ J ζ) {m : ℕ} (f : Fin (m + 1) → Fin (l + 1)) :
    IsAlongRoom p (σ.spatial f) (fun i ↦ (J i).spatial f) (ζ ∘ ExtSimplex.pushforward f) where
  box y hy := h.box (show (y.1, ExtSimplex.map f y.2) ∈ boxFamily J from hy)
  centre s := h.centre (ExtSimplex.map f s)
  exists_chart s := h.exists_chart (ExtSimplex.map f s)

namespace IsBirthChart

variable {M : Set (Total 0 (k + (n + 1)) l)}
  {dom : Set ((Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ))}
  {φ : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ}
  {F : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → ℝ}
  {sh : ℝ × (Fin (l + 1) → ℝ) → Fin (n + 1) → ℝ} (h : IsBirthChart p M dom φ F sh)
  (hn : 1 ≤ n)
include h hn

variable {s : ExtSimplex l} (hM : M ⊆ σ.M)
include hM

/-- **The contracted family in a chart**: over the positions whose points of the axis a chart of
a part holds, its points are those of the contracted chart. -/
theorem mem_alongSet_iff {ζ T : (Fin (l + 1) → ℝ) → ℝ} {J : ∀ i, IntSimplex (K' i) l}
    (hg : ∀ s, ∃ D ψ G sg, IsBirthChart (l := 0) p (memberOverPoint σ.M s) D ψ G sg)
    (y : Fin (k + (n + 1)) → ℝ) (s : ExtSimplex l) :
    (((0 : Fin 0 → ℝ), y, s) ∈ alongSet p σ.M ζ T J ∧
        HoldsAxis p dom s.1 (ζ s.1) (T s.1) (y (axisDir k n))) ↔
      (y, s) ∈ boxFamily J ∧ ∃ x, (x, s.1) ∈ alongDom p dom ζ T ∧
        alongPoint p φ F (ζ s.1) (T s.1) (x, s.1) = y := by
  constructor
  · rintro ⟨⟨hbox, D', ψ', G', sg', g', x, hx, he⟩, hd⟩
    dsimp only at hx he
    have hp : y (axisDir k n) = x p := by
      rw [← he]
      exact g'.alongPoint_axisDir hn (q := (x, pointParam)) hx
    rw [hp] at hd
    obtain ⟨z, hzp, hze⟩ := g'.exists_alongPoint_of_member h hn hM hx hd
    exact ⟨hbox, z, by simpa [alongDom, hzp] using hd, hze.trans he⟩
  · rintro ⟨hbox, x, hx, he⟩
    have hp : y (axisDir k n) = x p := by
      rw [← he]
      exact h.alongPoint_axisDir hn (q := (x, s.1)) hx
    obtain ⟨D', ψ', G', sg', g'⟩ := hg s
    obtain ⟨z, hzp, hz, hze⟩ := g'.exists_alongPoint_member h hn hM (c := ζ s.1) (t := T s.1) hx
    exact ⟨⟨hbox, D', ψ', G', sg', g', z, by simpa [hzp] using hz, hze.trans he⟩,
      hp.symm ▸ hx⟩

end IsBirthChart

namespace IsAlongRoom

variable {J : ∀ i, IntSimplex (K' i) l} {ζ : (Fin (l + 1) → ℝ) → ℝ}
  (hroom : IsAlongRoom p σ J ζ)
include hroom

/-- **The shrunk points stay on the axes** in the span. -/
theorem shrink_mem {s : ExtSimplex l} {X t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hX : X ∈ Ioo ((J (axisDir k n)).a 0 s) ((J (axisDir k n)).b (Fin.last _) s)) :
    shrinkPoint ζ t (X, s.1) ∈
      Ioo ((J (axisDir k n)).a 0 s) ((J (axisDir k n)).b (Fin.last _) s) :=
  (convex_Ioo _ _).add_smul_sub_mem (hroom.centre s) hX ht

/-- **An axis through the span can be contracted** at scales in the unit interval. -/
theorem holdsAxis {m : ℕ} {w : Fin (m + 1) → ℝ}
    {dom : Set ((Fin (n + 1) → ℝ) × (Fin (m + 1) → ℝ))} {s : ExtSimplex l} {X t : ℝ}
    (hdom : ∀ X ∈ Ioo ((J (axisDir k n)).a 0 s) ((J (axisDir k n)).b (Fin.last _) s),
      (Pi.single p X, w) ∈ dom) (ht : t ∈ Icc (0 : ℝ) 1)
    (hX : X ∈ Ioo ((J (axisDir k n)).a 0 s) ((J (axisDir k n)).b (Fin.last _) s)) :
    HoldsAxis p dom w (ζ s.1) t X :=
  ⟨hdom X hX, fun _ ha ↦ hdom _
    ((convex_Ioo _ _).add_smul_sub_mem (hroom.centre s) (hroom.shrink_mem ht hX) ha)⟩

/-- **At scale `1` the points in the new boxes stay.** -/
theorem alongSet_of_eq_one (hn : 1 ≤ n) {T : (Fin (l + 1) → ℝ) → ℝ}
    (hT : ∀ s : ExtSimplex l, T s.1 = 1) :
    alongSet p σ.M ζ T J = σ.M ∩ Prod.snd ⁻¹' boxFamily J := by
  ext ⟨a, y, s⟩
  obtain rfl : a = 0 := Subsingleton.elim _ _
  obtain ⟨dom, φ, F, sh, h, hax, hline, hfull⟩ := hroom.exists_chart s
  constructor
  · rintro ⟨hbox, D, ψ, G, sg, g, x, hx, he⟩
    dsimp only at hx he
    rw [hT] at hx he
    refine ⟨?_, hbox⟩
    -- a chart of the family through both member charts
    obtain ⟨V, dom₁, φ₁, F₁, sh₁, hV, h₁, hF₁, -, hax₁, hφ₁⟩ :=
      g.exists_chart_of_holdsAxis isCompact_empty (by simp) hx
    obtain ⟨z, hzp, hz₀, hze⟩ := h.exists_alongPoint_member h₁ hn inter_subset_left hax₁
    have e₁ : alongPoint p φ₁ F₁ (ζ s.1) 1 (x, s.1) = y :=
      (IsBirthChart.alongPoint_congr
        ((h₁.eventually_mem hax₁.shrunk).mono fun u hu ↦ (hφ₁ _ hu).2)
        ((h₁.eventually_mem hax₁.centre).mono fun u hu ↦ (hφ₁ _ hu).2) hF₁).trans he
    have hzy : alongPoint p φ F 0 1 (z, pointParam) = y := by
      rw [← alongPoint_one (ζ s.1), hze, e₁]
    have hz : (z, pointParam) ∈ dom := hfull z (hzp ▸ hz₀.1) (hroom.box (hzy ▸ hbox))
    exact (h.mem_iff y (ExtSimplex.vertex 0)).2 ⟨z, hz, (hline z hz).trans hzy⟩
  · rintro ⟨hy, hbox⟩
    obtain ⟨x, hx, he⟩ := (h.mem_iff y (ExtSimplex.vertex 0)).1 hy
    have hp : y (axisDir k n) = x p := by
      rw [← he, show axisDir k n = (⟨k + n + p - ((p : ℕ) + 1), by omega⟩ : Fin (k + (n + 1))) from
        Fin.ext (show k + n - 1 = k + n + (p : ℕ) - ((p : ℕ) + 1) by omega), h.axis_row hn hx]
    have hX : x p ∈ Ioo ((J (axisDir k n)).a 0 s) ((J (axisDir k n)).b (Fin.last _) s) :=
      hp ▸ mem_Ioo.2 (hbox (axisDir k n))
    refine ⟨hbox, dom, φ, F, sh, h, x, ?_, ?_⟩ <;> dsimp only <;> rw [hT]
    · exact hroom.holdsAxis hax (right_mem_Icc.2 zero_le_one) hX
    · rw [alongPoint_one, ← hline x hx, he]

end IsAlongRoom

end TangleGeneral.Higher
