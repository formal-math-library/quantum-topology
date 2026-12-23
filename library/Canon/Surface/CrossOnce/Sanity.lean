/-
Tests for curves crossing once.
-/
import Canon.Surface.CrossOnce
import Canon.Lemmas.Surface.CrossOnce
import Canon.Lemmas.Torus.CircleCurve
import Canon.Lemmas.Torus.Automorphism
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Tests for `Surface.CrossOnce`

Examples: the coordinate axes of the plane; on the torus `Circle × Circle`, the horizontal and
vertical circles, and the diagonal and the antidiagonal against each of them; the same curves
on a punctured torus; the sine curve against the vertical axis, through the smooth criterion.

Value: on the torus the curves `z ↦ (z ^ p, z ^ q)` and `z ↦ (z ^ r, z ^ s)` of coprime slopes
cross once exactly when `|p * s - q * r| = 1`.  Exactly two curves cross both the horizontal and the
vertical circle once: the diagonal and the antidiagonal.

Non-examples: a set with itself, disjoint circles, curves meeting twice, the horizontal axis
with a parabola that touches it, a half-axis that ends on the other axis, a region that meets a line
in one point, and the two axes of a plane to which a line is attached at the origin, where the space
is not a surface.

Properties: symmetry, exactly one common point, invariance under homeomorphisms and open
embeddings, locality, and the criterion for `C¹` arcs with independent tangent vectors.
-/

namespace Surface

open Topology Set

section Properties

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Crossing once is symmetric. -/
theorem crossOnce_comm {a b : Set X} : CrossOnce a b ↔ CrossOnce b a :=
  ⟨CrossOnce.symm, CrossOnce.symm⟩

/-- Two sets that cross once have exactly one point in common. -/
theorem crossOnce_encard_inter {a b : Set X} (h : CrossOnce a b) : (a ∩ b).encard = 1 :=
  h.encard_inter

/-- The common point of two sets that cross once has a neighbourhood homeomorphic to the plane:
the ambient space is a surface near it. -/
theorem crossOnce_exists_plane_nhds {a b : Set X} (h : CrossOnce a b) :
    ∃ x, a ∩ b = {x} ∧ ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ Nonempty ((ℝ × ℝ) ≃ₜ U) := by
  obtain ⟨φ, hφ, hab, -, -⟩ := h
  exact ⟨φ (0, 0), hab, range φ, hφ.isOpen_range, mem_range_self _,
    ⟨hφ.toIsEmbedding.toHomeomorph⟩⟩

/-- Crossing once is invariant under homeomorphisms. -/
theorem crossOnce_image_homeomorph_iff (e : Y ≃ₜ X) {a b : Set Y} :
    CrossOnce (e '' a) (e '' b) ↔ CrossOnce a b :=
  crossOnce_image_homeomorph e

/-- Crossing once passes to and from an open part of the space: for an open embedding `ι`, two
sets cross once exactly when their images do. -/
theorem crossOnce_image_isOpenEmbedding_iff {ι : Y → X} (hι : IsOpenEmbedding ι) {a b : Set Y} :
    CrossOnce (ι '' a) (ι '' b) ↔ CrossOnce a b :=
  ⟨CrossOnce.of_image hι, fun h => h.image hι⟩

/-- Crossing once is local: only the parts of the two sets in an open set around their common
points matter. -/
theorem crossOnce_inter_isOpen_iff {a b U : Set X} (hU : IsOpen U) (hab : a ∩ b ⊆ U) :
    CrossOnce (a ∩ U) (b ∩ U) ↔ CrossOnce a b :=
  crossOnce_inter_open_iff hU hab

/-- Crossing once can be read in a chart around the common points. -/
theorem crossOnce_preimage_chart_iff {a b : Set X} {χ : Y → X} (hχ : IsOpenEmbedding χ)
    (hab : a ∩ b ⊆ range χ) : CrossOnce (χ ⁻¹' a) (χ ⁻¹' b) ↔ CrossOnce a b :=
  crossOnce_preimage_iff hχ hab

/-- The smooth criterion in the plane: two arcs through `x`, strictly differentiable there with
linearly independent derivatives `u`, `v`, which near `x` make up `a` and `b`, cross once when
`x` is the only common point of `a` and `b`. -/
theorem crossOnce_of_transverse_arcs {a b : Set (ℝ × ℝ)} {x : ℝ × ℝ} (hab : a ∩ b = {x})
    {f g : ℝ → ℝ × ℝ} {u v : ℝ × ℝ}
    (hf : HasStrictDerivAt f u 0) (hg : HasStrictDerivAt g v 0) (hf0 : f 0 = x) (hg0 : g 0 = x)
    (huv : u.1 * v.2 - u.2 * v.1 ≠ 0)
    (ha : ∀ ε > 0, ∀ᶠ y in 𝓝 x, y ∈ a ↔ y ∈ f '' Ioo (-ε) ε)
    (hb : ∀ ε > 0, ∀ᶠ y in 𝓝 x, y ∈ b ↔ y ∈ g '' Ioo (-ε) ε) : CrossOnce a b :=
  crossOnce_of_transverse hab hf hg hf0 hg0 huv ha hb

/-- The smooth criterion on a surface: if, read in a chart `χ` around their only common point,
two sets are arcs with linearly independent tangent vectors, then they cross once. -/
theorem crossOnce_of_transverse_in_chart {a b : Set X} {χ : ℝ × ℝ → X} (hχ : IsOpenEmbedding χ)
    {x : ℝ × ℝ} (hab : a ∩ b = {χ x}) {f g : ℝ → ℝ × ℝ} {u v : ℝ × ℝ}
    (hf : HasStrictDerivAt f u 0) (hg : HasStrictDerivAt g v 0) (hf0 : f 0 = x) (hg0 : g 0 = x)
    (huv : u.1 * v.2 - u.2 * v.1 ≠ 0)
    (ha : ∀ ε > 0, ∀ᶠ y in 𝓝 x, χ y ∈ a ↔ y ∈ f '' Ioo (-ε) ε)
    (hb : ∀ ε > 0, ∀ᶠ y in 𝓝 x, χ y ∈ b ↔ y ∈ g '' Ioo (-ε) ε) : CrossOnce a b := by
  have hsub : a ∩ b ⊆ range χ := by
    rw [hab]
    exact singleton_subset_iff.2 (mem_range_self x)
  refine (crossOnce_preimage_iff hχ hsub).1 ?_
  have hab' : χ ⁻¹' a ∩ χ ⁻¹' b = {x} := by
    rw [← preimage_inter, hab]
    ext y
    simp only [mem_preimage, mem_singleton_iff]
    exact ⟨fun h => hχ.injective h, fun h => h ▸ rfl⟩
  exact crossOnce_of_transverse hab' hf hg hf0 hg0 huv ha hb

end Properties

section Plane

/-- Example: the two coordinate axes of the plane cross once. -/
theorem crossOnce_plane_axes : CrossOnce {p : ℝ × ℝ | p.2 = 0} {p : ℝ × ℝ | p.1 = 0} := by
  refine ⟨id, IsOpenEmbedding.id, ?_, rfl, rfl⟩
  ext p
  simp only [mem_inter_iff, mem_ofPred_eq, mem_singleton_iff, id]
  exact ⟨fun h => Prod.ext h.2 h.1, fun h => by simp [h]⟩

/-- Example, by the smooth criterion: the sine curve `y = sin x` crosses the vertical axis
once. -/
theorem crossOnce_sine_curve_axis :
    CrossOnce {p : ℝ × ℝ | p.2 = Real.sin p.1} {p : ℝ × ℝ | p.1 = 0} := by
  have hf : HasStrictDerivAt (fun s : ℝ => ((s, Real.sin s) : ℝ × ℝ)) ((1, 1) : ℝ × ℝ) 0 := by
    have h1 : HasStrictDerivAt (fun s : ℝ => s) 1 0 := hasStrictDerivAt_id 0
    have h2 : HasStrictDerivAt Real.sin 1 0 := by
      simpa using Real.hasStrictDerivAt_sin 0
    exact h1.prodMk h2
  have hg : HasStrictDerivAt (fun t : ℝ => ((0, t) : ℝ × ℝ)) ((0, 1) : ℝ × ℝ) 0 :=
    (hasStrictDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasStrictDerivAt_id 0)
  refine crossOnce_of_transverse (x := (0, 0)) ?_ hf hg (by simp) (by simp) (by norm_num) ?_ ?_
  · ext p
    simp only [mem_inter_iff, mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2⟩
      refine Prod.ext h2 ?_
      rw [h1, h2, Real.sin_zero]
    · rintro rfl
      simp
  · intro ε hε
    have hnear : ∀ᶠ y : ℝ × ℝ in 𝓝 ((0, 0) : ℝ × ℝ), y.1 ∈ Ioo (-ε) ε :=
      continuous_fst.continuousAt.eventually (Ioo_mem_nhds (by simpa using hε) hε)
    filter_upwards [hnear] with y hy
    constructor
    · intro h
      exact ⟨y.1, hy, Prod.ext rfl h.symm⟩
    · rintro ⟨s, -, rfl⟩
      rfl
  · intro ε hε
    have hnear : ∀ᶠ y : ℝ × ℝ in 𝓝 ((0, 0) : ℝ × ℝ), y.2 ∈ Ioo (-ε) ε :=
      continuous_snd.continuousAt.eventually (Ioo_mem_nhds (by simpa using hε) hε)
    filter_upwards [hnear] with y hy
    constructor
    · intro h
      exact ⟨y.2, hy, Prod.ext h.symm rfl⟩
    · rintro ⟨s, -, rfl⟩
      rfl

/-- Non-example: the horizontal axis and the parabola `y = x²` have exactly one common point,
the origin, where they touch without crossing. -/
theorem not_crossOnce_axis_parabola :
    ¬ CrossOnce {p : ℝ × ℝ | p.2 = 0} {p : ℝ × ℝ | p.2 = p.1 ^ 2} := by
  rintro ⟨φ, hφ, hab, ha, hb⟩
  have hmem_a : ∀ p : ℝ × ℝ, (φ p).2 = 0 ↔ p.2 = 0 := fun p => by
    have : p ∈ φ ⁻¹' {p : ℝ × ℝ | p.2 = 0} ↔ p ∈ {p : ℝ × ℝ | p.2 = 0} := by rw [ha]
    exact this
  have hmem_b : ∀ p : ℝ × ℝ, (φ p).2 = (φ p).1 ^ 2 ↔ p.1 = 0 := fun p => by
    have : p ∈ φ ⁻¹' {p : ℝ × ℝ | p.2 = p.1 ^ 2} ↔ p ∈ {p : ℝ × ℝ | p.1 = 0} := by rw [hb]
    exact this
  -- the common point is the origin
  have h00 : φ (0, 0) = (0, 0) := by
    have h1 : (φ (0, 0)).2 = 0 := (hmem_a _).2 rfl
    have h2 : (φ (0, 0)).2 = (φ (0, 0)).1 ^ 2 := (hmem_b _).2 rfl
    have h3 : (φ (0, 0)).1 = 0 := by
      rw [h1] at h2
      exact pow_eq_zero_iff (two_ne_zero) |>.1 h2.symm
    exact Prod.ext h3 h1
  have hne : ∀ p : ℝ × ℝ, p.2 ≠ 0 → (φ p).2 ≠ 0 := fun p hp h => hp ((hmem_a p).1 h)
  -- the images of `(0, 1)` and `(0, -1)` lie strictly above the axis
  have hup : 0 < (φ (0, 1)).2 := by
    have h2 : (φ (0, 1)).2 = (φ (0, 1)).1 ^ 2 := (hmem_b _).2 rfl
    have h3 : (φ (0, 1)).2 ≠ 0 := hne _ one_ne_zero
    have h4 : 0 ≤ (φ (0, 1)).2 := h2 ▸ sq_nonneg _
    exact lt_of_le_of_ne h4 h3.symm
  have hdown : 0 < (φ (0, -1)).2 := by
    have h2 : (φ (0, -1)).2 = (φ (0, -1)).1 ^ 2 := (hmem_b _).2 rfl
    have h3 : (φ (0, -1)).2 ≠ 0 := hne _ (by norm_num)
    have h4 : 0 ≤ (φ (0, -1)).2 := h2 ▸ sq_nonneg _
    exact lt_of_le_of_ne h4 h3.symm
  -- hence the whole chart lies in the closed upper half plane
  have hall : ∀ p : ℝ × ℝ, 0 ≤ (φ p).2 := by
    intro p
    rcases lt_trichotomy p.2 0 with hp | hp | hp
    · have hφ' : Continuous (φ ∘ fun q : ℝ × ℝ => (q.1, -q.2)) :=
        hφ.continuous.comp (by fun_prop)
      have hne' : ∀ q : ℝ × ℝ, q.2 ≠ 0 → ((φ ∘ fun q : ℝ × ℝ => (q.1, -q.2)) q).2 ≠ 0 :=
        fun q hq => hne _ (neg_ne_zero.2 hq)
      have := snd_pos_of_snd_ne_zero hφ' hne' (p := (0, 1)) (q := (p.1, -p.2)) one_pos
        (neg_pos.2 hp) (by simpa using hdown)
      simpa using this.le
    · exact ((hmem_a p).2 hp).ge
    · exact (snd_pos_of_snd_ne_zero hφ.continuous hne (p := (0, 1)) (q := p) one_pos hp hup).le
  -- but the chart covers a neighbourhood of the origin
  have hnhds : range φ ∈ 𝓝 ((0, 0) : ℝ × ℝ) := h00 ▸ hφ.isOpen_range.mem_nhds (mem_range_self _)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hnhds
  have hin : ((0, -(ε / 2)) : ℝ × ℝ) ∈ Metric.ball ((0, 0) : ℝ × ℝ) ε := by
    rw [Metric.mem_ball, Prod.dist_eq]
    simp only [dist_self, Real.dist_eq, sub_zero, abs_neg]
    rw [abs_of_pos (half_pos hε)]
    simp [hε]
  obtain ⟨p, hp⟩ := hball hin
  have := hall p
  rw [hp] at this
  simp only [Left.nonneg_neg_iff] at this
  linarith

/-- Non-example: no set crosses itself once. -/
theorem not_crossOnce_axis_self : ¬ CrossOnce {p : ℝ × ℝ | p.2 = 0} {p : ℝ × ℝ | p.2 = 0} :=
  not_crossOnce_self _

/-- Non-example: the horizontal axis meets the pair of vertical lines `x = 1`, `x = -1` in two
points, so they do not cross once. -/
theorem not_crossOnce_axis_line_pair :
    ¬ CrossOnce {p : ℝ × ℝ | p.2 = 0} {p : ℝ × ℝ | p.1 ^ 2 = 1} := by
  intro h
  obtain ⟨φ, -, hab, -, -⟩ := h
  have m1 : ((1, 0) : ℝ × ℝ) ∈ {p : ℝ × ℝ | p.2 = 0} ∩ {p : ℝ × ℝ | p.1 ^ 2 = 1} := by simp
  have m2 : ((-1, 0) : ℝ × ℝ) ∈ {p : ℝ × ℝ | p.2 = 0} ∩ {p : ℝ × ℝ | p.1 ^ 2 = 1} := by simp
  rw [hab] at m1 m2
  have := congrArg Prod.fst (m1.trans m2.symm)
  norm_num at this

/-- Non-example: the points off the vertical axis, together with the origin, have one point in
common with that axis and contain a line that crosses it, but they are a region and no curve. -/
theorem not_crossOnce_region_axis :
    ¬ CrossOnce {p : ℝ × ℝ | p.1 = 0 → p.2 = 0} {p : ℝ × ℝ | p.1 = 0} := by
  rintro ⟨φ, -, -, ha, hb⟩
  have h1 : (1, 1) ∉ φ ⁻¹' {p : ℝ × ℝ | p.1 = 0 → p.2 = 0} := by simp [ha]
  have h2 : (1, 1) ∉ φ ⁻¹' {p : ℝ × ℝ | p.1 = 0} := by simp [hb]
  exact h1 fun h => absurd h h2

/-- Non-example: the half of the horizontal axis that ends at the origin meets the vertical axis
there, but does not pass through it. -/
theorem not_crossOnce_half_axis :
    ¬ CrossOnce {p : ℝ × ℝ | p.2 = 0 ∧ 0 ≤ p.1} {p : ℝ × ℝ | p.1 = 0} := by
  rintro ⟨φ, hφ, -, ha, hb⟩
  have h1 (t : ℝ) : (φ (t, 0)).2 = 0 ∧ 0 ≤ (φ (t, 0)).1 :=
    ha.ge (show (t, (0 : ℝ)) ∈ {p : ℝ × ℝ | p.2 = 0} from rfl)
  have h0 : (φ (0, 0)).1 = 0 := hb.ge (show ((0 : ℝ), (0 : ℝ)) ∈ {p : ℝ × ℝ | p.1 = 0} from rfl)
  have hc : Continuous fun t : ℝ => (φ (t, 0)).1 :=
    continuous_fst.comp (hφ.continuous.comp (by fun_prop))
  have hi : Function.Injective fun t : ℝ => (φ (t, 0)).1 := fun s t h =>
    congrArg Prod.fst (hφ.injective (Prod.ext h ((h1 s).1.trans (h1 t).1.symm)))
  obtain h | h := hc.strictMono_of_inj hi
  · exact absurd ((h (neg_one_lt_zero (R := ℝ))).trans_eq h0) (h1 (-1)).2.not_gt
  · exact absurd ((h (zero_lt_one' ℝ)).trans_eq h0) (h1 1).2.not_gt

/-- The plane with the origin removed is connected. -/
theorem isPreconnected_punctured_plane : IsPreconnected ({(0, 0)}ᶜ : Set (ℝ × ℝ)) := by
  refine (isConnected_compl_singleton_of_one_lt_rank ?_ _).isPreconnected
  rw [rank_prod']
  simp
  norm_num

/-- The plane `z = 0` of `ℝ³` together with the `z`-axis: a space that is not a surface at
the origin. -/
abbrev PlaneWithLine : Type := {p : ℝ × ℝ × ℝ // p.2.2 = 0 ∨ (p.1 = 0 ∧ p.2.1 = 0)}

/-- Non-example: in the plane with a line attached at the origin, the two coordinate axes of
the plane do not cross once, because no neighbourhood of the origin is a plane. -/
theorem not_crossOnce_planeWithLine :
    ¬ CrossOnce {q : PlaneWithLine | q.1.2.1 = 0 ∧ q.1.2.2 = 0}
      {q : PlaneWithLine | q.1.1 = 0 ∧ q.1.2.2 = 0} := by
  rintro ⟨φ, hφ, hab, ha, hb⟩
  -- the common point is the origin
  have hO : (φ (0, 0)).1 = (0, 0, 0) := by
    have h1 : φ (0, 0) ∈ {q : PlaneWithLine | q.1.2.1 = 0 ∧ q.1.2.2 = 0} ∩
        {q : PlaneWithLine | q.1.1 = 0 ∧ q.1.2.2 = 0} := by rw [hab]; rfl
    obtain ⟨⟨h2, h3⟩, h4, -⟩ := h1
    exact Prod.ext h4 (Prod.ext h2 h3)
  -- the chart covers a point of the attached line
  have hopen : IsOpen (range φ) := hφ.isOpen_range
  have hcont : Continuous fun z : ℝ => (⟨(0, 0, z), Or.inr ⟨rfl, rfl⟩⟩ : PlaneWithLine) := by
    apply Continuous.subtype_mk
    fun_prop
  have hmem : (0 : ℝ) ∈
      (fun z : ℝ => (⟨(0, 0, z), Or.inr ⟨rfl, rfl⟩⟩ : PlaneWithLine)) ⁻¹' range φ :=
    ⟨(0, 0), Subtype.ext hO⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 ((hopen.preimage hcont).mem_nhds hmem)
  have hz : (ε / 2) ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  obtain ⟨p, hp⟩ := hball hz
  have hp0 : p ≠ (0, 0) := by
    rintro rfl
    have := congrArg (fun q : PlaneWithLine => q.1.2.2) hp
    simp only [hO] at this
    exact (half_pos hε).ne this
  -- the image of the punctured plane is connected but meets two disjoint open sets
  have hconn : IsPreconnected (φ '' ({(0, 0)}ᶜ : Set (ℝ × ℝ))) :=
    isPreconnected_punctured_plane.image φ hφ.continuous.continuousOn
  have hu : IsOpen {q : PlaneWithLine | (q.1.1, q.1.2.1) ≠ (0, 0)} := by
    apply isOpen_ne_fun
    · fun_prop
    · fun_prop
  have hv : IsOpen {q : PlaneWithLine | q.1.2.2 ≠ 0} := by
    apply isOpen_ne_fun
    · fun_prop
    · fun_prop
  have hcover : φ '' ({(0, 0)}ᶜ : Set (ℝ × ℝ)) ⊆
      {q : PlaneWithLine | (q.1.1, q.1.2.1) ≠ (0, 0)} ∪ {q : PlaneWithLine | q.1.2.2 ≠ 0} := by
    rintro _ ⟨r, hr, rfl⟩
    by_contra hcon
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hcon
    have : (φ r).1 = (0, 0, 0) := by
      have h1 := congrArg Prod.fst hcon.1
      have h2 := congrArg Prod.snd hcon.1
      exact Prod.ext h1 (Prod.ext h2 hcon.2)
    exact hr (hφ.injective (Subtype.ext (this.trans hO.symm)))
  have h10 : ((1, 0) : ℝ × ℝ) ≠ (0, 0) := by simp
  have hmeetu : (φ '' ({(0, 0)}ᶜ : Set (ℝ × ℝ)) ∩
      {q : PlaneWithLine | (q.1.1, q.1.2.1) ≠ (0, 0)}).Nonempty := by
    refine ⟨φ (1, 0), ⟨(1, 0), h10, rfl⟩, ?_⟩
    show ((φ (1, 0)).1.1, (φ (1, 0)).1.2.1) ≠ (0, 0)
    have h1 : ((1, 0) : ℝ × ℝ) ∈ φ ⁻¹' {q : PlaneWithLine | q.1.2.1 = 0 ∧ q.1.2.2 = 0} := by
      rw [ha]; rfl
    intro hcon
    have : (φ (1, 0)).1 = (0, 0, 0) :=
      Prod.ext (Prod.mk.inj hcon).1 (Prod.ext h1.1 h1.2)
    exact h10 (hφ.injective (Subtype.ext (this.trans hO.symm)))
  have hmeetv : (φ '' ({(0, 0)}ᶜ : Set (ℝ × ℝ)) ∩
      {q : PlaneWithLine | q.1.2.2 ≠ 0}).Nonempty := by
    refine ⟨φ p, ⟨p, hp0, rfl⟩, ?_⟩
    have := congrArg (fun q : PlaneWithLine => q.1.2.2) hp
    simp only at this
    show (φ p).1.2.2 ≠ 0
    rw [this]
    exact (half_pos hε).ne'
  obtain ⟨q, -, hq1, hq2⟩ := hconn _ _ hu hv hcover hmeetu hmeetv
  rcases q.2 with h | ⟨h1, h2⟩
  · exact hq2 h
  · exact hq1 (Prod.ext h1 h2)

end Plane

section Torus

/-- Example: on the torus `Circle × Circle`, the horizontal circle `w = 1` and the vertical
circle `z = 1` cross once. -/
theorem crossOnce_torus_horizontal_vertical :
    CrossOnce {x : Circle × Circle | x.2 = 1} {x : Circle × Circle | x.1 = 1} := by
  refine ⟨Prod.map circleArc circleArc,
    isOpenEmbedding_circleArc.prodMap isOpenEmbedding_circleArc, ?_, ?_, ?_⟩
  · ext x
    simp only [mem_inter_iff, mem_ofPred_eq, mem_singleton_iff, Prod.map_apply, circleArc_zero]
    constructor
    · rintro ⟨h2, h1⟩
      exact Prod.ext h1 h2
    · rintro rfl
      exact ⟨rfl, rfl⟩
  · ext p
    simp [circleArc_eq_one]
  · ext p
    simp [circleArc_eq_one]

/-- The shear `(z, w) ↦ (z, z * w)` of the torus, a homeomorphism. -/
noncomputable def torusShear : Circle × Circle ≃ₜ Circle × Circle :=
  Homeomorph.shearMulRight Circle

/-- Example: the diagonal `z = w` of the torus crosses the vertical circle `z = 1` once. -/
theorem crossOnce_torus_diagonal_vertical :
    CrossOnce {x : Circle × Circle | x.1 = x.2} {x : Circle × Circle | x.1 = 1} := by
  have h := (crossOnce_image_homeomorph torusShear).2 crossOnce_torus_horizontal_vertical
  have h1 : torusShear '' {x : Circle × Circle | x.2 = 1} = {x : Circle × Circle | x.1 = x.2} := by
    ext x
    simp only [mem_image, mem_ofPred_eq, torusShear, Homeomorph.shearMulRight_coe, Prod.exists,
      Prod.ext_iff]
    constructor
    · rintro ⟨z, w, hw, hz, hzw⟩
      rw [← hz, ← hzw, hw, mul_one]
    · intro hx
      exact ⟨x.1, 1, rfl, rfl, by simpa using hx⟩
  have h2 : torusShear '' {x : Circle × Circle | x.1 = 1} = {x : Circle × Circle | x.1 = 1} := by
    ext x
    simp only [mem_image, mem_ofPred_eq, torusShear, Homeomorph.shearMulRight_coe, Prod.exists,
      Prod.ext_iff]
    constructor
    · rintro ⟨z, w, hz, hz', -⟩
      rw [← hz', hz]
    · intro hx
      exact ⟨1, x.2, rfl, hx.symm, by simp⟩
  rwa [h1, h2] at h

/-- Example: the diagonal `z = w` of the torus crosses the horizontal circle `w = 1` once. -/
theorem crossOnce_torus_diagonal_horizontal :
    CrossOnce {x : Circle × Circle | x.1 = x.2} {x : Circle × Circle | x.2 = 1} := by
  have h := (crossOnce_image_homeomorph (Homeomorph.prodComm Circle Circle)).2
    crossOnce_torus_diagonal_vertical
  have h1 : Homeomorph.prodComm Circle Circle '' {x : Circle × Circle | x.1 = x.2} =
      {x : Circle × Circle | x.1 = x.2} := by
    ext x
    simp only [mem_image, mem_ofPred_eq, Homeomorph.coe_prodComm, Prod.exists, Prod.swap_prod_mk]
    constructor
    · rintro ⟨z, w, rfl, rfl⟩
      rfl
    · intro hx
      exact ⟨x.2, x.1, hx.symm, rfl⟩
  have h2 : Homeomorph.prodComm Circle Circle '' {x : Circle × Circle | x.1 = 1} =
      {x : Circle × Circle | x.2 = 1} := by
    ext x
    simp only [mem_image, mem_ofPred_eq, Homeomorph.coe_prodComm, Prod.exists, Prod.swap_prod_mk]
    constructor
    · rintro ⟨z, w, rfl, rfl⟩
      rfl
    · intro hx
      exact ⟨x.2, x.1, hx, rfl⟩
  rwa [h1, h2] at h

/-- Example: the antidiagonal `z * w = 1` of the torus crosses the vertical circle `z = 1`
once. -/
theorem crossOnce_torus_antidiagonal_vertical :
    CrossOnce {x : Circle × Circle | x.1 * x.2 = 1} {x : Circle × Circle | x.1 = 1} := by
  have h := (crossOnce_image_homeomorph torusShear.symm).2 crossOnce_torus_horizontal_vertical
  have h1 : torusShear.symm '' {x : Circle × Circle | x.2 = 1} =
      {x : Circle × Circle | x.1 * x.2 = 1} := by
    ext x
    rw [Homeomorph.image_symm]
    simp [torusShear]
  have h2 : torusShear.symm '' {x : Circle × Circle | x.1 = 1} =
      {x : Circle × Circle | x.1 = 1} := by
    ext x
    rw [Homeomorph.image_symm]
    simp [torusShear]
  rwa [h1, h2] at h

/-- Example on a punctured torus: after removing a point off the horizontal and the vertical
circle, these two circles still cross once. -/
theorem crossOnce_puncturedTorus (x₀ : Circle × Circle) (h1 : x₀.1 ≠ 1) (h2 : x₀.2 ≠ 1) :
    CrossOnce {x : {x : Circle × Circle // x ≠ x₀} | x.1.2 = 1}
      {x : {x : Circle × Circle // x ≠ x₀} | x.1.1 = 1} := by
  have hι : IsOpenEmbedding (Subtype.val : {x : Circle × Circle // x ≠ x₀} → Circle × Circle) :=
    (isOpen_compl_singleton (x := x₀)).isOpenEmbedding_subtypeVal
  refine CrossOnce.of_image hι ?_
  have e1 : Subtype.val '' {x : {x : Circle × Circle // x ≠ x₀} | x.1.2 = 1} =
      {x : Circle × Circle | x.2 = 1} := by
    ext x
    simp only [mem_image, mem_ofPred_eq, Subtype.exists, exists_and_right, exists_eq_right]
    constructor
    · rintro ⟨-, hx⟩
      exact hx
    · intro hx
      exact ⟨fun h => h2 (h ▸ hx), hx⟩
  have e2 : Subtype.val '' {x : {x : Circle × Circle // x ≠ x₀} | x.1.1 = 1} =
      {x : Circle × Circle | x.1 = 1} := by
    ext x
    simp only [mem_image, mem_ofPred_eq, Subtype.exists, exists_and_right, exists_eq_right]
    constructor
    · rintro ⟨-, hx⟩
      exact hx
    · intro hx
      exact ⟨fun h => h1 (h ▸ hx), hx⟩
  rw [e1, e2]
  exact crossOnce_torus_horizontal_vertical

/-- Non-example: two parallel circles of the torus do not cross once. -/
theorem not_crossOnce_torus_parallel (c : Circle) (hc : c ≠ 1) :
    ¬ CrossOnce {x : Circle × Circle | x.2 = 1} {x : Circle × Circle | x.2 = c} := by
  refine not_crossOnce_of_disjoint (Set.disjoint_left.2 ?_)
  intro x hx hx'
  exact hc (hx'.symm.trans hx)

/-- Non-example: the horizontal circle `w = 1` of the torus and the curve `w = z²` meet in two
points, so they do not cross once. -/
theorem not_crossOnce_torus_two_points :
    ¬ CrossOnce {x : Circle × Circle | x.2 = 1} {x : Circle × Circle | x.2 = x.1 ^ 2} := by
  intro h
  obtain ⟨φ, -, hab, -, -⟩ := h
  have hne : Circle.exp Real.pi ≠ 1 := by
    intro h
    obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 h
    have hpi := Real.pi_pos
    have h2 : (1 : ℝ) = (n : ℝ) * 2 := by
      have : Real.pi * 1 = Real.pi * ((n : ℝ) * 2) := by linarith
      exact mul_left_cancel₀ hpi.ne' this
    have h3 : ((2 * n : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
    have h4 : 2 * n = 1 := by exact_mod_cast h3
    omega
  have hsq : Circle.exp Real.pi ^ 2 = 1 := by
    rw [← Circle.exp_nsmul]
    simpa [two_mul] using Circle.exp_two_pi
  have m1 : ((1, 1) : Circle × Circle) ∈
      {x : Circle × Circle | x.2 = 1} ∩ {x : Circle × Circle | x.2 = x.1 ^ 2} := by
    simp
  have m2 : ((Circle.exp Real.pi, 1) : Circle × Circle) ∈
      {x : Circle × Circle | x.2 = 1} ∩ {x : Circle × Circle | x.2 = x.1 ^ 2} := by
    simp [hsq]
  rw [hab] at m1 m2
  have := m1.trans m2.symm
  exact hne (congrArg Prod.fst this).symm

/-- Value: on the torus, the curves of coprime slopes `(p, q)` and `(r, s)` cross once exactly
when `|p * s - q * r| = 1`.  In general they meet in `|p * s - q * r|` points. -/
theorem crossOnce_torus_slopes_iff {p q r s : ℤ} (hpq : IsCoprime p q) (hrs : IsCoprime r s) :
    CrossOnce (range fun z : Circle => (z ^ p, z ^ q)) (range fun z : Circle => (z ^ r, z ^ s)) ↔
      |p * s - q * r| = 1 := by
  constructor
  · intro h
    have henc := h.encard_inter
    by_cases hd : p * s - q * r = 0
    · exfalso
      -- the two curves coincide along the first one, which has more than one point
      have hsub : (range fun z : Circle => (z ^ p, z ^ q)) ⊆
          range fun z : Circle => (z ^ r, z ^ s) := by
        rw [Torus.range_slopeMap_eq_kernel hrs]
        rintro _ ⟨z, rfl⟩
        show (z ^ p) ^ (-s) * (z ^ q) ^ r = 1
        rw [← zpow_mul, ← zpow_mul, ← zpow_add]
        have e : p * -s + q * r = 0 := by linarith
        rw [e, zpow_zero]
      rw [inter_eq_left.2 hsub] at henc
      obtain ⟨x, hx⟩ := encard_eq_one.1 henc
      have h1 : ((1 : Circle) ^ p, (1 : Circle) ^ q) ∈ ({x} : Set (Circle × Circle)) :=
        hx ▸ mem_range_self (f := fun z : Circle => (z ^ p, z ^ q)) 1
      have h2 : ((-1 : Circle) ^ p, (-1 : Circle) ^ q) ∈ ({x} : Set (Circle × Circle)) :=
        hx ▸ mem_range_self (f := fun z : Circle => (z ^ p, z ^ q)) (-1)
      have h3 := Torus.slopeMap_injective hpq (h1.trans h2.symm)
      exact Circle.neg_ne_self 1 h3.symm
    · have hn := Torus.ncard_range_slopeMap_inter hpq hrs hd
      obtain ⟨x, hx⟩ := encard_eq_one.1 henc
      rw [hx, ncard_singleton] at hn
      rw [Int.abs_eq_natAbs, ← hn]
      rfl
  · intro h
    -- reduce to determinant one by reversing the second curve
    have key : ∀ {r s : ℤ}, p * s - q * r = 1 →
        CrossOnce (range fun z : Circle => (z ^ p, z ^ q))
          (range fun z : Circle => (z ^ r, z ^ s)) := by
      intro r s hdet
      have hdet' : p * s - r * q = 1 := by linarith
      have h0 : CrossOnce (range fun z : Circle => (z ^ (1 : ℤ), z ^ (0 : ℤ)))
          (range fun z : Circle => (z ^ (0 : ℤ), z ^ (1 : ℤ))) := by
        rw [Torus.range_slopeMap_one_zero, Torus.range_slopeMap_zero_one]
        exact crossOnce_torus_horizontal_vertical
      have h1 := (crossOnce_image_homeomorph (Torus.linDiffeomorph hdet').toHomeomorph).2 h0
      have e1 : (Torus.linDiffeomorph hdet').toHomeomorph ''
          (range fun z : Circle => (z ^ (1 : ℤ), z ^ (0 : ℤ))) =
          range fun z : Circle => (z ^ p, z ^ q) := by
        have := Torus.linMap_image_range_slopeMap p r q s 1 0
        simp only [mul_one, mul_zero, add_zero] at this
        exact this
      have e2 : (Torus.linDiffeomorph hdet').toHomeomorph ''
          (range fun z : Circle => (z ^ (0 : ℤ), z ^ (1 : ℤ))) =
          range fun z : Circle => (z ^ r, z ^ s) := by
        have := Torus.linMap_image_range_slopeMap p r q s 0 1
        simp only [mul_one, mul_zero, zero_add] at this
        exact this
      rwa [e1, e2] at h1
    rcases abs_eq (zero_le_one' ℤ) |>.1 h with h1 | h1
    · exact key h1
    · have h2 := key (r := -r) (s := -s) (by linarith)
      rwa [Torus.range_slopeMap_neg] at h2

/-- The diagonal `z ↦ (z, z)` and the antidiagonal `z ↦ (z, z⁻¹)` of the torus are different
curves. -/
theorem range_diagonal_ne_range_antidiagonal :
    (range fun z : Circle => (z, z)) ≠ range fun z : Circle => (z, z⁻¹) := by
  intro h
  have hm : ((Circle.exp (Real.pi / 2), Circle.exp (Real.pi / 2)) : Circle × Circle) ∈
      range fun z : Circle => (z, z⁻¹) := h ▸ mem_range_self (Circle.exp (Real.pi / 2))
  obtain ⟨z, hz⟩ := hm
  have h1 : z = Circle.exp (Real.pi / 2) := congrArg Prod.fst hz
  have h2 : z⁻¹ = Circle.exp (Real.pi / 2) := congrArg Prod.snd hz
  rw [h1, ← Circle.exp_neg, Circle.exp_eq_exp] at h2
  obtain ⟨m, hm⟩ := h2
  have hpi := Real.pi_pos
  have h3 : (-1 : ℝ) = 2 * m := by
    have : Real.pi * (-1 : ℝ) = Real.pi * (2 * m) := by linear_combination hm
    exact mul_left_cancel₀ hpi.ne' this
  have h4 : (-1 : ℤ) = 2 * m := by exact_mod_cast h3
  omega

/-- Value: on the torus exactly two curves cross both the horizontal circle, of slope `(1, 0)`,
and the vertical circle, of slope `(0, 1)`, once: the diagonal `z ↦ (z, z)` and the
antidiagonal `z ↦ (z, z⁻¹)`.  These are the two curves into which Bullock and Przytycki resolve
the product of the first two. -/
theorem crossOnce_torus_both_iff {p q : ℤ} (hpq : IsCoprime p q) :
    (CrossOnce {x : Circle × Circle | x.2 = 1} (range fun z : Circle => (z ^ p, z ^ q)) ∧
      CrossOnce {x : Circle × Circle | x.1 = 1} (range fun z : Circle => (z ^ p, z ^ q))) ↔
      (range fun z : Circle => (z ^ p, z ^ q)) = (range fun z : Circle => (z, z)) ∨
        (range fun z : Circle => (z ^ p, z ^ q)) = range fun z : Circle => (z, z⁻¹) := by
  have e1 : (fun z : Circle => (z, z)) = fun z : Circle => (z ^ (1 : ℤ), z ^ (1 : ℤ)) := by
    funext z
    simp
  have e2 : (fun z : Circle => (z, z⁻¹)) = fun z : Circle => (z ^ (1 : ℤ), z ^ (-1 : ℤ)) := by
    funext z
    simp
  rw [← Torus.range_slopeMap_one_zero, ← Torus.range_slopeMap_zero_one, e1, e2]
  constructor
  · rintro ⟨h1, h2⟩
    rw [crossOnce_torus_slopes_iff isCoprime_one_left hpq] at h1
    rw [crossOnce_torus_slopes_iff isCoprime_one_right hpq] at h2
    have hq : q = 1 ∨ q = -1 := by
      rcases abs_eq (zero_le_one' ℤ) |>.1 h1 with h | h
      · left; linarith
      · right; linarith
    have hp : p = 1 ∨ p = -1 := by
      rcases abs_eq (zero_le_one' ℤ) |>.1 h2 with h | h
      · right; linarith
      · left; linarith
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · right
      have := Torus.range_slopeMap_neg 1 (-1)
      rwa [neg_neg] at this
    · exact Or.inl (Torus.range_slopeMap_neg 1 1)
  · rintro (h | h) <;> rw [h]
    · exact ⟨(crossOnce_torus_slopes_iff isCoprime_one_left isCoprime_one_left).2 (by norm_num),
        (crossOnce_torus_slopes_iff isCoprime_one_right isCoprime_one_left).2 (by norm_num)⟩
    · exact ⟨(crossOnce_torus_slopes_iff isCoprime_one_left isCoprime_one_left).2 (by norm_num),
        (crossOnce_torus_slopes_iff isCoprime_one_right isCoprime_one_left).2 (by norm_num)⟩

end Torus

end Surface
