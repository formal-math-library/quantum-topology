/-
Tests for the underlying link of a link of annuli and Möbius bands.
-/
import Canon.Lemmas.Skein.Cores
import Canon.Lemmas.Skein.StackedCircles
import Canon.Lemmas.Skein.TwistedBandFamily
import Canon.Published3.Skein.UnderlyingLink
import Canon.Skein.TwistedBand.Sanity

/-!
# Tests for the underlying link of a link of annuli and Möbius bands

* Values: every band around the unit circle of `ℝ³`, whatever its twisting, in particular the flat
  annulus and the Möbius band, has the round circle as its underlying link; the two components of a
  link of an annulus and a Möbius band; and the circles of a tower of round cylinders, each run in
  the direction of its cylinder.
* The framing is forgotten: the link lies on the bands, and two families with the same cores have
  the same underlying link.
* For a framed link in the usual sense, a union of annuli, the components are the core curves in
  the sense of `Skein.FramedLink.HasCores`.
-/

namespace Published3.TwistedBands

open scoped Manifold ContDiff
open Skein

/-! ### Values -/

/-- The underlying link of the flat annulus between the circles of radius `1 / 2` and `3 / 2` in
the plane `z = 0` is the unit circle of this plane, run counterclockwise. -/
theorem underlyingLink_annulus (t : ℝ) :
    underlyingLink isTwistedBandFamily_annulus 0 t = !₂[Real.cos t, Real.sin t, 0] := by
  simp [underlyingLink]

/-- The underlying link of the Möbius band around the unit circle is the unit circle, run once and
not twice. -/
theorem underlyingLink_mobius (t : ℝ) :
    underlyingLink isTwistedBandFamily_mobius 0 t = !₂[Real.cos t, Real.sin t, 0] := by
  simp [underlyingLink]

/-- The twisting of a band around the unit circle does not matter: the underlying link is the unit
circle for every twisting angle `θ`. -/
theorem underlyingLink_twistBand {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hper : (∀ s, θ (s + 2 * Real.pi) = θ s) ∨ ∀ s, θ (s + 2 * Real.pi) = θ s + Real.pi) (t : ℝ) :
    underlyingLink (isTwistedBandFamily_twistBand hθ hper) 0 t =
      !₂[Real.cos t, Real.sin t, 0] := by
  simp [underlyingLink, twistBand]

/-- A link of two bands has an underlying link of two components, in the order of the bands: for
the flat annulus around the unit circle and the Möbius band at height `2` above it, the first
component is the unit circle at height `0` and the second one the unit circle at height `2`. -/
theorem underlyingLink_annulus_mobius (t : ℝ) :
    underlyingLink isTwistedBandFamily_annulus_mobius 0 t = !₂[Real.cos t, Real.sin t, 0] ∧
      underlyingLink isTwistedBandFamily_annulus_mobius 1 t = !₂[Real.cos t, Real.sin t, 2] := by
  constructor
  · simp [underlyingLink, twistBand]
  · ext i
    fin_cases i <;> simp [underlyingLink, twistBand]

/-- The underlying link of a tower of `n` round cylinders, around the circles of radius `1` at the
heights `0, 3, 6, …` in `ℂ × ℝ`: its `i`-th component is the circle at height `3 i`, run
counterclockwise if `e i = 1` and clockwise if `e i = -1`, as the band is. -/
theorem underlyingLink_tower {n : ℕ} {e : Fin n → ℝ} (he : ∀ i, e i = 1 ∨ e i = -1) (i : Fin n)
    (t : ℝ) :
    underlyingLink (StackedCircles.isBandFamily_bands he
      (StackedCircles.two_lt_abs_heights_sub n)).isTwistedBandFamily i t =
        ((Circle.exp (e i * t) : ℂ), 3 * (i : ℝ)) := by
  have h : 2 * Real.pi * (e i * (t / (2 * Real.pi))) = e i * t := by field_simp
  refine Prod.ext ?_ (by simp [underlyingLink, StackedCircles.heights])
  simp only [underlyingLink, StackedCircles.bands_apply, StackedCircles.curve, h]

/-! ### First properties -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I ∞ M] {n : ℕ} {b b' : Fin n → ℝ × ℝ → M}

/-- The underlying link lies on the bands. -/
theorem carrier_underlyingLink_subset (hb : IsTwistedBandFamily I b) :
    (underlyingLink hb).carrier ⊆ bandSet b := by
  intro x hx
  obtain ⟨i, s, rfl⟩ := Set.mem_iUnion.1 hx
  exact ⟨i, s, 0, by simp, rfl⟩

/-- Two links of bands with the same cores have the same underlying link. -/
theorem underlyingLink_eq_iff (hb : IsTwistedBandFamily I b) (hb' : IsTwistedBandFamily I b') :
    underlyingLink hb = underlyingLink hb' ↔ ∀ i s, b i (s, 0) = b' i (s, 0) :=
  ⟨fun h i s => congrArg (fun L : Knot.Link I M n => L i s) h, fun h => Knot.Link.ext h⟩

/-- Comparison with the core curves of a framed link in the usual sense, a union of annuli: if the
annuli `b i`, of period `1` in the first variable, sweep out the framed link `L`, then the
components of the underlying link, as maps of the circle, are core curves of `L`. -/
theorem exists_hasCores_underlyingLink {L : FramedLink I M} (hb : IsBandFamily I b)
    (hL : (L : Set M) = bandSet b) :
    ∃ c : Fin n → C(Circle, M), L.HasCores c ∧
      ∀ i s, c i (Circle.exp s) = underlyingLink hb.isTwistedBandFamily i s := by
  refine ⟨fun i => hb.coreLoop i, FramedLink.hasCores_coreLoop hb hL, fun i s => ?_⟩
  have h := hb.coreLoop_exp i (s / (2 * Real.pi))
  rw [mul_div_cancel₀ _ Real.two_pi_pos.ne'] at h
  exact h

end Published3.TwistedBands
