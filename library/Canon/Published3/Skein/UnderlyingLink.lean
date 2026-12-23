/-
The link of the cores of a family of annuli and Möbius bands.
-/
import Canon.Knot.Basic
import Canon.Skein.TwistedBand
import Mathlib.Algebra.Order.ToIntervalMod

/-!
# The underlying link of a link of annuli and Möbius bands

A framed link in the wide sense of Przytycki is a disjoint union of embedded annuli and Möbius
bands.  Forgetting the framing, each band leaves its core, a closed curve, and the cores form a
link in the usual sense.

## Main definition

* `Published3.TwistedBands.underlyingLink hb`: the link of the cores of the family of bands `b`.
-/

open scoped Manifold ContDiff

namespace Published3.TwistedBands

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I ∞ M] {n : ℕ} {b : Fin n → ℝ × ℝ → M}

/-- The core of each band, annulus or Möbius band, is a closed curve of period `2π`. -/
theorem periodic_core (hb : Skein.IsTwistedBandFamily I b) (i : Fin n) :
    Function.Periodic (fun s => b i (s, 0)) (2 * Real.pi) := by
  intro s
  rcases hb.2.1 i with h | h
  · exact h s 0
  · simpa using h s 0

/-- The **underlying link** of a link of annuli and Möbius bands: its `i`-th component is the core
`s ↦ b i (s, 0)` of the `i`-th band, run in the direction in which the band is parametrised.

See more: abdiel-frohman-frobenius p.3
See more: przytycki-skein-modules-handbook p.28
Convention: the bands are those of `Skein.IsTwistedBandFamily`, images of the strip `ℝ × [-1, 1]` whose centre line goes to the core; the numbering and the directions of the components are those of the parametrised bands. -/
def underlyingLink (hb : Skein.IsTwistedBandFamily I b) : Knot.Link I M n where
  toFun i s := b i (s, 0)
  contMDiff' i := (hb.1 i).comp (contMDiff_id.prodMk_space contMDiff_const)
  periodic' := periodic_core hb
  mfderiv_ne_zero' i t h := by
    have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (b i) (t, 0) := (hb.1 i).mdifferentiableAt (by simp)
    have hline : HasFDerivAt (fun s : ℝ => (s, (0 : ℝ)))
        ((ContinuousLinearMap.id ℝ ℝ).prod 0) t := (hasFDerivAt_id t).prodMk (hasFDerivAt_const _ _)
    have hcomp := hd.hasMFDerivAt.comp t hline.hasMFDerivAt
    have h1 : mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (t, 0) ((1 : ℝ), (0 : ℝ)) = 0 := by
      have := DFunLike.congr_fun (hcomp.mfderiv.symm.trans h) (1 : ℝ)
      exact this
    have h2 := hb.2.2.1 i t 0 (by simp) (h1.trans (map_zero _).symm)
    exact one_ne_zero (congrArg Prod.fst h2)
  injective' i j s t h := by
    have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
    have hmod : ∀ (k : Fin n) (u : ℝ), b k (toIcoMod hpi 0 u, 0) = b k (u, 0) := fun k u => by
      have := (periodic_core hb k).sub_zsmul_eq (x := u) (toIcoDiv hpi 0 u)
      exact this
    have hmem : ∀ u, toIcoMod hpi 0 u ∈ Set.Ico 0 (2 * Real.pi) := fun u => by
      simpa using toIcoMod_mem_Ico hpi 0 u
    have key := @hb.2.2.2.1 (i, toIcoMod hpi 0 s, 0) ⟨hmem s, by simp⟩
      (j, toIcoMod hpi 0 t, 0) ⟨hmem t, by simp⟩ ((hmod i s).trans (h.trans (hmod j t).symm))
    refine ⟨congrArg Prod.fst key, toIcoDiv hpi 0 s - toIcoDiv hpi 0 t, ?_⟩
    have hst : toIcoMod hpi 0 s = toIcoMod hpi 0 t := congrArg (fun x => x.2.1) key
    have e1 := toIcoMod_add_toIcoDiv_zsmul hpi 0 s
    have e2 := toIcoMod_add_toIcoDiv_zsmul hpi 0 t
    rw [zsmul_eq_mul] at e1 e2
    push_cast
    linarith

end Published3.TwistedBands
