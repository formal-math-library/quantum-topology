/-
Closed curves on a surface as a framed link in space.
-/
import Canon.Published2.LayeredLink

/-!
# Framed links on a surface

A surface in `ℝ³` frames the closed curves on it: the framing of a curve is a field of vectors
along the curve that are tangent to the surface. So disjoint closed curves on a surface form a
framed link. Here the surface is thickened by a smooth embedding of `S × ℝ` in `ℝ³`, and the curves,
the cores of annular bands, may be pushed off the surface to any level.

## Main definitions

* `Published2.surfaceLink c hc b hb s`: the cores of the bands `b i` at the level `s`, with the
  framing by the surface.
-/

namespace Published2

open scoped Manifold ContDiff
open Set Function BandCoordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]

variable {c : S × ℝ → EuclideanSpace ℝ (Fin 3)} (b : DehnTwist.AnnularBand I S) (s : ℝ)

/-- The core of a band at a level is a smooth curve. -/
private theorem hasDerivAt_core (hc : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ c) (t : ℝ) :
    HasDerivAt (fun t : ℝ => c (b.core (Circle.exp t), s))
      (fderiv ℝ (c ∘ coords b) (t, 0, s) (1, 0, 0)) t := by
  refine (hasDerivAt_comp_coords b hc (HasDerivAt.prodMk (hasDerivAt_id' t)
    (HasDerivAt.prodMk (hasDerivAt_const t (0 : ℝ)) (hasDerivAt_const t s)))
    ⟨by norm_num, by norm_num⟩).congr_of_eventuallyEq (.of_forall fun t => ?_)
  exact congrArg c (coords_core b t s).symm

/-- The framing by the surface in the coordinates around the core. -/
private theorem framing_eq (hc : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ c) (t : ℝ) :
    LayeredLink.framing c b s 0 t = fderiv ℝ (c ∘ coords b) (t, 0, s) (0, 1, 0) := by
  have h := (hasDerivAt_comp_coords b hc (HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) t)
    (HasDerivAt.prodMk (hasDerivAt_id (0 : ℝ)) (hasDerivAt_const (0 : ℝ) s)))
    ⟨by norm_num, by norm_num⟩).deriv
  simp only [LayeredLink.framing, Int.cast_zero, zero_mul, Real.cos_zero, Real.sin_zero, one_smul,
    zero_smul, add_zero]
  exact h

/-- In the coordinates around the core, the thickened surface is smooth near the core. -/
private theorem contDiff_fderiv (hc : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ c) :
    ContDiff ℝ ∞ fun t : ℝ => fderiv ℝ (c ∘ coords b) (t, 0, s) :=
  ((contDiffOn_comp_coords b hc).fderiv_of_isOpen (isOpen_Ioo.preimage (by fun_prop))
    (m := ∞) (by simp)).comp_contDiff (f := fun t : ℝ => (t, (0 : ℝ), s)) (by fun_prop)
      fun _ => ⟨by norm_num, by norm_num⟩

/-- The **framed link of disjoint closed curves on a surface** `S`, thickened in `ℝ³` by a smooth
embedding `c` of `S × ℝ`. The curves are the cores of annular bands `b 0, …, b (n - 1)` in `S`,
pushed to the level `s`; the bands are parallel to the surface, so that the framing of a curve is
the one by the surface, the direction across its band.

See more: frohman-gelca-torus p.2
See more: ozsvath-szabo-heegaard-floer-homologies p.10
See more: gompf-scharlemann-thompson-property-2r p.10 -/
noncomputable def surfaceLink {n : ℕ} (c : S × ℝ → EuclideanSpace ℝ (Fin 3))
    (hc : Manifold.IsSmoothEmbedding (I.prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ c)
    (b : Fin n → DehnTwist.AnnularBand I S)
    (hb : Pairwise (Disjoint on fun i => range (b i).core)) (s : ℝ) :
    Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n where
  toFun i t := c ((b i).core (Circle.exp t), s)
  contMDiff' i := by
    have h := (contDiffOn_comp_coords (b i) hc.contMDiff).comp_contDiff
      (f := fun t : ℝ => (t, (0 : ℝ), s)) (by fun_prop) fun _ => ⟨by norm_num, by norm_num⟩
    have h1 : (fun t : ℝ => c ((b i).core (Circle.exp t), s)) =
        (c ∘ coords (b i)) ∘ fun t => (t, 0, s) :=
      funext fun t => (congrArg c (coords_core (b i) t s)).symm
    exact (h1 ▸ h).contMDiff
  periodic' i t := by simp only [Circle.periodic_exp t]
  mfderiv_ne_zero' i t h := by
    have h1 := (hasDerivAt_core (b i) s hc.contMDiff t).deriv
    rw [mfderiv_eq_fderiv] at h
    rw [← fderiv_apply_one_eq_deriv, h] at h1
    simpa using injective_fderiv_comp_coords (b i) hc.isImmersion (p := (t, 0, s))
      ⟨by norm_num, by norm_num⟩ (h1.symm.trans (map_zero _).symm)
  injective' i j t t' h := by
    have h1 : (b i).core (Circle.exp t) = (b j).core (Circle.exp t') :=
      (Prod.ext_iff.1 (hc.isEmbedding.injective h)).1
    obtain rfl : i = j := by_contra fun h2 =>
      disjoint_left.1 (hb h2) (mem_range_self _) ⟨_, h1.symm⟩
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst ((b i).isEmbedding.injective h1))
    exact ⟨rfl, m, by rw [hm]; ring⟩
  framing i := LayeredLink.framing c (b i) s 0
  contDiff_framing' i := by
    rw [funext (framing_eq (b i) s hc.contMDiff)]
    exact (contDiff_fderiv (b i) s hc.contMDiff).clm_apply contDiff_const
  periodic_framing' i t := by simp only [LayeredLink.framing, Int.cast_zero, zero_mul,
    Circle.periodic_exp t]
  not_tangent' i t r h := by
    rw [(hasDerivAt_core (b i) s hc.contMDiff t).deriv, ← map_smul,
      framing_eq (b i) s hc.contMDiff] at h
    have h1 := injective_fderiv_comp_coords (b i) hc.isImmersion (p := (t, 0, s))
      ⟨by norm_num, by norm_num⟩ h
    simp at h1

end Published2
