/-
The surgery link of a word of Dehn twists, layered in a thickened surface.
-/
import Canon.Knot.Framed
import Canon.Published2.DehnTwist.SignedBand
import Canon.Lemmas.Links2.Surface.BandCoordinates
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Layered links

Let a surface `S` be thickened in `ℝ³`, by a smooth embedding of `S × ℝ`.  A word of Dehn twists of
`S` gives a framed link in `ℝ³`: the core of each twist is placed at a level of its own, and its
framing turns once, relative to the surface, against the sense of the twist.  The surgery on this
link cuts the thickened surface open at the levels and glues it again by the twists.

## Main definitions

* `Published2.LayeredLink.framing`: the framings of a core that turn a number of times relative to
  the surface.
* `Published2.layeredLink`: the layered link of a word of signed bands.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Published2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]

namespace LayeredLink

/-- The *framing with `k` turns relative to the surface* of the core of an annular band `b`, placed
at the level `s` of a surface thickened in `ℝ³` by `c`.  At the angle `t` it is the vector
`cos (k t) X + sin (k t) Y`, where `X` is the velocity across the band and `Y` the velocity
upwards.  For `k = 0` this is the framing by the surface.

See more: standard textbooks
Convention: a framing is a field of vectors along the curve; the turns are counted from `X` to `Y` as the angle grows. -/
def framing (c : S × ℝ → EuclideanSpace ℝ (Fin 3)) (b : DehnTwist.AnnularBand I S) (s : ℝ) (k : ℤ)
    (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  Real.cos (k * t) •
      deriv (fun x : ℝ => c (b (Circle.exp t, projIcc 0 1 zero_le_one (1 / 2 + x)), s)) 0 +
    Real.sin (k * t) • deriv (fun y : ℝ => c (b.core (Circle.exp t), y)) s

open BandCoordinates

variable {c : S × ℝ → EuclideanSpace ℝ (Fin 3)} (b : DehnTwist.AnnularBand I S) (s : ℝ)

private theorem mem_coords (t : ℝ) : (t, (0 : ℝ), s).2.1 ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) :=
  ⟨by norm_num, by norm_num⟩

private theorem framing_eq (hc : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ c) (k : ℤ) (t : ℝ) :
    framing c b s k t =
      fderiv ℝ (c ∘ coords b) (t, 0, s) (0, Real.cos (k * t), Real.sin (k * t)) := by
  have h1 := (hasDerivAt_comp_coords b hc (HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) t)
    (HasDerivAt.prodMk (hasDerivAt_id (0 : ℝ)) (hasDerivAt_const (0 : ℝ) s)))
    (mem_coords s t)).deriv
  have h2 := (hasDerivAt_comp_coords b hc (HasDerivAt.prodMk (hasDerivAt_const s t)
    (HasDerivAt.prodMk (hasDerivAt_const s (0 : ℝ)) (hasDerivAt_id s))) (mem_coords s t)).deriv
  simp only [coords_core] at h2
  have h3 : ((0 : ℝ), Real.cos (k * t), Real.sin (k * t)) =
      Real.cos (k * t) • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) +
      Real.sin (k * t) • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
    simp
  rw [h3, map_add, map_smul, map_smul]
  exact congrArg₂ _ (congrArg _ h1) (congrArg _ h2)

private theorem hasDerivAt_core (hc : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ c) (t : ℝ) :
    HasDerivAt (fun t : ℝ => c (b.core (Circle.exp t), s))
      (fderiv ℝ (c ∘ coords b) (t, 0, s) (1, 0, 0)) t := by
  refine (hasDerivAt_comp_coords b hc (HasDerivAt.prodMk (hasDerivAt_id' t)
    (HasDerivAt.prodMk (hasDerivAt_const t (0 : ℝ)) (hasDerivAt_const t s)))
    (mem_coords s t)).congr_of_eventuallyEq (.of_forall fun t => ?_)
  exact congrArg c (coords_core b t s).symm

private theorem contDiff_core (hc : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ c) :
    ContDiff ℝ ∞ fun t : ℝ => c (b.core (Circle.exp t), s) := by
  have h := (contDiffOn_comp_coords b hc).comp_contDiff (f := fun t : ℝ => (t, (0 : ℝ), s))
    (by fun_prop) (mem_coords s)
  exact (funext fun t => congrArg c (coords_core b t s)) ▸ h

private theorem contDiff_framing (hc : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ c) (k : ℤ) :
    ContDiff ℝ ∞ (framing c b s k) := by
  have h1 : IsOpen {p : ℝ × ℝ × ℝ | p.2.1 ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)} :=
    isOpen_Ioo.preimage (by fun_prop)
  have h2 := ((contDiffOn_comp_coords b hc).fderiv_of_isOpen h1 (m := ∞) (by simp)).comp_contDiff
    (f := fun t : ℝ => (t, (0 : ℝ), s)) (by fun_prop) (mem_coords s)
  rw [funext (framing_eq b s hc k)]
  exact h2.clm_apply (contDiff_const.prodMk
    ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).prodMk
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))))

private theorem framing_periodic (k : ℤ) : Function.Periodic (framing c b s k) (2 * Real.pi) := by
  intro t
  have h : (k : ℝ) * (t + 2 * Real.pi) = k * t + k * (2 * Real.pi) := by ring
  simp only [framing, h, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi,
    Circle.periodic_exp t]

end LayeredLink

open LayeredLink BandCoordinates in
/-- The **layered link** of a word of signed bands `w 0, …, w (n - 1)` in a surface `S`, thickened
in `ℝ³` by a smooth embedding `c` of `S × ℝ`. Its `i`-th component is the core of the `i`-th band at
the level `i`. If `ε` is the sign of the band, the framing of the component makes `-ε` turns
relative to the surface.

See more: standard textbooks
Convention: the first letter has the lowest level; the turns are counted in the coordinates of the band, from the direction across the band to the direction upwards as the angle grows, so no orientation of the surface is chosen. -/
def layeredLink {n : ℕ} (c : S × ℝ → EuclideanSpace ℝ (Fin 3))
    (hc : Manifold.IsSmoothEmbedding (I.prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ c)
    (w : Fin n → DehnTwist.SignedBand I S) : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n where
  toFun i t := c ((w i).core (Circle.exp t), i)
  contMDiff' i := (contDiff_core _ _ hc.contMDiff).contMDiff
  periodic' i t := by simp only [Circle.periodic_exp t]
  mfderiv_ne_zero' i t h := by
    have h1 := (hasDerivAt_core (w i).toAnnularBand i hc.contMDiff t).deriv
    rw [mfderiv_eq_fderiv] at h
    rw [← fderiv_apply_one_eq_deriv, h] at h1
    simpa using injective_fderiv_comp_coords _ hc.isImmersion (mem_coords _ t)
      (h1.symm.trans (map_zero _).symm)
  injective' i j s t h := by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hc.isEmbedding.injective h)
    have h3 : i = j := Fin.ext (Nat.cast_injective h2)
    subst h3
    refine ⟨rfl, ?_⟩
    have h4 := congrArg Prod.fst ((w i).isEmbedding.injective h1)
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h4
    exact ⟨m, by rw [hm]; ring⟩
  framing i := framing c (w i).toAnnularBand i (-(w i).sign)
  contDiff_framing' i := contDiff_framing _ _ hc.contMDiff _
  periodic_framing' i := framing_periodic _ _ _
  not_tangent' i t r h := by
    rw [(hasDerivAt_core (w i).toAnnularBand i hc.contMDiff t).deriv, ← map_smul,
      framing_eq _ _ hc.contMDiff] at h
    have h1 := Prod.ext_iff.1 (Prod.ext_iff.1 (injective_fderiv_comp_coords _ hc.isImmersion
      (mem_coords _ t) h)).2
    have h2 := Real.sin_sq_add_cos_sq ((-(w i).sign : ℤ) * t)
    simp_all

end Published2
