/-
Meridians of a link as a framed link in its complement.
-/
import Canon.Knot.Framed
import Canon.Lemmas.Links2.MeridianBand

/-!
# Meridians as framed links

A meridian of a component of a link lies on the boundary torus of a tubular neighbourhood.  A curve
on a surface is framed by the surface, so a meridian is a framed knot in the complement of the link:
a thin annulus on the boundary torus, or the meridian with vectors that point along the component.

## Main definitions

* `Published2.MeridianBand.meridians T s`: the framed link in the complement of `L` that consists of
  a meridian of each component in `s`, for a tube `T` of `L`.
* `Published2.MeridianBand.framedMeridians T e`: the same meridians for a link in `ℝ³`, numbered and
  with a vector field.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published2.MeridianBand

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {n : ℕ} {L : Knot.Link (𝓡 3) M n}

/-- The **meridians** of the components in `s` of a link `L` in a 3-manifold as a framed link in the
complement of `L`.  For each component `i` in `s` it has one annulus on the boundary torus of the
solid torus `T i` round that component: the points `T i (t, w)` with `‖w‖ = 1` and `|t| ≤ 1`.  Its
core is the meridian `w ↦ T i (0, w)`, which bounds a disc in the solid torus, and the framing is
parallel to the boundary torus.

See more: purcell-hyperbolic-knot-theory p.239
See more: le-colored-jones-a-polynomial p.6
Convention: the framing is that of a curve on a surface, parallel to the surface; a framed link is a union of annuli without orientation. -/
def meridians (T : Knot.Tube L) (s : Finset (Fin n)) : Skein.FramedLink (𝓡 3) L.complement where
  isManifold := by
    have := L.isManifold
    infer_instance
  carrier := {x | ∃ i ∈ s, ∃ (t : ℝ) (w : ℂ), |t| ≤ 1 ∧ ‖w‖ = 1 ∧ T i (t, w) = x}
  exists_bands := by
    refine ⟨s.card, fun k => band T (s.orderEmbOfFin rfl k),
      isBandFamily_band T (s.orderEmbOfFin rfl).injective, ?_⟩
    rw [bandSet_band]
    ext x
    simp only [Set.mem_ofPred_eq, ← Finset.mem_coe (s := s), ← s.range_orderEmbOfFin rfl,
      Set.exists_range_iff]

/-- The meridians of chosen components of a link `L` in `ℝ³`, **framed along the components**: the
`j`-th knot is the meridian `θ ↦ T i (0, e^{iθ})` of the component `i = e j` with respect to the
tube `T`, and its framing is the derivative of `T i` in the direction of the component.

See more: purcell-hyperbolic-knot-theory p.239
See more: le-colored-jones-a-polynomial p.6
Convention: a framed link with numbered components and a vector field, which is tangent to the boundary torus. -/
def framedMeridians {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (T : Knot.Tube L) {m : ℕ}
    (e : Fin m ↪ Fin n) : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m where
  toFun j := T.meridian (e j) 0
  contMDiff' j := (T.meridian (e j)).contMDiff 0
  periodic' j := (T.meridian (e j)).periodic 0
  mfderiv_ne_zero' j := (T.meridian (e j)).mfderiv_ne_zero 0
  injective' j k s t h := by
    obtain rfl : j = k := e.injective (T.injective h).1
    exact ⟨rfl, ((T.meridian (e j)).injective h).2⟩
  framing j θ := fderiv ℝ (T (e j)) (0, Complex.exp (θ * Complex.I)) (1, 0)
  contDiff_framing' j := by
    have h := T.contMDiff (e j)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff] at h
    exact ((h.fderiv_right le_rfl).comp (contDiff_const.prodMk
      Knot.Tube.contDiff_cexp_mul_I)).clm_apply contDiff_const
  periodic_framing' j θ := by
    have h : Complex.exp ((θ + 2 * Real.pi : ℝ) * Complex.I) = Complex.exp (θ * Complex.I) := by
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    exact congrArg (fun w => fderiv ℝ (T (e j)) (0, w) (1, 0)) h
  not_tangent' j θ c h :=
    one_ne_zero ((congrArg Prod.fst (eq_smul_of_fderiv_tube_eq T h)).trans (mul_zero c))

end Published2.MeridianBand
