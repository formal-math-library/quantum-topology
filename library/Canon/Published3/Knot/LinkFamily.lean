/-
Smooth families of links, and their projections to a surface.
-/
import Canon.Knot.Basic
import Canon.Published3.Knot.MovingCurves

/-!
# Smooth families of links

An isotopy of links is a smooth family of links that depends on the time.  Two links are isotopic
when such a family leads from one to the other.  Here the family itself is an object, so that its
projection to a surface can be studied: it is a system of moving curves.

## Main definitions

* `Published3.LinkFamily I M n`: smooth families of links with `n` components in the manifold `M`,
  over the time interval `[0, 1]`.
* `Published3.LinkFamily.shadow`: the projection of a family of links to a surface.
-/

open scoped Manifold ContDiff

namespace Published3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

/-- A smooth isotopy of links with `n` components in the manifold `M`: a link for each time from `0`
to `1`, which depends smoothly on the time.  The position `toFun t i s` at the time `t` of the point
with parameter `s` of the `i`-th component is a smooth function of the pair `(t, s)`.

See more: cdm-vassiliev-book p.19
Convention: the time runs from `0` to `1`; the positions are smooth functions at all real times, but only between `0` and `1` do they have to form links. -/
structure LinkFamily (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] (n : ℕ) where
  /-- The position at the time `t` of the point with parameter `s` of the `i`-th component. -/
  toFun : ℝ → Fin n → ℝ → M
  /-- The motion is smooth in the time and the parameter together. -/
  contMDiff' : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞ fun p : ℝ × ℝ => toFun p.1 i p.2
  /-- At each time the curves are the components of a link. -/
  exists_link' : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ L : Knot.Link I M n, ⇑L = toFun t

/-- The projection of a family of links under a smooth map `p` to the surface `F`, as a system of
closed curves that move on the surface.  The links must lie over interior points of the surface. -/
def LinkFamily.shadow {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {n : ℕ} (L : LinkFamily I M n) {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {F : Type*} [TopologicalSpace F] [ChartedSpace H' F] [IsManifold J ∞ F] [T2Space F]
    (hF : Module.finrank ℝ E' = 2) {p : M → F} (hp : ContMDiff I J ∞ p)
    (hL : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i s, J.IsInteriorPoint (p (L.toFun t i s))) :
    MovingCurves J F (Fin n) where
  finrank_eq_two' := hF
  toFun t i s := p (L.toFun t i s)
  domain _ := Set.Ico 0 (2 * Real.pi)
  ordConnected' _ := Set.ordConnected_Ico
  nontrivial' _ := ⟨0, ⟨le_rfl, Real.two_pi_pos⟩, Real.pi, ⟨Real.pi_pos.le, by
    linarith [Real.pi_pos]⟩, Real.pi_pos.ne⟩
  contMDiff' i := hp.comp (L.contMDiff' i)
  interior' t ht i s _ := hL t ht i s

end Published3
