/-
Ricci flows with bubbling-off.
-/
import Canon.Published5.RicciSurgery.CanFlowTo
import Canon.Published5.RicciSurgery.CanonicalNeighbourhood
import Canon.Published5.RicciSurgery.Noncollapsed
import Canon.Published5.RicciSurgery.PinchedTowardPositive
import Canon.Published5.RicciSurgery.Surgery

/-!
# Ricci flows with bubbling-off

* `Published5.RicciSurgery.SurgeryFlow.IsBubblingOff F ε C r δ δ' h Θ κ k`: the surgeries of the
  Ricci flow with surgery `F` and its points of high curvature are controlled by the other
  parameters.
-/

open scoped Manifold ContDiff
open Set

universe u

namespace Published5.RicciSurgery

/-- The Ricci flow with surgery `F` is a Ricci flow with `(r, δ, κ)`-bubbling-off. It is a surgical
solution with the following properties.

* The curvature is pinched toward positive, and the scalar curvature is at most the threshold `Θ`.
* When the threshold is reached, a surgery of scale `h` is made in strong `δ`-necks, with caps that
  are up to `δ'` the standard cap `k`.
* A point with scalar curvature at least `r⁻²` has a canonical neighbourhood with the constants `ε`
  and `C`.
* The flow is `κ`-noncollapsed on the scales up to one.

See more: Bessières, Besson, Maillot, Ricci flow on open 3-manifolds and positive scalar curvature,
arXiv:1001.1458, Section 5.1; Morgan, Tian, Ricci Flow and the Poincaré Conjecture,
arXiv:math/0607607, Chapter 14, (r, δ, κ)-bubbling-off
See more: Bessières, Besson, Maillot (2011), Ricci flow on open 3-manifolds and positive scalar curvature, (r, δ, κ)-surgical solution
Convention: the constants that the sources fix or choose, ε, C, δ', h, Θ and k, are arguments; the manifold may change in a surgery, so it is not asked, as in the first source, that the metric does not grow there; the metrics just after the surgeries satisfy the conditions too. -/
structure SurgeryFlow.IsBubblingOff (F : SurgeryFlow.{u}) (ε C r δ δ' h Θ κ : ℝ)
    (k : RiemannianMetric 3 (EuclideanSpace ℝ (Fin 3))) : Prop extends F.IsSurgicalSolution where
  /-- The curvature is pinched toward positive. -/
  isPinchedTowardPositive (j : Fin (F.card + 1)) (t : Icc (F.start j) (F.finish j)) :
    IsPinchedTowardPositive t (F.metric j t)
  /-- The scalar curvature is at most `Θ`. -/
  scalarCurvature_le (j : Fin (F.card + 1)) (t : Icc (F.start j) (F.finish j)) (x : F.carrier j) :
    scalarCurvature (F.metric j t) x ≤ Θ
  /-- The surgeries are made in strong `δ`-necks of scale `h`. -/
  exists_isSurgery (i : Fin F.card) : ∃ (n : ℕ)
    (e : Fin n → OpenPartialHomeomorph (F.carrier i.castSucc) (EuclideanSpace ℝ (Fin 3)))
    (c : Fin n → OpenPartialHomeomorph (F.carrier i.succ) (EuclideanSpace ℝ (Fin 3))),
      IsSurgery r δ δ' h Θ k (F.metric i.castSucc (F.finish i.castSucc))
        (F.metric i.succ (F.start i.succ)) e (F.next i) c ∧
      ∀ t : Icc (F.start i.castSucc) (F.finish i.castSucc), (t : ℝ) = F.finish i.castSucc → ∀ a,
        ∃ x, F.IsStrongNeck δ i.castSucc t x (e a) ∧
          scalarCurvature (F.metric i.castSucc t) x = (h ^ 2)⁻¹
  /-- The points of high curvature have canonical neighbourhoods. -/
  exists_isCanonicalNeighbourhood (j : Fin (F.card + 1)) (t : Icc (F.start j) (F.finish j))
    (x : F.carrier j) : (r ^ 2)⁻¹ ≤ scalarCurvature (F.metric j t) x →
      ∃ U, F.IsCanonicalNeighbourhood ε C j t x U
  /-- The flow is `κ`-noncollapsed on the scales up to one. -/
  isNoncollapsed : F.IsNoncollapsed κ 1

end Published5.RicciSurgery
