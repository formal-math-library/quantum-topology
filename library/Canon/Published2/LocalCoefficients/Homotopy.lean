import Canon.Lemmas.Links2.SingularHomology.Prism
import Canon.Published2.LocalCoefficients.Map
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-!
# Homotopies and singular chains with local coefficients

Let `F` be a homotopy between two maps `f` and `g` from `X` to `Y`, and let `L` be a system of local
coefficients on `Y`.  The transport along the tracks of the homotopy identifies the pullbacks of `L`
along `f` and `g`.  The prism operator is a chain homotopy between the maps of singular chains with
local coefficients that `f` and `g` induce.

## Main definitions

* `Published2.LocalCoefficients.homotopyIso F L`: the isomorphism from `f*L` to `g*L`.
* `Published2.LocalCoefficients.mapEnd F L n`: the map of singular chains at the end of a homotopy.
* `Published2.LocalCoefficients.prismOperator F L n`: the prism operator.
-/

universe u u' v w

open CategoryTheory

noncomputable section

namespace Published2.LocalCoefficients

variable {R : Type v} [CommRing R] {X : Type u} [TopologicalSpace X] {Y : Type u'}
  [TopologicalSpace Y] {f g : C(X, Y)}

/-- The isomorphism from the pullback `f*L` to the pullback `g*L` of a system of local coefficients
`L` that a **homotopy** `F` from `f` to `g` gives: the transport from the fibre over `f x` to the
fibre over `g x` along the track `t ↦ F (t, x)` of the point `x`.

See more: standard textbooks -/
def homotopyIso (F : f.Homotopy g) (L : LocalSystem.{u', v, w} R Y) : pullback f L ≅ pullback g L :=
  Functor.isoWhiskerRight (asIso (FundamentalGroupoidFunctor.homotopicMapsNatIso F)) L

/-- The map of singular chains with local coefficients at the **end of a homotopy** `F` from `f` to
`g`.  It sends a singular simplex `σ` to `g ∘ σ`, and its coefficient, an element of the fibre over
`f(σ(e₀))`, to the transport along the track of the point `σ(e₀)`, an element of the fibre over
`g(σ(e₀))`.

See more: standard textbooks -/
def mapEnd (F : f.Homotopy g) (L : LocalSystem.{u', v, w} R Y) (n : ℕ) :
    Chain (pullback f L) n →ₗ[R] Chain L n :=
  map g (homotopyIso F L).hom n

open scoped Classical in
/-- The **prism operator** with local coefficients, for a homotopy `F : I × X → Y` from `f` to `g`
and a system `L` of local coefficients on `Y`.  It sends a singular simplex `σ : Δⁿ → X` with the
coefficient `a` to the sum over `i = 0, …, n` of `(-1) ^ i` times the composite of `F ∘ (1 × σ)`, a
map from the prism `I × Δⁿ` to `Y`, with the affine simplex `[v₀, …, vᵢ, wᵢ, …, wₙ]`, with the same
coefficient `a`.  Here `vₖ` and `wₖ` are the vertices of the bottom and of the top of the prism; the
image of `v₀` is `f(σ(e₀))`, the point over which `a` lies.

See more: standard textbooks
See more: costello-tcft-calabi-yau p.48 -/
def prismOperator (F : f.Homotopy g) (L : LocalSystem.{u', v, w} R Y) (n : ℕ) :
    Chain (pullback f L) n →ₗ[R] Chain L (n + 1) :=
  DFinsupp.lsum R fun σ => ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) •
    (DFinsupp.lsingle (F.toContinuousMap.comp (((ContinuousMap.id unitInterval).prodMap σ).comp
      (SingularHomology.prismSimplex (Prism.vertices (fun k => (0, k)) (fun k => (1, k)) i)))) ∘ₗ
        (L.map (eqToHom (FundamentalGroupoid.ext
          (SingularHomology.apply_vertex_zero F σ i)))).hom)

end Published2.LocalCoefficients
