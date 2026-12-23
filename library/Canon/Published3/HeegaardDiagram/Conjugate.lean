import Canon.Lemmas.Links3.HeegaardDiagram.ConjugateSurface

/-!
# The conjugate of a Heegaard diagram

If the `α`-curves and the `β`-curves of a pointed Heegaard diagram change places and the orientation
of the surface is reversed, the diagram describes the same oriented three-manifold.

## Main definitions

* `Published3.HeegaardDiagram.conjugate D`: the conjugate of the pointed Heegaard diagram `D`.
-/

open Set FloerAnalysis
open scoped ComplexConjugate

noncomputable section

namespace Published3.HeegaardDiagram

open ConjugateSurface

/-- The *conjugate* `(-Σ, β, α, w)` of the pointed Heegaard diagram `D = (Σ, α, β, w)`: the surface
with the reversed orientation, the families of `α`-curves and of `β`-curves exchanged, and the same
basepoints.

See more: hendricks-manolescu-involutive-heegaard-floer p.11
Convention: any number of basepoints; the surface is a Riemann surface, and its conjugate has the reversed orientation. -/
def conjugate (D : PointedDiagram) : PointedDiagram where
  genus := D.genus
  k := D.k
  d := D.d
  d_add_one := D.d_add_one
  d_pos := D.d_pos
  Surface := ConjugateSurface D.Surface
  nonemptySurface := D.nonemptySurface
  isOfType := D.isOfType.of_homeomorph (of D.Surface)
  lower i := of D.Surface ∘ D.upper i
  upper i := of D.Surface ∘ D.lower i
  w := of D.Surface ∘ D.w
  lower_isSmoothEmbedding i :=
    isSmoothEmbedding_comp_surfaceDiffeomorph (diffeomorph D.Surface) (D.upper_isSmoothEmbedding i)
  upper_isSmoothEmbedding i :=
    isSmoothEmbedding_comp_surfaceDiffeomorph (diffeomorph D.Surface) (D.lower_isSmoothEmbedding i)
  lower_disjoint := D.upper_disjoint
  upper_disjoint := D.lower_disjoint
  transverse i j s t h := by
    refine ne_of_eq_of_ne (congrArg Complex.im ?_) (D.transverse j i t s h.symm)
    rw [velocity_of_comp, velocity_of_comp, Complex.conj_conj, mul_comm]
  w_injective := D.w_injective
  w_notMem m h := D.w_notMem m h.symm
  lower_component := D.existsUnique_pushforward (diffeomorph D.Surface) D.upper_component
  upper_component := D.existsUnique_pushforward (diffeomorph D.Surface) D.lower_component

end Published3.HeegaardDiagram
