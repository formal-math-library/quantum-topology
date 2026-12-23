/-
Simplices and subcomplexes inside the realisation of a simplicial complex.
-/
import Canon.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Topology.ContinuousMap.Basic

/-!
# Characteristic maps of simplices

The geometric realisation `|K|` of a simplicial complex `K` is glued from closed simplices, one for
every simplex of `K`.  So each of these maps continuously to `|K|`, and the realisation of a
subcomplex maps continuously to the realisation of the whole complex.

## Main definitions

* `Published3.simplexMap K σ`: the map of the closed simplex of `σ` to `|K|`.
* `Published3.realizationInclusion h`: the map `|L| → |K|` of a subcomplex `L` of `K`.
-/

namespace Published3

variable {V : Type*}

/-- The **characteristic map** of a simplex `σ` of the simplicial complex `K`: the continuous map
of the closed geometric simplex with the vertices of `σ` to the realisation `|K|` which sends a
point to its class.

See more: standard notion (Friedl, Algebraic topology I - VI, §61.3, definition before Lemma 61.5; Lemma 61.8)
Convention: a point of the closed simplex is given by its barycentric coordinates. -/
def simplexMap (K : AbstractSimplicialComplex V) (σ : K.faces) :
    C(stdSimplex ℝ σ.1, K.realization) where
  toFun x := Quot.mk _ ⟨σ, x⟩
  continuous_toFun := continuous_quot_mk.comp continuous_sigmaMk

/-- The **inclusion `|L| → |K|`** of the realisation of a subcomplex `L` of the simplicial complex
`K`: the point with given barycentric coordinates on a simplex of `L` goes to the point with the
same coordinates on this simplex of `K`.

See more: standard notion (Friedl, Algebraic topology I - VI, §61.3, definition before Lemma 61.5; Lemma
61.8) -/
def realizationInclusion {L K : AbstractSimplicialComplex V} (h : L ≤ K) :
    C(L.realization, K.realization) where
  toFun := Quot.map (fun a => ⟨⟨a.1.1, h a.1.2⟩, a.2⟩) fun _ _ hab => hab
  continuous_toFun := continuous_quot_lift _ <| continuous_quot_mk.comp <| continuous_sigma fun σ =>
    continuous_sigmaMk (σ := fun σ : K.faces => stdSimplex ℝ σ.1) (i := ⟨σ.1, h σ.2⟩)

end Published3
