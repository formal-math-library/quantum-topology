/-
The Euler characteristic of a shadow is that of the 4-manifold.
-/
import Canon.Lemmas.HandleCalculus.Collapse.Matching
import Canon.Lemmas.SimplicialComplex.EulerCharacteristicSpace
import Canon.Topology.PiecewiseLinear.Collapse
import Canon.Topology.PiecewiseLinear.Shadow.StateSum

/-!
# The Euler characteristic under collapses

An elementary collapse removes two faces of neighbouring dimensions, and the alternating count of
faces depends only on the polyhedron, so a polyhedron onto which `W` collapses has the Euler
characteristic of `W` in every triangulation.  This is the equation `χ(P) = χ(W)` in Turaev's
shadow formula.

## Main results

* `Geometry.SimplicialComplex.eulerChar_eq_eulerCharacteristic_space`: the count of faces is the
  Euler characteristic of the polyhedron.
* `Geometry.SimplicialComplex.eulerChar_eq_of_reflTransGen_collapse`: invariance under collapses.
* `Geometry.SimplicialComplex.eulerChar_eq_of_polyhedronCollapses`: the equation for shadows.
-/

open Set AlgebraicTopology HandleCalculus

universe u

namespace Geometry.SimplicialComplex

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Euler characteristic of a finite complex as a sum over its finite set of faces. -/
theorem eulerChar_eq_sum (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) :
    K.eulerChar = ∑ s ∈ hK.toFinset, (-1 : ℤ) ^ (s.card + 1) := by
  rw [eulerChar, finsum_set_coe_eq_finsum_mem (f := fun s : Finset E => (-1 : ℤ) ^ (s.card + 1))
    K.faces, finsum_mem_eq_finite_toFinset_sum _ hK]

/-- The alternating count of faces is the Euler characteristic of the polyhedron. -/
theorem eulerChar_eq_eulerCharacteristic_space (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) :
    K.eulerChar = eulerCharacteristic K.space := by
  obtain ⟨_, -, h⟩ := exists_isHomologyFinite_and_eulerCharacteristic_space K hK
  rw [h, eulerChar_eq_sum K hK]

/-- Collapses keep the Euler characteristic. -/
theorem eulerChar_eq_of_reflTransGen_collapse {S L : SimplicialComplex ℝ E} (hS : S.faces.Finite)
    (h : Relation.ReflTransGen IsElementaryCollapse S L) : L.eulerChar = S.eulerChar := by
  classical
  induction h with
  | refl => rfl
  | @tail K L hK hstep ih =>
    have hKf := finite_of_reflTransGen hK hS
    obtain ⟨σ, τ, hσ, hτ, -, hcard, -, hfaces⟩ := hstep
    have hLf : L.faces.Finite := hfaces ▸ hKf.subset sdiff_subset
    have hne : τ ≠ σ := fun e => by rw [e] at hcard; omega
    have hset : hLf.toFinset = (hKf.toFinset.erase σ).erase τ := by
      ext s
      simp only [Finite.mem_toFinset, hfaces, mem_sdiff, mem_insert_iff, mem_singleton_iff,
        Finset.mem_erase, not_or]
      tauto
    rw [← ih, eulerChar_eq_sum K hKf, eulerChar_eq_sum L hLf, hset,
      Finset.sum_erase_eq_sub (Finset.mem_erase.2 ⟨hne, hKf.mem_toFinset.2 hτ⟩),
      Finset.sum_erase_eq_sub (hKf.mem_toFinset.2 hσ), hcard]
    ring

/-- A finite triangulation of a polyhedron onto which a finite complex collapses has the Euler
characteristic of that complex. -/
theorem eulerChar_eq_of_polyhedronCollapses {W T : SimplicialComplex ℝ E} {X : Set E}
    (hW : W.faces.Finite) (hT : T.faces.Finite) (hTX : T.space = X)
    (h : PolyhedronCollapses W.space X) : T.eulerChar = W.eulerChar := by
  obtain ⟨S, L, hS, hSW, hLX, hcol⟩ := h
  rw [eulerChar_eq_eulerCharacteristic_space T hT, eulerChar_eq_eulerCharacteristic_space W hW,
    hTX, ← hLX, ← hSW, ← eulerChar_eq_eulerCharacteristic_space L (finite_of_reflTransGen hcol hS),
    ← eulerChar_eq_eulerCharacteristic_space S hS, eulerChar_eq_of_reflTransGen_collapse hS hcol]

end Geometry.SimplicialComplex
