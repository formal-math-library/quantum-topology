/-
The local degree of a map of a finite-dimensional real vector space to itself.
-/
import Canon.AlgebraicTopology.RelativeHomology
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The local degree at an isolated point of a fibre

Let `E` be a real vector space of finite dimension `n` and `x` a point of `E`.  Suppose that the map
`g : E → E` is continuous on an open neighbourhood `W` of `x` and takes the value `g x` there only
at `x`.  Then `g` maps the pair `(W, W ∖ {x})` to the pair `(E, E ∖ {g x})`.  The local degree of
`g` at `x` compares the induced map `g_*` of singular homology in degree `n` with the one of the
translation that carries `x` to `g x`.  No generator of a homology group and no derivative is used.

## Main definitions

* `ComparisonTheorems.LocalDegree.localHomologyMap f p q hf i`: the map induced by `f` of
  `H_i(X, X ∖ {p}; ℤ)` to `H_i(Y, Y ∖ {q}; ℤ)`.
* `ComparisonTheorems.LocalDegree.HasLocalDegreeOn g W x d`: the local degree of `g` at `x`, read in the
  neighbourhood `W`, is `d`.
-/

open AlgebraicTopology CategoryTheory Set

universe u

namespace ComparisonTheorems.LocalDegree

/-- The map `f_* : H_i(X, X ∖ {p}; ℤ) → H_i(Y, Y ∖ {q}; ℤ)` **induced on local homology** by a
continuous map `f : X → Y` which takes the value `q` at no point other than `p`, so that it maps the
pair `(X, X ∖ {p})` to the pair `(Y, Y ∖ {q})`.

See more: standard textbooks -/
noncomputable def localHomologyMap {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (p : X) (q : Y) (hf : ∀ y, f y = q → y = p) (i : ℕ) :
    relativeHomology ℤ (univ : Set X) {p}ᶜ (subset_univ _) i ⟶
      relativeHomology ℤ (univ : Set Y) {q}ᶜ (subset_univ _) i :=
  relativeHomology.map ℤ f (subset_univ {p}ᶜ) (subset_univ {q}ᶜ) (mapsTo_univ _ _)
    (fun y hy h => hy (hf y h)) i

/-- The map `g : E → E` of a real vector space of finite dimension `n` **has the local degree** `d`
at the point `x`, read in `W`, if `W` is an open neighbourhood of `x` on which `g` is continuous and
takes the value `g x` only at `x`, and `g_* = d · t_* ∘ j`.  Here
`g_* : H_n(W, W ∖ {x}; ℤ) → H_n(E, E ∖ {g x}; ℤ)` is induced by `g`, the map
`j : H_n(W, W ∖ {x}; ℤ) → H_n(E, E ∖ {x}; ℤ)` by the inclusion, and
`t_* : H_n(E, E ∖ {x}; ℤ) → H_n(E, E ∖ {g x}; ℤ)` by the translation `t y = y + (g x - x)`.

See more: Friedl, Algebraic topology I–VI, Section 45.6
Convention: source and target carry the same orientation of `E`, so that a translation has the local degree one. If points other than `x` with the value `g x` lie arbitrarily near `x`, there is no local degree. -/
structure HasLocalDegreeOn {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (g : E → E) (W : Set E) (x : E) (d : ℤ) : Prop where
  isOpen : IsOpen W
  mem : x ∈ W
  continuousOn : ContinuousOn g W
  eq_of_apply_eq : ∀ y ∈ W, g y = g x → y = x
  /-- The equation `g_* = d · t_* ∘ j`. -/
  map_eq :
    localHomologyMap ⟨W.domRestrict g, continuousOn.domRestrict⟩ ⟨x, mem⟩ (g x)
        (fun y h => Subtype.ext (eq_of_apply_eq y y.2 h)) (Module.finrank ℝ E) =
      d • (localHomologyMap ⟨Subtype.val, continuous_subtype_val⟩ (⟨x, mem⟩ : W) x
          (fun _ h => Subtype.ext h) (Module.finrank ℝ E) ≫
        localHomologyMap ⟨fun y => y + (g x - x), continuous_id.add continuous_const⟩ x (g x)
          (fun _ h => (eq_sub_of_add_eq h).trans (sub_sub_cancel _ _)) (Module.finrank ℝ E))

end ComparisonTheorems.LocalDegree
