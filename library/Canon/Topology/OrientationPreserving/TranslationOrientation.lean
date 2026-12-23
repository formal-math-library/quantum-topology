/-
The translation-invariant orientation of a real normed space.
-/
import Canon.Lemmas.LocalDegree.Translation
import Canon.TopManifold.ROrientation

/-!
# The translation-invariant orientation of a normed space

Let `E` be a real vector space of finite dimension `n` with a norm, for instance `ℝⁿ`.  The group
`H_n(E, E ∖ {0}; ℤ)` is infinite cyclic.  One of its two generators, moved to all points of `E` by
translations, gives an orientation of `E`.

## Main definitions

* `ComparisonTheorems.LocalDegree.translationOrientation μ₀`: the orientation of `E` whose value at the
  point `z` is the image of the generator `μ₀` under the translation by `z`.
-/

open TopManifold

universe u

namespace ComparisonTheorems.LocalDegree

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

/-- The **translation-invariant orientation** of the real normed space `E` of dimension `n`, for
instance of `ℝⁿ`, that belongs to a generator `μ₀` of the group `H_n(E, E ∖ {0}; ℤ)`.  Its value
`μ_z` at a point `z` is the image of `μ₀` in `H_n(E, E ∖ {z}; ℤ)` under the translation
`y ↦ y + z`, which carries the pair `(E, E ∖ {0})` to the pair `(E, E ∖ {z})`.

See more: standard textbooks
Convention: `n` is the dimension of `E`; in every other degree the groups vanish, and so do all values. -/
noncomputable def translationOrientation (μ₀ : LocalOrientation ℤ n E 0) : ROrientation ℤ n E where
  toFun z := ⟨(translationMap ℤ z n).hom μ₀.val, span_translationMap_eq_top ℤ z n μ₀.span_eq_top⟩
  locally_consistent x := by
    obtain ⟨U, hU, hx, ζ, hζ⟩ := isLocallyConsistent_translationMap ℤ n μ₀.val x
    exact ⟨U, hU, hx, ζ, fun y hy => hζ y hy ▸ span_translationMap_eq_top ℤ y n μ₀.span_eq_top, hζ⟩

end ComparisonTheorems.LocalDegree
