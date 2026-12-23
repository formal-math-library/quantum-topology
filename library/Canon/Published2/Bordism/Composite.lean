/-
Composites of two oriented bordisms, without collars.
-/
import Canon.Bordism.Ends

/-!
# Composites of two bordisms

Two bordisms, from `M` to `N` and from `N` to `P`, are composed by gluing them along `N`.  As a
topological space the result is determined; its smooth structure is one for which the inclusions of
the two pieces are diffeomorphisms onto their images, and there are many of these, all
diffeomorphic. So one speaks of a composite, with its two inclusions, and not of the composite.  For
instance a bordism that is cut in two along a closed hypersurface is a composite of the two parts.

## Main definition

* `Published2.Bordism.IsComposite W₁ W₂ X j₁ j₂`: by the inclusions `j₁` and `j₂`, the bordism `X`
  is a composite of `W₁` and `W₂`.
-/

open scoped Manifold ContDiff
open Set Function

namespace Published2.Bordism

/-- The bordism `X` from `M` to `P` is a **composite** of the oriented bordisms `W₁` from `M` to `N`
and `W₂` from `N` to `P`, with the inclusions `j₁ : W₁ → X` and `j₂ : W₂ → X`.  Both inclusions are
smooth and injective and preserve orientation; this includes that their differentials are
invertible, also at the points of `N`, so each of them is a diffeomorphism onto its image.  The two
images cover `X`, and they meet exactly in `N`, the outgoing end of `W₁` and incoming end of `W₂`.
The incoming end of `X` is that of `W₁`, and its outgoing end is that of `W₂`.

See more: kock-frobenius-algebras-2d-tqft-notes p.9
Convention: the collars of the three bordisms play no role, only the inclusions of their ends. -/
structure IsComposite {m : ℕ} {M N P : BordismB.ClosedOrientedManifold m} (W₁ : BordismB M N)
    (W₂ : BordismB N P) (X : BordismB M P) (j₁ : W₁.carrier → X.carrier)
    (j₂ : W₂.carrier → X.carrier) : Prop where
  contMDiff_left : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j₁
  contMDiff_right : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j₂
  injective_left : Injective j₁
  injective_right : Injective j₂
  preserves_left : W₁.orientation.Preserves X.orientation j₁
  preserves_right : W₂.orientation.Preserves X.orientation j₂
  range_union : range j₁ ∪ range j₂ = univ
  eq_iff : ∀ w₁ w₂, j₁ w₁ = j₂ w₂ ↔ ∃ y, w₁ = W₁.outEnd y ∧ w₂ = W₂.inEnd y
  left_inEnd : ∀ x, j₁ (W₁.inEnd x) = X.inEnd x
  right_outEnd : ∀ z, j₂ (W₂.outEnd z) = X.outEnd z

end Published2.Bordism
