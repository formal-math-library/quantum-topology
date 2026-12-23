import Canon.Homfly.SkeinCategory.Sanity
import Canon.Published2.HomflySkeinCategory.TangleFunctor

/-!
# Tests for the functor from framed tangles to the skein category

The functor keeps the sign words, the images of tangles satisfy the skein relations and span the
morphisms, and for some parameters no tangle goes to zero.
-/

namespace Published2.HomflySkeinCategoryTests

open CategoryTheory MonoidalCategory Homfly TangleB HomflySkeinCategory

variable {k : Type*} [Field k] (x v : kˣ) (z δ : k)

/-- On objects the functor is the identity of the sign words, so different words have different
images. -/
theorem tangleFunctor_obj (u : List Bool) :
    (tangleFunctor x v z δ).obj (FT.of u) = SkeinCategory.obj x v z δ u ∧
      ∀ w : List Bool, (tangleFunctor x v z δ).obj (FT.of u) = (tangleFunctor x v z δ).obj (FT.of w) →
        u = w :=
  ⟨rfl, fun _ h => congrArg
    (fun X : CategoryTheory.Quotient (skeinTensorIdeal k x v z δ).homRel => X.as.obj) h⟩

/-- The images of the two crossings of upward strands satisfy the crossing relation. -/
theorem map_crossing :
    (↑x⁻¹ : k) • (tangleFunctor x v z δ).map (β_ (FT.of [false]) (FT.of [false])).hom -
        (x : k) • (tangleFunctor x v z δ).map (β_ (FT.of [false]) (FT.of [false])).inv =
      z • 𝟙 ((tangleFunctor x v z δ).obj (FT.of [false, false])) :=
  SkeinCategory.Test.mk_crossing x v z δ

/-- The image of the trivial circle is the scalar `δ`. -/
theorem map_circle :
    (tangleFunctor x v z δ).map Homfly.circle =
      δ • 𝟙 ((tangleFunctor x v z δ).obj (FT.of [])) :=
  SkeinCategory.Test.mk_circle x v z δ

/-- The images of the tangles span the morphisms between two words. -/
theorem span_range_map (u w : FT) :
    Submodule.span k (Set.range fun T : u ⟶ w => (tangleFunctor x v z δ).map T) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun f => ?_
  obtain ⟨g, rfl⟩ := (skeinTensorIdeal k x v z δ).quotientFunctor_map_surjective
    (wordObj k u) (wordObj k w) f
  induction g using FreeLinear.hom_induction with
  | zero => rw [Functor.map_zero]; exact zero_mem _
  | add f g hf hg => rw [Functor.map_add]; exact add_mem hf hg
  | smul r f hf => rw [Functor.map_smul]; exact Submodule.smul_mem _ r hf
  | hsingle T => exact Submodule.subset_span ⟨T, rfl⟩

/-- For `v = x`, `z = x⁻¹ - x` and `δ = 1` no tangle goes to zero. -/
theorem map_ne_zero {u w : FT} (T : u ⟶ w) :
    (tangleFunctor x x ((↑x⁻¹ : k) - x) 1).map T ≠ 0 :=
  SkeinCategory.Test.mk_ne_zero x T

end Published2.HomflySkeinCategoryTests
