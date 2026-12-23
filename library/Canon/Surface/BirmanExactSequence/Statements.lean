import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Geometry.Manifold.Instances.Real
import Canon.Surface.Basic
import Canon.Surface.Homeotopy.Push

/-!
# The Birman exact sequence

For a connected oriented surface `S` of finite type with negative Euler characteristic and an
interior point `x`, pushing `x` around loops and forgetting `x` give
`1 → π₁(S, x) → Mod(S, x) → Mod(S) → 1`, with mapping classes of homeomorphisms that fix the
boundary pointwise.

* `Surface.BirmanExactSequence.exists_pushHom`: point pushing is a well defined homomorphism.
* `Surface.BirmanExactSequence.forget_surjective`: forgetting the marked point is surjective.
* `Surface.BirmanExactSequence.ker_forget_eq_range_push`: exactness in the middle.
* `Surface.BirmanExactSequence.push_injective`: point pushing is injective.

The surface carries a smooth atlas, which every topological surface has; homeomorphisms and
isotopies are only continuous.  It has type `(g, b, n)`: genus `g`, `b` boundary circles and `n`
punctures, so its Euler characteristic is `2 - 2g - b - n`.
-/

open scoped Manifold ContDiff

namespace Surface.BirmanExactSequence

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S) {g b n : ℕ}

/-- **Point pushing is a well defined homomorphism.**  The inclusion of the interior is a
homotopy equivalence; every class of `π₁(S, x)` has a loop in the interior, and two such loops
that are homotopic rel base point are so through the interior; the product `[α][β]` is the class
of `β` followed by `α`.  Every interior loop `α` is followed by a continuous family of
homeomorphisms that are the identity on the boundary and start at the identity, the end of every
such family lies in the group of `(S, x)`, and a single homomorphism from `π₁(S, x)` gives the class of the end
of every such family from the class of its loop.

Catalogue: qt-thm-w-point-pushing-is-a-well-defined-homomorphism
Convention: negative Euler characteristic is `2 < 2g + b + n`; the surface is given with a smooth atlas, which every topological surface has.
First proved or stated (we believe): Birman (1969), Mapping class groups and their relationship to braid groups. -/
theorem exists_pushHom (hS : IsOfType S g b n) (hχ : 2 < 2 * g + b + n) (x : S)
    (hx : (𝓡∂ 2).IsInteriorPoint x) :
    (∃ e : ContinuousMap.HomotopyEquiv {y : S // (𝓡∂ 2).IsInteriorPoint y} S,
        ∀ y, e.toFun y = y.1) ∧
      (∀ γ : FundamentalGroup S x, ∃ α : Path x x, (∀ t, (𝓡∂ 2).IsInteriorPoint (α t)) ∧
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk α) = γ) ∧
      (∀ α α' : Path x x, (∀ t, (𝓡∂ 2).IsInteriorPoint (α t)) →
        (∀ t, (𝓡∂ 2).IsInteriorPoint (α' t)) → α.Homotopic α' →
        ∃ K : α.Homotopy α', ∀ p, (𝓡∂ 2).IsInteriorPoint (K p)) ∧
      (∀ α β : Path x x,
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk α) *
            FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk β) =
          FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (β.trans α))) ∧
      (∀ α : Path x x, (∀ t, (𝓡∂ 2).IsInteriorPoint (α t)) →
        (∃ F : unitInterval → S ≃ₜ S, Continuous (fun p : unitInterval × S => F p.1 p.2) ∧
            (∀ t, ∀ y ∈ (𝓡∂ 2).boundary S, F t y = y) ∧ F 0 = 1 ∧
            ∀ t, F t x = α t) ∧
          ∀ F : unitInterval → S ≃ₜ S, Continuous (fun p : unitInterval × S => F p.1 p.2) →
            (∀ t, ∀ y ∈ (𝓡∂ 2).boundary S, F t y = y) → F 0 = 1 →
            (∀ t, F t x = α t) → F 1 ∈ homeoGroup o {x}) ∧
      ∃ push : FundamentalGroup S x →* HomeoMod o {x},
        ∀ γ φ, HomeoMod.IsPush o x γ φ ↔ φ = push γ :=
  sorry

/-- **Forgetting the marked point is a surjective homomorphism.**  The class in `Mod(S, x)` of
a homeomorphism goes to the class in `Mod(S)` of the same homeomorphism, and every class of
`Mod(S)` is reached.

Catalogue: qt-thm-w-forgetting-the-marked-point-gives-a-surjective-h
Convention: negative Euler characteristic is `2 < 2g + b + n`; the surface is given with a smooth atlas, which every topological surface has.
First proved or stated (we believe): Standard. -/
theorem forget_surjective (hS : IsOfType S g b n) (hχ : 2 < 2 * g + b + n) (x : S)
    (hx : (𝓡∂ 2).IsInteriorPoint x) :
    (∀ (f : homeoGroup o {x}) (hf : (f : S ≃ₜ S) ∈ homeoGroup o ∅),
        HomeoMod.forget o {x} (QuotientGroup.mk f) = QuotientGroup.mk ⟨f, hf⟩) ∧
      Function.Surjective (HomeoMod.forget o {x}) :=
  sorry

/-- **Exactness at the marked-point mapping class group.**  Point pushing is a homomorphism
from `π₁(S, x)`, and the mapping classes that become trivial when the marked point is forgotten
are exactly its values.

Catalogue: qt-thm-w-birman-exact-sequence-exactness-at-the-marked-po
Convention: negative Euler characteristic is `2 < 2g + b + n`; the surface is given with a smooth atlas, which every topological surface has.
First proved or stated (we believe): Birman (1969), Mapping class groups and their relationship to braid groups. -/
theorem ker_forget_eq_range_push (hS : IsOfType S g b n) (hχ : 2 < 2 * g + b + n) (x : S)
    (hx : (𝓡∂ 2).IsInteriorPoint x) :
    ∃ push : FundamentalGroup S x →* HomeoMod o {x},
      (∀ γ φ, HomeoMod.IsPush o x γ φ ↔ φ = push γ) ∧
        (HomeoMod.forget o {x}).ker = push.range :=
  sorry

/-- **Point pushing is injective.**  Here the class of a loop `γ` goes to the class of the end
of a family dragging `x` along the reversed loop `t ↦ γ (1 - t)`, a homomorphism for the
multiplication of loops from left to right, that is, from the opposite of Mathlib's group; it
is injective, and a loop whose push is the identity class is null-homotopic.

Catalogue: qt-thm-w-point-pushing-is-injective-for-surfaces-of-negat
Convention: negative Euler characteristic is `2 < 2g + b + n`; the surface is given with a smooth atlas, which every topological surface has.
First proved or stated (we believe): Birman (1969), Mapping class groups and their relationship to braid groups. -/
theorem push_injective (hS : IsOfType S g b n) (hχ : 2 < 2 * g + b + n) (x : S)
    (hx : (𝓡∂ 2).IsInteriorPoint x) :
    ∃ push : (FundamentalGroup S x)ᵐᵒᵖ →* HomeoMod o {x},
      (∀ γ φ, HomeoMod.IsPush o x γ⁻¹ φ ↔ φ = push (MulOpposite.op γ)) ∧
        Function.Injective push ∧
          ∀ α : Path x x, push (MulOpposite.op
              (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk α))) = 1 →
            α.Homotopic (Path.refl x) :=
  sorry

end Surface.BirmanExactSequence
