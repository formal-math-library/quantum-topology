/-
The local degree of a map between oriented manifolds.
-/
import Canon.Lemmas.SingularHomology.LocalMap
import Canon.TopManifold.ROrientation

/-!
# The local degree of a map between oriented manifolds

Let `M` and `N` be oriented manifolds of dimension `n` and `x` a point of `M` with an open
neighbourhood `U` on which the map `f : M → N` is continuous and takes the value `f x` only at `x`.
Then `f` induces a map of `H_n(M | x) ≅ H_n(U | x)` to `H_n(N | f x)`.  The orientations generate
these groups, so `f_* μ_x = a ν_(f x)` for an integer `a`, the local degree of `f` at `x`.

## Main definitions

* `Published3.HasLocalDegree μ ν f x a`: the local degree of `f` at `x` is `a`.
-/

open AlgebraicTopology Set TopManifold

universe u

namespace Published3

/-- The map `f` from the oriented manifold `M` to the oriented manifold `N` **has the local degree**
`a` at the point `x`.  That is, `x` is a point `p` of some open set `U` on which `f` is continuous
and takes the value `f x` only at `x`, and `f_* : H_n(U | x) → H_n(N | f x)` carries a class whose
image in `H_n(M | x)` is the orientation `μ_x` to the class `a ν_(f x)`.

See more: standard textbooks
Convention: only the values of `f` near `x` matter, so a map of an open subset may be extended by any values. If points other than `x` with the value `f x` lie arbitrarily near `x`, there is no local degree. -/
def HasLocalDegree {n : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (μ : ROrientation ℤ n M) (ν : ROrientation ℤ n N) (f : M → N) (x : M) (a : ℤ) : Prop :=
  ∃ (U : Set M) (p : U) (hf : Continuous (U.domRestrict f))
    (hp : MapsTo (U.domRestrict f) {p}ᶜ {f p}ᶜ) (α : homologyAlong ℤ {p} n),
    IsOpen U ∧ p = x ∧
      (homologyAlong.map ℤ Subtype.val continuous_subtype_val Subtype.val_injective p n).hom α =
        (μ.toFun p).val ∧
      (relativeHomology.map ℤ ⟨U.domRestrict f, hf⟩ (subset_univ {p}ᶜ) (subset_univ {f p}ᶜ)
        (mapsTo_univ _ _) hp n).hom α = a • (ν.toFun (f p)).val

end Published3
