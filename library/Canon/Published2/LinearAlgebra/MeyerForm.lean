import Mathlib.LinearAlgebra.BilinearForm.Hom
import Mathlib.LinearAlgebra.Prod

/-!
# Meyer's form of two automorphisms

Two automorphisms `A`, `B` of a vector space with a bilinear form `ω` that they preserve are the
monodromies of a flat bundle over a pair of pants.  If `ω` is alternating, the intersection form
of the pair of pants with coefficients in this bundle is the symmetric form that Meyer attaches to
`A` and `B`.

## Main definitions

* `Published2.Meyer.space A B`: Meyer's space of `A` and `B`.
* `Published2.Meyer.form ω A B`: Meyer's form on this space.
-/

namespace Published2.Meyer

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- *Meyer's space* `V_{A,B}` of two automorphisms `A` and `B` of a module `V`: the pairs `(x, y)`
of elements of `V` with `(A⁻¹ - 1) x + (B - 1) y = 0`.

Original citation: Meyer, Die Signatur von Flächenbündeln.
See more: Kuno, Sato, The Meyer function on the handlebody group, arXiv:1904.00203, Section 2.2 (after
Meyer, 1973)
Convention: `V` is a module over a commutative ring, where Meyer has a real vector space of finite dimension. -/
def space (A B : V ≃ₗ[R] V) : Submodule R (V × V) :=
  LinearMap.ker ((A.symm.toLinearMap - LinearMap.id).coprod (B.toLinearMap - LinearMap.id))

/-- *Meyer's form* of two automorphisms `A` and `B` of a module with a bilinear form `ω`: the
bilinear form `⟨(x₁, y₁), (x₂, y₂)⟩ = ω (x₁ + y₁, (1 - B) y₂)` on Meyer's space of `A` and `B`.
It is symmetric if `ω` is alternating and `A` and `B` preserve `ω`.

Original citation: Meyer, Die Signatur von Flächenbündeln.
See more: Kuno, Sato, The Meyer function on the handlebody group, arXiv:1904.00203, Section 2.2 (after
Meyer, 1973)
Convention: `A` and `B` are any automorphisms and `ω` is any bilinear form, where Meyer has symplectic automorphisms and the symplectic form. -/
def form (ω : LinearMap.BilinForm R V) (A B : V ≃ₗ[R] V) :
    LinearMap.BilinForm R (space A B) :=
  ω.compl₁₂ ((LinearMap.fst R V V + LinearMap.snd R V V) ∘ₗ (space A B).subtype)
    ((LinearMap.id - B.toLinearMap) ∘ₗ LinearMap.snd R V V ∘ₗ (space A B).subtype)

end Published2.Meyer
