import Canon.TensorCat.VecG.Braided

/-!
# The pointed braided category of an abelian 3-cocycle

An abelian 3-cocycle `(ω, c)` on an abelian group `G` with values in the units of `k` gives a
braided category with one simple object `δ_g` for each `g`, associativity constraint `ω` and
braiding `c`, and with the finite direct sums of these objects.

## Main definitions

* `TensorCat.AbelianCocycleCategory k ζ`: this category, with its linear, monoidal and braided
  structure.
* `TensorCat.AbelianCocycleCategory.delta ζ g`: the object `δ_g`.
-/

universe w x

namespace TensorCat

open CategoryTheory MonoidalCategory groupCohomology

namespace AbelianCocycleCategory

/-- The type of objects, with the linear, monoidal and braided structure of the graded vector
spaces of an abelian 3-cocycle, as one package. -/
def bundle (k : Type w) [CommRing k] {G : Type x} [CommGroup G]
    (ζ : mulAbelianCocycles₃ G kˣ) :
    Σ' (C : Type (max 1 x)) (_ : Category.{w} C) (_ : Preadditive C) (_ : Linear k C)
      (_ : MonoidalCategory C), BraidedCategory C :=
  ⟨VecG k (mulAbelianCocycles₃.toCocycle ζ), inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance⟩

end AbelianCocycleCategory

/-- The braided `k`-linear category `C(G, ω, c)` of an abelian 3-cocycle `ζ = (ω, c)` on an abelian
group `G`: the finite direct sums of objects `δ_g`, `g ∈ G`, with `δ_g ⊗ δ_h = δ_{g h}`, the
associativity constraint `ω g h m` on `(δ_g ⊗ δ_h) ⊗ δ_m`, the braiding `c g h` on `δ_g ⊗ δ_h`,
unit `δ_1` and the unit constraints that `ω` induces.  It is the package
`AbelianCocycleCategory.bundle`: the type of objects and, as its other components, the linear,
monoidal and braided structure.

Convention: the matrix model `TensorCat.VecG` of the category is used, in which an object is given by a homogeneous basis; it is equivalent to the skeletal category, with possibly several copies of one object. `G` may be infinite and `k` any commutative ring.

See more: egno-tensor-categories p.221 -/
abbrev AbelianCocycleCategory (k : Type w) [CommRing k] {G : Type x} [CommGroup G]
    (ζ : mulAbelianCocycles₃ G kˣ) : Type (max 1 x) :=
  (AbelianCocycleCategory.bundle k ζ).1

namespace AbelianCocycleCategory

variable {k : Type w} [CommRing k] {G : Type x} [CommGroup G] (ζ : mulAbelianCocycles₃ G kˣ)

instance instCategory : Category.{w} (AbelianCocycleCategory k ζ) := (bundle k ζ).2.1

instance instPreadditive : Preadditive (AbelianCocycleCategory k ζ) := (bundle k ζ).2.2.1

instance instLinear : Linear k (AbelianCocycleCategory k ζ) := (bundle k ζ).2.2.2.1

instance instMonoidalCategory : MonoidalCategory (AbelianCocycleCategory k ζ) :=
  (bundle k ζ).2.2.2.2.1

instance instBraidedCategory : BraidedCategory (AbelianCocycleCategory k ζ) :=
  (bundle k ζ).2.2.2.2.2

instance instMonoidalPreadditive : MonoidalPreadditive (AbelianCocycleCategory k ζ) :=
  inferInstanceAs (MonoidalPreadditive (VecG k (mulAbelianCocycles₃.toCocycle ζ)))

instance instMonoidalLinear : MonoidalLinear k (AbelianCocycleCategory k ζ) :=
  inferInstanceAs (MonoidalLinear k (VecG k (mulAbelianCocycles₃.toCocycle ζ)))

end AbelianCocycleCategory

/-- The object `δ_g` of the category of an abelian 3-cocycle: one basis vector, of degree `g`.

See more: egno-tensor-categories p.221 -/
def AbelianCocycleCategory.delta {k : Type w} [CommRing k] {G : Type x} [CommGroup G]
    (ζ : mulAbelianCocycles₃ G kˣ) (g : G) : AbelianCocycleCategory k ζ :=
  VecG.single k (mulAbelianCocycles₃.toCocycle ζ) g

end TensorCat
