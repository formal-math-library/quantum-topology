import Canon.Lemmas.Soergel.Internal

/-!
# Triply graded complexes

A triply graded complex is a module that is the direct sum of pieces indexed by three integers,
with a differential of square zero that raises the third degree by one.

## Main definitions

* `Soergel.TrigradedComplex k`.
-/

noncomputable section

namespace Soergel

/-- A triply graded complex of `k`-modules: a module with a decomposition into parts indexed by
three integers and an endomorphism of square zero of tridegree `(0, 0, 1)`.

See more: hogancamp-mellit-torus-link-homology p.8
Convention: the three integers are the exponents of `Q`, `A` and `T`, in this order; `k` is any commutative ring, the source's being `ℤ`. -/
structure TrigradedComplex (k : Type) [CommRing k] where
  /-- The underlying module. -/
  carrier : Type
  [addCommGroup : AddCommGroup carrier]
  [module : Module k carrier]
  /-- The part of tridegree `(a, j, b)`. -/
  piece : ℤ → ℤ → ℤ → Submodule k carrier
  isInternal : DirectSum.IsInternal fun d : ℤ × ℤ × ℤ => piece d.1 d.2.1 d.2.2
  /-- The differential. -/
  d : Module.End k carrier
  d_mem : ∀ a j b : ℤ, ∀ z ∈ piece a j b, d z ∈ piece a j (b + 1)
  d_mul_d : d * d = 0

namespace TrigradedComplex

variable {k : Type} [CommRing k]

instance : CoeSort (TrigradedComplex k) Type :=
  ⟨carrier⟩

instance (C : TrigradedComplex k) : AddCommGroup C.carrier := C.addCommGroup

instance (C : TrigradedComplex k) : Module k C.carrier := C.module

end TrigradedComplex

end Soergel
