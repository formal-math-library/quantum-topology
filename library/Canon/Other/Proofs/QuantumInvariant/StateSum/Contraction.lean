import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Contraction of a family of non-degenerate pairings

A function of two tuples, one from each side of a family of non-degenerate pairings, is contracted
by summing over a basis of each space and the basis dual to it under the pairing. For a
multilinear function this is the trace of the corresponding endomorphism of the tensor product,
and it does not depend on the bases.
-/

namespace Canon

universe u v

variable {k : Type*} [Field k]

section Single

variable {H H' : Type v} [AddCommGroup H] [Module k H] [AddCommGroup H'] [Module k H']
  {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The family dual to a basis of `H` under a non-degenerate pairing of `H` with `H'`. -/
noncomputable def pairingDualBasis (B : H →ₗ[k] H' →ₗ[k] k) (hB : Function.Bijective B.flip)
    (b : Module.Basis κ k H) : Module.Basis κ k H' :=
  b.dualBasis.map (LinearEquiv.ofBijective B.flip hB).symm

end Single

section Family

variable {σ : Type*} [Fintype σ] {H H' : σ → Type v}
  [∀ s, AddCommGroup (H s)] [∀ s, Module k (H s)] [∀ s, Module.Finite k (H s)]
  [∀ s, AddCommGroup (H' s)] [∀ s, Module k (H' s)]
  {R : Type u} [AddCommMonoid R]

open Classical in
/-- The sum of `F` over all tuples of basis vectors of the `H s` paired with the tuples of dual
basis vectors of the `H' s`.


-/
noncomputable def pairingContraction (B : ∀ s, H s →ₗ[k] H' s →ₗ[k] k)
    (hB : ∀ s, Function.Bijective (B s).flip) (F : (∀ s, H s) → (∀ s, H' s) → R) : R :=
  ∑ i : ∀ s, Fin (Module.finrank k (H s)),
    F (fun s => Module.finBasis k (H s) (i s))
      (fun s => pairingDualBasis (B s) (hB s) (Module.finBasis k (H s)) (i s))

end Family

end Canon
