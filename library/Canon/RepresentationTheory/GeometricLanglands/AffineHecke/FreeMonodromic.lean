import Canon.GroupTheory.DimensionSubgroup
import Mathlib.RepresentationTheory.Basic
import Mathlib.RingTheory.AdicCompletion.Basic

noncomputable section

open scoped MonoidAlgebra

namespace Representation

variable (k : Type*) [CommRing k] (G : Type*) [CommGroup G]

open MonoidAlgebra

/-- The unipotent local system `E_n` on `T`, for `G = X_*(T)` (the source's `ℓ`-adic `E_n` being
obtained by extending the monodromy continuously through `X_*(T) ⊗ ℤ_ℓ(1)`): its fibre at `1_T`
is `k[G] ⧸ I^n` (`I` the augmentation ideal, `I^n • ⊤ = I^n`), and its monodromy is the natural
`G`-module structure, `g` acting by multiplication by `[g]`. `E_0 = 0`; `E_1 = k` is the constant
local system; the monodromy of `E_n` is unipotent, `(g - 1)^n = 0`.
See more: Bezrukavnikov, *On two geometric realizations of an affine Hecke algebra*, §3.1,
unnumbered (p. 14).
Catalogue: rt-def-free-prounipotent-rank-one-local-system-e-t. -/
def freeUnipotent (n : ℕ) :
    Representation k G
      (k[G] ⧸ (augmentationIdeal k G ^ n • ⊤ : Submodule k[G] k[G])) :=
  ofModule' _

/-- The free pro-unipotent local system `E` on `T`, built from the `E_n`, for `G = X_*(T)` (the
source's `ℓ`-adic `E` being obtained by extending the monodromy continuously through
`X_*(T) ⊗ ℤ_ℓ(1)`): its fibre at `1_T` is the limit `lim_n k[G] ⧸ I^n` of the fibres of the
`E_n` (the `I`-adic completion of `k[G]`, `I` the augmentation ideal), the projection to the fibre
of `E_n` being `AdicCompletion.eval`; `g ∈ G` acts by multiplication by `[g]` in every term, so
that each projection `E → E_n` is `G`-equivariant.
See more: Bezrukavnikov, *On two geometric realizations of an affine Hecke algebra*, §3.1,
unnumbered (p. 14).
Catalogue: rt-def-free-prounipotent-rank-one-local-system-e-t. -/
def freeProunipotent :
    Representation k G (AdicCompletion (augmentationIdeal k G) k[G]) :=
  ofModule' _

end Representation
