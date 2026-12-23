import Canon.Other.Proofs.Lemmas.Skein.BasedQuantumTorus
import Mathlib.RingTheory.OreLocalization.Ring

/-!
# The skew field of fractions of a based quantum torus

Over a domain a based quantum torus is an Ore domain, and we localise it at its non-zero elements.
-/

open scoped nonZeroDivisors

namespace Canon.BasedQuantumTorus

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {R : Type*} [CommRing R] [IsDomain R]
variable (u : Rˣ) (L : Matrix ι ι ℤ)

noncomputable instance instOreSet : OreLocalization.OreSet (BasedQuantumTorus u L)⁰ :=
  Classical.choice nonempty_oreSet

/-- The skew field of fractions of a based quantum torus over a domain: the Ore localisation at
its non-zero elements, whose elements are left fractions `s⁻¹ * r`.

-/
abbrev FractionRing : Type _ :=
  OreLocalization (BasedQuantumTorus u L)⁰ (BasedQuantumTorus u L)

/-- The inclusion of a based quantum torus into its skew field of fractions.

-/
noncomputable def toFractionRing : BasedQuantumTorus u L →ₐ[R] FractionRing u L where
  toRingHom := OreLocalization.numeratorRingHom
  commutes' _ := rfl

end Canon.BasedQuantumTorus
