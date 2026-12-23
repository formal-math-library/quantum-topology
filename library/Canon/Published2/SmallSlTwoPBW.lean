import Canon.Lemmas.Links2.QuantumGroup.SmallSlTwoPBW

/-!
# The Poincaré–Birkhoff–Witt basis of the small quantum group of `sl₂`

The small quantum group `u_ζ(sl₂)` has the generators `E`, `F`, `K` with `E ^ ℓ = F ^ ℓ = 0` and
`K ^ ℓ = 1`.  Its relations put every product of generators in order, and the ordered monomials with
exponents below `ℓ` form a basis of `ℓ ^ 3` elements.

## Main definitions

* `Published2.SmallSlTwoPBW.basis`: the basis of the monomials `F ^ a K ^ b E ^ c`.
-/

universe u

namespace Published2.SmallSlTwoPBW

open QuantumGroup QuantumGroup.SmallSlTwo

variable {k : Type u} [Field k] (ζ : kˣ) (ℓ : ℕ)

/-- The **PBW basis** of the small quantum group `u_ζ(sl₂)`: its elements are the PBW monomials
`F ^ a K ^ b E ^ c` with exponents `a`, `b` and `c` from `0` to `ℓ - 1`.

See more: standard textbooks
Convention: defined whenever `ζ ^ (2 ℓ) = 1`, which includes the roots of unity of order `ℓ`. -/
noncomputable def basis (h : (ζ : k) ^ (2 * ℓ) = 1) :
    Module.Basis (Fin ℓ × Fin ℓ × Fin ℓ) k (SmallSlTwo ζ ℓ) :=
  Module.Basis.mk
    (v := fun i ↦ F ζ ℓ ^ (i.1 : ℕ) * K ζ ℓ ^ (i.2.1 : ℕ) * E ζ ℓ ^ (i.2.2 : ℕ))
    (linearIndependent_monomials ζ ℓ h) (span_monomials ζ ℓ).ge

end Published2.SmallSlTwoPBW
