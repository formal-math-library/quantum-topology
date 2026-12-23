import Canon.RepresentationTheory.Hecke.Cells
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Finsupp.Pi
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.Quotient.Defs

noncomputable section

open LaurentPolynomial

namespace Module.Dual

variable (R H : Type*) [CommRing R] [Ring H] [Algebra R H]

/-- The left `H`-action on the dual `H' = Hom_A(H, A)`: `(h φ)(h₁) = φ(h₁ h)`, i.e. `h ↦` the
transpose of right multiplication by `h`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §10.5, unnumbered, p. 48.
Catalogue: rt-def-dual-h-bimodule-h-hom. -/
def bimoduleLeft : H →ₗ[R] Module.End R (Module.Dual R H) :=
  Module.Dual.transpose (R := R) ∘ₗ (LinearMap.mul R H).flip

/-- The right `H`-action on the dual `H' = Hom_A(H, A)`: `(φ h)(h₁) = φ(h h₁)`, i.e. `h ↦` the
transpose of left multiplication by `h`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §10.5, unnumbered, p. 48.
Catalogue: rt-def-dual-h-bimodule-h-hom. -/
def bimoduleRight : H →ₗ[R] Module.End R (Module.Dual R H) :=
  Module.Dual.transpose (R := R) ∘ₗ LinearMap.mul R H

end Module.Dual

namespace Module.Basis

section FormalSum

variable {R W M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Group W]
  (T : Module.Basis W R M)

/-- The identification of `H' = Hom_A(H, A)` with the formal sums `Σ_{x ∈ W} a_x T_x` (all
`a_x ∈ A`, i.e. functions `W → A`): `φ ↦ Σ_x φ(T_{x⁻¹}) T_x`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §10.6, unnumbered, p. 48.
Catalogue: rt-def-identification-h-formal-sums-embedding-h-h. -/
def dualEquivFormalSum : Module.Dual R M ≃ₗ[R] (W → R) :=
  (T.constr R).symm ≪≫ₗ LinearEquiv.funCongrLeft R R (Equiv.inv W)

/-- The inclusion `H ⊂ H'`: `h = Σ_x a_x T_x` (finitely many `a_x ≠ 0`) is sent to the element of
`H'` whose formal sum is `Σ_x a_x T_x`; explicitly `h ↦ (T_y ↦ a_{y⁻¹})`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §10.6, unnumbered, p. 48.
Catalogue: rt-def-identification-h-formal-sums-embedding-h-h. -/
def toDualFormalSum : M →ₗ[R] Module.Dual R M :=
  T.dualEquivFormalSum.symm.toLinearMap ∘ₗ Finsupp.lcoeFun (R := R) ∘ₗ T.repr.toLinearMap

end FormalSum

variable {W H : Type*} [Ring H] [Algebra ℤ[T;T⁻¹] H] (c b : Module.Basis W ℤ[T;T⁻¹] H)

/-- The `a`-graded piece `H_a = ⊕_{w ; a(w) = a} A c†_w`, for `a ≥ 0`: the `A`-span of the basis
vectors `b_w` (`b = c†`) with `a(w) = a`, where `a` is Lusztig's `a`-function of the basis `c`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §18.10, unnumbered, p. 84.
Catalogue: rt-def-function-filtration-pieces-h-h-h. -/
def lusztigAGraded (a : ℕ) : Submodule ℤ[T;T⁻¹] H :=
  Submodule.span ℤ[T;T⁻¹] (b '' {w | c.lusztigA w = a})

/-- The `a`-filtration piece `H_{≥a} = ⊕_{w ; a(w) ≥ a} A c†_w`, for `a ≥ 0`: the `A`-span of the
basis vectors `b_w` (`b = c†`) with `a(w) ≥ a`, `a` the `a`-function of the basis `c`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §18.10, unnumbered, p. 84.
Catalogue: rt-def-function-filtration-pieces-h-h-h. -/
def lusztigAFiltration (a : ℕ) : Submodule ℤ[T;T⁻¹] H :=
  Submodule.span ℤ[T;T⁻¹] (b '' {w | (a : ℤ) ≤ c.lusztigA w})

/-- The left `H`-module structure on `H̃ = ⊕_w Ã e_w`, `Ã = ℤ[v^{±1}, v'^{±1}]`: `h` acts
`Ã`-linearly by `e_w ↦ Σ_x D_x(h c_w) e_x` with `A ⊂ Ã` via `v ↦ v`; so
`v^n c_y · e_w = Σ_x v^n h_{y,w,x} e_x`.
See more: Lusztig, *Hecke algebras with unequal parameters*, 14.15, p. 62.
Catalogue: rt-con-bimodule-h-filtration. -/
def tildeLeftAction (h : H) :
    Module.End (AddMonoidAlgebra ℤ (ℤ × ℤ)) (W →₀ AddMonoidAlgebra ℤ (ℤ × ℤ)) :=
  Finsupp.linearCombination (AddMonoidAlgebra ℤ (ℤ × ℤ)) fun w ↦
    Finsupp.mapRange (AddMonoidAlgebra.mapDomainRingHom ℤ (AddMonoidHom.inl ℤ ℤ)) (map_zero _)
      (c.repr (h * c w))

/-- The right `H'`-module structure on `H̃`, `H'` being `H` with `v` renamed `v'`: `h ∈ H` (read
in `H'`) acts `Ã`-linearly by `e_w ↦ Σ_x ι'(D_x(c_w h)) e_x`, `ι' : A → Ã`, `v ↦ v'`; so
`e_w · v'^n c'_y = Σ_x v'^n h'_{w,y,x} e_x`.
See more: Lusztig, *Hecke algebras with unequal parameters*, 14.15, p. 62.
Catalogue: rt-con-bimodule-h-filtration. -/
def tildeRightAction (h : H) :
    Module.End (AddMonoidAlgebra ℤ (ℤ × ℤ)) (W →₀ AddMonoidAlgebra ℤ (ℤ × ℤ)) :=
  Finsupp.linearCombination (AddMonoidAlgebra ℤ (ℤ × ℤ)) fun w ↦
    Finsupp.mapRange (AddMonoidAlgebra.mapDomainRingHom ℤ (AddMonoidHom.inr ℤ ℤ)) (map_zero _)
      (c.repr (c w * h))

/-- The filtration piece `H̃_{≥a}`, `a ≥ 0`: the `Ã`-submodule of `H̃` spanned by the `e_w` with
`a(w) ≥ a` (the elements supported on `{w | a(w) ≥ a}`).
See more: Lusztig, *Hecke algebras with unequal parameters*, 14.15, p. 62.
Catalogue: rt-con-bimodule-h-filtration. -/
def tildeFiltration (a : ℕ) :
    Submodule (AddMonoidAlgebra ℤ (ℤ × ℤ)) (W →₀ AddMonoidAlgebra ℤ (ℤ × ℤ)) :=
  Finsupp.supported (AddMonoidAlgebra ℤ (ℤ × ℤ)) (AddMonoidAlgebra ℤ (ℤ × ℤ))
    {w | (a : ℤ) ≤ c.lusztigA w}

/-- The associated graded `gr H̃ = ⊕_{a ≥ 0} H̃_{≥a} / H̃_{≥a+1}` of the `a`-filtration of `H̃`,
as an `Ã`-module; the piece `H̃_{≥a} / H̃_{≥a+1}` is realised as the image of `H̃_{≥a}` in
`H̃ / H̃_{≥a+1}`.
See more: Lusztig, *Hecke algebras with unequal parameters*, 14.15, p. 62.
Catalogue: rt-con-bimodule-h-filtration. -/
abbrev tildeGraded :=
  DirectSum ℕ fun a ↦ ↥((c.tildeFiltration a).map (c.tildeFiltration (a + 1)).mkQ)

/-- `gr H̃` is an abelian group (so differences and quotients of `gr H̃` make sense). Instance
search does not find `DirectSum.instAddCommGroup` for this direct sum over `Ã` in the pinned
Mathlib, so the pieces are named explicitly; its `AddCommMonoid` is the inferred one by `rfl`.
See more: Lusztig, *Hecke algebras with unequal parameters*, 14.15, p. 62.
Catalogue: rt-con-bimodule-h-filtration. -/
instance instAddCommGroupTildeGraded : AddCommGroup c.tildeGraded :=
  @DirectSum.instAddCommGroup ℕ
    (fun a ↦ ↥((c.tildeFiltration a).map (c.tildeFiltration (a + 1)).mkQ)) fun _ ↦ inferInstance

end Module.Basis
