import Mathlib.GroupTheory.GroupAction.Hom
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.GroupAction.SubMulAction
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.RingTheory.Ideal.Defs

noncomputable section

namespace Ideal

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

/-- A subscheme `S₁ ⊂ S` of a Poisson (ind-)scheme, given by the ideal `I = ker(Fun S → Fun S₁)`,
is co-isotropic for the Poisson bracket `β` on `Fun S` when `{I, I} ⊂ I`.
See more: frenkel-gaitsgory-local-geometric-langlands, §4.4, p. 40, unnumbered.
Catalogue: rt-def-co-isotropic-submanifold. -/
def IsCoisotropic (β : A →ₗ[k] A →ₗ[k] A) (I : Ideal A) : Prop :=
  ∀ a ∈ I, ∀ b ∈ I, β a b ∈ I

end Ideal

namespace HamiltonianInduction

variable {G : Type*} [Group G] (H : Subgroup G) {S 𝔤d 𝔥d : Type*} [MulAction H S]
  [MulAction G 𝔤d] [MulAction H 𝔥d] (μ : S →[H] 𝔥d) (res : 𝔤d →[H] 𝔥d)

/-- The fibre product `L = S ×_{𝔥*} 𝔤*` of the `H`-equivariant moment map `μ : S → 𝔥*` and the
`H`-equivariant restriction `res : 𝔤* → 𝔥*`, stable under `h • (s, ξ) = (h s, h ξ)`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §3.3.1, eq. (3.5).
Catalogue: rt-con-lagrangian-correspondence-attached-hamiltonian-induction. -/
def fiberProduct : SubMulAction H (S × 𝔤d) where
  carrier := {p | μ p.1 = res p.2}
  smul_mem' h p hp := by
    change μ (h • p.1) = res (h • p.2)
    rw [map_smul, map_smul]
    exact congrArg (h • ·) hp

/-- The Hamiltonian induction `M = h-ind^G_H(S) = (S ×_{𝔥*} 𝔤*) ×^H G`: the quotient of `L × G`
by the diagonal action `h • (ℓ, g) = (h ℓ, h g)`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §3.3.1, eq. (3.5).
Catalogue: rt-con-lagrangian-correspondence-attached-hamiltonian-induction. -/
def space : Type _ :=
  MulAction.orbitRel.Quotient H (fiberProduct H μ res × G)

/-- The bundle map `M → H\G`, `[ℓ, g] ↦ Hg`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §3.3.1, eq. (3.5).
Catalogue: rt-con-lagrangian-correspondence-attached-hamiltonian-induction. -/
def toCosets : space H μ res → MulAction.orbitRel.Quotient H G :=
  Quotient.map' Prod.snd fun _ _ ⟨h, e⟩ => ⟨h, by rw [← e]; rfl⟩

/-- The embedding `L → M`, `ℓ ↦ [ℓ, 1]`, of `L` as the fibre of `M → H\G` over the identity coset.
See more: ben-zvi-sakellaridis-venkatesh-relative, §3.3.1, eq. (3.5).
Catalogue: rt-con-lagrangian-correspondence-attached-hamiltonian-induction. -/
def toSpace (ℓ : fiberProduct H μ res) : space H μ res :=
  Quotient.mk'' (ℓ, 1)

/-- The pair of maps `L → M`, `L → S`, `ℓ = (s, ξ) ↦ ([ℓ, 1], s)`, of points underlying the
correspondence `M° ← L → S` of a Hamiltonian induction `M = h-ind^G_H(S)`. Neither the symplectic
forms nor the Lagrangian property are carried.
See more: ben-zvi-sakellaridis-venkatesh-relative, §3.3.1, eq. (3.5).
Catalogue: rt-con-lagrangian-correspondence-attached-hamiltonian-induction. -/
def toSpaceProd (ℓ : fiberProduct H μ res) : space H μ res × S :=
  (toSpace H μ res ℓ, ℓ.1.1)

end HamiltonianInduction

namespace LinearMap.BilinForm

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- A quadratic refinement of a symplectic (or bilinear) form `ω`: a quadratic form `Q` with
`Q(x + y) - Q(x) - Q(y) = ω(x, y)` for all `x, y`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §5.3.5, unnumbered.
Catalogue: rt-def-quadratic-refinement-symplectic-form. -/
def IsQuadraticRefinement (ω : LinearMap.BilinForm R V) (Q : QuadraticForm R V) : Prop :=
  QuadraticMap.polarBilin Q = ω

end LinearMap.BilinForm
