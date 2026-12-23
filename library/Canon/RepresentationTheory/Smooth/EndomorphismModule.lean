import Canon.RepresentationTheory.Smooth.LGroup.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Topology.Algebra.OpenSubgroup

namespace Representation

section EndProd

variable {k G V : Type*} [CommSemiring k] [Group G] [AddCommMonoid V] [Module k V]
  (ρ : Representation k G V)

/-- `End(V) = Hom(V, V)` as a `G × G`-module: one copy of `G` acts by postcomposition and the
other by precomposition, `(g₁, g₂) · T = ρ(g₁) ∘ T ∘ ρ(g₂)⁻¹`.
See more: getz-hahn, p. 39, prose.
Catalogue: nt-def-g-g-module-of-endomorphisms-and-its-smooth-part-end-sm-v. -/
def endProd : Representation k (G × G) (Module.End k V) :=
  Representation.linHom (ρ.comp (MonoidHom.snd G G)) (ρ.comp (MonoidHom.fst G G))

@[simp]
theorem endProd_apply (g : G × G) (T : Module.End k V) :
    ρ.endProd g T = ρ g.1 ∘ₗ T ∘ₗ ρ g.2⁻¹ :=
  rfl

end EndProd

section SmoothEnd

variable {k G V : Type*} [CommSemiring k] [Group G] [TopologicalSpace G]
  [IsLocallyProfiniteGroup G] [AddCommMonoid V] [Module k V] (ρ : Representation k G V)

/-- `End^sm(V)`, the smooth endomorphisms: those `T ∈ End(V)` that are left- and right-invariant
under some compact open subgroup `K ≤ G`, i.e. `ρ(k) ∘ T = T = T ∘ ρ(k)` for all `k ∈ K`.
See more: getz-hahn, p. 39, prose.
Catalogue: nt-def-g-g-module-of-endomorphisms-and-its-smooth-part-end-sm-v. -/
def smoothEnd : Submodule k (Module.End k V) where
  carrier := {T | ∃ K : Subgroup G, IsCompact (K : Set G) ∧ IsOpen (K : Set G) ∧
    ∀ g ∈ K, ρ g * T = T ∧ T * ρ g = T}
  zero_mem' := by
    obtain ⟨K, hKc, hKo, -⟩ :=
      IsLocallyProfiniteGroup.exists_compact_open_subgroup_subset (G := G) Set.univ
        Filter.univ_mem
    exact ⟨K, hKc, hKo, fun _ _ => ⟨mul_zero _, zero_mul _⟩⟩
  add_mem' := fun {S T} ⟨K, hKc, hKo, hS⟩ ⟨L, _, hLo, hT⟩ =>
    ⟨K ⊓ L, hKc.inter_right (Subgroup.isClosed_of_isOpen L hLo), hKo.inter hLo,
      fun g hg => ⟨by rw [mul_add, (hS g hg.1).1, (hT g hg.2).1],
        by rw [add_mul, (hS g hg.1).2, (hT g hg.2).2]⟩⟩
  smul_mem' c T := fun ⟨K, hKc, hKo, hT⟩ =>
    ⟨K, hKc, hKo, fun g hg => ⟨by rw [mul_smul_comm, (hT g hg).1],
      by rw [smul_mul_assoc, (hT g hg).2]⟩⟩

end SmoothEnd

end Representation

namespace Matrix.GeneralLinearGroup

variable (ι : Type*) [Fintype ι] [DecidableEq ι] (O : Type*) [CommRing O] {F : Type*}
  [CommRing F] [Algebra O F]

/-- The principal congruence subgroup `K_n = {g ∈ GL_n(O) : g ≡ 1 mod ϖⁿ}` of `GL_n(F)`: the
image in `GL_ι(F)` of the kernel of reduction `GL_ι(O) → GL_ι(O/ϖⁿO)`. For `F` a p-adic field,
`O` its valuation ring and `ϖ` a uniformiser, the `K_n` (`n ≥ 1`) are compact open and form a
neighbourhood basis of `1`.
See more: clay-harmonic-analysis-trace-formula, §2.2, unnumbered (eq. 2.2.1).
Catalogue: nt-con-principal-congruence-subgroup. -/
def localPrincipalCongruenceSubgroup (ϖ : O) (n : ℕ) : Subgroup (GL ι F) :=
  Subgroup.map (map (algebraMap O F)) (map (Ideal.Quotient.mk (Ideal.span {ϖ ^ n}))).ker

end Matrix.GeneralLinearGroup
