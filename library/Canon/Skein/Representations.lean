import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.Matrix.Action
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.Spectrum.Maximal.Basic
import Mathlib.RingTheory.Spectrum.Maximal.Topology
import Mathlib.RingTheory.Spectrum.Prime.Topology

open scoped TensorProduct Matrix

namespace Canon.Skein

universe u v

/-- [FKL unicity §2.2, prose] A `k`-representation of a `k`-algebra `R` is a `k`-algebra
homomorphism `ρ : R → M_n(k)` for some `n > 0`; `n` is the dimension of `ρ`. The source takes
`k` algebraically closed; the structure does not need it, and it is assumed where it matters
(the central character).
See more: fkl-unicity, §2.2, unnumbered.
Catalogue: qt-def-representation-of-an-algebra--skein-flat. -/
structure KRepresentation (k : Type u) (R : Type v) [Field k] [Ring R] [Algebra k R] where
  /-- The dimension `n` of the representation. -/
  dim : ℕ
  /-- The source requires `n > 0`. -/
  dim_pos : 0 < dim
  /-- The underlying `k`-algebra homomorphism `R → M_n(k)`. -/
  toAlgHom : R →ₐ[k] Matrix (Fin dim) (Fin dim) k

namespace KRepresentation

variable {k : Type u} {R : Type v} [Field k] [Ring R] [Algebra k R]

/-- [FKL unicity §2.2, prose] `ρ` is irreducible if its action on the column vectors
`Fin ρ.dim → k` (pulled back from the standard `Matrix`-action along `ρ.toAlgHom`) has no
nontrivial invariant subspaces, i.e. is a simple `R`-module.
See more: fkl-unicity, §2.2, unnumbered.
Catalogue: qt-def-irreducible-representation--skein-flat. -/
def IsIrreducible (ρ : KRepresentation k R) : Prop :=
  letI : Module R (Fin ρ.dim → k) := Module.compHom _ ρ.toAlgHom.toRingHom
  IsSimpleModule R (Fin ρ.dim → k)

/-- [FKL unicity §2.2, prose] Two `k`-representations `ρ₁, ρ₂ : R → M_n(k)` are equivalent if
there is an invertible matrix `x` with `ρ₁ = x ρ₂ x⁻¹`; representations of different dimension
are transported along the forced equality `ρ₁.dim = ρ₂.dim` before comparing.
See more: fkl-unicity, §2.2, unnumbered.
Catalogue: qt-def-equivalent-representations--skein-flat. -/
def Equivalent (ρ₁ ρ₂ : KRepresentation k R) : Prop :=
  ∃ h : ρ₁.dim = ρ₂.dim, ∃ x : (Matrix (Fin ρ₂.dim) (Fin ρ₂.dim) k)ˣ,
    ∀ r : R, Matrix.reindexAlgEquiv k k (finCongr h) (ρ₁.toAlgHom r) =
      (x : Matrix (Fin ρ₂.dim) (Fin ρ₂.dim) k) * ρ₂.toAlgHom r *
        (↑x⁻¹ : Matrix (Fin ρ₂.dim) (Fin ρ₂.dim) k)

/-- [FKL unicity §2.2, equation (2.2)] The central character `χ_ρ : Z(R) → k` of an irreducible
representation `ρ`, `k` algebraically closed (the source's hypothesis): the `k`-algebra
homomorphism with `ρ(z) = χ_ρ(z) · Id_n` for every `z ∈ Z(R) = Subalgebra.center k R`. Its value
at `z` is the diagonal entry of `ρ(z)` at the index `⟨0, ρ.dim_pos⟩`; Schur's lemma, proved in
the body (an eigenspace of `ρ(z)`, which exists as `k` is algebraically closed, is an
`R`-submodule, hence everything), shows `ρ(z)` is a scalar matrix, so that entry is the scalar
and the map is multiplicative. Without `IsAlgClosed k` the entry is not the scalar in general
(`k = ℝ`, `R = ℂ` acting on `ℝ²`), which is why the hypothesis is required.
See more: fkl-unicity, §2.2, unnumbered (equation 2.2).
Catalogue: qt-def-central-character-2--skein-flat. -/
def centralCharacter [IsAlgClosed k] (ρ : KRepresentation k R) (hρ : ρ.IsIrreducible) :
    Subalgebra.center k R →ₐ[k] k :=
  have hs : ∀ z : Subalgebra.center k R, ∃ c : k,
      ρ.toAlgHom (z : R) = algebraMap k (Matrix (Fin ρ.dim) (Fin ρ.dim) k) c := by
    intro z
    let : Module R (Fin ρ.dim → k) := Module.compHom _ ρ.toAlgHom.toRingHom
    have : IsSimpleModule R (Fin ρ.dim → k) := by unfold IsIrreducible at hρ; tauto
    have : Nonempty (Fin ρ.dim) := ⟨⟨0, ρ.dim_pos⟩⟩
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (Matrix.toLin' (ρ.toAlgHom (z : R)))
    obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
    let W : Submodule R (Fin ρ.dim → k) :=
      { carrier := {w | ρ.toAlgHom (z : R) *ᵥ w = c • w}
        add_mem' := fun {a b} ha hb => by
          simp only [Set.mem_ofPred_eq, Matrix.mulVec_add, smul_add] at ha hb ⊢
          rw [ha, hb]
        zero_mem' := by simp
        smul_mem' := fun r w hw => by
          simp only [Set.mem_ofPred_eq] at hw ⊢
          change ρ.toAlgHom (z : R) *ᵥ (ρ.toAlgHom r *ᵥ w) = c • (ρ.toAlgHom r *ᵥ w)
          rw [Matrix.mulVec_mulVec, ← map_mul, ← Subalgebra.mem_center_iff.mp z.2 r, map_mul,
            ← Matrix.mulVec_mulVec, hw, Matrix.mulVec_smul] }
    have hvW : v ∈ W := by
      have := hv.apply_eq_smul
      rwa [Matrix.toLin'_apply] at this
    have hW : W = ⊤ := (eq_bot_or_eq_top W).resolve_left fun h =>
      hv.2 ((Submodule.mem_bot R).mp (h ▸ hvW))
    refine ⟨c, Matrix.toLin'.injective (LinearMap.ext fun w => ?_)⟩
    have hw : w ∈ W := hW ▸ Submodule.mem_top
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, hw, Algebra.algebraMap_eq_smul_one,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  { toFun := fun z => ρ.toAlgHom (z : R) ⟨0, ρ.dim_pos⟩ ⟨0, ρ.dim_pos⟩
    map_one' := by simp
    map_mul' := fun z w => by
      obtain ⟨c, hc⟩ := hs z
      simp only [MulMemClass.coe_mul, map_mul, hc, Matrix.algebraMap_eq_diagonal,
        Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, Matrix.diagonal_mul,
        Matrix.diagonal_apply_eq]
    map_zero' := by simp
    map_add' := fun z w => by simp
    commutes' := fun a => by simp [Matrix.algebraMap_matrix_apply] }

end KRepresentation

/-- [FKL unicity §2.2, prose] `Irrep_k(R)`, the equivalence classes of irreducible
`k`-representations of `R`, defined as the quotient of the subtype of irreducible
representations by `KRepresentation.Equivalent`.
See more: fkl-unicity, §2.2, unnumbered.
Catalogue: qt-not-irrep-k-r-set-of-equivalence-classes-of-irreducible-k-repres--skein-flat. -/
def Irrep (k : Type u) (R : Type v) [Field k] [Ring R] [Algebra k R] : Type (max u v) :=
  Quot (fun ρ₁ ρ₂ : {ρ : KRepresentation k R // ρ.IsIrreducible} =>
    KRepresentation.Equivalent ρ₁.1 ρ₂.1)

/-- [FKL dimension-trace §2.5, prose] The dimension `dim_Z R` of a ring `R` over its centre
`Z = Z(R)`: the dimension (`Module.rank`, a cardinal, so that infinite rank is recorded and not
collapsed) of the `Q`-vector space `R ⊗_Z Q`, where `Q = Frac(Z)` acts on the right factor.
`Z(R)` being a domain is the source's hypothesis, taken as an instance argument. The source takes
a `ℂ`-algebra; the construction never uses the base field, so any ring is allowed.
See more: fkl-dimension-trace, §2.5, prose.
Catalogue: qt-def-dimension-of-an-algebra-over-its-center--skein-flat. -/
noncomputable def rankOverCenter (R : Type u) [Ring R] [IsDomain (Subring.center R)] :
    Cardinal :=
  letI : Algebra (FractionRing (Subring.center R))
      (R ⊗[Subring.center R] FractionRing (Subring.center R)) :=
    Algebra.TensorProduct.rightAlgebra
  Module.rank (FractionRing (Subring.center R))
    (R ⊗[Subring.center R] FractionRing (Subring.center R))

/-- [FKL unicity §2.5, prose] The basic Zariski open `U_c = { 𝔪 ∈ MaxSpec(C) | c ∉ 𝔪 }` of the
maximal spectrum of a commutative ring `C`, obtained by restricting `PrimeSpectrum.basicOpen`
along `MaximalSpectrum.toPrimeSpectrum`. These sets form a basis of Mathlib's
`MaximalSpectrum.zariskiTopology`; the source applies them at `C = Z(R)`.
See more: fkl-unicity, §2.5, unnumbered.
Catalogue: qt-con-zariski-topology-pulled-back-to-a-hom-space-via-maxspec--skein-flat. -/
def maxSpecBasicOpen {C : Type u} [CommRing C] (c : C) : Set (MaximalSpectrum C) :=
  MaximalSpectrum.toPrimeSpectrum ⁻¹' (PrimeSpectrum.basicOpen c : Set (PrimeSpectrum C))

/-- [FKL unicity §2.5, prose] The map `η : Hom_{k-Alg}(C, k) → MaxSpec(C)`, `f ↦ ker f`; the
kernel is maximal because `f` is onto `k`.
See more: fkl-unicity, §2.5, unnumbered.
Catalogue: qt-con-zariski-topology-pulled-back-to-a-hom-space-via-maxspec--skein-flat. -/
noncomputable def algHomToMaximalSpectrum (k : Type u) {C : Type v} [Field k] [CommRing C]
    [Algebra k C] (f : C →ₐ[k] k) : MaximalSpectrum C :=
  ⟨RingHom.ker f, RingHom.ker_isMaximal_of_surjective f fun a => ⟨algebraMap k C a, by simp⟩⟩

/-- [FKL unicity §2.5, prose] The Zariski topology on `Hom_{k-Alg}(C, k)`: the topology of
`MaxSpec(C)` (Mathlib's `MaximalSpectrum.zariskiTopology`) pulled back along
`η = algHomToMaximalSpectrum k`. It is generated by the basic opens `algHomBasicOpen c`. Not an
instance; at `C = Subalgebra.center k R` it is the topology of `Hom_{k-Alg}(Z(R), k)`.
See more: fkl-unicity, §2.5, unnumbered.
Catalogue: qt-con-zariski-topology-pulled-back-to-a-hom-space-via-maxspec--skein-flat. -/
@[instance_reducible]
noncomputable def algHomZariskiTopology (k : Type u) (C : Type v) [Field k] [CommRing C]
    [Algebra k C] : TopologicalSpace (C →ₐ[k] k) :=
  TopologicalSpace.induced (algHomToMaximalSpectrum k) MaximalSpectrum.zariskiTopology

/-- [FKL unicity §2.5, prose] The basic Zariski open `V_c = { f ∈ Hom_{k-Alg}(C, k) | f(c) ≠ 0 }`
of the `k`-algebra homomorphisms `C → k`, the preimage of `U_c` along `η`; these sets generate
`algHomZariskiTopology k C`, in the concrete form used to state the openness conclusion of
Theorem 2.7(iii). The source applies them at `C = Z(R) = Subalgebra.center k R`, which is the
domain of the central character.
See more: fkl-unicity, §2.5, unnumbered.
Catalogue: qt-con-zariski-topology-pulled-back-to-a-hom-space-via-maxspec--skein-flat. -/
def algHomBasicOpen {k : Type u} {C : Type v} [Field k] [CommRing C] [Algebra k C] (c : C) :
    Set (C →ₐ[k] k) :=
  {f | f c ≠ 0}

end Canon.Skein
