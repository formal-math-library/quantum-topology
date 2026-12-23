/-
The bulk Hamiltonian of a ground state and the gap of its spectrum.
-/
import Canon.Analysis.CStarAlgebra.Representation
import Canon.Analysis.UnitaryGroup
import Canon.Published3.Analysis.CompactResolvent
import Canon.Quantum.Lattice.KuboHall
import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-!
# The bulk Hamiltonian

The dynamics `τ` of an interaction is a one-parameter group of automorphisms of the quasi-local
algebra.  Its generator `δ` defines the ground states of `τ`.  In the GNS representation of a ground
state the dynamics is implemented by `exp (i t H)` for a positive operator `H`, the bulk
Hamiltonian, and the state has a gap when the spectrum of `H` has one above `0`.

## Main definitions

* `ComparisonTheorems.BulkGap.operatorSpectrum`: the spectrum of a partially defined operator.
* `ComparisonTheorems.BulkGap.IsBoundedFiniteRange`: the uniformly bounded interactions of finite range.
* `ComparisonTheorems.BulkGap.localAlgebra`: the algebra of the local elements.
* `ComparisonTheorems.BulkGap.interactionDerivation`: the commutator of a local element with the energy.
* `ComparisonTheorems.BulkGap.dynamicsGenerator`: the generator of the dynamics.
* `ComparisonTheorems.BulkGap.IsGroundStateOf`: the ground states of the dynamics.
* `ComparisonTheorems.BulkGap.IsBulkHamiltonian`: the bulk Hamiltonian of a ground state.
* `ComparisonTheorems.BulkGap.HasSpectralGap`: the gap of the only ground state.
* `ComparisonTheorems.BulkGap.HasUniqueGappedGroundState`: a unique ground state that has a gap.
-/

open Filter Topology Quantum.Lattice
open scoped ComplexOrder

namespace ComparisonTheorems.BulkGap

/-- The spectrum `σ(T)` of a partially defined operator `T` on a normed space: the scalars `c` for
which `T - c` has no bounded inverse `(T - c)⁻¹` defined on the whole space.

Original citation: Reed, Simon, Methods of Modern Mathematical Physics I.
See more: standard notion (Wikipedia, Spectrum (functional analysis); Naaijkens, Quantum Spin Systems on
Infinite Lattices, arXiv:1311.2717, Definition 2.3.17; Hunter, Notes on Partial Differential
Equations)
Convention: meant for closed operators; an operator that is not closed has no bounded inverse, so its spectrum is everything. -/
def operatorSpectrum {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (T : E →ₗ.[𝕜] E) : Set 𝕜 :=
  {c | ¬ ∃ R : E →L[𝕜] E, Published3.IsResolvent T c R}

variable {V : Type*} [DecidableEq V] {d : V → ℕ}

/-- The interaction `Φ` is uniformly bounded and of finite range: its terms are self-adjoint, one
number bounds all their norms, and the terms of the sets whose diameter is larger than some `R`
vanish.

See more: ogata-h-3-g p.4
Convention: the sites may form any metric space; the source has `ℤ²` with the Euclidean distance. -/
structure IsBoundedFiniteRange [PseudoMetricSpace V] (Φ : ∀ X : Finset V, VolumeOp d X) : Prop where
  /-- The terms are self-adjoint. -/
  isSelfAdjoint : ∀ X, IsSelfAdjoint (Φ X)
  /-- Their norms are bounded. -/
  bddAbove_norm : BddAbove (Set.range fun X => ‖Φ X‖)
  /-- Only sets of bounded diameter have a term. -/
  exists_range : ∃ R : ℝ, ∀ X : Finset V, R < Metric.diam (X : Set V) → Φ X = 0

variable {A : Type*} [CStarAlgebra A] {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A}
  {Φ : ∀ X : Finset V, VolumeOp d X} {τ : ℝ → (A ≃⋆ₐ[ℂ] A)}

/-- The algebra `A_loc` of the local elements of the quasi-local algebra: the union of the algebras
of the finite volumes.

See more: ogata-h-3-g p.3 -/
def localAlgebra (hι : IsQuasiLocalAlgebra d ι) : StarSubalgebra ℂ A where
  carrier := ⋃ X, Set.range (ι X)
  mul_mem' := by
    simp only [Set.mem_iUnion, Set.mem_range]
    rintro _ _ ⟨X, a, rfl⟩ ⟨Y, b, rfl⟩
    exact ⟨X ∪ Y, includeOp Finset.subset_union_left a * includeOp Finset.subset_union_right b, by
      rw [map_mul, hι.apply_includeOp, hι.apply_includeOp]⟩
  add_mem' := by
    simp only [Set.mem_iUnion, Set.mem_range]
    rintro _ _ ⟨X, a, rfl⟩ ⟨Y, b, rfl⟩
    exact ⟨X ∪ Y, includeOp Finset.subset_union_left a + includeOp Finset.subset_union_right b, by
      rw [map_add, hι.apply_includeOp, hι.apply_includeOp]⟩
  algebraMap_mem' c := Set.mem_iUnion.2 ⟨∅, algebraMap ℂ _ c, AlgHomClass.commutes (ι ∅) c⟩
  star_mem' := by
    simp only [Set.mem_iUnion, Set.mem_range]
    rintro _ ⟨X, a, rfl⟩
    exact ⟨X, star a, map_star (ι X) a⟩

/-- The derivation `D = [H, ·]` of an interaction: `D a` is the limit of the commutators `[H_Λ, a]`
of a local element `a` with the energies of the finite volumes `Λ`, and `a` is in the domain when
this limit exists.

Original citation: Bratteli, Robinson, Operator Algebras and Quantum Statistical Mechanics 2.
See more: standard notion (Naaijkens, Quantum Spin Systems on Infinite Lattices, arXiv:1311.2717, Section 3.3,
after Remark 3.3.8)
Convention: the commutator without the factor `i`, so that the generator of the dynamics is `i D` on local elements; the limit is a norm limit along the volumes ordered by inclusion. -/
noncomputable def interactionDerivation (hι : IsQuasiLocalAlgebra d ι)
    (Φ : ∀ X : Finset V, VolumeOp d X) : A →ₗ.[ℂ] A where
  domain :=
    { carrier := {a | a ∈ localAlgebra hι ∧ ∃ b, Tendsto (fun Λ =>
        ι Λ (volumeHamiltonian Φ Λ) * a - a * ι Λ (volumeHamiltonian Φ Λ)) atTop (𝓝 b)}
      add_mem' := fun {a b} ⟨ha, _, ha'⟩ ⟨hb, _, hb'⟩ =>
        ⟨add_mem ha hb, _, (ha'.add hb').congr fun Λ => by
          rw [mul_add, add_mul, add_sub_add_comm]⟩
      zero_mem' := ⟨zero_mem _, 0, by simp⟩
      smul_mem' := fun c a ⟨ha, _, ha'⟩ =>
        ⟨SMulMemClass.smul_mem c ha, _, (ha'.const_smul c).congr fun Λ => by
          rw [smul_sub, mul_smul_comm, smul_mul_assoc]⟩ }
  toFun :=
    { toFun := fun a => limUnder atTop fun Λ =>
        ι Λ (volumeHamiltonian Φ Λ) * (a : A) - a * ι Λ (volumeHamiltonian Φ Λ)
      map_add' := fun a b => by
        refine tendsto_nhds_unique (tendsto_nhds_limUnder (a + b).2.2)
          (((tendsto_nhds_limUnder a.2.2).add (tendsto_nhds_limUnder b.2.2)).congr fun Λ => ?_)
        simp only [Submodule.coe_add, mul_add, add_mul, add_sub_add_comm]
      map_smul' := fun c a => by
        refine tendsto_nhds_unique (tendsto_nhds_limUnder (c • a).2.2)
          (((tendsto_nhds_limUnder a.2.2).const_smul c).congr fun Λ => ?_)
        simp only [SetLike.val_smul, smul_sub, mul_smul_comm, smul_mul_assoc] }

/-- The generator `δ` of the dynamics `τ` of an interaction: `δ a` is the derivative of `t ↦ τ t a`
at `t = 0`, taken in the norm of the algebra, and `a` is in the domain when this derivative exists.

Original citation: Bratteli, Robinson, Operator Algebras and Quantum Statistical Mechanics 1.
See more: standard notion (Naaijkens, Quantum Spin Systems on Infinite Lattices, arXiv:1311.2717, Section 3.3,
(3.3.2))
Convention: the derivative without a factor `i`, so that `τ t = exp (t δ)`. -/
noncomputable def dynamicsGenerator (_hτ : IsDynamics ι Φ τ) : A →ₗ.[ℂ] A where
  domain :=
    { carrier := {a | DifferentiableAt ℝ (fun t => τ t a) 0}
      add_mem' := fun {a b} ha hb => by
        simpa only [Set.mem_ofPred_eq, map_add] using ha.fun_add hb
      zero_mem' := by
        simp only [Set.mem_ofPred_eq, map_zero]
        exact differentiableAt_const (0 : A)
      smul_mem' := fun c {a} ha => by
        simpa only [Set.mem_ofPred_eq, map_smul] using ha.fun_const_smul c }
  toFun :=
    { toFun := fun a => deriv (fun t => τ t (a : A)) 0
      map_add' := fun a b => by
        simp only [Submodule.coe_add, map_add]
        exact (show HasDerivAt (fun t => τ t (a : A) + τ t (b : A)) _ 0 from
          a.2.hasDerivAt.add b.2.hasDerivAt).deriv
      map_smul' := fun c a => by
        simp only [SetLike.val_smul, map_smul, RingHom.id_apply]
        exact deriv_fun_const_smul c a.2 }

/-- The functional `φ` is a ground state of the dynamics `τ`: it is a state, and `-i φ (a* δ a)` is
real and at least `0` for every `a` in the domain of the generator `δ`.

See more: ogata-h-3-g p.4 -/
structure IsGroundStateOf (hτ : IsDynamics ι Φ τ) (φ : A →ₗ[ℂ] ℂ) : Prop where
  /-- It is a state. -/
  isState : CStarAlgebra.IsState φ
  /-- The energy of every excitation is nonnegative. -/
  nonneg : ∀ a : (dynamicsGenerator hτ).domain,
    0 ≤ -Complex.I * φ (star (a : A) * dynamicsGenerator hτ a)

variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]

/-- The operator `H` on the space of a GNS triple `(𝓗, π, Ω)` of the ground state `φ` of the
dynamics `τ` is the bulk Hamiltonian of `φ`: it is self-adjoint and positive, and
`exp (i t H) (π a Ω) = π (τ t a) Ω` for every `a` in the algebra and every real `t`.

See more: ogata-h-3-g p.4
Convention: `exp (i t H)` is the strongly continuous unitary group with generator `H`, by Stone's theorem. -/
structure IsBulkHamiltonian {hτ : IsDynamics ι Φ τ} {φ : A →ₗ[ℂ] ℂ} (_hφ : IsGroundStateOf hτ φ)
    {π : A →⋆ₐ[ℂ] (𝓗 →L[ℂ] 𝓗)} {Ω : 𝓗} (_hπ : π.IsGNSTriple φ Ω) (H : 𝓗 →ₗ.[ℂ] 𝓗) : Prop where
  /-- It is self-adjoint, so in particular densely defined. -/
  isSelfAdjoint : IsSelfAdjoint H
  /-- It is positive. -/
  nonneg : ∀ x : H.domain, 0 ≤ inner ℂ (x : 𝓗) (H x)
  /-- Its unitary group implements the dynamics on the vectors `π a Ω`. -/
  exists_unitaryGroup : ∃ U : ℝ → 𝓗 →L[ℂ] 𝓗, UnitaryGroup U ∧ UnitaryGroup.generator U = H ∧
    ∀ (t : ℝ) (a : A), U t (π a Ω) = π (τ t a) Ω

/-- The ground state `φ` is a unique gapped ground state with the gap `γ`: (i) it is the only ground
state of the dynamics, and (ii) `γ` is positive and apart from `0` the spectrum of the bulk
Hamiltonian `H` of `φ` lies in `[γ, ∞)`.

See more: ogata-h-3-g p.4 -/
def HasSpectralGap {hτ : IsDynamics ι Φ τ} {φ : A →ₗ[ℂ] ℂ} {hφ : IsGroundStateOf hτ φ}
    {π : A →⋆ₐ[ℂ] (𝓗 →L[ℂ] 𝓗)} {Ω : 𝓗} {hπ : π.IsGNSTriple φ Ω} {H : 𝓗 →ₗ.[ℂ] 𝓗}
    (_hH : IsBulkHamiltonian hφ hπ H) (γ : ℝ) : Prop :=
  (∀ ψ, IsGroundStateOf hτ ψ → ψ = φ) ∧
    0 < γ ∧ operatorSpectrum H \ {0} ⊆ (fun r : ℝ => (r : ℂ)) '' Set.Ici γ

universe u

/-- The interaction `Φ` with the dynamics `τ` has a unique gapped ground state: there is a ground
state `φ` that is the only one and has a gap `γ > 0`, whatever its GNS triple.

See more: ogata-h-3-g p.4 -/
def HasUniqueGappedGroundState {A : Type u} [CStarAlgebra A]
    {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} {Φ : ∀ X : Finset V, VolumeOp d X}
    {τ : ℝ → (A ≃⋆ₐ[ℂ] A)} (hτ : IsDynamics ι Φ τ) : Prop :=
  ∃ (φ : A →ₗ[ℂ] ℂ) (hφ : IsGroundStateOf hτ φ) (γ : ℝ), ∀ (𝓗 : Type u) [NormedAddCommGroup 𝓗]
    [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗] (π : A →⋆ₐ[ℂ] (𝓗 →L[ℂ] 𝓗)) (Ω : 𝓗)
    (hπ : π.IsGNSTriple φ Ω) (H : 𝓗 →ₗ.[ℂ] 𝓗) (hH : IsBulkHamiltonian hφ hπ H), HasSpectralGap hH γ

end ComparisonTheorems.BulkGap
