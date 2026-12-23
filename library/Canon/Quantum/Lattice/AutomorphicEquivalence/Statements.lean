/-
Statements: spectral flow along gapped paths of quantum lattice Hamiltonians.
-/
import Canon.Quantum.GroundSpace
import Canon.Quantum.Lattice.Interaction
import Canon.Quantum.Lattice.QuasiLocal
import Canon.Quantum.Lattice.SpectralFlow

/-!
# Automorphic equivalence within gapped phases

The finite-volume spectral flow, its quasi-locality, and the transport of ground states by its
thermodynamic limit.
-/

open Filter Topology Set
open Quantum.SpectralFlow

namespace Quantum.Lattice

/-- For every dimension, range, bound and gap there are an odd filter and a superpolynomially
decreasing `f` such that the generator of that filter is a sum of local terms of norm at most `f n`
in every finite volume with spectral gap `γ` above the ground energy. For every filter with
transform `-i / ω` outside the gap, as minus the tail function of any weight is, the generator is
self-adjoint and continuous, and the solution of its equation is unitary and carries the ground
projection.

Catalogue: qt-thm-w-finite-volume-spectral-flow-for-uniformly-gapped
Convention: a weight enters through its tail function, where this is integrable, as the single-integral form of the generator requires.
First proved or stated (we believe): Hastings (2004), Lieb-Schultz-Mattis in higher dimensions [origin of the flow]; Osborne (2007), Simulating adiabatic evolution of gapped spin systems [exact version]; Bravyi, Hastings, Michalakis (2010), Topological quantum order: stability under local perturbations [spectral projections]. -/
theorem exists_spectralFlow_groundProjection (ν : ℕ) (hν : 1 ≤ ν) (R C γ : ℝ) (hR : 0 ≤ R)
    (hC : 0 < C) (hγ : 0 < γ) :
    (∀ w : ℝ → ℝ, IsWeight γ w → MeasureTheory.Integrable (SpectralFlow.filter w) →
      ∀ ω : ℝ, γ ≤ |ω| → ∫ t, ((-SpectralFlow.filter w t : ℝ) : ℂ) *
        Complex.exp (Complex.I * ω * t) = -Complex.I / ω) ∧
    ∃ (W : ℝ → ℝ) (f : ℕ → ℝ), (∀ t, W (-t) = -W t) ∧ MeasureTheory.Integrable W ∧
      (∀ ω : ℝ, γ ≤ |ω| → ∫ t, (W t : ℂ) * Complex.exp (Complex.I * ω * t) = -Complex.I / ω) ∧
      (∀ n, 0 ≤ f n) ∧
      (∀ k : ℕ, 1 ≤ k → Tendsto (fun n : ℕ => (n : ℝ) ^ k * f n) atTop (𝓝 0)) ∧
      ∀ (d : (Fin ν → ℤ) → ℕ), (∀ x, 1 ≤ d x) →
      ∀ (Φ : ℝ → ∀ X : Finset (Fin ν → ℤ), VolumeOp d X),
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ X, IsSelfAdjoint (Φ s X)) →
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ X : Finset (Fin ν → ℤ),
        (∃ x ∈ X, ∃ y ∈ X, R < dist x y) → Φ s X = 0) →
      (∀ X, ContDiffOn ℝ 1 (fun s => Φ s X) (Icc 0 1)) →
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ X,
        ‖Φ s X‖ ≤ C ∧ ‖derivWithin (fun r => Φ r X) (Icc 0 1) s‖ ≤ C) →
      ∀ Λ : Finset (Fin ν → ℤ),
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ e ∈ spectrum ℝ (volumeHamiltonian (Φ s) Λ),
        e ≠ sInf (spectrum ℝ (volumeHamiltonian (Φ s) Λ)) →
          sInf (spectrum ℝ (volumeHamiltonian (Φ s) Λ)) + γ ≤ e) →
      (∀ W' : ℝ → ℝ, MeasureTheory.Integrable W' →
        (∀ ω : ℝ, γ ≤ |ω| → ∫ t, (W' t : ℂ) * Complex.exp (Complex.I * ω * t) = -Complex.I / ω) →
        ∀ D : ℝ → VolumeOp d Λ, (∀ s, D s = generator W' (volumeHamiltonian (Φ s) Λ)
          (volumeHamiltonian (fun X => derivWithin (fun r => Φ r X) (Icc 0 1) s) Λ)) →
        (∀ s ∈ Icc (0 : ℝ) 1, IsSelfAdjoint (D s)) ∧ ContinuousOn D (Icc 0 1) ∧
        (∃ U, IsPropagator D 0 U) ∧
        ∀ U, IsPropagator D 0 U →
          (∀ V : ℝ → VolumeOp d Λ, V 0 = 1 → (∀ s ∈ Icc (0 : ℝ) 1,
            HasDerivWithinAt V ((-Complex.I) • (D s * V s)) (Icc 0 1) s) → EqOn V U (Icc 0 1)) ∧
          ∀ s ∈ Icc (0 : ℝ) 1, U s ∈ unitary (VolumeOp d Λ) ∧
            (groundSpace (volumeHamiltonian (Φ s) Λ)).starProjection =
              U s * (groundSpace (volumeHamiltonian (Φ 0) Λ)).starProjection * star (U s)) ∧
      ∀ D : ℝ → VolumeOp d Λ, (∀ s, D s = generator W (volumeHamiltonian (Φ s) Λ)
        (volumeHamiltonian (fun X => derivWithin (fun r => Φ r X) (Icc 0 1) s) Λ)) →
      ∀ s ∈ Icc (0 : ℝ) 1, ∃ Ψ : Λ → ℕ → VolumeOp d Λ,
        (∀ x n, IsSelfAdjoint (Ψ x n) ∧ ‖Ψ x n‖ ≤ f n ∧
          ∃ a, Ψ x n = includeOp (Finset.filter_subset (fun y => dist (x : Fin ν → ℤ) y ≤ n) Λ) a) ∧
        HasSum (fun p : Λ × ℕ => Ψ p.1 p.2) (D s) :=
  sorry

/-- Even weights of stretched exponential decay exist, and for each of them the spectral flow of a
finite-range family obeys a Lieb–Robinson bound with the same kind of decay, uniformly in the
volume and the parameter. The unitaries of the flow solve `U' = i D U`, so they are the propagators
of `-D`.

Catalogue: qt-thm-w-quasi-locality-of-the-spectral-flow-liebrobinson
First proved or stated (we believe): Osborne (2007), Simulating adiabatic evolution of gapped spin systems [decay faster than any power]; Hastings (2010), Quasi-adiabatic continuation for disordered systems: applications to correlations, Lieb-Schultz-Mattis, and Hall conductance [almost exponential decay]; Bachmann, Michalakis, Nachtergaele, Sims (2011), Automorphic equivalence within gapped phases of quantum lattice systems [general form]. -/
theorem norm_commutator_spectralFlow_le (ν : ℕ) (hν : 1 ≤ ν) (N : ℕ) (hN : 2 ≤ N) (R M γ : ℝ)
    (hR : 0 ≤ R) (hM : 0 < M) (hγ : 0 < γ) :
    (∃ w : ℝ → ℝ, IsWeight γ w ∧ (∀ t, w (-t) = w t) ∧ ∃ K > 0, ∃ η > 0, ∀ t,
      |w t| ≤ K * Real.exp (-η * |t| / Real.log (Real.exp 1 + |t|) ^ 2)) ∧
    ∀ w : ℝ → ℝ, IsWeight γ w → (∀ t, w (-t) = w t) →
      (∃ K > 0, ∃ η > 0, ∀ t,
        |w t| ≤ K * Real.exp (-η * |t| / Real.log (Real.exp 1 + |t|) ^ 2)) →
    ∃ C > 0, ∃ c > 0, ∀ Φ : ℝ → ∀ X : Finset (Fin ν → ℤ), VolumeOp (fun _ => N) X,
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ X, IsSelfAdjoint (Φ s X)) →
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ X : Finset (Fin ν → ℤ),
        (∃ x ∈ X, ∃ y ∈ X, R < ∑ i, |((x i - y i : ℤ) : ℝ)|) → Φ s X = 0) →
      (∀ X, ContDiffOn ℝ 1 (fun s => Φ s X) (Icc 0 1)) →
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ X,
        ‖Φ s X‖ ≤ M ∧ ‖derivWithin (fun r => Φ r X) (Icc 0 1) s‖ ≤ M) →
    ∀ Λ : Finset (Fin ν → ℤ), ∀ D : ℝ → VolumeOp (fun _ => N) Λ,
      (∀ s, D s = generator (SpectralFlow.filter w) (volumeHamiltonian (Φ s) Λ)
        (volumeHamiltonian (fun X => derivWithin (fun r => Φ r X) (Icc 0 1) s) Λ)) →
      (∀ s ∈ Icc (0 : ℝ) 1, IsSelfAdjoint (D s)) ∧ (∃ U, IsPropagator (-D) 0 U) ∧
      (∀ U V, IsPropagator (-D) 0 U → IsPropagator (-D) 0 V → EqOn U V (Icc 0 1)) ∧
      ∀ U, IsPropagator (-D) 0 U → ∀ s ∈ Icc (0 : ℝ) 1, U s ∈ unitary (VolumeOp (fun _ => N) Λ) ∧
      ∀ (X Y : Finset (Fin ν → ℤ)) (hX : X ⊆ Λ) (hY : Y ⊆ Λ), Disjoint X Y →
      ∀ (A : VolumeOp (fun _ => N) X) (B : VolumeOp (fun _ => N) Y),
        ‖flow (SpectralFlow.filter w) (fun r => volumeHamiltonian (Φ r) Λ) 0 s (includeOp hX A) *
              includeOp hY B - includeOp hY B *
            flow (SpectralFlow.filter w) (fun r => volumeHamiltonian (Φ r) Λ) 0 s
                (includeOp hX A)‖ ≤
          C * ‖A‖ * ‖B‖ * ∑ x ∈ X, ∑ y ∈ Y,
            Real.exp (-c * (∑ i, |((x i - y i : ℤ) : ℝ)|) /
              Real.log (Real.exp 1 + ∑ i, |((x i - y i : ℤ) : ℝ)|) ^ 2) :=
  sorry

/-- Along a uniformly gapped path the finite-volume spectral flows converge to a continuous
cocycle of automorphisms of the quasi-local algebra, which carries the limits of low-energy
states at the parameter `0` bijectively onto those at `s`; these limits are ground states. The
text's unitaries solve `U' = -i D U`, so its flow is that of `-W`, which has transform `i / ω`.

Catalogue: qt-thm-w-spectral-flow-automorphisms-in-infinite-volume-a
First proved or stated (we believe): Bachmann, Michalakis, Nachtergaele, Sims (2011), Automorphic equivalence within gapped phases of quantum lattice systems. -/
theorem exists_limit_spectralFlow_bijOn_limitStates (ν : ℕ) (hν : 1 ≤ ν) (d : ℕ) (hd : 2 ≤ d)
    (Φ : ℝ → ∀ X : Finset (Fin ν → ℤ), VolumeOp (fun _ => d) X)
    (hsa : ∀ s ∈ Icc (0 : ℝ) 1, ∀ X, IsSelfAdjoint (Φ s X))
    (hrange : ∃ R, ∀ s ∈ Icc (0 : ℝ) 1, ∀ X : Finset (Fin ν → ℤ),
      (∃ x ∈ X, ∃ y ∈ X, R < dist x y) → Φ s X = 0)
    (hdiff : ∀ X, ContDiffOn ℝ 1 (fun s => Φ s X) (Icc 0 1))
    (hbd : ∃ C, ∀ s ∈ Icc (0 : ℝ) 1, ∀ X,
      ‖Φ s X‖ ≤ C ∧ ‖derivWithin (fun r => Φ r X) (Icc 0 1) s‖ ≤ C)
    (Λ : ℕ → Finset (Fin ν → ℤ)) (hΛ : Monotone Λ) (hΛ' : ∀ x, ∃ n, x ∈ Λ n)
    (γ : ℝ) (hγ : 0 < γ) (μ : ℕ → ℝ → ℝ) (ε : ℕ → ℝ)
    (hμ : ∀ n, ContinuousOn (μ n) (Icc 0 1)) (hε : ∀ n, 0 ≤ ε n)
    (hε' : Tendsto ε atTop (𝓝 0))
    (hgap : ∀ n, ∀ s ∈ Icc (0 : ℝ) 1,
      sInf (spectrum ℝ (volumeHamiltonian (Φ s) (Λ n))) ≤ μ n s ∧
      μ n s ≤ sInf (spectrum ℝ (volumeHamiltonian (Φ s) (Λ n))) + ε n ∧
      Disjoint (spectrum ℝ (volumeHamiltonian (Φ s) (Λ n))) (Ioo (μ n s) (μ n s + γ))) :
    (∃ W : ℝ → ℝ, (∀ t, W (-t) = -W t) ∧ MeasureTheory.Integrable W ∧
      (∀ ω : ℝ, γ ≤ |ω| → ∫ t, (W t : ℂ) * Complex.exp (Complex.I * ω * t) = -Complex.I / ω) ∧
      ∃ C > 0, ∃ c > 0, ∀ t, |W t| ≤ C * Real.exp (-c * |t| / Real.log (2 + |t|) ^ 2)) ∧
    (∃ (A : Type) (_ : CStarAlgebra A)
      (ι : ∀ X : Finset (Fin ν → ℤ), VolumeOp (fun _ => d) X →⋆ₐ[ℂ] A),
        IsQuasiLocalAlgebra (fun _ => d) ι) ∧
    ∀ W : ℝ → ℝ, (∀ t, W (-t) = -W t) → MeasureTheory.Integrable W →
      (∀ ω : ℝ, γ ≤ |ω| → ∫ t, (W t : ℂ) * Complex.exp (Complex.I * ω * t) = -Complex.I / ω) →
      (∃ C > 0, ∃ c > 0, ∀ t, |W t| ≤ C * Real.exp (-c * |t| / Real.log (2 + |t|) ^ 2)) →
    ∀ (A : Type) [CStarAlgebra A]
      (ι : ∀ X : Finset (Fin ν → ℤ), VolumeOp (fun _ => d) X →⋆ₐ[ℂ] A)
      (hι : IsQuasiLocalAlgebra (fun _ => d) ι),
    ∀ D : ∀ n, ℝ → VolumeOp (fun _ => d) (Λ n),
      (∀ n s, D n s = generator W (volumeHamiltonian (Φ s) (Λ n))
        (volumeHamiltonian (fun X => derivWithin (fun r => Φ r X) (Icc 0 1) s) (Λ n))) →
    (∃ U : ∀ n, ℝ → ℝ → VolumeOp (fun _ => d) (Λ n),
      ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, IsPropagator (D n) s (U n s)) ∧
    (∀ n, ∀ s ∈ Icc (0 : ℝ) 1, ∀ U V, IsPropagator (D n) s U → IsPropagator (D n) s V →
      EqOn U V (Icc 0 1)) ∧
    ∀ U : ∀ n, ℝ → ℝ → VolumeOp (fun _ => d) (Λ n),
      (∀ n, ∀ s ∈ Icc (0 : ℝ) 1, IsPropagator (D n) s (U n s)) →
    (∀ n, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      U n s t ∈ unitary (VolumeOp (fun _ => d) (Λ n))) ∧
    ∀ S : ℝ → Set (A →ₗ[ℂ] ℂ),
      (∀ s, S s = limitStates hι (Φ s) Λ fun n => Iic (μ n s)) →
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ ω ∈ S s, IsGroundState ι (Φ s) ω) ∧
    ∃ α : ℝ → ℝ → A ≃⋆ₐ[ℂ] A,
      (∀ a : A, TendstoUniformlyOn
        (fun n (p : ℝ × ℝ) => flow (-W) (fun r => ι (Λ n) (volumeHamiltonian (Φ r) (Λ n))) p.1 p.2 a)
        (fun p => α p.1 p.2 a) atTop (Icc 0 1 ×ˢ Icc 0 1)) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ a, α s s a = a) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ a,
        α s t a = α s r (α r t a)) ∧
      (∀ a : A, ContinuousOn (fun p : ℝ × ℝ => α p.1 p.2 a) (Icc 0 1 ×ˢ Icc 0 1)) ∧
      ∀ s ∈ Icc (0 : ℝ) 1,
        BijOn (fun ω : A →ₗ[ℂ] ℂ => ω ∘ₗ (α 0 s).toAlgEquiv.toLinearMap) (S 0) (S s) :=
  sorry

end Quantum.Lattice
