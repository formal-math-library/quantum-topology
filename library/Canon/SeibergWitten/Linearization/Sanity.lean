/-
Tests for the linearised Seiberg-Witten operator on Sobolev spaces, non-degenerate monopoles
and the sign of a configuration.
-/
import Canon.SeibergWitten.Linearization
import Canon.Lemmas.FurtherNotions.MonopoleHessian.Agreement
import Canon.Lemmas.FurtherNotions.OrientationTransport.MonopoleSign
import Canon.Lemmas.SeibergWitten.CubeLinearization
import Canon.Lemmas.SeibergWitten.FrameForm
import Canon.Lemmas.SeibergWitten.FrameRotation.Gauge
import Canon.Lemmas.SeibergWitten.FrameRotation.TripleJets
import Canon.Lemmas.SeibergWitten.TorusLinearization
import Canon.Lemmas.SeibergWitten.TorusSolve
import Canon.Lemmas.SeibergWitten.TorusGaugeFixing
import Canon.Lemmas.SeibergWitten.TorusHessian
import Canon.Lemmas.SeibergWitten.TorusLinearizationSobolev
import Canon.Lemmas.SeibergWitten.TorusGaugeRotation
import Canon.Lemmas.SeibergWitten.Direction
import Canon.Lemmas.SeibergWitten.GaugeRotationField
import Canon.Lemmas.SeibergWitten.HalfTurnSpectrum
import Canon.Lemmas.SeibergWitten.TorusAffinePath
import Canon.Lemmas.SpectralFlow.Conjugation
import Canon.Lemmas.SpectralFlow.Flow
import Canon.Lemmas.SpectralFlow.Parity
import Canon.Lemmas.Manifold.Divergence.Frame
import Canon.Lemmas.Manifold.WeakDerivModel
import Canon.Analysis.SpectralFlow.Sanity
import Canon.Manifold.FrameVolume.Sanity
import Canon.Manifold.SobolevJets.Sanity
import Canon.SeibergWitten.Gauge.Sanity
import Canon.SeibergWitten.LinearizationSymbol.Sanity
import Canon.SeibergWitten.Monopole.Sanity

/-!
# Tests for the linearised operator on Sobolev spaces

* The count of eigenvalues passing through zero on which the sign rests, on families with known
  eigenvalues: an eigenvalue rising through zero counts `1`, one falling through zero `-1`, an
  eigenvalue zero at an end point counts as non-negative, a jump leaves no spectral flow, a
  continuous path of symmetric matrices has exactly one spectral flow, flows over adjacent
  intervals add up; a path with one eigenvalue rising through zero has no even spectral flow,
  the condition for the sign `-1`.
* The operator acts by the pointwise expression on any representative of a jet and only depends
  on the classes of the spinor and of the one-form of the configuration; on Hausdorff,
  sigma-compact manifolds an element of `L²_1` is determined by its class, so the operator in
  the space of classes is the graph of `T_(ψ,A)`.
* The operator is the rolled-up operator `(F + G, G^*)` of the source: on a variation of a
  configuration its first two components are the derivative of the perturbed Seiberg-Witten map
  along the line of configurations, on functions it is the infinitesimal gauge action, and it
  depends affinely on the configuration.
* The operator of a configuration with vanishing spinor is the direct sum of the Dirac operator
  and of `(b, f) ↦ (-∗d b + 2 d f, 2 d^* b)`, formula (II, 21) of the source.
* The operator is elliptic (Proposition (I, 2.9) of the source): `T (w F) - w T F` is the
  principal symbol at `dw` applied to `F`, and the principal symbol at a covector that is not
  zero is injective.
* The operator is formally self-adjoint (Proposition (I, 2.9) of the source) for the volume of
  the frame, on every Hausdorff, sigma-compact manifold without boundary with a frame, for the
  spin-c structure of every nowhere vanishing vector field and every configuration: on smooth
  triples, one of them with compact support, the integral of `⟨T F, F'⟩ - ⟨F, T F'⟩` vanishes.
  Among these are the flat three-torus and the frame
  `∂/∂(x 0), exp (x 0) ∂/∂(x 1), ∂/∂(x 2)`, which is not flat; there the operator of the zero
  configuration is computed, with the terms of the spin connection, of the brackets and of the
  divergence of the frame.
* Values on the flat cube `Manifold.cubeFrame`, a flat three-manifold of finite volume which is
  not closed: the constant configurations on constant triples (the part of order zero of the
  operator, with the infinitesimal action of the constant gauge transformations), and the
  operators of configurations with vanishing spinor on waves in the first flat coordinate, which
  are eigenvectors of `2 d + 2 d^*`, of `-∗d` and of the Dirac operator.
* Values on the flat three-torus `Manifold.FlatTorus.torusFrame`, a closed manifold: the part of
  order zero on constant triples, and the eigenvectors `cos`, `sin` of `2 π m x₀` of the operators
  of configurations with vanishing spinor, for the eigenvalues `4 π m` and `2 π m`.  For every
  configuration of class `L²_1` of the torus the operator maps `L²_1` into the square integrable
  classes.
* The spectrum near zero on the flat three-torus at the constant configurations with a real
  spinor `t`, `|t| ≤ 1`, and the base gauge field: the solutions of `T J = μ J`, `|μ| ≤ 2`, are
  constant, eigenvectors of the part of order zero.  The kernel at the trivial configuration is
  the space of constants; at the spinor `1` the operator is injective.
* Non-degeneracy for a perturbation is a property of the irreducible monopoles of that
  perturbation: bijectivity of their operator from `L²_1` to the square integrable classes.  So
  on a manifold that is not compact, or for a field with a zero, no configuration is
  non-degenerate; the operator of a configuration whose spinor vanishes almost everywhere is
  not injective on a non-empty compact Hausdorff manifold, the constants being in its kernel,
  so these configurations are degenerate for every perturbation; on the flat three-torus a
  monopole with invertible operator is irreducible; the constant configuration of the flat
  three-torus with a real spinor `t`, `|t| ≤ 1`, and the base gauge field is non-degenerate for
  the perturbation `s • θ⁰ ∧ θ¹` exactly when `t ≠ 0` and `s = t² / 4`, the operator being
  invertible on every Fourier mode for `t ≠ 0`; the one with spinor `1`, whose operator is
  invertible, is not non-degenerate for the unperturbed equations, which it does not solve;
  and no configuration of the flat three-torus is non-degenerate for the unperturbed equations,
  all of whose solutions are reducible.
* The path of operators of a configuration `(ψ, A)` starts at the operator of `(0, A)` and ends
  at the operator of `(ψ, A)`.  The sign is `1` or `-1`; it is `1` exactly when the manifold is
  compact, the vector field of the spin-c structure is smooth without zeros and the path has an
  even spectral flow, so it is `-1` on a manifold that is not compact and for a field that is
  not smooth or has a zero; at a reducible configuration of a compact manifold it is `1`
  exactly when the operator has a gap level; on the flat three-torus the path of the constant
  configuration with spinor `1` has spectral flow `-4`, so the sign of this irreducible
  configuration is `1`.
* The sign is the orientation transport of the source: on every closed three-manifold with a frame
  and for a smooth field without zeros it is the sign which `FurtherNotions.IsMonopoleSign` defines with
  the determinant lines of the operators of the path (Theorem (C, 2.5) of the source).
* Gauge invariance on the flat three-torus: if a gauge transformation of class `L²_2` carries a
  configuration to another one, the operators along the two paths are conjugate under the
  action of the gauge transformation on classes of triples, so the eigenvectors correspond, the
  two configurations have the same sign, and one is non-degenerate for a perturbation exactly
  when the other is.  So every configuration in the gauge orbit of the constant configuration
  with spinor `1` is non-degenerate for the perturbation `(1 / 4) • θ⁰ ∧ θ¹`, with sign `1`.
* Gauge invariance on every compact Hausdorff three-manifold without boundary with a smooth
  frame, for the spin-c structure of every nowhere vanishing field with smooth direction: the
  pointwise operator of `(z ψ, A + 2 i θ)` on the jet of `(z φ, b, f)` is `z` times the
  operator of `(ψ, A)` on the jet of `(φ, b, f)`; if a smooth function of modulus one carries a
  configuration of class `L²_1` to another one, the operators along the two paths are
  conjugate under multiplication by its inverse, so the eigenvectors correspond, the two
  configurations have the same sign, and one is non-degenerate for a perturbation exactly when
  the other is.
* Monopoles of a closed manifold: on the flat three-torus with the perturbation
  `(t² / 4) • θ⁰ ∧ θ¹`, `0 < |t| ≤ 1`, the constant configuration with spinor `t` is a monopole,
  every monopole is gauge equivalent to it, and so every monopole is non-degenerate for this
  perturbation and, for `t = 1`, has sign `1`.
* On a compact manifold, for a smooth field without zeros: if the path of operators has the
  spectral flow `n`, the sign is `(-1) ^ n`; the trivial configuration of the flat three-torus
  has sign `1`.
* Lemma (II, 5.2)(i) of the source, as far as it goes without the homotopy invariance of the
  spectral flow: on every compact Hausdorff three-manifold the operator of a configuration with
  vanishing spinor is complex linear on spinors, and a spectral flow of a path of operators
  `T_(0, A t)` along reducible configurations is even, whatever the gauge fields `A t`; so if
  the flows of the three paths of the source's formula (II, 23) add up as that formula says,
  the sign of `(ψ, A)` is `(-1)` to the flow of the path from `(0, A₀)` to `(ψ, A)`.
* A configuration of sign `-1` on a closed manifold: on the half-turn manifold
  `Manifold.HalfTurn`, the quotient of the flat three-torus by a fixed point free half turn, with
  the spin-c structure of the second field of the twisted frame, the operators of the constant
  configurations with spinor `t / 4`, `0 ≤ t ≤ 1`, and gauge field `A₀ + 8 i θ¹` have their
  eigenvectors for `|μ| ≤ 1/2` among the constant triples; the kernel at `t = 0` has dimension
  two, one eigenvalue becomes negative and one stays non-negative, so the path has spectral
  flow `-1` and the configuration with spinor `1 / 4` has sign `-1`.
* Formula (II, 23) and Lemma (II, 5.2)(i) of the source in an example: on the flat
  three-torus, for each of the connections `A₀ + i c θ²`, `0 < c ≤ 1`, in the place of the
  base gauge field, the operators of the constant configurations with a real spinor and such a
  gauge field have their eigenvectors for `|μ| ≤ 2` among the constant triples; the path of
  reducible configurations from `(0, A₀)` to `(0, A₀ + i c θ²)` has spectral flow `-2`, the
  affine path from `(0, A₀ + i c θ²)` to the constant configuration `(1, A₀)` has spectral
  flow `-2`, the path of the definition from `(0, A₀)` has `-4 = (-2) + (-2)`, and the sign of
  `(1, A₀)` is `(-1)` to the power of the flow of the affine path from the other connection.
* The source's definition of non-degeneracy through the Hessian: with the operator written as
  `T (x, f) = (F x + G f, G^* x)`, a non-degenerate configuration at which the image of `F` is
  orthogonal to the image of `G` has a bijective Hessian, the restriction of `F` from the kernel
  of `G^*` in `L²_1` to the kernel of `G^*` in `L²`, on every manifold with a frame; on the flat
  three-torus the orthogonality holds at the constant configurations with a real spinor and the
  base gauge field, and such a configuration with spinor `t` is non-degenerate for the
  perturbation `(t² / 4) • θ⁰ ∧ θ¹` exactly when its Hessian is bijective.
* Non-degeneracy is that of the source: on every Hausdorff manifold with a frame the non-degenerate
  configurations are those of `FurtherNotions.IsNondegenerateMonopole`, the irreducible monopoles with
  an invertible Hessian (Definition (II, 4.2) and Lemma (II, 4.4) of the source).
* Independence of the orthonormal frame, on every compact Hausdorff three-manifold without
  boundary: for two smooth frames which differ by a map `A` into the rotation group `SO(3)`,
  frames orthonormal for one metric and defining one orientation, and for the spin-c structure
  of a smooth field without zeros, the pointwise operator of the rotated configuration
  `(rotQ A ψ, A (a - β))` on the rotated jet of `(rotQ A φ, A b, f)` is the rotation of the
  operator of `(ψ, a)` on the jet of `(φ, b, f)`
  (`Canon.Lemmas.SeibergWitten.FrameRotation.LinearizationSymbol`); the rotation carries `L²_1`
  onto `L²_1` and the square integrable classes onto themselves, so the eigenvectors along the
  two paths correspond, the two configurations have the same sign, and one is non-degenerate
  exactly when the other is.
-/

namespace SeibergWitten

open scoped Manifold ContDiff ComplexConjugate
open Set Quaternion Manifold MeasureTheory Filter

section Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The scalar product of the source on triples is the Euclidean one, for every direction. -/
theorem tripleInner_eq_tripleDot (n : Fin 3 → ℝ) (v w : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    tripleInner n v w = tripleDot v w := by
  simp [tripleInner, tripleDot, spinorInner, dotProduct, Fin.sum_univ_three]
  ring

/-- The principal symbol of the pointwise operator along the `i`-th frame field, on every
manifold: the principal part `SeibergWitten.torusPrincipal` for the `i`-th basis vector. -/
theorem linearizationSymbol_single (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (x : M) (ψ : ℍ[ℝ]) (a : Fin 3 → ℝ) (i : Fin 3)
    (v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    linearizationSymbol he u x ψ a (0, Pi.single i v) = torusPrincipal (Pi.single i 1) v := by
  have h := linearizationSymbol_symbol he u x ψ a (Pi.single i 1) v.1 v.2.1 v.2.2
  have h2 : (fun j : Fin 3 => (Pi.single i (1 : ℝ) : Fin 3 → ℝ) j • ((v.1, v.2.1, v.2.2) :
      ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) = Pi.single i v := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp
    · simp [Pi.single_eq_of_ne hj]
  rw [h2] at h
  rw [h]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [torusPrincipal, clifford]
  · funext k
    fin_cases i <;> fin_cases k <;>
      simp [torusPrincipal, crossProduct, Pi.single_apply]
  · simp [torusPrincipal, dotProduct]

end Pointwise

section Count

/-- A family of linear operators defined on the whole of a real vector space, as a family of
partially defined operators.  On such families, with known eigenvalues, the count of
eigenvalues passing through zero on which `SeibergWitten.monopoleSign` rests is tested. -/
def monopoleSign.family {V : Type*} [AddCommGroup V] [Module ℝ V] (D : ℝ → Module.End ℝ V)
    (t : ℝ) : V →ₗ.[ℝ] V :=
  (D t).toPMap ⊤

/-- One eigenvalue moving continuously: the spectral flow over `[α, β]` of the operators
`x ↦ c t • x` on the real line is `1` if `c` passes from negative to non-negative, `-1` if it
passes from non-negative to negative, and `0` otherwise, and it is no other integer. -/
theorem monopoleSign.family_smul_one_iff {c : ℝ → ℝ} {α β : ℝ} (hαβ : α ≤ β)
    (hc : ContinuousOn c (Set.Icc α β)) (n : ℤ) :
    SpectralFlow.IsSpectralFlow (monopoleSign.family fun t => c t • (1 : Module.End ℝ ℝ)) α β n ↔
      n = (if 0 ≤ c β then 1 else 0) - (if 0 ≤ c α then 1 else 0) :=
  SpectralFlow.isSpectralFlow_smul_one_iff hαβ hc n

/-- An eigenvalue rising through zero gives spectral flow one, and one falling through zero
gives spectral flow minus one. -/
theorem monopoleSign.family_rising_falling (n : ℤ) :
    (SpectralFlow.IsSpectralFlow
        (monopoleSign.family fun t => (t - 1 / 2) • (1 : Module.End ℝ ℝ)) 0 1 n ↔ n = 1) ∧
      (SpectralFlow.IsSpectralFlow
        (monopoleSign.family fun t => (1 / 2 - t) • (1 : Module.End ℝ ℝ)) 0 1 n ↔ n = -1) :=
  ⟨SpectralFlow.isSpectralFlow_rising n, SpectralFlow.isSpectralFlow_falling n⟩

/-- An eigenvalue that rises above zero and falls below it again gives spectral flow zero. -/
theorem monopoleSign.family_arch (n : ℤ) :
    SpectralFlow.IsSpectralFlow
      (monopoleSign.family fun t => (1 / 4 - (t - 1) ^ 2) • (1 : Module.End ℝ ℝ)) 0 2 n ↔
        n = 0 :=
  SpectralFlow.isSpectralFlow_arch_iff n

/-- An eigenvalue zero at the start counts as non-negative: an eigenvalue that starts at zero
and becomes positive gives spectral flow zero, one that becomes negative gives minus one. -/
theorem monopoleSign.family_from_zero (n : ℤ) :
    (SpectralFlow.IsSpectralFlow
        (monopoleSign.family fun t => t • (1 : Module.End ℝ ℝ)) 0 1 n ↔ n = 0) ∧
      (SpectralFlow.IsSpectralFlow
        (monopoleSign.family fun t => (-t) • (1 : Module.End ℝ ℝ)) 0 1 n ↔ n = -1) :=
  ⟨SpectralFlow.isSpectralFlow_from_zero_up n, SpectralFlow.isSpectralFlow_from_zero_down n⟩

/-- An eigenvalue zero at the end counts as non-negative: an eigenvalue that starts negative and
ends at zero gives spectral flow one, one that starts positive and ends at zero gives zero. -/
theorem monopoleSign.family_to_zero (n : ℤ) :
    (SpectralFlow.IsSpectralFlow
        (monopoleSign.family fun t => (t - 1) • (1 : Module.End ℝ ℝ)) 0 1 n ↔ n = 1) ∧
      (SpectralFlow.IsSpectralFlow
        (monopoleSign.family fun t => (1 - t) • (1 : Module.End ℝ ℝ)) 0 1 n ↔ n = 0) :=
  ⟨SpectralFlow.isSpectralFlow_up_to_zero n, SpectralFlow.isSpectralFlow_down_to_zero n⟩

/-- A family whose eigenvalue jumps from zero to one has no spectral flow. -/
theorem monopoleSign.not_family_jump (n : ℤ) :
    ¬ SpectralFlow.IsSpectralFlow
      (monopoleSign.family fun t => (if t < 1 / 2 then (0 : ℝ) else 1) • (1 : Module.End ℝ ℝ))
      0 1 n :=
  SpectralFlow.not_isSpectralFlow_jump n

/-- A continuous path of symmetric operators on a finite-dimensional inner product space has
exactly one spectral flow: the number of non-negative eigenvalues of the last operator minus
that of the first, each counted with multiplicity. -/
theorem monopoleSign.family_iff_of_isSymmetric {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {D : ℝ → W →ₗ[ℝ] W} {α β : ℝ} (hαβ : α ≤ β)
    (hsymm : ∀ t ∈ Set.Icc α β, (D t).IsSymmetric)
    (hcont : ∀ v, ContinuousOn (fun t => D t v) (Set.Icc α β)) (n : ℤ) :
    SpectralFlow.IsSpectralFlow (monopoleSign.family D) α β n ↔
      n = (SpectralFlow.eigenCount ((D β).toPMap ⊤) (Set.Ici 0) : ℤ) -
        SpectralFlow.eigenCount ((D α).toPMap ⊤) (Set.Ici 0) :=
  SpectralFlow.isSpectralFlow_iff_of_isSymmetric hαβ hsymm hcont n

/-- The path of symmetric matrices `!![t, 1 - t²; 1 - t², -2]`, whose eigenvectors turn with
`t`, runs from a matrix with eigenvalues `-1, -2` to one with eigenvalues `1, -2`: its spectral
flow over `[-1, 1]` is one. -/
theorem monopoleSign.family_turning (n : ℤ) :
    SpectralFlow.IsSpectralFlow (monopoleSign.family fun t : ℝ =>
      Matrix.toEuclideanLin (!![t, 1 - t ^ 2; 1 - t ^ 2, -2] : Matrix (Fin 2) (Fin 2) ℝ))
      (-1) 1 n ↔ n = 1 :=
  SpectralFlow.isSpectralFlow_turning_iff n

/-- Infinitely many eigenvalues: the operators with eigenvalues `i + t`, `i ∈ ℤ`, on finitely
supported sequences have spectral flow one over `[0, 1]`, where the eigenvalue `-1 + t` arrives
at zero. -/
theorem monopoleSign.family_shift (n : ℤ) :
    SpectralFlow.IsSpectralFlow (monopoleSign.family SpectralFlow.shiftFamily) 0 1 n ↔ n = 1 :=
  SpectralFlow.isSpectralFlow_shiftFamily_iff n

/-- Spectral flows over adjacent intervals add up, the spectral flow of a constant path is zero,
and running a path backwards changes the sign of the spectral flow. -/
theorem monopoleSign.family_trans_const_reverse {V : Type*} [AddCommGroup V] [Module ℝ V]
    {D : ℝ → Module.End ℝ V} {T : Module.End ℝ V} {α β γ : ℝ} {n m : ℤ} :
    (SpectralFlow.IsSpectralFlow (monopoleSign.family D) α β n →
        SpectralFlow.IsSpectralFlow (monopoleSign.family D) β γ m →
        SpectralFlow.IsSpectralFlow (monopoleSign.family D) α γ (n + m)) ∧
      (SpectralFlow.IsSpectralFlow (monopoleSign.family fun _ => T) α β n → n = 0) ∧
      (SpectralFlow.IsSpectralFlow (monopoleSign.family D) α β n →
        SpectralFlow.IsSpectralFlow (monopoleSign.family fun t => D (-t)) (-β) (-α) (-n)) :=
  ⟨fun h₁ h₂ => h₁.trans h₂, fun h => SpectralFlow.IsSpectralFlow.eq_zero_of_const h,
    fun h => h.reverse⟩

/-- **A sign `-1`.**  The orientation transport of a path along which one eigenvalue rises
through zero is `-1`: such a path has no even spectral flow, which is the condition under which
`SeibergWitten.monopoleSign` is `-1`; a path whose eigenvalue stays positive has the even
spectral flow `0`. -/
theorem monopoleSign.family_rising_not_even :
    (¬ ∃ n : ℤ, SpectralFlow.IsSpectralFlow
        (monopoleSign.family fun t => (t - 1 / 2) • (1 : Module.End ℝ ℝ)) 0 1 n ∧ Even n) ∧
      ∃ n : ℤ, SpectralFlow.IsSpectralFlow
        (monopoleSign.family fun t => (t + 1) • (1 : Module.End ℝ ℝ)) 0 1 n ∧ Even n := by
  refine ⟨?_, 0, ?_, Even.zero⟩
  · rintro ⟨n, hn, hev⟩
    rw [(monopoleSign.family_rising_falling n).1] at hn
    rw [hn] at hev
    exact Int.not_even_one hev
  · rw [monopoleSign.family_smul_one_iff (c := fun t => t + 1) zero_le_one (by fun_prop)]
    norm_num

end Count

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The operator applies the pointwise expression to any representative of the jet: if the
element `J` of `L²_1` is the class of `F`, its image is the class of
`x ↦ T_(ψ x, a x) (F x)`. -/
theorem linearization_eq_of_ae_eq (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (ψ : M → ℍ[ℝ]) (a : M → Fin 3 → ℝ)
    (J : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he))
    {F : M → (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)}
    (hJ : ∀ᵐ x ∂frameVolume e, J.1 x = F x) :
    linearization he u ψ a J =
      ((fun x => linearizationSymbol he u x (ψ x) (a x) (F x) :
        M → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) : (ae (frameVolume e)).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) := by
  apply Germ.coe_eq.mpr
  filter_upwards [hJ] with x hx
  rw [Submodule.subtype_apply, hx]
  rfl

/-- The operator only depends on the classes of the spinor and of the one-form of the
configuration modulo equality almost everywhere. -/
theorem linearization_congr_ae (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) {ψ ψ' : M → ℍ[ℝ]} {a a' : M → Fin 3 → ℝ}
    (hψ : ψ =ᵐ[frameVolume e] ψ') (ha : a =ᵐ[frameVolume e] a') :
    linearization he u ψ a = linearization he u ψ' a' := by
  apply LinearMap.ext
  intro J
  apply Germ.coe_eq.mpr
  filter_upwards [hψ, ha] with x hx hx'
  show linearizationAt he u x (ψ x) (a x) _ = linearizationAt he u x (ψ' x) (a' x) _
  rw [hx, hx']

/-- The inclusion of `L²_1` into classes of functions is the class of the function of a jet. -/
theorem sobolevInclusion_eq_of_ae_eq (he : IsLocalFrameOn I E ∞ e univ)
    (J : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he))
    {F : M → (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)}
    (hJ : ∀ᵐ x ∂frameVolume e, J.1 x = F x) :
    sobolevInclusion he (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) J =
      ((fun x => (F x).1 : M → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
        (ae (frameVolume e)).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) := by
  apply Germ.coe_eq.mpr
  filter_upwards [hJ] with x hx
  rw [Submodule.subtype_apply, hx]
  rfl

/-- On a Hausdorff, sigma-compact manifold the class of the function determines the element of
`L²_1`: weak derivatives are unique. -/
theorem sobolevInclusion_injective [T2Space M] [SigmaCompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) :
    Function.Injective (sobolevInclusion he (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro J hJ
  refine frameSobolevJets_eq_zero_of_fst_ae_eq_zero he J ?_
  have h := Germ.coe_eq.mp (hJ.trans (Germ.coe_zero).symm)
  filter_upwards [h] with x hx
  exact hx

/-- On a Hausdorff, sigma-compact manifold the operator in the space of classes has the classes
of the elements of `L²_1` in its domain and acts on them as `T_(ψ,A)`: the set of pairs defining
it is the graph of an operator. -/
theorem linearizationOperator_apply [T2Space M] [SigmaCompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x) (ψ : M → ℍ[ℝ])
    (a : M → Fin 3 → ℝ) (J : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he)) :
    ∃ h : sobolevInclusion he (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) J ∈
        (linearizationOperator he u ψ a).domain,
      linearizationOperator he u ψ a ⟨sobolevInclusion he (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) J, h⟩ =
        linearization he u ψ a J := by
  have hg : ∀ p ∈ LinearMap.range ((sobolevInclusion he (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)).prod
      (linearization he u ψ a)), p.1 = 0 → p.2 = 0 := by
    rintro p ⟨J', rfl⟩ h0
    have hJ' : J' = 0 := sobolevInclusion_injective he (h0.trans (map_zero _).symm)
    rw [hJ']
    exact map_zero _
  have hmem : (sobolevInclusion he (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) J, linearization he u ψ a J) ∈
      (linearizationOperator he u ψ a).graph := by
    unfold linearizationOperator
    rw [Submodule.toLinearPMap_graph_eq _ hg]
    exact ⟨J, rfl⟩
  obtain ⟨⟨y, hy⟩, hy1, hy2⟩ := (LinearPMap.mem_graph_iff _).mp hmem
  have hy1' : y = sobolevInclusion he (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) J := hy1
  subst hy1'
  exact ⟨hy, hy2⟩

/-- The domain of the operator in the space of classes consists of the classes of the elements
of `L²_1`. -/
theorem mem_domain_linearizationOperator (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (ψ : M → ℍ[ℝ]) (a : M → Fin 3 → ℝ)
    (g : (ae (frameVolume e)).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) :
    g ∈ (linearizationOperator he u ψ a).domain ↔
      ∃ J, sobolevInclusion he (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) J = g := by
  unfold linearizationOperator
  rw [Submodule.toLinearPMap_domain, Submodule.mem_map]
  constructor
  · rintro ⟨p, ⟨J, rfl⟩, rfl⟩
    exact ⟨J, rfl⟩
  · rintro ⟨J, rfl⟩
    exact ⟨_, ⟨J, rfl⟩, rfl⟩

/-- On a Hausdorff, sigma-compact manifold the eigenvectors for `μ` of the operator in the space
of classes are the classes of the elements `J` of `L²_1` with `T_(ψ,A) J = μ J`. -/
theorem mem_eigenspace_linearizationOperator [T2Space M] [SigmaCompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x) (ψ : M → ℍ[ℝ])
    (a : M → Fin 3 → ℝ) (μ : ℝ) (g : (ae (frameVolume e)).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) :
    g ∈ SpectralFlow.eigenspace (linearizationOperator he u ψ a) μ ↔
      ∃ J, sobolevInclusion he (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) J = g ∧
        linearization he u ψ a J = μ • sobolevInclusion he (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) J := by
  rw [SpectralFlow.mem_eigenspace]
  constructor
  · rintro ⟨hx, h⟩
    obtain ⟨J, rfl⟩ := (mem_domain_linearizationOperator he u ψ a g).mp hx
    obtain ⟨h', happ⟩ := linearizationOperator_apply he u ψ a J
    exact ⟨J, rfl, happ.symm.trans h⟩
  · rintro ⟨J, rfl, h⟩
    obtain ⟨h', happ⟩ := linearizationOperator_apply he u ψ a J
    exact ⟨h', happ.trans h⟩

/-- The square integrable classes are the classes of the square integrable functions. -/
theorem mem_squareIntegrableGerms_iff {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (γ : (ae μ).Germ V) :
    γ ∈ squareIntegrableGerms μ V ↔
      ∃ g : X → V, MemLp g 2 μ ∧ γ = ((g : X → V) : (ae μ).Germ V) := by
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨f, Lp.memLp f, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    refine ⟨hg.toLp g, ?_⟩
    apply Germ.coe_eq.mpr
    filter_upwards [hg.coeFn_toLp] with x hx
    rw [hx]
    rfl

/-- A configuration is non-degenerate for the perturbation `i η` exactly when it is a monopole
for `i η`, it is irreducible, its operator maps `L²_1` into the square integrable classes and
every square integrable class has exactly one preimage. -/
theorem isNondegenerate_iff (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (c : Configuration he) :
    IsNondegenerate he u η c ↔ IsMonopole he u η c ∧ IsIrreducible he u c ∧
      (∀ J, linearization he u (fun x => (c.1 x).1.1) (fun x => (c.1 x).1.2) J ∈
          squareIntegrableGerms (frameVolume e) (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) ∧
        ∀ g ∈ squareIntegrableGerms (frameVolume e) (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ),
          ∃! J, linearization he u (fun x => (c.1 x).1.1) (fun x => (c.1 x).1.2) J = g := by
  constructor
  · rintro ⟨hm, hirr, hinj, hrange⟩
    refine ⟨hm, hirr, fun J => hrange ▸ LinearMap.mem_range_self _ J, fun g hg => ?_⟩
    rw [← hrange] at hg
    obtain ⟨J, rfl⟩ := hg
    exact ⟨J, rfl, fun J' hJ' => hinj hJ'⟩
  · rintro ⟨hm, hirr, hmem, huniq⟩
    refine ⟨hm, hirr, fun J J' hJJ' => ?_, le_antisymm ?_ ?_⟩
    · obtain ⟨J₀, -, h₀⟩ := huniq _ (hmem J')
      exact (h₀ J hJJ').trans (h₀ J' rfl).symm
    · rintro g ⟨J, rfl⟩
      exact hmem J
    · intro g hg
      obtain ⟨J, hJ, -⟩ := huniq g hg
      exact ⟨J, hJ⟩

/-- **The unperturbed case, Definition (II, 4.2) of the source.**  For `η = 0` a configuration
`(ψ, A)` is non-degenerate exactly when it solves the Seiberg-Witten equations `D_A ψ = 0` and
`∗F_A = (1/2) q(ψ)` almost everywhere, it is irreducible, and the operator `T_(ψ,A)` is a
bijection from `L²_1` onto the square integrable classes. -/
theorem isNondegenerate_zero_iff (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (c : Configuration he) :
    IsNondegenerate he u 0 c ↔
      (∀ᵐ x ∂frameVolume e,
        dirac he u x (c.1 x).1.2 (c.1 x).1.1 (fun i => ((c.1 x).2 i).1) = 0 ∧
        ∀ k, curvature he u x (c.1 x).1.2 (fun i => ((c.1 x).2 i).2) (k + 1) (k + 2) =
          (1 / 2) * (quadratic (direction he u x) (c.1 x).1.1 (Pi.single k 1)).im) ∧
      IsIrreducible he u c ∧
      (∀ J, linearization he u (fun x => (c.1 x).1.1) (fun x => (c.1 x).1.2) J ∈
          squareIntegrableGerms (frameVolume e) (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) ∧
        ∀ g ∈ squareIntegrableGerms (frameVolume e) (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ),
          ∃! J, linearization he u (fun x => (c.1 x).1.1) (fun x => (c.1 x).1.2) J = g := by
  rw [isNondegenerate_iff, isMonopole_iff]
  refine and_congr (Filter.eventually_congr (Filter.Eventually.of_forall fun x => ?_)) Iff.rfl
  refine and_congr Iff.rfl (forall_congr' fun k => ?_)
  have h0 : (0 : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) x
      ![e (k + 1) x, e (k + 2) x] = 0 := rfl
  rw [h0, add_zero]

/-- **Non-degeneracy is that of the source.**  On a Hausdorff manifold a configuration is
non-degenerate exactly when it is an irreducible monopole whose Hessian, from the kernel of `G^*` in
`L²_1` to the kernel of `G^*` in `L²`, is invertible: Lemma (II, 4.4) of the source. -/
theorem isNondegenerate_iff_isNondegenerateMonopole [T2Space M] (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
    (c : Configuration he) :
    IsNondegenerate he u η c ↔ FurtherNotions.IsNondegenerateMonopole he u η c :=
  FurtherNotions.isNondegenerate_iff_isNondegenerateMonopole he η c

/-- **The perturbation enters through the equations only.**  Two perturbations whose Hodge
stars have the same components almost everywhere have the same non-degenerate monopoles: the
operator `T_(ψ,A)`, which is the Hessian of the perturbed functional as well, does not involve
the perturbation. -/
theorem isNondegenerate_congr (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) {η η' : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (c : Configuration he)
    (h : ∀ᵐ x ∂frameVolume e, ∀ k,
      η x ![e (k + 1) x, e (k + 2) x] = η' x ![e (k + 1) x, e (k + 2) x]) :
    IsNondegenerate he u η c ↔ IsNondegenerate he u η' c :=
  and_congr (isMonopole_congr he u c h) Iff.rfl

/-- A configuration is non-degenerate for at most one perturbation, up to the components of
the Hodge star almost everywhere: the perturbation is read off from the second equation. -/
theorem IsNondegenerate.perturbation_unique {he : IsLocalFrameOn I E ∞ e univ}
    {u : (x : M) → TangentSpace I x} {η η' : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    {c : Configuration he} (h : IsNondegenerate he u η c) (h' : IsNondegenerate he u η' c) :
    ∀ᵐ x ∂frameVolume e, ∀ k,
      η x ![e (k + 1) x, e (k + 2) x] = η' x ![e (k + 1) x, e (k + 2) x] :=
  h.1.perturbation_unique h'.1

/-- The manifold of a non-degenerate configuration is compact: non-degeneracy is a notion of
closed manifolds, as in the source. -/
theorem IsNondegenerate.compactSpace {he : IsLocalFrameOn I E ∞ e univ}
    {u : (x : M) → TangentSpace I x} {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    {c : Configuration he} (hc : IsNondegenerate he u η c) : CompactSpace M :=
  hc.2.1.1

/-- On a manifold that is not compact, such as flat space, no configuration is
non-degenerate. -/
theorem not_isNondegenerate_of_noncompactSpace [NoncompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (c : Configuration he) :
    ¬ IsNondegenerate he u η c :=
  fun hc => not_compactSpace_iff.mpr inferInstance hc.2.1.1

/-- The vector field of a non-degenerate configuration is smooth: non-degeneracy is a notion of
spin-c structures, which are given by smooth nowhere vanishing vector fields. -/
theorem IsNondegenerate.contMDiff {he : IsLocalFrameOn I E ∞ e univ}
    {u : (x : M) → TangentSpace I x} {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    {c : Configuration he} (hc : IsNondegenerate he u η c) :
    ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) :=
  hc.2.1.2.1.1

/-- The vector field of a non-degenerate configuration has no zero. -/
theorem IsNondegenerate.ne_zero {he : IsLocalFrameOn I E ∞ e univ}
    {u : (x : M) → TangentSpace I x} {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    {c : Configuration he} (hc : IsNondegenerate he u η c) (x : M) : u x ≠ 0 :=
  hc.2.1.2.1.2 x

/-- For a vector field with a zero, which gives no spin-c structure, no configuration is
non-degenerate. -/
theorem not_isNondegenerate_of_eq_zero (he : IsLocalFrameOn I E ∞ e univ)
    {u : (x : M) → TangentSpace I x} {x : M} (hx : u x = 0)
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (c : Configuration he) :
    ¬ IsNondegenerate he u η c :=
  fun hc => hc.2.1.2.1.2 x hx

/-- The path of operators of a configuration `(ψ, A)` ends at the operator `T_(ψ,A)` of the
configuration. -/
theorem linearizationPath_one (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (c : Configuration he) :
    linearizationPath he u c 1 =
      linearizationOperator he u (fun x => (c.1 x).1.1) (fun x => (c.1 x).1.2) := by
  unfold linearizationPath
  simp only [one_smul]

/-- The path of operators of a configuration `(ψ, A)` starts at the operator `T_(0,A)` of the
reducible configuration with the same gauge field. -/
theorem linearizationPath_zero (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (c : Configuration he) :
    linearizationPath he u c 0 =
      linearizationOperator he u (fun _ => 0) (fun x => (c.1 x).1.2) := by
  unfold linearizationPath
  simp only [zero_smul]

/-- The sign of a configuration is `1` or `-1`. -/
theorem monopoleSign_eq_one_or_neg_one (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (c : Configuration he) :
    monopoleSign he u c = 1 ∨ monopoleSign he u c = -1 := by
  unfold monopoleSign
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The sign is `1` exactly when the manifold is compact, the vector field of the spin-c
structure is smooth and has no zero, and the path of operators `T_(tψ,A)`, `0 ≤ t ≤ 1`, has an
even spectral flow. -/
theorem monopoleSign_eq_one_iff (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (c : Configuration he) :
    monopoleSign he u c = 1 ↔
      CompactSpace M ∧
        (ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0) ∧
        ∃ n : ℤ, SpectralFlow.IsSpectralFlow (linearizationPath he u c) 0 1 n ∧ Even n := by
  unfold monopoleSign
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨fun h1 => absurd h1 (by norm_num), fun h1 => absurd h1 h⟩

/-- On a manifold that is not compact, such as flat space, which is outside the source's
setting, every configuration has the sign `-1`. -/
theorem monopoleSign_eq_neg_one_of_noncompactSpace [NoncompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (c : Configuration he) : monopoleSign he u c = -1 :=
  (monopoleSign_eq_one_or_neg_one he u c).resolve_left fun h =>
    not_compactSpace_iff.mpr inferInstance ((monopoleSign_eq_one_iff he u c).mp h).1

/-- For a vector field which is not smooth, which gives no spin-c structure, every
configuration has the sign `-1`. -/
theorem monopoleSign_eq_neg_one_of_not_contMDiff (he : IsLocalFrameOn I E ∞ e univ)
    {u : (x : M) → TangentSpace I x}
    (hu : ¬ ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (c : Configuration he) : monopoleSign he u c = -1 :=
  (monopoleSign_eq_one_or_neg_one he u c).resolve_left fun h =>
    hu ((monopoleSign_eq_one_iff he u c).mp h).2.1.1

/-- For a vector field with a zero, which gives no spin-c structure, every configuration has
the sign `-1`. -/
theorem monopoleSign_eq_neg_one_of_eq_zero (he : IsLocalFrameOn I E ∞ e univ)
    {u : (x : M) → TangentSpace I x} {x : M} (hx : u x = 0) (c : Configuration he) :
    monopoleSign he u c = -1 :=
  (monopoleSign_eq_one_or_neg_one he u c).resolve_left fun h =>
    ((monopoleSign_eq_one_iff he u c).mp h).2.1.2 x hx

/-- On a compact manifold, for a smooth vector field without zeros, the sign is `-1` exactly
when the path of operators `T_(tψ,A)`, `0 ≤ t ≤ 1`, has no even spectral flow. -/
theorem monopoleSign_eq_neg_one_iff [CompactSpace M] (he : IsLocalFrameOn I E ∞ e univ)
    {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (c : Configuration he) :
    monopoleSign he u c = -1 ↔
      ¬ ∃ n : ℤ, SpectralFlow.IsSpectralFlow (linearizationPath he u c) 0 1 n ∧ Even n := by
  have h1 := monopoleSign_eq_one_iff he u c
  rw [and_iff_right ‹CompactSpace M›, and_iff_right hu] at h1
  rw [← h1]
  rcases monopoleSign_eq_one_or_neg_one he u c with h | h <;> rw [h] <;> norm_num

/-- **The sign is `(-1)` to the power of the spectral flow.**  On a compact manifold, for a
smooth vector field without zeros: if the path of operators `T_(tψ,A)`, `0 ≤ t ≤ 1`, has the
spectral flow `n`, the sign of the configuration is `(-1) ^ n`, that is `1` for even `n` and
`-1` for odd `n`. -/
theorem monopoleSign_eq_neg_one_pow [CompactSpace M] (he : IsLocalFrameOn I E ∞ e univ)
    {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (c : Configuration he) {n : ℤ}
    (hn : SpectralFlow.IsSpectralFlow (linearizationPath he u c) 0 1 n) :
    monopoleSign he u c = (-1) ^ n.natAbs := by
  by_cases hev : Even n
  · rw [(monopoleSign_eq_one_iff he u c).mpr ⟨‹CompactSpace M›, hu, n, hn, hev⟩,
      (Int.natAbs_even.mpr hev).neg_one_pow]
  · have hodd : Odd n.natAbs := Int.natAbs_odd.mpr (Int.not_even_iff_odd.mp hev)
    rw [hodd.neg_one_pow, monopoleSign_eq_neg_one_iff he hu]
    rintro ⟨m, hm, hme⟩
    exact hev (hm.unique hn ▸ hme)

/-- **The sign is the orientation transport of the source.**  On a closed three-manifold, for a
smooth vector field without zeros, the sign is the orientation transport along the path of operators
`T_(tψ,A)`, `0 ≤ t ≤ 1`, between `L²_1` and `L²`, which is defined with their determinant lines. -/
theorem eq_monopoleSign_iff_isMonopoleSign [T2Space M] [CompactSpace M]
    (hE : Module.finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ)
    {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (c : Configuration he) (ε : ℤ) :
    ε = monopoleSign he u c ↔ FurtherNotions.IsMonopoleSign he u c ε :=
  (FurtherNotions.isMonopoleSign_iff hE he hu c).symm

/-- The sign of a reducible configuration `(0, A)`: the path of operators is constant, so every
spectral flow is zero, and the sign is `1` exactly when the operator `T_(0,A)` has a gap level:
some `a > 0` such that neither `a` nor `-a` is an eigenvalue and the eigenvectors for
eigenvalues in `[-a, a]` span a space of finite dimension.  This is the value `1` of the source
at reducible configurations, under the discreteness of the spectrum which holds on closed
manifolds. -/
theorem monopoleSign_eq_one_iff_of_reducible [CompactSpace M] (he : IsLocalFrameOn I E ∞ e univ)
    {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (c : Configuration he) (hc : ∀ᵐ x ∂frameVolume e, (c.1 x).1.1 = 0) :
    monopoleSign he u c = 1 ↔ ∃ a : ℝ, 0 < a ∧
      SpectralFlow.eigenspace
        (linearizationOperator he u (fun _ => 0) (fun x => (c.1 x).1.2)) a = ⊥ ∧
      SpectralFlow.eigenspace
        (linearizationOperator he u (fun _ => 0) (fun x => (c.1 x).1.2)) (-a) = ⊥ ∧
      FiniteDimensional ℝ (SpectralFlow.spectralSubspace
        (linearizationOperator he u (fun _ => 0) (fun x => (c.1 x).1.2)) (Set.Icc (-a) a)) := by
  have hD : ∀ t : ℝ, linearizationPath he u c t =
        linearizationOperator he u (fun _ => 0) (fun x => (c.1 x).1.2) := by
    intro t
    unfold linearizationPath linearizationOperator
    rw [linearization_congr_ae he u (ψ' := fun _ => 0) (a' := fun x => (c.1 x).1.2) ?_
      (ae_eq_refl _)]
    filter_upwards [hc] with x hx
    rw [hx, smul_zero]
  rw [monopoleSign_eq_one_iff, and_iff_right ‹CompactSpace M›, and_iff_right hu]
  constructor
  · rintro ⟨n, hn, -⟩
    obtain ⟨a, ha, h1, h2, h3⟩ := hn.exists_isGapLevel_left zero_lt_one
    rw [hD] at h1 h2 h3
    exact ⟨a, ha, h1, h2, h3⟩
  · rintro ⟨a, ha, h1, h2, h3⟩
    refine ⟨0, ?_, by simp⟩
    have h := SpectralFlow.isSpectralFlow_constant (α := 0) (β := 1) zero_le_one ha h1 h2 h3
    exact h.congr_family fun t _ => (hD t).symm

/-- The element `J` of `L²_1` is the variation `δ = (φ, i b)` of a configuration, with vanishing
function: almost everywhere the value of `J` is `(φ, b, 0)` and its derivative components are
those of `δ`, with vanishing function. -/
def IsVariationJet (he : IsLocalFrameOn I E ∞ e univ)
    (J : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he)) (δ : Configuration he) : Prop :=
  ∀ᵐ x ∂frameVolume e, J.1 x = (((δ.1 x).1.1, (δ.1 x).1.2, 0),
    fun i => (((δ.1 x).2 i).1, ((δ.1 x).2 i).2, 0))

/-- **The operator is the linearisation of the Seiberg-Witten map.**  Let `c = (ψ, A)` and
`δ = (φ, i b)` be configurations of class `L²_1`.  There is an element `J` of `L²_1` given by
`(φ, i b, 0)`, and for every perturbation `η` and every representative `g` of the image of `J`
under the operator of `c`, at almost every point the derivative at `t = 0` of the perturbed
Seiberg-Witten map along the line `c + t δ` is the pair of the first two components of `g`:
the part `F` of `T = (F + G, G^*)` is the differential of the Seiberg-Witten map. -/
theorem exists_isVariationJet_hasDerivAt_seibergWittenAt (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
    (c δ : Configuration he) :
    ∃ J : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he), IsVariationJet he J δ ∧
      ∀ g : M → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ,
        linearization he u (fun x => (c.1 x).1.1) (fun x => (c.1 x).1.2) J =
          ((g : M → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
            (ae (frameVolume e)).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) →
        ∀ᵐ x ∂frameVolume e, HasDerivAt
          (fun t : ℝ => seibergWittenAt he u η x (c.1 x + t • δ.1 x))
          ((g x).1, (g x).2.1) 0 := by
  have hquad : ∀ S A B : ℍ[ℝ] × (Fin 3 → ℝ),
      HasDerivAt (fun t : ℝ => S + t • A + (t ^ 2) • B) A 0 := by
    intro S A B
    have e1 := ((hasDerivAt_id (0 : ℝ)).smul_const A).const_add S
    have e2 := (hasDerivAt_pow 2 (0 : ℝ)).smul_const B
    exact (e1.add e2).congr_deriv (by norm_num)
  have hJ := frameSobolevJetsMap_ae he ((ContinuousLinearMap.id ℝ ℍ[ℝ]).prodMap
    (ContinuousLinearMap.inl ℝ (Fin 3 → ℝ) ℝ)) δ
  refine ⟨frameSobolevJetsMap he ((ContinuousLinearMap.id ℝ ℍ[ℝ]).prodMap
    (ContinuousLinearMap.inl ℝ (Fin 3 → ℝ) ℝ)) δ, ?_, fun g hg => ?_⟩
  · filter_upwards [hJ] with x hx
    rw [hx]
    rfl
  · have h1 := Germ.coe_eq.mp ((linearization_eq_of_ae_eq he u _ _ _ hJ).symm.trans hg)
    filter_upwards [h1] with x hx
    have key : ∀ t : ℝ, seibergWittenAt he u η x (c.1 x + t • δ.1 x) =
        seibergWittenAt he u η x (c.1 x) + t • ((g x).1, (g x).2.1)
          + (t ^ 2) • ((1 / 2 : ℝ) • spinorSMul (direction he u x) Complex.I
              (clifford (δ.1 x).1.2 (δ.1 x).1.1),
            fun k => (1 / 2) * (quadratic (direction he u x) (δ.1 x).1.1 (Pi.single k 1)).im) := by
      intro t
      have h2 := seibergWittenAt_add_smul he u η x (c.1 x).1.1 (δ.1 x).1.1 (c.1 x).1.2
        (δ.1 x).1.2 (fun i => ((c.1 x).2 i).1) (fun i => ((δ.1 x).2 i).1)
        (fun i => ((c.1 x).2 i).2) (fun i => ((δ.1 x).2 i).2) t
      rw [← hx]
      exact h2
    exact (hquad _ _ _).congr_of_eventuallyEq (Eventually.of_forall key)

/-- **The operator on functions is the infinitesimal gauge action**, (I, 10) of the source, on
every manifold with a frame: on an element of `L²_1` with vanishing spinor and one-form, given
by the function `i f` with derivatives `df`, the operator of the configuration `(ψ, A)` is
`i f ↦ (-(i f) ψ, 2 d(i f), 0)`, the part `G` of `T = (F + G, G^*)`. -/
theorem linearization_function (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (ψ : M → ℍ[ℝ]) (a : M → Fin 3 → ℝ)
    (J : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he)) (f : M → ℝ) (df : Fin 3 → M → ℝ)
    (hJ : ∀ᵐ x ∂frameVolume e, J.1 x = ((0, 0, f x), fun i => (0, 0, df i x))) :
    linearization he u ψ a J =
      ((fun x => (-(f x • spinorSMul (direction he u x) Complex.I (ψ x)),
          fun k => 2 * df k x, 0) : M → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
        (ae (frameVolume e)).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) := by
  rw [linearization_eq_of_ae_eq he u ψ a J hJ]
  congr 1
  funext x
  exact linearizationSymbol_function he u x (ψ x) (a x) (f x) fun i => df i x

/-- **The constants are in the kernel at a reducible configuration**, on every non-empty compact
Hausdorff manifold with a frame: if the spinor `ψ` vanishes almost everywhere, the operator
`T_(ψ,A)` is not injective on `L²_1`, since it vanishes on the constant function `i`, the
generator of the constant gauge transformations. -/
theorem not_injective_linearization_of_ae_eq_zero [T2Space M] [Nonempty M] [CompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x) {ψ : M → ℍ[ℝ]}
    (a : M → Fin 3 → ℝ) (hc : ∀ᵐ x ∂frameVolume e, ψ x = 0) :
    ¬ Function.Injective (linearization he u ψ a) := by
  intro hinj
  have hne : (ae (frameVolume e)).NeBot := by
    rw [ae_neBot]
    intro h0
    have h1 := frameVolume_pos_of_isOpen he isOpen_univ univ_nonempty
    rw [h0] at h1
    simp at h1
  obtain ⟨J₀, hJ₀mem, hJ₀⟩ := exists_mem_frameSobolevJets_of_contMDiff he
    (f := fun _ : M => ((0, 0, 1) : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) contMDiff_const
  have hJ : ∀ᵐ x ∂frameVolume e,
      (⟨J₀, hJ₀mem⟩ : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he)).1 x =
      ((0, 0, (1 : ℝ)), fun _ : Fin 3 => ((0 : ℍ[ℝ]), (0 : Fin 3 → ℝ), (0 : ℝ))) := by
    filter_upwards [hJ₀] with x hx
    rw [hx]
    refine Prod.ext rfl (funext fun i => ?_)
    exact frameDeriv_const e i _ x
  have h1 : linearization he u ψ a ⟨J₀, hJ₀mem⟩ = 0 := by
    rw [linearization_function he u _ _ _ (fun _ => 1) (fun _ _ => 0) hJ]
    apply Germ.coe_eq.mpr
    filter_upwards [hc] with x hx
    rw [hx]
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · simp [spinorSMul]
    · funext k
      simp
  have h2 : (⟨J₀, hJ₀mem⟩ : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he)) = 0 :=
    hinj (h1.trans (map_zero _).symm)
  rw [h2] at hJ
  have h4 := Lp.coeFn_zero ((ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) 2
    (frameVolume e)
  obtain ⟨x, hx3, hx4⟩ := (hJ.and h4).exists
  rw [Submodule.coe_zero, hx4] at hx3
  have h5 := congrArg (fun q : (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) =>
    q.1.2.2) hx3
  simp at h5

/-- **Reducible configurations are degenerate**, on every non-empty Hausdorff manifold with a
frame: if the spinor of the configuration `c` vanishes almost everywhere, `c` is not
non-degenerate for any perturbation.  On a compact manifold its operator is not injective,
the constants being in the kernel; on a manifold that is not compact no configuration is
non-degenerate. -/
theorem not_isNondegenerate_of_ae_eq_zero [T2Space M] [Nonempty M]
    (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (c : Configuration he)
    (hc : ∀ᵐ x ∂frameVolume e, (c.1 x).1.1 = 0) : ¬ IsNondegenerate he u η c := by
  rintro ⟨-, ⟨hcpt, -, -⟩, hinj, -⟩
  exact not_injective_linearization_of_ae_eq_zero he u _ hc hinj

/-- **The operator depends affinely on the configuration**: the operator of
`(ψ + t φ, A + t i b)` is the operator of `(ψ, A)` plus `t` times the difference of the
operators of `(φ, A₀ + i b)` and of `(0, A₀)`.  In particular the path of operators used for
the sign of a configuration is affine in its parameter. -/
theorem linearization_add_smul (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (ψ φ : M → ℍ[ℝ]) (a b : M → Fin 3 → ℝ) (t : ℝ)
    (J : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he)) :
    linearization he u (fun x => ψ x + t • φ x) (fun x => a x + t • b x) J =
      linearization he u ψ a J +
        t • (linearization he u φ b J - linearization he u (fun _ => 0) (fun _ => 0) J) := by
  have hpt : ∀ (x : M) (ψ φ : ℍ[ℝ]) (a b : Fin 3 → ℝ)
      (j : (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)),
      linearizationSymbol he u x (ψ + t • φ) (a + t • b) j =
        linearizationSymbol he u x ψ a j +
          t • (linearizationSymbol he u x φ b j - linearizationSymbol he u x 0 0 j) := by
    intro x ψ φ a b j
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [linearizationSymbol, linearizationSpinor, Prod.fst_add, Prod.smul_fst,
        Prod.fst_sub]
      have hb : dirac he u x b j.1.1 (fun i => (j.2 i).1) =
          dirac he u x 0 j.1.1 (fun i => (j.2 i).1) +
            (1 / 2 : ℝ) • spinorSMul (direction he u x) Complex.I (clifford b j.1.1) := by
        rw [← dirac_add_oneForm, zero_add]
      rw [dirac_add_oneForm, hb]
      generalize dirac he u x a j.1.1 (fun i => (j.2 i).1) = D1
      generalize dirac he u x 0 j.1.1 (fun i => (j.2 i).1) = D2
      generalize direction he u x = n
      ext <;> simp [clifford, spinorSMul, re_imQ, imI_imQ, imJ_imQ, imK_imQ] <;> ring
    · funext k
      simp only [linearizationSymbol, linearizationForm, Prod.snd_add, Prod.smul_snd,
        Prod.fst_add, Prod.smul_fst, Prod.snd_sub, Prod.fst_sub, Pi.add_apply, Pi.smul_apply,
        Pi.sub_apply, smul_eq_mul]
      generalize direction he u x = n
      generalize (Pi.single k 1 : Fin 3 → ℝ) = v
      simp [quadraticPolar_apply, spinorInner, spinorSMul, clifford, re_imQ, imI_imQ,
        imJ_imQ, imK_imQ]
      ring
    · simp only [linearizationSymbol, linearizationFunction, Prod.snd_add, Prod.smul_snd,
        Prod.snd_sub, smul_eq_mul]
      generalize direction he u x = n
      simp [spinorInner, spinorSMul]
      ring
  rw [linearization_eq_of_ae_eq he u _ _ J (F := fun x => J.1 x) (ae_of_all _ fun _ => rfl),
    linearization_eq_of_ae_eq he u ψ a J (F := fun x => J.1 x) (ae_of_all _ fun _ => rfl),
    linearization_eq_of_ae_eq he u φ b J (F := fun x => J.1 x) (ae_of_all _ fun _ => rfl),
    linearization_eq_of_ae_eq he u (fun _ => 0) (fun _ => 0) J (F := fun x => J.1 x)
      (ae_of_all _ fun _ => rfl)]
  rw [← Germ.coe_sub, ← Germ.coe_smul, ← Germ.coe_add]
  congr 1
  funext x
  exact hpt x (ψ x) (φ x) (a x) (b x) (J.1 x)

/-- **The operator of a reducible configuration**, formula (II, 21) of the source, on every
manifold with a frame: for the vanishing spinor the operator `T_(0,A)` is the direct sum of the
Dirac operator `D_A` on spinors and of the operator `(b, f) ↦ (-∗d b + 2 d f, 2 d^* b)` on
one-forms and functions, which does not depend on `A`.  Here `F` is any representative of the
element `J` of `L²_1`, with value `(F x).1 = (φ, b, f)` and derivatives `(F x).2`. -/
theorem linearization_zero_spinor (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (a : M → Fin 3 → ℝ)
    (J : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he))
    {F : M → (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)}
    (hJ : ∀ᵐ x ∂frameVolume e, J.1 x = F x) :
    linearization he u (fun _ => 0) a J =
      ((fun x => (dirac he u x (a x) (F x).1.1 fun i => ((F x).2 i).1,
        fun k => -(((F x).2 (k + 1)).2.1 (k + 2) - ((F x).2 (k + 2)).2.1 (k + 1)
            - ∑ m, structureFunction he (k + 1) (k + 2) m x * (F x).1.2.1 m)
          + 2 * ((F x).2 k).2.2,
        -2 * ∑ i, (((F x).2 i).2.1 i + frameDivergence he i x * (F x).1.2.1 i)) :
        M → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) : (ae (frameVolume e)).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) := by
  rw [linearization_eq_of_ae_eq he u (fun _ => 0) a J hJ]
  congr 1
  funext x
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [linearizationSymbol, linearizationSpinor, clifford, spinorSMul]
  · funext k
    simp [linearizationSymbol, linearizationForm, quadraticPolar_apply, spinorInner, spinorSMul,
      clifford]
  · simp [linearizationSymbol, linearizationFunction, spinorInner, spinorSMul]

/-- The element `J` of `L²_1` is given by the function `F` with its derivatives along the
frame: almost everywhere the value of `J` is `F` and its derivative components are the
derivatives of `F` along the fields of the frame. -/
def IsJetOf (he : IsLocalFrameOn I E ∞ e univ)
    (J : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he)) (F : M → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) : Prop :=
  ∀ᵐ x ∂frameVolume e, J.1 x = (F x, fun i => frameDeriv e i F x)

/-- **Formal self-adjointness**, the second part of Proposition (I, 2.9) of the source, for the
volume of the frame, on every Hausdorff, sigma-compact manifold without boundary with a frame.
Let `u` vanish nowhere.  Then for every configuration `(ψ, A₀ + i a)`, with no regularity
asked, and all smooth triples `F`, `F'`, the second with compact support, the integral of
`⟨T F, F'⟩ - ⟨F, T F'⟩` vanishes.  Here `J` and `J'` are the elements of `L²_1` given by `F` and
`F'` with their derivatives along the frame, and `g`, `g'` are any representatives of the
classes of their images. -/
theorem linearization_formally_selfAdjoint [T2Space M] [SigmaCompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (hu : ∀ y, u y ≠ 0) (ψ : M → ℍ[ℝ]) (a : M → Fin 3 → ℝ)
    {F F' : M → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ} (hF : ContMDiff I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) ∞ F)
    (hF' : ContMDiff I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) ∞ F') (hc : HasCompactSupport F')
    (J J' : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he))
    (hJ : IsJetOf he J F) (hJ' : IsJetOf he J' F')
    {g g' : M → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ}
    (hg : linearization he u ψ a J =
      ((g : M → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
        (ae (frameVolume e)).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)))
    (hg' : linearization he u ψ a J' =
      ((g' : M → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
        (ae (frameVolume e)).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ))) :
    ∫ x, (tripleInner (direction he u x) (g x) (F' x) -
      tripleInner (direction he u x) (F x) (g' x)) ∂frameVolume e = 0 := by
  have h1 : ∀ᵐ x ∂frameVolume e, g x =
      linearizationSymbol he u x (ψ x) (a x) (F x, fun i => frameDeriv e i F x) := by
    have h := Germ.coe_eq.mp ((linearization_eq_of_ae_eq he u ψ a J hJ).symm.trans hg)
    filter_upwards [h] with x hx
    exact hx.symm
  have h2 : ∀ᵐ x ∂frameVolume e, g' x =
      linearizationSymbol he u x (ψ x) (a x) (F' x, fun i => frameDeriv e i F' x) := by
    have h := Germ.coe_eq.mp ((linearization_eq_of_ae_eq he u ψ a J' hJ').symm.trans hg')
    filter_upwards [h] with x hx
    exact hx.symm
  have hB : ∀ i : Fin 3, ∃ B : (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) →L[ℝ] (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) →L[ℝ] ℝ,
      ∀ v w, B v w = tripleDot (torusPrincipal (Pi.single i 1) v) w := fun i =>
    ⟨tripleDotCLM.comp (LinearMap.toContinuousLinearMap (torusPrincipalEnd (Pi.single i 1))),
      fun v w => by
        rw [ContinuousLinearMap.comp_apply, tripleDotCLM_apply]
        rfl⟩
  choose B hBv using hB
  have hX : ∀ i, ContMDiff I 𝓘(ℝ) ∞ fun x => B i (F x) (F' x) := fun i =>
    ((B i).contMDiff.comp hF).clm_apply hF'
  have hXc : ∀ i, HasCompactSupport fun x => B i (F x) (F' x) := fun i =>
    hc.mono fun x hx => by
      intro h0
      apply hx
      show B i (F x) (F' x) = 0
      rw [show F' x = 0 from h0, map_zero]
  have hpt : ∀ᵐ x ∂frameVolume e, tripleInner (direction he u x) (g x) (F' x) -
      tripleInner (direction he u x) (F x) (g' x) =
      ∑ i, (frameDeriv e i (fun y => B i (F y) (F' y)) x +
        frameDivergence he i x * B i (F x) (F' x)) := by
    filter_upwards [h1, h2] with x hx hx'
    have key := linearizationSymbol_formally_selfAdjoint he u hu x (ψ x) (a x)
      (F x, fun i => frameDeriv e i F x) (F' x, fun i => frameDeriv e i F' x)
    rw [hx, hx']
    refine key.trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [frameDeriv_bilin e i (B i) (hF.mdifferentiableAt (by simp))
      (hF'.mdifferentiableAt (by simp))]
    simp only [linearizationSymbol_single, tripleInner_eq_tripleDot, hBv]
    ring
  have hX1 : ∀ i, ContMDiff I 𝓘(ℝ) 1 fun x => B i (F x) (F' x) := fun i =>
    (hX i).of_le (by simp)
  rw [integral_congr_ae hpt, integral_finsetSum _ fun i _ => by
    simpa only [smul_eq_mul] using
      integrable_frameDeriv_add_frameDivergence_smul he i (hX1 i) (hXc i)]
  refine Finset.sum_eq_zero fun i _ => ?_
  simpa only [smul_eq_mul] using
    integral_frameDeriv_add_frameDivergence_smul he i (hX1 i) (hXc i)

/-- **Ellipticity**, the first part of Proposition (I, 2.9) of the source, on every manifold with
a frame: the operator is of first order with injective principal symbol.  Let `w` be a
differentiable function and `F` a differentiable triple, and let `J`, `J'` in `L²_1` be given by
`F` and by `w F` with their derivatives.  Then `T J' - w T J` is the class of a function `g`
which at `x` is the principal symbol at the covector `ξ = dw_x` applied to
`F x = (φ, b, f)`, namely `(c(ξ) φ, -ξ × b + 2 f ξ, -2 ξ · b)`, and `g x` is not zero where
`dw_x` and `F x` are not zero. -/
theorem linearization_elliptic (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (ψ : M → ℍ[ℝ]) (a : M → Fin 3 → ℝ) {w : M → ℝ}
    {F : M → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ} (hw : ∀ x, MDifferentiableAt I 𝓘(ℝ) w x)
    (hF : ∀ x, MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) F x)
    (J J' : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he)) (hJ : IsJetOf he J F)
    (hJ' : IsJetOf he J' fun x => w x • F x) :
    ∃ g : M → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ,
      linearization he u ψ a J' -
          ((w : M → ℝ) : (ae (frameVolume e)).Germ ℝ) • linearization he u ψ a J =
        ((g : M → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
          (ae (frameVolume e)).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) ∧
      (∀ x, g x = (clifford (fun i => frameDeriv e i w x) (F x).1,
        -crossProduct (fun i => frameDeriv e i w x) (F x).2.1 +
          (2 * (F x).2.2) • fun i => frameDeriv e i w x,
        -2 * ((fun i => frameDeriv e i w x) ⬝ᵥ (F x).2.1))) ∧
      ∀ x, (∃ i, frameDeriv e i w x ≠ 0) → F x ≠ 0 → g x ≠ 0 := by
  refine ⟨fun x => linearizationSymbol he u x (ψ x) (a x)
    (0, fun i => frameDeriv e i w x • F x), ?_, ?_, ?_⟩
  · rw [linearization_eq_of_ae_eq he u ψ a J' hJ', linearization_eq_of_ae_eq he u ψ a J hJ,
      ← Germ.coe_smul', ← Germ.coe_sub]
    congr 1
    funext x
    have hd : (fun i => frameDeriv e i (fun y => w y • F y) x) =
        fun i => w x • frameDeriv e i F x + frameDeriv e i w x • F x :=
      funext fun i => frameDeriv_fun_smul e i (hw x) (hF x)
    have hsplit : ((w x • F x, fun i => frameDeriv e i (fun y => w y • F y) x) :
        (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) =
        w x • (F x, fun i => frameDeriv e i F x) + (0, fun i => frameDeriv e i w x • F x) := by
      rw [hd]
      refine Prod.ext ?_ ?_
      · simp
      · funext i
        simp
    show linearizationSymbol he u x (ψ x) (a x) _ -
      w x • linearizationSymbol he u x (ψ x) (a x) _ = _
    rw [hsplit, linearizationSymbol_add, linearizationSymbol_smul]
    abel
  · intro x
    exact linearizationSymbol_symbol he u x (ψ x) (a x) (fun i => frameDeriv e i w x) (F x).1
      (F x).2.1 (F x).2.2
  · rintro x ⟨i, hi⟩ hFx h0
    have h := linearizationSymbol_symbol_injective he u x (ψ x) (a x)
      (fun i => frameDeriv e i w x) (fun h => hi (congrFun h i)) (F x).1 (F x).2.1 (F x).2.2 h0
    exact hFx (Prod.ext h.1 (Prod.ext h.2.1 h.2.2))

/-- The image of the differential of the equations is orthogonal to the gauge directions, in
the weak sense, at the configuration `(ψ, A₀ + i a)`.  Write the operator as
`T (x, f) = (F x + G f, G^* x)`, for a pair `x = (φ, b)` of a spinor and a one-form and a
function `f`.  For every `x` of class `L²_1`, given as an element `J` with vanishing function,
and every function `f'` of class `L²_1`, given as an element `J'` with vanishing spinor and
one-form, the integral of `⟨T (x, 0), T (0, f')⟩ = ⟨F x, G f'⟩` vanishes: `F` maps `L²_1` into
the kernel of `G^*`.  Here `g`, `g'` are any representatives of the classes of the images. -/
def IsSliceOrthogonal (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (ψ : M → ℍ[ℝ]) (a : M → Fin 3 → ℝ) : Prop :=
  ∀ (J J' : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he))
    (g g' : M → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ),
    (∀ᵐ x ∂frameVolume e, (J.1 x).1.2.2 = 0) →
    (∀ᵐ x ∂frameVolume e, (J'.1 x).1.1 = 0 ∧ (J'.1 x).1.2.1 = 0) →
    linearization he u ψ a J =
      ((g : M → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
        (ae (frameVolume e)).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) →
    linearization he u ψ a J' =
      ((g' : M → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
        (ae (frameVolume e)).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) →
    ∫ x, tripleDot (g x) (g' x) ∂frameVolume e = 0

/-- The Hessian of Definition (II, 4.2) of the source is a bijection, at the configuration
`(ψ, A₀ + i a)` with the operator `T (x, f) = (F x + G f, G^* x)`: the restriction of `F` to
the kernel of `G^*` in `L²_1` is a bijection onto the kernel of `G^*` in the square integrable
pairs.  Namely, for every square integrable `y = (y', 0)` orthogonal to all
`T (0, f') = (G f', 0)`, with `f'` a function of class `L²_1` given as an element `J'` with
vanishing spinor and one-form, there is exactly one `x` of class `L²_1`, an element `J` with
vanishing function, with `T (x, 0) = y`, that is with `G^* x = 0` and `F x = y'`. -/
def IsHessianBijective (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (ψ : M → ℍ[ℝ]) (a : M → Fin 3 → ℝ) : Prop :=
  ∀ y : M → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ, MemLp y 2 (frameVolume e) →
    (∀ᵐ x ∂frameVolume e, (y x).2.2 = 0) →
    (∀ (J' : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he))
      (g' : M → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ),
      (∀ᵐ x ∂frameVolume e, (J'.1 x).1.1 = 0 ∧ (J'.1 x).1.2.1 = 0) →
      linearization he u ψ a J' =
        ((g' : M → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
          (ae (frameVolume e)).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) →
      ∫ x, tripleDot (y x) (g' x) ∂frameVolume e = 0) →
    ∃! J : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he),
      (∀ᵐ x ∂frameVolume e, (J.1 x).1.2.2 = 0) ∧
      linearization he u ψ a J =
        ((y : M → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
          (ae (frameVolume e)).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ))

/-- **From the operator to the Hessian**, one half of Lemma (II, 4.4) of the source, on every
manifold with a frame.  Let the configuration be non-degenerate for some perturbation, and let
the image of the differential of the equations be orthogonal to the gauge directions in the
weak sense (`SeibergWitten.IsSliceOrthogonal`), as it is at a monopole by the gauge invariance
of the equations.  Then the Hessian of Definition (II, 4.2) of the source is a bijection from the
kernel of `G^*` in `L²_1` onto the kernel of `G^*` in the square integrable pairs
(`SeibergWitten.IsHessianBijective`). -/
theorem IsNondegenerate.isHessianBijective (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (c : Configuration he) (hc : IsNondegenerate he u η c)
    (horth : IsSliceOrthogonal he u (fun x => (c.1 x).1.1) (fun x => (c.1 x).1.2)) :
    IsHessianBijective he u (fun x => (c.1 x).1.1) (fun x => (c.1 x).1.2) := by
  intro y hy _ hyK
  obtain ⟨-, -, hinj, hrange⟩ := hc
  have hyr : ((y : M → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
      (ae (frameVolume e)).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) ∈ LinearMap.range
        (linearization he u (fun x => (c.1 x).1.1) (fun x => (c.1 x).1.2)) := by
    rw [hrange]
    exact (mem_squareIntegrableGerms_iff _ _).mpr ⟨y, hy, rfl⟩
  obtain ⟨J, hJ⟩ := hyr
  -- the part of `J` given by its function
  obtain ⟨J', hJ'ae⟩ : ∃ J' : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he),
      ∀ᵐ x ∂frameVolume e, J'.1 x = (((0 : ℍ[ℝ]), (0 : Fin 3 → ℝ), (J.1 x).1.2.2),
        fun i => ((0 : ℍ[ℝ]), (0 : Fin 3 → ℝ), ((J.1 x).2 i).2.2)) :=
    ⟨frameSobolevJetsMap he ((ContinuousLinearMap.inr ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ)).comp
      ((ContinuousLinearMap.inr ℝ (Fin 3 → ℝ) ℝ).comp tripleFunctionCoord)) J,
      frameSobolevJetsMap_ae he _ J⟩
  have hJ₀ : ∀ᵐ x ∂frameVolume e, ((J - J').1 x).1.2.2 = 0 := by
    filter_upwards [hJ'ae, Lp.coeFn_sub J.1 J'.1] with x h1 h2
    rw [show ((J - J').1 : Lp _ 2 (frameVolume e)) = J.1 - J'.1 from rfl, h2, Pi.sub_apply, h1]
    simp
  have hJ'0 : ∀ᵐ x ∂frameVolume e, (J'.1 x).1.1 = 0 ∧ (J'.1 x).1.2.1 = 0 := by
    filter_upwards [hJ'ae] with x h1
    rw [h1]
    exact ⟨rfl, rfl⟩
  -- square integrable representatives
  obtain ⟨k₀, hk₀, hk₀e⟩ := (mem_squareIntegrableGerms_iff _ _).mp
    (hrange ▸ LinearMap.mem_range_self
      (linearization he u (fun x => (c.1 x).1.1) (fun x => (c.1 x).1.2)) (J - J'))
  obtain ⟨k', hk', hk'e⟩ := (mem_squareIntegrableGerms_iff _ _).mp
    (hrange ▸ LinearMap.mem_range_self
      (linearization he u (fun x => (c.1 x).1.1) (fun x => (c.1 x).1.2)) J')
  have hsum : ∀ᵐ x ∂frameVolume e, y x = k₀ x + k' x := by
    apply Germ.coe_eq.mp
    rw [← hJ]
    show _ = (((k₀ + k' : M → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) :
      (ae (frameVolume e)).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ))
    rw [Germ.coe_add, ← hk₀e, ← hk'e, ← map_add, sub_add_cancel]
  have I1 := hyK J' k' hJ'0 hk'e
  have I2 := horth (J - J') J' k₀ k' hJ₀ hJ'0 hk₀e hk'e
  have I3 : ∫ x, tripleDot (k' x) (k' x) ∂frameVolume e = 0 := by
    have h : ∀ᵐ x ∂frameVolume e, tripleDot (k' x) (k' x) =
        tripleDot (y x) (k' x) - tripleDot (k₀ x) (k' x) := by
      filter_upwards [hsum] with x hx
      rw [hx, tripleDot_add_left]
      ring
    rw [integral_congr_ae h, integral_sub (integrable_tripleDot hy hk')
      (integrable_tripleDot hk₀ hk'), I1, I2, sub_zero]
  have hk'0 : ∀ᵐ x ∂frameVolume e, k' x = 0 := by
    have h := (integral_eq_zero_iff_of_nonneg (fun x => by
      show 0 ≤ tripleDot (k' x) (k' x)
      rw [tripleDot_self]
      exact tripleNormSq_nonneg _) (integrable_tripleDot hk' hk')).mp I3
    filter_upwards [h] with x hx
    have h1 : tripleDot (k' x) (k' x) = 0 := hx
    have h2 := norm_sq_le_tripleNormSq (k' x)
    rw [← tripleDot_self, h1] at h2
    have h3 : ‖k' x‖ = 0 := by
      have := norm_nonneg (k' x)
      nlinarith
    exact norm_eq_zero.mp h3
  have hJ'z : J' = 0 := by
    refine hinj ?_
    rw [map_zero, hk'e]
    exact Germ.coe_eq.mpr hk'0
  rw [hJ'z, sub_zero] at hJ₀
  exact ⟨J, ⟨hJ₀, hJ⟩, fun K hK => hinj (hK.2.trans hJ.symm)⟩

end General

section FrameRotation

open Matrix

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e e' : Fin 3 → (x : M) → TangentSpace I x}

/-- On a compact manifold the rotation of a square integrable class of triples is square
integrable. -/
theorem rotGerm_mem_squareIntegrableGerms [T2Space M] [CompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ)
    {g : (ae (frameVolume e)).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)}
    (hg : g ∈ squareIntegrableGerms (frameVolume e) (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) :
    rotGerm he he' g ∈ squareIntegrableGerms (frameVolume e') (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) := by
  obtain ⟨f, hf, rfl⟩ := (mem_squareIntegrableGerms_iff _ _).mp hg
  rw [rotGerm_coe]
  exact (mem_squareIntegrableGerms_iff _ _).mpr
    ⟨_, memLp_rotTriple_frameMatrix he he' hf, rfl⟩

/-- For two frames which differ by an orthogonal matrix at every point, a class of triples is
square integrable for the volume of `e` if and only if its rotation is square integrable for the
volume of `e'`. -/
theorem rotGerm_mem_squareIntegrableGerms_iff [T2Space M] [CompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ)
    (hA : ∀ x, frameMatrix he e' x * (frameMatrix he e' x)ᵀ = 1)
    (g : (ae (frameVolume e)).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) :
    rotGerm he he' g ∈ squareIntegrableGerms (frameVolume e') (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) ↔
      g ∈ squareIntegrableGerms (frameVolume e) (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) := by
  constructor
  · intro h
    have h1 := rotGerm_mem_squareIntegrableGerms he' he h
    rwa [rotGerm_rotGerm he he' hA] at h1
  · exact rotGerm_mem_squareIntegrableGerms he he'

/-- **The linearised operator commutes with the rotation of the frame.**  Let the matrix of the
smooth frame `e'` in the smooth frame `e` of a compact Hausdorff three-manifold without boundary
be a rotation at every point and let `u` be a smooth vector field without zeros.  If the
configuration `c'` of `e'` has almost everywhere the rotated jet of the configuration `c` of
`e`, then for every real `t` and every element `J` of `L²_1` there is an element `J'` of
`L²_1` of the frame `e'` whose class is the rotation of the class of `J` and whose image under
the operator of `(t ψ', A')` is the rotation of the image of `J` under the operator of
`(t ψ, A)`. -/
theorem exists_linearization_rotGerm [T2Space M] [CompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ)
    (hA : ∀ x, frameMatrix he e' x * (frameMatrix he e' x)ᵀ = 1)
    (hdet : ∀ x, (frameMatrix he e' x).det = 1) {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0) {c : Configuration he} {c' : Configuration he'}
    (hc : ∀ᵐ x ∂frameVolume e', c'.1 x = rotatedJet he e' u x (c.1 x)) (t : ℝ)
    (J : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he)) :
    ∃ J' : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he'),
      sobolevInclusion he' (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) J' =
          rotGerm he he' (sobolevInclusion he (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) J) ∧
        linearization he' u (fun x => t • (c'.1 x).1.1) (fun x => (c'.1 x).1.2) J' =
          rotGerm he he'
            (linearization he u (fun x => t • (c.1 x).1.1) (fun x => (c.1 x).1.2) J) := by
  obtain ⟨J', hJ'⟩ := exists_frameSobolevJets_rotatedTripleJet he he' hA J
  refine ⟨J', ?_, ?_⟩
  · rw [sobolevInclusion_eq_of_ae_eq he' J' hJ',
      sobolevInclusion_eq_of_ae_eq he J (F := fun x => J.1 x)
        (Eventually.of_forall fun _ => rfl), rotGerm_coe]
    rfl
  · rw [linearization_eq_of_ae_eq he' u _ _ J' hJ',
      linearization_eq_of_ae_eq he u _ _ J (F := fun x => J.1 x)
        (Eventually.of_forall fun _ => rfl), rotGerm_coe]
    apply Germ.coe_eq.mpr
    filter_upwards [hc] with x hx
    rw [hx]
    change linearizationSymbol he' u x (t • rotQ (frameMatrix he e' x) (c.1 x).1.1)
        (fun m => ∑ n, frameMatrix he e' x m n * ((c.1 x).1.2 n - frameRotationForm he e' u n x))
        (rotatedTripleJet he e' x (J.1 x)) =
      rotTriple (frameMatrix he e' x)
        (linearizationSymbol he u x (t • (c.1 x).1.1) (c.1 x).1.2 (J.1 x))
    rw [← rotQ_smul]
    exact linearizationSymbol_rotatedTripleJet he he' hA hdet hu hu0 x (t • (c.1 x).1.1)
      (c.1 x).1.2 (J.1 x)

/-- Every element of `L²_1` of the rotated frame is, as a class, the rotation of an element of
`L²_1` of the frame: the rotation back by the transposed matrix is of class `L²_1`. -/
theorem exists_rotGerm_sobolevInclusion_eq [T2Space M] [CompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ)
    (hA : ∀ x, frameMatrix he e' x * (frameMatrix he e' x)ᵀ = 1)
    (J' : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he')) :
    ∃ J : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he),
      rotGerm he he' (sobolevInclusion he (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) J) =
        sobolevInclusion he' (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) J' := by
  have hA' : ∀ x, frameMatrix he' e x * (frameMatrix he' e x)ᵀ = 1 := fun x => by
    rw [frameMatrix_eq_transpose he he' (hA x), Matrix.transpose_transpose]
    exact mul_eq_one_comm.mp (hA x)
  obtain ⟨J, hJ⟩ := exists_frameSobolevJets_rotatedTripleJet he' he hA' J'
  refine ⟨J, ?_⟩
  rw [sobolevInclusion_eq_of_ae_eq he J hJ, rotGerm_coe,
    sobolevInclusion_eq_of_ae_eq he' J' (ae_of_all _ fun x => rfl)]
  refine Germ.coe_eq.mpr (ae_of_all _ fun x => ?_)
  exact rotTriple_rotTriple_of_mul_eq_one (Manifold.frameMatrix_mul_frameMatrix he he' x) _

/-- Every element of `L²_1` of the rotated frame lies over an element of `L²_1` of the frame:
its class is the rotation of the class of the latter, and its image under the operator of
`(t ψ', A')` is the rotation of the image of the latter under the operator of `(t ψ, A)`. -/
theorem exists_linearization_rotGerm_symm [T2Space M] [CompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ)
    (hA : ∀ x, frameMatrix he e' x * (frameMatrix he e' x)ᵀ = 1)
    (hdet : ∀ x, (frameMatrix he e' x).det = 1) {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0) {c : Configuration he} {c' : Configuration he'}
    (hc : ∀ᵐ x ∂frameVolume e', c'.1 x = rotatedJet he e' u x (c.1 x)) (t : ℝ)
    (J' : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he')) :
    ∃ J : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he),
      sobolevInclusion he' (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) J' =
          rotGerm he he' (sobolevInclusion he (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) J) ∧
        linearization he' u (fun x => t • (c'.1 x).1.1) (fun x => (c'.1 x).1.2) J' =
          rotGerm he he'
            (linearization he u (fun x => t • (c.1 x).1.1) (fun x => (c.1 x).1.2) J) := by
  obtain ⟨J, h0⟩ := exists_rotGerm_sobolevInclusion_eq he he' hA J'
  obtain ⟨J'', h1, h2⟩ := exists_linearization_rotGerm he he' hA hdet hu hu0 hc t J
  have hJ'' : J'' = J' := sobolevInclusion_injective he' (h1.trans h0)
  rw [hJ''] at h2
  exact ⟨J, h0.symm, h2⟩

/-- **The rotation of the frame carries the eigenvectors of the operators along the path.**  If
the configuration `c'` of `e'` has almost everywhere the rotated jet of the configuration `c`
of `e`, then for every point `t` of the paths used for the signs and every real `μ` the
eigenvectors for `μ` of the operator of `c'` at `t` are the rotations of the eigenvectors of
the operator of `c` at `t`. -/
theorem eigenspace_linearizationPath_rotatedJet [T2Space M] [CompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ)
    (hA : ∀ x, frameMatrix he e' x * (frameMatrix he e' x)ᵀ = 1)
    (hdet : ∀ x, (frameMatrix he e' x).det = 1) {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0) {c : Configuration he} {c' : Configuration he'}
    (hc : ∀ᵐ x ∂frameVolume e', c'.1 x = rotatedJet he e' u x (c.1 x))
    (U : (ae (frameVolume e)).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) ≃ₗ[ℝ]
      (ae (frameVolume e')).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ))
    (hU : (U : _ →ₗ[ℝ] _) = rotGerm he he') (t μ : ℝ) :
    SpectralFlow.eigenspace (linearizationPath he' u c' t) μ =
      (SpectralFlow.eigenspace (linearizationPath he u c t) μ).map (U : _ →ₗ[ℝ] _) := by
  have hUg : ∀ g, U g = rotGerm he he' g := fun g => DFunLike.congr_fun hU g
  unfold linearizationPath
  apply le_antisymm
  · intro g' hg'
    obtain ⟨J', rfl, hJ'⟩ := (mem_eigenspace_linearizationOperator he' _ _ _ μ g').mp hg'
    obtain ⟨J, h1, h2⟩ := exists_linearization_rotGerm_symm he he' hA hdet hu hu0 hc t J'
    refine ⟨sobolevInclusion he (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) J, ?_, ?_⟩
    · refine (mem_eigenspace_linearizationOperator he _ _ _ μ _).mpr ⟨J, rfl, ?_⟩
      apply U.injective
      rw [hUg, ← h2, hJ', h1, map_smul, hUg]
    · exact (hUg _).trans h1.symm
  · rintro _ ⟨g, hg, rfl⟩
    obtain ⟨J, rfl, hJ⟩ := (mem_eigenspace_linearizationOperator he _ _ _ μ g).mp hg
    obtain ⟨J', h1, h2⟩ := exists_linearization_rotGerm he he' hA hdet hu hu0 hc t J
    refine (mem_eigenspace_linearizationOperator he' _ _ _ μ _).mpr ⟨J', h1.trans (hUg _).symm, ?_⟩
    rw [h2, hJ, map_smul, h1]

/-- **The sign of a configuration does not depend on the orthonormal frame.**  Let the matrix
of the smooth frame `e'` in the smooth frame `e` of a compact Hausdorff three-manifold without
boundary be a rotation at every point and let `u` be a smooth vector field without zeros.  If
the configuration `c'` of `e'` has almost everywhere the rotated jet of the configuration `c` of
`e` (`SeibergWitten.rotatedJet`), the signs `ε` of `c'` and of `c` agree: the rotation of classes
carries the eigenvectors of the operators `T_(tψ,A)` of `e` to those of `e'`, so the two paths
have the same spectral flows. -/
theorem monopoleSign_eq_of_rotatedJet [T2Space M] [CompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ)
    (hA : ∀ x, frameMatrix he e' x * (frameMatrix he e' x)ᵀ = 1)
    (hdet : ∀ x, (frameMatrix he e' x).det = 1) {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0) {c : Configuration he} {c' : Configuration he'}
    (hc : ∀ᵐ x ∂frameVolume e', c'.1 x = rotatedJet he e' u x (c.1 x)) :
    monopoleSign he' u c' = monopoleSign he u c := by
  obtain ⟨U, hU⟩ := exists_linearEquiv_rotGerm he he' hA
  have hiff : ∀ n : ℤ, SpectralFlow.IsSpectralFlow (linearizationPath he' u c') 0 1 n ↔
      SpectralFlow.IsSpectralFlow (linearizationPath he u c) 0 1 n := fun n =>
    SpectralFlow.isSpectralFlow_iff_of_eigenspace_eq_map U
      (fun t μ => eigenspace_linearizationPath_rotatedJet he he' hA hdet hu hu0 hc U hU t μ)
  have h1 : monopoleSign he' u c' = 1 ↔ monopoleSign he u c = 1 := by
    rw [monopoleSign_eq_one_iff, monopoleSign_eq_one_iff]
    exact and_congr Iff.rfl (and_congr Iff.rfl
      (exists_congr fun n => and_congr_left' (hiff n)))
  rcases monopoleSign_eq_one_or_neg_one he u c with h | h
  · rw [h, h1.mpr h]
  · rcases monopoleSign_eq_one_or_neg_one he' u c' with h' | h'
    · rw [h1.mp h'] at h
      norm_num at h
    · rw [h, h']

/-- **Invertibility of the linearised operator does not depend on the orthonormal frame.**  Let
the matrix of the smooth frame `e'` in the smooth frame `e` of a compact Hausdorff
three-manifold without boundary be a rotation at every point and let `u` be a smooth vector
field without zeros.  If the configuration `c'` of `e'` has almost everywhere the rotated jet of
the configuration `c` of `e` (`SeibergWitten.rotatedJet`), then the operator `T` of `c` is
injective on `L²_1` with range the square integrable classes if and only if the operator of `c'`
is: the rotation of classes conjugates one operator to the other. -/
theorem linearization_injective_and_range_eq_iff_of_rotatedJet [T2Space M] [CompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ)
    (hA : ∀ x, frameMatrix he e' x * (frameMatrix he e' x)ᵀ = 1)
    (hdet : ∀ x, (frameMatrix he e' x).det = 1) {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0) {c : Configuration he} {c' : Configuration he'}
    (hc : ∀ᵐ x ∂frameVolume e', c'.1 x = rotatedJet he e' u x (c.1 x)) :
    (Function.Injective (linearization he u (fun x => (c.1 x).1.1) (fun x => (c.1 x).1.2)) ∧
      LinearMap.range (linearization he u (fun x => (c.1 x).1.1) (fun x => (c.1 x).1.2)) =
        squareIntegrableGerms (frameVolume e) (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) ↔
    (Function.Injective (linearization he' u (fun x => (c'.1 x).1.1) (fun x => (c'.1 x).1.2)) ∧
      LinearMap.range (linearization he' u (fun x => (c'.1 x).1.1) (fun x => (c'.1 x).1.2)) =
        squareIntegrableGerms (frameVolume e') (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) := by
  obtain ⟨U, hU⟩ := exists_linearEquiv_rotGerm he he' hA
  have hUg : ∀ g, U g = rotGerm he he' g := fun g => DFunLike.congr_fun hU g
  -- the two intertwining relations, at `t = 1`
  have k1 : ∀ J, ∃ J', sobolevInclusion he' (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) J' =
        U (sobolevInclusion he (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) J) ∧
      linearization he' u (fun x => (c'.1 x).1.1) (fun x => (c'.1 x).1.2) J' =
        U (linearization he u (fun x => (c.1 x).1.1) (fun x => (c.1 x).1.2) J) := by
    intro J
    obtain ⟨J', h1, h2⟩ := exists_linearization_rotGerm he he' hA hdet hu hu0 hc 1 J
    simp only [one_smul] at h2
    exact ⟨J', h1.trans (hUg _).symm, h2.trans (hUg _).symm⟩
  have k2 : ∀ J', ∃ J, sobolevInclusion he' (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) J' =
        U (sobolevInclusion he (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) J) ∧
      linearization he' u (fun x => (c'.1 x).1.1) (fun x => (c'.1 x).1.2) J' =
        U (linearization he u (fun x => (c.1 x).1.1) (fun x => (c.1 x).1.2) J) := by
    intro J'
    obtain ⟨J, h1, h2⟩ := exists_linearization_rotGerm_symm he he' hA hdet hu hu0 hc 1 J'
    simp only [one_smul] at h2
    exact ⟨J, h1.trans (hUg _).symm, h2.trans (hUg _).symm⟩
  have hsq : ∀ g, U g ∈ squareIntegrableGerms (frameVolume e') (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) ↔
      g ∈ squareIntegrableGerms (frameVolume e) (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) := fun g => by
    rw [hUg]
    exact rotGerm_mem_squareIntegrableGerms_iff he he' hA g
  refine and_congr ⟨fun hinj => ?_, fun hinj => ?_⟩ ⟨fun hrange => ?_, fun hrange => ?_⟩
  · refine (injective_iff_map_eq_zero _).mpr fun J' hJ' => ?_
    obtain ⟨J, e1, e2⟩ := k2 J'
    rw [hJ'] at e2
    have hJ0 : J = 0 := (injective_iff_map_eq_zero _).mp hinj J
      (U.injective (e2.symm.trans (map_zero U).symm))
    rw [hJ0, map_zero, map_zero] at e1
    exact sobolevInclusion_injective he' (e1.trans (map_zero _).symm)
  · refine (injective_iff_map_eq_zero _).mpr fun J hJ => ?_
    obtain ⟨J', e1, e2⟩ := k1 J
    rw [hJ, map_zero] at e2
    have hJ0 : J' = 0 := (injective_iff_map_eq_zero _).mp hinj J' e2
    rw [hJ0, map_zero] at e1
    exact sobolevInclusion_injective he
      (U.injective ((e1.symm.trans (map_zero U).symm).trans
        (congrArg U (map_zero (sobolevInclusion he (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ))).symm)))
  · apply le_antisymm
    · rintro _ ⟨J', rfl⟩
      obtain ⟨J, -, e2⟩ := k2 J'
      rw [e2]
      exact (hsq _).mpr (hrange ▸ LinearMap.mem_range_self _ J)
    · intro g' hg'
      have hm : U.symm g' ∈ squareIntegrableGerms (frameVolume e) (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :=
        (hsq _).mp (by rwa [U.apply_symm_apply])
      rw [← hrange] at hm
      obtain ⟨J, hJ⟩ := hm
      obtain ⟨J', -, e2⟩ := k1 J
      refine ⟨J', ?_⟩
      rw [e2, hJ, U.apply_symm_apply]
  · apply le_antisymm
    · rintro _ ⟨J, rfl⟩
      obtain ⟨J', -, e2⟩ := k1 J
      refine (hsq _).mp ?_
      rw [← e2]
      exact hrange ▸ LinearMap.mem_range_self _ J'
    · intro g hg
      have hm := (hsq g).mpr hg
      rw [← hrange] at hm
      obtain ⟨J', hJ'⟩ := hm
      obtain ⟨J, -, e2⟩ := k2 J'
      exact ⟨J, U.injective (e2.symm.trans hJ')⟩

/-- **Non-degeneracy does not depend on the orthonormal frame.**  Let the matrix of the smooth
frame `e'` in the smooth frame `e` of a compact Hausdorff three-manifold without boundary be a
rotation at every point and let `u` be a smooth vector field without zeros.  If the
configuration `c'` of `e'` has almost everywhere the rotated jet of the configuration `c` of
`e` (`SeibergWitten.rotatedJet`), then `c` is non-degenerate for a perturbation if and only if
`c'` is: the rotation preserves the monopoles of the perturbation, the irreducible
configurations and the invertibility of the operator. -/
theorem isNondegenerate_iff_of_rotatedJet [T2Space M] [CompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ)
    (hA : ∀ x, frameMatrix he e' x * (frameMatrix he e' x)ᵀ = 1)
    (hdet : ∀ x, (frameMatrix he e' x).det = 1) {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0) (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
    {c : Configuration he} {c' : Configuration he'}
    (hc : ∀ᵐ x ∂frameVolume e', c'.1 x = rotatedJet he e' u x (c.1 x)) :
    IsNondegenerate he u η c ↔ IsNondegenerate he' u η c' := by
  unfold IsNondegenerate
  exact and_congr (isMonopole_iff_of_rotatedJet he he' hA hdet hu hu0 η hc)
    (and_congr (isIrreducible_iff_of_rotatedJet he he' hA hdet u hc)
      (linearization_injective_and_range_eq_iff_of_rotatedJet he he' hA hdet hu hu0 hc))

/-- **The sign and non-degeneracy do not depend on the orthonormal frame.**  Let `e` and
`e' i = ∑ j, A i j • e j` be smooth frames of a compact Hausdorff three-manifold without
boundary, with `A` a map into the rotation group `SO(3)`: the two frames are orthonormal for one
metric and define one orientation.  Let `u` be a smooth vector field without zeros.  If the
configuration `c'` of `e'` is the rotation of the configuration `c = (ψ, A₀ + i a)` of `e`, that
is, almost everywhere its spinor is `rotQ A ψ` (`A` acting on the imaginary part of the
quaternion) and its one-form has the components `∑ j, A i j (a j - β j)`, with `β` the
difference of the two base gauge fields, then `ε c' = ε c`, and `c` is non-degenerate for a
perturbation if and only if `c'` is. -/
theorem monopoleSign_eq_and_isNondegenerate_iff_of_frames_of_specialOrthogonalGroup
    [T2Space M] [CompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ)
    {A : M → Matrix (Fin 3) (Fin 3) ℝ}
    (hA : ∀ x, A x ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hAe : ∀ i x, e' i x = ∑ j, A x i j • e j x) {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0) (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
    {c : Configuration he} {c' : Configuration he'}
    (hc : ∀ᵐ x ∂frameVolume e', (c'.1 x).1.1 = rotQ (A x) (c.1 x).1.1 ∧
      ∀ i, (c'.1 x).1.2 i = ∑ j, A x i j * ((c.1 x).1.2 j - frameRotationForm he e' u j x)) :
    monopoleSign he' u c' = monopoleSign he u c ∧
      (IsNondegenerate he u η c ↔ IsNondegenerate he' u η c') := by
  obtain ⟨hM, hO, hdet⟩ := frameMatrix_of_specialOrthogonalGroup he hA hAe
  obtain ⟨c'', h''⟩ := exists_configuration_rotatedJet he he' hO hu hu0 c
  have hcc : c'' = c' := by
    refine configuration_eq_of_ae_eq _ _ ?_
    filter_upwards [h'', hc] with x h1 h2
    rw [h1]
    refine Prod.ext ?_ (funext fun i => ?_)
    · rw [h2.1, ← hM x]
      rfl
    · rw [h2.2 i, ← hM x]
      rfl
  rw [hcc] at h''
  exact ⟨monopoleSign_eq_of_rotatedJet he he' hO hdet hu hu0 h'',
    isNondegenerate_iff_of_rotatedJet he he' hO hdet hu hu0 η h''⟩

end FrameRotation

section Cube

/-- A value on the flat cube, with the spin-c structure of the third field of the frame: for the
constant configuration `(ψ₀, A₀ + i a₀)` the operator takes the constant triple `p = (φ, b, f)`
to the constant triple given by the part of order zero of `T`:
`((1/2) c(i a₀) φ + (1/2) c(i b) ψ₀ - (i f) ψ₀, q(ψ₀, φ) / i, -Im ⟨φ, ψ₀⟩)`. -/
theorem linearization_cubeConstJet (ψ₀ : ℍ[ℝ]) (a₀ : Fin 3 → ℝ)
    (p : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    linearization isLocalFrameOn_cubeFrame (cubeFrame 2) (fun _ => ψ₀) (fun _ => a₀)
        (cubeConstJet p) =
      ((fun _ => (-((1 / 2 : ℝ) • (imQ a₀ * p.1 * imQ (Pi.single 2 1)))
            - (1 / 2 : ℝ) • (imQ p.2.1 * ψ₀ * imQ (Pi.single 2 1))
            + p.2.2 • (ψ₀ * imQ (Pi.single 2 1)),
          fun k => (quadraticPolar (Pi.single 2 1) ψ₀ p.1 (Pi.single k 1)).im,
          -(spinorInner (Pi.single 2 1) p.1 ψ₀).im) :
        (Fin 3 → ℝ) → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
        (ae (frameVolume cubeFrame)).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) := by
  rw [linearization_eq_of_ae_eq _ _ _ _ _ (cubeConstJet_ae p)]
  congr 1
  funext x
  rw [linearizationSymbol_cubeFrame]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [Fin.sum_univ_three]
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> ring
  · funext k
    simp
  · simp

/-- The infinitesimal action of the constant gauge transformations on the flat cube: the
operator of the constant configuration `(ψ₀, A₀ + i a₀)` takes the constant function `i` to
`(-i ψ₀, 0, 0)`, which in the quaternions is `ψ₀` times the third imaginary unit. -/
theorem linearization_cubeConstJet_gauge (ψ₀ : ℍ[ℝ]) (a₀ : Fin 3 → ℝ) :
    linearization isLocalFrameOn_cubeFrame (cubeFrame 2) (fun _ => ψ₀) (fun _ => a₀)
        (cubeConstJet (0, 0, 1)) =
      ((fun _ => (ψ₀ * imQ (Pi.single 2 1), 0, 0) :
        (Fin 3 → ℝ) → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
        (ae (frameVolume cubeFrame)).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) := by
  have h0 : imQ (0 : Fin 3 → ℝ) = 0 := by
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  rw [linearization_cubeConstJet]
  congr 1
  funext x
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [h0]
  · funext k
    simp [quadraticPolar_eq, spinorInner, spinorSMul, clifford]
  · simp [spinorInner, spinorSMul]

/-- A value on a function which is not constant.  On the flat cube, with `θ = arctan (x 0)` the
first flat coordinate, the triple `(0, cos (k θ) e⁰, sin (k θ))` is an eigenvector for `2 k` of
the operator of every configuration with vanishing spinor: `2 d(i f)` and `2 d^*(i b)` exchange
the function and the one-form. -/
theorem linearization_cubePhaseJet_grad (a : (Fin 3 → ℝ) → Fin 3 → ℝ) (k : ℝ) :
    linearization isLocalFrameOn_cubeFrame (cubeFrame 2) (fun _ => 0) a
        (cubePhaseJet k
          (phaseMap ((0, Pi.single 0 1, 0) : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) (0, 0, 1))) =
      (2 * k) • sobolevInclusion isLocalFrameOn_cubeFrame (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)
        (cubePhaseJet k
          (phaseMap ((0, Pi.single 0 1, 0) : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) (0, 0, 1))) := by
  rw [linearization_eq_of_ae_eq _ _ _ _ _ (cubePhaseJet_ae k _),
    sobolevInclusion_eq_of_ae_eq _ _ (cubePhaseJet_ae k _), ← Germ.coe_smul]
  congr 1
  funext x
  exact linearizationSymbol_cubeFrame_gradWave x (a x) k (cubePhase k x)

/-- On the flat cube the one-form `cos (k θ) e¹ + sin (k θ) e²`, `θ = arctan (x 0)`, is coclosed
and an eigenvector of `-∗d` for `k`: the triple `(0, cos (k θ) e¹ + sin (k θ) e², 0)` is an
eigenvector for `k` of the operator of every configuration with vanishing spinor. -/
theorem linearization_cubePhaseJet_curl (a : (Fin 3 → ℝ) → Fin 3 → ℝ) (k : ℝ) :
    linearization isLocalFrameOn_cubeFrame (cubeFrame 2) (fun _ => 0) a
        (cubePhaseJet k
          (phaseMap ((0, Pi.single 1 1, 0) : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) (0, Pi.single 2 1, 0))) =
      k • sobolevInclusion isLocalFrameOn_cubeFrame (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)
        (cubePhaseJet k
          (phaseMap ((0, Pi.single 1 1, 0) : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)
            (0, Pi.single 2 1, 0))) := by
  rw [linearization_eq_of_ae_eq _ _ _ _ _ (cubePhaseJet_ae k _),
    sobolevInclusion_eq_of_ae_eq _ _ (cubePhaseJet_ae k _), ← Germ.coe_smul]
  congr 1
  funext x
  exact linearizationSymbol_cubeFrame_curlWave x (a x) k (cubePhase k x)

/-- On the flat cube the spinor `cos (k θ) - sin (k θ) i`, `θ = arctan (x 0)`, is an eigenvector
of the Dirac operator of the base gauge field for `k`: the triple with this spinor and vanishing
one-form and function is an eigenvector for `k` of the operator of the zero configuration. -/
theorem linearization_cubePhaseJet_spinor (k : ℝ) :
    linearization isLocalFrameOn_cubeFrame (cubeFrame 2) (fun _ => 0) (fun _ => 0)
        (cubePhaseJet k
          (phaseMap ((1, 0, 0) : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) (-imQ (Pi.single 0 1), 0, 0))) =
      k • sobolevInclusion isLocalFrameOn_cubeFrame (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)
        (cubePhaseJet k
          (phaseMap ((1, 0, 0) : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) (-imQ (Pi.single 0 1), 0, 0))) := by
  rw [linearization_eq_of_ae_eq _ _ _ _ _ (cubePhaseJet_ae k _),
    sobolevInclusion_eq_of_ae_eq _ _ (cubePhaseJet_ae k _), ← Germ.coe_smul]
  congr 1
  funext x
  exact linearizationSymbol_cubeFrame_spinorWave x k (cubePhase k x)

end Cube

section Torus

open Manifold.FlatTorus

/-- A value on a closed manifold, the flat three-torus with the spin-c structure of the third
coordinate field: for the constant configuration `(ψ₀, A₀ + i a₀)` the operator takes the
constant triple `p = (φ, b, f)` to the constant triple given by the part of order zero of `T`:
`((1/2) c(i a₀) φ + (1/2) c(i b) ψ₀ - (i f) ψ₀, q(ψ₀, φ) / i, -Im ⟨φ, ψ₀⟩)`. -/
theorem linearization_torusConstJet (ψ₀ : ℍ[ℝ]) (a₀ : Fin 3 → ℝ)
    (p : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    linearization isLocalFrameOn_torusFrame (torusFrame 2) (fun _ => ψ₀) (fun _ => a₀)
        (torusConstJet p) =
      ((fun _ => (-((1 / 2 : ℝ) • (imQ a₀ * p.1 * imQ (Pi.single 2 1)))
            - (1 / 2 : ℝ) • (imQ p.2.1 * ψ₀ * imQ (Pi.single 2 1))
            + p.2.2 • (ψ₀ * imQ (Pi.single 2 1)),
          fun k => (quadraticPolar (Pi.single 2 1) ψ₀ p.1 (Pi.single k 1)).im,
          -(spinorInner (Pi.single 2 1) p.1 ψ₀).im) :
        FlatTorus 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
        (ae (frameVolume (torusFrame (d := 3)))).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) := by
  rw [linearization_eq_of_ae_eq _ _ _ _ _ (torusConstJet_ae p)]
  congr 1
  funext x
  rw [linearizationSymbol_torusFrame]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [Fin.sum_univ_three]
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> ring
  · funext k
    simp
  · simp

/-- Eigenvectors on the flat three-torus.  With `θ = 2 π m x₀` for an integer `m`, the triple
`(0, cos θ e⁰, sin θ)` is an eigenvector for `4 π m` of the operator of every configuration with
vanishing spinor: `2 d(i f)` and `2 d^*(i b)` exchange the function and the one-form. -/
theorem linearization_torusPhaseJet_grad (a : FlatTorus 3 → Fin 3 → ℝ) (m : ℤ) :
    linearization isLocalFrameOn_torusFrame (torusFrame 2) (fun _ => 0) a
        (torusPhaseJet (Pi.single 0 m)
          (phaseMap ((0, Pi.single 0 1, 0) : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) (0, 0, 1))) =
      (2 * (2 * Real.pi * m)) •
        sobolevInclusion isLocalFrameOn_torusFrame (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)
          (torusPhaseJet (Pi.single 0 m)
            (phaseMap ((0, Pi.single 0 1, 0) : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) (0, 0, 1))) := by
  rw [linearization_eq_of_ae_eq _ _ _ _ _ (torusPhaseJet_single_ae 0 m _),
    sobolevInclusion_eq_of_ae_eq _ _ (torusPhaseJet_single_ae 0 m _), ← Germ.coe_smul]
  congr 1
  funext q
  rw [linearizationSymbol_torusFrame_eq_cubeFrame q 0]
  exact linearizationSymbol_cubeFrame_gradWave 0 (a q) (2 * Real.pi * m) _

/-- On the flat three-torus the one-form `cos θ e¹ + sin θ e²`, `θ = 2 π m x₀`, is coclosed and
an eigenvector of `-∗d` for `2 π m`: the triple `(0, cos θ e¹ + sin θ e², 0)` is an eigenvector
for `2 π m` of the operator of every configuration with vanishing spinor. -/
theorem linearization_torusPhaseJet_curl (a : FlatTorus 3 → Fin 3 → ℝ) (m : ℤ) :
    linearization isLocalFrameOn_torusFrame (torusFrame 2) (fun _ => 0) a
        (torusPhaseJet (Pi.single 0 m)
          (phaseMap ((0, Pi.single 1 1, 0) : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) (0, Pi.single 2 1, 0))) =
      (2 * Real.pi * m) •
        sobolevInclusion isLocalFrameOn_torusFrame (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)
          (torusPhaseJet (Pi.single 0 m)
            (phaseMap ((0, Pi.single 1 1, 0) : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)
              (0, Pi.single 2 1, 0))) := by
  rw [linearization_eq_of_ae_eq _ _ _ _ _ (torusPhaseJet_single_ae 0 m _),
    sobolevInclusion_eq_of_ae_eq _ _ (torusPhaseJet_single_ae 0 m _), ← Germ.coe_smul]
  congr 1
  funext q
  rw [linearizationSymbol_torusFrame_eq_cubeFrame q 0]
  exact linearizationSymbol_cubeFrame_curlWave 0 (a q) (2 * Real.pi * m) _

/-- On the flat three-torus the spinor `cos θ - sin θ i`, `θ = 2 π m x₀`, is an eigenvector of
the Dirac operator of the base gauge field for `2 π m`: the triple with this spinor and vanishing
one-form and function is an eigenvector for `2 π m` of the operator of the zero
configuration. -/
theorem linearization_torusPhaseJet_spinor (m : ℤ) :
    linearization isLocalFrameOn_torusFrame (torusFrame 2) (fun _ => 0) (fun _ => 0)
        (torusPhaseJet (Pi.single 0 m)
          (phaseMap ((1, 0, 0) : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) (-imQ (Pi.single 0 1), 0, 0))) =
      (2 * Real.pi * m) •
        sobolevInclusion isLocalFrameOn_torusFrame (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)
          (torusPhaseJet (Pi.single 0 m)
            (phaseMap ((1, 0, 0) : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) (-imQ (Pi.single 0 1), 0, 0))) := by
  rw [linearization_eq_of_ae_eq _ _ _ _ _ (torusPhaseJet_single_ae 0 m _),
    sobolevInclusion_eq_of_ae_eq _ _ (torusPhaseJet_single_ae 0 m _), ← Germ.coe_smul]
  congr 1
  funext q
  rw [linearizationSymbol_torusFrame_eq_cubeFrame q 0]
  exact linearizationSymbol_cubeFrame_spinorWave 0 (2 * Real.pi * m) _

/-- **The operator maps `L²_1` into `L²` on a closed manifold.**  On the flat three-torus, for
the spin-c structure of the third coordinate field and every configuration `c` of class `L²_1`,
the operator `T_c` takes every element of `L²_1` to a square integrable class.  The
coefficients of the part of order zero of `T_c` are only of class `L²_1`; the products are
square integrable by the Sobolev embedding of `L²_1` in `L⁴` and Hölder's inequality. -/
theorem linearization_mem_squareIntegrableGerms_torusFrame
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ)
    (c : Configuration he) (J : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he)) :
    linearization he (torusFrame 2) (fun x => (c.1 x).1.1) (fun x => (c.1 x).1.2) J ∈
      squareIntegrableGerms (frameVolume (torusFrame (d := 3))) (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) := by
  rw [mem_squareIntegrableGerms_iff]
  refine ⟨fun q => linearizationSymbol he (torusFrame 2) q (c.1 q).1.1 (c.1 q).1.2 (J.1 q), ?_,
    linearization_eq_of_ae_eq he _ _ _ J (ae_of_all _ fun _ => rfl)⟩
  exact (memLp_linearizationSymbol_torusFrame c J).mono_measure
    frameVolume_torusFrame_eq_haar.le

/-- **Non-degeneracy on a closed manifold is invertibility from `L²_1` to `L²` at a monopole.**
On the flat three-torus, for the spin-c structure of the third coordinate field, the operator
of every configuration of class `L²_1` maps `L²_1` into the square integrable classes, and a
configuration is non-degenerate for the perturbation `i η` exactly when it is a monopole for
`i η` and every square integrable class is the image of exactly one element of `L²_1`.  Such a
monopole is irreducible: the operator of a configuration whose spinor vanishes almost
everywhere is not injective. -/
theorem isNondegenerate_torusFrame_iff
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ)
    (η : (q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 2]→L[ℝ] ℝ) (c : Configuration he) :
    IsNondegenerate he (torusFrame 2) η c ↔ IsMonopole he (torusFrame 2) η c ∧
      ∀ g ∈ squareIntegrableGerms (frameVolume (torusFrame (d := 3))) (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ),
        ∃! J, linearization he (torusFrame 2) (fun x => (c.1 x).1.1) (fun x => (c.1 x).1.2) J =
          g := by
  rw [isNondegenerate_iff]
  refine ⟨fun h => ⟨h.1, h.2.2.2⟩, fun h => ⟨h.1, ?_,
    fun J => linearization_mem_squareIntegrableGerms_torusFrame he c J, h.2⟩⟩
  refine (isIrreducible_torusFrame_iff _ ⟨contMDiff_torusFrame 2, torusFrame_ne_zero 2⟩ c).2
    fun h0 => ?_
  rw [← ae_frameVolume_torusFrame] at h0
  refine not_injective_linearization_of_ae_eq_zero he (torusFrame 2) (fun x => (c.1 x).1.2) h0
    fun J J' hJJ' => ?_
  obtain ⟨J₀, -, huniq⟩ := h.2 _ (linearization_mem_squareIntegrableGerms_torusFrame he c J')
  exact (huniq J hJJ').trans (huniq J' rfl).symm

/-- The constant reducible configurations of the flat three-torus, among them the flat
connection with vanishing spinor, are degenerate for every perturbation. -/
theorem not_isNondegenerate_torusConstJet_zero
    (η : (q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 2]→L[ℝ] ℝ) (a₀ : Fin 3 → ℝ) :
    ¬ IsNondegenerate isLocalFrameOn_torusFrame (torusFrame 2) η
      (torusConstJet (d := 3) ((0, a₀) : ℍ[ℝ] × (Fin 3 → ℝ))) := by
  refine not_isNondegenerate_of_ae_eq_zero _ _ _ _ ?_
  filter_upwards [torusConstJet_ae (d := 3) ((0, a₀) : ℍ[ℝ] × (Fin 3 → ℝ))] with x hx
  rw [hx]

/-- **Small eigenvalues on the flat three-torus.**  For the constant configuration with the real
spinor `t`, `|t| ≤ 1`, and the base gauge field, the elements `J` of `L²_1` with
`T J = μ J`, `|μ| ≤ 2`, are the constant triples `p = (φ, b, f)` which are eigenvectors for `μ`
of the part of order zero of `T`; this part exchanges the components of the spinor with those
of the one-form and of the function.  All Fourier modes of non-zero frequency have eigenvalues
of absolute value above `2`. -/
theorem linearization_torusFrame_eq_smul_iff {t μ : ℝ} (ht : |t| ≤ 1) (hμ : |μ| ≤ 2)
    (J : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) (isLocalFrameOn_torusFrame (d := 3)))) :
    linearization isLocalFrameOn_torusFrame (torusFrame 2) (fun _ => t • (1 : ℍ[ℝ]))
        (fun _ => 0) J =
        μ • sobolevInclusion isLocalFrameOn_torusFrame (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) J ↔
      ∃ p : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ, J = torusConstJet p ∧
        ((⟨t * p.2.1 2 / 2, -(t * p.2.1 1 / 2), t * p.2.1 0 / 2, t * p.2.2⟩ : ℍ[ℝ]),
          ![t * p.1.imJ / 2, -(t * p.1.imI / 2), t * p.1.re / 2], t * p.1.imK) = μ • p := by
  constructor
  · intro h
    rw [linearization_eq_of_ae_eq _ _ _ _ J (ae_of_all _ fun _ => rfl),
      sobolevInclusion_eq_of_ae_eq _ J (ae_of_all _ fun _ => rfl), ← Germ.coe_smul] at h
    obtain ⟨p, hp, hJ⟩ := exists_eq_torusConstJet_of_linearizationSymbol_eq_smul ht hμ J
      (Germ.coe_eq.mp h)
    exact ⟨p, hJ, (torusPotential_smul_one t p).symm.trans hp⟩
  · rintro ⟨p, rfl, hp'⟩
    have hp : torusPotential (t • (1 : ℍ[ℝ])) p = μ • p := (torusPotential_smul_one t p).trans hp'
    rw [linearization_eq_of_ae_eq _ _ _ _ _ (torusConstJet_ae p),
      sobolevInclusion_eq_of_ae_eq _ _ (torusConstJet_ae p), ← Germ.coe_smul]
    congr 1
    funext q
    have h := linearizationSymbol_torusFrame_smul q (t • (1 : ℍ[ℝ])) 0 p p
    rw [torusPrincipal_zero, add_zero, hp] at h
    refine Eq.trans ?_ h
    congr 1
    refine Prod.ext rfl (funext fun i => ?_)
    simp

/-- The kernel of the operator at the trivial configuration of the flat three-torus, with
vanishing spinor and the base gauge field: the constant triples, that is the harmonic spinors,
the harmonic one-forms and the constant functions of the flat torus, a space of dimension
eight. -/
theorem linearization_torusFrame_zero_eq_zero_iff
    (J : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) (isLocalFrameOn_torusFrame (d := 3)))) :
    linearization isLocalFrameOn_torusFrame (torusFrame 2) (fun _ => 0) (fun _ => 0) J = 0 ↔
      ∃ p : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ, J = torusConstJet p := by
  have h := linearization_torusFrame_eq_smul_iff (t := 0) (μ := 0) (by simp) (by simp) J
  simp only [zero_smul] at h
  rw [h]
  refine exists_congr fun p => and_iff_left ?_
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ext <;> simp
  · funext k
    fin_cases k <;> simp
  · simp

/-- At the constant configuration of the flat three-torus with spinor `1` and the base gauge
field, an irreducible configuration, the operator is injective on `L²_1`: the part of order
zero has no kernel on the constants, and there are no other solutions. -/
theorem linearization_torusFrame_one_injective :
    Function.Injective (linearization (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2)
      (fun _ => 1) (fun _ => 0)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro J hJ
  have h := linearization_torusFrame_eq_smul_iff (t := 1) (μ := 0) (by simp) (by simp) J
  simp only [one_smul, zero_smul, one_mul] at h
  obtain ⟨p, rfl, hp⟩ := h.mp hJ
  have h1 := congrArg (fun v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ => v.1) hp
  have h2 := congrArg (fun v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ => v.2.1) hp
  have h3 := congrArg (fun v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ => v.2.2) hp
  have hp0 : p = 0 := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · have a1 := congrFun h2 0
      have a2 := congrFun h2 1
      have a3 := congrFun h2 2
      simp at a1 a2 a3 h3
      ext <;> simp [a1, a2, a3, h3]
    · have a1 := congrArg (fun v : ℍ[ℝ] => v.re) h1
      have a2 := congrArg (fun v : ℍ[ℝ] => v.imI) h1
      have a3 := congrArg (fun v : ℍ[ℝ] => v.imJ) h1
      simp at a1 a2 a3
      funext k
      fin_cases k <;> simp [a1, a2, a3]
    · have a4 := congrArg (fun v : ℍ[ℝ] => v.imK) h1
      simpa using a4
  rw [hp0]
  refine frameSobolevJets_eq_zero_of_fst_ae_eq_zero _ _ ?_
  filter_upwards [torusConstJet_ae (d := 3) (0 : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)] with q hq
  rw [hq]

/-- **A spectral flow on a closed manifold.**  On the flat three-torus the path of operators
`T_(t,A₀)`, `0 ≤ t ≤ 1`, from the trivial configuration to the constant configuration with
spinor `1`, has spectral flow `-4`: the eigenvalue `0` of multiplicity eight of `T_(0,A₀)`
splits into the eigenvalues `t / 2` and `-t / 2`, three times each, and `t` and `-t`, while all
other eigenvalues stay outside `[-2, 2]`; four of the eight eigenvalues counted as non-negative
at `t = 0` become negative. -/
theorem isSpectralFlow_linearizationOperator_torusFrame :
    SpectralFlow.IsSpectralFlow
      (fun t => linearizationOperator (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2)
        (fun _ => t • (1 : ℍ[ℝ])) (fun _ => 0)) 0 1 (-4) := by
  have hne : (ae (frameVolume (torusFrame (d := 3)))).NeBot :=
    ae_neBot.mpr frameVolume_torusFrame_ne_zero
  let c : (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) →ₗ[ℝ]
      (ae (frameVolume (torusFrame (d := 3)))).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :=
    { toFun := fun p => ((fun _ => p : FlatTorus 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
        (ae (frameVolume (torusFrame (d := 3)))).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hc : Function.Injective c := by
    intro p p' h
    obtain ⟨x, hx⟩ := (Germ.coe_eq.mp h).exists
    exact hx
  have hev : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ μ ∈ Set.Icc (-2 : ℝ) 2,
      SpectralFlow.eigenspace (linearizationOperator (isLocalFrameOn_torusFrame (d := 3))
        (torusFrame 2) (fun _ => t • (1 : ℍ[ℝ])) (fun _ => 0)) μ =
        ((torusPotentialEnd t).eigenspace μ).map c := by
    intro t ht μ hμ
    have ht' : |t| ≤ 1 := by
      rw [abs_of_nonneg ht.1]
      exact ht.2
    have hμ' : |μ| ≤ 2 := abs_le.mpr hμ
    ext g
    rw [mem_eigenspace_linearizationOperator, Submodule.mem_map]
    constructor
    · rintro ⟨J, rfl, h⟩
      obtain ⟨p, rfl, hp⟩ := (linearization_torusFrame_eq_smul_iff ht' hμ' J).mp h
      refine ⟨p, ?_, ?_⟩
      · rw [Module.End.mem_eigenspace_iff, torusPotentialEnd_apply]
        exact (torusPotential_smul_one t p).trans hp
      · exact (sobolevInclusion_eq_of_ae_eq _ _ (torusConstJet_ae p)).symm
    · rintro ⟨p, hp, rfl⟩
      rw [Module.End.mem_eigenspace_iff, torusPotentialEnd_apply] at hp
      exact ⟨torusConstJet p, sobolevInclusion_eq_of_ae_eq _ _ (torusConstJet_ae p),
        (linearization_torusFrame_eq_smul_iff ht' hμ' _).mpr
          ⟨p, rfl, (torusPotential_smul_one t p).symm.trans hp⟩⟩
  have key := SpectralFlow.isSpectralFlow_of_eigenspace_eq_map c hc tripleBasis
    torusPotentialEnd torusPotentialEigenvalue torusPotentialEnd_tripleBasis
    (fun t => linearizationOperator (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2)
        (fun _ => t • (1 : ℍ[ℝ])) (fun _ => 0)) (α := 0) (β := 1) (a := 2) zero_le_one two_pos
    (fun t ht i => abs_torusPotentialEigenvalue_lt (by rw [abs_of_nonneg ht.1]; exact ht.2) i)
    (fun i => by fin_cases i <;> simp [torusPotentialEigenvalue] <;> fun_prop)
    hev
  rw [ncard_nonneg_torusPotentialEigenvalue_one, ncard_nonneg_torusPotentialEigenvalue_zero]
    at key
  norm_num at key
  exact key

/-- **The spectral flow of the path of a configuration.**  On the flat three-torus the path of
operators of the constant configuration with spinor `1` and the base gauge field, the path
whose spectral flow gives the sign of the configuration, has the spectral flow `-4` over
`[0, 1]`, and the sign of the configuration is `(-1) ^ 4`. -/
theorem isSpectralFlow_linearizationPath_torusConstJet_one :
    SpectralFlow.IsSpectralFlow
        (linearizationPath (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2)
          (torusConstJet ((1, 0) : ℍ[ℝ] × (Fin 3 → ℝ)))) 0 1 (-4) ∧
      monopoleSign (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2)
        (torusConstJet ((1, 0) : ℍ[ℝ] × (Fin 3 → ℝ))) = (-1) ^ 4 := by
  refine (fun h => ⟨h, monopoleSign_eq_neg_one_pow _
    ⟨contMDiff_torusFrame 2, torusFrame_ne_zero 2⟩ _ h⟩) ?_
  refine isSpectralFlow_linearizationOperator_torusFrame.congr_family fun t _ => ?_
  have hae := torusConstJet_ae (d := 3) ((1, 0) : ℍ[ℝ] × (Fin 3 → ℝ))
  unfold linearizationPath linearizationOperator
  rw [linearization_congr_ae (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2)
    (ψ := fun _ => t • (1 : ℍ[ℝ])) (a := fun _ => 0)
    (ψ' := fun x => t • ((torusConstJet (d := 3) ((1, 0) : ℍ[ℝ] × (Fin 3 → ℝ))).1 x).1.1)
    (a' := fun x => ((torusConstJet (d := 3) ((1, 0) : ℍ[ℝ] × (Fin 3 → ℝ))).1 x).1.2) ?_ ?_]
  · filter_upwards [hae] with x hx
    rw [hx]
  · filter_upwards [hae] with x hx
    rw [hx]

/-- **The sign of an irreducible configuration on a closed manifold.**  On the flat three-torus
the constant configuration with spinor `1` and the base gauge field has sign `1`: the spectral
flow of the path of operators from the reducible configuration is `-4`, an even number. -/
theorem monopoleSign_torusConstJet_one :
    monopoleSign (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2)
      (torusConstJet ((1, 0) : ℍ[ℝ] × (Fin 3 → ℝ))) = 1 := by
  rw [monopoleSign_eq_one_iff]
  exact ⟨inferInstance, ⟨contMDiff_torusFrame 2, torusFrame_ne_zero 2⟩, -4,
    isSpectralFlow_linearizationPath_torusConstJet_one.1, ⟨-2, by norm_num⟩⟩

/-- **The sign of a reducible configuration on a closed manifold.**  On the flat three-torus
the trivial configuration, with vanishing spinor and the base gauge field, has sign `1`: the
path of operators is constant, its spectral flow is zero, and it exists because the eigenvalue
`0` of `T_(0,A₀)` is isolated with an eigenspace of finite dimension. -/
theorem monopoleSign_torusConstJet_zero :
    monopoleSign (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2)
      (torusConstJet ((0, 0) : ℍ[ℝ] × (Fin 3 → ℝ))) = 1 := by
  have hae := torusConstJet_ae (d := 3) ((0, 0) : ℍ[ℝ] × (Fin 3 → ℝ))
  have hc : ∀ᵐ x ∂frameVolume (torusFrame (d := 3)),
      ((torusConstJet (d := 3) ((0, 0) : ℍ[ℝ] × (Fin 3 → ℝ))).1 x).1.1 = 0 := by
    filter_upwards [hae] with x hx
    rw [hx]
  rw [monopoleSign_eq_one_iff_of_reducible _ ⟨contMDiff_torusFrame 2, torusFrame_ne_zero 2⟩ _ hc]
  obtain ⟨a, ha, h1, h2, h3⟩ :=
    isSpectralFlow_linearizationOperator_torusFrame.exists_isGapLevel_left zero_lt_one
  have hD : linearizationOperator (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2)
      (fun _ => 0)
      (fun x => ((torusConstJet (d := 3) ((0, 0) : ℍ[ℝ] × (Fin 3 → ℝ))).1 x).1.2) =
      linearizationOperator (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2)
        (fun _ => (0 : ℝ) • (1 : ℍ[ℝ])) (fun _ => 0) := by
    unfold linearizationOperator
    rw [linearization_congr_ae (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2)
      (ψ' := fun _ => (0 : ℝ) • (1 : ℍ[ℝ])) (a' := fun _ => 0) ?_ ?_]
    · exact ae_of_all _ fun x => (zero_smul ℝ (1 : ℍ[ℝ])).symm
    · filter_upwards [hae] with x hx
      rw [hx]
  rw [hD]
  exact ⟨a, ha, h1, h2, h3⟩

/-- On the flat three-torus with the spin-c structure of the third coordinate field, the
constant configuration with a real spinor `t` and the base gauge field is a monopole for the
perturbation `s • θ⁰ ∧ θ¹` exactly when `s = t² / 4`. -/
theorem isMonopole_frameTwoForm_torusConstJet_smul_iff (t s : ℝ) :
    IsMonopole (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2)
        (frameTwoForm isLocalFrameOn_torusFrame fun _ => ![0, 0, s])
        (torusConstJet ((t • (1 : ℍ[ℝ]), 0) : ℍ[ℝ] × (Fin 3 → ℝ))) ↔ s = t ^ 2 / 4 := by
  have hne : (ae (haar 3)).NeBot := ae_neBot.mpr (IsProbabilityMeasure.ne_zero _)
  have hae : ∀ᵐ q ∂haar 3,
      ((torusConstJet (d := 3) ((t • (1 : ℍ[ℝ]), 0) : ℍ[ℝ] × (Fin 3 → ℝ))).1 q).1 =
        ((t : ℍ[ℝ]), 0) := by
    have h := torusConstJet_ae (d := 3) ((t • (1 : ℍ[ℝ]), 0) : ℍ[ℝ] × (Fin 3 → ℝ))
    rw [ae_frameVolume_torusFrame] at h
    filter_upwards [h] with q hq
    rw [hq]
    refine Prod.ext ?_ rfl
    ext <;> simp
  rw [isMonopole_torusFrame_const_iff _ hae]
  constructor
  · rintro ⟨-, h⟩
    obtain ⟨q, hq⟩ := h.exists
    have h2 := hq 2
    rw [frameTwoForm_apply_succ] at h2
    simp [imQ_imI, imQ_imJ, imQ_imK] at h2
    linarith
  · rintro rfl
    refine ⟨clifford_zero_left _, ae_of_all _ fun q k => ?_⟩
    rw [frameTwoForm_apply_succ]
    fin_cases k <;> simp [imQ_imI, imQ_imJ, imQ_imK]
    ring

/-- On the flat three-torus the constant configuration with a real spinor `t` and the base gauge
field is irreducible exactly when `t ≠ 0`. -/
theorem isIrreducible_torusConstJet_smul_iff (t : ℝ) :
    IsIrreducible (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2)
        (torusConstJet ((t • (1 : ℍ[ℝ]), 0) : ℍ[ℝ] × (Fin 3 → ℝ))) ↔ t ≠ 0 := by
  have hne : (ae (haar 3)).NeBot := ae_neBot.mpr (IsProbabilityMeasure.ne_zero _)
  have hae := torusConstJet_ae (d := 3) ((t • (1 : ℍ[ℝ]), 0) : ℍ[ℝ] × (Fin 3 → ℝ))
  rw [ae_frameVolume_torusFrame] at hae
  rw [isIrreducible_torusFrame_iff _ ⟨contMDiff_torusFrame 2, torusFrame_ne_zero 2⟩]
  constructor
  · rintro h rfl
    refine h ?_
    filter_upwards [hae] with q hq
    rw [hq, zero_smul]
  · intro ht h0
    obtain ⟨q, h1, h2⟩ := (h0.and hae).exists
    rw [h2] at h1
    have h3 := congrArg (fun x : ℍ[ℝ] => x.re) h1
    simp at h3
    exact ht h3

/-- **Non-degenerate monopoles on a closed manifold.**  On the flat three-torus the constant
configuration with a real spinor `t`, `0 < |t| ≤ 1`, and the base gauge field is non-degenerate
for the perturbation `(t² / 4) • θ⁰ ∧ θ¹`: it is a monopole for it, it is irreducible, and its
operator is injective on `L²_1` and onto the square integrable classes, being invertible on
every Fourier mode with an inverse that gains a derivative. -/
theorem isNondegenerate_torusConstJet_smul {t : ℝ} (ht : |t| ≤ 1) (ht0 : t ≠ 0) :
    IsNondegenerate (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2)
      (frameTwoForm isLocalFrameOn_torusFrame fun _ => ![0, 0, t ^ 2 / 4])
      (torusConstJet ((t • (1 : ℍ[ℝ]), 0) : ℍ[ℝ] × (Fin 3 → ℝ))) := by
  have hae := torusConstJet_ae (d := 3) ((t • (1 : ℍ[ℝ]), 0) : ℍ[ℝ] × (Fin 3 → ℝ))
  have hL : linearization (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2)
      (fun x => ((torusConstJet (d := 3) ((t • (1 : ℍ[ℝ]), 0) : ℍ[ℝ] × (Fin 3 → ℝ))).1 x).1.1)
      (fun x => ((torusConstJet (d := 3) ((t • (1 : ℍ[ℝ]), 0) : ℍ[ℝ] × (Fin 3 → ℝ))).1 x).1.2) =
      linearization (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2)
        (fun _ => t • (1 : ℍ[ℝ])) (fun _ => 0) := by
    refine linearization_congr_ae _ _ ?_ ?_
    · filter_upwards [hae] with x hx
      rw [hx]
    · filter_upwards [hae] with x hx
      rw [hx]
  unfold IsNondegenerate
  rw [hL]
  refine ⟨(isMonopole_frameTwoForm_torusConstJet_smul_iff t _).2 rfl,
    (isIrreducible_torusConstJet_smul_iff t).2 ht0, ?_, le_antisymm ?_ ?_⟩
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro J hJ
    have h := linearization_torusFrame_eq_smul_iff (μ := 0) ht (by simp) J
    rw [zero_smul] at h
    obtain ⟨p, rfl, hp⟩ := h.mp hJ
    rw [zero_smul] at hp
    have hp0 : p = 0 :=
      eq_zero_of_torusPotential_eq_zero ht0 ((torusPotential_smul_one t p).trans hp)
    rw [hp0]
    refine frameSobolevJets_eq_zero_of_fst_ae_eq_zero _ _ ?_
    filter_upwards [torusConstJet_ae (d := 3) (0 : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)] with q hq
    rw [hq]
  · rintro γ ⟨J, rfl⟩
    rw [mem_squareIntegrableGerms_iff]
    refine ⟨fun q => torusSymbolCLM (t • (1 : ℍ[ℝ])) 0 (J.1 q),
      (torusSymbolCLM (t • (1 : ℍ[ℝ])) 0).comp_memLp' (Lp.memLp J.1), ?_⟩
    rw [linearization_eq_of_ae_eq _ _ _ _ J (ae_of_all _ fun _ => rfl)]
    congr 1
    funext q
    exact (torusSymbolCLM_apply q _ _ _).symm
  · intro γ hγ
    obtain ⟨g, hg, rfl⟩ := (mem_squareIntegrableGerms_iff _ γ).mp hγ
    have hg' : MemLp g 2 (haar 3) := by
      rwa [frameVolume_torusFrame_eq_haar] at hg
    obtain ⟨J, hJ⟩ := exists_frameSobolevJets_linearizationSymbol_torusFrame_eq ht ht0 hg'
    refine ⟨J, ?_⟩
    rw [linearization_eq_of_ae_eq _ _ _ _ J (ae_of_all _ fun _ => rfl)]
    exact Germ.coe_eq.mpr hJ

/-- **The non-degenerate ones among the constant configurations of a closed manifold.**  On the
flat three-torus the constant configuration with a real spinor `t`, `|t| ≤ 1`, and the base
gauge field is non-degenerate for the perturbation `s • θ⁰ ∧ θ¹` exactly when `t ≠ 0`, that is
when it is irreducible, and `s = t² / 4`, that is when it is a monopole for this
perturbation. -/
theorem isNondegenerate_torusConstJet_smul_iff {t : ℝ} (ht : |t| ≤ 1) (s : ℝ) :
    IsNondegenerate (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2)
      (frameTwoForm isLocalFrameOn_torusFrame fun _ => ![0, 0, s])
      (torusConstJet ((t • (1 : ℍ[ℝ]), 0) : ℍ[ℝ] × (Fin 3 → ℝ))) ↔ t ≠ 0 ∧ s = t ^ 2 / 4 := by
  constructor
  · intro h
    refine ⟨?_, (isMonopole_frameTwoForm_torusConstJet_smul_iff t s).1 h.1⟩
    rintro rfl
    rw [zero_smul] at h
    exact not_isNondegenerate_torusConstJet_zero _ 0 h
  · rintro ⟨ht0, rfl⟩
    exact isNondegenerate_torusConstJet_smul ht ht0

/-- The constant configuration of the flat three-torus with spinor `1` and the base gauge field
is non-degenerate for the perturbation `(1 / 4) • θ⁰ ∧ θ¹`, of which it is a monopole. -/
theorem isNondegenerate_torusConstJet_one :
    IsNondegenerate (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2)
      (frameTwoForm isLocalFrameOn_torusFrame fun _ => ![0, 0, 1 / 4])
      (torusConstJet ((1, 0) : ℍ[ℝ] × (Fin 3 → ℝ))) := by
  have h := isNondegenerate_torusConstJet_smul (t := 1) (by simp) one_ne_zero
  rw [one_smul] at h
  have hη : (fun _ : FlatTorus 3 => ![0, 0, (1 : ℝ) ^ 2 / 4]) = fun _ => ![0, 0, 1 / 4] := by
    norm_num
  rwa [hη] at h

/-- **Non-degeneracy belongs to the monopoles of one perturbation.**  The constant configuration
of the flat three-torus with spinor `1` and the base gauge field, whose operator is invertible
from `L²_1` to the square integrable classes, is not non-degenerate for the unperturbed
equations: it does not solve them. -/
theorem not_isNondegenerate_zero_torusConstJet_one :
    ¬ IsNondegenerate (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) 0
      (torusConstJet ((1, 0) : ℍ[ℝ] × (Fin 3 → ℝ))) := by
  intro h
  have hae : ∀ᵐ q ∂haar 3,
      ((torusConstJet (d := 3) ((1, 0) : ℍ[ℝ] × (Fin 3 → ℝ))).1 q).1 = ((1 : ℍ[ℝ]), 0) := by
    have h' := torusConstJet_ae (d := 3) ((1, 0) : ℍ[ℝ] × (Fin 3 → ℝ))
    rw [ae_frameVolume_torusFrame] at h'
    filter_upwards [h'] with q hq
    rw [hq]
  exact one_ne_zero ((isMonopole_zero_torusFrame_const_iff hae).1 h.1)

/-- **The unperturbed equations on a closed manifold**, the case `η = 0` of the source's
Definition (II, 4.2).  On the flat three-torus with the spin-c structure of the third
coordinate field no configuration is non-degenerate for the unperturbed equations: by the
Weitzenböck argument the spinor of every solution vanishes almost everywhere, so every
solution is reducible. -/
theorem not_isNondegenerate_zero_torusFrame
    (c : Configuration (isLocalFrameOn_torusFrame (d := 3))) :
    ¬ IsNondegenerate (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) 0 c := by
  intro h
  have hη : ∀ᵐ q ∂haar 3, ∀ k,
      (0 : (q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 2]→L[ℝ] ℝ) q
        ![torusFrame (k + 1) q, torusFrame (k + 2) q] = ![0, 0, (0 : ℝ)] k :=
    ae_of_all _ fun q k => by fin_cases k <;> simp
  have hpar := IsMonopole.ae_parallel_torusFrame hη h.1
  refine not_isNondegenerate_of_ae_eq_zero _ _ _ c ?_ h
  rw [ae_frameVolume_torusFrame]
  filter_upwards [hpar] with q hq
  obtain ⟨-, h1, h2, h3⟩ := hq
  have hsq : ((c.1 q).1.1.re ^ 2 + (c.1 q).1.1.imI ^ 2 + (c.1 q).1.1.imJ ^ 2 +
      (c.1 q).1.1.imK ^ 2) ^ 2 = 0 := by
    have hid : ((c.1 q).1.1.re ^ 2 + (c.1 q).1.1.imI ^ 2 + (c.1 q).1.1.imJ ^ 2 +
        (c.1 q).1.1.imK ^ 2) ^ 2 =
        ((c.1 q).1.1.re ^ 2 - (c.1 q).1.1.imI ^ 2 - (c.1 q).1.1.imJ ^ 2 +
          (c.1 q).1.1.imK ^ 2) ^ 2 +
        4 * ((c.1 q).1.1.imI * (c.1 q).1.1.imK + (c.1 q).1.1.re * (c.1 q).1.1.imJ) ^ 2 +
        4 * ((c.1 q).1.1.imJ * (c.1 q).1.1.imK - (c.1 q).1.1.re * (c.1 q).1.1.imI) ^ 2 := by
      ring
    rw [hid, h1, h2, h3]
    ring
  have hn : normSq (c.1 q).1.1 = 0 := by
    rw [normSq_def']
    exact (pow_eq_zero_iff two_ne_zero).mp hsq
  exact normSq_eq_zero.mp hn

/-- The operator is formally self-adjoint on a closed manifold, the flat three-torus, for the
spin-c structure of every nowhere vanishing vector field `u`, whose direction need not be
constant, and every configuration. -/
theorem linearization_torusFrame_formally_selfAdjoint
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ)
    (u : (x : FlatTorus 3) → TangentSpace (𝓡 3) x) (hu : ∀ y, u y ≠ 0)
    (ψ : FlatTorus 3 → ℍ[ℝ]) (a : FlatTorus 3 → Fin 3 → ℝ)
    {F F' : FlatTorus 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ}
    (hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) ∞ F)
    (hF' : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) ∞ F')
    (J J' : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he))
    (hJ : IsJetOf he J F) (hJ' : IsJetOf he J' F')
    {g g' : FlatTorus 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ}
    (hg : linearization he u ψ a J =
      ((g : FlatTorus 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
        (ae (frameVolume (torusFrame (d := 3)))).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)))
    (hg' : linearization he u ψ a J' =
      ((g' : FlatTorus 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
        (ae (frameVolume (torusFrame (d := 3)))).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ))) :
    ∫ x, (tripleInner (direction he u x) (g x) (F' x) -
      tripleInner (direction he u x) (F x) (g' x)) ∂frameVolume (torusFrame (d := 3)) = 0 := by
  exact linearization_formally_selfAdjoint he u hu ψ a hF hF'
    (HasCompactSupport.of_compactSpace F') J J' hJ hJ' hg hg'

end Torus

section TorusHessian

open Manifold.FlatTorus

/-- **The differential of the equations is orthogonal to the gauge orbit**, on a closed
manifold.  On the flat three-torus, at the constant configuration with a real spinor `t` and
the base gauge field, the image of the differential `F` of the equations is orthogonal to the
infinitesimal gauge action `G`, for pairs and functions of class `L²_1`
(`SeibergWitten.IsSliceOrthogonal`): the integral of `⟨F x, G f'⟩` vanishes. -/
theorem isSliceOrthogonal_torusFrame (t : ℝ) :
    IsSliceOrthogonal (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2)
      (fun _ => t • (1 : ℍ[ℝ])) (fun _ => 0) := by
  intro J J' g g' hJ hJ' hg hg'
  have h1 : ∀ᵐ q ∂frameVolume (torusFrame (d := 3)), g q =
      linearizationSymbol (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) q
        (t • (1 : ℍ[ℝ])) 0 (J.1 q) := by
    have h := Germ.coe_eq.mp ((linearization_eq_of_ae_eq _ _ _ _ J (F := fun q => J.1 q)
      (ae_of_all _ fun _ => rfl)).symm.trans hg)
    filter_upwards [h] with q hq
    exact hq.symm
  have h2 : ∀ᵐ q ∂frameVolume (torusFrame (d := 3)), g' q =
      linearizationSymbol (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) q
        (t • (1 : ℍ[ℝ])) 0 (J'.1 q) := by
    have h := Germ.coe_eq.mp ((linearization_eq_of_ae_eq _ _ _ _ J' (F := fun q => J'.1 q)
      (ae_of_all _ fun _ => rfl)).symm.trans hg')
    filter_upwards [h] with q hq
    exact hq.symm
  have hae := ae_frameVolume_torusFrame_eq_ae_haar (d := 3)
  have key := integralZero_tripleDot_linearizationSymbol_torusFrame t J J'
    (by rw [← hae]; exact hJ) (by rw [← hae]; exact hJ')
  rw [← key.2, ← frameVolume_torusFrame_eq_haar]
  refine integral_congr_ae ?_
  filter_upwards [h1, h2] with q hq hq'
  rw [hq, hq']

/-- **The source's definition of non-degeneracy back**, Definition (II, 4.2) and Lemma (II, 4.4)
of the source on a closed manifold.  On the flat three-torus take the constant configuration
with a real spinor `t`, `|t| ≤ 1`, and the base gauge field, a monopole of the perturbation
`(t² / 4) θ⁰ ∧ θ¹` which is irreducible for `t ≠ 0`.  The configuration is non-degenerate for
this perturbation, that is it is irreducible and its operator `T` is invertible from `L²_1` to
the square integrable classes, exactly when its Hessian, the restriction of the differential
`F` of the equations to the kernel of `G^*` in `L²_1`, is a bijection onto the kernel of `G^*`
in the square integrable pairs (`SeibergWitten.IsHessianBijective`).  Both hold exactly for
`t ≠ 0`. -/
theorem isNondegenerate_torusConstJet_smul_iff_isHessianBijective {t : ℝ} (ht : |t| ≤ 1) :
    IsNondegenerate (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2)
      (frameTwoForm isLocalFrameOn_torusFrame fun _ => ![0, 0, t ^ 2 / 4])
      (torusConstJet ((t • (1 : ℍ[ℝ]), 0) : ℍ[ℝ] × (Fin 3 → ℝ))) ↔
    IsHessianBijective (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2)
      (fun _ => t • (1 : ℍ[ℝ])) (fun _ => 0) := by
  have hae := torusConstJet_ae (d := 3) ((t • (1 : ℍ[ℝ]), 0) : ℍ[ℝ] × (Fin 3 → ℝ))
  have hL : linearization (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2)
      (fun x => ((torusConstJet (d := 3) ((t • (1 : ℍ[ℝ]), 0) : ℍ[ℝ] × (Fin 3 → ℝ))).1 x).1.1)
      (fun x => ((torusConstJet (d := 3) ((t • (1 : ℍ[ℝ]), 0) : ℍ[ℝ] × (Fin 3 → ℝ))).1 x).1.2) =
      linearization (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2)
        (fun _ => t • (1 : ℍ[ℝ])) (fun _ => 0) := by
    refine linearization_congr_ae _ _ ?_ ?_
    · filter_upwards [hae] with x hx
      rw [hx]
    · filter_upwards [hae] with x hx
      rw [hx]
  have e1 : IsHessianBijective (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2)
      (fun x => ((torusConstJet (d := 3) ((t • (1 : ℍ[ℝ]), 0) : ℍ[ℝ] × (Fin 3 → ℝ))).1 x).1.1)
      (fun x => ((torusConstJet (d := 3) ((t • (1 : ℍ[ℝ]), 0) : ℍ[ℝ] × (Fin 3 → ℝ))).1 x).1.2) ↔
      IsHessianBijective (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2)
        (fun _ => t • (1 : ℍ[ℝ])) (fun _ => 0) := by
    unfold IsHessianBijective
    rw [hL]
  have e2 : IsSliceOrthogonal (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2)
      (fun x => ((torusConstJet (d := 3) ((t • (1 : ℍ[ℝ]), 0) : ℍ[ℝ] × (Fin 3 → ℝ))).1 x).1.1)
      (fun x => ((torusConstJet (d := 3) ((t • (1 : ℍ[ℝ]), 0) : ℍ[ℝ] × (Fin 3 → ℝ))).1 x).1.2) ↔
      IsSliceOrthogonal (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2)
        (fun _ => t • (1 : ℍ[ℝ])) (fun _ => 0) := by
    unfold IsSliceOrthogonal
    rw [hL]
  constructor
  · intro hN
    exact e1.mp (IsNondegenerate.isHessianBijective _ _ _ hN
      (e2.mpr (isSliceOrthogonal_torusFrame t)))
  · intro H
    by_cases ht0 : t = 0
    · exfalso
      subst ht0
      have : (ae (frameVolume (torusFrame (d := 3)))).NeBot :=
        ae_neBot.mpr frameVolume_torusFrame_ne_zero
      obtain ⟨K, -, huniq⟩ := H (fun _ => 0) MemLp.zero' (ae_of_all _ fun _ => rfl)
        (fun J' g' _ _ => by simp [tripleDot])
      have hae1 := torusConstJet_ae (d := 3) (((1 : ℍ[ℝ]), 0, 0) : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)
      have P0 := huniq 0 ⟨by
        filter_upwards [Lp.coeFn_zero ((ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) ×
          (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) 2 (frameVolume (torusFrame (d := 3)))] with q hq
        rw [Submodule.coe_zero, hq]
        rfl, by
        rw [map_zero]
        rfl⟩
      have P1 := huniq (torusConstJet (((1 : ℍ[ℝ]), 0, 0) : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) ⟨by
        filter_upwards [hae1] with q hq
        rw [hq], by
        rw [linearization_eq_of_ae_eq _ _ _ _ _ hae1]
        apply Germ.coe_eq.mpr
        refine ae_of_all _ fun q => ?_
        show linearizationSymbol isLocalFrameOn_torusFrame (torusFrame 2) q ((0 : ℝ) • 1) 0
          (((1 : ℍ[ℝ]), 0, 0), 0) = 0
        rw [linearizationSymbol_torusFrame]
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · simp
        · funext k
          simp [quadraticPolar_eq, spinorInner, spinorSMul, clifford]
        · simp [spinorInner, spinorSMul]⟩
      have h2 : torusConstJet (d := 3) (((1 : ℍ[ℝ]), 0, 0) : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) = 0 :=
        P1.trans P0.symm
      rw [h2] at hae1
      have h4 := Lp.coeFn_zero ((ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) 2
        (frameVolume (torusFrame (d := 3)))
      obtain ⟨x, hx3, hx4⟩ := (hae1.and h4).exists
      rw [Submodule.coe_zero, hx4] at hx3
      have h5 := congrArg (fun q : (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) ×
        (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) => q.1.1.re) hx3
      simp at h5
    · exact isNondegenerate_torusConstJet_smul ht ht0

end TorusHessian

section TorusGauge

open Manifold.FlatTorus

/-- The action of a measurable complex function of modulus one preserves the square integrable
classes. -/
theorem germRotation_mem_squareIntegrableGerms {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {z : X → ℂ} (hzm : AEStronglyMeasurable z μ) (hz : ∀ᵐ x ∂μ, ‖z x‖ = 1)
    {g : (ae μ).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)}
    (hg : g ∈ squareIntegrableGerms μ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) :
    germRotation μ z g ∈ squareIntegrableGerms μ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) := by
  obtain ⟨f, rfl⟩ := hg
  have hm := memLp_gaugeRotation hzm hz (Lp.memLp f)
  refine ⟨hm.toLp _, ?_⟩
  show _ = germRotation μ z ((fun x => f x : X → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    (ae μ).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ))
  rw [germRotation_coe]
  apply Germ.coe_eq.mpr
  filter_upwards [hm.coeFn_toLp] with x hx
  rw [LinearMap.id_apply, hx]

/-- The action of the gauge transformation `γ` of the flat three-torus on classes of triples
`(φ, b, f)`, for the spin-c structure of the third coordinate field: the spinor is multiplied
by the complex conjugate of `γ`, which is `γ⁻¹` where `γ` has modulus one, and the one-form and
the function are kept. -/
noncomputable def torusGaugeGermAction (γ : FlatTorus 3 → ℂ) :
    (ae (frameVolume (torusFrame (d := 3)))).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) →ₗ[ℝ]
      (ae (frameVolume (torusFrame (d := 3)))).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :=
  germRotation (frameVolume (torusFrame (d := 3))) fun x => conj (γ x)

/-- **Gauge covariance of the operator on the flat three-torus.**  Let the gauge transformation
`γ` carry the configuration `c = (ψ, A)` to `c' = (γ⁻¹ ψ, A + 2 γ⁻¹ dγ)`, for the spin-c
structure of the third coordinate field, and let `t` be real.  For every element `J` of `L²_1`
there is an element `J'` of `L²_1` whose class is `γ⁻¹` times the class of `J` and whose image
under the operator of `(t γ⁻¹ ψ, A + 2 γ⁻¹ dγ)` is `γ⁻¹` times the image of `J` under the
operator of `(t ψ, A)`.  Here `γ⁻¹` acts on classes of triples through its conjugate, the two
being equal almost everywhere. -/
theorem exists_frameSobolevJets_linearization_gaugeCarries
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ)
    {γ : FlatTorus 3 → ℂ} {c c' : Configuration he} (hγ : IsGaugeTransformation he γ)
    (h : GaugeCarries he (torusFrame 2) γ c c') (t : ℝ)
    (J : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he)) :
    ∃ J' : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he),
      sobolevInclusion he (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) J' =
        torusGaugeGermAction γ (sobolevInclusion he (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) J) ∧
      linearization he (torusFrame 2) (fun x => t • (c'.1 x).1.1) (fun x => (c'.1 x).1.2) J' =
        torusGaugeGermAction γ
          (linearization he (torusFrame 2) (fun x => t • (c.1 x).1.1) (fun x => (c.1 x).1.2)
            J) := by
  unfold torusGaugeGermAction
  obtain ⟨J', h1, h2⟩ := exists_frameSobolevJets_linearizationSymbol_isGaugeImage hγ h.2.2 t J
  refine ⟨J', ?_, ?_⟩
  · rw [sobolevInclusion_eq_of_ae_eq he J' (F := fun x => J'.1 x)
        (Eventually.of_forall fun _ => rfl),
      sobolevInclusion_eq_of_ae_eq he J (F := fun x => J.1 x)
        (Eventually.of_forall fun _ => rfl), germRotation_coe]
    exact Germ.coe_eq.mpr h1
  · rw [linearization_eq_of_ae_eq he _ _ _ J' (F := fun x => J'.1 x)
        (Eventually.of_forall fun _ => rfl),
      linearization_eq_of_ae_eq he _ _ _ J (F := fun x => J.1 x)
        (Eventually.of_forall fun _ => rfl), germRotation_coe]
    exact Germ.coe_eq.mpr h2

/-- **Gauge covariance of the spectrum on the flat three-torus.**  If the gauge transformation
`γ` carries the configuration `c` to `c'`, then for every point `t` of the paths used for the
signs and every real `μ` the eigenvectors for `μ` of the operator of `c'` at `t` are the
eigenvectors of the operator of `c` at `t` multiplied by `γ⁻¹`. -/
theorem eigenspace_linearizationPath_gaugeCarries
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ)
    {γ : FlatTorus 3 → ℂ} {c c' : Configuration he} (hγ : IsGaugeTransformation he γ)
    (h : GaugeCarries he (torusFrame 2) γ c c') (t μ : ℝ) :
    SpectralFlow.eigenspace (linearizationPath he (torusFrame 2) c' t) μ =
      (SpectralFlow.eigenspace (linearizationPath he (torusFrame 2) c t) μ).map
        (torusGaugeGermAction γ) := by
  unfold torusGaugeGermAction linearizationPath
  have key : ∀ {γ : FlatTorus 3 → ℂ} {c c' : Configuration he}, IsGaugeTransformation he γ →
      GaugeCarries he (torusFrame 2) γ c c' →
      ∀ g ∈ SpectralFlow.eigenspace (linearizationOperator he (torusFrame 2)
        (fun x => t • (c.1 x).1.1) (fun x => (c.1 x).1.2)) μ,
      germRotation (frameVolume (torusFrame (d := 3))) (fun x => conj (γ x)) g ∈
        SpectralFlow.eigenspace (linearizationOperator he (torusFrame 2)
          (fun x => t • (c'.1 x).1.1) (fun x => (c'.1 x).1.2)) μ := by
    intro γ c c' hγ h g hg
    obtain ⟨J, rfl, hJ⟩ := (mem_eigenspace_linearizationOperator he _ _ _ μ g).mp hg
    obtain ⟨J', h1, h2⟩ := exists_frameSobolevJets_linearization_gaugeCarries he hγ h t J
    unfold torusGaugeGermAction at h1 h2
    refine (mem_eigenspace_linearizationOperator he _ _ _ μ _).mpr ⟨J', h1, ?_⟩
    rw [h2, hJ, map_smul, h1]
  have hinv : ∀ᵐ x ∂frameVolume (torusFrame (d := 3)), conj (γ x) * γ x = 1 := by
    filter_upwards [hγ.2] with x hx
    rw [mul_comm, Complex.mul_conj', hx]
    norm_num
  obtain ⟨hγ', h'⟩ := isGaugeImage_conj_torusFrame hγ h.2.2
  have h' : GaugeCarries he (torusFrame 2) (fun x => conj (γ x)) c' c := ⟨hγ', h.2.1, h'⟩
  apply le_antisymm
  · intro g hg
    have h1 := key hγ' h' g hg
    simp only [Complex.conj_conj] at h1
    exact ⟨_, h1, germRotation_germRotation
      (hinv.mono fun x hx => by rw [mul_comm]; exact hx) g⟩
  · rintro _ ⟨g, hg, rfl⟩
    exact key hγ h g hg

/-- **The sign of a configuration of the flat three-torus is gauge invariant.**  If a gauge
transformation carries the configuration `c` to `c'`, for the spin-c structure of the third
coordinate field, the two configurations have the same sign: the operators along the two paths
are conjugate, so the paths have the same spectral flows. -/
theorem monopoleSign_eq_of_gaugeCarries
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ)
    {γ : FlatTorus 3 → ℂ} {c c' : Configuration he} (hγ : IsGaugeTransformation he γ)
    (h : GaugeCarries he (torusFrame 2) γ c c') :
    monopoleSign he (torusFrame 2) c' = monopoleSign he (torusFrame 2) c := by
  have hinv : ∀ᵐ x ∂frameVolume (torusFrame (d := 3)), conj (γ x) * γ x = 1 := by
    filter_upwards [hγ.2] with x hx
    rw [mul_comm, Complex.mul_conj', hx]
    norm_num
  have hiff : ∀ n : ℤ,
      SpectralFlow.IsSpectralFlow (linearizationPath he (torusFrame 2) c') 0 1 n ↔
        SpectralFlow.IsSpectralFlow (linearizationPath he (torusFrame 2) c) 0 1 n := fun n =>
    SpectralFlow.isSpectralFlow_iff_of_eigenspace_eq_map
      (germRotationEquiv (frameVolume (torusFrame (d := 3))) (fun x => conj (γ x)) γ hinv)
      (fun t μ => eigenspace_linearizationPath_gaugeCarries he hγ h t μ)
  have h1 : monopoleSign he (torusFrame 2) c' = 1 ↔ monopoleSign he (torusFrame 2) c = 1 := by
    rw [monopoleSign_eq_one_iff, monopoleSign_eq_one_iff]
    exact and_congr_right' (and_congr_right' (exists_congr fun n => and_congr_left' (hiff n)))
  rcases monopoleSign_eq_one_or_neg_one he (torusFrame 2) c with hc | hc
  · rw [hc, h1.mpr hc]
  · rcases monopoleSign_eq_one_or_neg_one he (torusFrame 2) c' with hc' | hc'
    · rw [h1.mp hc'] at hc
      norm_num at hc
    · rw [hc, hc']

/-- Non-degeneracy passes along a gauge transformation of the flat three-torus: the gauge
group preserves the monopoles of a perturbation and the irreducible configurations, and the
operators of `c` and of `γ · c` are conjugate under the action of `γ⁻¹`, which preserves
`L²_1` and the square integrable classes. -/
theorem IsNondegenerate.of_gaugeCarries
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ)
    {η : (q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 2]→L[ℝ] ℝ}
    {γ : FlatTorus 3 → ℂ} {c c' : Configuration he} (hγ : IsGaugeTransformation he γ)
    (h : GaugeCarries he (torusFrame 2) γ c c')
    (hc : IsNondegenerate he (torusFrame 2) η c) : IsNondegenerate he (torusFrame 2) η c' := by
  have hinv : ∀ᵐ x ∂frameVolume (torusFrame (d := 3)), conj (γ x) * γ x = 1 := by
    filter_upwards [hγ.2] with x hx
    rw [mul_comm, Complex.mul_conj', hx]
    norm_num
  have hinv' : ∀ᵐ x ∂frameVolume (torusFrame (d := 3)), γ x * conj (γ x) = 1 :=
    hinv.mono fun x hx => by rw [mul_comm]; exact hx
  obtain ⟨hγ', h'⟩ := isGaugeImage_conj_torusFrame hγ h.2.2
  have h' : GaugeCarries he (torusFrame 2) (fun x => conj (γ x)) c' c := ⟨hγ', h.2.1, h'⟩
  -- the two intertwining relations, at `t = 1`
  have k1 : ∀ J, ∃ J', sobolevInclusion he (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) J' =
        germRotation (frameVolume (torusFrame (d := 3))) (fun x => conj (γ x))
          (sobolevInclusion he (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) J) ∧
      linearization he (torusFrame 2) (fun x => (c'.1 x).1.1) (fun x => (c'.1 x).1.2) J' =
        germRotation (frameVolume (torusFrame (d := 3))) (fun x => conj (γ x))
          (linearization he (torusFrame 2) (fun x => (c.1 x).1.1) (fun x => (c.1 x).1.2) J) := by
    intro J
    have := exists_frameSobolevJets_linearization_gaugeCarries he hγ h 1 J
    unfold torusGaugeGermAction at this
    simpa only [one_smul] using this
  have k2 : ∀ J', ∃ J, sobolevInclusion he (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) J =
        germRotation (frameVolume (torusFrame (d := 3))) γ
          (sobolevInclusion he (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) J') ∧
      linearization he (torusFrame 2) (fun x => (c.1 x).1.1) (fun x => (c.1 x).1.2) J =
        germRotation (frameVolume (torusFrame (d := 3))) γ
          (linearization he (torusFrame 2) (fun x => (c'.1 x).1.1) (fun x => (c'.1 x).1.2)
            J') := by
    intro J'
    have := exists_frameSobolevJets_linearization_gaugeCarries he hγ' h' 1 J'
    unfold torusGaugeGermAction at this
    simpa only [one_smul, Complex.conj_conj] using this
  have hγm : AEStronglyMeasurable γ (frameVolume (torusFrame (d := 3))) := hγ.1.memLp.1
  have hγ'm : AEStronglyMeasurable (fun x => conj (γ x)) (frameVolume (torusFrame (d := 3))) :=
    hγ'.1.memLp.1
  obtain ⟨hmon, hirr, hinj, hrange⟩ := hc
  refine ⟨(GaugeEquivalent.isMonopole_iff_torusFrame η ⟨γ, h⟩).1 hmon,
    h.isIrreducible_iff_torusFrame.1 hirr, ?_, ?_⟩
  · refine (injective_iff_map_eq_zero _).mpr fun J' hJ' => ?_
    obtain ⟨J, e1, e2⟩ := k2 J'
    rw [hJ', map_zero] at e2
    have hJ0 : J = 0 := (injective_iff_map_eq_zero _).mp hinj J e2
    rw [hJ0, map_zero] at e1
    have e3 := congrArg (germRotation (frameVolume (torusFrame (d := 3)))
      (fun x => conj (γ x))) e1
    rw [map_zero, germRotation_germRotation hinv'] at e3
    exact sobolevInclusion_injective he (e3.symm.trans (map_zero _).symm)
  · apply le_antisymm
    · rintro _ ⟨J', rfl⟩
      obtain ⟨J, -, e2⟩ := k2 J'
      have hm : linearization he (torusFrame 2) (fun x => (c.1 x).1.1) (fun x => (c.1 x).1.2) J ∈
          squareIntegrableGerms (frameVolume (torusFrame (d := 3))) (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :=
        hrange ▸ LinearMap.mem_range_self _ J
      have hm2 := germRotation_mem_squareIntegrableGerms hγ'm hγ'.2 hm
      rwa [e2, germRotation_germRotation hinv'] at hm2
    · intro g hg
      have hm := germRotation_mem_squareIntegrableGerms hγm hγ.2 hg
      rw [← hrange] at hm
      obtain ⟨J, hJ⟩ := hm
      obtain ⟨J', -, e2⟩ := k1 J
      refine ⟨J', ?_⟩
      rw [e2, hJ, germRotation_germRotation hinv']

/-- **Non-degeneracy is gauge invariant on the flat three-torus**, the remark after
Definition (II, 4.2) of the source.  If a gauge transformation carries the configuration `c` to
`c'`, for the spin-c structure of the third coordinate field, then `c'` is non-degenerate for a
perturbation exactly when `c` is. -/
theorem isNondegenerate_iff_of_gaugeCarries
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ)
    {η : (q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 2]→L[ℝ] ℝ}
    {γ : FlatTorus 3 → ℂ} {c c' : Configuration he} (hγ : IsGaugeTransformation he γ)
    (h : GaugeCarries he (torusFrame 2) γ c c') :
    IsNondegenerate he (torusFrame 2) η c' ↔ IsNondegenerate he (torusFrame 2) η c := by
  obtain ⟨hγ', h'⟩ := isGaugeImage_conj_torusFrame hγ h.2.2
  exact ⟨fun hc => hc.of_gaugeCarries he hγ' ⟨hγ', h.2.1, h'⟩,
    fun hc => hc.of_gaugeCarries he hγ h⟩

/-- The gauge orbit of the constant configuration with spinor `1` and the base gauge field on
the flat three-torus: every configuration gauge equivalent to it is non-degenerate for the
perturbation `(1 / 4) • θ⁰ ∧ θ¹` and has the sign `1`. -/
theorem isNondegenerate_and_monopoleSign_of_gaugeEquivalent_torusConstJet_one
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ)
    {c' : Configuration he}
    (h : GaugeEquivalent he (torusFrame 2) (torusConstJet ((1, 0) : ℍ[ℝ] × (Fin 3 → ℝ))) c') :
    IsNondegenerate he (torusFrame 2) (frameTwoForm he fun _ => ![0, 0, 1 / 4]) c' ∧
      monopoleSign he (torusFrame 2) c' = 1 := by
  obtain ⟨γ, hc⟩ := h
  exact ⟨(isNondegenerate_iff_of_gaugeCarries he hc.1 hc).mpr isNondegenerate_torusConstJet_one,
    (monopoleSign_eq_of_gaugeCarries he hc.1 hc).trans monopoleSign_torusConstJet_one⟩

/-- **Monopoles of a closed manifold.**  On the flat three-torus with the spin-c structure of
the third coordinate field and the perturbation `(t² / 4) • θ⁰ ∧ θ¹`, `0 < |t| ≤ 1`, the
constant configuration with the real spinor `t` and the base gauge field is a monopole, and
every monopole of class `L²_1` is non-degenerate for this perturbation: it is gauge equivalent
to the constant one, which is irreducible with an invertible operator, and non-degeneracy
depends only on the gauge class. -/
theorem isNondegenerate_of_isMonopole_frameTwoForm_torusFrame
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ)
    {t : ℝ} (ht : t ≠ 0) (ht1 : |t| ≤ 1) :
    IsMonopole he (torusFrame 2) (frameTwoForm he fun _ => ![0, 0, t ^ 2 / 4])
        (torusConstJet ((t • (1 : ℍ[ℝ]), 0) : ℍ[ℝ] × (Fin 3 → ℝ))) ∧
      ∀ c : Configuration he,
        IsMonopole he (torusFrame 2) (frameTwoForm he fun _ => ![0, 0, t ^ 2 / 4]) c →
          IsNondegenerate he (torusFrame 2) (frameTwoForm he fun _ => ![0, 0, t ^ 2 / 4]) c := by
  have hae : ∀ᵐ q ∂haar 3,
      ((torusConstJet (d := 3) ((t • (1 : ℍ[ℝ]), 0) : ℍ[ℝ] × (Fin 3 → ℝ))).1 q).1 =
        ((t : ℍ[ℝ]), 0) := by
    have h := torusConstJet_ae (d := 3) ((t • (1 : ℍ[ℝ]), 0) : ℍ[ℝ] × (Fin 3 → ℝ))
    rw [ae_frameVolume_torusFrame] at h
    filter_upwards [h] with q hq
    rw [hq]
    refine Prod.ext ?_ rfl
    ext <;> simp
  refine ⟨?_, fun c hc => ?_⟩
  · refine (isMonopole_torusFrame_const_iff _ hae).2
      ⟨clifford_zero_left _, ae_of_all _ fun q k => ?_⟩
    rw [frameTwoForm_apply_succ]
    fin_cases k <;> simp [imQ_imI, imQ_imJ, imQ_imK]
    ring
  · obtain ⟨γ, hγ, hcar⟩ := exists_isGaugeImage_of_isMonopole_torusFrame ht
      (ae_of_all _ fun q k => frameTwoForm_apply_succ he _ q k) hc hae
    exact (isNondegenerate_iff_of_gaugeCarries he hγ
      ⟨hγ, ⟨contMDiff_torusFrame 2, torusFrame_ne_zero 2⟩, hcar⟩).1
      (isNondegenerate_torusConstJet_smul ht1 ht)

/-- **The sign of the monopoles of a closed manifold.**  On the flat three-torus with the
spin-c structure of the third coordinate field and the perturbation `(1 / 4) • θ⁰ ∧ θ¹`, every
monopole of class `L²_1` has the sign `+1`: it is gauge equivalent to the constant spinor `1`
with the base gauge field, along whose path the spectral flow is `-4`, and the sign depends only
on the gauge class. -/
theorem monopoleSign_of_isMonopole_frameTwoForm_torusFrame
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ)
    {c : Configuration he}
    (hc : IsMonopole he (torusFrame 2) (frameTwoForm he fun _ => ![0, 0, 1 / 4]) c) :
    monopoleSign he (torusFrame 2) c = 1 := by
  have hae : ∀ᵐ q ∂haar 3,
      ((torusConstJet (d := 3) ((1, 0) : ℍ[ℝ] × (Fin 3 → ℝ))).1 q).1 =
        (((1 : ℝ) : ℍ[ℝ]), 0) := by
    have h := torusConstJet_ae (d := 3) ((1, 0) : ℍ[ℝ] × (Fin 3 → ℝ))
    rw [ae_frameVolume_torusFrame] at h
    filter_upwards [h] with q hq
    rw [hq]
    refine Prod.ext ?_ rfl
    ext <;> simp
  have hη : (frameTwoForm he fun _ : FlatTorus 3 => ![0, 0, (1 : ℝ) / 4]) =
      frameTwoForm he fun _ => ![0, 0, (1 : ℝ) ^ 2 / 4] := by norm_num
  rw [hη] at hc
  obtain ⟨γ, hγ, hcar⟩ := exists_isGaugeImage_of_isMonopole_torusFrame one_ne_zero
    (ae_of_all _ fun q k => frameTwoForm_apply_succ he _ q k) hc hae
  exact (monopoleSign_eq_of_gaugeCarries he hγ
    ⟨hγ, ⟨contMDiff_torusFrame 2, torusFrame_ne_zero 2⟩, hcar⟩).symm.trans
    monopoleSign_torusConstJet_one

end TorusGauge

section Hyperbolic

/-- A value in a frame that is not flat.  In the frame
`∂/∂(x 0), exp (x 0) ∂/∂(x 1), ∂/∂(x 2)` of `Fin 3 → ℝ`, orthonormal for the product of the
hyperbolic plane with a line, with the spin-c structure of the third field, the operator of the
zero configuration is the flat expression in the derivatives along the frame plus terms of order
zero: `-(1/2) c(e 0) φ` on the spinor, from the spin connection, `b 1` in the third component of
the one-form, from `d e¹ = -e⁰ ∧ e¹`, and `2 b 0` in the function, from `div e 0 = -1`. -/
theorem linearization_expFrame_zero
    (he : IsLocalFrameOn 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) ∞ expFrame univ)
    (J : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he)) :
    linearization he (expFrame 2) (fun _ => 0) (fun _ => 0) J =
      ((fun x => (∑ i, imQ (Pi.single i 1) * ((J.1 x).2 i).1
            - (1 / 2 : ℝ) • (imQ (Pi.single 0 1) * (J.1 x).1.1),
          fun k => -(((J.1 x).2 (k + 1)).2.1 (k + 2) - ((J.1 x).2 (k + 2)).2.1 (k + 1))
            + (if k = 2 then (J.1 x).1.2.1 1 else 0) + 2 * ((J.1 x).2 k).2.2,
          -2 * ∑ i, ((J.1 x).2 i).2.1 i + 2 * (J.1 x).1.2.1 0) :
        (Fin 3 → ℝ) → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
        (ae (frameVolume expFrame)).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) := by
  rw [linearization_eq_of_ae_eq he _ _ _ J (F := fun x => J.1 x)
    (Eventually.of_forall fun _ => rfl)]
  congr 1
  funext x
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [linearizationSymbol, linearizationSpinor, dirac_expFrame, clifford, spinorSMul]
  · funext k
    fin_cases k
    · simp [linearizationSymbol, linearizationForm, quadraticPolar_apply, spinorInner, clifford,
        structureFunction_expFrame]
    · simp [linearizationSymbol, linearizationForm, quadraticPolar_apply, spinorInner, clifford,
        structureFunction_expFrame]
    · simp [linearizationSymbol, linearizationForm, quadraticPolar_apply, spinorInner, clifford,
        structureFunction_expFrame]
      ring
  · simp [linearizationSymbol, linearizationFunction, spinorInner, spinorSMul, frameDivergence,
      structureFunction_expFrame, Fin.sum_univ_three]
    ring

/-- The operator is formally self-adjoint in a frame that is not flat: for the frame
`∂/∂(x 0), exp (x 0) ∂/∂(x 1), ∂/∂(x 2)` of `Fin 3 → ℝ`, whose fields do not commute and whose
first field has divergence `-1`, for the spin-c structure of every nowhere vanishing vector field
and every configuration. -/
theorem linearization_expFrame_formally_selfAdjoint
    (he : IsLocalFrameOn 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) ∞ expFrame univ)
    (u : (x : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x) (hu : ∀ y, u y ≠ 0)
    (ψ : (Fin 3 → ℝ) → ℍ[ℝ]) (a : (Fin 3 → ℝ) → Fin 3 → ℝ)
    {F F' : (Fin 3 → ℝ) → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ}
    (hF : ContDiff ℝ ∞ F) (hF' : ContDiff ℝ ∞ F') (hc : HasCompactSupport F')
    (J J' : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he))
    (hJ : IsJetOf he J F) (hJ' : IsJetOf he J' F')
    {g g' : (Fin 3 → ℝ) → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ}
    (hg : linearization he u ψ a J =
      ((g : (Fin 3 → ℝ) → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
        (ae (frameVolume expFrame)).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)))
    (hg' : linearization he u ψ a J' =
      ((g' : (Fin 3 → ℝ) → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
        (ae (frameVolume expFrame)).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ))) :
    ∫ x, (tripleInner (direction he u x) (g x) (F' x) -
      tripleInner (direction he u x) (F x) (g' x)) ∂frameVolume expFrame = 0 := by
  exact linearization_formally_selfAdjoint he u hu ψ a
    (contMDiff_iff_contDiff.mpr hF) (contMDiff_iff_contDiff.mpr hF') hc J J' hJ hJ' hg hg'

end Hyperbolic

section GaugePointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- **Gauge covariance of the linearised operator at a point, for every frame and every nowhere
vanishing field.**  Let `z` be a complex number of modulus one and `θ` a real vector, standing
for the value of `γ⁻¹` and for the components of `γ⁻¹ dγ / i` of a gauge transformation `γ`, so
that the derivative of `γ⁻¹` along `e j` is `-i θ j z`.  The operator of the configuration
`(z ψ, A + 2 i θ)` on the jet of `(z φ, b, f)` is `z` times the operator of `(ψ, A)` on the jet
of `(φ, b, f)`.  The derivative of `z φ` along `e j` is `z dφ j + (-i θ j z) φ` plus the term
from the derivative of the complex structure, as in `SeibergWitten.dirac_spinorSMul`. -/
theorem linearizationSymbol_gaugeRotation (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (hu : ∀ y, u y ≠ 0) (x : M) {z : ℂ} (hz : ‖z‖ = 1)
    (θ : Fin 3 → ℝ) (ψ : ℍ[ℝ]) (a : Fin 3 → ℝ)
    (J : (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) :
    linearizationSymbol he u x (spinorSMul (direction he u x) z ψ) (a + (2 : ℝ) • θ)
        (gaugeRotation (direction he u x) z J.1,
          fun j => gaugeRotation (direction he u x) z (J.2 j)
            + (spinorSMul (direction he u x) (-Complex.I * θ j * z) J.1.1
                - z.im • (J.1.1 * frameDeriv e j (fun y => imQ (direction he u y)) x), 0, 0)) =
      gaugeRotation (direction he u x) z (linearizationSymbol he u x ψ a J) := by
  have hn := direction_sq_add_sq_add_sq he u (hu x)
  have hzz : z * conj z = 1 := by
    rw [Complex.mul_conj', hz]
    norm_num
  obtain ⟨⟨φ, b, f⟩, dJ⟩ := J
  -- the jet of the rotated triple, in components
  have hjet : (fun j => gaugeRotation (direction he u x) z (dJ j)
      + ((spinorSMul (direction he u x) (-Complex.I * θ j * z) φ
          - z.im • (φ * frameDeriv e j (fun y => imQ (direction he u y)) x), 0, 0) :
        ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) =
      fun j => (spinorSMul (direction he u x) z (dJ j).1
        + (spinorSMul (direction he u x) (-Complex.I * θ j * z) φ
          - z.im • (φ * frameDeriv e j (fun y => imQ (direction he u y)) x)), (dJ j).2) := by
    funext j
    refine Prod.ext rfl ?_
    simp [gaugeRotation_apply]
  dsimp only
  rw [hjet]
  -- the Dirac operator
  have hD : dirac he u x (a + (2 : ℝ) • θ) (spinorSMul (direction he u x) z φ)
      (fun j => spinorSMul (direction he u x) z (dJ j).1
        + (spinorSMul (direction he u x) (-Complex.I * θ j * z) φ
          - z.im • (φ * frameDeriv e j (fun y => imQ (direction he u y)) x))) =
      spinorSMul (direction he u x) z (dirac he u x a φ fun j => (dJ j).1) := by
    have e1 : (fun j => spinorSMul (direction he u x) z (dJ j).1
        + (spinorSMul (direction he u x) (-Complex.I * θ j * z) φ
          - z.im • (φ * frameDeriv e j (fun y => imQ (direction he u y)) x))) =
        (fun j => spinorSMul (direction he u x) (-Complex.I * θ j * z) φ)
          + (fun j => spinorSMul (direction he u x) z (dJ j).1
            - z.im • (φ * frameDeriv e j (fun y => imQ (direction he u y)) x)) := by
      funext j
      simp only [Pi.add_apply]
      abel
    have h1 := dirac_add he u x (a + (2 : ℝ) • θ) 0 (spinorSMul (direction he u x) z φ)
      (fun j => spinorSMul (direction he u x) (-Complex.I * θ j * z) φ)
      (fun j => spinorSMul (direction he u x) z (dJ j).1
        - z.im • (φ * frameDeriv e j (fun y => imQ (direction he u y)) x))
    rw [zero_add] at h1
    have h2 : dirac he u x (a + (2 : ℝ) • θ) 0
        (fun j => spinorSMul (direction he u x) (-Complex.I * θ j * z) φ) =
        ∑ j, clifford (Pi.single j 1)
          (spinorSMul (direction he u x) (-Complex.I * θ j * z) φ) := by
      simp [dirac, spinorDeriv]
    have h3 := dirac_add_oneForm he u x a ((2 : ℝ) • θ) (spinorSMul (direction he u x) z φ)
      (fun j => spinorSMul (direction he u x) z (dJ j).1
        - z.im • (φ * frameDeriv e j (fun y => imQ (direction he u y)) x))
    have h4 := dirac_spinorSMul he u hu x a z φ (fun j => (dJ j).1)
    have h5 := sum_clifford_spinorSMul_add (direction he u x) hn z θ φ
    rw [e1, h1, h2, h3, h4, add_left_comm, h5, add_zero]
  refine Prod.ext ?_ (Prod.ext (funext fun k => ?_) ?_)
  · show linearizationSpinor he u x (spinorSMul (direction he u x) z ψ) (a + (2 : ℝ) • θ)
        (spinorSMul (direction he u x) z φ) b f
        (fun j => spinorSMul (direction he u x) z (dJ j).1
          + (spinorSMul (direction he u x) (-Complex.I * θ j * z) φ
            - z.im • (φ * frameDeriv e j (fun y => imQ (direction he u y)) x))) =
      spinorSMul (direction he u x) z
        (linearizationSpinor he u x ψ a φ b f fun j => (dJ j).1)
    unfold linearizationSpinor
    rw [hD, clifford_spinorSMul]
    have hc : ∀ χ : ℍ[ℝ], spinorSMul (direction he u x) Complex.I
          (spinorSMul (direction he u x) z χ) =
        spinorSMul (direction he u x) z (spinorSMul (direction he u x) Complex.I χ) :=
      fun χ => by
        rw [← spinorSMul_mul _ hn, ← spinorSMul_mul _ hn, mul_comm]
    rw [hc, hc]
    simp only [spinorSMul, add_mul, sub_mul, smul_mul_assoc]
  · show linearizationForm he u x (spinorSMul (direction he u x) z ψ)
        (spinorSMul (direction he u x) z φ) b (fun i => (dJ i).2.1) (fun i => (dJ i).2.2) k =
      linearizationForm he u x ψ φ b (fun i => (dJ i).2.1) (fun i => (dJ i).2.2) k
    unfold linearizationForm
    have hq : (quadraticPolar (direction he u x) (spinorSMul (direction he u x) z ψ)
          (spinorSMul (direction he u x) z φ) (Pi.single k 1)).im =
        (quadraticPolar (direction he u x) ψ φ (Pi.single k 1)).im := by
      rw [quadraticPolar_apply, quadraticPolar_apply, clifford_spinorSMul,
        spinorInner_spinorSMul_left _ hn, spinorInner_spinorSMul_right _ hn, ← mul_assoc, hzz,
        one_mul]
    rw [hq]
  · show linearizationFunction he u x (spinorSMul (direction he u x) z ψ)
        (spinorSMul (direction he u x) z φ) b (fun i => (dJ i).2.1) =
      linearizationFunction he u x ψ φ b (fun i => (dJ i).2.1)
    unfold linearizationFunction
    have hi : spinorInner (direction he u x) (spinorSMul (direction he u x) z φ)
          (spinorSMul (direction he u x) z ψ) = spinorInner (direction he u x) φ ψ := by
      rw [spinorInner_spinorSMul_left _ hn, spinorInner_spinorSMul_right _ hn, ← mul_assoc, hzz,
        one_mul]
    rw [hi]

/-- At a point where the spinor of the triple vanishes, the operators of two configurations with
vanishing spinor agree: the gauge field only enters the Dirac operator, through a term of order
zero in the spinor. -/
theorem linearizationSymbol_zero_eq_of_fst_eq_zero (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (x : M) (a a' : Fin 3 → ℝ)
    {J : (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)} (hJ : J.1.1 = 0) :
    linearizationSymbol he u x 0 a J = linearizationSymbol he u x 0 a' J := by
  have h := dirac_add_oneForm he u x a (a' - a) J.1.1 (fun i => (J.2 i).1)
  rw [add_sub_cancel, hJ] at h
  refine Prod.ext ?_ rfl
  simp only [linearizationSymbol, linearizationSpinor, hJ]
  rw [h]
  simp [clifford, spinorSMul]

end GaugePointwise

section GeneralGauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The action of the smooth gauge transformation `γ` on classes of triples `(φ, b, f)`, for
the spin-c structure of the vector field `u`: the spinor is multiplied by the complex conjugate
of `γ`, which is `γ⁻¹` where `γ` has modulus one, for the complex structure of the direction
of `u`, and the one-form and the function are kept. -/
noncomputable def gaugeGermAction (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (γ : M → ℂ) :
    (ae (frameVolume e)).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) →ₗ[ℝ]
      (ae (frameVolume e)).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :=
  germRotationField (frameVolume e) (direction he u) fun x => conj (γ x)

/-- On the flat three-torus with the spin-c structure of the third coordinate field this is
the action `SeibergWitten.torusGaugeGermAction` used for the gauge transformations of class
`L²_2` of the torus. -/
theorem gaugeGermAction_torusFrame_two
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (Manifold.FlatTorus.torusFrame (d := 3)) univ) (γ : FlatTorus 3 → ℂ) :
    gaugeGermAction he (Manifold.FlatTorus.torusFrame 2) γ = torusGaugeGermAction γ := by
  have hd : direction he (Manifold.FlatTorus.torusFrame 2) = fun _ => Pi.single 2 1 :=
    direction_torusFrame_two
  unfold gaugeGermAction torusGaugeGermAction
  rw [hd]
  exact germRotationField_const _ _

/-- **Multiplication by a smooth gauge transformation preserves `L²_1` on every compact
three-manifold with a frame.**  Let `M` be a compact Hausdorff three-manifold without boundary
with a smooth frame, `u` a vector field whose direction is smooth and `γ` a smooth function.
For every element `J` of `L²_1` there is an element of `L²_1` whose class is the class of `J`
acted on by `γ`. -/
theorem exists_sobolevInclusion_eq_gaugeGermAction [T2Space M] [CompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) {u : (x : M) → TangentSpace I x}
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) {γ : M → ℂ}
    (hγ : ContMDiff I 𝓘(ℝ, ℂ) ∞ γ) (J : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he)) :
    ∃ J' : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he),
      sobolevInclusion he (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) J' =
        gaugeGermAction he u γ (sobolevInclusion he (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) J) := by
  unfold gaugeGermAction
  have hz : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun x => conj (γ x)) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).contMDiff.comp hγ
  obtain ⟨J', hJ'⟩ := exists_frameSobolevJets_gaugeRotation_of_contMDiff he hdir hz J
  refine ⟨J', ?_⟩
  rw [sobolevInclusion_eq_of_ae_eq he J' hJ',
    sobolevInclusion_eq_of_ae_eq he J (F := fun x => J.1 x)
      (Eventually.of_forall fun _ => rfl), germRotationField_coe]

/-- **Gauge covariance of the operator on every compact three-manifold with a frame.**  Let `M`
be a compact Hausdorff three-manifold without boundary with a smooth frame, `u` a nowhere
vanishing vector field whose direction is smooth, and `γ` a smooth function of modulus one
which carries the configuration `c = (ψ, A)` of class `L²_1` to `c' = (γ⁻¹ ψ, A + 2 γ⁻¹ dγ)`.
For every real `t`, if the class of the element `J'` of `L²_1` is `γ⁻¹` times the class of `J`,
then the image of `J'` under the operator of `(t γ⁻¹ ψ, A + 2 γ⁻¹ dγ)` is `γ⁻¹` times the image
of `J` under the operator of `(t ψ, A)`. -/
theorem linearization_gaugeGermAction_of_contMDiff [T2Space M] [CompactSpace M]
    {he : IsLocalFrameOn I E ∞ e univ} {u : (x : M) → TangentSpace I x} (hu : ∀ x, u x ≠ 0)
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) {γ : M → ℂ}
    (hγ : ContMDiff I 𝓘(ℝ, ℂ) ∞ γ) (hγ1 : ∀ x, ‖γ x‖ = 1) {c c' : Configuration he}
    (h : GaugeCarries he u γ c c') (t : ℝ)
    {J J' : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he)}
    (hJ : sobolevInclusion he (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) J' =
      gaugeGermAction he u γ (sobolevInclusion he (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) J)) :
    linearization he u (fun x => t • (c'.1 x).1.1) (fun x => (c'.1 x).1.2) J' =
      gaugeGermAction he u γ
        (linearization he u (fun x => t • (c.1 x).1.1) (fun x => (c.1 x).1.2) J) := by
  have hz : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun x => conj (γ x)) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).contMDiff.comp hγ
  obtain ⟨J'', hJ''⟩ := exists_frameSobolevJets_gaugeRotation_of_contMDiff he hdir hz J
  -- an element of `L²_1` is determined by its class
  have hJJ : J' = J'' := by
    apply sobolevInclusion_injective he
    rw [hJ, sobolevInclusion_eq_of_ae_eq he J'' hJ'',
      sobolevInclusion_eq_of_ae_eq he J (F := fun x => J.1 x)
        (Eventually.of_forall fun _ => rfl)]
    rfl
  subst hJJ
  unfold gaugeGermAction
  have hval := h.2.2.ae_eq_of_contMDiff hγ hγ1
  rw [linearization_eq_of_ae_eq he _ _ _ J' hJ'',
    linearization_eq_of_ae_eq he _ _ _ J (F := fun x => J.1 x)
      (Eventually.of_forall fun _ => rfl), germRotationField_coe]
  apply Germ.coe_eq.mpr
  filter_upwards [hval] with x hx
  have h1 : (c'.1 x).1.1 = spinorSMul (direction he u x) (conj (γ x)) (c.1 x).1.1 :=
    congrArg Prod.fst hx
  have h2 : (c'.1 x).1.2 =
      (c.1 x).1.2 + (2 : ℝ) • fun i => (conj (γ x) * frameDeriv e i γ x).im :=
    congrArg Prod.snd hx
  have key := linearizationSymbol_gaugeRotation he u hu x (z := conj (γ x))
    (by rw [RCLike.norm_conj]; exact hγ1 x) (fun i => (conj (γ x) * frameDeriv e i γ x).im)
    (t • (c.1 x).1.1) ((c.1 x).1.2) (J.1 x)
  beta_reduce
  rw [h1, h2, ← spinorSMul_smul]
  simp only [mul_frameDeriv_conj_re_sub_im_smul hγ hγ1 hdir]
  exact key

/-- **Gauge covariance of the spectrum on every compact three-manifold with a frame.**  If the
smooth function `γ` of modulus one carries the configuration `c` to `c'`, for the spin-c
structure of a nowhere vanishing field with smooth direction, then for every point `t` of the
paths used for the signs and every real `μ` the eigenvectors for `μ` of the operator of `c'` at
`t` are the eigenvectors of the operator of `c` at `t` multiplied by `γ⁻¹`. -/
theorem eigenspace_linearizationPath_gaugeCarries_of_contMDiff [T2Space M] [CompactSpace M]
    {he : IsLocalFrameOn I E ∞ e univ} {u : (x : M) → TangentSpace I x} (hu : ∀ x, u x ≠ 0)
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) {γ : M → ℂ}
    (hγ : ContMDiff I 𝓘(ℝ, ℂ) ∞ γ) (hγ1 : ∀ x, ‖γ x‖ = 1) {c c' : Configuration he}
    (h : GaugeCarries he u γ c c') (t μ : ℝ) :
    SpectralFlow.eigenspace (linearizationPath he u c' t) μ =
      (SpectralFlow.eigenspace (linearizationPath he u c t) μ).map (gaugeGermAction he u γ) := by
  unfold linearizationPath
  have key : ∀ {γ : M → ℂ} {c c' : Configuration he}, ContMDiff I 𝓘(ℝ, ℂ) ∞ γ →
      (∀ x, ‖γ x‖ = 1) → GaugeCarries he u γ c c' →
      ∀ g ∈ SpectralFlow.eigenspace (linearizationOperator he u
        (fun x => t • (c.1 x).1.1) (fun x => (c.1 x).1.2)) μ,
      gaugeGermAction he u γ g ∈
        SpectralFlow.eigenspace (linearizationOperator he u
          (fun x => t • (c'.1 x).1.1) (fun x => (c'.1 x).1.2)) μ := by
    intro γ c c' hγ hγ1 h g hg
    obtain ⟨J, rfl, hJ⟩ := (mem_eigenspace_linearizationOperator he _ _ _ μ g).mp hg
    obtain ⟨J', h1⟩ := exists_sobolevInclusion_eq_gaugeGermAction he hdir hγ J
    have h2 := linearization_gaugeGermAction_of_contMDiff hu hdir hγ hγ1 h t h1
    refine (mem_eigenspace_linearizationOperator he _ _ _ μ _).mpr ⟨J', h1, ?_⟩
    rw [h2, hJ, map_smul, h1]
  have hn : ∀ x, direction he u x 0 ^ 2 + direction he u x 1 ^ 2 + direction he u x 2 ^ 2 = 1 :=
    fun x => direction_sq_add_sq_add_sq he u (hu x)
  have hz : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun x => conj (γ x)) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).contMDiff.comp hγ
  have hz1 : ∀ x, ‖conj (γ x)‖ = 1 := fun x => by
    rw [RCLike.norm_conj]
    exact hγ1 x
  have h' : GaugeCarries he u (fun x => conj (γ x)) c' c :=
    ⟨⟨h.1.1.clm_comp (Complex.conjCLE : ℂ →L[ℝ] ℂ), ae_of_all _ hz1⟩, h.2.1,
      h.2.2.conj_of_norm_eq_one hu hγ1⟩
  apply le_antisymm
  · intro g hg
    have h1 := key hz hz1 h' g hg
    refine ⟨_, h1, ?_⟩
    unfold gaugeGermAction
    simp only [Complex.conj_conj]
    refine germRotationField_germRotationField hn (ae_of_all _ fun x => ?_) g
    rw [Complex.mul_conj', hγ1 x]
    norm_num
  · rintro _ ⟨g, hg, rfl⟩
    exact key hγ hγ1 h g hg

/-- **The sign of a configuration is gauge invariant on every compact three-manifold with a
frame.**  Let `M` be a compact Hausdorff three-manifold without boundary with a smooth frame
and `u` a nowhere vanishing vector field whose direction is smooth.  If a smooth function `γ`
of modulus one carries the configuration `c` of class `L²_1` to `c'`, the two configurations
have the same sign: the operators along the two paths are conjugate under multiplication by
`γ⁻¹`, so the paths have the same spectral flows. -/
theorem monopoleSign_eq_of_gaugeCarries_of_contMDiff [T2Space M] [CompactSpace M]
    {he : IsLocalFrameOn I E ∞ e univ} {u : (x : M) → TangentSpace I x} (hu : ∀ x, u x ≠ 0)
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) {γ : M → ℂ}
    (hγ : ContMDiff I 𝓘(ℝ, ℂ) ∞ γ) (hγ1 : ∀ x, ‖γ x‖ = 1) {c c' : Configuration he}
    (h : GaugeCarries he u γ c c') :
    monopoleSign he u c' = monopoleSign he u c := by
  have hn : ∀ x, direction he u x 0 ^ 2 + direction he u x 1 ^ 2 + direction he u x 2 ^ 2 = 1 :=
    fun x => direction_sq_add_sq_add_sq he u (hu x)
  have hinv : ∀ᵐ x ∂frameVolume e, conj (γ x) * γ x = 1 := ae_of_all _ fun x => by
    rw [mul_comm, Complex.mul_conj', hγ1 x]
    norm_num
  have hiff : ∀ n : ℤ, SpectralFlow.IsSpectralFlow (linearizationPath he u c') 0 1 n ↔
      SpectralFlow.IsSpectralFlow (linearizationPath he u c) 0 1 n := fun n =>
    SpectralFlow.isSpectralFlow_iff_of_eigenspace_eq_map
      (germRotationFieldEquiv (frameVolume e) (direction he u) hn (fun x => conj (γ x)) γ hinv)
      (fun t μ => eigenspace_linearizationPath_gaugeCarries_of_contMDiff hu hdir hγ hγ1 h t μ)
  have h1 : monopoleSign he u c' = 1 ↔ monopoleSign he u c = 1 := by
    rw [monopoleSign_eq_one_iff, monopoleSign_eq_one_iff]
    exact and_congr_right' (and_congr_right' (exists_congr fun n => and_congr_left' (hiff n)))
  rcases monopoleSign_eq_one_or_neg_one he u c with hc | hc
  · rw [hc, h1.mpr hc]
  · rcases monopoleSign_eq_one_or_neg_one he u c' with hc' | hc'
    · rw [h1.mp hc'] at hc
      norm_num at hc
    · rw [hc, hc']

/-- The action of a measurable complex function of modulus one, for a measurable field of unit
vectors, preserves the square integrable classes. -/
theorem germRotationField_mem_squareIntegrableGerms {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {n : X → Fin 3 → ℝ} (hnm : AEStronglyMeasurable n μ)
    (hn : ∀ x, n x 0 ^ 2 + n x 1 ^ 2 + n x 2 ^ 2 = 1) {z : X → ℂ}
    (hzm : AEStronglyMeasurable z μ) (hz : ∀ᵐ x ∂μ, ‖z x‖ = 1)
    {g : (ae μ).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)}
    (hg : g ∈ squareIntegrableGerms μ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) :
    germRotationField μ n z g ∈ squareIntegrableGerms μ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) := by
  obtain ⟨f, rfl⟩ := hg
  have hm := memLp_gaugeRotation_field hnm hn hzm hz (Lp.memLp f)
  refine ⟨hm.toLp _, ?_⟩
  show _ = germRotationField μ n z ((fun x => f x : X → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    (ae μ).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ))
  rw [germRotationField_coe]
  apply Germ.coe_eq.mpr
  filter_upwards [hm.coeFn_toLp] with x hx
  rw [LinearMap.id_apply, hx]

/-- Non-degeneracy passes along a smooth gauge transformation, on every three-manifold with a
frame: smooth gauge transformations preserve the monopoles of a perturbation and the
irreducible configurations, and the operators of `c` and of `γ · c` are conjugate under the
action of `γ⁻¹`, which preserves `L²_1` and the square integrable classes. -/
theorem IsNondegenerate.of_gaugeCarries_of_contMDiff [T2Space M]
    {he : IsLocalFrameOn I E ∞ e univ} {u : (x : M) → TangentSpace I x} (hu : ∀ x, u x ≠ 0)
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} {γ : M → ℂ}
    (hγ : ContMDiff I 𝓘(ℝ, ℂ) ∞ γ) (hγ1 : ∀ x, ‖γ x‖ = 1) {c c' : Configuration he}
    (h : GaugeCarries he u γ c c') (hc : IsNondegenerate he u η c) :
    IsNondegenerate he u η c' := by
  obtain ⟨hmon, hirr, hinj, hrange⟩ := hc
  have := hirr.1
  have hn : ∀ x, direction he u x 0 ^ 2 + direction he u x 1 ^ 2 + direction he u x 2 ^ 2 = 1 :=
    fun x => direction_sq_add_sq_add_sq he u (hu x)
  have hz : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun x => conj (γ x)) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).contMDiff.comp hγ
  have hz1 : ∀ x, ‖conj (γ x)‖ = 1 := fun x => by
    rw [RCLike.norm_conj]
    exact hγ1 x
  have h' : GaugeCarries he u (fun x => conj (γ x)) c' c :=
    ⟨⟨h.1.1.clm_comp (Complex.conjCLE : ℂ →L[ℝ] ℂ), ae_of_all _ hz1⟩, h.2.1,
      h.2.2.conj_of_norm_eq_one hu hγ1⟩
  have hinv' : ∀ᵐ x ∂frameVolume e, γ x * conj (γ x) = 1 := ae_of_all _ fun x => by
    rw [Complex.mul_conj', hγ1 x]
    norm_num
  -- the two intertwining relations, at `t = 1`
  have k1 : ∀ J, ∃ J', sobolevInclusion he (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) J' =
        germRotationField (frameVolume e) (direction he u) (fun x => conj (γ x))
          (sobolevInclusion he (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) J) ∧
      linearization he u (fun x => (c'.1 x).1.1) (fun x => (c'.1 x).1.2) J' =
        germRotationField (frameVolume e) (direction he u) (fun x => conj (γ x))
          (linearization he u (fun x => (c.1 x).1.1) (fun x => (c.1 x).1.2) J) := by
    intro J
    obtain ⟨J', h1⟩ := exists_sobolevInclusion_eq_gaugeGermAction he hdir hγ J
    have h2 := linearization_gaugeGermAction_of_contMDiff hu hdir hγ hγ1 h 1 h1
    unfold gaugeGermAction at h1 h2
    simp only [one_smul] at h2
    exact ⟨J', h1, h2⟩
  have k2 : ∀ J', ∃ J, sobolevInclusion he (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) J =
        germRotationField (frameVolume e) (direction he u) γ
          (sobolevInclusion he (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) J') ∧
      linearization he u (fun x => (c.1 x).1.1) (fun x => (c.1 x).1.2) J =
        germRotationField (frameVolume e) (direction he u) γ
          (linearization he u (fun x => (c'.1 x).1.1) (fun x => (c'.1 x).1.2) J') := by
    intro J'
    obtain ⟨J, h1⟩ := exists_sobolevInclusion_eq_gaugeGermAction he hdir hz J'
    have h2 := linearization_gaugeGermAction_of_contMDiff hu hdir hz hz1 h' 1 h1
    unfold gaugeGermAction at h1 h2
    simp only [one_smul, Complex.conj_conj] at h1 h2
    exact ⟨J, h1, h2⟩
  have hnm : AEStronglyMeasurable (direction he u) (frameVolume e) :=
    hdir.continuous.aestronglyMeasurable
  have hγm : AEStronglyMeasurable γ (frameVolume e) := hγ.continuous.aestronglyMeasurable
  have hzm : AEStronglyMeasurable (fun x => conj (γ x)) (frameVolume e) :=
    hz.continuous.aestronglyMeasurable
  refine ⟨(isMonopole_iff_of_gaugeCarries_of_contMDiff hu hdir η hγ hγ1 h).2 hmon,
    (h.isIrreducible_iff_of_contMDiff hγ).2 hirr, ?_, ?_⟩
  · refine (injective_iff_map_eq_zero _).mpr fun J' hJ' => ?_
    obtain ⟨J, e1, e2⟩ := k2 J'
    rw [hJ', map_zero] at e2
    have hJ0 : J = 0 := (injective_iff_map_eq_zero _).mp hinj J e2
    rw [hJ0, map_zero] at e1
    have e3 := congrArg (germRotationField (frameVolume e) (direction he u)
      (fun x => conj (γ x))) e1
    rw [map_zero, germRotationField_germRotationField hn hinv'] at e3
    exact sobolevInclusion_injective he (e3.symm.trans (map_zero _).symm)
  · apply le_antisymm
    · rintro _ ⟨J', rfl⟩
      obtain ⟨J, -, e2⟩ := k2 J'
      have hm : linearization he u (fun x => (c.1 x).1.1) (fun x => (c.1 x).1.2) J ∈
          squareIntegrableGerms (frameVolume e) (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :=
        hrange ▸ LinearMap.mem_range_self _ J
      have hm2 := germRotationField_mem_squareIntegrableGerms hnm hn hzm (ae_of_all _ hz1) hm
      rwa [e2, germRotationField_germRotationField hn hinv'] at hm2
    · intro g hg
      have hm := germRotationField_mem_squareIntegrableGerms hnm hn hγm (ae_of_all _ hγ1) hg
      rw [← hrange] at hm
      obtain ⟨J, hJ⟩ := hm
      obtain ⟨J', -, e2⟩ := k1 J
      refine ⟨J', ?_⟩
      rw [e2, hJ, germRotationField_germRotationField hn hinv']

/-- **Non-degeneracy is gauge invariant on every three-manifold with a frame**, the remark
after Definition (II, 4.2) of the source.  Let `M` be a Hausdorff three-manifold without
boundary with a smooth frame and `u` a nowhere vanishing vector field whose direction is
smooth.  If a smooth function `γ` of modulus one carries the configuration `c` of class `L²_1`
to `c'`, then `c'` is non-degenerate for a perturbation exactly when `c` is. -/
theorem isNondegenerate_iff_of_gaugeCarries_of_contMDiff [T2Space M]
    {he : IsLocalFrameOn I E ∞ e univ} {u : (x : M) → TangentSpace I x} (hu : ∀ x, u x ≠ 0)
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} {γ : M → ℂ}
    (hγ : ContMDiff I 𝓘(ℝ, ℂ) ∞ γ) (hγ1 : ∀ x, ‖γ x‖ = 1) {c c' : Configuration he}
    (h : GaugeCarries he u γ c c') :
    IsNondegenerate he u η c' ↔ IsNondegenerate he u η c := by
  have hz : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun x => conj (γ x)) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).contMDiff.comp hγ
  have hz1 : ∀ x, ‖conj (γ x)‖ = 1 := fun x => by
    rw [RCLike.norm_conj]
    exact hγ1 x
  exact ⟨fun hc => hc.of_gaugeCarries_of_contMDiff hu hdir hz hz1
      ⟨⟨h.1.1.clm_comp (Complex.conjCLE : ℂ →L[ℝ] ℂ), ae_of_all _ hz1⟩, h.2.1,
        h.2.2.conj_of_norm_eq_one hu hγ1⟩,
    fun hc => hc.of_gaugeCarries_of_contMDiff hu hdir hγ hγ1 h⟩

/-- **The operator of a configuration with vanishing spinor is complex linear on spinors.**  On
a compact Hausdorff three-manifold without boundary with a smooth frame, for a nowhere vanishing
field `u` with smooth direction and a complex number `z` of modulus one: if the class of the
element `J'` of `L²_1` is the class of `J` with its spinor multiplied by the conjugate of `z`,
then the image of `J'` under `T_(0,A)` is the image of `J` with its spinor multiplied by the
conjugate of `z`.  This is the complex linearity of the Dirac operator in formula (II, 21) of
the source. -/
theorem linearization_zero_gaugeGermAction_const [T2Space M] [CompactSpace M]
    {he : IsLocalFrameOn I E ∞ e univ} {u : (x : M) → TangentSpace I x} (hu : ∀ x, u x ≠ 0)
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) {z : ℂ} (hz : ‖z‖ = 1)
    (a : M → Fin 3 → ℝ) {J J' : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he)}
    (hJ : sobolevInclusion he (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) J' =
      gaugeGermAction he u (fun _ => z) (sobolevInclusion he (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) J)) :
    linearization he u (fun _ => 0) a J' =
      gaugeGermAction he u (fun _ => z) (linearization he u (fun _ => 0) a J) := by
  have hγ : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun _ : M => z) := contMDiff_const
  have hzc : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun _ : M => conj z) := contMDiff_const
  obtain ⟨J'', hJ''⟩ := exists_frameSobolevJets_gaugeRotation_of_contMDiff he hdir hzc J
  have hJJ : J' = J'' := by
    apply sobolevInclusion_injective he
    rw [hJ, sobolevInclusion_eq_of_ae_eq he J'' hJ'',
      sobolevInclusion_eq_of_ae_eq he J (F := fun x => J.1 x)
        (Eventually.of_forall fun _ => rfl)]
    rfl
  subst hJJ
  unfold gaugeGermAction
  rw [linearization_eq_of_ae_eq he _ _ _ J' hJ'',
    linearization_eq_of_ae_eq he _ _ _ J (F := fun x => J.1 x)
      (Eventually.of_forall fun _ => rfl), germRotationField_coe]
  apply Germ.coe_eq.mpr
  refine Eventually.of_forall fun x => ?_
  have hθ : (fun i => (conj z * frameDeriv e i (fun _ : M => z) x).im) = 0 := by
    funext i
    have h0 : frameDeriv e i (fun _ : M => z) x = 0 := by
      rw [frameDeriv, mfderiv_const]
      rfl
    rw [h0, mul_zero]
    rfl
  have key := linearizationSymbol_gaugeRotation he u hu x (z := conj z)
    (by rw [RCLike.norm_conj]; exact hz) (fun i => (conj z * frameDeriv e i (fun _ : M => z) x).im)
    0 (a x) (J.1 x)
  have h0 : spinorSMul (direction he u x) (conj z) 0 = 0 := by simp [spinorSMul]
  beta_reduce
  simp only [mul_frameDeriv_conj_re_sub_im_smul hγ (fun _ => hz) hdir]
  rw [h0, hθ, smul_zero, add_zero] at key
  exact key

/-- **The spectral flow along configurations with vanishing spinor is even.**  On a compact
Hausdorff three-manifold without boundary with a smooth frame and a smooth nowhere vanishing
field `u`, let `A t` be any family of gauge fields.  If the family of operators `T_(0, A t)` has
a spectral flow over an interval, that flow is an even number: by formula (II, 21) of the source
each operator is the direct sum of a complex linear operator on spinors, whose eigenspaces are
complex vector spaces, and of an operator on forms and functions which does not depend on `t`.
This is the step of the proof of Lemma (II, 5.2)(i) of the source which shows that the
orientation transport along paths of reducible configurations is trivial. -/
theorem even_of_isSpectralFlow_linearizationOperator_zero [T2Space M] [CompactSpace M]
    {he : IsLocalFrameOn I E ∞ e univ} {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (a : ℝ → M → Fin 3 → ℝ) {α β : ℝ} {n : ℤ}
    (h : SpectralFlow.IsSpectralFlow
      (fun t => linearizationOperator he u (fun _ => 0) (a t)) α β n) : Even n := by
  have hdir := contMDiff_direction he u hu.1 hu.2
  have hn : ∀ x, direction he u x 0 ^ 2 + direction he u x 1 ^ 2 + direction he u x 2 ^ 2 = 1 :=
    fun x => direction_sq_add_sq_add_sq he u (hu.2 x)
  have hI : ‖Complex.I‖ = 1 := Complex.norm_I
  have hsq : ∀ g : (ae (frameVolume e)).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ),
      gaugeGermAction he u (fun _ => Complex.I) (gaugeGermAction he u (fun _ => Complex.I) g) =
        germRotationField (frameVolume e) (direction he u) (fun _ => -1) g := by
    intro g
    refine Germ.inductionOn g fun f => ?_
    unfold gaugeGermAction
    rw [germRotationField_coe, germRotationField_coe, germRotationField_coe]
    apply Germ.coe_eq.mpr
    refine Eventually.of_forall fun x => ?_
    dsimp only
    rw [gaugeRotation_gaugeRotation_of_unit (hn x)]
    congr 1
    simp
  refine h.even_of_map_le (gaugeGermAction he u fun _ => Complex.I) ?_ ?_ ?_
  · intro g
    rw [hsq, hsq]
    refine Germ.inductionOn g fun f => ?_
    rw [germRotationField_coe, germRotationField_coe]
    apply Germ.coe_eq.mpr
    refine Eventually.of_forall fun x => ?_
    dsimp only
    rw [gaugeRotation_gaugeRotation_of_unit (hn x)]
    norm_num
    exact gaugeRotation_one _ _
  · rintro t μ _ ⟨g, hg, rfl⟩
    obtain ⟨J, rfl, hJ⟩ := (mem_eigenspace_linearizationOperator he _ _ _ μ g).mp hg
    obtain ⟨J', h1⟩ := exists_sobolevInclusion_eq_gaugeGermAction he hdir
      (contMDiff_const (c := Complex.I)) J
    have h2 := linearization_zero_gaugeGermAction_const hu.2 hdir hI (a t) h1
    exact (mem_eigenspace_linearizationOperator he _ _ _ μ _).mpr
      ⟨J', h1, by rw [h2, hJ, map_smul, h1]⟩
  · intro t t' μ g hg
    obtain ⟨hg1, hg2⟩ := Submodule.mem_inf.mp hg
    obtain ⟨J, rfl, hJ⟩ := (mem_eigenspace_linearizationOperator he _ _ _ μ g).mp hg1
    refine (mem_eigenspace_linearizationOperator he _ _ _ μ _).mpr ⟨J, rfl, ?_⟩
    rw [← hJ]
    have hφ : ∀ᵐ x ∂frameVolume e, (J.1 x).1.1 = 0 := by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply,
        sub_eq_zero, hsq, sobolevInclusion_eq_of_ae_eq he J (F := fun x => J.1 x)
          (Eventually.of_forall fun _ => rfl), germRotationField_coe] at hg2
      filter_upwards [Germ.coe_eq.mp hg2] with x hx
      have h3 : spinorSMul (direction he u x) (-1) (J.1 x).1.1 = (J.1 x).1.1 :=
        congrArg Prod.fst hx
      have h4 : spinorSMul (direction he u x) (-1) (J.1 x).1.1 = -(J.1 x).1.1 := by
        simp [spinorSMul]
      have h5 : (2 : ℝ) • (J.1 x).1.1 = 0 := by
        rw [two_smul]
        nth_rewrite 1 [← h3]
        rw [h4]
        exact neg_add_cancel _
      exact (smul_eq_zero.mp h5).resolve_left two_ne_zero
    rw [linearization_eq_of_ae_eq he u _ _ J (F := fun x => J.1 x) (ae_of_all _ fun _ => rfl),
      linearization_eq_of_ae_eq he u _ _ J (F := fun x => J.1 x) (ae_of_all _ fun _ => rfl)]
    apply Germ.coe_eq.mpr
    filter_upwards [hφ] with x hx
    exact linearizationSymbol_zero_eq_of_fst_eq_zero he u x (a t' x) (a t x) hx

/-- **Lemma (II, 5.2)(i) of the source, given its formula (II, 23).**  Let `(ψ, A)` be a
configuration of a compact Hausdorff three-manifold and `A₀` a second gauge field.  Suppose that
the path `T_(tψ,A)` of the sign has the spectral flow `n`, the path `T_(0, A + t (A₀ - A))` of
reducible configurations the spectral flow `n₁` and the path `T_(tψ, A₀ + t (A - A₀))` from
`(0, A₀)` to `(ψ, A)` the spectral flow `n₂`, and that `n = n₁ + n₂`, which is formula (II, 23)
of the source (there a consequence of the homotopy invariance of the spectral flow, which is not
proved here).  Then `ε (ψ, A) = (-1) ^ n₂`: the flow `n₁` along the reducible configurations is
even. -/
theorem monopoleSign_eq_neg_one_pow_of_eq_add [T2Space M] [CompactSpace M]
    {he : IsLocalFrameOn I E ∞ e univ} {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (c : Configuration he) (a₀ : M → Fin 3 → ℝ) {n n₁ n₂ : ℤ}
    (hn : SpectralFlow.IsSpectralFlow (linearizationPath he u c) 0 1 n)
    (h₁ : SpectralFlow.IsSpectralFlow (fun t => linearizationOperator he u (fun _ => 0)
      (fun x => (c.1 x).1.2 + t • (a₀ x - (c.1 x).1.2))) 0 1 n₁)
    (_h₂ : SpectralFlow.IsSpectralFlow (fun t => linearizationOperator he u
      (fun x => t • (c.1 x).1.1) (fun x => a₀ x + t • ((c.1 x).1.2 - a₀ x))) 0 1 n₂)
    (h : n = n₁ + n₂) : monopoleSign he u c = (-1) ^ n₂.natAbs := by
  have he₁ : Even n₁ := even_of_isSpectralFlow_linearizationOperator_zero hu
    (fun t x => (c.1 x).1.2 + t • (a₀ x - (c.1 x).1.2)) h₁
  rw [monopoleSign_eq_neg_one_pow he hu c hn, h]
  rcases Int.even_or_odd n₂ with h2 | h2
  · rw [(Int.natAbs_even.mpr (he₁.add h2)).neg_one_pow, (Int.natAbs_even.mpr h2).neg_one_pow]
  · rw [(Int.natAbs_odd.mpr (he₁.add_odd h2)).neg_one_pow, (Int.natAbs_odd.mpr h2).neg_one_pow]

end GeneralGauge

section HalfTurn

open Manifold.HalfTurn

/-- On the half-turn manifold, with the spin-c structure of the second field of the twisted
frame, the operator of the constant configuration with spinor `t / 4` and gauge field
`A₀ + 8 i θ¹` acts as a number `μ`, `|μ| ≤ 1/2`, exactly on the constant triples `p` with
`N_t p = μ p`. -/
theorem linearization_halfTurnFrame_eq_smul_iff {t μ : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hμ : |μ| ≤ 1 / 2) (J : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) isLocalFrameOn_frame)) :
    linearization isLocalFrameOn_frame (frame 1) (fun _ => (t / 4) • (1 : ℍ[ℝ]))
        (fun _ => ![0, 8, 0]) J =
        μ • sobolevInclusion isLocalFrameOn_frame (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) J ↔
      ∃ p : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ, J = halfTurnConstJet p ∧ halfTurnModel t p = μ • p := by
  constructor
  · intro h
    rw [linearization_eq_of_ae_eq _ _ _ _ J (ae_of_all _ fun _ => rfl),
      sobolevInclusion_eq_of_ae_eq _ J (ae_of_all _ fun _ => rfl), ← Germ.coe_smul] at h
    obtain ⟨p, hp, hJ⟩ := exists_const_of_linearizationSymbol_halfTurnFrame_eq_smul ht hμ J
      (Germ.coe_eq.mp h)
    refine ⟨p, ?_, hp⟩
    have h0 : J - halfTurnConstJet p = 0 := by
      refine frameSobolevJets_eq_zero_of_fst_ae_eq_zero _ _ ?_
      filter_upwards [hJ, halfTurnConstJet_ae p,
        Lp.coeFn_sub J.1 (halfTurnConstJet p).1] with Q h1 h2 h3
      rw [Submodule.coe_sub, h3, Pi.sub_apply, Prod.fst_sub, h1, h2, sub_self]
    exact sub_eq_zero.mp h0
  · rintro ⟨p, rfl, hp⟩
    rw [linearization_eq_of_ae_eq _ _ _ _ _ (halfTurnConstJet_ae p),
      sobolevInclusion_eq_of_ae_eq _ _ (halfTurnConstJet_ae p), ← Germ.coe_smul]
    congr 1
    funext Q
    have h := linearizationSymbol_halfTurnFrame Q t (p, 0)
    have h0 : ∀ i : Fin 3, torusPrincipal (Pi.single i 1) (0 : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) = 0 :=
      fun i => map_zero (torusPrincipalEnd (Pi.single i 1))
    simp only [Pi.zero_apply, h0, Finset.sum_const_zero, add_zero] at h
    rw [h, hp]
    rfl

/-- **An odd spectral flow on a closed manifold.**  On the half-turn manifold the path of
operators `T_(t/4, A₀ + 8 i θ¹)`, `0 ≤ t ≤ 1`, has spectral flow `-1`: the kernel of the
operator at `t = 0` is spanned by the constant function and the harmonic one-form `θ⁰`, and of
its two eigenvalues one becomes negative and one stays non-negative. -/
theorem isSpectralFlow_linearizationOperator_halfTurnFrame :
    SpectralFlow.IsSpectralFlow
      (fun t => linearizationOperator isLocalFrameOn_frame (frame 1)
        (fun _ => (t / 4) • (1 : ℍ[ℝ])) (fun _ => ![0, 8, 0])) 0 1 (-1) := by
  have hne : (ae (frameVolume frame)).NeBot := ae_neBot.mpr frameVolume_frame_ne_zero
  let c₀ : (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) →ₗ[ℝ]
      (ae (frameVolume frame)).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :=
    { toFun := fun p => ((fun _ => p : HalfTurn → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
        (ae (frameVolume frame)).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hc₀ : Function.Injective c₀ := by
    intro p p' h
    obtain ⟨x, hx⟩ := (Germ.coe_eq.mp h).exists
    exact hx
  let T : ℝ → Module.End ℝ (Fin 2 → ℝ) := fun t =>
    LinearMap.pi fun i => halfTurnBranch t i • LinearMap.proj i
  have hT : ∀ t (x : Fin 2 → ℝ) i, T t x i = halfTurnBranch t i * x i := fun _ _ _ => rfl
  have hd : ∀ t i, T t (Pi.basisFun ℝ (Fin 2) i) =
      halfTurnBranch t i • Pi.basisFun ℝ (Fin 2) i := by
    intro t i
    funext j
    rw [hT, Pi.smul_apply, smul_eq_mul, Pi.basisFun_apply, Pi.single_apply]
    split_ifs with h
    · rw [h]
    · simp
  have hev : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ μ ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2),
      SpectralFlow.eigenspace (linearizationOperator isLocalFrameOn_frame (frame 1)
        (fun _ => (t / 4) • (1 : ℍ[ℝ])) (fun _ => ![0, 8, 0])) μ =
        ((T t).eigenspace μ).map (c₀ ∘ₗ halfTurnKernelMap t) := by
    intro t ht μ hμ
    have hμ' : |μ| ≤ 1 / 2 := abs_le.mpr hμ
    ext g
    rw [mem_eigenspace_linearizationOperator, Submodule.mem_map]
    constructor
    · rintro ⟨J, rfl, h⟩
      obtain ⟨p, rfl, hp⟩ := (linearization_halfTurnFrame_eq_smul_iff ht hμ' J).mp h
      obtain ⟨x, hx, rfl⟩ := (halfTurnModel_eq_smul_iff ht hμ' p).mp hp
      refine ⟨x, ?_, ?_⟩
      · rw [Module.End.mem_eigenspace_iff]
        funext i
        exact hx i
      · exact (sobolevInclusion_eq_of_ae_eq _ _ (halfTurnConstJet_ae _)).symm
    · rintro ⟨x, hx, rfl⟩
      rw [Module.End.mem_eigenspace_iff] at hx
      have hx' : ∀ i, halfTurnBranch t i * x i = μ * x i := fun i => congrFun hx i
      exact ⟨halfTurnConstJet (halfTurnKernelMap t x),
        sobolevInclusion_eq_of_ae_eq _ _ (halfTurnConstJet_ae _),
        (linearization_halfTurnFrame_eq_smul_iff ht hμ' _).mpr
          ⟨_, rfl, (halfTurnModel_eq_smul_iff ht hμ' _).mpr ⟨x, hx', rfl⟩⟩⟩
  have key := SpectralFlow.isSpectralFlow_of_eigenspace_eq_map_family
    (fun t => c₀ ∘ₗ halfTurnKernelMap t) (Pi.basisFun ℝ (Fin 2)) T halfTurnBranch hd
    (fun t => linearizationOperator isLocalFrameOn_frame (frame 1)
      (fun _ => (t / 4) • (1 : ℍ[ℝ])) (fun _ => ![0, 8, 0])) (α := 0) (β := 1) (a := 1 / 2)
    (fun t ht => hc₀.comp (halfTurnKernelMap_injective ht)) zero_le_one (by norm_num)
    (fun t ht i => abs_halfTurnBranch_lt ht i)
    (fun i => (continuous_halfTurnBranch i).continuousOn) hev
  have h1 : {i | 0 ≤ halfTurnBranch 1 i} = {1} := by
    ext i
    fin_cases i
    · simpa using halfTurnBranch_one_zero_neg
    · simpa using halfTurnBranch_one_one_nonneg
  have h0 : {i | 0 ≤ halfTurnBranch 0 i} = Set.univ := by
    ext i
    simp [halfTurnBranch_zero]
  rw [h1, h0, Set.ncard_singleton, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_fin] at key
  norm_num at key
  exact key

/-- **An odd spectral flow on a closed manifold.**  The path of operators of the constant
configuration with spinor `1 / 4` and gauge field `A₀ + 8 i θ¹` on the half-turn manifold has
spectral flow `-1`, and the sign of the configuration is `(-1) ^ 1`. -/
theorem isSpectralFlow_linearizationPath_halfTurnConstJet :
    SpectralFlow.IsSpectralFlow
        (linearizationPath isLocalFrameOn_frame (frame 1)
          (halfTurnConstJet (((1 / 4 : ℝ) • (1 : ℍ[ℝ]), ![0, 8, 0]) : ℍ[ℝ] × (Fin 3 → ℝ))))
        0 1 (-1) ∧
      monopoleSign isLocalFrameOn_frame (frame 1)
        (halfTurnConstJet (((1 / 4 : ℝ) • (1 : ℍ[ℝ]), ![0, 8, 0]) : ℍ[ℝ] × (Fin 3 → ℝ))) =
        (-1) ^ 1 := by
  have hu : ∀ x : HalfTurn, frame 1 x ≠ 0 := fun x h => by
    have h1 := isLocalFrameOn_frame.coeff_self (mem_univ x) 1 1
    rw [h, map_zero, if_pos rfl] at h1
    exact zero_ne_one h1
  refine (fun h => ⟨h, monopoleSign_eq_neg_one_pow _
    ⟨contMDiff_totalSpace_of_isLocalFrameOn isLocalFrameOn_frame 1, hu⟩ _ h⟩) ?_
  refine isSpectralFlow_linearizationOperator_halfTurnFrame.congr_family fun t _ => ?_
  have hae := halfTurnConstJet_ae (((1 / 4 : ℝ) • (1 : ℍ[ℝ]), ![0, 8, 0]) : ℍ[ℝ] × (Fin 3 → ℝ))
  unfold linearizationPath linearizationOperator
  rw [linearization_congr_ae isLocalFrameOn_frame (frame 1)
    (ψ := fun _ => (t / 4) • (1 : ℍ[ℝ])) (a := fun _ => ![0, 8, 0])
    (ψ' := fun x => t • ((halfTurnConstJet
      (((1 / 4 : ℝ) • (1 : ℍ[ℝ]), ![0, 8, 0]) : ℍ[ℝ] × (Fin 3 → ℝ))).1 x).1.1)
    (a' := fun x => ((halfTurnConstJet
      (((1 / 4 : ℝ) • (1 : ℍ[ℝ]), ![0, 8, 0]) : ℍ[ℝ] × (Fin 3 → ℝ))).1 x).1.2) ?_ ?_]
  · filter_upwards [hae] with x hx
    rw [hx, smul_smul]
    congr 1
    ring
  · filter_upwards [hae] with x hx
    rw [hx]

/-- **A configuration of sign `-1` on a closed manifold.**  On the half-turn manifold, the
quotient of the flat three-torus by a fixed point free half turn, the constant configuration
with spinor `1 / 4` and gauge field `A₀ + 8 i θ¹` has sign `-1`: the spectral flow of its path
of operators is `-1`, an odd number. -/
theorem monopoleSign_halfTurnConstJet :
    monopoleSign isLocalFrameOn_frame (frame 1)
      (halfTurnConstJet (((1 / 4 : ℝ) • (1 : ℍ[ℝ]), ![0, 8, 0]) : ℍ[ℝ] × (Fin 3 → ℝ))) = -1 := by
  rw [isSpectralFlow_linearizationPath_halfTurnConstJet.2]
  norm_num

end HalfTurn

section TorusAffine

open Manifold.FlatTorus

/-- **Small eigenvalues on the flat three-torus, with a gauge field.**  For the constant
configuration with the real spinor `t`, `|t| ≤ 1`, and the gauge field `A₀ + i s θ²`,
`|s| ≤ 1`, the elements `J` of `L²_1` with `T J = μ J`, `|μ| ≤ 2`, are the constant triples
which are eigenvectors for `μ` of the part of order zero of `T`. -/
theorem linearization_torusFrame_affine_eq_smul_iff {t s μ : ℝ} (ht : |t| ≤ 1) (hs : |s| ≤ 1)
    (hμ : |μ| ≤ 2)
    (J : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) (isLocalFrameOn_torusFrame (d := 3)))) :
    linearization isLocalFrameOn_torusFrame (torusFrame 2) (fun _ => t • (1 : ℍ[ℝ]))
        (fun _ => ![0, 0, s]) J =
        μ • sobolevInclusion isLocalFrameOn_torusFrame (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) J ↔
      ∃ p : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ, J = torusConstJet p ∧ torusAffineModel t s p = μ • p := by
  constructor
  · intro h
    rw [linearization_eq_of_ae_eq _ _ _ _ J (ae_of_all _ fun _ => rfl),
      sobolevInclusion_eq_of_ae_eq _ J (ae_of_all _ fun _ => rfl), ← Germ.coe_smul] at h
    obtain ⟨p, hp, hJ⟩ := exists_eq_torusConstJet_of_linearizationSymbol_affine_eq_smul ht hs hμ J
      (Germ.coe_eq.mp h)
    exact ⟨p, hJ, hp⟩
  · rintro ⟨p, rfl, hp⟩
    rw [linearization_eq_of_ae_eq _ _ _ _ _ (torusConstJet_ae p),
      sobolevInclusion_eq_of_ae_eq _ _ (torusConstJet_ae p), ← Germ.coe_smul]
    congr 1
    funext q
    have h := linearizationSymbol_torusFrame_affine q t s (p, 0)
    simp only [Pi.zero_apply, torusPrincipal_apply_zero, Finset.sum_const_zero, add_zero] at h
    rw [h, hp]
    rfl

/-- The spectral flow along a path of constant configurations of the flat three-torus, with
real spinor `τ t` and gauge field `A₀ + i σ t θ²`, `0 ≤ τ t, σ t ≤ 1`: if the eight
eigenvalues of the part of order zero move continuously and the maps `F t` onto its
eigenvectors are injective, the spectral flow over `[0, 1]` is the number of non-negative
eigenvalues at `t = 1` minus that at `t = 0`. -/
theorem isSpectralFlow_linearizationOperator_torusFrame_of_eigenMap {τ σ : ℝ → ℝ}
    (F : ℝ → (Fin 8 → ℝ) →ₗ[ℝ] ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)
    (hτ : ∀ t ∈ Set.Icc (0 : ℝ) 1, τ t ∈ Set.Icc (0 : ℝ) 1)
    (hσ : ∀ t ∈ Set.Icc (0 : ℝ) 1, σ t ∈ Set.Icc (0 : ℝ) 1)
    (hF : ∀ t ∈ Set.Icc (0 : ℝ) 1, Function.Injective (F t))
    (hN : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ (μ : ℝ) (p : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ),
      torusAffineModel (τ t) (σ t) p = μ • p ↔
        ∃ x : Fin 8 → ℝ, (∀ i, torusAffineBranch (τ t) (σ t) i * x i = μ * x i) ∧ F t x = p)
    (hcont : ∀ i, ContinuousOn (fun t => torusAffineBranch (τ t) (σ t) i) (Set.Icc 0 1)) :
    SpectralFlow.IsSpectralFlow
      (fun t => linearizationOperator (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2)
        (fun _ => τ t • (1 : ℍ[ℝ])) (fun _ => ![0, 0, σ t])) 0 1
      ((Set.ncard {i | 0 ≤ torusAffineBranch (τ 1) (σ 1) i} : ℤ) -
        (Set.ncard {i | 0 ≤ torusAffineBranch (τ 0) (σ 0) i} : ℤ)) := by
  have hne : (ae (frameVolume (torusFrame (d := 3)))).NeBot :=
    ae_neBot.mpr frameVolume_torusFrame_ne_zero
  let c₀ : (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) →ₗ[ℝ]
      (ae (frameVolume (torusFrame (d := 3)))).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :=
    { toFun := fun p => ((fun _ => p : FlatTorus 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
        (ae (frameVolume (torusFrame (d := 3)))).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hc₀ : Function.Injective c₀ := by
    intro p p' h
    obtain ⟨x, hx⟩ := (Germ.coe_eq.mp h).exists
    exact hx
  let T : ℝ → Module.End ℝ (Fin 8 → ℝ) := fun t =>
    LinearMap.pi fun i => torusAffineBranch (τ t) (σ t) i • LinearMap.proj i
  have hT : ∀ t (x : Fin 8 → ℝ) i, T t x i = torusAffineBranch (τ t) (σ t) i * x i :=
    fun _ _ _ => rfl
  have hd : ∀ t i, T t (Pi.basisFun ℝ (Fin 8) i) =
      torusAffineBranch (τ t) (σ t) i • Pi.basisFun ℝ (Fin 8) i := by
    intro t i
    funext j
    rw [hT, Pi.smul_apply, smul_eq_mul, Pi.basisFun_apply, Pi.single_apply]
    split_ifs with h
    · rw [h]
    · simp
  have hev : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ μ ∈ Set.Icc (-2 : ℝ) 2,
      SpectralFlow.eigenspace (linearizationOperator (isLocalFrameOn_torusFrame (d := 3))
        (torusFrame 2) (fun _ => τ t • (1 : ℍ[ℝ])) (fun _ => ![0, 0, σ t])) μ =
        ((T t).eigenspace μ).map (c₀ ∘ₗ F t) := by
    intro t ht μ hμ
    have ht' : |τ t| ≤ 1 := by
      rw [abs_of_nonneg (hτ t ht).1]
      exact (hτ t ht).2
    have hs' : |σ t| ≤ 1 := by
      rw [abs_of_nonneg (hσ t ht).1]
      exact (hσ t ht).2
    have hμ' : |μ| ≤ 2 := abs_le.mpr hμ
    ext g
    rw [mem_eigenspace_linearizationOperator, Submodule.mem_map]
    constructor
    · rintro ⟨J, rfl, h⟩
      obtain ⟨p, rfl, hp⟩ := (linearization_torusFrame_affine_eq_smul_iff ht' hs' hμ' J).mp h
      obtain ⟨x, hx, rfl⟩ := (hN t ht μ p).mp hp
      refine ⟨x, ?_, ?_⟩
      · rw [Module.End.mem_eigenspace_iff]
        funext i
        exact hx i
      · exact (sobolevInclusion_eq_of_ae_eq _ _ (torusConstJet_ae _)).symm
    · rintro ⟨x, hx, rfl⟩
      rw [Module.End.mem_eigenspace_iff] at hx
      have hx' : ∀ i, torusAffineBranch (τ t) (σ t) i * x i = μ * x i :=
        fun i => congrFun hx i
      exact ⟨torusConstJet (F t x),
        sobolevInclusion_eq_of_ae_eq _ _ (torusConstJet_ae _),
        (linearization_torusFrame_affine_eq_smul_iff ht' hs' hμ' _).mpr
          ⟨_, rfl, (hN t ht μ _).mpr ⟨x, hx', rfl⟩⟩⟩
  exact SpectralFlow.isSpectralFlow_of_eigenspace_eq_map_family
    (fun t => c₀ ∘ₗ F t) (Pi.basisFun ℝ (Fin 8)) T
    (fun t => torusAffineBranch (τ t) (σ t)) hd
    (fun t => linearizationOperator (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2)
      (fun _ => τ t • (1 : ℍ[ℝ])) (fun _ => ![0, 0, σ t])) (α := 0) (β := 1) (a := 2)
    (fun t ht => hc₀.comp (hF t ht)) zero_le_one two_pos
    (fun t ht i => abs_torusAffineBranch_lt (hτ t ht) (hσ t ht) i) hcont hev

/-- **Formula (II, 23) and Lemma (II, 5.2)(i) of the source on the flat three-torus.**  For the
constant configuration `(1, A₀)` and each of the connections `A₀ + i c θ²`, `0 < c ≤ 1`, in the
place of the base connection, the three spectral flows of formula (II, 23) are computed.  The
operators `T_(0, A₀ + i t c θ²)` along the path of reducible configurations from `(0, A₀)` to
`(0, A₀ + i c θ²)` have spectral flow `-2`: the eight eigenvalues in `[-2, 2]` vanish at
`t = 0`, and at `t = 1` two of them are `-c / 2`.  The operators
`T_(t, A₀ + i (1 - t) c θ²)` along the affine path from `(0, A₀ + i c θ²)` to `(1, A₀)` have
spectral flow `-2`: six of the eight eigenvalues are non-negative at `t = 0` and four at
`t = 1`.  The path of the definition, from `(0, A₀)` to `(1, A₀)`, has the spectral flow
`-4 = (-2) + (-2)`, which is formula (II, 23); the flow along the reducible configurations is
even, and the sign of `(1, A₀)` is `(-1)` to the power of the flow of the affine path from the
other connection, which is Lemma (II, 5.2)(i). -/
theorem isSpectralFlow_linearizationPath_torusConstJet_one_eq_add {c : ℝ} (hc : 0 < c)
    (hc1 : c ≤ 1) :
    SpectralFlow.IsSpectralFlow
        (fun t => linearizationOperator (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2)
          (fun _ => 0) (fun _ => ![0, 0, t * c])) 0 1 (-2) ∧
      SpectralFlow.IsSpectralFlow
        (fun t => linearizationOperator (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2)
          (fun _ => t • (1 : ℍ[ℝ])) (fun _ => ![0, 0, (1 - t) * c])) 0 1 (-2) ∧
      SpectralFlow.IsSpectralFlow
        (linearizationPath (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2)
          (torusConstJet ((1, 0) : ℍ[ℝ] × (Fin 3 → ℝ)))) 0 1 (-2 + -2) ∧
      monopoleSign (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2)
        (torusConstJet ((1, 0) : ℍ[ℝ] × (Fin 3 → ℝ))) = (-1) ^ 2 := by
  have hI : ∀ t ∈ Set.Icc (0 : ℝ) 1, t * c ∈ Set.Icc (0 : ℝ) 1 := fun t ht =>
    ⟨mul_nonneg ht.1 hc.le, mul_le_one₀ ht.2 hc.le hc1⟩
  have hs : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) * c ∈ Set.Icc (0 : ℝ) 1 := fun t ht =>
    ⟨mul_nonneg (sub_nonneg.2 ht.2) hc.le,
      mul_le_one₀ (by linarith [ht.1]) hc.le hc1⟩
  have hpos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < t + (1 - t) * c := by
    intro t ht
    rcases ht.1.eq_or_lt with h0 | h0
    · rw [← h0]
      simpa using hc
    · exact add_pos_of_pos_of_nonneg h0 (hs t ht).1
  have hred := isSpectralFlow_linearizationOperator_torusFrame_of_eigenMap
    (τ := fun _ => 0) (σ := fun t => t * c) (fun _ => torusReducibleEigenMap)
    (fun _ _ => ⟨le_rfl, zero_le_one⟩) hI (fun _ _ => torusReducibleEigenMap_injective)
    (fun t ht μ p => torusAffineModel_zero_eq_smul_iff (hI t ht).1 μ p)
    (fun i => (continuous_torusAffineBranch_zero c i).continuousOn)
  have haff := isSpectralFlow_linearizationOperator_torusFrame_of_eigenMap
    (τ := fun t => t) (σ := fun t => (1 - t) * c) (fun t => torusAffineEigenMap t ((1 - t) * c))
    (fun _ ht => ht) hs (fun t ht => torusAffineEigenMap_injective (hs t ht).1 (hpos t ht))
    (fun t ht μ p => torusAffineModel_eq_smul_iff (hs t ht).1 (hpos t ht) μ p)
    (fun i => (continuous_torusAffineBranch c i).continuousOn)
  have e1 : (1 - (1 : ℝ)) * c = 0 := by ring
  have e0 : (1 - (0 : ℝ)) * c = c := by ring
  simp only [zero_smul, one_mul, zero_mul, ncard_nonneg_torusAffineBranch_zero hc,
    ncard_nonneg_torusAffineBranch_zero_zero] at hred
  simp only [e1, e0, ncard_nonneg_torusAffineBranch_one,
    ncard_nonneg_torusAffineBranch_zero hc] at haff
  norm_num at hred haff
  refine ⟨hred, haff, ?_, by rw [monopoleSign_torusConstJet_one]; norm_num⟩
  have h4 : ((-2 : ℤ) + -2) = -4 := by norm_num
  rw [h4]
  exact isSpectralFlow_linearizationPath_torusConstJet_one.1

end TorusAffine

end SeibergWitten
