/-
Asymptotic faithfulness of the quantum SU(n) representations: statements.
-/
import Canon.FurtherTheory.Symplectomorphism
import Canon.QuantumRep.SUn.AtiyahBottForm
import Canon.QuantumRep.SUn.MappingClassRep
import Canon.Surface.ExtensionAut
import Canon.Surface.Hyperelliptic
import Mathlib.Algebra.Group.Subgroup.Ker

/-!
# Asymptotic faithfulness of the quantum `SU(n)` representations

Andersen's theorem: a mapping class acts as a scalar in the quantum `SU(n)` representations of all
levels exactly when it acts trivially on the moduli space of flat connections.  For the mapping
class group of the surface this means that only the identity is a scalar at every level, and in the
case `(g, n, d) = (2, 2, 0)` also the hyperelliptic involution.

The moduli space is that of the surface punctured at `p`, so it is the mapping classes fixing `p`
that act on it, by a homomorphism to the outer automorphisms of the extended fundamental group,
and on the flat sections of the projectivised Verlinde bundles by the quantum representations.
The mapping class group of the closed surface is their image on forgetting `p`.
-/

open FlatConnection
open scoped Manifold ContDiff

namespace QuantumRep.SUn

/-- **Asymptotic faithfulness of the quantum `SU(n)` representations** (Andersen, Theorem 7).  Let
`S` be a closed oriented surface of genus `g ≥ 2` with mapping class group `Γ`, and let `n ≥ 2`
and `d` be such that `n` and `d` are coprime, or `(g, n, d) = (2, 2, 0)`.  Let `M` be the moduli
space of flat `SU(n)`-connections on `S` less the point `p` with holonomy `exp(2πid/n)` round
`p`, read through an orientation-preserving marking `μ`, and let `Q` be `M` with its ample
prequantum bundle.

* The classes fixing `p` act on `M` by symplectomorphisms: by homeomorphisms that restrict to
  symplectomorphisms of the manifold of irreducible connections, all of `M` for coprime `n` and `d`,
  with the form of Atiyah and Bott.
* This action lifts to the line bundle, the Verlinde spaces are finite dimensional, and Hitchin's
  connection exists at every level `k ≥ 1`.
* For each such connection the quantum representation `ρ_k` exists: the connection is projectively
  flat, and the lifts act on its covariantly constant sections.
* A class fixing `p` is in the kernel of every `ρ_k` if and only if it acts as the identity of `M`.
* So for `φ₀ ∈ Γ` some class fixing `p` over `φ₀` is in the kernels of all the `ρ_k` if and only if
  some such class acts as the identity of `M`.  The same holds if the class may depend on `k`.

Catalogue: qt-thm-asymptotic-faithfulness-of-quantum-representations-of-the-ma
First proved or stated (we believe): Andersen (2006), Asymptotic faithfulness of the quantum SU(n) representations of the mapping class groups.
See more: andersen-asymptotic-faithfulness p.17
Convention: `Γ` acts on `M` by symplectomorphisms (its lifts keep `∇`) through classes fixing `p` (p.5), not descending for `gcd(n,d) = 1`: pushes translate by `n`-torsion. So `φ₀` is in `ker ρ_k`, or induces the identity, when a class over it does. `ker ρ_k`: scalars. `μ`, `Q`, `ρ_k` exist. -/
theorem iInter_ker_quantumRepresentation_eq_moduliKernel
    {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] {g : ℕ} (Sg : Surface.ClosedOriented S g) (hg : 2 ≤ g)
    {n : ℕ} (hn : 2 ≤ n) (d : ZMod n)
    (hd : Nat.Coprime d.val n ∨ (g = 2 ∧ n = 2 ∧ d = 0)) (p : S) (q : ({p}ᶜ : Set S)) :
    (∃ μ : Surface.PuncturedExtension p q ≃* SurfaceGroupExtension g,
      MarkingPreservesOrientation Sg.orientation μ) ∧
    (∀ φ₀ : Surface.Mod Sg.orientation (∅ : Set S),
      ∃ φ : Surface.Mod Sg.orientation ({p} : Set S), ForgetsTo φ φ₀) ∧
    (∃ Q : QuantumModuli g n d, Q.IsAmple) ∧
    ∀ (μ : Surface.PuncturedExtension p q ≃* SurfaceGroupExtension g)
      (hμ : MarkingPreservesOrientation Sg.orientation μ),
      (∀ φ : Surface.Mod Sg.orientation ({p} : Set S),
        ∃ α, Surface.Mod.InducesExtensionAut Sg μ φ α) ∧
      ∀ Q : QuantumModuli g n d, Q.IsAmple →
        (haveI := Fact.mk hg
         ∀ φ α, Surface.Mod.InducesExtensionAut Sg μ φ α →
          IsHomeomorph (fun x : SpecialUnitaryModuli g n d => α • x) ∧
          ∃ f : irreducibleModuli g n d → irreducibleModuli g n d, (∀ m, (f m).1 = α • m.1) ∧
            FurtherTheory.IsSymplectomorphism (I := 𝓡 (2 * ((n ^ 2 - 1) * (g - 1))))
              (I' := 𝓡 (2 * ((n ^ 2 - 1) * (g - 1)))) (atiyahBottForm n d) (atiyahBottForm n d) f) ∧
        (∀ α : SurfaceGroupExtension.centreAut g,
          Nonempty (Q.BundleLift fun m m' => m' = α • m)) ∧
        (∀ k h hh, FiniteDimensional ℂ (Q.verlindeFibre k h hh)) ∧
        (∀ k : ℕ+, ∃ u, Q.IsProjectiveHitchinConnection k u) ∧
        (∀ (k : ℕ+) (u : _) (hu : Q.IsProjectiveHitchinConnection k u),
          ∃ ρ, Q.IsQuantumRepresentation k u Sg μ hg (one_le_two.trans hn) hμ hu ρ) ∧
        ∀ (u : ℕ+ → _) (hu : ∀ k, Q.IsProjectiveHitchinConnection k (u k)) (ρ : ∀ _ : ℕ+, _),
          (∀ k, Q.IsQuantumRepresentation k (u k) Sg μ hg (one_le_two.trans hn) hμ (hu k) (ρ k)) →
            (∀ φ α, Surface.Mod.InducesExtensionAut Sg μ φ α →
              (φ ∈ ⨅ k, (ρ k).ker ↔ ∀ x : SpecialUnitaryModuli g n d, α • x = x)) ∧
            (∀ φ₀, (∃ φ ∈ ⨅ k, (ρ k).ker, ForgetsTo φ φ₀) ↔ φ₀ ∈ moduliKernel Sg μ n d) ∧
            ⋂ k, {φ₀ : Surface.Mod Sg.orientation (∅ : Set S) |
                ∃ φ ∈ (ρ k).ker, ForgetsTo φ φ₀} =
              moduliKernel Sg μ n d :=
  sorry

/-- **Andersen's theorem on the quantum `SU(n)` representations** (Theorem 1).  Let `S` be a
closed oriented surface of genus `g ≥ 2` with mapping class group `Γ`, let `p` be a point of `S`,
and let `n ≥ 2` and `d` be such that `n` and `d` are coprime, or `(g, n, d) = (2, 2, 0)`.

* The Verlinde spaces `V_k` over the points of Teichmüller space are finite dimensional.
* Hitchin's connection exists at every level `k ≥ 1`, and it is projectively flat: through every
  non-zero vector of every fibre passes a covariantly constant section of `P(V_k)`.
* The action of the mapping classes on `M` lifts to the line bundle, and every lift carries
  covariantly constant sections to covariantly constant sections.
* The resulting quantum representation `ρ_k` exists for each such connection.
* The intersection over all levels of the kernels in `Γ` is the subgroup `{1, H}` of order two,
  with `H` the class of the hyperelliptic involution, if `(g, n, d) = (2, 2, 0)`; otherwise it is
  trivial, so that for every mapping class but the identity some level has it outside the kernel.

Catalogue: qt-thm-asymptotic-faithfulness-of-the-quantum-su-n-representations
First proved or stated (we believe): Andersen (2006), Asymptotic faithfulness of the quantum SU(n) representations of the mapping class groups.
See more: andersen-asymptotic-faithfulness p.2
Convention: `Γ` acts on `M` through classes fixing `p` (p.5): for `gcd(n,d) = 1` this does not descend to `Γ`, pushes translating by `n`-torsion. So `φ₀` is in `ker ρ_k` when a class over it is. `ker ρ_k`: classes fixing each flat section, so scalars. `μ`, `Q` and `ρ_k` are asserted to exist. -/
theorem iInter_ker_quantumRepresentation_eq
    {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] {g : ℕ} (Sg : Surface.ClosedOriented S g) (hg : 2 ≤ g)
    {n : ℕ} (hn : 2 ≤ n) (d : ZMod n)
    (hd : Nat.Coprime d.val n ∨ (g = 2 ∧ n = 2 ∧ d = 0)) (p : S) (q : ({p}ᶜ : Set S)) :
    (∃ μ : Surface.PuncturedExtension p q ≃* SurfaceGroupExtension g,
      MarkingPreservesOrientation Sg.orientation μ) ∧
    (∀ φ₀ : Surface.Mod Sg.orientation (∅ : Set S),
      ∃ φ : Surface.Mod Sg.orientation ({p} : Set S), ForgetsTo φ φ₀) ∧
    (∃ Q : QuantumModuli g n d, Q.IsAmple) ∧
    ∀ (μ : Surface.PuncturedExtension p q ≃* SurfaceGroupExtension g)
      (hμ : MarkingPreservesOrientation Sg.orientation μ),
      (∀ φ : Surface.Mod Sg.orientation ({p} : Set S),
        ∃ α, Surface.Mod.InducesExtensionAut Sg μ φ α) ∧
      ∀ Q : QuantumModuli g n d, Q.IsAmple →
        (∀ α : SurfaceGroupExtension.centreAut g,
          Nonempty (Q.BundleLift fun m m' => m' = α • m)) ∧
        (∀ k h hh, FiniteDimensional ℂ (Q.verlindeFibre k h hh)) ∧
        (∀ k : ℕ+, ∃ u, Q.IsProjectiveHitchinConnection k u) ∧
        (∀ (k : ℕ+) (u : _) (hu : Q.IsProjectiveHitchinConnection k u),
          (∀ h hh, ∀ s ∈ Q.verlindeFibre k h hh, s ≠ 0 →
            ∃ T, Q.IsCovariantConstant k u hu.toIsHitchinOperator T ∧ T h = s) ∧
          (∀ α (Ψ : Q.BundleLift fun m m' => m' = α • m) T,
            Q.IsCovariantConstant k u hu.toIsHitchinOperator T →
              Q.IsCovariantConstant k u hu.toIsHitchinOperator (Q.translate α Ψ T)) ∧
          ∃ ρ, Q.IsQuantumRepresentation k u Sg μ hg (one_le_two.trans hn) hμ hu ρ) ∧
        ∀ (u : ℕ+ → _) (hu : ∀ k, Q.IsProjectiveHitchinConnection k (u k)) (ρ : ∀ _ : ℕ+, _),
          ∀ hρ : ∀ k,
            Q.IsQuantumRepresentation k (u k) Sg μ hg (one_le_two.trans hn) hμ (hu k) (ρ k)
              subset_rfl,
          ((g = 2 ∧ n = 2 ∧ d = 0) →
            (∃ H, Surface.IsHyperellipticInvolution Sg H) ∧
            ∀ H, Surface.IsHyperellipticInvolution Sg H → orderOf H = 2 ∧
              ⋂ k, {φ₀ : Surface.Mod Sg.orientation (∅ : Set S) |
                ∃ φ ∈ (ρ k).ker, ForgetsTo φ φ₀} = {1, H}) ∧
          (¬(g = 2 ∧ n = 2 ∧ d = 0) → Q.IsAsymptoticallyFaithful Sg μ hρ) :=
  sorry

end QuantumRep.SUn
