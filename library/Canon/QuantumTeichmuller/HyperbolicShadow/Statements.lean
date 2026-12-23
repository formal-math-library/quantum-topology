/-
The intertwiner invariant of a homotopically aperiodic diffeomorphism of a punctured surface.
-/
import Canon.FareySet.SurfaceSymmetry
import Canon.Hyperbolic.DeckHolonomy
import Canon.QuantumTeichmuller.CuspElements
import Canon.QuantumTeichmuller.HyperbolicShadow
import Canon.QuantumTeichmuller.MappingClassAction
import Canon.Surface.HomotopicallyAperiodic
import Canon.Surface.MeasuredFoliationPair
import Canon.Surface.NielsenThurston
import Canon.Surface.Punctured
import Canon.Topology.Isotopy
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Connected.Basic

/-!
# The intertwiner invariant of Bonahon and Liu

For a homotopically aperiodic diffeomorphism of a punctured surface, the holonomy of the
hyperbolic mapping torus restricted to the fibre is the hyperbolic shadow of one representation
of the polynomial core with trivial central values, and the action of the diffeomorphism on this
representation is the conjugation by an automorphism of its space.  This automorphism is well
defined up to conjugation and a scalar.

The surface is `S`, inside the closed surface `Sbar` of genus `g` as the complement of `k`
points.  Its ideal triangulations are taken up to isotopy, on the universal cover `π : E → S`
with deck group `G` and Farey set `C`, with edges indexed by `Fin n`.
-/

open scoped Manifold ContDiff MatrixGroups
open FareySet FareySet.IdealTriangulation

namespace QuantumTeichmuller

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] [ChartedSpace ℂ S]
  [IsManifold 𝓘(ℝ, ℂ) ∞ S] {G C E : Type} [Group G] [CircularOrder C] [MulAction G C]
  [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E] {π : E → S} {cusp : C → Filter E}

/-- **The intertwiner invariant of a homotopically aperiodic diffeomorphism** (Bonahon–Liu,
Theorem 40, with the construction that it refers to).  Let `S` be a surface of genus `g` with
`k ≥ 1` punctures, `2 g - 2 + k > 0`, `(g, k) ≠ (0, 3)`, oriented by `o`, let `φ` be an
orientation-preserving, homotopically aperiodic diffeomorphism, let `N` be odd and `q` a
primitive `N`-th root of unity.

* There are `n = 6 g - 6 + 3 k` edges, the exponents `σ i j` lie between `-2` and `2`, there is
  one family `Θ` of coordinate changes, and `P c` (one for each of the `k` orbits of cusps) and
  `H` are central, correspond under `Θ` and satisfy `H ^ 2 = ∏ P`.
* An orientation-preserving diffeomorphism is homotopically aperiodic exactly when its mapping
  class is neither periodic nor reducible, and exactly when it is isotopic to a pseudo-Anosov
  homeomorphism, one that stretches a transverse pair of measured foliations of `Sbar` with the
  punctures as marked points.
* Every orientation-preserving diffeomorphism lifts to symmetries of the Farey set, and each
  of these has one action on the quantum Teichmüller space; `Φ` below is such a lift of `φ`.
* There is a holonomy `r` of the fibre of the hyperbolic mapping torus on the deck group, unique up
  to conjugation.  It is injective, is in the component of a Fuchsian homomorphism in the space
  of the injective homomorphisms with parabolic values at the cusps, sends the non-trivial
  elements fixing a cusp to parabolics, is conjugate to its composition with the automorphism of
  every lift `Φ`, and has one tuple of shear-bend parameters along every triangulation.
* There is, up to isomorphism, one irreducible finite-dimensional representation `ρ` of the
  polynomial core with shadow `r` and `ρ P = ρ H = 1`.  It has dimension `N ^ (3 g + k - 3)`,
  and every lift `Φ` has an intertwiner `L`.
* If `ρ'` is such a representation for a conjugate `r'` of `r`, and `L'` an intertwiner for it
  and any lift `Φ'`, then an isomorphism of the spaces carries a non-zero multiple of `L` to `L'`.

Catalogue: qt-thm-w-bonahonliu-intertwiner-invariant-of-a-pseudo-ano
Convention: ideal triangulations are taken up to isotopy on the universal cover, whose cyclic order of cusps is counterclockwise for `o`; the polynomial core is the family of the Chekhov–Fock algebras, as in the source, and its representations are compatible families.
First proved or stated (we believe): Bonahon, Liu (2007), Representations of the quantum Teichmüller space and invariants of surface diffeomorphisms [the invariant]; Chekhov, Fock (1999), Quantum Teichmüller space [construction used]; Thurston (1998), Hyperbolic structures on 3-manifolds, II: Surface groups and 3-manifolds which fiber over the circle [hyperbolic mapping tori]. -/
theorem intertwiner_invariant {ι₀ : S → Sbar} {g k n : ℕ}
    (hS : Surface.IsPuncturedSurface ι₀ g k) (hk : 1 ≤ k) (hgk : 2 < 2 * g + k)
    (hgk' : (g, k) ≠ (0, 3)) (o : Manifold.Orientation 𝓘(ℝ, ℂ) S)
    (T₀ : FareySet.IdealTriangulation G π cusp (Fin n)) (ho : InducesOrientation o π cusp)
    (φ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S) (hφ : o.Preserves o φ)
    (hap : φ.toHomeomorph.IsHomotopicallyAperiodic) (q : ℂˣ) {N : ℕ} (hN : Odd N)
    (hq : IsPrimitiveRoot (q : ℂ) N) :
    (n = 6 * g + 3 * k - 6 ∧
      (∀ (T : FareySet.IdealTriangulation G π cusp (Fin n)) (i j : Fin n),
        T.adjacency i j ∈ Set.Icc (-2 : ℤ) 2) ∧
      (∃! Θ : ∀ T T' : FareySet.IdealTriangulation G π cusp (Fin n),
          T'.InnerFractionAlgebra ℂ q ≃ₐ[ℂ] T.InnerFractionAlgebra ℂ q,
        IsCoordinateChange q Θ) ∧
      (∀ Θ : ∀ T T' : FareySet.IdealTriangulation G π cusp (Fin n),
          T'.InnerFractionAlgebra ℂ q ≃ₐ[ℂ] T.InnerFractionAlgebra ℂ q,
        IsCoordinateChange q Θ → ∀ (T T' : FareySet.IdealTriangulation G π cusp (Fin n)) (c : C),
          Θ T T' (T'.cuspFraction q c) = T.cuspFraction q c ∧
            Θ T T' (T'.surfaceFraction q) = T.surfaceFraction q) ∧
      ∃ v : Fin k → C, (∀ c : C, ∃! j, c ∈ MulAction.orbit G (v j)) ∧
        ∀ T : FareySet.IdealTriangulation G π cusp (Fin n),
          (∀ (c : C) (X : T.InnerFractionAlgebra ℂ q),
            Commute (T.cuspFraction q c) X ∧ Commute (T.surfaceFraction q) X) ∧
          T.surfaceFraction q * T.surfaceFraction q =
            (List.ofFn fun j => T.cuspFraction q (v j)).prod) ∧
    (∀ ψ : Surface.diffeoGroup o (∅ : Set S),
      ((ψ : S ≃ₜ S).IsHomotopicallyAperiodic ↔
        Surface.Mod.IsPseudoAnosov (QuotientGroup.mk ψ : Surface.Mod o ∅)) ∧
      ((ψ : S ≃ₜ S).IsHomotopicallyAperiodic ↔
        ∃ θ : S ≃ₜ S, (ψ : S ≃ₜ S).IsotopicB θ ∧ Surface.IsPseudoAnosovMap ι₀ θ)) ∧
    (∀ ψ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S, o.Preserves o ψ →
      (∃ Φ : orderNormalizer G C, IsSymmetryOver π cusp ψ.toHomeomorph Φ) ∧
        ∀ Φ : orderNormalizer G C, IsSymmetryOver π cusp ψ.toHomeomorph Φ →
          ∃! Ψ : quantumTeichmullerSpace G π cusp (Fin n) q ≃ₐ[ℂ]
            quantumTeichmullerSpace G π cusp (Fin n) q, IsMappingClassAction q Φ Ψ) ∧
    (∃ r, Hyperbolic.IsDeckHolonomy o φ.toHomeomorph T₀.isQuotientCoveringMap r) ∧
    ∀ r, Hyperbolic.IsDeckHolonomy o φ.toHomeomorph T₀.isQuotientCoveringMap r →
      ((∀ r', Hyperbolic.IsDeckHolonomy o φ.toHomeomorph T₀.isQuotientCoveringMap r' →
          ∃ A, r' = (MulAut.conj A).toMonoidHom.comp r) ∧
        Function.Injective r ∧ Hyperbolic.IsInFuchsianComponent T₀.isQuotientCoveringMap r ∧
        (∀ (c : C) (a : G), a • c = c → a ≠ 1 → ∀ M : SL(2, ℂ),
          (M : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = r a →
            (Matrix.SpecialLinearGroup.toGL M).IsParabolic) ∧
        (∀ Φ : orderNormalizer G C, IsSymmetryOver π cusp φ.toHomeomorph Φ → ∃ A, ∀ a a' : G,
          (∀ c : C, (Φ : Equiv.Perm C) (a • c) = a' • (Φ : Equiv.Perm C) c) →
            r a' = A * r a * A⁻¹) ∧
        ∀ T : FareySet.IdealTriangulation G π cusp (Fin n),
          ∃! x, ∃ z, T.IsShearBendCoordinates r z x) ∧
      (∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
        (ρ : CoreRepresentation G π cusp (Fin n) q V),
        (FiniteDimensional ℂ V ∧ ρ.IsIrreducible ∧ (∃ z, ρ.IsHyperbolicShadow N r z) ∧
          ρ.IsCusped) ∧ Module.finrank ℂ V = N ^ (3 * g + k - 3) ∧
        (∀ (W : Type) [AddCommGroup W] [Module ℂ W]
          (τ : CoreRepresentation G π cusp (Fin n) q W), FiniteDimensional ℂ W →
            τ.IsIrreducible → (∃ z, τ.IsHyperbolicShadow N r z) → τ.IsCusped →
              ρ.IsIsomorphic τ) ∧
        ∀ Φ : orderNormalizer G C, IsSymmetryOver π cusp φ.toHomeomorph Φ →
          ∃ L : V ≃ₗ[ℂ] V, ρ.IsIntertwiner Φ L) ∧
      ∀ (A : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)
        (V V' : Type) [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
        (ρ : CoreRepresentation G π cusp (Fin n) q V)
        (ρ' : CoreRepresentation G π cusp (Fin n) q V'),
        FiniteDimensional ℂ V → ρ.IsIrreducible → (∃ z, ρ.IsHyperbolicShadow N r z) →
          ρ.IsCusped → FiniteDimensional ℂ V' → ρ'.IsIrreducible →
          (∃ z, ρ'.IsHyperbolicShadow N ((MulAut.conj A).toMonoidHom.comp r) z) →
          ρ'.IsCusped →
        ∀ Φ Φ' : orderNormalizer G C, IsSymmetryOver π cusp φ.toHomeomorph Φ →
          IsSymmetryOver π cusp φ.toHomeomorph Φ' →
          ∀ (L : V ≃ₗ[ℂ] V) (L' : V' ≃ₗ[ℂ] V'), ρ.IsIntertwiner Φ L → ρ'.IsIntertwiner Φ' L' →
            ∃ (B : V ≃ₗ[ℂ] V') (c : ℂ), c ≠ 0 ∧
              (L' : V' →ₗ[ℂ] V') = c • B.conj (L : V →ₗ[ℂ] V) :=
  sorry

end QuantumTeichmuller
