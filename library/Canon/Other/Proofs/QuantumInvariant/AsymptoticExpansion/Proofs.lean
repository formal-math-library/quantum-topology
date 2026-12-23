import Canon.Other.Proofs.Lemmas.Analysis.PhaseExpansionPolynomial
import Canon.Other.Proofs.Lemmas.Analysis.PhaseExpansionShift
import Canon.Other.Proofs.Lemmas.Braid.SeifertModel
import Canon.Other.Proofs.Lemmas.Manifold.PeriodicSurface.ChernSimonsFinite
import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.Existence
import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.FlatConnection
import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.PresentationExists
import Canon.Other.Proofs.Lemmas.QuantumInvariant.PeriodicTorus.ModelSum
import Canon.Other.Proofs.Lemmas.QuantumInvariant.PeriodicTorus.SectorKernel
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SeifertLatticeSum.RationalExpansion
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SeifertLatticeSum.Vanishing
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.LevelKirby.ModelLinkValue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.LevelKirby.SUn
import Canon.Other.Proofs.CharacterVariety.FlatConnectionDimension
import Canon.Other.Proofs.Manifold.ChernSimons
import Canon.Other.Proofs.Manifold.ChernSimonsGroup
import Canon.Other.Proofs.Manifold.CompactSimpleGroup
import Canon.Other.Proofs.Manifold.GaugeTransformation
import Canon.Other.Proofs.Manifold.MappingTorus
import Canon.Other.Proofs.Manifold.SeifertFibration
import Canon.Other.Proofs.Manifold.SingularHomology
import Canon.Other.Proofs.Manifold.SpectralFlow
import Canon.Other.Proofs.Manifold.Surface
import Canon.Other.Proofs.Manifold.Torsion.FlatConnection
import Canon.Other.Proofs.QuantumGroup.CartanDatum.LieAlgebra
import Canon.Other.Proofs.QuantumGroup.SimpleDatum
import Canon.Other.Proofs.QuantumInvariant.AsymptoticExpansion
import Canon.Other.Proofs.QuantumInvariant.WRT.SUn
import Canon.Other.Proofs.QuantumInvariant.WRT.WittenLie
import Mathlib.Algebra.Lie.BaseChange
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# The asymptotic expansion conjecture for mapping tori of finite order

## Main results

* `Canon.finiteOrderMappingTorus_hasUniformExpansion_proved`
-/

noncomputable section

open Filter Topology
open scoped Manifold ContDiff

-- The statement reads the norms of `ℂ` and `ℝ` by these paths; the lemmas imported here add others.
attribute [local instance 2000] NormedField.toNormedCommRing
attribute [local instance 2100] Real.normedCommRing

namespace Canon

/-- The numerator and denominator of a chain from either sign of its first column. -/
private theorem natAbs_and_sign_mul {P Q q : ℤ} {p : ℕ} (hp : 0 < p)
    (h : (P = p ∧ Q = q) ∨ (P = -p ∧ Q = -q)) : P.natAbs = p ∧ P.sign * Q = q := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp [Int.sign_natCast_of_ne_zero hp.ne']
  · simp [Int.sign_natCast_of_ne_zero hp.ne']

set_option linter.unusedVariables false in
/-- **Theorem of Andersen and Himpel**: mapping tori of finite order diffeomorphisms of surfaces
of genus at least two satisfy the asymptotic expansion conjecture for `SU(n)`.

Route: a departure from the published proof, which starts from the quantisation of moduli spaces
and classifies the components of flat connections; neither is used. The invariant exists by
`ClosedOrientedManifold.existsUnique_isWittenSUInvariant`. The mapping torus has Seifert data
(`IsMappingTorus.exists_seifertDecomposition`) and so a surgery link
(`SeifertDecomposition.exists_seifertModel_isPresentedBy`), whose value is the surgery formula
`CartanDatum.isLinkColourValue_suModelValue`, rewritten by reciprocity as a lattice sum
(`ClosedOrientedManifold.exists_eventually_eq_latticeSum`). Its expansion is
`SeifertSumData.exists_hasPhaseExpansion_latticeSum_sector`; a phase with a nonzero coefficient
belongs to a realisable tuple (`SeifertSumData.exists_realisable_of_expansion`), which is the
Chern–Simons value of a flat connection
(`SeifertDecomposition.exists_flatConnection_of_isRealisable`). These values are finitely many by
`IsMappingTorusProjection.finite_chernSimons`, from a finite cover by surface times circle.
-/
theorem finiteOrderMappingTorus_hasUniformExpansion_proved {S : ClosedOrientedManifold 2} {g : ℕ}
    (hS : IsSurfaceOfType g 0 S.carrier) (hg : 2 ≤ g)
    (f : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.carrier)
    (hf : IsOrientationPreserving S.orientation S.orientation f) {m : ℕ} (hm : 1 ≤ m)
    (hfm : (f.toEquiv : Equiv.Perm S.carrier) ^ m = 1) (M : ClosedOrientedManifold 3)
    (hM : IsMappingTorus M f) (n : ℕ) (hn : 2 ≤ n) :
    (∀ k : ℕ, 1 ≤ k → ∃ z, M.IsWittenSUInvariant n k z) ∧
      ∃ (N : ℕ) (q : Fin (N + 1) → UnitAddCircle), Function.Injective q ∧ q 0 = 0 ∧
        (∀ c : UnitAddCircle, c ∈ Set.range q ↔
          ∃ (A : ∀ x : M.carrier, TangentSpace (𝓡 3) x →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ)
            (s : ℝ),
            IsSUConnection A ∧ IsFlatConnection A ∧ IsChernSimonsInvariant M.orientation A s ∧
              (s : UnitAddCircle) = c) ∧
        ∀ Z : ℕ → ℂ, (∀ k : ℕ, 1 ≤ k → M.IsWittenSUInvariant n k (Z k)) →
          ∃ (d : Fin (N + 1) → ℝ) (b : Fin (N + 1) → ℂ) (a : Fin (N + 1) → ℕ → ℂ),
            (∀ j, ∃ i : ℤ, d j = (i : ℝ) / 2) ∧
              HasUniformExpansion Z q d fun j l ↦ if l = 0 then b j else b j * a j l := by
  have : ConnectedSpace S.carrier := hS.connectedSpace
  have : ConnectedSpace M.carrier := hM.connectedSpace
  obtain ⟨π, hπ⟩ := id hM
  obtain ⟨A₀, h₀, h₀', h₀''⟩ := exists_flatConnection_chernSimons_zero M hn
  obtain ⟨N, q, hq, hq0, hqr⟩ := exists_injective_fin_range_eq
    (hπ.finite_chernSimons hm hfm n) (x := (0 : UnitAddCircle))
    ⟨A₀, 0, h₀, h₀', h₀'', AddCircle.coe_zero _⟩
  refine ⟨fun k _ => (ClosedOrientedManifold.existsUnique_isWittenSUInvariant M hn k).exists,
    N, q, hq, hq0, fun c => by rw [hqr]; exact Iff.rfl, fun Z hZ => ?_⟩
  obtain ⟨D, hs⟩ := hM.exists_seifertDecomposition hf hm hfm
  obtain ⟨m', rfl⟩ : ∃ m', n = m' + 1 := ⟨n - 1, by omega⟩
  have : NeZero m' := ⟨by omega⟩
  obtain ⟨cs, hlen, L, e, hL, hpres, hcol, hcs⟩ := D.exists_seifertModel_isPresentedBy
  set ch : Fin D.count → List ℤ := fun i => cs.get (i.cast hlen.symm) with hch
  have hcsf : List.ofFn ch = cs :=
    List.ext_getElem (by simp [hlen]) fun i h₁ h₂ => by simp [hch]
  obtain ⟨C, a, x, hC⟩ := ClosedOrientedManifold.exists_eventually_eq_latticeSum M
    D.genus D.p D.q hs
    D.p_pos D.eulerNumber_eq_zero ch (fun i => (hcs _ (List.get_mem cs _)).2)
    (fun i => natAbs_and_sign_mul (D.p_pos i) (hcol i)) hpres
    (by rw [hcsf]; simpa using (Fintype.card_congr e).symm)
    (fun k => by rw [hcsf]; exact CartanDatum.isLinkColourValue_suModelValue hn hL) hZ
  have hper := SeifertSumData.isPeriodicFamily_sector (m := m') D.p D.q D.genus
    (Nat.le_of_succ_le hs)
    D.p_pos D.eulerNumber_eq_zero
  obtain ⟨T, c, E, A, hc, hexp, hodd⟩ :=
    SeifertSumData.exists_hasPhaseExpansion_latticeSum_sector
    D.genus D.p D.q (Nat.le_of_succ_le hs) (Nat.succ_pos m') D.p_pos hper
  refine hexp.exists_hasUniformExpansion_shift (fun i hi => ?_) (m' + 1) C a x hC
  refine hexp.eq_zero_of_polynomial hodd fun K P hP => ?_
  by_contra hne
  obtain ⟨j, t, ht, htz⟩ := SeifertSumData.exists_realisable_of_expansion hper
    (fun j => by simp only [SeifertSumData.sector_power]; omega)
    (z := fun i => AddCircle.toCircle (c i))
    ((AddCircle.injective_toCircle one_ne_zero).comp hc) K P hP i hne
  obtain ⟨B, s, h1, h2, h3, h4⟩ := D.exists_flatConnection_of_isRealisable hn _ j t ht
  exact hi (hqr ▸ ⟨B, s, h1, h2, h3, AddCircle.injective_toCircle one_ne_zero (h4.trans htz)⟩)

end Canon

end
