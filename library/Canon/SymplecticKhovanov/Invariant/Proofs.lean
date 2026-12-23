/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.AdditionalLemmas.SymplecticKhovanov.Proofs.RingCohomology
import Canon.Lemmas.FurtherProofs.SeidelSmith.Braids.BraidLoops
import Canon.Lemmas.FurtherProofs.SeidelSmith.Braids.DataExist
import Canon.Lemmas.FurtherProofs.SeidelSmith.Braids.MarkovMoves
import Canon.Lemmas.FurtherProofs.SeidelSmith.Gluing.InvariantSquare
import Canon.Lemmas.FurtherProofs.SeidelSmith.Proofs.MarkovReduction
import Canon.Lemmas.FurtherProofs.SeidelSmith.SmoothFibre
import Canon.Lemmas.SymplecticKhovanov.Potential.DataExist
import Canon.Lemmas.SymplecticKhovanov.Potential.FlatComparison
import Canon.Lemmas.SymplecticKhovanov.Potential.MatchingExists
import Canon.Lemmas.SymplecticKhovanov.Potential.Proofs.Monodromy
import Canon.SymplecticKhovanov.Invariant.Statements

/-!
# Symplectic Khovanov cohomology is a link invariant

* `SymplecticKhovanov.seidelSmith_isLinkInvariant_proved`.
-/

open scoped Manifold DirectSum ContDiff
open Set Metric KahlerPotential Braid FurtherProofs.SeidelSmith

-- In the statement these instances are not found first.
attribute [local instance 0] CommCStarAlgebra.toNormedCommRing DivisionSemiring.toSemiring
  Semifield.toCommSemiring TopCat.of.chartedSpace

namespace SymplecticKhovanov

open FurtherTheory.SymplecticKhovanov (strictMono_symmetricPoints sum_symmetricPoints) in
open SeidelSmith in
/-- **Seidel–Smith: symplectic Khovanov cohomology is an invariant of oriented links.**

Route: invariance under the two Markov moves, as in the proof of Seidel and Smith.  The results that
they cite or prove first, and the lemmas here:
* asymptotically homogeneous potentials and their critical points on the fibres:
  `SymplecticKhovanov.exists_isSlicePotential`,
  `SymplecticKhovanov.IsSlicePotential.exists_norm_le_fibreEquation`;
* Markov's theorem: `Braid.equivalent_closures_iff_markovEquiv_proved`, used in
  `SeidelSmith.nonempty_equiv_of_markovMoves`;
* Brieskorn and Slodowy on slices: regular values and smooth fibres
  (`FurtherProofs.SeidelSmith.forall_surjective_fderiv_iff`), and the fibres near two or three
  equal eigenvalues (`SeidelSmith.isCoreChart_linearChart`, `SeidelSmith.isCoreChart_coreChart`);
* rescaled parallel transport: `SymplecticKhovanov.IsSlicePotential.exists_isMonodromy`,
  `KahlerPotential.areHamiltonianIsotopicMaps_of_homotopic`;
* relative vanishing cycles of the nested matching:
  `SymplecticKhovanov.IsSlicePotential.exists_isNestedMatchingLagrangian`,
  `KahlerPotential.areHamiltonianIsotopic_of_isNested`;
* isotopies of exact Lagrangian submanifolds extend to Hamiltonian isotopies of the fibres:
  `SeidelSmith.IsRegularFibre.exists_flow_of_isExactPath`;
* Floer's theorems: regular structures (`KahlerPotential.exists_invariantData`), the square of the
  differential and invariance (`KahlerPotential.FloerData.compare`,
  `SeidelSmith.nonempty_discCohomology_equiv`);
* coherent orientations and counts with signs, over every commutative ring:
  `AdditionalLemmas.SymplecticKhovanov.exists_isCohomologyOver` and
  `AdditionalLemmas.SymplecticKhovanov.nonempty_equiv_of_isCohomologyOver`;
* absolute gradings after Kontsevich and Seidel: `KahlerPotential.FloerData.existsUnique_hasDegree`;
* the Maslov indices of the intersection points in the second Markov move, after Robbin and Salamon:
  `SeidelSmith.IsCore.hasAngleDegree`.

Departures: the Markov moves are done for the form that the matrices induce on the slice.  Moser's
theorem (`SymplecticKhovanov.IsSlicePotential.exists_isMoserFamily`) turns it into that of the
potential, and data for the potential have the cohomology of data for the induced form, for the same
braid (`KahlerPotential.InvariantData.exists_flat`).  All gradings refer to one volume form on the
fibres, so that their first cohomology, which vanishes by Slodowy, is not needed.  Invariance of
Floer cohomology is proved on a suspension of the isotopy, not by an analysis of bifurcations.  In
the first Markov move no arcs slide (`SeidelSmith.exists_isJoinedTo_conj`): over symmetric points
the Lagrangian submanifold is the fixed locus of an involution
(`SeidelSmith.lagrangian_eq_of_symmetric`).  In the second one
(`SeidelSmith.exists_data_stabilise`) bundles of spheres of matrices replace the relative vanishing
cycles; they move through submanifolds exact for other potentials
(`SeidelSmith.LinkedAlong.exists_joinedAlong`), and the comparison of strips near the core in which
two bundles meet (`SeidelSmith.IsCore.exists_discCohomology_equiv`) replaces the lemma modelled on
the Thom isomorphism. -/
theorem seidelSmith_isLinkInvariant_proved :
    (∀ n : ℕ, 1 ≤ n →
      (∀ μ : Fin (2 * n) → ℂ, ∑ k, μ k = 0 →
        ((∀ y ∈ fibre n μ, Function.Surjective (fderiv ℂ (adjointQuotient n) y)) ↔
          Function.Injective μ) ∧
        (Function.Injective μ → (fibre n μ).Nonempty ∧
          HigherBord.IsSubmanifold (4 * n) (fibre n μ) ∧
          ∀ y ∈ fibre n μ,
            Module.finrank ℂ
              (LinearMap.ker (fderiv ℂ (adjointQuotient n) y).toLinearMap) = 2 * n)) ∧
      (∀ c : Fin (2 * n - 1) → ℂ, ∃ μ : Fin (2 * n) → ℂ,
        ∑ k, μ k = 0 ∧ adjointQuotient n ⁻¹' {c} = fibre n μ) ∧
      (∀ α : ℝ, n < α → ∃ φ, IsSlicePotential n α φ) ∧
      ∀ (α : ℝ) (φ : ℕ → ℂ → ℝ), IsSlicePotential n α φ →
      (∀ μ : Fin (2 * n) → ℂ, Function.Injective μ → ∑ k, μ k = 0 →
        ∀ a, IsConfigurationOf μ a →
        (∀ p : Path a a,
          ∃ (γ : ℝ → Fin (2 * n) → ℂ) (q : Path a a) (Φ : Slice n → Slice n),
            IsCentredLoop μ γ ∧ IsTraceOf γ q ∧ q.Homotopic p ∧
              KahlerPotential.IsMonodromy (slicePotential n φ) (fun s => fibre n (γ s)) Φ) ∧
        (∀ γ, IsCentredLoop μ γ →
          ∃ Φ, KahlerPotential.IsMonodromy (slicePotential n φ) (fun s => fibre n (γ s)) Φ) ∧
        (∀ (γ γ' : ℝ → Fin (2 * n) → ℂ) (p p' : Path a a) (Φ Φ' : Slice n → Slice n),
          IsCentredLoop μ γ → IsCentredLoop μ γ' → IsTraceOf γ p → IsTraceOf γ' p' →
          KahlerPotential.IsMonodromy (slicePotential n φ) (fun s => fibre n (γ s)) Φ →
          KahlerPotential.IsMonodromy (slicePotential n φ) (fun s => fibre n (γ' s)) Φ' →
          p.Homotopic p' →
          AreHamiltonianIsotopicMaps (slicePotential n φ) (fibre n μ) Φ Φ') ∧
        (∀ (γ γ' γ'' : ℝ → Fin (2 * n) → ℂ) (p p' p'' : Path a a)
          (Φ Φ' Φ'' : Slice n → Slice n),
          IsCentredLoop μ γ → IsCentredLoop μ γ' → IsCentredLoop μ γ'' →
          IsTraceOf γ p → IsTraceOf γ' p' → IsTraceOf γ'' p'' →
          KahlerPotential.IsMonodromy (slicePotential n φ) (fun s => fibre n (γ s)) Φ →
          KahlerPotential.IsMonodromy (slicePotential n φ) (fun s => fibre n (γ' s)) Φ' →
          KahlerPotential.IsMonodromy (slicePotential n φ) (fun s => fibre n (γ'' s)) Φ'' →
          p''.Homotopic (p.trans p') →
          AreHamiltonianIsotopicMaps (slicePotential n φ) (fibre n μ) (Φ' ∘ Φ) Φ'')) ∧
      ∀ t : Fin (2 * n) → ℝ, StrictMono t → ∑ k, t k = 0 →
        (∀ β : BraidGroup (2 * n), ∃ γ, IsBraidLoop t β γ) ∧
        (∀ γ, IsCentredLoop (fun k => (t k : ℂ)) γ → ∃! β, IsBraidLoop t β γ) ∧
        (∀ (β : BraidGroup (2 * n)) γ γ' Φ Φ', IsBraidLoop t β γ → IsBraidLoop t β γ' →
          KahlerPotential.IsMonodromy (slicePotential n φ) (fun s => fibre n (γ s)) Φ →
          KahlerPotential.IsMonodromy (slicePotential n φ) (fun s => fibre n (γ' s)) Φ' →
          AreHamiltonianIsotopicMaps (slicePotential n φ) (fibre n fun k => (t k : ℂ)) Φ Φ') ∧
        (∀ (β β' : BraidGroup (2 * n)) γ γ' γ'' Φ Φ' Φ'',
          IsBraidLoop t β γ → IsBraidLoop t β' γ' → IsBraidLoop t (β * β') γ'' →
          KahlerPotential.IsMonodromy (slicePotential n φ) (fun s => fibre n (γ s)) Φ →
          KahlerPotential.IsMonodromy (slicePotential n φ) (fun s => fibre n (γ' s)) Φ' →
          KahlerPotential.IsMonodromy (slicePotential n φ) (fun s => fibre n (γ'' s)) Φ'' →
          AreHamiltonianIsotopicMaps (slicePotential n φ) (fibre n fun k => (t k : ℂ)) (Φ ∘ Φ')
            Φ'') ∧
        (∃ L, KahlerPotential.IsNestedMatchingLagrangian φ n t L) ∧
        (∀ L, KahlerPotential.IsNestedMatchingLagrangian φ n t L →
          IsCompactExactLagrangian (slicePotential n φ) (fibre n fun k => (t k : ℂ)) L ∧
          IsSpherePower n L ∧
          ∀ L', KahlerPotential.IsNestedMatchingLagrangian φ n t L' →
            AreHamiltonianIsotopic (slicePotential n φ) (fibre n fun k => (t k : ℂ)) L L') ∧
        ∀ β : BraidGroup n,
          (∃ D : KahlerPotential.InvariantData φ n β, D.points = t) ∧
          ∀ (D : KahlerPotential.InvariantData φ n β), D.points = t →
            (∀ x, ∃! k, D.floer.HasDegree x k) ∧
            D.floer.differential ∘ₗ D.floer.differential = 0 ∧
            (∀ (R : Type) [CommRing R], ∃ V, D.IsCohomologyOver R V) ∧
            ∀ Φ, KahlerPotential.IsMonodromy (slicePotential n φ) (fun s => fibre n (D.loop s)) Φ →
              AreHamiltonianIsotopic (slicePotential n φ) (fibre n fun k => (t k : ℂ))
                ((fun x => D.transport x (1 + D.rescaling)) '' D.lagrangian)
                (Φ '' D.lagrangian)) ∧
    ∀ (n n' : ℕ), 1 ≤ n → 1 ≤ n' → ∀ (α α' : ℝ) (φ φ' : ℕ → ℂ → ℝ),
      IsSlicePotential n α φ → IsSlicePotential n' α' φ' →
      ∀ (β : BraidGroup n) (β' : BraidGroup n') (m : ℕ)
      (K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m),
      IsClosure β K → IsClosure β' K' → K.Equivalent K' →
      ∀ (D : KahlerPotential.InvariantData φ n β) (D' : KahlerPotential.InvariantData φ' n' β')
        (k : ℤ),
        Nonempty (D.cohomology k ≃ₗ[ZMod 2] D'.cohomology k) ∧
        ∀ (R : Type) [CommRing R] (V V' : ℤ → ModuleCat R),
          D.IsCohomologyOver R V → D'.IsCohomologyOver R V' → Nonempty (V k ≃ₗ[R] V' k) := by
  refine ⟨fun n hn => ⟨fun μ h0 => ⟨forall_surjective_fderiv_iff hn h0, fun hi =>
    ⟨nonempty_fibre hn h0, isSubmanifold_fibre hn h0 hi, fun y hy =>
      finrank_ker_fderiv_adjointQuotient ((forall_surjective_fderiv_iff hn h0).2 hi y hy)⟩⟩,
    exists_preimage_eq_fibre hn, fun α h => exists_isSlicePotential h, fun α φ hφ =>
      ⟨fun μ _ h0 a ha => ⟨fun p => ?_, fun γ => hφ.exists_isMonodromy hn,
        fun γ γ' p p' Φ Φ' hγ hγ' hp hp' =>
          areHamiltonianIsotopicMaps_of_homotopic hn hφ hγ hγ' hp.hasTrace hp'.hasTrace,
        fun γ γ' γ'' p p' p'' Φ Φ' Φ'' hγ hγ' hγ'' hp hp' hp'' =>
          areHamiltonianIsotopicMaps_comp hn hφ hγ hγ' hγ'' hp.hasTrace hp'.hasTrace
            hp''.hasTrace⟩,
      fun t ht h0 => ?_⟩⟩,
    fun n n' hn hn' α α' φ φ' hφ hφ' β β' m K K' => ?_⟩
  · obtain ⟨γ, q, hγ, hq, H⟩ := exists_isCentredLoop_homotopic h0 ha p
    obtain ⟨Φ, hΦ⟩ := hφ.exists_isMonodromy hn hγ
    exact ⟨γ, q, Φ, hγ, hq.isTraceOf hγ.1.continuous.continuousOn, H, hΦ⟩
  · have ha := isConfigurationOf_real ht
    refine ⟨exists_isBraidLoop ht h0, fun γ => existsUnique_isBraidLoop ht,
      fun β γ γ' Φ Φ' h h' hΦ hΦ' => ?_, fun β β' γ γ' γ'' Φ Φ' Φ'' h h' h'' hΦ hΦ' hΦ'' => ?_,
      (hφ.exists_isNestedMatchingLagrangian ht).imp fun L h => h.1, fun L hL =>
        ⟨isCompactExactLagrangian_of_isNested hn hφ hL, isSpherePower_of_isNested hφ hL,
          fun L' => areHamiltonianIsotopic_of_isNested hn hφ hL⟩,
      fun β => ⟨exists_invariantData hn hφ ht h0 β, ?_⟩⟩
    · obtain ⟨p, hp⟩ := exists_hasTrace_loop h.1 ha
      obtain ⟨p', hp'⟩ := exists_hasTrace_loop h'.1 ha
      exact areHamiltonianIsotopicMaps_of_homotopic hn hφ h.1 h'.1 hp hp' hΦ hΦ'
        (homotopic_of_isBraidLoop ht h h' hp hp')
    · obtain ⟨p, hp⟩ := exists_hasTrace_loop h.1 ha
      obtain ⟨p', hp'⟩ := exists_hasTrace_loop h'.1 ha
      obtain ⟨p'', hp''⟩ := exists_hasTrace_loop h''.1 ha
      exact areHamiltonianIsotopicMaps_comp hn hφ h'.1 h.1 h''.1 hp' hp hp'' hΦ' hΦ hΦ''
        (homotopic_trans_of_isBraidLoop ht h h' h'' hp hp' hp'')
    · rintro D rfl
      obtain ⟨hd, D₀, -, hR⟩ := D.exists_flat hn hφ
      refine ⟨D.floer.existsUnique_hasDegree, hd, fun R _ => ?_,
        fun Φ => D.areHamiltonianIsotopic_image hn hφ⟩
      exact (AdditionalLemmas.SymplecticKhovanov.exists_isCohomologyOver hn D₀ R).imp
        fun V => (hR R V).2
  · intro hK hK' h D D' k
    obtain ⟨-, D₀, h₀, hR⟩ := D.exists_flat hn hφ
    obtain ⟨-, D₀', h₀', hR'⟩ := D'.exists_flat hn' hφ'
    refine ⟨?_, fun R _ V V' hV hV' =>
      AdditionalLemmas.SymplecticKhovanov.nonempty_equiv_of_isCohomologyOver hn hn' hK hK' h
        ((hR R V).1 hV) ((hR' R V').1 hV') k⟩
    obtain ⟨e⟩ := h₀ k
    obtain ⟨e'⟩ := h₀' k
    obtain ⟨f⟩ := nonempty_equiv_of_markovMoves (A := SymplecticKhovanov.InvariantData)
      (V := fun D k => D.cohomology k)
      (fun n hn β => (SeidelSmith.exists_invariantData hn (strictMono_symmetricPoints n)
        (sum_symmetricPoints n) β).nonempty)
      (fun n hn β => InvariantData.nonempty_cohomology_equiv hn)
      (fun n hn i β => InvariantData.nonempty_cohomology_equiv_conj hn i)
      (fun b n i hi β => InvariantData.nonempty_cohomology_equiv_stabilise b i hi)
      hn hn' β β' m K K' hK hK' h D₀ D₀' k
    exact ⟨e.trans (f.trans e'.symm)⟩

end SymplecticKhovanov
