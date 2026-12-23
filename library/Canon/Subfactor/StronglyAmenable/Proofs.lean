import Canon.Bridge.Proofs.Subfactor.Algebra
import Canon.Bridge.Proofs.Subfactor.Assembly
import Canon.Bridge.Proofs.Subfactor.Extremality
import Canon.Bridge.Proofs.Subfactor.Graph
import Canon.Bridge.Proofs.Subfactor.Hyperfinite
import Canon.Bridge.Proofs.Subfactor.Index
import Canon.Bridge.Proofs.Subfactor.Invariant
import Canon.Bridge.Proofs.Subfactor.ModelAlgebra
import Canon.Bridge.Proofs.Subfactor.Tower
import Canon.Lemmas.LambdaLattice.CommutingSquaresMap
import Canon.Lemmas.LambdaLattice.CommutingSquaresTracial
import Canon.Lemmas.Subfactor.ProjectionGraph
import Canon.Lemmas.Subfactor.JonesTowerConjugate
import Canon.Lemmas.Subfactor.TowerLatticeIso
import Canon.Subfactor.StronglyAmenable.Statements
import Canon.Subfactor.Witnesses.RelativeCommutantTracial
import Canon.Other.Proofs.Lemmas.Subfactor.TowerExistence
import Canon.Other.Proofs.Subfactor.StandardInvariant.Proofs

/-!
# Proof of Popa's classification of strongly amenable subfactors
-/

open scoped ENNReal

universe u v

namespace Subfactor

variable {𝔄 : Type} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

/-- A strongly amenable subfactor has a tracial standard invariant on an algebra of the lowest
universe; it is amenable, with its trace extremal on `⋃ j, A 0 j`. -/
theorem exists_tracial_standardInvariant {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {N M : VonNeumannAlgebra H}
    (h : IsStronglyAmenable N M) :
    ∃ (𝔅 : Type) (_ : Ring 𝔅) (_ : StarRing 𝔅) (_ : Algebra ℂ 𝔅) (_ : StarModule ℂ 𝔅)
      (L : LambdaLattice 𝔅), IsStandardInvariant N M L.toCommutingSquareLattice ∧
        L.IsAmenable ∧ L.IsExtremalOn (L.core 0) := by
  obtain ⟨-, -, -, -, -, -, B, _, _, _, _, T, e, tr, hT, hg, -⟩ := id h
  have hext := isExtremal_of_graphNorm_sq_eq hT hg
  obtain ⟨𝔅, i₁, i₂, i₃, i₄, G, hG⟩ := (Tower.lattice hT).exists_isomorphic_type
  have hG' := hG.symm
  obtain ⟨τ, hτ⟩ := hG'.exists_isTrace.2 ⟨_, Tower.isTrace_lattice hT hext⟩
  have hinv : IsStandardInvariant N M G := by
    obtain ⟨φ, h₁, h₂, h₃, h₄⟩ := id hG'
    refine ⟨hG'.isStandard (Tower.lattice_isStandard hT), B, _, _, _, _, T, e, tr, hT, φ,
      fun i j x => h₁ i j x, fun j => congrArg Subtype.val (h₂ j), fun i j x z hz => ?_,
      fun i => ?_⟩
    · rw [h₃ i j x ⟨φ x, (h₁ i (j + 1) x).1 x.2⟩ rfl]
      exact Tower.tr_lattice_condR_mul hT i j _ hz
    · obtain ⟨n, a, b, hab⟩ := Tower.exists_isBasisPairAt hT.isAlgebraic i
      refine ⟨n, a, b, hab.1, hab.2.1, hab.2.2, fun j x => ?_⟩
      rw [h₄ i j x ⟨φ x, (h₁ i j x).1 x.2⟩ rfl]
      exact Tower.lattice_condL hT hab j _
  rw [← hτ.toCommutingSquareLattice_toLambdaLattice] at hinv
  exact ⟨𝔅, i₁, i₂, i₃, i₄, hτ.toLambdaLattice, hinv,
    ((isStronglyAmenable_iff_of_isStandardInvariant hinv).1 h).2.2⟩

/-- An inclusion of hyperfinite factors of type II₁ with an amenable tracial standard
invariant whose trace is extremal on `⋃ j, A 0 j` has a trace-preserving model in the space-free
library, with the same standard invariant, an amenable principal graph and an extreme trace on the
row `N′ ∩ M_k`. -/
theorem exists_stronglyAmenable_model {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {N M : VonNeumannAlgebra H} (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor)
    (hle : N ≤ M) (hfin : VonNeumannAlgebra.jonesIndex N M ≠ ⊤) (hN' : N.IsHyperfiniteB)
    (hM' : M.IsHyperfiniteB) {L : LambdaLattice 𝔄} (hL : L.IsStandard)
    (hinv : IsStandardInvariant N M L.toCommutingSquareLattice)
    (hsa : L.IsAmenable ∧ L.IsExtremalOn (L.core 0)) :
    ∃ (M' : Type u) (_ : CStarAlgebra M') (_ : Canon.FiniteVonNeumannAlgebra M')
      (_ : Canon.IIOneFactor M') (θ : M' ≃⋆ₐ[ℂ] M.toStarSubalgebra) (P : Canon.Subfactor M'),
      (∀ x, (θ x : H →L[ℂ] H) ∈ N ↔ x ∈ P) ∧ Canon.IsHyperfinite M' ∧ Canon.IsHyperfinite P ∧
        P.IsStandardInvariant (L.toOther hL) ∧ ∃ T : P.JonesTower,
          T.principalGraph.graphNorm ^ 2 = P.index ∧
            Canon.Subfactor.IsExtremeTracialState (A := T.evenRow)
              (fun k => T.commutantIncl (Nat.zero_le k))
              (fun k => T.commutantTr (Nat.zero_le k)) := by
  obtain ⟨τ, hτ⟩ := hM.2.2
  obtain ⟨M', _, _, _, θ, P, hθ, hP⟩ := VonNeumannAlgebra.exists_other_model hN hM hle hτ
  have hPfin : P.HasFiniteIndex :=
    hasFiniteIndex_other_of_starAlgEquiv hM.1 hle hτ hfin θ hθ P hP
  obtain ⟨T'⟩ := P.nonempty_jonesTower hPfin
  obtain ⟨U, e', hU, he', hJ'⟩ := exists_isJonesTower_union hN hM hle hτ hfin θ hθ P hP T'
  have hT' := isStandardInvariant_other_of_isJonesTower T' U e' hU he' hJ' L hinv hL
  obtain ⟨α, hα⟩ := exists_starAlgEquiv_subfactor hle θ P hP
  have hPhyp : Canon.IsHyperfinite P :=
    VonNeumannAlgebra.isHyperfinite_other_of_starAlgEquiv (hτ.of_le hle) hN' α fun x => by
      rw [hα]
      exact hθ x
  have hMhyp := VonNeumannAlgebra.isHyperfinite_other_of_starAlgEquiv hτ hM' θ hθ
  exact ⟨M', _, _, _, θ, P, hP, hMhyp, hPhyp, ⟨T', hT'⟩, T',
    L.graphNorm_principalGraph_sq_other T' hL hT' hsa.1,
    L.isExtremeTracialState_commutantTr T' hL hT' hsa.2⟩

/-- **Popa's classification of strongly amenable subfactors.**

Route: the standard invariants exist by `exists_tracial_standardInvariant`. Conjugate inclusions
have the same Jones towers (`IsJonesTower.of_starAlgEquiv`), so their standard invariants are
isomorphic (`Tower.isomorphic_of_realisations`). Conversely the two inclusions are given space-free
models (`exists_stronglyAmenable_model`), which have tunnels (`Canon.Subfactor.exists_isTunnel`).
They are amenable (`Canon.Subfactor.exists_isAmenableTunnel_of_extreme`) by the Følner condition for
the principal graph (`Canon.Subfactor.JonesTower.exists_folnerLevel`). Popa's theorem that such a
tunnel, moved by unitaries, generates
(`Canon.Subfactor.PopaClassification.IsAmenableTunnel.exists_generating`), with his local
quantization (`Canon.Subfactor.PopaClassification.IsAmenableTunnel.exists_quantization`), then gives
the conjugacy, `Canon.Subfactor.areConjugate_of_isIsomorphic_of_extreme`. Departures: the tracial
invariants come from the extremality of amenable inclusions (`isExtremal_of_graphNorm_sq_eq`,
`exists_tracial_standardInvariant`), and their traces the isomorphism preserves
(`LambdaLattice.isomorphic_toCommutingSquareLattice_iff`); hyperfiniteness replaces hypertraces in
the construction of the tunnel; of the two rows of relative commutants only `N′ ∩ M_k` is asked to
have an extreme trace, as in the definition of strong amenability; at index `1` the models are
conjugate by the uniqueness of the hyperfinite factor (`exists_starAlgEquiv_of_isHyperfinite`). -/
theorem exists_starAlgEquiv_iff_standardInvariant_isomorphic_proved {H : Type u} {K : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (N M : VonNeumannAlgebra H) (P Q : VonNeumannAlgebra K) (hNM : N ≤ M) (hPQ : P ≤ Q)
    (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hP : P.IsIIOneFactor) (hQ : Q.IsIIOneFactor)
    (hN' : N.IsHyperfiniteB) (hM' : M.IsHyperfiniteB) (hP' : P.IsHyperfiniteB)
    (hQ' : Q.IsHyperfiniteB) (hNMfin : VonNeumannAlgebra.jonesIndex N M < ∞)
    (hPQfin : VonNeumannAlgebra.jonesIndex P Q < ∞)
    (hNMsa : IsStronglyAmenable N M) (hPQsa : IsStronglyAmenable P Q) :
    ((∃ (𝔄 : Type) (_ : Ring 𝔄) (_ : StarRing 𝔄) (_ : Algebra ℂ 𝔄) (_ : StarModule ℂ 𝔄)
          (G : CommutingSquareLattice 𝔄), IsStandardInvariant N M G) ∧
        ∃ (𝔅 : Type) (_ : Ring 𝔅) (_ : StarRing 𝔅) (_ : Algebra ℂ 𝔅) (_ : StarModule ℂ 𝔅)
          (G : CommutingSquareLattice 𝔅), IsStandardInvariant P Q G) ∧
    ((∃ θ : M.toStarSubalgebra ≃⋆ₐ[ℂ] Q.toStarSubalgebra,
        ∀ x : M.toStarSubalgebra, (θ x : K →L[ℂ] K) ∈ P ↔ (x : H →L[ℂ] H) ∈ N) ↔
      ∀ (𝔄 𝔅 : Type) [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
        [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]
        (G₁ : CommutingSquareLattice 𝔄) (G₂ : CommutingSquareLattice 𝔅),
        IsStandardInvariant N M G₁ → IsStandardInvariant P Q G₂ → G₁.Isomorphic G₂) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · obtain ⟨𝔄, _, _, _, _, L, hL, -⟩ := exists_tracial_standardInvariant hNMsa
    exact ⟨𝔄, _, _, _, _, _, hL⟩
  · obtain ⟨𝔅, _, _, _, _, L, hL, -⟩ := exists_tracial_standardInvariant hPQsa
    exact ⟨𝔅, _, _, _, _, _, hL⟩
  constructor
  · rintro ⟨θ, hθ⟩ 𝔄 𝔅 _ _ _ _ _ _ _ _ G₁ G₂ h₁ h₂
    obtain ⟨-, B, _, _, _, _, T, e, t, hJ, φ, hφ⟩ := h₁
    obtain ⟨-, B', _, _, _, _, T', e', t', hJ', φ', hφ'⟩ := h₂
    exact Tower.isomorphic_of_realisations (hJ.of_starAlgEquiv hP hQ hPQ hPQfin.ne θ hθ) hJ'
      φ hφ φ' hφ'
  · intro hall
    obtain ⟨𝔄, _, _, _, _, L, hL, hLsa⟩ := exists_tracial_standardInvariant hNMsa
    obtain ⟨𝔅, _, _, _, _, L', hL', hL'sa⟩ := exists_tracial_standardInvariant hPQsa
    have hst : L.IsStandard := hL.1
    have hst' : L'.IsStandard := hL'.1
    obtain ⟨M', _, _, _, α, N₀, hα, hMh, hNh, hLinv, T₀, hTn, hTe⟩ :=
      exists_stronglyAmenable_model hN hM hNM hNMfin.ne hN' hM' hst hL hLsa
    obtain ⟨Q', _, _, _, β, P₀, hβ, hQh, hPh, hLinv', T₀', hTn', hTe'⟩ :=
      exists_stronglyAmenable_model hP hQ hPQ hPQfin.ne hP' hQ' hst' hL' hL'sa
    refine exists_starAlgEquiv_of_areConjugate N M P Q α N₀ hα β P₀ hβ ?_
    exact Canon.Subfactor.areConjugate_of_isIsomorphic_of_extreme hMh hNh hQh hPh T₀ T₀' hTn hTn'
      hTe hTe' hLinv hLinv' (LambdaLattice.toOther_isIsomorphic hst hst'
        (LambdaLattice.isomorphic_toCommutingSquareLattice_iff.1 (hall 𝔄 𝔅 _ _ hL hL')))

end Subfactor
