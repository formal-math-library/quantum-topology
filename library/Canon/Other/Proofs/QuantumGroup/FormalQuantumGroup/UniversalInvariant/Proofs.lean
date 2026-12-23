import Canon.Other.Proofs.Lemmas.Manifold.OrientedHomeomorphTrans
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreAxioms.LegCore
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Rescaled.Core
import Canon.Other.Proofs.Lemmas.QuantumGroup.NormalisedSimple
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbyColourInvariance
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.LevelKirby.WRTRoot
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.Separation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.UnifiedInvariant
import Canon.Other.Proofs.Knot.Tangle.BottomTangleClosure
import Canon.Other.Proofs.Manifold.HomologySphere
import Canon.Other.Proofs.QuantumGroup.FormalQuantumGroup.TwistForm
import Canon.Other.Proofs.QuantumGroup.FormalQuantumGroup.UniversalInvariant
import Canon.Other.Proofs.QuantumInvariant.WRT.Manifold

/-!
# Proof of the invariant of homology spheres from the core subalgebra
-/

noncomputable section

namespace Canon.FormalQuantumGroup

/-- The core subalgebra gives an invariant of integral homology spheres.

Route: core axioms (Theorem 2.22, Proposition 2.23, Theorem 4.9):
`IsStandardData.rootUniversalInvariant_mem_coreTensorPower`,
`IsStandardData.existsUnique_isTwistTensorValue`; independence of the word:
`IsStandardData.coreTensorPower_eq`; presentations:
`ClosedOrientedManifold.exists_isFramedPresentation_isPresentedBy`. Departures: the membership is
proved by moving beads, not through generation by the Borromean tangle; invariance is not taken
from the refined Fenn–Rourke calculus: the value is the series of an element of the Habiro ring
with the values of the invariant at the roots in `Z'_g`, which are infinitely many
(`CartanDatum.IsNormalisedSimple.eq_of_forall_isWRTRoot`,
`IsStandardData.exists_habiroRing_twistValue`) and invariant by Kirby's theorem
(`ClosedOrientedManifold.IsLieWRTInvariant.unique`). -/
theorem exists_coreInvariant_proved {I : Type} [Fintype I] [DecidableEq I] (D : CartanDatum I)
    (hD : D.IsSimple) (hshort : ∃ i, D.d i = 1) (d : I → ℂˣ) (hd : ∀ i, (d i : ℂ) = D.d i) :
    (∀ w : List I, ∀ hw : D.IsLongestWord w,
      (∀ w' : List I, ∀ hw' : D.IsLongestWord w',
        coreTensorPower D d w ⟨hD, hshort, hw, hd⟩ 1 =
          coreTensorPower D d w' ⟨hD, hshort, hw', hd⟩ 1) ∧
      ∀ (n : ℕ) (T : BottomTangleDiagram n), T.HasZeroLinkingMatrix → ∀ ε : Fin n → ℤˣ,
        rootUniversalInvariant D d w ⟨hD, hshort, hw, hd⟩ T ∈
            coreTensorPower D d w ⟨hD, hshort, hw, hd⟩ n ∧
          ∃! z, IsTwistTensorValue D d w ε
            (rootUniversalInvariant D d w ⟨hD, hshort, hw, hd⟩ T) z) ∧
    (∀ M : ClosedOrientedManifold 3, IsIntegralHomologySphere M.carrier →
      ∃ (n : ℕ) (T : BottomTangleDiagram n) (ε : Fin n → ℤˣ) (L : SpatialFramedLink),
        T.IsFramedPresentation (fun i ↦ (ε i : ℤ)) L ∧ M.IsPresentedBy L) ∧
    ∃ J : ClosedOrientedManifold 3 → PowerSeries ℂ,
      (∀ M N : ClosedOrientedManifold 3, IsIntegralHomologySphere M.carrier →
        AreOrientedHomeomorphic M.orientation N.orientation → J M = J N) ∧
      ∀ M : ClosedOrientedManifold 3, IsIntegralHomologySphere M.carrier →
        ∀ (n : ℕ) (T : BottomTangleDiagram n) (ε : Fin n → ℤˣ) (L : SpatialFramedLink),
          T.IsFramedPresentation (fun i ↦ (ε i : ℤ)) L → M.IsPresentedBy L →
            ∀ w : List I, ∀ hw : D.IsLongestWord w,
              IsTwistTensorValue D d w ε (rootUniversalInvariant D d w ⟨hD, hshort, hw, hd⟩ T)
                (J M) := by
  classical
  have hDn := hD.isNormalisedSimple_of_exists hshort
  refine ⟨fun w hw ↦ ⟨fun w' hw' ↦ IsStandardData.coreTensorPower_eq _ _, fun n T hT ε ↦ ?_⟩,
    fun M hM ↦ M.exists_isFramedPresentation_isPresentedBy hM, ?_⟩
  · have hx :=
      IsStandardData.rootUniversalInvariant_mem_coreTensorPower ⟨hD, hshort, hw, hd⟩ T hT
    exact ⟨hx, IsStandardData.existsUnique_isTwistTensorValue _ ε hx⟩
  have hN := hDn.1.1.connectionIndex_pos.ne'
  -- the elements of the Habiro ring that have the values of the manifold at all roots
  let V : ClosedOrientedManifold 3 → HabiroRing ℤ → Prop := fun M J ↦
    ∀ (ζ : ℂˣ) (hξ : IsOfFinOrder ((ζ : ℂ) ^ (2 * D.connectionIndex))), D.IsWRTRoot ζ →
      M.IsLieWRTInvariant D ζ (HabiroRing.eval _ hξ J)
  let f : ClosedOrientedManifold 3 → PowerSeries ℂ := fun M ↦
    if h : ∃ J, V M J then habiroSeries h.choose else 0
  have hV : ∀ {M J K}, V M J → V M K → J = K := fun {M J K} hJ hK ↦
    hDn.eq_of_forall_isWRTRoot (fun _ hℓ hle _ ↦ hDn.isWRTRoot_kirbyLevelRoot hℓ hle)
      fun ξ hξ _ ζ hζ he ↦ by
      subst he
      have hξ' := ((Units.coeHom ℂ).isOfFinOrder hζ.1).pow (n := 2 * D.connectionIndex)
      simp only [Units.val_pow_eq_pow_val]
      exact (hJ ζ hξ' hζ).unique (hK ζ hξ' hζ)
  have hf : ∀ {M J}, V M J → f M = habiroSeries J := fun {M J} hJ ↦ by
    simp only [f, dif_pos (⟨J, hJ⟩ : ∃ J, V M J), hV (Exists.choose_spec _) hJ]
  refine ⟨f, fun M N hM hMN ↦ ?_, fun M hM n T ε L hT hL w hw ↦ ?_⟩
  · obtain ⟨n, T, ε, L, hT, hL⟩ := M.exists_isFramedPresentation_isPresentedBy hM
    obtain ⟨i⟩ := hD.2.1
    obtain ⟨u, hu⟩ := hD.1.exists_isLongestWord_cons i
    obtain ⟨J, -, hJ⟩ := (IsStandardData.exists_habiroRing_twistValue hDn
      ⟨hD, hshort, hu, hd⟩ T ε L hT)
    obtain ⟨N', hN', hN'M⟩ := hL
    have hLN : N.IsPresentedBy L := ⟨N', hN', hN'M.trans hMN⟩
    rw [hf (fun ζ hξ ↦ hJ M ζ hξ ⟨N', hN', hN'M⟩), hf (fun ζ hξ ↦ hJ N ζ hξ hLN)]
  · obtain ⟨J, hz, hJ⟩ := (IsStandardData.exists_habiroRing_twistValue hDn
      ⟨hD, hshort, hw, hd⟩ T ε L hT)
    rwa [hf (fun ζ hξ ↦ hJ M ζ hξ hL)]

end Canon.FormalQuantumGroup

end
