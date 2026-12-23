/-
The values of the invariant on a closed connected oriented 3-manifold with the empty link.
-/
import Canon.Bridge.Proofs.BHMV.EmptyLinkClass
import Canon.Bridge.Proofs.BHMV.PairExistence
import Canon.Bridge.Proofs.Surface.ClosedModel

/-!
# The invariant of a closed connected oriented 3-manifold

At a primitive `2p`-th root of unity every closed connected oriented 3-manifold with the empty
link has exactly one value of the invariant of pairs.

## Main results

* `WRT.SO3Star.exists_unique_isPairValue_empty`
-/

noncomputable section

open Canon Set
open scoped Manifold ContDiff

namespace WRT.SO3Star

/-- **Existence and uniqueness.** -/
theorem exists_unique_isPairValue_empty {p : ℕ} {A : ℂˣ} (hp : 3 ≤ p)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (oM : Manifold.Orientation (𝓡 3) M) :
    ∃! z, IsPairValue p A M oM ∅ z := by
  obtain ⟨T, Φ, hΦ⟩ := oM.exists_closedOrientedManifold_other finrank_euclideanSpace_fin
  have : ConnectedSpace T.carrier :=
    Φ.toHomeomorph.surjective.connectedSpace Φ.toHomeomorph.continuous
  obtain ⟨z, hz⟩ := exists_isPairValue T p A (∅ : _root_.Skein.FramedLink (𝓡 3) T.carrier)
  have hback := hΦ.diffeomorph_symm
  refine ⟨z, hz.of_homeomorph (Λ' := ∅) Φ.symm.toHomeomorph Φ.symm.contMDiff hback (by simp),
    fun z' hz' => ?_⟩
  obtain ⟨F, hF, -⟩ := T.exists_pairFunctional (a := A) hp hA
  have h : ∀ w, IsPairValue p A T.carrier (Manifold.Orientation.ofOther T.orientation) ∅ w →
      w = F (SkeinModule.mk T.orientation ℂ A
        (Canon.FramedLink.emptyLink (𝓡 3) T.carrier)) := fun w hw =>
    hF _ _ (isPairValue_toOther hp hA
      (_root_.Skein.OtherBridge.linkClass_eq_empty _ rfl) hw)
  rw [h z hz, h z' (hz'.of_homeomorph (Λ' := ∅) Φ.toHomeomorph Φ.contMDiff hΦ (by simp))]

end WRT.SO3Star
