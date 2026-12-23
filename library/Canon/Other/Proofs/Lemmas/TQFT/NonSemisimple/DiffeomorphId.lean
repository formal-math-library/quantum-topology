import Canon.Other.Proofs.Lemmas.Manifold.DiffeomorphOrientation
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Carried
import Canon.Other.Proofs.TQFT.NonSemisimple.DecoratedCobordism

/-!
# The identity diffeomorphism of a decorated cobordism

The identity carries every ribbon graph to itself with the constant deformation of the framing,
so a decorated cobordism is diffeomorphic to itself.

## Main results

* `Canon.EmbeddedRibbonGraph.isCarriedBy_id`;
* `Canon.DecoratedCobordism.isDiffeomorphic_refl`.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon

namespace EmbeddedRibbonGraph

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
/-- The identity carries a ribbon graph to itself. -/
theorem isCarriedBy_id (T : EmbeddedRibbonGraph κ Coupon I M) : IsCarriedBy id T T := by
  have hd : ∀ (x : M) (v : E), (differential I I id x v : E) = v := fun x v ↦ by
    rw [differential, mfderiv_id]
    rfl
  have hsnd : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (Prod.snd : ℝ × ℝ → ℝ) :=
    contMDiff_iff_contDiff.2 contDiff_snd
  refine ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl,
    fun c ↦ ⟨id, contDiff_id, bijOn_id _, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩, fun i ↦ ?_, fun i ↦ ?_⟩
  · refine ⟨CircleReparam.id, fun p ↦ T.loop i p.2, ⟨fun _ _ ↦ rfl,
      ((T.isFramedLinkBand.smooth i).comp hsnd).contMDiffOn, fun u _ t _ ↦ ⟨rfl, ?_⟩,
      fun t _ ↦ ⟨(hd _ _).symm, rfl⟩, fun u _ t h ↦ h.elim⟩,
      fun u t ↦ T.isFramedLinkBand.periodic i t⟩
    show LinearIndependent ℝ (M := E)
      ![mfderivWithin 𝓘(ℝ) I (fun v ↦ (T.loop i v).proj) univ t (1 : ℝ), _]
    rw [mfderivWithin_univ]
    exact T.isFramedLinkBand.independent i t
  · refine ⟨IntervalReparam.id, fun p ↦ T.edge i p.2, fun _ _ ↦ rfl,
      (T.smooth_edge i).comp hsnd.contMDiffOn fun p hp ↦ hp.2, fun u _ t ht ↦
        ⟨rfl, T.independent_edge i t ht⟩, fun t _ ↦ ⟨(hd _ _).symm, rfl⟩,
      fun u _ t _ ↦ ⟨1, one_pos, (one_smul ℝ _).symm⟩⟩

end EmbeddedRibbonGraph

namespace DecoratedCobordism

variable {r : ℕ} [r.AtLeastTwo] {S T : DecoratedSurface r}

/-- A decorated cobordism is diffeomorphic to itself. -/
theorem isDiffeomorphic_refl (M : DecoratedCobordism S T) : M.IsDiffeomorphic M :=
  ⟨rfl, Diffeomorph.refl _ _ _, isOrientationPreserving_id _, fun _ ↦ rfl, fun _ ↦ rfl,
    M.graph.isCarriedBy_id, ContinuousMap.id _, mapsTo_id _, fun _ ↦ rfl,
    RelativeCohomologyOne.map_id _⟩

end DecoratedCobordism

end Canon

end
