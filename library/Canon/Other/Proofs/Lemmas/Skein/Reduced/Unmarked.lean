import Canon.Other.Proofs.Lemmas.Manifold.TopologicalOrientability
import Canon.Other.Proofs.Lemmas.Skein.BandModel.SkeinStep
import Canon.Other.Proofs.Lemmas.Skein.BandModel.Spanning
import Canon.Other.Proofs.Lemmas.Manifold.FiniteTypeSurfaceConnected
import Canon.Other.Proofs.Lemmas.Skein.LeadTerm.ColourGrowth
import Canon.Other.Proofs.Lemmas.Skein.MarkedBasis.Unmarked
import Canon.Other.Proofs.Lemmas.Skein.ModelReduction
import Canon.Other.Proofs.Lemmas.Skein.QuarterTwist.KauffmanValue
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.Domain

/-!
# The reduced skein algebra of a closed marked surface

A connected closed marked surface less its marks is a surface of finite type, and its reduced
skein algebra is the skein algebra of that surface with the product reversed. Band graphs obey the
rules of the chord calculus, so over an integral domain it is a finitely generated Ore domain.

## Main results

* `Canon.MarkedSurface.isFiniteTypeSurface_punctured_of_boundary_eq_empty`
* `Canon.MarkedSurface.finiteType_and_ore_of_boundary_eq_empty`
-/

noncomputable section

open Canon.ChordCalculus Canon.Skein Canon.Skein.BandModel
open scoped Manifold ContDiff nonZeroDivisors

/-- The opposite of a finitely generated algebra is finitely generated. -/
theorem Algebra.FiniteType.mulOpposite {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (h : Algebra.FiniteType R A) : Algebra.FiniteType R Aᵐᵒᵖ := by
  classical
  obtain ⟨s, hs⟩ := h.1
  have key : ∀ a ∈ Algebra.adjoin R (s : Set A),
      MulOpposite.op a ∈ Algebra.adjoin R (MulOpposite.op '' (s : Set A)) := fun a ha => by
    induction ha using Algebra.adjoin_induction with
    | mem a ha => exact Algebra.subset_adjoin ⟨a, ha, rfl⟩
    | algebraMap r => exact Subalgebra.algebraMap_mem _ r
    | add a b _ _ ha hb => exact add_mem ha hb
    | mul a b _ _ ha hb => exact mul_mem hb ha
  refine ⟨⟨s.image MulOpposite.op, Algebra.eq_top_iff.2 fun x => ?_⟩⟩
  rw [Finset.coe_image]
  exact key x.unop (hs ▸ Algebra.mem_top)

namespace Canon.MarkedSurface

variable (S : MarkedSurface) [ConnectedSpace S.carrier]

/-- A connected closed marked surface less its marks is a surface of finite type. -/
theorem isFiniteTypeSurface_punctured_of_boundary_eq_empty (hb : S.boundary = ∅) :
    IsFiniteTypeSurface (𝓡∂ 2) S.punctured := by
  have := ModelWithCorners.Boundaryless.of_boundary_eq_empty (I := 𝓡∂ 2) hb
  have hint : ∀ x : S.carrier, (𝓡∂ 2).IsInteriorPoint x :=
    fun _ => BoundarylessManifold.isInteriorPoint
  let L := ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))
  let : ChartedSpace (EuclideanSpace ℝ (Fin 2)) S.carrier :=
    rechartedSpace (Homeomorph.refl S.carrier) hint L
  have : IsManifold (𝓡 2) ∞ S.carrier := isManifold_rechartedSpace (Homeomorph.refl _) hint L
  have : IsManifold (𝓡 2) 1 S.carrier := IsManifold.of_le (n := ∞) (by simp)
  have : SecondCountableTopology S.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) S.carrier
  obtain ⟨hf, hg⟩ := contMDiff_rechartedSpace (Homeomorph.refl S.carrier) hint L
  exact ⟨finrank_euclideanSpace_fin, S.carrier, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, isOrientableManifold_of_manifoldOrientation
      (S.orientation.comap id (hf.of_le (by simp))
        (differential_bijective_of_inverse hf hg (fun _ => rfl) fun _ => rfl)),
    S.marked, ⟨Homeomorph.refl _⟩⟩

/-- Over an integral domain the reduced skein algebra of a connected closed marked surface is a
finitely generated Ore domain. -/
theorem finiteType_and_ore_of_boundary_eq_empty (hb : S.boundary = ∅)
    (R : Type*) [CommRing R] [IsDomain R] (A : Rˣ) :
    Algebra.FiniteType R (S.ReducedSkeinAlgebra R A) ∧ IsDomain (S.ReducedSkeinAlgebra R A) ∧
      Nonempty (OreLocalization.OreSet (S.ReducedSkeinAlgebra R A)⁰) ∧
      Nonempty (OreLocalization.OreSet (S.ReducedSkeinAlgebra R A)ᵐᵒᵖ⁰) := by
  obtain ⟨X, _, _, _, _, _, o₀, _, _, hX, _, _, _, _, _, he⟩ :=
    (S.isFiniteTypeSurface_punctured_of_boundary_eq_empty hb).exists_plane_model
      S.puncturedOrientation
  obtain ⟨e⟩ := he R A
  obtain ⟨i⟩ := exists_algEquiv_reducedSkeinAlgebra_of_disjoint_boundary (S := S) R A
    (by rw [hb]; exact Set.disjoint_empty _)
  have := hX.connectedSpace
  have := hX.isDomain_skeinAlgebra o₀ R A
  have hrules := fun (G : BandData X) (hG : IsBandGraph o₀ G) =>
    hG.exists_rules R A finrank_euclideanSpace_fin
  obtain ⟨n, C, hspan, -⟩ := exists_rules_span_eq_top hX hrules
  obtain ⟨h₁, h₂⟩ := C.nonempty_oreSet hspan
  let g : (SkeinAlgebra o₀ R A)ᵐᵒᵖ ≃ₐ[R] S.ReducedSkeinAlgebra R A :=
    (AlgEquiv.op e).trans i.symm
  exact ⟨(finiteType_of_rules hX hrules).mulOpposite.equiv g,
    g.symm.toMulEquiv.isDomain _, g.toRingEquiv.nonempty_oreSet h₂,
    ((RingEquiv.opOp _).trans (RingEquiv.op g.toRingEquiv)).nonempty_oreSet h₁⟩

end Canon.MarkedSurface

end
