import Canon.Other.Proofs.Lemmas.Algebra.LagrangianExistence
import Canon.Other.Proofs.Lemmas.Manifold.RealFirstCohomologyFinite
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.DecoratedPart
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.DegreeShiftCalculus
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.Spanning
import Canon.Other.Proofs.Lemmas.TQFT.WeightedCylinder

/-!
# A surface is spanned by its last component beside the others

The last component of a surface and the rest, with any Lagrangians, give the surface up to its
Lagrangian. The cylinder of this relabelling, taken into the surface itself, spans the states, as
a cylinder back of a suitable weight inverts it, and degrees pass through it.

## Main results

* `Canon.IsSpanningStateFamily.of_relabelling_withLagrangian`
* `Canon.DecoratedSurface.exists_componentSplit`
-/

noncomputable section

open Set Function TopologicalSpace
open scoped Manifold ContDiff

namespace Canon

open DecoratedCobordism DecoratedSurface

variable {r : ℕ} [r.AtLeastTwo] {P : StatePairing r}

variable
  (hC : ∀ {S T U : DecoratedSurface r} (M : DecoratedCobordism S T)
    (N : DecoratedCobordism T U), ∃ K, IsComposite M N K)
  (hA : ∀ {R S T U : DecoratedSurface r} (M : DecoratedCobordism R S) (N : DecoratedCobordism S T)
    (L : DecoratedCobordism T U) MN NL K K', IsComposite M N MN → IsComposite MN L K →
      IsComposite N L NL → IsComposite M NL K' → K.IsDiffeomorphic K')

namespace IsSpanningStateFamily

variable {R S : DecoratedSurface r} {L : Submodule ℝ (RealFirstCohomology S.surface.carrier)}
  {hL : IsLagrangian S.surface.cupForm L}

include hC hA in
/-- The cylinder of a relabelling onto a surface with another Lagrangian spans, taken into the
surface itself. -/
theorem of_relabelling_withLagrangian (e : Relabelling R (S.withLagrangian L hL)) :
    IsSpanningStateFamily P fun _ : Unit ↦ (retypeOut (T := S.withLagrangian L hL) S.lagrangian
      S.isLagrangian (R.identityCylinder.relabel e) 0 : DecoratedCobordism R S) := fun B ↦ by
  set D : DecoratedCobordism R S := retypeOut (T := S.withLagrangian L hL) S.lagrangian
    S.isLagrangian (R.identityCylinder.relabel e) 0
  -- a cylinder back, of the weight that makes the round trip the identity
  let X : DecoratedCobordism S (S.withLagrangian L hL) := S.identityCylinder.retypeOut L hL 0
  have h₀ : IsComposite (X.relabel e.symm) (R.identityCylinder.relabel e) X :=
    (isComposite_relabel_identityCylinder _ e).of_isDiffeomorphic (isDiffeomorphic_refl _)
      (isDiffeomorphic_refl _) ((isDiffeomorphic_relabel_relabel X e.symm e).trans
        (isDiffeomorphic_relabel_of_eq _ _ fun x ↦ e.toDiffeomorph.apply_symm_apply x))
  obtain ⟨a, ha⟩ := h₀.exists_retypeOut (T := S.withLagrangian L hL) (L := S.lagrangian)
    (hL := S.isLagrangian) 0 0
  have hE : IsComposite ((X.relabel e.symm).withWeight a) D S.identityCylinder := ha
  rw [eq_top_iff, ← universalSpace.span_vector, Submodule.span_le]
  rintro _ ⟨W, rfl⟩
  obtain ⟨W', hW'⟩ := hC W
    (((X.relabel e.symm).withWeight a).disjointSum B.identityCylinder)
  have h₁ := hE.disjointUnion (isComposite_identityCylinder B.identityCylinder)
    (isDisjointUnion_disjointSum _ _) (isDisjointUnion_disjointSum _ _)
    (isDisjointUnion_disjointSum _ _)
  have h₂ : IsComposite W (S.identityCylinder.disjointSum B.identityCylinder) W :=
    (isComposite_identityCylinder W).of_isDiffeomorphic (isDiffeomorphic_refl _)
      (isDisjointUnion_identityCylinder S B).isDiffeomorphic_disjointSum (isDiffeomorphic_refl _)
  obtain ⟨K, hK⟩ := hC W' (D.disjointSum B.identityCylinder)
  exact Submodule.subset_span ⟨(), W', W, hK.of_isDiffeomorphic (isDiffeomorphic_refl _)
    (isDiffeomorphic_refl _) (hA _ _ _ _ _ _ _ hW' hK h₁ h₂), rfl⟩

end IsSpanningStateFamily

namespace DecoratedSurface

include hC hA in
/-- A surface with `c + 1` components is spanned by one with `c` beside a connected one, and
degrees pass through. -/
theorem exists_componentSplit (S : DecoratedSurface r) (c : ℕ) (h : S.numComponents = c + 1) :
    ∃ (S₀ S₁ : DecoratedSurface r) (_ : S₀.numComponents = c) (_ : S₁.numComponents = 1)
      (D : DecoratedCobordism (S₀.disjointUnion S₁) S),
      IsSpanningStateFamily P (fun _ : Unit ↦ D) ∧
      ∀ (ϕ : Fin S.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (ψ : Fin (S₀.disjointUnion S₁).numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
        (∀ (i : Fin (S₀.disjointUnion S₁).numComponents) (i' : Fin S.numComponents),
            (i : ℕ) = i' → ψ i = ϕ i') →
          IsComposite ((S₀.disjointUnion S₁).degreeCylinder ψ) D (D.degreeShift ϕ) := by
  have : LocallyConnectedSpace S.surface.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.surface.carrier
  let last : Fin S.numComponents := ⟨c, by omega⟩
  let U : Opens S.surface.carrier :=
    ⟨(connectedComponent (S.basePoint last))ᶜ, isClosed_connectedComponent.isOpen_compl⟩
  let V : Opens S.surface.carrier :=
    ⟨connectedComponent (S.basePoint last), isOpen_connectedComponent⟩
  have hU : IsClosed (U : Set S.surface.carrier) := isOpen_connectedComponent.isClosed_compl
  have hV : IsClosed (V : Set S.surface.carrier) := isClosed_connectedComponent
  have hmem : ∀ i, S.basePoint i ∈ connectedComponent (S.basePoint last) ↔ i = last := fun i ↦
    ⟨fun hi ↦ S.bijective_component.1 (ConnectedComponents.coe_eq_coe'.2 hi),
      fun hi ↦ hi ▸ mem_connectedComponent⟩
  let b : Fin c → Fin S.numComponents := fun k ↦ ⟨k, by omega⟩
  have hb : Injective b := fun k l e ↦ Fin.ext (Fin.mk.inj_iff.1 e)
  have hbU : ∀ i, S.basePoint i ∈ U ↔ i ∈ range b := fun i ↦ by
    refine (not_congr (hmem i)).trans ⟨fun hi ↦ ⟨⟨i, ?_⟩, rfl⟩, ?_⟩
    · have : (i : ℕ) ≠ c := fun e ↦ hi (Fin.ext e)
      omega
    · rintro ⟨k, rfl⟩ e
      exact k.2.ne (Fin.mk.inj_iff.1 e)
  have hcV : ∀ i, S.basePoint i ∈ V ↔ i ∈ range fun _ : Fin 1 ↦ last := fun i ↦
    (hmem i).trans ⟨fun hi ↦ ⟨0, hi.symm⟩, fun ⟨_, hi⟩ ↦ hi.symm⟩
  have hc1 : Injective fun _ : Fin 1 ↦ last := injective_of_subsingleton _
  have := ClosedOrientedManifold.finiteDimensional_realFirstCohomology (S.surface.part U hU)
  have := ClosedOrientedManifold.finiteDimensional_realFirstCohomology (S.surface.part V hV)
  obtain ⟨L₀, hL₀⟩ := exists_isLagrangian
    (ClosedOrientedManifold.cupForm_isAlt (S.surface.part U hU))
  obtain ⟨L₁, hL₁⟩ := exists_isLagrangian
    (ClosedOrientedManifold.cupForm_isAlt (S.surface.part V hV))
  obtain ⟨L, hL, e, hl, hr⟩ := exists_relabelling_parts (U := U) (hU := hU) b hb hbU
    (V := V) (hV := hV) isCompl_compl.symm _ hc1 hcV L₀ hL₀ L₁ hL₁
  refine ⟨_, _, rfl, rfl, _, IsSpanningStateFamily.of_relabelling_withLagrangian hC hA e,
    fun ϕ ψ hψ ↦ ?_⟩
  have h₁ := (isComposite_relabel_identityCylinder (DecoratedSurface.degreeCylinder _ ψ)
    e).of_isDiffeomorphic (isDiffeomorphic_refl _) (isDiffeomorphic_refl _)
      (isDiffeomorphic_degreeShift_relabel (ψ := ϕ) _ e (ϕ := ψ) fun x ↦
        eq_of_forall_basePoint _ (((S.withLagrangian L hL).componentDegree ϕ).comap
          ⟨e.toDiffeomorph, e.toDiffeomorph.continuous⟩) _ (fun i ↦ ?_) x)
  · exact h₁.retypeOut_of_pushLagrangian_eq (T := S.withLagrangian L hL) (L := S.lagrangian)
      (hL := S.isLagrangian)
      (Bordism.pushLagrangian_cylinder_refl _ (isOrientationPreserving_id _) _) 0
  · refine Eq.trans ?_ (componentDegree_basePoint _ ψ i).symm
    obtain ⟨k | k, rfl⟩ := finSumFinEquiv.surjective i
    · exact (congrArg ((S.withLagrangian L hL).componentDegree ϕ) ((congrArg e.toDiffeomorph
        (congrArg (Sum.map _ _) (Equiv.symm_apply_apply finSumFinEquiv (Sum.inl k)))).trans
          (hl _))).trans (((S.withLagrangian L hL).componentDegree_basePoint ϕ (b k)).trans
            (hψ _ _ rfl).symm)
    · exact (congrArg ((S.withLagrangian L hL).componentDegree ϕ) ((congrArg e.toDiffeomorph
        (congrArg (Sum.map _ _) (Equiv.symm_apply_apply finSumFinEquiv (Sum.inr k)))).trans
          (hr _))).trans (((S.withLagrangian L hL).componentDegree_basePoint ϕ last).trans
            (hψ _ _ (by simp [last])).symm)

end DecoratedSurface

end Canon

end
