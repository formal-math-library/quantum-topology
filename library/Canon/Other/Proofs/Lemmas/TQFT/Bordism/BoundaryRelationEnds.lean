import Canon.Other.Proofs.Lemmas.Manifold.LagrangianSum
import Canon.Other.Proofs.Lemmas.TQFT.Bordism.BoundaryRelation
import Canon.Other.Proofs.Lemmas.TQFT.WeightedCylinder
import Canon.Other.Proofs.TQFT.Weighted.WeightedBordism

/-!
# Boundary relations of cylinders, sums and equivalent bordisms

The boundary relation depends only on the equivalence class of a bordism, that of a cylinder is
the graph of the diffeomorphism on cohomology, that of a disjoint union is the product, and the
Lagrangians pushed and pulled along a bordism are its image and preimage.
-/

noncomputable section

namespace Canon

open scoped _root_.Manifold

/-- A class of a disjoint union is determined by its restrictions to the two parts. -/
theorem RealFirstCohomology.eq_of_map_inlMap_of_map_inrMap {A B : Type} [TopologicalSpace A]
    [TopologicalSpace B] {u v : RealFirstCohomology (A ⊕ B)}
    (hl : RealFirstCohomology.map inlMap u = RealFirstCohomology.map inlMap v)
    (hr : RealFirstCohomology.map inrMap u = RealFirstCohomology.map inrMap v) : u = v := by
  obtain ⟨a, ha⟩ := exists_cochain_eq_cycleClass u
  obtain ⟨b, hb⟩ := exists_cochain_eq_cycleClass v
  refine AddMonoidHom.ext fun h => ?_
  obtain ⟨z, rfl⟩ := cycleClass_surjective h
  obtain ⟨h₁, h₂⟩ := singularBoundary_parts (X := A) (Y := B) z.1
  rw [show singularBoundary (A ⊕ B) 0 z.1 = 0 from z.2, map_zero] at h₁
  rw [show singularBoundary (A ⊕ B) 0 z.1 = 0 from z.2, map_zero] at h₂
  have hpull : ∀ {C : Type} [TopologicalSpace C] (f : C(C, A ⊕ B))
      (c : SingularSimplex (A ⊕ B) 1 → ℝ) (d : singularChains C 1),
      evalChain c (pushChain f 1 d) = evalChain (fun σ => c (f.comp σ)) d := fun f c d =>
    DFunLike.congr_fun (singularChains_addHom_ext
      (f := (evalChain c).comp (pushChain f 1)) fun σ => by simp) d
  have el := congrArg (fun w : RealFirstCohomology A =>
    w (cycleClass A 0 ⟨leftPart z.1, h₁⟩)) hl
  have er := congrArg (fun w : RealFirstCohomology B =>
    w (cycleClass B 0 ⟨rightPart z.1, h₂⟩)) hr
  simp only [← (RealFirstCohomology.IsRepresentedBy.map ha inlMap) _,
    ← (RealFirstCohomology.IsRepresentedBy.map hb inlMap) _] at el
  simp only [← (RealFirstCohomology.IsRepresentedBy.map ha inrMap) _,
    ← (RealFirstCohomology.IsRepresentedBy.map hb inrMap) _] at er
  rw [← ha z, ← hb z, ← pushChain_parts z.1, map_add, map_add, hpull, hpull, hpull, hpull, el, er]

namespace Bordism

open FiniteGauge
open scoped ContDiff

variable {X Y X' Y' : ClosedOrientedManifold 2}

/-- A pushed subspace is the image under the boundary relation. -/
theorem pushLagrangian_eq (W : Bordism X Y) (L : Submodule ℝ (RealFirstCohomology X.carrier)) :
    W.pushLagrangian L = relationImage W.boundaryRelation L := by
  ext w
  rw [mem_relationImage]
  exact ⟨fun ⟨u, hu, hw⟩ => ⟨_, hu, mem_boundaryRelation.2 ⟨u, rfl, hw⟩⟩, fun ⟨v, hv, h⟩ =>
    let ⟨u, h₁, h₂⟩ := mem_boundaryRelation.1 h
    ⟨u, show W.restrictIn u ∈ L from (show W.restrictIn u = v from h₁) ▸ hv, h₂⟩⟩

/-- A pulled subspace is the preimage under the boundary relation. -/
theorem pullLagrangian_eq (W : Bordism X Y) (L : Submodule ℝ (RealFirstCohomology Y.carrier)) :
    W.pullLagrangian L = relationPreimage W.boundaryRelation L := by
  ext v
  rw [mem_relationPreimage]
  exact ⟨fun ⟨u, hu, hv⟩ => ⟨_, hu, mem_boundaryRelation.2 ⟨u, hv, rfl⟩⟩, fun ⟨w, hw, h⟩ =>
    let ⟨u, h₁, h₂⟩ := mem_boundaryRelation.1 h
    ⟨u, show W.restrictOut u ∈ L from (show W.restrictOut u = w from h₂) ▸ hw, h₁⟩⟩

/-- Bordisms homeomorphic over the parametrised boundary have one boundary relation. -/
theorem boundaryRelation_eq_of_homeomorph {W W' : Bordism X Y} (h : W.carrier ≃ₜ W'.carrier)
    (hin : ∀ x, h (W.inCollar (x, 0)) = W'.inCollar (x, 0))
    (hout : ∀ y, h (W.outCollar (y, 0)) = W'.outCollar (y, 0)) :
    W.boundaryRelation = W'.boundaryRelation := by
  suffices key : ∀ {V V' : Bordism X Y} (h : V.carrier ≃ₜ V'.carrier),
      (∀ x, h (V.inCollar (x, 0)) = V'.inCollar (x, 0)) →
      (∀ y, h (V.outCollar (y, 0)) = V'.outCollar (y, 0)) →
      V'.boundaryRelation ≤ V.boundaryRelation from
    le_antisymm (key h.symm (fun x ↦ h.symm_apply_eq.2 (hin x).symm)
      fun y ↦ h.symm_apply_eq.2 (hout y).symm) (key h hin hout)
  intro V V' h hin hout p hp
  obtain ⟨u, h₁, h₂⟩ := mem_boundaryRelation.1 hp
  let f : C(V.carrier, V'.carrier) := ⟨h, h.continuous⟩
  refine mem_boundaryRelation.2 ⟨RealFirstCohomology.map f u, ?_, ?_⟩
  · rw [← h₁, RealFirstCohomology.map_map,
      show f.comp (inInclusion V) = inInclusion V' from ContinuousMap.ext hin]
  · rw [← h₂, RealFirstCohomology.map_map,
      show f.comp (outInclusion V) = outInclusion V' from ContinuousMap.ext hout]

/-- Bordisms homeomorphic over the parametrised boundary push subspaces alike. -/
theorem pushLagrangian_eq_of_homeomorph {W W' : Bordism X Y} (h : W.carrier ≃ₜ W'.carrier)
    (hin : ∀ x, h (W.inCollar (x, 0)) = W'.inCollar (x, 0))
    (hout : ∀ y, h (W.outCollar (y, 0)) = W'.outCollar (y, 0))
    (L : Submodule ℝ (RealFirstCohomology X.carrier)) :
    W.pushLagrangian L = W'.pushLagrangian L := by
  rw [pushLagrangian_eq, pushLagrangian_eq, boundaryRelation_eq_of_homeomorph h hin hout]

/-- Bordisms homeomorphic over the parametrised boundary pull subspaces alike. -/
theorem pullLagrangian_eq_of_homeomorph {W W' : Bordism X Y} (h : W.carrier ≃ₜ W'.carrier)
    (hin : ∀ x, h (W.inCollar (x, 0)) = W'.inCollar (x, 0))
    (hout : ∀ y, h (W.outCollar (y, 0)) = W'.outCollar (y, 0))
    (L : Submodule ℝ (RealFirstCohomology Y.carrier)) :
    W.pullLagrangian L = W'.pullLagrangian L := by
  rw [pullLagrangian_eq, pullLagrangian_eq, boundaryRelation_eq_of_homeomorph h hin hout]

/-- Equivalent bordisms have the same boundary relation. -/
theorem IsEquivalent.boundaryRelation_eq {W W' : Bordism X Y} (h : W.IsEquivalent W') :
    W.boundaryRelation = W'.boundaryRelation :=
  let ⟨φ, _, hin, hout⟩ := h
  boundaryRelation_eq_of_homeomorph φ.toHomeomorph (fun x ↦ (hin x).self_of_nhds)
    fun y ↦ (hout y).self_of_nhds

/-- The boundary relation of a cylinder is the graph of the inverse pullback. -/
theorem boundaryRelation_cylinder (φ : X.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Y.carrier)
    (hφ : IsOrientationPreserving X.orientation Y.orientation φ)
    (p : RealFirstCohomology X.carrier × RealFirstCohomology Y.carrier) :
    p ∈ (Bordism.cylinder φ hφ).boundaryRelation ↔
      p.2 = RealFirstCohomology.map ⟨φ.symm, φ.symm.continuous⟩ p.1 := by
  rw [mem_boundaryRelation]
  constructor
  · rintro ⟨u, h₁, h₂⟩
    rw [← h₂, ← h₁]
    exact restrictOut_cylinder φ hφ u
  · intro h
    obtain ⟨u, hu⟩ := restrictIn_cylinder_surjective φ hφ p.1
    refine ⟨u, hu, ?_⟩
    rw [h, ← hu]
    exact restrictOut_cylinder φ hφ u

/-- The boundary relation of a disjoint union is the product of the relations. -/
theorem boundaryRelation_sum (W : Bordism X Y) (V : Bordism X' Y')
    (p : RealFirstCohomology (X.disjointUnion X').carrier ×
      RealFirstCohomology (Y.disjointUnion Y').carrier) :
    p ∈ (W.sum V).boundaryRelation ↔
      (RealFirstCohomology.map inlMap p.1, RealFirstCohomology.map inlMap p.2) ∈
          W.boundaryRelation ∧
        (RealFirstCohomology.map inrMap p.1, RealFirstCohomology.map inrMap p.2) ∈
          V.boundaryRelation := by
  let l : C(W.carrier, (W.sum V).carrier) := ⟨Sum.inl, continuous_inl⟩
  let r : C(V.carrier, (W.sum V).carrier) := ⟨Sum.inr, continuous_inr⟩
  have hil : (inInclusion (W.sum V)).comp inlMap = l.comp (inInclusion W) := rfl
  have hir : (inInclusion (W.sum V)).comp inrMap = r.comp (inInclusion V) := rfl
  have hol : (outInclusion (W.sum V)).comp inlMap = l.comp (outInclusion W) := rfl
  have hor : (outInclusion (W.sum V)).comp inrMap = r.comp (outInclusion V) := rfl
  rw [mem_boundaryRelation, mem_boundaryRelation, mem_boundaryRelation]
  constructor
  · rintro ⟨u, h₁, h₂⟩
    refine ⟨⟨RealFirstCohomology.map l u, ?_, ?_⟩, ⟨RealFirstCohomology.map r u, ?_, ?_⟩⟩
    · rw [← h₁, RealFirstCohomology.map_map, RealFirstCohomology.map_map, hil]
    · rw [← h₂, RealFirstCohomology.map_map, RealFirstCohomology.map_map, hol]
    · rw [← h₁, RealFirstCohomology.map_map, RealFirstCohomology.map_map, hir]
    · rw [← h₂, RealFirstCohomology.map_map, RealFirstCohomology.map_map, hor]
  · rintro ⟨⟨u, hu₁, hu₂⟩, ⟨v, hv₁, hv₂⟩⟩
    obtain ⟨w, hwl, hwr⟩ := exists_map_inlMap_eq_map_inrMap_eq u v
    refine ⟨w, ?_, ?_⟩ <;> refine RealFirstCohomology.eq_of_map_inlMap_of_map_inrMap ?_ ?_
    · exact (RealFirstCohomology.map_map (inInclusion (W.sum V)) inlMap w).trans
        ((congrArg (fun g => RealFirstCohomology.map g w) hil).trans
          ((RealFirstCohomology.map_map l (inInclusion W) w).symm.trans
            ((congrArg (RealFirstCohomology.map (inInclusion W)) hwl).trans hu₁)))
    · exact (RealFirstCohomology.map_map (inInclusion (W.sum V)) inrMap w).trans
        ((congrArg (fun g => RealFirstCohomology.map g w) hir).trans
          ((RealFirstCohomology.map_map r (inInclusion V) w).symm.trans
            ((congrArg (RealFirstCohomology.map (inInclusion V)) hwr).trans hv₁)))
    · exact (RealFirstCohomology.map_map (outInclusion (W.sum V)) inlMap w).trans
        ((congrArg (fun g => RealFirstCohomology.map g w) hol).trans
          ((RealFirstCohomology.map_map l (outInclusion W) w).symm.trans
            ((congrArg (RealFirstCohomology.map (outInclusion W)) hwl).trans hu₂)))
    · exact (RealFirstCohomology.map_map (outInclusion (W.sum V)) inrMap w).trans
        ((congrArg (fun g => RealFirstCohomology.map g w) hor).trans
          ((RealFirstCohomology.map_map r (outInclusion V) w).symm.trans
            ((congrArg (RealFirstCohomology.map (outInclusion V)) hwr).trans hv₂)))

end Bordism

end Canon

end
