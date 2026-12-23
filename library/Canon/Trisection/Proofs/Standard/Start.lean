/-
The stage of the configuration of a diagram.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.HandleCalculus.Proofs.PieceSplitting.Bends
import Canon.Trisection.Proofs.LevelOrientation
import Canon.Trisection.Proofs.Loose.Code
import Canon.Trisection.Proofs.Loose.Redundant
import Canon.Trisection.Proofs.Standard.StageValue

/-!
# The stage of a configuration

The side `1` of the configuration of a diagram, with the thickened surface as its positive
collar, the colours `1` and `0` as its two systems and the colour `2` as its further curves, is a
stage of the genus of the diagram: its framed curves are those of the configuration and its value
is the contraction of a datum of the diagram.

## Main results

* `HandleCalculus.IsLevelConfiguration.isSmoothHeegaardSplitting`.
* `HandleCalculus.IsLevelConfiguration.exists_stage`.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace HandleCalculus

open Canon Canon.CodeValue

namespace Standard

end Standard

namespace IsLevelConfiguration

open Standard

variable {T : Trisection.Diagram} {Y : Canon.ClosedOrientedManifold 3}
  {c : T.surface.carrier × EuclideanSpace ℝ (Fin 1) → Y.carrier} {H : Fin 2 → Set Y.carrier}

/-- The two sides form a smooth splitting of the genus of the diagram. -/
theorem isSmoothHeegaardSplitting (h : IsLevelConfiguration T Y c H) :
    Manifold3.IsSmoothHeegaardSplitting T.genus (H 1) (H 0) := by
  have hfr : ∀ a : Fin 2, frontier (H a) = H 1 ∩ H 0 := fun a => by
    rw [frontier_eq_range (h.isSideCollar a) (h.closure_side a), inter_comm, h.inter_eq]
    simp only [levelCollar_zero]
  exact ⟨h.isSmoothHandlebody 1, h.isSmoothHandlebody 0, (union_comm _ _).trans h.union_eq,
    (hfr 1).symm, (hfr 0).symm⟩

/-- The side `1` is the interior of its closure. -/
theorem interior_side (h : IsLevelConfiguration T Y c H) : interior (H 1) = (H 0)ᶜ := by
  refine subset_antisymm ?_ (interior_maximal (fun y hy => ?_)
    (h.isSmoothHandlebody 0).isCompact.isClosed.isOpen_compl)
  · rw [← self_sdiff_frontier, ← h.isSmoothHeegaardSplitting.inter_eq_frontier_fst]
    exact fun y hy hy' => hy.2 ⟨hy.1, hy'⟩
  · exact (h.union_eq.ge (mem_univ y)).resolve_left hy

/-- A curve of the colour of a side bounds a smooth disc in the open side. -/
theorem boundsSmoothDiscIn_colourCurve (h : IsLevelConfiguration T Y c H)
    (o : ManifoldOrientation (𝓡 2) T.surface.carrier) (a : Fin 2) (i : Fin T.genus) :
    BoundsSmoothDiscIn (H a.rev)ᶜ
      ((fun p => levelCollar c a (p, 0)) '' (colourCurve T (Fin.castSucc a) i).range) := by
  have := h.compactSpace_and_connectedSpace.1
  obtain ⟨G, hG, hGm, -, hGr⟩ := h.exists_disc a i
  have : Nonempty Y.carrier := ⟨G ⟨0, mem_closedBall_self zero_le_one⟩⟩
  set D : ℂ → Y.carrier := extend Subtype.val G fun _ => Classical.arbitrary _
  have hD : ∀ z : closedBall (0 : ℂ) 1, D z = G z := Subtype.val_injective.extend_apply G _
  refine (h.isSideCollar a).boundsSmoothDiscIn_of_singularDisc o _ (D := D) ?_
    (fun z hz => ?_) fun t => ?_
  · exact continuousOn_iff_continuous_domRestrict.2 (hG.continuous.congr fun z => (hD z).symm)
  · rw [h.closure_side a]
    exact hD ⟨z, hz⟩ ▸ hGm (mem_range_self _)
  · have hz : Complex.exp (2 * π * Complex.I * t) ∈ closedBall (0 : ℂ) 1 := by
      simp [Complex.norm_exp]
    rw [show D _ = _ from hD ⟨_, hz⟩, levelCollar_zero]
    refine hGr ⟨_, hz⟩ (Circle.exp (2 * π * t)) ?_
    simp [Circle.coe_exp, mul_comm, mul_left_comm]

universe u

variable {k : Type u} {A B C : Type*} [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]
  [Ring B] [HopfAlgebra k B] [FiniteDimensional k B]
  [Ring C] [HopfAlgebra k C] [FiniteDimensional k C]

/-- The stage of a configuration: its framed curves are those of the configuration and its value
is the contraction of every datum of the diagram. -/
theorem exists_stage [ConnectedSpace Y.carrier] (h : IsLevelConfiguration T Y c H)
    (P : A →ₗ[k] B →ₗ[k] k) (Q : B →ₗ[k] C →ₗ[k] k) (R : C →ₗ[k] A →ₗ[k] k)
    (ΛA : A) (ΛB : B) (ΛC : C) :
    ∃ σ : Stage Y T.genus T.genus, σ.side = interior (H 1) ∧
      (∀ i, σ.bands i = kappaBand c i) ∧
      (∀ D : Trisection.Code T.genus, Trisection.IsCode T D →
        σ.HasValue P Q R ΛA ΛB ΛC (D.stateSum P Q R ΛA ΛB ΛC)) ∧
      Pairwise fun i j => Disjoint (σ.curve i).range (σ.curve j).range := by
  obtain ⟨N, hg, hN⟩ :=
    PieceSplitting.exists_node_lowSide_eq_interior h.isSmoothHeegaardSplitting
  obtain ⟨hcpt, hcon⟩ := h.compactSpace_and_connectedSpace
  obtain ⟨x₁, hx₁, -⟩ := h.exists_sideVertex T.surface.orientation.toOther 1
  obtain ⟨x₀, hx₀, -⟩ := h.exists_sideVertex T.surface.orientation.toOther 0
  let σ : Stage Y T.genus T.genus :=
    { side := interior (H 1)
      node := N
      node_genus := hg
      movable := hN ▸ Relation.ReflTransGen.refl
      surface := ⟨T.surface.carrier, T.surface.orientation.toOther⟩
      connectedSpace := hcon
      collar := levelCollar c 1
      isSideCollar := h.interior_side ▸ h.isSideCollar 1
      isOrientationPreserving := h.isOrientationPreserving
      left := x₁
      right := x₀
      left_disc := fun i => by
        rw [hx₁, h.interior_side]
        exact h.boundsSmoothDiscIn_colourCurve T.surface.orientation.toOther 1 i
      right_disc := fun i => by
        rw [hx₀, h.interior_side, show closure (H 0)ᶜ = H 1 from h.closure_side 1]
        have := h.boundsSmoothDiscIn_colourCurve T.surface.orientation.toOther 0 i
        simp only [levelCollar_zero] at this ⊢
        exact this
      curve := colourCurve T 2 }
  have hcurve : ∀ i, σ.bands i = kappaBand c i := fun i => by
    refine (congrArg (fun γ => surfaceBand (levelCollar c 1) γ) (funext fun t => ?_)).trans
      (surfaceBand_levelCollar (h.isLocalDiffeomorph.mdifferentiable (by simp)) i)
    rfl
  refine ⟨σ, rfl, hcurve, fun D hD => ?_, (isCutSystem_colourCurve T 2).1⟩
  let e : (Σ _ : Fin 3, Fin T.genus) ≃ Fin T.genus ⊕ Fin T.genus ⊕ Fin T.genus :=
    { toFun := fun p => ![Sum.inl p.2, Sum.inr (Sum.inl p.2), Sum.inr (Sum.inr p.2)] p.1
      invFun := Sum.elim (fun i => ⟨0, i⟩) (Sum.elim (fun i => ⟨1, i⟩) fun i => ⟨2, i⟩)
      left_inv := by rintro ⟨j, i⟩; fin_cases j <;> rfl
      right_inv := by rintro (i | i | i) <;> rfl }
  have hcol : ∀ p, stageCol T.genus T.genus (e p) = p.1 := by
    rintro ⟨j, i⟩; fin_cases j <;> rfl
  have hcur : ∀ p, σ.allCurves (e p) = diagramCurve T p := by
    rintro ⟨j, i⟩
    fin_cases j
    · exact congrFun hx₀ i
    · exact congrFun hx₁ i
    · rfl
  refine ⟨(isLooseSystem_diagramCurve T).comp e.symm.injective (fun i => ?_) fun i => ?_,
    (hasLooseValue_diagramCurve hD P Q R ΛA ΛB ΛC).comp_equiv e hcol hcur⟩
  · rw [← hcol, e.apply_symm_apply]
  · rw [← hcur, e.apply_symm_apply]

end IsLevelConfiguration

end HandleCalculus

end
