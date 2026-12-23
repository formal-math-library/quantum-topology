import Canon.Other.Proofs.Lemmas.Topology.CircleFundamentalGroup
import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# Real lifts of maps to the circle and loops

A map to the circle has a real lift as soon as it sends every loop to a null one, and on a path
connected space its effect on loops is a homomorphism to the integers.

## Main results

* `Canon.exists_circleLift_of_loops`: the lift.
* `Canon.exists_windingHom`: the homomorphism.
-/

noncomputable section

open Set Topology

namespace Canon

/-- The effect of a map to the circle on loops is a homomorphism to the integers. -/
theorem exists_windingHom {X : Type*} [TopologicalSpace X] (f : C(X, Circle)) (x₀ : X) :
    ∃ φ : FundamentalGroup X x₀ →* Multiplicative ℤ,
      ∀ γ, φ γ = 1 ↔ FundamentalGroup.map f x₀ γ = 1 := by
  have := Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  obtain ⟨e⟩ := Circle.nonempty_fundamentalGroup_mulEquiv_int
  let e' := (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected (f x₀) 1).trans e
  exact ⟨e'.toMonoidHom.comp (FundamentalGroup.map f x₀), fun γ => map_eq_one_iff e' e'.injective⟩

/-- A loop whose conjugate is sent to a null loop is sent to one. -/
theorem map_loop_eq_one_of_conjugate {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {x₀ x : X} (p : Path x₀ x) (q : Path x x)
    (h : FundamentalGroup.map f x₀
      (FundamentalGroup.fromPath (.mk ((p.trans q).trans p.symm))) = 1) :
    FundamentalGroup.map f x (FundamentalGroup.fromPath (.mk q)) = 1 := by
  replace h : Path.Homotopic.Quotient.mk (((p.trans q).trans p.symm).map f.continuous) =
      Path.Homotopic.Quotient.refl (f x₀) := h
  simp only [Path.map_trans, ← Path.map_symm, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm] at h
  set P := Path.Homotopic.Quotient.mk (p.map f.continuous)
  show Path.Homotopic.Quotient.mk (q.map f.continuous) = Path.Homotopic.Quotient.refl (f x)
  set Q := Path.Homotopic.Quotient.mk (q.map f.continuous)
  calc Q = P.symm.trans (((P.trans Q).trans P.symm).trans P) := by
        simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
          Path.Homotopic.Quotient.trans_refl]
        rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
          Path.Homotopic.Quotient.refl_trans]
    _ = _ := by
        rw [h, Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.symm_trans]

/-- A map to the circle that sends the loops of a locally path connected space to null ones has a
real lift. -/
theorem exists_circleLift_of_loops {X : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X]
    (f : C(X, Circle))
    (h : ∀ (x : X) (q : Path x x),
      FundamentalGroup.map f x (FundamentalGroup.fromPath (.mk q)) = 1) :
    ∃ θ : C(X, ℝ), ∀ x, Circle.exp (θ x) = f x := by
  have hlift : ∀ y : X, ∃ L : C(connectedComponent y, ℝ), ∀ x, Circle.exp (L x) = f x := fun y => by
    have : ConnectedSpace (connectedComponent y) :=
      Subtype.connectedSpace isConnected_connectedComponent
    have := (isOpen_connectedComponent (x := y)).locallyPathConnectedSpace
    have : PathConnectedSpace (connectedComponent y) :=
      pathConnectedSpace_iff_connectedSpace.2 inferInstance
    obtain ⟨s, hs⟩ := Circle.exp_surjective (f y)
    obtain ⟨L, ⟨-, hL⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts_of_range_le
      (f := f.comp ⟨Subtype.val, continuous_subtype_val⟩) (a₀ := ⟨y, mem_connectedComponent⟩)
      (e₀ := s) hs (by
        rintro _ ⟨γ, rfl⟩
        induction γ using Path.Homotopic.Quotient.ind with | mk q => ?_
        exact (h y (q.map continuous_subtype_val)).symm ▸ one_mem _)
    exact ⟨L, congrFun hL⟩
  choose L hL using hlift
  let rep : X → X := fun x => Quotient.out (ConnectedComponents.mk x)
  have hmem : ∀ x, x ∈ connectedComponent (rep x) := fun x =>
    ConnectedComponents.coe_eq_coe'.1 (Quotient.out_eq (ConnectedComponents.mk x)).symm
  refine ⟨⟨fun x => L (rep x) ⟨x, hmem x⟩, continuous_iff_continuousAt.2 fun x => ?_⟩,
    fun x => hL _ _⟩
  have hO : IsOpen (connectedComponent x) := isOpen_connectedComponent
  have heq : ∀ y ∈ connectedComponent x, rep y = rep x := fun y hy => by
    simp only [rep, ConnectedComponents.coe_eq_coe.2 (connectedComponent_eq hy).symm]
  refine ContinuousOn.continuousAt ?_ (hO.mem_nhds mem_connectedComponent)
  rw [continuousOn_iff_continuous_domRestrict]
  refine Continuous.congr (f := fun y : connectedComponent x => L (rep x) ⟨y, ?_⟩) ?_ fun y => ?_
  · rw [← heq y y.2]
    exact hmem y
  · exact (L (rep x)).continuous.comp (continuous_subtype_val.subtype_mk _)
  · show L (rep x) _ = L (rep y) ⟨y, hmem y⟩
    exact (fun a b ha hb (hab : a = b) => by subst hab; rfl :
      ∀ (a b : X) (ha : (y : X) ∈ connectedComponent a) (hb : (y : X) ∈ connectedComponent b),
        a = b → L a ⟨y, ha⟩ = L b ⟨y, hb⟩) _ _ _ _ (heq y y.2).symm

end Canon
