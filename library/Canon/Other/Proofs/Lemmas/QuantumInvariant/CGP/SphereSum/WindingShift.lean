import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.ModifiedSum
import Canon.Other.Proofs.Lemmas.Topology.ClosedCurveClasses
import Canon.Other.Proofs.Lemmas.Topology.ClosedCurveProduct
import Canon.Other.Proofs.Lemmas.Topology.LogClassLift

/-!
# Triples shifted along a function to the punctured plane

The class of a triple can be changed by the winding of a function on the whole manifold, as the
meridians bound discs. Such a shift keeps self-sums along spheres on whose complement the function
has a logarithm, and it commutes with local modifications.

## Main definitions

* `Canon.ColouredTriple.windShift`

## Main results

* `Canon.ColouredTriple.IsCompatible.windShift`, `Canon.ColouredTriple.IsSelfSum.windShift`
* `Canon.ColouredTriple.IsModificationWith.windShift`
* `Canon.ColouredTriple.IsLocalModification.windShift`
-/

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff Real

namespace Canon.ColouredTriple

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [r.AtLeastTwo]

/-- The inclusion of the complement of the graph of a triple. -/
private abbrev complVal (X : ColouredTriple r) : C(↥X.graph.imageᶜ, X.manifold.carrier) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- The triple with its class changed by the winding of a function on the manifold. -/
def windShift (X : ColouredTriple r) (F : C(X.manifold.carrier, {z : ℂ // z ≠ 0}))
    (χ : ℂ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) : ColouredTriple r :=
  ⟨X.manifold, X.graph, X.isClosed, X.omega +
    (RelativeCohomologyOne.toHomologyHom (CircleWinding.logClass F
      (subsingleton_empty : (∅ : Set X.manifold.carrier).Subsingleton) χ)).comp
      (singularHomologyMap 1 X.complVal)⟩

variable {X : ColouredTriple r} (F : C(X.manifold.carrier, {z : ℂ // z ≠ 0}))
  (χ : ℂ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))

theorem windShift_omega (γ : C(Circle, ↥X.graph.imageᶜ)) :
    (X.windShift F χ).omega (loopHomologyClass γ) = X.omega (loopHomologyClass γ) +
      χ (CircleWinding.increment ((F.comp ⟨Subtype.val, continuous_subtype_val⟩).comp γ)) := by
  refine congrArg (X.omega (loopHomologyClass γ) + ·) ?_
  show RelativeCohomologyOne.toHomologyHom (CircleWinding.logClass F
    (subsingleton_empty : (∅ : Set X.manifold.carrier).Subsingleton) χ)
      (singularHomologyMap 1 X.complVal (loopHomologyClass γ)) = _
  refine (congrArg (RelativeCohomologyOne.toHomologyHom (CircleWinding.logClass F
    (subsingleton_empty : (∅ : Set X.manifold.carrier).Subsingleton) χ))
      (singularHomologyMap_loopHomologyClass _ γ)).trans ?_
  exact CircleWinding.toHomologyHom_logClass _ _ _ _

/-- A class with the values of the shift on the closed curves is that of the shift. -/
theorem eq_windShift {θ : singularHomology 1 ↥X.graph.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (h : ∀ γ : C(Circle, ↥X.graph.imageᶜ), θ (loopHomologyClass γ) = X.omega (loopHomologyClass γ) +
      χ (CircleWinding.increment ((F.comp ⟨Subtype.val, continuous_subtype_val⟩).comp γ))) :
    (⟨X.manifold, X.graph, X.isClosed, θ⟩ : ColouredTriple r) = X.windShift F χ := by
  refine congrArg (fun o ↦ (⟨_, _, X.isClosed, o⟩ : ColouredTriple r))
    (addMonoidHom_ext_closedCurveClass fun γ ↦ ?_)
  rw [closedCurveClass_eq_loopHomologyClass, h, ← windShift_omega]
  rfl

/-- Two shifts along one function are one by the sum. -/
theorem windShift_windShift (χ' : ℂ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    (X.windShift F χ).windShift F χ' = X.windShift F (χ + χ') :=
  eq_windShift (X := X) F _ fun γ ↦ (windShift_omega (X := X.windShift F χ) F χ' γ).trans
    ((congrArg (· + _) (windShift_omega F χ γ)).trans (add_assoc _ _ _))

theorem windShift_zero : X.windShift F 0 = X :=
  (eq_windShift F 0 fun _ ↦ (add_zero _).symm).symm

/-- The shift is compatible, as meridians bound discs in the manifold. -/
theorem IsCompatible.windShift (h : X.IsCompatible) : (X.windShift F χ).IsCompatible := by
  intro e γ hγ
  obtain ⟨φ, hφ, -, -, -, -, hw⟩ := id hγ
  have hc : Continuous φ :=
    continuous_iff_continuousAt.2 fun x ↦ (hφ x).contMDiffAt.continuousAt
  refine (congrArg (fun d ↦ UnrolledWeightModule.weightDegree d _)
    ((windShift_omega F χ γ).trans ?_)).mpr (h e γ hγ)
  rw [CircleWinding.increment_eq_of_homotopic
    (h := ContinuousMap.const Circle (F (φ 0))) ⟨{
      toFun := fun p ↦ F (φ ((1 - (p.1 : ℝ)) • !₂[(p.2 : ℂ).re, (p.2 : ℂ).im, 0]))
      continuous_toFun := F.continuous.comp (hc.comp (by fun_prop))
      map_zero_left := fun z ↦ (congrArg F ((congrArg φ (by simp)).trans (hw z).symm))
      map_one_left := fun z ↦ by simp }⟩, CircleWinding.increment_const, map_zero, add_zero]

/-- A shift along a function with a logarithm outside the balls keeps a self-sum. -/
theorem IsSelfSum.windShift {Y : ColouredTriple r} {φ₁ φ₂ : E3 → Y.manifold.carrier}
    {e : Y.manifold.carrier → X.manifold.carrier}
    {t : List (TangleEnd (UnrolledWeightModule r))} {x : Fin t.length → ℝ}
    (h : X.IsSelfSum Y φ₁ φ₂ e t x) (L : C(Y.manifold.carrier, ℂ))
    (hL : ∀ y ∉ φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1, (F (e y) : ℂ) = Complex.exp (L y)) :
    (X.windShift F χ).IsSelfSum Y φ₁ φ₂ e t x := by
  obtain ⟨f, j, hf, hj, hω⟩ := h.exterior.omega
  refine { h with exterior := { h.exterior with omega := ⟨f, j, hf, hj, fun z ↦ ?_⟩ } }
  refine (congrArg₂ (· + ·) (hω z) ?_).trans (add_zero _)
  have h0 := CircleWinding.map_mk_logCocycle_eq_zero F χ (s := ∅) isTotallyDisconnected_empty
    (X.complVal.comp f)
    (t := ∅) (mapsTo_empty _ _) ⟨fun p ↦ L p.1, L.continuous.comp continuous_subtype_val⟩
    (fun p ↦ (congrArg (fun q ↦ (F q : ℂ)) (hf p)).trans (hL _ fun hp ↦ p.2 (Or.inr hp)))
    (fun _ hp ↦ absurd hp (notMem_empty _))
  set c := CircleWinding.logClass F (subsingleton_empty : (∅ : Set X.manifold.carrier).Subsingleton)
    χ with hc
  refine (congrArg (RelativeCohomologyOne.toHomologyHom c)
    (singularHomologyMap_comp X.complVal f z).symm).trans ?_
  refine (RelativeCohomologyOne.toHomologyHom_map (X.complVal.comp f) (mapsTo_empty _ _) c
    z).symm.trans ?_
  exact (congrArg (RelativeCohomologyOne.toHomologyHom · z) h0).trans (by simp)

/-- A modification commutes with the shift along a function on the manifold. -/
theorem IsModificationWith.windShift {P W : UnrolledWeightModule r} {α : ℂ}
    {φ : E3 → X.manifold.carrier}
    {f : CouponColour (UnrolledWeightModule r) [(P, true)]
      [(UnrolledWeightModule.highestWeightModule r α, true), (W, true)]}
    {g : CouponColour (UnrolledWeightModule r)
      [(UnrolledWeightModule.highestWeightModule r α, true), (W, true)] [(P, true)]}
    {G : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      (𝓡 3) X.manifold.carrier} {hG : G.numEnds = 0}
    {θ : singularHomology 1 ↥G.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (h : X.IsModificationWith φ f g G θ) :
    (X.windShift F χ).IsModificationWith φ f g G
      ((⟨X.manifold, G, hG, θ⟩ : ColouredTriple r).windShift F χ).omega := by
  obtain ⟨hG', hc⟩ := h.isCompatible
  obtain ⟨j, j', hj, hj', hω⟩ := h.agreesOutside
  refine { h with
    isModificationBox := { h.isModificationBox with }
    isCompatible := ⟨hG', IsCompatible.windShift (X := ⟨X.manifold, G, hG', θ⟩) F χ hc⟩
    agreesOutside := ⟨j, j', hj, hj', fun z ↦ ?_⟩ }
  refine congrArg₂ (· + ·) (hω z) ?_
  refine congrArg (RelativeCohomologyOne.toHomologyHom (CircleWinding.logClass F
    (subsingleton_empty : (∅ : Set X.manifold.carrier).Subsingleton) χ))
    ((singularHomologyMap_comp (ColouredTriple.complVal ⟨X.manifold, G, hG, θ⟩) j' z).symm.trans
      (Eq.trans ?_ (singularHomologyMap_comp X.complVal j z)))
  exact congrArg (singularHomologyMap 1 · z) (ContinuousMap.ext fun p ↦ (hj' p).trans (hj p).symm)

/-- A local modification of a triple is one of its shift, with the shifted class. -/
theorem IsLocalModification.windShift {G : EmbeddedRibbonGraph (UnrolledWeightModule r)
      (CouponColour (UnrolledWeightModule r)) (𝓡 3) X.manifold.carrier} {hG : G.numEnds = 0}
    {θ : singularHomology 1 ↥G.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (h : X.IsLocalModification G θ) :
    (X.windShift F χ).IsLocalModification G
      ((⟨X.manifold, G, hG, θ⟩ : ColouredTriple r).windShift F χ).omega := by
  obtain ⟨φ, _, _, _, _, _, hm⟩ := isLocalModification_iff.1 h
  exact isLocalModification_iff.2 ⟨φ, _, _, _, _, _, IsModificationWith.windShift F χ hm⟩

end Canon.ColouredTriple

end
