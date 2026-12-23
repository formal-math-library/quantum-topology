import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveDual
import Canon.Other.Proofs.Lemmas.Skein.Grading
import Canon.Other.Proofs.Lemmas.Skein.WindingGrading
import Canon.Other.Proofs.Skein.CurveLift

/-!
# Even diagrams and the winding of dual maps

A curve transverse to a simple diagram is met by it in a parity that is the parity of the winding
of the diagram under the map dual to the curve. So a simple diagram whose winding is even under
every map to the circle that is one outside a compact set is even, and so is one whose skein is
fixed by all winding automorphisms of such maps.

## Main results

* `Canon.SimpleDiagram.isEven_of_windingSign_eq_one`
* `Canon.SimpleDiagram.isEven_of_windingEquiv_eq`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.SimpleDiagram

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Fact (Module.finrank ℝ E = 2)]
  {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace E F] [IsManifold 𝓘(ℝ, E) ∞ F]
  (o : ManifoldOrientation 𝓘(ℝ, E) F) (D : SimpleDiagram 𝓘(ℝ, E) F)

omit [T2Space F] [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 2)]
  [IsManifold 𝓘(ℝ, E) ∞ F] in
/-- The derivative of a map along a curve is its differential at the velocity. -/
theorem _root_.Canon.SimpleClosedCurve.hasDerivAt_comp_velocity
    (γ : SimpleClosedCurve 𝓘(ℝ, E) F) {Φ : F → ℂ} (hΦ : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, ℂ) Φ)
    (t : ℝ) :
    HasDerivAt (fun s => Φ (γ s))
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) Φ (γ t) (γ.velocity t)) t := by
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ.toFun t :=
    (γ.contMDiff_toFun t).mdifferentiableAt (by simp)
  have h1 := mfderiv_comp t (hΦ (γ t)) hd
  have h2 : DifferentiableAt ℝ (fun s => Φ (γ s)) t :=
    mdifferentiableAt_iff_differentiableAt.1 ((hΦ (γ t)).comp t hd)
  refine h2.hasDerivAt.congr_deriv ?_
  rw [← fderiv_apply_one_eq_deriv, ← mfderiv_eq_fderiv]
  exact DFunLike.congr_fun h1 (1 : ℝ)

variable {β : SimpleClosedCurve 𝓘(ℝ, E) F} {q : F → Circle} {c : Circle}

omit [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 2)] [T2Space F] in
/-- If a regular value of a map to the circle on a diagram is taken exactly on a curve, the winding
of the diagram under the map is the parity of the meetings with the curve. -/
theorem windingSign_eq_neg_one_pow_ncard_inter
    (hq : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, ℂ) fun x => (q x : ℂ))
    (hqc : ∀ x, q x = c ↔ x ∈ β.range)
    (hreg : ∀ i t, q (D.component i t) = c →
      deriv (fun s => (q (D.component i s) : ℂ)) t ≠ 0) :
    D.flatLift.windingSign (fun x => q x.1) = (-1) ^ (D.support ∩ β.range).ncard := by
  have hcount := D.flatLift.windingSign_eq_neg_one_pow_ncard (π := fun x => q x.1)
    (fun i t => ((D.component i).hasDerivAt_comp_velocity hq t).differentiableAt) hreg
  have hinj : InjOn Prod.fst (D.flatLift.image ∩ (fun x => q x.1) ⁻¹' {c}) := by
    rintro x ⟨hx, -⟩ y ⟨hy, -⟩ hxy
    rw [FramedLink.image_eq_iUnion, mem_iUnion] at hx hy
    obtain ⟨i, u, rfl⟩ := hx
    obtain ⟨j, v, rfl⟩ := hy
    exact Prod.ext hxy rfl
  have himage : Prod.fst '' (D.flatLift.image ∩ (fun x => q x.1) ⁻¹' {c}) =
      D.support ∩ β.range := by
    show Prod.fst '' (D.flatLift.image ∩ Prod.fst ⁻¹' (q ⁻¹' {c})) = _
    rw [Set.image_inter_preimage, FramedLink.image_eq_iUnion, image_iUnion]
    refine congrArg₂ _ (iUnion_congr fun i => ?_) (Set.ext hqc)
    rw [← range_comp]
    rfl
  rw [hcount, ← himage, hinj.ncard_image]

omit [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 2)] [T2Space F]
  [IsManifold 𝓘(ℝ, E) ∞ F] in
/-- A value taken exactly on a curve transverse to a diagram, with non-zero differential there,
is a regular value on the diagram. -/
theorem deriv_comp_ne_zero_of_isTransverse
    (hq : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, ℂ) fun x => (q x : ℂ))
    (hqc : ∀ x, q x = c ↔ x ∈ β.range)
    (hdq : ∀ x ∈ β.range, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (fun y => (q y : ℂ)) x ≠ 0)
    (hβ : ∀ i, (D.component i).IsTransverse β) (i : Fin D.numComponents) (t : ℝ)
    (ht : q (D.component i t) = c) :
    deriv (fun s => (q (D.component i s) : ℂ)) t ≠ 0 := by
  intro h0
  obtain ⟨s, hs⟩ := (hqc _).1 ht
  rw [((D.component i).hasDerivAt_comp_velocity hq t).deriv] at h0
  set Φ : F → ℂ := fun x => (q x : ℂ)
  have hβ0 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) Φ (β s) (β.velocity s) = 0 :=
    (β.hasDerivAt_comp_velocity hq s).unique
      ((hasDerivAt_const s (c : ℂ)).congr_of_eventuallyEq
        (.of_forall fun u => congrArg (fun z : Circle => (z : ℂ)) ((hqc _).2 ⟨u, rfl⟩)))
  have hs' : D.component i t = β s := hs.symm
  rw [← hs'] at hβ0
  let L : E →L[ℝ] ℂ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) Φ (D.component i t)
  refine hdq _ ⟨s, hs⟩ (show L = 0 from ContinuousLinearMap.ext fun (v : E) => ?_)
  have hv : v ∈ Submodule.span ℝ ({(D.component i).velocity t, β.velocity s} : Set E) :=
    (hβ i t s hs').symm ▸ Submodule.mem_top
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hv
  rw [map_add, map_smul, map_smul, show L ((D.component i).velocity t) = 0 from h0,
    show L (β.velocity s) = 0 from hβ0, smul_zero, smul_zero, add_zero]
  rfl

include o in
/-- A diagram that winds evenly under every map to the circle of compact support is even. -/
theorem isEven_of_windingSign_eq_one
    (h : ∀ q : F → Circle, MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (fun x => (q x : ℂ)) →
      HasCompactMulSupport q → D.flatLift.windingSign (fun x => q x.1) = 1) : D.IsEven := by
  intro β hβ
  obtain ⟨q, hq, hqc, hdq, hqs⟩ := β.exists_dualMap o
  have hqd : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, ℂ) fun x => (q x : ℂ) := hq.mdifferentiable (by simp)
  have hcount := D.windingSign_eq_neg_one_pow_ncard_inter hqd hqc
    (D.deriv_comp_ne_zero_of_isTransverse hqd hqc hdq hβ)
  rw [h q hqd hqs] at hcount
  rcases Nat.even_or_odd (D.support ∩ β.range).ncard with he | ho
  · exact he
  · rw [ho.neg_one_pow] at hcount
    exact absurd hcount (by decide)

include o in
/-- A diagram whose skein is not zero and is fixed by the winding automorphisms of the maps of
compact support is even. -/
theorem isEven_of_windingEquiv_eq {k : Type*} [Field k] (h2 : (-1 : k) ≠ 1) {A : kˣ}
    (h0 : SkeinAlgebra.mk o k A D.flatLift ≠ 0)
    (h : ∀ (q : F → Circle) (hq : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, ℂ) fun x => (q x : ℂ)),
      HasCompactMulSupport q →
        SkeinAlgebra.windingEquiv hq o k A (SkeinAlgebra.mk o k A D.flatLift) =
          SkeinAlgebra.mk o k A D.flatLift) : D.IsEven := by
  refine D.isEven_of_windingSign_eq_one o fun q hq hqs => ?_
  have h' := h q hq hqs
  rw [SkeinAlgebra.windingEquiv_mk] at h'
  rcases Int.units_eq_one_or (D.flatLift.windingSign fun x => q x.1) with e | e
  · exact e
  · rw [e, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at h'
    exact absurd (smul_left_injective k h0 (h'.trans (one_smul k _).symm)) h2

end Canon.SimpleDiagram

end
