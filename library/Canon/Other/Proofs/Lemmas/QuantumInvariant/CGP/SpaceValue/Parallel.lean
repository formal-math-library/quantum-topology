import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Carried
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Compact
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianUnique
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Basic
import Canon.Other.Proofs.Lemmas.Topology.TubeClassExtension

/-!
# Parallels of the new cores of a surgery on the sphere

By the gluing equation a small parallel of a new core is the image of the circle of a disc of the
tube, a meridian of the component up to a sign fixed by the tube alone. So the class of a graph
read through the surgery takes on it the degree of the component, up to that sign.

## Main results

* `Canon.SphereSurgery.exists_parallel_sign`
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology Real

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The small parallels of the new core on a component have, up to a sign fixed by the surgery,
the degree of the component. -/
theorem SphereSurgery.exists_parallel_sign (P : SphereSurgery) (i : Fin P.link.numComponents) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∀ (r : ℕ) [r.AtLeastTwo] (G G' : SpaceRibbonGraph r)
      (θ : singularHomology 1 ↥G'.inSphere.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) g,
      (G'.sphereTriple θ).IsReadBy P.link P.glue G g → ∀ᶠ z in 𝓝[≠] (0 : ℂ),
        ∃ γ : C(Circle, ↥G'.inSphere.imageᶜ),
          (∀ t : ℝ, (γ (Circle.exp (2 * π * t)) : SphereThree) = P.core i (t, z)) ∧
            g i = s • θ (loopHomologyClass γ) := by
  have hτ : P.link.toLink.IsOpenTubeFamily P.tube := P.tubes.1
  set τ := P.tube i
  obtain ⟨ε, hε, hdet⟩ := hτ.exists_det_pos i
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  obtain ⟨hloc, hinj, hor, hmem, haxis⟩ := hτ.axisChart_tube i hε0 hdet
  have hch : IsMeridianChart (standardOrientation 3) P.link.toLink.image (P.link.toLink.curve i)
      (fun x : E3 => τ (Real.arctan (x 2) / (2 * π), ⟨x 0, ε * x 1⟩))
      (fun z => Real.arctan z / (2 * π)) :=
    ⟨hloc, hinj, hor, hmem, Real.arctan_strictMono.div_const Real.two_pi_pos, by fun_prop, haxis⟩
  refine ⟨if ε = 1 then 1 else -1, by split <;> simp, fun r _ G G' θ g hR => ?_⟩
  have hC : IsClosed G.1.image := G.1.isCompact_image.isClosed
  have hd : ∀ t, τ (t, 0) ∉ G.1.image := fun t => by
    show P.tube i (t, 0) ∉ G.1.image
    rw [hτ.core]
    exact disjoint_left.1 hR.disjoint (mem_iUnion.2 ⟨i, t, rfl⟩)
  obtain ⟨φ, s, hφ, -, c, hc, hcφ⟩ := hch.exists_union hC (by
    show τ (_, _) ∉ G.1.image
    convert hd 0 using 3
    simp [Complex.ext_iff])
  obtain ⟨μ, hμ, hμw⟩ := hφ.exists_loop
  -- a radius within which the tube misses the graph
  have hτc : Continuous τ := (hτ.smooth i).continuous
  obtain ⟨δ, hδ, hδsub⟩ := (isCompact_Icc.prod isCompact_singleton).exists_thickening_subset_open
    (s := Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℂ)) (hC.isOpen_compl.preimage hτc) fun p hp => by
      obtain ⟨t, v⟩ := p
      obtain rfl : v = 0 := hp.2
      exact hd t
  have hdG : ∀ t v, ‖v‖ < δ → τ (t, v) ∉ G.1.image := fun t v hv => by
    obtain ⟨t', ht', e⟩ := (show Function.Periodic (fun t => τ (t, v)) 1 from
      fun u => hτ.periodic i u v).exists_mem_Ico₀ one_pos t
    rw [show τ (t, v) = τ (t', v) from e]
    refine hδsub (Metric.mem_thickening_iff.2
      ⟨(t', 0), ⟨Ico_subset_Icc_self ht', rfl⟩, ?_⟩)
    simpa [Prod.dist_eq] using hv
  have hoffL : ∀ t v, v ≠ 0 → τ (t, v) ∉ P.link.toLink.image := fun t v hv h => by
    obtain ⟨j, u, e⟩ := by simpa [Link.image] using h
    rw [← hτ.core] at e
    exact hv (hτ.eq_imp j i _ _ e).2.1.symm
  -- the map of the surgery off the link and the graph
  have himg : G'.inSphere.image = (P.glue ∘ toSphereThree) '' G.1.image :=
    (EmbeddedRibbonGraph.IsCarriedBy.image_eq hR.carried).symm
  have hsph : ∀ {x},
      x ∉ P.link.toLink.image → toSphereThree x ∉ P.link.toLink.sphereImage :=
    fun {x} hx h =>
    hx (toSphereThree_injective.mem_set_image.1 h)
  let J : C(↥(P.link.toLink.image ∪ G.1.image)ᶜ, ↥G'.inSphere.imageᶜ) :=
    ⟨fun x => ⟨P.glue (toSphereThree x.1), fun h => by
      rw [himg] at h
      obtain ⟨y, hy, e⟩ := h
      refine x.2 (Or.inr ?_)
      rwa [← toSphereThree_injective (P.gluing.exterior_injective
        (hsph (disjoint_right.1 hR.disjoint hy)) (hsph fun h => x.2 (Or.inl h)) e)]⟩,
      Continuous.subtype_mk (continuous_iff_continuousAt.2 fun x =>
        (P.gluing.exterior_localDiffeomorph _
          (hsph fun h => x.2 (Or.inl h))).contMDiffAt.continuousAt.comp
          (f := fun x : ↥(P.link.toLink.image ∪ G.1.image)ᶜ => toSphereThree x.1)
          (contMDiff_toSphereThree.continuous.comp continuous_subtype_val).continuousAt) _⟩
  have hdeg : g i = θ (loopHomologyClass (J.comp μ)) := hR.degree i μ (J.comp μ) hμ fun _ => rfl
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hδ),
    self_mem_nhdsWithin] with z hzδ hz
  set ρ := ‖z‖
  have hρ : 0 < ρ := norm_pos_iff.2 hz
  have hρδ : ρ < δ := by simpa [ρ] using hzδ
  set u := Complex.arg z / (2 * π)
  have hzu : z = ρ * unitPoint u := by
    rw [unitPoint, mul_div_cancel₀ _ (by positivity), Circle.coe_exp,
      Complex.norm_mul_exp_arg_mul_I]
  -- the circle of the disc at the parameter of the point
  have hlt : ∀ (q : ℝ) (w : Circle), τ (q, (ρ : ℂ) * w) ∈ (P.link.toLink.image ∪ G.1.image)ᶜ :=
    fun q w h => h.elim
      (hoffL q _ (mul_ne_zero (Complex.ofReal_ne_zero.2 hρ.ne') (Circle.coe_ne_zero w)))
      (hdG q _ (by
        rwa [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hρ.le]))
  let A : C(Circle, ↥(P.link.toLink.image ∪ G.1.image)ᶜ) :=
    ⟨fun w => ⟨_, hlt u w⟩, (hτc.comp (by fun_prop)).subtype_mk _⟩
  refine ⟨J.comp A, fun t => ?_, ?_⟩
  · rw [hzu, P.gluing.gluing i t u ρ hρ]
    rfl
  -- it is homotopic to the meridian run in the sense of the tube
  let p : Circle → E3 := fun w => !₂[(w : ℂ).re, (w : ℂ).im, 0]
  have hp : Continuous p :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => by fin_cases j <;> simp <;> fun_prop)
  let f : C(Circle, Circle) :=
    if ε = 1 then ContinuousMap.id Circle else ⟨fun w => w⁻¹, continuous_inv⟩
  have hfe : ∀ w, (f w : ℂ) = ⟨(w : ℂ).re, ε * (w : ℂ).im⟩ := fun w => by
    rcases hε with rfl | rfl
    · simp [f]
    · simp only [f, show ¬((-1 : ℝ) = 1) by norm_num, if_false, ContinuousMap.coe_mk,
        Circle.coe_inv_eq_conj]
      apply Complex.ext <;> simp
  have hline : ∀ (b : ℝ) (w : Circle),
      τ (Real.arctan ((b • p w) 2) / (2 * π), ⟨(b • p w) 0, ε * (b • p w) 1⟩) =
        τ (0, (b : ℂ) * f w) := fun b w => by
    congr 1
    refine Prod.ext (by simp [p]) ?_
    rw [hfe]
    apply Complex.ext <;> simp [p]
    ring
  have hμA : μ.Homotopic (A.comp f) := by
    let v : unitInterval → Circle → ℝ := fun q w => (1 - (q : ℝ)) * c (p w) + q * ρ
    have hv : ∀ q w, 0 < v q w ∧ (v q w ≤ c (p w) ∨ v q w ≤ ρ) := fun q w => by
      have h1 := (hcφ (p w)).1
      obtain ⟨h0, h2⟩ := q.2
      refine ⟨?_, (le_total ρ (c (p w))).imp (fun h => ?_) fun h => ?_⟩
      · rcases h2.lt_or_eq with h | h
        · exact lt_add_of_pos_of_le (mul_pos (sub_pos.2 h) h1) (mul_nonneg h0 hρ.le)
        · simp [v, h, hρ]
      · simp only [v]; nlinarith
      · simp only [v]; nlinarith
    have hmv : ∀ (q : unitInterval) (w : Circle),
        τ (0, (v q w : ℂ) * f w) ∈ (P.link.toLink.image ∪ G.1.image)ᶜ := fun q w h => by
      refine h.elim (hoffL _ _ (mul_ne_zero (Complex.ofReal_ne_zero.2 (hv q w).1.ne')
        (Circle.coe_ne_zero _))) ?_
      rcases (hv q w).2 with hle | hle
      · rw [← hline]
        exact (hcφ (p w)).2.2 _ ⟨(hv q w).1.le, hle⟩
      · refine hdG _ _ ?_
        rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (hv q w).1.le]
        exact hle.trans_lt hρδ
    let B : C(Circle, ↥(P.link.toLink.image ∪ G.1.image)ᶜ) :=
      ⟨fun w => ⟨_, hlt 0 (f w)⟩, (hτc.comp (by fun_prop)).subtype_mk _⟩
    have h₁ : μ.Homotopic B := ⟨{
      toFun := fun q => ⟨_, hmv q.1 q.2⟩
      continuous_toFun := (hτc.comp (by fun_prop)).subtype_mk _
      map_zero_left := fun w => Subtype.ext (by
        show τ (0, (v 0 w : ℂ) * f w) = μ w
        rw [hμw, (hcφ _).2.1, ← hline]
        simp [v, p])
      map_one_left := fun w => Subtype.ext (by simp [v, B]) }⟩
    refine h₁.trans ⟨{
      toFun := fun q => ⟨_, hlt ((q.1 : ℝ) * u) (f q.2)⟩
      continuous_toFun := (hτc.comp (by fun_prop)).subtype_mk _
      map_zero_left := fun w => Subtype.ext (by simp [B])
      map_one_left := fun w => Subtype.ext (by simp [A]) }⟩
  rw [hdeg, ← singularHomologyMap_loopHomologyClass J, loopHomologyClass_eq_of_homotopic hμA,
    ← singularHomologyMap_loopHomologyClass J A]
  rcases hε with rfl | rfl
  · simp [f]
  · simp [f, show ¬((-1 : ℝ) = 1) by norm_num, loopHomologyClass_inv]

end Canon

end
