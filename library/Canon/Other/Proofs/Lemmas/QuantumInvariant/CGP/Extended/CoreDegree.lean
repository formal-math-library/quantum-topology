import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Pullback
import Canon.Other.Proofs.Lemmas.Topology.PeriodicLoops

/-!
# The degree of a component is the class on its new core

A small meridian of a component of a surgery link becomes a parallel of the new core, so the
degree of the component is, up to sign, the value of the class on the core. Hence a degree is
integral as soon as the core has an integral value.

## Main definitions

* `Canon.integralDegrees`: the image of `ℤ` in `ℂ / 2ℤ`.

## Main results

* `Canon.ColouredTriple.IsReadBy.exists_coreLoop`
* `Canon.ColouredTriple.IsReadBy.degree_mem_iff`
-/

noncomputable section

open Set Function
open scoped Real Manifold ContDiff

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The classes of the integers in `ℂ / 2ℤ`. -/
def integralDegrees : AddSubgroup (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :=
  (Int.castAddHom ℂ).range.map (QuotientAddGroup.mk' _)

lemma mem_integralDegrees {g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} :
    g ∈ integralDegrees ↔ ∃ m : ℤ, g = QuotientAddGroup.mk (m : ℂ) := by
  constructor
  · rintro ⟨_, ⟨m, rfl⟩, rfl⟩
    exact ⟨m, rfl⟩
  · rintro ⟨m, rfl⟩
    exact ⟨_, ⟨m, rfl⟩, rfl⟩

lemma notMem_integralDegrees {g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} :
    g ∉ integralDegrees ↔ ∀ m : ℤ, g ≠ QuotientAddGroup.mk (m : ℂ) := by
  simp [mem_integralDegrees]

namespace ColouredTriple.IsReadBy

variable {r : ℕ} [r.AtLeastTwo] {X : ColouredTriple r} {L : SpatialFramedLink}
  {τ : Fin L.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → X.manifold.carrier}
  {σ : Fin L.numComponents → ℝ × ℂ → X.manifold.carrier} {G : SpaceRibbonGraph r}
  {g : Fin L.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}

/-- The new cores miss the graph. -/
theorem core_notMem_graph (hR : X.IsReadBy L ψ G g)
    (hg : L.toLink.IsSurgeryGluing X.manifold.orientation τ ψ σ) (i : Fin L.numComponents)
    (t : ℝ) : σ i (t, 0) ∉ X.graph.image := by
  rw [← hR.carried.image_eq]
  rintro ⟨x, hx, e⟩
  exact hg.core_notMem i t ⟨_, fun ⟨y, hy, hye⟩ =>
    disjoint_left.1 hR.disjoint hy (toSphereThree_injective hye ▸ hx), e⟩

/-- Each new core is a loop off the graph, and the degree of its component is the value of the
class on it, up to sign. -/
theorem exists_coreLoop (hR : X.IsReadBy L ψ G g)
    (hg : L.toLink.IsSurgeryGluing X.manifold.orientation τ ψ σ) (i : Fin L.numComponents) :
    ∃ γ : C(Circle, ↥X.graph.imageᶜ),
      (∀ t : ℝ, (γ (Circle.exp (2 * π * t)) : X.manifold.carrier) = σ i (t, 0)) ∧
      (g i = X.omega (loopHomologyClass γ) ∨ g i = -X.omega (loopHomologyClass γ)) := by
  have hσ : Continuous (σ i) :=
    continuous_iff_continuousAt.2 fun p => (hg.solid_localDiffeomorph i p).contMDiffAt.continuousAt
  obtain ⟨γ, hγ⟩ := exists_circleLoop (S := X.graph.imageᶜ) (f := fun t => σ i (t, 0))
    (hσ.comp (by fun_prop)) (fun t => hg.solid_periodic i t 0) (hR.core_notMem_graph hg i)
  refine ⟨γ, hγ, ?_⟩
  -- a small meridian is carried to a parallel of the core
  obtain ⟨ε, hε, hdet⟩ := hg.tubes.exists_det_pos i
  obtain ⟨hloc, hinj, hor, hmem, haxis⟩ := hg.tubes.axisChart_tube i
    (show ε ≠ 0 by rcases hε with rfl | rfl <;> norm_num) hdet
  set φ₀ : E3 → E3 := fun x => τ i (Real.arctan (x 2) / (2 * π), ⟨x 0, ε * x 1⟩) with hφ₀
  have h : IsMeridianChart (standardOrientation 3) L.toLink.image (L.curve i) φ₀
      (fun z => Real.arctan z / (2 * π)) :=
    ⟨hloc, hinj, hor, hmem, Real.arctan_strictMono.div_const Real.two_pi_pos, by fun_prop,
      haxis⟩
  obtain ⟨φ, s, hs, -, k, hk, hkφ⟩ := h.exists_union G.1.isCompact_image.isClosed
    fun hm => disjoint_left.1 hR.disjoint ((h.mem_iff 0).2 (by simp)) hm
  obtain ⟨μ, hμ, hμφ⟩ := hs.exists_loop
  obtain ⟨j, hj⟩ := exists_exteriorMap hg hR.disjoint hR.carried
  rw [hR.degree i μ (j.comp μ) hμ fun w => hj _]
  let p : ℝ → E3 := fun t => !₂[Real.cos (2 * π * t), Real.sin (2 * π * t), 0]
  have hpc : Continuous p := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a => by
    fin_cases a <;> simp <;> fun_prop)
  have hpp : Periodic p 1 := fun t => by
    show (!₂[_, _, _] : E3) = !₂[_, _, _]
    rw [mul_add, mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hkey : ∀ t (c : ℝ), 0 < c →
      ψ (toSphereThree (φ₀ (c • p t))) = σ i (ε * t, (c : ℂ)) := fun t c hc => by
    have e : (⟨c * Real.cos (2 * π * t), ε * (c * Real.sin (2 * π * t))⟩ : ℂ) =
        c * unitPoint (ε * t) := by
      have hu : ∀ v : ℝ, unitPoint v = ⟨Real.cos (2 * π * v), Real.sin (2 * π * v)⟩ := fun v => by
        apply Complex.ext <;> simp [unitPoint, Circle.coe_exp, Complex.exp_re, Complex.exp_im]
      rw [hu]
      rcases hε with rfl | rfl <;> apply Complex.ext <;> simp
    have hz : φ₀ (c • p t) = τ i (0, (c : ℂ) * unitPoint (ε * t)) := by
      simp only [hφ₀, p]
      rw [← e]
      simp
    rw [hz, ← hg.gluing i (ε * t) 0 c hc]
    simp [unitPoint]
  have hrun : loopHomologyClass (j.comp μ) = loopHomologyClass γ ∨
      loopHomologyClass (j.comp μ) = -loopHomologyClass γ := by
    obtain ⟨γε, hγε⟩ := exists_circleLoop (S := X.graph.imageᶜ) (f := fun t => σ i (ε * t, 0))
      (hσ.comp (by fun_prop)) (fun t => by
        rcases hε with rfl | rfl
        · simpa using hg.solid_periodic i t 0
        · have := hg.solid_periodic i (-t - 1) 0
          simp only [sub_add_cancel] at this
          simp only [neg_one_mul, neg_add]
          rw [this, sub_eq_add_neg]) fun t => hR.core_notMem_graph hg i _
    have heq : loopHomologyClass (j.comp μ) = loopHomologyClass γε := by
      refine loopHomologyClass_eq_of_periodic
        (H := fun u t => σ i (ε * t, (((1 - u) * k (p t) : ℝ) : ℂ)))
        (hσ.comp (by fun_prop)) (fun u t => ?_) (fun u hu t => ?_) (fun t => ?_) fun t => ?_
      · rw [hpp t]
        rcases hε with rfl | rfl
        · simpa using hg.solid_periodic i t (((1 - u) * k (p t) : ℝ) : ℂ)
        · have := hg.solid_periodic i (-t - 1) (((1 - u) * k (p t) : ℝ) : ℂ)
          simp only [sub_add_cancel] at this
          simp only [neg_one_mul, neg_add]
          simp only [← sub_eq_add_neg]
          exact this.symm
      · rcases hu.2.eq_or_lt with rfl | h1
        · simpa using hR.core_notMem_graph hg i (ε * t)
        have hc : 0 < (1 - u) * k (p t) := mul_pos (by linarith) (hkφ (p t)).1
        rw [← hkey t _ hc]
        intro hm
        have hoff : φ₀ (((1 - u) * k (p t)) • p t) ∉ G.1.image := (hkφ (p t)).2.2 _
          ⟨hc.le, mul_le_of_le_one_left (hkφ (p t)).1.le (by linarith [hu.1])⟩
        rw [← hR.carried.image_eq] at hm
        obtain ⟨x, hx, e⟩ := hm
        refine hoff ?_
        have hL : φ₀ (((1 - u) * k (p t)) • p t) ∉ L.toLink.image := fun hl => by
          obtain ⟨h0, h1⟩ := (hmem _).1 hl
          simp [p, hc.ne'] at h0 h1
          simpa [h0, h1] using Real.sin_sq_add_cos_sq (2 * π * t)
        rwa [← hg.injOn_comp_toSphereThree (disjoint_right.1 hR.disjoint hx) hL e]
      · have he : (μ (Circle.exp (2 * π * t)) : E3) = φ₀ (k (p t) • p t) := by
          rw [hμφ, ← (hkφ (p t)).2.1]
          simp [p, Circle.coe_exp, Complex.exp_re, Complex.exp_im]
        rw [ContinuousMap.comp_apply, hj, he, hkey t _ (hkφ (p t)).1]
        simp
      · rw [hγε]
        simp
    rcases hε with rfl | rfl
    · left
      rw [heq]
      congr 1
      ext w : 1
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective w
      rw [show θ = 2 * π * (θ / (2 * π)) by field_simp]
      exact Subtype.ext (by rw [hγε, hγ]; simp)
    · right
      rw [heq, ← loopHomologyClass_inv]
      congr 1
      ext w : 1
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective w
      rw [show θ = 2 * π * (θ / (2 * π)) by field_simp]
      refine Subtype.ext ?_
      show (γε _ : X.manifold.carrier) = γ (_⁻¹)
      rw [hγε, ← Circle.exp_neg, ← mul_neg, hγ]
      simp
  exact hrun.imp (congrArg X.omega) fun e => (congrArg X.omega e).trans (map_neg _ _)

/-- A degree lies in a subgroup exactly when the value of the class on the new core does. -/
theorem degree_mem_iff {H : AddSubgroup (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))}
    (hR : X.IsReadBy L ψ G g)
    (hg : L.toLink.IsSurgeryGluing X.manifold.orientation τ ψ σ) (i : Fin L.numComponents)
    {γ : C(Circle, ↥X.graph.imageᶜ)}
    (hγ : ∀ t : ℝ, (γ (Circle.exp (2 * π * t)) : X.manifold.carrier) = σ i (t, 0)) :
    g i ∈ H ↔ X.omega (loopHomologyClass γ) ∈ H := by
  obtain ⟨γ', hγ', h⟩ := hR.exists_coreLoop hg i
  obtain rfl : γ' = γ := ContinuousMap.ext fun w => by
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective w
    rw [show θ = 2 * π * (θ / (2 * π)) by field_simp]
    exact Subtype.ext ((hγ' _).trans (hγ _).symm)
  rcases h with e | e <;> simp [e]

end ColouredTriple.IsReadBy

end Canon

end
