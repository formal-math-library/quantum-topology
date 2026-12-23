/-
Tests for the cut system of a Morse function.
-/
import Canon.Export.Invariant.FlowDiagram.Sanity
import Canon.Lemmas.Manifold.IntegralCurve.Compact
import Canon.Published2.Morse.AlphaCutSystem
import Canon.Published2.Morse.GradientLike.Sanity
import Canon.Published2.Morse.HeegaardFlow.Sanity
import Canon.Published2.Morse.StableManifold.Sanity
import Canon.Surface.CutSystem.Sanity

/-!
# Tests for `Published2.Morse.IsAlphaCutSystem`

* Link: for the Heegaard diagram of a flow it is the cut system of the lower circles.
* Example: for a flow of the three-sphere and the Clifford torus it is the circle that bounds a disc
  in the lower solid torus, and not the circle that bounds one in the upper solid torus.
* Properties: there is at most one such cut system, and its number of curves is the genus of the
  splitting.
-/

namespace Published2.AlphaCutSystemSanity

open Published2.Morse Set Manifold Filter
open scoped Manifold ContDiff Topology

section Properties

variable {M F : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace F] {g : ℕ} {f : M → ℝ} {ξ : ∀ x : M, TangentSpace (𝓡 3) x} {j : F → M}
  {v w : Surface.CutSystem F g}

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The class of a curve depends on the set only. -/
theorem mk_congr {C D : Set F} (h : C = D) (hC : Surface.IsSimpleClosedCurve C)
    (hD : Surface.IsSimpleClosedCurve D) :
    Surface.CurveClass.mk C hC = Surface.CurveClass.mk D hD := by
  subst h
  rfl

/-- Property. The numbering of the critical points does not matter. -/
theorem isAlphaCutSystem_iff
    (p : Fin g ≃ {p : M // IsCriticalPoint (𝓡 3) f p ∧ morseIndexB (𝓡 3) f p = 1})
    (h : ∀ i, Surface.IsSimpleClosedCurve (j ⁻¹' alphaCurve ξ (range j) (p i))) :
    IsAlphaCutSystem f ξ j v ↔ v.curves = range fun i => Surface.CurveClass.mk _ (h i) := by
  refine ⟨?_, fun hv => ⟨p, h, hv⟩⟩
  rintro ⟨q, h', hv⟩
  rw [hv]
  ext c
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨p.symm (q i), mk_congr (by rw [p.apply_symm_apply]) _ _⟩
  · rintro ⟨i, rfl⟩
    exact ⟨q.symm (p i), mk_congr (by rw [q.apply_symm_apply]) _ _⟩

/-- Property. There is at most one cut system of the `α`-curves. -/
theorem eq (hv : IsAlphaCutSystem f ξ j v) (hw : IsAlphaCutSystem f ξ j w) : v = w := by
  obtain ⟨p, h, hv⟩ := hv
  exact Surface.CutSystem.ext (hv.trans ((isAlphaCutSystem_iff p h).1 hw).symm)

/-- Degenerate case. The cut system without curves is that of the functions without critical points
of index one. -/
theorem zero_iff {v : Surface.CutSystem F 0} : IsAlphaCutSystem f ξ j v ↔
    IsEmpty {p : M // IsCriticalPoint (𝓡 3) f p ∧ morseIndexB (𝓡 3) f p = 1} := by
  refine ⟨fun ⟨p, _⟩ => p.symm.isEmpty, fun h => ⟨Equiv.equivOfIsEmpty _ _, fun i => i.elim0, ?_⟩⟩
  rw [range_eq_empty]
  exact (ncard_eq_zero v.finite_curves).1 v.ncard_curves

end Properties

/-- Property. The number of curves is the genus of the splitting. -/
theorem splittingGenus_eq {M F : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M]
    [TopologicalSpace F] {g : ℕ} {f : M → ℝ} {ξ : ∀ x : M, TangentSpace (𝓡 3) x} {j : F → M}
    {v : Surface.CutSystem F g} (hf : IsHeegaardFlow f ξ) (hv : IsAlphaCutSystem f ξ j v) :
    splittingGenus f = g := by
  obtain ⟨p, -⟩ := hv
  rw [HeegaardFlowSanity.splittingGenus_eq hf, ← Nat.card_coe_set_eq]
  exact congrArg _ ((Nat.card_congr p.symm).trans (Nat.card_fin g))

/-- Link. If the circles `α`, `β` are the Heegaard diagram of a flow with the splitting into `H₁`
and `H₂`, then for a function and a field of this flow the isotopy classes of the circles `α` are
the cut system of the `α`-curves. -/
theorem exists_isAlphaCutSystem {M F : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M]
    [TopologicalSpace F] {g : ℕ} {H₁ H₂ : Set M} {α β : Fin g → Circle → M}
    (h : Export.IsDiagramOfFlow H₁ H₂ α β) {j : F → M} (hj : range j = H₁ ∩ H₂)
    (hα : ∀ i, Surface.IsSimpleClosedCurve (j ⁻¹' range (α i))) :
    ∃ (f : M → ℝ) (ξ : ∀ x : M, TangentSpace (𝓡 3) x), IsHeegaardFlow f ξ ∧
      ∀ v : Surface.CutSystem F g, IsAlphaCutSystem f ξ j v ↔
        v.curves = range fun i => Surface.CurveClass.mk _ (hα i) := by
  obtain ⟨-, -, f, ξ, a₀, b₀, a, b, hp, rfl, rfl, hα', -⟩ := h
  obtain ⟨hg, hs⟩ := GradientLikeSanity.isGradientLike_of_isSelfIndexingPair hp
  obtain ⟨-, hξ, ha, -, h0, h1, h2, h3, hpos⟩ := hp
  have key {p : M} {k : ℕ} (hp : Export.IsDiagramOfFlow.HasMorseZero f ξ p k) :
      IsCriticalPoint (𝓡 3) f p ∧ morseIndexB (𝓡 3) f p = k := by
    have hc := (GradientLikeSanity.eq_zero_iff hg p).1 hp.field_eq_zero
    exact ⟨hc, by exact_mod_cast (hs.apply_eq p hc).symm.trans hp.value_eq⟩
  have hmem (p : M) (hp : IsCriticalPoint (𝓡 3) f p) :
      p ∈ insert a₀ (range a) ∪ insert b₀ (range b) := by
    by_contra hn
    have := hpos p hn
    rw [hp.2] at this
    exact lt_irrefl _ this
  have hflow : IsHeegaardFlow f ξ := by
    refine ⟨hs, hg, ?_⟩
    rintro k (rfl | rfl)
    · refine ⟨a₀, key h0, fun q hq => ?_⟩
      rcases hmem q hq.1 with (rfl | ⟨i, rfl⟩) | (rfl | ⟨i, rfl⟩)
      · rfl
      · exact absurd ((key (h1 i)).2.symm.trans hq.2) (by norm_num)
      · exact absurd ((key h3).2.symm.trans hq.2) (by norm_num)
      · exact absurd ((key (h2 i)).2.symm.trans hq.2) (by norm_num)
    · refine ⟨b₀, key h3, fun q hq => ?_⟩
      rcases hmem q hq.1 with (rfl | ⟨i, rfl⟩) | (rfl | ⟨i, rfl⟩)
      · exact absurd ((key h0).2.symm.trans hq.2) (by norm_num)
      · exact absurd ((key (h1 i)).2.symm.trans hq.2) (by norm_num)
      · rfl
      · exact absurd ((key (h2 i)).2.symm.trans hq.2) (by norm_num)
  let p : Fin g ≃ {p : M // IsCriticalPoint (𝓡 3) f p ∧ morseIndexB (𝓡 3) f p = 1} :=
    Equiv.ofBijective (fun i => ⟨a i, key (h1 i)⟩) ⟨fun i i' h => ha (congrArg Subtype.val h), by
      rintro ⟨q, hq⟩
      rcases hmem q hq.1 with (rfl | ⟨i, rfl⟩) | (rfl | ⟨i, rfl⟩)
      · exact absurd ((key h0).2.symm.trans hq.2) (by norm_num)
      · exact ⟨i, rfl⟩
      · exact absurd ((key h3).2.symm.trans hq.2) (by norm_num)
      · exact absurd ((key (h2 i)).2.symm.trans hq.2) (by norm_num)⟩
  have hξ' := hξ.of_le (m := 1) (by simp)
  choose φ hφ0 hφ using fun x => exists_isMIntegralCurve_of_compactSpace hξ' x
  have hα'' (i : Fin g) : j ⁻¹' alphaCurve ξ (range j) (p i) = j ⁻¹' range (α i) := by
    ext x
    have hx : j x ∈ range j := ⟨x, rfl⟩
    have hx' := hj ▸ hx
    rw [mem_preimage, mem_preimage, alphaCurve, mem_inter_iff, and_iff_left hx, hα' i]
    refine ⟨fun h => ⟨le_antisymm hx'.1 hx'.2, φ (j x), hφ _, hφ0 _, ?_⟩, ?_⟩
    · rwa [StableManifoldSanity.unstableManifold_eq_of_flow hξ' (fun t x => φ x t) hφ0 hφ] at h
    · rintro ⟨-, γ, hγ, h0, h⟩
      exact ⟨γ, h0, hγ.isMIntegralCurveOn _, h⟩
  refine ⟨f, ξ, hflow, fun v => (isAlphaCutSystem_iff p fun i => (hα'' i).symm ▸ hα i).trans
    (Eq.congr_right ?_)⟩
  exact congrArg range (funext fun i => mk_congr (hα'' i) _ _)

theorem re_sq_add_im_sq (u : Circle) : (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
  have := Circle.normSq_coe u
  rw [Complex.normSq_apply] at this
  linarith

/-- The torus of the three-sphere where `x₀² + x₁² = x₂² + x₃²`. -/
noncomputable def torus (q : Circle × Circle) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨!₂[(q.1 : ℂ).re / √2, (q.1 : ℂ).im / √2, -((q.2 : ℂ).re / √2), -((q.2 : ℂ).im / √2)], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simp [Fin.sum_univ_four, div_pow]
    linarith [re_sq_add_im_sq q.1, re_sq_add_im_sq q.2]⟩

theorem range_torus : range torus =
    {q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (q : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (q : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
          (q : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (q : EuclideanSpace ℝ (Fin 4)) 3 ^ 2} ∩
      {q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (q : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (q : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
          (q : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (q : EuclideanSpace ℝ (Fin 4)) 1 ^ 2} := by
  refine subset_antisymm (range_subset_iff.2 fun q => ?_) fun q hq => ?_
  · constructor <;> simp [torus, div_pow] <;>
      linarith [re_sq_add_im_sq q.1, re_sq_add_im_sq q.2]
  · have h := Manifold.sum_sq_of_mem_sphere_fin_four q
    have h1 := hq.1
    have h2 := hq.2
    rw [mem_ofPred_eq] at h1 h2
    obtain ⟨u, hu, hu'⟩ := FloerAnalysis.CliffordGradient.exists_circle
      (a := (q : EuclideanSpace ℝ (Fin 4)) 0) (b := (q : EuclideanSpace ℝ (Fin 4)) 1) (by linarith)
    obtain ⟨v, hv, hv'⟩ := FloerAnalysis.CliffordGradient.exists_circle
      (a := -(q : EuclideanSpace ℝ (Fin 4)) 2) (b := -(q : EuclideanSpace ℝ (Fin 4)) 3)
      (by rw [neg_sq, neg_sq]; linarith)
    exact ⟨(u, v), Subtype.ext (by ext i; fin_cases i <;> simp [torus, hu, hu', hv, hv'])⟩

open Surface.CutSystemSanity in
/-- Example. On the three-sphere, for a flow whose splitting surface is the torus, the cut system of
the `α`-curves is the circle where `(x₂, x₃) = (-1, 0) / √2`, which bounds a disc in the solid torus
on which `x₀² + x₁² ≤ x₂² + x₃²`; the circle where `(x₀, x₁) = (1, 0) / √2` is another cut
system. -/
theorem exists_isAlphaCutSystem_torus :
    ∃ (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ)
      (ξ : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) x),
      IsHeegaardFlow f ξ ∧ IsAlphaCutSystem f ξ torus (slopeSystem 0) ∧
        ¬ IsAlphaCutSystem f ξ torus longSystem := by
  obtain ⟨α, β, hα, -, h⟩ := Export.exists_isDiagramOfFlow_clifford
  have h2 : √(2 : ℝ) ≠ 0 := by positivity
  have hpre (i : Fin 1) : slopeCircle 0 = torus ⁻¹' range (α i) := by
    rw [Subsingleton.elim i 0]
    ext p
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨u, Subtype.ext ((hα _).trans (by simp [torus]))⟩
    · rintro ⟨u, hu⟩
      have hu' := (hα u).symm.trans (congrArg Subtype.val hu)
      have e2 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 2) hu'
      have e3 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 3) hu'
      refine ⟨p.1, Prod.ext (by simp) ?_⟩
      simp only [torus, PiLp.toLp_apply, Matrix.cons_val, neg_inj, zero_eq_neg, div_eq_zero_iff, h2,
        or_false, div_left_inj' h2] at e2 e3
      exact (Circle.ext (Complex.ext e2 e3.symm) : (1 : Circle) = p.2)
  obtain ⟨f, ξ, hf, hv⟩ := exists_isAlphaCutSystem h range_torus fun i =>
    hpre i ▸ isSimpleClosedCurve_slopeCircle 0
  have hv' : IsAlphaCutSystem f ξ torus (slopeSystem 0) := (hv _).2 (by
    refine (range_const (ι := Fin 1)).symm.trans (congrArg range (funext fun i => ?_))
    exact mk_congr (hpre i) _ _)
  exact ⟨f, ξ, hf, hv', fun hw =>
    longSystem.not_isSimpleMove_self ((eq hv' hw) ▸ torus_isSimpleMove)⟩

end Published2.AlphaCutSystemSanity
