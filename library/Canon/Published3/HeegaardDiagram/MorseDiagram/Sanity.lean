/-
Tests for pointed Heegaard diagrams read off from self-indexing Morse functions.
-/
import Canon.Export.Invariant.FlowDiagram.Sanity
import Canon.Lemmas.FloerAnalysis.SpinClass.GradientFlow
import Canon.Lemmas.HeegaardFloer.Conjugation.Diagram
import Canon.Lemmas.Links3.HeegaardDiagram.PolarMorse
import Canon.Lemmas.Manifold.IntegralCurve.Compact
import Canon.Lemmas.Manifold3.PointedCliffordBasepoint
import Canon.Manifold3.PointedHeegaardDiagram.Sanity
import Canon.Published3.Dynamics.StableSet.Sanity
import Canon.Published3.HeegaardDiagram.MorseDiagram

/-!
# Tests for pointed Heegaard diagrams of Morse functions

The two solid tori of the three-sphere, with a lower and an upper circle of their torus and a
basepoint, are the diagram of a Morse function with one critical point of every index, and the
hemispheres that of one with two critical points.  With one basepoint these diagrams are the
Heegaard diagrams of gradient-like flows.  The basepoints lie on flow lines from minima to maxima.
Turned upside down, the function gives the diagram with the two families exchanged; the same
function does not, and neither does the opposite field.
-/

namespace Published3.HeegaardDiagram.MorseDiagramSanity

open Published3.Dynamics Set Filter Manifold
open scoped Manifold ContDiff Topology

section Trajectories

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {X : ∀ q : M, TangentSpace (𝓡 3) q} {f : M → ℝ} {p q : M}

/-- The multiples of a field by positive numbers have the same stable sets. -/
theorem stableSet_smul {c : ℝ} (hc : 0 < c) : stableSet (c • X) univ p = stableSet X univ p := by
  have key : ∀ {c : ℝ} {Y : ∀ q : M, TangentSpace (𝓡 3) q}, 0 < c →
      stableSet Y univ p ⊆ stableSet (c • Y) univ p := by
    rintro c Y hc q ⟨γ, h1, h2, -, h3⟩
    have hs : {t : ℝ | t * c ∈ Ici 0} = Ici 0 := Set.ext fun t => mul_nonneg_iff_of_pos_right hc
    exact ⟨γ ∘ (· * c), hs ▸ h1.comp_mul c, by simpa using h2, fun _ _ => trivial,
      h3.comp (tendsto_id.atTop_mul_const hc)⟩
  refine Subset.antisymm ?_ (key hc)
  have := key (Y := c • X) (inv_pos.2 hc)
  rwa [inv_smul_smul₀ hc.ne'] at this

/-- The multiples of a field by positive numbers have the same unstable sets. -/
theorem unstableSet_smul {c : ℝ} (hc : 0 < c) :
    unstableSet (c • X) univ p = unstableSet X univ p := by
  rw [unstableSet_eq_stableSet_neg, ← smul_neg, stableSet_smul hc, ← unstableSet_eq_stableSet_neg]

/-- The function `3 - f` grows along the opposite of a vector as `f` does along the vector. -/
theorem mfderiv_three_sub (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f q) (v : TangentSpace (𝓡 3) q) :
    (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun q => 3 - f q) q (-v) : ℝ) = mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f q v := by
  have h : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (fun q => 3 - f q) q (-mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f q) := by
    have := (hasMFDerivAt_const (3 : ℝ) q).sub hf.hasMFDerivAt
    exact (zero_sub (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f q)) ▸ this
  rw [h.mfderiv]
  exact (congrArg Neg.neg (map_neg _ v)).trans (neg_neg _)

variable [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]

/-- On a closed manifold the trajectories exist at all times. -/
theorem mem_stableSet_iff
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M)) :
    q ∈ stableSet X univ p ↔
      ∃ γ : ℝ → M, IsMIntegralCurve γ X ∧ γ 0 = q ∧ Tendsto γ atTop (𝓝 p) := by
  refine ⟨fun ⟨γ, h1, h2, _, h3⟩ => ?_, fun ⟨γ, h1, h2, h3⟩ =>
    ⟨γ, h1.isMIntegralCurveOn _, h2, fun _ _ => trivial, h3⟩⟩
  obtain ⟨δ, h4, h5⟩ := exists_isMIntegralCurve_of_compactSpace (hX.of_le (by norm_cast)) q
  refine ⟨_, isMIntegralCurve_glue (h5.isMIntegralCurveOn _) h1 (h4.trans h2.symm),
    by simpa using h4, h3.congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with t ht
  exact (if_neg (not_le.2 ht)).symm

/-- On a closed manifold the trajectories exist at all times. -/
theorem mem_unstableSet_iff
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M)) :
    q ∈ unstableSet X univ p ↔
      ∃ γ : ℝ → M, IsMIntegralCurve γ X ∧ γ 0 = q ∧ Tendsto γ atBot (𝓝 p) := by
  refine ⟨fun ⟨γ, h1, h2, _, h3⟩ => ?_, fun ⟨γ, h1, h2, h3⟩ =>
    ⟨γ, h1.isMIntegralCurveOn _, h2, fun _ _ => trivial, h3⟩⟩
  obtain ⟨δ, h4, h5⟩ := exists_isMIntegralCurve_of_compactSpace (hX.of_le (by norm_cast)) q
  refine ⟨_, isMIntegralCurve_glue h1 (h5.isMIntegralCurveOn _) (h2.trans h4.symm),
    by simpa using h2, h3.congr' ?_⟩
  filter_upwards [eventually_le_atBot 0] with t ht
  exact (if_pos ht).symm

end Trajectories

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {f : M → ℝ} {X : ∀ q : M, TangentSpace (𝓡 3) q} {g k : ℕ} {H₁ H₂ : Set M}
  {α β : Fin (g + k - 1) → Circle → M} {w : Fin k → M}

/-- **One basepoint**: the Heegaard diagrams of gradient-like flows, with a basepoint, are the
diagrams of self-indexing Morse functions with one basepoint. -/
theorem isDiagramOfFlow_iff {α β : Fin g → Circle → M} {w : Fin 1 → M}
    (hd : Manifold3.IsPointedHeegaardDiagram g 1 H₁ H₂ α β w) :
    Export.IsDiagramOfFlow H₁ H₂ α β ↔ ∃ f X, IsMorseDiagram f X g 1 α β w ∧
      H₁ = {q | f q ≤ 3 / 2} ∧ H₂ = {q | 3 / 2 ≤ f q} := by
  have h2 : (0 : ℝ) < 2 := two_pos
  have := hd.compactSpace
  constructor
  · rintro ⟨-, -, f, v, a₀, b₀, a, b, h, h₁, h₂, hα, hβ⟩
    obtain ⟨h0, ha, hb, h3⟩ := setOf_isCriticalPoint_of_pair h
    refine ⟨f, (2 : ℝ) • v, ⟨isPseudoGradient_two_smul h, fun p => eq_morseIndexB_of_pair h,
      by rw [h0, ncard_singleton], by rw [h3, ncard_singleton], h₁ ▸ h₂ ▸ hd,
      ⟨(Equiv.ofInjective a h.2.2.1).trans (Equiv.setCongr ha.symm), fun i => ?_⟩,
      ⟨(Equiv.ofInjective b h.2.2.2.1).trans (Equiv.setCongr hb.symm), fun i => ?_⟩⟩, h₁, h₂⟩
    · rw [unstableSet_smul h2]
      exact (hα i).trans (Set.ext fun q => and_congr_right fun _ =>
        (mem_unstableSet_iff h.2.1).symm)
    · rw [stableSet_smul h2]
      exact (hβ i).trans (Set.ext fun q => and_congr_right fun _ => (mem_stableSet_iff h.2.1).symm)
  · rintro ⟨f, X, hf, h₁, h₂⟩
    obtain ⟨a, hα⟩ := hf.lower
    obtain ⟨b, hβ⟩ := hf.upper
    obtain ⟨a₀, ha₀⟩ := ncard_eq_one.1 hf.ncard_zero
    obtain ⟨b₀, hb₀⟩ := ncard_eq_one.1 hf.ncard_three
    have hz : ∀ (p : M) (n : ℕ), IsCriticalPoint (𝓡 3) f p ∧ morseIndexB (𝓡 3) f p = n →
        Export.IsDiagramOfFlow.HasMorseZero f (fun q => (2 : ℝ)⁻¹ • X q) p n := fun p n hp =>
      hasMorseZero_of_isPseudoGradient hf.isPseudoGradient hp.1
        ((hf.eq_morseIndex p hp.1).trans (congrArg Nat.cast hp.2)) hp.2
    have hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
        fun x => (⟨x, (2 : ℝ)⁻¹ • X x⟩ : TangentBundle (𝓡 3) M) :=
      ContMDiff.const_smul_section hf.isPseudoGradient.contMDiff_field
    refine ⟨this, inferInstance, f, (2 : ℝ)⁻¹ • X, a₀, b₀, fun i => (a i).1,
      fun i => (b i).1, ⟨hf.isPseudoGradient.isMorseFunction.contMDiff, hX,
        Subtype.val_injective.comp a.injective, Subtype.val_injective.comp b.injective,
        hz a₀ 0 (ha₀.ge rfl), fun i => hz _ 1 (a i).2, fun i => hz _ 2 (b i).2,
        hz b₀ 3 (hb₀.ge rfl), fun q hq => ?_⟩, h₁, h₂, fun i => ?_, fun i => ?_⟩
    · have hq' : ¬ IsCriticalPoint (𝓡 3) f q := fun hc => hq <| by
        have h3' := Manifold.morseIndex_le_finrank (I := 𝓡 3) f q
        rw [finrank_euclideanSpace_fin] at h3'
        interval_cases h : morseIndexB (𝓡 3) f q
        · exact Or.inl (Or.inl (ha₀.le ⟨hc, h⟩))
        · obtain ⟨i, hi⟩ := a.surjective ⟨q, hc, h⟩
          exact Or.inl (Or.inr ⟨i, congrArg Subtype.val hi⟩)
        · obtain ⟨i, hi⟩ := b.surjective ⟨q, hc, h⟩
          exact Or.inr (Or.inr ⟨i, congrArg Subtype.val hi⟩)
        · exact Or.inr (Or.inl (hb₀.le ⟨hc, h⟩))
      show (0 : ℝ) < mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f q ((2 : ℝ)⁻¹ • X q)
      rw [map_smul]
      exact mul_pos (inv_pos.2 h2) (hf.isPseudoGradient.pos q hq')
    · have h := hα i
      rw [← unstableSet_smul (inv_pos.2 h2)] at h
      exact h.trans (Set.ext fun q => and_congr_right fun _ => mem_unstableSet_iff hX)
    · have h := hβ i
      rw [← stableSet_smul (inv_pos.2 h2)] at h
      exact h.trans (Set.ext fun q => and_congr_right fun _ => mem_stableSet_iff hX)

/-- **The three-sphere**: on the torus `x₀² + x₁² = x₂² + x₃²` the circles `x₂ = -1 / √2`, `x₃ = 0`
and `x₀ = -1 / √2`, `x₁ = 0` and the point `(1, 0, 0, -1) / √2` are the pointed Heegaard diagram of
a Morse function. -/
theorem exists_isMorseDiagram_clifford :
    ∃ (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ)
      (X : ∀ q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) q)
      (α β : Fin 1 → Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (∀ u : Circle, (α 0 u : EuclideanSpace ℝ (Fin 4)) =
        !₂[(u : ℂ).re / √2, (u : ℂ).im / √2, -(1 / √2), 0]) ∧
      (∀ u : Circle, (β 0 u : EuclideanSpace ℝ (Fin 4)) =
        !₂[-(1 / √2), 0, (u : ℂ).re / √2, (u : ℂ).im / √2]) ∧
      (w : EuclideanSpace ℝ (Fin 4)) = !₂[1 / √2, 0, 0, -1 / √2] ∧
      IsMorseDiagram f X 1 1 α β ![w] := by
  obtain ⟨α, β, hα, hβ, h⟩ := Export.exists_isDiagramOfFlow_clifford
  obtain ⟨w, hw⟩ := Manifold3.exists_clifford_basepoint
  have hd := Manifold3.isPointedHeegaardDiagram_clifford_sphere (α := α) (β := β)
    (fun i u => by rw [Subsingleton.elim i 0, hα, neg_div])
    (fun i u => by rw [Subsingleton.elim i 0, hβ, neg_div]) hw
  obtain ⟨f, X, hf, -⟩ := (isDiagramOfFlow_iff hd).1 h
  exact ⟨f, X, α, β, w, hα, hβ, hw, hf⟩

open Links.PolarFlow in
/-- **Genus zero**: the height of the three-sphere with one minimum and one maximum gives the
diagram without circles. -/
theorem isMorseDiagram_height (α β : Fin (0 + 1 - 1) → Circle → S3) :
    IsMorseDiagram height ((2 : ℝ) • FloerAnalysis.SphereVectorField.field V) 0 1 α β
      ![point 1 0 (by norm_num)] := by
  have h := isSelfIndexingPair_height Fin.elim0 Fin.elim0
  obtain ⟨h0, h1, h2, h3⟩ := setOf_isCriticalPoint_of_pair h
  rw [range_eq_empty] at h1 h2
  have h4 : IsEmpty (Fin (0 + 1 - 1)) := Fin.isEmpty
  exact ⟨isPseudoGradient_two_smul h, fun p => eq_morseIndexB_of_pair h,
    by rw [h0, ncard_singleton], by rw [h3, ncard_singleton], isPointedHeegaardDiagram_height α β,
    ⟨(Equiv.equivOfIsEmpty _ _).trans (Equiv.setCongr h1.symm), fun i => i.elim0⟩,
    ⟨(Equiv.equivOfIsEmpty _ _).trans (Equiv.setCongr h2.symm), fun i => i.elim0⟩⟩

/-- **Upside down**: the function `3 - f` and the opposite field give the diagram with the two
families of circles exchanged. -/
theorem isMorseDiagram_upsideDown (h : IsMorseDiagram f X g k α β w) :
    IsMorseDiagram (fun q => 3 - f q) (-X) g k β α w := by
  have hc : ∀ p, IsCriticalPoint (𝓡 3) (fun q => 3 - f q) p ↔ IsCriticalPoint (𝓡 3) f p :=
    fun p => isCriticalPoint_const_sub_iff 3
  have hf := h.isPseudoGradient.isMorseFunction
  have hi : ∀ p, IsCriticalPoint (𝓡 3) f p →
      morseIndexB (𝓡 3) (fun q => 3 - f q) p + morseIndexB (𝓡 3) f p = 3 := fun p hp =>
    (morseIndex_const_sub_add (I := 𝓡 3) BoundarylessManifold.isInteriorPoint
      ((hf.contMDiff.of_le (by norm_cast)).contMDiffAt) (hf.nondegenerate p hp) 3).trans
        finrank_euclideanSpace_fin
  have hset : ∀ i j : ℕ, i + j = 3 → {p | IsCriticalPoint (𝓡 3) (fun q => 3 - f q) p ∧
      morseIndexB (𝓡 3) (fun q => 3 - f q) p = i} =
        {p | IsCriticalPoint (𝓡 3) f p ∧ morseIndexB (𝓡 3) f p = j} := fun i j hij =>
    Set.ext fun p => (and_congr_left' (hc p)).trans (and_congr_right fun hp => by
      have := hi p hp
      omega)
  have hle : ∀ x : ℝ, (3 - x ≤ 3 / 2 ↔ 3 / 2 ≤ x) ∧ (3 / 2 ≤ 3 - x ↔ x ≤ 3 / 2) ∧
      (3 - x = 3 / 2 ↔ x = 3 / 2) := fun x => by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> intro <;> linarith
  have hlevel : {q | 3 - f q = 3 / 2} = {q | f q = 3 / 2} := Set.ext fun q => (hle _).2.2
  obtain ⟨a, hα⟩ := h.lower
  obtain ⟨b, hβ⟩ := h.upper
  refine ⟨⟨⟨contMDiff_const.sub hf.contMDiff, fun p hp => ?_⟩,
      ContMDiff.neg_section h.isPseudoGradient.contMDiff_field, fun q hq => ?_, fun p hp => ?_⟩,
    fun p hp => ?_, hset 0 3 rfl ▸ h.ncard_three, hset 3 0 rfl ▸ h.ncard_zero, ?_,
    ⟨b.trans (Equiv.setCongr (hset 1 2 rfl).symm), fun j => ?_⟩,
    ⟨a.trans (Equiv.setCongr (hset 2 1 rfl).symm), fun j => ?_⟩⟩
  · exact (isNondegenerateCriticalPoint_const_sub_iff 3).2 (hf.nondegenerate p ((hc p).1 hp))
  · exact (h.isPseudoGradient.pos q fun h' => hq ((hc q).2 h')).trans_eq
      (mfderiv_three_sub (hf.contMDiff.mdifferentiable (by simp) q) (X q)).symm
  · obtain ⟨e, he, ε, hpe, h0, hε, hq⟩ := h.isPseudoGradient.normal_form p ((hc p).1 hp)
    refine ⟨e, he, fun i => -ε i, hpe, h0, fun i => ?_, fun x hx => ⟨?_, ?_⟩⟩
    · exact (hε i).symm.imp neg_eq_iff_eq_neg.2 (congrArg Neg.neg)
    · simp only [(hq x hx).1, neg_mul, Finset.sum_neg_distrib]
      ring
    · refine (map_neg _ _).trans ((congrArg Neg.neg (hq x hx).2).trans (PiLp.ext fun i => ?_))
      show -(2 * ε i * e x i) = 2 * -ε i * e x i
      ring
  · have h3 : (morseIndexB (𝓡 3) (fun q => 3 - f q) p : ℝ) + morseIndexB (𝓡 3) f p = 3 := by
      exact_mod_cast hi p ((hc p).1 hp)
    rw [h.eq_morseIndex p ((hc p).1 hp)]
    linarith
  · rw [show {q | 3 - f q ≤ 3 / 2} = {q | 3 / 2 ≤ f q} from Set.ext fun q => (hle _).1,
      show {q | 3 / 2 ≤ 3 - f q} = {q | f q ≤ 3 / 2} from Set.ext fun q => (hle _).2.1]
    exact HeegaardFloer.Conjugation.isPointedHeegaardDiagram_exchange h.isPointed
  · rw [hlevel, unstableSet_eq_stableSet_neg, neg_neg]
    exact hβ j
  · rw [hlevel, ← unstableSet_eq_stableSet_neg]
    exact hα j

/-- The level `3 / 2` contains no critical point. -/
theorem not_isCriticalPoint (h : IsMorseDiagram f X g k α β w) {q : M} (hq : f q = 3 / 2) :
    ¬ IsCriticalPoint (𝓡 3) f q := by
  intro hc
  have h2 : (3 : ℝ) = (2 * morseIndexB (𝓡 3) f q : ℕ) := by
    push_cast
    linarith [h.eq_morseIndex q hc]
  have h3 : 3 = 2 * morseIndexB (𝓡 3) f q := by exact_mod_cast h2
  omega

/-- The values of the function lie between `0` and `3`. -/
theorem mem_Icc (h : IsMorseDiagram f X g k α β w) (q : M) : f q ∈ Icc 0 3 := by
  have key : ∀ {f : M → ℝ} {X : ∀ q : M, TangentSpace (𝓡 3) q}
      {α β : Fin (g + k - 1) → Circle → M}, IsMorseDiagram f X g k α β w → ∀ q, 0 ≤ f q := by
    intro f X α β h q
    have := h.isPointed.compactSpace
    have hf := h.isPseudoGradient.isMorseFunction.contMDiff.mdifferentiable (by simp)
    obtain ⟨p, -, hp⟩ := isCompact_univ.exists_isMinOn ⟨q, mem_univ q⟩ hf.continuous.continuousOn
    have hc : IsCriticalPoint (𝓡 3) f p := by
      by_contra hc
      obtain ⟨γ, h0, hγ⟩ := exists_isMIntegralCurve_of_compactSpace
        (h.isPseudoGradient.contMDiff_field.of_le (by norm_cast)) p
      have hmin : IsLocalMin (f ∘ γ) 0 := Eventually.of_forall fun t =>
        (congrArg f h0).trans_le (hp (mem_univ (γ t)))
      have h1 := hmin.hasDerivAt_eq_zero (FloerAnalysis.SpinClass.hasDerivAt_comp hf hγ 0)
      exact (h.isPseudoGradient.pos _ (h0 ▸ hc : ¬ IsCriticalPoint (𝓡 3) f (γ 0))).ne' h1
    exact ((h.eq_morseIndex p hc).symm ▸ Nat.cast_nonneg _).trans (hp (mem_univ q))
  exact ⟨key h q, by linarith [key (isMorseDiagram_upsideDown h) q]⟩

/-- **Flow lines**: the trajectory of every basepoint runs from a critical point of index zero to
one of index three. -/
theorem exists_mem_connectingSet (h : IsMorseDiagram f X g k α β w) (i : Fin k) :
    ∃ p q, (IsCriticalPoint (𝓡 3) f p ∧ morseIndexB (𝓡 3) f p = 0) ∧
      (IsCriticalPoint (𝓡 3) f q ∧ morseIndexB (𝓡 3) f q = 3) ∧ w i ∈ connectingSet X univ p q := by
  have := h.isPointed.compactSpace
  have hf := h.isPseudoGradient.isMorseFunction.contMDiff.mdifferentiable (by simp)
  have hX := h.isPseudoGradient.contMDiff_field
  obtain ⟨a, hα⟩ := h.lower
  obtain ⟨b, hβ⟩ := h.upper
  have hk := h.isPointed.basepoint_pos.ne'
  have hind : ∀ p, (morseIndexB (𝓡 3) f p = 0 ∨ morseIndexB (𝓡 3) f p = 3) ∨
      morseIndexB (𝓡 3) f p = 1 ∨ morseIndexB (𝓡 3) f p = 2 := fun p => by
    have h3 := Manifold.morseIndex_le_finrank (I := 𝓡 3) f p
    rw [finrank_euclideanSpace_fin] at h3
    omega
  have hfin : {p | IsCriticalPoint (𝓡 3) f p}.Finite := by
    refine (((finite_of_ncard_ne_zero (h.ncard_zero.trans_ne hk)).union
      (finite_of_ncard_ne_zero (h.ncard_three.trans_ne hk))).union
      ((finite_range fun i => (a i).1).union (finite_range fun i => (b i).1))).subset fun p hp => ?_
    refine (hind p).imp (Or.imp (⟨hp, ·⟩) (⟨hp, ·⟩)) (Or.imp (fun h1 => ?_) fun h1 => ?_)
    · exact ⟨a.symm ⟨p, hp, h1⟩, by simp⟩
    · exact ⟨b.symm ⟨p, hp, h1⟩, by simp⟩
  have hzero : ∀ q, X q = 0 ↔ q ∈ {p | IsCriticalPoint (𝓡 3) f p} := fun q =>
    ⟨fun h0 => by_contra fun hq => (h.isPseudoGradient.pos q hq).ne' (by rw [h0, map_zero]; rfl),
      h.isPseudoGradient.eq_zero q⟩
  have hpos : ∀ q, X q ≠ 0 → 0 < (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f q (X q)) := fun q hq =>
    h.isPseudoGradient.pos q fun hc => hq ((hzero q).2 hc)
  obtain ⟨⟨h1, h2⟩, hw⟩ := h.isPointed.basepoint_mem i
  have hlevel : f (w i) = 3 / 2 := le_antisymm h1 h2
  obtain ⟨γ, h0, hγ⟩ := exists_isMIntegralCurve_of_compactSpace (hX.of_le (by norm_cast)) (w i)
  have hne : X (γ 0) ≠ 0 := fun h' => not_isCriticalPoint h hlevel ((hzero _).1 (h0 ▸ h'))
  obtain ⟨q, hq, hq', hlt⟩ :=
    FloerAnalysis.SpinClass.exists_tendsto_atTop hX hf hfin hzero hpos hγ hne
  obtain ⟨p, hp, hp', hlt'⟩ :=
    FloerAnalysis.SpinClass.exists_tendsto_atBot hX hf hfin hzero hpos hγ hne
  have hltq : f (w i) < morseIndexB (𝓡 3) f q := h.eq_morseIndex q hq ▸ h0 ▸ hlt 0
  have hltp : morseIndexB (𝓡 3) f p < f (w i) := h.eq_morseIndex p hp ▸ h0 ▸ hlt' 0
  rw [hlevel] at hltq hltp
  have hup : w i ∈ unstableSet X univ p :=
    ⟨γ, hγ.isMIntegralCurveOn _, h0, fun _ _ => trivial, hp'⟩
  have hst : w i ∈ stableSet X univ q := ⟨γ, hγ.isMIntegralCurveOn _, h0, fun _ _ => trivial, hq'⟩
  refine ⟨p, q, ⟨hp, ?_⟩, ⟨hq, ?_⟩, hup, hst⟩
  · rcases hind p with (h3 | h3) | h3 | h3
    · exact h3
    · norm_num [h3] at hltp
    · refine absurd (Or.inl (mem_iUnion.2 ⟨a.symm ⟨p, hp, h3⟩, ?_⟩)) hw
      rw [hα, Equiv.apply_symm_apply]
      exact ⟨hlevel, hup⟩
    · norm_num [h3] at hltp
  · rcases hind q with (h3 | h3) | h3 | h3
    · norm_num [h3] at hltq
    · exact h3
    · norm_num [h3] at hltq
    · refine absurd (Or.inr (mem_iUnion.2 ⟨b.symm ⟨q, hq, h3⟩, ?_⟩)) hw
      rw [hβ, Equiv.apply_symm_apply]
      exact ⟨hlevel, hst⟩

/-- The circles `α` are determined by the function and the field, up to their order and their
parametrisations. -/
theorem circleSet_eq (h : IsMorseDiagram f X g k α β w) :
    Manifold3.circleSet α = {q | f q = 3 / 2} ∩
      ⋃ p : {p // IsCriticalPoint (𝓡 3) f p ∧ morseIndexB (𝓡 3) f p = 1}, unstableSet X univ p := by
  obtain ⟨a, hα⟩ := h.lower
  rw [Manifold3.circleSet, inter_iUnion, ← a.surjective.iUnion_comp]
  exact iUnion_congr hα

/-- If there are circles, the same function and field do not give the diagram with the two families
of circles exchanged. -/
theorem not_isMorseDiagram_exchange (h : IsMorseDiagram f X g k α β w) (hgk : 0 < g + k - 1) :
    ¬ IsMorseDiagram f X g k β α w := by
  intro h'
  have e := (circleSet_eq h).trans (circleSet_eq h').symm
  have hp : α ⟨0, hgk⟩ 1 ∈ Manifold3.circleSet α := mem_iUnion.2 ⟨_, mem_range_self _⟩
  obtain ⟨c, hc⟩ := h.isPointed.transverse _ ⟨hp, e ▸ hp⟩
  rw [← e] at hc
  exact Manifold3.not_isCrossingChart_self hc

/-- With the opposite field there is no diagram, whatever the circles and basepoints are. -/
theorem not_isMorseDiagram_neg {g' k' : ℕ} {α' β' : Fin (g' + k' - 1) → Circle → M}
    {w' : Fin k' → M} (h : IsMorseDiagram f X g k α β w) :
    ¬ IsMorseDiagram f (-X) g' k' α' β' w' := by
  intro h'
  obtain ⟨h1, h2⟩ := (h.isPointed.basepoint_mem ⟨0, h.isPointed.basepoint_pos⟩).1
  have hc := not_isCriticalPoint h (le_antisymm h1 h2)
  have hn := h'.isPseudoGradient.pos _ hc
  rw [Pi.neg_apply, map_neg] at hn
  exact lt_asymm (h.isPseudoGradient.pos _ hc) (neg_pos.1 hn)

end Published3.HeegaardDiagram.MorseDiagramSanity
