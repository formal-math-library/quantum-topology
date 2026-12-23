import Canon.Other.Proofs.Lemmas.Skein.FramedLinkIsotopy
import Canon.Other.Proofs.Lemmas.Skein.GroupSkein.SmoothingClasses
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.AvoidingBox
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.ChartBox
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.KnotLoop
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.PositiveEmbedding
import Canon.Other.Proofs.Lemmas.Skein.TraceMap.Existence
import Canon.Other.Proofs.Lemmas.Skein.WindowEmbedding

/-!
# Knots with a given class

Every element of the fundamental group of a three-manifold is represented by a knot that misses a
given link, and its neutral element by a trivial circle in a ball.
-/

noncomputable section

open Set Module
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

variable (o : ManifoldOrientation I M) in
/-- A three-manifold, possibly with boundary, contains a positively embedded copy of space. -/
lemma exists_isPositiveEmbedding (hE : finrank ℝ E = 3) (x : M) :
    ∃ φ : EuclideanSpace ℝ (Fin 3) → M, IsPositiveEmbedding o φ := by
  set e := extChartAt I x
  obtain ⟨z, hz⟩ := interior_extChartAt_target_nonempty (I := I) x
  let L : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] E :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_euclideanSpace_fin, hE])
  set f : EuclideanSpace ℝ (Fin 3) → E := fun p => z + L p
  have hf : ContDiff ℝ ∞ f := contDiff_const.add L.contDiff
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hf.continuous.continuousAt.preimage_mem_nhds
    (isOpen_interior.mem_nhds (show f 0 ∈ interior e.target by
      simp only [f, map_zero, add_zero]; exact hz)))
  have hcube : ∀ p : EuclideanSpace ℝ (Fin 3), (∀ i, |p i| < ε / 2) → f p ∈ interior e.target := by
    intro p hp
    refine hball ?_
    rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_three,
      Real.sqrt_lt' hε]
    simp only [Real.norm_eq_abs]
    nlinarith [abs_nonneg (p 0), abs_nonneg (p 1), abs_nonneg (p 2), hp 0, hp 1, hp 2]
  obtain ⟨ν, -, hν⟩ := exists_sign_isPositiveEmbedding o (F := e.symm ∘ f) (half_pos hε)
    (fun p hp => (contMDiffAt_symm_comp hf.contDiffAt (hcube p hp)).contMDiffWithinAt)
    (fun p hp q hq h => L.injective (add_left_cancel
      (e.symm.injOn (interior_subset (hcube p hp)) (interior_subset (hcube q hq)) h)))
    fun p hp => bijective_mfderiv_symm_comp hf.contDiffAt (hcube p hp) (by
      rw [show fderiv ℝ f p = (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] E) from
        (L.hasFDerivAt.const_add z).fderiv]
      exact L.bijective)
  exact ⟨_, hν (ε / 6) (ε / 6) (by positivity) (by positivity) (by linarith) (by linarith)⟩

variable [PathConnectedSpace M] {x₀ : M} {g : FundamentalGroup M x₀}

variable (o : ManifoldOrientation I M) (x₀) in
/-- A trivial circle added to the empty link is a knot that represents the neutral element. -/
theorem exists_trivialCircle (hE : finrank ℝ E = 3) :
    ∃ O : FramedLink I M, IsTrivialCircleExtension o (FramedLink.emptyLink I M) O ∧
      O.numComponents = 1 ∧ ∀ i, LoopRepresents (O.curve i) (1 : FundamentalGroup M x₀) := by
  obtain ⟨φ, hφ⟩ := exists_isPositiveEmbedding o hE x₀
  have ho := hφ.isOrientationPreserving
  have himm := ho.injective_mfderiv
  set c := Closure.circle 0 0
  refine ⟨c.map hφ.2.1 hφ.1.injective himm, (Closure.isTrivialCircleExtension_circle 0 0).map_union
    hφ.2.1 hφ.1.injective ho (C := ∅) (by simp) ?_ ?_, rfl, fun i => ?_⟩
  · simp [FramedLink.support, FramedLink.emptyLink]
  · rw [FramedLink.support_map, union_empty]
  set L := c.map hφ.2.1 hφ.1.injective himm
  obtain ⟨g, hg⟩ := exists_loopRepresents (curveMap L i) (isCircuit_curveMap L i).periodic x₀
  have h := isLoopInvariant_undirectedClass.value_eq_loopValue
    (ρ := MonoidHom.id (FundamentalGroup M x₀)) hg
  have hT : transport (MonoidHom.id (FundamentalGroup M x₀)) (curveMap L i) 0 1 = 1 := by
    have hi : c.curve i 1 = c.curve i 0 := by simpa using c.periodic_curve i 0
    rw [transport_eq_of_eqOn ⟨φ, hφ.1.continuous⟩ (curveMap L i)
      ⟨c.curve i, c.continuous_curve i⟩ fun t _ => rfl]
    simp only [ContinuousMap.coe_mk, hi, transport_self]
  rw [loopValue, hT] at h
  have h1 : g = 1 := by
    rcases (h ▸ mem_undirectedClass_self g : g ∈ undirectedClass 1) with hc | hc
    · exact isConj_one_right.1 hc
    · exact isConj_one_right.1 (inv_one (G := FundamentalGroup M x₀) ▸ hc)
  exact h1 ▸ hg

omit [FiniteDimensional ℝ E] in
/-- A link isotopic to a knot is a knot with the same class up to direction. -/
lemma knot_of_isIsotopic {K K' : FramedLink I M} (h : K.IsIsotopic K') (hn : K.numComponents = 1)
    (hg : ∀ i, LoopRepresents (K.curve i) g) :
    K'.numComponents = 1 ∧
      ∀ i, LoopRepresents (K'.curve i) g ∨ LoopRepresents (K'.curve i) g⁻¹ := by
  have key : ∀ {A B : FramedLink I M}, A.IsIsotopic B →
      linkValue (MonoidHom.id (FundamentalGroup M x₀)) classValue A =
        linkValue (MonoidHom.id _) classValue B := by
    intro A B hAB
    induction hAB with
    | rel x y h => exact linkValue_of_isotopyStep isLoopInvariant_classValue h
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  refine knot_of_linkValue_eq ((key h).symm.trans ?_) rfl
  rw [linkValue, Finset.prod_congr rfl fun k _ =>
    ((isLoopInvariant_classValue.value_eq_loopValue (c := curveMap K k) (hg k)).symm :
      loopValue _ classValue (curveMap K k) = classValue g),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, hn, pow_one]

omit [FiniteDimensional ℝ E] [PathConnectedSpace M] in
/-- A knot is isotopic to itself run backwards, which represents the inverse element. -/
theorem exists_reversed_knot (K : FramedLink I M) (hn : K.numComponents = 1)
    (hg : ∀ i, LoopRepresents (K.curve i) g⁻¹) :
    ∃ K' : FramedLink I M, K.IsIsotopic K' ∧ K'.image = K.image ∧ K'.numComponents = 1 ∧
      ∀ i, LoopRepresents (K'.curve i) g := by
  let K' : FramedLink I M := ⟨K.numComponents, fun i t => K.band i (-t),
    by simpa using K.isFramedLinkBand.reindex Function.injective_id fun _ => true⟩
  refine ⟨K', .rel _ _ (.of_band_eq (Equiv.refl _) (fun _ => true) fun i t => by simp [K']), ?_, hn,
    fun i => inv_inv g ▸ (hg i).reverse (K.periodic_curve i)⟩
  ext x
  simp only [FramedLink.mem_image]
  exact exists_congr fun i => (Equiv.neg ℝ).exists_congr_left.trans (by simp [K'])

variable [T2Space M] in
/-- Every element of the fundamental group is represented by a knot that misses a given link. -/
theorem exists_knot_disjoint (hE : finrank ℝ E = 3) (L : FramedLink I M)
    (g : FundamentalGroup M x₀) :
    ∃ K : FramedLink I M, K.numComponents = 1 ∧ Disjoint L.image K.image ∧
      ∀ i, LoopRepresents (K.curve i) g := by
  obtain ⟨K₀, hn₀, hg₀⟩ := exists_knot_loopRepresents (I := I) hE x₀ g
  obtain ⟨K, hiso, -, hd⟩ := exists_isIsotopic_avoiding hE K₀
    (fun _ : Unit => L) isOpen_univ (subset_univ _)
  obtain ⟨hn, hg⟩ := knot_of_isIsotopic hiso hn₀ hg₀
  have : Subsingleton (Fin K.numComponents) := by rw [hn]; infer_instance
  rcases hg ⟨0, by omega⟩ with h | h
  · exact ⟨K, hn, (hd ()).symm, fun i => Subsingleton.elim ⟨0, by omega⟩ i ▸ h⟩
  obtain ⟨K', -, himg, hn', hg'⟩ := exists_reversed_knot K hn fun i =>
    Subsingleton.elim (⟨0, by omega⟩ : Fin K.numComponents) i ▸ h
  exact ⟨K', hn', himg ▸ (hd ()).symm, hg'⟩

end Canon.Skein
