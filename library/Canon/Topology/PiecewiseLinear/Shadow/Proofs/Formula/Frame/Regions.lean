/-
The regions of the triangles of a triangulated simple polyhedron.
-/
import Canon.Lemmas.Topology.PiecewiseLinear.SimpleModels
import Canon.Topology.PiecewiseLinear.Shadow.Embedding
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Frame.SpineComplex

/-!
# The region of a triangle

A triangulation of a simple polyhedron without boundary has no face above a triangle, so near its
centroid the polyhedron is the triangle, an affine square.  The centroid thus lies in a region.

## Main results

* `Geometry.SimplicialComplex.centroid_mem_discPoints`: centroids are disc points.
* `Geometry.SimplicialComplex.exists_regionMap`: the map to regions.
-/

noncomputable section

open Set Topology Canon Canon.Ends Canon.GluingSpines SpineModel

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {T : SimplicialComplex ℝ E}

/-- The centroid of a triangle of a simple polyhedron is a disc point. -/
theorem centroid_mem_discPoints (hT : T.faces.Finite) (h : IsClosedPLSimplePolyhedron T.space)
    {t : Finset E} (ht : t ∈ T.faces) (htc : t.card = 3) :
    (3 : ℝ)⁻¹ • ∑ y ∈ t, y ∈ discPoints T.space := by
  have hK := isSpineComplex_of_isClosedPLSimplePolyhedron hT h
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 htc
  set p : E := (3 : ℝ)⁻¹ • ∑ y ∈ ({a, b, c} : Finset E), y with hp
  have hsum : ∀ f : E → ℝ, ∑ y ∈ ({a, b, c} : Finset E), f y = f a + f b + f c := fun f ↦ by
    simp [hab, hac, hbc, add_assoc]
  have hp' : p = (3 : ℝ)⁻¹ • a + (3 : ℝ)⁻¹ • b + (3 : ℝ)⁻¹ • c := by
    simp [p, hab, hac, hbc, smul_add, add_assoc]
  have hopen : p ∈ openFace ({a, b, c} : Finset E) :=
    ⟨fun _ ↦ (3 : ℝ)⁻¹, fun _ _ ↦ by norm_num, by simp [htc], by simp [p, Finset.smul_sum]⟩
  let L : (Fin 2 → ℝ) →ₗ[ℝ] E :=
    (LinearMap.proj 0 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ).smulRight (a - c) +
      (LinearMap.proj 1 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ).smulRight (b - c)
  have hL : ∀ z, L z = z 0 • a + z 1 • b + (-z 0 - z 1) • c := fun z ↦ by
    simp [L]
    module
  have hLinj : LinearMap.ker L = ⊥ := LinearMap.ker_eq_bot'.2 fun z hz ↦ by
    have h0 := weights_unique (T.indep ht)
      (w := fun y ↦ if y = a then z 0 else if y = b then z 1 else -z 0 - z 1)
      (w' := fun _ ↦ 0)
      (by simp only [hsum, hab.symm, hac.symm, hbc.symm, if_true, if_false]
          ring)
      (by rw [hL] at hz; simpa [hab, hac, hbc, hab.symm, hac.symm, hbc.symm, add_assoc] using hz)
    ext i
    fin_cases i
    · simpa using h0 a (by simp)
    · simpa [hab.symm] using h0 b (by simp)
  obtain ⟨K, hK0, hanti⟩ := L.exists_antilipschitzWith hLinj
  have hanti' : ∀ z, ‖z‖ ≤ K * ‖L z‖ := fun z ↦ by
    simpa [dist_zero_right] using hanti.le_mul_dist z 0
  let A : (Fin 3 → ℝ) →ᵃ[ℝ] E :=
    AffineMap.const ℝ _ p + ((6 : ℝ)⁻¹ •
      L.comp (LinearMap.funLeft ℝ ℝ ![(0 : Fin 3), 1])).toAffineMap
  have hA : ∀ q, A q = p + (6 : ℝ)⁻¹ • L ![q 0, q 1] := fun q ↦ by
    simp only [A, AffineMap.coe_add, AffineMap.coe_const, LinearMap.coe_toAffineMap,
      Pi.add_apply, Function.const_apply, LinearMap.smul_apply, LinearMap.comp_apply]
    congr 3
    funext i
    fin_cases i <;> rfl
  have hAinj : InjOn A disc := fun x hx y hy h ↦ by
    rw [hA, hA, add_right_inj] at h
    have h' : ![x 0, x 1] = ![y 0, y 1] :=
      LinearMap.ker_eq_bot.1 hLinj (smul_right_injective E (by norm_num : (6 : ℝ)⁻¹ ≠ 0) h)
    ext i
    fin_cases i
    · simpa using congrFun h' 0
    · simpa using congrFun h' 1
    · exact hx.1.trans hy.1.symm
  have hdisc : IsCompactPolyhedron disc := by
    rw [disc_eq_Icc]
    obtain ⟨S, hS, hsp, -⟩ := exists_space_eq_Icc (n := 3) ![-1, -1, 0] ![1, 1, 0]
      (finite_range (![] : Fin 0 → (Fin 3 → ℝ) →ᵃ[ℝ] ℝ))
    exact ⟨S, hS, hsp⟩
  have hmem : ∀ q ∈ disc, A q ∈ T.space := fun q ⟨_, h0, h1⟩ ↦ by
    rw [abs_le] at h0 h1
    refine T.convexHull_subset_space ht (Finset.mem_convexHull'.2
      ⟨fun y ↦ if y = a then 3⁻¹ + 6⁻¹ * q 0 else if y = b then 3⁻¹ + 6⁻¹ * q 1
        else 3⁻¹ - 6⁻¹ * q 0 - 6⁻¹ * q 1, fun y _ ↦ ?_, ?_, ?_⟩)
    · dsimp only
      split_ifs <;> linarith
    · simp only [hsum, hab.symm, hac.symm, hbc.symm, if_true, if_false]
      ring
    · simp [hA, hL, hp', hab, hac, hbc, hab.symm, hac.symm, hbc.symm]
      module
  refine ⟨openFace_subset_space ht hopen, fun q ↦ A q,
    isPLEmbeddingOn_affine hdisc A hAinj, ?_, fun y ⟨q, hq, hy⟩ ↦ hy ▸ hmem q hq, ?_⟩
  · simp only [hA]
    rw [show (![(0 : Fin 3 → ℝ) 0, (0 : Fin 3 → ℝ) 1] : Fin 2 → ℝ) = 0 by
      ext i; fin_cases i <;> rfl, map_zero, smul_zero, add_zero]
  · obtain ⟨U, hU, hpU, hstar⟩ := exists_star_nhds hT ht hopen
    refine mem_nhdsWithin.2 ⟨U ∩ Metric.ball p (1 / (6 * K + 1)), hU.inter Metric.isOpen_ball,
      ⟨hpU, Metric.mem_ball_self (by positivity)⟩, fun y ⟨⟨hyU, hyB⟩, hyT⟩ ↦ ?_⟩
    obtain ⟨s, hs, hts, hys⟩ := hstar y ⟨hyT, hyU⟩
    obtain rfl := Finset.eq_of_subset_of_card_le hts (htc ▸ hK.card_le s hs)
    obtain ⟨w, -, hw1, hwy⟩ := hys
    rw [hsum] at hw1
    have hyL : y - p = L ![w a - 3⁻¹, w b - 3⁻¹] := by
      rw [hL, hp', ← hwy]
      have hc : w c = 1 - w a - w b := by linarith
      simp [hab, hac, hbc, hc]
      module
    have hsmall : ‖(![w a - 3⁻¹, w b - 3⁻¹] : Fin 2 → ℝ)‖ ≤ 6⁻¹ := by
      have h2 : ‖y - p‖ < 1 / (6 * K + 1) := by simpa [dist_eq_norm] using hyB
      rw [hyL, lt_div_iff₀ (by positivity)] at h2
      nlinarith [hanti' ![w a - 3⁻¹, w b - 3⁻¹], norm_nonneg (L ![w a - 3⁻¹, w b - 3⁻¹])]
    rw [pi_norm_le_iff_of_nonneg (by norm_num)] at hsmall
    refine ⟨![6 * (w a - 3⁻¹), 6 * (w b - 3⁻¹), 0], ⟨rfl, ?_, ?_⟩, ?_⟩
    · have := abs_le.1 (hsmall 0)
      simp only [Matrix.cons_val_zero] at this ⊢
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · have := abs_le.1 (hsmall 1)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this ⊢
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · simp only [hA]
      rw [← map_smul, eq_comm, ← sub_eq_iff_eq_add', hyL]
      congr 1
      ext i
      fin_cases i <;> simp

/-- A triangulated simple polyhedron has a map that sends each triangle to its region. -/
theorem exists_regionMap (hT : T.faces.Finite) (h : IsClosedPLSimplePolyhedron T.space) :
    ∃ region : Finset E → {D : Set E // ∃ x ∈ discPoints T.space, D = regionAt T.space x},
      ∀ t ∈ T.faces, t.card = 3 →
        (region t).1 = regionAt T.space ((3 : ℝ)⁻¹ • ∑ y ∈ t, y) := by
  classical
  obtain ⟨x, hx⟩ := h.1
  obtain ⟨s, hs, -⟩ := mem_space_iff.1 hx
  obtain ⟨t₀, ht₀, -, htc₀⟩ :=
    (isSpineComplex_of_isClosedPLSimplePolyhedron hT h).exists_triangle s hs
  refine ⟨fun t ↦ if ht : t ∈ T.faces ∧ t.card = 3 then
      ⟨_, _, centroid_mem_discPoints hT h ht.1 ht.2, rfl⟩
    else ⟨_, _, centroid_mem_discPoints hT h ht₀ htc₀, rfl⟩, fun t ht htc ↦ ?_⟩
  simp [ht, htc]

end Geometry.SimplicialComplex
