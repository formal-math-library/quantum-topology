import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.DeformedChains
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.MayerVietoris
import Canon.Other.Proofs.Lemmas.Topology.SphereConnectivity

/-!
# Triangles with common edges in a space without second homotopy

When the second homotopy group vanishes every map of the 2-sphere is null-homotopic. So two
singular triangles with the same edges differ by a boundary: they are the images of the two
hemispheres under one map of the sphere.

## Main results

* `Canon.nullhomotopic_of_subsingleton_piTwo`
* `Canon.exists_boundary_eq_sub_of_face_eq`
-/

noncomputable section

open Finsupp Set Metric
open scoped Topology Topology.Homotopy

namespace Canon

variable {X : Type} [TopologicalSpace X]

/-- A map of the 2-sphere into a space without second homotopy is null-homotopic. -/
theorem nullhomotopic_of_subsingleton_piTwo (hπ : ∀ x : X, Subsingleton (π_ 2 X x))
    (f : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, X)) : f.Nullhomotopic := by
  obtain ⟨c, q, hsurj, hinj⟩ := exists_cube_collapse 2
  let fq : GenLoop (Fin 2) X (f c) := ⟨f.comp q.1, fun y hy ↦ congrArg f (q.2 y hy)⟩
  obtain ⟨H⟩ := Quotient.exact
    ((hπ (f c)).elim (Quotient.mk _ fq) (Quotient.mk _ GenLoop.const))
  let Q : C(unitInterval × (Fin 2 → unitInterval),
      unitInterval × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ⟨fun p ↦ (p.1, q p.2), by fun_prop⟩
  have hQ : Topology.IsQuotientMap Q :=
    Topology.IsQuotientMap.of_surjective_continuous
      (fun p ↦ by obtain ⟨y, hy⟩ := hsurj p.2; exact ⟨(p.1, y), Prod.ext rfl hy⟩) Q.continuous
  have hfac : Function.FactorsThrough H.toContinuousMap Q := by
    rintro ⟨t, y⟩ ⟨t', z⟩ h
    obtain ⟨rfl, hq⟩ : t = t' ∧ q y = q z := Prod.ext_iff.1 h
    rcases hinj y z hq with rfl | ⟨hy, hz⟩
    · rfl
    · exact (H.eq_fst t hy).trans ((congrArg f hq).trans (H.eq_fst t hz).symm)
  refine ⟨f c, ⟨{ toContinuousMap := hQ.lift H.toContinuousMap hfac
                  map_zero_left := fun v ↦ ?_
                  map_one_left := fun v ↦ ?_ }⟩⟩
  all_goals
    obtain ⟨y, rfl⟩ := hsurj v
    refine (DFunLike.congr_fun (hQ.lift_comp H.toContinuousMap hfac) (_, y)).trans ?_
  · exact H.map_zero_left y
  · exact H.map_one_left y

/-- A point of space read as a height and a vector of weights with sum zero: the least weight. -/
def leastWeight (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  min (-v 0 - v 1) (min (v 0) (v 1))

lemma leastWeight_nonpos (v : EuclideanSpace ℝ (Fin 3)) : leastWeight v ≤ 0 := by
  rcases le_total 0 (v 0) with h0 | h0 <;> rcases le_total 0 (v 1) with h1 | h1 <;>
    simp only [leastWeight, min_le_iff] <;>
    first | exact Or.inl (by linarith) | exact Or.inr (Or.inl h0) | exact Or.inr (Or.inr h1)

lemma abs_sub_leastWeight_pos {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) :
    0 < |v 2| - leastWeight v := by
  have h := leastWeight_nonpos v
  have ha := abs_nonneg (v 2)
  by_contra hcon
  have h2 : v 2 = 0 := abs_eq_zero.1 (by linarith)
  have hl : leastWeight v = 0 := by linarith
  have hle : (0 : ℝ) ≤ -v 0 - v 1 ∧ 0 ≤ v 0 ∧ 0 ≤ v 1 := by
    simpa [leastWeight, le_min_iff] using hl.ge
  exact hv (PiLp.ext fun i ↦ by
    fin_cases i <;> simp <;> linarith [hle.1, hle.2.1, hle.2.2, h2])

/-- The radial projection of a sphere about the middle of a double triangle. -/
def doubledTriangleProj : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, stdSimplex ℝ (Fin 3)) where
  toFun v :=
    let D := 3 * (|v.1 2| - leastWeight v.1)
    ⟨![1 / 3 + (-v.1 0 - v.1 1) / D, 1 / 3 + v.1 0 / D, 1 / 3 + v.1 1 / D], by
      have hD := abs_sub_leastWeight_pos (ne_zero_of_mem_unit_sphere v)
      have ha := abs_nonneg (v.1 2)
      have key : ∀ a, leastWeight v.1 ≤ a → 0 ≤ 1 / 3 + a / D := fun a ha' ↦ by
        rw [show 1 / 3 + a / D = ((|v.1 2| - leastWeight v.1) + a) / D by
          simp only [D]; field_simp]
        exact div_nonneg (by linarith) (by positivity)
      refine ⟨fun i ↦ ?_, ?_⟩
      · fin_cases i
        exacts [key _ (min_le_left _ _), key _ ((min_le_right _ _).trans (min_le_left _ _)),
          key _ ((min_le_right _ _).trans (min_le_right _ _))]
      · simp [Fin.sum_univ_three]
        ring⟩
  continuous_toFun := by
    have h : ∀ v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        3 * (|v.1 2| - leastWeight v.1) ≠ 0 := fun v ↦
      (mul_pos three_pos (abs_sub_leastWeight_pos (ne_zero_of_mem_unit_sphere v))).ne'
    have hD : Continuous fun v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        3 * (|v.1 2| - leastWeight v.1) := by
      unfold leastWeight
      fun_prop
    refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
    fin_cases i <;> exact continuous_const.add (Continuous.div (by fun_prop) hD h)

/-- The point of space over a point of the triangle at height `a` times its least weight. -/
def triangleHemispherePoint (a : ℝ) (t : stdSimplex ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![t 1 - 1 / 3, t 2 - 1 / 3, a * min (t 0) (min (t 1) (t 2))]

lemma leastWeight_triangleHemispherePoint (a : ℝ) (t : stdSimplex ℝ (Fin 3)) :
    leastWeight (triangleHemispherePoint a t) = min (t 0) (min (t 1) (t 2)) - 1 / 3 := by
  have := stdSimplex.sum_eq_one t
  rw [Fin.sum_univ_three] at this
  simp only [leastWeight, triangleHemispherePoint, ← min_sub_sub_right]
  refine congrArg₂ min ?_ rfl
  simp
  linarith

lemma triangleHemispherePoint_ne_zero {a : ℝ} (ha : |a| = 1) (t : stdSimplex ℝ (Fin 3)) :
    triangleHemispherePoint a t ≠ 0 := fun h ↦ by
  have h' := leastWeight_triangleHemispherePoint a t
  have e : |triangleHemispherePoint a t 2| = |min (t 0) (min (t 1) (t 2))| := by
    simp [triangleHemispherePoint, abs_mul, ha]
  rw [h] at h' e
  simp [leastWeight] at h' e
  linarith [abs_eq_zero.1 e.symm]

/-- The hemisphere over the triangle. -/
def triangleHemisphere (a : ℝ) (ha : |a| = 1) :
    C(stdSimplex ℝ (Fin 3), sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) where
  toFun t := ⟨‖triangleHemispherePoint a t‖⁻¹ • triangleHemispherePoint a t,
    mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (triangleHemispherePoint_ne_zero ha t))⟩
  continuous_toFun := by
    have h : Continuous (triangleHemispherePoint a) := by
      unfold triangleHemispherePoint
      have hc : ∀ j, Continuous fun t : stdSimplex ℝ (Fin 3) ↦ t j := fun j ↦
        (continuous_apply j).comp continuous_subtype_val
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
      fin_cases i
      exacts [(hc 1).sub continuous_const, (hc 2).sub continuous_const,
        continuous_const.mul ((hc 0).min ((hc 1).min (hc 2)))]
    exact ((h.norm.inv₀ fun t ↦ norm_ne_zero_iff.2 (triangleHemispherePoint_ne_zero ha t)).smul
      h).subtype_mk _

lemma doubledTriangleProj_triangleHemisphere (a : ℝ) (ha : |a| = 1) (t : stdSimplex ℝ (Fin 3)) :
    doubledTriangleProj (triangleHemisphere a ha t) = t := by
  set m := min (t 0) (min (t 1) (t 2)) with hm
  have hm0 : 0 ≤ m := le_min (t.2.1 0) (le_min (t.2.1 1) (t.2.1 2))
  have hsum := stdSimplex.sum_eq_one t
  rw [Fin.sum_univ_three] at hsum
  set μ := ‖triangleHemispherePoint a t‖⁻¹ with hμ
  have hμ0 : 0 < μ := inv_pos.2 (norm_pos_iff.2 (triangleHemispherePoint_ne_zero ha t))
  have hl : leastWeight (μ • triangleHemispherePoint a t) = μ * (m - 1 / 3) := by
    rw [hm, ← leastWeight_triangleHemispherePoint a t]
    simp [leastWeight, mul_min_of_nonneg _ _ hμ0.le, mul_sub]
  have h2 : |(μ • triangleHemispherePoint a t) 2| = μ * m := by
    simp [triangleHemispherePoint, abs_mul, ha, abs_of_pos hμ0, abs_of_nonneg hm0, ← hm]
  refine stdSimplex.ext (funext fun i ↦ ?_)
  show ![_, _, _] i = t i
  simp only [triangleHemisphere, ContinuousMap.coe_mk, ← hμ, hl, h2]
  fin_cases i <;> simp [triangleHemispherePoint] <;> field_simp <;> linarith [hsum]

variable {R : Type} [CommRing R]

/-- Two singular triangles with the same edges differ by a boundary when the second homotopy group
vanishes. -/
theorem exists_boundary_eq_sub_of_face_eq (hπ : ∀ x : X, Subsingleton (π_ 2 X x))
    {σ τ : SingularSimplex X 2} (h : ∀ i, σ.face i = τ.face i) :
    ∃ w, chainBoundary X R 2 w = single σ (1 : R) - single τ 1 := by
  classical
  have hedge : ∀ t : stdSimplex ℝ (Fin 3), min (t 0) (min (t 1) (t 2)) = 0 → σ t = τ t := by
    intro t ht
    obtain ⟨i, hi⟩ : ∃ i, t i = 0 := by
      rcases min_choice (t 0) (min (t 1) (t 2)) with e | e
      · exact ⟨0, e ▸ ht⟩
      · rcases min_choice (t 1) (t 2) with e' | e'
        exacts [⟨1, e' ▸ e ▸ ht⟩, ⟨2, e' ▸ e ▸ ht⟩]
    obtain ⟨s, rfl⟩ := exists_facetInclusion_eq hi
    exact DFunLike.congr_fun (h i) s
  let g : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → X := fun v ↦
    if 0 ≤ v.1 2 then σ (doubledTriangleProj v) else τ (doubledTriangleProj v)
  have hg : Continuous g := by
    refine continuous_if_le continuous_const (by fun_prop) (σ.continuous.comp
      doubledTriangleProj.continuous).continuousOn (τ.continuous.comp
      doubledTriangleProj.continuous).continuousOn fun v hv ↦ hedge _ ?_
    have hD := abs_sub_leastWeight_pos (ne_zero_of_mem_unit_sphere v)
    rw [← hv, abs_zero, zero_sub] at hD
    simp only [doubledTriangleProj, ContinuousMap.coe_mk, ← hv, abs_zero, zero_sub]
    change min (1 / 3 + (-v.1 0 - v.1 1) / (3 * -leastWeight v.1))
      (min (1 / 3 + v.1 0 / (3 * -leastWeight v.1))
        (1 / 3 + v.1 1 / (3 * -leastWeight v.1))) = 0
    have hn : (0 : ℝ) ≤ 3 * -leastWeight v.1 := by linarith
    rw [min_add_add_left, min_add_add_left, min_div_div_right hn, min_div_div_right hn,
      show min (-v.1 0 - v.1 1) (min (v.1 0) (v.1 1)) = leastWeight v.1 from rfl]
    have : leastWeight v.1 ≠ 0 := by linarith
    field_simp
    ring
  have hm : ∀ t : stdSimplex ℝ (Fin 3), 0 ≤ min (t 0) (min (t 1) (t 2)) := fun t ↦
    le_min (t.2.1 0) (le_min (t.2.1 1) (t.2.1 2))
  set τp := triangleHemisphere 1 abs_one with hτp
  set τm := triangleHemisphere (-1) (by simp) with hτm
  have hp : (⟨g, hg⟩ : C(_, X)).comp τp = σ := ContinuousMap.ext fun t ↦ by
    show g (τp t) = σ t
    have : 0 ≤ (τp t).1 2 := by
      simp [hτp, triangleHemisphere, triangleHemispherePoint, mul_nonneg, hm t]
    simp only [g, if_pos this]
    rw [hτp, doubledTriangleProj_triangleHemisphere]
  have hn : (⟨g, hg⟩ : C(_, X)).comp τm = τ := ContinuousMap.ext fun t ↦ by
    show g (τm t) = τ t
    by_cases hv : 0 ≤ (τm t).1 2
    · simp only [g, if_pos hv]
      rw [hτm, doubledTriangleProj_triangleHemisphere]
      refine hedge t (le_antisymm ?_ (hm t))
      have hμ : 0 < ‖triangleHemispherePoint (-1) t‖⁻¹ :=
        inv_pos.2 (norm_pos_iff.2 (triangleHemispherePoint_ne_zero (by simp) t))
      have hv' : 0 ≤ ‖triangleHemispherePoint (-1) t‖⁻¹ * -min (t 0) (min (t 1) (t 2)) := by
        simpa [hτm, triangleHemisphere, triangleHemispherePoint] using hv
      nlinarith
    · simp only [g, if_neg hv]
      rw [hτm, doubledTriangleProj_triangleHemisphere]
  have hcycle : singularBoundary _ 1
      (SingularSimplex.toChain (n := 2) τp - SingularSimplex.toChain (n := 2) τm) = 0 := by
    rw [map_sub, singularBoundary_toChain, singularBoundary_toChain, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← zsmul_sub, show SingularSimplex.face τp i = SingularSimplex.face τm i from ?_, sub_self,
      zsmul_zero]
    refine ContinuousMap.ext fun s ↦ Subtype.ext ?_
    have h0 : min (facetInclusion i s 0)
        (min (facetInclusion i s 1) (facetInclusion i s 2)) = 0 := by
      refine le_antisymm ?_ (hm _)
      have := facetInclusion_apply_self i s
      fin_cases i <;> simp only [min_le_iff]
      exacts [Or.inl this.le, Or.inr (Or.inl this.le), Or.inr (Or.inr this.le)]
    show ‖triangleHemispherePoint 1 (facetInclusion i s)‖⁻¹ •
        triangleHemispherePoint 1 (facetInclusion i s) =
      ‖triangleHemispherePoint (-1) (facetInclusion i s)‖⁻¹ •
        triangleHemispherePoint (-1) (facetInclusion i s)
    rw [show triangleHemispherePoint 1 (facetInclusion i s) =
        triangleHemispherePoint (-1) (facetInclusion i s) by
      unfold triangleHemispherePoint
      rw [h0, mul_zero, mul_zero]]
  obtain ⟨x, hx⟩ := nullhomotopic_of_subsingleton_piTwo hπ ⟨g, hg⟩
  obtain ⟨w, hw⟩ := exists_boundary_eq_sub_of_homotopic hx hcycle
  refine ⟨scalarChain R 3 w, ?_⟩
  rw [boundary_scalarChain, hw, map_sub, map_sub, map_sub, map_sub, map_sub, pushChain_toChain,
    pushChain_toChain, pushChain_toChain, pushChain_toChain, hp, hn, ContinuousMap.const_comp,
    ContinuousMap.const_comp, sub_self, sub_zero, scalarChain_toChain, scalarChain_toChain]

end Canon
