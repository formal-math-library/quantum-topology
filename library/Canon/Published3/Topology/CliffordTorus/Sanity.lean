/-
Tests of the decomposition of the 3-sphere along the Clifford torus.
-/
import Canon.Published3.Topology.CliffordTorus
import Canon.Export.TQFT.CliffordSplitting
import Canon.Knot.Torus
import Canon.Knot.TorusKnot
import Canon.Lemmas.HeegaardFloer.SmoothEmbedding
import Canon.Lemmas.Knot.CliffordCurves
import Canon.Lemmas.Manifold3.HeegaardDiagram

/-!
# The Clifford torus and its two solid tori, tested

The two solid tori cover the sphere and meet in the Clifford torus, which is the frontier of each;
each of them misses the core of the other.  They form a Heegaard splitting of genus one.  The
parametrisation is a smooth embedding with the Clifford torus as its image, and the homeomorphism of
the first solid torus carries the Clifford torus to the boundary of the standard solid torus and the
great circle `z₁ = 0` to its core.  The torus, its parametrisation and the solid tori agree with
those by which torus knots and the Clifford splitting are defined.
-/

namespace Published3.CliffordTorusSanity

open scoped Manifold ContDiff
open Metric

/-- The coordinates of a point of the unit sphere have squares of sum `1`. -/
theorem sum_sq (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    x.1 0 ^ 2 + x.1 1 ^ 2 + (x.1 2 ^ 2 + x.1 3 ^ 2) = 1 := by
  have h := mem_sphere_zero_iff_norm.1 x.2
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_four] at h
  simpa [add_assoc] using h

/-- The two solid tori cover the sphere. -/
theorem lower_union_upper : cliffordLower ∪ cliffordUpper = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  have h := sum_sq x
  rcases le_total (x.1 0 ^ 2 + x.1 1 ^ 2) (1 / 2) with h1 | h1
  · exact Or.inl h1
  · exact Or.inr (show x.1 2 ^ 2 + x.1 3 ^ 2 ≤ 1 / 2 by linarith)

/-- The two solid tori meet in the Clifford torus. -/
theorem lower_inter_upper : cliffordLower ∩ cliffordUpper = cliffordTorus := by
  ext x
  have h := sum_sq x
  constructor
  · rintro ⟨h1, h2⟩
    change x.1 0 ^ 2 + x.1 1 ^ 2 ≤ 1 / 2 at h1
    change x.1 2 ^ 2 + x.1 3 ^ 2 ≤ 1 / 2 at h2
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1.le, h2.le⟩

/-- The first solid torus consists of the points with `|z₁| ≤ |z₂|`. -/
theorem mem_lower_iff (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    x ∈ cliffordLower ↔ x.1 0 ^ 2 + x.1 1 ^ 2 ≤ x.1 2 ^ 2 + x.1 3 ^ 2 := by
  have h := sum_sq x
  change x.1 0 ^ 2 + x.1 1 ^ 2 ≤ 1 / 2 ↔ _
  constructor <;> intro h1 <;> linarith

/-- The second solid torus consists of the points with `|z₂| ≤ |z₁|`. -/
theorem mem_upper_iff (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    x ∈ cliffordUpper ↔ x.1 2 ^ 2 + x.1 3 ^ 2 ≤ x.1 0 ^ 2 + x.1 1 ^ 2 := by
  have h := sum_sq x
  change x.1 2 ^ 2 + x.1 3 ^ 2 ≤ 1 / 2 ↔ _
  constructor <;> intro h1 <;> linarith

/-- The point `(0, 1)` of `ℂ²` lies in the first solid torus alone. -/
theorem core_point (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hx : (x : EuclideanSpace ℝ (Fin 4)) = EuclideanSpace.single 2 1) :
    x ∈ cliffordLower ∧ x ∉ cliffordUpper := by
  constructor
  · change x.1 0 ^ 2 + x.1 1 ^ 2 ≤ 1 / 2
    rw [hx]
    simp
  · change ¬ x.1 2 ^ 2 + x.1 3 ^ 2 ≤ 1 / 2
    rw [hx, not_le]
    simp [show (3 : Fin 4) ≠ 2 by decide]
    norm_num

/-- The image of the parametrisation is the Clifford torus. -/
theorem range_torusMap : Set.range cliffordTorusMap = cliffordTorus := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    exact (cliffordTorusHomeomorph p).2
  · intro hx
    obtain ⟨p, hp⟩ := cliffordTorusHomeomorph.surjective ⟨x, hx⟩
    exact ⟨p, congrArg Subtype.val hp⟩

/-- The homeomorphism onto the Clifford torus is the parametrisation. -/
theorem torusHomeomorph_apply (p : Circle × Circle) :
    (cliffordTorusHomeomorph p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = cliffordTorusMap p :=
  rfl

/-- The inverse of the homeomorphism onto the Clifford torus multiplies both complex coordinates by
`√2`. -/
theorem torusHomeomorph_symm_apply (x : cliffordTorus) :
    ((cliffordTorusHomeomorph.symm x).1 : ℂ) = √2 * (x.1.1 0 + x.1.1 1 * Complex.I) ∧
      ((cliffordTorusHomeomorph.symm x).2 : ℂ) = √2 * (x.1.1 2 + x.1.1 3 * Complex.I) :=
  ⟨rfl, rfl⟩

/-- The parametrisation is a topological embedding. -/
theorem isEmbedding_torusMap : Topology.IsEmbedding cliffordTorusMap :=
  Topology.IsEmbedding.subtypeVal.comp cliffordTorusHomeomorph.isEmbedding

/-- The coordinates of the point `(u, v) / √2`. -/
theorem coe_torusMap (u v : Circle) : (cliffordTorusMap (u, v) : EuclideanSpace ℝ (Fin 4)) =
    !₂[(u : ℂ).re / √2, (u : ℂ).im / √2, (v : ℂ).re / √2, (v : ℂ).im / √2] := by
  refine PiLp.ext fun i => ?_
  fin_cases i <;> exact (div_eq_inv_mul _ _).symm

/-- On the torus of two angles the parametrisation is smooth and its derivative is injective. -/
theorem contMDiff_torusMap :
    ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ (fun p : HeegaardFloer.AngleTorus => cliffordTorusMap p) ∧
      ∀ p, Function.Injective
        (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun p : HeegaardFloer.AngleTorus => cliffordTorusMap p) p) :=
  HeegaardFloer.AngleTorus.contMDiff_and_injective_mfderiv_of_coe_eq coe_torusMap

/-- The two solid tori form a Heegaard splitting of genus one of the 3-sphere. -/
theorem isHeegaardSplitting : Manifold3.IsHeegaardSplitting 1 cliffordLower cliffordUpper := by
  rw [Set.ext mem_lower_iff, Set.ext mem_upper_iff]
  exact (Manifold3.isHeegaardDiagram_clifford_sphere 1 1 (α := fun _ u => cliffordTorusMap (u, 1))
    (β := fun _ u => cliffordTorusMap (1, u)) (fun _ u => coe_torusMap u 1)
    fun _ u => coe_torusMap 1 u).isHeegaardSplitting

/-- The pair `(1, i)` goes to the point `(1, 0, 0, 1) / √2`. -/
theorem torusMap_one_I (u : Circle) (hu : (u : ℂ) = Complex.I) :
    (cliffordTorusMap (1, u) : EuclideanSpace ℝ (Fin 4)) = (√2)⁻¹ • !₂[1, 0, 0, 1] := by
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp [cliffordTorusMap, hu]

/-- The homeomorphism of the first solid torus carries the point `(p, q) / √2` of the Clifford torus
to the boundary point `(q, p)` of the standard solid torus. -/
theorem lowerHomeomorph_torusMap (p q : Circle) (h : cliffordTorusMap (p, q) ∈ cliffordLower) :
    (cliffordLowerHomeomorph ⟨cliffordTorusMap (p, q), h⟩).1 = q ∧
      ((cliffordLowerHomeomorph ⟨cliffordTorusMap (p, q), h⟩).2 : ℂ) = p := by
  have e : cliffordLowerHomeomorph ⟨cliffordTorusMap (p, q), h⟩ =
      (q, ⟨(p : ℂ), mem_closedBall_zero_iff.2 (Circle.norm_coe p).le⟩) := by
    refine (cliffordLowerHomeomorph.toEquiv.eq_symm_apply).1
      (Subtype.ext (Subtype.ext (PiLp.ext fun i => ?_)))
    have h1 : √(‖(p : ℂ)‖ ^ 2 + 1) = √2 := by
      rw [Circle.norm_coe]
      norm_num
    fin_cases i <;> simp [cliffordLowerHomeomorph, cliffordTorusMap, h1]
  rw [e]
  exact ⟨rfl, rfl⟩

/-- The homeomorphism of the first solid torus carries the great circle `z₁ = 0` to the core. -/
theorem lowerHomeomorph_core (x : cliffordLower) :
    ((cliffordLowerHomeomorph x).2 : ℂ) = 0 ↔ x.1.1 0 = 0 ∧ x.1.1 1 = 0 := by
  have h := (cliffordLowerHomeomorph x).1.coe_ne_zero
  change (x.1.1 2 + x.1.1 3 * Complex.I : ℂ) / ‖(x.1.1 2 + x.1.1 3 * Complex.I : ℂ)‖ ≠ 0 at h
  change (x.1.1 0 + x.1.1 1 * Complex.I : ℂ) / ‖(x.1.1 2 + x.1.1 3 * Complex.I : ℂ)‖ = 0 ↔ _
  rw [div_eq_zero_iff, or_iff_left (div_ne_zero_iff.1 h).2, Complex.ext_iff]
  simp

/-- The Clifford torus is the frontier of the first solid torus. -/
theorem frontier_lower : frontier cliffordLower = cliffordTorus := by
  have hc : Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      x.1 0 ^ 2 + x.1 1 ^ 2 := by fun_prop
  have hcl : IsClosed cliffordLower := isClosed_le hc continuous_const
  rw [hcl.frontier_eq, ← lower_inter_upper]
  refine Set.ext fun x => and_congr_right fun hx => ⟨fun h => ?_, fun h h' => ?_⟩
  · by_contra h1
    refine h (interior_maximal (t := {y | y.1 0 ^ 2 + y.1 1 ^ 2 < 1 / 2}) (fun y hy => ?_)
      (isOpen_lt hc continuous_const) ?_)
    · exact le_of_lt (show y.1 0 ^ 2 + y.1 1 ^ 2 < 1 / 2 from hy)
    have h2 := sum_sq x
    change ¬ x.1 2 ^ 2 + x.1 3 ^ 2 ≤ 1 / 2 at h1
    change x.1 0 ^ 2 + x.1 1 ^ 2 < 1 / 2
    linarith
  · obtain ⟨h1, h2⟩ : x ∈ cliffordTorus := lower_inter_upper ▸ Set.mem_inter hx h
    have hs (t : ℝ) : (√2 / √((1 + t) ^ 2 + 1)) ^ 2 = 2 / ((1 + t) ^ 2 + 1) := by
      rw [div_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt (by positivity)]
    have hn (t : ℝ) : (√2 / √((1 + t) ^ 2 + 1)) •
        (!₂[(1 + t) * x.1 0, (1 + t) * x.1 1, x.1 2, x.1 3] : EuclideanSpace ℝ (Fin 4)) ∈
        sphere 0 1 := by
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_four]
      simp only [PiLp.smul_apply, smul_eq_mul, norm_mul, mul_pow, Real.norm_eq_abs, sq_abs, hs]
      simp only [Matrix.cons_val, mul_pow]
      have h3 : (2 / ((1 + t) ^ 2 + 1) : ℝ) * ((1 + t) ^ 2 + 1) = 2 :=
        div_mul_cancel₀ _ (by positivity)
      linear_combination 2 / ((1 + t) ^ 2 + 1) * ((1 + t) ^ 2 * h1 + h2) + h3 / 2
    let γ : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun t => ⟨_, hn t⟩
    have hγ : Continuous γ := by
      have h3 : Continuous fun t : ℝ => √2 / √((1 + t) ^ 2 + 1) :=
        continuous_const.div (by fun_prop) fun t => by positivity
      exact (h3.smul (by fun_prop)).subtype_mk _
    have h0 : γ 0 = x := by
      refine Subtype.ext (PiLp.ext fun i => ?_)
      have h3 : √2 / √(1 + 1) = 1 := by norm_num
      fin_cases i <;> simp [γ, h3]
    have h4 : γ ⁻¹' interior cliffordLower ∈ nhds 0 :=
      (isOpen_interior.preimage hγ).mem_nhds (by rwa [Set.mem_preimage, h0])
    obtain ⟨t, ht, ht'⟩ := (mem_closure_iff_nhds.1
      (show (0 : ℝ) ∈ closure (Set.Ioi 0) by simp) _ h4)
    have h5 : γ t ∈ cliffordLower := interior_subset ht
    change ((√2 / √((1 + t) ^ 2 + 1)) * ((1 + t) * x.1 0)) ^ 2 +
      ((√2 / √((1 + t) ^ 2 + 1)) * ((1 + t) * x.1 1)) ^ 2 ≤ 1 / 2 at h5
    simp only [mul_pow, hs] at h5
    rw [← mul_add, ← mul_add, h1, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h5
    nlinarith [Set.mem_Ioi.1 ht']

/-- The Clifford torus is the one on which torus knots are drawn. -/
theorem torus_eq_knot_cliffordTorus : cliffordTorus = Knot.cliffordTorus := by
  ext x
  have h := sum_sq x
  constructor
  · rintro ⟨h1, h2⟩
    exact h1.trans h2.symm
  · intro h1
    change x.1 0 ^ 2 + x.1 1 ^ 2 = x.1 2 ^ 2 + x.1 3 ^ 2 at h1
    exact ⟨by linarith, by linarith⟩

/-- The parametrisation is the one by which torus curves are drawn. -/
theorem torusMap_eq_cliffordMap (u v : Circle) :
    cliffordTorusMap (u, v) = Knot.cliffordMap u v := by
  refine Subtype.ext (PiLp.ext fun i => ?_)
  fin_cases i <;> simp [cliffordTorusMap, Knot.cliffordMap_apply, Knot.cliffordRadius]

/-- The torus knots run along the torus: the `k`-th component of `T(p, q)` winds `q / gcd(p, q)`
times around the first circle and `p / gcd(p, q)` times around the second. -/
theorem torusCurve_eq (p q : ℤ) (k : ℕ) (t : ℝ) : Knot.torusCurve p q k t =
    (cliffordTorusMap
      (Circle.exp (((q / (Int.gcd p q : ℤ) : ℤ) : ℝ) * t +
        2 * Real.pi * k * p / ((p : ℝ) ^ 2 + (q : ℝ) ^ 2)),
      Circle.exp (((p / (Int.gcd p q : ℤ) : ℤ) : ℝ) * t -
        2 * Real.pi * k * q / ((p : ℝ) ^ 2 + (q : ℝ) ^ 2))) : EuclideanSpace ℝ (Fin 4)) := by
  simp only [coe_torusMap, Knot.torusCurve, Knot.torusPoint, Circle.coe_exp,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, one_div, ← div_eq_inv_mul]

/-- The first solid torus is the complement of the first open solid torus of the splitting along the
Clifford torus. -/
theorem compl_lower_of_isCliffordSplitting {s : WRT.HeegaardSplitting Surface.torusOrientation 1}
    (h : Export.IsCliffordSplitting s) :
    (s.lower : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ = cliffordLower := by
  ext x
  rw [mem_lower_iff, Set.mem_compl_iff, SetLike.mem_coe, h.mem_lower_iff, not_lt]

end Published3.CliffordTorusSanity
