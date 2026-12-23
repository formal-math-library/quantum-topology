import Canon.Topology.ThreeManifold.IdealTriangulation
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open Set Topology Metric
open scoped Manifold

noncomputable section

namespace QT.Witnesses.Topology.ThreeManifold.IdealTriangulation

/-- The face pairing of the doubled tetrahedron: face `j` of tetrahedron `t` is glued to face `j`
of the other tetrahedron by the identity of the vertex labels. -/
def doubleGluing : TetrahedralGluing (Fin 2) where
  partner f := (f.1.rev, f.2)
  vertexMap _ := 1
  partner_partner f := by simp
  partner_ne f := by
    obtain ⟨t, j⟩ := f
    intro h
    have := congrArg Prod.fst h
    fin_cases t <;> simp at this
  vertexMap_self _ := rfl
  vertexMap_partner _ := by simp

/-- The smallest barycentric coordinate. -/
def minCoord (x : Fin 4 → ℝ) : ℝ := min (min (x 0) (x 1)) (min (x 2) (x 3))

lemma minCoord_le (x : Fin 4 → ℝ) (i : Fin 4) : minCoord x ≤ x i := by
  fin_cases i <;> simp [minCoord]

lemma minCoord_affine (x : Fin 4 → ℝ) (a l : ℝ) (hl : 0 < l) :
    minCoord (fun i => a + l * x i) = a + l * minCoord x := by
  have hm : Monotone fun s : ℝ => a + l * s := fun s s' h => by
    simp only; nlinarith
  simp only [minCoord, hm.map_min]

lemma minCoord_nonneg {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4)) : 0 ≤ minCoord x := by
  simp only [minCoord, le_min_iff]; exact ⟨⟨hx.1 0, hx.1 1⟩, hx.1 2, hx.1 3⟩

lemma minCoord_eq_zero {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4)) (a : Fin 4)
    (ha : x a = 0) : minCoord x = 0 :=
  le_antisymm (ha ▸ minCoord_le x a) (minCoord_nonneg hx)

lemma exists_eq_minCoord (x : Fin 4 → ℝ) : ∃ a, x a = minCoord x := by
  unfold minCoord
  rcases min_choice (x 0) (x 1) with h | h <;> rcases min_choice (x 2) (x 3) with h' | h' <;>
    rcases min_choice (min (x 0) (x 1)) (min (x 2) (x 3)) with h'' | h'' <;>
    rw [h''] <;> simp only [h, h'] <;> exact ⟨_, rfl⟩

/-- The sign of the hemisphere of a tetrahedron. -/
def sgn (t : Fin 2) : ℝ := if t = 0 then 1 else -1

/-- The unnormalised image in `ℝ⁴` of a point of a tetrahedron. -/
def lift (t : Fin 2) (x : Fin 4 → ℝ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![x 0 - 1 / 4, x 1 - 1 / 4, x 2 - 1 / 4, sgn t * minCoord x]

lemma sum_four {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4)) : x 0 + x 1 + x 2 + x 3 = 1 := by
  have := hx.2; rwa [Fin.sum_univ_four] at this

lemma lift_ne_zero (t : Fin 2) {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4)) :
    lift t x ≠ 0 := by
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 1) h
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 2) h
  have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) h
  simp [lift] at h0 h1 h2 h3
  have hs := sum_four hx
  have hx3 : x 3 = 1 / 4 := by linarith
  have hm : minCoord x = 1 / 4 := by
    simp [minCoord, sub_eq_zero.1 h0, sub_eq_zero.1 h1, sub_eq_zero.1 h2, hx3]
  rcases h3 with h3 | h3
  · fin_cases t <;> simp [sgn] at h3
  · rw [hm] at h3; norm_num at h3

lemma continuous_lift (t : Fin 2) : Continuous (lift t) := by
  have hm : Continuous minCoord := by unfold minCoord; fun_prop
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

/-- The point of `S³` of a point of a tetrahedron. -/
def toSphere (p : Σ _ : Fin 2, stdSimplex ℝ (Fin 4)) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨‖lift p.1 p.2.1‖⁻¹ • lift p.1 p.2.1, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (lift_ne_zero p.1 p.2.2))]⟩

lemma continuous_toSphere : Continuous toSphere := by
  refine continuous_sigma fun t => Continuous.subtype_mk ?_ _
  have hl : Continuous fun x : stdSimplex ℝ (Fin 4) => lift t x.1 :=
    (continuous_lift t).comp continuous_subtype_val
  exact (hl.norm.inv₀ fun x => norm_ne_zero_iff.2 (lift_ne_zero t x.2)).smul hl

lemma toSphere_glued (x y : Σ _ : Fin 2, stdSimplex ℝ (Fin 4)) (h : doubleGluing.Glued x y) :
    toSphere x = toSphere y := by
  obtain ⟨t, x, hx⟩ := x
  obtain ⟨t', y, hy⟩ := y
  obtain ⟨a, ha, ht, hc⟩ := h
  simp only [doubleGluing, Equiv.Perm.coe_one, id] at ht hc
  have hxy : y = x := funext hc
  subst hxy
  have hm := minCoord_eq_zero hx a ha
  simp [toSphere, lift, hm]

/-- The map from the complex `K` of the doubled tetrahedron onto `S³`. -/
def kToSphere : doubleGluing.space → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  Quot.lift toSphere toSphere_glued

lemma continuous_kToSphere : Continuous kToSphere :=
  continuous_quot_lift _ continuous_toSphere

lemma kToSphere_injective : Function.Injective kToSphere := by
  rintro ⟨⟨t, x, hx⟩⟩ ⟨⟨t', y, hy⟩⟩ h
  change toSphere ⟨t, x, hx⟩ = toSphere ⟨t', y, hy⟩ at h
  have h' := congrArg Subtype.val h
  simp only [toSphere] at h'
  have hX := norm_ne_zero_iff.2 (lift_ne_zero t hx)
  have hY := norm_ne_zero_iff.2 (lift_ne_zero t' hy)
  set l := ‖lift t x‖ / ‖lift t' y‖ with hl_def
  have hl : 0 < l := div_pos (norm_pos_iff.2 (lift_ne_zero t hx))
    (norm_pos_iff.2 (lift_ne_zero t' hy))
  have hG : lift t x = l • lift t' y :=
    calc lift t x = ‖lift t x‖ • (‖lift t x‖⁻¹ • lift t x) := by
          rw [smul_smul, mul_inv_cancel₀ hX, one_smul]
      _ = l • lift t' y := by rw [h', smul_smul, hl_def, div_eq_mul_inv]
  have c0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) hG
  have c1 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 1) hG
  have c2 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 2) hG
  have c3 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) hG
  simp [lift] at c0 c1 c2 c3
  have sx := sum_four hx
  have sy := sum_four hy
  have hxy : x = fun i => (1 - l) / 4 + l * y i := by
    funext i; fin_cases i
    · simp; linear_combination c0
    · simp; linear_combination c1
    · simp; linear_combination c2
    · simp; linear_combination sx - c0 - c1 - c2 - l * sy
  have hmx : minCoord x = (1 - l) / 4 + l * minCoord y := by
    rw [hxy]; exact minCoord_affine y _ l hl
  have mx := minCoord_nonneg hx
  have my := minCoord_nonneg hy
  have hl1 : l = 1 ∧ minCoord x = l * minCoord y ∨ l = 1 ∧ minCoord x = 0 := by
    fin_cases t <;> fin_cases t' <;> simp [sgn] at c3
    · left; constructor <;> nlinarith
    · right; constructor <;> nlinarith
    · right; constructor <;> nlinarith
    · left; constructor <;> nlinarith
  have hl1' : l = 1 := by rcases hl1 with h | h <;> exact h.1
  have hxy' : x = y := by rw [hxy, hl1']; funext i; simp
  subst hxy'
  by_cases htt : t = t'
  · subst htt; rfl
  · apply Quot.sound
    obtain ⟨a, ha⟩ := exists_eq_minCoord x
    have hm0 : minCoord x = 0 := by
      fin_cases t <;> fin_cases t' <;> simp [sgn] at c3 htt <;> nlinarith
    refine ⟨a, ha.trans hm0, ?_, fun c => rfl⟩
    simp only [doubleGluing]
    fin_cases t <;> fin_cases t' <;> simp at htt ⊢

lemma kToSphere_surjective : Function.Surjective kToSphere := by
  rintro ⟨p, hp⟩
  rw [mem_sphere_zero_iff_norm] at hp
  have hp2 : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 = 1 := by
    have := EuclideanSpace.real_norm_sq_eq p
    rw [hp, Fin.sum_univ_four] at this
    simpa [sq_abs] using this.symm
  set u : Fin 4 → ℝ := ![p 0, p 1, p 2, -(p 0 + p 1 + p 2)] with hu
  set s := p 3
  set m := -minCoord u
  have hmu : ∀ i, minCoord u ≤ u i := minCoord_le u
  have u0 : u 0 = p 0 := by simp [hu]
  have u1 : u 1 = p 1 := by simp [hu]
  have u2 : u 2 = p 2 := by simp [hu]
  have u3 : u 3 = -(p 0 + p 1 + p 2) := by simp [hu]
  have v0 := hmu 0
  have v1 := hmu 1
  have v2 := hmu 2
  have v3 := hmu 3
  rw [u0] at v0; rw [u1] at v1; rw [u2] at v2; rw [u3] at v3
  have hm0 : 0 ≤ m := by simp only [m]; linarith
  have hD : 0 < m + |s| := by
    rcases (add_nonneg hm0 (abs_nonneg s)).lt_or_eq with h | h
    · exact h
    exfalso
    have hs : s = 0 := abs_eq_zero.1 (by linarith [abs_nonneg s])
    have hm : minCoord u = 0 := by simp only [m, hs, abs_zero] at h; linarith
    rw [hm] at v0 v1 v2 v3
    have e0 : p 0 = 0 := by linarith
    have e1 : p 1 = 0 := by linarith
    have e2 : p 2 = 0 := by linarith
    rw [e0, e1, e2, hs] at hp2; norm_num at hp2
  set l := 1 / (4 * (m + |s|)) with hl_def
  have hl : 0 < l := by positivity
  have hlD : l * (m + |s|) = 1 / 4 := by rw [hl_def]; field_simp
  set x : Fin 4 → ℝ := fun i => 1 / 4 + l * u i with hx_def
  have hmx : minCoord x = l * |s| := by
    rw [hx_def, minCoord_affine u _ l hl]; simp only [m] at hlD; linarith
  have hxs : x ∈ stdSimplex ℝ (Fin 4) := by
    refine ⟨fun i => ?_, ?_⟩
    · have := minCoord_le x i; nlinarith [abs_nonneg s]
    · simp [hx_def, hu, Fin.sum_univ_four]; ring
  set t : Fin 2 := if 0 ≤ s then 0 else 1 with ht
  have hG : lift t x = l • p := by
    ext i
    fin_cases i
    · simp [lift, hx_def, hu]
    · simp [lift, hx_def, hu]
    · simp [lift, hx_def, hu]
    · simp only [lift, hmx]
      by_cases h0 : 0 ≤ s
      · simp [ht, h0, sgn, abs_of_nonneg h0, s]
      · simp [ht, h0, sgn, abs_of_neg (not_le.1 h0), s]
  refine ⟨Quot.mk _ ⟨t, x, hxs⟩, Subtype.ext ?_⟩
  change ‖lift t x‖⁻¹ • lift t x = p
  rw [hG, norm_smul, hp, Real.norm_of_nonneg hl.le, mul_one, smul_smul,
    inv_mul_cancel₀ hl.ne', one_smul]

instance : CompactSpace (stdSimplex ℝ (Fin 4)) :=
  isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin 4))

/-- The complex `K` of the doubled tetrahedron is homeomorphic to `S³`. -/
def kHomeoSphere : doubleGluing.space ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective kToSphere ⟨kToSphere_injective, kToSphere_surjective⟩)
    continuous_kToSphere

/-- The open embedding `(y₀, y₁, y₂) ↦ (exp y₀, y₁, y₂)` of `ℝ³` onto the interior of the
half-space, as a chart. -/
def halfSpaceChart : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanHalfSpace 3) where
  toFun y := ⟨WithLp.toLp 2 ![Real.exp (y 0), y 1, y 2], by simp [Real.exp_nonneg]⟩
  invFun q := WithLp.toLp 2 ![Real.log (q.1 0), q.1 1, q.1 2]
  source := univ
  target := {q | 0 < q.1 0}
  map_source' y _ := by simp [Real.exp_pos]
  map_target' _ _ := mem_univ _
  left_inv' y _ := by ext i; fin_cases i <;> simp
  right_inv' q hq := by
    apply Subtype.ext; ext i; fin_cases i <;> simp [Real.exp_log hq]
  open_source := isOpen_univ
  open_target := isOpen_lt continuous_const
    ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val)
  continuousOn_toFun := by
    refine Continuous.continuousOn (Continuous.subtype_mk ?_ _)
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  continuousOn_invFun := by
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
    have hc : Continuous fun q : EuclideanHalfSpace 3 => q.1 := continuous_subtype_val
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      exact ContinuousOn.log ((PiLp.continuous_apply 2 _ 0).comp hc).continuousOn
        fun q hq => (ne_of_gt hq)
    · simp; exact ((PiLp.continuous_apply 2 _ 1).comp hc).continuousOn
    · simp; exact ((PiLp.continuous_apply 2 _ 2).comp hc).continuousOn

instance : ChartedSpace (EuclideanHalfSpace 3) (EuclideanSpace ℝ (Fin 3)) :=
  halfSpaceChart.singletonChartedSpace rfl

instance : ChartedSpace (EuclideanHalfSpace 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  ChartedSpace.comp _ (EuclideanSpace ℝ (Fin 3)) _

/-- `S³` minus the images of the four ideal vertices of the doubled tetrahedron. -/
def puncturedSphere : TopologicalSpace.Opens (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  ⟨(kHomeoSphere '' doubleGluing.idealVertices)ᶜ,
    (((Set.finite_range fun p : Fin 2 × Fin 4 => doubleGluing.vertex p.1 p.2).image
      kHomeoSphere).isClosed).isOpen_compl⟩

/-- The ideal triangulation of `S³` minus four points by two tetrahedra glued along all four
faces by the identity (the double of a tetrahedron, `K ≅ S³`): a genuine ideal triangulation in
Thurston's sense, with `n = 2`, four ideal vertices and a nonempty, non-compact manifold `M`. -/
def doubledTetrahedron : IdealTetrahedralDecomposition puncturedSphere where
  n := 2
  gluing := doubleGluing
  homeo := (kHomeoSphere.image _).trans
    (Homeomorph.setCongr (image_compl_eq kHomeoSphere.bijective))

end QT.Witnesses.Topology.ThreeManifold.IdealTriangulation

