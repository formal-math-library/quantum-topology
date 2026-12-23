import Canon.AlgebraicTopology.InstantonFloer.Functor
import Canon.Knot.Seifert
import Canon.Lemmas.Kontsevich.MorseLinks
import Canon.Lemmas.Links3.Manifold.ChartTransition
import Canon.Lemmas.Manifold.AdaptedChart
import Canon.Published2.Submanifold.SliceChart
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Tests for slice charts

Coordinate planes, graphs of smooth functions and the sphere have slice charts, a half-line has none
around its end and the graph of the absolute value none around its corner. The number of coordinates
that vanish is determined by the subset. The closed subsets with slice charts around their points
are the smooth submanifolds. The angle around the axis of a round circle gives an angle chart of
this knot.
-/

namespace Published2.SliceChartSanity

open Set Filter Published2.Submanifold
open scoped Manifold ContDiff Topology

noncomputable section

/-! ### Slice charts -/

/-- The closed subsets with slice charts of dimension `k` around their points are the smoothly and
properly embedded submanifolds of codimension `n - k`. -/
theorem isSmoothSubmanifold_iff {n k : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] {S : Set M} (hk : k ≤ n) :
    InstantonFloer.IsSmoothSubmanifold (𝓡 n) S (n - k) ↔
      IsClosed S ∧ ∀ x ∈ S, ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)),
        x ∈ e.source ∧ IsSliceChart e S {i | k ≤ i} := by
  have h (i : Fin n) : n ≤ i + (n - k) ↔ k ≤ i := by omega
  simp only [InstantonFloer.IsSmoothSubmanifold, h]
  exact and_congr_right fun _ => forall₂_congr fun x _ =>
    ⟨fun ⟨e, he, hx, h⟩ => ⟨e, hx, he, h⟩, fun ⟨e, hx, he, h⟩ => ⟨e, he, hx, h⟩⟩

/-- The identity of Euclidean space is a slice chart for each coordinate plane. -/
theorem isSliceChart_refl {n : ℕ} (A : Set (Fin n)) :
    IsSliceChart (OpenPartialHomeomorph.refl _)
      {v : EuclideanSpace ℝ (Fin n) | ∀ i ∈ A, v i = 0} A :=
  ⟨(contDiffGroupoid ∞ (𝓡 n)).id_mem_maximalAtlas, fun _ _ => Iff.rfl⟩

/-- A chart of Euclidean space is smooth with smooth inverse. -/
theorem mem_maximalAtlas_iff {n : ℕ}
    {e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))} :
    e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n)) ↔
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  simp only [IsManifold.mem_maximalAtlas_iff_contMDiffOn, contMDiffOn_iff_contDiffOn]

/-- The shear `(x, y) ↦ (x, y - f x)` of the plane. -/
def shear {f : ℝ → ℝ} (hf : Continuous f) :
    EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) where
  toFun v := !₂[v 0, v 1 - f (v 0)]
  invFun v := !₂[v 0, v 1 + f (v 0)]
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp
  continuous_toFun := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop)
  continuous_invFun := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop)

/-- The graph of a smooth function of one variable is a curve in the plane: subtracting the function
from the second coordinate is a slice chart. -/
theorem isSliceChart_graph {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    IsSliceChart (shear hf.continuous).toOpenPartialHomeomorph
      {v : EuclideanSpace ℝ (Fin 2) | v 1 = f (v 0)} {1} := by
  have h₀ : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) => v 0 :=
    contDiff_euclidean.1 contDiff_id 0
  have h₁ : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) => v 1 :=
    contDiff_euclidean.1 contDiff_id 1
  refine ⟨mem_maximalAtlas_iff.2 ⟨ContDiff.contDiffOn (contDiff_euclidean.2 fun i => ?_),
    ContDiff.contDiffOn (contDiff_euclidean.2 fun i => ?_)⟩, fun v _ => ?_⟩
  · fin_cases i
    exacts [h₀, h₁.sub (hf.comp h₀)]
  · fin_cases i
    exacts [h₀, h₁.add (hf.comp h₀)]
  · simp [shear, sub_eq_zero]

/-- Through a point of a subset in the domain of a slice chart with a free coordinate runs a curve
in the subset with a velocity different from zero. -/
theorem exists_hasDerivAt_of_isSliceChart {n : ℕ} {A : Set (Fin n)} {j : Fin n} (hj : j ∉ A)
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))}
    (he : IsSliceChart e S A) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S) (hx' : x ∈ e.source) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin n), ∃ w ≠ 0, γ 0 = x ∧ HasDerivAt γ w 0 ∧
      ∀ᶠ t in 𝓝 0, γ t ∈ S := by
  obtain ⟨h₁, h₂⟩ := mem_maximalAtlas_iff.1 he.mem_maximalAtlas
  set u : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j 1
  have hline : HasDerivAt (fun t : ℝ => e x + t • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add (e x)
  have hsymm : DifferentiableAt ℝ e.symm (e x + (0 : ℝ) • u) := by
    rw [zero_smul, add_zero]
    exact (h₂.contDiffAt (e.open_target.mem_nhds (e.map_source hx'))).differentiableAt (by simp)
  have hγ := hsymm.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
  have hmem : ∀ᶠ t : ℝ in 𝓝 0, e x + t • u ∈ e.target :=
    hline.continuousAt.eventually (by simpa using e.open_target.mem_nhds (e.map_source hx'))
  refine ⟨_, _, fun hw => ?_, by simp [e.left_inv hx'], hγ, hmem.mono fun t ht =>
    (he.mem_iff _ (e.map_target ht)).2 fun i hi => ?_⟩
  · have he' : DifferentiableAt ℝ e (e.symm (e x + (0 : ℝ) • u)) := by
      rw [zero_smul, add_zero, e.left_inv hx']
      exact (h₁.contDiffAt (e.open_source.mem_nhds hx')).differentiableAt (by simp)
    have := (he'.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ).unique
      (hline.congr_of_eventuallyEq (hmem.mono fun t ht => e.right_inv ht))
    rw [hw, map_zero] at this
    simpa [u] using congrFun (congrArg WithLp.ofLp this) j
  · have : i ≠ j := fun h => hj (h ▸ hi)
    simp [e.right_inv ht, (he.mem_iff x hx').1 hx i hi, u, this]

theorem hasDerivAt_apply {n : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin n)} {w : EuclideanSpace ℝ (Fin n)}
    (h : HasDerivAt γ w 0) (i : Fin n) : HasDerivAt (fun t => γ t i) (w i) 0 :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h

/-- A closed half-line in the plane has no slice chart around its end. -/
theorem notMem_source_ray
    {e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))}
    (he : IsSliceChart e {v | v 1 = 0 ∧ 0 ≤ v 0} {1}) : 0 ∉ e.source := fun h0 => by
  obtain ⟨γ, w, hw, hγ0, hγ, hS⟩ :=
    exists_hasDerivAt_of_isSliceChart (j := 0) (by simp) he ⟨rfl, le_rfl⟩ h0
  refine hw (PiLp.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
  · exact IsLocalMin.hasDerivAt_eq_zero (hS.mono fun t ht => by simpa [hγ0] using ht.2)
      (hasDerivAt_apply hγ 0)
  · exact (hasDerivAt_apply hγ 1).unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      (hS.mono fun t ht => ht.1))

/-- The graph of the absolute value has no slice chart around its corner. -/
theorem notMem_source_abs
    {e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))}
    (he : IsSliceChart e {v | v 1 = |v 0|} {1}) : 0 ∉ e.source := fun h0 => by
  obtain ⟨γ, w, hw, hγ0, hγ, hS⟩ :=
    exists_hasDerivAt_of_isSliceChart (j := 0) (by simp) he (by simp) h0
  have h₁ : w 1 = 0 := IsLocalMin.hasDerivAt_eq_zero
    (hS.mono fun t ht => by simpa [hγ0] using (abs_nonneg _).trans_eq ht.symm)
    (hasDerivAt_apply hγ 1)
  have h₂ : w 1 - w 0 = 0 := IsLocalMin.hasDerivAt_eq_zero
    (hS.mono fun t ht => by simpa [hγ0] using (le_abs_self _).trans_eq ht.symm)
    ((hasDerivAt_apply hγ 1).sub (hasDerivAt_apply hγ 0))
  exact hw (PiLp.ext (Fin.forall_fin_two.2 ⟨by simpa [h₁] using h₂, h₁⟩))

/-! ### The dimension, surfaces and level sets -/

section

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {S : Set M} {A A' : Set (Fin n)}
  {e e' : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}

/-- A slice chart carries the part of `S` in its domain onto the part of the coordinate plane in its
range. -/
theorem isSliceChart_iff_image_eq : IsSliceChart e S A ↔ e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M ∧
    e '' (e.source ∩ S) = e.target ∩ {y | ∀ i ∈ A, y i = 0} :=
  ⟨fun h => ⟨h.1, OpenPartialHomeomorph.IsImage.image_eq fun x hx => (h.2 x hx).symm⟩,
    fun h => ⟨h.1, fun _ hx => (OpenPartialHomeomorph.IsImage.of_image_eq h.2 hx).symm⟩⟩

/-- The change between two slice charts carries the vectors tangent to `S` to vectors tangent to
`S`. -/
theorem tangent_of_tangent (h : IsSliceChart e S A) (h' : IsSliceChart e' S A') {p : M}
    (hp : p ∈ e.source) (hp' : p ∈ e'.source) (hpS : p ∈ S)
    {D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hD : HasFDerivAt (e' ∘ e.symm) D (e p)) {v : EuclideanSpace ℝ (Fin n)}
    (hv : ∀ i ∈ A, v i = 0) (i : Fin n) (hi : i ∈ A') : D v i = 0 := by
  have h1 : HasDerivAt (fun s : ℝ => e p + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (e p)
  have h2 : HasFDerivAt (e' ∘ e.symm) D (e p + (0 : ℝ) • v) := by simpa using hD
  have h3 := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
    0 (h2.comp_hasDerivAt 0 h1)
  refine h3.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
  have h4 : ∀ᶠ s : ℝ in 𝓝 0, e p + s • v ∈ e.target ∩ e.symm ⁻¹' e'.source := by
    refine h1.continuousAt.preimage_mem_nhds ?_
    simp only [zero_smul, add_zero]
    exact (e.isOpen_inter_preimage_symm e'.open_source).mem_nhds
      ⟨e.map_source hp, by rwa [mem_preimage, e.left_inv hp]⟩
  filter_upwards [h4] with s hs
  refine (h'.2 _ hs.2).1 ((h.2 _ (e.map_target hs.1)).2 fun j hj => ?_) i hi
  rw [e.right_inv hs.1]
  simp [(h.2 p hp).1 hpS j hj, hv j hj]

/-- The number of coordinates that vanish, the codimension of `S`, is determined by the subset
around each of its points. -/
theorem ncard_le_of_isSliceChart (h : IsSliceChart e S A) (h' : IsSliceChart e' S A') {p : M}
    (hp : p ∈ e.source) (hp' : p ∈ e'.source) (hpS : p ∈ S) : A'.ncard ≤ A.ncard := by
  classical
  obtain ⟨D, hD⟩ := Published3.exists_hasFDerivAt_transition h.1 h'.1 hp hp'
  -- the vectors tangent to `S`, by their free coordinates, and the free coordinates of their images
  let g : ((Aᶜ : Set (Fin n)) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap ∘ₗ LinearMap.pi fun i : Fin n =>
      if hi : i ∈ Aᶜ then LinearMap.proj ⟨i, hi⟩ else 0
  have hg : ∀ (u : (Aᶜ : Set (Fin n)) → ℝ) (i : Fin n),
      g u i = if hi : i ∈ Aᶜ then u ⟨i, hi⟩ else 0 := by
    intro u i
    change (if hi : i ∈ Aᶜ then LinearMap.proj ⟨i, hi⟩ else 0 : _ →ₗ[ℝ] ℝ) u = _
    split <;> rfl
  let f : ((Aᶜ : Set (Fin n)) → ℝ) →ₗ[ℝ] ((A'ᶜ : Set (Fin n)) → ℝ) :=
    (LinearMap.pi fun j => (EuclideanSpace.proj (j : Fin n) :
      EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).toLinearMap) ∘ₗ D.toLinearEquiv.toLinearMap ∘ₗ g
  have hf : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).2 fun u hu => ?_
    have h1 : D (g u) = 0 := by
      ext i
      by_cases hi : i ∈ A'
      · exact tangent_of_tangent h h' hp hp' hpS hD
          (fun j hj => by rw [hg, dif_neg (by simpa)]) i hi
      · exact congrFun hu ⟨i, hi⟩
    have h2 : g u = 0 := (map_eq_zero_iff D D.injective).1 h1
    ext j
    have h3 := hg u j
    rw [h2, dif_pos j.2] at h3
    exact h3.symm
  have h1 := LinearMap.finrank_le_finrank_of_injective hf
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_eq_nat_card,
    Nat.card_coe_set_eq] at h1
  have h2 := ncard_add_ncard_compl A
  have h3 := ncard_add_ncard_compl A'
  omega

end

section ThreeManifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- A subset of a 3-manifold is a smooth surface near `p` exactly if it has a slice chart around
`p` in which one coordinate vanishes. -/
theorem isSurfaceAt_iff (F : Set M) (p : M) :
    Knot.IsSurfaceAt F p ↔ ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)),
      p ∈ e.source ∧ IsSliceChart e F {0} := by
  simp only [Knot.IsSurfaceAt, isSliceChart_iff_image_eq, and_left_comm, mem_singleton_iff,
    forall_eq]

/-- The set of zeros of a smooth function has a slice chart around each zero at which the
differential is not zero. -/
theorem exists_isSliceChart_levelSet {f : M → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f) {p : M}
    (hp : mfderiv (𝓡 3) 𝓘(ℝ) f p ≠ 0) :
    ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)), p ∈ e.source ∧
      IsSliceChart e {x | f x = 0} {0} ∧ ∀ x ∈ e.source, e x 0 = f x := by
  obtain ⟨e, he, hpe, -, h⟩ :=
    Manifold.exists_mem_maximalAtlas_of_mfderiv_ne_zero isOpen_univ (mem_univ p) hf.contMDiffOn hp
  refine ⟨e, hpe, ⟨he, fun x hx => ?_⟩, h⟩
  simp [h x hx]

end ThreeManifold

/-- The unit sphere is the set of zeros of a smooth function. -/
theorem sphere_eq : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 = {x | ‖x‖ ^ 2 - 1 = 0} := by
  ext x
  rw [mem_sphere_zero_iff_norm, mem_ofPred_eq, sub_eq_zero, pow_eq_one_iff_of_nonneg (norm_nonneg x)
    two_ne_zero]

/-- The differential of this function vanishes only at the centre. -/
theorem mfderiv_ne_zero {p : EuclideanSpace ℝ (Fin 3)} (hp : p ≠ 0) :
    mfderiv (𝓡 3) 𝓘(ℝ) (fun x : EuclideanSpace ℝ (Fin 3) => ‖x‖ ^ 2 - 1) p ≠ 0 := by
  rw [mfderiv_eq_fderiv]
  intro h
  have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => ‖x‖ ^ 2 - 1) (2 • innerSL ℝ p) p :=
    (hasStrictFDerivAt_norm_sq p).hasFDerivAt.sub_const 1
  have h2 : (2 • innerSL ℝ p) p = 0 :=
    congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L p) (h1.fderiv.symm.trans h)
  simp [hp] at h2

/-- The unit sphere has a slice chart around each of its points. -/
theorem exists_isSliceChart_sphere {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)),
      p ∈ e.source ∧ IsSliceChart e (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) {0} := by
  have hp0 : p ≠ 0 := fun h => by simp [h] at hp
  obtain ⟨e, he, h, -⟩ := exists_isSliceChart_levelSet
    (contMDiff_iff_contDiff.2 ((contDiff_norm_sq ℝ).sub contDiff_const)) (mfderiv_ne_zero hp0)
  exact ⟨e, he, sphere_eq ▸ h⟩

/-! ### Angle charts -/

/-- The point `x + i z` of the complex plane below the point `(x, y, z)` of space. -/
def below (v : EuclideanSpace ℝ (Fin 3)) : ℂ := v 0 + v 2 * Complex.I

theorem contDiff_below : ContDiff ℝ ∞ below :=
  (Complex.ofRealCLM.contDiff.comp (contDiff_euclidean.1 contDiff_id 0)).add
    ((Complex.ofRealCLM.contDiff.comp (contDiff_euclidean.1 contDiff_id 2)).mul contDiff_const)

/-- The logarithm of `x + i z` as a function of the point `(x, y, z)` is smooth off the half-plane
`x ≤ 0`, `z = 0`. -/
theorem contDiffOn_log_below :
    ContDiffOn ℝ ∞ (fun v => Complex.log (below v)) (below ⁻¹' Complex.slitPlane) :=
  fun _ hv => (((Complex.contDiffAt_log hv).restrict_scalars ℝ).comp _
    contDiff_below.contDiffAt).contDiffWithinAt

theorem contDiffOn_polar : ContDiffOn ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 3) =>
    !₂[(Complex.log (below v)).im, (Complex.log (below v)).re, v 1])
      (below ⁻¹' Complex.slitPlane) := by
  refine contDiffOn_euclidean.2 fun i => ?_
  fin_cases i
  · exact Complex.imCLM.contDiff.comp_contDiffOn contDiffOn_log_below
  · exact Complex.reCLM.contDiff.comp_contDiffOn contDiffOn_log_below
  · exact (contDiff_euclidean.1 contDiff_id 1).contDiffOn

theorem contDiff_polar_symm : ContDiff ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 3) =>
    !₂[Real.exp (w 1) * Real.cos (w 0), w 2, Real.exp (w 1) * Real.sin (w 0)]) := by
  refine contDiff_euclidean.2 fun i => ?_
  have h := contDiff_euclidean.1 (contDiff_id (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 3)) (n := ∞))
  fin_cases i
  · exact (h 1).exp.mul (h 0).cos
  · exact h 2
  · exact (h 1).exp.mul (h 0).sin

theorem below_polar_symm (w : EuclideanSpace ℝ (Fin 3)) :
    below !₂[Real.exp (w 1) * Real.cos (w 0), w 2, Real.exp (w 1) * Real.sin (w 0)] =
      Complex.exp (w 1 + w 0 * Complex.I) := by
  rw [Complex.exp_add_mul_I]
  simp [below]
  ring

/-- The chart of space whose first coordinate is the angle around the `y`-axis. -/
def polar : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) where
  toFun v := !₂[(Complex.log (below v)).im, (Complex.log (below v)).re, v 1]
  invFun w := !₂[Real.exp (w 1) * Real.cos (w 0), w 2, Real.exp (w 1) * Real.sin (w 0)]
  source := below ⁻¹' Complex.slitPlane
  target := {w | w 0 ∈ Ioo (-Real.pi) Real.pi}
  map_source' v hv := by
    change (Complex.log (below v)).im ∈ Ioo (-Real.pi) Real.pi
    rw [Complex.log_im]
    exact ⟨Complex.neg_pi_lt_arg _,
      lt_of_le_of_ne (Complex.arg_le_pi _) (Complex.mem_slitPlane_iff_arg.1 hv).1⟩
  map_target' w hw := by
    have h : Complex.log (Complex.exp (w 1 + w 0 * Complex.I)) = w 1 + w 0 * Complex.I :=
      Complex.log_exp (by simpa using hw.1) (by simpa using hw.2.le)
    rw [mem_preimage, below_polar_symm, Complex.mem_slitPlane_iff_arg, ← Complex.log_im, h]
    exact ⟨by simpa using hw.2.ne, Complex.exp_ne_zero _⟩
  left_inv' v hv := by
    have h := Complex.exp_log (Complex.slitPlane_ne_zero hv)
    have h₀ := congrArg Complex.re h
    have h₂ := congrArg Complex.im h
    rw [Complex.exp_re] at h₀
    rw [Complex.exp_im] at h₂
    ext i
    fin_cases i
    · simpa [below] using h₀
    · rfl
    · simpa [below] using h₂
  right_inv' w hw := by
    have h : Complex.log (Complex.exp (w 1 + w 0 * Complex.I)) = w 1 + w 0 * Complex.I :=
      Complex.log_exp (by simpa using hw.1) (by simpa using hw.2.le)
    ext i
    fin_cases i <;> simp [below_polar_symm, h]
  open_source := Complex.isOpen_slitPlane.preimage contDiff_below.continuous
  open_target := isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous
  continuousOn_toFun := contDiffOn_polar.continuousOn
  continuousOn_invFun := contDiff_polar_symm.continuous.continuousOn

theorem below_roundCurve (s : ℝ) :
    below (Kontsevich.roundCurve s) = Complex.exp (s * Complex.I) := by
  rw [Complex.exp_mul_I]
  simp [below, Kontsevich.roundCurve]

/-- For the round circle in a vertical plane the angle around its axis is the first coordinate of an
angle chart. -/
theorem isAngleChart_polar : IsAngleChart Kontsevich.roundUnknot 0 polar := by
  refine ⟨⟨mem_maximalAtlas_iff.2 ⟨contDiffOn_polar, contDiff_polar_symm.contDiffOn⟩,
    fun v hv => ?_⟩, ?_, fun s hs _ => ?_⟩
  · have hv' : ‖below v‖ ≠ 0 := norm_ne_zero_iff.2 (Complex.slitPlane_ne_zero hv)
    have h₁ : polar v 1 = Real.log ‖below v‖ := Complex.log_re _
    have h₂ : polar v 2 = v 1 := rfl
    have h₃ : Real.log ‖below v‖ = 0 ↔ ‖below v‖ = 1 :=
      ⟨Real.eq_one_of_pos_of_log_eq_zero ((norm_nonneg _).lt_of_ne' hv'),
        fun h => by rw [h, Real.log_one]⟩
    have h : (∀ i ∈ ({0}ᶜ : Set (Fin 3)), polar v i = 0) ↔ ‖below v‖ = 1 ∧ v 1 = 0 := by
      simp [Fin.forall_fin_succ, h₁, h₂, h₃]
    rw [h]
    constructor
    · intro hx
      obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hx
      change ‖below (Kontsevich.roundCurve s)‖ = 1 ∧ _
      exact ⟨by rw [below_roundCurve, Complex.norm_exp_ofReal_mul_I], rfl⟩
    · rintro ⟨h₄, h₅⟩
      refine mem_iUnion.2 ⟨0, (below v).arg, ?_⟩
      have h₆ := Complex.norm_mul_cos_arg (below v)
      have h₇ := Complex.norm_mul_sin_arg (below v)
      rw [h₄, one_mul] at h₆ h₇
      change Kontsevich.roundCurve _ = v
      ext i
      fin_cases i
      · simpa [below, Kontsevich.roundCurve] using h₆
      · exact h₅.symm
      · simpa [below, Kontsevich.roundCurve] using h₇
  · change below (Kontsevich.roundCurve 0) ∈ Complex.slitPlane
    simp [below_roundCurve]
  · change (Complex.log (below (Kontsevich.roundCurve (0 + s)))).im = s
    rw [zero_add, below_roundCurve, Complex.log_exp (by simpa using hs.1) (by simpa using hs.2.le)]
    simp

/-- The round circle has an angle chart around its point with the parameter `0`. -/
theorem exists_isAngleChart_roundUnknot : ∃ e, IsAngleChart Kontsevich.roundUnknot 0 e :=
  ⟨polar, isAngleChart_polar⟩

/-- An angle chart is centred at the point from which the angles are measured. -/
theorem apply_self {n : ℕ} [NeZero n] {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] {K : Knot.Link (𝓡 n) M 1}
    {t : ℝ} {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))} (h : IsAngleChart K t e) :
    e (K 0 t) = 0 := by
  ext i
  rcases eq_or_ne i 0 with rfl | hi
  · simpa using h.apply_zero 0 ⟨neg_lt_zero.2 Real.pi_pos, Real.pi_pos⟩
      (by simpa using h.mem_source)
  · exact (h.mem_iff _ h.mem_source).1 (mem_iUnion.2 ⟨0, t, rfl⟩) i hi

/-- An angle chart around one point is none around another point. -/
theorem not_isAngleChart_polar_one : ¬ IsAngleChart Kontsevich.roundUnknot 1 polar := fun h => by
  have h₁ := congrFun (congrArg WithLp.ofLp (apply_self h)) 0
  have h₂ := isAngleChart_polar.apply_zero 1
    ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩
  rw [zero_add] at h₂
  exact one_ne_zero ((h₂ h.mem_source).symm.trans h₁)

end

end Published2.SliceChartSanity
