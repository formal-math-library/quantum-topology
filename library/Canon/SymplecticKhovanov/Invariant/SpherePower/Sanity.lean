import Canon.Lemmas.Checks.SphereKink
import Canon.Lemmas.Checks.SpherePowerManifold
import Canon.SymplecticKhovanov.Invariant.SpherePower
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Canon.Lemmas.Links3.Analysis.MulAbs
import Mathlib.Analysis.Calculus.Deriv.Prod
import Canon.Lemmas.ComplementaryLemmas.SphereGraph

/-!
# Tests of products of two-spheres in a normed space

* `(S²)ⁿ` in `(ℝ³)ⁿ` is one, and so is `S²` in `ℝ³`; for no factor they are the points.
* The vanishing cycle `√t S²` of `a² + b² + c² = t` in `ℂ³` is a two-sphere, and products with it
  are products of spheres.
* A compact submanifold is one exactly when it is diffeomorphic to the manifold `(S²)ⁿ`.
* They are compact, so the whole space is none, and linear automorphisms keep them.
* The graph of `|x₀|` over `S²` is homeomorphic to `S²` but is none: it has a kink. Neither is the
  graph of `x₀ ^ k * |x₀|`, which is `k` times continuously differentiable.
-/

namespace SymplecticKhovanov.SpherePowerTest

open Set Metric
open scoped ContDiff

/-- Three-space. -/
abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Example. The product of `n` two-spheres is one. -/
theorem isSpherePower_product (n : ℕ) :
    IsSpherePower n (univ.pi fun _ : Fin n => sphere (0 : R3) 1) :=
  ⟨id, id, contDiff_id, contDiff_id, bijOn_id _, ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩

/-- Example. The two-sphere is the product of one two-sphere. -/
theorem isSpherePower_sphere : IsSpherePower 1 (sphere (0 : R3) 1) := by
  have h : InvOn (fun (x : R3) (_ : Fin 1) => x) (fun u => u 0)
      (univ.pi fun _ : Fin 1 => sphere (0 : R3) 1) (sphere (0 : R3) 1) :=
    ⟨fun u _ => funext fun i => congrArg u (Subsingleton.elim 0 i), fun _ _ => rfl⟩
  exact ⟨fun u => u 0, fun x _ => x, contDiff_apply ℝ R3 (0 : Fin 1),
    contDiff_pi.2 fun _ => contDiff_id,
    h.bijOn (fun u hu => hu 0 (mem_univ _)) (fun x hx _ _ => hx), h⟩

/-- Value. With no factor they are the points. -/
theorem isSpherePower_zero_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {L : Set E} :
    IsSpherePower 0 L ↔ ∃ p, L = {p} := by
  have hu : (univ.pi fun _ : Fin 0 => sphere (0 : R3) 1) = {fun i => i.elim0} :=
    eq_singleton_iff_unique_mem.2 ⟨fun i => i.elim0, fun x _ => funext fun i => i.elim0⟩
  constructor
  · rintro ⟨f, g, -, -, hb, -⟩
    exact ⟨f fun i => i.elim0, by rw [← hb.image_eq, hu, image_singleton]⟩
  · rintro ⟨p, rfl⟩
    refine ⟨fun _ => p, fun _ i => i.elim0, contDiff_const, contDiff_const, ?_,
      ⟨fun _ _ => funext fun i => i.elim0, fun x hx => (mem_singleton_iff.1 hx).symm⟩⟩
    rw [hu]
    exact bijOn_singleton.2 rfl

/-- Property. They are compact. -/
theorem isCompact_of_isSpherePower {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    {L : Set E} (h : IsSpherePower n L) : IsCompact L := by
  obtain ⟨f, g, hf, -, hb, -⟩ := h
  exact hb.image_eq ▸ (isCompact_univ_pi fun _ => isCompact_sphere _ _).image hf.continuous

/-- Value. The whole of three-space is no product of spheres. -/
theorem not_isSpherePower_univ (n : ℕ) : ¬ IsSpherePower n (univ : Set R3) := fun h =>
  noncompact_univ R3 (isCompact_of_isSpherePower h)

/-- Property. Linear automorphisms keep them. -/
theorem isSpherePower_image {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ} {L : Set E} (h : IsSpherePower n L)
    (e : E ≃L[ℝ] F) : IsSpherePower n (e '' L) := by
  obtain ⟨f, g, hf, hg, hb, hgf, hfg⟩ := h
  refine ⟨e ∘ f, g ∘ e.symm, e.contDiff.comp hf, hg.comp e.symm.contDiff,
    (e.injective.injOn.bijOn_image).comp hb, fun x hx => ?_, ?_⟩
  · simpa using hgf hx
  · rintro _ ⟨y, hy, rfl⟩
    simpa using congrArg e (hfg hy)

/-- Property. The product of a product of `m` spheres and one of `n` is one of `m + n`. -/
theorem isSpherePower_prod {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {m n : ℕ} {L : Set E} {M : Set F}
    (hL : IsSpherePower m L) (hM : IsSpherePower n M) : IsSpherePower (m + n) (L ×ˢ M) := by
  obtain ⟨f, g, hf, hg, hb, hgf, hfg⟩ := hL
  obtain ⟨f', g', hf', hg', hb', hgf', hfg'⟩ := hM
  have h : InvOn (fun q : E × F => Fin.append (g q.1) (g' q.2))
      (fun u => (f fun i => u (Fin.castAdd n i), f' fun j => u (Fin.natAdd m j)))
      (univ.pi fun _ => sphere (0 : R3) 1) (L ×ˢ M) := by
    refine ⟨fun u hu => ?_, fun q hq => ?_⟩
    · have h₁ := hgf (x := fun i => u (Fin.castAdd n i)) fun i _ => hu _ (mem_univ _)
      have h₂ := hgf' (x := fun j => u (Fin.natAdd m j)) fun j _ => hu _ (mem_univ _)
      simp only [h₁, h₂]
      exact Fin.append_castAdd_natAdd
    · simp only [Fin.append_left, Fin.append_right]
      exact Prod.ext (hfg hq.1) (hfg' hq.2)
  refine ⟨_, _, ?_, ?_, h.bijOn (fun u hu => ⟨hb.mapsTo fun i _ => hu _ (mem_univ _),
    hb'.mapsTo fun j _ => hu _ (mem_univ _)⟩) (fun q hq i _ => ?_), h⟩
  · exact (hf.comp (contDiff_pi.2 fun i => contDiff_apply ℝ R3 (Fin.castAdd n i))).prodMk
      (hf'.comp (contDiff_pi.2 fun j => contDiff_apply ℝ R3 (Fin.natAdd m j)))
  · refine contDiff_pi.2 fun i => ?_
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simpa only [Fin.append_left, Function.comp_apply] using
        contDiff_pi.1 (hg.comp contDiff_fst) i
    · simpa only [Fin.append_right, Function.comp_apply] using
        contDiff_pi.1 (hg'.comp contDiff_snd) j
  · have hg₁ : g q.1 ∈ univ.pi fun _ => sphere (0 : R3) 1 := by
      obtain ⟨u, hu, hq'⟩ := hb.surjOn hq.1
      rw [← hq', hgf hu]
      exact hu
    have hg₂ : g' q.2 ∈ univ.pi fun _ => sphere (0 : R3) 1 := by
      obtain ⟨u, hu, hq'⟩ := hb'.surjOn hq.2
      rw [← hq', hgf' hu]
      exact hu
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simpa only [Fin.append_left] using hg₁ i (mem_univ _)
    · simpa only [Fin.append_right] using hg₂ j (mem_univ _)

/-- The multiples by `s` of the real unit vectors of `ℂ³`: the vanishing cycle `√t S²` for
`t = s²`. -/
def vanishingCycle (s : ℂ) : Set (EuclideanSpace ℂ (Fin 3)) :=
  (fun x : R3 => WithLp.toLp 2 fun i => s * (x i : ℂ)) '' sphere (0 : R3) 1

/-- The vanishing cycle lies in the fibre `a² + b² + c² = t`. -/
theorem sum_sq_vanishingCycle {s : ℂ} {z : EuclideanSpace ℂ (Fin 3)} (hz : z ∈ vanishingCycle s) :
    ∑ i, z i ^ 2 = s ^ 2 := by
  obtain ⟨x, hx, rfl⟩ := hz
  have h : ∑ i, x i ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, mem_sphere_zero_iff_norm.1 hx, one_pow]
  simp only [mul_pow, ← Finset.mul_sum, ← Complex.ofReal_pow, ← Complex.ofReal_sum, h,
    Complex.ofReal_one, mul_one]

/-- Example. The vanishing cycle of the source is a two-sphere. -/
theorem isSpherePower_vanishingCycle {s : ℂ} (hs : s ≠ 0) : IsSpherePower 1 (vanishingCycle s) := by
  let f : (Fin 1 → R3) → EuclideanSpace ℂ (Fin 3) :=
    fun u => WithLp.toLp 2 fun i => s * (u 0 i : ℂ)
  let g : EuclideanSpace ℂ (Fin 3) → Fin 1 → R3 :=
    fun z _ => WithLp.toLp 2 fun i => (z i / s).re
  have hgf : ∀ u, g (f u) = u := fun u => funext fun j => by
    obtain rfl := Subsingleton.elim j 0
    ext i
    simp [f, g, hs]
  refine ⟨f, g, ?_, ?_, ⟨?_, fun u _ v _ h => by rw [← hgf u, h, hgf], ?_⟩,
    fun u _ => hgf u, ?_⟩
  · refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℂ).symm.contDiff.comp
      (contDiff_pi.2 fun i => contDiff_const.mul (Complex.ofRealCLM.contDiff.comp ?_))
    exact (EuclideanSpace.proj i : R3 →L[ℝ] ℝ).contDiff.comp (contDiff_apply ℝ R3 (0 : Fin 1))
  · refine contDiff_pi.2 fun _ => contDiff_euclidean.2 fun i => ?_
    exact Complex.reCLM.contDiff.comp ((((EuclideanSpace.proj i :
      EuclideanSpace ℂ (Fin 3) →L[ℂ] ℂ).restrictScalars ℝ).contDiff).div_const s)
  · exact fun u hu => ⟨u 0, hu 0 (mem_univ _), rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨fun _ => x, fun _ _ => hx, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact congrArg f (hgf fun _ => x)

/-- The relative vanishing cycle of a product of `n` spheres is a product of `n + 1` spheres. -/
theorem isSpherePower_relativeVanishingCycle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {K : Set E} (hK : IsSpherePower n K) {s : ℂ} (hs : s ≠ 0) :
    IsSpherePower (n + 1) (K ×ˢ vanishingCycle s) :=
  isSpherePower_prod hK (isSpherePower_vanishingCycle hs)

open scoped Manifold in
/-- The source's form: a compact submanifold of a normed space is one exactly when it is
diffeomorphic to the manifold `(S²)ⁿ`. -/
theorem isSpherePower_range_iff {k n : ℕ} {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin k)) Y] [IsManifold (𝓡 k) ∞ Y] [CompactSpace Y] [T2Space Y]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {e : Y → E}
    (he : ContMDiff (𝓡 k) 𝓘(ℝ, E) ∞ e) (hinj : Function.Injective e)
    (hd : ∀ y, Function.Injective (mfderiv (𝓡 k) 𝓘(ℝ, E) e y)) :
    IsSpherePower n (range e) ↔ Nonempty
      (Y ≃ₘ^∞⟮𝓡 k, ModelWithCorners.pi fun _ : Fin n => 𝓡 2⟯ (Fin n → sphere (0 : R3) 1)) :=
  Checks.SpherePower.isSpherePower_range_iff he hinj hd

/-- Example. The graph of a smooth step in the height, which is not analytic, is a sphere. -/
theorem isSpherePower_step : IsSpherePower 1
    ((fun x : R3 => (x, Real.smoothTransition (x 0))) '' sphere (0 : R3) 1) := by
  have h : InvOn (fun (q : R3 × ℝ) (_ : Fin 1) => q.1)
      (fun u => (u 0, Real.smoothTransition (u 0 0))) (univ.pi fun _ => sphere (0 : R3) 1)
      ((fun x : R3 => (x, Real.smoothTransition (x 0))) '' sphere (0 : R3) 1) :=
    ⟨fun u _ => funext fun i => congrArg u (Subsingleton.elim 0 i), by
      rintro _ ⟨x, -, rfl⟩
      rfl⟩
  have h0 : ContDiff ℝ ∞ fun u : Fin 1 → R3 => u 0 := contDiff_apply ℝ R3 0
  refine ⟨_, _, h0.prodMk (Real.smoothTransition.contDiff.comp
    ((EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ).contDiff.comp h0)),
    contDiff_pi.2 fun _ => contDiff_fst, h.bijOn (fun u hu => ⟨u 0, hu 0 (mem_univ _), rfl⟩) ?_, h⟩
  rintro _ ⟨x, hx, rfl⟩ _ _
  exact hx

/-- Value. The graph of `x₀ ^ k * |x₀|` over the sphere, which is `k` times continuously
differentiable, is no smooth sphere. -/
theorem not_isSpherePower_graph (k : ℕ) :
    ¬ IsSpherePower 1 ((fun x : R3 => (x, x 0 ^ k * |x 0|)) '' sphere (0 : R3) 1) := by
  rintro ⟨f, g, hf, hg, hb, hgf, -⟩
  have hu : BijOn (fun (x : R3) (_ : Fin 1) => x) (sphere 0 1)
      (univ.pi fun _ : Fin 1 => sphere (0 : R3) 1) :=
    ⟨fun x hx _ _ => hx, fun x _ y _ h => congrFun h 0, fun u hu => ⟨u 0, hu 0 (mem_univ _),
      funext fun i => congrArg u (Subsingleton.elim 0 i)⟩⟩
  exact Checks.SphereKink.not_exists_smooth_graph k ⟨_, fun q => g q 0,
    hf.comp (contDiff_pi.2 fun _ => contDiff_id), contDiff_pi.1 hg 0, hb.comp hu,
    fun x hx => congrFun (hgf (hu.mapsTo hx)) 0⟩

/-- The graph of the height over the equator `x₀ = 0`, without its sign. -/
def kink : Set (R3 × ℝ) := (fun x => (x, |x 0|)) '' sphere (0 : R3) 1

/-- Value. The graph of `|x₀|` over the sphere is homeomorphic to it but is no smooth sphere. -/
theorem not_isSpherePower_kink : ¬ IsSpherePower 1 kink := by
  simpa [kink] using not_isSpherePower_graph 0

/-- Value. The graph of `x₀ |x₀|` over the sphere is no smooth sphere, although the projection to
the sphere and its inverse are once continuously differentiable. -/
theorem not_isSpherePower_mul_abs :
    ¬ IsSpherePower 1 ((fun x : R3 => (x, x 0 * |x 0|)) '' sphere (0 : R3) 1) :=
  ComplementaryLemmas.SphereGraph.not_isSpherePower_mul_abs

end SymplecticKhovanov.SpherePowerTest
