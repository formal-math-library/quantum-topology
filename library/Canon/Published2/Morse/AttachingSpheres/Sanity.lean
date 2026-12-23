import Canon.Published2.Morse.AttachingSpheres
import Canon.Published2.Morse.StableManifold.Sanity
import Canon.Lemmas.Export.Manifold.DiagonalQuadratic

/-!
# Tests of attaching spheres

* On `ℝ⁴` with `f = -x₀² - x₁² + x₂² + x₃²` and its gradient, the attaching sphere of the origin in
  the level `f = -1` is the unit circle of the plane of `x₀` and `x₁`. It is all there is for index
  two, and there is nothing for index one. In the level `f = 1`, above the origin, it is empty.
* The sphere lies in the level, and its points flow to the critical point.
-/

namespace Published2.Morse.AttachingSpheresTest

open Set Filter Manifold
open scoped Manifold Topology

open Export.Manifold.DiagQuadratic

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {f h : M → ℝ} {X : ∀ x : M, TangentSpace I x} {k : ℕ} {p x : M}

/-- The attaching spheres lie in the level. -/
theorem eq_zero_of_mem_attachingSpheres (hx : x ∈ attachingSpheres f X h k) : h x = 0 := by
  simp only [attachingSpheres, mem_iUnion] at hx
  obtain ⟨_, _, hx⟩ := hx
  exact hx.1

/-- From a point of the attaching spheres a trajectory runs to a zero of the given index. -/
theorem exists_tendsto_of_mem_attachingSpheres (hx : x ∈ attachingSpheres f X h k) :
    ∃ p, X p = 0 ∧ morseIndexB I f p = k ∧
      ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurveOn γ X (Ici 0) ∧ Tendsto γ atTop (𝓝 p) := by
  simp only [attachingSpheres, mem_iUnion] at hx
  obtain ⟨p, hp, hx⟩ := hx
  exact ⟨p, hp.1, hp.2, hx.2⟩

end General

section Saddle

/-- The function `-x₀² - x₁² + x₂² + x₃²` on `ℝ⁴`. -/
def saddle (x : EuclideanSpace ℝ (Fin 4)) : ℝ := -x 0 ^ 2 - x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2

/-- The gradient of the function `-x₀² - x₁² + x₂² + x₃²` on `ℝ⁴`. -/
def saddleField (x : EuclideanSpace ℝ (Fin 4)) : TangentSpace (𝓡 4) x :=
  (WithLp.toLp 2 fun i => 2 * ![-1, -1, 1, 1] i * x i : EuclideanSpace ℝ (Fin 4))

private theorem sign_ne_zero (i : Fin 4) : ![(-1 : ℝ), -1, 1, 1] i ≠ 0 := by
  fin_cases i <;> norm_num

private theorem saddle_eq : saddle = quad ![-1, -1, 1, 1] := by
  funext x
  rw [quad_apply, Fin.sum_univ_four, saddle]
  simp
  ring

private theorem mem_stableManifold_iff (x : EuclideanSpace ℝ (Fin 4)) :
    x ∈ stableManifold saddleField 0 ↔ x 2 = 0 ∧ x 3 = 0 := by
  have h : stableManifold saddleField 0 = {v | ∀ i, 0 < 2 * ![(-1 : ℝ), -1, 1, 1] i → v i = 0} :=
    StableManifoldSanity.stableManifold_linear fun i => mul_ne_zero two_ne_zero (sign_ne_zero i)
  rw [h]
  constructor
  · intro hx
    exact ⟨hx 2 (by simp), hx 3 (by simp)⟩
  · rintro ⟨h2, h3⟩ i hi
    fin_cases i
    · norm_num at hi
    · norm_num at hi
    · exact h2
    · exact h3

private theorem saddleField_eq_zero_iff (x : EuclideanSpace ℝ (Fin 4)) :
    saddleField x = 0 ↔ x = 0 := by
  constructor
  · intro h
    ext i
    have hi : 2 * ![(-1 : ℝ), -1, 1, 1] i * x i = 0 :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v i) h
    exact (mul_eq_zero.1 hi).resolve_left (mul_ne_zero two_ne_zero (sign_ne_zero i))
  · rintro rfl
    exact (congrArg (WithLp.toLp 2) (funext fun i => by simp)).trans (WithLp.toLp_zero 2)

private theorem morseIndexB_saddle : morseIndexB (𝓡 4) saddle 0 = 2 := by
  rw [saddle_eq, morseIndexB_quad]
  have : {i | ![(-1 : ℝ), -1, 1, 1] i < 0} = {0, 1} := by
    ext i
    fin_cases i <;> norm_num
  rw [this, Set.ncard_pair (by decide)]

/-- The attaching sphere of the saddle in the level `-1` is the unit circle of the first two
coordinates. -/
theorem attachingSphere_saddle : attachingSphere saddleField (fun x => saddle x + 1) 0 =
    {x | x 0 ^ 2 + x 1 ^ 2 = 1 ∧ x 2 = 0 ∧ x 3 = 0} := by
  ext x
  refine (and_congr_right fun _ => mem_stableManifold_iff x).trans ?_
  constructor
  · rintro ⟨h, h2, h3⟩
    have h' : -x 0 ^ 2 - x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + 1 = 0 := h
    rw [h2, h3] at h'
    exact ⟨by linarith, h2, h3⟩
  · rintro ⟨h, h2, h3⟩
    refine ⟨?_, h2, h3⟩
    change -x 0 ^ 2 - x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + 1 = 0
    rw [h2, h3]
    linarith

/-- In the level `1`, above the saddle, there is no attaching sphere. -/
theorem attachingSphere_saddle_above :
    attachingSphere saddleField (fun x => saddle x - 1) 0 = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨h2, h3⟩ := (mem_stableManifold_iff x).1 hx.2
  have h : -x 0 ^ 2 - x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 - 1 = 0 := hx.1
  rw [h2, h3] at h
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

/-- The circle is the attaching sphere of the one 2-handle. -/
theorem attachingSpheres_saddle_two :
    attachingSpheres saddle saddleField (fun x => saddle x + 1) 2 =
      {x | x 0 ^ 2 + x 1 ^ 2 = 1 ∧ x 2 = 0 ∧ x 3 = 0} := by
  rw [← attachingSphere_saddle]
  have h : {p | saddleField p = 0 ∧ morseIndexB (𝓡 4) saddle p = 2} = {0} := by
    ext p
    rw [mem_ofPred_eq, saddleField_eq_zero_iff, mem_singleton_iff]
    exact ⟨fun h => h.1, fun h => ⟨h, h ▸ morseIndexB_saddle⟩⟩
  rw [attachingSpheres, h, biUnion_singleton]

/-- There is no 1-handle, so there are no attaching spheres of index one. -/
theorem attachingSpheres_saddle_one :
    attachingSpheres saddle saddleField (fun x => saddle x + 1) 1 = ∅ := by
  have h : {p | saddleField p = 0 ∧ morseIndexB (𝓡 4) saddle p = 1} = ∅ := by
    refine eq_empty_of_forall_notMem fun p hp => ?_
    obtain rfl := (saddleField_eq_zero_iff p).1 hp.1
    exact absurd (morseIndexB_saddle.symm.trans hp.2) (by norm_num)
  rw [attachingSpheres, h, biUnion_empty]

end Saddle

end Published2.Morse.AttachingSpheresTest
