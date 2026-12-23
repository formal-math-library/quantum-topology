/-
The light cone of Minkowski space: points at infinity, horoballs, and the invariant sets of vectors
of the convex hull construction.
-/
import Canon.Hyperbolic.CanonicalDecomposition
import Canon.Published3.Hyperbolic.HyperboloidModel

/-!
# The light cone

The open positive light cone consists of the null vectors of Minkowski space with positive first
coordinate. Its rays are the points at infinity of hyperbolic space, and its vectors are the
horospheres. Horoballs chosen at the cusps of a hyperbolic manifold, or a point of a closed one,
give a set of vectors that the group of the manifold preserves. The convex hull construction
decomposes the manifold by projecting the boundary of the closed convex hull of this set.

## Main definitions

* `Published3.HyperboloidModel.lightCone n`: the open positive light cone of `ℝⁿ⁺¹`.
* `Published3.HyperboloidModel.spherePoint`, `sphereVector`: its rays and the unit sphere.
* `Published3.HyperboloidModel.idealPoint`, `idealVector`: for `n = 3`, its rays and `ℂ ∪ {∞}`.
* `Published3.HyperboloidModel.horoballVector g`: the vector of a horoball.
* `Published3.HyperboloidModel.cuspVectors S g`: the vectors of the horoballs at the cusps.
* `Published3.HyperboloidModel.pointVectors S p`: the vectors of the orbit of a point.
-/

noncomputable section

open Complex ComplexConjugate Matrix Hyperboloid
open scoped MatrixGroups OnePoint

namespace Published3.HyperboloidModel

/-- The **open positive light cone** of Minkowski space `ℝⁿ⁺¹`: the vectors `v` with `⟨v, v⟩ = 0`
and `v₀ > 0`.

See more: penner-cell-decomposition-compactification p.7 ; gsv-cluster-algebras-weil p.8 -/
def lightCone (n : ℕ) : Set (Fin (n + 1) → ℝ) :=
  {v | minkowskiForm v v = 0 ∧ 0 < v 0}

/-- The **point of the sphere at infinity on the ray of a null vector**: the vector `v` of the light
cone is projected from the origin to the point `(v₁, …, vₙ) / v₀` of the unit sphere, which bounds
the projective model of hyperbolic space.

See more: gsv-cluster-algebras-weil p.8 ; thurston-gt3m-notes p.26 -/
def spherePoint {n : ℕ} (v : lightCone n) : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  ⟨WithLp.toLp 2 fun i => v.1 i.succ / v.1 0, by
    obtain ⟨h, h0⟩ := v.2
    rw [minkowskiForm, neg_add_eq_zero] at h
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simp only [Real.norm_eq_abs, sq_abs, div_pow, ← Finset.sum_div]
    simp only [sq, ← h]
    exact div_self (by positivity)⟩

/-- The **null vector `(1, ξ)`** over a point `ξ` of the sphere at infinity, the unit sphere of the
projective model.

See more: standard notion (lift of the sphere at infinity to the light cone) -/
def sphereVector {n : ℕ} (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : lightCone n :=
  ⟨Fin.cons 1 ξ.1, by
    have h := mem_sphere_zero_iff_norm.1 ξ.2
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h
    refine ⟨?_, by simp⟩
    simp only [Real.norm_eq_abs, sq_abs] at h
    simp [minkowskiForm, ← sq, h]⟩

open Classical in
/-- The **point of the Riemann sphere on the ray of a null vector**: the vector `v` of the light
cone of `ℝ⁴` goes to `(v₁ + i v₂) / (v₀ - v₃)`, a point at infinity of the upper half-space, and to
`∞` if `v₀ = v₃`.

See more: standard notion (the sphere at infinity as the set of rays of the light cone)
Convention: the point `∞` is the ray of `(1, 0, 0, 1)` and `0` that of `(1, 0, 0, -1)`, as the upper half-space is placed in Minkowski space by `Published3.HyperboloidModel.ofHalfSpace`. -/
def idealPoint (v : lightCone 3) : OnePoint ℂ :=
  if v.1 0 = v.1 3 then ∞
  else ((⟨v.1 1 / (v.1 0 - v.1 3), v.1 2 / (v.1 0 - v.1 3)⟩ : ℂ) : OnePoint ℂ)

/-- The **null vector over a point of the Riemann sphere**: the vector
`((|z|² + 1) / 2, Re z, Im z, (|z|² - 1) / 2)` of the light cone for a complex number `z`, and
`(1/2, 0, 0, 1/2)` for `∞`.

See more: standard notion (lift of the Riemann sphere to the light cone)
Convention: the vectors are those whose Hermitian matrix is `(|z|², z; conj z, 1)` or `(1, 0; 0, 0)`. -/
def idealVector : OnePoint ℂ → lightCone 3
  | ∞ => ⟨![1 / 2, 0, 0, 1 / 2], by rw [minkowskiForm_four]; simp, by simp⟩
  | (z : ℂ) => ⟨![(normSq z + 1) / 2, z.re, z.im, (normSq z - 1) / 2], by
      have := normSq_nonneg z
      refine ⟨?_, by rw [cons_val_zero]; positivity⟩
      rw [minkowskiForm_four]
      simp only [cons_val_zero, cons_val_one, cons_val, normSq_apply]
      ring⟩

/-- The **vector of a horoball**: the vector `u` of the light cone for which the horosphere that
bounds the horoball is `{w | ⟨w, u⟩ = -1}`.  If the horoball is the image of the one of height one
about `∞` under the isometry of the matrix `g` of `SL(2, ℂ)` with first column `(a, c)`, then
`u = (|a|² + |c|², 2 Re (a conj c), 2 Im (a conj c), |a|² - |c|²)`.

See more: penner-cell-decomposition-compactification p.7 ; fock-goncharov-moduli-local-systems p.167
Convention: the sources treat horocycles of the hyperbolic plane; the vector of a horosphere of hyperbolic 3-space is normalised in the same way, so the horosphere of height one about `∞` has the vector `(1, 0, 0, 1)`. -/
def horoballVector (g : SL(2, ℂ)) : Fin 4 → ℝ :=
  ![normSq (g 0 0) + normSq (g 1 0), 2 * (g 0 0 * conj (g 1 0)).re, 2 * (g 0 0 * conj (g 1 0)).im,
    normSq (g 0 0) - normSq (g 1 0)]

variable {X : Type*} [TopologicalSpace X]

/-- The **invariant set of null vectors of a cusped hyperbolic manifold**: the vectors of all the
horoballs that lie over the neighbourhoods of the cusps with coordinates `g`, the translates of
these horoballs by the group of the manifold. Its closed convex hull gives the decomposition of
Epstein and Penner.

See more: penner-cell-decomposition-compactification p.6 ; ghrs-1-efficient-triangulations p.31
Convention: the source treats punctured surfaces with a horocycle at each puncture; here the manifold has dimension three, with a horoball for each cusp, and the set is defined for every finite family of horoballs. -/
def cuspVectors (S : Hyperbolic.CompleteStructure X) {k : ℕ} (g : Fin k → SL(2, ℂ)) :
    Set (Fin 4 → ℝ) :=
  horoballVector '' S.horoballOrbit g

/-- The **orbit of a point in the hyperboloid**: the vectors of all the translates of the point `p`
of hyperbolic space by the group of the manifold with structure `S`. For a closed manifold the
closed convex hull of this set takes the place of that of the null vectors of the cusps.

See more: DeBlois, The Delaunay tessellation in hyperbolic space, arXiv:1308.4899, Introduction and
Corollary 6.27; Fillastre, Fuchsian convex bodies: basics of Brunn–Minkowski theory, arXiv:1112.5353
(after Näätänen and Penner, 1991)
Convention: the usual construction treats closed surfaces; here the manifold has dimension three, and need not be closed. -/
def pointVectors (S : Hyperbolic.CompleteStructure X) (p : Hyperbolic.UpperHalfSpace) :
    Set (Fin 4 → ℝ) :=
  {v | ∃ γ ∈ S.Γ, (ofHalfSpace (γ p)).1 = v}

end Published3.HyperboloidModel
