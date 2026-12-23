import Canon.Lemmas.Links2.ManifoldSpace.Shift
import Canon.Published2.FamilyLoops
import Canon.Published2.ManifoldSpace.Space

/-!
# Scanning spaces of manifolds

A manifold in `ℝ^k × (-1, 1)^(N - k)` can be translated along one of the last `N - k` axes, in both
directions, until it has disappeared at infinity. So it gives a loop of manifolds that may be
unbounded in this direction, based at the empty manifold. With `m` axes it gives an `m`-fold loop.

## Main definition

* `Published2.ManifoldSpace.scanning n d h ξ`: the scanning map `ψ_θ(N, k) → Ω^m ψ_θ(N, k + m)`.
-/

open CategoryTheory Opposite Set Filter
open scoped Topology unitInterval

universe u

namespace Published2.ManifoldSpace

noncomputable section

variable {N k m : ℕ}

/-- The position on the line of a point `s` of the open unit interval: an increasing homeomorphism
of the interval with the line, which tends to `-∞` at `0` and to `∞` at `1`. -/
def position (s : ℝ) : ℝ :=
  (2 * s - 1) / (s * (1 - s))

/-- The vector of `ℝ^N` of a point `t` of the open cube `(0, 1)^m`: on the `m` axes after the first
`k` it has the positions of the coordinates of `t`, and on the other axes zero. -/
def displacement (h : k + m ≤ N) (t : Fin m → I) : EuclideanSpace ℝ (Fin N) :=
  ∑ i : Fin m, position (t i) • EuclideanSpace.single (Fin.castLE h (Fin.natAdd k i)) 1

theorem displacement_apply_axis (h : k + m ≤ N) (t : Fin m → I) (i : Fin m) :
    displacement h t (Fin.castLE h (Fin.natAdd k i)) = position (t i) := by
  simp [displacement, Pi.single_apply]

theorem displacement_apply_of_le (h : k + m ≤ N) (t : Fin m → I) {j : Fin N} (hj : k + m ≤ j) :
    displacement h t j = 0 := by
  have h1 (i : Fin m) : j ≠ Fin.castLE h (Fin.natAdd k i) := fun h2 => by
    have := congrArg Fin.val h2
    simp at this
    omega
  simp [displacement, h1]

theorem isClosed_cubeBoundary : IsClosed (Cube.boundary (Fin m)) := by
  have h : Cube.boundary (Fin m) = ⋃ i, {t | t i = 0} ∪ {t | t i = 1} := by
    ext t
    simp [Cube.boundary]
  rw [h]
  exact isClosed_iUnion_of_finite fun i => (isClosed_eq (continuous_apply i) continuous_const).union
    (isClosed_eq (continuous_apply i) continuous_const)

theorem continuousOn_displacement (h : k + m ≤ N) :
    ContinuousOn (displacement h) (Cube.boundary (Fin m))ᶜ := by
  refine continuousOn_finsetSum _ fun i _ => ?_
  have hp : ContinuousOn (fun t : Fin m → I => position (t i)) (Cube.boundary (Fin m))ᶜ := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht => ?_
    have h0 : (t i : ℝ) ≠ 0 := fun h => ht ⟨i, .inl (Subtype.ext h)⟩
    have h1 : (t i : ℝ) ≠ 1 := fun h => ht ⟨i, .inr (Subtype.ext h)⟩
    exact mul_ne_zero h0 (sub_ne_zero.2 h1.symm)
  exact hp.smul continuousOn_const

/-- Near the ends of the interval the position is far away. -/
theorem eventually_lt_abs_position {s : I} (hs : s = 0 ∨ s = 1) (R : ℝ) :
    ∀ᶠ r : I in 𝓝 s, ¬ (r = 0 ∨ r = 1) → R < |position r| := by
  have hev : ∀ᶠ r : I in 𝓝 s, R * ((r : ℝ) * (1 - r)) < |2 * (r : ℝ) - 1| :=
    (show Continuous fun r : I => R * ((r : ℝ) * (1 - r)) by fun_prop).continuousAt.eventually_lt
      (show Continuous fun r : I => |2 * (r : ℝ) - 1| by fun_prop).continuousAt
      (by rcases hs with rfl | rfl <;> norm_num)
  filter_upwards [hev] with r hr hr'
  have h0 : (0 : ℝ) < r := lt_of_le_of_ne r.2.1 fun h => hr' (.inl (Subtype.ext h.symm))
  have h1 : (r : ℝ) < 1 := lt_of_le_of_ne r.2.2 fun h => hr' (.inr (Subtype.ext h))
  have hp : 0 < (r : ℝ) * (1 - r) := mul_pos h0 (sub_pos.2 h1)
  rwa [position, abs_div, abs_of_pos hp, lt_div_iff₀ hp]

variable {Y : Type u}

/-- The manifold with structure `W` at the point `t` of the cube `[0, 1]^m`: it is translated by the
vector of `t`, and it is the empty manifold when `t` lies on the boundary of the cube. -/
def scanned (h : k + m ≤ N) (W : Set (EuclideanSpace ℝ (Fin N) × Y)) (t : Fin m → I) :
    Set (EuclideanSpace ℝ (Fin N) × Y) :=
  {z | t ∉ Cube.boundary (Fin m) ∧ (z.1 - displacement h t, z.2) ∈ W}

variable [TopologicalSpace Y] {n : ℕ∞} {d : ℕ} {ξ : Y → Submodule ℝ (EuclideanSpace ℝ (Fin N))}

theorem isStructuredFamily_scanned {P : Type*} [TopologicalSpace P] (h : k + m ≤ N)
    {W : P → Set (EuclideanSpace ℝ (Fin N) × Y)} (hW : IsStructuredFamily n d univ ξ W)
    (hk : ∀ p, ∀ z ∈ W p, ∀ i : Fin N, k ≤ i → |z.1 i| < 1) :
    IsStructuredFamily n d univ ξ fun p : P × (Fin m → I) => scanned h (W p.1) p.2 := by
  refine (hW.comp continuous_fst).shift (O := Prod.snd ⁻¹' (Cube.boundary (Fin m))ᶜ)
    (v := fun p => displacement h p.2) (isClosed_cubeBoundary.isOpen_compl.preimage continuous_snd)
    ((continuousOn_displacement h).comp continuousOn_snd fun _ hp => hp) fun p hp x => ?_
  obtain ⟨i, hi⟩ := not_not.1 hp
  let j : Fin N := Fin.castLE h (Fin.natAdd k i)
  have h1 : ∀ᶠ z : (P × (Fin m → I)) × EuclideanSpace ℝ (Fin N) in 𝓝 (p, x),
      ¬ (z.1.2 i = 0 ∨ z.1.2 i = 1) → |x j| + 2 < |position (z.1.2 i)| :=
    ((show Continuous fun z : (P × (Fin m → I)) × EuclideanSpace ℝ (Fin N) => z.1.2 i by
      fun_prop).tendsto (p, x)).eventually (eventually_lt_abs_position hi _)
  have h2 : ∀ᶠ z : (P × (Fin m → I)) × EuclideanSpace ℝ (Fin N) in 𝓝 (p, x),
      |z.2 j| < |x j| + 1 :=
    ((show Continuous fun z : (P × (Fin m → I)) × EuclideanSpace ℝ (Fin N) => |z.2 j| by
      fun_prop).tendsto (p, x)).eventually (gt_mem_nhds (lt_add_one _))
  filter_upwards [h1, h2] with z hz1 hz2 hz y hy
  have h3 := hk _ _ hy j (by simp [j])
  simp only [PiLp.sub_apply, displacement_apply_axis, j] at h3
  have h4 := abs_sub_abs_le_abs_sub (position (z.1.2 i)) (z.2 j)
  rw [abs_sub_comm] at h4
  linarith [hz1 fun h => hz ⟨i, h⟩]

/-- The **scanning map** `ψ_θ(N, k) → Ω^m ψ_θ(N, k + m)`. A manifold in `ℝ^k × (-1, 1)^(N - k)` is
translated by all vectors in the directions of the `m` axes after the first `k`. When a coordinate
of the vector tends to `±∞` the manifold disappears, and so the translates form an `m`-fold loop,
based at the empty manifold, of manifolds in `ℝ^(k + m) × (-1, 1)^(N - k - m)`.

See more: standard notion (S. Galatius, O. Randal-Williams, Monoids of moduli spaces of manifolds, Section 3)
Convention: the loops have parameters in the unit cube, whose open edges are stretched to the line by `s ↦ (2 s - 1) / (s (1 - s))`. -/
def scanning (n : ℕ∞) (d : ℕ) (h : k + m ≤ N) (ξ : Y → Submodule ℝ (EuclideanSpace ℝ (Fin N))) :
    (confined n d k ξ).toFunctor ⟶ FamilyLoops.loops (confined n d (k + m) ξ).toFunctor
      ⟨emptyFamily n d univ ξ _, fun _ _ hz => hz.elim⟩ m where
  app P := ↾fun W =>
    { family := ⟨⟨fun p => scanned h (W.1.member p.1) p.2,
          isStructuredFamily_scanned h W.1.isStructuredFamily W.2⟩,
        fun p z hz j hj => by
          simpa [displacement_apply_of_le h p.2 hj] using
            W.2 p.1 _ hz.2 j ((Nat.le_add_right k m).trans hj)⟩
      restrict_boundary := Subtype.ext (StructuredFamily.ext (funext fun p =>
        Set.eq_empty_of_forall_notMem fun _ hz => hz.1 p.2.2)) }

end

end Published2.ManifoldSpace
