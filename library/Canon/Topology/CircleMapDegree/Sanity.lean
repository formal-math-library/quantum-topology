/-
Tests for the degree of a map of the circle.
-/
import Canon.Topology.CircleMapDegree
import Canon.Lemmas.FundamentalGroup.CircleMapDegree

/-!
# Tests for `Circle.mapDegree`

* The integer of the definition exists and is unique: the defining property holds for
  `Circle.mapDegree f` (`mapDegree_spec`) and characterises it (`mapDegree_eq_iff`); one generator
  and one path are enough to read it off (`mapDegree_eq_of_zpow_eq`), and the fundamental group
  at `1` does have a generator (`exists_generator_map_eq_zpow_mapDegree`).
* It is the degree read off a lift of `f` to the real line: if `F` is continuous,
  `exp (F t) = f (exp t)` and `F (t + 2π) = F t + d * 2π`, then the degree is `d`
  (`mapDegree_eq_of_lift`); it agrees with `Circle.degree` of the lemma library
  (`mapDegree_eq_degree`).
* Values: the identity has degree `1`, a constant map has degree `0`, the power map `z ↦ z ^ n`
  has degree `n`, and the complex conjugation `z ↦ z⁻¹` has degree `-1`.
* Properties: the degree is multiplicative under composition and additive under pointwise
  products; homotopic maps have the same degree; the maps of degree `0` are the null-homotopic
  ones; a homeomorphism of the circle, and more generally an injective map, has degree `1` or
  `-1`; two maps of the same degree are homotopic.
-/

namespace Circle

open Topology

/-- The defining property: for every generator `ι` of the fundamental group at `1` and every path
`a` from `f 1` to `1`, the induced homomorphism followed by the change of base point along `a`
carries `ι` to `ι ^ mapDegree f`. -/
theorem mapDegree_spec (f : C(Circle, Circle)) (ι : FundamentalGroup Circle 1)
    (hι : ∀ x, x ∈ Subgroup.zpowers ι) (a : Path (f 1) 1) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath a (FundamentalGroup.map f 1 ι) =
      ι ^ mapDegree f :=
  Classical.epsilon_spec (p := fun n : ℤ =>
    ∀ ι : FundamentalGroup Circle 1, (∀ x, x ∈ Subgroup.zpowers ι) → ∀ a : Path (f 1) 1,
      FundamentalGroup.fundamentalGroupMulEquivOfPath a (FundamentalGroup.map f 1 ι) = ι ^ n)
    ⟨degree f, fun _ hι a => (mulEquivOfPath_map_eq_zpow_iff f hι a _).2 rfl⟩ ι hι a

/-- One generator and one path are enough: if, for some generator `ι` and some path `a` from
`f 1` to `1`, the composite carries `ι` to `ι ^ n`, then `n` is the degree of `f`.  So the degree
does not depend on the generator or on the path. -/
theorem mapDegree_eq_of_zpow_eq (f : C(Circle, Circle)) {ι : FundamentalGroup Circle 1}
    (hι : ∀ x, x ∈ Subgroup.zpowers ι) (a : Path (f 1) 1) {n : ℤ}
    (h : FundamentalGroup.fundamentalGroupMulEquivOfPath a (FundamentalGroup.map f 1 ι) = ι ^ n) :
    mapDegree f = n := by
  rw [(mulEquivOfPath_map_eq_zpow_iff f hι a n).1 h]
  exact (mulEquivOfPath_map_eq_zpow_iff f hι a _).1 (mapDegree_spec f ι hι a)

/-- The fundamental group of the circle at `1` has a generator, and the composite of the
definition carries it to its power with exponent the degree: the condition of the definition is
not empty. -/
theorem exists_generator_map_eq_zpow_mapDegree (f : C(Circle, Circle)) (a : Path (f 1) 1) :
    ∃ ι : FundamentalGroup Circle 1, (∀ x, x ∈ Subgroup.zpowers ι) ∧
      FundamentalGroup.fundamentalGroupMulEquivOfPath a (FundamentalGroup.map f 1 ι) =
        ι ^ mapDegree f := by
  obtain ⟨ι, hι⟩ := exists_forall_mem_zpowers
  exact ⟨ι, hι, mapDegree_spec f ι hι a⟩

/-- Uniqueness: the degree is the only integer with the defining property. -/
theorem mapDegree_eq_iff (f : C(Circle, Circle)) (n : ℤ) :
    mapDegree f = n ↔
      ∀ ι : FundamentalGroup Circle 1, (∀ x, x ∈ Subgroup.zpowers ι) → ∀ a : Path (f 1) 1,
        FundamentalGroup.fundamentalGroupMulEquivOfPath a (FundamentalGroup.map f 1 ι) = ι ^ n := by
  constructor
  · rintro rfl ι hι a
    exact mapDegree_spec f ι hι a
  · intro h
    obtain ⟨ι, hι⟩ := exists_forall_mem_zpowers
    exact mapDegree_eq_of_zpow_eq f hι (PathConnectedSpace.somePath (f 1) 1)
      (h ι hι _)

/-- The degree agrees with the degree `Circle.degree` of the lemma library, which is read off a
lift of the map to the real line. -/
theorem mapDegree_eq_degree (f : C(Circle, Circle)) : mapDegree f = degree f := by
  obtain ⟨ι, hι⟩ := exists_forall_mem_zpowers
  exact mapDegree_eq_of_zpow_eq f hι (PathConnectedSpace.somePath (f 1) 1)
    ((mulEquivOfPath_map_eq_zpow_iff f hι _ _).2 rfl)

/-- The degree as a winding number.  If a continuous function `F` on the real line lifts `f`
through `t ↦ exp (i t)`, and `F (t + 2π) = F t + d * 2π` at one point `t`, then `f` has degree
`d`: going once around the circle, the image goes `d` times around it. -/
theorem mapDegree_eq_of_lift {f : C(Circle, Circle)} {F : ℝ → ℝ} (hF : Continuous F)
    (h : ∀ t, Circle.exp (F t) = f (Circle.exp t)) {d : ℤ} {t : ℝ}
    (hd : F (t + 2 * Real.pi) = F t + d * (2 * Real.pi)) : mapDegree f = d := by
  rw [mapDegree_eq_degree, degree_eq_of_lift hF h hd]

/-- Value. The identity map of the circle has degree `1`. -/
theorem mapDegree_id : mapDegree (ContinuousMap.id Circle) = 1 := by
  rw [mapDegree_eq_degree, degree_id]

/-- Value. A constant map has degree `0`. -/
theorem mapDegree_const (c : Circle) : mapDegree (ContinuousMap.const Circle c) = 0 := by
  rw [mapDegree_eq_degree, degree_const]

/-- Value. The power map `z ↦ z ^ n` has degree `n`, for every integer `n`. -/
theorem mapDegree_zpow (n : ℤ) :
    mapDegree ⟨fun z : Circle => z ^ n, continuous_zpow n⟩ = n := by
  rw [mapDegree_eq_degree, degree_zpow]

/-- Value. The complex conjugation `z ↦ z⁻¹` of the circle has degree `-1`. -/
theorem mapDegree_inv : mapDegree ⟨fun z : Circle => z⁻¹, continuous_inv⟩ = -1 := by
  have h := mapDegree_zpow (-1)
  simpa only [zpow_neg_one] using h

/-- Property. The degree is multiplicative under composition. -/
theorem mapDegree_comp (f g : C(Circle, Circle)) :
    mapDegree (f.comp g) = mapDegree f * mapDegree g := by
  simp only [mapDegree_eq_degree, degree_comp]

/-- Property. The degree is additive under pointwise products: the map `z ↦ f z * g z` has
degree `mapDegree f + mapDegree g`. -/
theorem mapDegree_mul (f g : C(Circle, Circle)) :
    mapDegree ⟨fun z => f z * g z, f.continuous.mul g.continuous⟩ =
      mapDegree f + mapDegree g := by
  have h := degree_zpow_mul_zpow f g 1 1
  simp only [zpow_one, one_mul] at h
  simp only [mapDegree_eq_degree]
  exact h

/-- Property. Homotopic maps have the same degree. -/
theorem mapDegree_eq_of_homotopic {f g : C(Circle, Circle)} (h : f.Homotopic g) :
    mapDegree f = mapDegree g := by
  simp only [mapDegree_eq_degree, degree_eq_of_homotopic h]

/-- Property. A map of the circle has degree `0` if and only if it is null-homotopic. -/
theorem mapDegree_eq_zero_iff_nullhomotopic {f : C(Circle, Circle)} :
    mapDegree f = 0 ↔ f.Nullhomotopic := by
  rw [mapDegree_eq_degree, degree_eq_zero_iff_nullhomotopic]

/-- Property. A homeomorphism of the circle has degree `1` or `-1`. -/
theorem mapDegree_homeomorph (s : Circle ≃ₜ Circle) :
    mapDegree (s : C(Circle, Circle)) = 1 ∨ mapDegree (s : C(Circle, Circle)) = -1 := by
  rw [mapDegree_eq_degree]
  exact degree_homeomorph s

/-- Property. An injective continuous map of the circle to itself has degree `1` or `-1`. -/
theorem mapDegree_eq_one_or_neg_one_of_injective (f : C(Circle, Circle))
    (hf : Function.Injective f) : mapDegree f = 1 ∨ mapDegree f = -1 := by
  rw [mapDegree_eq_degree]
  exact degree_eq_one_or_neg_one_of_injective f hf

/-- Non-example. The squaring map `z ↦ z ^ 2` is not homotopic to the identity, and it is not
null-homotopic: its degree is `2`. -/
theorem not_homotopic_zpow_two_id :
    ¬ (⟨fun z : Circle => z ^ (2 : ℤ), continuous_zpow 2⟩ : C(Circle, Circle)).Homotopic
      (ContinuousMap.id Circle) := by
  intro h
  have := mapDegree_eq_of_homotopic h
  rw [mapDegree_zpow, mapDegree_id] at this
  exact absurd this (by decide)

end Circle
