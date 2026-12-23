/-
Sanity checks for aspherical knot complements.
-/
import Canon.Topology.ThreeManifold.KnotComplementAsphericity
import Canon.Topology.EilenbergMacLane
import Canon.Lemmas.Knot.AxisComplement
import Canon.Lemmas.SingularHomology.KnotComplement
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Sanity checks for `IsAsphericalKnotComplement`

Example: the unknot, the great circle `z ↦ (z, 0)` of the unit sphere of `ℂ² = ℝ⁴`, is a knot with
a tubular neighbourhood and has aspherical complement, a `K(ℤ, 1)`.  Properties: the predicate
says that the complement is a `K(G, 1)` for some group `G`; it depends only on the homeomorphism
type of the complement, hence only on the image of the map, and it is invariant under
homeomorphisms of the sphere; for a knot the complement is always path-connected, so that only
the homotopy groups matter, and the group of the complement has infinite cyclic abelianisation.
Non-examples, none of which is a knot: a map onto the pair of poles (the complement has a
non-trivial second homotopy group), a map onto the zero set of a function that changes sign, such
as a great two-sphere or the Clifford torus (the complement is not connected), and a map onto the
whole sphere.  The predicate is stated for every map: a constant map and the great circle run
through twice have aspherical complement.
-/

namespace IsAsphericalKnotComplement

open scoped Topology

variable {f g : Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- The complement of the image has aspherical complement exactly when it is an
Eilenberg–MacLane space of type `K(G, 1)` for some group `G`. -/
theorem iff_exists_isEilenbergMacLaneOneB :
    IsAsphericalKnotComplement f ↔
      ∃ (G : Type) (_ : Group G), IsEilenbergMacLaneOneB G ↥(Set.range f)ᶜ := by
  constructor
  · rintro ⟨hp, h⟩
    obtain ⟨x₀⟩ := hp.nonempty
    exact ⟨FundamentalGroup ↥(Set.range f)ᶜ x₀, inferInstance, hp, fun x =>
      ⟨⟨FundamentalGroup.fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath x x₀)⟩,
        h x⟩⟩
  · rintro ⟨G, _, hp, h⟩
    exact ⟨hp, fun x => (h x).2⟩

/-- The predicate depends only on the homeomorphism type of the complement of the image. -/
theorem of_homeomorph (e : ↥(Set.range f)ᶜ ≃ₜ ↥(Set.range g)ᶜ)
    (h : IsAsphericalKnotComplement f) : IsAsphericalKnotComplement g := by
  obtain ⟨hp, hn⟩ := h
  refine ⟨e.surjective.pathConnectedSpace e.continuous, fun y n hn2 => ?_⟩
  have h1 := HomotopyGroup.subsingleton_of_homeomorph (N := Fin n) e (hn (e.symm y) n hn2)
  rwa [Homeomorph.apply_symm_apply] at h1

/-- The predicate depends only on the image of the map, and so neither on the parametrisation of
a knot nor on its direction. -/
theorem iff_of_range_eq (h : Set.range f = Set.range g) :
    IsAsphericalKnotComplement f ↔ IsAsphericalKnotComplement g :=
  ⟨of_homeomorph (Homeomorph.setCongr (by rw [h])),
    of_homeomorph (Homeomorph.setCongr (by rw [h]))⟩

/-- The predicate is invariant under homeomorphisms of the three-sphere. -/
theorem homeomorph_comp_iff
    (φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    IsAsphericalKnotComplement (φ ∘ f) ↔ IsAsphericalKnotComplement f := by
  have e : ↥(Set.range f)ᶜ ≃ₜ ↥(Set.range (φ ∘ f))ᶜ :=
    (φ.image _).trans (Homeomorph.setCongr (by
      rw [Set.range_comp, Set.image_compl_eq φ.bijective]))
  exact ⟨of_homeomorph e.symm, of_homeomorph e⟩

/-- The complement of a knot, the image of an injective continuous map of the circle, is
path-connected; so a knot has aspherical complement exactly when the homotopy groups `π_n` of
its complement are trivial for `n ≥ 2`. -/
theorem iff_of_continuous_of_injective (hf : Continuous f) (hinj : Function.Injective f) :
    IsAsphericalKnotComplement f ↔
      ∀ x : ↥(Set.range f)ᶜ, ∀ n ≥ 2, Subsingleton (π_ n ↥(Set.range f)ᶜ x) := by
  have hp : PathConnectedSpace ↥(Set.range f)ᶜ :=
    isPathConnected_iff_pathConnectedSpace.1
      (SingularHomology.isPathConnected_compl_range_circle_of_homeomorph_sphere (n := 3)
        (Homeomorph.refl _) le_rfl ⟨f, hf⟩ hinj)
  exact ⟨fun h => h.2, fun h => ⟨hp, h⟩⟩

/-- The complement of a knot with aspherical complement is a `K(G, 1)` for a group `G` whose
abelianisation is infinite cyclic: the group of the knot. -/
theorem exists_isEilenbergMacLaneOneB_abelianization (hf : Continuous f)
    (hinj : Function.Injective f) (h : IsAsphericalKnotComplement f) :
    ∃ (G : Type) (_ : Group G), IsEilenbergMacLaneOneB G ↥(Set.range f)ᶜ ∧
      Nonempty (Additive (Abelianization G) ≃+ ℤ) := by
  obtain ⟨hp, hn⟩ := h
  obtain ⟨x₀⟩ := hp.nonempty
  exact ⟨FundamentalGroup ↥(Set.range f)ᶜ x₀, inferInstance, ⟨hp, fun x =>
    ⟨⟨FundamentalGroup.fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath x x₀)⟩,
      hn x⟩⟩,
    SingularHomology.nonempty_abelianization_fundamentalGroup_compl_range_circle_addEquiv
      (Homeomorph.refl _) ⟨f, hf⟩ hinj x₀⟩

/-- The great circle `z ↦ (z, 0)` is a knot of the kind that the definition is about: a
topological embedding of the circle that is the core of an embedded solid torus. -/
theorem isEmbedding_axisMap_and_tube :
    Topology.IsEmbedding Knot.OpenBook.axisMap ∧
      ∃ T : Circle × Metric.closedBall (0 : ℂ) 1 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        Topology.IsEmbedding T ∧
          ∀ z, T (z, ⟨0, Metric.mem_closedBall_self zero_le_one⟩) = Knot.OpenBook.axisMap z :=
  ⟨Knot.OpenBook.isEmbedding_axisMap, Knot.OpenBook.axisTube, Knot.OpenBook.isEmbedding_axisTube,
    Knot.OpenBook.axisTube_zero⟩

/-- The unknot, the great circle `z ↦ (z, 0)`, has aspherical complement: the complement is the
product of a circle and an open disc. -/
theorem axisMap : IsAsphericalKnotComplement Knot.OpenBook.axisMap := by
  unfold IsAsphericalKnotComplement
  rw [Knot.OpenBook.range_axisMap]
  exact ⟨Knot.OpenBook.pathConnectedSpace_compl_axis, fun x n hn =>
    Knot.OpenBook.subsingleton_homotopyGroup_compl_axis x hn⟩

/-- The unknot in coordinates: a map that sends the point `z` of the unit circle of `ℂ` to the
point `(Re z, Im z, 0, 0)` of the three-sphere has aspherical complement. Its image is the great
circle in which the three-sphere meets the plane of the first two coordinates. -/
theorem of_forall_coe_eq (f : Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hf : ∀ z : Circle, (f z : EuclideanSpace ℝ (Fin 4)) = !₂[(z : ℂ).re, (z : ℂ).im, 0, 0]) :
    IsAsphericalKnotComplement f := by
  have h : f = Knot.OpenBook.axisMap := by
    funext z
    apply Subtype.ext
    rw [hf z, Knot.OpenBook.coe_axisMap]
    simp [Knot.OpenBook.pt]
  rw [h]
  exact axisMap

/-- The complement of the unknot is a `K(ℤ, 1)`. -/
theorem isEilenbergMacLaneOneB_axisMap :
    IsEilenbergMacLaneOneB (Multiplicative ℤ) ↥(Set.range Knot.OpenBook.axisMap)ᶜ := by
  rw [Knot.OpenBook.range_axisMap]
  exact ⟨Knot.OpenBook.pathConnectedSpace_compl_axis, fun x =>
    ⟨Knot.OpenBook.nonempty_fundamentalGroup_compl_axis_mulEquiv x, fun n hn =>
      Knot.OpenBook.subsingleton_homotopyGroup_compl_axis x hn⟩⟩

/-- The great circle run through twice, `z ↦ (z², 0)`, is not a knot but has aspherical
complement, as its image is the great circle. -/
theorem axisMap_sq : IsAsphericalKnotComplement fun z : Circle => Knot.OpenBook.axisMap (z ^ 2) := by
  refine (iff_of_range_eq (Set.eq_of_subset_of_subset ?_ ?_)).2 axisMap
  · rintro _ ⟨z, rfl⟩
    exact ⟨z ^ 2, rfl⟩
  · rintro _ ⟨z, rfl⟩
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    refine ⟨Circle.exp (t / 2), ?_⟩
    change Knot.OpenBook.axisMap (Circle.exp (t / 2) ^ 2) = _
    rw [← Circle.exp_nsmul]
    congr 2
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    ring

/-- A map that is not injective is not a knot, but the predicate is stated for it: a constant
map has aspherical complement, the complement of a point being homeomorphic to `ℝ³`. -/
theorem const (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    IsAsphericalKnotComplement fun _ : Circle => p := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  let e : ↥(Set.range fun _ : Circle => p)ᶜ ≃ₜ EuclideanSpace ℝ (Fin 3) :=
    (((Homeomorph.setCongr (by rw [Set.range_const])).trans
      (Homeomorph.setCongr (stereographic'_source (n := 3) p).symm)).trans
      (stereographic' 3 p).toHomeomorphSourceTarget).trans
      ((Homeomorph.setCongr (stereographic'_target (n := 3) p)).trans (Homeomorph.Set.univ _))
  refine ⟨e.symm.surjective.pathConnectedSpace e.symm.continuous, fun x n _ => ?_⟩
  have h1 := HomotopyGroup.subsingleton_of_homeomorph (N := Fin n) e.symm
    (HomotopyGroup.subsingleton_of_module (e x))
  rwa [Homeomorph.symm_apply_apply] at h1

/-- A map onto the pair of poles `±e₀` does not have aspherical complement: the complement is
path-connected, but a two-sphere around a pole is not contractible in it. -/
theorem not_of_range_eq_poles
    (hf : Set.range f = {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      (x : EuclideanSpace ℝ (Fin 4)) 1 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧
        (x : EuclideanSpace ℝ (Fin 4)) 3 = 0}) :
    ¬ IsAsphericalKnotComplement f := by
  have key : ∀ S : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), S = Sphere3.polePair →
      ¬ ∀ x : ↥(Sᶜ), ∀ n ≥ 2, Subsingleton (π_ n ↥(Sᶜ) x) := by
    rintro _ rfl h
    exact Sphere3.not_subsingleton_pi_two_compl_polePair (h _ 2 le_rfl)
  exact fun h => key _ hf h.2

/-- There is a map of the circle onto the pair of poles `±e₀`. -/
theorem exists_range_eq_poles :
    ∃ f : Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      Set.range f = {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 1 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧
          (x : EuclideanSpace ℝ (Fin 4)) 3 = 0} ∧ ¬ IsAsphericalKnotComplement f := by
  obtain ⟨f, hf⟩ := Sphere3.exists_circle_map_range_eq Sphere3.polePair
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩, by simp [Sphere3.polePair]⟩
  exact ⟨f, hf, not_of_range_eq_poles hf⟩

/-- A map onto the zero set of a continuous function on the sphere that takes a negative and a
positive value does not have aspherical complement: the complement is not connected. -/
theorem not_of_range_eq_zeros {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ}
    (hu : Continuous u) {a b : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (ha : u a < 0)
    (hb : 0 < u b) (hf : Set.range f = u ⁻¹' {0}) : ¬ IsAsphericalKnotComplement f :=
  fun h => Sphere3.not_pathConnectedSpace_compl_of_sign_change hu ha hb hf h.1

/-- A map onto the great two-sphere `x₀ = 0` does not have aspherical complement: the two open
hemispheres are contractible, but the complement is not connected. -/
theorem not_of_range_eq_greatSphere
    (hf : Set.range f = {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      (x : EuclideanSpace ℝ (Fin 4)) 0 = 0}) : ¬ IsAsphericalKnotComplement f :=
  not_of_range_eq_zeros
    (u := fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (x : EuclideanSpace ℝ (Fin 4)) 0)
    (by fun_prop) (a := ⟨EuclideanSpace.single 0 (-1), by simp⟩)
    (b := ⟨EuclideanSpace.single 0 1, by simp⟩) (by simp) (by simp) hf

/-- A map onto the Clifford torus `|z₁| = |z₂|` does not have aspherical complement: the
complement is not connected. -/
theorem not_of_range_eq_cliffordTorus
    (hf : Set.range f = {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      ‖Knot.OpenBook.z₁ (x : EuclideanSpace ℝ (Fin 4))‖ =
        ‖Knot.OpenBook.z₂ (x : EuclideanSpace ℝ (Fin 4))‖}) : ¬ IsAsphericalKnotComplement f := by
  refine not_of_range_eq_zeros
    (u := fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      ‖Knot.OpenBook.z₁ (x : EuclideanSpace ℝ (Fin 4))‖ -
        ‖Knot.OpenBook.z₂ (x : EuclideanSpace ℝ (Fin 4))‖)
    ((Knot.OpenBook.continuous_z₁.comp continuous_subtype_val).norm.sub
      (Knot.OpenBook.continuous_z₂.comp continuous_subtype_val).norm)
    (a := ⟨EuclideanSpace.single 2 1, by simp⟩) (b := ⟨EuclideanSpace.single 0 1, by simp⟩)
    ?_ ?_ ?_
  · simp [Knot.OpenBook.z₁, Knot.OpenBook.z₂]
  · simp [Knot.OpenBook.z₁, Knot.OpenBook.z₂]
  · rw [hf]
    ext x
    simp [sub_eq_zero]

/-- A map onto the whole sphere does not have aspherical complement: the empty space is not an
Eilenberg–MacLane space. -/
theorem not_of_surjective (hf : Function.Surjective f) : ¬ IsAsphericalKnotComplement f := by
  rintro ⟨hp, -⟩
  obtain ⟨x⟩ := hp.nonempty
  exact x.2 (hf x.1)

end IsAsphericalKnotComplement
