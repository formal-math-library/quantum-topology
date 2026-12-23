/-
Tests for the mapping class group: the plane with marked points, the closed half-plane, the
closed disc, the closed annulus, the torus, the closed surfaces of every genus.
-/
import Canon.Surface.MappingClassGroup
import Canon.Lemmas.Surface.PlaneMaps
import Canon.Lemmas.Surface.PlaneIsotopyPair
import Canon.Lemmas.Surface.HalfSpaceIsotopy
import Canon.Lemmas.Surface.AnnulusTwist
import Canon.Lemmas.Topology.TorusLoop
import Canon.Lemmas.Torus.AutomorphismOrientation
import Canon.Lemmas.Surface.StandardSphereRotation
import Canon.Manifold.Models.ClosedBallHalfTwist
import Canon.Lemmas.Manifold.Orientation.Basic
import Canon.Lemmas.FurtherNotions.MathlibLinks.DiffeoGroup
import Canon.Braid.Homological.HalfTwist.Sanity
import Canon.Manifold.Orientation.Interval
import Canon.Manifold.Orientation.Prod
import Canon.Manifold.Models.ClosedBallTwist
import Canon.Surface.Torus
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Data.Finite.Perm
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Tests for `Surface.diffeoGroup`, `Surface.smoothIsotopicToOne` and `Surface.Mod`

Most tests are run on the plane `ℂ`, a surface without boundary, with a constant orientation
`w` and with marked points; the boundary condition is tested on the closed half-plane, on the
closed unit disc and on the closed annulus `Circle × [0, 1]`, compact surfaces with one and two
boundary circles, and closed surfaces are tested on the torus `Circle × Circle` and on the
standard surface of genus `g` in `ℝ³`.

* On the plane the group consists of the diffeomorphisms with positive Jacobian determinant
  that map the set of marked points onto itself (`mem_diffeoGroup_plane_iff`).  Translations
  and half-turns are members; complex conjugation is not (`conj_notMem_diffeoGroup`).
* Shears of the plane are members (`shear_mem_diffeoGroup`), and the group of the plane without
  marked points carries any finite tuple of distinct points to any other
  (`exists_mem_diffeoGroup_apply_tuple`).
* Marked points may be permuted but must be preserved as a set: the half-turn exchanging `p` and
  `q` belongs to the group of the plane marked at `p` and `q` (`subLeft_mem_diffeoGroup`), a
  translation does not belong to the group of the plane marked at the origin
  (`addRight_notMem_diffeoGroup_singleton`).
* Boundary points must stay fixed: a translation of the closed half-plane along its boundary
  line is an orientation-preserving diffeomorphism outside the group
  (`shift_notMem_diffeoGroup`), while the shears `y ↦ y + y 0 • d`, which fix the boundary line
  pointwise, are members (`exists_mem_diffeoGroup_shear`).
* A translation is isotopic to the identity (`addRight_mem_smoothIsotopicToOne`), and so is the
  half-turn as long as no point is marked (`subLeft_mem_smoothIsotopicToOne`).
* A diffeomorphism isotopic to the identity fixes every point of a discrete set of marked
  points (`apply_eq_of_mem_smoothIsotopicToOne`, from `apply_eq_of_smoothIsotopicThrough`).  So
  on the plane marked at `p ≠ q` the half-turn exchanging them is not isotopic to the identity
  (`subLeft_notMem_smoothIsotopicToOne`), its mapping class is not trivial
  (`mk_subLeft_ne_one`), and the mapping class group is not trivial (`nontrivial_mod_pair`).
* Values.  Every orientation-preserving diffeomorphism of the plane is isotopic to the identity
  (`smoothIsotopicToOne_plane`), so the mapping class group of the plane is trivial
  (`subsingleton_mod_plane`), and so is that of the plane with one marked point
  (`subsingleton_mod_plane_marked`).  On the plane marked at `p ≠ q` the diffeomorphisms isotopic
  to the identity are those fixing `p` and `q` (`mem_smoothIsotopicToOne_pair_iff`), every
  mapping class is trivial or the class of the half-turn (`mk_eq_one_or_eq_mk_subLeft`), and the
  mapping class group has exactly two elements (`card_mod_pair`).  Mapping classes permute a
  discrete set of marked points (`exists_monoidHom_perm_marked`), and for two marked points of
  the plane this action identifies the mapping class group with the symmetric group on the
  marked points (`exists_mulEquiv_perm_pair`); for any finite set of marked points of the plane
  every permutation of them is induced by a mapping class
  (`exists_surjective_monoidHom_perm_marked`).  The kernel of the action on the marked points
  consists of the classes of the diffeomorphisms fixing each marked point
  (`exists_monoidHom_perm_marked_eq_one_iff`), and forgetting the marked points induces a
  homomorphism to the mapping class group without marked points
  (`exists_monoidHom_mod_forget`).  On the closed half-plane
  every member of the group is isotopic to the identity (`smoothIsotopicToOne_halfPlane`, the
  smooth Alexander trick), so its mapping class group is trivial (`subsingleton_mod_halfPlane`).
* On the closed unit disc the twist that rotates the circle of radius `r` by an angle falling
  from `2π` for `r² ≤ 1 / 3` to `0` for `r² ≥ 2 / 3` is a member
  (`exists_mem_diffeoGroup_discTwist`).  It is not the identity, being the half turn on the
  circle `r² = 1 / 2`, but its mapping class is trivial: rotating the inner disc back is an
  isotopy that fixes the boundary (`mk_discTwist_eq_one`).
* Rotations.  A rotation of the closed disc moves boundary points, so it is outside the group
  (`rotation_notMem_diffeoGroup`).  It has a place in two ways.  With the boundary circle left out
  it is a member: on the plane marked at the origin and at the `n`-th roots of unity the rotation by
  `1 / n` turn has a class of order `n` (`exists_orderOf_mk_rotation`).  With the boundary circle
  kept it is slowed down to rest towards the boundary: such a member rotates `n` marked points of
  the closed disc, and the powers of its class before the `n`-th are not trivial
  (`exists_mk_discRotation`).
* The disc with `n` marked points, `M_{0,1,n}`.  Forgetting smoothness maps its mapping class
  group onto the braid group of the punctured disc, with every half twist in the image
  (`exists_surjective_monoidHom_discBraidGroup`).  For `n ≥ 2` the mapping class group maps onto
  `ℤ` (`exists_surjective_monoidHom_int_disc`), so it is infinite and has a class of infinite
  order which exchanges marked points (`infinite_mod_disc_marked`); for two points this is the
  contrast with the plane, whose group has two elements, and a class fixing both points need
  not be trivial (`exists_pure_class_ne_one_disc`).  This is the effect of fixing the boundary.
  Mapping classes induce every permutation of the marked points
  (`exists_surjective_monoidHom_perm_disc`), and half twists become isotopic to the identity
  when the marked points are forgotten (`exists_halfTwist_smoothIsotopic_one`).
* Marked points on the boundary carry no information: they are fixed by every member, so adding
  some changes neither the group nor its isotopies (`diffeoGroup_union_boundary`,
  `exists_mulEquiv_mod_union_boundary`).
* On the closed annulus `Circle × [0, 1]` the twist by `s` turns, which rotates the circle at
  height `t` by an angle growing from `0` near the bottom to `2π s` near the top, is a member
  exactly when `s` is a whole number, since only then the top circle is fixed pointwise
  (`twist_mem_diffeoGroup_iff`).  The classes of the twists by whole numbers of turns are
  pairwise different (`mk_twist_eq_mk_twist_iff`), so the twist by one turn, the Dehn twist
  about the core circle, has infinite order (`not_isOfFinOrder_mk_annulusTwist`).  Here the
  isotopies must fix the boundary: untwisting joins the twist to the identity through
  orientation-preserving diffeomorphisms that rotate the top circle, yet the twist is not
  isotopic to the identity in the group (`twist_notMem_smoothIsotopicToOne`).
* The tests on the annulus and on the torus hold for every orientation, and both surfaces
  carry one, the product of the counterclockwise orientation of the circle with the
  orientation of the segment or of the second circle; with these orientations both mapping
  class groups contain a class of infinite order (`exists_not_isOfFinOrder_mod_annulus`,
  `exists_not_isOfFinOrder_mod_torus`).
* On the torus, a closed surface of genus one, the linear maps
  `(z, w) ↦ (z ^ a * w ^ b, z ^ c * w ^ d)` of the integer matrices of determinant `1` are
  members (`exists_mem_diffeoGroup_torus`).  Different matrices give different mapping classes
  (`mk_eq_mk_torus_iff`), so `SL(2, ℤ)` embeds in the mapping class group
  (`exists_injective_monoidHom_torus`).  The Dehn twist `(z, w) ↦ (z * w, w)` has infinite
  order (`not_isOfFinOrder_mk_dehnTwist`); the quarter turn `(z, w) ↦ (w⁻¹, z)` has order four
  and the two satisfy the relation `(T S) ^ 3 = S ^ 2` of `SL(2, ℤ)`
  (`mk_quarterTurn_pow_four`).
* On the standard closed surface of genus `g` in `ℝ³` the half turn `(x, y, z) ↦ (x, -y, -z)`
  is a member (`exists_mem_diffeoGroup_halfTurn`) and the reflection `(x, y, z) ↦ (x, y, -z)`
  is not (`mirror_notMem_diffeoGroup`).  For `g ≥ 1` the mapping class of the half turn has
  order two (`orderOf_mk_halfTurn`); on the sphere it is trivial (`mk_halfTurn_sphere_eq_one`).
* Two members of the group have the same mapping class exactly when a smooth isotopy through
  the group joins them (`eq_iff_smoothIsotopicThrough`), and mapping classes multiply by
  composing representatives (`mul_eq_mk_mul`).
* A smooth isotopy is an isotopy in the sense of `Homeomorph.isotopicToOne`
  (`smoothIsotopicToOne_le_isotopicToOne`), only its times between 0 and 1 matter
  (`mem_smoothIsotopicToOne_iff_unitInterval`), and reversing the orientation does not change
  the group (`diffeoGroup_neg`).
* The mapping class group is an invariant of oriented marked manifolds: an orientation-preserving
  diffeomorphism induces an isomorphism of mapping class groups
  (`exists_mulEquiv_mod_of_diffeomorph`, from `conj_mem_diffeoGroup`).
-/

namespace Surface.MappingClassGroupSanity

open scoped Manifold ContDiff
open Module

section Plane

variable (w : Orientation ℝ ℂ (Fin (finrank ℝ ℂ)))

/-- On the plane, `Surface.diffeoGroup` consists of the homeomorphisms that are smooth with
smooth inverse, have positive Jacobian determinant everywhere, and map the set of marked points
onto itself. -/
theorem mem_diffeoGroup_plane_iff (f : ℂ ≃ₜ ℂ) (P : Set ℂ) :
    f ∈ diffeoGroup (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) P ↔
      ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ f.symm ∧
        (∀ z : ℂ, 0 < LinearMap.det (fderiv ℝ f z : ℂ →ₗ[ℝ] ℂ)) ∧ f '' P = P := by
  constructor
  · rintro ⟨⟨⟨h1, h2, h3⟩, -⟩, h4⟩
    have h1' : ContDiff ℝ ∞ f := contMDiff_iff_contDiff.1 h1
    refine ⟨h1', contMDiff_iff_contDiff.1 h2, ?_, h4⟩
    exact (Plane.preserves_iff w (h1'.differentiable (by simp))).1 h3
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨⟨⟨contMDiff_iff_contDiff.2 h1, contMDiff_iff_contDiff.2 h2, ?_⟩, ?_⟩, h4⟩
    · exact (Plane.preserves_iff w (h1.differentiable (by simp))).2 h3
    · intro x hx
      rw [Plane.boundary_eq_empty] at hx
      exact absurd hx (Set.notMem_empty x)

/-- Every translation of the plane is an orientation-preserving diffeomorphism. -/
theorem addRight_mem_diffeoGroup (c : ℂ) :
    Homeomorph.addRight c ∈ diffeoGroup (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) ∅ := by
  refine ⟨⟨⟨Plane.contMDiff_addRight c, Plane.contMDiff_addRight_symm c,
    Plane.preserves_addRight w c⟩, fun x hx => ?_⟩, Set.image_empty _⟩
  rw [Plane.boundary_eq_empty] at hx
  exact absurd hx (Set.notMem_empty x)

/-- Complex conjugation, a reflection of the plane, is not in the group: it reverses
orientation. -/
theorem conj_notMem_diffeoGroup :
    Complex.conjCLE.toHomeomorph ∉ diffeoGroup (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) ∅ :=
  fun h => Plane.not_preserves_conjCLE w h.1.1.2.2

/-- The half-turn `z ↦ p + q - z` exchanging two marked points `p` and `q` is in the group of the
plane marked at `p` and `q`: marked points may be permuted. -/
theorem subLeft_mem_diffeoGroup (p q : ℂ) :
    Homeomorph.subLeft (p + q) ∈ diffeoGroup (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) {p, q} := by
  refine ⟨⟨⟨Plane.contMDiff_subLeft _, Plane.contMDiff_subLeft_symm _,
    Plane.preserves_subLeft w _⟩, fun x hx => ?_⟩, Plane.subLeft_image_pair p q⟩
  rw [Plane.boundary_eq_empty] at hx
  exact absurd hx (Set.notMem_empty x)

/-- Every shear `z ↦ z + f (ℓ z) • v` of the plane, along a vector `v` in the kernel of the linear
form `ℓ` and with `f` smooth, is an orientation-preserving diffeomorphism. -/
theorem shear_mem_diffeoGroup (ℓ : ℂ →L[ℝ] ℝ) (v : ℂ) (hv : ℓ v = 0) (f : ℝ → ℝ)
    (hf : ContDiff ℝ ∞ f) :
    Plane.shear ℓ v hv f hf ∈ diffeoGroup (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) ∅ :=
  (mem_diffeoGroup_plane_iff w _ ∅).2 ⟨Plane.contDiff_shear ℓ v hv f hf,
    Plane.contDiff_shear_symm ℓ v hv f hf,
    fun z => by rw [Plane.det_fderiv_shear]; exact one_pos, Set.image_empty _⟩

/-- The group of the plane without marked points acts transitively on the tuples of distinct
points of any finite length: some member carries the points `p i` to the points `q i`.  This is
the transitivity on tuples of distinct points that relates mapping class groups of punctured
surfaces to braid groups. -/
theorem exists_mem_diffeoGroup_apply_tuple {ι : Type*} [Finite ι] {p q : ι → ℂ}
    (hp : Function.Injective p) (hq : Function.Injective q) :
    ∃ h ∈ diffeoGroup (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) ∅, ∀ i, h (p i) = q i :=
  Plane.exists_mem_apply_eq_of_shear_mem _ (shear_mem_diffeoGroup w) hp hq

/-- A translation that moves the marked point is not in the group of the plane marked at the
origin: the set of marked points must be preserved. -/
theorem addRight_notMem_diffeoGroup_singleton {c : ℂ} (hc : c ≠ 0) :
    Homeomorph.addRight c ∉ diffeoGroup (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) {0} := by
  rintro ⟨-, h⟩
  change Homeomorph.addRight c '' {0} = {0} at h
  rw [Set.image_singleton, Homeomorph.coe_addRight, Set.singleton_eq_singleton_iff] at h
  exact hc (by simpa using h)

/-- A translation of the plane is isotopic to the identity, through translations. -/
theorem addRight_mem_smoothIsotopicToOne (c : ℂ) :
    (⟨Homeomorph.addRight c, addRight_mem_diffeoGroup w c⟩ :
        diffeoGroup (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) ∅) ∈
      smoothIsotopicToOne (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) ∅ := by
  refine ⟨fun t => Homeomorph.addRight ((1 - t) • c),
    fun t => addRight_mem_diffeoGroup w _, Plane.contMDiff_addRight_family c, ?_, ?_⟩
  · simp
  · ext z
    simp

/-- As long as no point is marked, a half-turn of the plane is isotopic to the identity,
through rotations. -/
theorem subLeft_mem_smoothIsotopicToOne (c : ℂ) (h : Homeomorph.subLeft c ∈
    diffeoGroup (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) ∅) :
    (⟨Homeomorph.subLeft c, h⟩ : diffeoGroup (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) ∅) ∈
      smoothIsotopicToOne (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) ∅ := by
  refine ⟨Plane.rotation c, fun t => ?_,
    Plane.contMDiff_rotation c, Plane.rotation_zero c, Plane.rotation_one c⟩
  rw [mem_diffeoGroup_plane_iff]
  exact ⟨Plane.contDiff_rotation c t, Plane.contDiff_rotation_symm c t,
    Plane.det_fderiv_rotation_pos c t, Set.image_empty _⟩


end Plane

/-- On any manifold: two diffeomorphisms that are smoothly isotopic through the group of a
discrete set `P` of marked points agree at every marked point.  In particular a diffeomorphism
isotopic to the identity fixes each marked point. -/
theorem apply_eq_of_smoothIsotopicThrough {E H S : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace S]
    [ChartedSpace H S] [IsManifold I ∞ S] (o : Manifold.Orientation I S) {P : Set S}
    (hP : IsDiscrete P) {f g : S ≃ₜ S} (h : SmoothIsotopicThrough I (diffeoGroup o P) f g)
    {x : S} (hx : x ∈ P) : f x = g x := by
  obtain ⟨F, hF, hs, rfl, rfl⟩ := h
  refine Set.MapsTo.apply_eq_of_isDiscrete hP (F := fun t x => F t x) hs.continuous
    (fun t y hy => ?_) hx 0 1
  have h2 : F t '' P = P := (hF t).2
  rw [← h2]
  exact Set.mem_image_of_mem _ hy

/-- On any manifold: a diffeomorphism isotopic to the identity fixes each point of a discrete
set of marked points, although the group allows marked points to be permuted. -/
theorem apply_eq_of_mem_smoothIsotopicToOne {E H S : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace S]
    [ChartedSpace H S] [IsManifold I ∞ S] (o : Manifold.Orientation I S) {P : Set S}
    (hP : IsDiscrete P) {g : diffeoGroup o P} (hg : g ∈ smoothIsotopicToOne o P)
    {x : S} (hx : x ∈ P) : (g : S ≃ₜ S) x = x :=
  apply_eq_of_smoothIsotopicThrough o hP hg hx

/-- On any manifold: mapping classes permute the marked points.  For a discrete set `P` of
marked points the mapping class group acts on `P`: there is a homomorphism to the group of
permutations of `P` which sends the class of a diffeomorphism `f` to the permutation
`x ↦ f x`.  This is the map from the mapping class group of a surface with `n` punctures to the
symmetric group on the punctures. -/
theorem exists_monoidHom_perm_marked {E H S : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace S]
    [ChartedSpace H S] [IsManifold I ∞ S] (o : Manifold.Orientation I S) {P : Set S}
    (hP : IsDiscrete P) :
    ∃ φ : Mod o P →* Equiv.Perm P, ∀ (f : diffeoGroup o P) (x : P),
      (φ (QuotientGroup.mk f) x : S) = (f : S ≃ₜ S) x := by
  let ψ : diffeoGroup o P →* Equiv.Perm P :=
    { toFun := fun f => ((f : S ≃ₜ S).toEquiv.image P).trans (Equiv.setCongr f.2.2)
      map_one' := by
        ext x
        rfl
      map_mul' := fun f g => by
        ext x
        rfl }
  have hψ : ∀ (f : diffeoGroup o P) (x : P), (ψ f x : S) = (f : S ≃ₜ S) x := fun _ _ => rfl
  refine ⟨QuotientGroup.lift (smoothIsotopicToOne o P) ψ fun g hg => ?_, fun f x => hψ f x⟩
  ext x
  rw [hψ]
  exact apply_eq_of_mem_smoothIsotopicToOne o hP hg x.2

/-- On any manifold: the kernel of the action on the marked points.  For a discrete set `P` of
marked points, the class of a diffeomorphism `f` acts trivially on `P` exactly when `f` fixes
every marked point: the kernel consists of the classes of the diffeomorphisms that fix the
marked points one by one. -/
theorem exists_monoidHom_perm_marked_eq_one_iff {E H S : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace S]
    [ChartedSpace H S] [IsManifold I ∞ S] (o : Manifold.Orientation I S) {P : Set S}
    (hP : IsDiscrete P) :
    ∃ φ : Mod o P →* Equiv.Perm P,
      (∀ (f : diffeoGroup o P) (x : P), (φ (QuotientGroup.mk f) x : S) = (f : S ≃ₜ S) x) ∧
      ∀ f : diffeoGroup o P, φ (QuotientGroup.mk f) = 1 ↔ ∀ x ∈ P, (f : S ≃ₜ S) x = x := by
  obtain ⟨φ, hφ⟩ := exists_monoidHom_perm_marked o hP
  refine ⟨φ, hφ, fun f => ⟨fun h x hx => ?_, fun h => Equiv.ext fun x => Subtype.ext ?_⟩⟩
  · have h' := hφ f ⟨x, hx⟩
    rw [h] at h'
    exact h'.symm
  · rw [hφ]
    exact h x x.2

section Plane

variable (w : Orientation ℝ ℂ (Fin (finrank ℝ ℂ)))

/-- On the plane marked at two distinct points `p` and `q`, the half-turn exchanging them is not
isotopic to the identity, although without marked points it is: the rotations joining it to the
identity move the marked points. -/
theorem subLeft_notMem_smoothIsotopicToOne {p q : ℂ} (hpq : p ≠ q) :
    (⟨Homeomorph.subLeft (p + q), subLeft_mem_diffeoGroup w p q⟩ :
        diffeoGroup (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) {p, q}) ∉
      smoothIsotopicToOne (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) {p, q} := by
  intro h
  have h2 := apply_eq_of_mem_smoothIsotopicToOne (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w)
    (Set.toFinite {p, q}).isDiscrete h (Set.mem_insert p {q})
  rw [Homeomorph.coe_subLeft] at h2
  exact hpq (by simpa using h2.symm)

/-- On the plane marked at two distinct points `p` and `q`, the mapping class of the half-turn
exchanging them is not trivial. -/
theorem mk_subLeft_ne_one {p q : ℂ} (hpq : p ≠ q)
    (a : Mod (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) {p, q})
    (ha : a = QuotientGroup.mk ⟨Homeomorph.subLeft (p + q), subLeft_mem_diffeoGroup w p q⟩) :
    a ≠ 1 := by
  rw [ha]
  exact fun h => subLeft_notMem_smoothIsotopicToOne w hpq ((QuotientGroup.eq_one_iff _).1 h)

/-- The mapping class group of the plane marked at two distinct points is not trivial. -/
theorem nontrivial_mod_pair {p q : ℂ} (hpq : p ≠ q) :
    Nontrivial (Mod (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) {p, q}) :=
  ⟨⟨_, _, mk_subLeft_ne_one w hpq _ rfl⟩⟩

/-- Value: on the plane without marked points, every member of the group is isotopic to the
identity. -/
theorem smoothIsotopicToOne_plane :
    smoothIsotopicToOne (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) ∅ = ⊤ := by
  refine eq_top_iff.2 fun f _ => ?_
  obtain ⟨h1, h2, h3, -⟩ := (mem_diffeoGroup_plane_iff w f ∅).1 f.2
  obtain ⟨F, hF, hs, hF0, hF1⟩ := Plane.exists_smooth_isotopy_refl (f : ℂ ≃ₜ ℂ) h1 h2 h3
  exact ⟨F, fun t => (mem_diffeoGroup_plane_iff w (F t) ∅).2
    ⟨(hF t).1, (hF t).2.1, (hF t).2.2, Set.image_empty _⟩,
    Plane.contMDiff_prod_of_contDiff hs, hF0, hF1⟩

/-- Value: the mapping class group of the plane is trivial. -/
theorem subsingleton_mod_plane :
    Subsingleton (Mod (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) ∅) := by
  have key : ∀ a : Mod (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) ∅, a = 1 := by
    intro a
    obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective a
    refine (QuotientGroup.eq_one_iff _).2 ?_
    rw [smoothIsotopicToOne_plane]
    exact Subgroup.mem_top _
  exact ⟨fun a b => (key a).trans (key b).symm⟩

/-- Value: the mapping class group of the plane with one marked point is trivial. -/
theorem subsingleton_mod_plane_marked :
    Subsingleton (Mod (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) {0}) := by
  have key : ∀ a : Mod (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) {0}, a = 1 := by
    intro a
    obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective a
    refine (QuotientGroup.eq_one_iff _).2 ?_
    obtain ⟨h1, h2, h3, h4⟩ := (mem_diffeoGroup_plane_iff w f {0}).1 f.2
    have h0 : (f : ℂ ≃ₜ ℂ) 0 = 0 := by simpa using h4
    obtain ⟨F, hF, hs, hF0, hF1⟩ :=
      Plane.exists_smooth_isotopy_refl_of_map_zero (f : ℂ ≃ₜ ℂ) h1 h2 h3 h0
    exact ⟨F, fun t => (mem_diffeoGroup_plane_iff w (F t) {0}).2
      ⟨(hF t).1, (hF t).2.1, (hF t).2.2.1, by simp [(hF t).2.2.2]⟩,
      Plane.contMDiff_prod_of_contDiff hs, hF0, hF1⟩
  exact ⟨fun a b => (key a).trans (key b).symm⟩

/-- Value: on the plane marked at two distinct points `p` and `q`, the members of the group
isotopic to the identity are exactly those that fix both marked points. -/
theorem mem_smoothIsotopicToOne_pair_iff {p q : ℂ} (hpq : p ≠ q)
    (g : diffeoGroup (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) {p, q}) :
    g ∈ smoothIsotopicToOne (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) {p, q} ↔
      (g : ℂ ≃ₜ ℂ) p = p ∧ (g : ℂ ≃ₜ ℂ) q = q := by
  constructor
  · intro hg
    exact ⟨apply_eq_of_mem_smoothIsotopicToOne _ (Set.toFinite {p, q}).isDiscrete hg
        (Set.mem_insert p {q}),
      apply_eq_of_mem_smoothIsotopicToOne _ (Set.toFinite {p, q}).isDiscrete hg
        (Set.mem_insert_of_mem p rfl)⟩
  · rintro ⟨hp, hq⟩
    obtain ⟨h1, h2, h3, -⟩ := (mem_diffeoGroup_plane_iff w g {p, q}).1 g.2
    obtain ⟨F, hF, hs, hF0, hF1⟩ :=
      Plane.exists_smooth_isotopy_refl_of_map_pair hpq (g : ℂ ≃ₜ ℂ) h1 h2 h3 hp hq
    refine ⟨F, fun t => (mem_diffeoGroup_plane_iff w (F t) {p, q}).2
      ⟨(hF t).1, (hF t).2.1, (hF t).2.2.1, ?_⟩, Plane.contMDiff_prod_of_contDiff hs, hF0, hF1⟩
    rw [Set.image_pair, (hF t).2.2.2.1, (hF t).2.2.2.2]

/-- Value: every mapping class of the plane marked at two distinct points `p` and `q` is trivial
or is the class of the half-turn exchanging `p` and `q`. -/
theorem mk_eq_one_or_eq_mk_subLeft {p q : ℂ} (hpq : p ≠ q)
    (a : Mod (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) {p, q}) :
    a = 1 ∨ a = QuotientGroup.mk ⟨Homeomorph.subLeft (p + q), subLeft_mem_diffeoGroup w p q⟩ := by
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨-, -, -, h4⟩ := (mem_diffeoGroup_plane_iff w f {p, q}).1 f.2
  have hfp : (f : ℂ ≃ₜ ℂ) p ∈ ({p, q} : Set ℂ) :=
    h4.subset (Set.mem_image_of_mem _ (Set.mem_insert p {q}))
  have hfq : (f : ℂ ≃ₜ ℂ) q ∈ ({p, q} : Set ℂ) :=
    h4.subset (Set.mem_image_of_mem _ (Set.mem_insert_of_mem p rfl))
  have hne : (f : ℂ ≃ₜ ℂ) p ≠ (f : ℂ ≃ₜ ℂ) q := fun h => hpq ((f : ℂ ≃ₜ ℂ).injective h)
  rcases hfp with hp | hp
  · left
    have hq : (f : ℂ ≃ₜ ℂ) q = q := by
      rcases hfq with hq | hq
      · exact absurd (hp.trans hq.symm) hne
      · exact hq
    exact (QuotientGroup.eq_one_iff _).2 ((mem_smoothIsotopicToOne_pair_iff w hpq f).2 ⟨hp, hq⟩)
  · right
    have hp' : (f : ℂ ≃ₜ ℂ) p = q := hp
    have hq : (f : ℂ ≃ₜ ℂ) q = p := by
      rcases hfq with hq | hq
      · exact hq
      · exact absurd (hp'.trans hq.symm) hne
    let h : diffeoGroup (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) {p, q} :=
      ⟨Homeomorph.subLeft (p + q), subLeft_mem_diffeoGroup w p q⟩
    have hhf : (QuotientGroup.mk (h * f) : Mod (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) {p, q})
        = 1 := by
      refine (QuotientGroup.eq_one_iff _).2
        ((mem_smoothIsotopicToOne_pair_iff w hpq (h * f)).2 ⟨?_, ?_⟩)
      · change p + q - (f : ℂ ≃ₜ ℂ) p = p
        rw [hp']
        ring
      · change p + q - (f : ℂ ≃ₜ ℂ) q = q
        rw [hq]
        ring
    have hh : h * h = 1 := by
      apply Subtype.ext
      ext z
      change p + q - (p + q - z) = z
      ring
    have h5 : (QuotientGroup.mk f : Mod (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) {p, q}) =
        QuotientGroup.mk (h * (h * f)) := by
      rw [← mul_assoc, hh, one_mul]
    rw [h5, QuotientGroup.mk_mul, hhf, mul_one]

/-- Value: the mapping class group of the plane marked at two distinct points has exactly two
elements, the trivial class and the class of the half-turn exchanging the marked points. -/
theorem card_mod_pair {p q : ℂ} (hpq : p ≠ q) :
    Nat.card (Mod (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) {p, q}) = 2 := by
  refine Nat.card_eq_two_iff.2 ⟨1, QuotientGroup.mk
    ⟨Homeomorph.subLeft (p + q), subLeft_mem_diffeoGroup w p q⟩,
    (mk_subLeft_ne_one w hpq _ rfl).symm, ?_⟩
  ext a
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
  exact mk_eq_one_or_eq_mk_subLeft w hpq a

/-- Value: the mapping class group of the plane marked at two distinct points `p` and `q` is
the symmetric group on the two marked points, through its action on them: the class of a
diffeomorphism `f` corresponds to the permutation `x ↦ f x` of `{p, q}`. -/
theorem exists_mulEquiv_perm_pair {p q : ℂ} (hpq : p ≠ q) :
    ∃ φ : Mod (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) {p, q} ≃* Equiv.Perm ({p, q} : Set ℂ),
      ∀ (f : diffeoGroup (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) {p, q})
        (x : ({p, q} : Set ℂ)), (φ (QuotientGroup.mk f) x : ℂ) = (f : ℂ ≃ₜ ℂ) x := by
  obtain ⟨φ, hφ⟩ := exists_monoidHom_perm_marked (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w)
    (Set.toFinite {p, q}).isDiscrete
  have hinj : Function.Injective φ := by
    refine (injective_iff_map_eq_one φ).2 fun a ha => ?_
    obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective a
    refine (QuotientGroup.eq_one_iff _).2 ((mem_smoothIsotopicToOne_pair_iff w hpq f).2 ⟨?_, ?_⟩)
    · have h := hφ f ⟨p, Set.mem_insert p {q}⟩
      rw [ha] at h
      exact h.symm
    · have h := hφ f ⟨q, Set.mem_insert_of_mem p rfl⟩
      rw [ha] at h
      exact h.symm
  have hcard : Nat.card (Equiv.Perm ({p, q} : Set ℂ)) = 2 := by
    rw [Nat.card_perm, Nat.card_coe_set_eq, Set.ncard_pair hpq]
    rfl
  have hbij : Function.Bijective φ :=
    hinj.bijective_of_nat_card_le (by rw [hcard, card_mod_pair w hpq])
  exact ⟨MulEquiv.ofBijective φ hbij, fun f x => hφ f x⟩

/-- For any finite set `P` of marked points of the plane, every permutation of `P` is induced by
a mapping class: the action of the mapping class group on the marked points is a surjection onto
the symmetric group on `P`.  Its kernel consists of the classes of the diffeomorphisms fixing
each marked point. -/
theorem exists_surjective_monoidHom_perm_marked {P : Set ℂ} (hP : P.Finite) :
    ∃ φ : Mod (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) P →* Equiv.Perm P,
      (∀ (f : diffeoGroup (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) P) (x : P),
        (φ (QuotientGroup.mk f) x : ℂ) = (f : ℂ ≃ₜ ℂ) x) ∧ Function.Surjective φ := by
  obtain ⟨φ, hφ⟩ := exists_monoidHom_perm_marked (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w)
    hP.isDiscrete
  refine ⟨φ, hφ, fun σ => ?_⟩
  have : Finite P := hP
  obtain ⟨h, hh, hσ⟩ := exists_mem_diffeoGroup_apply_tuple w (p := fun x : P => (x : ℂ))
    (q := fun x : P => (σ x : ℂ)) Subtype.val_injective
    (Subtype.val_injective.comp σ.injective)
  have hP' : h '' P = P := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hσ ⟨x, hx⟩]
      exact (σ ⟨x, hx⟩).2
    · intro hy
      refine ⟨σ.symm ⟨y, hy⟩, (σ.symm ⟨y, hy⟩).2, ?_⟩
      rw [hσ, Equiv.apply_symm_apply]
  refine ⟨QuotientGroup.mk ⟨h, hh.1, hP'⟩, Equiv.ext fun x => Subtype.ext ?_⟩
  rw [hφ]
  exact hσ x

/-- **Rotations.**  On the plane, a disc whose boundary circle is left free to turn, with marked
points at the origin and at the `n`-th roots of unity, the rotation by a primitive `n`-th root of
unity is a member, and its mapping class has order `n`. -/
theorem exists_orderOf_mk_rotation {n : ℕ} (hn : n ≠ 0) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) :
    ∃ f : diffeoGroup (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) (insert 0 {z : ℂ | z ^ n = 1}),
      (∀ z, (f : ℂ ≃ₜ ℂ) z = ζ * z) ∧
        orderOf (QuotientGroup.mk f : Mod (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) _) = n := by
  let a : Circle := ⟨ζ, mem_sphere_zero_iff_norm.2
    (Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one hn)⟩
  have hf : (rotation a).toHomeomorph ∈ diffeoGroup (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w)
      (insert 0 {z : ℂ | z ^ n = 1}) := by
    refine (mem_diffeoGroup_plane_iff w _ _).2 ⟨(rotation a).toContinuousLinearEquiv.contDiff,
      (rotation a).toContinuousLinearEquiv.symm.contDiff, fun z => ?_, ?_⟩
    · rw [show fderiv ℝ (rotation a).toHomeomorph z = _ from
        (rotation a).toContinuousLinearEquiv.fderiv]
      exact (det_rotation a).symm ▸ one_pos
    · have h : (rotation a).toHomeomorph ⁻¹' (insert 0 {z : ℂ | z ^ n = 1}) =
          insert 0 {z : ℂ | z ^ n = 1} := Set.ext fun z => by
        change ζ * z = 0 ∨ (ζ * z) ^ n = 1 ↔ _
        simp [hζ.ne_zero hn, mul_pow, hζ.pow_eq_one]
      conv_lhs => rw [← h]
      exact Set.image_preimage_eq _ (rotation a).toHomeomorph.surjective
  let f : diffeoGroup (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) (insert 0 {z : ℂ | z ^ n = 1}) :=
    ⟨_, hf⟩
  have hpow (m : ℕ) (z : ℂ) : ((f ^ m : diffeoGroup _ _) : ℂ ≃ₜ ℂ) z = ζ ^ m * z := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', pow_succ', mul_assoc, ← ih]
      rfl
  refine ⟨f, fun z => rfl, (orderOf_eq_iff (Nat.pos_of_ne_zero hn)).2 ⟨?_, fun m hm h0 h => ?_⟩⟩
  · rw [← QuotientGroup.mk_pow, show f ^ n = 1 from Subtype.ext (Homeomorph.ext fun z => by
      rw [hpow, hζ.pow_eq_one, one_mul]
      rfl)]
    rfl
  · rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at h
    have hfin : (insert 0 {z : ℂ | z ^ n = 1}).Finite :=
      ((Polynomial.nthRootsFinset n (1 : ℂ)).finite_toSet.subset fun z hz =>
        (Polynomial.mem_nthRootsFinset (Nat.pos_of_ne_zero hn) _).2 hz).insert 0
    have h1 := apply_eq_of_mem_smoothIsotopicToOne _ hfin.isDiscrete h
      (Set.mem_insert_of_mem 0 (one_pow n : (1 : ℂ) ∈ {z : ℂ | z ^ n = 1}))
    rw [hpow, mul_one] at h1
    exact hζ.pow_ne_one_of_pos_of_lt h0.ne' hm h1

end Plane

section HalfPlane

variable (w' : Orientation ℝ (EuclideanSpace ℝ (Fin 2))
  (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))))

/-- On the closed half-plane, a translation along the boundary line is smooth with smooth
inverse and preserves orientation. -/
theorem shift_mem_orientationPreserving {v : EuclideanSpace ℝ (Fin 2)} (hv : v 0 = 0) :
    HalfSpace.shift v hv ∈ orientationPreserving (Manifold.Orientation.ofModel (𝓡∂ 2) w') :=
  ⟨HalfSpace.contMDiff_shift v hv, HalfSpace.contMDiff_shift_symm v hv,
    HalfSpace.preserves_shift v hv w'⟩

/-- On the closed half-plane, a non-trivial translation along the boundary line is not in the
group, whatever the marked points: it moves the boundary points, which must stay fixed. -/
theorem shift_notMem_diffeoGroup {v : EuclideanSpace ℝ (Fin 2)} (hv : v 0 = 0) (hv' : v ≠ 0)
    (P : Set (EuclideanHalfSpace 2)) :
    HalfSpace.shift v hv ∉ diffeoGroup (Manifold.Orientation.ofModel (𝓡∂ 2) w') P := by
  rintro ⟨⟨-, h⟩, -⟩
  have h0 : (⟨0, le_refl _⟩ : EuclideanHalfSpace 2) ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) :=
    (HalfSpace.mem_boundary_iff _).2 rfl
  have h1 := congrArg Subtype.val (h _ h0)
  rw [HalfSpace.shift_apply_val] at h1
  exact hv' (by simpa using h1)

/-- A member on a surface with boundary: for every vector `d` with `0 < 1 + d 0` the shear
`y ↦ y + y 0 • d` of the closed half-plane `y 0 ≥ 0` belongs to the group.  It fixes every
boundary point, and it is not the identity when `d ≠ 0`. -/
theorem exists_mem_diffeoGroup_shear (d : EuclideanSpace ℝ (Fin 2)) (hd : 0 < 1 + d 0) :
    ∃ g ∈ diffeoGroup (Manifold.Orientation.ofModel (𝓡∂ 2) w') ∅,
      ∀ x : EuclideanHalfSpace 2, (g x).1 = x.1 + x.1 0 • d :=
  ⟨HalfSpace.shearHomeomorph d hd,
    ⟨⟨HalfSpace.contMDiff_preserves_shearHomeomorph w' d hd,
      fun _ hx => HalfSpace.shearHomeomorph_apply_of_mem_boundary d hd hx⟩, Set.image_empty _⟩,
    fun x => HalfSpace.shearHomeomorph_apply_val d hd x⟩

/-- The smooth Alexander trick: every member of the group of the closed half-plane, that is
every orientation-preserving diffeomorphism fixing the boundary line pointwise, is smoothly
isotopic to the identity through the group. -/
theorem smoothIsotopicToOne_halfPlane :
    smoothIsotopicToOne (Manifold.Orientation.ofModel (𝓡∂ 2) w') ∅ = ⊤ := by
  refine eq_top_iff.2 fun f _ => ?_
  obtain ⟨⟨⟨h1, h2, h3⟩, h4⟩, -⟩ := f.2
  obtain ⟨F, hF, hs, hF0, hF1⟩ := HalfSpace.exists_smooth_isotopy_refl w'
    (f : EuclideanHalfSpace 2 ≃ₜ EuclideanHalfSpace 2) h1 h2 h3 fun x hx => h4 x hx
  exact ⟨F, fun t => ⟨⟨⟨(hF t).1, (hF t).2.1, (hF t).2.2.1⟩, (hF t).2.2.2⟩, Set.image_empty _⟩,
    hs, hF0, hF1⟩

/-- Value: the mapping class group of the closed half-plane is trivial. -/
theorem subsingleton_mod_halfPlane :
    Subsingleton (Mod (Manifold.Orientation.ofModel (𝓡∂ 2) w') ∅) := by
  have key : ∀ a : Mod (Manifold.Orientation.ofModel (𝓡∂ 2) w') ∅, a = 1 := by
    intro a
    obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective a
    refine (QuotientGroup.eq_one_iff _).2 ?_
    rw [smoothIsotopicToOne_halfPlane]
    exact Subgroup.mem_top f
  exact ⟨fun a b => (key a).trans (key b).symm⟩

end HalfPlane

section Torus

variable (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle))

/-- The homeomorphism `(z, w) ↦ (z ^ A 0 0 * w ^ A 0 1, z ^ A 1 0 * w ^ A 1 1)` of the torus
attached to an integer matrix `A` of determinant `1` is smooth with smooth inverse and preserves
every orientation of the torus. -/
private theorem monomialHomeo_mem (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    Torus.monomialHomeo (Matrix.SpecialLinearGroup.toGL A) ∈ orientationPreserving o := by
  have hdet : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 := by
    rw [← Matrix.det_fin_two]
    exact A.det_coe
  refine ⟨Torus.contMDiff_linMap _ _ _ _, ?_, Torus.linMap_preserves o hdet⟩
  have h : (Torus.monomialHomeo (Matrix.SpecialLinearGroup.toGL A)).symm =
      Torus.monomialHomeo (Matrix.SpecialLinearGroup.toGL A)⁻¹ := by
    rw [map_inv]
    rfl
  rw [h]
  exact Torus.contMDiff_linMap _ _ _ _

/-- Value on the torus `Circle × Circle`, a closed surface of genus one: the linear maps
`(z, w) ↦ (z ^ A 0 0 * w ^ A 0 1, z ^ A 1 0 * w ^ A 1 1)` of the integer matrices `A` of
determinant `1` are members of the group, for every orientation of the torus, and their mapping
classes form a copy of `SL(2, ℤ)` in the mapping class group: different matrices act
differently on the classes of loops, so their maps are not isotopic. -/
theorem exists_injective_monoidHom_torus :
    ∃ φ : Matrix.SpecialLinearGroup (Fin 2) ℤ →* Mod o (∅ : Set (Circle × Circle)),
      Function.Injective φ ∧ ∀ A : Matrix.SpecialLinearGroup (Fin 2) ℤ,
        (∃ g ∈ diffeoGroup o (∅ : Set (Circle × Circle)), ∀ z w : Circle,
          g (z, w) = (z ^ A.1 0 0 * w ^ A.1 0 1, z ^ A.1 1 0 * w ^ A.1 1 1)) ∧
        ∀ g : diffeoGroup o (∅ : Set (Circle × Circle)),
          (∀ z w : Circle, (g : Circle × Circle ≃ₜ Circle × Circle) (z, w) =
            (z ^ A.1 0 0 * w ^ A.1 0 1, z ^ A.1 1 0 * w ^ A.1 1 1)) →
          φ A = QuotientGroup.mk g := by
  have hmem : ∀ A : Matrix.SpecialLinearGroup (Fin 2) ℤ,
      (Torus.monomialHomeo.comp Matrix.SpecialLinearGroup.toGL) A ∈
        diffeoGroup o (∅ : Set (Circle × Circle)) := fun A =>
    ⟨⟨monomialHomeo_mem o A, fun x hx => by
      rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
      exact hx.elim⟩, Set.image_empty _⟩
  refine ⟨(QuotientGroup.mk' _).comp
    ((Torus.monomialHomeo.comp Matrix.SpecialLinearGroup.toGL).codRestrict _ hmem), ?_,
    fun A => ⟨⟨_, hmem A, fun z w => rfl⟩, fun g hg => ?_⟩⟩
  · intro A B h
    obtain ⟨F⟩ := (Mod.mk_eq_mk_iff.1 h).isotopicThrough
    exact Subtype.ext (Torus.monomialMap_homotopic_iff.1 ⟨F.toHomotopy⟩)
  · exact congrArg _ (Subtype.ext (Homeomorph.ext fun x => (hg x.1 x.2).symm))

/-- A member on a closed surface: on the torus every integer matrix with rows `(a, b)`, `(c, d)`
and determinant `1` gives the member `(z, w) ↦ (z ^ a * w ^ b, z ^ c * w ^ d)` of the group. -/
theorem exists_mem_diffeoGroup_torus {a b c d : ℤ} (h : a * d - b * c = 1) :
    ∃ g ∈ diffeoGroup o (∅ : Set (Circle × Circle)),
      ∀ z w : Circle, g (z, w) = (z ^ a * w ^ b, z ^ c * w ^ d) := by
  obtain ⟨φ, -, hφ⟩ := exists_injective_monoidHom_torus o
  obtain ⟨g, hg, hgf⟩ := (hφ (⟨!![a, b; c, d], by rw [Matrix.det_fin_two_of, h]⟩ :
    Matrix.SpecialLinearGroup (Fin 2) ℤ)).1
  exact ⟨g, hg, fun z w => (hgf z w).trans (by simp)⟩

/-- Mapping classes of the torus are told apart by their action on loops: the linear maps of two
matrices of `SL(2, ℤ)` have the same mapping class only if the matrices are equal. -/
theorem mk_eq_mk_torus_iff (A B : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (f g : diffeoGroup o (∅ : Set (Circle × Circle)))
    (hf : ∀ z w : Circle, (f : Circle × Circle ≃ₜ Circle × Circle) (z, w) =
      (z ^ A.1 0 0 * w ^ A.1 0 1, z ^ A.1 1 0 * w ^ A.1 1 1))
    (hg : ∀ z w : Circle, (g : Circle × Circle ≃ₜ Circle × Circle) (z, w) =
      (z ^ B.1 0 0 * w ^ B.1 0 1, z ^ B.1 1 0 * w ^ B.1 1 1))
    (a b : Mod o (∅ : Set (Circle × Circle))) (ha : a = QuotientGroup.mk f)
    (hb : b = QuotientGroup.mk g) : a = b ↔ A = B := by
  obtain ⟨φ, hφ, h⟩ := exists_injective_monoidHom_torus o
  rw [ha, hb, ← (h A).2 f hf, ← (h B).2 g hg]
  exact hφ.eq_iff

/-- The matrix of the Dehn twist `(z, w) ↦ (z * w, w)`. -/
private def twistMatrix : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩

/-- The matrix of the quarter turn `(z, w) ↦ (w⁻¹, z)`. -/
private def turnMatrix : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩

/-- The powers of the matrix of the Dehn twist. -/
private theorem twistMatrix_pow (k : ℕ) : (twistMatrix ^ k).1 = !![1, (k : ℤ); 0, 1] := by
  induction k with
  | zero =>
    rw [pow_zero, Matrix.SpecialLinearGroup.coe_one, Matrix.one_fin_two]
    simp
  | succ k ih =>
    rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih]
    simp [twistMatrix, add_comm]

/-- The Dehn twist `(z, w) ↦ (z * w, w)` of the torus along the circle `w = 1` has infinite
order in the mapping class group. -/
theorem not_isOfFinOrder_mk_dehnTwist (t : diffeoGroup o (∅ : Set (Circle × Circle)))
    (ht : ∀ z w : Circle, (t : Circle × Circle ≃ₜ Circle × Circle) (z, w) = (z * w, w))
    (a : Mod o (∅ : Set (Circle × Circle))) (ha : a = QuotientGroup.mk t) :
    ¬ IsOfFinOrder a := by
  obtain ⟨φ, hφ, h⟩ := exists_injective_monoidHom_torus o
  have e : a = φ twistMatrix :=
    ha.trans ((h twistMatrix).2 t fun z w => by rw [ht]; simp [twistMatrix]).symm
  rw [e, isOfFinOrder_iff_pow_eq_one]
  rintro ⟨k, hk, h1⟩
  rw [← map_pow, ← map_one φ] at h1
  have h2 := congrArg (fun A : Matrix.SpecialLinearGroup (Fin 2) ℤ => A.1 0 1) (hφ h1)
  simp only [twistMatrix_pow, Matrix.SpecialLinearGroup.coe_one] at h2
  simp at h2
  exact hk.ne' h2

/-- The relations of `SL(2, ℤ)` hold in the mapping class group of the torus: for the classes
`a` of the Dehn twist `(z, w) ↦ (z * w, w)` and `b` of the quarter turn `(z, w) ↦ (w⁻¹, z)`,
`b ^ 4 = 1` and `(a * b) ^ 3 = b ^ 2`; and `b` has order exactly four. -/
theorem mk_quarterTurn_pow_four (t s : diffeoGroup o (∅ : Set (Circle × Circle)))
    (ht : ∀ z w : Circle, (t : Circle × Circle ≃ₜ Circle × Circle) (z, w) = (z * w, w))
    (hs : ∀ z w : Circle, (s : Circle × Circle ≃ₜ Circle × Circle) (z, w) = (w⁻¹, z))
    (a b : Mod o (∅ : Set (Circle × Circle))) (ha : a = QuotientGroup.mk t)
    (hb : b = QuotientGroup.mk s) : b ^ 4 = 1 ∧ (a * b) ^ 3 = b ^ 2 ∧ orderOf b = 4 := by
  obtain ⟨φ, hφ, h⟩ := exists_injective_monoidHom_torus o
  have ea : a = φ twistMatrix :=
    ha.trans ((h twistMatrix).2 t fun z w => by rw [ht]; simp [twistMatrix]).symm
  have eb : b = φ turnMatrix :=
    hb.trans ((h turnMatrix).2 s fun z w => by rw [hs]; simp [turnMatrix]).symm
  have h4 : turnMatrix ^ 4 = 1 := by decide
  have h2 : turnMatrix ^ 2 ≠ 1 := by decide
  have h3 : (twistMatrix * turnMatrix) ^ 3 = turnMatrix ^ 2 := by decide
  rw [ea, eb]
  refine ⟨by rw [← map_pow, h4, map_one], by rw [← map_mul, ← map_pow, h3, map_pow], ?_⟩
  rw [orderOf_injective φ hφ]
  exact orderOf_eq_prime_pow (p := 2) (n := 1) (by simpa using h2) (by simpa using h4)

/-- The tests on the torus are not vacuous: the torus carries the product
`Surface.torusOrientation` of the counterclockwise orientations of its two circles, and its
mapping class group for this orientation contains a class of infinite order, that of the Dehn
twist `(z, w) ↦ (z * w, w)`. -/
theorem exists_not_isOfFinOrder_mod_torus :
    ∃ a : Mod torusOrientation (∅ : Set (Circle × Circle)), ¬ IsOfFinOrder a := by
  obtain ⟨f, hf, hfz⟩ := exists_mem_diffeoGroup_torus torusOrientation
    (a := 1) (b := 1) (c := 0) (d := 1) (by norm_num)
  exact ⟨QuotientGroup.mk ⟨f, hf⟩, not_isOfFinOrder_mk_dehnTwist torusOrientation ⟨f, hf⟩
    (fun z w => by simpa using hfz z w) _ rfl⟩

end Torus

section Closed

/-- A homeomorphism of the standard surface given by the formula of the half turn is the half
turn. -/
private theorem eq_standardHalfTurn {g : ℕ} {f : standard g ≃ₜ standard g}
    (hf : ∀ x : standard g, (f x : EuclideanSpace ℝ (Fin 3)) = !₂[x.1 0, -x.1 1, -x.1 2]) :
    f = standardHalfTurn g :=
  Homeomorph.ext fun x => Subtype.ext ((hf x).trans (standardHalfTurn_val g x).symm)

/-- A member on the closed surface of every genus: the half turn `(x, y, z) ↦ (x, -y, -z)` of
the standard surface of genus `g` in `ℝ³` about the axis through its holes belongs to the
group. -/
theorem exists_mem_diffeoGroup_halfTurn (g : ℕ) :
    ∃ f ∈ diffeoGroup (standardOrientation g) (∅ : Set (standard g)),
      ∀ x : standard g, (f x : EuclideanSpace ℝ (Fin 3)) = !₂[x.1 0, -x.1 1, -x.1 2] :=
  ⟨standardHalfTurn g, ⟨⟨⟨contMDiff_standardHalfTurn g, contMDiff_standardHalfTurn_symm g,
    preserves_standardHalfTurn g⟩, fun x hx => by
      rw [boundary_standard] at hx
      exact hx.elim⟩, Set.image_empty _⟩, standardHalfTurn_val g⟩

/-- A diffeomorphism of a closed surface outside the group: the reflection
`(x, y, z) ↦ (x, y, -z)` of the standard surface of genus `g`, which exchanges its two sheets,
reverses the orientation. -/
theorem mirror_notMem_diffeoGroup (g : ℕ) (f : standard g ≃ₜ standard g)
    (hf : ∀ x : standard g, (f x : EuclideanSpace ℝ (Fin 3)) = !₂[x.1 0, x.1 1, -x.1 2]) :
    f ∉ diffeoGroup (standardOrientation g) (∅ : Set (standard g)) := by
  have e : f = standardMirror g :=
    Homeomorph.ext fun x => Subtype.ext ((hf x).trans (standardMirror_val g x).symm)
  rw [e]
  exact fun h => not_preserves_standardMirror g h.1.1.2.2

/-- Value on the closed surface of genus `g ≥ 1`: the mapping class of the half turn
`(x, y, z) ↦ (x, -y, -z)` has order two.  The half turn is an involution, and it is not
isotopic to the identity because it reverses the circle around a hole. -/
theorem orderOf_mk_halfTurn {g : ℕ} (hg : 1 ≤ g)
    (f : diffeoGroup (standardOrientation g) (∅ : Set (standard g)))
    (hf : ∀ x : standard g, ((f : standard g ≃ₜ standard g) x : EuclideanSpace ℝ (Fin 3)) =
      !₂[x.1 0, -x.1 1, -x.1 2])
    (a : Mod (standardOrientation g) (∅ : Set (standard g))) (ha : a = QuotientGroup.mk f) :
    orderOf a = 2 := by
  have e : (f : standard g ≃ₜ standard g) = standardHalfTurn g := eq_standardHalfTurn hf
  have h2 : f ^ 2 = 1 := by
    refine Subtype.ext (Homeomorph.ext fun x => ?_)
    rw [SubgroupClass.coe_pow, e, pow_two]
    exact standardHalfTurn_standardHalfTurn g x
  have h1 : a ≠ 1 := by
    rw [ha]
    intro h
    obtain ⟨F⟩ := (mem_smoothIsotopicToOne.1 ((QuotientGroup.eq_one_iff f).1 h)).isotopicThrough
    refine not_homotopic_standardHalfTurn hg ?_
    rw [← e]
    exact ⟨F.toHomotopy⟩
  have h3 : a ^ 2 = 1 := by rw [ha, ← QuotientGroup.mk_pow, h2, QuotientGroup.mk_one]
  exact orderOf_eq_prime h3 h1

/-- On the sphere, the standard surface of genus `0`, the same half turn is isotopic to the
identity through rotations, so its mapping class is trivial. -/
theorem mk_halfTurn_sphere_eq_one
    (f : diffeoGroup (standardOrientation 0) (∅ : Set (standard 0)))
    (hf : ∀ x : standard 0, ((f : standard 0 ≃ₜ standard 0) x : EuclideanSpace ℝ (Fin 3)) =
      !₂[x.1 0, -x.1 1, -x.1 2])
    (a : Mod (standardOrientation 0) (∅ : Set (standard 0))) (ha : a = QuotientGroup.mk f) :
    a = 1 := by
  have e : (f : standard 0 ≃ₜ standard 0) = standardHalfTurn 0 := eq_standardHalfTurn hf
  obtain ⟨F, hF, hs, h0, h1⟩ := exists_smooth_isotopy_standardHalfTurn_zero
  rw [ha]
  refine (QuotientGroup.eq_one_iff f).2 (mem_smoothIsotopicToOne.2 ⟨F, fun t => ?_, hs, ?_, h1⟩)
  · exact ⟨⟨hF t, fun x hx => by
      rw [boundary_standard] at hx
      exact hx.elim⟩, Set.image_empty _⟩
  · rw [h0, e]

end Closed

section Disc

open Manifold.ClosedBallTwist

/-- On the closed unit disc, a compact surface with one boundary circle, with its standard
orientation, the twist about a circle parallel to the boundary is a member of the group: the
circle of radius `r` is rotated by the angle `2π ρ(r²)`, where `ρ(u)` is `1` for `u ≤ 1 / 3` and
`0` for `u ≥ 2 / 3`, so the inner disc makes one full turn and the boundary circle stays
fixed. -/
theorem exists_mem_diffeoGroup_discTwist :
    ∃ t ∈ diffeoGroup (Manifold.ClosedBall.orientation 2) (∅ : Set (Manifold.ClosedBall 2)),
      ∀ x : Manifold.ClosedBall 2, (t x).val =
        !₂[Real.cos (2 * Real.pi * Real.smoothTransition (2 - 3 * ‖x.val‖ ^ 2)) * x.val 0 -
            Real.sin (2 * Real.pi * Real.smoothTransition (2 - 3 * ‖x.val‖ ^ 2)) * x.val 1,
          Real.sin (2 * Real.pi * Real.smoothTransition (2 - 3 * ‖x.val‖ ^ 2)) * x.val 0 +
            Real.cos (2 * Real.pi * Real.smoothTransition (2 - 3 * ‖x.val‖ ^ 2)) * x.val 1] := by
  refine ⟨twist 1, ⟨⟨⟨contMDiff_twist 1, contMDiff_twist_symm 1,
    twist_preserves _ 1⟩, fun x hx => twist_apply_of_mem_boundary 1 hx⟩,
    Set.image_empty _⟩, fun x => ?_⟩
  rw [twist_val]
  unfold planeTwist rot profile
  rw [mul_one]

/-- Value on the closed unit disc: the twist about a circle parallel to the boundary is not the
identity map, it is the half turn `x ↦ -x` on the circle of radius `1 / √2`, but its mapping
class is trivial.  The twists by `1 - t` turns form an isotopy to the identity which rotates
the inner disc back and fixes the boundary circle pointwise; on the annulus, where the inner
disc is missing, no such isotopy exists. -/
theorem mk_discTwist_eq_one
    (t : diffeoGroup (Manifold.ClosedBall.orientation 2) (∅ : Set (Manifold.ClosedBall 2)))
    (ht : ∀ x : Manifold.ClosedBall 2,
      ((t : Manifold.ClosedBall 2 ≃ₜ Manifold.ClosedBall 2) x).val =
        !₂[Real.cos (2 * Real.pi * Real.smoothTransition (2 - 3 * ‖x.val‖ ^ 2)) * x.val 0 -
            Real.sin (2 * Real.pi * Real.smoothTransition (2 - 3 * ‖x.val‖ ^ 2)) * x.val 1,
          Real.sin (2 * Real.pi * Real.smoothTransition (2 - 3 * ‖x.val‖ ^ 2)) * x.val 0 +
            Real.cos (2 * Real.pi * Real.smoothTransition (2 - 3 * ‖x.val‖ ^ 2)) * x.val 1]) :
    (∀ x : Manifold.ClosedBall 2, ‖x.val‖ ^ 2 = 1 / 2 →
        ((t : Manifold.ClosedBall 2 ≃ₜ Manifold.ClosedBall 2) x).val = -x.val) ∧
      (QuotientGroup.mk t : Mod (Manifold.ClosedBall.orientation 2) ∅) = 1 := by
  have e : (t : Manifold.ClosedBall 2 ≃ₜ Manifold.ClosedBall 2) = twist 1 := by
    refine Homeomorph.ext fun x => Manifold.ClosedBall.ext ?_
    rw [ht x, twist_val]
    unfold planeTwist rot profile
    rw [mul_one]
  refine ⟨fun x hx => ?_, ?_⟩
  · rw [e, twist_val, planeTwist_one_of_eq hx]
  · refine (QuotientGroup.eq_one_iff t).2 (mem_smoothIsotopicToOne.2
      ⟨fun r => twist (1 - r), fun r => ⟨⟨⟨contMDiff_twist _,
        contMDiff_twist_symm _, twist_preserves _ _⟩,
        fun x hx => twist_apply_of_mem_boundary _ hx⟩, Set.image_empty _⟩, ?_, ?_, ?_⟩)
    · have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, ℝ) ∞
          (fun p : ℝ × Manifold.ClosedBall 2 => 1 - p.1) :=
        (contDiff_const.sub contDiff_id).contMDiff.comp contMDiff_fst
      have h2 := contMDiff_twist_joint.comp (h1.prodMk contMDiff_snd)
      exact h2
    · rw [e]
      simp
    · simp [twist_zero]

/-- A rotation of the closed unit disc moves boundary points, so it is outside the group. -/
theorem rotation_notMem_diffeoGroup {t : ℝ} {f : Manifold.ClosedBall 2 ≃ₜ Manifold.ClosedBall 2}
    (hf : ∀ x : Manifold.ClosedBall 2, (f x).val =
      !₂[Real.cos t * x.val 0 - Real.sin t * x.val 1,
        Real.sin t * x.val 0 + Real.cos t * x.val 1]) (h1 : f ≠ 1)
    (P : Set (Manifold.ClosedBall 2)) : f ∉ diffeoGroup (Manifold.ClosedBall.orientation 2) P := by
  intro h
  let x : Manifold.ClosedBall 2 := Manifold.ClosedBall.mk !₂[1, 0] (by
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_one]
    norm_num)
  have hx : f x = x := h.1.2 x (by
    rw [Manifold.ClosedBall.boundary_eq]
    change ‖!₂[(1 : ℝ), 0]‖ = 1
    simp [EuclideanSpace.norm_eq])
  have h2 := (hf x).symm.trans (congrArg Manifold.ClosedBall.val hx)
  have hc : Real.cos t = 1 := by simpa [x] using congrArg (· 0) h2
  have hs : Real.sin t = 0 := by simpa [x] using congrArg (· 1) h2
  refine h1 (Homeomorph.ext fun y => Manifold.ClosedBall.ext ((hf y).trans ?_))
  rw [hc, hs]
  ext i
  fin_cases i <;> simp

/-- **Rotations of a disc with a fixed boundary circle.**  On the closed unit disc with marked
points at the corners of a regular `n`-gon of radius `1 / 2` there is a member that rotates the
inner disc by `1 / n` turn, and the powers of its mapping class before the `n`-th are not
trivial. -/
theorem exists_mk_discRotation {n : ℕ} (hn : n ≠ 0) :
    ∃ f : diffeoGroup (Manifold.ClosedBall.orientation 2)
        {x | (2 * ⟨x.val 0, x.val 1⟩ : ℂ) ^ n = 1},
      (∀ x : Manifold.ClosedBall 2, ‖x.val‖ ^ 2 ≤ 1 / 3 →
        ((f : Manifold.ClosedBall 2 ≃ₜ Manifold.ClosedBall 2) x).val =
          !₂[Real.cos (2 * Real.pi / n) * x.val 0 - Real.sin (2 * Real.pi / n) * x.val 1,
            Real.sin (2 * Real.pi / n) * x.val 0 + Real.cos (2 * Real.pi / n) * x.val 1]) ∧
      ∀ k : ℕ, (QuotientGroup.mk f : Mod (Manifold.ClosedBall.orientation 2) _) ^ k = 1 →
        n ∣ k := by
  let c (x : Manifold.ClosedBall 2) : ℂ := ⟨x.val 0, x.val 1⟩
  let P : Set (Manifold.ClosedBall 2) := {x | (2 * c x) ^ n = 1}
  let f : Manifold.ClosedBall 2 ≃ₜ Manifold.ClosedBall 2 := twist (1 / n)
  have hle {x} (hx : x ∈ P) : ‖x.val‖ ^ 2 ≤ 1 / 3 := by
    have h := Complex.norm_eq_one_of_pow_eq_one hx hn
    rw [norm_mul, Complex.norm_ofNat] at h
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have h1 := Complex.sq_norm (c x)
    rw [Complex.normSq_apply] at h1
    simp only [Real.norm_eq_abs, sq_abs]
    change ‖c x‖ ^ 2 = x.val 0 * x.val 0 + x.val 1 * x.val 1 at h1
    nlinarith
  have hf {x : Manifold.ClosedBall 2} (hx : ‖x.val‖ ^ 2 ≤ 1 / 3) :
      (f x).val = rot (2 * Real.pi / n) x.val := by
    rw [twist_val, planeTwist_of_le _ hx, mul_one_div]
  have hexp (t : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
      (⟨rot t v 0, rot t v 1⟩ : ℂ) = Complex.exp (t * Complex.I) * ⟨v 0, v 1⟩ := by
    apply Complex.ext
    · simp [rot, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    · simp [rot, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, add_comm]
  have hfc {x : Manifold.ClosedBall 2} (hx : ‖x.val‖ ^ 2 ≤ 1 / 3) :
      c (f x) = Complex.exp (2 * Real.pi * Complex.I / n) * c x := by
    simp only [c]
    rw [hf hx, hexp]
    congr 2
    push_cast
    ring
  have hfn (x) : ‖(f x).val‖ = ‖x.val‖ := norm_planeTwist _ _
  have hζ := Complex.isPrimitiveRoot_exp n hn
  have hP : f ⁻¹' P = P := by
    have h (x) (hx : ‖x.val‖ ^ 2 ≤ 1 / 3) : f x ∈ P ↔ x ∈ P := by
      change (2 * c (f x)) ^ n = 1 ↔ (2 * c x) ^ n = 1
      rw [hfc hx, mul_left_comm, mul_pow, hζ.pow_eq_one, one_mul]
    exact Set.ext fun x => ⟨fun hx => (h x (hfn x ▸ hle hx)).1 hx, fun hx => (h x (hle hx)).2 hx⟩
  have hfP : f ∈ diffeoGroup (Manifold.ClosedBall.orientation 2) P := by
    refine ⟨⟨⟨contMDiff_twist _, contMDiff_twist_symm _, twist_preserves _ _⟩,
      fun x hx => twist_apply_of_mem_boundary _ hx⟩, ?_⟩
    change f '' P = P
    conv_lhs => rw [← hP]
    exact Set.image_preimage_eq _ f.surjective
  refine ⟨⟨f, hfP⟩, fun x hx => hf hx, fun k hk => ?_⟩
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hk
  have hfin : P.Finite := by
    refine Set.Finite.preimage (f := fun x => 2 * c x) (s := {z : ℂ | z ^ n = 1})
      (fun x _ y _ h => Manifold.ClosedBall.ext ?_) ?_
    · have h' : c x = c y := mul_left_cancel₀ two_ne_zero h
      ext i
      fin_cases i
      exacts [congrArg Complex.re h', congrArg Complex.im h']
    · exact (Polynomial.nthRootsFinset n (1 : ℂ)).finite_toSet.subset fun z hz =>
        (Polynomial.mem_nthRootsFinset (Nat.pos_of_ne_zero hn) _).2 hz
  have hpow (m : ℕ) {x : Manifold.ClosedBall 2} (hx : ‖x.val‖ ^ 2 ≤ 1 / 3) :
      ‖((f ^ m) x).val‖ ^ 2 ≤ 1 / 3 ∧
        c ((f ^ m) x) = Complex.exp (2 * Real.pi * Complex.I / n) ^ m * c x := by
    induction m with
    | zero => simpa using hx
    | succ m ih =>
      rw [show (f ^ (m + 1)) x = f ((f ^ m) x) by rw [pow_succ']; rfl, hfn, hfc ih.1, ih.2,
        pow_succ' (Complex.exp _)]
      exact ⟨ih.1, (mul_assoc _ _ _).symm⟩
  let x : Manifold.ClosedBall 2 := Manifold.ClosedBall.mk !₂[1 / 2, 0] (by
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_one]
    norm_num)
  have hx : c x = 1 / 2 := by apply Complex.ext <;> simp [c, x]
  have hxP : x ∈ P := by
    change (2 * c x) ^ n = 1
    rw [hx, mul_one_div_cancel two_ne_zero, one_pow]
  have h := (hpow k (hle hxP)).2
  rw [show (f ^ k) x = x from apply_eq_of_mem_smoothIsotopicToOne _ hfin.isDiscrete hk hxP, hx] at h
  exact (hζ.pow_eq_one_iff_dvd k).1 (by simpa using h.symm)

end Disc

section MarkedDisc

open Manifold Manifold3 Metric

variable (o : Manifold.Orientation (𝓡∂ 2) (Manifold.ClosedBall 2)) (n : ℕ)
  {Q : Set (Manifold.ClosedBall 2)}
  (hQ : ∀ x, x ∈ Q ↔ ∃ j : Fin n, x.val = !₂[(2 * (j : ℝ) + 1 - n) / (n + 1), 0])

include hQ

/-- The disc braid group as the mapping class group of the disc with `n` marked points: for
marked points `((2 j + 1 - n) / (n + 1), 0)` forgetting smoothness is a homomorphism from
`Surface.Mod` onto the group of isotopy classes of homeomorphisms of the punctured disc that fix
the boundary circle, and the class of each standard half twist is the image of a smooth class. -/
theorem exists_surjective_monoidHom_discBraidGroup :
    ∃ ψ : Mod o Q →* Braid.DiscBraidGroup (Braid.standardPunctures n), Function.Surjective ψ ∧
      (∀ (f : diffeoGroup o Q) (g : Braid.discHomeoGroup (Braid.standardPunctures n)),
        (∀ z, SolidTorus.complexDisc ((g : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1) z) =
          (f : Manifold.ClosedBall 2 ≃ₜ Manifold.ClosedBall 2) (SolidTorus.complexDisc z)) →
          ψ (QuotientGroup.mk f) = QuotientGroup.mk g) ∧
      ∀ i : Fin (n - 1), ∃ f : diffeoGroup o Q,
        ψ (QuotientGroup.mk f) = QuotientGroup.mk (Braid.halfTwist n i) := by
  have h : Q = DiscHalfTwist.marks n :=
    Set.ext fun x => (hQ x).trans DiscHalfTwist.mem_marks_iff.symm
  subst h
  exact DiscHalfTwist.exists_monoidHom_discBraidGroup o n

/-- Value: for `n ≥ 2` marked points the mapping class group of the disc maps onto `ℤ`. -/
theorem exists_surjective_monoidHom_int_disc (hn : 2 ≤ n) :
    ∃ w : Mod o Q →* Multiplicative ℤ, Function.Surjective w := by
  obtain ⟨ψ, -, -, hhalf⟩ := exists_surjective_monoidHom_discBraidGroup o n hQ
  obtain ⟨f, hf⟩ := hhalf ⟨0, by omega⟩
  refine ⟨(Braid.discWinding (Braid.standardPunctures n)).comp ψ, fun k =>
    ⟨(QuotientGroup.mk f : Mod o Q) ^ Multiplicative.toAdd k, ?_⟩⟩
  rw [map_zpow, MonoidHom.comp_apply, hf, Braid.HalfTwistSanity.discWinding_halfTwist,
    ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]

/-- Value: for `n ≥ 2` marked points the mapping class group of the disc is infinite, and some
class has infinite order. -/
theorem infinite_mod_disc_marked (hn : 2 ≤ n) :
    Infinite (Mod o Q) ∧ ∃ a : Mod o Q, ¬ IsOfFinOrder a := by
  obtain ⟨w, hw⟩ := exists_surjective_monoidHom_int_disc o n hQ hn
  refine ⟨Infinite.of_surjective w hw, ?_⟩
  obtain ⟨a, ha⟩ := hw (Multiplicative.ofAdd 1)
  refine ⟨a, fun h => ?_⟩
  have h' : IsOfFinOrder (Multiplicative.ofAdd (1 : ℤ)) := ha ▸ MonoidHom.isOfFinOrder w h
  exact not_isOfFinOrder_of_isMulTorsionFree (by simp) h'

/-- With two marked points in the disc there is a non-trivial mapping class of a diffeomorphism
that fixes both of them, the square of a half twist; on the plane such a class is trivial. -/
theorem exists_pure_class_ne_one_disc (hn : n = 2) :
    ∃ f : diffeoGroup o Q, (∀ x ∈ Q, (f : Manifold.ClosedBall 2 ≃ₜ Manifold.ClosedBall 2) x = x) ∧
      (QuotientGroup.mk f : Mod o Q) ≠ 1 := by
  obtain ⟨w, hw⟩ := exists_surjective_monoidHom_int_disc o n hQ hn.ge
  obtain ⟨a, ha⟩ := hw (Multiplicative.ofAdd 1)
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
  have h2 : Q.Finite ∧ Q.ncard = 2 := by
    subst hn
    have he : Q = Set.range fun j : Fin 2 =>
        Manifold.ClosedBall.mk !₂[(2 * (j : ℝ) + 1 - (2 : ℕ)) / ((2 : ℕ) + 1), 0]
          (by rw [EuclideanSpace.norm_eq, Real.sqrt_le_one]; fin_cases j <;> norm_num) := by
      ext x
      rw [hQ x, Set.mem_range]
      exact exists_congr fun j => ⟨fun h => Manifold.ClosedBall.ext h.symm, fun h => h ▸ rfl⟩
    rw [he]
    refine ⟨Set.finite_range _, ?_⟩
    rw [← Set.image_univ, Set.ncard_image_of_injective _ fun i j h => ?_, Set.ncard_univ,
      Nat.card_fin]
    have h3 := congrArg (fun x : Manifold.ClosedBall 2 => x.val 0) h
    simp only [Manifold.ClosedBall.val_mk] at h3
    apply Fin.ext
    norm_num at h3
    exact_mod_cast h3
  obtain ⟨φ, hφ⟩ := exists_monoidHom_perm_marked o h2.1.isDiscrete
  have hsq : φ (QuotientGroup.mk (g * g)) = 1 := by
    have : Finite Q := h2.1
    rw [QuotientGroup.mk_mul, map_mul, ← pow_two]
    have hc : Nat.card (Equiv.Perm Q) = 2 := by
      rw [Nat.card_perm, Nat.card_coe_set_eq, h2.2]
      rfl
    calc φ (QuotientGroup.mk g) ^ 2 = φ (QuotientGroup.mk g) ^ Nat.card (Equiv.Perm Q) := by
          rw [hc]
      _ = 1 := pow_card_eq_one'
  refine ⟨g * g, fun x hx => ?_, fun h => ?_⟩
  · rw [← hφ (g * g) ⟨x, hx⟩, hsq]
    rfl
  · have h4 := congrArg (fun a => Multiplicative.toAdd (w a)) h
    simp only [QuotientGroup.mk_mul, map_mul, ha, map_one, toAdd_mul, toAdd_ofAdd,
      toAdd_one] at h4
    omega

/-- Value: mapping classes of the disc with `n` marked points induce every permutation of the
marked points, so the group is an extension of the symmetric group on them by the classes that
fix each one. -/
theorem exists_surjective_monoidHom_perm_disc :
    ∃ φ : Mod o Q →* Equiv.Perm Q, Function.Surjective φ ∧
      ∀ (f : diffeoGroup o Q) (x : Q),
        (φ (QuotientGroup.mk f) x : Manifold.ClosedBall 2) =
          (f : Manifold.ClosedBall 2 ≃ₜ Manifold.ClosedBall 2) x := by
  have h : Q = DiscHalfTwist.marks n :=
    Set.ext fun x => (hQ x).trans DiscHalfTwist.mem_marks_iff.symm
  subst h
  obtain ⟨φ, hφ⟩ := exists_monoidHom_perm_marked o (DiscHalfTwist.finite_marks n).isDiscrete
  refine ⟨φ, ?_, hφ⟩
  suffices hs : Function.Surjective
      ((DiscHalfTwist.markEquiv n).symm.permCongrHom.toMonoidHom.comp φ) by
    intro σ
    obtain ⟨a, ha⟩ := hs ((DiscHalfTwist.markEquiv n).symm.permCongrHom σ)
    exact ⟨a, (DiscHalfTwist.markEquiv n).symm.permCongrHom.injective ha⟩
  rcases n with _ | m
  · exact fun σ => ⟨1, Subsingleton.elim _ _⟩
  rw [← MonoidHom.mrange_eq_top, eq_top_iff, ← Equiv.Perm.mclosure_swap_castSucc_succ,
    Submonoid.closure_le]
  rintro _ ⟨i, rfl⟩
  refine ⟨QuotientGroup.mk ⟨DiscHalfTwist.diskTwist (n := m + 1) ⟨i, i.isLt⟩ Real.pi,
    DiscHalfTwist.diskTwist_mem o _⟩, Equiv.ext fun j => ?_⟩
  refine (DiscHalfTwist.markEquiv (m + 1)).symm_apply_eq.2 (Subtype.ext ?_)
  exact (hφ _ (DiscHalfTwist.markEquiv (m + 1) j)).trans
    (DiscHalfTwist.diskTwist_markPt (n := m + 1) ⟨i, i.isLt⟩ j)

omit hQ in
/-- Forgetting the marked points: the disc has diffeomorphisms, the smooth half twists, that
exchange two marked points and are isotopic to the identity when no point is marked. -/
theorem exists_halfTwist_smoothIsotopic_one (i : Fin (n - 1)) :
    ∃ f : Manifold.ClosedBall 2 ≃ₜ Manifold.ClosedBall 2,
      f (DiscHalfTwist.markPt ⟨i, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩) =
        DiscHalfTwist.markPt ⟨i + 1, Nat.add_lt_of_lt_sub i.isLt⟩ ∧
      f ∈ diffeoGroup o (DiscHalfTwist.marks n) ∧
      SmoothIsotopicThrough (𝓡∂ 2) (diffeoGroup o (∅ : Set (Manifold.ClosedBall 2))) f 1 :=
  ⟨DiscHalfTwist.diskTwist i Real.pi, by rw [DiscHalfTwist.diskTwist_markPt, Equiv.swap_apply_left],
    DiscHalfTwist.diskTwist_mem o i, DiscHalfTwist.diskTwist_smoothIsotopic_one o i⟩

end MarkedDisc

section BoundaryMarks

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) {P B : Set S}

/-- Marked points on the boundary are fixed by every member: adding some of them to a set of
interior marked points does not change the group. -/
theorem diffeoGroup_union_boundary (hP : P ⊆ I.interior S) (hB : B ⊆ I.boundary S) :
    diffeoGroup o (P ∪ B) = diffeoGroup o P := by
  have hfix : ∀ f : S ≃ₜ S, (∀ x ∈ I.boundary S, f x = x) → f '' B = B := fun f hf => by
    ext y
    exact ⟨fun ⟨x, hx, hxy⟩ => by rwa [← hxy, hf x (hB hx)],
      fun hy => ⟨y, hy, hf y (hB hy)⟩⟩
  have hdisj : Disjoint P B :=
    Set.disjoint_of_subset hP hB (I.disjoint_interior_boundary)
  ext f
  refine ⟨fun ⟨h, h'⟩ => ⟨h, ?_⟩, fun ⟨h, h'⟩ => ⟨h, ?_⟩⟩
  · change f '' (P ∪ B) = P ∪ B at h'
    change f '' P = P
    rw [Set.image_union, hfix f h.2] at h'
    have hd : Disjoint (f '' P) B := by
      rw [← hfix f h.2]
      exact (Set.disjoint_image_iff f.injective).2 hdisj
    rw [← Set.union_sdiff_cancel_right (Set.disjoint_iff.1 hd), h',
      Set.union_sdiff_cancel_right (Set.disjoint_iff.1 hdisj)]
  · change f '' P = P at h'
    change f '' (P ∪ B) = P ∪ B
    rw [Set.image_union, hfix f h.2, h']

/-- Adding marked points on the boundary does not change the mapping class group. -/
theorem exists_mulEquiv_mod_union_boundary (hP : P ⊆ I.interior S) (hB : B ⊆ I.boundary S) :
    ∃ e : Mod o (P ∪ B) ≃* Mod o P, ∀ (f : diffeoGroup o (P ∪ B)) (g : diffeoGroup o P),
      (f : S ≃ₜ S) = g → e (QuotientGroup.mk f) = QuotientGroup.mk g := by
  have h := diffeoGroup_union_boundary o hP hB
  let c : diffeoGroup o (P ∪ B) ≃* diffeoGroup o P := MulEquiv.subgroupCongr h
  refine ⟨QuotientGroup.congr _ _ c ?_, fun f g hfg => ?_⟩
  · ext g
    constructor
    · rintro ⟨f, hf, rfl⟩
      obtain ⟨F, hF, hrest⟩ := hf
      exact ⟨F, fun t => h ▸ hF t, hrest⟩
    · rintro ⟨F, hF, hrest⟩
      exact ⟨c.symm g, ⟨F, fun t => h.symm ▸ hF t, hrest⟩, c.apply_symm_apply g⟩
  · have : c f = g := Subtype.ext hfg
    rw [← this]
    rfl

end BoundaryMarks

section Annulus

open AnnulusTwist

variable (o : Manifold.Orientation ((𝓡 1).prod (𝓡∂ 1)) (Circle × Set.Icc (0 : ℝ) 1))

/-- On the closed annulus `Circle × [0, 1]`, a compact surface with two boundary circles, the
twist by `s` turns `(z, t) ↦ (z * exp (2π i s ρ(t)), t)`, where the profile `ρ` is `0` near the
bottom circle and `1` near the top circle, is a member of the group exactly when `s` is a whole
number.  Every twist is an orientation-preserving diffeomorphism; the condition is that the
top circle, which is rotated by `s` turns, stays fixed pointwise. -/
theorem twist_mem_diffeoGroup_iff (s : ℝ) : twist s ∈ diffeoGroup o ∅ ↔ ∃ n : ℤ, s = n := by
  constructor
  · intro h
    exact exists_int_of_twist_apply_of_mem_boundary h.1.2
  · rintro ⟨n, rfl⟩
    exact ⟨⟨⟨contMDiff_twist _, contMDiff_twist_symm _, twist_preserves o _⟩,
      fun _ hp => twist_intCast_apply_of_mem_boundary n hp⟩, Set.image_empty _⟩

/-- The twists of the annulus by different whole numbers of turns have different mapping
classes: an isotopy between them would fix both boundary circles pointwise, and the angle swept
along an arc joining the two circles cannot change during such an isotopy. -/
theorem mk_twist_eq_mk_twist_iff (m n : ℤ) (a b : diffeoGroup o ∅)
    (ha : (a : Circle × Set.Icc (0 : ℝ) 1 ≃ₜ Circle × Set.Icc (0 : ℝ) 1) = twist m)
    (hb : (b : Circle × Set.Icc (0 : ℝ) 1 ≃ₜ Circle × Set.Icc (0 : ℝ) 1) = twist n) :
    (QuotientGroup.mk a : Mod o ∅) = QuotientGroup.mk b ↔ m = n := by
  constructor
  · intro h
    rw [QuotientGroup.eq, mem_smoothIsotopicToOne] at h
    obtain ⟨F, hF, hs, h0, h1⟩ := h
    have e : ((a⁻¹ * b : diffeoGroup o ∅) :
        Circle × Set.Icc (0 : ℝ) 1 ≃ₜ Circle × Set.Icc (0 : ℝ) 1) = twist ((n - m : ℤ) : ℝ) := by
      rw [Subgroup.coe_mul, Subgroup.coe_inv, ha, hb, twist_inv, ← twist_add]
      congr 1
      push_cast
      ring
    have h2 : n - m = 0 :=
      eq_zero_of_isotopy_twist hs.continuous (fun r p hp => (hF r).1.2 p hp) (h0.trans e) h1
    omega
  · rintro rfl
    rw [Subtype.ext (ha.trans hb.symm)]

/-- The class of the twist of the annulus by one turn, the Dehn twist about the core circle,
has infinite order in the mapping class group. -/
theorem not_isOfFinOrder_mk_annulusTwist (a : diffeoGroup o ∅)
    (ha : (a : Circle × Set.Icc (0 : ℝ) 1 ≃ₜ Circle × Set.Icc (0 : ℝ) 1) = twist 1) :
    ¬ IsOfFinOrder (QuotientGroup.mk a : Mod o ∅) := by
  rw [isOfFinOrder_iff_pow_eq_one]
  rintro ⟨k, hk, h⟩
  rw [← QuotientGroup.mk_pow] at h
  have e : ((a ^ k : diffeoGroup o ∅) :
      Circle × Set.Icc (0 : ℝ) 1 ≃ₜ Circle × Set.Icc (0 : ℝ) 1) = twist ((k : ℤ) : ℝ) := by
    rw [SubgroupClass.coe_pow, ha, twist_one_pow, Int.cast_natCast]
  have e' : ((1 : diffeoGroup o ∅) :
      Circle × Set.Icc (0 : ℝ) 1 ≃ₜ Circle × Set.Icc (0 : ℝ) 1) = twist ((0 : ℤ) : ℝ) := by
    rw [Int.cast_zero, twist_zero]
    rfl
  have h2 := (mk_twist_eq_mk_twist_iff o (k : ℤ) 0 (a ^ k) 1 e e').1 h
  omega

/-- The isotopies of the mapping class group fix the boundary.  Untwisting, the family of the
twists by `1 - t` turns, joins the twist of the annulus by one turn to the identity through
orientation-preserving diffeomorphisms that rotate the top circle; but the twist is not isotopic
to the identity through the group, whose members fix both boundary circles pointwise. -/
theorem twist_notMem_smoothIsotopicToOne (a : diffeoGroup o ∅)
    (ha : (a : Circle × Set.Icc (0 : ℝ) 1 ≃ₜ Circle × Set.Icc (0 : ℝ) 1) = twist 1) :
    SmoothIsotopicThrough ((𝓡 1).prod (𝓡∂ 1)) (orientationPreserving o)
        (a : Circle × Set.Icc (0 : ℝ) 1 ≃ₜ Circle × Set.Icc (0 : ℝ) 1) 1 ∧
      a ∉ smoothIsotopicToOne o ∅ := by
  constructor
  · rw [ha]
    refine ⟨fun r => twist (1 - r),
      fun r => ⟨contMDiff_twist _, contMDiff_twist_symm _, twist_preserves o _⟩, ?_, by simp,
      by simp [twist_zero]⟩
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡∂ 1))) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × (Circle × Set.Icc (0 : ℝ) 1) => 1 - p.1) :=
      (contDiff_const.sub contDiff_id).contMDiff.comp contMDiff_fst
    have h2 := contMDiff_twist_joint.comp (h1.prodMk contMDiff_snd)
    exact h2
  · intro h
    have h2 : IsOfFinOrder (QuotientGroup.mk a : Mod o ∅) := by
      rw [(QuotientGroup.eq_one_iff a).2 h]
      exact IsOfFinOrder.one
    exact not_isOfFinOrder_mk_annulusTwist o a ha h2

/-- The tests on the annulus are not vacuous: the annulus carries the product of the
counterclockwise orientation of the circle and the orientation of the segment `[0, 1]` by
increasing height, and its mapping class group for this orientation contains a class of
infinite order, that of the twist by one turn. -/
theorem exists_not_isOfFinOrder_mod_annulus :
    ∃ a : Mod (circleOrientation.prod (Manifold.Orientation.icc 0 1))
      (∅ : Set (Circle × Set.Icc (0 : ℝ) 1)), ¬ IsOfFinOrder a := by
  have h := (twist_mem_diffeoGroup_iff (circleOrientation.prod (Manifold.Orientation.icc 0 1))
    1).2 ⟨1, by simp⟩
  exact ⟨QuotientGroup.mk ⟨_, h⟩, not_isOfFinOrder_mk_annulusTwist _ _ rfl⟩

end Annulus

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (P : Set S)

/-- The group consists of the homeomorphisms that underlie a diffeomorphism in Mathlib's sense which
keeps the orientation, the points of the boundary and the set of marked points. -/
theorem mem_diffeoGroup_iff_exists_diffeomorph (f : S ≃ₜ S) :
    f ∈ diffeoGroup o P ↔ ∃ φ : S ≃ₘ^∞⟮I, I⟯ S, φ.toHomeomorph = f ∧
      o.Preserves o φ ∧ (∀ x ∈ I.boundary S, φ x = x) ∧ φ '' P = P :=
  FurtherNotions.mem_diffeoGroup_iff_exists_diffeomorph o P f

/-- A diffeomorphism smoothly isotopic to the identity through the group is isotopic to the
identity through the group in the sense of paths for the compact-open topology: the smooth
mapping class group maps onto the group of such isotopy classes. -/
theorem smoothIsotopicToOne_le_isotopicToOne :
    smoothIsotopicToOne o P ≤ Homeomorph.isotopicToOne (diffeoGroup o P) :=
  fun _ hg => Homeomorph.mem_isotopicToOne.2 (SmoothIsotopicThrough.isotopicThrough hg)

omit [IsManifold I ∞ S] in
/-- Only the times between 0 and 1 of a smooth isotopy matter: two homeomorphisms are smoothly
isotopic through `G` exactly when they are joined by a family that is smooth on the closed strip
`[0, 1] × S` and has its stages at times in `[0, 1]` in `G`. -/
theorem smoothIsotopicThrough_iff_unitInterval (G : Subgroup (S ≃ₜ S)) (f g : S ≃ₜ S) :
    SmoothIsotopicThrough I G f g ↔ ∃ F : ℝ → S ≃ₜ S, (∀ t ∈ Set.Icc (0 : ℝ) 1, F t ∈ G) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × S => F p.1 p.2)
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) ∧ F 0 = f ∧ F 1 = g := by
  constructor
  · rintro ⟨F, hF, hs, h0, h1⟩
    exact ⟨F, fun t _ => hF t, hs.contMDiffOn, h0, h1⟩
  · rintro ⟨F, hF, hs, h0, h1⟩
    have hφ : ∀ t : ℝ, Real.smoothTransition t ∈ Set.Icc (0 : ℝ) 1 := fun t =>
      ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
    refine ⟨fun t => F (Real.smoothTransition t), fun t => hF _ (hφ t), ?_, ?_, ?_⟩
    · have h2 : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
          (fun p : ℝ × S => (Real.smoothTransition p.1, p.2)) :=
        ((Real.smoothTransition.contDiff.contMDiff).comp contMDiff_fst).prodMk contMDiff_snd
      exact hs.comp_contMDiff h2 fun p => ⟨hφ p.1, Set.mem_univ _⟩
    · simpa [Real.smoothTransition.zero] using h0
    · simpa [Real.smoothTransition.one] using h1

/-- Only the times between 0 and 1 of an isotopy matter: a member of the group is isotopic to
the identity exactly when it is joined to the identity by a family that is smooth on the closed
strip `[0, 1] × S` and whose stages at times in `[0, 1]` lie in the group. -/
theorem mem_smoothIsotopicToOne_iff_unitInterval (g : diffeoGroup o P) :
    g ∈ smoothIsotopicToOne o P ↔ ∃ F : ℝ → S ≃ₜ S,
      (∀ t ∈ Set.Icc (0 : ℝ) 1, F t ∈ diffeoGroup o P) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × S => F p.1 p.2)
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) ∧ F 0 = g ∧ F 1 = 1 :=
  smoothIsotopicThrough_iff_unitInterval (diffeoGroup o P) g 1

/-- Two members of the group have the same mapping class exactly when they are joined by a
smooth isotopy through the group. -/
theorem eq_iff_smoothIsotopicThrough (f g : diffeoGroup o P) (a b : Mod o P)
    (ha : a = QuotientGroup.mk f) (hb : b = QuotientGroup.mk g) :
    a = b ↔ ∃ F : ℝ → S ≃ₜ S, (∀ t, F t ∈ diffeoGroup o P) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × S => F p.1 p.2) ∧ F 0 = f ∧ F 1 = g := by
  rw [ha, hb]
  exact Mod.mk_eq_mk_iff

/-- Mapping classes multiply by composing representatives: the product of the classes of `f`
and `g` is the class of `x ↦ f (g x)`. -/
theorem mul_eq_mk_mul (f g : diffeoGroup o P) (a b : Mod o P)
    (ha : a = QuotientGroup.mk f) (hb : b = QuotientGroup.mk g) :
    a * b = QuotientGroup.mk (f * g) ∧
      ∀ x, ((f * g : diffeoGroup o P) : S ≃ₜ S) x = (f : S ≃ₜ S) ((g : S ≃ₜ S) x) := by
  rw [ha, hb]
  exact ⟨rfl, fun _ => rfl⟩

/-- Reversing the orientation of the manifold does not change the group: a diffeomorphism
preserves `-o` exactly when it preserves `o`. -/
theorem diffeoGroup_neg : diffeoGroup (-o) P = diffeoGroup o P := by
  have key : ∀ (o₁ : Manifold.Orientation I S) (f : S → S),
      o₁.Preserves o₁ f → (-o₁).Preserves (-o₁) f := by
    intro o₁ f hf
    rw [Manifold.Orientation.preserves_iff] at hf ⊢
    intro x
    obtain ⟨A, hA, hAo⟩ := hf x
    refine ⟨A, hA, ?_⟩
    change _root_.Orientation.map (Fin (finrank ℝ E)) A (-o₁.toFun x) = -o₁.toFun (f x)
    rw [_root_.Orientation.map_neg, hAo]
  ext f
  constructor
  · rintro ⟨⟨⟨h1, h2, h3⟩, h4⟩, h5⟩
    refine ⟨⟨⟨h1, h2, ?_⟩, h4⟩, h5⟩
    have h6 := key (-o) f h3
    rwa [show -(-o) = o from Manifold.Orientation.ext fun x => neg_neg (o.toFun x)] at h6
  · rintro ⟨⟨⟨h1, h2, h3⟩, h4⟩, h5⟩
    exact ⟨⟨⟨h1, h2, key o f h3⟩, h4⟩, h5⟩

/-- Forgetting the marked points.  A member of the group of `S` marked at `P` is a member of the
group of `S` without marked points, and this inclusion induces a homomorphism from the mapping
class group of `S` marked at `P` to the mapping class group of `S`, sending the class of a
diffeomorphism to its class. -/
theorem exists_monoidHom_mod_forget :
    ∃ φ : Mod o P →* Mod o (∅ : Set S), ∀ f : diffeoGroup o P,
      ∃ hf : (f : S ≃ₜ S) ∈ diffeoGroup o (∅ : Set S),
        φ (QuotientGroup.mk f) = QuotientGroup.mk ⟨f, hf⟩ := by
  have hle : diffeoGroup o P ≤ diffeoGroup o (∅ : Set S) :=
    fun f hf => ⟨hf.1, Set.image_empty f⟩
  refine ⟨QuotientGroup.map (smoothIsotopicToOne o P) (smoothIsotopicToOne o ∅)
    (Subgroup.inclusion hle) fun g hg => ?_, fun f => ⟨hle f.2, rfl⟩⟩
  rw [Subgroup.mem_comap, mem_smoothIsotopicToOne]
  obtain ⟨F, hF, hs, h0, h1⟩ := mem_smoothIsotopicToOne.1 hg
  exact ⟨F, fun t => hle (hF t), hs, h0, h1⟩

end General

section Transfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace H S'] [IsManifold I ∞ S']
  (o : Manifold.Orientation I S) (o' : Manifold.Orientation I S') (P : Set S)

/-- Conjugation by an orientation-preserving diffeomorphism `φ` from `S` to `S'` carries the
group of `S` marked at `P` into the group of `S'` marked at the image of `P`. -/
theorem conj_mem_diffeoGroup (φ : S ≃ₜ S') (hφ : ContMDiff I I ∞ φ)
    (hφ' : ContMDiff I I ∞ φ.symm) (ho : o.Preserves o' φ) {f : S ≃ₜ S}
    (hf : f ∈ diffeoGroup o P) : (φ.symm.trans f).trans φ ∈ diffeoGroup o' (φ '' P) := by
  obtain ⟨⟨⟨h1, h2, h3⟩, h4⟩, h5⟩ := hf
  have hd : MDifferentiable I I φ := hφ.mdifferentiable (by simp)
  have hd' : MDifferentiable I I φ.symm := hφ'.mdifferentiable (by simp)
  have ho' : o'.Preserves o φ.symm := ho.of_inverse φ.apply_symm_apply hd hd'
  refine ⟨⟨⟨hφ.comp (h1.comp hφ'), hφ.comp (h2.comp hφ'), ?_⟩, fun y hy => ?_⟩, ?_⟩
  · exact ho.comp (h3.comp ho' (h1.mdifferentiable (by simp)) hd') hd
      ((h1.mdifferentiable (by simp)).comp hd')
  · let Φ : S ≃ₘ⟮I, I⟯ S' := ⟨φ.toEquiv, hφ, hφ'⟩
    have hb : φ.symm y ∈ I.boundary S := by
      have h6 : Φ ⁻¹' I.boundary S' = I.boundary S := Φ.preimage_boundary (by simp)
      rw [← h6]
      change φ (φ.symm y) ∈ I.boundary S'
      rwa [φ.apply_symm_apply]
    change φ (f (φ.symm y)) = y
    rw [h4 _ hb, φ.apply_symm_apply]
  · change (fun y => φ (f (φ.symm y))) '' (φ '' P) = φ '' P
    change f '' P = P at h5
    rw [← Set.image_comp]
    conv_rhs => rw [← h5]
    rw [← Set.image_comp]
    refine Set.image_congr fun x _ => ?_
    simp

/-- The mapping class group is an invariant of oriented marked manifolds: an
orientation-preserving diffeomorphism `φ` from `S` to `S'` induces an isomorphism from the
mapping class group of `S` marked at `P` to that of `S'` marked at the image of `P`, which sends
the class of `f` to the class of `φ ∘ f ∘ φ⁻¹`. -/
theorem exists_mulEquiv_mod_of_diffeomorph (φ : S ≃ₜ S') (hφ : ContMDiff I I ∞ φ)
    (hφ' : ContMDiff I I ∞ φ.symm) (ho : o.Preserves o' φ) :
    ∃ e : Mod o P ≃* Mod o' (φ '' P), ∀ (f : diffeoGroup o P) (g : diffeoGroup o' (φ '' P)),
      (∀ y, (g : S' ≃ₜ S') y = φ ((f : S ≃ₜ S) (φ.symm y))) →
        e (QuotientGroup.mk f) = QuotientGroup.mk g := by
  have hd : MDifferentiable I I φ := hφ.mdifferentiable (by simp)
  have hd' : MDifferentiable I I φ.symm := hφ'.mdifferentiable (by simp)
  have ho' : o'.Preserves o φ.symm := ho.of_inverse φ.apply_symm_apply hd hd'
  have hP : φ.symm '' (φ '' P) = P := by
    rw [← Set.image_comp, φ.symm_comp_self, Set.image_id]
  have hback : ∀ {g : S' ≃ₜ S'}, g ∈ diffeoGroup o' (φ '' P) →
      (φ.trans g).trans φ.symm ∈ diffeoGroup o P := by
    intro g hg
    have h := conj_mem_diffeoGroup o' o (φ '' P) φ.symm hφ' hφ ho' hg
    rwa [hP] at h
  let c : diffeoGroup o P ≃* diffeoGroup o' (φ '' P) :=
    { toFun := fun f =>
        ⟨(φ.symm.trans f.1).trans φ, conj_mem_diffeoGroup o o' P φ hφ hφ' ho f.2⟩
      invFun := fun g => ⟨(φ.trans g.1).trans φ.symm, hback g.2⟩
      left_inv := fun f => by
        ext x
        simp
      right_inv := fun g => by
        ext x
        simp
      map_mul' := fun f g => by
        ext x
        simp }
  have hc : ∀ f : diffeoGroup o P, ∀ y, ((c f : diffeoGroup o' (φ '' P)) : S' ≃ₜ S') y =
      φ ((f : S ≃ₜ S) (φ.symm y)) := fun f y => rfl
  have hcs : ∀ g : diffeoGroup o' (φ '' P), ∀ x,
      ((c.symm g : diffeoGroup o P) : S ≃ₜ S) x = φ.symm ((g : S' ≃ₜ S') (φ x)) :=
    fun g x => rfl
  have hN : (smoothIsotopicToOne o P).map c.toMonoidHom =
      smoothIsotopicToOne o' (φ '' P) := by
    ext g
    constructor
    · rintro ⟨f, ⟨F, hF, hs, h0, h1⟩, rfl⟩
      refine ⟨fun t => (φ.symm.trans (F t)).trans φ,
        fun t => conj_mem_diffeoGroup o o' P φ hφ hφ' ho (hF t), ?_, ?_, ?_⟩
      · exact hφ.comp (hs.comp (contMDiff_fst.prodMk (hφ'.comp contMDiff_snd)))
      · ext y
        simp [h0, hc]
      · ext y
        simp [h1]
    · rintro ⟨F, hF, hs, h0, h1⟩
      refine ⟨c.symm g, ⟨fun t => (φ.trans (F t)).trans φ.symm, fun t => hback (hF t),
        ?_, ?_, ?_⟩, by simp⟩
      · exact hφ'.comp (hs.comp (contMDiff_fst.prodMk (hφ.comp contMDiff_snd)))
      · ext x
        simp [h0, hcs]
      · ext x
        simp [h1]
  refine ⟨QuotientGroup.congr _ _ c hN, fun f g hfg => ?_⟩
  have hg : g = c f := by
    ext y
    rw [hfg y, hc]
  rw [hg]
  rfl

end Transfer

end Surface.MappingClassGroupSanity
