/-
Tests for the diffeomorphisms of a surface with marked points and for the permutation that a
mapping class induces: the plane with marked points and the closed annulus.
-/
import Canon.Published2.MarkedPoints
import Canon.Surface.MarkedMappingClassGroup.Sanity

/-!
# Tests for marked points and mapping classes

* `Published2.MarkedPoints.diffeoGroup`: the link with the groups of the library, the criterion by
  the Jacobian determinant on the plane, a half-turn exchanging two marked points, a reflection and
  a translation that are no members, and rotations of a boundary circle of the annulus.
* `Published2.MarkedPoints.permutation`: its values and the only homomorphism with these values,
  its kernel, the symmetric group of every finite set of points of the plane, the cyclic
  permutation of the marked points of an annulus, and marked points that an isotopy moves, for
  which there is no such homomorphism.
-/

namespace Published2.MarkedPointsSanity

open scoped Manifold ContDiff
open Module MarkedPoints Surface

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S)

/-- Link. The group is the one whose quotient is `Surface.MarkedMod`. -/
theorem diffeoGroup_eq_markedDiffeoGroup (P : Set S) :
    MarkedPoints.diffeoGroup o P = markedDiffeoGroup o P :=
  rfl

/-- Link. Its members that fix every boundary point form the group `Surface.diffeoGroup`. -/
theorem diffeoGroup_inf_fixing (P : Set S) :
    MarkedPoints.diffeoGroup o P ⊓ Homeomorph.fixing (I.boundary S) = Surface.diffeoGroup o P := by
  ext f
  exact (MarkedMappingClassGroupSanity.mem_diffeoGroup_iff_mem_markedDiffeoGroup o P f).symm

/-- Property. The members are the homeomorphisms that are smooth in both directions, preserve the
orientation and map the set of marked points onto itself. -/
theorem mem_diffeoGroup_iff (P : Set S) (f : S ≃ₜ S) :
    f ∈ MarkedPoints.diffeoGroup o P ↔
      ContMDiff I I ∞ f ∧ ContMDiff I I ∞ f.symm ∧ o.Preserves o f ∧ f '' P = P :=
  MarkedMappingClassGroupSanity.mem_markedDiffeoGroup_iff o P f

variable {P : Set S} (hP : IsTotallyDisconnected P)

/-- Value. The class of a diffeomorphism `f` sends the marked point `x` to `f x`. -/
theorem permutation_mk (f : MarkedPoints.diffeoGroup o P) (x : P) :
    (permutation o hP (QuotientGroup.mk f) x : S) = (f : S ≃ₜ S) x :=
  rfl

/-- Property. A homomorphism that sends the class of each diffeomorphism `f` to the permutation
`x ↦ f x` of the marked points is the one defined. -/
theorem eq_permutation (φ : MarkedMod o P →* Equiv.Perm P)
    (h : ∀ (f : MarkedPoints.diffeoGroup o P) (x : P),
      (φ (QuotientGroup.mk f) x : S) = (f : S ≃ₜ S) x) : φ = permutation o hP := by
  refine MonoidHom.ext fun a => ?_
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective a
  exact Equiv.ext fun x => Subtype.ext ((h f x).trans (permutation_mk o hP f x).symm)

/-- Property. The kernel, the pure mapping class group, consists of the classes of the
diffeomorphisms that fix every marked point. -/
theorem permutation_mk_eq_one_iff (f : MarkedPoints.diffeoGroup o P) :
    permutation o hP (QuotientGroup.mk f) = 1 ↔ ∀ x ∈ P, (f : S ≃ₜ S) x = x := by
  constructor
  · intro h x hx
    have h1 := permutation_mk o hP f ⟨x, hx⟩
    rw [h] at h1
    exact h1.symm
  · intro h
    exact Equiv.ext fun x => Subtype.ext ((permutation_mk o hP f x).trans (h x x.2))

/-- Link. The mapping classes that fix the boundary also permute the marked points: the
homomorphism from `Surface.Mod` to `Surface.MarkedMod` sends the class of `f` to a class that acts
on the marked points as `f` does. -/
theorem permutation_comp_mod (φ : Mod o P →* MarkedMod o P)
    (hφ : ∀ f : Surface.diffeoGroup o P, φ (QuotientGroup.mk f) = QuotientGroup.mk
      ⟨f, MarkedMappingClassGroupSanity.diffeoGroup_le_markedDiffeoGroup o P f.2⟩)
    (f : Surface.diffeoGroup o P) (x : P) :
    (permutation o hP (φ (QuotientGroup.mk f)) x : S) = (f : S ≃ₜ S) x := by
  rw [hφ]
  rfl

end General

section Plane

variable (w : Orientation ℝ ℂ (Fin (finrank ℝ ℂ)))

/-- Value. On the plane the group consists of the smooth homeomorphisms with smooth inverse and
positive Jacobian determinant that map the marked points onto themselves. -/
theorem mem_diffeoGroup_plane_iff (f : ℂ ≃ₜ ℂ) (P : Set ℂ) :
    f ∈ MarkedPoints.diffeoGroup (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) P ↔
      ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ f.symm ∧
        (∀ z : ℂ, 0 < LinearMap.det (fderiv ℝ f z : ℂ →ₗ[ℝ] ℂ)) ∧ f '' P = P :=
  MarkedMappingClassGroupSanity.mem_markedDiffeoGroup_plane_iff w f P

/-- Example. The half-turn of the plane that exchanges two marked points is a member. -/
theorem subLeft_mem_diffeoGroup (p q : ℂ) : Homeomorph.subLeft (p + q) ∈
    MarkedPoints.diffeoGroup (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) {p, q} :=
  MarkedMappingClassGroupSanity.subLeft_mem_markedDiffeoGroup w p q

/-- Failure. Complex conjugation reverses the orientation of the plane, so it is no member. -/
theorem conj_notMem_diffeoGroup : Complex.conjCLE.toHomeomorph ∉
    MarkedPoints.diffeoGroup (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) ∅ :=
  MarkedMappingClassGroupSanity.conj_notMem_markedDiffeoGroup w

/-- Failure. A translation of the plane that moves the only marked point is no member. -/
theorem addRight_notMem_diffeoGroup {c : ℂ} (hc : c ≠ 0) : Homeomorph.addRight c ∉
    MarkedPoints.diffeoGroup (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) {0} :=
  MarkedMappingClassGroupSanity.addRight_notMem_markedDiffeoGroup_singleton w hc

/-- Value. For a finite set of marked points of the plane every permutation of the marked points
is induced by a mapping class. -/
theorem permutation_surjective {P : Set ℂ} (hP : P.Finite) :
    Function.Surjective (permutation (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w)
      hP.countable.isTotallyDisconnected) := by
  obtain ⟨φ, hφ, hs⟩ := MappingClassGroupSanity.exists_surjective_monoidHom_perm_marked w hP
  intro σ
  obtain ⟨a, rfl⟩ := hs σ
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective a
  exact ⟨QuotientGroup.mk
    ⟨f, MarkedMappingClassGroupSanity.diffeoGroup_le_markedDiffeoGroup _ P f.2⟩,
    Equiv.ext fun x => Subtype.ext (hφ f x).symm⟩

/-- Value. The mapping class group of the plane with two marked points is the symmetric group on
them. -/
theorem permutation_bijective_pair {p q : ℂ} (hpq : p ≠ q) :
    Function.Bijective (permutation (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w)
      (Set.toFinite {p, q}).countable.isTotallyDisconnected) := by
  have h2 := MarkedMappingClassGroupSanity.card_markedMod_pair w hpq
  have : Finite (MarkedMod (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) ({p, q} : Set ℂ)) :=
    Nat.finite_of_card_ne_zero (by rw [h2]; decide)
  refine (permutation_surjective w (Set.toFinite {p, q})).bijective_of_nat_card_le ?_
  rw [h2, Nat.card_perm, Nat.card_coe_set_eq, Set.ncard_pair hpq]
  rfl

/-- Failure. When all points of the plane are marked, an isotopy moves them: no homomorphism sends
the class of each diffeomorphism `f` to the permutation `x ↦ f x`. -/
theorem not_exists_permutation_univ :
    ¬ ∃ φ : MarkedMod (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) (Set.univ : Set ℂ) →*
        Equiv.Perm (Set.univ : Set ℂ),
      ∀ (f : MarkedPoints.diffeoGroup (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) Set.univ)
        (x : (Set.univ : Set ℂ)), (φ (QuotientGroup.mk f) x : ℂ) = (f : ℂ ≃ₜ ℂ) x := by
  rintro ⟨φ, hφ⟩
  have hm : ∀ c : ℂ, Homeomorph.addRight c ∈
      MarkedPoints.diffeoGroup (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) Set.univ := fun c =>
    ⟨(MappingClassGroupSanity.addRight_mem_diffeoGroup w c).1.1,
      Set.image_univ_of_surjective (Homeomorph.addRight c).surjective⟩
  have h1 : (QuotientGroup.mk ⟨_, hm 1⟩ :
      MarkedMod (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) (Set.univ : Set ℂ)) = 1 := by
    refine (QuotientGroup.eq_one_iff _).2 ⟨fun t => Homeomorph.addRight ((1 - t) • (1 : ℂ)),
      fun t => hm _, Plane.contMDiff_addRight_family 1, ?_, ?_⟩
    · simp
    · ext z
      simp
  have h2 := hφ ⟨_, hm 1⟩ ⟨0, trivial⟩
  rw [h1, map_one] at h2
  simp at h2

end Plane

section Annulus

open AnnulusTwist

variable (o : Manifold.Orientation ((𝓡 1).prod (𝓡∂ 1)) (Circle × Set.Icc (0 : ℝ) 1))

/-- Example. On the closed annulus with the `k`-th roots of unity marked on the top circle, the
twist that rotates the top circle by `s` turns is a member exactly when `k s` is a whole number. -/
theorem twist_mem_diffeoGroup_iff {k : ℕ} (hk : k ≠ 0) (s : ℝ) :
    twist s ∈ MarkedPoints.diffeoGroup o (topRoots k) ↔ ∃ n : ℤ, s = n / k :=
  MarkedMappingClassGroupSanity.twist_mem_markedDiffeoGroup_topRoots_iff o hk s

/-- Value. On the closed annulus with the `k`-th roots of unity marked on the top circle, some
mapping class rotates the marked points by one step. -/
theorem exists_permutation_eq_rotation {k : ℕ} (hk : k ≠ 0) :
    ∃ a : MarkedMod o (topRoots k), ∀ x : topRoots k,
      (permutation o (finite_topRoots hk).countable.isTotallyDisconnected a x :
        Circle × Set.Icc (0 : ℝ) 1) = (x.1.1 * Circle.exp (2 * Real.pi / k), ⊤) := by
  have h := (twist_mem_diffeoGroup_iff o hk (1 / k)).2 ⟨1, by simp⟩
  refine ⟨QuotientGroup.mk ⟨_, h⟩, fun x => ?_⟩
  rw [permutation_mk]
  obtain ⟨⟨z, t⟩, hz, ht⟩ := x
  change t = ⊤ at ht
  subst ht
  rw [twist_apply_top, mul_one_div]

end Annulus

end Published2.MarkedPointsSanity
