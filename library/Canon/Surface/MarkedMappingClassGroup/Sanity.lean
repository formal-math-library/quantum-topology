/-
Tests for the mapping class group with marked points and free boundary: its relation with the
mapping class group that fixes the boundary, the plane and the torus, the closed annulus with
and without marked points on a boundary circle.
-/
import Canon.Surface.MarkedMappingClassGroup
import Canon.Surface.MappingClassGroup.Sanity
import Canon.Lemmas.Surface.AnnulusLowerTwist

/-!
# Tests for `Surface.MarkedMod`

* The group `Surface.markedDiffeoGroup o P` consists of the diffeomorphisms that preserve the
  orientation and map `P` onto itself (`mem_markedDiffeoGroup_iff`); those that moreover fix the
  boundary pointwise form `Surface.diffeoGroup o P`
  (`mem_diffeoGroup_iff_mem_markedDiffeoGroup`), and without boundary the two groups are equal
  (`markedDiffeoGroup_eq_diffeoGroup`).
* Link with `Surface.Mod`.  Sending the class of a diffeomorphism to its class is a homomorphism
  `Mod o P →* MarkedMod o P` (`exists_monoidHom_mod_markedMod`); without boundary it is an
  isomorphism (`exists_mulEquiv_mod_markedMod`).  With boundary it need not be injective: on
  the closed annulus the class of the Dehn twist about the core circle, of infinite order in
  `Surface.Mod`, is sent to the trivial class (`not_injective_mod_markedMod_annulus`).
* On the plane the members are the diffeomorphisms with positive Jacobian determinant that map
  the marked points onto themselves (`mem_markedDiffeoGroup_plane_iff`): the half-turn
  exchanging two marked points is one (`subLeft_mem_markedDiffeoGroup`), complex conjugation
  and a translation that moves the marked point are not (`conj_notMem_markedDiffeoGroup`,
  `addRight_notMem_markedDiffeoGroup_singleton`).  Values: the group of the plane is trivial
  (`subsingleton_markedMod_plane`) and that of the plane with two marked points has two
  elements (`card_markedMod_pair`).
* On the torus the matrices of `SL(2, ℤ)` give pairwise different classes
  (`exists_injective_monoidHom_markedMod_torus`).
* On the closed annulus `Circle × [0, 1]` without marked points, a sphere with two punctures in
  the convention of the source, every twist is a member (`twist_mem_markedDiffeoGroup`), the
  twist by half a turn is not a member of the group that fixes the boundary
  (`twist_half_notMem_diffeoGroup`), and every twist is isotopic to the identity
  (`mk_twist_eq_one`).
* On the closed annulus with the `k`-th roots of unity marked on the top circle the twist by
  `s` turns is a member exactly when `k s` is a whole number
  (`twist_mem_markedDiffeoGroup_topRoots_iff`), and the class of the twist by `1 / k` turns has
  order `k` (`orderOf_mk_twist_topRoots`): its `k`-th power, the twist by one turn, is undone
  by rotating the unmarked bottom circle, and no smaller power fixes the marked points.  For the
  product orientation this gives an element of order `k` (`exists_orderOf_eq_markedMod_annulus`);
  `exists_mk_twist_topRoots_orderOf` states the value with its representative.
* A diffeomorphism isotopic to the identity fixes each point of a discrete set of marked points
  (`apply_eq_of_mem_markedIsotopicToOne`), so mapping classes permute the marked points
  (`exists_monoidHom_perm_marked`); mapping classes multiply by composing representatives
  (`mul_eq_mk_mul`).
-/

namespace Surface.MarkedMappingClassGroupSanity

open scoped Manifold ContDiff
open Module

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (P : Set S)

/-- The members of the group are the homeomorphisms that are smooth with smooth inverse,
preserve the orientation and map the set of marked points onto itself. -/
theorem mem_markedDiffeoGroup_iff (f : S ≃ₜ S) :
    f ∈ markedDiffeoGroup o P ↔
      ContMDiff I I ∞ f ∧ ContMDiff I I ∞ f.symm ∧ o.Preserves o f ∧ f '' P = P :=
  ⟨fun h => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1, h.2.2.1⟩, h.2.2.2⟩⟩

/-- The diffeomorphisms of `Surface.diffeoGroup o P`, which fix the boundary pointwise, belong
to `Surface.markedDiffeoGroup o P`. -/
theorem diffeoGroup_le_markedDiffeoGroup : diffeoGroup o P ≤ markedDiffeoGroup o P :=
  fun _ hf => ⟨hf.1.1, hf.2⟩

/-- The group `Surface.diffeoGroup o P` consists of the members of
`Surface.markedDiffeoGroup o P` that fix every boundary point. -/
theorem mem_diffeoGroup_iff_mem_markedDiffeoGroup (f : S ≃ₜ S) :
    f ∈ diffeoGroup o P ↔ f ∈ markedDiffeoGroup o P ∧ ∀ x ∈ I.boundary S, f x = x :=
  ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩

/-- On a manifold without boundary the group is `Surface.diffeoGroup o P`. -/
theorem markedDiffeoGroup_eq_diffeoGroup (h : I.boundary S = ∅) :
    markedDiffeoGroup o P = diffeoGroup o P := by
  ext f
  rw [mem_diffeoGroup_iff_mem_markedDiffeoGroup, h]
  exact ⟨fun hf => ⟨hf, fun x hx => absurd hx (Set.notMem_empty x)⟩, fun hf => hf.1⟩

/-- Link with `Surface.Mod`: sending the class of a diffeomorphism that fixes the boundary to
its class in `Surface.MarkedMod` is a homomorphism of groups. -/
theorem exists_monoidHom_mod_markedMod :
    ∃ φ : Mod o P →* MarkedMod o P, ∀ f : diffeoGroup o P,
      φ (QuotientGroup.mk f) = QuotientGroup.mk ⟨f, diffeoGroup_le_markedDiffeoGroup o P f.2⟩ := by
  refine ⟨QuotientGroup.map (smoothIsotopicToOne o P) (markedIsotopicToOne o P)
    (Subgroup.inclusion (diffeoGroup_le_markedDiffeoGroup o P)) fun f hf => ?_, fun f => rfl⟩
  obtain ⟨F, hF, hs, h0, h1⟩ := hf
  exact ⟨F, fun t => diffeoGroup_le_markedDiffeoGroup o P (hF t), hs, h0, h1⟩

/-- Link with `Surface.Mod`: on a manifold without boundary the two mapping class groups are
isomorphic, the class of a diffeomorphism corresponding to its class. -/
theorem exists_mulEquiv_mod_markedMod (h : I.boundary S = ∅) :
    ∃ φ : Mod o P ≃* MarkedMod o P, ∀ f : diffeoGroup o P,
      φ (QuotientGroup.mk f) = QuotientGroup.mk ⟨f, diffeoGroup_le_markedDiffeoGroup o P f.2⟩ := by
  obtain ⟨φ, hφ⟩ := exists_monoidHom_mod_markedMod o P
  have e := markedDiffeoGroup_eq_diffeoGroup o P h
  have hinj : Function.Injective φ := by
    refine (injective_iff_map_eq_one φ).2 fun a ha => ?_
    obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective a
    rw [hφ] at ha
    obtain ⟨F, hF, hs, h0, h1⟩ := (QuotientGroup.eq_one_iff _).1 ha
    exact (QuotientGroup.eq_one_iff f).2 ⟨F, fun t => e ▸ hF t, hs, h0, h1⟩
  have hsurj : Function.Surjective φ := by
    intro b
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective b
    exact ⟨QuotientGroup.mk ⟨g, e ▸ g.2⟩, hφ _⟩
  exact ⟨MulEquiv.ofBijective φ ⟨hinj, hsurj⟩, hφ⟩

/-- A diffeomorphism isotopic to the identity fixes each point of a discrete set of marked
points, although the group allows marked points to be permuted. -/
theorem apply_eq_of_mem_markedIsotopicToOne (hP : IsDiscrete P) {g : markedDiffeoGroup o P}
    (hg : g ∈ markedIsotopicToOne o P) {x : S} (hx : x ∈ P) : (g : S ≃ₜ S) x = x := by
  obtain ⟨F, hF, hs, h0, h1⟩ := hg
  have h := Set.MapsTo.apply_eq_of_isDiscrete hP (F := fun t x => F t x) hs.continuous
    (fun t y hy => by
      have h2 : F t '' P = P := (hF t).2
      rw [← h2]
      exact Set.mem_image_of_mem _ hy) hx 0 1
  rw [h0, h1] at h
  exact h

/-- Mapping classes permute the marked points: for a discrete set `P` of marked points there is
a homomorphism to the group of permutations of `P` which sends the class of a diffeomorphism
`f` to the permutation `x ↦ f x`. -/
theorem exists_monoidHom_perm_marked (hP : IsDiscrete P) :
    ∃ φ : MarkedMod o P →* Equiv.Perm P, ∀ (f : markedDiffeoGroup o P) (x : P),
      (φ (QuotientGroup.mk f) x : S) = (f : S ≃ₜ S) x := by
  let ψ : markedDiffeoGroup o P →* Equiv.Perm P :=
    { toFun := fun f => ((f : S ≃ₜ S).toEquiv.image P).trans (Equiv.setCongr f.2.2)
      map_one' := by
        ext x
        rfl
      map_mul' := fun f g => by
        ext x
        rfl }
  have hψ : ∀ (f : markedDiffeoGroup o P) (x : P), (ψ f x : S) = (f : S ≃ₜ S) x :=
    fun _ _ => rfl
  refine ⟨QuotientGroup.lift (markedIsotopicToOne o P) ψ fun g hg => ?_, fun f x => hψ f x⟩
  ext x
  rw [hψ]
  exact apply_eq_of_mem_markedIsotopicToOne o P hP hg x.2

/-- Two members of the group have the same mapping class exactly when they are joined by a
smooth isotopy through the group. -/
theorem eq_iff_smoothIsotopicThrough (f g : markedDiffeoGroup o P) (a b : MarkedMod o P)
    (ha : a = QuotientGroup.mk f) (hb : b = QuotientGroup.mk g) :
    a = b ↔ ∃ F : ℝ → S ≃ₜ S, (∀ t, F t ∈ markedDiffeoGroup o P) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × S => F p.1 p.2) ∧ F 0 = f ∧ F 1 = g := by
  rw [ha, hb]
  exact MarkedMod.mk_eq_mk_iff

/-- Mapping classes multiply by composing representatives: the product of the classes of `f`
and `g` is the class of `x ↦ f (g x)`. -/
theorem mul_eq_mk_mul (f g : markedDiffeoGroup o P) (a b : MarkedMod o P)
    (ha : a = QuotientGroup.mk f) (hb : b = QuotientGroup.mk g) :
    a * b = QuotientGroup.mk (f * g) ∧
      ∀ x, ((f * g : markedDiffeoGroup o P) : S ≃ₜ S) x = (f : S ≃ₜ S) ((g : S ≃ₜ S) x) := by
  rw [ha, hb]
  exact ⟨rfl, fun _ => rfl⟩

end General

section Plane

variable (w : Orientation ℝ ℂ (Fin (finrank ℝ ℂ)))

/-- On the plane the group consists of the homeomorphisms that are smooth with smooth inverse,
have positive Jacobian determinant everywhere, and map the set of marked points onto itself. -/
theorem mem_markedDiffeoGroup_plane_iff (f : ℂ ≃ₜ ℂ) (P : Set ℂ) :
    f ∈ markedDiffeoGroup (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) P ↔
      ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ f.symm ∧
        (∀ z : ℂ, 0 < LinearMap.det (fderiv ℝ f z : ℂ →ₗ[ℝ] ℂ)) ∧ f '' P = P := by
  rw [markedDiffeoGroup_eq_diffeoGroup _ _ Plane.boundary_eq_empty]
  exact MappingClassGroupSanity.mem_diffeoGroup_plane_iff w f P

/-- The half-turn `z ↦ p + q - z` exchanging two marked points `p` and `q` of the plane is in
the group: marked points may be permuted. -/
theorem subLeft_mem_markedDiffeoGroup (p q : ℂ) :
    Homeomorph.subLeft (p + q) ∈
      markedDiffeoGroup (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) {p, q} :=
  diffeoGroup_le_markedDiffeoGroup _ _ (MappingClassGroupSanity.subLeft_mem_diffeoGroup w p q)

/-- Complex conjugation, a reflection of the plane, is not in the group: it reverses
orientation. -/
theorem conj_notMem_markedDiffeoGroup :
    Complex.conjCLE.toHomeomorph ∉
      markedDiffeoGroup (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) ∅ :=
  fun h => Plane.not_preserves_conjCLE w h.1.2.2

/-- A translation that moves the marked point is not in the group of the plane marked at the
origin: the set of marked points must be mapped onto itself. -/
theorem addRight_notMem_markedDiffeoGroup_singleton {c : ℂ} (hc : c ≠ 0) :
    Homeomorph.addRight c ∉
      markedDiffeoGroup (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) {0} := by
  rintro ⟨-, h⟩
  change Homeomorph.addRight c '' {0} = {0} at h
  rw [Set.image_singleton, Homeomorph.coe_addRight, Set.singleton_eq_singleton_iff] at h
  exact hc (by simpa using h)

/-- Value: the mapping class group of the plane, a sphere with one puncture, is trivial. -/
theorem subsingleton_markedMod_plane :
    Subsingleton (MarkedMod (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) (∅ : Set ℂ)) := by
  obtain ⟨φ, -⟩ := exists_mulEquiv_mod_markedMod (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w)
    (∅ : Set ℂ) Plane.boundary_eq_empty
  have := MappingClassGroupSanity.subsingleton_mod_plane w
  exact φ.symm.toEquiv.subsingleton

/-- Value: the mapping class group of the plane marked at two distinct points has exactly two
elements. -/
theorem card_markedMod_pair {p q : ℂ} (hpq : p ≠ q) :
    Nat.card (MarkedMod (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) ({p, q} : Set ℂ)) = 2 := by
  obtain ⟨φ, -⟩ := exists_mulEquiv_mod_markedMod (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w)
    ({p, q} : Set ℂ) Plane.boundary_eq_empty
  rw [← Nat.card_congr φ.toEquiv]
  exact MappingClassGroupSanity.card_mod_pair w hpq

end Plane

section Torus

variable (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle))

/-- Value on the torus `Circle × Circle`, a closed surface: the linear maps
`(z, w) ↦ (z ^ A 0 0 * w ^ A 0 1, z ^ A 1 0 * w ^ A 1 1)` of the integer matrices `A` of
determinant `1` have pairwise different mapping classes, which form a copy of `SL(2, ℤ)`. -/
theorem exists_injective_monoidHom_markedMod_torus :
    ∃ φ : Matrix.SpecialLinearGroup (Fin 2) ℤ →* MarkedMod o (∅ : Set (Circle × Circle)),
      Function.Injective φ ∧ ∀ A : Matrix.SpecialLinearGroup (Fin 2) ℤ,
        ∀ g : markedDiffeoGroup o (∅ : Set (Circle × Circle)),
          (∀ z w : Circle, (g : Circle × Circle ≃ₜ Circle × Circle) (z, w) =
            (z ^ A.1 0 0 * w ^ A.1 0 1, z ^ A.1 1 0 * w ^ A.1 1 1)) →
          φ A = QuotientGroup.mk g := by
  have hb : ((𝓡 1).prod (𝓡 1)).boundary (Circle × Circle) = ∅ :=
    ModelWithCorners.Boundaryless.boundary_eq_empty
  obtain ⟨ψ, hψ⟩ := exists_mulEquiv_mod_markedMod o (∅ : Set (Circle × Circle)) hb
  obtain ⟨φ, hφ, hA⟩ := MappingClassGroupSanity.exists_injective_monoidHom_torus o
  have e := markedDiffeoGroup_eq_diffeoGroup o (∅ : Set (Circle × Circle)) hb
  refine ⟨ψ.toMonoidHom.comp φ, ψ.injective.comp hφ, fun A g hg => ?_⟩
  have h1 := (hA A).2 ⟨g, e ▸ g.2⟩ hg
  change ψ (φ A) = _
  rw [h1, hψ]

end Torus

section Annulus

open AnnulusTwist

variable (o : Manifold.Orientation ((𝓡 1).prod (𝓡∂ 1)) (Circle × Set.Icc (0 : ℝ) 1))

/-- On the closed annulus `Circle × [0, 1]` without marked points every twist
`(z, t) ↦ (z * exp (2π i s ρ(t)), t)` is a member of the group, whatever the number `s` of
turns by which it rotates the top circle: the boundary circles are free. -/
theorem twist_mem_markedDiffeoGroup (s : ℝ) : twist s ∈ markedDiffeoGroup o ∅ :=
  ⟨⟨contMDiff_twist _, contMDiff_twist_symm _, twist_preserves o _⟩, Set.image_empty _⟩

/-- The twist of the annulus by half a turn rotates the top circle, so it is not a member of
the group `Surface.diffeoGroup`, whose diffeomorphisms fix the boundary pointwise. -/
theorem twist_half_notMem_diffeoGroup : twist (1 / 2) ∉ diffeoGroup o ∅ := by
  intro h
  obtain ⟨n, hn⟩ := (MappingClassGroupSanity.twist_mem_diffeoGroup_iff o (1 / 2)).1 h
  have h2 : (2 : ℝ) * n = 1 := by
    rw [← hn]
    norm_num
  have h3 : (2 : ℤ) * n = 1 := by exact_mod_cast h2
  omega

/-- Value on the closed annulus without marked points: every twist is isotopic to the identity,
by untwisting, so its mapping class is trivial.  In particular the Dehn twist about the core
circle, the twist by one turn, is trivial here, while it has infinite order when the boundary
is fixed. -/
theorem mk_twist_eq_one (s : ℝ) (a : markedDiffeoGroup o ∅)
    (ha : (a : Circle × Set.Icc (0 : ℝ) 1 ≃ₜ Circle × Set.Icc (0 : ℝ) 1) = twist s) :
    (QuotientGroup.mk a : MarkedMod o ∅) = 1 := by
  refine (QuotientGroup.eq_one_iff a).2 ⟨fun r => twist ((1 - r) * s),
    fun r => twist_mem_markedDiffeoGroup o _, ?_, ?_, ?_⟩
  · have h1 : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡∂ 1))) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × (Circle × Set.Icc (0 : ℝ) 1) => (1 - p.1) * s) :=
      ((contDiff_const.sub contDiff_id).mul contDiff_const).contMDiff.comp contMDiff_fst
    have h2 := contMDiff_twist_joint.comp (h1.prodMk contMDiff_snd)
    exact h2
  · rw [ha]
    simp
  · simp [twist_zero]

/-- The homomorphism from the mapping class group that fixes the boundary is not injective on
the closed annulus: it sends the class of the Dehn twist about the core circle, which has
infinite order, to the trivial class. -/
theorem not_injective_mod_markedMod_annulus (φ : Mod o ∅ →* MarkedMod o ∅)
    (hφ : ∀ f : diffeoGroup o ∅,
      φ (QuotientGroup.mk f) = QuotientGroup.mk ⟨f, diffeoGroup_le_markedDiffeoGroup o ∅ f.2⟩) :
    ¬ Function.Injective φ := by
  intro hinj
  have h := (MappingClassGroupSanity.twist_mem_diffeoGroup_iff o 1).2 ⟨1, by simp⟩
  have h1 : φ (QuotientGroup.mk ⟨twist 1, h⟩) = 1 := by
    rw [hφ]
    exact mk_twist_eq_one o 1 _ rfl
  have h2 : (QuotientGroup.mk ⟨twist 1, h⟩ : Mod o ∅) = 1 := hinj (h1.trans (map_one φ).symm)
  refine MappingClassGroupSanity.not_isOfFinOrder_mk_annulusTwist o ⟨twist 1, h⟩ rfl ?_
  rw [h2]
  exact IsOfFinOrder.one

/-- On the closed annulus with the `k`-th roots of unity marked on the top circle, the twist by
`s` turns, which rotates the top circle by `s` turns, is a member of the group exactly when
`k s` is a whole number: the marked points may be permuted but must be mapped onto
themselves. -/
theorem twist_mem_markedDiffeoGroup_topRoots_iff {k : ℕ} (hk : k ≠ 0) (s : ℝ) :
    twist s ∈ markedDiffeoGroup o (topRoots k) ↔ ∃ n : ℤ, s = n / k := by
  constructor
  · intro h
    have h2 : twist s '' topRoots k = topRoots k := h.2
    refine exists_int_of_twist_mem_topRoots hk ?_
    rw [← h2]
    exact Set.mem_image_of_mem _ (one_top_mem_topRoots k)
  · rintro ⟨n, rfl⟩
    exact ⟨⟨contMDiff_twist _, contMDiff_twist_symm _, twist_preserves o _⟩,
      twist_image_topRoots hk n⟩

/-- Value on the closed annulus with `k` marked points on the top circle and none on the
bottom circle: the mapping class of the twist by `1 / k` turns, which moves each marked point
to the next one, has order `k`.  Its `k`-th power is the twist by one turn, which is isotopic
to the identity through diffeomorphisms that fix the top circle and rotate the bottom circle;
a smaller power moves the marked points, so it is not isotopic to the identity. -/
theorem orderOf_mk_twist_topRoots {k : ℕ} (hk : k ≠ 0) (a : markedDiffeoGroup o (topRoots k))
    (ha : (a : Circle × Set.Icc (0 : ℝ) 1 ≃ₜ Circle × Set.Icc (0 : ℝ) 1) = twist (1 / k)) :
    orderOf (QuotientGroup.mk a : MarkedMod o (topRoots k)) = k := by
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk
  have hpow : ∀ m : ℕ, ((a ^ m : markedDiffeoGroup o (topRoots k)) :
      Circle × Set.Icc (0 : ℝ) 1 ≃ₜ Circle × Set.Icc (0 : ℝ) 1) = twist ((m : ℝ) / k) := by
    intro m
    rw [SubgroupClass.coe_pow, ha, twist_pow]
    congr 1
    ring
  refine (orderOf_eq_iff (Nat.pos_of_ne_zero hk)).2 ⟨?_, fun m hm hm0 hone => ?_⟩
  · rw [← QuotientGroup.mk_pow]
    refine (QuotientGroup.eq_one_iff _).2 ⟨fun r => lowerTwist (1 - r),
      fun r => ⟨⟨contMDiff_lowerTwist _, contMDiff_lowerTwist_symm _, lowerTwist_preserves o _⟩,
        lowerTwist_image_topRoots _ k⟩, ?_, ?_, ?_⟩
    · have h1 : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡∂ 1))) 𝓘(ℝ, ℝ) ∞
          (fun p : ℝ × (Circle × Set.Icc (0 : ℝ) 1) => 1 - p.1) :=
        (contDiff_const.sub contDiff_id).contMDiff.comp contMDiff_fst
      have h2 := contMDiff_lowerTwist_joint.comp (h1.prodMk contMDiff_snd)
      exact h2
    · rw [hpow, div_self hk']
      have h3 := lowerTwist_intCast 1
      rw [Int.cast_one] at h3
      change lowerTwist (1 - 0) = twist 1
      rw [sub_zero]
      exact h3
    · simp [lowerTwist_zero]
  · rw [← QuotientGroup.mk_pow] at hone
    have h1 := apply_eq_of_mem_markedIsotopicToOne o (topRoots k) (finite_topRoots hk).isDiscrete
      ((QuotientGroup.eq_one_iff _).1 hone) (one_top_mem_topRoots k)
    rw [hpow] at h1
    exact twist_apply_one_top_ne hm0 hm h1

/-- The test on the marked annulus is not vacuous: the annulus carries the product of the
counterclockwise orientation of the circle and the orientation of the segment `[0, 1]` by
increasing height, and for this orientation the mapping class group of the annulus with `k`
marked points on one boundary circle contains an element of order `k`. -/
theorem exists_orderOf_eq_markedMod_annulus {k : ℕ} (hk : k ≠ 0) :
    ∃ a : MarkedMod (circleOrientation.prod (Manifold.Orientation.icc 0 1)) (topRoots k),
      orderOf a = k := by
  have h := (twist_mem_markedDiffeoGroup_topRoots_iff
    (circleOrientation.prod (Manifold.Orientation.icc 0 1)) hk (1 / k)).2 ⟨1, by simp⟩
  exact ⟨QuotientGroup.mk ⟨_, h⟩, orderOf_mk_twist_topRoots _ hk _ rfl⟩

/-- Value on the closed annulus with `k` marked points on the top circle, with its
representative: the twist by `1 / k` turns, which moves each marked point to the next one, is a
member of the group, and its class in `Surface.MarkedMod` has order `k`.  So marked points may be
permuted by the diffeomorphisms, while the isotopies keep each of them in place. -/
theorem exists_mk_twist_topRoots_orderOf {k : ℕ} (hk : k ≠ 0) :
    ∃ (a : markedDiffeoGroup o (topRoots k)) (c : MarkedMod o (topRoots k)),
      (a : Circle × Set.Icc (0 : ℝ) 1 ≃ₜ Circle × Set.Icc (0 : ℝ) 1) = twist (1 / k) ∧
        c = QuotientGroup.mk a ∧ orderOf c = k := by
  have h := (twist_mem_markedDiffeoGroup_topRoots_iff o hk (1 / k)).2 ⟨1, by simp⟩
  exact ⟨⟨_, h⟩, QuotientGroup.mk ⟨_, h⟩, rfl, rfl, orderOf_mk_twist_topRoots o hk _ rfl⟩

end Annulus

end Surface.MarkedMappingClassGroupSanity
