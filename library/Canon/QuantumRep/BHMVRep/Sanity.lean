/-
Tests for the SU(2)-BHMV quantum representation of a mapping class group.
-/
import Canon.QuantumRep.BHMVRep
import Canon.QuantumRep.Basic.Sanity
import Canon.QuantumRep.OperatorSpace.Sanity
import Canon.Lemmas.QuantumRep.EmbeddedSurface
import Canon.Lemmas.QuantumRep.ThickenedStandard

/-!
# Tests for `QuantumRep.bhmvRep`

* The level `k = 2`, where the parameter is a primitive eighth root of unity and the spaces of
  the theory are lines: every mapping class of every surface goes to the identity
  (`bhmvRep_level_two`).
* The torus at `k = 3`, where the parameter is a primitive twelfth root of unity: the image of
  the Dehn twist has order `4` (`orderOf_bhmvRep_torus_twist`), the kernel on the modular group
  consists of the matrices congruent to `1` or `-1` modulo `4` (`bhmvRep_torus_eq_one_iff`), so
  the representation is not trivial (`bhmvRep_torus_ne_one`); the operators are the `2 × 2`
  matrices, the Dehn twist acts as the conjugation by the diagonal matrix with entries `1` and
  `-A ^ 3` and the quarter turn as the conjugation by the matrix of the Hopf link
  (`exists_matrix_model_bhmvRep_torus`).  With the level `2` this shows the order `4 k` of the
  parameter in the values: the twist acts at the twelfth roots of unity and not at the eighth.
* The link with `QuantumRep.rep`, whose values it takes (`bhmvRep_apply`).
* The intertwining identity of the source: the image of the class of a diffeomorphism `f`
  carries the operator of a framed link to the operator of its image under `f × id`
  (`bhmvRep_mk_apply_mk`), and no other map from the mapping class group to the automorphisms
  of the operator space does so (`eq_bhmvRep_of_forall_apply_mk`); the identity operator is fixed
  (`bhmvRep_apply_mk_empty`).
* The stated default: on a surface with boundary the boundary components have the colour `0`,
  so that a band along a boundary component is the scalar of a trivial loop
  (`bhmvRep_apply_mk_band_boundary`).
* The projective form of the source.  Whenever the operators are identified with all
  endomorphisms of a vector space `V`, stacks of links being composites, there is exactly one
  homomorphism from the mapping class group to the group of linear automorphisms of `V` modulo
  scalars whose classes implement the representation by conjugation, whatever lift is taken
  (`existsUnique_projective`).
* On the standard closed surface of genus `g` at `k = 3` the identity operator is not zero: the
  representation does not act on the zero space (`mk_empty_ne_zero_standard_level_three`).
* The stated default again, on the closed disc at `k = 3`: with the colour `0` on its boundary
  circle the disc has a line for its space, and the image of every mapping class has a value
  that is not zero (`exists_bhmvRep_disc_apply_ne_zero`).  With the colour `1` the space of the
  disc is zero (`apply_eq_zero_of_disc_colour_one`) and no automorphism of it has such
  a value.
-/

namespace QuantumRep.BHMVRepSanity

open scoped Manifold ContDiff

section LevelTwo

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  (o : Manifold.Orientation I S)

/-- **The level `k = 2`.**  At a primitive eighth root of unity the spaces of the theory are
lines and `PAut` of a line is trivial: every mapping class goes to the identity. -/
theorem bhmvRep_level_two (A : {A : ℂˣ // IsPrimitiveRoot A (4 * 2)})
    (φ : Surface.Mod o (∅ : Set S)) : bhmvRep o 2 A φ = 1 := by
  have h8 : ((A : ℂˣ) : ℂ) ^ 8 = 1 := by
    rw [← Units.val_pow_eq_pow_val, A.2.pow_eq_one, Units.val_one]
  have h4 : ((A : ℂˣ) : ℂ) ^ 4 ≠ 1 := fun h => by
    have h' : (A : ℂˣ) ^ 4 = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val, h, Units.val_one])
    have := A.2.dvd_of_pow_eq_one 4 h'
    omega
  have hA : ((A : ℂˣ) : ℂ) ^ 4 = -1 := by
    have h : (((A : ℂˣ) : ℂ) ^ 4 - 1) * (((A : ℂˣ) : ℂ) ^ 4 + 1) = 0 := by
      linear_combination h8
    rcases mul_eq_zero.1 h with h | h
    · exact absurd (sub_eq_zero.1 h) h4
    · exact eq_neg_of_add_eq_zero_left h
  exact rep_eq_one_of_level_two o ∅ A 0 0 hA φ (preservesColours_empty 0 φ)

end LevelTwo

section Torus

variable (A : {A : ℂˣ // IsPrimitiveRoot A (4 * 3)})

/-- **The Dehn twist of the torus at `k = 3`.**  The image of the class of the Dehn twist
`(z, w) ↦ (z * w, w)`, a mapping class of infinite order, has order exactly `4`: the order in
`PGL(2, ℂ)` of the diagonal matrix with the entries `1` and `-A ^ 3`.  In particular the
representation is not the trivial homomorphism. -/
theorem orderOf_bhmvRep_torus_twist
    (f : Surface.diffeoGroup Surface.torusOrientation (∅ : Set (Circle × Circle)))
    (hf : ∀ x : Circle × Circle, (f : Circle × Circle ≃ₜ Circle × Circle) x = (x.1 * x.2, x.2)) :
    orderOf (bhmvRep Surface.torusOrientation 3 A (QuotientGroup.mk f)) = 4 :=
  orderOf_rep_torus_twist_of_level_three A.2 0 0 f hf

/-- **The kernel on the modular group at `k = 3`.**  Let `M` be a matrix of `SL(2, ℤ)` with
entries `a`, `b`, `c`, `d` and `f` the diffeomorphism `(z, w) ↦ (z ^ a * w ^ b, z ^ c * w ^ d)`
of the torus.  The class of `f` goes to the identity exactly when `M` is congruent to `1` or to
`-1` modulo `4`. -/
theorem bhmvRep_torus_eq_one_iff (M : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (f : Surface.diffeoGroup Surface.torusOrientation (∅ : Set (Circle × Circle)))
    (hf : ∀ x : Circle × Circle, (f : Circle × Circle ≃ₜ Circle × Circle) x =
      (x.1 ^ M 0 0 * x.2 ^ M 0 1, x.1 ^ M 1 0 * x.2 ^ M 1 1)) :
    bhmvRep Surface.torusOrientation 3 A (QuotientGroup.mk f) = 1 ↔
      M ∈ CongruenceSubgroup.Gamma 4 ∨ -M ∈ CongruenceSubgroup.Gamma 4 :=
  rep_torus_eq_one_iff_of_level_three A.2 0 0 M f hf

/-- The representation of the torus at `k = 3` is not trivial: the Dehn twist is not in its
kernel. -/
theorem bhmvRep_torus_ne_one : bhmvRep Surface.torusOrientation 3 A ≠ 1 := fun h => by
  have h4 := orderOf_bhmvRep_torus_twist A
    (Torus.slDiffeo Surface.torusOrientation Torus.twistMatrix)
    (Torus.slDiffeo_twistMatrix_apply Surface.torusOrientation)
  rw [h, MonoidHom.one_apply, orderOf_one] at h4
  exact absurd h4 (by decide)

/-- **The torus at `k = 3`, in matrices.**  The space of the theory has the basis of the colours
`0` and `1`, and the operator space is identified with the `2 × 2` matrices, the empty link
being the identity matrix and stacks of links products.  The identification can be made so that
the Dehn twist `(z, w) ↦ (z * w, w)` goes to the conjugation by the diagonal matrix of the twist
coefficients `1` and `-A ^ 3` of the two colours, and the quarter turn `(z, w) ↦ (w⁻¹, z)` to the
conjugation by the matrix of the values of the Hopf link coloured by `0` and `1`: the classes in
`PGL(2, ℂ)` of the matrices `T` and `S` of the theory. -/
theorem exists_matrix_model_bhmvRep_torus
    (f g : Surface.diffeoGroup Surface.torusOrientation (∅ : Set (Circle × Circle)))
    (hf : ∀ x : Circle × Circle, (f : Circle × Circle ≃ₜ Circle × Circle) x = (x.1 * x.2, x.2))
    (hg : ∀ x : Circle × Circle, (g : Circle × Circle ≃ₜ Circle × Circle) x = (x.2⁻¹, x.1)) :
    ∃ Θ : OperatorSpace Surface.torusOrientation (∅ : Set (Circle × Circle)) A 0 0 ≃ₗ[ℂ]
        Matrix (Fin 2) (Fin 2) ℂ,
      Θ (OperatorSpace.mk Surface.torusOrientation ∅ A 0 0 ∅) = 1 ∧
      (∀ L₁ L₂ : TorusLink,
        Θ (OperatorSpace.mk Surface.torusOrientation ∅ A 0 0 (L₁.stack L₂)) =
          Θ (OperatorSpace.mk Surface.torusOrientation ∅ A 0 0 L₁) *
            Θ (OperatorSpace.mk Surface.torusOrientation ∅ A 0 0 L₂)) ∧
      (∀ x, Θ (bhmvRep Surface.torusOrientation 3 A (QuotientGroup.mk f) x) =
        !![1, 0; 0, -((A : ℂˣ) : ℂ) ^ 3] * Θ x * !![1, 0; 0, -((A : ℂˣ) : ℂ) ^ 3]⁻¹) ∧
      ∀ x, Θ (bhmvRep Surface.torusOrientation 3 A (QuotientGroup.mk g) x) =
        !![1, -1; -1, -1] * Θ x * !![1, -1; -1, -1]⁻¹ :=
  exists_linearEquiv_matrix_rep_torus_of_level_three A.2 0 0 f g hf hg

end Torus

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  (o : Manifold.Orientation I S) (k : ℕ) (A : {A : ℂˣ // IsPrimitiveRoot A (4 * k)})

/-- **The link with `QuantumRep.rep`.**  The homomorphism takes the values of the quantum
representation of the surface without marked points, with boundary colours `0`. -/
theorem bhmvRep_apply (φ : Surface.Mod o (∅ : Set S)) :
    bhmvRep o k A φ = rep o ∅ A 0 0 φ :=
  rfl

/-- **The intertwining identity.**  The image of the class of a diffeomorphism `f` carries the
operator of a framed link `L` of the thickened surface to the operator of any framed link lying
over the image of `L` under `f × id`. -/
theorem bhmvRep_mk_apply_mk (f : Surface.diffeoGroup o (∅ : Set S))
    {L L' : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured (∅ : Set S) × ℝ)}
    (h : shadow L' = Prod.map (f : S ≃ₜ S) id '' shadow L) :
    bhmvRep o k A (QuotientGroup.mk f) (OperatorSpace.mk o ∅ A 0 0 L) =
      OperatorSpace.mk o ∅ A 0 0 L' :=
  rep_mk_of_shadow (preservesColours_empty 0 _) f rfl h

/-- **Uniqueness.**  A map from the mapping class group to the automorphisms of the operator
space that satisfies the intertwining identity is the representation: the operators of framed
links span the operator space. -/
theorem eq_bhmvRep_of_forall_apply_mk
    (ρ : Surface.Mod o (∅ : Set S) → OperatorSpace o ∅ A 0 0 ≃ₗ[ℂ] OperatorSpace o ∅ A 0 0)
    (hρ : ∀ (f : Surface.diffeoGroup o (∅ : Set S))
      (L L' : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured (∅ : Set S) × ℝ)),
      shadow L' = Prod.map (f : S ≃ₜ S) id '' shadow L →
        ρ (QuotientGroup.mk f) (OperatorSpace.mk o ∅ A 0 0 L) = OperatorSpace.mk o ∅ A 0 0 L') :
    ρ = bhmvRep o k A := by
  funext φ
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
  exact eq_rep_of_forall_apply_mk o ∅ A 0 0 _ (preservesColours_empty 0 _) f rfl _ (hρ f)

/-- Every mapping class fixes the class of the empty link, the identity operator. -/
theorem bhmvRep_apply_mk_empty (φ : Surface.Mod o (∅ : Set S)) :
    bhmvRep o k A φ (OperatorSpace.mk o ∅ A 0 0 ∅) = OperatorSpace.mk o ∅ A 0 0 ∅ :=
  rep_apply_mk_empty o ∅ A 0 0 φ (preservesColours_empty 0 φ)

/-- **The stated default on a surface with boundary.**  The boundary components carry the
colour `0`.  Let `e` map the cylinder `Circle × [0, 1]` onto a closed collar of the boundary
component `b`, the circle at level `0` going onto `b`, let `L` be a framed link with no point
above the collar and `L'` the link `L` with the band of height `[-1, 1]` above the circle at
level `1`.  Then the operator of `L'` and its image under every mapping class are the multiples
of those of `L` by `-(A ^ 2 + A⁻¹ ^ 2)`, the value of a trivial loop: the boundary is capped by
a disc. -/
theorem bhmvRep_apply_mk_band_boundary
    {L L' : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured (∅ : Set S) × ℝ)}
    {e : Circle × ℝ → S} {b : ConnectedComponents (I.boundary S)}
    (hec : ContinuousOn e (Set.univ ×ˢ Set.Icc 0 1))
    (hei : Set.InjOn e (Set.univ ×ˢ Set.Icc 0 1))
    (heb : e '' (Set.univ ×ˢ {0}) = Subtype.val '' (ConnectedComponents.mk ⁻¹' {b}))
    (hL : Disjoint (shadow L) ((e '' (Set.univ ×ˢ Set.Icc 0 1)) ×ˢ Set.univ))
    (hL' : shadow L' = shadow L ∪ (e '' (Set.univ ×ˢ {1})) ×ˢ Set.Icc (-1) 1)
    (φ : Surface.Mod o (∅ : Set S)) :
    bhmvRep o k A φ (OperatorSpace.mk o ∅ A 0 0 L') =
      -(((A : ℂˣ) : ℂ) ^ 2 + ((A : ℂˣ) : ℂ)⁻¹ ^ 2) •
        bhmvRep o k A φ (OperatorSpace.mk o ∅ A 0 0 L) := by
  rw [OperatorSpace.mk_band_boundary o ∅ A 0 0 hec hei heb (by simp) hL hL', map_smul]
  simp [peripheralValue]

/-- **The projective form.**  Let the surface have no boundary, and let the operator space be
identified with the algebra of all endomorphisms of a complex vector space `V` by a linear
bijection `e` that sends the empty link to the identity and stacks of links to composites, as
the curve operators of the theory do when they span `End(V)`.  Then there is exactly one
homomorphism `ρ` from the mapping class group to the group `PAut(V)` of linear automorphisms of
`V` modulo scalars such that, for every mapping class `φ` and every lift `T` of `ρ φ`, the
image of `φ` in the operator space is the conjugation `x ↦ T x T⁻¹`. -/
theorem existsUnique_projective [IsEmpty (I.boundary S)] {V : Type*} [AddCommGroup V]
    [Module ℂ V] (e : OperatorSpace o ∅ A 0 0 ≃ₗ[ℂ] Module.End ℂ V)
    (h1 : e (OperatorSpace.mk o ∅ A 0 0 ∅) = 1)
    (hmul : ∀ L₁ L₂ : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured (∅ : Set S) × ℝ),
      e (OperatorSpace.mk o ∅ A 0 0 (L₁.stack L₂)) =
        e (OperatorSpace.mk o ∅ A 0 0 L₁) * e (OperatorSpace.mk o ∅ A 0 0 L₂)) :
    ∃! ρ : Surface.Mod o (∅ : Set S) →* (V ≃ₗ[ℂ] V) ⧸ Subgroup.center (V ≃ₗ[ℂ] V),
      ∀ (φ : Surface.Mod o (∅ : Set S)) (T : V ≃ₗ[ℂ] V), QuotientGroup.mk T = ρ φ →
        ∀ x, e (bhmvRep o k A φ x) = T.toLinearMap ∘ₗ e x ∘ₗ T.symm.toLinearMap := by
  have hspan := span_range_operatorSpace_mk o (∅ : Set S) (A : ℂˣ) 0 0
  -- the representation respects the product carried over from `End(V)`
  have hprod : ∀ (φ : Surface.Mod o (∅ : Set S)) (x y : OperatorSpace o ∅ A 0 0),
      e (bhmvRep o k A φ (e.symm (e x * e y))) =
        e (bhmvRep o k A φ x) * e (bhmvRep o k A φ y) := by
    intro φ
    obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
    set T := bhmvRep o k A (QuotientGroup.mk f) with hT
    have hB : ((LinearMap.mul ℂ (Module.End ℂ V)).compl₁₂ e.toLinearMap e.toLinearMap).compr₂
          (e.toLinearMap ∘ₗ T.toLinearMap ∘ₗ e.symm.toLinearMap) =
        (LinearMap.mul ℂ (Module.End ℂ V)).compl₁₂ (e.toLinearMap ∘ₗ T.toLinearMap)
          (e.toLinearMap ∘ₗ T.toLinearMap) := by
      refine LinearMap.ext_on_range hspan fun L₁ => LinearMap.ext_on_range hspan fun L₂ => ?_
      obtain ⟨L₁', hL₁'⟩ := exists_shadow_eq_image f.2 L₁
      obtain ⟨L₂', hL₂'⟩ := exists_shadow_eq_image f.2 L₂
      simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
        LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
      rw [← hmul, LinearEquiv.symm_apply_apply, hT, bhmvRep_mk_apply_mk o k A f hL₁',
        bhmvRep_mk_apply_mk o k A f hL₂', ← hmul]
      exact congrArg e (rep_mk_stack o A 0 0 f hL₁' hL₂')
    intro x y
    exact congrArg (fun B => B x y) hB
  -- the automorphism of the algebra `End(V)` given by a mapping class
  let α : Surface.Mod o (∅ : Set S) →* (Module.End ℂ V ≃ₐ[ℂ] Module.End ℂ V) :=
    MonoidHom.mk'
      (fun φ => AlgEquiv.ofLinearEquiv (e.symm.trans ((bhmvRep o k A φ).trans e))
        (by
          change e (bhmvRep o k A φ (e.symm 1)) = 1
          rw [← h1, LinearEquiv.symm_apply_apply, bhmvRep_apply_mk_empty])
        (fun x y => by
          change e (bhmvRep o k A φ (e.symm (x * y))) =
            e (bhmvRep o k A φ (e.symm x)) * e (bhmvRep o k A φ (e.symm y))
          rw [← hprod, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]))
      (fun φ ψ => AlgEquiv.ext fun x => by
        change e (bhmvRep o k A (φ * ψ) (e.symm x)) =
          e (bhmvRep o k A φ (e.symm (e (bhmvRep o k A ψ (e.symm x)))))
        rw [map_mul, LinearEquiv.symm_apply_apply]
        rfl)
  have hα : ∀ φ x, α φ (e x) = e (bhmvRep o k A φ x) := fun φ x =>
    congrArg (fun y => e (bhmvRep o k A φ y)) (e.symm_apply_apply x)
  refine ⟨(LinearEquiv.quotientCenterEquivAlgAut ℂ V).symm.toMonoidHom.comp α, ?_, ?_⟩
  · intro φ T hT x
    have h2 : LinearEquiv.conjAlgAut ℂ V T = α φ := by
      rw [← LinearEquiv.quotientCenterEquivAlgAut_mk, hT]
      exact (LinearEquiv.quotientCenterEquivAlgAut ℂ V).apply_symm_apply (α φ)
    rw [← hα, ← h2, LinearEquiv.conjAlgAut_apply]
  · intro ρ hρ
    refine MonoidHom.ext fun φ => ?_
    obtain ⟨T, hT⟩ := QuotientGroup.mk_surjective (ρ φ)
    have h2 : LinearEquiv.conjAlgAut ℂ V T = α φ := AlgEquiv.ext fun y => by
      rw [LinearEquiv.conjAlgAut_apply, ← e.apply_symm_apply y, ← hρ φ T hT, hα]
    change ρ φ = (LinearEquiv.quotientCenterEquivAlgAut ℂ V).symm (α φ)
    rw [← h2, ← LinearEquiv.quotientCenterEquivAlgAut_mk, MulEquiv.symm_apply_apply, hT]

end General

/-- **The closed surface of genus `g` at `k = 3`.**  On the standard closed surface of genus
`g`, with any orientation and at every primitive twelfth root of unity, the class of the empty
link, the identity operator, is not zero: the operator space is not the zero space. -/
theorem mk_empty_ne_zero_standard_level_three (g : ℕ)
    (o : Manifold.Orientation (𝓡 2) ↥(Surface.standard g))
    (A : {A : ℂˣ // IsPrimitiveRoot A (4 * 3)})
    (φ : Surface.Mod o (∅ : Set ↥(Surface.standard g))) :
    bhmvRep o 3 A φ (OperatorSpace.mk o ∅ A 0 0 ∅) ≠ 0 := by
  have : IsEmpty ((𝓡 2).boundary ↥(Surface.standard g)) :=
    Set.isEmpty_coe_sort.2 (Surface.boundary_standard g)
  obtain ⟨j, hj, hinj, ho⟩ := exists_embedding_thickened_standard g o
  rw [bhmvRep_apply_mk_empty]
  exact OperatorSpace.mk_empty_ne_zero_of_pow_twelve A.2.pow_eq_one 0 0 (fun _ _ => rfl) hj hinj ho

/-- With the colour `1` on its boundary circle and no marked point, the closed unit disc has
the zero space at a primitive twelfth root of unity, whatever its orientation
(`OperatorSpace.subsingleton_disc_of_colour_one`): an automorphism of that space has no value
other than zero. -/
@[simp]
theorem apply_eq_zero_of_disc_colour_one
    (o : Manifold.Orientation (𝓡∂ 2) (Manifold.ClosedBall 2))
    (A : {A : ℂˣ // IsPrimitiveRoot A (4 * 3)})
    (T : OperatorSpace o (∅ : Set (Manifold.ClosedBall 2)) (A : ℂˣ) 1 0 ≃ₗ[ℂ]
      OperatorSpace o (∅ : Set (Manifold.ClosedBall 2)) (A : ℂˣ) 1 0)
    (x : OperatorSpace o (∅ : Set (Manifold.ClosedBall 2)) (A : ℂˣ) 1 0) : T x = 0 := by
  obtain ⟨b⟩ : Nonempty (ConnectedComponents ((𝓡∂ 2).boundary (Manifold.ClosedBall 2))) :=
    ⟨ConnectedComponents.mk ⟨discCollar (1, 0), by
      rw [← image_discCollar_zero]
      exact ⟨(1, 0), by simp, rfl⟩⟩⟩
  have := OperatorSpace.subsingleton_disc_of_colour_one o A 1 0 A.2 b rfl
  exact Subsingleton.elim _ _

/-- **The stated default on the closed disc at `k = 3`.**  There is a primitive twelfth root of
unity, and for each one and each mapping class of the closed unit disc with its standard
orientation, the image of the mapping class has a value that is not zero.  The boundary circle
carries the colour `0`, for which the space of the theory is a line, with the operator of the
empty link for its identity; with the colour `1` on the boundary circle the space of the disc
is zero and there is no such value. -/
theorem exists_bhmvRep_disc_apply_ne_zero :
    Nonempty {A : ℂˣ // IsPrimitiveRoot A (4 * 3)} ∧
      ∀ (A : {A : ℂˣ // IsPrimitiveRoot A (4 * 3)})
        (φ : Surface.Mod (Manifold.ClosedBall.orientation 2) (∅ : Set (Manifold.ClosedBall 2))),
        ∃ x, bhmvRep (Manifold.ClosedBall.orientation 2) 3 A φ x ≠ 0 := by
  refine ⟨?_, fun A φ => ⟨OperatorSpace.mk _ ∅ A 0 0 ∅, ?_⟩⟩
  · have h := Complex.isPrimitiveRoot_exp 12 (by norm_num)
    exact ⟨⟨h.isUnit (by norm_num) |>.unit, IsPrimitiveRoot.coe_units_iff.1 (by simpa using h)⟩⟩
  · rw [bhmvRep_apply_mk_empty]
    exact OperatorSpace.mk_empty_disc_ne_zero_of_pow_twelve _ A 0 0 A.2.pow_eq_one fun _ => rfl

end QuantumRep.BHMVRepSanity
