/-
Tests for extended surfaces with boundary.
-/
import Canon.Lemmas.Bordism.PushLagrangian
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.RealSpan
import Canon.Lemmas.Links2.ExtendedCorner.TwoTori
import Canon.LinearAlgebra.Lagrangian.Sanity
import Canon.Published2.Bordism.InteriorCupForm.Sanity
import Canon.Published2.ExtendedCorner.Surface

/-!
# Tests for extended surfaces with boundary

* The cohomology relative to the boundary is dual to the first homology of the surface, and its
  maximal isotropic subspaces for the cup product are the same as Lagrangian subspaces.
* Every surface has a Lagrangian subspace, of half the dimension of the classes that vanish on the
  boundary.
* A closed surface with a subspace of its first cohomology is an extended surface exactly when the
  subspace is Lagrangian for the intersection form.  So the torus with the line of a non-zero class
  is one, and the torus with the zero subspace is not.
* The classes of a closed surface that extend to a 3-manifold bounded by it are Lagrangian.
* The cylinder `[0, 1] × M` over a closed 1-manifold has the zero subspace and no other.
* On two connected closed surfaces the componentwise subspaces are the direct sums of two Lagrangian
  subspaces.  On two tori there are others.
-/

namespace Published2.ExtendedSurfaceBordismTests

open AlgebraicTopology Bordism.InteriorCohomologyTests BordismB ClopenHomology Set
open scoped Manifold

variable {M N : ClosedOrientedManifold 1} {S : BordismB M N}

/-! ### Surfaces with boundary -/

/-- Link with the source.  The first homology of the surface `S` is dual to its cohomology relative
to the boundary.  The subspaces of the latter that are maximal among those on which the cup product
vanishes are the preimages of the Lagrangian subspaces. -/
theorem exists_isLagrangianB_iff (S : BordismB M N) :
    ∃ β : LinearMap.BilinForm ℝ
        (relativeCohomology ℝ S.carrier ℝ ((𝓡∂ 2).boundary S.carrier) 1),
      (∀ z : singularChain S.carrier (1 + 1), Manifold.IsFundamentalCycle S.orientation z →
        ∀ φ ψ : relativeCocycles ℝ S.carrier ℝ ((𝓡∂ 2).boundary S.carrier) 1,
          β (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ) =
            Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 1 1 φ.1 ψ.1) z) ∧
      ∀ K, β.IsLagrangianB K ↔ ∃ L h, K = (ExtendedSurfaceBordism.mk S L h).lagrangian.comap
        (relativeCohomology.forget ℝ S.carrier ℝ ((𝓡∂ 2).boundary S.carrier) 1) := by
  let f : relativeCohomology ℝ S.carrier ℝ ((𝓡∂ 2).boundary S.carrier) 1 →ₗ[ℝ]
      Bordism.interiorCohomology S 1 :=
    (relativeCohomology.forget ℝ S.carrier ℝ ((𝓡∂ 2).boundary S.carrier) 1).codRestrict _ fun x =>
      (interiorCohomology_eq_range S 1).ge (LinearMap.mem_range_self _ x)
  have hf : Function.Surjective f := by
    rintro ⟨a, ha⟩
    obtain ⟨x, rfl⟩ := (interiorCohomology_eq_range S 1).le ha
    exact ⟨x, rfl⟩
  let β := (Bordism.interiorCupForm S).compl₁₂ f f
  have hβ (x y) : Bordism.interiorCupForm S (f x) (f y) = β x y := rfl
  refine ⟨β, fun z hz φ ψ => Bordism.InteriorCupFormTests.interiorCupForm_apply S hz φ ψ,
    fun K => ⟨fun h => ⟨(K.map f).map (Submodule.subtype _), ⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
  · rintro _ ⟨a, -, rfl⟩
    exact a.2
  · rw [Submodule.submoduleOf, Submodule.comap_map_eq_of_injective Subtype.val_injective]
    exact h.map_of_surjective hβ hf
  · refine le_antisymm (fun x hx => ⟨f x, ⟨x, hx, rfl⟩, rfl⟩) ?_
    rintro x ⟨_, ⟨y, hy, rfl⟩, h0⟩
    have h1 : f (x - y) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact Subtype.ext h0.symm
    exact sub_add_cancel x y ▸ add_mem (h.mem_of_map_eq_zero hβ h1) hy
  · rintro ⟨L, ⟨hL, h⟩, rfl⟩
    refine ⟨fun x hx y hy => h.1 (f x) hx (f y) hy, fun K hK hK' x hx => ?_⟩
    refine h.2 (K.map f) (fun a ha => ?_) ?_ ⟨x, hx, rfl⟩
    · obtain ⟨y, rfl⟩ := hf a
      exact ⟨y, hK ha, rfl⟩
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      exact hK' a ha b hb

/-- Example.  Every surface carries a Lagrangian subspace. -/
theorem exists_surface_eq (S : BordismB M N) :
    ∃ E : ExtendedSurfaceBordism M N, E.surface = S := by
  obtain ⟨L, hL⟩ := LinearMap.BilinForm.exists_isLagrangian (Bordism.interiorCupForm S)
  refine ⟨⟨S, L.map (Submodule.subtype _), ?_, ?_⟩, rfl⟩
  · rintro _ ⟨a, -, rfl⟩
    exact a.2
  · rwa [Submodule.submoduleOf, Submodule.comap_map_eq_of_injective Subtype.val_injective]

/-- Property.  The dimension of a Lagrangian subspace is half that of the space of all classes that
vanish on the boundary. -/
theorem two_mul_finrank (E : ExtendedSurfaceBordism M N) : 2 * Module.finrank ℝ E.lagrangian =
    Module.finrank ℝ (Bordism.interiorCohomology E.surface 1) := by
  have : FiniteDimensional ℝ (singularCohomologyB ℝ E.surface.carrier ℝ 1) :=
    singularCohomologyB.finite_one_of_compactSpace ℝ ℝ (𝓡∂ 2) _
  have hneg := Bordism.InteriorCupFormTests.interiorCupForm_swap E.surface
  have h0 := Bordism.InteriorCupFormTests.eq_zero_of_interiorCupForm E.surface
  have halt : (Bordism.interiorCupForm E.surface).IsAlt := fun a => self_eq_neg.1 (hneg a a)
  rw [← (Submodule.submoduleOfEquivOfLe E.isLagrangian.1).finrank_eq]
  refine E.isLagrangian.2.two_mul_finrank halt ⟨h0, fun a ha => h0 a fun b => ?_⟩
  rw [hneg, ha, neg_zero]

/-- Value.  The cylinder over a closed 1-manifold has the zero subspace and no other. -/
theorem lagrangian_eq_bot {E : ExtendedSurfaceBordism M M} (h : E.surface = cylinder M) :
    E.lagrangian = ⊥ := by
  obtain ⟨_, L, hL⟩ := E
  subst h
  exact eq_bot_iff.2 (hL.1.trans_eq (interiorCohomology_cylinder M 1))

/-! ### Closed surfaces -/

/-- Link with the library.  The extended surfaces whose surface is the closed surface `X` are the
pairs of `X` and a subspace that is Lagrangian for the intersection form. -/
theorem exists_lagrangian_heq_iff (X : ClosedOrientedManifold 2)
    (L : Submodule ℝ (singularCohomologyB ℝ (ClosedBordism.toBordism X).carrier ℝ 1)) :
    (∃ S : ExtendedSurfaceBordism (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1),
      S.surface = ClosedBordism.toBordism X ∧ HEq S.lagrangian L) ↔ X.IsLagrangianB L := by
  refine (Iff.trans ?_ (isLagrangian_toBordism_iff X L))
  refine ⟨?_, fun h => ⟨⟨_, L, h⟩, rfl, HEq.rfl⟩⟩
  rintro ⟨⟨S, L', h⟩, hS, hL⟩
  obtain rfl : S = ClosedBordism.toBordism X := hS
  exact eq_of_heq hL ▸ h

/-- Example.  The torus with the line of a non-zero class is an extended surface. -/
theorem exists_flatTorus_span {u : singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1}
    (hu : u ≠ 0) :
    ∃ E : ExtendedSurfaceBordism (.empty 1) (.empty 1),
      E.surface = ClosedBordism.toBordism flatTorus ∧ HEq E.lagrangian (Submodule.span ℝ {u}) :=
  ⟨torusLine u hu, rfl, HEq.rfl⟩

/-- Non-example.  The torus with the zero subspace is not an extended surface. -/
theorem lagrangian_ne_bot {E : ExtendedSurfaceBordism (.empty 1) (.empty 1)}
    (h : E.surface = ClosedBordism.toBordism flatTorus) : E.lagrangian ≠ ⊥ := by
  obtain ⟨_, L, hL⟩ := E
  subst h
  intro h
  obtain rfl : L = ⊥ := h
  obtain ⟨β, hβ, hL⟩ := (isLagrangian_toBordism_iff flatTorus _).1 hL
  rw [hβ.eq (isIntersectionForm_flatTorus_periodForm ℝ)] at hL
  exact Manifold.FlatTorus.not_isLagrangian_periodForm_bot ℝ hL

/-- Example.  If the closed surface `X` bounds the 3-manifold `W`, the classes of `X` that extend to
`W` form a Lagrangian subspace. -/
theorem exists_range_map_outEnd {X : ClosedOrientedManifold 2}
    (W : BordismB (ClosedOrientedManifold.empty 2) X) :
    ∃ E : ExtendedSurfaceBordism (.empty 1) (.empty 1), E.surface = ClosedBordism.toBordism X ∧
      HEq E.lagrangian (LinearMap.range (singularCohomologyB.map ℝ ℝ 1 W.outEnd)) := by
  obtain ⟨β, hβ, -⟩ := ClosedOrientedManifold.isLagrangian_of_isEmpty (.empty 2) ⊤
  obtain ⟨β', hβ'⟩ := FieldTheoryResults.RTDefect.exists_isCupPairing X
  refine (exists_lagrangian_heq_iff X _).2 ⟨β', hβ', ?_⟩
  obtain ⟨L, hL⟩ := LinearMap.BilinForm.exists_isLagrangian β
  have h := W.isLagrangianB_pushLagrangian hβ hβ' hL
  have := singularCohomologyB.subsingleton_of_isEmpty
    (X := (ClosedOrientedManifold.empty 2).carrier) ℝ ℝ 1
  rwa [pushLagrangian, Subsingleton.elim L ⊤, Submodule.comap_top, Submodule.map_top] at h

/-! ### Componentwise subspaces -/

/-- Example.  Every connected extended surface is componentwise. -/
theorem isComponentwise_of_connectedSpace (S : ExtendedSurfaceBordism M N)
    [ConnectedSpace S.surface.carrier] : S.IsComponentwise :=
  ExtendedSurfaceBordism.isComponentwise_of_preconnectedSpace

/-- Property.  An extended surface is componentwise exactly when every union `A` of connected
components splits the classes of the subspace: each of them is the sum of a class of the subspace
supported in `A` and one supported off `A`. -/
theorem isComponentwise_iff (S : ExtendedSurfaceBordism M N) :
    S.IsComponentwise ↔ ∀ A : Set S.surface.carrier, IsClopen A → ∀ x ∈ S.lagrangian,
      ∃ y ∈ S.lagrangian, ∃ y' ∈ S.lagrangian, y ∈ Bordism.supportedClasses S.surface 1 A ∧
        y' ∈ Bordism.supportedClasses S.surface 1 Aᶜ ∧ x = y + y' := by
  refine ExtendedSurfaceBordism.isComponentwise_iff.trans
    ⟨fun h A hA x hx => ?_, fun h A hA x hx => ?_⟩
  · have hx' := S.isLagrangian.1 hx
    exact ⟨_, h A hA x hx, _, h Aᶜ hA.compl x hx, cohomologyPart_mem_supportedClasses hA hx',
      cohomologyPart_mem_supportedClasses hA.compl hx', (cohomologyPart_add_compl hA x).symm⟩
  · obtain ⟨y, hy, y', -, hyA, hyA', rfl⟩ := h A hA x hx
    rwa [map_add, cohomologyPart_eq_self hA subset_rfl hyA,
      cohomologyPart_eq_zero hA disjoint_compl_right hyA', add_zero]

/-- A Lagrangian subspace of an orthogonal sum that splits gives a Lagrangian subspace of the first
summand. -/
theorem isLagrangianB_map {V V₁ V₂ : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V₁]
    [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂] {β : LinearMap.BilinForm ℝ V}
    {β₁ : LinearMap.BilinForm ℝ V₁} {β₂ : LinearMap.BilinForm ℝ V₂} {r₁ : V →ₗ[ℝ] V₁}
    {r₂ : V →ₗ[ℝ] V₂} (halt : β.IsAlt)
    (hβ : ∀ a b, β a b = β₁ (r₁ a) (r₁ b) + β₂ (r₂ a) (r₂ b))
    (hr : ∀ v, ∃ a, r₁ a = v ∧ r₂ a = 0) {L : Submodule ℝ V} (hL : β.IsLagrangianB L)
    (hs : ∀ x ∈ L, ∃ y ∈ L, r₁ y = r₁ x ∧ r₂ y = 0) : β₁.IsLagrangianB (L.map r₁) := by
  refine ⟨?_, fun K hK hK' v hv => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
    obtain ⟨y, hy, h₁, h₂⟩ := hs x hx
    have h := hL.1 y hy x' hx'
    rwa [hβ, h₁, h₂, map_zero, LinearMap.zero_apply, add_zero] at h
  · obtain ⟨a, rfl, ha⟩ := hr v
    refine ⟨a, hL.mem_of_forall_apply_eq_zero halt fun b hb => ?_, rfl⟩
    rw [hβ, ha, map_zero, LinearMap.zero_apply, add_zero]
    exact hK' _ hv _ (hK ⟨b, hb, rfl⟩)

/-- Example.  On the disjoint union of two connected closed surfaces the componentwise subspaces are
the direct sums of two Lagrangian subspaces. -/
theorem isComponentwise_sum_iff {X X' : ClosedOrientedManifold 2} [ConnectedSpace X.carrier]
    [ConnectedSpace X'.carrier] {L hL} :
    ExtendedSurfaceBordism.IsComponentwise ⟨ClosedBordism.toBordism (X.sum X'), L, hL⟩ ↔
      ∃ L₁ L₂, X.IsLagrangianB L₁ ∧ X'.IsLagrangianB L₂ ∧ L = sumLagrangian L₁ L₂ := by
  let i₁ : C(X.carrier, (ClosedBordism.toBordism (X.sum X')).carrier) := ⟨Sum.inl, continuous_inl⟩
  let i₂ : C(X'.carrier, (ClosedBordism.toBordism (X.sum X')).carrier) := ⟨Sum.inr, continuous_inr⟩
  let r₁ := singularCohomologyB.map ℝ ℝ 1 i₁
  let r₂ := singularCohomologyB.map ℝ ℝ 1 i₂
  refine ExtendedSurfaceBordism.isComponentwise_iff.trans ⟨fun h => ?_, ?_⟩
  · have h₁ (x) (hx : x ∈ L) : ∃ y ∈ L, r₁ y = r₁ x ∧ r₂ y = 0 := by
      have hA : IsClopen (range i₁) := isClopen_range_inl
      refine ⟨_, h _ hA x hx, map_cohomologyPart_of_forall_mem hA i₁ mem_range_self x,
        map_cohomologyPart_of_forall_notMem hA i₂ ?_ x⟩
      rintro y ⟨x, hx⟩
      exact Sum.inl_ne_inr hx
    have h₂ (x) (hx : x ∈ L) : ∃ y ∈ L, r₂ y = r₂ x ∧ r₁ y = 0 := by
      have hA : IsClopen (range i₂) := isClopen_range_inr
      refine ⟨_, h _ hA x hx, map_cohomologyPart_of_forall_mem hA i₂ mem_range_self x,
        map_cohomologyPart_of_forall_notMem hA i₁ ?_ x⟩
      rintro y ⟨x, hx⟩
      exact Sum.inr_ne_inl hx
    have hr (v v') : ∃ a, r₁ a = v ∧ r₂ a = v' :=
      singularCohomologyB.exists_map_inl_eq_and_map_inr_eq ℝ ℝ 1 v v'
    obtain ⟨β₁, hβ₁⟩ := FieldTheoryResults.RTDefect.exists_isCupPairing X
    obtain ⟨β₂, hβ₂⟩ := FieldTheoryResults.RTDefect.exists_isCupPairing X'
    obtain ⟨β, hβ, hL⟩ := (isLagrangian_toBordism_iff _ L).1 hL
    have halt := hβ.isAlt
    obtain rfl := hβ.eq (hβ₁.sum hβ₂)
    have hβ (a b) := singularCohomologyB.sumForm_apply β₁ β₂ a b
    refine ⟨L.map r₁, L.map r₂, ⟨β₁, hβ₁, isLagrangianB_map halt hβ (fun v => hr v 0) hL h₁⟩,
      ⟨β₂, hβ₂, isLagrangianB_map halt (fun a b => (hβ a b).trans (add_comm _ _))
        (fun v => (hr 0 v).imp fun _ h => h.symm) hL h₂⟩,
      le_antisymm (fun x hx => ⟨⟨x, hx, rfl⟩, x, hx, rfl⟩) ?_⟩
    rintro x ⟨⟨u, hu, hux⟩, v, hv, hvx⟩
    obtain ⟨y, hy, hyu, hy0⟩ := h₁ u hu
    obtain ⟨z, hz, hzv, hz0⟩ := h₂ v hv
    have h₀ : r₁ (y + z - x) = 0 := by
      rw [map_sub, map_add, hyu, hz0, add_zero]
      exact sub_eq_zero.2 hux
    have h₀' : r₂ (y + z - x) = 0 := by
      rw [map_sub, map_add, hzv, hy0, zero_add]
      exact sub_eq_zero.2 hvx
    exact sub_eq_zero.1 (singularCohomologyB.eq_zero_of_map_inl_eq_zero_of_map_inr_eq_zero
      ℝ ℝ 1 _ h₀ h₀') ▸ add_mem hy hz
  · rintro ⟨L₁, L₂, -, -, rfl⟩ A hA x ⟨hx₁, hx₂⟩
    exact ⟨map_cohomologyPart_mem hA i₁ hx₁, map_cohomologyPart_mem hA i₂ hx₂⟩

/-- Example.  On two tori the classes with the same first and opposite second periods form a
Lagrangian subspace, although their restrictions to the two tori depend on each other.  This
extended surface is not componentwise. -/
theorem exists_mirrorClasses : ∃ E : ExtendedSurfaceBordism (.empty 1) (.empty 1),
    E.surface = ClosedBordism.toBordism (flatTorus.sum flatTorus) ∧
      HEq E.lagrangian FurtherTheory.mirrorClasses ∧ ¬ E.IsComponentwise :=
  ⟨mirrorTori, rfl, HEq.rfl, not_isComponentwise_mirrorTori⟩

end Published2.ExtendedSurfaceBordismTests
