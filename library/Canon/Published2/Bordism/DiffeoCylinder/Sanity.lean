/-
Tests for morphisms of the bordism category induced by diffeomorphisms.
-/
import Canon.Bordism.TwoDim
import Canon.Lemmas.Bordism.TwoDim
import Canon.Published2.Bordism.DiffeoCylinder

/-!
# Tests for cobordisms induced by diffeomorphisms

* The identities, the composites and the disjoint unions of morphisms induced by diffeomorphisms
  are induced by diffeomorphisms, and so are the associativity and unit isomorphisms and the
  symmetry.
* A morphism induced by a diffeomorphism is invertible, and its inverse is induced by a
  diffeomorphism too.
* The twist of two circles is induced by a diffeomorphism, and it is not an identity.
* The disc, the reversed disc and the pair of pants are not induced by diffeomorphisms: their ends
  have different numbers of components.
* An endomorphism of the empty manifold is induced by a diffeomorphism only if it is the identity.
  So a closed manifold with a point, such as the 2-sphere, is not.
-/

namespace Published2.Bordism.DiffeoCylinderSanity

open scoped Manifold ContDiff
open BordismB ClosedOrientedManifold CategoryTheory MonoidalCategory

variable {m : ℕ} {M N P M' N' : ClosedOrientedManifold m}

/-- The morphism attached to a diffeomorphism in the library is induced by it. -/
theorem isCylinderOfDiffeo_ofDiffeo (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f) :
    IsCylinderOfDiffeo (show M ⟶ N from BordismB.Hom.ofDiffeo f hf) :=
  ⟨f, hf, rfl⟩

/-- The identities are induced by diffeomorphisms. -/
theorem isCylinderOfDiffeo_id (M : ClosedOrientedManifold m) : IsCylinderOfDiffeo (𝟙 M) :=
  ⟨_, preserves_refl M, BordismB.Hom.ofDiffeo_refl M⟩

/-- A composite of morphisms induced by diffeomorphisms is induced by their composite. -/
theorem isCylinderOfDiffeo_comp {F : M ⟶ N} {G : N ⟶ P} (hF : IsCylinderOfDiffeo F)
    (hG : IsCylinderOfDiffeo G) : IsCylinderOfDiffeo (F ≫ G) := by
  obtain ⟨f, hf, rfl⟩ := hF
  obtain ⟨g, hg, rfl⟩ := hG
  exact ⟨f.trans g, preserves_trans hf hg, (BordismB.Hom.ofDiffeo_comp_ofDiffeo f hf g hg).symm⟩

/-- A disjoint union of morphisms induced by diffeomorphisms is induced by a diffeomorphism. -/
theorem isCylinderOfDiffeo_tensorHom {F : M ⟶ N} {G : M' ⟶ N'} (hF : IsCylinderOfDiffeo F)
    (hG : IsCylinderOfDiffeo G) : IsCylinderOfDiffeo (F ⊗ₘ G) := by
  obtain ⟨f, hf, rfl⟩ := hF
  obtain ⟨g, hg, rfl⟩ := hG
  exact ⟨sumCongr f g, preserves_sumCongr hf hg,
    (BordismB.Hom.ofDiffeo_tensor_ofDiffeo f hf g hg).symm⟩

/-- The structural isomorphisms of the bordism category are induced by diffeomorphisms. -/
theorem isCylinderOfDiffeo_structural (M N P : ClosedOrientedManifold m) :
    IsCylinderOfDiffeo (α_ M N P).hom ∧ IsCylinderOfDiffeo (λ_ M).hom ∧
      IsCylinderOfDiffeo (ρ_ M).hom ∧ IsCylinderOfDiffeo (β_ M N).hom :=
  ⟨⟨_, preserves_sumAssoc M N P, rfl⟩, ⟨_, preserves_emptySum M, rfl⟩,
    ⟨_, preserves_sumEmpty M, rfl⟩, ⟨_, preserves_sumComm M N, rfl⟩⟩

/-- **A cobordism induced by a diffeomorphism is invertible**, and its inverse is induced by a
diffeomorphism. -/
theorem exists_inverse {F : M ⟶ N} (hF : IsCylinderOfDiffeo F) :
    ∃ e : M ≅ N, e.hom = F ∧ IsCylinderOfDiffeo e.inv := by
  obtain ⟨f, hf, rfl⟩ := hF
  exact ⟨isoOfDiffeo f hf, rfl, ⟨_, preserves_symm f hf, rfl⟩⟩

/-- The twist of two circles is induced by a diffeomorphism, and it is not the identity. -/
theorem isCylinderOfDiffeo_braiding_circle :
    IsCylinderOfDiffeo (β_ circle circle).hom ∧ (β_ circle circle).hom ≠ 𝟙 (circle ⊗ circle) :=
  haveI : Nonempty circle.carrier := ⟨(1 : Circle)⟩
  ⟨⟨_, preserves_sumComm circle circle, rfl⟩, braiding_hom_ne_id circle⟩

/-- The ends of a morphism induced by a diffeomorphism are diffeomorphic. -/
theorem nonempty_equiv {F : M ⟶ N} (hF : IsCylinderOfDiffeo F) :
    Nonempty (M.carrier ≃ₜ N.carrier) :=
  hF.elim fun f _ => ⟨f.toHomeomorph⟩

/-- **The disc is not induced by a diffeomorphism**, nor is the reversed disc. -/
theorem not_isCylinderOfDiffeo_disc :
    ¬ IsCylinderOfDiffeo (show ClosedOrientedManifold.empty 1 ⟶ circle from
        BordismB.Hom.mk disc) ∧
      ¬ IsCylinderOfDiffeo (show circle ⟶ ClosedOrientedManifold.empty 1 from
        BordismB.Hom.mk cap) := by
  have hc : Nonempty circle.carrier := ⟨(1 : Circle)⟩
  constructor
  · exact fun h => (nonempty_equiv h).elim fun e => hc.elim fun x => isEmptyElim (e.symm x)
  · exact fun h => (nonempty_equiv h).elim fun e => hc.elim fun x => isEmptyElim (e x)

/-- **The pair of pants is not induced by a diffeomorphism**: the circle is connected, and two
circles are not. -/
theorem not_isCylinderOfDiffeo_pants :
    ¬ IsCylinderOfDiffeo (show circle ⊗ circle ⟶ circle from BordismB.Hom.mk pants) := fun h => by
  obtain ⟨e⟩ := nonempty_equiv h
  have hc := connectedSpace_circle
  let e' : circle.carrier ≃ₜ circle.carrier ⊕ circle.carrier := e.symm
  have : ConnectedSpace (circle.carrier ⊕ circle.carrier) :=
    e'.surjective.connectedSpace e'.continuous
  obtain ⟨x⟩ : Nonempty circle.carrier := ⟨(1 : Circle)⟩
  have hu : Set.range Sum.inl = (Set.univ : Set (circle.carrier ⊕ circle.carrier)) :=
    IsClopen.eq_univ ⟨isClosed_range_inl, isOpen_range_inl⟩ ⟨_, x, rfl⟩
  obtain ⟨y, hy⟩ : Sum.inr x ∈ Set.range Sum.inl := hu ▸ Set.mem_univ _
  exact Sum.inl_ne_inr hy

/-- An endomorphism of the empty manifold is induced by a diffeomorphism only if it is the
identity. -/
theorem isCylinderOfDiffeo_iff_of_empty
    (F : ClosedOrientedManifold.empty m ⟶ ClosedOrientedManifold.empty m) :
    IsCylinderOfDiffeo F ↔ F = 𝟙 _ := by
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact (BordismB.Hom.ofDiffeo_congr hf (preserves_refl _) isEmptyElim).trans
      (BordismB.Hom.ofDiffeo_refl _)
  · rintro rfl
    exact isCylinderOfDiffeo_id _

end Published2.Bordism.DiffeoCylinderSanity
