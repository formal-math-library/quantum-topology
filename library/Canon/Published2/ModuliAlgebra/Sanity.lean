import Canon.Published2.ModuliAlgebra
import Canon.CategoryTheory.Monoidal.Module.InternalEnd.Sanity
import Canon.Published2.MarkedInterval.Sanity
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# Tests of the moduli algebra of a surface

Factorization homology with coefficients in a balanced braided tensor category exists by a theorem
of the source, so most tests are about every pointed module category of a surface.  The moduli
algebras of the surfaces of gluing patterns, for instance with coefficients in the representations
of a quantum group, are computed in `Canon.Lemmas.Links2.Proofs.ModuliAlgebra.GluingPattern`.

* The defining property: an algebra is the moduli algebra exactly when it has an evaluation on the
  distinguished object through which it represents the morphisms to this object, compatible with
  its unit and product (`isModuliAlgebraOf_iff_exists_evaluates`).
* A value and a non-example: for the disc the moduli algebra is the unit algebra, for all
  coefficients (`isModuliAlgebraOf_plane`).
* The moduli algebra exists and is unique up to isomorphism (`exists_isModuliAlgebraOf`,
  `IsModuliAlgebraOf.nonempty_iso`).
* An example without hypotheses, over the zero ring, where the surface of every gluing pattern has
  a moduli algebra (`exists_isModuliAlgebraOf_zeroRing`), and a non-example: an embedded disc that
  is no collar of an interval (`not_isModuliAlgebraOf_negExp`).
-/

namespace Published2.ModuliAlgebra.Sanity

noncomputable section

universe w v u u'

open CategoryTheory MonoidalCategory FactorizationHomology PrTensor
  MonoidalRightAction MonObj

/-! ### The defining property -/

section Evaluation

open InternalEndSanity

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] {M : Type u'} [Category.{v} M]
  [MonoidalRightAction A M] {m : M}

/-- The morphism `ev` makes the algebra `X` the internal endomorphisms of `m`: every morphism
`m ⊙ᵣ a ⟶ m` comes from exactly one `a ⟶ X`, and the unit and the product of `X` evaluate to the
unitor and to two evaluations. -/
def Evaluates (m : M) (X : Mon A) (ev : m ⊙ᵣ X.X ⟶ m) : Prop :=
  (∀ (a : A) (g : m ⊙ᵣ a ⟶ m), ∃! f : a ⟶ X.X, m ⊴ᵣ f ≫ ev = g) ∧
    m ⊴ᵣ η[X.X] ≫ ev = (ρᵣ m).hom ∧ m ⊴ᵣ μ[X.X] ≫ ev = (αᵣ m X.X X.X).hom ≫ ev ⊵ᵣ X.X ≫ ev

theorem evaluates_internalEnd (m : M) [(actionLeft A m).IsLeftAdjoint] :
    Evaluates m (internalEnd m) (internalHomEv (A := A) m m) :=
  ⟨fun _ g => existsUnique_internalHomEv m m g, actionHomRight_one_internalHomEv m,
    actionHomRight_mul_internalHomEv m⟩

theorem Evaluates.of_iso {X Y : Mon A} {ev : m ⊙ᵣ Y.X ⟶ m} (h : Evaluates m Y ev) (e : X ≅ Y) :
    Evaluates m X (m ⊴ᵣ e.hom.hom ≫ ev) := by
  have hi (a : A) (f : a ⟶ X.X) :
      m ⊴ᵣ f ≫ m ⊴ᵣ e.hom.hom ≫ ev = m ⊴ᵣ (f ≫ e.hom.hom) ≫ ev := by
    rw [actionHomRight_comp_assoc]
  refine ⟨fun a g => ?_, ?_, ?_⟩
  · obtain ⟨f, hf, hf'⟩ := h.1 a g
    refine ⟨f ≫ e.inv.hom, ?_, fun f' hf'' => ?_⟩
    · refine (hi a _).trans ?_
      rw [Category.assoc, ← Mon.comp_hom', e.inv_hom_id, Mon.id_hom', Category.comp_id]
      exact hf
    · rw [← hf' _ ((hi a f').symm.trans hf''), Category.assoc, ← Mon.comp_hom', e.hom_inv_id,
        Mon.id_hom', Category.comp_id]
  · rw [hi, IsMonHom.one_hom, h.2.1]
  · rw [hi, IsMonHom.mul_hom, actionHomRight_comp_assoc, h.2.2]
    simp [MonoidalCategory.tensorHom_def, whiskerRight_actionHomLeft, action_exchange_assoc,
      -action_actionHomRight]

theorem Evaluates.nonempty_iso {X Y : Mon A} {ev : m ⊙ᵣ X.X ⟶ m} {ev' : m ⊙ᵣ Y.X ⟶ m}
    (h : Evaluates m X ev) (h' : Evaluates m Y ev') : Nonempty (X ≅ Y) := by
  obtain ⟨f, hf, -⟩ := h'.1 _ ev
  obtain ⟨g, hg, -⟩ := h.1 _ ev'
  have hfg : f ≫ g = 𝟙 _ := (h.1 _ ev).unique (by
    rw [actionHomRight_comp_assoc, hg, hf]) (by simp)
  have hgf : g ≫ f = 𝟙 _ := (h'.1 _ ev').unique (by
    rw [actionHomRight_comp_assoc, hf, hg]) (by simp)
  refine ⟨Mon.mkIso ⟨f, g, hfg, hgf⟩ ((h'.1 _ (ρᵣ m).hom).unique ?_ h'.2.1)
    ((h'.1 _ ((αᵣ m X.X X.X).hom ≫ ev ⊵ᵣ X.X ≫ ev)).unique ?_ ?_)⟩
  · rw [actionHomRight_comp_assoc, hf, h.2.1]
  · rw [actionHomRight_comp_assoc, hf, h.2.2]
  · rw [actionHomRight_comp_assoc, h'.2.2]
    subst hf
    simp [MonoidalCategory.tensorHom_def, whiskerRight_actionHomLeft, action_exchange_assoc,
      -action_actionHomRight]

end Evaluation

variable {k : Type w} [CommRing k] {S : FactorizationHomology.Surface.{w + 1} false}
  {c : FactorizationHomology.Surface.plane.{w + 1} false ⟶ S}
  {A : Pr.{w, w, w + 1} k} [MonoidalCategory A.carrier] [BraidedCategory A.carrier]
  {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier} {M : Pr.{w, w, w + 1} k}
  [MonoidalRightAction A.carrier M.carrier] {O : M.carrier} {X X' : Mon A.carrier}

theorem isLeftAdjoint_actionLeft (h : MarkedInterval.IsPointedModule c A θ M O) :
    (actionLeft A.carrier O).IsLeftAdjoint :=
  let ⟨_, h, _⟩ := h
  h.isLeftAdjoint_actionLeft O

/-- **The internal endomorphisms of the distinguished object.**  For the factorization homology of
a surface with a marked interval, an algebra `X` is the moduli algebra exactly when it has an
evaluation `O ⊙ᵣ X ⟶ O` on the distinguished object through which it represents the morphisms
`O ⊙ᵣ a ⟶ O`, and which turns its unit into the unitor and its product into two evaluations. -/
theorem isModuliAlgebraOf_iff_exists_evaluates (h : MarkedInterval.IsPointedModule c A θ M O) :
    IsModuliAlgebraOf c A θ M O X ↔ ∃ ev, Evaluates O X ev := by
  have := isLeftAdjoint_actionLeft h
  exact ⟨fun ⟨_, _, ⟨e⟩⟩ => ⟨_, (evaluates_internalEnd O).of_iso e⟩,
    fun ⟨_, h'⟩ => ⟨h, this, h'.nonempty_iso (evaluates_internalEnd O)⟩⟩

/-- The moduli algebra is unique up to isomorphism. -/
theorem IsModuliAlgebraOf.nonempty_iso (h : IsModuliAlgebraOf c A θ M O X)
    (h' : IsModuliAlgebraOf c A θ M O X') : Nonempty (X ≅ X') :=
  let ⟨_, _, ⟨e⟩⟩ := h
  let ⟨_, _, ⟨e'⟩⟩ := h'
  ⟨e ≪≫ e'.symm⟩

/-- The factorization homology of a surface with a marked interval has a moduli algebra. -/
theorem exists_isModuliAlgebraOf (h : MarkedInterval.IsPointedModule c A θ M O) :
    ∃ X, IsModuliAlgebraOf c A θ M O X :=
  have := isLeftAdjoint_actionLeft h
  ⟨internalEnd O, h, this, ⟨Iso.refl _⟩⟩

/-! ### The disc -/

/-- Endomorphisms of the unit object commute. -/
theorem end_tensorUnit_comm {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (f g : 𝟙_ C ⟶ 𝟙_ C) : f ≫ g = g ≫ f := by
  have h := whisker_exchange f g
  rw [id_whiskerLeft, whiskerRight_id, ← unitors_equal, ← unitors_inv_equal] at h
  simpa using h.symm

/-- An algebra on an object isomorphic to the unit object is isomorphic to the unit algebra. -/
theorem nonempty_iso_trivial {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : Mon C}
    (e : X.X ≅ 𝟙_ C) : Nonempty (X ≅ Mon.trivial C) := by
  have h : (η[X.X] ≫ e.hom) ≫ (ρ_ (𝟙_ C)).inv ≫ (e.inv ⊗ₘ e.inv) ≫ μ[X.X] ≫ e.hom = 𝟙 _ := by
    rw [Category.assoc, rightUnitor_inv_naturality_assoc, MonoidalCategory.tensorHom_def,
      Category.assoc, hom_inv_whiskerRight_assoc, rightUnitor_inv_naturality_assoc,
      ← whisker_exchange_assoc, MonObj.one_mul_assoc, leftUnitor_naturality_assoc, unitors_equal]
    simp
  have h' := (end_tensorUnit_comm _ _).trans h
  have : IsIso η[X.X] := ⟨e.hom ≫ (ρ_ (𝟙_ C)).inv ≫ (e.inv ⊗ₘ e.inv) ≫ μ[X.X] ≫ e.hom, by
    simpa using h, by
    rw [← cancel_mono e.hom, ← cancel_epi e.inv]
    simpa using h'⟩
  refine ⟨(Mon.mkIso (M := Mon.trivial C) (N := X) (@asIso _ _ _ _ η[X.X] this)
    (Category.id_comp _) ?_).symm⟩
  change (λ_ (𝟙_ C)).hom ≫ η[X.X] = (η[X.X] ⊗ₘ η[X.X]) ≫ μ[X.X]
  rw [MonoidalCategory.tensorHom_def', Category.assoc, MonObj.one_mul, leftUnitor_naturality]

/-- **The disc.**  The moduli algebra of the plane, with the interval at its end, is the unit
algebra, for all coefficients. -/
theorem isModuliAlgebraOf_plane
    (h : MarkedInterval.IsPointedModule
      (𝟙 (FactorizationHomology.Surface.plane.{w + 1} false)) A θ M O) :
    IsModuliAlgebraOf (𝟙 (FactorizationHomology.Surface.plane.{w + 1} false)) A θ M O X ↔
      Nonempty (X ≅ Mon.trivial A.carrier) := by
  obtain ⟨rfl, hO'⟩ := MarkedInterval.Sanity.eq_unit_of_isPointedModule_plane h
  obtain rfl := eq_of_heq hO'
  obtain ⟨φ⟩ := MarkedInterval.Sanity.nonempty_action_iso_tensor h
  have hO := isLeftAdjoint_actionLeft h
  obtain ⟨t, ht⟩ : ∃ t : ∀ a : M.carrier, 𝟙_ M.carrier ⊙ᵣ a ≅ 𝟙_ M.carrier ⊗ a,
      ∀ {a a' : M.carrier} (f : a ⟶ a'),
        𝟙_ M.carrier ⊴ᵣ f ≫ (t a').hom = (t a).hom ≫ 𝟙_ M.carrier ◁ f := by
    refine ⟨fun a => φ.app (𝟙_ M.carrier, a), fun {a a'} f => ?_⟩
    have h' := φ.hom.naturality (X := (𝟙_ M.carrier, a)) (Y := (𝟙_ M.carrier, a')) (𝟙 _, f)
    refine Eq.trans (congrArg (· ≫ _) ?_) (h'.trans (congrArg (_ ≫ ·) ?_))
    · exact ((congrArg (· ≫ _) (id_actionHomLeft _ _)).trans (Category.id_comp _)).symm
    · exact (congrArg (· ≫ _) (id_whiskerRight _ _)).trans (Category.id_comp _)
  let ψ : actionLeft M.carrier (𝟙_ M.carrier) ≅ 𝟭 M.carrier :=
    NatIso.ofComponents (fun a => t a ≪≫ λ_ a) fun {a a'} f => by
      change 𝟙_ M.carrier ⊴ᵣ f ≫ (t a').hom ≫ (λ_ a').hom = ((t a).hom ≫ (λ_ a).hom) ≫ f
      rw [reassoc_of% ht f, leftUnitor_naturality, Category.assoc]
  have e : (internalEnd (A := M.carrier) (𝟙_ M.carrier)).X ≅ 𝟙_ M.carrier :=
    (((Adjunction.ofIsLeftAdjoint (actionLeft M.carrier (𝟙_ M.carrier))).ofNatIsoLeft
      ψ).rightAdjointUniq Adjunction.id).app (𝟙_ M.carrier)
  obtain ⟨e'⟩ := nonempty_iso_trivial e
  exact ⟨fun ⟨_, _, ⟨f⟩⟩ => ⟨f ≪≫ e'⟩, fun ⟨f⟩ => ⟨h, hO, ⟨f ≪≫ e'.symm⟩⟩⟩

/-! ### Examples -/

/-- **Example.**  Over the zero ring, whose modules form the zero category, the surface of every
gluing pattern, with its marked interval, has a moduli algebra. -/
theorem exists_isModuliAlgebraOf_zeroRing (k : Type w) [CommRing k] [Subsingleton k] {n : ℕ}
    (P : _root_.Surface.GluingPattern n) :
    ∃ X : Mon (PrCat.zero.{w} k).carrier,
      IsModuliAlgebraOf (GluingPattern.markedInterval.{w + 1} P).2 (PrCat.zero k) (Iso.refl _)
        (PrCat.zero k) (Functor.empty _) X :=
  exists_isModuliAlgebraOf (MarkedInterval.Sanity.isPointedModule_gluingPattern P)

/-- **Non-example.**  The embedding `(x, y) ↦ (-exp (-x), y)` of the plane onto the half-plane
`x < 0`, beyond which the plane continues, marks no interval, and no algebra is a moduli algebra of
the plane through it. -/
theorem not_isModuliAlgebraOf_negExp (k : Type w) [CommRing k] (A : Pr.{w, w, w + 1} k)
    [MonoidalCategory A.carrier] [BraidedCategory A.carrier] (θ : 𝟭 A.carrier ≅ 𝟭 A.carrier)
    (M : Pr.{w, w, w + 1} k) [MonoidalRightAction A.carrier M.carrier] (O : M.carrier)
    (X : Mon A.carrier) :
    ¬ IsModuliAlgebraOf (FactorizationHomology.Surface.planeProd.{w + 1} IncreasingMap.negExp
        IncreasingMap.id) A θ M O X :=
  fun h => MarkedInterval.Sanity.not_isPointedModule_halfPlane A M θ O h.1

end

end Published2.ModuliAlgebra.Sanity
