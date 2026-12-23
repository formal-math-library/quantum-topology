import Canon.TensorCat.GCentre.Construction
import Canon.Lemmas.DefectTQFT.GCentre.CrossingUnique
import Canon.Lemmas.TensorCat.GCentre.Ribbon
import Canon.Lemmas.TensorCat.VecG.NeutralHalfBraiding
import Canon.Lemmas.TensorCat.VecG.Pivotal
import Canon.TensorCat.GCentre.Sanity
import Canon.TensorCat.GCentre.Structure.Sanity
import Canon.TensorCat.GFusion.Sanity
import Canon.TensorCat.VecG.Braided
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Fin

/-!
# Tests for the constructed crossing and braiding of the centre of a graded category

* The constructed structure exists for every non-singular pivotal fusion graded category, so for
  the vector spaces graded by a finite group (`exists_isGCentreConstruction_vecG`).
* Endofunctors at one object and their limit exist for graded vector spaces
  (`nonempty_crossingFunctor_vecG`, `nonempty_crossingLimit_vecG`); the crossing by `g` takes
  degree `h` to degree `g⁻¹hg` (`crossingFunctor_component`,
  `exists_crossingLimit_component_vecG`, `action_component`), so at a transposition neither is
  the identity (`crossingFunctor_not_iso_id`, `isEmpty_crossingLimit_id`).
* The limit of an empty system would be a terminal monoidal endofunctor, which does not exist
  (`isEmpty_crossingLimit`, `isEmpty_crossingLimit_vect`).
* The transitions compose, so the idempotents are idempotent and the maps between the
  endofunctors compose to isomorphisms (`transition_comp`, `transition_idem`,
  `connecting_comp`, `connecting_self`); through the limit the composite of the projection at one
  object and the inclusion at another is the transition (`crossingLimit_transition`), and an
  endofunctor with another such cone is isomorphic to the limit (`crossingLimit_unique`).
* The endofunctors are linear and the maps between them are monoidal natural isomorphisms
  (`crossingFunctor_linear`, `connecting_eq_cone`); in degree `1` the twist is the partial trace of
  the inverse half-braiding (`crossedTwist_degree_one`); the centre of a pure category is pure
  (`centre_pure`), and the constructed structure can be taken `G`-ribbon
  (`exists_isGCentreConstruction_isGRibbon`).
* A fusion graded category is non-singular (`nonsingular_of_isGFusion`); two choices of splittings
  give isomorphic monoidal endofunctors (`crossingFunctor_unique`); a limit is an equivalence, the
  limit at `g` after the one at `h` is the limit at `h * g` and the one at `1` is the identity, up
  to isomorphism (`crossingLimit_isEquivalence`, `crossingLimit_comp`, `crossingLimit_one`), and
  the limit can be taken pivotal (`exists_crossingLimit_pivotal`).
* Two constructed structures are isomorphic, compatibly with braidings, monoidal constraints and
  composition isomorphisms (`exists_iso_of_isGCentreConstruction`), whether or not the category is
  fusion (`exists_iso_of_constructions`).
* A constructed structure has the enhanced braiding of `TensorCat.Grading.IsGCentreStructure`
  (`isGCentreStructure_of_isGCentreConstruction`), which distributes over both tensor products
  (`exists_distributive_braiding`): in degree `1` it braids by the inverse half-braidings
  (`braiding_degree_one`).
* Putting the degrees upside down is not the construction (`exists_not_isGCentreConstruction`),
  nor is braiding by the half-braiding of the first factor
  (`exists_trivialBraiding_ne_halfBraiding`, `exists_not_isGCentreConstruction_reverse`).
-/

noncomputable section

namespace DefectTQFT.GCentreConstructionSanity

open CategoryTheory MonoidalCategory TensorCat
open Functor.OplaxMonoidal
open Functor.LaxMonoidal (ε μ)

universe w w' v u

section General

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] {γ : Grading G C}

/-- The transitions of a fusion graded category compose. -/
theorem transition_comp (hγ : γ.IsGFusion k) {g : G} {U V W : C} (hU : γ.component g U)
    (hV : γ.component g V) (hW : γ.component g W) (hdV : IsIso (PivotalCategoryB.dim V))
    (hdW : IsIso (PivotalCategoryB.dim W)) (A : γ.GCentre) :
    GCentre.transition hV hW hdW A ≫ GCentre.transition hU hV hdV A =
      GCentre.transition hU hW hdW A :=
  GCentre.transition_comp hγ hU hV hW hdV hdW A

/-- The endomorphism that is split is an idempotent. -/
theorem transition_idem (hγ : γ.IsGFusion k) {g : G} {V : C} (hV : γ.component g V)
    (hd : IsIso (PivotalCategoryB.dim V)) (A : γ.GCentre) :
    GCentre.transition hV hV hd A ≫ GCentre.transition hV hV hd A =
      GCentre.transition hV hV hd A :=
  GCentre.transition_comp hγ hV hV hV hd hd A

/-- Any two constructed structures on the centre of a spherical fusion graded category have
isomorphic crossings, compatibly with their braidings, monoidal constraints, unit and
composition. -/
theorem exists_iso_of_isGCentreConstruction [IsSpherical C] (hγ : γ.IsGFusion k)
    {S S' : BraidedGCrossed k G γ.GCentre} (hS : IsGCentreConstruction γ S)
    (hS' : IsGCentreConstruction γ S') :
    ∃ u : ∀ g, S.action.F g ≅ S'.action.F g,
      (∀ g (B : γ.GCentre) (hB : S.grading.component g B) (hB' : S'.grading.component g B)
        (A : γ.GCentre), (S.braiding g B hB A).hom ≫ (u g).hom.app A ▷ B =
          (S'.braiding g B hB' A).hom) ∧
      (∀ g (A B : γ.GCentre), (u g).hom.app (A ⊗ B) ≫ δ (S'.action.F g) A B =
        δ (S.action.F g) A B ≫ ((u g).hom.app A ⊗ₘ (u g).hom.app B)) ∧
      (∀ A : γ.GCentre,
        (u 1).hom.app A ≫ S'.action.unitIso.hom.app A = S.action.unitIso.hom.app A) ∧
      ∀ g h (A : γ.GCentre), (S.action.γ g h).hom.app A ≫ (u (g * h)).hom.app A =
        (u g).hom.app ((S.action.F h).obj A) ≫ (S'.action.F g).map ((u h).hom.app A) ≫
          (S'.action.γ g h).hom.app A := by
  obtain ⟨L⟩ := GCentre.nonempty_crossingData_of_isGCentreConstruction hS
  obtain ⟨L'⟩ := GCentre.nonempty_crossingData_of_isGCentreConstruction hS'
  have hg := hS.2.1
  choose Z hZ hZd using GCentre.exists_isIso_dim hγ
  exact ⟨L.actionIso L' Z hZ hZd,
    fun g B hB hB' A => L.actionIso_braiding L' Z hZ hZd g B hB hB' ((hg g B).1 hB) A,
    fun g A B => L.actionIso_δ L' Z hZ hZd g A B, fun A => L.actionIso_unit L' Z hZ hZd A,
    fun g h A => L.actionIso_γ L' Z hZ hZd g h A⟩

/-- **Uniqueness without finiteness:** two constructed structures on the centre of a graded pivotal
category have isomorphic crossings, compatibly with their braidings, monoidal constraints, unit and
composition. If the centre has no objects of degree `g`, no braiding fixes `φ_g φ_h ≅ φ_{hg}`, and
the compatibility comes from the transformation `ζ` alone. -/
theorem exists_iso_of_constructions {S S' : BraidedGCrossed k G γ.GCentre}
    (hS : IsGCentreConstruction γ S) (hS' : IsGCentreConstruction γ S') :
    ∃ u : ∀ g, S.action.F g ≅ S'.action.F g,
      (∀ g (B : γ.GCentre) (hB : S.grading.component g B) (hB' : S'.grading.component g B)
        (A : γ.GCentre), (S.braiding g B hB A).hom ≫ (u g).hom.app A ▷ B =
          (S'.braiding g B hB' A).hom) ∧
      (∀ g (A B : γ.GCentre), (u g).hom.app (A ⊗ B) ≫ δ (S'.action.F g) A B =
        δ (S.action.F g) A B ≫ ((u g).hom.app A ⊗ₘ (u g).hom.app B)) ∧
      (∀ A : γ.GCentre,
        (u 1).hom.app A ≫ S'.action.unitIso.hom.app A = S.action.unitIso.hom.app A) ∧
      ∀ g h (A : γ.GCentre), (S.action.γ g h).hom.app A ≫ (u (g * h)).hom.app A =
        (u g).hom.app ((S.action.F h).obj A) ≫ (S'.action.F g).map ((u h).hom.app A) ≫
          (S'.action.γ g h).hom.app A := by
  obtain ⟨L⟩ := GCentre.nonempty_crossingData_of_isGCentreConstruction hS
  obtain ⟨L'⟩ := GCentre.nonempty_crossingData_of_isGCentreConstruction hS'
  have hg := hS.2.1
  have hZ := fun g => (hS.1 g).some.2.1
  have hZd := fun g => (hS.1 g).some.2.2
  exact ⟨L.actionIso L' (fun g => (hS.1 g).some.1) hZ hZd,
    fun g B hB hB' A => L.actionIso_braiding L' _ hZ hZd g B hB hB' ((hg g B).1 hB) A,
    fun g A B => L.actionIso_δ L' _ hZ hZd g A B, fun A => L.actionIso_unit L' _ hZ hZd A,
    fun g h A => L.actionIso_γ L' _ hZ hZd g h A⟩

/-- A constructed structure is a canonical one in the sense of the characterisation by an
enhanced braiding. -/
theorem isGCentreStructure_of_isGCentreConstruction [IsSpherical C] (hγ : γ.IsGFusion k)
    {S : BraidedGCrossed k G γ.GCentre} (hS : IsGCentreConstruction γ S) :
    γ.IsGCentreStructure S := by
  have := hγ.isIdempotentComplete
  let cr : ∀ (g : G) (A : γ.GCentre), Grading.Crossing γ g A := fun g A =>
    Grading.Crossing.ofAnchor (hγ.anchor g) A
  obtain ⟨L₀⟩ := GCentre.nonempty_crossingData hγ.anchor cr hγ.unit_end
  obtain ⟨L⟩ := GCentre.nonempty_crossingData_of_isGCentreConstruction hS
  have hg := hS.2.1
  choose Z hZ hZd using GCentre.exists_isIso_dim hγ
  exact L₀.isGCentreStructure_of_isGCentreStructure L Z hZ hZd hg
    (Grading.Crossing.isGCentreStructure hγ.anchor cr)

/-- In a constructed structure the braiding of an object of degree `1` is the inverse of the
half-braiding with it. -/
theorem braiding_degree_one [IsSpherical C] (hγ : γ.IsGFusion k)
    {S : BraidedGCrossed k G γ.GCentre} (hS : IsGCentreConstruction γ S) (B : γ.GCentre)
    (hB : S.grading.component 1 B) (hB' : γ.component 1 B.1) (A : γ.GCentre) :
    (S.trivialBraiding B hB A).hom.f = (A.2.β B.1 hB').inv :=
  GCentreStructureSanity.braiding_degree_one (isGCentreStructure_of_isGCentreConstruction hγ hS)
    B hB hB' A

/-- The enhanced braiding of a constructed structure distributes over the tensor product of the
centre and over that of the category, and is the crossed braiding on objects of the centre. -/
theorem exists_distributive_braiding [IsSpherical C] (hγ : γ.IsGFusion k)
    {S : BraidedGCrossed k G γ.GCentre} (hS : IsGCentreConstruction γ S) :
    ∃ e : ∀ g (V : C), γ.component g V → ∀ A : γ.GCentre,
        V ⊗ A.1 ≅ ((S.action.F g).obj A).1 ⊗ V,
      (∀ g (B : γ.GCentre) (hB : S.grading.component g B) (hB' : γ.component g B.1)
        (A : γ.GCentre), (S.braiding g B hB A).hom.f = (e g B.1 hB' A).hom) ∧
      (∀ g (V : C) (hV : γ.component g V) (A B : γ.GCentre),
        (α_ V A.1 B.1).hom ≫ (e g V hV (A ⊗ B)).hom ≫ (δ (S.action.F g) A B).f ▷ V ≫
            (α_ ((S.action.F g).obj A).1 ((S.action.F g).obj B).1 V).hom =
          (e g V hV A).hom ▷ B.1 ≫ (α_ ((S.action.F g).obj A).1 V B.1).hom ≫
            ((S.action.F g).obj A).1 ◁ (e g V hV B).hom) ∧
      ∀ g h (V W : C) (hV : γ.component g V) (hW : γ.component h W) (A : γ.GCentre),
        (α_ V W A.1).inv ≫ (e (g * h) (V ⊗ W) (γ.tensor_mem hV hW) A).hom ≫
            ((S.action.γ g h).inv.app A).f ▷ (V ⊗ W) ≫
              (α_ ((S.action.F g).obj ((S.action.F h).obj A)).1 V W).inv =
          V ◁ (e h W hW A).hom ≫ (α_ V ((S.action.F h).obj A).1 W).inv ≫
            (e g V hV ((S.action.F h).obj A)).hom ▷ W := by
  obtain ⟨-, e, -, -, h3, -, h5, h6⟩ := isGCentreStructure_of_isGCentreConstruction hγ hS
  exact ⟨e, h3, h5, h6⟩

omit [Linear k C] [MonoidalLinear k C] in
/-- The endofunctor at an object of degree `g` takes degree `h` to degree `g⁻¹hg`. -/
theorem crossingFunctor_component {g h : G} {V : GCentre.DimensionedObject γ g}
    (Φ : GCentre.CrossingFunctor γ V) (A : γ.GCentre) (hA : γ.component h A.1) :
    γ.component (g⁻¹ * h * g) (Φ.functor.obj A).1 := by
  rw [mul_assoc]
  exact γ.of_retract (Φ.incl A) (Φ.proj A) (Φ.incl_proj A)
    (γ.tensor_mem (γ.of_exactPairing_right V.1 (V.1ᘁ : C) V.2.1) (γ.tensor_mem hA V.2.1))

omit [Linear k C] [MonoidalLinear k C] in
/-- The map from the endofunctor at an object to itself is the identity. -/
theorem connecting_self {g : G} {V : GCentre.DimensionedObject γ g}
    (Φ : GCentre.CrossingFunctor γ V) (A : γ.GCentre) : Φ.connecting Φ A = 𝟙 _ := by
  simp only [GCentre.CrossingFunctor.connecting, ← Φ.proj_incl, Category.assoc, Φ.incl_proj,
    Category.comp_id]

/-- The maps between the endofunctors at the objects of one degree compose, so with
`connecting_self` they are isomorphisms. -/
theorem connecting_comp (hγ : γ.IsGFusion k) {g : G} {U V W : GCentre.DimensionedObject γ g}
    (ΦU : GCentre.CrossingFunctor γ U) (ΦV : GCentre.CrossingFunctor γ V)
    (ΦW : GCentre.CrossingFunctor γ W) (A : γ.GCentre) :
    ΦV.connecting ΦW A ≫ ΦU.connecting ΦV A = ΦU.connecting ΦW A := by
  simp only [GCentre.CrossingFunctor.connecting, Category.assoc]
  rw [reassoc_of% ΦV.proj_incl,
    reassoc_of% GCentre.transition_comp hγ U.2.1 V.2.1 V.2.1 V.2.2 V.2.2,
    reassoc_of% GCentre.transition_comp hγ U.2.1 V.2.1 W.2.1 V.2.2 W.2.2]

/-- The projection at one object, carried through the limit and followed by the inclusion at
another, is the transition. -/
theorem crossingLimit_transition (hγ : γ.IsGFusion k) {g : G} {φ : γ.GCentre ⥤ γ.GCentre}
    [φ.Monoidal] (L : GCentre.CrossingLimit γ g φ) (U V : GCentre.DimensionedObject γ g)
    (A : γ.GCentre) :
    (L.system V).proj A ≫ ((L.cone V).inv.app A).f ≫ ((L.cone U).hom.app A).f ≫
        (L.system U).incl A = GCentre.transition U.2.1 V.2.1 V.2.2 A := by
  have h : ((L.cone V).inv.app A).f ≫ ((L.cone V).hom.app A).f = 𝟙 _ :=
    congrArg (fun m => m.f) ((L.cone V).inv_hom_id_app A)
  rw [← L.cone_connecting U V A, Category.assoc, reassoc_of% h]
  simp only [GCentre.CrossingFunctor.connecting, Category.assoc]
  rw [reassoc_of% (L.system V).proj_incl, (L.system U).proj_incl,
    GCentre.transition_comp hγ U.2.1 U.2.1 V.2.1 U.2.2 V.2.2,
    GCentre.transition_comp hγ U.2.1 V.2.1 V.2.1 V.2.2 V.2.2]

omit [Linear k C] [MonoidalLinear k C] in
/-- An endofunctor with a cone of monoidal isomorphisms over the system is monoidally isomorphic
to the limit, compatibly with the cones. -/
theorem crossingLimit_unique {g : G} (hg : Nonempty (GCentre.DimensionedObject γ g))
    {φ ψ : γ.GCentre ⥤ γ.GCentre} [φ.Monoidal] [ψ.Monoidal] (L : GCentre.CrossingLimit γ g φ)
    (c : ∀ V, ψ ≅ (L.system V).functor)
    (hc : ∀ V, letI := (L.system V).monoidal; NatTrans.IsMonoidal (c V).hom)
    (hδ : ∀ U V A, ((c V).hom.app A).f ≫ (L.system U).connecting (L.system V) A =
      ((c U).hom.app A).f) :
    ∃ u : ψ ⟶ φ, IsIso u ∧ NatTrans.IsMonoidal u ∧ ∀ V, u ≫ (L.cone V).hom = (c V).hom := by
  obtain ⟨u, ⟨hu, hu'⟩, -⟩ := L.isLimit ψ (fun V => (c V).hom) hc hδ
  obtain ⟨V⟩ := hg
  refine ⟨u, ?_, hu, hu'⟩
  rw [show u = (c V).hom ≫ (L.cone V).inv by simp [← hu' V]]
  infer_instance

/-- The constant endofunctor at the unit is monoidal. -/
@[instance_reducible] private def constUnit (D : Type*) [Category* D] [MonoidalCategory D] :
    ((Functor.const D).obj (𝟙_ D)).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => λ_ _
      μIso_hom_natural_left := fun _ _ => by simp
      μIso_hom_natural_right := fun _ _ => by simp
      associativity := fun _ _ _ => by simp [unitors_equal]
      left_unitality := fun _ => by simp
      right_unitality := fun _ => by simp [unitors_equal] }

omit [Linear k C] [MonoidalLinear k C] in
/-- If no object of degree `g` has an invertible left dimension, the system at `g` is empty and its
limit would be a terminal monoidal endofunctor: there is none, unless the unit is zero. -/
theorem isEmpty_crossingLimit {g : G} (hg : IsEmpty (GCentre.DimensionedObject γ g))
    (h : ¬ Limits.IsZero (𝟙_ C)) (φ : γ.GCentre ⥤ γ.GCentre) [φ.Monoidal] :
    IsEmpty (GCentre.CrossingLimit γ g φ) := by
  refine ⟨fun L => h ?_⟩
  have key : ∀ (ψ : γ.GCentre ⥤ γ.GCentre) [ψ.Monoidal], ∃ u : ψ ⟶ φ, NatTrans.IsMonoidal u :=
    fun ψ _ => by
      obtain ⟨u, ⟨hu, -⟩, -⟩ := L.isLimit ψ (fun V => hg.elim V) (fun V => hg.elim V)
        (fun V => hg.elim V)
      exact ⟨u, hu⟩
  obtain ⟨u, hu⟩ := key (𝟭 _)
  let _ := constUnit γ.GCentre
  obtain ⟨v, hv⟩ := key ((Functor.const _).obj (𝟙_ _))
  have hu' : u.app (𝟙_ _) = Functor.LaxMonoidal.ε φ :=
    (Category.id_comp _).symm.trans hu.unit
  have hv' : v.app (𝟙_ _) = Functor.LaxMonoidal.ε φ :=
    (Category.id_comp _).symm.trans hv.unit
  have h0 : Functor.LaxMonoidal.ε φ = 0 := by
    have nu := u.naturality (0 : 𝟙_ γ.GCentre ⟶ 𝟙_ γ.GCentre)
    have nv := v.naturality (0 : 𝟙_ γ.GCentre ⟶ 𝟙_ γ.GCentre)
    rw [hu'] at nu
    rw [hv'] at nv
    exact (Category.id_comp _).symm.trans (nv.trans (nu.symm.trans Limits.zero_comp))
  have hi := congrArg RelativeCenter.Hom.f (Functor.Monoidal.εIso φ).hom_inv_id
  exact (Limits.IsZero.iff_id_eq_zero _).2 (hi.symm.trans
    (congrArg RelativeCenter.Hom.f ((congrArg (· ≫ _) h0).trans Limits.zero_comp)))

/-- In a constructed structure the crossing by `g` conjugates the degree. -/
theorem action_component [IsSpherical C] (hγ : γ.IsGFusion k)
    {S : BraidedGCrossed k G γ.GCentre} (hS : IsGCentreConstruction γ S) (g h : G) (A : γ.GCentre)
    (hA : γ.component h A.1) :
    γ.component (g⁻¹ * h * g) ((S.action.F g⁻¹).obj A).1 := by
  simpa using GCentreStructureSanity.component_action
    (isGCentreStructure_of_isGCentreConstruction hγ hS)
    g⁻¹ h A hA

/-- The endofunctor at an object is linear. -/
theorem crossingFunctor_linear {g : G} {V : GCentre.DimensionedObject γ g}
    (Φ : GCentre.CrossingFunctor γ V) (A B : γ.GCentre) (f f' : A ⟶ B) (r : k) :
    Φ.functor.map (f + f') = Φ.functor.map f + Φ.functor.map f' ∧
      Φ.functor.map (r • f) = r • Φ.functor.map f := by
  refine ⟨Grading.GCentre.hom_ext ?_, Grading.GCentre.hom_ext ?_⟩
  · change (Φ.functor.map (f + f')).f = (Φ.functor.map f).f + (Φ.functor.map f').f
    rw [Φ.map_eq, Φ.map_eq, Φ.map_eq, show (f + f').f = f.f + f'.f from rfl]
    simp [MonoidalPreadditive.add_whiskerRight, MonoidalPreadditive.whiskerLeft_add]
  · change (Φ.functor.map (r • f)).f = r • (Φ.functor.map f).f
    rw [Φ.map_eq, Φ.map_eq, show (r • f).f = r • f.f from rfl]
    simp [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul]

omit [Linear k C] [MonoidalLinear k C] in
/-- With a limit the maps of the system are the underlying morphisms of monoidal natural
isomorphisms of endofunctors of the centre. -/
theorem connecting_eq_cone {g : G} {φ : γ.GCentre ⥤ γ.GCentre} [φ.Monoidal]
    (L : GCentre.CrossingLimit γ g φ) (U V : GCentre.DimensionedObject γ g) (A : γ.GCentre) :
    (L.system U).connecting (L.system V) A =
      (((L.cone V).symm ≪≫ L.cone U).hom.app A).f := by
  have h : ((L.cone V).inv.app A).f ≫ ((L.cone V).hom.app A).f = 𝟙 _ :=
    congrArg RelativeCenter.Hom.f ((L.cone V).inv_hom_id_app A)
  change _ = ((L.cone V).inv.app A).f ≫ ((L.cone U).hom.app A).f
  rw [← L.cone_connecting U V A, reassoc_of% h]

/-- A spherical fusion graded category is non-singular: it is pure, its idempotents split and every
degree has an object of invertible left dimension. -/
theorem nonsingular_of_isGFusion [IsSpherical C] (hγ : γ.IsGFusion k) :
    (∀ (f : 𝟙_ C ⟶ 𝟙_ C) (X : C),
        f ▷ X ≫ (λ_ X).hom ≫ (ρ_ X).inv = (λ_ X).hom ≫ (ρ_ X).inv ≫ X ◁ f) ∧
      IsIdempotentComplete C ∧ ∀ g, Nonempty (GCentre.DimensionedObject γ g) := by
  refine ⟨fun f X => ?_, hγ.isIdempotentComplete, GCentre.nonempty_dimensionedObject hγ⟩
  obtain ⟨c, hc⟩ := hγ.unit_end.2 f
  obtain rfl : c • 𝟙 (𝟙_ C) = f := (Algebra.algebraMap_eq_smul_one c).symm.trans hc
  simp

omit [Linear k C] [MonoidalLinear k C] in
/-- For two choices of splittings at one object the monoidal endofunctors are isomorphic, by
monoidal isomorphisms that carry one projection to the other. -/
theorem crossingFunctor_unique {g : G} {V : GCentre.DimensionedObject γ g}
    (Φ Ψ : GCentre.CrossingFunctor γ V) :
    ∃ u : Φ.functor ≅ Ψ.functor,
      (letI := Φ.monoidal; letI := Ψ.monoidal; NatTrans.IsMonoidal u.hom) ∧
        ∀ A, Φ.proj A ≫ (u.hom.app A).f = Ψ.proj A := by
  have hi : ∀ (P Q : GCentre.CrossingFunctor γ V) (A : γ.GCentre),
      (P.incl A ≫ Q.proj A) ≫ Q.incl A = P.incl A := fun P Q A => by
    rw [Category.assoc, Q.proj_incl, ← P.proj_incl, reassoc_of% P.incl_proj]
  have hp : ∀ (P Q : GCentre.CrossingFunctor γ V) (A : γ.GCentre),
      P.proj A ≫ P.incl A ≫ Q.proj A = Q.proj A := fun P Q A => by
    rw [reassoc_of% P.proj_incl, ← Q.proj_incl, Category.assoc, Q.incl_proj, Category.comp_id]
  have hc : ∀ {X Y Z W T : C} (r : X ⟶ Y) (s : Y ⟶ Z) {p : Z ⟶ W} {t : W ⟶ T} {q : Z ⟶ T},
      p ≫ t = q → (r ≫ s ≫ p) ≫ t = r ≫ s ≫ q := by
    rintro _ _ _ _ _ r s p t _ rfl
    simp only [Category.assoc]
  let f : ∀ (P Q : GCentre.CrossingFunctor γ V) (A : γ.GCentre),
      P.functor.obj A ⟶ Q.functor.obj A := fun P Q A => ⟨P.incl A ≫ Q.proj A, fun X hX => by
    rw [Q.halfBraiding_eq A X hX, P.halfBraiding_eq A X hX, ← comp_whiskerRight_assoc, hi]
    simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hp]⟩
  have hf : ∀ (P Q : GCentre.CrossingFunctor γ V) (A : γ.GCentre), f P Q A ≫ f Q P A = 𝟙 _ :=
    fun P Q A => Grading.GCentre.hom_ext (by
      show (P.incl A ≫ Q.proj A) ≫ Q.incl A ≫ P.proj A = 𝟙 _
      rw [Category.assoc, hp, P.incl_proj])
  refine ⟨NatIso.ofComponents (fun A => ⟨f Φ Ψ A, f Ψ Φ A, hf Φ Ψ A, hf Ψ Φ A⟩)
    (fun {A B} m => Grading.GCentre.hom_ext ?_), ?_, fun A => hp Φ Ψ A⟩
  · show (Φ.functor.map m).f ≫ Φ.incl B ≫ Ψ.proj B = (Φ.incl A ≫ Ψ.proj A) ≫ (Ψ.functor.map m).f
    rw [Φ.map_eq, Ψ.map_eq]
    exact (hc _ _ (hp Φ Ψ B)).trans (by rw [← hi Φ Ψ A, Category.assoc, hi])
  · let := Φ.monoidal
    let := Ψ.monoidal
    refine ⟨Grading.GCentre.hom_ext ?_, fun A B => Grading.GCentre.hom_ext ?_⟩
    · show (ε Φ.functor).f ≫ Φ.incl _ ≫ Ψ.proj _ = (ε Ψ.functor).f
      rw [Φ.ε_eq, Ψ.ε_eq]
      exact hc _ _ (hp Φ Ψ _)
    · show (μ Φ.functor A B).f ≫ Φ.incl (A ⊗ B) ≫ Ψ.proj (A ⊗ B) =
        ((Φ.incl A ≫ Ψ.proj A) ⊗ₘ (Φ.incl B ≫ Ψ.proj B)) ≫ (μ Ψ.functor A B).f
      rw [Φ.μ_eq, Ψ.μ_eq]
      refine (hc _ _ (hp Φ Ψ (A ⊗ B))).trans ?_
      have h := tensorHom_comp_tensorHom (Φ.incl A ≫ Ψ.proj A) (Φ.incl B ≫ Ψ.proj B)
        (Ψ.incl A) (Ψ.incl B)
      rw [hi, hi] at h
      exact (congrArg (· ≫ _) h.symm).trans (Category.assoc _ _ _)

/-- A limit at `g` is isomorphic to the crossing by `g` of a constructed structure. -/
theorem crossingLimit_iso_action {S : BraidedGCrossed k G γ.GCentre}
    (hS : IsGCentreConstruction γ S) {g : G} {φ : γ.GCentre ⥤ γ.GCentre} [φ.Monoidal]
    (L : GCentre.CrossingLimit γ g φ) : Nonempty (φ ≅ S.action.F g⁻¹) := by
  obtain ⟨V⟩ := hS.1 g
  obtain ⟨L₀, -⟩ := hS.2.2
  obtain ⟨u, -⟩ := crossingFunctor_unique (L.system V) ((L₀ g).system V)
  exact ⟨L.cone V ≪≫ u ≪≫ ((L₀ g).cone V).symm⟩

/-- For a spherical fusion graded category every limit is an equivalence. -/
theorem crossingLimit_isEquivalence [IsSpherical C] (hγ : γ.IsGFusion k) {g : G}
    {φ : γ.GCentre ⥤ γ.GCentre} [φ.Monoidal] (L : GCentre.CrossingLimit γ g φ) :
    φ.IsEquivalence := by
  obtain ⟨S, hS⟩ :=
    GCentre.exists_isGCentreConstruction hγ (GCentre.nonempty_dimensionedObject hγ)
  obtain ⟨u⟩ := crossingLimit_iso_action hS L
  exact Functor.isEquivalence_of_iso u.symm

/-- The limit at `g` after the limit at `h` is isomorphic to the limit at `h * g`. -/
theorem crossingLimit_comp [IsSpherical C] (hγ : γ.IsGFusion k) {g h : G}
    {φ ψ χ : γ.GCentre ⥤ γ.GCentre} [φ.Monoidal] [ψ.Monoidal] [χ.Monoidal]
    (Lg : GCentre.CrossingLimit γ g φ) (Lh : GCentre.CrossingLimit γ h ψ)
    (Lhg : GCentre.CrossingLimit γ (h * g) χ) : Nonempty (ψ ⋙ φ ≅ χ) := by
  obtain ⟨S, hS⟩ :=
    GCentre.exists_isGCentreConstruction hγ (GCentre.nonempty_dimensionedObject hγ)
  obtain ⟨a⟩ := crossingLimit_iso_action hS Lg
  obtain ⟨b⟩ := crossingLimit_iso_action hS Lh
  obtain ⟨c⟩ := crossingLimit_iso_action hS Lhg
  exact ⟨Functor.isoWhiskerRight b φ ≪≫ Functor.isoWhiskerLeft (S.action.F h⁻¹) a ≪≫
    S.action.γ g⁻¹ h⁻¹ ≪≫ eqToIso (congrArg S.action.F (mul_inv_rev h g).symm) ≪≫ c.symm⟩

/-- The limit at `1` is isomorphic to the identity. -/
theorem crossingLimit_one [IsSpherical C] (hγ : γ.IsGFusion k) {φ : γ.GCentre ⥤ γ.GCentre}
    [φ.Monoidal] (L : GCentre.CrossingLimit γ 1 φ) : Nonempty (φ ≅ 𝟭 _) := by
  obtain ⟨S, hS⟩ :=
    GCentre.exists_isGCentreConstruction hγ (GCentre.nonempty_dimensionedObject hγ)
  obtain ⟨a⟩ := crossingLimit_iso_action hS L
  exact ⟨a ≪≫ eqToIso (congrArg S.action.F inv_one) ≪≫ S.action.unitIso⟩

/-- For a spherical fusion graded category the limit at every degree can be taken pivotal, for the
pivotal structure lifted from the category. -/
theorem exists_crossingLimit_pivotal [IsSpherical C] (hγ : γ.IsGFusion k) (g : G) :
    letI := Grading.GCentre.rightRigid γ
    letI := Grading.GCentre.pivotal γ
    ∃ (φ : γ.GCentre ⥤ γ.GCentre) (_ : φ.Monoidal),
      Nonempty (GCentre.CrossingLimit γ g φ) ∧ IsPivotalFunctor φ := by
  have := hγ.isIdempotentComplete
  let cr : ∀ (g : G) (A : γ.GCentre), Grading.Crossing γ g A := fun g A =>
    Grading.Crossing.ofAnchor (hγ.anchor g) A
  obtain ⟨L₀⟩ := GCentre.nonempty_crossingData hγ.anchor cr hγ.unit_end
  exact ⟨_, _, ⟨L₀.crossingLimit g (GCentre.nonempty_dimensionedObject hγ g)⟩,
    Grading.Crossing.isPivotalFunctor hγ.anchor cr g⁻¹ (hγ.anchor g⁻¹).V (hγ.anchor g⁻¹).mem
      (hγ.anchor g⁻¹).d (hγ.anchor g⁻¹).d_ne_zero (hγ.anchor g⁻¹).loop⟩

omit [Linear k C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [MonoidalPreadditive C] in
/-- The centre of a pure graded category is pure. -/
theorem centre_pure
    (hpure : ∀ (f : 𝟙_ C ⟶ 𝟙_ C) (X : C),
      f ▷ X ≫ (λ_ X).hom ≫ (ρ_ X).inv = (λ_ X).hom ≫ (ρ_ X).inv ≫ X ◁ f)
    (f : 𝟙_ γ.GCentre ⟶ 𝟙_ γ.GCentre) (A : γ.GCentre) :
    f ▷ A ≫ (λ_ A).hom ≫ (ρ_ A).inv = (λ_ A).hom ≫ (ρ_ A).inv ≫ A ◁ f :=
  Grading.GCentre.hom_ext (hpure f.f A.1)

/-- For a spherical fusion graded category with a neutral component of non-zero dimension the
constructed structure can be taken `G`-ribbon: its crossing is by pivotal functors and its twist
is self-dual. -/
theorem exists_isGCentreConstruction_isGRibbon [IsAlgClosed k] [IsSpherical C]
    (hγ : γ.IsGFusion k)
    (hdim : ∀ (n : ℕ) (I : Fin n → C), γ.IsRepresentativeSimples k 1 I →
      ∑ i, (PivotalCategoryB.dim (I i) ≫ PivotalCategoryB.dim (I i)) ≠ 0) :
    letI := Grading.GCentre.rightRigid γ
    letI := Grading.GCentre.pivotal γ
    ∃ S : BraidedGCrossed k G γ.GCentre, IsGCentreConstruction γ S ∧ S.IsGRibbon := by
  have := hγ.isIdempotentComplete
  let cr : ∀ (g : G) (A : γ.GCentre), Grading.Crossing γ g A := fun g A =>
    Grading.Crossing.ofAnchor (hγ.anchor g) A
  exact ⟨Grading.Crossing.structure' hγ.anchor cr,
    GCentre.isGCentreConstruction hγ.anchor cr hγ.unit_end
      (GCentre.nonempty_dimensionedObject hγ), hγ.centre_isGRibbon hdim cr⟩

/-- In degree `1` the twist of a constructed structure is the partial trace of the inverse
half-braiding of an object with itself, as the twist of the Drinfeld centre. -/
theorem crossedTwist_degree_one [IsSpherical C] (hγ : γ.IsGFusion k)
    {S : BraidedGCrossed k G γ.GCentre} (hS : IsGCentreConstruction γ S) (A : γ.GCentre)
    (hA : S.grading.component 1 A) (hA' : γ.component 1 A.1) :
    letI := Grading.GCentre.rightRigid γ
    letI := Grading.GCentre.pivotal γ
    (S.crossedTwist 1 A hA ≫ S.action.unitIso.hom.app A).f =
      (ρ_ A.1).inv ≫ A.1 ◁ η_ A.1 (A.1ᘁ : C) ≫ (α_ A.1 A.1 (A.1ᘁ : C)).inv ≫
        (A.2.β A.1 hA').inv ▷ (A.1ᘁ : C) ≫ (α_ A.1 A.1 (A.1ᘁ : C)).hom ≫
          A.1 ◁ GCentre.rev A.1 ≫ (ρ_ A.1).hom := by
  let _ := Grading.GCentre.rightRigid γ
  let _ := Grading.GCentre.pivotal γ
  have e : S.crossedTwist 1 A hA ≫ S.action.unitIso.hom.app A =
      (ρ_ A).inv ≫ A ◁ η_ A (Aᘁ : γ.GCentre) ≫ (α_ A A (Aᘁ : γ.GCentre)).inv ≫
        (S.trivialBraiding A hA A).hom ▷ (Aᘁ : γ.GCentre) ≫
          (α_ A A (Aᘁ : γ.GCentre)).hom ≫
            A ◁ ((PivotalCategoryB.pivotalIso A).hom ▷ (Aᘁ : γ.GCentre) ≫
              ε_ (Aᘁ : γ.GCentre) ((Aᘁ : γ.GCentre)ᘁ : γ.GCentre)) ≫ (ρ_ A).hom := by
    simp only [BraidedGCrossed.crossedTwist, BraidedGCrossed.trivialBraiding_hom,
      comp_whiskerRight, Category.assoc, ← rightUnitor_naturality, whisker_exchange_assoc,
      MonoidalCategory.whiskerLeft_comp, Functor.id_obj]
    erw [associator_naturality_left_assoc]
  refine (congrArg RelativeCenter.Hom.f e).trans ?_
  rw [← braiding_degree_one hγ hS A hA hA' A]
  rfl

omit [Linear k C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C] in
/-- When all objects have degree `1`, the braiding of the centre by the half-braiding of the
first factor, as in the Drinfeld centre. -/
@[instance_reducible] private def halfBraidingBraided (hall : ∀ X : C, γ.component 1 X) :
    BraidedCategory γ.GCentre where
  braiding A B :=
    RelativeCenter.isoMk (A := A ⊗ B) (B := B ⊗ A) (A.2.β B.1 (hall _)) fun V hV => by
      have h1 := A.2.monoidal B.1 V (hall _) hV (hall _)
      have h2 := A.2.monoidal V B.1 hV (hall _) (hall _)
      have h3 := A.2.naturality (hall _) (hall _) (B.2.β V hV).hom
      rw [h1, h2] at h3
      show (A.2.β B.1 (hall _)).hom ▷ V ≫ ((α_ B.1 A.1 V).hom ≫ B.1 ◁ (A.2.β V hV).hom ≫
          (α_ B.1 V A.1).inv ≫ (B.2.β V hV).hom ▷ A.1 ≫ (α_ V B.1 A.1).hom) =
        ((α_ A.1 B.1 V).hom ≫ A.1 ◁ (B.2.β V hV).hom ≫ (α_ A.1 V B.1).inv ≫
          (A.2.β V hV).hom ▷ B.1 ≫ (α_ V A.1 B.1).hom) ≫ V ◁ (A.2.β B.1 (hall _)).hom
      rw [← cancel_epi (α_ A.1 B.1 V).inv, ← cancel_mono (α_ V B.1 A.1).inv]
      simpa using h3.symm
  braiding_naturality_right A {B B'} f :=
    RelativeCenter.Hom.ext (A.2.naturality (hall _) (hall _) f.f)
  braiding_naturality_left f B := RelativeCenter.Hom.ext (f.comm B.1 (hall _))
  hexagon_forward A B B' := RelativeCenter.Hom.ext (by
    show (α_ A.1 B.1 B'.1).hom ≫ (A.2.β (B.1 ⊗ B'.1) (hall _)).hom ≫ (α_ B.1 B'.1 A.1).hom =
      (A.2.β B.1 (hall _)).hom ▷ B'.1 ≫ (α_ B.1 A.1 B'.1).hom ≫
        B.1 ◁ (A.2.β B'.1 (hall _)).hom
    rw [A.2.monoidal B.1 B'.1 (hall _) (hall _) (hall _)]
    simp)
  hexagon_reverse A B E := RelativeCenter.Hom.ext (by
    show (α_ A.1 B.1 E.1).inv ≫ ((α_ A.1 B.1 E.1).hom ≫ A.1 ◁ (B.2.β E.1 (hall _)).hom ≫
      (α_ A.1 E.1 B.1).inv ≫ (A.2.β E.1 (hall _)).hom ▷ B.1 ≫ (α_ E.1 A.1 B.1).hom) ≫
        (α_ E.1 A.1 B.1).inv =
      A.1 ◁ (B.2.β E.1 (hall _)).hom ≫ (α_ A.1 E.1 B.1).inv ≫
        (A.2.β E.1 (hall _)).hom ▷ B.1
    simp)

end General

section VecG

private theorem nonempty_dimensionedObject_vecG {G : Type} [Group G] [Finite G] (g : G) :
    Nonempty (GCentre.DimensionedObject (VecG.gradingOfHom (k := ℂ)
      (ω := (1 : groupCohomology.mulCocycles₃ G ℂˣ)) (MonoidHom.id G)) g) :=
  ⟨⟨VecG.single ℂ 1 g, VecG.fibre_single (MonoidHom.id G) g, by
    rw [VecG.dim_single]; infer_instance⟩⟩

/-- The graded vector spaces of a finite group have the constructed structure on their centre. -/
theorem exists_isGCentreConstruction_vecG {G : Type} [Group G] [Finite G] :
    ∃ S : BraidedGCrossed ℂ G (VecG.gradingOfHom (k := ℂ)
        (ω := (1 : groupCohomology.mulCocycles₃ G ℂˣ)) (MonoidHom.id G)).GCentre,
      IsGCentreConstruction (VecG.gradingOfHom (k := ℂ)
        (ω := (1 : groupCohomology.mulCocycles₃ G ℂˣ)) (MonoidHom.id G)) S :=
  GCentre.exists_isGCentreConstruction (GFusionSanity.isGFusion_gradingOfHom_id (k := ℂ)
    (ω := (1 : groupCohomology.mulCocycles₃ G ℂˣ))) nonempty_dimensionedObject_vecG

/-- For graded vector spaces of a finite group every crossing is a limit of endofunctors at the
objects of its degree, planes included. -/
theorem nonempty_crossingLimit_vecG {G : Type} [Group G] [Finite G] (g : G) :
    ∃ (φ : (VecG.gradingOfHom (k := ℂ) (ω := (1 : groupCohomology.mulCocycles₃ G ℂˣ))
        (MonoidHom.id G)).GCentre ⥤ (VecG.gradingOfHom (k := ℂ)
        (ω := (1 : groupCohomology.mulCocycles₃ G ℂˣ)) (MonoidHom.id G)).GCentre)
      (_ : φ.Monoidal), Nonempty (GCentre.CrossingLimit (VecG.gradingOfHom (k := ℂ)
        (ω := (1 : groupCohomology.mulCocycles₃ G ℂˣ)) (MonoidHom.id G)) g φ) := by
  obtain ⟨S, -, -, L, -⟩ := exists_isGCentreConstruction_vecG (G := G)
  exact ⟨_, _, ⟨L g⟩⟩

/-- For graded vector spaces of a finite group there is an endofunctor at every object of
invertible dimension. -/
theorem nonempty_crossingFunctor_vecG {G : Type} [Group G] [Finite G] {g : G}
    (V : GCentre.DimensionedObject (VecG.gradingOfHom (k := ℂ)
      (ω := (1 : groupCohomology.mulCocycles₃ G ℂˣ)) (MonoidHom.id G)) g) :
    Nonempty (GCentre.CrossingFunctor (VecG.gradingOfHom (k := ℂ)
      (ω := (1 : groupCohomology.mulCocycles₃ G ℂˣ)) (MonoidHom.id G)) V) := by
  obtain ⟨_, _, ⟨L⟩⟩ := nonempty_crossingLimit_vecG g
  exact ⟨L.system V⟩

/-- For graded vector spaces of a finite group the limit at `g` takes degree `h` to degree
`g⁻¹hg`. -/
theorem exists_crossingLimit_component_vecG {G : Type} [Group G] [Finite G] (g : G) :
    ∃ (φ : (VecG.gradingOfHom (k := ℂ) (ω := (1 : groupCohomology.mulCocycles₃ G ℂˣ))
        (MonoidHom.id G)).GCentre ⥤ (VecG.gradingOfHom (k := ℂ)
        (ω := (1 : groupCohomology.mulCocycles₃ G ℂˣ)) (MonoidHom.id G)).GCentre)
      (_ : φ.Monoidal), Nonempty (GCentre.CrossingLimit (VecG.gradingOfHom (k := ℂ)
        (ω := (1 : groupCohomology.mulCocycles₃ G ℂˣ)) (MonoidHom.id G)) g φ) ∧
      ∀ (h : G) A, (VecG.gradingOfHom (k := ℂ) (ω := (1 : groupCohomology.mulCocycles₃ G ℂˣ))
          (MonoidHom.id G)).component h A.1 →
        (VecG.gradingOfHom (k := ℂ) (ω := (1 : groupCohomology.mulCocycles₃ G ℂˣ))
          (MonoidHom.id G)).component (g⁻¹ * h * g) (φ.obj A).1 := by
  obtain ⟨φ, _, ⟨L⟩⟩ := nonempty_crossingLimit_vecG g
  obtain ⟨V⟩ := nonempty_dimensionedObject_vecG g
  refine ⟨φ, _, ⟨L⟩, fun h A hA => ?_⟩
  exact (Grading.isClosedUnderIsomorphisms_component _ _).of_iso
    ((Grading.GCentre.forget _).mapIso ((L.cone V).app A)).symm
    (crossingFunctor_component (L.system V) A hA)

/-- At the line of a transposition the endofunctor is not the identity: it moves the line of
another transposition. -/
theorem crossingFunctor_not_iso_id
    (V : GCentre.DimensionedObject (VecG.gradingOfHom (k := ℂ)
      (ω := (1 : groupCohomology.mulCocycles₃ (Equiv.Perm (Fin 3)) ℂˣ)) (MonoidHom.id _))
      (Equiv.swap 0 1))
    (Φ : GCentre.CrossingFunctor (VecG.gradingOfHom (k := ℂ)
      (ω := (1 : groupCohomology.mulCocycles₃ (Equiv.Perm (Fin 3)) ℂˣ)) (MonoidHom.id _)) V) :
    IsEmpty (Φ.functor ≅ 𝟭 _) := by
  refine ⟨fun e => ?_⟩
  let y : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let A : (VecG.gradingOfHom (k := ℂ)
      (ω := (1 : groupCohomology.mulCocycles₃ (Equiv.Perm (Fin 3)) ℂˣ))
      (MonoidHom.id _)).GCentre :=
    ⟨VecG.single ℂ 1 y, VecG.neutralHalfBraiding (fun _ h i => h i) _⟩
  have hA := VecG.fibre_single (k := ℂ)
    (ω := (1 : groupCohomology.mulCocycles₃ (Equiv.Perm (Fin 3)) ℂˣ)) (MonoidHom.id _) y
  let i := (Grading.GCentre.forget _).mapIso (e.app A)
  have h := crossingFunctor_component Φ A hA
  have hne : y ≠ (Equiv.swap 0 1)⁻¹ * y * Equiv.swap 0 1 := by decide
  have h0 := (VecG.gradingOfHom (k := ℂ)
    (ω := (1 : groupCohomology.mulCocycles₃ (Equiv.Perm (Fin 3)) ℂˣ))
    (MonoidHom.id _)).eq_zero_of_ne hne hA h i.inv
  exact VecG.not_isZero_single y ((Limits.IsZero.iff_id_eq_zero _).2
    (i.inv_hom_id.symm.trans (by rw [h0]; exact Limits.zero_comp)))

/-- The identity is no limit at a transposition. -/
theorem isEmpty_crossingLimit_id :
    IsEmpty (GCentre.CrossingLimit (VecG.gradingOfHom (k := ℂ)
      (ω := (1 : groupCohomology.mulCocycles₃ (Equiv.Perm (Fin 3)) ℂˣ)) (MonoidHom.id _))
      (Equiv.swap 0 1) (𝟭 _)) := by
  refine ⟨fun L => ?_⟩
  obtain ⟨V⟩ := nonempty_dimensionedObject_vecG (Equiv.swap (0 : Fin 3) 1)
  exact (crossingFunctor_not_iso_id V (L.system V)).false (L.cone V).symm

/-- Vector spaces have no limit in the second degree of a group with two elements, where only zero
lives. -/
theorem isEmpty_crossingLimit_vect
    (φ : (VecG.gradingOfHom (k := ℂ) (ω := (1 : groupCohomology.mulCocycles₃ Unit ℂˣ))
        (1 : Unit →* Multiplicative (ZMod 2))).GCentre ⥤
      (VecG.gradingOfHom (k := ℂ) (ω := (1 : groupCohomology.mulCocycles₃ Unit ℂˣ))
        (1 : Unit →* Multiplicative (ZMod 2))).GCentre) [φ.Monoidal] :
    IsEmpty (GCentre.CrossingLimit (VecG.gradingOfHom (k := ℂ)
      (ω := (1 : groupCohomology.mulCocycles₃ Unit ℂˣ)) (1 : Unit →* Multiplicative (ZMod 2)))
      (Multiplicative.ofAdd 1) φ) := by
  have h1 : ¬ Limits.IsZero (𝟙_ (VecG ℂ (1 : groupCohomology.mulCocycles₃ Unit ℂˣ))) := fun hz => by
    obtain ⟨i⟩ := VecG.nonempty_unit_iso_single (k := ℂ)
      (ω := (1 : groupCohomology.mulCocycles₃ Unit ℂˣ))
    exact VecG.not_isZero_single (1 : Unit) (hz.of_iso i.symm)
  refine isEmpty_crossingLimit ⟨fun ⟨V, hV, hd⟩ => h1 ?_⟩ h1 φ
  have : IsEmpty V.ι := ⟨fun i =>
    absurd (show (1 : Multiplicative (ZMod 2)) = Multiplicative.ofAdd 1 from hV i) (by decide)⟩
  have h0 : PivotalCategoryB.dim V = 0 := by rw [VecG.dim_eq, Fintype.card_eq_zero]; simp
  obtain ⟨f, hf, -⟩ := hd.out
  exact (Limits.IsZero.iff_id_eq_zero _).2 (hf.symm.trans (by rw [h0, Limits.zero_comp]))

/-- Without a group, the endomorphisms that are split are idempotents at every object of
invertible dimension of finite dimensional vector spaces, a plane included. -/
theorem transition_idem_vect
    {V : VecG ℂ (1 : groupCohomology.mulCocycles₃ Unit ℂˣ)}
    (hV : (VecG.gradingOfHom (k := ℂ) (ω := (1 : groupCohomology.mulCocycles₃ Unit ℂˣ))
      (MonoidHom.id Unit)).component 1 V)
    (hd : IsIso (PivotalCategoryB.dim V))
    (A : (VecG.gradingOfHom (k := ℂ) (ω := (1 : groupCohomology.mulCocycles₃ Unit ℂˣ))
      (MonoidHom.id Unit)).GCentre) :
    GCentre.transition hV hV hd A ≫ GCentre.transition hV hV hd A =
      GCentre.transition hV hV hd A :=
  transition_idem (GFusionSanity.isGFusion_gradingOfHom_id (k := ℂ)
    (ω := (1 : groupCohomology.mulCocycles₃ Unit ℂˣ))) hV hd A

/-- A structure that inverts the degrees is not the constructed one. -/
theorem exists_not_isGCentreConstruction :
    ∃ S : BraidedGCrossed ℂ (Multiplicative (ZMod 3)) (VecG.gradingOfHom (k := ℂ)
        (ω := (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 3)) ℂˣ))
        (MonoidHom.id _)).GCentre,
      ¬ IsGCentreConstruction (VecG.gradingOfHom (k := ℂ)
        (ω := (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 3)) ℂˣ))
        (MonoidHom.id _)) S := by
  obtain ⟨S, hS⟩ := GCentreStructureSanity.exists_not_isGCentreStructure
  exact ⟨S, fun h => hS (isGCentreStructure_of_isGCentreConstruction
    (GFusionSanity.isGFusion_gradingOfHom_id (k := ℂ)
      (ω := (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 3)) ℂˣ))) h)⟩

/-- The sign bicharacter of the group with two elements. -/
private def sign : Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → ℂˣ := fun a b =>
  if a = 1 ∨ b = 1 then 1 else -1

private theorem isAbelianMulCocycle_sign :
    groupCohomology.IsAbelianMulCocycle₃
      (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ).1 sign := by
  refine ⟨(1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ).2, fun a b c => ?_,
    fun a b c => ?_⟩ <;>
  · have h : ∀ x : Multiplicative (ZMod 2), x = 1 ∨ x = Multiplicative.ofAdd 1 := by decide
    have h1 : (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2)) ≠ 1 := by decide
    have h2 : (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2)) * Multiplicative.ofAdd 1 = 1 := by
      decide
    rcases h a with rfl | rfl <;> rcases h b with rfl | rfl <;> rcases h c with rfl | rfl <;>
      simp [sign, h1, h2]

private theorem isAbelianMulCocycle_one :
    groupCohomology.IsAbelianMulCocycle₃
      (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ).1 (fun _ _ => 1) :=
  ⟨(1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ).2,
    fun _ _ _ => by simp, fun _ _ _ => by simp⟩

/-- The object of the centre of `Vec` of the group with two elements, in one degree, that a
braiding gives to the line of the generator. -/
private def lineOfScalars (c : Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → ℂˣ)
    (h : groupCohomology.IsAbelianMulCocycle₃
      (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ).1 c) :
    (VecG.gradingOfHom (k := ℂ) (ω := (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2))
      ℂˣ)) (1 : Multiplicative (ZMod 2) →* Unit)).GCentre :=
  ⟨VecG.single ℂ 1 (Multiplicative.ofAdd 1),
    { β := fun V _ => VecG.braidingIso c _ V
      monoidal := fun V V' _ _ _ => by
        have hex := VecG.braidingIso_hexagon_forward h
          (VecG.single ℂ 1 (Multiplicative.ofAdd 1)) V V'
        rw [← cancel_epi (α_ _ V V').hom, ← cancel_mono (α_ V V' _).hom]
        simp only [Category.assoc, hex]
        simp
      naturality := fun {V V'} _ _ f => by
        simpa using VecG.braidingIso_naturality c
          (𝟙 (VecG.single ℂ 1 (Multiplicative.ofAdd 1))) f }⟩

/-- In degree `1` a constructed braiding is not the half-braiding of the first factor. -/
theorem exists_trivialBraiding_ne_halfBraiding
    {S : BraidedGCrossed ℂ Unit (VecG.gradingOfHom (k := ℂ)
      (ω := (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ))
      (1 : Multiplicative (ZMod 2) →* Unit)).GCentre}
    (hS : IsGCentreConstruction (VecG.gradingOfHom (k := ℂ)
      (ω := (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ))
      (1 : Multiplicative (ZMod 2) →* Unit)) S) :
    ∃ (A B : (VecG.gradingOfHom (k := ℂ)
        (ω := (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ))
        (1 : Multiplicative (ZMod 2) →* Unit)).GCentre) (hB : S.grading.component 1 B)
      (hA : (VecG.gradingOfHom (k := ℂ)
        (ω := (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ))
        (1 : Multiplicative (ZMod 2) →* Unit)).component 1 A.1),
      (S.trivialBraiding B hB A).hom.f ≠ (B.2.β A.1 hA).hom := by
  let A := lineOfScalars (fun _ _ => 1) isAbelianMulCocycle_one
  let B := lineOfScalars sign isAbelianMulCocycle_sign
  have hall : ∀ X, (VecG.gradingOfHom (k := ℂ)
      (ω := (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ))
      (1 : Multiplicative (ZMod 2) →* Unit)).component 1 X := fun X i => Subsingleton.elim _ _
  refine ⟨A, B, (hS.2.1 1 B).2 (hall _), hall _, fun e => ?_⟩
  have h := braiding_degree_one (GFusionSanity.isGFusion_gradingOfHom (k := ℂ)
    (ω := (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ))
    (1 : Multiplicative (ZMod 2) →* Unit) fun _ => ⟨1, Subsingleton.elim _ _⟩) hS B
      ((hS.2.1 1 B).2 (hall _)) (hall _) A
  have h' : (A.2.β B.1 (hall _)).hom ≫ (B.2.β A.1 (hall _)).hom = 𝟙 _ := by
    rw [← e, h]; exact Iso.hom_inv_id _
  have m := congrArg (fun f => VecG.mat f (PUnit.unit, PUnit.unit) (PUnit.unit, PUnit.unit)) h'
  change VecG.mat ((VecG.braidingIso _ _ _).hom ≫ (VecG.braidingIso _ _ _).hom) _ _ = _ at m
  rw [VecG.braidingIso_hom, VecG.braidingIso_hom, VecG.mono_comp_mono] at m
  erw [VecG.mat_mono_apply, VecG.mat_id] at m
  have h1 : (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2)) ≠ 1 := by decide
  simp [sign, h1, B, lineOfScalars, VecG.single] at m
  erw [Matrix.one_apply_eq, if_pos rfl] at m
  norm_num at m

/-- The centre of `Vec` of the group with two elements in one degree, braided by the
half-braiding of the first factor instead of the inverse of the second one, is not constructed. -/
theorem exists_not_isGCentreConstruction_reverse :
    ∃ S : BraidedGCrossed ℂ Unit (VecG.gradingOfHom (k := ℂ)
      (ω := (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ))
      (1 : Multiplicative (ZMod 2) →* Unit)).GCentre,
      ¬ IsGCentreConstruction (VecG.gradingOfHom (k := ℂ)
        (ω := (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ))
        (1 : Multiplicative (ZMod 2) →* Unit)) S := by
  let γ := VecG.gradingOfHom (k := ℂ)
    (ω := (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ))
    (1 : Multiplicative (ZMod 2) →* Unit)
  have hall : ∀ X, γ.component 1 X := fun X i => Subsingleton.elim _ _
  have := (GFusionSanity.isGFusion_gradingOfHom (k := ℂ)
    (ω := (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ))
    (1 : Multiplicative (ZMod 2) →* Unit) fun _ => ⟨1, Subsingleton.elim _ _⟩).isIdempotentComplete
  let _ : BraidedCategory γ.GCentre := halfBraidingBraided hall
  let S := BraidedGCrossed.ofBraided ℂ (Grading.GCentre.grading γ)
    (fun g h A hA => by rwa [Subsingleton.elim (g * h * g⁻¹) h])
  refine ⟨S, fun hS => ?_⟩
  obtain ⟨A, B, hB, hA, h⟩ := exists_trivialBraiding_ne_halfBraiding (S := S) hS
  refine h ?_
  have hu : S.action.unitIso.hom.app A = 𝟙 A := by
    have := GroupAction.map_unitIso_hom_app S.action A
    simpa [S, BraidedGCrossed.ofBraided, GroupAction.trivial, GroupAction.congrIso_hom_app]
      using this
  change (B.2.β A.1 _).hom ≫ (S.action.unitIso.hom.app A).f ▷ B.1 = _
  rw [hu]
  exact (congrArg (_ ≫ ·) (id_whiskerRight _ _)).trans (Category.comp_id _)

end VecG

end DefectTQFT.GCentreConstructionSanity

end
