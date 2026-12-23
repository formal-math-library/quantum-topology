import Canon.Topology.Sheaves.LocalSystem
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.CategoryTheory.Filtered.Connected
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.Sites.CoverLifting
import Mathlib.Geometry.RingedSpace.Stalks
import Mathlib.RepresentationTheory.Maschke
import Mathlib.Topology.Sheaves.Sheafify
import Mathlib.Topology.Sheaves.Skyscraper
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Covering.AddCircle
import Mathlib.RingTheory.SimpleModule.Rank
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Sheaves.Functors

universe u

open CategoryTheory Limits TopologicalSpace Opposite AlgebraicTopology

noncomputable section

namespace TopCat

variable {X : TopCat.{u}} {k : Type u} [Field k]

/-- On the empty space every sheaf is locally constant: the condition is pointwise, with no
nonemptiness requirement. Catches a definition demanding a nonempty cover or a chosen point. It
does not separate local from global constancy (on the empty space every sheaf is constant); that
is `Sheaf.isLocallyConstant_skyscraper_and_not_isConstant`. Catalogue: rt-def-local-system-2. -/
theorem Sheaf.isLocallyConstant_of_isEmpty [IsEmpty X] (F : X.Sheaf (ModuleCat.{u} k)) :
    F.IsLocallyConstant :=
  fun x => isEmptyElim x

/-- On the empty space every sheaf of `k`-vector spaces underlies a local system (no stalk
condition to check). Catches a carrier recording extra data (a rank, a base point) that cannot be
supplied on the empty space. Catalogue: rt-def-local-system-2. -/
theorem LocalSystem.nonempty_of_isEmpty [IsEmpty X] (F : X.Sheaf (ModuleCat.{u} k)) :
    ∃ L : LocalSystem k X, L.sheaf = F :=
  ⟨⟨⟨F, fun x => isEmptyElim x⟩, fun x => isEmptyElim x⟩, rfl⟩

/-- On any space (nonempty included) the zero sheaf underlies a local system: it is constant on
`⊤` (the constant sheaf of the zero module) and its stalks are zero. Catches a locally-constant
condition no sheaf on a nonempty space can meet. Catalogue: rt-def-local-system-2. -/
theorem LocalSystem.nonempty_of_isZero (F : X.Sheaf (ModuleCat.{u} k)) (hF : IsZero F) :
    ∃ L : LocalSystem k X, L.sheaf = F := by
  let _ : Preadditive (X.Presheaf (ModuleCat.{u} k)) :=
    inferInstanceAs (Preadditive ((Opens X)ᵒᵖ ⥤ ModuleCat.{u} k))
  have hP : IsZero F.presheaf := (sheafToPresheaf _ _).map_isZero hF
  refine ⟨⟨⟨F, fun x => ⟨⊤, _root_.trivial, ?_⟩⟩, fun x => ?_⟩, rfl⟩
  · have h1 : IsZero (Opens.sheafRestrict ⊤ |>.obj F) :=
      IsZero.of_full_of_faithful_of_isZero (sheafToPresheaf _ _) _
        (Functor.isZero _ fun V => (Functor.isZero_iff _).mp hP _)
    have h2 : IsZero ((constantSheaf (Opens.grothendieckTopology (⊤ : Opens X))
        (ModuleCat.{u} k)).obj (ModuleCat.of k PUnit)) :=
      (presheafToSheaf _ _).map_isZero
        (Functor.isZero _ fun _ => ModuleCat.isZero_of_subsingleton (ModuleCat.of k PUnit))
    exact Sheaf.isConstant_of_iso _ (h1.iso h2)
  · have : IsZero (F.presheaf.stalk x) :=
      (Presheaf.stalkFunctor (ModuleCat.{u} k) x).map_isZero hP
    have : Subsingleton (F.presheaf.stalk x) := ModuleCat.subsingleton_of_isZero this
    infer_instance

/-- A skyscraper sheaf whose value `A` is infinite-dimensional is not a local system: its stalk
at the support point is `A`. Catches a definition that drops the finiteness of stalks (an
arbitrary locally constant sheaf). Catalogue: rt-def-local-system-2. -/
theorem LocalSystem.not_exists_skyscraper (p₀ : X) [∀ U : Opens X, Decidable (p₀ ∈ U)]
    (A : ModuleCat.{u} k) (hA : ¬ FiniteDimensional k A) :
    ¬ ∃ L : LocalSystem k X, L.sheaf = skyscraperSheaf p₀ A := by
  rintro ⟨⟨⟨_, _⟩, hfin⟩, rfl⟩
  have := hfin p₀
  let e : (skyscraperSheaf p₀ A).presheaf.stalk p₀ ≃ₗ[k] A :=
    (skyscraperPresheafStalkOfSpecializes p₀ A specializes_rfl).toLinearEquiv
  exact hA (Module.Finite.equiv e)

attribute [local instance] IsFiltered.isConnected in
/-- The stalk of the constant sheaf with value `V` is `V`: the stalk of a sheafification is the
stalk of the presheaf (`stalkFunctor_map_unit_toSheafify_isIso`), and a constant diagram over the
connected category of neighbourhoods has colimit `V`. Catalogue: rt-def-local-system-2. -/
private def constantSheafStalkIso (Y : TopCat.{u}) (V : ModuleCat.{u} k) (y : Y) :
    Presheaf.stalk (X := Y)
      ((constantSheaf (Opens.grothendieckTopology Y) (ModuleCat.{u} k)).obj V).obj y ≅ V := by
  let P : Y.Presheaf (ModuleCat.{u} k) := (Functor.const _).obj V
  have := Presheaf.stalkFunctor_map_unit_toSheafify_isIso y (ModuleCat.{u} k) P
  exact (asIso ((Presheaf.stalkFunctor (ModuleCat.{u} k) y).map
    (toSheafify (Opens.grothendieckTopology Y) P))).symm ≪≫
      colimit.isoColimitCocone ⟨constCocone _ V, isColimitConstCocone _ V⟩

/-- The stalk of `F|_U` at a point of `U` is the stalk of `F` there (Mathlib's
`PresheafedSpace.restrictStalkIso`). Catalogue: rt-def-local-system-2. -/
private def sheafRestrictStalkIso (F : X.Sheaf (ModuleCat.{u} k)) (U : Opens X) (y : U) :
    Presheaf.stalk (X := TopCat.of U) (U.sheafRestrict.obj F).obj y ≅ F.presheaf.stalk y.1 :=
  AlgebraicGeometry.PresheafedSpace.restrictStalkIso
    (C := ModuleCat.{u} k) ⟨X, F.presheaf⟩ (f := TopCat.ofHom ⟨_, continuous_subtype_val⟩)
    U.isOpenEmbedding y

/-- The restriction of a constant sheaf to an open `U` is constant: restriction along the open
embedding commutes with sheafification (`pushforwardContinuousSheafificationCompatibility`).
Catalogue: rt-def-local-system-2. -/
private theorem isConstant_sheafRestrict_constantSheaf (U : Opens X) (V : ModuleCat.{u} k) :
    (U.sheafRestrict.obj ((constantSheaf (Opens.grothendieckTopology X)
      (ModuleCat.{u} k)).obj V)).IsConstant (Opens.grothendieckTopology U) := by
  have H : Topology.IsOpenEmbedding
      (TopCat.Hom.hom (TopCat.ofHom (X := TopCat.of U) ⟨_, continuous_subtype_val⟩)) :=
    U.isOpenEmbedding
  have := H.functor_isContinuous
  have : H.isOpenMap.functor.IsCocontinuous (Opens.grothendieckTopology U)
      (Opens.grothendieckTopology X) := by
    rw [H.isOpenMap.adjunction.isCocontinuous_iff_coverPreserving]
    exact coverPreserving_opens_map (X := TopCat.of U) (Y := X)
      (TopCat.ofHom ⟨_, continuous_subtype_val⟩)
  exact Sheaf.isConstant_of_iso _
    ((H.isOpenMap.functor.pushforwardContinuousSheafificationCompatibility (ModuleCat.{u} k)
      (Opens.grothendieckTopology U) (Opens.grothendieckTopology X)).app
        ((Functor.const _).obj V)).symm

/-- The constant sheaf with a finite-dimensional value `V` is a local system: it is
constant on `⊤`, and its stalks are `V`. Catches a locally-constant or finiteness condition that
the constant sheaf itself fails. Catalogue: rt-def-local-system-2. -/
theorem LocalSystem.exists_constantSheaf (V : ModuleCat.{u} k) [FiniteDimensional k V] :
    ∃ L : LocalSystem k X,
      L.sheaf = (constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k)).obj V :=
  ⟨⟨⟨_, fun _ => ⟨⊤, _root_.trivial, isConstant_sheafRestrict_constantSheaf ⊤ V⟩⟩,
    fun x => Module.Finite.equiv (constantSheafStalkIso X V x).toLinearEquiv.symm⟩, rfl⟩

/-- (Exclusion) On a T1 space, a skyscraper sheaf with nonzero value at a non-open point `p₀` is
not locally constant. Every neighbourhood `U` of `p₀` contains a point `q ≠ p₀`, where the stalk
is zero, and a constant sheaf on `U` has the same stalk `V` at `p₀` and at `q`. Catches a
locally-constant predicate that excludes nothing (for example `True`).
Catalogue: rt-def-local-system-2. -/
theorem Sheaf.not_isLocallyConstant_skyscraper [T1Space X] (p₀ : X)
    [∀ U : Opens X, Decidable (p₀ ∈ U)] (hp : ¬ IsOpen {p₀})
    (A : ModuleCat.{u} k) [Nontrivial A] : ¬ (skyscraperSheaf p₀ A).IsLocallyConstant := by
  intro h
  obtain ⟨U, hU, hc⟩ := h p₀
  obtain ⟨V, ⟨i⟩⟩ := hc.mem_essImage
  obtain ⟨q, hqU, hq⟩ : ∃ q ∈ U, q ≠ p₀ := by
    by_contra! H
    have : (U : Set X) = {p₀} :=
      Set.eq_of_subset_of_subset (fun y hy => H y hy) (Set.singleton_subset_iff.mpr hU)
    exact hp (this ▸ U.2)
  let e : ∀ y : U, V ≅ (skyscraperSheaf p₀ A).presheaf.stalk y.1 := fun y =>
    (constantSheafStalkIso (TopCat.of U) V y).symm ≪≫
      (Presheaf.stalkFunctor (ModuleCat.{u} k) (X := TopCat.of U) y).mapIso
        ((sheafToPresheaf (Opens.grothendieckTopology U) (ModuleCat.{u} k)).mapIso i) ≪≫
          sheafRestrictStalkIso _ U y
  have hz : IsZero ((skyscraperSheaf p₀ A).presheaf.stalk q) :=
    (skyscraperPresheafStalkOfNotSpecializesIsTerminal p₀ A
      (by rwa [specializes_iff_eq, eq_comm])).isZero
  have : IsZero A := (hz.of_iso ((e ⟨p₀, hU⟩).symm ≪≫ e ⟨q, hqU⟩)).of_iso
    (skyscraperPresheafStalkOfSpecializes p₀ A specializes_rfl).symm
  exact not_subsingleton A (ModuleCat.subsingleton_of_isZero this)

/-- Transport `IsIso` along an equation of morphisms of `k`-modules (stated up to
definitional unfolding of the objects). Catalogue: rt-def-local-system-2. -/
private theorem isIso_of_eq {A B : ModuleCat.{u} k} {f g : A ⟶ B} (e : f = g) (h : IsIso g) :
    IsIso f := e ▸ h

attribute [local instance] IsFiltered.isConnected in
/-- A sheaf all of whose germs at `⊤` are isomorphisms is constant, with value its global
sections (the map from the constant sheaf, lifted through sheafification, is an isomorphism on
stalks). Catalogue: rt-def-local-system-2. -/
private theorem isConstant_of_isIso_germ_top {Y : TopCat.{u}} (G : Y.Sheaf (ModuleCat.{u} k))
    (h : ∀ (y : Y) (hy : y ∈ (⊤ : Opens Y)), IsIso (G.presheaf.germ ⊤ y hy)) :
    G.IsConstant (Opens.grothendieckTopology Y) := by
  let V := G.presheaf.obj (op ⊤)
  let P : Y.Presheaf (ModuleCat.{u} k) := (Functor.const _).obj V
  let η : P ⟶ G.presheaf :=
    { app := fun W => G.presheaf.map (homOfLE le_top : W.unop ⟶ ⊤).op
      naturality := fun W W' f => by
        simp only [P, Functor.const_obj_map, ← Functor.map_comp]
        rfl }
  let φ : (constantSheaf (Opens.grothendieckTopology Y) (ModuleCat.{u} k)).obj V ⟶ G :=
    ObjectProperty.homMk (sheafifyLift _ η G.property)
  have key : ∀ y : Y, IsIso ((Presheaf.stalkFunctor (ModuleCat.{u} k) y).map φ.hom) := by
    intro y
    have hy : y ∈ (⊤ : Opens Y) := _root_.trivial
    have h1 := Presheaf.stalkFunctor_map_unit_toSheafify_isIso y (ModuleCat.{u} k) P
    have hc : IsIso (P.germ ⊤ y hy) := by
      let c : P.stalk y ≅ V :=
        colimit.isoColimitCocone (F := (Functor.const (OpenNhds y)ᵒᵖ).obj V)
          ⟨constCocone _ V, isColimitConstCocone _ V⟩
      have e : P.germ ⊤ y hy = c.inv :=
        (Iso.comp_hom_eq_id c).mp (colimit.isoColimitCocone_ι_hom
          (F := (Functor.const (OpenNhds y)ᵒᵖ).obj V) ⟨constCocone _ V, isColimitConstCocone _ V⟩
          (op (⟨⊤, hy⟩ : OpenNhds y)))
      rw [e]
      exact c.isIso_inv
    have h2 : IsIso ((Presheaf.stalkFunctor (ModuleCat.{u} k) y).map η) := by
      have e : P.germ ⊤ y hy ≫ (Presheaf.stalkFunctor (ModuleCat.{u} k) y).map η =
          G.presheaf.germ ⊤ y hy := by
        rw [Presheaf.stalkFunctor_map_germ]
        simp only [η, homOfLE_refl, op_id]
        rw [CategoryTheory.Functor.map_id]
        exact Category.id_comp _
      have : IsIso (P.germ ⊤ y hy ≫ (Presheaf.stalkFunctor (ModuleCat.{u} k) y).map η) :=
        e ▸ h y hy
      exact IsIso.of_isIso_comp_left (P.germ ⊤ y hy) _
    have e : (Presheaf.stalkFunctor (ModuleCat.{u} k) y).map
        (toSheafify (Opens.grothendieckTopology Y) P) ≫
          (Presheaf.stalkFunctor (ModuleCat.{u} k) y).map φ.hom =
        (Presheaf.stalkFunctor (ModuleCat.{u} k) y).map η :=
      ((Presheaf.stalkFunctor (ModuleCat.{u} k) y).map_comp _ _).symm.trans
        (congrArg _ (toSheafify_sheafifyLift _ η G.property))
    rw [← e] at h2
    exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ h1 h2
  have : IsIso φ := Presheaf.isIso_of_stalkFunctor_map_iso φ
  exact Sheaf.isConstant_of_iso _ (asIso φ).symm

/-- If every germ of `F` over an open `U` at a point of `U` is an isomorphism, then `F|_U`
is constant (its germs at `⊤` are those of `F` over `U`, `PresheafedSpace.restrictStalkIso`).
Catalogue: rt-def-local-system-2. -/
private theorem isConstant_sheafRestrict_of_isIso_germ (F : X.Sheaf (ModuleCat.{u} k))
    (U : Opens X) (h : ∀ (y : X) (hy : y ∈ U), IsIso (F.presheaf.germ U y hy)) :
    (U.sheafRestrict.obj F).IsConstant (Opens.grothendieckTopology U) := by
  have H : Topology.IsOpenEmbedding
      (TopCat.Hom.hom (TopCat.ofHom (X := TopCat.of U) ⟨_, continuous_subtype_val⟩)) :=
    U.isOpenEmbedding
  have h' : ∀ (W : Opens X) (hW : W = U) (y : X) (hy : y ∈ W), IsIso (F.presheaf.germ W y hy) := by
    rintro W rfl y hy
    exact h y hy
  refine isConstant_of_isIso_germ_top (Y := TopCat.of U) (U.sheafRestrict.obj F) fun y hy => ?_
  have e := AlgebraicGeometry.PresheafedSpace.restrictStalkIso_hom_eq_germ
    (C := ModuleCat.{u} k) ⟨X, F.presheaf⟩ H ⊤ y hy
  have : IsIso ((AlgebraicGeometry.PresheafedSpace.restrict ⟨X, F.presheaf⟩ H).presheaf.germ
      ⊤ y hy ≫ (AlgebraicGeometry.PresheafedSpace.restrictStalkIso ⟨X, F.presheaf⟩ H y).hom) := by
    refine isIso_of_eq e (h' _ ?_ _ _)
    ext z
    simp
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ (Iso.isIso_hom _) this

/-- (Instance) On a discrete space the skyscraper sheaf with value `A` at `p₀` is locally constant
(on each open point every germ is an isomorphism), and when `A ≠ 0` and there is a second point
`q` it is not constant: a constant sheaf has the same stalk at `p₀` and at `q`, while here the
stalks are `A` and `0`. For example the skyscraper `k` at one point of a discrete two-point space.
Catches a locally-constant predicate that demands a global constant presentation (`U = ⊤`).
Catalogue: rt-def-local-system-2. -/
theorem Sheaf.isLocallyConstant_skyscraper_and_not_isConstant [DiscreteTopology X] (p₀ q : X)
    (hq : q ≠ p₀) [∀ U : Opens X, Decidable (p₀ ∈ U)] (A : ModuleCat.{u} k) [Nontrivial A] :
    (skyscraperSheaf p₀ A).IsLocallyConstant ∧
      ¬ (skyscraperSheaf p₀ A).IsConstant (Opens.grothendieckTopology X) := by
  refine ⟨fun x => ⟨⟨{x}, isOpen_discrete _⟩, rfl, ?_⟩, ?_⟩
  · refine isConstant_sheafRestrict_of_isIso_germ _ _ fun y hy => ?_
    have hyx : y = x := hy
    subst hyx
    by_cases hp : p₀ = y
    · subst hp
      have e := germ_skyscraperPresheafStalkOfSpecializes_hom p₀ A specializes_rfl
        ⟨{p₀}, isOpen_discrete _⟩ hy
      have : IsIso ((skyscraperPresheaf p₀ A).germ ⟨{p₀}, isOpen_discrete _⟩ p₀ hy ≫
          (skyscraperPresheafStalkOfSpecializes p₀ A specializes_rfl).hom) := by
        exact isIso_of_eq e (Iso.isIso_hom (eqToIso (if_pos hy)))
      exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ (Iso.isIso_hom _) this
    · have hs : IsZero ((skyscraperSheaf p₀ A).presheaf.obj (op ⟨{y}, isOpen_discrete _⟩)) := by
        have : p₀ ∉ (⟨{y}, isOpen_discrete _⟩ : Opens X) := hp
        dsimp [skyscraperSheaf, skyscraperPresheaf]
        rw [if_neg this]
        exact terminalIsTerminal.isZero
      have ht : IsZero ((skyscraperSheaf p₀ A).presheaf.stalk y) :=
        (skyscraperPresheafStalkOfNotSpecializesIsTerminal p₀ A
          (fun h => hp (specializes_iff_eq.mp h))).isZero
      exact isIso_of_source_target_iso_zero _ hs.isoZero ht.isoZero
  · intro hc
    obtain ⟨V, ⟨i⟩⟩ := hc.mem_essImage
    let e : ∀ y : X, V ≅ (skyscraperSheaf p₀ A).presheaf.stalk y := fun y =>
      (constantSheafStalkIso X V y).symm ≪≫
        (Presheaf.stalkFunctor (ModuleCat.{u} k) y).mapIso
          ((sheafToPresheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k)).mapIso i)
    have hz : IsZero ((skyscraperSheaf p₀ A).presheaf.stalk q) :=
      (skyscraperPresheafStalkOfNotSpecializesIsTerminal p₀ A
        (fun h => hq (specializes_iff_eq.mp h).symm)).isZero
    have : IsZero A := (hz.of_iso ((e p₀).symm ≪≫ e q)).of_iso
      (skyscraperPresheafStalkOfSpecializes p₀ A specializes_rfl).symm
    exact not_subsingleton A (ModuleCat.subsingleton_of_isZero this)

variable (k) in
/-- A map from the empty space has zero fiber cohomology in every degree: every preimage is
empty, so its singular homology vanishes. Catches a presheaf evaluated on `U` instead of
`f⁻¹ U`, or a constant contribution in degree `0`. Catalogue: rt-def-local-system. -/
theorem isZero_fiberCohomology_of_isEmpty {E : TopCat.{u}} [IsEmpty E] (f : E ⟶ X) (j : ℕ) :
    IsZero (fiberCohomology k f j) := by
  have hH : ∀ U : Opens X, IsZero (((singularHomologyFunctor (ModuleCat.{u} k) j).obj
      (ModuleCat.of k k)).obj (TopCat.of ((Opens.map f).obj U))) := by
    intro U
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · have : IsEmpty (ZerothHomotopy ((Opens.map f).obj U)) :=
        ⟨fun z => Quotient.inductionOn z fun y => isEmptyElim y⟩
      exact (TopCat.singularHomology₀Iso _ _).isZero_iff.mpr
        (isColimitEquivIsInitialOfIsEmpty _ (colimit.cocone _) (colimit.isColimit _)).isZero
    · exact isZero_singularHomologyFunctor_of_totallyDisconnectedSpace _ _ _ _ hj.ne'
  have hP : IsZero (fiberCohomologyPresheaf k f j) := Functor.isZero _ fun U => by
    have : Subsingleton ((fiberCohomologyPresheaf k f j).obj U) :=
      ⟨fun a b => (hH U.unop).eq_of_src a b⟩
    exact ModuleCat.isZero_of_subsingleton _
  exact (presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k)).map_isZero hP

variable (k) in
/-- For the identity map (the trivial bundle with one-point fiber) in degree `0`, the
fiber-cohomology presheaf on a path-connected open `U` is `k`: `H^0(U; k) = k`. Catches homology
in place of its dual's degree, a wrong degree shift, or a presheaf that ignores `U`.
Catalogue: rt-def-local-system. -/
theorem fiberCohomologyPresheaf_id_zero (U : Opens X) [PathConnectedSpace U] :
    Nonempty ((fiberCohomologyPresheaf k (𝟙 X) 0).obj (op U) ≅ ModuleCat.of k k) := by
  have : PathConnectedSpace ((Opens.toTopCat X).obj ((Opens.map (𝟙 X)).obj U)) :=
    ‹PathConnectedSpace U›
  let e := asIso (((Opens.toTopCat X).obj ((Opens.map (𝟙 X)).obj U)).singularHomology₀ε
    (ModuleCat.of k k))
  let e' : ModuleCat.of k (ModuleCat.of k k ⟶ ModuleCat.of k k) ≅ ModuleCat.of k k :=
    (ModuleCat.homLinearEquiv.trans (LinearMap.ringLmapEquivSelf k k k)).toModuleIso
  exact ⟨((linearYoneda k (ModuleCat.{u} k)).obj (ModuleCat.of k k)).mapIso e.symm.op ≪≫ e'⟩

variable (k) in
/-- For the identity of the one-point space in degree `0`, the stalk of the sheaf
`fiberCohomology` at the point is `k` (`H^0(pt; k) = k`): the stalk of the sheafification is the
stalk of the presheaf (`stalkFunctor_map_unit_toSheafify_isIso`), the only neighbourhood of the
point is `⊤` (terminal among its neighbourhoods), and the presheaf on `⊤` is `k`
(`fiberCohomologyPresheaf_id_zero`). Catches a zero (or otherwise wrong) sheaf in place of the
sheafification of the fiber-cohomology presheaf. Catalogue: rt-def-local-system. -/
theorem fiberCohomology_id_zero_stalk_punit :
    Nonempty ((fiberCohomology k (𝟙 (TopCat.of PUnit.{u + 1})) 0).presheaf.stalk PUnit.unit ≅
      ModuleCat.of k k) := by
  suffices H : ∀ (Y : TopCat.{u}) [Subsingleton Y] (y : Y),
      Nonempty ((fiberCohomology k (𝟙 Y) 0).presheaf.stalk y ≅ ModuleCat.of k k) from
    H (TopCat.of PUnit.{u + 1}) PUnit.unit
  intro Y _ y
  let P := fiberCohomologyPresheaf k (𝟙 Y) 0
  have hy : y ∈ (⊤ : Opens Y) := _root_.trivial
  have hT : IsTerminal (op (⟨⊤, hy⟩ : OpenNhds y)) :=
    IsTerminal.ofUnique _ (h := fun V => ⟨⟨(homOfLE fun z _ => by
      rw [Subsingleton.elim z y]
      exact V.unop.2).op⟩, fun _ => rfl⟩)
  have : PathConnectedSpace (⊤ : Opens Y) :=
    ⟨⟨⟨y, hy⟩⟩, fun a b => Subsingleton.elim a b ▸ Joined.refl a⟩
  obtain ⟨e⟩ := fiberCohomologyPresheaf_id_zero k (⊤ : Opens Y)
  have h1 := Presheaf.stalkFunctor_map_unit_toSheafify_isIso y (ModuleCat.{u} k) P
  exact ⟨(asIso ((Presheaf.stalkFunctor (ModuleCat.{u} k) y).map
    (toSheafify (Opens.grothendieckTopology Y) P))).symm ≪≫
      (@asIso _ _ _ _ _ (isIso_ι_of_isTerminal hT ((OpenNhds.inclusion y).op ⋙ P))).symm ≪≫ e⟩

namespace Sheaf

variable {F : X.Sheaf (ModuleCat.{u} k)}

/-- Transport along the reverse path inverts transport. Catches a carrier missing the
functoriality laws (transport along `p⁻¹` unrelated to transport along `p`).
Catalogue: rt-con-monodromy-representation. -/
theorem Transport.map_symm_comp (T : F.Transport) {x y : X} (p : Path.Homotopic.Quotient x y) :
    T.map p.symm ∘ₗ T.map p = LinearMap.id := by
  rw [← T.map_trans, Path.Homotopic.Quotient.trans_symm, T.map_refl]

/-- On a one-point space (any nonempty subsingleton space) the skyscraper sheaf `k` has a nonzero
stalk and carries a transport. Catches a transport carrier that no nonzero sheaf on a nonempty
space can inhabit. Catalogue: rt-con-monodromy-representation. -/
theorem nonempty_transport_of_subsingleton [Subsingleton X] (x : X) :
    ∃ F : X.Sheaf (ModuleCat.{u} k), Nontrivial (F.presheaf.stalk x) ∧ Nonempty F.Transport := by
  classical
  refine ⟨skyscraperSheaf x (ModuleCat.of k k), ?_, ⟨?_⟩⟩
  · exact (skyscraperPresheafStalkOfSpecializes x (ModuleCat.of k k)
      specializes_rfl).toLinearEquiv.symm.injective.nontrivial
  · exact
      { map := fun {x y} _ => (Subsingleton.elim x y) ▸ LinearMap.id
        map_refl := fun _ => rfl
        map_trans := by
          intro x y z _ _
          obtain rfl := Subsingleton.elim x y
          obtain rfl := Subsingleton.elim x z
          rfl
        map_germ := by
          intro U s x y hx hy _ _
          obtain rfl := Subsingleton.elim x y
          rfl }

/-- On a subsingleton space any two transports on any sheaf agree: every path class is the
constant class, which `map_refl` pins down. Catches a carrier without the `map_refl` law (any
family of linear maps would then do). Catalogue: rt-con-monodromy-representation. -/
theorem Transport.map_eq_of_subsingleton [Subsingleton X] (T T' : F.Transport) {x y : X}
    (p : Path.Homotopic.Quotient x y) : T.map p = T'.map p := by
  obtain rfl := Subsingleton.elim x y
  have hp : p = Path.Homotopic.Quotient.refl x := by
    induction p using Quotient.inductionOn with
    | h γ =>
      have : γ = Path.refl x := by ext; exact Subsingleton.elim _ _
      exact congrArg Path.Homotopic.Quotient.mk this
  rw [hp, T.map_refl, T'.map_refl]

/-- (Characterisation) The monodromy at `x₀` is trivial iff transport from `x₀` is
path-independent: any two path classes from `x₀` to `y` transport alike. Catches a monodromy that
ignores the transport (for example the trivial representation, under which the left side holds for
every transport). Catalogue: rt-con-monodromy-representation. -/
theorem Transport.monodromy_eq_one_iff (T : F.Transport) (x₀ : X) :
    T.monodromy x₀ = 1 ↔
      ∀ (y : X) (p q : Path.Homotopic.Quotient x₀ y), T.map p = T.map q := by
  constructor
  · intro h y p q
    have hl : T.map (p.trans q.symm) = LinearMap.id :=
      congrArg (fun ρ => ρ (FundamentalGroup.fromPath (p.trans q.symm))) h
    calc T.map p = T.map ((p.trans q.symm).trans q) := by
          rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
            Path.Homotopic.Quotient.trans_refl]
      _ = T.map q := by rw [T.map_trans, hl, LinearMap.comp_id]
  · intro h
    ext γ : 1
    exact (h x₀ γ.toPath (Path.Homotopic.Quotient.refl x₀)).trans (T.map_refl x₀)

/-- Maschke: over a field of characteristic zero, on a space all of whose fundamental groups are
finite, every transport is semisimple. Catches a definition demanding irreducibility or trivial
monodromy instead of semisimplicity. Catalogue: rt-def-semisimple-local-system. -/
theorem Transport.isSemisimple_of_finite [CharZero k]
    [∀ x₀ : X, Finite (FundamentalGroup X x₀)] (T : F.Transport) : T.IsSemisimple := by
  intro x₀
  have : NeZero (Nat.card (FundamentalGroup X x₀) : k) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  exact (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule
    (T.monodromy x₀)).mp inferInstance

/-- (Characterisation) A transport is semisimple iff its monodromy is a semisimple
representation (Mathlib's `Representation.IsSemisimpleRepresentation`) at every base point.
Catches a semisimplicity predicate that excludes nothing (for example `True`) or tests one base
point only. Catalogue: rt-def-semisimple-local-system. -/
theorem Transport.isSemisimple_iff (T : F.Transport) :
    T.IsSemisimple ↔ ∀ x₀ : X, (T.monodromy x₀).IsSemisimpleRepresentation :=
  forall_congr' fun _ =>
    (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule _).symm

end Sheaf

/-- On the empty space every local system is semisimple (a transport exists vacuously and there
is no base point to test). Catches a definition requiring a chosen base point or a nonempty
space. Catalogue: rt-def-semisimple-local-system. -/
theorem LocalSystem.isSemisimple_of_isEmpty [IsEmpty X] (L : LocalSystem k X) :
    L.IsSemisimple :=
  ⟨⟨fun {x} _ => isEmptyElim x, fun x => isEmptyElim x, fun {x} _ _ => isEmptyElim x,
    fun _ _ {x} _ _ _ _ => (IsEmpty.false x).elim⟩, fun x => isEmptyElim x⟩

/-- (Characterisation) A local system is semisimple iff its sheaf carries a transport whose
monodromy is a semisimple representation (Mathlib's `Representation.IsSemisimpleRepresentation`)
at every base point. Catches a semisimplicity predicate on local systems that excludes nothing
(for example `True`). Catalogue: rt-def-semisimple-local-system. -/
theorem LocalSystem.isSemisimple_iff (L : LocalSystem k X) :
    L.IsSemisimple ↔ ∃ T : L.sheaf.Transport,
      ∀ x₀ : X, (T.monodromy x₀).IsSemisimpleRepresentation :=
  exists_congr fun T => Sheaf.Transport.isSemisimple_iff T

/-- Every `k`-vector space `V`, of any dimension, gives a locally constant sheaf: the constant
sheaf with value `V`. On a point, a local system in the source's sense is just a vector space.
This rules out a definition that demands finite-dimensional stalks, which Costello does not.
Catalogue: qt-def-local-system-locally-constant-sheaf. -/
theorem LocallyConstantSheaf.exists_constantSheaf (Y : TopCat.{u}) (V : ModuleCat.{u} k) :
    ∃ E : LocallyConstantSheaf k Y,
      E.sheaf = (constantSheaf (Opens.grothendieckTopology Y) (ModuleCat.{u} k)).obj V :=
  ⟨⟨_, fun _ => ⟨⊤, _root_.trivial, isConstant_sheafRestrict_constantSheaf (X := Y) ⊤ V⟩⟩, rfl⟩

/-- The sheaf underlying a locally constant sheaf is locally constant.
Catalogue: qt-def-local-system-locally-constant-sheaf. -/
theorem LocallyConstantSheaf.isLocallyConstant_sheaf {Y : TopCat.{u}}
    (E : LocallyConstantSheaf k Y) : E.sheaf.IsLocallyConstant :=
  E.isLocallyConstant

open scoped Topology in
/-- A morphism `(Y, E) → (Z, F)` is a sheaf map `E → f*F`: near every point its stalk maps send
the germs of a section of `E` to the germs of a section of `F`. Catches a morphism given by bare
stalkwise linear maps. Catalogue: qt-def-local-system-locally-constant-sheaf. -/
theorem SpaceWithLocalSystem.Hom.exists_germ_eq {A B : SpaceWithLocalSystem k} (f : A ⟶ B)
    (U : Opens A.space) (s : A.system.sheaf.presheaf.obj (op U)) (y : A.space) (hy : y ∈ U) :
    ∃ (V : Opens B.space) (t : B.system.sheaf.presheaf.obj (op V)), ∃ W ∈ 𝓝 y,
      ∀ y' ∈ W, ∃ (hy' : y' ∈ U) (hV : f.base y' ∈ V),
        f.toHomOver.stalkMap y' ((A.system.sheaf.presheaf.germ U y' hy').hom s) =
          (B.system.sheaf.presheaf.germ V (f.base y') hV).hom t :=
  f.toHomOver.locallyInduced U s y hy

/-- (Exclusion) On a T1 space, no locally constant sheaf is the skyscraper sheaf with nonzero
value at a non-open point `p₀` (a corollary of `Sheaf.not_isLocallyConstant_skyscraper`). Catches
a `LocallyConstantSheaf` whose local-constancy condition excludes nothing.
Catalogue: qt-def-local-system-locally-constant-sheaf. -/
theorem LocallyConstantSheaf.not_exists_skyscraper [T1Space X] (p₀ : X)
    [∀ U : Opens X, Decidable (p₀ ∈ U)] (hp : ¬ IsOpen {p₀}) (A : ModuleCat.{u} k)
    [Nontrivial A] : ¬ ∃ E : LocallyConstantSheaf k X, E.sheaf = skyscraperSheaf p₀ A := by
  rintro ⟨E, hE⟩
  exact Sheaf.not_isLocallyConstant_skyscraper p₀ hp A (hE ▸ E.isLocallyConstant)

/-- Every sheaf map `g : E ⟶ E'` between locally constant sheaves on `Y` gives a morphism
`E → (𝟙 Y)*E'` with the stalk maps of `g`, hence a morphism `⟨𝟙 Y, h⟩ : (Y, E) ⟶ (Y, E')` of
spaces with local systems. Catches a category of spaces with local systems whose morphisms demand
more than a morphism `E → f*F` (for instance stalkwise isomorphisms, or a condition that the
stalk maps of a sheaf map fail). Catalogue: qt-def-local-system-locally-constant-sheaf. -/
theorem SpaceWithLocalSystem.exists_hom_of_sheafHom {Y : TopCat.{u}}
    (E E' : LocallyConstantSheaf k Y) (g : E.sheaf ⟶ E'.sheaf) :
    ∃ h : E.sheaf.HomOver E'.sheaf (𝟙 Y), ∀ y,
      h.stalkMap y = ((Presheaf.stalkFunctor _ y).map ((sheafToPresheaf _ _).map g)).hom ∧
        (⟨𝟙 Y, h⟩ : (⟨Y, E⟩ : SpaceWithLocalSystem k) ⟶ ⟨Y, E'⟩).base = 𝟙 Y :=
  ⟨Sheaf.HomOver.ofHom g, fun _ => ⟨rfl, rfl⟩⟩

/-- (Test, concrete) On the one-point space the constant sheaf with the infinite-dimensional
value `ℚ^(ℕ)` (`ℕ →₀ ℚ`) is a locally constant sheaf in Costello's sense. Catches a
`LocallyConstantSheaf` demanding finite-dimensional stalks.
Catalogue: qt-def-local-system-locally-constant-sheaf. -/
theorem LocallyConstantSheaf.exists_constantSheaf_punit_finsupp :
    ∃ E : LocallyConstantSheaf ℚ (TopCat.of PUnit.{1}),
      E.sheaf = (constantSheaf (Opens.grothendieckTopology (TopCat.of PUnit.{1}))
        (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ (ℕ →₀ ℚ)) :=
  LocallyConstantSheaf.exists_constantSheaf _ _

/-- (Exclusion, concrete) On the one-point space the constant sheaf with value `ℚ^(ℕ)` is not a
local system: its stalk is `ℚ^(ℕ)`, which is infinite-dimensional. Catches a `LocalSystem`
without the finiteness of stalks. Catalogue: rt-def-local-system-2. -/
theorem LocalSystem.not_exists_constantSheaf_punit_finsupp :
    ¬ ∃ L : LocalSystem ℚ (TopCat.of PUnit.{1}),
      L.sheaf = (constantSheaf (Opens.grothendieckTopology (TopCat.of PUnit.{1}))
        (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ (ℕ →₀ ℚ)) := by
  rintro ⟨⟨⟨_, _⟩, hfin⟩, rfl⟩
  have := hfin PUnit.unit
  have : Module.Finite ℚ (ℕ →₀ ℚ) := Module.Finite.equiv
    (constantSheafStalkIso (TopCat.of PUnit.{1}) (ModuleCat.of ℚ (ℕ →₀ ℚ)) PUnit.unit).toLinearEquiv
  have := Module.Finite.finite_basis (Finsupp.basisSingleOne (R := ℚ) (ι := ℕ))
  exact not_finite ℕ

/-- For the identity of the one-point space, the degree-`0` fiber-cohomology
presheaf on `⊤` is `ℚ` (`H^0(pt; ℚ) = ℚ`). Catches a degree shift (homology in degree 1: `H_1(pt) = 0`, whose dual
is `0`). Catalogue: rt-def-local-system. -/
theorem fiberCohomologyPresheaf_id_zero_punit :
    Nonempty ((fiberCohomologyPresheaf ℚ (𝟙 (TopCat.of PUnit.{1})) 0).obj (op ⊤) ≅
      ModuleCat.of ℚ ℚ) := by
  have : PathConnectedSpace (⊤ : Opens (TopCat.of PUnit.{1})) :=
    ⟨⟨⟨PUnit.unit, _root_.trivial⟩⟩, fun a b => Subsingleton.elim a b ▸ Joined.refl a⟩
  exact fiberCohomologyPresheaf_id_zero ℚ ⊤

open Classical in
/-- (Characterisation, concrete) On the Sierpiński space `Prop` (open sets `∅`, `{True}`, `univ`),
with the skyscraper `ℚ` at `True` (stalk `ℚ` at both points, since `True ⤳ False`), every
morphism over the identity sends the germs of a global section `s` near `False` to the germs of
one section; the only neighbourhood of `False` is `univ`. Catches a `HomOver` given by bare
stalkwise linear maps (`0` at `True` and the identity at `False` is induced by no section).
Catalogue: qt-def-local-system-locally-constant-sheaf. -/
theorem Sheaf.HomOver.exists_germ_eq_sierpinski
    (g : (skyscraperSheaf (X := TopCat.of Prop) True (ModuleCat.of ℚ ℚ)).HomOver
      (skyscraperSheaf (X := TopCat.of Prop) True (ModuleCat.of ℚ ℚ)) (𝟙 (TopCat.of Prop)))
    (s : (skyscraperSheaf (X := TopCat.of Prop) True (ModuleCat.of ℚ ℚ)).presheaf.obj (op ⊤)) :
    ∃ (V : Opens (TopCat.of Prop))
      (t : (skyscraperSheaf (X := TopCat.of Prop) True (ModuleCat.of ℚ ℚ)).presheaf.obj (op V)),
      ∃ W ∈ nhds (X := TopCat.of Prop) False, ∀ y' ∈ W,
        ∃ (hy' : y' ∈ (⊤ : Opens (TopCat.of Prop))) (hV : (𝟙 (TopCat.of Prop)) y' ∈ V),
          g.stalkMap y' (((skyscraperSheaf (X := TopCat.of Prop) True
            (ModuleCat.of ℚ ℚ)).presheaf.germ ⊤ y' hy').hom s) =
          ((skyscraperSheaf (X := TopCat.of Prop) True (ModuleCat.of ℚ ℚ)).presheaf.germ V
            ((𝟙 (TopCat.of Prop)) y') hV).hom t :=
  g.locallyInduced ⊤ s False _root_.trivial

/-- The stalk maps of a morphism over `f` commute with specialisation: for `a ⤳ b` the square
formed by the stalk maps at `b` and at `a`, the specialisation map of `E` and the one of `E'` along
`f a ⤳ f b` commutes. Catches stalk maps that are chosen point by point (on the Sierpiński
space, `0` at the open point and the identity at the closed one). -/
theorem Sheaf.HomOver.stalkMap_stalkSpecializes {K : Type u} [Field K] {Y Y' : TopCat.{u}}
    {E : Y.Sheaf (ModuleCat.{u} K)} {E' : Y'.Sheaf (ModuleCat.{u} K)} {f : Y ⟶ Y'}
    (g : E.HomOver E' f) {a b : Y} (hab : a ⤳ b) (x : E.presheaf.stalk b) :
    g.stalkMap a ((E.presheaf.stalkSpecializes hab).hom x) =
      (E'.presheaf.stalkSpecializes (hab.map f.hom.continuous)).hom
        (g.stalkMap b x) := by
  obtain ⟨U, hb, s, rfl⟩ := E.presheaf.exists_germ_eq x
  obtain ⟨V, t, W, hW, h⟩ := g.locallyInduced U s b hb
  obtain ⟨_, _, e⟩ := h b (mem_of_mem_nhds hW)
  obtain ⟨_, _, e'⟩ := h a (mem_of_mem_nhds (hab hW))
  rw [e]
  exact ((congrArg (g.stalkMap a) (congrArg (fun φ => ModuleCat.Hom.hom φ s)
    (E.presheaf.germ_stalkSpecializes hb hab))).trans e').trans
      (congrArg (fun φ => ModuleCat.Hom.hom φ t) (E'.presheaf.germ_stalkSpecializes _ _)).symm

open Classical in
/-- (Characterisation, concrete) On the Sierpiński space `Prop`, with the skyscraper `ℚ` at
`True`, transport along any path from `False` to `True` (it stays in `⊤`) carries the germ at
`False` of a global section to its germ at `True`. Catches a transport not tied to the sections
(for instance, scaling by `2` along every path from `False` to `True` is a functor on path classes).
Catalogue: rt-con-monodromy-representation. -/
theorem Sheaf.Transport.map_germ_sierpinski
    (T : (skyscraperSheaf (X := TopCat.of Prop) True (ModuleCat.of ℚ ℚ)).Transport)
    (γ : Path (X := TopCat.of Prop) False True)
    (s : (skyscraperSheaf (X := TopCat.of Prop) True (ModuleCat.of ℚ ℚ)).presheaf.obj (op ⊤)) :
    T.map (Path.Homotopic.Quotient.mk γ)
        (((skyscraperSheaf (X := TopCat.of Prop) True (ModuleCat.of ℚ ℚ)).presheaf.germ ⊤ False
          _root_.trivial).hom s) =
      ((skyscraperSheaf (X := TopCat.of Prop) True (ModuleCat.of ℚ ℚ)).presheaf.germ ⊤ True
        _root_.trivial).hom s :=
  T.map_germ ⊤ s _ _ γ fun _ => _root_.trivial

/-- (Characterisation, concrete coefficients) For a transport on a sheaf of `ℚ`-vector spaces on
a space in universe `0`, the monodromy sends a loop class `γ` at `x₀` to transport along `γ`.
Catches a monodromy that ignores the transport (such as the trivial representation). On the four-point
pseudo-circle, with the local system whose one twisted restriction is `(a, b) ↦ (a + b, b)`, the
loop through all four points acts by that map, not by the identity.
Catalogue: rt-con-monodromy-representation. -/
theorem Sheaf.Transport.monodromy_apply_rat :
    ∀ (X : TopCat.{0}) (F : X.Sheaf (ModuleCat.{0} ℚ)) (T : F.Transport) (x₀ : X)
      (γ : FundamentalGroup X x₀), T.monodromy x₀ γ = T.map γ.toPath :=
  fun _ _ _ _ _ => rfl

/-- (Characterisation, concrete coefficients) A semisimple transport of `ℚ`-vector spaces has a
semisimple monodromy module over `ℚ[π₁(X, x₀)]` at every base point. Catches a semisimplicity
predicate that excludes nothing (such as `True`). On the four-point pseudo-circle, with the local
system twisted by `(a, b) ↦ (a + b, b)`, no transport is semisimple: the line of the global
section is invariant and has no invariant complement. Catalogue: rt-def-semisimple-local-system. -/
theorem Sheaf.Transport.isSemisimpleModule_of_isSemisimple_rat :
    ∀ (X : TopCat.{0}) (F : X.Sheaf (ModuleCat.{0} ℚ)) (T : F.Transport),
      T.IsSemisimple → ∀ x₀ : X, IsSemisimpleModule (MonoidAlgebra ℚ (FundamentalGroup X x₀))
        (T.monodromy x₀).asModule :=
  fun _ _ _ h => h

/-- (Characterisation, concrete coefficients) A semisimple local system of `ℚ`-vector spaces on
a space in universe `0` carries a semisimple transport. Catches a semisimplicity predicate on
local systems that excludes nothing. On the four-point pseudo-circle, the local system
twisted by `(a, b) ↦ (a + b, b)` carries transports, none of them semisimple.
Catalogue: rt-def-semisimple-local-system. -/
theorem LocalSystem.exists_isSemisimple_transport_rat :
    ∀ (X : TopCat.{0}) (L : LocalSystem ℚ X), L.IsSemisimple →
      ∃ T : L.sheaf.Transport, T.IsSemisimple :=
  fun _ _ h => h

end TopCat

open CategoryTheory Limits TopologicalSpace Opposite

noncomputable section

namespace SheavesLocalSystemRouteModels

variable {k : Type u} [Field k]

/-- `inv f` undoes `f` on elements. -/
theorem inv_hom_apply {A B : ModuleCat.{u} k} (f : A ⟶ B) [IsIso f] (a : A) :
    (inv f).hom (f.hom a) = a := by
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, IsIso.hom_inv_id, ModuleCat.hom_id,
    LinearMap.id_apply]

/-- `f` undoes `inv f` on elements. -/
theorem hom_inv_apply {A B : ModuleCat.{u} k} (f : A ⟶ B) [IsIso f] (b : B) :
    f.hom ((inv f).hom b) = b := by
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, IsIso.inv_hom_id, ModuleCat.hom_id,
    LinearMap.id_apply]

/-- `e.inv` undoes `e.hom` on elements. -/
theorem iso_inv_hom_apply {A B : ModuleCat.{u} k} (e : A ≅ B) (a : A) :
    e.inv.hom (e.hom.hom a) = a := by
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, e.hom_inv_id, ModuleCat.hom_id,
    LinearMap.id_apply]

/-- `e.hom` undoes `e.inv` on elements. -/
theorem iso_hom_inv_apply {A B : ModuleCat.{u} k} (e : A ≅ B) (b : B) :
    e.hom.hom (e.inv.hom b) = b := by
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, e.inv_hom_id, ModuleCat.hom_id,
    LinearMap.id_apply]

/-- The constant presheaf with value `V`. -/
abbrev constPresheaf (X : TopCat.{u}) (V : ModuleCat.{u} k) : X.Presheaf (ModuleCat.{u} k) :=
  (Functor.const _).obj V

/-- The constant sheaf with value `V`. -/
abbrev constSheaf (X : TopCat.{u}) (V : ModuleCat.{u} k) : X.Sheaf (ModuleCat.{u} k) :=
  (constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k)).obj V

/-- The unit of sheafification of the constant presheaf with value `V`. -/
abbrev constUnit (X : TopCat.{u}) (V : ModuleCat.{u} k) :
    constPresheaf X V ⟶ (constSheaf X V).presheaf :=
  toSheafify (Opens.grothendieckTopology X) (constPresheaf X V)

/-- On stalks, the unit of sheafification `V_pre,y ⟶ V_y`. -/
abbrev constStalkUnit (X : TopCat.{u}) (V : ModuleCat.{u} k) (y : X) :
    (constPresheaf X V).stalk y ⟶ (constSheaf X V).presheaf.stalk y :=
  (TopCat.Presheaf.stalkFunctor (ModuleCat.{u} k) y).map (constUnit X V)

/-- On stalks, the unit of sheafification of a constant presheaf is an isomorphism. -/
local instance constStalkUnit_isIso (X : TopCat.{u}) (V : ModuleCat.{u} k) (y : X) :
    IsIso (constStalkUnit X V y) :=
  TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso y (ModuleCat.{u} k) (constPresheaf X V)

/-- The stalk of the constant presheaf with value `V` is `V` (the colimit of a constant diagram
over the connected category of neighbourhoods). -/
def constPresheafStalkIso (X : TopCat.{u}) (V : ModuleCat.{u} k) (y : X) :
    (constPresheaf X V).stalk y ≅ V :=
  have : IsConnected (OpenNhds y)ᵒᵖ := IsFiltered.isConnected _
  colimit.isoColimitCocone ⟨constCocone _ V, isColimitConstCocone _ V⟩

/-- The stalk of the constant sheaf with value `V` is `V`: the stalk of the sheafification is the
stalk of the constant presheaf, the colimit of a constant diagram over a connected category. -/
def constSheafStalkIso (X : TopCat.{u}) (V : ModuleCat.{u} k) (y : X) :
    (constSheaf X V).presheaf.stalk y ≅ V :=
  (asIso (constStalkUnit X V y)).symm ≪≫ constPresheafStalkIso X V y

/-- A germ of the constant presheaf, read in `V`, is the section itself. -/
theorem constPresheaf_germ_stalkIso (X : TopCat.{u}) (V : ModuleCat.{u} k) (W : Opens X) (y : X)
    (hy : y ∈ W) : (constPresheaf X V).germ W y hy ≫ (constPresheafStalkIso X V y).hom = 𝟙 V := by
  have : IsConnected (OpenNhds y)ᵒᵖ := IsFiltered.isConnected _
  exact colimit.isoColimitCocone_ι_hom _ _

/-- The germ of a constant section of the constant sheaf, read in `V`, is its value. -/
theorem constUnit_germ_stalkIso (X : TopCat.{u}) (V : ModuleCat.{u} k) (W : Opens X) (y : X)
    (hy : y ∈ W) : (constUnit X V).app (op W) ≫ (constSheaf X V).presheaf.germ W y hy ≫
      (constSheafStalkIso X V y).hom = 𝟙 V := by
  have h : (constPresheaf X V).germ W y hy ≫ constStalkUnit X V y =
      (constUnit X V).app (op W) ≫ (constSheaf X V).presheaf.germ W y hy :=
    TopCat.Presheaf.stalkFunctor_map_germ W y hy (constUnit X V)
  rw [← Category.assoc, ← h, Category.assoc, constSheafStalkIso, Iso.trans_hom, Iso.symm_hom,
    asIso_inv, IsIso.hom_inv_id_assoc, constPresheaf_germ_stalkIso]

/-- The germ of the section `v` of the constant sheaf is sent to `v` by `constSheafStalkIso`. -/
theorem constSheafStalkIso_germ (X : TopCat.{u}) (V : ModuleCat.{u} k) (W : Opens X) (y : X)
    (hy : y ∈ W) (v : V) :
    (constSheafStalkIso X V y).hom.hom (((constSheaf X V).presheaf.germ W y hy).hom
      (((constUnit X V).app (op W)).hom v)) = v :=
  congrArg (fun f => ModuleCat.Hom.hom f v) (constUnit_germ_stalkIso X V W y hy)

/-- Every germ of the constant sheaf is, at the point, the germ of a constant section. -/
theorem constSheaf_germ_exists (X : TopCat.{u}) (V : ModuleCat.{u} k) (y : X)
    (a : (constSheaf X V).presheaf.stalk y) :
    ∃ (W₀ : Opens X) (hy₀ : y ∈ W₀) (v : V),
      ((constSheaf X V).presheaf.germ W₀ y hy₀).hom (((constUnit X V).app (op W₀)).hom v) = a := by
  obtain ⟨W₀, hy₀, v, hv⟩ := (constPresheaf X V).exists_germ_eq
    ((inv (constStalkUnit X V y)).hom a)
  refine ⟨W₀, hy₀, v, ?_⟩
  have h : (constPresheaf X V).germ W₀ y hy₀ ≫ constStalkUnit X V y =
      (constUnit X V).app (op W₀) ≫ (constSheaf X V).presheaf.germ W₀ y hy₀ :=
    TopCat.Presheaf.stalkFunctor_map_germ W₀ y hy₀ (constUnit X V)
  have h' := congrArg (fun f => ModuleCat.Hom.hom f v) h
  refine h'.symm.trans ?_
  change (constStalkUnit X V y).hom (((constPresheaf X V).germ W₀ y hy₀).hom v) = a
  have hv' : ((constPresheaf X V).germ W₀ y hy₀).hom v = (inv (constStalkUnit X V y)).hom a := hv
  rw [hv', ← LinearMap.comp_apply, ← ModuleCat.hom_comp, IsIso.inv_hom_id, ModuleCat.hom_id,
    LinearMap.id_apply]

/-- Near every point of `U`, a section of the constant sheaf over `U` has locally constant
value in `V` (read through `constSheafStalkIso`). -/
theorem constSheafStalkIso_germ_locally (X : TopCat.{u}) (V : ModuleCat.{u} k) (U : Opens X)
    (s : (constSheaf X V).presheaf.obj (op U)) (y : X) (hy : y ∈ U) :
    ∃ (W : Opens X) (_ : y ∈ W) (hWU : W ≤ U), ∀ (z : X) (hz : z ∈ W),
      (constSheafStalkIso X V z).hom.hom (((constSheaf X V).presheaf.germ U z (hWU hz)).hom s) =
        (constSheafStalkIso X V y).hom.hom (((constSheaf X V).presheaf.germ U y hy).hom s) := by
  obtain ⟨W₀, hy₀, v, hg⟩ :=
    constSheaf_germ_exists X V y (((constSheaf X V).presheaf.germ U y hy).hom s)
  obtain ⟨W, hyW, iW₀, iU, e⟩ := (constSheaf X V).presheaf.germ_eq y hy₀ hy _ _ hg
  refine ⟨W, hyW, iU.le, fun z hz => ?_⟩
  have hz' : ((constSheaf X V).presheaf.germ U z (iU.le hz)).hom s =
      ((constSheaf X V).presheaf.germ W₀ z (iW₀.le hz)).hom
        (((constUnit X V).app (op W₀)).hom v) := by
    have h1 := (constSheaf X V).presheaf.germ_res_apply iU z hz s
    have h2 := (constSheaf X V).presheaf.germ_res_apply iW₀ z hz
      (((constUnit X V).app (op W₀)).hom v)
    exact h1.symm.trans ((congrArg _ e.symm).trans h2)
  rw [hz', ← hg, constSheafStalkIso_germ, constSheafStalkIso_germ]

/-- The restriction of a constant sheaf to an open `U` is constant: restriction along the open
embedding commutes with sheafification (`pushforwardContinuousSheafificationCompatibility`). -/
theorem isConstant_sheafRestrict_constSheaf (X : TopCat.{u}) (U : Opens X)
    (V : ModuleCat.{u} k) :
    (U.sheafRestrict.obj (constSheaf X V)).IsConstant (Opens.grothendieckTopology U) := by
  have H : Topology.IsOpenEmbedding
      (TopCat.Hom.hom (TopCat.ofHom (X := TopCat.of U) ⟨_, continuous_subtype_val⟩)) :=
    U.isOpenEmbedding
  have := H.functor_isContinuous
  have : H.isOpenMap.functor.IsCocontinuous (Opens.grothendieckTopology U)
      (Opens.grothendieckTopology X) := by
    rw [H.isOpenMap.adjunction.isCocontinuous_iff_coverPreserving]
    exact coverPreserving_opens_map (X := TopCat.of U) (Y := X)
      (TopCat.ofHom ⟨_, continuous_subtype_val⟩)
  exact Sheaf.isConstant_of_iso _
    ((H.isOpenMap.functor.pushforwardContinuousSheafificationCompatibility (ModuleCat.{u} k)
      (Opens.grothendieckTopology U) (Opens.grothendieckTopology X)).app
        ((Functor.const _).obj V)).symm

/-- The constant sheaf with value `V` as a locally constant sheaf (constant on `⊤`). -/
def constLocallyConstantSheaf (X : TopCat.{u}) (V : ModuleCat.{u} k) :
    TopCat.LocallyConstantSheaf k X :=
  ⟨constSheaf X V, fun _ => ⟨⊤, _root_.trivial, isConstant_sheafRestrict_constSheaf X ⊤ V⟩⟩

/-- Over any continuous map `f : Y ⟶ Y'`, the constant sheaf `V_Y` maps to `f^* V_{Y'}`: on stalks
the identity of `V`, read through the stalk isomorphisms. -/
def constHomOver {Y Y' : TopCat.{u}} (V : ModuleCat.{u} k) (f : Y ⟶ Y') :
    (constSheaf Y V).HomOver (constSheaf Y' V) f where
  stalkMap y := (constSheafStalkIso Y' V (f y)).inv.hom ∘ₗ (constSheafStalkIso Y V y).hom.hom
  locallyInduced U s y hy := by
    obtain ⟨W, hyW, hWU, h⟩ := constSheafStalkIso_germ_locally Y V U s y hy
    let v := (constSheafStalkIso Y V y).hom.hom (((constSheaf Y V).presheaf.germ U y hy).hom s)
    refine ⟨⊤, ((constUnit Y' V).app (op ⊤)).hom v,
      W, W.isOpen.mem_nhds hyW, fun y' hy' => ⟨hWU hy', trivial, ?_⟩⟩
    simp only [LinearMap.comp_apply]
    rw [h y' hy']
    exact (congrArg _ (constSheafStalkIso_germ Y' V ⊤ (f y') _root_.trivial v).symm).trans
      (iso_inv_hom_apply _ _)

/-- The circle `S¹ ⊆ ℂ` as a topological space. -/
abbrev circle : TopCat.{0} := TopCat.of Circle

/-- The one-dimensional `ℚ`-vector space `ℚ`. -/
abbrev rat : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℚ

/-- The squaring map `z ↦ z²` of the circle (the connected double cover). -/
def circleSq : circle ⟶ circle := TopCat.ofHom ⟨fun z => z ^ 2, continuous_pow 2⟩

variable {X : TopCat.{u}}

/-- The germ `F(U) → F_y` is an isomorphism when inside every neighbourhood of `y` there is a
neighbourhood `V ⊆ U` of `y` whose restriction map `F(U) → F(V)` is an isomorphism. -/
theorem isIso_germ_of_isIso_res (F : X.Presheaf (ModuleCat.{u} k)) (U : Opens X) (y : X)
    (hy : y ∈ U)
    (h : ∀ W : Opens X, y ∈ W → ∃ (V : Opens X) (_ : V ≤ W) (hVU : V ≤ U), y ∈ V ∧
      IsIso (F.map (homOfLE hVU).op)) :
    IsIso (F.germ U y hy) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · intro s t hst
    obtain ⟨W, hyW, iU, iU', e⟩ := F.germ_eq y hy hy s t hst
    obtain ⟨V, hVW, hVU, hyV, hiso⟩ := h W hyW
    obtain rfl : iU = iU' := Subsingleton.elim _ _
    have e' : F.map (homOfLE hVU).op s = F.map (homOfLE hVU).op t := by
      have h1 : (homOfLE hVU).op = (iU.op ≫ (homOfLE hVW).op) := rfl
      rw [h1, F.map_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, e]
    exact ((ConcreteCategory.isIso_iff_bijective _).mp hiso).1 e'
  · intro t
    obtain ⟨W, hyW, s', rfl⟩ := F.exists_germ_eq t
    obtain ⟨V, hVW, hVU, hyV, hiso⟩ := h W hyW
    obtain ⟨s, hs⟩ := ((ConcreteCategory.isIso_iff_bijective _).mp hiso).2
      (F.map (homOfLE hVW).op s')
    refine ⟨s, ?_⟩
    rw [← F.germ_res_apply (homOfLE hVU) y hyV, hs, F.germ_res_apply]

/-- The pushforward `f_*ℚ` of the constant sheaf along the double cover `z ↦ z²`. -/
def doubleCoverSheaf : circle.Sheaf (ModuleCat.{0} ℚ) :=
  (TopCat.Sheaf.pushforward (ModuleCat.{0} ℚ) circleSq).obj
    ((constantSheaf (Opens.grothendieckTopology circle) (ModuleCat.{0} ℚ)).obj
      (ModuleCat.of ℚ ℚ))

/-- The value of a section of the constant sheaf at a point of its domain, read in `V`. -/
def constValue (V : ModuleCat.{u} k) {B : Opens X} (s : (constSheaf X V).presheaf.obj (op B))
    (z : B) : V :=
  (constSheafStalkIso X V z.1).hom.hom (((constSheaf X V).presheaf.germ B z.1 z.2).hom s)

/-- The value of a section of the constant sheaf is locally constant on its domain. -/
theorem constValue_isLocallyConstant (V : ModuleCat.{u} k) {B : Opens X}
    (s : (constSheaf X V).presheaf.obj (op B)) : IsLocallyConstant (constValue V s) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro z
  obtain ⟨W, hW, hWB, h⟩ := constSheafStalkIso_germ_locally X V B s z.1 z.2
  exact ⟨Subtype.val ⁻¹' (W : Set X), W.isOpen.preimage continuous_subtype_val, hW,
    fun w hw => h w.1 hw⟩

/-- Restriction of sections of the constant sheaf from `B` to `A ⊆ B` is injective when every
point of `B` lies in a preconnected subset of `B` that meets `A`. -/
theorem constSheaf_res_injective (V : ModuleCat.{u} k) {A B : Opens X} (hAB : A ≤ B)
    (hconn : ∀ z : B, ∃ C : Set B, IsPreconnected C ∧ z ∈ C ∧ ∃ a ∈ C, a.1 ∈ A)
    (s t : (constSheaf X V).presheaf.obj (op B))
    (e : ((constSheaf X V).presheaf.map (homOfLE hAB).op).hom s =
      ((constSheaf X V).presheaf.map (homOfLE hAB).op).hom t) : s = t := by
  have hval : ∀ z : B, constValue V s z = constValue V t z := by
    intro z
    obtain ⟨C, hC, hzC, a, haC, haA⟩ := hconn z
    have hA : constValue V s a = constValue V t a := by
      have h1 := (constSheaf X V).presheaf.germ_res_apply (homOfLE hAB) a.1 haA s
      have h2 := (constSheaf X V).presheaf.germ_res_apply (homOfLE hAB) a.1 haA t
      simp only [constValue]
      rw [← h1, ← h2, e]
    rw [(constValue_isLocallyConstant V s).apply_eq_of_isPreconnected hC hzC haC,
      (constValue_isLocallyConstant V t).apply_eq_of_isPreconnected hC hzC haC, hA]
  refine TopCat.Presheaf.section_ext (constSheaf X V) B s t fun x hx => ?_
  exact (constSheafStalkIso X V x).toLinearEquiv.injective (hval ⟨x, hx⟩)

/-- The value of the section `v` of the constant sheaf is `v` everywhere. -/
theorem constValue_constUnit (V : ModuleCat.{u} k) (B : Opens X) (v : V) (z : B) :
    constValue V (((constUnit X V).app (op B)).hom v) z = v :=
  constSheafStalkIso_germ X V B z.1 z.2 v

/-- Restriction of sections of the constant sheaf from `B₁ ⊔ B₂` (disjoint) to `A` is surjective
when a section over `A` takes one value on `A ∩ B₁` and one on `A ∩ B₂` (for instance when these
are preconnected). -/
theorem constSheaf_res_surjective (V : ModuleCat.{u} k) {A B₁ B₂ : Opens X}
    (hdisj : B₁ ⊓ B₂ = ⊥) (hAB : A ≤ B₁ ⊔ B₂) (t : (constSheaf X V).presheaf.obj (op A))
    (a₁ a₂ : V) (h₁ : ∀ z : A, z.1 ∈ B₁ → constValue V t z = a₁)
    (h₂ : ∀ z : A, z.1 ∈ B₂ → constValue V t z = a₂) :
    ∃ s, ((constSheaf X V).presheaf.map (homOfLE hAB).op).hom s = t := by
  let F := constSheaf X V
  let e₁ := ((constUnit X V).app (op B₁)).hom a₁
  let e₂ := ((constUnit X V).app (op B₂)).hom a₂
  obtain ⟨l, hl₁, hl₂⟩ := Limits.BinaryFan.IsLimit.lift'
    (TopCat.Sheaf.isProductOfDisjoint F B₁ B₂ hdisj)
    (ModuleCat.ofHom (LinearMap.toSpanSingleton k _ e₁))
    (ModuleCat.ofHom (LinearMap.toSpanSingleton k _ e₂))
  refine ⟨l.hom 1, TopCat.Presheaf.section_ext F A _ t fun x hx => ?_⟩
  apply (constSheafStalkIso X V x).toLinearEquiv.injective
  change (constSheafStalkIso X V x).hom.hom (F.presheaf.germ A x hx
      ((F.presheaf.map (homOfLE hAB).op).hom (l.hom 1))) = constValue V t ⟨x, hx⟩
  rw [TopCat.Presheaf.germ_res_apply]
  rcases (hAB hx : x ∈ B₁ ⊔ B₂) with hx1 | hx2
  · have e : (F.presheaf.map (homOfLE (le_sup_left : B₁ ≤ B₁ ⊔ B₂)).op).hom (l.hom 1) = e₁ := by
      have := ConcreteCategory.congr_hom hl₁ (1 : k)
      rw [ConcreteCategory.comp_apply] at this
      exact this.trans (one_smul k e₁)
    rw [← TopCat.Presheaf.germ_res_apply F.presheaf (homOfLE (le_sup_left : B₁ ≤ B₁ ⊔ B₂)) x hx1, e,
      h₁ ⟨x, hx⟩ hx1]
    exact constValue_constUnit V B₁ a₁ ⟨x, hx1⟩
  · have e : (F.presheaf.map (homOfLE (le_sup_right : B₂ ≤ B₁ ⊔ B₂)).op).hom (l.hom 1) = e₂ := by
      have := ConcreteCategory.congr_hom hl₂ (1 : k)
      rw [ConcreteCategory.comp_apply] at this
      exact this.trans (one_smul k e₂)
    rw [← TopCat.Presheaf.germ_res_apply F.presheaf (homOfLE (le_sup_right : B₂ ≤ B₁ ⊔ B₂)) x hx2,
      e,
      h₂ ⟨x, hx⟩ hx2]
    exact constValue_constUnit V B₂ a₂ ⟨x, hx2⟩

/-- The squaring map of the circle is a covering map (conjugate, through `AddCircle (2π) ≃ₜ S¹`,
to doubling on `AddCircle (2π)`). -/
theorem isCoveringMap_circle_sq : IsCoveringMap (fun z : Circle => z ^ 2) := by
  have h := (AddCircle.isAddQuotientCoveringMap_nsmul_of_ne_zero (2 * Real.pi) 2).isCoveringMap
  have h2 := (h.comp_homeomorph AddCircle.homeomorphCircle'.symm).homeomorph_comp
    AddCircle.homeomorphCircle'
  convert h2 using 1
  funext z
  simp only [Function.comp_apply, two_nsmul]
  have key : ∀ w : Real.Angle, Real.Angle.toCircle (w + w) = Real.Angle.toCircle w ^ 2 :=
    fun w => by rw [Real.Angle.toCircle_add, pow_two]
  have hz : Real.Angle.toCircle (AddCircle.homeomorphCircle'.symm z) = z :=
    AddCircle.homeomorphCircle'.apply_symm_apply z
  exact (congrArg (· ^ 2) hz).symm.trans (key (AddCircle.homeomorphCircle'.symm z)).symm

section Criterion

open TopCat

/-- Transport `IsIso` along an equation of morphisms of `k`-modules (stated up to
definitional unfolding of the objects). Catalogue: rt-def-local-system-2. -/
theorem isIso_of_eq {A B : ModuleCat.{u} k} {f g : A ⟶ B} (e : f = g) (h : IsIso g) :
    IsIso f := e ▸ h

attribute [local instance] IsFiltered.isConnected in
/-- A sheaf all of whose germs at `⊤` are isomorphisms is constant, with value its global
sections (the map from the constant sheaf, lifted through sheafification, is an isomorphism on
stalks). Catalogue: rt-def-local-system-2. -/
theorem isConstant_of_isIso_germ_top {Y : TopCat.{u}} (G : Y.Sheaf (ModuleCat.{u} k))
    (h : ∀ (y : Y) (hy : y ∈ (⊤ : Opens Y)), IsIso (G.presheaf.germ ⊤ y hy)) :
    G.IsConstant (Opens.grothendieckTopology Y) := by
  let V := G.presheaf.obj (op ⊤)
  let P : Y.Presheaf (ModuleCat.{u} k) := (Functor.const _).obj V
  let η : P ⟶ G.presheaf :=
    { app := fun W => G.presheaf.map (homOfLE le_top : W.unop ⟶ ⊤).op
      naturality := fun W W' f => by
        simp only [P, Functor.const_obj_map, ← Functor.map_comp]
        rfl }
  let φ : (constantSheaf (Opens.grothendieckTopology Y) (ModuleCat.{u} k)).obj V ⟶ G :=
    ObjectProperty.homMk (sheafifyLift _ η G.property)
  have key : ∀ y : Y, IsIso ((Presheaf.stalkFunctor (ModuleCat.{u} k) y).map φ.hom) := by
    intro y
    have hy : y ∈ (⊤ : Opens Y) := _root_.trivial
    have h1 := Presheaf.stalkFunctor_map_unit_toSheafify_isIso y (ModuleCat.{u} k) P
    have hc : IsIso (P.germ ⊤ y hy) := by
      let c : P.stalk y ≅ V :=
        colimit.isoColimitCocone (F := (Functor.const (OpenNhds y)ᵒᵖ).obj V)
          ⟨constCocone _ V, isColimitConstCocone _ V⟩
      have e : P.germ ⊤ y hy = c.inv :=
        (Iso.comp_hom_eq_id c).mp (colimit.isoColimitCocone_ι_hom
          (F := (Functor.const (OpenNhds y)ᵒᵖ).obj V) ⟨constCocone _ V, isColimitConstCocone _ V⟩
          (op (⟨⊤, hy⟩ : OpenNhds y)))
      rw [e]
      exact c.isIso_inv
    have h2 : IsIso ((Presheaf.stalkFunctor (ModuleCat.{u} k) y).map η) := by
      have e : P.germ ⊤ y hy ≫ (Presheaf.stalkFunctor (ModuleCat.{u} k) y).map η =
          G.presheaf.germ ⊤ y hy := by
        rw [Presheaf.stalkFunctor_map_germ]
        simp only [η, homOfLE_refl, op_id]
        rw [CategoryTheory.Functor.map_id]
        exact Category.id_comp _
      have : IsIso (P.germ ⊤ y hy ≫ (Presheaf.stalkFunctor (ModuleCat.{u} k) y).map η) :=
        e ▸ h y hy
      exact IsIso.of_isIso_comp_left (P.germ ⊤ y hy) _
    have e : (Presheaf.stalkFunctor (ModuleCat.{u} k) y).map
        (toSheafify (Opens.grothendieckTopology Y) P) ≫
          (Presheaf.stalkFunctor (ModuleCat.{u} k) y).map φ.hom =
        (Presheaf.stalkFunctor (ModuleCat.{u} k) y).map η :=
      ((Presheaf.stalkFunctor (ModuleCat.{u} k) y).map_comp _ _).symm.trans
        (congrArg _ (toSheafify_sheafifyLift _ η G.property))
    rw [← e] at h2
    exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ h1 h2
  have : IsIso φ := Presheaf.isIso_of_stalkFunctor_map_iso φ
  exact Sheaf.isConstant_of_iso _ (asIso φ).symm

/-- If every germ of `F` over an open `U` at a point of `U` is an isomorphism, then `F|_U`
is constant (its germs at `⊤` are those of `F` over `U`, `PresheafedSpace.restrictStalkIso`).
Catalogue: rt-def-local-system-2. -/
theorem isConstant_sheafRestrict_of_isIso_germ (F : X.Sheaf (ModuleCat.{u} k))
    (U : Opens X) (h : ∀ (y : X) (hy : y ∈ U), IsIso (F.presheaf.germ U y hy)) :
    (U.sheafRestrict.obj F).IsConstant (Opens.grothendieckTopology U) := by
  have H : Topology.IsOpenEmbedding
      (TopCat.Hom.hom (TopCat.ofHom (X := TopCat.of U) ⟨_, continuous_subtype_val⟩)) :=
    U.isOpenEmbedding
  have h' : ∀ (W : Opens X) (hW : W = U) (y : X) (hy : y ∈ W), IsIso (F.presheaf.germ W y hy) := by
    rintro W rfl y hy
    exact h y hy
  refine isConstant_of_isIso_germ_top (Y := TopCat.of U) (U.sheafRestrict.obj F) fun y hy => ?_
  have e := AlgebraicGeometry.PresheafedSpace.restrictStalkIso_hom_eq_germ
    (C := ModuleCat.{u} k) ⟨X, F.presheaf⟩ H ⊤ y hy
  have : IsIso ((AlgebraicGeometry.PresheafedSpace.restrict ⟨X, F.presheaf⟩ H).presheaf.germ
      ⊤ y hy ≫ (AlgebraicGeometry.PresheafedSpace.restrictStalkIso ⟨X, F.presheaf⟩ H y).hom) := by
    refine isIso_of_eq e (h' _ ?_ _ _)
    ext z
    simp
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ (Iso.isIso_hom _) this

end Criterion

/-- `F|_U` is constant when, at every point `y ∈ U`, arbitrarily small neighbourhoods `V ⊆ U` of
`y` have restriction `F(U) → F(V)` an isomorphism. -/
theorem isConstant_sheafRestrict_of_isIso_res (F : X.Sheaf (ModuleCat.{u} k)) (U : Opens X)
    (h : ∀ y ∈ U, ∀ W : Opens X, y ∈ W → ∃ (V : Opens X) (_ : V ≤ W) (hVU : V ≤ U), y ∈ V ∧
      IsIso (F.presheaf.map (homOfLE hVU).op)) :
    (U.sheafRestrict.obj F).IsConstant (Opens.grothendieckTopology U) :=
  isConstant_sheafRestrict_of_isIso_germ F U fun y hy =>
    isIso_germ_of_isIso_res F.presheaf U y hy (h y hy)

/-- Restriction of sections of the constant sheaf from a union of pairwise disjoint opens `B i`
to `A` is surjective when a section over `A` takes one value `a i` on each `A ∩ B i`. -/
theorem constSheaf_res_surjective_iSup (V : ModuleCat.{u} k) {ι : Type u} (B : ι → Opens X)
    (hdisj : Pairwise fun i j => B i ⊓ B j = ⊥) {A : Opens X} (hAB : A ≤ iSup B)
    (t : (constSheaf X V).presheaf.obj (op A)) (a : ι → V)
    (h : ∀ i (z : A), z.1 ∈ B i → constValue V t z = a i) :
    ∃ s, ((constSheaf X V).presheaf.map (homOfLE hAB).op).hom s = t := by
  let F := constSheaf X V
  let sf : ∀ i, F.presheaf.obj (op (B i)) := fun i => ((constUnit X V).app (op (B i))).hom (a i)
  have hc : TopCat.Presheaf.IsCompatible F.1 B sf := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rfl
    · have : Subsingleton (F.presheaf.obj (op (B i ⊓ B j))) :=
        ModuleCat.subsingleton_of_isZero (F.isTerminalOfEqEmpty (hdisj hij)).isZero
      exact Subsingleton.elim _ _
  obtain ⟨s, hs, -⟩ := TopCat.Sheaf.existsUnique_gluing F B sf hc
  refine ⟨s, TopCat.Presheaf.section_ext F A _ t fun x hx => ?_⟩
  apply (constSheafStalkIso X V x).toLinearEquiv.injective
  change (constSheafStalkIso X V x).hom.hom (F.presheaf.germ A x hx
      ((F.presheaf.map (homOfLE hAB).op).hom s)) = constValue V t ⟨x, hx⟩
  rw [TopCat.Presheaf.germ_res_apply]
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hAB hx)
  rw [← TopCat.Presheaf.germ_res_apply F.presheaf (Opens.leSupr B i) x hi, hs i, h i ⟨x, hx⟩ hi]
  exact constValue_constUnit V (B i) (a i) ⟨x, hi⟩

/-- Every neighbourhood of a point of the circle contains an open preconnected arc around it. -/
theorem circle_exists_arc (y : Circle) (W : Set Circle) (hW : IsOpen W) (hy : y ∈ W) :
    ∃ V : Set Circle, IsOpen V ∧ _root_.IsPreconnected V ∧ y ∈ V ∧ V ⊆ W := by
  have hθ : Circle.exp (Complex.arg y) = y := Circle.exp_arg y
  have ho : IsOpen (Circle.exp ⁻¹' W) := hW.preimage Circle.exp.continuous
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp ho (Complex.arg y) (by simpa [hθ] using hy)
  refine ⟨Circle.exp '' Metric.ball (Complex.arg y) ε,
    isLocalHomeomorph_circleExp.isOpenMap _ Metric.isOpen_ball,
    (show _root_.IsPreconnected (Metric.ball (Complex.arg y) ε) by
      rw [Real.ball_eq_Ioo]; exact isPreconnected_Ioo).image _
      Circle.exp.continuous.continuousOn,
    ⟨_, Metric.mem_ball_self hε, hθ⟩, Set.image_subset_iff.mpr hball⟩

/-- Surjectivity of restriction of sections of the constant sheaf from `B₀` to `A ⊆ B₀`, when
`B₀` is covered by pairwise disjoint opens `B i ⊆ B₀` on each of which the section over `A`
takes one value. -/
theorem constSheaf_res_surjective_cover (V : ModuleCat.{u} k) {ι : Type u} (B : ι → Opens X)
    (hdisj : Pairwise fun i j => B i ⊓ B j = ⊥) {A B₀ : Opens X} (hAB : A ≤ B₀)
    (hB : ∀ i, B i ≤ B₀) (hcov : B₀ ≤ iSup B)
    (t : (constSheaf X V).presheaf.obj (op A)) (a : ι → V)
    (h : ∀ i (z : A), z.1 ∈ B i → constValue V t z = a i) :
    ∃ s, ((constSheaf X V).presheaf.map (homOfLE hAB).op).hom s = t := by
  let F := constSheaf X V
  let sf : ∀ i, F.presheaf.obj (op (B i)) := fun i => ((constUnit X V).app (op (B i))).hom (a i)
  have hc : TopCat.Presheaf.IsCompatible F.1 B sf := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rfl
    · have : Subsingleton (F.presheaf.obj (op (B i ⊓ B j))) :=
        ModuleCat.subsingleton_of_isZero (F.isTerminalOfEqEmpty (hdisj hij)).isZero
      exact Subsingleton.elim _ _
  obtain ⟨s, hs, -⟩ :=
    TopCat.Sheaf.existsUnique_gluing' F B B₀ (fun i => homOfLE (hB i)) hcov sf hc
  refine ⟨s, TopCat.Presheaf.section_ext F A _ t fun x hx => ?_⟩
  apply (constSheafStalkIso X V x).toLinearEquiv.injective
  change (constSheafStalkIso X V x).hom.hom (F.presheaf.germ A x hx
      ((F.presheaf.map (homOfLE hAB).op).hom s)) = constValue V t ⟨x, hx⟩
  rw [TopCat.Presheaf.germ_res_apply]
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hcov (hAB hx))
  rw [← TopCat.Presheaf.germ_res_apply F.presheaf (homOfLE (hB i)) x hi, hs i, h i ⟨x, hx⟩ hi]
  exact constValue_constUnit V (B i) (a i) ⟨x, hi⟩

section Sheets

variable {E Y : TopCat.{u}} (f : E ⟶ Y) {I : Type u} [TopologicalSpace I] [DiscreteTopology I]
  {U : Set Y} (H : f ⁻¹' U ≃ₜ U × I) (hH : ∀ e, (H e).1.1 = f e)

/-- The point of the sheet `i` over `u ∈ U`. -/
def sheetLift (u : U) (i : I) : E := (H.symm (u, i)).1

omit [DiscreteTopology I] in
include hH in
/-- The sheet lift lies over `u`. -/
theorem f_sheetLift (u : U) (i : I) : f (sheetLift f H u i) = u.1 := by
  have := hH (H.symm (u, i))
  rw [H.apply_symm_apply] at this
  exact this.symm

omit [DiscreteTopology I] in
/-- The sheet lift is continuous in `u`. -/
theorem continuous_sheetLift (i : I) : Continuous fun u : U => sheetLift f H u i := by
  unfold sheetLift
  fun_prop

omit [DiscreteTopology I] in
include hH in
/-- Every point over `U` is the lift of its image along its own sheet. -/
theorem sheetLift_idx (e : E) (he : f e ∈ U) :
    sheetLift f H ⟨f e, he⟩ (H ⟨e, he⟩).2 = e := by
  have h1 : (H ⟨e, he⟩).1 = ⟨f e, he⟩ := Subtype.ext (hH ⟨e, he⟩)
  unfold sheetLift
  rw [← h1]
  change ((H.symm (H ⟨e, he⟩)) : E) = e
  rw [H.symm_apply_apply]

include hH in
/-- Over a preconnected open `U' ⊆ U` inside an evenly covered `U`, with preconnected open
neighbourhoods inside every neighbourhood, small neighbourhoods `V' ⊆ U'` of each point have
restriction `(f_*V)(U') → (f_*V)(V')` an isomorphism. -/
theorem pushforward_res_isIso_of_sheets (V : ModuleCat.{u} k) (hU : IsOpen U) (U' : Opens Y)
    (hU'U : (U' : Set Y) ⊆ U) (hU'c : _root_.IsPreconnected (U' : Set Y))
    (harc : ∀ y ∈ U', ∀ W : Opens Y, y ∈ W → ∃ V' : Opens Y, V' ≤ W ∧ V' ≤ U' ∧ y ∈ V' ∧
      _root_.IsPreconnected (V' : Set Y)) :
    ∀ y ∈ U', ∀ W : Opens Y, y ∈ W → ∃ (V' : Opens Y) (_ : V' ≤ W) (hVU : V' ≤ U'), y ∈ V' ∧
      IsIso (((TopCat.Sheaf.pushforward (ModuleCat.{u} k) f).obj
        (constSheaf E V)).presheaf.map (homOfLE hVU).op) := by
  intro y hy W hyW
  obtain ⟨V', hV'W, hV'U', hyV', hV'c⟩ := harc y hy W hyW
  refine ⟨V', hV'W, hV'U', hyV', ?_⟩
  let A : Opens E := (Opens.map f).obj V'
  let B : Opens E := (Opens.map f).obj U'
  have hAB : A ≤ B := (Opens.map f).monotone hV'U'
  change IsIso ((constSheaf E V).presheaf.map (homOfLE hAB).op)
  rw [ConcreteCategory.isIso_iff_bijective]
  let g : I → U' → E := fun i u => sheetLift f H ⟨u.1, hU'U u.2⟩ i
  have fg : ∀ i u, f (g i u) = u.1 := fun i u => f_sheetLift f H hH _ i
  have hgc : ∀ i, Continuous (g i) := fun i =>
    (continuous_sheetLift f H i).comp (Continuous.subtype_mk continuous_subtype_val _)
  have hyU' : y ∈ U' := hV'U' hyV'
  constructor
  · intro s t e
    refine constSheaf_res_injective V hAB (fun z => ?_) s t e
    have hz : f z.1 ∈ U' := z.2
    let i := (H ⟨z.1, hU'U hz⟩).2
    let gB : U' → B := fun u => ⟨g i u, by show f (g i u) ∈ U'; rw [fg]; exact u.2⟩
    have : PreconnectedSpace U' := Subtype.preconnectedSpace hU'c
    refine ⟨Set.range gB, isPreconnected_range ((hgc i).subtype_mk _),
      ⟨⟨f z.1, hz⟩, Subtype.ext (sheetLift_idx f H hH z.1 _)⟩, gB ⟨y, hyU'⟩, ⟨_, rfl⟩, ?_⟩
    show f (g i ⟨y, hyU'⟩) ∈ V'
    rw [fg]
    exact hyV'
  · intro t
    have hfU : IsOpen (f ⁻¹' U) := hU.preimage f.hom.continuous
    have hopen : ∀ i : I, IsOpen {e : E | ∃ he : f e ∈ U, (H ⟨e, he⟩).2 = i ∧ f e ∈ U'} := by
      intro i
      have : {e : E | ∃ he : f e ∈ U, (H ⟨e, he⟩).2 = i ∧ f e ∈ U'} =
          Subtype.val '' (H ⁻¹' ((Prod.fst ⁻¹' (Subtype.val ⁻¹' (U' : Set Y))) ∩
            (Prod.snd ⁻¹' {i}))) := by
        ext e
        constructor
        · rintro ⟨he, hi, hU'⟩
          exact ⟨⟨e, he⟩, ⟨show (H ⟨e, he⟩).1.1 ∈ U' by rw [hH]; exact hU', hi⟩, rfl⟩
        · rintro ⟨⟨e', he'⟩, ⟨h1, h2⟩, rfl⟩
          exact ⟨he', h2, by rw [← hH]; exact h1⟩
      rw [this]
      exact hfU.isOpenMap_subtype_val _ ((((U'.isOpen.preimage continuous_subtype_val).preimage
        continuous_fst).inter ((isOpen_discrete {i}).preimage continuous_snd)).preimage
          H.continuous)
    let Bs : I → Opens E := fun i => ⟨_, hopen i⟩
    have hdisj : Pairwise fun i j => Bs i ⊓ Bs j = ⊥ := by
      intro i j hij
      refine eq_bot_iff.mpr fun e he => ?_
      obtain ⟨⟨he1, hi, -⟩, ⟨he2, hj, -⟩⟩ := he
      exact (hij (hi.symm.trans hj)).elim
    have hB : ∀ i, Bs i ≤ B := fun i e he => he.2.2
    have hcov : B ≤ iSup Bs := fun e he =>
      Opens.mem_iSup.mpr ⟨(H ⟨e, hU'U he⟩).2, hU'U he, rfl, he⟩
    have hyA : ∀ i, g i ⟨y, hyU'⟩ ∈ A := fun i => by
      show f (g i ⟨y, hyU'⟩) ∈ V'
      rw [fg]
      exact hyV'
    refine constSheaf_res_surjective_cover V Bs hdisj hAB hB hcov t
      (fun i => constValue V t ⟨g i ⟨y, hyU'⟩, hyA i⟩) fun i z hz => ?_
    let gA : V' → A := fun v => ⟨g i ⟨v.1, hV'U' v.2⟩, by
      show f (g i _) ∈ V'; rw [fg]; exact v.2⟩
    have : PreconnectedSpace V' := Subtype.preconnectedSpace hV'c
    have hgA : Continuous gA :=
      ((hgc i).comp (Continuous.subtype_mk continuous_subtype_val _)).subtype_mk _
    obtain ⟨he, hi, -⟩ := hz
    have hzC : z ∈ Set.range gA := ⟨⟨f z.1, z.2⟩, Subtype.ext (by
      show sheetLift f H ⟨f z.1, _⟩ i = z.1
      rw [← hi]
      exact sheetLift_idx f H hH z.1 he)⟩
    exact (constValue_isLocallyConstant V t).apply_eq_of_isPreconnected
      (isPreconnected_range hgA) hzC ⟨⟨y, hyV'⟩, rfl⟩

include hH in
/-- Over a preconnected open `U' ⊆ U` inside an evenly covered `U`, with preconnected open
neighbourhoods inside every neighbourhood, the pushforward of a constant sheaf is constant. -/
theorem pushforward_isConstant_of_sheets (V : ModuleCat.{u} k) (hU : IsOpen U) (U' : Opens Y)
    (hU'U : (U' : Set Y) ⊆ U) (hU'c : _root_.IsPreconnected (U' : Set Y))
    (harc : ∀ y ∈ U', ∀ W : Opens Y, y ∈ W → ∃ V' : Opens Y, V' ≤ W ∧ V' ≤ U' ∧ y ∈ V' ∧
      _root_.IsPreconnected (V' : Set Y)) :
    (U'.sheafRestrict.obj ((TopCat.Sheaf.pushforward (ModuleCat.{u} k) f).obj
      (constSheaf E V))).IsConstant (Opens.grothendieckTopology U') :=
  isConstant_sheafRestrict_of_isIso_res _ U'
    (pushforward_res_isIso_of_sheets f H hH V hU U' hU'U hU'c harc)

include hH in
/-- Over a preconnected `U' ⊆ U`, a section of the constant sheaf over `f⁻¹ U'` is determined by
its values on the sheets, read at the lifts of a point `y ∈ U'`, and every family of values
occurs. -/
theorem sections_sheets_bijective (V : ModuleCat.{u} k) (hU : IsOpen U) (U' : Opens Y)
    (hU'U : (U' : Set Y) ⊆ U) (hU'c : _root_.IsPreconnected (U' : Set Y)) (y : Y) (hy : y ∈ U') :
    Function.Bijective (fun (s : (constSheaf E V).presheaf.obj (op ((Opens.map f).obj U')))
      (i : I) => constValue V s ⟨sheetLift f H ⟨y, hU'U hy⟩ i,
        show f (sheetLift f H ⟨y, hU'U hy⟩ i) ∈ U' by rw [f_sheetLift f H hH]; exact hy⟩) := by
  let B : Opens E := (Opens.map f).obj U'
  let g : I → U' → E := fun i u => sheetLift f H ⟨u.1, hU'U u.2⟩ i
  have fg : ∀ i u, f (g i u) = u.1 := fun i u => f_sheetLift f H hH _ i
  have hgc : ∀ i, Continuous (g i) := fun i =>
    (continuous_sheetLift f H i).comp (Continuous.subtype_mk continuous_subtype_val _)
  have : PreconnectedSpace U' := Subtype.preconnectedSpace hU'c
  let gB : I → U' → B := fun i u => ⟨g i u, by show f (g i u) ∈ U'; rw [fg]; exact u.2⟩
  have hgB : ∀ i, Continuous (gB i) := fun i => (hgc i).subtype_mk _
  have hmem : ∀ z : B, z ∈ Set.range (gB (H ⟨z.1, hU'U z.2⟩).2) := fun z =>
    ⟨⟨f z.1, z.2⟩, Subtype.ext (sheetLift_idx f H hH z.1 _)⟩
  have hval : ∀ (s : (constSheaf E V).presheaf.obj (op B)) (z : B),
      constValue V s z = constValue V s (gB (H ⟨z.1, hU'U z.2⟩).2 ⟨y, hy⟩) := fun s z =>
    (constValue_isLocallyConstant V s).apply_eq_of_isPreconnected
      (isPreconnected_range (hgB _)) (hmem z) ⟨_, rfl⟩
  constructor
  · intro s t e
    refine TopCat.Presheaf.section_ext (constSheaf E V) B s t fun x hx => ?_
    apply (constSheafStalkIso E V x).toLinearEquiv.injective
    change constValue V s ⟨x, hx⟩ = constValue V t ⟨x, hx⟩
    rw [hval s, hval t]
    exact congrFun e _
  · intro a
    let F := constSheaf E V
    have hfU : IsOpen (f ⁻¹' U) := hU.preimage f.hom.continuous
    have hopen : ∀ i : I, IsOpen {e : E | ∃ he : f e ∈ U, (H ⟨e, he⟩).2 = i ∧ f e ∈ U'} := by
      intro i
      have : {e : E | ∃ he : f e ∈ U, (H ⟨e, he⟩).2 = i ∧ f e ∈ U'} =
          Subtype.val '' (H ⁻¹' ((Prod.fst ⁻¹' (Subtype.val ⁻¹' (U' : Set Y))) ∩
            (Prod.snd ⁻¹' {i}))) := by
        ext e
        constructor
        · rintro ⟨he, hi, hU'⟩
          exact ⟨⟨e, he⟩, ⟨show (H ⟨e, he⟩).1.1 ∈ U' by rw [hH]; exact hU', hi⟩, rfl⟩
        · rintro ⟨⟨e', he'⟩, ⟨h1, h2⟩, rfl⟩
          exact ⟨he', h2, by rw [← hH]; exact h1⟩
      rw [this]
      exact hfU.isOpenMap_subtype_val _ ((((U'.isOpen.preimage continuous_subtype_val).preimage
        continuous_fst).inter ((isOpen_discrete {i}).preimage continuous_snd)).preimage
          H.continuous)
    let Bs : I → Opens E := fun i => ⟨_, hopen i⟩
    have hB : ∀ i, Bs i ≤ B := fun i e he => he.2.2
    have hcov : B ≤ iSup Bs := fun e he =>
      Opens.mem_iSup.mpr ⟨(H ⟨e, hU'U he⟩).2, hU'U he, rfl, he⟩
    let sf : ∀ i, F.presheaf.obj (op (Bs i)) :=
      fun i => ((constUnit E V).app (op (Bs i))).hom (a i)
    have hc : TopCat.Presheaf.IsCompatible F.1 Bs sf := by
      intro i j
      by_cases hij : i = j
      · subst hij
        rfl
      · have hbot : Bs i ⊓ Bs j = ⊥ := by
          refine eq_bot_iff.mpr fun e he => ?_
          obtain ⟨⟨he1, hi, -⟩, ⟨he2, hj, -⟩⟩ := he
          exact (hij (hi.symm.trans hj)).elim
        have : Subsingleton (F.presheaf.obj (op (Bs i ⊓ Bs j))) :=
          ModuleCat.subsingleton_of_isZero (F.isTerminalOfEqEmpty hbot).isZero
        exact Subsingleton.elim _ _
    obtain ⟨s, hs, -⟩ :=
      TopCat.Sheaf.existsUnique_gluing' F Bs B (fun i => homOfLE (hB i)) hcov sf hc
    refine ⟨s, funext fun i => ?_⟩
    have hi : g i ⟨y, hy⟩ ∈ Bs i := by
      refine ⟨hU'U (by show f (g i ⟨y, hy⟩) ∈ U'; rw [fg]; exact hy), ?_, ?_⟩
      · have h1 := hH (H.symm (⟨y, hU'U hy⟩, i))
        have h2 : (H (H.symm (⟨y, hU'U hy⟩, i))).2 = i := by rw [H.apply_symm_apply]
        exact h2
      · show f (g i ⟨y, hy⟩) ∈ U'
        rw [fg]; exact hy
    change (constSheafStalkIso E V _).hom.hom (F.presheaf.germ B _ _ s) = a i
    rw [← TopCat.Presheaf.germ_res_apply F.presheaf (homOfLE (hB i)) _ hi, hs i]
    exact constValue_constUnit V (Bs i) (a i) ⟨_, hi⟩

end Sheets

/-- The pushforward `f_*ℚ` of the constant sheaf along the double cover `z ↦ z²` of the circle
is locally constant: over a small arc `U`, `f⁻¹ U` is two disjoint arcs. -/
theorem doubleCoverSheaf_isLocallyConstant : doubleCoverSheaf.IsLocallyConstant := by
  intro y₀
  obtain ⟨hd, U, hy₀U, hU, -, H, hH⟩ := isCoveringMap_circle_sq y₀
  obtain ⟨U', hU'o, hU'c, hy₀U', hU'U⟩ := circle_exists_arc y₀ U hU hy₀U
  refine ⟨⟨U', hU'o⟩, hy₀U', ?_⟩
  exact pushforward_isConstant_of_sheets (k := ℚ) circleSq H hH rat hU ⟨U', hU'o⟩ hU'U hU'c
    fun y hy W hyW => by
      obtain ⟨V, hVo, hVc, hyV, hVsub⟩ :=
        circle_exists_arc y (W ∩ U') (W.isOpen.inter hU'o) ⟨hyW, hy⟩
      exact ⟨⟨V, hVo⟩, fun x hx => (hVsub hx).1, fun x hx => (hVsub hx).2, hyV, hVc⟩

/-- The fibre of `z ↦ z²` over any point of the circle is `{w, w · exp(πi)}` for a square root
`w`, two distinct points. -/
theorem circle_sq_fiber (y₀ : Circle) :
    ∃ w : Circle, (fun z : Circle => z ^ 2) ⁻¹' {y₀} = {w, w * Circle.exp Real.pi} ∧
      w ≠ w * Circle.exp Real.pi := by
  let w := Circle.exp (Complex.arg y₀ / 2)
  have hw : w ^ 2 = y₀ := by
    rw [pow_two, ← Circle.exp_add, add_halves, Circle.exp_arg]
  have hpi : (Circle.exp Real.pi : ℂ) = -1 := by
    rw [Circle.coe_exp, Complex.exp_pi_mul_I]
  refine ⟨w, ?_, ?_⟩
  · ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_insert_iff]
    constructor
    · intro hz
      have h1 : ((z : ℂ) * (w : ℂ)⁻¹) * ((z : ℂ) * (w : ℂ)⁻¹) = 1 := by
        have hw0 : (w : ℂ) ≠ 0 := Circle.coe_ne_zero w
        have : (z : ℂ) ^ 2 = (w : ℂ) ^ 2 := by
          rw [← Circle.coe_pow, ← Circle.coe_pow, hz, hw]
        field_simp
        linear_combination this
      rcases mul_self_eq_one_iff.mp h1 with h | h
      · left
        apply Circle.ext
        have hw0 : (w : ℂ) ≠ 0 := Circle.coe_ne_zero w
        field_simp at h
        exact h
      · right
        apply Circle.ext
        have hw0 : (w : ℂ) ≠ 0 := Circle.coe_ne_zero w
        rw [Circle.coe_mul, hpi]
        field_simp at h
        linear_combination h
    · rintro (rfl | rfl)
      · exact hw
      · apply Circle.ext
        rw [Circle.coe_pow, Circle.coe_mul, hpi, ← hw, Circle.coe_pow]
        ring
  · intro h
    have := congrArg (fun z : Circle => (z : ℂ)) h
    simp only [Circle.coe_mul, hpi] at this
    have hw0 : (w : ℂ) ≠ 0 := Circle.coe_ne_zero w
    have h2 : (2 : ℂ) * w = 0 := by linear_combination this
    simp [hw0] at h2

/-- The stalk of `f_*ℚ` at every point of the circle has dimension 2: the fibre `H⁰(f⁻¹ y)` of
the double cover has two points. -/
theorem doubleCoverSheaf_finrank_stalk (y : circle) :
    Module.finrank ℚ (doubleCoverSheaf.presheaf.stalk y) = 2 := by
  obtain ⟨hd, U, hyU, hU, -, H, hH⟩ := isCoveringMap_circle_sq y
  obtain ⟨U', hU'o, hU'c, hyU', hU'U⟩ := circle_exists_arc y U hU hyU
  let U'' : Opens circle := ⟨U', hU'o⟩
  have harc : ∀ y ∈ U'', ∀ W : Opens circle, y ∈ W → ∃ V' : Opens circle, V' ≤ W ∧ V' ≤ U'' ∧
      y ∈ V' ∧ _root_.IsPreconnected (V' : Set circle) := fun y hy W hyW => by
    obtain ⟨V, hVo, hVc, hyV, hVsub⟩ :=
      circle_exists_arc y (W ∩ U') (W.isOpen.inter hU'o) ⟨hyW, hy⟩
    exact ⟨⟨V, hVo⟩, fun x hx => (hVsub hx).1, fun x hx => (hVsub hx).2, hyV, hVc⟩
  have hiso : IsIso (doubleCoverSheaf.presheaf.germ U'' y hyU') :=
    isIso_germ_of_isIso_res _ U'' y hyU'
      (pushforward_res_isIso_of_sheets (k := ℚ) circleSq H hH rat hU U'' hU'U hU'c harc y hyU')
  have bij := sections_sheets_bijective (k := ℚ) circleSq H hH rat hU U'' hU'U hU'c y hyU'
  let I := (fun z : Circle => z ^ 2) ⁻¹' {y}
  obtain ⟨w, hset, hne⟩ := circle_sq_fiber y
  have hfin : (I : Set Circle).Finite := by
    change ((fun z : Circle => z ^ 2) ⁻¹' {y}).Finite
    rw [hset]
    exact Set.toFinite _
  have : Finite I := hfin.to_subtype
  let _ : Fintype I := Fintype.ofFinite I
  let evL : (constSheaf circle rat).presheaf.obj (op ((Opens.map circleSq).obj U'')) →ₗ[ℚ]
      (I → ℚ) := LinearMap.pi fun i =>
    (constSheafStalkIso circle rat (sheetLift circleSq H ⟨y, hU'U hyU'⟩ i)).hom.hom ∘ₗ
      ((constSheaf circle rat).presheaf.germ ((Opens.map circleSq).obj U'')
        (sheetLift circleSq H ⟨y, hU'U hyU'⟩ i)
        (by show circleSq (sheetLift circleSq H ⟨y, hU'U hyU'⟩ i) ∈ U''
            rw [f_sheetLift circleSq H hH]; exact hyU')).hom
  let ev := LinearEquiv.ofBijective evL bij
  have e1 := (asIso (doubleCoverSheaf.presheaf.germ U'' y hyU')).toLinearEquiv.finrank_eq
  have e2 := ev.finrank_eq
  have e3 : Module.finrank ℚ (I → ℚ) = 2 := by
    rw [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    change ((fun z : Circle => z ^ 2) ⁻¹' {y}).ncard = 2
    rw [hset, Set.ncard_pair hne]
  exact e1.symm.trans (e2.trans e3)

/-- On a preconnected space, evaluation at a point `x₀` of sections of the constant sheaf over
`⊤` is bijective. -/
theorem constSheaf_top_bijective [PreconnectedSpace X] (V : ModuleCat.{u} k) (x₀ : X) :
    Function.Bijective fun s : (constSheaf X V).presheaf.obj (op ⊤) =>
      constValue V s ⟨x₀, trivial⟩ := by
  have : PreconnectedSpace (⊤ : Opens X) :=
    Subtype.preconnectedSpace (by simpa using isPreconnected_univ (α := X))
  constructor
  · intro s t e
    refine TopCat.Presheaf.section_ext (constSheaf X V) ⊤ s t fun x hx => ?_
    apply (constSheafStalkIso X V x).toLinearEquiv.injective
    change constValue V s ⟨x, hx⟩ = constValue V t ⟨x, hx⟩
    rw [(constValue_isLocallyConstant V s).apply_eq_of_isPreconnected isPreconnected_univ
        (Set.mem_univ _) (Set.mem_univ ⟨x₀, trivial⟩),
      (constValue_isLocallyConstant V t).apply_eq_of_isPreconnected isPreconnected_univ
        (Set.mem_univ _) (Set.mem_univ ⟨x₀, trivial⟩)]
    exact e
  · intro v
    exact ⟨_, constValue_constUnit V ⊤ v ⟨x₀, trivial⟩⟩

/-- Evaluation at `x₀` of sections over `⊤` of a constant sheaf on a preconnected space, as a
linear equivalence. -/
def constSheafTopEquiv [PreconnectedSpace X] (V : ModuleCat.{u} k) (x₀ : X) :
    (constSheaf X V).presheaf.obj (op ⊤) ≃ₗ[k] V :=
  LinearEquiv.ofBijective ((constSheafStalkIso X V x₀).hom.hom ∘ₗ
    ((constSheaf X V).presheaf.germ ⊤ x₀ trivial).hom) (constSheaf_top_bijective V x₀)

/-- The circle is connected. -/
local instance circle_preconnected : PreconnectedSpace circle :=
  ⟨by
    have h := (isPreconnected_univ (α := ℝ)).image Circle.exp Circle.exp.continuous.continuousOn
    have hs : Circle.exp '' Set.univ = Set.univ := by
      refine Set.eq_univ_of_forall fun z => ⟨Complex.arg z, trivial, Circle.exp_arg z⟩
    rwa [hs] at h⟩

/-- Separation: `f_*ℚ` is not a constant sheaf. A constant sheaf with value `M` on the connected
circle has global sections `M` and stalks `M`, while `Γ(S¹, f_*ℚ) = Γ(S¹, ℚ)` has dimension 1 and
the stalks of `f_*ℚ` have dimension 2. -/
theorem doubleCoverSheaf_not_isConstant :
    ¬ doubleCoverSheaf.IsConstant (Opens.grothendieckTopology circle) := by
  intro hc
  obtain ⟨M, ⟨i⟩⟩ := hc.mem_essImage
  let y : circle := 1
  let e : M ≅ doubleCoverSheaf.presheaf.stalk y := (constSheafStalkIso circle M y).symm ≪≫
    (TopCat.Presheaf.stalkFunctor _ y).mapIso
      ((sheafToPresheaf (Opens.grothendieckTopology circle) (ModuleCat.{0} ℚ)).mapIso i)
  have h2 : Module.finrank ℚ M = 2 :=
    e.toLinearEquiv.finrank_eq.trans (doubleCoverSheaf_finrank_stalk y)
  let g : (constSheaf circle M).presheaf.obj (op ⊤) ≅ doubleCoverSheaf.presheaf.obj (op ⊤) :=
    ((sheafToPresheaf (Opens.grothendieckTopology circle) (ModuleCat.{0} ℚ)).mapIso i).app
      (op ⊤)
  have hQ : Module.finrank ℚ (doubleCoverSheaf.presheaf.obj (op ⊤)) = 1 :=
    ((constSheafTopEquiv rat y).finrank_eq).trans (Module.finrank_self ℚ)
  have h1 : Module.finrank ℚ M = 1 :=
    (constSheafTopEquiv M y).finrank_eq.symm.trans (g.toLinearEquiv.finrank_eq.trans hQ)
  omega

/-- The constant sheaf `ℚ_{S¹}` on the circle, a locally constant sheaf of `ℚ`-vector spaces.
See more: Costello, Topological conformal field theories and Calabi–Yau categories, §8 (Appendix),
p. 46, where local systems are defined as locally constant sheaves. -/
def circleLocallyConstantSheaf : TopCat.LocallyConstantSheaf ℚ circle :=
  constLocallyConstantSheaf circle rat

/-- The stalk of `ℚ_{S¹}` at `z` is `ℚ`, as a `ℚ`-linear equivalence. -/
def circleStalkEquiv (z : circle) :
    circleLocallyConstantSheaf.sheaf.presheaf.stalk z ≃ₗ[ℚ] ℚ :=
  (constSheafStalkIso circle rat z).toLinearEquiv

/-- First theorem (the fibre of the local system): at every point of the circle the fibre of
`ℚ_{S¹}` is one-dimensional. See Costello, §3, p. 19, on the fibres of a local system. -/
theorem circleLocallyConstantSheaf_first (z : circle) :
    Module.finrank ℚ (circleLocallyConstantSheaf.sheaf.presheaf.stalk z) = 1 :=
  (circleStalkEquiv z).finrank_eq.trans (Module.finrank_self ℚ)

/-- Separation from the zero sheaf: every stalk of `ℚ_{S¹}` is nonzero. -/
theorem circleLocallyConstantSheaf_sep (z : circle) :
    Nontrivial (circleLocallyConstantSheaf.sheaf.presheaf.stalk z) :=
  Module.nontrivial_of_finrank_pos (R := ℚ) (by rw [circleLocallyConstantSheaf_first]; norm_num)

/-- Separation from the point: the circle carrying `ℚ_{S¹}` has two distinct points `1` and
`exp(πi) = -1`. -/
theorem circle_exp_pi_ne_one : Circle.exp Real.pi ≠ 1 := by
  intro h
  have h' := congrArg (fun z : Circle => (z : ℂ)) h
  simp only [Circle.coe_exp, Circle.coe_one] at h'
  rw [Complex.exp_pi_mul_I] at h'
  norm_num at h'

/-- The circle with the constant sheaf `ℚ_{S¹}`, as a space with a local system.
See more: Costello, Topological conformal field theories and Calabi–Yau categories, §8 (Appendix),
pp. 46–47, where spaces with local systems are introduced. -/
def circleWithLocalSystem : TopCat.SpaceWithLocalSystem ℚ :=
  ⟨circle, circleLocallyConstantSheaf⟩

/-- First theorem: the pair is the circle with a local system whose fibre at every point is
one-dimensional (Costello, §3, p. 19, on the fibres of a local system). -/
theorem circleWithLocalSystem_first :
    circleWithLocalSystem.space = circle ∧ ∀ z : circleWithLocalSystem.space,
      Module.finrank ℚ (circleWithLocalSystem.system.sheaf.presheaf.stalk z) = 1 :=
  ⟨rfl, circleLocallyConstantSheaf_first⟩

/-- Separation: the space has two distinct points, and the local system on it has nonzero
stalks (so the pair is neither the point nor the zero local system). -/
theorem circleWithLocalSystem_sep :
    (∃ a b : circleWithLocalSystem.space, a ≠ b) ∧ ∀ z : circleWithLocalSystem.space,
      Nontrivial (circleWithLocalSystem.system.sheaf.presheaf.stalk z) :=
  ⟨⟨(Circle.exp Real.pi : Circle), (1 : Circle), circle_exp_pi_ne_one⟩,
    circleLocallyConstantSheaf_sep⟩

/-- The endomorphism of `(S¹, ℚ_{S¹})` over the squaring map `z ↦ z²`: the morphism
`ℚ_{S¹} → (z ↦ z²)^* ℚ_{S¹}`, the identity of `ℚ` on every stalk.
See more: Costello, Topological conformal field theories and Calabi–Yau categories, §8 (Appendix),
pp. 46–47, where morphisms of spaces with local systems are defined. -/
def circleSqHom : TopCat.SpaceWithLocalSystem.Hom circleWithLocalSystem circleWithLocalSystem :=
  ⟨circleSq, constHomOver rat circleSq⟩

/-- First theorem (spaces with local systems form a category, Costello §8, p. 47): the
composite `circleSqHom ≫ circleSqHom` lies over `z ↦ z⁴`. -/
theorem circleSqHom_first (z : circle) :
    TopCat.SpaceWithLocalSystem.Hom.base
      (CategoryStruct.comp (obj := TopCat.SpaceWithLocalSystem ℚ) circleSqHom circleSqHom) z =
        z ^ 4 := by
  change (z ^ 2) ^ 2 = z ^ 4
  rw [← pow_mul]

/-- Separation from the identity: the base map `z ↦ z²` moves `exp(πi) = -1` to `1`. -/
theorem circleSqHom_sep_base : circleSqHom.base ≠ 𝟙 circle := by
  intro h
  have h1 := congrArg (fun g : circle ⟶ circle => g (Circle.exp Real.pi)) h
  change Circle.exp Real.pi ^ 2 = Circle.exp Real.pi at h1
  rw [pow_two, mul_eq_right] at h1
  exact circle_exp_pi_ne_one h1

/-- Separation from the zero morphism: every stalk map `ℚ_z → ℚ_{z²}` is injective, and its
source is nonzero. -/
theorem circleSqHom_sep_stalk (z : circle) :
    Function.Injective (circleSqHom.toHomOver.stalkMap z) ∧
      circleSqHom.toHomOver.stalkMap z ≠ 0 := by
  have hinj : Function.Injective (circleSqHom.toHomOver.stalkMap z) := by
    change Function.Injective ((constSheafStalkIso circle rat (circleSq z)).inv.hom ∘ₗ
      (constSheafStalkIso circle rat z).hom.hom)
    rw [LinearMap.coe_comp]
    exact (constSheafStalkIso circle rat (circleSq z)).symm.toLinearEquiv.injective.comp
      (circleStalkEquiv z).injective
  refine ⟨hinj, fun h0 => ?_⟩
  have := circleLocallyConstantSheaf_sep z
  obtain ⟨a, ha⟩ := exists_ne (0 : circleLocallyConstantSheaf.sheaf.presheaf.stalk z)
  exact ha (hinj ((LinearMap.congr_fun h0 a).trans (map_zero _).symm))

/-- The double-cover local system `f_*ℚ` on the circle: the pushforward of the constant sheaf
`ℚ` along `f : z ↦ z²`, locally constant since over a small arc `U`, `f⁻¹ U` is two disjoint
arcs. Its fibre at `y` is `H⁰(f⁻¹ y; ℚ) = ℚ²`, and it is not a constant sheaf.
See more: Costello, Topological conformal field theories and Calabi–Yau categories, §8 (Appendix),
p. 46, where local systems are defined as locally constant sheaves.
See more: de Cataldo–Migliorini, The decomposition theorem, perverse sheaves and the topology of
algebraic maps, §1.2 (p. 5), on direct images of constant sheaves under finite covers. -/
def doubleCoverLocallyConstantSheafRow : TopCat.LocallyConstantSheaf ℚ circle :=
  ⟨doubleCoverSheaf, doubleCoverSheaf_isLocallyConstant⟩

/-- First theorem (de Cataldo–Migliorini §1.2, p. 5: the fibre at `y` is `H⁰(f⁻¹(y))`): every
stalk of `f_*ℚ` has dimension 2, the number of points of `f⁻¹(y)`. -/
theorem doubleCoverLocallyConstantSheafRow_first (y : circle) :
    Module.finrank ℚ (doubleCoverLocallyConstantSheafRow.sheaf.presheaf.stalk y) = 2 :=
  doubleCoverSheaf_finrank_stalk y

/-- Separation: `f_*ℚ` is not a constant sheaf (not `ℚ_{S¹}`, not `ℚ²_{S¹}`): its global
sections have dimension 1 and its stalks dimension 2. -/
theorem doubleCoverLocallyConstantSheafRow_sep :
    ¬ doubleCoverLocallyConstantSheafRow.sheaf.IsConstant
      (Opens.grothendieckTopology circle) :=
  doubleCoverSheaf_not_isConstant

/-- The circle with the double-cover local system `f_*ℚ`, `f : z ↦ z²`.
See more: Costello, Topological conformal field theories and Calabi–Yau categories, §8 (Appendix),
pp. 46–47, where spaces with local systems are introduced. -/
def doubleCoverWithLocalSystem : TopCat.SpaceWithLocalSystem ℚ :=
  ⟨circle, doubleCoverLocallyConstantSheafRow⟩

/-- Read-off (the first conjunct is `rfl`; the structure has no clause of its own): the pair is
the circle with a local system whose fibre at every point has
dimension 2 (de Cataldo–Migliorini §1.2, p. 5: the fibre at `y` is `H⁰(f⁻¹(y))`). -/
theorem doubleCoverWithLocalSystem_first :
    doubleCoverWithLocalSystem.space = circle ∧ ∀ y : doubleCoverWithLocalSystem.space,
      Module.finrank ℚ (doubleCoverWithLocalSystem.system.sheaf.presheaf.stalk y) = 2 :=
  ⟨rfl, doubleCoverSheaf_finrank_stalk⟩

/-- Separation: the local system of the pair is not constant, so the pair is not `(S¹, ℚ²)`;
and the space has two distinct points. -/
theorem doubleCoverWithLocalSystem_sep :
    ¬ doubleCoverWithLocalSystem.system.sheaf.IsConstant (Opens.grothendieckTopology circle) ∧
      ∃ a b : doubleCoverWithLocalSystem.space, a ≠ b :=
  ⟨doubleCoverSheaf_not_isConstant,
    ⟨(Circle.exp Real.pi : Circle), (1 : Circle), circle_exp_pi_ne_one⟩⟩

/-- The double-cover local system `f_*ℚ` on the circle as a local system in de Cataldo–Migliorini's
sense: its stalks have dimension 2, so they are finite-dimensional.
See more: de Cataldo–Migliorini, The decomposition theorem, perverse sheaves and the topology of
algebraic maps, §1.5, item 5 (p. 11). The local system is built from the locally constant sheaf
`doubleCoverLocallyConstantSheafRow`; each stalk is finite-dimensional because its rank is
positive.
The example on the same page (p. 11) corresponds here to `doubleCoverTransport.monodromy 1`. -/
def doubleCoverLocalSystem : TopCat.LocalSystem ℚ circle :=
  ⟨doubleCoverLocallyConstantSheafRow, fun y =>
    Module.finite_of_finrank_pos (by rw [doubleCoverLocallyConstantSheafRow_first y]; norm_num)⟩

/-- First theorem (de Cataldo–Migliorini §1.2, p. 5: the fibre at `y` is `H⁰(f⁻¹(y))`): every
stalk of the local system has dimension 2. -/
theorem doubleCoverLocalSystem_first (y : circle) :
    Module.finrank ℚ (doubleCoverLocalSystem.sheaf.presheaf.stalk y) = 2 :=
  doubleCoverSheaf_finrank_stalk y

/-- Separation: the local system is not a constant sheaf (neither `ℚ_{S¹}` nor `ℚ²_{S¹}`). -/
theorem doubleCoverLocalSystem_sep :
    ¬ doubleCoverLocalSystem.sheaf.IsConstant (Opens.grothendieckTopology circle) :=
  doubleCoverSheaf_not_isConstant

/-- On presheaves, the unit `ℚ → f_*ℚ`: a value `v` goes to the constant section `v` over
`f⁻¹ W`. -/
def doubleCoverUnitPre : constPresheaf circle rat ⟶ doubleCoverSheaf.presheaf where
  app W := (constUnit circle rat).app (op ((Opens.map circleSq).obj W.unop))
  naturality W W' g := by
    have := (constUnit circle rat).naturality ((Opens.map circleSq).map g.unop).op
    simp only [Functor.const_obj_map] at this
    exact (Category.id_comp _).trans this

/-- The unit `ℚ_{S¹} → f_*ℚ` of the double cover, a map of sheaves. -/
def doubleCoverUnit : (constSheaf circle rat) ⟶ doubleCoverSheaf :=
  ObjectProperty.homMk (sheafifyLift _ doubleCoverUnitPre doubleCoverSheaf.property)

/-- The morphism `(S¹, ℚ_{S¹}) → (S¹, f_*ℚ)` over the identity given by the unit `ℚ → f_*ℚ`
(on stalks the diagonal `ℚ → ℚ²`).
See more: Costello, Topological conformal field theories and Calabi–Yau categories, §8 (Appendix),
pp. 46–47. There a morphism of spaces with local systems is a map of spaces together with a map
of sheaves over it; here the map of spaces is the identity of the circle and the map of sheaves
is the unit. -/
def doubleCoverUnitHom :
    TopCat.SpaceWithLocalSystem.Hom circleWithLocalSystem doubleCoverWithLocalSystem :=
  ⟨𝟙 circle, TopCat.Sheaf.HomOver.ofHom doubleCoverUnit⟩

/-- Base maps only, true of any morphism over `𝟙` (Costello §8, p. 47): the
composite of `circleSqHom` with the unit lies over `z ↦ z²`. -/
theorem doubleCoverUnitHom_first (z : circle) :
    TopCat.SpaceWithLocalSystem.Hom.base
      (CategoryStruct.comp (obj := TopCat.SpaceWithLocalSystem ℚ) circleSqHom doubleCoverUnitHom)
        z = z ^ 2 :=
  rfl

/-- Separation: no stalk map of the unit is surjective (dimension 1 to dimension 2), so it is
not an isomorphism. -/
theorem doubleCoverUnitHom_sep (y : circle) :
    ¬ Function.Surjective (doubleCoverUnitHom.toHomOver.stalkMap y) := by
  intro hs
  have : Module.Finite ℚ (circleWithLocalSystem.system.sheaf.presheaf.stalk y) :=
    Module.finite_of_finrank_pos (by rw [circleWithLocalSystem_first.2 y]; norm_num)
  have h1 := LinearMap.finrank_range_le (doubleCoverUnitHom.toHomOver.stalkMap y)
  rw [LinearMap.range_eq_top.mpr hs, finrank_top] at h1
  have a := circleLocallyConstantSheaf_first y
  have b := doubleCoverSheaf_finrank_stalk y
  change Module.finrank ℚ (doubleCoverSheaf.presheaf.stalk y) ≤
    Module.finrank ℚ (circleLocallyConstantSheaf.sheaf.presheaf.stalk y) at h1
  omega

/-- The constant section `1` of `ℚ` over the whole circle `⊤`. -/
def circleOne : (constSheaf circle rat).presheaf.obj (op ⊤) :=
  ((constUnit circle rat).app (op ⊤)).hom (1 : ℚ)

/-- The constant section `1` of `ℚ` over the double cover `f⁻¹ ⊤`, a global section of `f_*ℚ`;
at a point `y` it takes the value `1` at both points of `f⁻¹(y)`. -/
def doubleCoverOne : doubleCoverSheaf.presheaf.obj (op ⊤) :=
  ((constUnit circle rat).app (op ((Opens.map circleSq).obj ⊤))).hom (1 : ℚ)

/-- The unit sends the germ of the constant section `1` of `ℚ_{S¹}` at `y` to the germ of the
constant section `1` of `f_*ℚ`, the diagonal vector `(1, 1)` of `H⁰(f⁻¹ y) = ℚ²`. -/
theorem doubleCoverUnitHom_stalkMap_germ (y : circle) :
    doubleCoverUnitHom.toHomOver.stalkMap y
        (((constSheaf circle rat).presheaf.germ ⊤ y trivial).hom circleOne) =
      (doubleCoverSheaf.presheaf.germ ⊤ y trivial).hom doubleCoverOne := by
  have h := toSheafify_sheafifyLift _ doubleCoverUnitPre doubleCoverSheaf.property
  exact (TopCat.Presheaf.stalkFunctor_map_germ_apply ⊤ y trivial
    (sheafifyLift _ doubleCoverUnitPre doubleCoverSheaf.property) circleOne).trans
    (congrArg _ (congrArg (fun g => (g.app (op ⊤)).hom (1 : ℚ)) h))

/-- The germ at `y` of the constant section `1` of `f_*ℚ` is non-zero: `f⁻¹(W)` is non-empty
for every neighbourhood `W` of `y`, and the section has value `1` there. -/
theorem doubleCoverOne_germ_ne_zero (y : circle) :
    (doubleCoverSheaf.presheaf.germ ⊤ y trivial).hom doubleCoverOne ≠ 0 := by
  intro h0
  obtain ⟨W, hyW, i1, i2, e⟩ := doubleCoverSheaf.presheaf.germ_eq (U := ⊤) (V := ⊤) y trivial
    trivial doubleCoverOne 0 (h0.trans (map_zero _).symm)
  rw [map_zero] at e
  obtain ⟨w, hset, -⟩ := circle_sq_fiber y
  have hw : circleSq w ∈ W := by
    have : w ∈ (fun z : Circle => z ^ 2) ⁻¹' {y} := by rw [hset]; exact Set.mem_insert _ _
    change w ^ 2 ∈ W
    rw [show w ^ 2 = y from this]
    exact hyW
  have hn := (constUnit circle rat).naturality ((Opens.map circleSq).map i1).op
  have hr : ((constUnit circle rat).app (op ((Opens.map circleSq).obj W))).hom (1 : ℚ) =
      ((constSheaf circle rat).presheaf.map ((Opens.map circleSq).map i1).op).hom
        doubleCoverOne :=
    congrArg (fun g => g.hom (1 : ℚ)) hn
  have hr' : ((constUnit circle rat).app (op ((Opens.map circleSq).obj W))).hom (1 : ℚ) = 0 :=
    hr.trans e
  have hv := constValue_constUnit rat ((Opens.map circleSq).obj W) (1 : ℚ) ⟨w, hw⟩
  rw [hr'] at hv
  have hz : constValue rat (0 : (constSheaf circle rat).presheaf.obj
      (op ((Opens.map circleSq).obj W))) ⟨w, hw⟩ = 0 := by
    unfold constValue
    rw [map_zero, map_zero]
  exact one_ne_zero (hv.symm.trans hz)

/-- Separation from the zero morphism: every stalk map `ℚ → ℚ²` of the unit is non-zero and
injective (it sends `1` to the diagonal `(1, 1)`), while it is not surjective
(`doubleCoverUnitHom_sep`). -/
theorem doubleCoverUnitHom_sep_injective (y : circle) :
    doubleCoverUnitHom.toHomOver.stalkMap y ≠ 0 ∧
      Function.Injective (doubleCoverUnitHom.toHomOver.stalkMap y) := by
  have hne : doubleCoverUnitHom.toHomOver.stalkMap y ≠ 0 := fun h0 =>
    doubleCoverOne_germ_ne_zero y ((doubleCoverUnitHom_stalkMap_germ y).symm.trans
      (LinearMap.congr_fun h0 _))
  refine ⟨hne, ?_⟩
  have : IsSimpleModule ℚ (circleWithLocalSystem.system.sheaf.presheaf.stalk y) :=
    isSimpleModule_iff_finrank_eq_one.mpr (circleWithLocalSystem_first.2 y)
  rcases eq_bot_or_eq_top (LinearMap.ker (doubleCoverUnitHom.toHomOver.stalkMap y)) with h | h
  · exact LinearMap.ker_eq_bot.mp h
  · exact absurd (LinearMap.ker_eq_top.mp h) hne

end SheavesLocalSystemRouteModels

namespace SheavesLocalSystemRouteModels

open CategoryTheory Limits TopologicalSpace Opposite

variable {k : Type u} [Field k]

/-- The morphism `ℚ_{S¹} → (z ↦ z²)^* ℚ_{S¹}` over the squaring map of the circle: on every
stalk it is the identity of `ℚ`, read through the stalk isomorphisms `ℚ_z ≅ ℚ ≅ ℚ_{z²}`.
Both sheaves are constant and every stalk map is an isomorphism: the degenerate case.
See more: Costello, Topological conformal field theories and Calabi–Yau categories, §8 (Appendix),
p. 47. The term is the morphism of constant sheaves over `z ↦ z²` given by `constHomOver`. -/
noncomputable def circleSqHomOver :
    TopCat.Sheaf.HomOver (constSheaf circle rat) (constSheaf circle rat) circleSq :=
  constHomOver rat circleSq

/-- The morphism `ℚ_{S¹} → (z ↦ z²)^* f_*ℚ` over the squaring map `f : z ↦ z²` of the circle,
from the constant sheaf to the double-cover local system `f_*ℚ`: the morphism over `z ↦ z²` of
the constant sheaf followed by the unit `ℚ → f_*ℚ`. On every stalk it is injective and not onto
(`circleSqUnitHomOver_sep`).
See more: Costello, Topological conformal field theories and Calabi–Yau categories, §8 (Appendix),
p. 47. The term is the composite of `constHomOver rat circleSq` with the unit. -/
noncomputable def circleSqUnitHomOver :
    TopCat.Sheaf.HomOver (constSheaf circle rat) doubleCoverSheaf circleSq :=
  (constHomOver rat circleSq).comp (TopCat.Sheaf.HomOver.ofHom doubleCoverUnit)

/-- Identification: the stalk map of `circleSqUnitHomOver` at `z` is the stalk map of the unit
`ℚ → f_*ℚ` at `z²` after the stalk map `ℚ_z → ℚ_{z²}` over the squaring map. -/
theorem circleSqUnitHomOver_stalkMap (z : circle) :
    circleSqUnitHomOver.stalkMap z =
      (doubleCoverUnitHom.toHomOver.stalkMap (circleSq z)).comp
        (circleSqHom.toHomOver.stalkMap z) :=
  rfl

/-- The morphism `(S¹, ℚ_{S¹}) → (S¹, f_*ℚ)` of spaces with local systems given by the map
`z ↦ z²` and `circleSqUnitHomOver`.
See more: Costello, §8 (Appendix), p. 47, which describes a map `(Y, E) → (Z, F)` of spaces with
local systems as a map of spaces together with a map of sheaves over it; here these are
`circleSq` and `circleSqUnitHomOver`. -/
noncomputable def circleSqUnitHom :
    TopCat.SpaceWithLocalSystem.Hom circleWithLocalSystem doubleCoverWithLocalSystem :=
  ⟨circleSq, circleSqUnitHomOver⟩

/-- Unfolding, both halves by `rfl`; not a first theorem (Costello §8, p. 47: spaces with local
systems form a category, a map being a map `f` and a map `E → f*F`): the morphism over `z ↦ z²`
is the composite in that category of the morphism `(S¹, ℚ) → (S¹, ℚ)` over `z ↦ z²` with the unit
`(S¹, ℚ) → (S¹, f_*ℚ)` over the identity, and it lies over `z ↦ z²`. -/
theorem circleSqUnitHom_first :
    circleSqUnitHom =
        CategoryStruct.comp (obj := TopCat.SpaceWithLocalSystem ℚ) circleSqHom
          doubleCoverUnitHom ∧
      ∀ z : circle, circleSqUnitHom.base z = z ^ 2 :=
  ⟨rfl, fun _ => rfl⟩

/-- Separation: `circleSqUnitHomOver` lies over a map that is not the identity, its target
`f_*ℚ` is not a constant sheaf, and every stalk map `ℚ → ℚ²` is injective, nonzero and not
surjective; so it is neither an identity nor the zero morphism nor an isomorphism on a stalk. -/
theorem circleSqUnitHomOver_sep :
    circleSq ≠ 𝟙 circle ∧
      ¬ doubleCoverSheaf.IsConstant (Opens.grothendieckTopology circle) ∧
      ∀ z : circle, Function.Injective (circleSqUnitHomOver.stalkMap z) ∧
        circleSqUnitHomOver.stalkMap z ≠ 0 ∧
        ¬ Function.Surjective (circleSqUnitHomOver.stalkMap z) := by
  refine ⟨circleSqHom_sep_base, doubleCoverSheaf_not_isConstant, fun z => ?_⟩
  have hinj : Function.Injective (circleSqUnitHomOver.stalkMap z) := by
    exact (doubleCoverUnitHom_sep_injective (circleSq z)).2.comp (circleSqHom_sep_stalk z).1
  refine ⟨hinj, fun h0 => ?_, fun hs => ?_⟩
  · have := circleLocallyConstantSheaf_sep z
    obtain ⟨a, ha⟩ := exists_ne (0 : circleLocallyConstantSheaf.sheaf.presheaf.stalk z)
    exact ha (hinj ((LinearMap.congr_fun h0 a).trans (map_zero _).symm))
  · have : Module.Finite ℚ ((constSheaf circle rat).presheaf.stalk z) :=
      Module.finite_of_finrank_pos ((circleLocallyConstantSheaf_first z).symm ▸ Nat.one_pos)
    have h1 := LinearMap.finrank_range_le (circleSqUnitHomOver.stalkMap z)
    rw [LinearMap.range_eq_top.mpr hs, finrank_top] at h1
    have a := circleLocallyConstantSheaf_first z
    have b := doubleCoverSheaf_finrank_stalk (circleSq z)
    change Module.finrank ℚ (doubleCoverSheaf.presheaf.stalk (circleSq z)) ≤
      Module.finrank ℚ (circleLocallyConstantSheaf.sheaf.presheaf.stalk z) at h1
    omega

/-- Separation of `circleSqUnitHom`, read on its own fields: its base map is not the identity, its
target `f_*ℚ` is not a constant sheaf, and every stalk map `ℚ → ℚ²` is injective, nonzero and not
surjective. -/
theorem circleSqUnitHom_sep :
    circleSqUnitHom.base ≠ 𝟙 circle ∧
      ¬ doubleCoverSheaf.IsConstant (Opens.grothendieckTopology circle) ∧
      ∀ z : circle, Function.Injective (circleSqUnitHom.toHomOver.stalkMap z) ∧
        circleSqUnitHom.toHomOver.stalkMap z ≠ 0 ∧
        ¬ Function.Surjective (circleSqUnitHom.toHomOver.stalkMap z) :=
  circleSqUnitHomOver_sep

/-- The parallel transport of a constant sheaf: along every path class, the identity of `V` read
through the stalk isomorphisms `F_x ≅ V ≅ F_y`. -/
noncomputable def constTransport (X : TopCat.{u}) (V : ModuleCat.{u} k) :
    (constSheaf X V).Transport where
  map {x y} _ := (constSheafStalkIso X V y).inv.hom ∘ₗ (constSheafStalkIso X V x).hom.hom
  map_refl x := by
    ext a
    exact iso_inv_hom_apply (constSheafStalkIso X V x) a
  map_trans {x y z} _ _ := by
    ext a
    simp only [LinearMap.comp_apply]
    rw [iso_hom_inv_apply]
  map_germ U s {x y} hx hy γ hγ := by
    let f : unitInterval → V := fun t =>
      (constSheafStalkIso X V (γ t)).hom.hom (((constSheaf X V).presheaf.germ U _ (hγ t)).hom s)
    have hf : IsLocallyConstant f := by
      rw [IsLocallyConstant.iff_exists_open]
      intro t
      obtain ⟨W, hW, hWU, h⟩ := constSheafStalkIso_germ_locally X V U s (γ t) (hγ t)
      exact ⟨γ ⁻¹' W, W.isOpen.preimage γ.continuous, hW, fun t' ht' => h (γ t') ht'⟩
    have h01 : f 0 = f 1 := hf.eq_const 0 ▸ rfl
    have key : ∀ (a b : X) (ha : a ∈ U) (hb : b ∈ U), a = b →
        (constSheafStalkIso X V a).hom.hom (((constSheaf X V).presheaf.germ U a ha).hom s) =
          (constSheafStalkIso X V b).hom.hom (((constSheaf X V).presheaf.germ U b hb).hom s) := by
      rintro a b ha hb rfl; rfl
    have hxy : (constSheafStalkIso X V x).hom.hom (((constSheaf X V).presheaf.germ U x hx).hom s)
        = (constSheafStalkIso X V y).hom.hom (((constSheaf X V).presheaf.germ U y hy).hom s) :=
      (key _ _ _ _ γ.source.symm).trans (h01.trans (key _ _ _ _ γ.target))
    simp only [LinearMap.comp_apply]
    rw [hxy, iso_inv_hom_apply]

/-- The parallel transport of the constant sheaf `ℚ_{S¹}` on the circle: the identity of `ℚ`
along every path class. Its monodromy is trivial (`circleTransport_monodromy`), so this term is a
degenerate transport.
See more: de Cataldo–Migliorini, The decomposition theorem, perverse sheaves and the topology of
algebraic maps, §1.2 (p. 5, (2)), on parallel transport along paths in a local system. The term
is the transport of a constant sheaf, `constTransport circle rat`. -/
noncomputable def circleTransport : TopCat.Sheaf.Transport (constSheaf circle rat) :=
  constTransport circle rat

/-- The degeneracy of `circleTransport`: its monodromy at every base point is the trivial
representation, since transport does not depend on the path class. -/
theorem circleTransport_monodromy (z : circle) : circleTransport.monodromy z = 1 :=
  (TopCat.Sheaf.Transport.monodromy_eq_one_iff circleTransport z).mpr fun _ _ _ => rfl

/-- The fibre `{w : w² = y}` of the double cover `z ↦ z²` of the circle over `y`. -/
abbrev doubleCoverFiber (y : circle) : Set Circle := (fun z : Circle => z ^ 2) ⁻¹' {y}

/-- A point of the fibre over `y` is sent to `y` by the squaring map. -/
theorem circleSq_fiber (y : circle) (e : doubleCoverFiber y) : circleSq e.1 = y :=
  (e.2 : e.1 ^ 2 = y)

/-- The value at a point `e` of the fibre over `y` of a germ of `f_*ℚ` at `y`: the germ at `e`
of the section of `ℚ` over the preimage, read in `ℚ`. -/
noncomputable def doubleCoverEvalAt (y : circle) (e : doubleCoverFiber y) :
    doubleCoverSheaf.presheaf.stalk y →ₗ[ℚ] ℚ :=
  (constSheafStalkIso circle rat e.1).hom.hom ∘ₗ
    (TopCat.Presheaf.stalkPushforward (ModuleCat.{0} ℚ) circleSq
      (constSheaf circle rat).presheaf e.1).hom ∘ₗ
    (doubleCoverSheaf.presheaf.stalkCongr
      (Inseparable.of_eq (circleSq_fiber y e).symm)).hom.hom

/-- The value at `e` of the germ at `y` of a section `s` of `f_*ℚ` over `W` is the value of `s`
(a section of `ℚ` over `f⁻¹ W`) at `e`. -/
theorem doubleCoverEvalAt_germ (y : circle) (W : Opens circle) (hy : y ∈ W)
    (s : doubleCoverSheaf.presheaf.obj (op W)) (e : doubleCoverFiber y) :
    doubleCoverEvalAt y e ((doubleCoverSheaf.presheaf.germ W y hy).hom s) =
      constValue rat (B := (Opens.map circleSq).obj W) s
        ⟨e.1, show circleSq e.1 ∈ W from (circleSq_fiber y e).symm ▸ hy⟩ := by
  have hfe : circleSq e.1 ∈ W := (circleSq_fiber y e).symm ▸ hy
  have h1 := congrArg (fun g => ModuleCat.Hom.hom g s)
    (TopCat.Presheaf.germ_stalkSpecializes doubleCoverSheaf.presheaf hy
      (Inseparable.of_eq (circleSq_fiber y e).symm).ge)
  have h2 := congrArg (fun g => ModuleCat.Hom.hom g s)
    (TopCat.Presheaf.stalkPushforward_germ (ModuleCat.{0} ℚ) circleSq
      (constSheaf circle rat).presheaf W e.1 hfe)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1
  have h3 : (TopCat.Presheaf.stalkPushforward (ModuleCat.{0} ℚ) circleSq
      (constSheaf circle rat).presheaf e.1).hom
        ((doubleCoverSheaf.presheaf.germ W (circleSq e.1) hfe).hom s) =
      ((constSheaf circle rat).presheaf.germ ((Opens.map circleSq).obj W) e.1 hfe).hom s := h2
  exact congrArg (constSheafStalkIso circle rat e.1).hom.hom
    ((congrArg (TopCat.Presheaf.stalkPushforward (ModuleCat.{0} ℚ) circleSq
      (constSheaf circle rat).presheaf e.1).hom h1).trans h3)

/-- The values of a germ of `f_*ℚ` at `y` at the points of the fibre over `y`. -/
noncomputable def doubleCoverEval (y : circle) :
    doubleCoverSheaf.presheaf.stalk y →ₗ[ℚ] (doubleCoverFiber y → ℚ) :=
  LinearMap.pi (doubleCoverEvalAt y)

/-- The fibre of the double cover is finite (it has two points). -/
theorem doubleCoverFiber_finite (y : circle) : (doubleCoverFiber y).Finite := by
  obtain ⟨w, hset, -⟩ := circle_sq_fiber y
  rw [doubleCoverFiber, hset]
  exact Set.toFinite _

/-- The functions on the fibre over `y` form a `ℚ`-vector space of dimension 2. -/
theorem doubleCoverFiber_finrank (y : circle) :
    Module.finrank ℚ (doubleCoverFiber y → ℚ) = 2 := by
  have : Finite (doubleCoverFiber y) := (doubleCoverFiber_finite y).to_subtype
  let _ : Fintype (doubleCoverFiber y) := Fintype.ofFinite _
  obtain ⟨w, hset, hne⟩ := circle_sq_fiber y
  rw [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
    doubleCoverFiber, hset, Set.ncard_pair hne]

/-- A germ of `f_*ℚ` at `y` is determined by its values on the fibre over `y`. -/
theorem doubleCoverEval_injective (y : circle) : Function.Injective (doubleCoverEval y) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro a ha
  obtain ⟨hd, U, hyU, hU, -, H, hH⟩ := isCoveringMap_circle_sq y
  obtain ⟨U', hU'o, hU'c, hyU', hU'U⟩ := circle_exists_arc y U hU hyU
  let U'' : Opens circle := ⟨U', hU'o⟩
  have harc : ∀ y ∈ U'', ∀ W : Opens circle, y ∈ W → ∃ V' : Opens circle, V' ≤ W ∧ V' ≤ U'' ∧
      y ∈ V' ∧ _root_.IsPreconnected (V' : Set circle) := fun y hy W hyW => by
    obtain ⟨V, hVo, hVc, hyV, hVsub⟩ :=
      circle_exists_arc y (W ∩ U') (W.isOpen.inter hU'o) ⟨hyW, hy⟩
    exact ⟨⟨V, hVo⟩, fun x hx => (hVsub hx).1, fun x hx => (hVsub hx).2, hyV, hVc⟩
  have hiso : IsIso (doubleCoverSheaf.presheaf.germ U'' y hyU') :=
    isIso_germ_of_isIso_res _ U'' y hyU'
      (pushforward_res_isIso_of_sheets (k := ℚ) circleSq H hH rat hU U'' hU'U hU'c harc y hyU')
  have bij := sections_sheets_bijective (k := ℚ) circleSq H hH rat hU U'' hU'U hU'c y hyU'
  obtain ⟨s, rfl⟩ := ((ConcreteCategory.isIso_iff_bijective _).mp hiso).2 a
  have hs : s = 0 := by
    apply bij.1
    funext i
    have hi : sheetLift circleSq H ⟨y, hU'U hyU'⟩ i ∈ doubleCoverFiber y :=
      f_sheetLift circleSq H hH _ i
    have h0 := congrFun ha ⟨_, hi⟩
    change doubleCoverEvalAt y _ _ = 0 at h0
    rw [doubleCoverEvalAt_germ] at h0
    refine h0.trans ?_
    change 0 = (constSheafStalkIso circle rat _).hom.hom
      (((constSheaf circle rat).presheaf.germ _ _ _).hom 0)
    rw [map_zero, map_zero]
  rw [hs, map_zero]

/-- The values on the fibre, as a linear equivalence `F_y ≃ ℚ^{f⁻¹(y)}`. -/
noncomputable def doubleCoverEvalEquiv (y : circle) :
    doubleCoverSheaf.presheaf.stalk y ≃ₗ[ℚ] (doubleCoverFiber y → ℚ) :=
  have : Finite (doubleCoverFiber y) := (doubleCoverFiber_finite y).to_subtype
  have : FiniteDimensional ℚ (doubleCoverSheaf.presheaf.stalk y) :=
    Module.finite_of_finrank_pos ((doubleCoverSheaf_finrank_stalk y).symm ▸ Nat.two_pos)
  LinearEquiv.ofBijective (doubleCoverEval y) ⟨doubleCoverEval_injective y,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      ((doubleCoverSheaf_finrank_stalk y).trans (doubleCoverFiber_finrank y).symm)).mp
      (doubleCoverEval_injective y)⟩

/-- The reverse of a concatenation of path classes is the concatenation of the reverses. -/
theorem quotient_trans_symm {X : Type*} [TopologicalSpace X] {x y z : X}
    (p : Path.Homotopic.Quotient x y) (q : Path.Homotopic.Quotient y z) :
    (p.trans q).symm = q.symm.trans p.symm := by
  obtain ⟨p⟩ := p
  obtain ⟨q⟩ := q
  exact congrArg Path.Homotopic.Quotient.mk (Path.trans_symm p q)

/-- Along a path `γ` inside `U`, the value of a section of `ℚ` over `f⁻¹ U` at a point `e` of the
fibre over the end of `γ` equals its value at the end of the lift of `γ⁻¹` from `e`. -/
theorem constValue_monodromy_symm (U : Opens circle)
    (s : doubleCoverSheaf.presheaf.obj (op U)) {x y : circle} (γ : Path x y)
    (hγ : ∀ t, γ t ∈ U) (e : doubleCoverFiber y) (h₁ : circleSq e.1 ∈ U)
    (h₀ : circleSq (IsCoveringMap.monodromy isCoveringMap_circle_sq
      (Path.Homotopic.Quotient.mk γ).symm e).1 ∈ U) :
    constValue rat (B := (Opens.map circleSq).obj U) s
        ⟨(IsCoveringMap.monodromy isCoveringMap_circle_sq
          (Path.Homotopic.Quotient.mk γ).symm e).1, h₀⟩ =
      constValue rat (B := (Opens.map circleSq).obj U) s ⟨e.1, h₁⟩ := by
  let cov := isCoveringMap_circle_sq
  have he : (γ.symm : C(unitInterval, Circle)) 0 = e.1 ^ 2 :=
    (Path.source γ.symm).trans (e.2 : e.1 ^ 2 = y).symm
  let Γ := IsCoveringMap.liftPath cov (γ.symm : C(unitInterval, Circle)) e.1 he
  have hΓ : ∀ t, circleSq (Γ t) ∈ U := fun t => by
    have := congrFun (IsCoveringMap.liftPath_lifts cov (γ.symm : C(unitInterval, Circle)) e.1
      he) t
    change (Γ t) ^ 2 ∈ U
    rw [show (Γ t) ^ 2 = γ.symm t from this]
    exact hγ _
  let g : unitInterval → (Opens.map circleSq).obj U := fun t => ⟨Γ t, hΓ t⟩
  have hg : Continuous g := (Γ.continuous).subtype_mk _
  have hf := (constValue_isLocallyConstant rat s).comp_continuous hg
  have h01 : constValue rat s (g 1) = constValue rat s (g 0) :=
    congrFun (hf.eq_const 0) 1
  have hg0 : g 0 = ⟨e.1, h₁⟩ := Subtype.ext (IsCoveringMap.liftPath_zero cov _ _ he)
  rw [← hg0, ← h01]
  rfl

/-- The parallel transport of the double-cover local system `f_*ℚ` (`f : z ↦ z²`): along a path
class `γ` from `x` to `y`, a germ at `x`, read as a function on the fibre `f⁻¹(x)`, goes to the
germ at `y` whose value at `e ∈ f⁻¹(y)` is the value at the end of the lift of `γ⁻¹` from `e`.
See more: de Cataldo–Migliorini, The decomposition theorem, perverse sheaves and the topology of
algebraic maps, §1.2 (p. 5, (2)), on parallel transport along paths in a local system. Here it
is computed from the covering-map monodromy of `z ↦ z²` on the fibres. -/
noncomputable def doubleCoverTransport : doubleCoverSheaf.Transport where
  map {x y} γ := (doubleCoverEvalEquiv y).symm.toLinearMap ∘ₗ
    LinearMap.funLeft ℚ ℚ (IsCoveringMap.monodromy isCoveringMap_circle_sq γ.symm) ∘ₗ
      (doubleCoverEvalEquiv x).toLinearMap
  map_refl x := by
    refine LinearMap.ext fun a => ?_
    show (doubleCoverEvalEquiv x).symm (LinearMap.funLeft ℚ ℚ
      (IsCoveringMap.monodromy isCoveringMap_circle_sq (Path.Homotopic.Quotient.refl x))
        (doubleCoverEvalEquiv x a)) = a
    rw [IsCoveringMap.monodromy_refl]
    exact (doubleCoverEvalEquiv x).symm_apply_apply a
  map_trans {x y z} p q := by
    refine LinearMap.ext fun a => ?_
    show (doubleCoverEvalEquiv z).symm (LinearMap.funLeft ℚ ℚ
      (IsCoveringMap.monodromy isCoveringMap_circle_sq (p.trans q).symm)
        (doubleCoverEvalEquiv x a)) =
      (doubleCoverEvalEquiv z).symm (LinearMap.funLeft ℚ ℚ
        (IsCoveringMap.monodromy isCoveringMap_circle_sq q.symm)
          ((doubleCoverEvalEquiv y) ((doubleCoverEvalEquiv y).symm (LinearMap.funLeft ℚ ℚ
            (IsCoveringMap.monodromy isCoveringMap_circle_sq p.symm)
              (doubleCoverEvalEquiv x a)))))
    rw [LinearEquiv.apply_symm_apply, quotient_trans_symm]
    refine congrArg (doubleCoverEvalEquiv z).symm (funext fun e => ?_)
    exact congrArg (doubleCoverEvalEquiv x a)
      (IsCoveringMap.monodromy_trans_apply isCoveringMap_circle_sq q.symm p.symm e)
  map_germ U s {x y} hx hy γ hγ := by
    apply (doubleCoverEvalEquiv y).injective
    show (doubleCoverEvalEquiv y) ((doubleCoverEvalEquiv y).symm (LinearMap.funLeft ℚ ℚ
      (IsCoveringMap.monodromy isCoveringMap_circle_sq (Path.Homotopic.Quotient.mk γ).symm)
        (doubleCoverEvalEquiv x ((doubleCoverSheaf.presheaf.germ U x hx).hom s)))) = _
    rw [LinearEquiv.apply_symm_apply]
    funext e
    exact (doubleCoverEvalAt_germ x U hx s _).trans
      ((constValue_monodromy_symm U s γ hγ e _ _).trans (doubleCoverEvalAt_germ y U hy s e).symm)

/-- The loop `t ↦ exp(2πit)` once around the circle, based at `1`. -/
noncomputable def circleLoop : Path (1 : Circle) 1 where
  toFun t := Circle.exp (2 * Real.pi * t)
  continuous_toFun := Circle.exp.continuous.comp (continuous_const.mul continuous_subtype_val)
  source' := by simp
  target' := by simp

/-- The point `exp(πi) = -1` lies in the fibre of the double cover over `1`. -/
theorem circle_exp_pi_mem_fiber : Circle.exp Real.pi ∈ doubleCoverFiber 1 := by
  show Circle.exp Real.pi ^ 2 = 1
  rw [pow_two, ← Circle.exp_add, ← two_mul, Circle.exp_two_pi]

/-- The point `1` lies in the fibre of the double cover over `1`. -/
theorem circle_one_mem_fiber : (1 : Circle) ∈ doubleCoverFiber 1 := by
  show (1 : Circle) ^ 2 = 1
  rw [one_pow]

/-- The lift of the reversed loop `t ↦ exp(2πi(1 - t))` from `exp(πi)` is
`t ↦ exp(πi(1 - t))`, which ends at `1`. -/
theorem circleLoop_monodromy_symm :
    (IsCoveringMap.monodromy isCoveringMap_circle_sq
      (Path.Homotopic.Quotient.mk circleLoop).symm
        ⟨Circle.exp Real.pi, circle_exp_pi_mem_fiber⟩).1 = 1 := by
  have h0 : (circleLoop.symm : C(unitInterval, Circle)) 0 = Circle.exp Real.pi ^ 2 :=
    (Path.source circleLoop.symm).trans (circle_exp_pi_mem_fiber : _ = _).symm
  let Γ : C(unitInterval, Circle) :=
    ⟨fun t => Circle.exp (Real.pi * (1 - (t : ℝ))), by fun_prop⟩
  have hΓ : Γ = IsCoveringMap.liftPath isCoveringMap_circle_sq
      (circleLoop.symm : C(unitInterval, Circle)) (Circle.exp Real.pi) h0 := by
    refine (IsCoveringMap.eq_liftPath_iff' isCoveringMap_circle_sq (γ_0 := h0)).mpr ⟨?_, ?_⟩
    · funext t
      change Circle.exp (Real.pi * (1 - (t : ℝ))) ^ 2 =
        Circle.exp (2 * Real.pi * ((unitInterval.symm t : unitInterval) : ℝ))
      rw [unitInterval.coe_symm_eq, pow_two, ← Circle.exp_add]
      congr 1
      ring
    · change Circle.exp (Real.pi * (1 - ((0 : unitInterval) : ℝ))) = Circle.exp Real.pi
      simp
  change IsCoveringMap.liftPath isCoveringMap_circle_sq
    (circleLoop.symm : C(unitInterval, Circle)) (Circle.exp Real.pi) h0 1 = 1
  rw [← hΓ]
  change Circle.exp (Real.pi * (1 - ((1 : unitInterval) : ℝ))) = 1
  simp

/-- Identification (the source's first assertion at the term, de Cataldo–Migliorini §1.2 (2):
`f_*ℚ` has a monodromy representation `π₁(S¹, 1) → GL(H⁰(f⁻¹(1)))` on a stalk of dimension 2):
the stalk at `1` has dimension 2, and the class of the loop once around the circle
moves the value at `1` to `-1`: the value at `exp(πi) = -1` of its image of a germ `a` is the value
of `a` at `1`. -/
theorem doubleCoverTransport_first (a : doubleCoverSheaf.presheaf.stalk (1 : Circle)) :
    Module.finrank ℚ (doubleCoverSheaf.presheaf.stalk (1 : Circle)) = 2 ∧
      doubleCoverEvalEquiv 1 (doubleCoverTransport.monodromy 1
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk circleLoop)) a)
          ⟨Circle.exp Real.pi, circle_exp_pi_mem_fiber⟩ =
        doubleCoverEvalEquiv 1 a ⟨1, circle_one_mem_fiber⟩ := by
  refine ⟨doubleCoverSheaf_finrank_stalk 1, ?_⟩
  change doubleCoverEvalEquiv 1 ((doubleCoverEvalEquiv 1).symm (LinearMap.funLeft ℚ ℚ
    (IsCoveringMap.monodromy isCoveringMap_circle_sq (Path.Homotopic.Quotient.mk circleLoop).symm)
      (doubleCoverEvalEquiv 1 a))) _ = _
  rw [LinearEquiv.apply_symm_apply, LinearMap.funLeft_apply]
  exact congrArg (doubleCoverEvalEquiv 1 a) (Subtype.ext circleLoop_monodromy_symm)

/-- Separation from the degenerate transport `circleTransport` of `ℚ_{S¹}` (trivial monodromy):
the monodromy of `doubleCoverTransport` at `1` is not the trivial representation, and `f_*ℚ` is
not a constant sheaf. -/
theorem doubleCoverTransport_sep :
    doubleCoverTransport.monodromy 1 ≠ 1 ∧
      ¬ doubleCoverSheaf.IsConstant (Opens.grothendieckTopology circle) := by
  refine ⟨fun h => ?_, doubleCoverSheaf_not_isConstant⟩
  classical
  let φ : doubleCoverFiber 1 → ℚ := fun e => if e.1 = 1 then 1 else 0
  let γ := FundamentalGroup.fromPath (X := circle) (Path.Homotopic.Quotient.mk circleLoop)
  have hγ : doubleCoverTransport.monodromy 1 γ = LinearMap.id := by
    rw [h]
    rfl
  have h1 := (doubleCoverTransport_first ((doubleCoverEvalEquiv 1).symm φ)).2
  rw [hγ, LinearMap.id_apply, LinearEquiv.apply_symm_apply] at h1
  have l : φ ⟨1, circle_one_mem_fiber⟩ = 1 := if_pos rfl
  have r : φ ⟨Circle.exp Real.pi, circle_exp_pi_mem_fiber⟩ = 0 := if_neg circle_exp_pi_ne_one
  rw [l, r] at h1
  exact zero_ne_one h1

/-- First theorem at `circleSqUnitHomOver` (Costello §8, p. 47: a map `E → f*F`): the germ at `z`
of the constant section `1` of `ℚ_{S¹}` goes to the germ of `f_*ℚ` at `z²` whose value at each
of the two points of the fibre `f⁻¹(z²) = {z, -z}` is `1`. -/
theorem circleSqUnitHomOver_first (z : circle) :
    doubleCoverEval (circleSq z) (circleSqUnitHomOver.stalkMap z
        (((constSheaf circle rat).presheaf.germ ⊤ z trivial).hom circleOne)) = fun _ => 1 := by
  have h1 : circleSqHom.toHomOver.stalkMap z
      (((constSheaf circle rat).presheaf.germ ⊤ z trivial).hom circleOne) =
        ((constSheaf circle rat).presheaf.germ ⊤ (circleSq z) trivial).hom circleOne := by
    apply (constSheafStalkIso circle rat (circleSq z)).toLinearEquiv.injective
    change (constSheafStalkIso circle rat (circleSq z)).hom.hom
        ((constSheafStalkIso circle rat (circleSq z)).inv.hom
          ((constSheafStalkIso circle rat z).hom.hom
            (((constSheaf circle rat).presheaf.germ ⊤ z trivial).hom circleOne))) =
      (constSheafStalkIso circle rat (circleSq z)).hom.hom
        (((constSheaf circle rat).presheaf.germ ⊤ (circleSq z) trivial).hom circleOne)
    rw [iso_hom_inv_apply]
    exact (constSheafStalkIso_germ circle rat ⊤ z trivial 1).trans
      (constSheafStalkIso_germ circle rat ⊤ (circleSq z) trivial 1).symm
  funext e
  change doubleCoverEvalAt (circleSq z) e (doubleCoverUnitHom.toHomOver.stalkMap (circleSq z)
    (circleSqHom.toHomOver.stalkMap z
      (((constSheaf circle rat).presheaf.germ ⊤ z trivial).hom circleOne))) = 1
  rw [h1, doubleCoverUnitHom_stalkMap_germ]
  exact (doubleCoverEvalAt_germ _ ⊤ trivial doubleCoverOne e).trans
    (constValue_constUnit rat _ (1 : ℚ) _)

/-- The lift of the reversed loop `t ↦ exp(2πi(1 - t))` from `1` is `t ↦ exp(πi(2 - t))`, which
ends at `exp(πi) = -1`. -/
theorem circleLoop_monodromy_symm_one :
    (IsCoveringMap.monodromy isCoveringMap_circle_sq
      (Path.Homotopic.Quotient.mk circleLoop).symm
        ⟨1, circle_one_mem_fiber⟩).1 = Circle.exp Real.pi := by
  have h0 : (circleLoop.symm : C(unitInterval, Circle)) 0 = (1 : Circle) ^ 2 :=
    (Path.source circleLoop.symm).trans (circle_one_mem_fiber : _ = _).symm
  let Γ : C(unitInterval, Circle) :=
    ⟨fun t => Circle.exp (Real.pi * (2 - (t : ℝ))), by fun_prop⟩
  have hΓ : Γ = IsCoveringMap.liftPath isCoveringMap_circle_sq
      (circleLoop.symm : C(unitInterval, Circle)) 1 h0 := by
    refine (IsCoveringMap.eq_liftPath_iff' isCoveringMap_circle_sq (γ_0 := h0)).mpr ⟨?_, ?_⟩
    · funext t
      change Circle.exp (Real.pi * (2 - (t : ℝ))) ^ 2 =
        Circle.exp (2 * Real.pi * ((unitInterval.symm t : unitInterval) : ℝ))
      rw [unitInterval.coe_symm_eq, pow_two, ← Circle.exp_add,
        show Real.pi * (2 - (t : ℝ)) + Real.pi * (2 - (t : ℝ)) =
          2 * Real.pi * (1 - (t : ℝ)) + 2 * Real.pi by ring,
        Circle.exp_add, Circle.exp_two_pi, mul_one]
    · change Circle.exp (Real.pi * (2 - ((0 : unitInterval) : ℝ))) = 1
      rw [show Real.pi * (2 - ((0 : unitInterval) : ℝ)) = 2 * Real.pi by simp [mul_comm],
        Circle.exp_two_pi]
  change IsCoveringMap.liftPath isCoveringMap_circle_sq
    (circleLoop.symm : C(unitInterval, Circle)) 1 h0 1 = Circle.exp Real.pi
  rw [← hΓ]
  change Circle.exp (Real.pi * (2 - ((1 : unitInterval) : ℝ))) = Circle.exp Real.pi
  congr 1
  norm_num

/-- The monodromy of `f_*ℚ` exchanges the two sheets (de Cataldo–Migliorini §1.2 (2) at a
two-point fibre): the stalk at `1` has dimension 2, and the class of the loop once around the
circle moves the value at `1` to `-1` and the value at `-1 = exp(πi)` to `1`. -/
theorem doubleCoverTransport_swap (a : doubleCoverSheaf.presheaf.stalk (1 : Circle)) :
    Module.finrank ℚ (doubleCoverSheaf.presheaf.stalk (1 : Circle)) = 2 ∧
      doubleCoverEvalEquiv 1 (doubleCoverTransport.monodromy 1
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk circleLoop)) a)
          ⟨Circle.exp Real.pi, circle_exp_pi_mem_fiber⟩ =
        doubleCoverEvalEquiv 1 a ⟨1, circle_one_mem_fiber⟩ ∧
      doubleCoverEvalEquiv 1 (doubleCoverTransport.monodromy 1
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk circleLoop)) a)
          ⟨1, circle_one_mem_fiber⟩ =
        doubleCoverEvalEquiv 1 a ⟨Circle.exp Real.pi, circle_exp_pi_mem_fiber⟩ := by
  refine ⟨doubleCoverSheaf_finrank_stalk 1, (doubleCoverTransport_first a).2, ?_⟩
  change doubleCoverEvalEquiv 1 ((doubleCoverEvalEquiv 1).symm (LinearMap.funLeft ℚ ℚ
    (IsCoveringMap.monodromy isCoveringMap_circle_sq (Path.Homotopic.Quotient.mk circleLoop).symm)
      (doubleCoverEvalEquiv 1 a))) _ = _
  rw [LinearEquiv.apply_symm_apply, LinearMap.funLeft_apply]
  exact congrArg (doubleCoverEvalEquiv 1 a) (Subtype.ext circleLoop_monodromy_symm_one)

/-- A morphism of spaces with local systems that equals the identity is injective on every
stalk. -/
theorem SpaceWithLocalSystem.Hom.stalkMap_injective_of_eq_id {K : Type u} [Field K]
    {A : TopCat.SpaceWithLocalSystem K} (f : A ⟶ A) (hf : f = 𝟙 A) (z : A.space) :
    Function.Injective (f.toHomOver.stalkMap z) := by
  subst hf
  exact fun _ _ h => h

/-- A statement in Costello's category of spaces with local systems (§8, p. 47): the circle with
`ℚ` and the circle with the double-cover system `f_*ℚ` are not isomorphic, since an inverse
isomorphism would embed a stalk of dimension 2 in a stalk of dimension 1. -/
theorem circleWithLocalSystem_not_iso_doubleCover :
    ¬ Nonempty (circleWithLocalSystem ≅ doubleCoverWithLocalSystem) := by
  rintro ⟨i⟩
  obtain ⟨y⟩ : Nonempty doubleCoverWithLocalSystem.space := ⟨(1 : Circle)⟩
  have hinj := SpaceWithLocalSystem.Hom.stalkMap_injective_of_eq_id (i.inv ≫ i.hom) i.inv_hom_id y
  have hinj' : Function.Injective (i.inv.toHomOver.stalkMap y) :=
    Function.Injective.of_comp (f := i.hom.toHomOver.stalkMap (i.inv.base y)) hinj
  have : Module.Finite ℚ (circleWithLocalSystem.system.sheaf.presheaf.stalk (i.inv.base y)) :=
    Module.finite_of_finrank_pos (by rw [circleWithLocalSystem_first.2 _]; norm_num)
  have h := LinearMap.finrank_le_finrank_of_injective hinj'
  rw [circleWithLocalSystem_first.2 _, doubleCoverWithLocalSystem_first.2 _] at h
  omega

end SheavesLocalSystemRouteModels

namespace TopCat.Sheaf.HomOver

variable {K : Type u} [Field K] {Y : TopCat.{u}} {E E' : Y.Sheaf (ModuleCat.{u} K)}

/-- A morphism over the identity sends every section of `E` to a section of `E'` whose germs are
the images of its germs. Catalogue: qt-def-local-system-locally-constant-sheaf. -/
theorem exists_section_of_id (g : E.HomOver E' (𝟙 Y)) (U : Opens Y)
    (s : E.presheaf.obj (op U)) :
    ∃ t : E'.presheaf.obj (op U), ∀ (y : Y) (hy : y ∈ U),
      E'.presheaf.germ U y hy t = g.stalkMap y (E.presheaf.germ U y hy s) := by
  have loc : ∀ y : U, ∃ (O : Opens Y) (_ : y.1 ∈ O) (iOU : O ⟶ U)
      (t : E'.presheaf.obj (op O)), ∀ (z : Y) (hz : z ∈ O),
        E'.presheaf.germ O z hz t = g.stalkMap z (E.presheaf.germ U z (iOU.le hz) s) := by
    rintro ⟨y, hy⟩
    obtain ⟨V, t, W, hW, h⟩ := g.locallyInduced U s y hy
    obtain ⟨O, hOW, hO, hyO⟩ := mem_nhds_iff.mp hW
    obtain ⟨-, hyV, -⟩ := h y (mem_of_mem_nhds hW)
    refine ⟨U ⊓ V ⊓ ⟨O, hO⟩, ⟨⟨hy, hyV⟩, hyO⟩, homOfLE (inf_le_left.trans inf_le_left),
      E'.presheaf.map (homOfLE (inf_le_left.trans inf_le_right : U ⊓ V ⊓ ⟨O, hO⟩ ≤ V)).op t, ?_⟩
    intro z hz
    obtain ⟨_, _, e⟩ := h z (hOW hz.2)
    exact (Presheaf.germ_res_apply E'.presheaf _ z hz t).trans e.symm
  choose O hyO iOU t ht using loc
  have cover : U ≤ iSup O := fun y hy => Opens.mem_iSup.mpr ⟨⟨y, hy⟩, hyO ⟨y, hy⟩⟩
  have compat : Presheaf.IsCompatible E'.presheaf O t := by
    intro i j
    apply Presheaf.section_ext E'
    intro z hz
    rw [Presheaf.germ_res_apply, Presheaf.germ_res_apply, ht, ht]
  obtain ⟨gl, hgl, -⟩ := E'.existsUnique_gluing' O U iOU cover t compat
  refine ⟨gl, fun y hy => ?_⟩
  have h := ht ⟨y, hy⟩ y (hyO ⟨y, hy⟩)
  rw [← hgl ⟨y, hy⟩, Presheaf.germ_res_apply] at h
  exact h

/-- The section of `E'` attached to a section of `E` by a morphism over the identity.
Catalogue: qt-def-local-system-locally-constant-sheaf. -/
def sectionOfId (g : E.HomOver E' (𝟙 Y)) (U : Opens Y) (s : E.presheaf.obj (op U)) :
    E'.presheaf.obj (op U) :=
  (g.exists_section_of_id U s).choose

/-- The germs of `sectionOfId g U s` are the images of the germs of `s`.
Catalogue: qt-def-local-system-locally-constant-sheaf. -/
theorem germ_sectionOfId (g : E.HomOver E' (𝟙 Y)) (U : Opens Y) (s : E.presheaf.obj (op U))
    (y : Y) (hy : y ∈ U) :
    E'.presheaf.germ U y hy (g.sectionOfId U s) = g.stalkMap y (E.presheaf.germ U y hy s) :=
  (g.exists_section_of_id U s).choose_spec y hy

/-- A section with the germs of `sectionOfId g U s` is that section.
Catalogue: qt-def-local-system-locally-constant-sheaf. -/
theorem eq_sectionOfId (g : E.HomOver E' (𝟙 Y)) (U : Opens Y) (s : E.presheaf.obj (op U))
    (t : E'.presheaf.obj (op U))
    (ht : ∀ (y : Y) (hy : y ∈ U),
      E'.presheaf.germ U y hy t = g.stalkMap y (E.presheaf.germ U y hy s)) :
    t = g.sectionOfId U s :=
  Presheaf.section_ext E' U _ _ fun y hy => (ht y hy).trans (g.germ_sectionOfId U s y hy).symm

/-- The sheaf map `E ⟶ E'` of a morphism over the identity, sending a section to the section
with the image germs. Catalogue: qt-def-local-system-locally-constant-sheaf. -/
def toHom (g : E.HomOver E' (𝟙 Y)) : E ⟶ E' :=
  ⟨{ app := fun U => ModuleCat.ofHom
        { toFun := g.sectionOfId U.unop
          map_add' := fun s s' => (g.eq_sectionOfId _ _ _ fun y hy => by
            rw [map_add, map_add, map_add, germ_sectionOfId, germ_sectionOfId]; rfl).symm
          map_smul' := fun c s => (g.eq_sectionOfId _ _ _ fun y hy => by
            rw [map_smul, map_smul, map_smul, germ_sectionOfId]; rfl).symm }
     naturality := fun U V i => by
        ext s
        refine (g.eq_sectionOfId _ _ _ fun y hy => ?_).symm
        change E'.presheaf.germ V.unop y hy (E'.presheaf.map i (g.sectionOfId U.unop s)) = _
        rw [Presheaf.germ_res_apply', germ_sectionOfId]
        exact congrArg (g.stalkMap y) (Presheaf.germ_res_apply' E.presheaf i y hy s).symm }⟩

/-- The germs of `toHom g` applied to a section are the images of its germs.
Catalogue: qt-def-local-system-locally-constant-sheaf. -/
theorem germ_toHom (g : E.HomOver E' (𝟙 Y)) (U : Opens Y) (s : E.presheaf.obj (op U))
    (y : Y) (hy : y ∈ U) :
    E'.presheaf.germ U y hy ((sheafToPresheaf _ _).map g.toHom |>.app (op U) s) =
      g.stalkMap y (E.presheaf.germ U y hy s) :=
  g.germ_sectionOfId U s y hy

/-- Morphisms `E → (𝟙 Y)*E'` over the identity are exactly the sheaf maps `E ⟶ E'`: the map
`ofHom` is an equivalence, inverted by `toHom`. Catches a `HomOver` over the identity that admits
stalk maps not induced by any sheaf map, or that identifies distinct sheaf maps.
Catalogue: qt-def-local-system-locally-constant-sheaf. -/
def equivOfId : E.HomOver E' (𝟙 Y) ≃ (E ⟶ E') where
  toFun := toHom
  invFun := ofHom
  left_inv g := by
    obtain ⟨m, hm⟩ := g
    have : (ofHom (toHom ⟨m, hm⟩)).stalkMap = m := by
      funext y
      ext x
      obtain ⟨U, hy, s, rfl⟩ := E.presheaf.exists_germ_eq x
      exact (Presheaf.stalkFunctor_map_germ_apply U y hy _ s).trans (germ_toHom ⟨m, hm⟩ U s y hy)
    change (⟨_, _⟩ : E.HomOver E' (𝟙 Y)) = ⟨m, hm⟩
    congr
  right_inv φ := by
    refine CategoryTheory.Sheaf.hom_ext (NatTrans.ext (funext fun U => ?_))
    ext s
    exact (eq_sectionOfId _ _ _ _ fun y hy =>
      (Presheaf.stalkFunctor_map_germ_apply U.unop y hy _ s).symm).symm

end TopCat.Sheaf.HomOver

namespace TopCat.Sheaf

variable {K : Type u} [Field K] {Y Y' : TopCat.{u}}

/-- The comparison `E'_{f y} → (f*E')_y` on stalks, through the unit `E' → f_* f*E'` of the
pullback adjunction. Catalogue: qt-def-local-system-locally-constant-sheaf. -/
def pullbackStalkMap (f : Y ⟶ Y') (E' : Y'.Sheaf (ModuleCat.{u} K)) (y : Y) :
    E'.presheaf.stalk (f y) ⟶ ((Sheaf.pullback (ModuleCat.{u} K) f).obj E').presheaf.stalk y :=
  (Presheaf.stalkFunctor _ (f y)).map
      ((pullbackPushforwardAdjunction (ModuleCat.{u} K) f).unit.app E').hom ≫
    Presheaf.stalkPushforward _ f _ y

/-- The comparison sends the germ of `t` at `f y` to the germ at `y` of its pullback.
Catalogue: qt-def-local-system-locally-constant-sheaf. -/
@[reassoc]
theorem germ_pullbackStalkMap (f : Y ⟶ Y') (E' : Y'.Sheaf (ModuleCat.{u} K)) (y : Y)
    (V : Opens Y') (hV : f y ∈ V) :
    E'.presheaf.germ V (f y) hV ≫ pullbackStalkMap f E' y =
      ((pullbackPushforwardAdjunction (ModuleCat.{u} K) f).unit.app E').hom.app (op V) ≫
        ((Sheaf.pullback (ModuleCat.{u} K) f).obj E').presheaf.germ ((Opens.map f).obj V) y hV := by
  unfold pullbackStalkMap
  erw [Presheaf.stalkFunctor_map_germ_assoc, Presheaf.stalkPushforward_germ]
  rfl

/-- The unit of the pullback adjunction, followed by the comparison isomorphism with the
constructed pullback, is the presheaf unit followed by sheafification.
Catalogue: qt-def-local-system-locally-constant-sheaf. -/
@[reassoc]
theorem unit_pullbackIso_app (f : Y ⟶ Y') (E' : Y'.Sheaf (ModuleCat.{u} K)) (V : Opens Y') :
    ((pullbackPushforwardAdjunction (ModuleCat.{u} K) f).unit.app E').hom.app (op V) ≫
        ((Sheaf.pullbackIso (ModuleCat.{u} K) f).hom.app E').hom.app (op ((Opens.map f).obj V)) =
      ((Presheaf.pullbackPushforwardAdjunction _ f).unit.app E'.presheaf).app (op V) ≫
        (CategoryTheory.toSheafify (Opens.grothendieckTopology Y)
          ((Presheaf.pullback _ f).obj E'.presheaf)).app (op ((Opens.map f).obj V)) := by
  have h := Adjunction.unit_leftAdjointUniq_hom_app
    (pullbackPushforwardAdjunction (ModuleCat.{u} K) f)
    (Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (Opens.map f)
      (ModuleCat.{u} K) (Opens.grothendieckTopology Y') (Opens.grothendieckTopology Y)) E'
  have h' := congrArg (fun φ => ((sheafToPresheaf _ _).map φ).app (op V)) h
  simp only [Functor.sheafPullbackConstruction.sheafAdjunctionContinuous] at h'
  exact h'

/-- The comparison followed by the stalk map of the comparison isomorphism with the constructed
pullback is Mathlib's stalk isomorphism followed by the stalk map of sheafification.
Catalogue: qt-def-local-system-locally-constant-sheaf. -/
theorem pullbackStalkMap_comp (f : Y ⟶ Y') (E' : Y'.Sheaf (ModuleCat.{u} K)) (y : Y) :
    pullbackStalkMap f E' y ≫ (Presheaf.stalkFunctor _ y).map
        ((Sheaf.pullbackIso (ModuleCat.{u} K) f).hom.app E').hom =
      (Presheaf.stalkPullbackIso _ f E'.presheaf y).hom ≫ (Presheaf.stalkFunctor _ y).map
        (CategoryTheory.toSheafify (Opens.grothendieckTopology Y)
          ((Presheaf.pullback _ f).obj E'.presheaf)) := by
  refine Presheaf.stalk_hom_ext _ fun V hV => ?_
  erw [germ_pullbackStalkMap_assoc, Presheaf.germ_stalkPullbackHom_assoc,
    Presheaf.stalkFunctor_map_germ]
  erw [Category.assoc, Presheaf.stalkFunctor_map_germ]
  exact unit_pullbackIso_app_assoc f E' V _

/-- The comparison `E'_{f y} → (f*E')_y` is an isomorphism.
Catalogue: qt-def-local-system-locally-constant-sheaf. -/
theorem isIso_pullbackStalkMap (f : Y ⟶ Y') (E' : Y'.Sheaf (ModuleCat.{u} K)) (y : Y) :
    IsIso (pullbackStalkMap f E' y) := by
  have h1 : IsIso ((Presheaf.stalkFunctor _ y).map
      (CategoryTheory.toSheafify (Opens.grothendieckTopology Y)
        ((Presheaf.pullback _ f).obj E'.presheaf))) :=
    Presheaf.stalkFunctor_map_unit_toSheafify_isIso _ _ _
  have h2 : IsIso ((Presheaf.stalkFunctor _ y).map
      ((Sheaf.pullbackIso (ModuleCat.{u} K) f).hom.app E').hom) :=
    Iso.isIso_hom ((Presheaf.stalkFunctor _ y).mapIso
      ((sheafToPresheaf _ _).mapIso ((Sheaf.pullbackIso (ModuleCat.{u} K) f).app E')))
  have h3 : IsIso ((Presheaf.stalkPullbackIso _ f E'.presheaf y).hom ≫
      (Presheaf.stalkFunctor _ y).map (CategoryTheory.toSheafify (Opens.grothendieckTopology Y)
        ((Presheaf.pullback _ f).obj E'.presheaf))) :=
    IsIso.comp_isIso' (Iso.isIso_hom _) h1
  have h4 : IsIso (pullbackStalkMap f E' y ≫ (Presheaf.stalkFunctor _ y).map
      ((Sheaf.pullbackIso (ModuleCat.{u} K) f).hom.app E').hom) := by
    rw [pullbackStalkMap_comp]
    exact h3
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ h2 h4

/-- The stalk of the pullback `f*E'` at `y` is the stalk of `E'` at `f y`.
Catalogue: qt-def-local-system-locally-constant-sheaf. -/
def pullbackStalkIso (f : Y ⟶ Y') (E' : Y'.Sheaf (ModuleCat.{u} K)) (y : Y) :
    ((Sheaf.pullback (ModuleCat.{u} K) f).obj E').presheaf.stalk y ≅ E'.presheaf.stalk (f y) :=
  (@asIso _ _ _ _ (pullbackStalkMap f E' y) (isIso_pullbackStalkMap f E' y)).symm

/-- The inverse of `pullbackStalkIso` sends the germ of `t` at `f y` to the germ at `y` of the
pullback of `t`. Catalogue: qt-def-local-system-locally-constant-sheaf. -/
theorem pullbackStalkIso_inv_germ (f : Y ⟶ Y') (E' : Y'.Sheaf (ModuleCat.{u} K)) (y : Y)
    (V : Opens Y') (hV : f y ∈ V) (t : E'.presheaf.obj (op V)) :
    (pullbackStalkIso f E' y).inv (E'.presheaf.germ V (f y) hV t) =
      ((Sheaf.pullback (ModuleCat.{u} K) f).obj E').presheaf.germ ((Opens.map f).obj V) y hV
        (((pullbackPushforwardAdjunction (ModuleCat.{u} K) f).unit.app E').hom.app (op V) t) :=
  ConcreteCategory.congr_hom (germ_pullbackStalkMap f E' y V hV) t

namespace HomOver

variable {E : Y.Sheaf (ModuleCat.{u} K)} {E' : Y'.Sheaf (ModuleCat.{u} K)}

/-- A morphism over `f` into `E'` gives a morphism over the identity into `f*E'`, by the
stalk-of-pullback isomorphism. Catalogue: qt-def-local-system-locally-constant-sheaf. -/
def toPullback {f : Y ⟶ Y'} (g : E.HomOver E' f) :
    E.HomOver ((Sheaf.pullback (ModuleCat.{u} K) f).obj E') (𝟙 Y) where
  stalkMap y := (pullbackStalkIso f E' y).inv.hom ∘ₗ g.stalkMap y
  locallyInduced U s y hy := by
    obtain ⟨V, t, W, hW, h⟩ := g.locallyInduced U s y hy
    refine ⟨(Opens.map f).obj V,
      ((pullbackPushforwardAdjunction (ModuleCat.{u} K) f).unit.app E').hom.app (op V) t, W, hW,
      fun y' hy' => ?_⟩
    obtain ⟨hy'U, hV, e⟩ := h y' hy'
    refine ⟨hy'U, hV, ?_⟩
    exact (congrArg (fun x => (pullbackStalkIso f E' y').inv x) e).trans
      (pullbackStalkIso_inv_germ f E' y' V hV t)

/-- A morphism over the identity into `f*E'` gives a morphism over `f` into `E'`, by the
stalk-of-pullback isomorphism. Catalogue: qt-def-local-system-locally-constant-sheaf. -/
def ofPullback {f : Y ⟶ Y'}
    (g : E.HomOver ((Sheaf.pullback (ModuleCat.{u} K) f).obj E') (𝟙 Y)) : E.HomOver E' f where
  stalkMap y := (pullbackStalkIso f E' y).hom.hom ∘ₗ g.stalkMap y
  locallyInduced U s y hy := by
    obtain ⟨V', t', W, hW, h⟩ := g.locallyInduced U s y hy
    obtain ⟨-, hyV', -⟩ := h y (mem_of_mem_nhds hW)
    obtain ⟨V, hfyV, t, ht⟩ := E'.presheaf.exists_germ_eq ((pullbackStalkIso f E' y).hom
      (((Sheaf.pullback (ModuleCat.{u} K) f).obj E').presheaf.germ V' y hyV' t'))
    have hgerm : ((Sheaf.pullback (ModuleCat.{u} K) f).obj E').presheaf.germ V' y hyV' t' =
        ((Sheaf.pullback (ModuleCat.{u} K) f).obj E').presheaf.germ ((Opens.map f).obj V) y hfyV
          (((pullbackPushforwardAdjunction (ModuleCat.{u} K) f).unit.app E').hom.app (op V) t) :=
      ((Iso.hom_inv_id_apply (pullbackStalkIso f E' y) _).symm.trans
        (congrArg (pullbackStalkIso f E' y).inv ht.symm)).trans
        (pullbackStalkIso_inv_germ f E' y V hfyV t)
    obtain ⟨W₀, hyW₀, i₁, i₂, e₀⟩ :=
      ((Sheaf.pullback (ModuleCat.{u} K) f).obj E').presheaf.germ_eq y hyV' hfyV t' _ hgerm
    refine ⟨V, t, W ∩ W₀, Filter.inter_mem hW (W₀.isOpen.mem_nhds hyW₀), fun y' hy' => ?_⟩
    obtain ⟨hy'U, hy'V', e⟩ := h y' hy'.1
    refine ⟨hy'U, i₂.le hy'.2, ?_⟩
    have hy'' : ((Sheaf.pullback (ModuleCat.{u} K) f).obj E').presheaf.germ V' y' hy'V' t' =
        ((Sheaf.pullback (ModuleCat.{u} K) f).obj E').presheaf.germ ((Opens.map f).obj V) y'
          (i₂.le hy'.2)
          (((pullbackPushforwardAdjunction (ModuleCat.{u} K) f).unit.app E').hom.app (op V) t) :=
      (Presheaf.germ_res_apply _ i₁ y' hy'.2 t').symm.trans
        ((congrArg _ e₀).trans (Presheaf.germ_res_apply _ i₂ y' hy'.2 _))
    refine (congrArg (fun x => (pullbackStalkIso f E' y').hom x) e).trans ?_
    exact (congrArg (pullbackStalkIso f E' y').hom hy'').trans
      ((congrArg (pullbackStalkIso f E' y').hom
        (pullbackStalkIso_inv_germ f E' y' V (i₂.le hy'.2) t).symm).trans
        (Iso.inv_hom_id_apply (pullbackStalkIso f E' y') _))

/-- Morphisms over `f` into `E'` are the morphisms over the identity into `f*E'`.
Catalogue: qt-def-local-system-locally-constant-sheaf. -/
def equivPullbackId (f : Y ⟶ Y') :
    E.HomOver E' f ≃ E.HomOver ((Sheaf.pullback (ModuleCat.{u} K) f).obj E') (𝟙 Y) where
  toFun := toPullback
  invFun := ofPullback
  left_inv g := by
    obtain ⟨m, hm⟩ := g
    have : (ofPullback (toPullback ⟨m, hm⟩)).stalkMap = m := by
      funext y
      ext x
      exact Iso.inv_hom_id_apply (pullbackStalkIso f E' y) (m y x)
    change (⟨_, _⟩ : E.HomOver E' f) = ⟨m, hm⟩
    congr
  right_inv g := by
    obtain ⟨m, hm⟩ := g
    have : (toPullback (ofPullback (f := f) ⟨m, hm⟩)).stalkMap = m := by
      funext y
      ext x
      exact Iso.hom_inv_id_apply (pullbackStalkIso f E' y) (m y x)
    change (⟨_, _⟩ : E.HomOver _ (𝟙 Y)) = ⟨m, hm⟩
    congr

/-- Morphisms `E → f*E'` over `f`, given stalkwise with germs locally induced, are in bijection
with the sheaf maps `E ⟶ f*E'`. Catches a `HomOver` that admits stalk maps not coming from a
morphism into the pullback, or that identifies distinct ones.
Catalogue: qt-def-local-system-locally-constant-sheaf. -/
def equivPullback (f : Y ⟶ Y') :
    E.HomOver E' f ≃ (E ⟶ (Sheaf.pullback (ModuleCat.{u} K) f).obj E') :=
  (equivPullbackId f).trans equivOfId

/-- The stalk maps of the morphism over `f` attached to a sheaf map `φ : E ⟶ f*E'` are the stalk
maps of `φ` followed by the stalk-of-pullback isomorphism.
Catalogue: qt-def-local-system-locally-constant-sheaf. -/
theorem equivPullback_symm_stalkMap (f : Y ⟶ Y')
    (φ : E ⟶ (Sheaf.pullback (ModuleCat.{u} K) f).obj E') (y : Y) :
    ((equivPullback f).symm φ).stalkMap y =
      ((Presheaf.stalkFunctor _ y).map ((sheafToPresheaf _ _).map φ) ≫
        (pullbackStalkIso f E' y).hom).hom :=
  rfl

end HomOver

end TopCat.Sheaf

namespace TopCat.SpaceWithLocalSystem.Hom

variable {K : Type u} [Field K]

/-- A morphism of spaces with local systems is a pair `(f, E → f*F)` of a map and a sheaf map
into the pullback, through `Sheaf.HomOver.equivPullback`.
Catalogue: qt-def-local-system-locally-constant-sheaf. -/
def equivSigma (A B : SpaceWithLocalSystem K) :
    SpaceWithLocalSystem.Hom A B ≃ Σ f : A.space ⟶ B.space,
      (A.system.sheaf ⟶ (Sheaf.pullback (ModuleCat.{u} K) f).obj B.system.sheaf) where
  toFun h := ⟨h.base, Sheaf.HomOver.equivPullback h.base h.toHomOver⟩
  invFun p := ⟨p.1, (Sheaf.HomOver.equivPullback p.1).symm p.2⟩
  left_inv h := by
    obtain ⟨b, g⟩ := h
    simp
  right_inv p := by
    obtain ⟨b, φ⟩ := p
    simp

/-- The first component of `equivSigma` is the underlying map.
Catalogue: qt-def-local-system-locally-constant-sheaf. -/
theorem equivSigma_fst {A B : SpaceWithLocalSystem K} (h : SpaceWithLocalSystem.Hom A B) :
    (equivSigma A B h).1 = h.base :=
  rfl

end TopCat.SpaceWithLocalSystem.Hom

namespace TopCat.Sheaf

variable {K : Type u} [Field K] {Y : TopCat.{u}}

/-- The unit `E → (𝟙 Y)_* (𝟙 Y)*E` of the pullback adjunction along the identity, read as a map
`E → (𝟙 Y)*E` (the pushforward along the identity is the identity).
Catalogue: qt-def-local-system-locally-constant-sheaf. -/
def pullbackIdUnit (Y : TopCat.{u}) :
    𝟭 (Y.Sheaf (ModuleCat.{u} K)) ⟶ Sheaf.pullback (ModuleCat.{u} K) (𝟙 Y) where
  app E := (pullbackPushforwardAdjunction (ModuleCat.{u} K) (𝟙 Y)).unit.app E
  naturality _ _ φ := (pullbackPushforwardAdjunction (ModuleCat.{u} K) (𝟙 Y)).unit.naturality φ

/-- On stalks, the unit along the identity is the comparison map `pullbackStalkMap`.
Catalogue: qt-def-local-system-locally-constant-sheaf. -/
theorem stalkMap_pullbackIdUnit (E : Y.Sheaf (ModuleCat.{u} K)) (y : Y) :
    (Presheaf.stalkFunctor _ y).map ((sheafToPresheaf _ _).map ((pullbackIdUnit Y).app E)) =
      pullbackStalkMap (𝟙 Y) E y := by
  refine Presheaf.stalk_hom_ext _ fun U hU => ?_
  exact (Presheaf.stalkFunctor_map_germ U y hU _).trans (germ_pullbackStalkMap (𝟙 Y) E y U hU).symm

/-- The unit along the identity is an isomorphism at every sheaf.
Catalogue: qt-def-local-system-locally-constant-sheaf. -/
theorem isIso_pullbackIdUnit_app (E : Y.Sheaf (ModuleCat.{u} K)) :
    IsIso ((pullbackIdUnit Y).app E) := by
  have : ∀ y : Y, IsIso ((Presheaf.stalkFunctor _ y).map ((pullbackIdUnit Y).app E).hom) :=
    fun y => by
      change IsIso ((Presheaf.stalkFunctor _ y).map
        ((sheafToPresheaf _ _).map ((pullbackIdUnit Y).app E)))
      rw [stalkMap_pullbackIdUnit]
      exact isIso_pullbackStalkMap (𝟙 Y) E y
  exact Presheaf.isIso_of_stalkFunctor_map_iso _

/-- The pullback along the identity is the identity, `(𝟙 Y)*E ≅ E`: the inverse of the unit of
the pullback adjunction along `𝟙 Y`. Catalogue: qt-def-local-system-locally-constant-sheaf. -/
def pullbackId (Y : TopCat.{u}) :
    Sheaf.pullback (ModuleCat.{u} K) (𝟙 Y) ≅ 𝟭 (Y.Sheaf (ModuleCat.{u} K)) :=
  (NatIso.ofComponents
    (fun E => @asIso _ _ _ _ ((pullbackIdUnit Y).app E) (isIso_pullbackIdUnit_app E))
    (fun φ => (pullbackIdUnit Y).naturality φ)).symm

/-- The identity morphism over `𝟙 Y` corresponds to the inverse of `pullbackId`, the map
`E → (𝟙 Y)*E`: the identity of the category of spaces with local systems is the pullback one.
Catalogue: qt-def-local-system-locally-constant-sheaf. -/
theorem HomOver.equivPullback_id (E : Y.Sheaf (ModuleCat.{u} K)) :
    HomOver.equivPullback (𝟙 Y) (HomOver.id E) = (pullbackId Y).inv.app E := by
  rw [← Equiv.eq_symm_apply]
  have ext : ∀ a b : E.HomOver E (𝟙 Y), a.stalkMap = b.stalkMap → a = b := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ h
    cases h
    rfl
  refine ext _ _ (funext fun y => ?_)
  rw [HomOver.equivPullback_symm_stalkMap]
  change LinearMap.id = ((Presheaf.stalkFunctor _ y).map ((sheafToPresheaf _ _).map
    ((pullbackIdUnit Y).app E)) ≫ (pullbackStalkIso (𝟙 Y) E y).hom).hom
  rw [stalkMap_pullbackIdUnit]
  change LinearMap.id = ((pullbackStalkIso (𝟙 Y) E y).inv ≫ (pullbackStalkIso (𝟙 Y) E y).hom).hom
  rw [Iso.inv_hom_id]
  rfl

end TopCat.Sheaf

namespace TopCat.Sheaf

variable {K : Type u} [Field K] {Y Y' Y'' : TopCat.{u}}

/-- The stalk map of `toHom g` is the stalk map of `g`.
Catalogue: qt-def-local-system-locally-constant-sheaf. -/
theorem HomOver.stalkMap_toHom {E E' : Y.Sheaf (ModuleCat.{u} K)} (g : E.HomOver E' (𝟙 Y))
    (y : Y) :
    ((Presheaf.stalkFunctor _ y).map ((sheafToPresheaf _ _).map g.toHom)).hom = g.stalkMap y := by
  ext x
  obtain ⟨U, hy, s, rfl⟩ := E.presheaf.exists_germ_eq x
  exact (Presheaf.stalkFunctor_map_germ_apply U y hy _ s).trans (g.germ_toHom U s y hy)

/-- The comparison `pullbackStalkMap` is natural in the sheaf.
Catalogue: qt-def-local-system-locally-constant-sheaf. -/
theorem pullbackStalkMap_naturality (f : Y ⟶ Y') {E' G' : Y'.Sheaf (ModuleCat.{u} K)}
    (ψ : E' ⟶ G') (y : Y) :
    pullbackStalkMap f E' y ≫ (Presheaf.stalkFunctor _ y).map
        ((sheafToPresheaf _ _).map ((Sheaf.pullback (ModuleCat.{u} K) f).map ψ)) =
      (Presheaf.stalkFunctor _ (f y)).map ((sheafToPresheaf _ _).map ψ) ≫
        pullbackStalkMap f G' y := by
  ext x
  obtain ⟨V, hV, t, rfl⟩ := E'.presheaf.exists_germ_eq x
  have h := ConcreteCategory.congr_hom (congrArg (fun φ => φ.hom.app (op V))
    ((pullbackPushforwardAdjunction (ModuleCat.{u} K) f).unit.naturality ψ)) t
  refine ((congrArg (fun z => (Presheaf.stalkFunctor _ y).map
      ((sheafToPresheaf _ _).map ((Sheaf.pullback (ModuleCat.{u} K) f).map ψ)) z)
      (ConcreteCategory.congr_hom (germ_pullbackStalkMap f E' y V hV) t)).trans
    ((Presheaf.stalkFunctor_map_germ_apply _ y hV _ _).trans ?_)).trans
    (congrArg (pullbackStalkMap f G' y)
      (Presheaf.stalkFunctor_map_germ_apply V (f y) hV _ t)).symm
  refine (congrArg _ h.symm).trans ?_
  exact (ConcreteCategory.congr_hom (germ_pullbackStalkMap f G' y V hV) _).symm

/-- The pullback along a composite is the composite of the pullbacks: the isomorphism of the
left adjoints of `(f ≫ f')_* = f'_* ∘ f_*`.
Catalogue: qt-def-local-system-locally-constant-sheaf. -/
def pullbackComp (f : Y ⟶ Y') (f' : Y' ⟶ Y'') :
    Sheaf.pullback (ModuleCat.{u} K) (f ≫ f') ≅
      Sheaf.pullback (ModuleCat.{u} K) f' ⋙ Sheaf.pullback (ModuleCat.{u} K) f :=
  Adjunction.leftAdjointUniq (pullbackPushforwardAdjunction (ModuleCat.{u} K) (f ≫ f'))
    ((pullbackPushforwardAdjunction (ModuleCat.{u} K) f').comp
      (pullbackPushforwardAdjunction (ModuleCat.{u} K) f))

/-- On stalks, `pullbackComp` carries the comparison of `f ≫ f'` to the composite of the
comparisons of `f'` and `f`. Catalogue: qt-def-local-system-locally-constant-sheaf. -/
theorem pullbackStalkMap_pullbackComp (f : Y ⟶ Y') (f' : Y' ⟶ Y'')
    (E'' : Y''.Sheaf (ModuleCat.{u} K)) (y : Y) :
    pullbackStalkMap (f ≫ f') E'' y ≫ (Presheaf.stalkFunctor _ y).map
        ((sheafToPresheaf _ _).map ((pullbackComp f f').hom.app E'')) =
      pullbackStalkMap f' E'' (f y) ≫
        pullbackStalkMap f ((Sheaf.pullback (ModuleCat.{u} K) f').obj E'') y := by
  ext x
  obtain ⟨V, hV, t, rfl⟩ := E''.presheaf.exists_germ_eq x
  have h := ConcreteCategory.congr_hom (congrArg (fun φ => φ.hom.app (op V))
    (Adjunction.unit_leftAdjointUniq_hom_app
      (pullbackPushforwardAdjunction (ModuleCat.{u} K) (f ≫ f'))
      ((pullbackPushforwardAdjunction (ModuleCat.{u} K) f').comp
        (pullbackPushforwardAdjunction (ModuleCat.{u} K) f)) E'')) t
  refine ((congrArg (fun z => (Presheaf.stalkFunctor _ y).map
      ((sheafToPresheaf _ _).map ((pullbackComp f f').hom.app E'')) z)
      (ConcreteCategory.congr_hom (germ_pullbackStalkMap (f ≫ f') E'' y V hV) t)).trans
    ((Presheaf.stalkFunctor_map_germ_apply _ y hV _ _).trans ?_)).trans
    (congrArg (pullbackStalkMap f ((Sheaf.pullback (ModuleCat.{u} K) f').obj E'') y)
      (ConcreteCategory.congr_hom (germ_pullbackStalkMap f' E'' (f y) V hV) t)).symm
  refine (congrArg _ h).trans ?_
  exact (ConcreteCategory.congr_hom (germ_pullbackStalkMap f
    ((Sheaf.pullback (ModuleCat.{u} K) f').obj E'') y ((Opens.map f').obj V) hV) _).symm

/-- The composite of morphisms over `f` and `f'` corresponds to the composite through the
pullback, `E → f*E' → f*(f'*E'') → (f ≫ f')*E''`: the composition of the category of spaces with
local systems is the pullback one. Catalogue: qt-def-local-system-locally-constant-sheaf. -/
theorem HomOver.equivPullback_comp {E : Y.Sheaf (ModuleCat.{u} K)}
    {E' : Y'.Sheaf (ModuleCat.{u} K)} {E'' : Y''.Sheaf (ModuleCat.{u} K)} {f : Y ⟶ Y'}
    {f' : Y' ⟶ Y''} (g : E.HomOver E' f) (g' : E'.HomOver E'' f') :
    equivPullback (f ≫ f') (g.comp g') =
      equivPullback f g ≫ (Sheaf.pullback (ModuleCat.{u} K) f).map (equivPullback f' g') ≫
        (pullbackComp f f').inv.app E'' := by
  rw [← Equiv.eq_symm_apply]
  have ext : ∀ a b : E.HomOver E'' (f ≫ f'), a.stalkMap = b.stalkMap → a = b := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ h
    cases h
    rfl
  refine ext _ _ (funext fun y => ?_)
  rw [equivPullback_symm_stalkMap]
  ext x
  let T := sheafToPresheaf (Opens.grothendieckTopology Y) (ModuleCat.{u} K) ⋙
    Presheaf.stalkFunctor (ModuleCat.{u} K) y
  let A := equivPullback f g
  let B := (Sheaf.pullback (ModuleCat.{u} K) f).map (equivPullback f' g')
  let C := (pullbackComp f f').inv.app E''
  let a := g.stalkMap y x
  let b := g'.stalkMap (f y) a
  have e1 := ConcreteCategory.congr_hom (T.map_comp A (B ≫ C)) x
  have e2 := ConcreteCategory.congr_hom (T.map_comp B C) (T.map A x)
  have hA : T.map A x = pullbackStalkMap f E' y a :=
    LinearMap.congr_fun (HomOver.stalkMap_toHom (toPullback g) y) x
  have hB := ConcreteCategory.congr_hom (pullbackStalkMap_naturality f (equivPullback f' g') y) a
  have hψ : (Presheaf.stalkFunctor _ (f y)).map ((sheafToPresheaf _ _).map (equivPullback f' g'))
      a = pullbackStalkMap f' E'' (f y) b :=
    LinearMap.congr_fun (HomOver.stalkMap_toHom (toPullback g') (f y)) a
  have hC := ConcreteCategory.congr_hom (pullbackStalkMap_pullbackComp f f' E'' y) b
  have hI := Iso.hom_inv_id_apply (T.mapIso ((pullbackComp f f').app E''))
    (pullbackStalkMap (f ≫ f') E'' y b)
  have hJ := Iso.inv_hom_id_apply (pullbackStalkIso (f ≫ f') E'' y) b
  symm
  calc (pullbackStalkIso (f ≫ f') E'' y).hom (T.map (A ≫ B ≫ C) x)
      = (pullbackStalkIso (f ≫ f') E'' y).hom (T.map C (T.map B (T.map A x))) :=
        congrArg (pullbackStalkIso (f ≫ f') E'' y).hom (e1.trans e2)
    _ = (pullbackStalkIso (f ≫ f') E'' y).hom (T.map C (T.map B (pullbackStalkMap f E' y a))) :=
        congrArg (fun z => (pullbackStalkIso (f ≫ f') E'' y).hom (T.map C (T.map B z))) hA
    _ = (pullbackStalkIso (f ≫ f') E'' y).hom (T.map C (pullbackStalkMap f
          ((Sheaf.pullback (ModuleCat.{u} K) f').obj E'') y ((Presheaf.stalkFunctor _ (f y)).map
            ((sheafToPresheaf _ _).map (equivPullback f' g')) a))) :=
        congrArg (fun z => (pullbackStalkIso (f ≫ f') E'' y).hom (T.map C z)) hB
    _ = (pullbackStalkIso (f ≫ f') E'' y).hom (T.map C (pullbackStalkMap f
          ((Sheaf.pullback (ModuleCat.{u} K) f').obj E'') y (pullbackStalkMap f' E'' (f y) b))) :=
        congrArg (fun z => (pullbackStalkIso (f ≫ f') E'' y).hom (T.map C
          (pullbackStalkMap f ((Sheaf.pullback (ModuleCat.{u} K) f').obj E'') y z))) hψ
    _ = (pullbackStalkIso (f ≫ f') E'' y).hom (T.map C (T.map ((pullbackComp f f').hom.app E'')
          (pullbackStalkMap (f ≫ f') E'' y b))) :=
        congrArg (fun z => (pullbackStalkIso (f ≫ f') E'' y).hom (T.map C z)) hC.symm
    _ = (pullbackStalkIso (f ≫ f') E'' y).hom (pullbackStalkMap (f ≫ f') E'' y b) :=
        congrArg (pullbackStalkIso (f ≫ f') E'' y).hom hI
    _ = b := hJ

end TopCat.Sheaf

/-! ### Laws of the morphisms over a map; objects and morphisms as pairs -/

namespace TopCat.Sheaf.HomOver

variable {K : Type u} [Field K] {Y : TopCat.{u}}

/-- A morphism over a map is determined by its stalk maps: it carries no other datum. Catches a
`HomOver` recording more than the stalk maps.
Catalogue: qt-def-local-system-locally-constant-sheaf. -/
theorem eq_of_stalkMap_eq {Y' : TopCat.{u}} {E : Y.Sheaf (ModuleCat.{u} K)}
    {E' : Y'.Sheaf (ModuleCat.{u} K)} {f : Y ⟶ Y'} (a b : E.HomOver E' f)
    (h : a.stalkMap = b.stalkMap) : a = b := by
  obtain ⟨a, ha⟩ := a
  obtain ⟨b, hb⟩ := b
  cases h
  rfl

/-- The morphism over `𝟙 Y` of the identity sheaf map is the identity morphism: on stalks the
identity of `E` induces the identities. Catches an identity with other stalk maps (their
negatives). Catalogue: qt-def-local-system-locally-constant-sheaf. -/
theorem ofHom_id (E : Y.Sheaf (ModuleCat.{u} K)) : ofHom (𝟙 E) = HomOver.id E := by
  refine eq_of_stalkMap_eq _ _ (funext fun y => ?_)
  have h1 : (sheafToPresheaf (Opens.grothendieckTopology Y) (ModuleCat.{u} K)).map (𝟙 E) = 𝟙 _ :=
    CategoryTheory.Functor.map_id _ _
  have h2 : (Presheaf.stalkFunctor (ModuleCat.{u} K) y).map
      ((sheafToPresheaf (Opens.grothendieckTopology Y) (ModuleCat.{u} K)).map (𝟙 E)) = 𝟙 _ :=
    (congrArg _ h1).trans (CategoryTheory.Functor.map_id _ _)
  exact congrArg ModuleCat.Hom.hom h2

/-- Composition is compatible with composition of sheaf maps: on every stalk the composite of the
morphisms of `g` and `g'` is the morphism of `g ≫ g'`. Catches a composition whose stalk maps
are not the composites of the stalk maps (for instance their negatives).
Catalogue: qt-def-local-system-locally-constant-sheaf. -/
theorem ofHom_comp_ofHom_stalkMap {E E' E'' : Y.Sheaf (ModuleCat.{u} K)} (g : E ⟶ E')
    (g' : E' ⟶ E'') (y : Y) :
    ((ofHom g).comp (ofHom g')).stalkMap y = (ofHom (g ≫ g')).stalkMap y := by
  have h1 : (sheafToPresheaf (Opens.grothendieckTopology Y) (ModuleCat.{u} K)).map (g ≫ g') =
      (sheafToPresheaf _ _).map g ≫ (sheafToPresheaf _ _).map g' :=
    CategoryTheory.Functor.map_comp _ _ _
  have h2 := (congrArg (Presheaf.stalkFunctor (ModuleCat.{u} K) y).map h1).trans
    (CategoryTheory.Functor.map_comp _ _ _)
  exact (congrArg ModuleCat.Hom.hom h2).symm

/-- The morphism of a sheaf map `g` sends the germ at `y` of a section `s` to the germ of the
section `g s`; every element of a stalk being a germ, this determines `ofHom g`. Catches an
`ofHom` with other stalk maps (for instance their negatives).
Catalogue: qt-def-local-system-locally-constant-sheaf. -/
theorem ofHom_stalkMap_germ {E E' : Y.Sheaf (ModuleCat.{u} K)} (g : E ⟶ E') (U : Opens Y)
    (s : E.presheaf.obj (op U)) (y : Y) (hy : y ∈ U) :
    (ofHom g).stalkMap y ((E.presheaf.germ U y hy).hom s) =
      (E'.presheaf.germ U y hy).hom ((((sheafToPresheaf _ _).map g).app (op U)).hom s) :=
  Presheaf.stalkFunctor_map_germ_apply U y hy _ s

/-- The morphisms over the identity are exactly the sheaf maps: `ofHom` is a bijection (it is
inverted by `toHom`, see `equivOfId`). Catches an `ofHom` that identifies distinct sheaf maps or
misses a morphism over the identity.
Catalogue: qt-def-local-system-locally-constant-sheaf. -/
theorem bijective_ofHom (E E' : Y.Sheaf (ModuleCat.{u} K)) :
    Function.Bijective (ofHom : (E ⟶ E') → E.HomOver E' (𝟙 Y)) :=
  (equivOfId (E := E) (E' := E')).symm.bijective

end TopCat.Sheaf.HomOver

namespace TopCat

variable {X : TopCat.{u}} {k : Type u} [Field k]

/-- On a discrete space with a point `q` other than `p₀`, the skyscraper sheaf at `p₀`
with a non-zero value underlies a locally constant sheaf, although it is not a constant sheaf
(`Sheaf.isLocallyConstant_skyscraper_and_not_isConstant`). Catches a `LocallyConstantSheaf` that
demands a constant sheaf. Catalogue: qt-def-local-system-locally-constant-sheaf. -/
theorem LocallyConstantSheaf.exists_skyscraper_of_discrete [DiscreteTopology X] (p₀ q : X)
    (hq : q ≠ p₀) [∀ U : Opens X, Decidable (p₀ ∈ U)] (A : ModuleCat.{u} k) [Nontrivial A] :
    ∃ E : LocallyConstantSheaf k X, E.sheaf = skyscraperSheaf p₀ A :=
  ⟨⟨_, (Sheaf.isLocallyConstant_skyscraper_and_not_isConstant p₀ q hq A).1⟩, rfl⟩

end TopCat

namespace TopCat.SpaceWithLocalSystem

variable {K : Type u} [Field K]

/-- A space with a local system is a pair of a space and a locally constant sheaf on it, and
nothing more: `A ↦ (A.space, A.system)` is a bijection onto such pairs. Catches an object that
asks more of the pair (for example, finite-dimensional stalks, which Costello does not demand) or that
carries a further datum. Catalogue: qt-def-local-system-locally-constant-sheaf. -/
theorem bijective_space_system :
    Function.Bijective (fun A : SpaceWithLocalSystem K =>
      (⟨A.space, A.system⟩ : Σ Y : TopCat.{u}, LocallyConstantSheaf K Y)) :=
  ⟨fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl, fun ⟨Y, E⟩ => ⟨⟨Y, E⟩, rfl⟩⟩

/-- A morphism `A ⟶ B` is a pair of a map `f` of the spaces and a morphism of the sheaves over
`f`, and nothing more: `h ↦ (h.base, h.toHomOver)` is a bijection onto such pairs. Catches a
morphism that asks more of the pair (isomorphisms on all stalks, that is `E ≅ f*F`) or
that carries a further datum. Catalogue: qt-def-local-system-locally-constant-sheaf. -/
theorem Hom.bijective_base_toHomOver (A B : SpaceWithLocalSystem K) :
    Function.Bijective (fun h : A ⟶ B =>
      (⟨h.base, h.toHomOver⟩ :
        Σ f : A.space ⟶ B.space, A.system.sheaf.HomOver B.system.sheaf f)) :=
  ⟨fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl, fun ⟨f, g⟩ => ⟨⟨f, g⟩, rfl⟩⟩

/-- A space with a local system may have a stalk of infinite dimension: the one-point space with
the constant sheaf `ℚ^(ℕ)`. Catches an object that must have finite-dimensional stalks. -/
theorem exists_not_finiteDimensional_stalk :
    ∃ (A : SpaceWithLocalSystem ℚ) (y : A.space),
      ¬ FiniteDimensional ℚ (A.system.sheaf.presheaf.stalk y) := by
  obtain ⟨⟨F, hF⟩, rfl⟩ := LocallyConstantSheaf.exists_constantSheaf (k := ℚ)
    (TopCat.of PUnit.{1}) (ModuleCat.of ℚ (ℕ →₀ ℚ))
  refine ⟨⟨TopCat.of PUnit.{1}, ⟨_, hF⟩⟩, PUnit.unit, fun hfin => ?_⟩
  have : Module.Finite ℚ (ℕ →₀ ℚ) := Module.Finite.equiv
    (constantSheafStalkIso (TopCat.of PUnit.{1}) (ModuleCat.of ℚ (ℕ →₀ ℚ)) PUnit.unit).toLinearEquiv
  have := Module.Finite.finite_basis (Finsupp.basisSingleOne (R := ℚ) (ι := ℕ))
  exact not_finite ℕ

/-- Over the identity of `Y` the morphisms `(Y, E) ⟶ (Y, E')` correspond to the sheaf maps
`E ⟶ E'`. Catches a morphism given by a map of spaces and unrelated linear maps of the stalks
(on the Sierpiński space the constant sheaf `𝔽₂` has two endomorphisms, and four such
families). -/
theorem nonempty_equiv_sheafHom_of_base_eq_id {Y : TopCat.{u}}
    (E E' : LocallyConstantSheaf K Y) :
    Nonempty ({h : (⟨Y, E⟩ : SpaceWithLocalSystem K) ⟶ ⟨Y, E'⟩ // h.base = 𝟙 Y} ≃
      (E.sheaf ⟶ E'.sheaf)) := by
  let back : (E.sheaf ⟶ E'.sheaf) →
      {h : (⟨Y, E⟩ : SpaceWithLocalSystem K) ⟶ ⟨Y, E'⟩ // h.base = 𝟙 Y} :=
    fun g => ⟨⟨𝟙 Y, Sheaf.HomOver.ofHom g⟩, rfl⟩
  refine ⟨(Equiv.ofBijective back ⟨fun a b h => ?_, ?_⟩).symm⟩
  · have h' := congrArg Subtype.val h
    injection h' with _ h''
    exact (Sheaf.HomOver.bijective_ofHom _ _).1 h''
  · rintro ⟨⟨b, g⟩, hb⟩
    change b = 𝟙 Y at hb
    revert g hb
    rintro g rfl
    obtain ⟨φ, rfl⟩ := (Sheaf.HomOver.bijective_ofHom _ _).2 g
    exact ⟨φ, rfl⟩

/-- A morphism need not be bijective on stalks: over the identity of the one-point space, the
zero morphism of the constant sheaf `ℚ` is zero on the stalk `ℚ`. Catches a morphism that must
be an isomorphism on every stalk. -/
theorem exists_hom_not_bijective_stalkMap :
    ∃ (A B : SpaceWithLocalSystem ℚ) (h : A ⟶ B) (y : A.space),
      ¬ Function.Bijective (h.toHomOver.stalkMap y) := by
  obtain ⟨⟨F, hF⟩, rfl⟩ := LocallyConstantSheaf.exists_constantSheaf (k := ℚ)
    (TopCat.of PUnit.{1}) (ModuleCat.of ℚ ℚ)
  let A : SpaceWithLocalSystem ℚ := ⟨TopCat.of PUnit.{1}, ⟨_, hF⟩⟩
  let z : A.system.sheaf.HomOver A.system.sheaf (𝟙 (TopCat.of PUnit.{1})) :=
    ⟨fun _ => 0, fun U _ _ hy => ⟨U, 0, U, U.isOpen.mem_nhds hy, fun x hy' =>
      ⟨hy', hy', (map_zero (A.system.sheaf.presheaf.germ U x hy').hom).symm⟩⟩⟩
  refine ⟨A, A, ⟨𝟙 _, z⟩, PUnit.unit, fun hb => ?_⟩
  let e := (constantSheafStalkIso (TopCat.of PUnit.{1}) (ModuleCat.of ℚ ℚ) PUnit.unit).toLinearEquiv
  have hx : e.symm (1 : ℚ) ≠ 0 := fun h0 => by
    have h1 : (1 : ℚ) = 0 := by simpa using congrArg e h0
    exact one_ne_zero h1
  exact hx (hb.1 (show z.stalkMap PUnit.unit (e.symm 1) = z.stalkMap PUnit.unit 0 from rfl))

end TopCat.SpaceWithLocalSystem
