import Canon.RepresentationTheory.Hecke.Asymptotic.LocalSystem
import Mathlib.CategoryTheory.Filtered.Connected
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.Sites.CoverLifting
import Mathlib.Geometry.RingedSpace.Stalks
import Mathlib.Topology.Sheaves.Sheafify
import Mathlib.Data.Complex.Basic
import Mathlib.Topology.Instances.Int

universe u v

open CategoryTheory Limits TopologicalSpace Opposite Topology

noncomputable section

namespace RT.Witnesses.RepresentationTheory.Hecke.Asymptotic.LocalSystem

section ConstantSheaf

variable {k : Type u} [Field k]

attribute [local instance] IsFiltered.isConnected in
/-- The stalk of the constant sheaf with value `V` is `V`. -/
def constantSheafStalkIso (Y : TopCat.{u}) (V : ModuleCat.{u} k) (y : Y) :
    TopCat.Presheaf.stalk (X := Y)
      ((constantSheaf (Opens.grothendieckTopology Y) (ModuleCat.{u} k)).obj V).obj y ≅ V := by
  let P : Y.Presheaf (ModuleCat.{u} k) := (Functor.const _).obj V
  have := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso y (ModuleCat.{u} k) P
  exact (asIso ((TopCat.Presheaf.stalkFunctor (ModuleCat.{u} k) y).map
    (toSheafify (Opens.grothendieckTopology Y) P))).symm ≪≫
      colimit.isoColimitCocone ⟨constCocone _ V, isColimitConstCocone _ V⟩

/-- The restriction of a constant sheaf to an open `U` is constant. -/
theorem isConstant_sheafRestrict_constantSheaf {X : TopCat.{u}} (U : Opens X)
    (V : ModuleCat.{u} k) :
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

/-- The constant local system on `X` with finite-dimensional value `V`. -/
def constantLocalSystem (X : TopCat.{u}) (V : ModuleCat.{u} k) [FiniteDimensional k V] :
    TopCat.LocalSystem k X :=
  ⟨⟨_, fun _ => ⟨⊤, _root_.trivial, isConstant_sheafRestrict_constantSheaf ⊤ V⟩⟩,
    fun x => Module.Finite.equiv (constantSheafStalkIso X V x).toLinearEquiv.symm⟩

end ConstantSheaf

section Trivial

variable {k : Type u} [Field k] {G : Type v} [Group G] [TopologicalSpace G] {X : TopCat.{u}}
  [MulAction G X]

/-- Specialization maps between stalks at equal points agree in the total space. -/
theorem sigma_stalkSpecializes_eq (F : X.Presheaf (ModuleCat.{u} k)) {x y y' : X} (e : y = y')
    (h : y ⤳ x) (h' : y' ⤳ x) (v : F.stalk x) :
    (⟨y, (F.stalkSpecializes h).hom v⟩ : Σ z : X, F.stalk z) =
      ⟨y', (F.stalkSpecializes h').hom v⟩ := by
  subst e; rfl

/-- A local system on a `G`-space in which every `g x` specializes to `x` (e.g. `G` acts
trivially), with `G` acting on stalks by the specialization maps. -/
def ofSpecializes (L : TopCat.LocalSystem k X) (h : ∀ (g : G) (x : X), (g • x) ⤳ x) :
    TopCat.EquivariantLocalSystem k G X where
  toLocalSystem := L
  stalkMap g x := (L.sheaf.presheaf.stalkSpecializes (h g x)).hom
  stalkMap_one x v := by
    rw [sigma_stalkSpecializes_eq _ (one_smul G x) _ (specializes_refl x),
      TopCat.Presheaf.stalkSpecializes_refl]
    rfl
  stalkMap_mul g g' x v := by
    rw [← ModuleCat.comp_apply, TopCat.Presheaf.stalkSpecializes_comp]
    exact sigma_stalkSpecializes_eq _ (mul_smul g g' x) _ _ v
  locallyInduced U s g₀ x₀ hx₀ :=
    ⟨U, s, Set.univ ×ˢ (U : Set X), prod_mem_nhds Filter.univ_mem (U.isOpen.mem_nhds hx₀),
      fun p hp => ⟨hp.2, (h p.1 p.2).mem_open U.isOpen hp.2, by
        rw [← ModuleCat.comp_apply, TopCat.Presheaf.germ_stalkSpecializes]⟩⟩

/-- The stalk maps of the identity isomorphism commute with the action. -/
theorem isoRefl_stalkMap_comm (E : TopCat.EquivariantLocalSystem k G X) (g : G) (x : X)
    (v : E.sheaf.presheaf.stalk x) :
    ((TopCat.Presheaf.stalkFunctor _ (g • x)).map
        ((sheafToPresheaf _ _).map (Iso.refl E.sheaf).hom)).hom (E.stalkMap g x v) =
      E.stalkMap g x
        (((TopCat.Presheaf.stalkFunctor _ x).map ((sheafToPresheaf _ _).map
          (Iso.refl E.sheaf).hom)).hom v) := by
  erw [Iso.refl_hom, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  rfl

end Trivial

section Model

open SemidirectProduct

/-- `φ : Aut(ℤ) → Aut(ℤ)` the tautological action, `ℤ` written multiplicatively. -/
abbrev autInt : MulAut (Multiplicative ℤ) →* MulAut (Multiplicative ℤ) := MonoidHom.id _

/-- The `G`-conjugacy class `{1}` of `G̃ = ℤ ⋊ Aut(ℤ)`. -/
def unitClass : LeftConjClass autInt := ⟨leftConjClass autInt 1, 1, rfl⟩

theorem unitClass_eq_one (c : unitClass.space) : (c : unitClass.carrier).1 = 1 := by
  obtain ⟨g, hg⟩ := (c : unitClass.carrier).2
  rw [← hg]
  change inl g * 1 * (inl g)⁻¹ = 1
  rw [mul_one, mul_inv_cancel]

instance : Subsingleton unitClass.space :=
  ⟨fun c d => Subtype.ext ((unitClass_eq_one c).trans (unitClass_eq_one d).symm)⟩

theorem unitClass_smul (g : Multiplicative ℤ) (c : unitClass.space) : g • c = c :=
  Subsingleton.elim _ _

/-- The trivial rank-one `ℂ`-local system on the class `{1}` of `ℤ ⋊ Aut(ℤ)`, with `G = ℤ`
acting trivially: the constant local system `ℂ` on `unitClass.space`, made equivariant since
every `g` fixes the point. This is the pair `({1}, ℂ)` of Lusztig's `𝒥` (§26.1, p. 123). -/
def trivialLocalSystem :
    TopCat.EquivariantLocalSystem ℂ (Multiplicative ℤ) unitClass.space :=
  ofSpecializes (constantLocalSystem unitClass.space (ModuleCat.of ℂ ℂ))
    fun g c => by rw [unitClass_smul]; exact @specializes_refl _ unitClass.space.str c

/-- The whole of `trivialLocalSystem` is an equivariant sub-local-system of itself. -/
theorem trivialLocalSystem_isSubLocalSystem_top :
    trivialLocalSystem.IsSubLocalSystem fun _ => ⊤ where
  smul_mem _ _ _ _ := Submodule.mem_top
  exists_section x v _ := by
    obtain ⟨U, hx, s, hs⟩ := TopCat.Presheaf.exists_germ_eq _ v
    exact ⟨U, hx, s, hs, fun _ _ => Submodule.mem_top⟩
  finrank_eventually x := Filter.Eventually.of_forall fun y => by rw [Subsingleton.elim y x]

/-- The identity isomorphism of `trivialLocalSystem`. -/
def trivialLocalSystemIsoRefl : trivialLocalSystem.Iso trivialLocalSystem where
  iso := Iso.refl _
  stalkMap_comm g x v := isoRefl_stalkMap_comm trivialLocalSystem g x v

end Model

end RT.Witnesses.RepresentationTheory.Hecke.Asymptotic.LocalSystem
