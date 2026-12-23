import Canon.Topology.Sheaves.LocalSystem
import Mathlib.Analysis.Complex.Circle
import Mathlib.CategoryTheory.Filtered.Connected
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.Sites.CoverLifting
import Mathlib.Geometry.RingedSpace.Stalks
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Sheaves.Sheafify

universe u

open CategoryTheory Limits TopologicalSpace Opposite

noncomputable section

namespace RT.Witnesses.Topology.Sheaves.LocalSystem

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

instance (X : TopCat.{u}) (V : ModuleCat.{u} k) (y : X) : IsIso (constStalkUnit X V y) :=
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

/-- The transport of the constant sheaf: along every path class, the identity of `V` read
through the stalk isomorphisms `F_x ≅ V ≅ F_y`. -/
def constTransport (X : TopCat.{u}) (V : ModuleCat.{u} k) : (constSheaf X V).Transport where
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

/-- The constant sheaf `ℚ_{S¹}` on the circle, a locally constant sheaf of `ℚ`-vector spaces with
stalk `ℚ` (de Cataldo–Migliorini §1.5: the constant sheaf is a local system). -/
def circleLocallyConstantSheaf : TopCat.LocallyConstantSheaf ℚ circle :=
  constLocallyConstantSheaf circle rat

/-- The constant sheaf `ℚ_{S¹}` on the circle as a rank-one local system: locally constant, with
every stalk `ℚ`, finite-dimensional. -/
def circleLocalSystem : TopCat.LocalSystem ℚ circle :=
  { constLocallyConstantSheaf circle rat with
    finiteDimensional_stalk := fun x =>
      Module.Finite.equiv (constSheafStalkIso circle rat x).toLinearEquiv.symm }

/-- The circle with the constant sheaf `ℚ_{S¹}`. -/
def circleWithLocalSystem : TopCat.SpaceWithLocalSystem ℚ :=
  ⟨circle, circleLocallyConstantSheaf⟩

/-- The morphism `ℚ_{S¹} → (z ↦ z²)^* ℚ_{S¹}` over the squaring map of the circle, the identity of
`ℚ` on every stalk. -/
def circleSqHomOver :
    TopCat.Sheaf.HomOver (constSheaf circle rat) (constSheaf circle rat) circleSq :=
  constHomOver rat circleSq

/-- The endomorphism of `(S¹, ℚ_{S¹})` over the squaring map `z ↦ z²`. -/
def circleSqHom : TopCat.SpaceWithLocalSystem.Hom circleWithLocalSystem circleWithLocalSystem :=
  ⟨circleSq, circleSqHomOver⟩

/-- Parallel transport of the constant sheaf `ℚ_{S¹}` on the circle: the identity of `ℚ` along
every path class (trivial monodromy). -/
def circleTransport : TopCat.Sheaf.Transport (constSheaf circle rat) :=
  constTransport circle rat

end RT.Witnesses.Topology.Sheaves.LocalSystem
