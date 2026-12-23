import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.CategoryTheory.Linear.Yoneda
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.RepresentationTheory.Basic
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.Topology.Sheaves.SheafCondition.Sites
import Mathlib.Topology.Sheaves.Stalks


universe u

open CategoryTheory TopologicalSpace Opposite AlgebraicTopology

noncomputable section

namespace TopCat

variable {X : TopCat.{u}}

namespace Sheaf

def IsLocallyConstant {D : Type*} [Category D]
    [∀ U : Opens X, HasWeakSheafify (Opens.grothendieckTopology U) D] (F : X.Sheaf D) : Prop :=
  ∀ x : X, ∃ U : Opens X, x ∈ U ∧ (U.sheafRestrict.obj F).IsConstant (Opens.grothendieckTopology U)

end Sheaf

structure LocallyConstantSheaf (K : Type u) [Field K] (Y : TopCat.{u}) where
  sheaf : Y.Sheaf (ModuleCat.{u} K)
  isLocallyConstant : sheaf.IsLocallyConstant

structure LocalSystem (k : Type u) [Field k] (X : TopCat.{u}) extends LocallyConstantSheaf k X where
  finiteDimensional_stalk : ∀ x : X, FiniteDimensional k (sheaf.presheaf.stalk x)

structure SpaceWithLocalSystem (K : Type u) [Field K] where
  space : TopCat.{u}
  system : LocallyConstantSheaf K space

namespace Sheaf

variable {K : Type u} [Field K] {Y Y' : TopCat.{u}}

open scoped Topology in
structure HomOver (E : Y.Sheaf (ModuleCat.{u} K)) (E' : Y'.Sheaf (ModuleCat.{u} K))
    (f : Y ⟶ Y') where
  stalkMap (y : Y) : E.presheaf.stalk y →ₗ[K] E'.presheaf.stalk (f y)
  locallyInduced (U : Opens Y) (s : E.presheaf.obj (op U)) (y : Y) (hy : y ∈ U) :
    ∃ (V : Opens Y') (t : E'.presheaf.obj (op V)), ∃ W ∈ 𝓝 y,
      ∀ y' ∈ W, ∃ (hy' : y' ∈ U) (hV : f y' ∈ V),
        stalkMap y' ((E.presheaf.germ U y' hy').hom s) = (E'.presheaf.germ V (f y') hV).hom t

namespace HomOver

def id (E : Y.Sheaf (ModuleCat.{u} K)) : E.HomOver E (𝟙 Y) :=
  ⟨fun _ => LinearMap.id, fun U s _ hy =>
    ⟨U, s, U, U.isOpen.mem_nhds hy, fun _ hy' => ⟨hy', hy', rfl⟩⟩⟩

def comp {Y'' : TopCat.{u}} {E : Y.Sheaf (ModuleCat.{u} K)} {E' : Y'.Sheaf (ModuleCat.{u} K)}
    {E'' : Y''.Sheaf (ModuleCat.{u} K)} {f : Y ⟶ Y'} {f' : Y' ⟶ Y''} (g : E.HomOver E' f)
    (g' : E'.HomOver E'' f') : E.HomOver E'' (f ≫ f') :=
  ⟨fun y => (g'.stalkMap (f y)).comp (g.stalkMap y), by
    intro U s y hy
    obtain ⟨V, t, W, hW, h⟩ := g.locallyInduced U s y hy
    obtain ⟨-, hfy, -⟩ := h y (mem_of_mem_nhds hW)
    obtain ⟨V', t', W', hW', h'⟩ := g'.locallyInduced V t (f y) hfy
    refine ⟨V', t', W ∩ f ⁻¹' W',
      Filter.inter_mem hW (f.hom.continuous.continuousAt.preimage_mem_nhds hW'), ?_⟩
    rintro y' ⟨hy'W, hy'W'⟩
    obtain ⟨hy'U, _hV, e⟩ := h y' hy'W
    obtain ⟨_, hgfy', e'⟩ := h' (f y') hy'W'
    exact ⟨hy'U, hgfy', by rw [LinearMap.comp_apply, e]; exact e'⟩⟩

def ofHom {E E' : Y.Sheaf (ModuleCat.{u} K)} (g : E ⟶ E') : E.HomOver E' (𝟙 Y) :=
  ⟨fun y => ((Presheaf.stalkFunctor _ y).map ((sheafToPresheaf _ _).map g)).hom,
    fun U s _ hy => ⟨U, ((sheafToPresheaf _ _).map g).app (op U) s, U, U.isOpen.mem_nhds hy,
      fun y' hy' => ⟨hy', hy', Presheaf.stalkFunctor_map_germ_apply U y' hy' _ s⟩⟩⟩

end HomOver

end Sheaf

structure SpaceWithLocalSystem.Hom {K : Type u} [Field K] (A B : SpaceWithLocalSystem K) where
  base : A.space ⟶ B.space
  toHomOver : A.system.sheaf.HomOver B.system.sheaf base

instance SpaceWithLocalSystem.category {K : Type u} [Field K] :
    Category (SpaceWithLocalSystem K) where
  Hom := SpaceWithLocalSystem.Hom
  id _ := ⟨𝟙 _, Sheaf.HomOver.id _⟩
  comp f g := ⟨f.base ≫ g.base, f.toHomOver.comp g.toHomOver⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

variable (k : Type u) [Field k]

def fiberCohomologyPresheaf {E : TopCat.{u}} (f : E ⟶ X) (j : ℕ) : X.Presheaf (ModuleCat.{u} k) :=
  (Opens.map f).op ⋙ (Opens.toTopCat E).op ⋙
    ((singularHomologyFunctor (ModuleCat.{u} k) j).obj (ModuleCat.of k k)).op ⋙
      (linearYoneda k (ModuleCat.{u} k)).obj (ModuleCat.of k k)

def fiberCohomology {E : TopCat.{u}} (f : E ⟶ X) (j : ℕ) : X.Sheaf (ModuleCat.{u} k) :=
  (presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k)).obj
    (fiberCohomologyPresheaf k f j)

namespace Sheaf

section Transport

variable {k : Type u} [CommRing k]

structure Transport (F : X.Sheaf (ModuleCat.{u} k)) where
  map : ∀ {x y : X}, Path.Homotopic.Quotient x y → (F.presheaf.stalk x →ₗ[k] F.presheaf.stalk y)
  map_refl : ∀ x : X, map (Path.Homotopic.Quotient.refl x) = LinearMap.id
  map_trans : ∀ {x y z : X} (p : Path.Homotopic.Quotient x y) (q : Path.Homotopic.Quotient y z),
    map (p.trans q) = map q ∘ₗ map p
  map_germ : ∀ (U : Opens X) (s : F.presheaf.obj (op U)) {x y : X} (hx : x ∈ U) (hy : y ∈ U)
    (γ : Path x y), (∀ t, γ t ∈ U) →
      map (Path.Homotopic.Quotient.mk γ) ((F.presheaf.germ U x hx).hom s) =
        (F.presheaf.germ U y hy).hom s

variable {F : X.Sheaf (ModuleCat.{u} k)}

def Transport.monodromy (T : F.Transport) (x₀ : X) :
    Representation k (FundamentalGroup X x₀) (F.presheaf.stalk x₀) where
  toFun γ := T.map γ.toPath
  map_one' := T.map_refl x₀
  map_mul' γ δ := T.map_trans δ.toPath γ.toPath

end Transport

variable {k} {F : X.Sheaf (ModuleCat.{u} k)}

def Transport.IsSemisimple (T : F.Transport) : Prop :=
  ∀ x₀ : X, IsSemisimpleModule (MonoidAlgebra k (FundamentalGroup X x₀)) (T.monodromy x₀).asModule

end Sheaf

def LocalSystem.IsSemisimple {k : Type u} [Field k] (L : LocalSystem k X) : Prop :=
  ∃ T : L.sheaf.Transport, T.IsSemisimple

end TopCat
