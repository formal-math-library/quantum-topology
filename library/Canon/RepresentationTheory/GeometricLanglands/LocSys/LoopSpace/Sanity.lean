import Canon.RepresentationTheory.GeometricLanglands.LocSys.LoopSpace
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.UnitInterval

universe w v u

open CategoryTheory

noncomputable section

namespace FundamentalGroupoid.LoopSpaceSanity

/-- In a discrete space, a path class only joins a point to itself. -/
lemma eq_of_hom_of_discrete {Y : Type u} [TopologicalSpace Y] [DiscreteTopology Y]
    {a b : FundamentalGroupoid Y} (f : a ⟶ b) : a = b := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  obtain ⟨p, -⟩ := Path.Homotopic.Quotient.mk_surjective f
  have h := (isPreconnected_range p.continuous).subsingleton ⟨0, rfl⟩ ⟨1, rfl⟩
  rw [Path.source, Path.target] at h
  exact congrArg mk h

/-- The regular (universal-cover) local system `y ↦ e[Hom_{Π₁X}(x, y)]`, the free
`e`-module on the path classes from the base point, with transport by post-composition. -/
abbrev regular {X : Type u} [TopologicalSpace X] (e : Type u) [Field e] (x : X) :
    FundamentalGroupoid X ⥤ ModuleCat.{u} e :=
  coyoneda.obj (Opposite.op (mk x)) ⋙ ModuleCat.free e

/-- The constant local system with fibre `e` on the discrete two-point space `Bool`. -/
abbrev constLocalSystem (e : Type w) [Field e] : FundamentalGroupoid Bool ⥤ ModuleCat.{w} e :=
  (Functor.const _).obj (ModuleCat.of e e)

/-- Characterisation (the source's identification): for a path-connected space `X`, the
monodromy functor `Vect_e^X → Ω(X, x)-mod(Vect_e)` is an equivalence of categories.
Catalogue: rt-con-identification-vect-e-x-modules-loop-space. -/
theorem monodromy_isEquivalence {X : Type u} [TopologicalSpace X] [PathConnectedSpace X]
    (e : Type w) [Field e] (x : X) :
    (monodromy.{w, v} e x).IsEquivalence := by
  let ι := SingleObj.functor (MonoidHom.id (FundamentalGroup X x))
  have : ι.Full := ⟨fun {_ _} f => ⟨f, rfl⟩⟩
  have : ι.Faithful := ⟨fun h => h⟩
  have : ι.EssSurj := ⟨fun y =>
    ⟨SingleObj.star _, ⟨(Groupoid.isoEquivHom _ _).symm
      (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x y.as) : mk x ⟶ mk y.as)⟩⟩⟩
  have : ι.IsEquivalence := { }
  exact inferInstanceAs ((Functor.whiskeringLeft _ _ _).obj ι ⋙
    (Action.functorCategoryEquivalence (ModuleCat.{v} e) (FundamentalGroup X x)).inverse).IsEquivalence

/-- Non-instance (connectedness is needed): on the discrete two-point space `Bool`, the monodromy
functor at `true` is not faithful. The identity of the constant local system `e` and the
endomorphism that is `1` at `true` and `0` at `false` have the same fibre at `true`.
Catalogue: rt-con-identification-vect-e-x-modules-loop-space. -/
theorem not_faithful_monodromy_bool (e : Type w) [Field e] :
    ¬ (monodromy.{w, w} e true).Faithful := by
  intro hF
  let η : constLocalSystem e ⟶ constLocalSystem e :=
    { app := fun b => cond b.as (𝟙 _) 0
      naturality := fun a b f => by
        obtain rfl := eq_of_hom_of_discrete f
        exact (Category.id_comp _).trans (Category.comp_id _).symm }
  have h : (monodromy.{w, w} e true).map (𝟙 (constLocalSystem e)) = (monodromy e true).map η :=
    Action.Hom.ext rfl
  have h2 : 𝟙 (ModuleCat.of e e) = 0 :=
    congrArg (fun τ : constLocalSystem e ⟶ constLocalSystem e => τ.app (mk false))
      ((monodromy e true).map_injective h)
  have h4 : (1 : e) = 0 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h2) (1 : e)
  exact one_ne_zero h4

/-- Characterisation (the action remembers the loops): on the regular local system
`y ↦ e[Hom_{Π₁X}(x, y)]`, a loop class `γ ∈ π₁(X, x)` acts trivially on the fibre at `x` only if
`γ = 1`: the monodromy is the regular representation of `π₁(X, x)`, which is faithful.
Catalogue: rt-con-identification-vect-e-x-modules-loop-space. -/
theorem monodromy_regular_ρ_eq_one_iff {X : Type u} [TopologicalSpace X] (e : Type u) [Field e]
    (x : X) (γ : FundamentalGroup X x) :
    ((monodromy e x).obj (regular e x)).ρ γ = 1 ↔ γ = 1 := by
  refine ⟨fun h => ?_, fun h => by rw [h, map_one]⟩
  have h' := congrArg (fun f : End ((monodromy e x).obj (regular e x)).V =>
    f.hom (Finsupp.single (𝟙 (mk x)) (1 : e))) h
  change Finsupp.mapDomain (fun g : mk x ⟶ mk x => g ≫ γ) (Finsupp.single (𝟙 (mk x)) 1) =
    Finsupp.single (𝟙 (mk x)) 1 at h'
  rw [Finsupp.mapDomain_single, Category.id_comp] at h'
  exact Finsupp.single_left_injective one_ne_zero h'

end FundamentalGroupoid.LoopSpaceSanity
