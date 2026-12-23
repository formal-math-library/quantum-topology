import Canon.AlgebraicGeometry.Group.Affine.Basic
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Module.PUnit
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.CategoryTheory.Action
import Mathlib.CategoryTheory.Category.Cat.CartesianClosed
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

universe w v u₁ v₁ u

open CategoryTheory
open scoped TensorProduct

noncomputable section

namespace CategoryTheory.ActionCategory

/-- The functor `X//G ⥤ Y//H` of action groupoids induced by a homomorphism `φ : G →* H`
and a `φ`-equivariant map `f : X → Y`, sending `g : x → g • x` to `φ g : f x → φ g • f x`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §11.3(i), unnumbered, prose.
Catalogue: rt-con-construction-loc-x-betti-context. -/
def map {G H : Type*} {X Y : Type v} [Group G] [Group H] [MulAction G X]
    [MulAction H Y] (φ : G →* H) (f : X → Y) (hf : ∀ (g : G) (x : X), f (g • x) = φ g • f x) :
    ActionCategory G X ⥤ ActionCategory H Y where
  obj x := ActionCategory.objEquiv H Y (f x.back)
  map {x y} m := ⟨φ m.val, show φ m.val • f x.back = f y.back by
    rw [← hf]; exact congrArg f m.prop⟩
  map_id _ := Subtype.ext φ.map_one
  map_comp _ _ := Subtype.ext (φ.map_mul _ _)

end CategoryTheory.ActionCategory

namespace AlgebraicGeometry

variable {C : Type u₁} [Category.{v₁} C]

/-- The quotient prestack `X̌/Ǧ`: `c ↦ X̌(c)//Ǧ(c)`, the action groupoid of `Ǧ(c)` on `X̌(c)`
(objects the points `x`, morphisms `x → g • x` the elements `g`), for a natural action of
`G : C ⥤ GrpCat` on `X : C ⥤ Type`. For `X̌ = pt` it is the classifying prestack `pt/Ǧ`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §11.3(i), unnumbered, prose.
Catalogue: rt-con-construction-loc-x-betti-context. -/
def quotientPrestack (G : C ⥤ GrpCat.{v}) (X : C ⥤ Type v)
    [inst : ∀ c, MulAction (G.obj c) (X.obj c)]
    (hX : ∀ {c c' : C} (f : c ⟶ c') (g : G.obj c) (x : X.obj c),
      X.map f (g • x) = (G.map f).hom g • X.map f x) : C ⥤ Cat.{v, v} :=
  have key : ∀ {M Y : Type v} [Group M] [MulAction M Y] {p q : ActionCategory M Y} (h : p = q),
      (eqToHom h).val = 1 := by
    intro M Y _ _ p q h; subst h; rfl
  have ext : ∀ {M Y M' Y' : Type v} [Group M] [MulAction M Y] [Group M'] [MulAction M' Y']
      (F F' : ActionCategory M Y ⥤ ActionCategory M' Y'), (∀ x, (F.obj x).back = (F'.obj x).back) →
      (∀ {x y} (m : x ⟶ y), (F.map m).val = (F'.map m).val) → F = F' := by
    intro M Y M' Y' _ _ _ _ F F' hobj hmap
    refine CategoryTheory.Functor.ext (fun x => ?_) (h_map := fun x y m => Subtype.ext ?_)
    · rw [← ActionCategory.back_coe (F.obj x), hobj, ActionCategory.back_coe]
    · rw [ActionCategory.comp_val, ActionCategory.comp_val, key, key, mul_one, one_mul]
      exact hmap m
  { obj c := Cat.of (ActionCategory (G.obj c) (X.obj c))
    map f := (ActionCategory.map (G.map f).hom (fun x => X.map f x) (hX f)).toCatHom
    map_id c := Cat.Hom.ext (ext _ _ (fun x => Functor.map_id_apply X c x.back)
      (fun m => show (G.map (𝟙 c)).hom m.val = m.val by
        simp only [CategoryTheory.Functor.map_id, GrpCat.hom_id, MonoidHom.id_apply]))
    map_comp f g := Cat.Hom.ext (ext _ _ (fun x => Functor.map_comp_apply X f g x.back)
      (fun m => show (G.map (f ≫ g)).hom m.val = (G.map g).hom ((G.map f).hom m.val) by
        simp only [Functor.map_comp, GrpCat.hom_comp, MonoidHom.coe_comp, Function.comp_apply])) }

/-- `Loc^X̌_Ǧ(S) := Map(S_Betti, X̌/Ǧ)`, the moduli prestack of `X̌`-twisted Betti `Ǧ`-local systems
on a space `S`: its groupoid of `c`-points is `Fun(Π₁S, X̌(c)//Ǧ(c))`, a local system `ρ` (a
`Ǧ(c)`-label on every path class, multiplicative under concatenation) together with a flat section
(a point `s(x) ∈ X̌(c)` at each `x ∈ S`, with `s(y) = ρ(γ) • s(x)` along `γ : x → y`).
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §11.3(i), unnumbered, prose.
Catalogue: rt-con-construction-loc-x-betti-context. -/
def twistedBettiLocalSystems (G : C ⥤ GrpCat.{v}) (X : C ⥤ Type v)
    [inst : ∀ c, MulAction (G.obj c) (X.obj c)]
    (hX : ∀ {c c' : C} (f : c ⟶ c') (g : G.obj c) (x : X.obj c),
      X.map f (g • x) = (G.map f).hom g • X.map f x)
    (S : Type w) [TopologicalSpace S] : C ⥤ Cat.{max w v, max w v} :=
  quotientPrestack G X hX ⋙ Cat.exp (FundamentalGroupoid S)

/-- The Betti stack `Loc_Ǧ(S) := Map(S_Betti, pt/Ǧ)` of `Ǧ`-local systems on a space `S` (the
character stack): its groupoid of `c`-points is `Fun(Π₁S, BǦ(c))`, the representations of the
fundamental groupoid of `S` in `Ǧ(c)`, with morphisms the conjugating families of elements of
`Ǧ(c)`. It is `Loc^X̌_Ǧ(S)` for `X̌ = pt`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §C.2, unnumbered.
Catalogue: rt-def-betti-stack-local-systems. -/
def bettiLocalSystems (G : C ⥤ GrpCat.{v}) (S : Type w) [TopologicalSpace S] :
    C ⥤ Cat.{max w v, max w v} :=
  twistedBettiLocalSystems G ((Functor.const C).obj PUnit.{v + 1})
    (inst := fun c => inferInstanceAs (MulAction (G.obj c) PUnit)) (fun _ _ _ => rfl) S

/-- The projection `Loc^X̌_Ǧ(S) → Loc_Ǧ(S)`, forgetting the flat section: induced by `X̌ → pt`. Its
target is `bettiLocalSystems G S` (definitionally). The exponent of `Map(S_Betti, -)` is read off
`twistedBettiLocalSystems` by unification rather than restated.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §11.3(i), unnumbered, prose.
Catalogue: rt-con-construction-loc-x-betti-context. -/
def twistedBettiLocalSystemsToBetti (G : C ⥤ GrpCat.{v}) (X : C ⥤ Type v)
    [inst : ∀ c, MulAction (G.obj c) (X.obj c)]
    (hX : ∀ {c c' : C} (f : c ⟶ c') (g : G.obj c) (x : X.obj c),
      X.map f (g • x) = (G.map f).hom g • X.map f x) (S : Type w) [TopologicalSpace S] :
    twistedBettiLocalSystems G X hX S ⟶ twistedBettiLocalSystems G ((Functor.const C).obj PUnit)
      (inst := fun c => inferInstanceAs (MulAction (G.obj c) PUnit)) (fun _ _ _ => rfl) S :=
  Functor.whiskerRight
    { app c := (ActionCategory.map (Y := PUnit.{v + 1}) (MonoidHom.id (G.obj c)) (fun _ => .unit)
        (fun _ _ => rfl)).toCatHom
      naturality _ _ _ := Cat.Hom.ext (CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => by
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id])) }
    (Cat.exp _)

variable {k : Type u} [Field k]

/-- A `Ǧ(R)`-local system `F` on a groupoid `Γ` (for us `Π₁S`) has *restricted variation* when,
for every finite-dimensional representation `ρ : Ǧ → GL_V` (the library's
`AffineGroupScheme.Representation`, `V ∈ Rep(Ǧ)`), `R ⊗_k V` is a locally finite representation
of every vertex group: for every object `x` and vector `v ∈ R ⊗_k V`, the `k`-span of the orbit
`{ρ(γ) v | γ : x → x}` is finite-dimensional.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §C.2, unnumbered.
Catalogue: rt-def-stack-local-systems-restricted-variation-loc-et. -/
def IsRestrictedVariation (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) {Γ : Type*} [Groupoid Γ]
    {R : CommAlgCat.{u} k} (F : Γ ⥤ ActionCategory (G.obj R) PUnit.{u + 1}) : Prop :=
  ∀ (V : Type u) [AddCommGroup V] [Module k V] [Module.Finite k V]
    (ρ : AffineGroupScheme.Representation G V) (x : Γ) (v : R ⊗[k] V),
    (Submodule.span k (Set.range fun γ : x ⟶ x =>
      ((show LinearMap.GeneralLinearGroup R (R ⊗[k] V) from (ρ.app R).hom (F.map γ).val) :
        Module.End R (R ⊗[k] V)) v)).FG

/-- `Loc^et_Ǧ(S)`, the stack of local systems of restricted variation: the full sub-prestack of
`Loc_Ǧ(S)` whose `R`-points are the local systems of restricted variation (the `Ǧ(R)`-local
systems `F` with `R ⊗_k V` locally finite for every `V ∈ Rep(Ǧ)`), for `Ǧ` a group functor on
commutative `k`-algebras (the source's case: an affine algebraic group,
`AffineGroupScheme.IsAlgebraicGroup`). It is a predicate on `Fun(Π₁S, BǦ(R))`, which is
`(bettiLocalSystems G S).obj R` definitionally.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §C.2, unnumbered.
Catalogue: rt-def-stack-local-systems-restricted-variation-loc-et. -/
def restrictedVariationLocalSystems (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) (S : Type w)
    [TopologicalSpace S] (R : CommAlgCat.{u} k) :
    ObjectProperty (FundamentalGroupoid S ⥤ ActionCategory (G.obj R) PUnit.{u + 1}) :=
  fun F => IsRestrictedVariation G F

end AlgebraicGeometry
