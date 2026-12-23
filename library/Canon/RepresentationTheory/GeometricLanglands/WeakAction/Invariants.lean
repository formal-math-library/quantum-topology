import Canon.AlgebraicGeometry.Prestack.Descent
import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
import Mathlib.CategoryTheory.Monad.Algebra
import Mathlib.CategoryTheory.Monoidal.Action.Basic
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.CategoryTheory.Monoidal.Transport

universe v u v' u'

noncomputable section

open CategoryTheory Limits Opposite MonoidalCategory Simplicial
open scoped CategoryTheory.Bicategory

namespace CategoryTheory

/-- The coaction comonad `M ↦ M ⊗ O(K)` of a linear algebraic group `K` on a category `C`, with the
point `M = M ⊗ E → M ⊗ O(K)` induced by the unit `E → O(K)` (`ε(1) = 1`, `Δ(1) = 1 ⊗ 1`).
See more: zhu-intro-affine-grassmannians, §5.5, unnumbered (p. 76).
Catalogue: rt-con-invariants-representation. -/
structure CoactionComonad (C : Type u) [Category.{v} C] extends Comonad C where
  /-- The point `M → M ⊗ O(K)`, `m ↦ m ⊗ 1`. -/
  point : 𝟭 C ⟶ toFunctor
  point_ε (X : C) : point.app X ≫ ε.app X = 𝟙 X
  point_δ (X : C) : point.app X ≫ δ.app X = point.app X ≫ toFunctor.map (point.app X)

namespace CoactionComonad

variable {C : Type u} [Category.{v} C] (T : CoactionComonad.{v} C)

/-- The trivial representation `M` with coaction `m ↦ m ⊗ 1`, as a functor `C ⥤ Rep(K, C)`.
See more: zhu-intro-affine-grassmannians, §5.5, unnumbered (p. 76).
Catalogue: rt-con-invariants-representation. -/
def trivial : C ⥤ T.Coalgebra where
  obj X := { A := X, a := T.point.app X, counit := T.point_ε X, coassoc := T.point_δ X }
  map f := { f := f, h := (T.point.naturality f).symm }

section Diagonal

variable [MonoidalCategory C]

/-- The diagonal structure of `Rep(K, C)` for `C` monoidal: a lax monoidal structure on
`M ↦ M ⊗ O(K)` (`μ : (M ⊗ O(K)) ⊗ (N ⊗ O(K)) → M ⊗ N ⊗ O(K)` from the multiplication of `O(K)`,
`𝟙 → 𝟙 ⊗ O(K)` from its unit) for which `ε`, `δ` and the point are monoidal transformations
(`ε`, `Δ` and the unit of `O(K)` are algebra maps).
See more: zhu-intro-affine-grassmannians, §5.5, unnumbered (p. 76).
Catalogue: rt-con-invariants-representation. -/
class Diagonal where
  /-- The lax monoidal structure `μ`, `ε` of `M ↦ M ⊗ O(K)`. -/
  [laxMonoidal : T.toFunctor.LaxMonoidal]
  isMonoidal_ε : NatTrans.IsMonoidal T.ε
  isMonoidal_δ : NatTrans.IsMonoidal T.δ
  isMonoidal_point : NatTrans.IsMonoidal T.point

attribute [instance_reducible, instance] Diagonal.laxMonoidal
attribute [instance] Diagonal.isMonoidal_ε Diagonal.isMonoidal_δ Diagonal.isMonoidal_point

open Functor.LaxMonoidal in
/-- The tensor product `M ⊗ N ∈ Rep(K, C)` with the diagonal coaction
`M ⊗ N → (M ⊗ O(K)) ⊗ (N ⊗ O(K)) → M ⊗ N ⊗ O(K)`, `(ρ ⊗ σ) ≫ μ`.
See more: zhu-intro-affine-grassmannians, §5.5, unnumbered (p. 76).
Catalogue: rt-con-invariants-representation. -/
def tensorCoalgebra [T.Diagonal] (M N : T.Coalgebra) : T.Coalgebra where
  A := M.A ⊗ N.A
  a := (M.a ⊗ₘ N.a) ≫ μ T.toFunctor M.A N.A
  counit := by
    rw [Category.assoc, NatTrans.IsMonoidal.tensor, Functor.LaxMonoidal.id_μ, Category.comp_id,
      tensorHom_comp_tensorHom, M.counit, N.counit, id_tensorHom_id]
  coassoc := by
    rw [Category.assoc, NatTrans.IsMonoidal.tensor, Functor.LaxMonoidal.comp_μ,
      tensorHom_comp_tensorHom_assoc, M.coassoc, N.coassoc, ← tensorHom_comp_tensorHom_assoc,
      μ_natural_assoc, Functor.map_comp]
    simp only [Category.assoc]

open Functor.LaxMonoidal in
/-- The unit `𝟙 ∈ Rep(K, C)`, with coaction `ε : 𝟙 → T 𝟙` of the lax monoidal structure
(the trivial coaction on `𝟙`, as the point is monoidal).
See more: zhu-intro-affine-grassmannians, §5.5, unnumbered (p. 76).
Catalogue: rt-con-invariants-representation. -/
def unitCoalgebra [T.Diagonal] : T.Coalgebra where
  A := 𝟙_ C
  a := ε T.toFunctor
  counit := by
    rw [NatTrans.IsMonoidal.unit]; rfl
  coassoc := by
    rw [NatTrans.IsMonoidal.unit]; rfl

open Functor.LaxMonoidal in
/-- The tensor product, unit, associator and unitors of `Rep(K, C)`, those of `C` on the
underlying objects and maps.
See more: zhu-intro-affine-grassmannians, §5.5, unnumbered (p. 76).
Catalogue: rt-con-invariants-representation. -/
instance monoidalCategoryStructCoalgebra [T.Diagonal] : MonoidalCategoryStruct T.Coalgebra where
  tensorObj := T.tensorCoalgebra
  whiskerLeft M _ _ f :=
    { f := M.A ◁ f.f
      h := by
        simp only [tensorCoalgebra, Category.assoc, ← id_tensorHom, ← μ_natural,
          tensorHom_comp_tensorHom_assoc, Functor.map_id, Category.comp_id, Category.id_comp,
          Comonad.Coalgebra.Hom.h] }
  whiskerRight f N :=
    { f := f.f ▷ N.A
      h := by
        simp only [tensorCoalgebra, Category.assoc, ← tensorHom_id, ← μ_natural,
          tensorHom_comp_tensorHom_assoc, Functor.map_id, Category.comp_id, Category.id_comp,
          Comonad.Coalgebra.Hom.h] }
  tensorHom f g :=
    { f := f.f ⊗ₘ g.f
      h := by
        simp only [tensorCoalgebra, Category.assoc, ← μ_natural, tensorHom_comp_tensorHom_assoc,
          Comonad.Coalgebra.Hom.h] }
  tensorUnit := T.unitCoalgebra
  associator M N P := Comonad.Coalgebra.isoMk (α_ M.A N.A P.A) (by
    have e₁ : ((M.a ⊗ₘ N.a) ≫ μ T.toFunctor M.A N.A) ⊗ₘ P.a =
        ((M.a ⊗ₘ N.a) ⊗ₘ P.a) ≫ μ T.toFunctor M.A N.A ▷ T.obj P.A := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
    have e₂ : M.a ⊗ₘ ((N.a ⊗ₘ P.a) ≫ μ T.toFunctor N.A P.A) =
        (M.a ⊗ₘ (N.a ⊗ₘ P.a)) ≫ T.obj M.A ◁ μ T.toFunctor N.A P.A := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
    dsimp only [tensorCoalgebra]
    rw [e₁, e₂, Category.assoc, Category.assoc, associativity, associator_naturality_assoc]
    simp only [Category.assoc])
  leftUnitor M := Comonad.Coalgebra.isoMk (λ_ M.A) (by
    have e : ε T.toFunctor ⊗ₘ M.a = 𝟙_ C ◁ M.a ≫ ε T.toFunctor ▷ T.obj M.A := by
      rw [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp,
        Category.comp_id]
    dsimp only [tensorCoalgebra, unitCoalgebra]
    rw [e, Category.assoc, Category.assoc, ← left_unitality, leftUnitor_naturality])
  rightUnitor M := Comonad.Coalgebra.isoMk (ρ_ M.A) (by
    have e : M.a ⊗ₘ ε T.toFunctor = M.a ▷ 𝟙_ C ≫ T.obj M.A ◁ ε T.toFunctor := by
      rw [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp,
        Category.comp_id]
    dsimp only [tensorCoalgebra, unitCoalgebra]
    rw [e, Category.assoc, Category.assoc, ← right_unitality, rightUnitor_naturality])

/-- The diagonal monoidal structure on `Rep(K, C)`: `M ⊗ N` with the diagonal coaction, induced
along the faithful forgetful functor `Rep(K, C) ⥤ C` (Mathlib's `Monoidal.induced`).
See more: zhu-intro-affine-grassmannians, §5.5, unnumbered (p. 76).
Catalogue: rt-con-invariants-representation. -/
instance monoidalCategoryCoalgebra [T.Diagonal] : MonoidalCategory T.Coalgebra :=
  Monoidal.induced T.forget
    { μIso _ _ := Iso.refl _
      εIso := Iso.refl _
      whiskerLeft_eq _ _ _ _ := (Category.comp_id _).symm.trans (Category.id_comp _).symm
      whiskerRight_eq _ _ := (Category.comp_id _).symm.trans (Category.id_comp _).symm
      tensorHom_eq _ _ := (Category.comp_id _).symm.trans (Category.id_comp _).symm
      associator_eq _ _ _ := by
        show (MonoidalCategory.associator _ _ _).hom =
          (𝟙 _ ≫ (𝟙 _ ⊗ₘ 𝟙 _)) ≫ (MonoidalCategory.associator _ _ _).hom ≫ ((𝟙 _ ⊗ₘ 𝟙 _) ≫ 𝟙 _)
        simp only [id_tensorHom_id, Category.id_comp, Category.comp_id]
      leftUnitor_eq _ := by
        show (leftUnitor _).hom = (𝟙 _ ≫ (𝟙 _ ⊗ₘ 𝟙 _)) ≫ (leftUnitor _).hom
        simp only [id_tensorHom_id, Category.id_comp]
      rightUnitor_eq _ := by
        show (rightUnitor _).hom = (𝟙 _ ≫ (𝟙 _ ⊗ₘ 𝟙 _)) ≫ (rightUnitor _).hom
        simp only [id_tensorHom_id, Category.id_comp] }

end Diagonal

section RightAction

open MonoidalRightAction

variable {𝒱 : Type u'} [Category.{v'} 𝒱] [MonoidalCategory 𝒱] (T₀ : CoactionComonad.{v'} 𝒱)
  [MonoidalRightAction 𝒱 C]

/-- The compatibility of the coaction comonad `T` of `K` on `C` with an action `M ⊙ᵣ V` of
`𝒱 = Vect_E` on `C` (Mathlib's `MonoidalRightAction`), for `T₀` the coaction comonad of `K` on `𝒱`
(`Rep(K) = T₀.Coalgebra`): a natural `μ : (M ⊗ O(K)) ⊗ (V ⊗ O(K)) → (M ⊗ V) ⊗ O(K)` from the
multiplication of `O(K)`, compatible with `ε`, `δ` and the point.
See more: zhu-intro-affine-grassmannians, §5.5, unnumbered (p. 76).
Catalogue: rt-con-invariants-representation. -/
class RightActionCompat where
  /-- The comparison `T M ⊙ᵣ T₀ V ⟶ T (M ⊙ᵣ V)`, `m ⊗ f ⊗ v ⊗ f' ↦ m ⊗ v ⊗ f f'`. -/
  μ (M : C) (V : 𝒱) : T.obj M ⊙ᵣ T₀.obj V ⟶ T.obj (M ⊙ᵣ V)
  μ_natural {M M' : C} {V V' : 𝒱} (f : M ⟶ M') (g : V ⟶ V') :
    (T.map f ⊙ᵣₘ T₀.map g) ≫ μ M' V' = μ M V ≫ T.map (f ⊙ᵣₘ g)
  μ_ε (M : C) (V : 𝒱) : μ M V ≫ T.ε.app (M ⊙ᵣ V) = T.ε.app M ⊙ᵣₘ T₀.ε.app V
  μ_δ (M : C) (V : 𝒱) : μ M V ≫ T.δ.app (M ⊙ᵣ V) =
    (T.δ.app M ⊙ᵣₘ T₀.δ.app V) ≫ μ (T.obj M) (T₀.obj V) ≫ T.map (μ M V)
  point_μ (M : C) (V : 𝒱) :
    (T.point.app M ⊙ᵣₘ T₀.point.app V) ≫ μ M V = T.point.app (M ⊙ᵣ V)

/-- The tensor product `M ⊗ V ∈ Rep(K, C)` of `M ∈ Rep(K, C)` and a `K`-representation
`V ∈ Rep(K)`, with coaction `M ⊙ᵣ V → (M ⊗ O(K)) ⊙ᵣ (V ⊗ O(K)) → (M ⊙ᵣ V) ⊗ O(K)`, `(ρ ⊙ σ) ≫ μ`.
See more: zhu-intro-affine-grassmannians, §5.5, unnumbered (p. 76).
Catalogue: rt-con-invariants-representation. -/
def actionCoalgebra [T.RightActionCompat T₀] (M : T.Coalgebra) (V : T₀.Coalgebra) :
    T.Coalgebra where
  A := M.A ⊙ᵣ V.A
  a := (M.a ⊙ᵣₘ V.a) ≫ RightActionCompat.μ (T := T) (T₀ := T₀) M.A V.A
  counit := by
    rw [Category.assoc, RightActionCompat.μ_ε, ← actionHom_comp, M.counit, V.counit,
      id_actionHom, actionHomRight_id]
  coassoc := by
    rw [Category.assoc, RightActionCompat.μ_δ, ← actionHom_comp_assoc, M.coassoc, V.coassoc,
      actionHom_comp_assoc, ← Category.assoc (T.map M.a ⊙ᵣₘ T₀.map V.a),
      RightActionCompat.μ_natural, Functor.map_comp]
    simp only [Category.assoc]

end RightAction

section Lift

variable {D : Type u'} [Category.{v'} D]

/-- The data lifting `F : C ⥤ D` to `Rep(K, C) ⥤ Rep(K, D)`: a transformation
`τ : F(M ⊗ O(K)) → F(M) ⊗ O(K)` (an isomorphism for `F` additive) compatible with `ε`, `δ` and the
point.
See more: zhu-intro-affine-grassmannians, §5.5, unnumbered (p. 76).
Catalogue: rt-con-invariants-representation. -/
structure LiftData (T' : CoactionComonad.{v'} D) (F : C ⥤ D) where
  /-- The comparison `F(M ⊗ O(K)) → F(M) ⊗ O(K)`. -/
  τ : T.toFunctor ⋙ F ⟶ F ⋙ T'.toFunctor
  app_ε (X : C) : τ.app X ≫ T'.ε.app (F.obj X) = F.map (T.ε.app X)
  app_δ (X : C) : F.map (T.δ.app X) ≫ τ.app (T.obj X) ≫ T'.map (τ.app X) =
    τ.app X ≫ T'.δ.app (F.obj X)
  app_point (X : C) : F.map (T.point.app X) ≫ τ.app X = T'.point.app (F.obj X)

variable {T} {T' : CoactionComonad.{v'} D} {F : C ⥤ D}

/-- The lift `Rep(K, C) ⥤ Rep(K, D)` of `F : C ⥤ D` along `L`: `(M, ρ) ↦ (F M, F ρ ≫ τ)`.
See more: zhu-intro-affine-grassmannians, §5.5, unnumbered (p. 76).
Catalogue: rt-con-invariants-representation. -/
def LiftData.functor (L : T.LiftData T' F) : T.Coalgebra ⥤ T'.Coalgebra where
  obj M :=
    { A := F.obj M.A
      a := F.map M.a ≫ L.τ.app M.A
      counit := by rw [Category.assoc, L.app_ε, ← F.map_comp, M.counit, F.map_id]
      coassoc := by
        rw [Category.assoc, ← L.app_δ, ← F.map_comp_assoc, M.coassoc, F.map_comp_assoc,
          ← Functor.comp_map, L.τ.naturality_assoc, Functor.comp_map, ← Functor.map_comp,
          Category.assoc] }
  map f :=
    { f := F.map f.f
      h := by
        dsimp only
        rw [Category.assoc, ← Functor.comp_map F T'.toFunctor, ← L.τ.naturality, Functor.comp_map,
          ← F.map_comp_assoc, f.h, F.map_comp_assoc] }
  map_id _ := Comonad.Coalgebra.Hom.ext (F.map_id _)
  map_comp _ _ := Comonad.Coalgebra.Hom.ext (F.map_comp _ _)

end Lift

variable [HasEqualizers C]

/-- The invariants `M^K` of `M ∈ Rep(K, C)`: the equalizer of the coaction `ρ : M → M ⊗ O(K)` and
the map `M = M ⊗_E E → M ⊗_E O(K)` induced by the unit `E → O(K)`.
See more: zhu-intro-affine-grassmannians, §5.5, unnumbered (p. 76).
Catalogue: rt-con-invariants-representation. -/
abbrev invariants (M : T.Coalgebra) : C :=
  equalizer M.a (T.point.app M.A)

/-- The invariants functor `Rep(K, C) ⥤ C`, `M ↦ M^K`, on morphisms by the universal property.
See more: zhu-intro-affine-grassmannians, §5.5, unnumbered (p. 76).
Catalogue: rt-con-invariants-representation. -/
def invariantsFunctor : T.Coalgebra ⥤ C where
  obj := T.invariants
  map {M N} f := equalizer.lift (equalizer.ι _ _ ≫ f.f) (by
    first
    | rfl
    | rw [Category.assoc, ← f.h, ← Category.assoc, equalizer.condition, Category.assoc,
        Category.assoc]
      exact congrArg _ (T.point.naturality f.f).symm)
  map_id _ := equalizer.hom_ext (by
    simp only [Comonad.Coalgebra.id_f, Category.comp_id, limit.lift_π, Fork.ofι_pt,
      Fork.ofι_π_app, Category.id_comp])
  map_comp _ _ := equalizer.hom_ext (by
    simp only [Comonad.Coalgebra.comp_f, limit.lift_π, Fork.ofι_pt, Fork.ofι_π_app,
      Category.assoc, limit.lift_π_assoc, parallelPair_obj_zero])

end CoactionComonad

namespace Pseudofunctor

/-- The invariants category `C^G := Tot(C_•)` of a category acted on by `G`, defined as the
totalization of the cosimplicial category `C_•` encoding the action.
See more: arinkin-gaitsgory-singular-support, §A.1.1, unnumbered.
Catalogue: rt-con-invariants-category-c-g. -/
abbrev invariantsCategory (Cdot : LocallyDiscrete SimplexCategory ⥤ᵖ Cat.{v', u'}) : Type _ :=
  Tot Cdot

/-- The forgetful functor `C^G ⥤ C = C_0`, the evaluation `Tot.eval` of `Tot C_•` at `[0]`.
See more: arinkin-gaitsgory-singular-support, §A.1.1, unnumbered.
Catalogue: rt-con-invariants-category-c-g. -/
abbrev invariantsForget (Cdot : LocallyDiscrete SimplexCategory ⥤ᵖ Cat.{v', u'}) :=
  Tot.eval Cdot ⦋0⦌

variable {𝒞 : Type u} [Category.{v} 𝒞] (D : LocallyDiscrete 𝒞ᵒᵖ ⥤ᵖ Cat.{v', u'})
  (N : SimplicialObject 𝒞)

/-- The `G`-equivariant category `D(Y)^G := Tot D(G_•)` of a groupoid `G ⇉ Y` with nerve `G_•`.
See more: gaitsgory-contractibility-rational-maps, §4.4.3, unnumbered.
Catalogue: rt-def-equivariant-category. -/
abbrev equivariantCategory : Type _ :=
  invariantsCategory (N.rightOp.toPseudofunctor.comp D)

/-- The pullback `D(G_m) ⥤ D(G_n)` along `G_n → G_m`, for `θ : [m] → [n]`.
See more: gaitsgory-outline-gl2, §5.6.1.
Catalogue: rt-con-twisted-equivariant-category-good. -/
abbrev nervePullback {m n : SimplexCategory} (θ : m ⟶ n) :
    D.obj ⟨op (N.obj (op m))⟩ ⥤ D.obj ⟨op (N.obj (op n))⟩ :=
  (D.map (N.map θ.op).op.toLoc).toFunctor

/-- The compositor `θ''^* ≅ θ^* ⋙ θ'^*` of the pullbacks along the nerve, for
`θ ≫ θ' = θ''`.
See more: gaitsgory-outline-gl2, §5.6.1.
Catalogue: rt-con-twisted-equivariant-category-good. -/
def nervePullbackComp {l m n : SimplexCategory} (θ : l ⟶ m) (θ' : m ⟶ n) (θ'' : l ⟶ n)
    (h : θ ≫ θ' = θ'') :
    nervePullback D N θ'' ≅ nervePullback D N θ ⋙ nervePullback D N θ' :=
  Cat.Hom.toNatIso (D.mapComp' _ _ _ (by
    subst h; simp only [op_comp, Functor.map_comp, Quiver.Hom.comp_toLoc]))

/-- The unitor `𝟙^* ≅ 𝟭` of the pullbacks along the nerve.
See more: gaitsgory-outline-gl2, §5.6.1.
Catalogue: rt-con-twisted-equivariant-category-good. -/
def nervePullbackId (n : SimplexCategory) : nervePullback D N (𝟙 n) ≅ 𝟭 _ :=
  Cat.Hom.toNatIso (D.mapId' _ (by simp only [op_id, Functor.map_id, Quiver.Hom.id_toLoc]))

/-- The edge `[1] → [n]`, `0 ↦ 0`, `1 ↦ θ(0)`, picking the arrow `y₀ → y_{θ(0)}` of
`(y₀ → ⋯ → yₙ) ∈ G_n`.
See more: gaitsgory-outline-gl2, §5.6.1.
Catalogue: rt-con-twisted-equivariant-category-good. -/
def twistEdge {m n : SimplexCategory} (θ : m ⟶ n) : ⦋1⦌ ⟶ n :=
  SimplexCategory.mkOfLe (n := n.len) 0 (θ.toOrderHom 0) (Fin.zero_le _)

/-- The `2`-simplex `(0, θ'(0), θ'(θ(0)))` of `[n]`, for `θ : [l] → [m]`, `θ' : [m] → [n]`;
its faces `d₂`, `d₀`, `d₁` are the edges `twistEdge θ'`, `twistEdge θ ≫ θ'`, `twistEdge (θ ≫ θ')`.
See more: gaitsgory-outline-gl2, §5.6.1.
Catalogue: rt-con-twisted-equivariant-category-good. -/
def twistSimplex {l m n : SimplexCategory} (θ : l ⟶ m) (θ' : m ⟶ n) : ⦋2⦌ ⟶ n :=
  SimplexCategory.mkOfLeComp (n := n.len) 0 (θ'.toOrderHom 0) (θ'.toOrderHom (θ.toOrderHom 0))
    (Fin.zero_le _) (θ'.toOrderHom.monotone (Fin.zero_le _))

section Twist

variable [∀ X : 𝒞, MonoidalCategory (D.obj ⟨op X⟩)]
  [∀ {X Y : 𝒞} (f : X ⟶ Y), (D.map f.op.toLoc).toFunctor.Monoidal]
  (E : D.obj ⟨op (N.obj (op ⦋1⦌))⟩)

/-- The twisting object `L_θ ∈ D(G_n)`, the pullback of `ℰ` along `twistEdge θ`.
See more: gaitsgory-outline-gl2, §5.6.1.
Catalogue: rt-con-twisted-equivariant-category-good. -/
abbrev twistObj {m n : SimplexCategory} (θ : m ⟶ n) : D.obj ⟨op (N.obj (op n))⟩ :=
  (nervePullback D N (twistEdge θ)).obj E

/-- The twisted pullback `L_θ ⊗ θ^* : D(G_m) ⥤ D(G_n)`.
See more: gaitsgory-outline-gl2, §5.6.1.
Catalogue: rt-con-twisted-equivariant-category-good. -/
abbrev twistFunctor {m n : SimplexCategory} (θ : m ⟶ n) :
    D.obj ⟨op (N.obj (op m))⟩ ⥤ D.obj ⟨op (N.obj (op n))⟩ :=
  nervePullback D N θ ⋙ tensorLeft (twistObj D N E θ)

/-- `L_{θ'} ⊗ θ'^* L_θ ≅ L_{θ ≫ θ'}`, the multiplication
`μ : d₁^*ℰ ≅ d₂^*ℰ ⊗ d₀^*ℰ` pulled back along `twistSimplex θ θ'`.
See more: gaitsgory-outline-gl2, §5.6.1.
Catalogue: rt-con-twisted-equivariant-category-good. -/
def twistMul
    (mul : (nervePullback D N (SimplexCategory.δ 1)).obj E ≅
      (nervePullback D N (SimplexCategory.δ 2)).obj E ⊗
        (nervePullback D N (SimplexCategory.δ 0)).obj E)
    {l m n : SimplexCategory} (θ : l ⟶ m) (θ' : m ⟶ n) :
    twistObj D N E θ' ⊗ (nervePullback D N θ').obj (twistObj D N E θ) ≅
      twistObj D N E (θ ≫ θ') :=
  tensorIso
      ((nervePullbackComp D N (SimplexCategory.δ 2) (twistSimplex θ θ') (twistEdge θ')
        (by ext i; fin_cases i <;> rfl)).app E)
      (((nervePullbackComp D N (twistEdge θ) θ' _ rfl).app E).symm ≪≫
        (nervePullbackComp D N (SimplexCategory.δ 0) (twistSimplex θ θ') (twistEdge θ ≫ θ')
          (by ext i; fin_cases i <;> rfl)).app E) ≪≫
    Functor.Monoidal.μIso (nervePullback D N (twistSimplex θ θ')) _ _ ≪≫
    (nervePullback D N (twistSimplex θ θ')).mapIso mul.symm ≪≫
    ((nervePullbackComp D N (SimplexCategory.δ 1) (twistSimplex θ θ') (twistEdge (θ ≫ θ'))
      (by ext i; fin_cases i <;> rfl)).app E).symm

/-- `L_{𝟙} ≅ 𝟙`, the unit `s₀^*ℰ ≅ 𝟙` of `ℰ` pulled back along the vertex `0` of `[n]`.
See more: gaitsgory-outline-gl2, §5.6.1.
Catalogue: rt-con-twisted-equivariant-category-good. -/
def twistUnit (unit : (nervePullback D N (SimplexCategory.σ (n := 0) 0)).obj E ≅ 𝟙_ _)
    (n : SimplexCategory) : twistObj D N E (𝟙 n) ≅ 𝟙_ _ :=
  (nervePullbackComp D N (SimplexCategory.σ 0) (SimplexCategory.const ⦋0⦌ n 0) (twistEdge (𝟙 n))
      (by ext i; fin_cases i <;> rfl)).app E ≪≫
    (nervePullback D N (SimplexCategory.const ⦋0⦌ n 0)).mapIso unit ≪≫
    (Functor.Monoidal.εIso _).symm

/-- The compositor `(L_{θ'} ⊗ θ'^*) ∘ (L_θ ⊗ θ^*) ≅ L_{θ ≫ θ'} ⊗ (θ ≫ θ')^*` of the twisted
pullbacks, from the monoidal structure of `θ'^*`, `twistMul` and the compositor of `D`.
See more: gaitsgory-outline-gl2, §5.6.1.
Catalogue: rt-con-twisted-equivariant-category-good. -/
def twistComp
    (mul : (nervePullback D N (SimplexCategory.δ 1)).obj E ≅
      (nervePullback D N (SimplexCategory.δ 2)).obj E ⊗
        (nervePullback D N (SimplexCategory.δ 0)).obj E)
    {l m n : SimplexCategory} (θ : l ⟶ m) (θ' : m ⟶ n) :
    twistFunctor D N E θ ⋙ twistFunctor D N E θ' ≅ twistFunctor D N E (θ ≫ θ') :=
  NatIso.ofComponents
    (fun M => whiskerLeftIso (twistObj D N E θ')
        (Functor.Monoidal.μIso (nervePullback D N θ') _ _).symm ≪≫
      (MonoidalCategory.associator _ _ _).symm ≪≫
      tensorIso (twistMul D N E mul θ θ') ((nervePullbackComp D N θ θ' _ rfl).app M).symm)
    (fun f => by
      simp only [Functor.comp_obj, curriedTensor_obj_obj, Functor.comp_map, curriedTensor_obj_map,
        Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, Functor.Monoidal.μIso_inv, tensorIso_hom,
        Iso.app_inv, Category.assoc]
      have hδ := Functor.OplaxMonoidal.δ_natural_right (nervePullback D N θ') (twistObj D N E θ)
        ((nervePullback D N θ).map f)
      rw [← whiskerLeft_comp_assoc, ← hδ, whiskerLeft_comp_assoc,
        associator_inv_naturality_right_assoc, ← id_tensorHom (_ ⊗ _), tensorHom_comp_tensorHom,
        ← id_tensorHom (twistObj D N E (θ ≫ θ')), tensorHom_comp_tensorHom, Category.id_comp,
        Category.comp_id]
      erw [(nervePullbackComp D N θ θ' _ rfl).inv.naturality f])

/-- The unitor `L_{𝟙} ⊗ 𝟙^* ≅ 𝟭` of the twisted pullbacks, from `twistUnit`.
See more: gaitsgory-outline-gl2, §5.6.1.
Catalogue: rt-con-twisted-equivariant-category-good. -/
def twistIdIso (unit : (nervePullback D N (SimplexCategory.σ (n := 0) 0)).obj E ≅ 𝟙_ _)
    (n : SimplexCategory) : twistFunctor D N E (𝟙 n) ≅ 𝟭 _ :=
  NatIso.ofComponents
    (fun M => tensorIso (twistUnit D N E unit n) ((nervePullbackId D N n).app M) ≪≫ λ_ M)
    (fun f => by
      simp only [Functor.comp_obj, curriedTensor_obj_obj, Functor.id_obj, Functor.comp_map,
        curriedTensor_obj_map, Iso.trans_hom, tensorIso_hom, Iso.app_hom, Functor.id_map,
        Category.assoc]
      rw [← leftUnitor_naturality, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, ← id_tensorHom,
        tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id]
      erw [(nervePullbackId D N n).hom.naturality f]
      rfl)

/-- A multiplicative structure on `ℰ = χ^* exp ∈ D(G_1)`: `μ : ℰ_{gh} ≅ ℰ_g ⊗ ℰ_h` on `G_2`
(`d₁^*ℰ ≅ d₂^*ℰ ⊗ d₀^*ℰ`) and `ℰ|_{units} ≅ 𝟙` on `G_0` (`s₀^*ℰ ≅ 𝟙`), with the associativity and
unit laws, stated through the compositors they induce on the twisted pullbacks `L_θ ⊗ θ^*` (these
laws also carry the compatibility of `D`'s compositors with the monoidal pullbacks). For
`ℰ = χ^* exp` they come from `χ` being a character and `exp` a character sheaf.
See more: gaitsgory-outline-gl2, §5.6.1.
Catalogue: rt-con-twisted-equivariant-category-good. -/
structure CosimplicialTwist where
  /-- The multiplication `ℰ_{gh} ≅ ℰ_g ⊗ ℰ_h`, `d₁^*ℰ ≅ d₂^*ℰ ⊗ d₀^*ℰ` in `D(G_2)`. -/
  mul : (nervePullback D N (SimplexCategory.δ 1)).obj E ≅
    (nervePullback D N (SimplexCategory.δ 2)).obj E ⊗
      (nervePullback D N (SimplexCategory.δ 0)).obj E
  /-- The unit `ℰ|_{units} ≅ 𝟙`, `s₀^*ℰ ≅ 𝟙` in `D(G_0)`. -/
  unit : (nervePullback D N (SimplexCategory.σ (n := 0) 0)).obj E ≅ 𝟙_ _
  assoc {k l m n : SimplexCategory} (θ₁ : k ⟶ l) (θ₂ : l ⟶ m) (θ₃ : m ⟶ n)
      (M : D.obj ⟨op (N.obj (op k))⟩) :
    (twistFunctor D N E θ₃).map ((twistComp D N E mul θ₁ θ₂).hom.app M) ≫
        (twistComp D N E mul (θ₁ ≫ θ₂) θ₃).hom.app M =
      (twistComp D N E mul θ₂ θ₃).hom.app ((twistFunctor D N E θ₁).obj M) ≫
        (twistComp D N E mul θ₁ (θ₂ ≫ θ₃)).hom.app M ≫ eqToHom (by rw [Category.assoc])
  unit_left {m n : SimplexCategory} (θ : m ⟶ n) (M : D.obj ⟨op (N.obj (op m))⟩) :
    (twistComp D N E mul (𝟙 m) θ).hom.app M =
      (twistFunctor D N E θ).map ((twistIdIso D N E unit m).hom.app M) ≫
        eqToHom (by rw [Category.id_comp]; rfl)
  unit_right {m n : SimplexCategory} (θ : m ⟶ n) (M : D.obj ⟨op (N.obj (op m))⟩) :
    (twistComp D N E mul θ (𝟙 n)).hom.app M =
      (twistIdIso D N E unit n).hom.app ((twistFunctor D N E θ).obj M) ≫
        eqToHom (by rw [Category.comp_id]; rfl)

variable {D N E}

/-- The `χ`-twist `D(G_•)^χ` of `D(G_•)` by `ℰ = χ^* exp ∈ D(G_1)`: the cosimplicial category with
levels `D(G_n)`, structure functor `L_θ ⊗ θ^*` along `θ` (`L_θ` the pullback of `ℰ` along
`twistEdge θ`) and compositors `twistComp`, `twistIdIso` built from the multiplicative structure.
See more: gaitsgory-outline-gl2, §5.6.1.
Catalogue: rt-con-twisted-equivariant-category-good. -/
def CosimplicialTwist.cat (tw : CosimplicialTwist D N E) :
    LocallyDiscrete SimplexCategory ⥤ᵖ Cat.{v', u'} :=
  LocallyDiscrete.mkPseudofunctor (fun n => Cat.of (D.obj ⟨op (N.obj (op n))⟩))
    (fun θ => (twistFunctor D N E θ).toCatHom)
    (fun n => Cat.Hom.isoMk (twistIdIso D N E tw.unit n))
    (fun θ θ' => Cat.Hom.isoMk (twistComp D N E tw.mul θ θ').symm)
    (fun θ₁ θ₂ θ₃ => by
      ext M
      have key (M : D.obj ⟨op (N.obj (op _))⟩) :
          (twistComp D N E tw.mul (θ₁ ≫ θ₂) θ₃).inv.app M ≫
          (twistFunctor D N E θ₃).map ((twistComp D N E tw.mul θ₁ θ₂).inv.app M) ≫ 𝟙 _ ≫
            (twistComp D N E tw.mul θ₂ θ₃).hom.app ((twistFunctor D N E θ₁).obj M) ≫
              (twistComp D N E tw.mul θ₁ (θ₂ ≫ θ₃)).hom.app M =
          eqToHom (by rw [Category.assoc]) := by
        rw [Category.id_comp, ← Iso.app_inv, Iso.inv_comp_eq,
          ← Iso.app_inv (twistComp D N E tw.mul θ₁ θ₂), ← Functor.mapIso_inv, Iso.inv_comp_eq,
          Functor.mapIso_hom, Iso.app_hom, Iso.app_hom]
        refine Eq.symm ?_
        calc _ = ((twistFunctor D N E θ₃).map ((twistComp D N E tw.mul θ₁ θ₂).hom.app M) ≫
              (twistComp D N E tw.mul (θ₁ ≫ θ₂) θ₃).hom.app M) ≫
                eqToHom (by rw [Category.assoc]) := (Category.assoc _ _ _).symm
          _ = _ := by
            rw [tw.assoc θ₁ θ₂ θ₃ M]
            simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      erw [Cat.eqToHom_app]
      exact key M)
    (fun θ => by
      ext M
      have key (M : D.obj ⟨op (N.obj (op _))⟩) :
          (twistComp D N E tw.mul (𝟙 _) θ).inv.app M ≫
          (twistFunctor D N E θ).map ((twistIdIso D N E tw.unit _).hom.app M) ≫ 𝟙 _ =
          eqToHom (by rw [Category.id_comp]; rfl) := by
        rw [Category.comp_id, ← Iso.app_inv, Iso.inv_comp_eq, Iso.app_hom, tw.unit_left θ M,
          Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      erw [Cat.eqToHom_app]
      exact key M)
    (fun θ => by
      ext M
      have key (M : D.obj ⟨op (N.obj (op _))⟩) :
          (twistComp D N E tw.mul θ (𝟙 _)).inv.app M ≫
          (twistIdIso D N E tw.unit _).hom.app ((twistFunctor D N E θ).obj M) ≫ 𝟙 _ =
          eqToHom (by rw [Category.comp_id]; rfl) := by
        simp only [Category.comp_id]
        rw [← Iso.app_inv, Iso.inv_comp_eq, Iso.app_hom, tw.unit_right θ M, Category.assoc,
          eqToHom_trans, eqToHom_refl, Category.comp_id]
      erw [Cat.eqToHom_app]
      exact key M)

/-- The `(G, χ)`-twisted equivariant category `D(Y)^{G, χ} := Tot(D(G_•)^χ)`; for `G = N_{Q_G}` on
`(Q_G × Ran(X))_good` and `D = D-mod` it is `D-mod((Q_G × Ran(X))_good)^{N_{Q_G}, χ}`.
See more: gaitsgory-outline-gl2, §5.6.1.
Catalogue: rt-con-twisted-equivariant-category-good. -/
abbrev twistedEquivariantCategory (tw : CosimplicialTwist D N E) : Type _ :=
  invariantsCategory tw.cat

end Twist

end Pseudofunctor

end CategoryTheory
