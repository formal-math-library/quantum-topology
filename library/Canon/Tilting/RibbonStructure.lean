/-
The ribbon structure on the category of tilting modules: the braiding of the R-matrix and the
curl that it makes with the pivotal structure of `K_{2ρ}`.
-/
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Canon.QuantumGroup.RestrictedBraiding
import Canon.Tilting.Category
import Canon.RootSystem.ReducedWord
import Canon.Lemmas.FurtherTheory.TiltingField.WeylTensor
import Canon.Lemmas.FurtherTheory.TiltingRibbon.TiltingTensor
import Canon.Lemmas.Tilting.Ribbon.Braided
import Canon.Lemmas.Tilting.Ribbon.ExtendScalars

/-!
# The ribbon structure on the category of tilting modules

Let `C` be a Cartan datum of finite type, `L` a positive integer such that `L (x, y)` is an integer
for all weights `x`, `y`, `k` a field and `s` a unit of `k`, thought of as `q^(1/L)`.  The tilting
modules of the restricted quantum group at `q = s ^ L` contain the trivial module and are closed
under tensor products and duals, so they make up a monoidal category with duals, the tensor product
of two modules being a module through the coproduct and the dual of a module through the antipode,
and `K_{2ρ}` gives this category a pivotal structure.  The ribbon structure of the tilting modules
adds a braiding and a twist:

* `Tilting.IsRibbonStructure C s c θ`: the isomorphisms `c X Y : X ⊗ Y ≅ Y ⊗ X` are the action
  of the R-matrix followed by the exchange of the factors (`Tilting.IsRibbonStructure.IsBraiding`),
  and `θ` is, at every module, the curl of `c`: the braiding of the module with itself, closed on
  the right through `K_{2ρ}`.

Neither the hexagon laws of `c` nor the laws of a twist are asked for: they are theorems about these
data.  Such `c` and `θ` exist (`FurtherTheory.TiltingRibbon.exists_isRibbonStructure_of_dvd`), `c`
is a braiding and `θ` a twist compatible with duals
(`FurtherTheory.TiltingRibbon.exists_braidedCategory_isRibbon`), and `θ` acts as the inverse of the
ribbon element of the R-matrix (`FurtherTheory.TiltingRibbon.hom_app_eq_rootTwist`, for `L = D`
`FurtherTheory.TiltingRibbon.hom_app_val`).

## The root of `q`

The braiding contains the scalars `q^(x, y) = s ^ (L (x, y))`.  The number `L` is read off the
parameter `s ^ L` of the modules.  The determinant `D` of the Cartan matrix is always such a number,
but a smaller one may do: for `sp(4)`, where `D = 2`, the form is integral on weights, and `L = 1`
asks for no root of `q`.  Over `k` itself the braiding is the product formula for the R-matrix with
the scalars `s ^ (L (x, y))` (`Tilting.IsRibbonStructure.hom_eq_crossingMap`), and for `L = D` it is
`QuantumGroup.RestrictedUq.braiding` at `s` (`Tilting.IsRibbonStructure.hom_val`).

## The field

The characteristic of `k` is arbitrary.  Over every field the quantum group has the Hopf algebra
structure `QuantumGroup.RestrictedUq.hopfAlgebraOfIsFiniteType` and the class
`Tilting.IsRibbonStructure.tiltingModules` of tilting modules, which is closed under tensor products
(`Tilting.IsRibbonStructure.isMonoidal`) and duals (`Tilting.IsRibbonStructure.fact_rightDual`).
In characteristic zero they are equal to the Hopf algebra structure
`QuantumGroup.RestrictedUq.hopfAlgebra` and the class `Tilting.isTilting`, with which the category
of tilting modules is built there.  So the definition takes the Hopf algebra structure `H` and the
class `T` as arguments, with the equations that say what they are.
-/

universe v u

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory

variable {I : Type v} [Fintype I] (C : CartanDatum I) {k : Type u} [Field k]

section Braiding

open TensorProduct IsRibbonStructure

variable {C} in
/-- A linear map `f : V ⊗ W → W ⊗ V` between representations of the restricted quantum group at
`q = s ^ L` is the *braiding of the R-matrix* along the word `w`: the R-matrix, with the scalars
`q^(x, y) = s ^ (L (x, y))` for weights `x`, `y`, followed by the exchange of the factors.

The notion `RestrictedUq.braiding` needs a root of `q` of order `D = C.index`, which `k` may not
have.  So the condition is put over the algebraic closure `K` of `k`: for every `t` in `K` with
`t ^ D = s`, the extension of `f` to `K` is `RestrictedUq.braiding` for the root `t ^ L` of `q`.
The scalars there are `(t ^ L) ^ (D (x, y)) = s ^ (L (x, y))`. -/
def IsRibbonStructure.IsBraiding [DecidableEq I] (s : kˣ) {L : ℤ} {V W : Type*} [AddCommGroup V]
    [Module k V] [AddCommGroup W] [Module k W]
    (ρ : RestrictedUq (RootDatum.rootLattice C) k (s ^ L) →ₐ[k] Module.End k V)
    (σ : RestrictedUq (RootDatum.rootLattice C) k (s ^ L) →ₐ[k] Module.End k W) (w : List I)
    (f : V ⊗[k] W →ₗ[k] W ⊗[k] V) : Prop :=
  ∀ (t : (AlgebraicClosure k)ˣ)
    (h : t ^ C.index = Units.map (algebraMap k (AlgebraicClosure k) : k →* AlgebraicClosure k) s),
    (AlgebraTensorModule.distribBaseChange k (AlgebraicClosure k) W V).toLinearMap ∘ₗ
        f.baseChange (AlgebraicClosure k) =
      RestrictedUq.braiding C (t ^ L) (extendScalars _ (map_zpow_eq h L) ρ)
          (extendScalars _ (map_zpow_eq h L) σ) w ∘ₗ
        (AlgebraTensorModule.distribBaseChange k (AlgebraicClosure k) V W).toLinearMap

end Braiding

section Field

-- The scalars of a representation are those of the Hopf algebra structure.
attribute [local instance 2000] Bialgebra.toAlgebra

section Tilting

variable (ζ : kˣ) [Fact C.IsFiniteType]
  [H : HopfAlgebra k (RestrictedUq (RootDatum.rootLattice C) k ζ)]
  [hH : Fact (H = RestrictedUq.hopfAlgebraOfIsFiniteType (RootDatum.rootLattice C) k ζ Fact.out)]

variable {C ζ} in
/-- The action of the restricted quantum group on a representation `M`, a homomorphism of
algebras for the scalars of the quantum group itself, which are those of its Hopf algebra
structure. -/
def IsRibbonStructure.action (M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)) :
    @AlgHom k (RestrictedUq (RootDatum.rootLattice C) k ζ) (Module.End k M.V) _ _ _
      (instAlgebraRestrictedUq (RootDatum.rootLattice C) k ζ) _ :=
  @AlgHom.mk _ _ _ _ _ _ (instAlgebraRestrictedUq (RootDatum.rootLattice C) k ζ) _ M.ρ.toRingHom
    fun r => by
      have h : H.toAlgebra = instAlgebraRestrictedUq (RootDatum.rootLattice C) k ζ := by
        rw [hH.out]
        rfl
      rw [← h]
      exact M.ρ.commutes r

/-- The tilting modules of the restricted quantum group at a unit `ζ` of any field: the
finite-dimensional representations `M` of type 1 such that `M` and its dual `M*` both have a Weyl
filtration. -/
def IsRibbonStructure.tiltingModules :
    ObjectProperty (Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)) :=
  fun M =>
    letI (N : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)) :
        Module (RestrictedUq (RootDatum.rootLattice C) k ζ) N.V :=
      Module.compHom N.V N.ρ.toRingHom
    RestrictedUq.IsTypeOne (IsRibbonStructure.action M) ∧ HasWeylFiltration C k ζ M.V ∧
      HasWeylFiltration C k ζ (Mᘁ : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)).V

variable {C ζ} {T : ObjectProperty (Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ))}
  [hT : Fact (T = IsRibbonStructure.tiltingModules C ζ)]

/-- The tilting modules contain the trivial module and are closed under tensor products. -/
instance IsRibbonStructure.isMonoidal : T.IsMonoidal := by
  obtain ⟨rfl⟩ := hH
  obtain ⟨rfl⟩ := hT
  exact FurtherTheory.TiltingRibbon.isMonoidal_of_forall_iff Fact.out
    (fun _ _ => FurtherTheory.TiltingField.hasWeylFiltration_tensorModule_weylModule Fact.out ζ)
    _ fun _ => Iff.rfl

/-- The dual of a tilting module is a tilting module. -/
instance IsRibbonStructure.fact_rightDual : Fact (∀ M, T M → T Mᘁ) := by
  obtain ⟨rfl⟩ := hH
  obtain ⟨rfl⟩ := hT
  exact ⟨FurtherTheory.TiltingRibbon.rightDual_mem_of_forall_iff Fact.out _ fun _ => Iff.rfl⟩

end Tilting

/-- Let `L` be a positive integer such that `L (x, y)` is an integer for all weights `x`, `y`, and
let `q = s ^ L`, so that `q^(x, y) = s ^ (L (x, y))` is defined.  Isomorphisms
`c X Y : X ⊗ Y ≅ Y ⊗ X` between tilting modules at `q` and an automorphism `θ` of the identity
functor are the *ribbon structure* on tilting modules when:

* along every reduced word of the longest element of the Weyl group, `c X Y` is the R-matrix
  followed by the exchange of factors (`IsRibbonStructure.IsBraiding`), the diagonal factor
  multiplying `v ⊗ w` by `q^(x, y)` for weights `x`, `y`;
* `θ` at `V` is the composite `V ⟶ V ⊗ V ⊗ V* ⟶ V ⊗ V ⊗ V* ⟶ V` of coevaluation, the braiding
  of `V` with itself and `v ⊗ f ↦ f (K_{2ρ} v)`.

The field `k` is arbitrary, `H` is the Hopf algebra structure that the quantum group has over
every field and `T` the class of its tilting modules.  That the data are ribbon is proved, not
part of the definition.  The sources have a simple algebra with short roots of square length `2`;
here any Cartan datum of finite type is allowed, and `s` need not be a root of unity.

See more: rowell-quantum-groups-unitary p.6
See more: standard textbooks
See more: sawin-roots-of-unity p.25
Convention: any finite type, unit `s`; any field, sources differ (`ℂ`, `ℚ[s]`, any field); `(α_i,α_j)=d_i a_ij`; `q^(x,y)=s^(L (x,y))`, `q=s^L`; Sawin's `ΔE_i=E_i⊗K_i+1⊗E_i`: with `E=E_i K_i⁻¹`, `F=K_i F_i` the same algebra has `ΔE=E⊗1+K_i⁻¹⊗E`, `ΔF=F⊗K_i+1⊗F`; `K_ν` is `q^(ν,x)` on weight `x`. -/
def IsRibbonStructure [DecidableEq I] (s : kˣ) {L : ℤ} [Fact C.IsFiniteType]
    [H : HopfAlgebra k (RestrictedUq (RootDatum.rootLattice C) k (s ^ L))]
    [hH : Fact (H =
      RestrictedUq.hopfAlgebraOfIsFiniteType (RootDatum.rootLattice C) k (s ^ L) Fact.out)]
    {T : ObjectProperty (Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ L)))}
    [Fact (T = IsRibbonStructure.tiltingModules C (s ^ L))]
    (c : ∀ X Y : T.FullSubcategory, X ⊗ Y ≅ Y ⊗ X)
    (θ : 𝟭 T.FullSubcategory ≅ 𝟭 T.FullSubcategory) : Prop :=
  letI := Hopf.FDRep.pivotalCategory (FurtherTheory.isPivotalElem_K_twoRho_of_eq Fact.out hH.out)
  ((0 < L ∧ ∀ x y : I → ℤ, C.index ∣ L * C.scaledWeightForm x y) ∧
    ∀ w : List I, C.IsLongestWord w → ∀ X Y : T.FullSubcategory,
      IsRibbonStructure.IsBraiding s (IsRibbonStructure.action X.obj)
        (IsRibbonStructure.action Y.obj) w (c X Y).hom.hom.1) ∧
  ∀ X : T.FullSubcategory, θ.hom.app X = ObjectProperty.homMk
    ((ρ_ X.obj).inv ≫ X.obj ◁ η_ X.obj X.objᘁ ≫ (α_ X.obj X.obj X.objᘁ).inv ≫
      (c X X).hom.hom ▷ X.objᘁ ≫ (α_ X.obj X.obj X.objᘁ).hom ≫
      X.obj ◁ ((PivotalCategoryB.pivotalIso X.obj).hom ▷ X.objᘁ ≫ ε_ X.objᘁ (X.objᘁ)ᘁ) ≫
        (ρ_ X.obj).hom)

end Field

section Rational

variable [Algebra ℚ k] [Fact C.IsFiniteType] (ζ : kˣ)

/-- Over a field of characteristic zero the Hopf algebra structure of the restricted quantum group
is the one that it has over every field. -/
instance IsRibbonStructure.fact_hopfAlgebra :
    Fact (RestrictedUq.instHopfAlgebra (RootDatum.rootLattice C) k ζ =
      RestrictedUq.hopfAlgebraOfIsFiniteType (RootDatum.rootLattice C) k ζ Fact.out) :=
  ⟨(RestrictedUq.hopfAlgebraOfIsFiniteType_eq _ Fact.out k ζ).symm⟩

omit [Algebra ℚ k] in
/-- The same over the complex numbers, for the instance of the Hopf algebra structure there. -/
instance IsRibbonStructure.fact_hopfAlgebraComplex (ζ : ℂˣ) :
    Fact (RestrictedUq.instHopfAlgebraComplex (RootDatum.rootLattice C) ζ =
      RestrictedUq.hopfAlgebraOfIsFiniteType (RootDatum.rootLattice C) ℂ ζ Fact.out) :=
  IsRibbonStructure.fact_hopfAlgebra C ζ

/-- Over a field of characteristic zero the tilting modules are the class `Tilting.isTilting`. -/
instance IsRibbonStructure.fact_isTilting :
    Fact (isTilting C ζ = IsRibbonStructure.tiltingModules C ζ) :=
  ⟨funext fun M => propext (and_congr_right fun _ => and_congr_right fun _ =>
    hasDualWeylFiltration_iff_hasWeylFiltration_dualRep C ζ M.ρ Fact.out)⟩

end Rational

end Tilting
