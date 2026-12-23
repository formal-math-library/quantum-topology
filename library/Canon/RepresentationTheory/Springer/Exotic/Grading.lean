import Canon.Comodule.Basic
import Canon.Lemmas.InvariantTheory.Comodule.Algebra
import Canon.RepresentationTheory.Springer.Exotic.Grading.SheafEquivariance
import Canon.RingTheory.HopfAlgebra.Comodule.FusionCoefficient
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RepresentationTheory.Basic
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.RingTheory.HopfAlgebra.Convolution

universe u

open CategoryTheory Limits

attribute [local instance] HasDerivedCategory.standard

namespace AlgebraicGeometry.Scheme.Modules

/-- The algebra `A_S = End(E_S)ᵐᵒᵖ` of the exotic t-structure on `g̃_S = S ×_𝔤 g̃`, for
`π : g̃ → 𝔤`, `s : S → 𝔤` and `E` the tilting bundle on `g̃` (`E_S` its pull-back to
`pullback s π`); with `π : Ñ → 𝔤` and `E' = E|_Ñ` it is `A⁰_S = End(E'_S)ᵐᵒᵖ`, and `A`, `A⁰` are
the cases `s = 𝟙`.
See more: bezrukavnikov-mirkovic-noncommutative-springer, §1.5.3, unnumbered.
Catalogue: rt-con-algebras-s-s-0-attached-exotic-t-structure-equivalences-modu. -/
abbrev exoticAlgebra {Y Z S : Scheme.{u}} (E : Y.Modules) (π : Y ⟶ Z) (s : S ⟶ Z) : Type u :=
  E.noncommutativeSpringerResolution (pullback.snd s π)

variable {X : Scheme.{u}} {E : X.Modules} [(homComplex E).HasRightDerivedFunctor
  (HomologicalComplex.quasiIso X.Modules (ComplexShape.up ℤ))]

/-- The equivalence `D^b(Coh(X)) ≌ D^b(mod^fg (End E)ᵐᵒᵖ)`, `K ↦ RHom(E, K)`, of a tilting
generator `E` (for `E = E_S` on `g̃_S`: `D^b(Coh(g̃_S)) ≌ D^b(mod^fg A_S)`).
See more: bezrukavnikov-mirkovic-noncommutative-springer, §1.5.3, unnumbered.
Catalogue: rt-con-algebras-s-s-0-attached-exotic-t-structure-equivalences-modu. -/
noncomputable def IsTiltingGenerator.equivalence [IsLocallyNoetherian X]
    (hE : E.IsTiltingGenerator) :
    X.boundedDerivedCoh.FullSubcategory ≌
      (ModuleCat.boundedCoherent (End E)ᵐᵒᵖ).FullSubcategory :=
  haveI := hE.full
  haveI := hE.faithful
  let F := (ModuleCat.boundedCoherent (End E)ᵐᵒᵖ).lift (X.boundedDerivedCoh.ι ⋙ rHom E)
    fun K => hE.mapsTo _ K.property
  haveI : F.EssSurj := ⟨fun M => by
    obtain ⟨K, hK, ⟨e⟩⟩ := hE.essSurj M.obj M.property
    exact ⟨⟨K, hK⟩, ⟨ObjectProperty.isoMk _ e⟩⟩⟩
  haveI : F.IsEquivalence := {}
  F.asEquivalence

end AlgebraicGeometry.Scheme.Modules

section GradedEndAlgebra

open AlgebraicGeometry MonObj ComplementaryLemmas
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)

namespace AlgebraicGeometry.Scheme.Modules

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}
  [ModObj (multiplicativeGroup k) X] {I : Type u} [DecidableEq I]

/-- The graded algebra `A_e = End(⊕ᵢ E_i^S)` (the sum a coproduct): `𝔾ₘ` acts on the scheme `X` over
`k` (in the source on `S̃'_{k,e}`) and the modules `E i` carry `𝔾ₘ`-equivariant structures. These
give the ring `End(∐ E)` its weight spaces `SheafEquivariance.endWeight`, which form a `ℤ`-grading
of the ring. That they do is part of the structure, as it can fail for infinitely many modules or
for modules that are not coherent; in the source there are finitely many vector bundles.
See more: bezrukavnikov-mirkovic-noncommutative-springer, §5.5, unnumbered.
Catalogue: rt-def-graded-algebra-e. -/
structure GradedEndAlgebra (E : I → X.left.Modules) where
  /-- The `𝔾ₘ`-equivariant structures on the modules `E i`. -/
  equivariant (i : I) : SheafEquivariance (multiplicativeGroup k) X (E i)
  /-- The weight spaces form a grading of the ring `End(∐ E)`. -/
  gradedRing : GradedRing (SheafEquivariance.endWeight equivariant)

/-- The endomorphisms of `𝔾ₘ`-weight `n`: the part of degree `n` of the graded algebra. -/
noncomputable abbrev GradedEndAlgebra.weight {E : I → X.left.Modules} (A : GradedEndAlgebra E)
    (n : ℤ) : AddSubgroup (End (∐ E)) :=
  SheafEquivariance.endWeight A.equivariant n

end AlgebraicGeometry.Scheme.Modules

end GradedEndAlgebra

namespace CategoryTheory

variable {C : Type*} [Category C] {I : Type*}

/-- The twisted family `Ẽ_{i,λ} = Ẽ_{i,0}(λ)`, `λ ∈ Λ = X*(C)`, of `C̃`-equivariant objects, the
twist by `λ` being the shift by `λ` of the equivariant category.
See more: bezrukavnikov-mirkovic-noncommutative-springer, §5.3.3, unnumbered.
Catalogue: rt-con-normalized-gradings-i-i-s-irreducible-exotic-objects-l-i-l-i. -/
def characterTwist {Λ : Type*} [AddMonoid Λ] [HasShift C Λ] (E : I → C) (p : I × Λ) : C :=
  (E p.1)⟦p.2⟧

/-- The normalization `Ẽ_{i₀} ≅ O(d)` of a family of equivariant objects, `O` the structure sheaf
and `d` the twist (`d = 2 dim B_e` for the `Gm`-twist); it fixes a family unique up to simultaneous
twist.
See more: bezrukavnikov-mirkovic-noncommutative-springer, §5.3.3, unnumbered.
Catalogue: rt-con-normalized-gradings-i-i-s-irreducible-exotic-objects-l-i-l-i. -/
def IsTwistNormalized {Λ : Type*} [AddMonoid Λ] [HasShift C Λ] (E : I → C) (i₀ : I) (O : C)
    (d : Λ) : Prop :=
  Nonempty (E i₀ ≅ O⟦d⟧)

/-- `L` is the family of irreducible exotic objects dual to the exotic projectives `P`:
`Ext^•(P_i, L_j) = δ_{ij} k`, i.e. `Hom(P_i, L_j[n])` is `k` if `i = j` and `n = 0`, else `0`.
See more: bezrukavnikov-mirkovic-noncommutative-springer, §5.3.3, unnumbered.
Catalogue: rt-con-normalized-gradings-i-i-s-irreducible-exotic-objects-l-i-l-i. -/
def IsExtDualFamily (k : Type*) [Field k] [Preadditive C] [Linear k C] [HasShift C ℤ]
    (P L : I → C) : Prop :=
  ∀ (i j : I) (n : ℤ), (i = j ∧ n = 0 → Module.rank k (P i ⟶ (L j)⟦n⟧) = 1) ∧
    (¬(i = j ∧ n = 0) → Module.rank k (P i ⟶ (L j)⟦n⟧) = 0)

namespace Triangulated.TStructure

variable {D : Type*} [Category D] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Preadditive D] [HasZeroObject D]
  [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- `t` is the t-structure induced along `F` by `t'`: `K ∈ D^{≤n}` (resp. `D^{≥n}`) iff `F K` is;
for `F` the forgetful `D^b(mod^{G,fg}(A⁰)) ⥤ D^b(Coh^G(N))` and `t'` the perverse coherent
t-structure of middle perversity this is `T^{pc}_G(A⁰)` (`F` t-exact, `t` unique).
See more: bezrukavnikov-mirkovic-noncommutative-springer, §6.2, unnumbered.
Catalogue: rt-con-perverse-coherent-t-structure. -/
def IsInducedAlong (F : C ⥤ D) (t' : TStructure D) (t : TStructure C) : Prop :=
  ∀ (n : ℤ) (K : C), (t.le n K ↔ t'.le n (F.obj K)) ∧ (t.ge n K ↔ t'.ge n (F.obj K))

end Triangulated.TStructure

end CategoryTheory

/-- The representation `ρ` of the abstract group `G` on the vector space of an `A`-module `M` makes
`M` a `G`-equivariant `A`-module: `g (a m) = (g a) (g m)`. The points of an algebraic group act in
this way on the equivariant modules `FGEquivariantModuleCat`, whose actions must also be algebraic.
See more: bezrukavnikov-mirkovic-noncommutative-springer, §6.3.2, unnumbered.
Catalogue: rt-con-category-ge-equivariant-a0e-modules-tensor-actions. -/
def Representation.IsEquivariantModule {k G A M : Type*} [CommRing k] [Monoid G] [Ring A]
    [MulSemiringAction G A] [AddCommGroup M] [Module k M] [Module A M]
    (ρ : Representation k G M) : Prop :=
  ∀ (g : G) (a : A) (m : M), ρ g (a • m) = (g • a) • ρ g m

open scoped TensorProduct

/-- A finitely generated `G`-equivariant `A`-module: an object of the category `mod^{G,fg}(A)`, in
the source for the algebraic group `G = G_e` and the algebra `A = A⁰_e`. Here `G = Spec H` is an
affine group scheme over a field `k` and `A` is a `k`-algebra, not necessarily commutative, on which
`G` acts algebraically by automorphisms of algebras: the action is a coaction `P : A → A ⊗ H` that
is a homomorphism of algebras. An object is a finitely generated `A`-module `M` with an algebraic
action of `G` on its vector space, that is a coaction `M → M ⊗ H`, for which
`g (a m) = (g a) (g m)`: the coaction of `a m` is the product of those of `a` and `m`.
See more: bezrukavnikov-mirkovic-noncommutative-springer, §6.3.2, unnumbered.
Catalogue: rt-con-category-ge-equivariant-a0e-modules-tensor-actions. -/
structure FGEquivariantModuleCat {k : Type u} {H A : Type*} [Field k] [CommRing H]
    [HopfAlgebra k H] [Ring A] [Algebra k A] {P : RightComodule k H A}
    (hP : P.IsAlgebraCoaction) where
  /-- The underlying module. -/
  carrier : Type u
  [isAddCommGroup : AddCommGroup carrier]
  [isModule : Module k carrier]
  [isModuleA : Module A carrier]
  [isScalarTower : IsScalarTower k A carrier]
  [isFinite : Module.Finite A carrier]
  /-- The algebraic action of `G`, as a coaction of the functions on `G`. -/
  coaction : RightComodule k H carrier
  /-- The law `g (a m) = (g a) (g m)`. -/
  coact_smul (a : A) (m : carrier) : coaction.coact (a • m) =
    TensorProduct.map₂ (Algebra.lsmul k k carrier).toLinearMap (LinearMap.mul k H)
      (P.coact a) (coaction.coact m)

namespace FGEquivariantModuleCat

attribute [instance] isAddCommGroup isModule isModuleA isScalarTower isFinite

variable {k : Type u} {H A : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [Ring A]
  [Algebra k A] {P : RightComodule k H A} {hP : P.IsAlgebraCoaction}

/-- A morphism `M ⟶ N` of `mod^{G,fg}(A)`: an `A`-linear map (hence `k`-linear) that commutes with
the coactions, that is with the actions of `G`.
See more: bezrukavnikov-mirkovic-noncommutative-springer, §6.3.2, unnumbered.
Catalogue: rt-con-category-ge-equivariant-a0e-modules-tensor-actions. -/
@[ext]
structure Hom (M N : FGEquivariantModuleCat hP) where
  /-- The underlying `A`-linear map. -/
  hom : M.carrier →ₗ[A] N.carrier
  comm : N.coaction.coact ∘ₗ hom.restrictScalars k =
    (hom.restrictScalars k).rTensor H ∘ₗ M.coaction.coact

/-- The category `mod^{G,fg}(A)`: identities and composites are those of the underlying
`A`-linear maps.
See more: bezrukavnikov-mirkovic-noncommutative-springer, §6.3.2, unnumbered.
Catalogue: rt-con-category-ge-equivariant-a0e-modules-tensor-actions. -/
instance instCategory : Category (FGEquivariantModuleCat hP) where
  Hom := Hom
  id M := ⟨LinearMap.id, by
    rw [LinearMap.restrictScalars_id, LinearMap.rTensor_id, LinearMap.comp_id, LinearMap.id_comp]⟩
  comp f g := ⟨g.hom ∘ₗ f.hom, by
    rw [LinearMap.restrictScalars_comp, ← LinearMap.comp_assoc, g.comm, LinearMap.comp_assoc,
      f.comm, ← LinearMap.comp_assoc, LinearMap.rTensor_comp]⟩

/-- The action of the group `G(k)` of the `k`-points of `G = Spec H`, the homomorphisms of algebras
`g : H → k`, on an object of `mod^{G,fg}(A)`: `g m = ∑ g(hᵢ) mᵢ` if the coaction of `m` is
`∑ mᵢ ⊗ hᵢ`. -/
noncomputable def ρ (M : FGEquivariantModuleCat hP) :
    Representation k (WithConv (H →ₐ[k] k)) M.carrier where
  toFun g := (TensorProduct.rid k M.carrier).toLinearMap ∘ₗ
    g.ofConv.toLinearMap.lTensor M.carrier ∘ₗ M.coaction.coact
  map_one' := M.coaction.coact_counit
  map_mul' g h := by
    have key (t : M.carrier ⊗[k] H) : TensorProduct.rid k M.carrier
        ((LinearMap.mul' k k ∘ₗ TensorProduct.map g.ofConv.toLinearMap
          h.ofConv.toLinearMap).lTensor M.carrier
            (TensorProduct.assoc k M.carrier H H (M.coaction.coact.rTensor H t))) =
        TensorProduct.rid k M.carrier (g.ofConv.toLinearMap.lTensor M.carrier
          (M.coaction.coact (TensorProduct.rid k M.carrier
            (h.ofConv.toLinearMap.lTensor M.carrier t)))) := by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul m c =>
        rw [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul,
          map_smul, map_smul]
        induction M.coaction.coact m using TensorProduct.induction_on with
        | zero => simp
        | add a b ha hb => simp only [map_add, TensorProduct.add_tmul, smul_add, ha, hb]
        | tmul n d => simpa [mul_smul] using smul_comm _ _ _
    refine LinearMap.ext fun m => Eq.trans ?_ (key (M.coaction.coact m))
    have h₁ := LinearMap.congr_fun M.coaction.coassoc m
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h₁
    rw [h₁, ← LinearMap.lTensor_comp_apply]
    rfl

/-- The action of `Rep(G_e)` on `mod^{G,fg}(A)` on objects: `M ⊗ V = M ⊗[k] V`, with `A` acting on
`M` and `G` diagonally (the coaction of the tensor product); it is finitely generated over `A`, the
representation `V` being finite-dimensional.
See more: bezrukavnikov-mirkovic-noncommutative-springer, §6.3.2, unnumbered.
Catalogue: rt-con-category-ge-equivariant-a0e-modules-tensor-actions. -/
noncomputable def tensorObj (M : FGEquivariantModuleCat hP) (V : FDComod k H) :
    FGEquivariantModuleCat hP where
  carrier := M.carrier ⊗[k] V
  isFinite := Module.Finite.equiv
    ((TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl A M.carrier)
      (Module.finBasis k V).repr).trans
      (TensorProduct.finsuppScalarRight k A M.carrier (Fin (Module.finrank k V)))).symm
  coaction := M.coaction.tensor
    { coact := V.coact
      coassoc := V.coassoc
      coact_counit := LinearMap.ext fun v => by simp [V.counit_apply] }
  coact_smul a x := by
    have key (s : A ⊗[k] H) (t : M.carrier ⊗[k] H) (r : V ⊗[k] H) :
        (LinearMap.mul' k H).lTensor (M.carrier ⊗[k] V)
          (TensorProduct.tensorTensorTensorComm k M.carrier H V H
            (TensorProduct.map₂ (Algebra.lsmul k k M.carrier).toLinearMap (LinearMap.mul k H)
              s t ⊗ₜ[k] r)) =
        TensorProduct.map₂ (Algebra.lsmul k k (M.carrier ⊗[k] V)).toLinearMap (LinearMap.mul k H)
          s ((LinearMap.mul' k H).lTensor (M.carrier ⊗[k] V)
            (TensorProduct.tensorTensorTensorComm k M.carrier H V H (t ⊗ₜ[k] r))) := by
      induction s using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, LinearMap.add_apply, TensorProduct.add_tmul, ha, hb]
      | tmul a h =>
        induction t using TensorProduct.induction_on with
        | zero => simp
        | add a b ha hb => simp only [map_add, TensorProduct.add_tmul, ha, hb]
        | tmul m c =>
          induction r using TensorProduct.induction_on with
          | zero => simp
          | add a b ha hb => simp only [map_add, TensorProduct.tmul_add, ha, hb]
          | tmul v d => simp [TensorProduct.smul_tmul', mul_assoc]
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]
    | tmul m v =>
      refine Eq.trans ?_ (key (P.coact a) (M.coaction.coact m) (V.coact v))
      rw [← M.coact_smul]
      rfl

end FGEquivariantModuleCat

namespace AlgebraicGeometry.Scheme.Hom

variable {X : Scheme.{u}} (q : X ⟶ X) [((Modules.pushforward q).mapHomologicalComplex
  (ComplexShape.up ℤ) ⋙ DerivedCategory.Q).HasRightDerivedFunctor
  (HomologicalComplex.quasiIso X.Modules (ComplexShape.up ℤ))]

/-- A Weil structure on `F`, for `q : X ⟶ X` (`q(b, x) = (b, q x)` on `Ñ`, `x ↦ q x` on `N`): an
isomorphism `F ≅ q_* F`, the Frobenius of the corresponding perverse sheaf being `q_*`.
See more: bezrukavnikov-mirkovic-noncommutative-springer, §6.4.1, unnumbered.
Catalogue: rt-def-weil-structure-perverse-sheaf. -/
abbrev WeilStructure (F : DerivedCategory X.Modules) :=
  F ≅ q.derivedPushforward.obj F

end AlgebraicGeometry.Scheme.Hom
