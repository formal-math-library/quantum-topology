import Canon.RepresentationTheory.GeometricLanglands.Global
import Canon.RepresentationTheory.GeometricLanglands.NonabelianHodge.Moduli
import Canon.AlgebraicGeometry.Perverse.EquivariantSheaf
import Canon.AlgebraicGeometry.Perverse.SingularSupport.Betti
import Mathlib.CategoryTheory.Functor.KanExtension.Basic
import Mathlib.CategoryTheory.Presentable.Finite
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.RingTheory.PicardGroup

universe w v v₁ u u₁ u₂

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TensorProduct Bundle
open scoped Manifold ContDiff

namespace Bundle

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ω M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (V : M → Type*)
  [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℂ (V x)] [FiberBundle F V] [VectorBundle ℂ F V]

/-- A global geometric Langlands parameter in the unramified case on a Riemann surface `X`: a
holomorphic vector bundle `V` on `X` with a holomorphic connection `∇` on all of `X` (no poles):
on every open `U ⊆ X`, `∇` sends sections holomorphic on `U` to forms holomorphic on `U`.
`∇` is flat, since `X` has complex dimension one.
See more: frenkel-langlands-loop-groups, Preface, p. v, prose.
Catalogue: rt-def-local-system-riemann-surface. -/
structure UnramifiedLanglandsParameter [ContMDiffVectorBundle ω F V 𝓘(ℂ)] where
  /-- The connection `∇`. -/
  cov : CovariantDerivative 𝓘(ℂ) F V
  /-- `∇` is holomorphic on every open `U ⊆ X`, tested on local holomorphic sections: it has no
  singularities. -/
  holomorphic : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn F ω cov U

end Bundle

namespace AlgebraicGeometry.BettiSheafTheory

/-- `LOC(X) = SHV^B_{0}(X)`: the locally constant Betti sheaves, those with singular support in
the zero section of `T*X`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §B.4.3, unnumbered.
Catalogue: rt-con-local-system. -/
def locallyConstant (e : Type) [Field e] (X : Over (Spec (.of ℂ))) [HasDerivedCategory.{w}
      (TopCat.Sheaf (ModuleCat.{0} e) (TopCat.of (Scheme.ComplexPoints (R := ℂ) X.left X.hom)))] :
    ObjectProperty (Scheme.AllSheaves.{w} e X.left X.hom) :=
  fun F => ComplementaryLemmas.AllSheaves.singSupp F ⊆ ComplementaryLemmas.CotangentVector.zeroSection X

end AlgebraicGeometry.BettiSheafTheory

namespace CategoryTheory

namespace ShriekSheafFormalism

variable {C : Type u₁} [Category.{v₁} C] [CartesianMonoidalCategory C]
  (F : ShriekSheafFormalism.{w} C)

/-- The category `M^l(B)` of left D-modules on the quotient stack `B = K\Y` (`B = K_X\Y` for a
group D-scheme `K_X` acting on a D-scheme `Y`): the objects of the heart `perv` of `D(Y)` with a
chosen lifting of the action of `K`, compatible with the multiplication of `K`, and the morphisms
that respect it. The t-category `D(B)` of Ω-complexes is not built.
See more: beilinson-drinfeld-hitchin, §7.9.4, unnumbered.
Catalogue: rt-def-stack-b-k-x-y-d-module-categories. -/
def QuotientSheaves [ComplementaryLemmas.ShriekSheafFormalism.IsCoherent F] (K : C) [GrpObj K] {Y : C}
    [ModObj K Y] (perv : ObjectProperty (F.D Y)) : Type _ :=
  ComplementaryLemmas.ShriekSheafFormalism.EquivariantSheaf F K perv
deriving Category

/-- The pullback `q^* : M^l(B) ⥤ D(Y)` along the projection `q : Y → B = K\Y`. -/
abbrev _root_.ComplementaryLemmas.ShriekSheafFormalism.quotientPullback
    [ComplementaryLemmas.ShriekSheafFormalism.IsCoherent F] (K : C) [GrpObj K] {Y : C} [ModObj K Y]
    (perv : ObjectProperty (F.D Y)) : F.QuotientSheaves K perv ⥤ F.D Y :=
  ComplementaryLemmas.ShriekSheafFormalism.EquivariantSheaf.forget K perv

variable [HasPullbacks C]

/-- `L_{E,m,x}`: the pullback of `L_{E,m} = L_E|_{Coh_{n,m}}` (`i : Coh_{n,m} ⟶ Coh_n`) to
`Coh_{n,m}(x)` along `Coh_{n,m}(x) --I_{m,x}--> Coh_{n,m} ×_{Spec F_q} Spec k_x → Coh_{n,m}`
(`s`, `t` the structure maps to `Spec F_q`).
See more: fgkv-geometric-whittaker, §3.3, unnumbered (p. 11).
Catalogue: rt-con-l-e-m-x-pullback-l-e-local-stack-x. -/
def localPullback {Coh Cohm Cohx S Sx : C} (i : Cohm ⟶ Coh) (s : Cohm ⟶ S) (t : Sx ⟶ S)
    (I : Cohx ⟶ pullback s t) : F.D Coh ⥤ F.D Cohx :=
  F.pull (I ≫ pullback.fst s t ≫ i)

end ShriekSheafFormalism

variable {D : Type u} [Category.{v} D] {W : Type u₂} [Category.{v₁} W]

/-- The renormalized global sections `Γ_ren` of the functor of global sections `Γ : D ⥤ W` on a
category `D` of D-modules or constructible sheaves: the left Kan extension of `Γ` restricted to the
compact (finitely presentable) objects along their inclusion. It is the colimit-preserving functor
that agrees with `Γ` on compact objects.
See more: ben-zvi-sakellaridis-venkatesh-relative, p. 397, unnumbered.
Catalogue: rt-def-renormalized-global-sections. -/
def renormalizedGlobalSections (Γ : D ⥤ W)
    [(ObjectProperty.isFinitelyPresentable.{v} D).ι.HasLeftKanExtension
      ((ObjectProperty.isFinitelyPresentable.{v} D).ι ⋙ Γ)] : D ⥤ W :=
  (ObjectProperty.isFinitelyPresentable.{v} D).ι.leftKanExtension
    ((ObjectProperty.isFinitelyPresentable.{v} D).ι ⋙ Γ)

end CategoryTheory

namespace AlgebraicGeometry

variable {k A O D Λ : Type*} [CommRing k] [CommRing A] [Algebra k A] [CommRing O] [Ring D]
  [Module O D] [IsScalarTower O D D] [AddCommGroup Λ] [Module O Λ]

variable (O D Λ) in
/-- `M_L = λ_L⁻¹ ⊗_O D⁰` on a chart of `Bun_G` (`O` acting on `D⁰` by left multiplication), for
the line bundle `Λ = λ_L`, written `D⁰ ⊗_O λ_L⁻¹`.
See more: beilinson-drinfeld-hitchin, §5.1.1.
Catalogue: rt-con-d-module-family-m-l-bun-g-parametrized-op-lg-m-f-lg-oper-f. -/
abbrev operDModuleFamily [Module.Invertible O Λ] : Type _ := D ⊗[O] Module.Dual O Λ

variable (O Λ) in
/-- The `A_{^Lg}(X)`-module structure of `M_L`: `a` acts by right multiplication by `h(a)` on
`D⁰`, `h = h_X ∘ φ_X`. This makes `M_L` a family over `Op_{^Lg}(X) = Spec A_{^Lg}(X)`.
See more: beilinson-drinfeld-hitchin, §5.1.1.
Catalogue: rt-con-d-module-family-m-l-bun-g-parametrized-op-lg-m-f-lg-oper-f. -/
def operDModuleFamilyAction [Module.Invertible O Λ] (h : A →+* D) :
    A →+* Module.End O (operDModuleFamily O D Λ) where
  toFun a := (LinearMap.mulRight O (h a)).rTensor _
  map_one' := TensorProduct.ext' fun x y => by
    simp only [map_one, LinearMap.rTensor_tmul, LinearMap.mulRight_apply, mul_one,
      Module.End.one_apply]
  map_mul' a b := TensorProduct.ext' fun x y => by
    simp only [Module.End.mul_apply, LinearMap.rTensor_tmul, LinearMap.mulRight_apply, mul_assoc,
      ← map_mul, mul_comm b a]
  map_zero' := TensorProduct.ext' fun x y => by
    simp only [map_zero, LinearMap.rTensor_tmul, LinearMap.mulRight_apply, mul_zero,
      TensorProduct.zero_tmul, LinearMap.zero_apply]
  map_add' a b := TensorProduct.ext' fun x y => by
    simp only [map_add, LinearMap.rTensor_tmul, LinearMap.mulRight_apply, mul_add,
      TensorProduct.add_tmul, LinearMap.add_apply]

variable (O Λ) in
/-- `M_F = M_L / m_F M_L = λ_L⁻¹ ⊗ D⁰/D⁰m_F` for an `^LG`-oper `F`, a `k`-point of
`Op_{^Lg}(X) = Spec A`, with maximal ideal `m_F = ker F`.
See more: beilinson-drinfeld-hitchin, §5.1.1.
Catalogue: rt-con-d-module-family-m-l-bun-g-parametrized-op-lg-m-f-lg-oper-f. -/
abbrev operDModule [Module.Invertible O Λ] (h : A →+* D) (F : A →ₐ[k] k) : Type _ :=
  operDModuleFamily O D Λ ⧸ Submodule.span O
    {x | ∃ a ∈ RingHom.ker F, ∃ y, x = operDModuleFamilyAction O Λ h a y}

end AlgebraicGeometry
