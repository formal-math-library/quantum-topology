import Canon.RepresentationTheory.GeometricLanglands.Satake
import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.CategoryTheory.Adjunction.Reflective

universe w v₁ v₂ v₃ u₁ u₂ u₃ u

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory HopfAlgebra

namespace AlgebraicGeometry.AffineGrassmannian

variable (k : Type u) [CommRing k] (H : Type u) [CommRing H] [HopfAlgebra k H]
  {HN : Type u} [CommRing HN] [HopfAlgebra k HN]

/-- The group `N(K) ⊆ G(K)` of `k((t))`-points of the subgroup `N = Spec H_N → G` given by the
bialgebra map `q : H → H_N` (the unipotent radical `N` of a Borel in the source).
See more: fgkv-geometric-whittaker, §7.1, prose, p.30.
Catalogue: rt-def-ind-group-scheme-n-orbit-stratification-gr. -/
def loopSubgroup (q : H →ₐc[k] HN) : Subgroup (LoopGroup k H k) :=
  (Points.comap k q (LaurentSeries k)).range

/-- The stratum `S^ν = N(K) · ν(t) ⊆ Gr_G(k)`, the `N(K)`-orbit of the point `t^ν`; its
embedding `j^ν : S^ν ↪ Gr_G` is `Subtype.val`.
See more: fgkv-geometric-whittaker, §7.1, prose, p.30.
Catalogue: rt-def-ind-group-scheme-n-orbit-stratification-gr. -/
def loopSubgroupOrbit (q : H →ₐc[k] HN) (ν : H →ₐc[k] LaurentPolynomial k) :
    Set (AffineGrassmannian k H k) :=
  Set.range fun n : loopSubgroup k H q =>
    (QuotientGroup.mk ((n : LoopGroup k H k) * tPow k H ν) : AffineGrassmannian k H k)

end AlgebraicGeometry.AffineGrassmannian

namespace CategoryTheory.ShriekSheafFormalism

variable {C : Type u₁} [Category.{v₁} C] [CartesianMonoidalCategory C]
  (F : ShriekSheafFormalism.{w} C)

/-- `δ̃_x = (i_x)_! δ̃` for a point `x : pt → X`, with `δ̃ = p_!ℚ ∈ D(pt)` (`p : K → pt`) the
underlying object of `Av_{K,!}(ℚ) ∈ D(pt)^K`.
See more: arinkin-gaitsgory-singular-support, §12.6.6, unnumbered.
Catalogue: rt-def-object-1-sph. -/
def averagedPoint (K : C) {X : C} (x : 𝟙_ C ⟶ X) : F.D X :=
  (F.pushShriek x).obj ((F.pushShriek (toUnit K)).obj (𝟙_ (F.D K)))

/-- The functor `q_* ∘ p^! : D(X) ⥤ D(Z)` of a correspondence `X ←p− Y −q→ Z`, read in a
formalism with `pull = f^!`, `pushShriek = f_*^{IndCoh}`. Applied to the diagram of §2.1.10,
this gives `ind^{spec,*}_{Sph_M̌→∞/2}`.
See more: glc-iii-parabolic-induction, §2.1.10.
Catalogue: rt-con-functor-ind-spec-sph-∞-2. -/
def pullPush {X Y Z : C} (p : Y ⟶ X) (q : Y ⟶ Z) : F.D X ⥤ F.D Z :=
  F.pull p ⋙ F.pushShriek q

/-- `∇^{-,spec,∞/2} = ind^{spec,*}(1_{Sph^spec_M̌})`, the unit of `Sph^spec_M̌` being
`Δ_*ω = Δ_*𝟙` for the diagonal `Δ : LS^reg_M̌ → LS^reg_M̌ ×_{LS^mer_M̌} LS^reg_M̌`.
See more: glc-iii-parabolic-induction, §2.1.10.
Catalogue: rt-def-object-spec-∞-2. -/
def nablaSpecSemiInfinite {R X Y Z : C} (Δ : R ⟶ X) (p : Y ⟶ X) (q : Y ⟶ Z) : F.D Z :=
  (F.pullPush p q).obj ((F.pushShriek Δ).obj (𝟙_ (F.D R)))

end CategoryTheory.ShriekSheafFormalism

namespace AlgebraicGeometry.AffineGrassmannian

variable (k : Type u) [CommRing k] (H : Type u) [CommRing H] [HopfAlgebra k H]

/-- `δ̃1 ∈ Sph(G, x)`: the pushforward of `δ̃ ∈ D(pt)^{G(O)}` along `1 : pt → Gr_G`;
See more: arinkin-gaitsgory-singular-support, §12.6.6, unnumbered.
Catalogue: rt-def-object-1-sph. -/
def deltaTildeOne (F : ShriekSheafFormalism.{w} (Type u)) : F.D (AffineGrassmannian k H k) :=
  F.averagedPoint (ArcGroup k H k) (TypeCat.ofHom fun _ => QuotientGroup.mk (1 : LoopGroup k H k))

variable {S S' R : Type*} [Category S] [Category S'] [Category R]

/-- `Sat_{G,τ} = Sat_G ∘ τ_G : Sph_G ≃ Sph^spec_Ǧ`, `τ_G` the Chevalley involution.
See more: glc-ii-kac-moody-fle, §1.8.3.
Catalogue: rt-def-twisted-geometric-naive-satake-equivalences. -/
def twistedSatake (τ : S ≌ S) (sat : S ≌ S') : S ≌ S' := τ.trans sat

/-- `Sat^{nv}_{G,τ} = τ_G ∘ Sat^{nv}_G : Rep(Ǧ) ⥤ Sph_G`.
See more: glc-ii-kac-moody-fle, §1.8.3.
Catalogue: rt-def-twisted-geometric-naive-satake-equivalences. -/
def twistedNaiveSatake (τ : S ⥤ S) (nv : R ⥤ S) : R ⥤ S := nv ⋙ τ

end AlgebraicGeometry.AffineGrassmannian

namespace CategoryTheory

/-- `A` is a monoidal colocalization of `B` (`Sph^{non-ren}_G` of `Sph_G`): a fully faithful
`ren : A ⥤ B` with right adjoint `non-ren` (`Coreflective`), `non-ren` monoidal.
See more: glc-ii-kac-moody-fle, §1.5.3.
Catalogue: rt-con-ren-non-ren-adjunction-between-sphg-sph-non-ren-g. -/
structure MonoidalColocalization (A : Type u₁) [Category.{v₁} A] [MonoidalCategory A]
    (B : Type u₂) [Category.{v₂} B] [MonoidalCategory B] where
  /-- `ren : A ⥤ B`. -/ ren : A ⥤ B
  /-- `ren` fully faithful with right adjoint `non-ren`. -/ [coreflective : Coreflective ren]
  /-- `non-ren` is monoidal. -/ [monoidal : (coreflector ren).Monoidal]

attribute [instance] MonoidalColocalization.coreflective MonoidalColocalization.monoidal

end CategoryTheory

namespace UniversalEnvelopingAlgebra

open TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

variable (A : Type*) [CommRing A] (L : Type*) [LieRing L] [LieAlgebra A L]
  (V : Type*) [AddCommGroup V] [Module A V] [LieRingModule L V] [LieModule A L V]

/-- The right `U_ℏ`-action on `Fr(V) = U_ℏ ⊗ V`, `(y ⊗ v)u = yu ⊗ v − y ⊗ u·v` for `u ∈ L`
(`u·v = ℏ u(v)`), as an algebra map to `End(U_ℏ ⊗ V)ᵐᵒᵖ`; the left action is multiplication on
`U_ℏ`. `ϕ(V) = κ_ℏ(Fr(V))` is not constructed here, since `κ_ℏ` is not defined.
See more: bezrukavnikov-finkelberg-equivariant-satake, p. 5, prose.
Catalogue: rt-con-free-harish-chandra-bimodules-f-r-functor. -/
def freeHarishChandraRight :
    UniversalEnvelopingAlgebra A L →ₐ[A]
      (Module.End A (UniversalEnvelopingAlgebra A L ⊗[A] V))ᵐᵒᵖ :=
  lift A
    { (MulOpposite.opLinearEquiv A).toLinearMap ∘ₗ
        (LinearMap.rTensorHom V ∘ₗ (LinearMap.mul A _).flip ∘ₗ (ι A : L →ₗ⁅A⁆ _).toLinearMap -
          LinearMap.lTensorHom _ ∘ₗ (LieModule.toEnd A L V : L →ₗ[A] Module.End A V)) with
      map_lie' := fun {x y} => by
        apply MulOpposite.unop_injective
        refine TensorProduct.ext' fun a v => ?_
        simp only [LinearMap.toFun_eq_coe, LieRing.of_associative_ring_bracket, LinearMap.coe_comp,
          Function.comp_apply, LinearEquiv.coe_coe, MulOpposite.coe_opLinearEquiv,
          MulOpposite.unop_op, MulOpposite.unop_sub, MulOpposite.unop_mul, LinearMap.sub_apply,
          Module.End.mul_apply, LinearMap.coe_rTensorHom, LinearMap.coe_lTensorHom,
          LinearMap.flip_apply, LinearMap.mul_apply', LieHom.coe_toLinearMap, LieHom.map_lie,
          LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, LieModule.toEnd_apply_apply, map_sub,
          mul_sub, mul_assoc, TensorProduct.sub_tmul, TensorProduct.tmul_sub]
        abel }

end UniversalEnvelopingAlgebra
