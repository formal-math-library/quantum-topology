import Canon.AlgebraicGeometry.AffineGrassmannian.IntersectionCohomology
import Canon.AlgebraicGeometry.DModule.RegularSingularity
import Canon.RingTheory.Coalgebra.Comodule


universe w u v

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory HopfAlgebra TensorProduct

namespace AlgebraicGeometry.AffineGrassmannian

variable (k : Type u) [CommRing k] (H : Type u) [CommRing H] [HopfAlgebra k H]
  (F : ShriekSheafFormalism.{w} (Type u))

def IsSpherical (perv : ObjectProperty (F.D (AffineGrassmannian k H k))) :
    ObjectProperty (F.D (AffineGrassmannian k H k)) :=
  perv ⊓ F.IsEquivariant (arcAction k H)

def deltaOne : F.D (AffineGrassmannian k H k) :=
  (F.pushShriek (TypeCat.ofHom fun _ : 𝟙_ (Type u) =>
    (QuotientGroup.mk (1 : LoopGroup k H k) : AffineGrassmannian k H k))).obj (𝟙_ _)

variable {k H}

def iwahoriStandard (B : Subgroup (Points k H k)) (ν : H →ₐc[k] LaurentPolynomial k) (d : ℤ) :
    F.D (AffineGrassmannian k H k) :=
  (F.pushShriek (TypeCat.ofHom (Subtype.val : bruhatCell k H B ν → _))).obj
    ((shiftFunctor (F.D (bruhatCell k H B ν)) d).obj (𝟙_ _))

structure IwahoriExtensions (perv : ObjectProperty (F.D (AffineGrassmannian k H k)))
    (B : Subgroup (Points k H k)) (ν : H →ₐc[k] LaurentPolynomial k)
    (Z : Set (AffineGrassmannian k H k)) (d : ℤ) where
  costd : F.D (AffineGrassmannian k H k)
  homEquiv (M : F.D (AffineGrassmannian k H k)) : (M ⟶ costd) ≃
    ((F.pull (TypeCat.ofHom (Subtype.val : bruhatCell k H B ν → _))).obj M ⟶
      (shiftFunctor (F.D (bruhatCell k H B ν)) d).obj (𝟙_ _))
  homEquiv_comp {M M' : F.D (AffineGrassmannian k H k)} (f : M ⟶ M') (g : M' ⟶ costd) :
    homEquiv M (f ≫ g) = (F.pull (TypeCat.ofHom Subtype.val)).map f ≫ homEquiv M' g
  ic : F.IntersectionComplex perv Z (bruhatCell k H B ν) d
  perv_std : perv (iwahoriStandard F B ν d)
  perv_costd : perv costd
  toIC : (⟨iwahoriStandard F B ν d, perv_std⟩ : perv.FullSubcategory) ⟶ ⟨ic.obj, ic.perv_obj⟩
  fromIC : (⟨ic.obj, ic.perv_obj⟩ : perv.FullSubcategory) ⟶ ⟨costd, perv_costd⟩
  epi_toIC : Epi toIC
  mono_fromIC : Mono fromIC
  isIso_pull_toIC : IsIso ((F.pull (TypeCat.ofHom (Subtype.val : bruhatCell k H B ν → _))).map
    (perv.ι.map toIC))
  isIso_pull_fromIC : IsIso ((F.pull (TypeCat.ofHom (Subtype.val : bruhatCell k H B ν → _))).map
    (perv.ι.map fromIC))

end AlgebraicGeometry.AffineGrassmannian

namespace Algebra

variable {k A A' : Type u} [CommRing k] [CommRing A] [CommRing A'] [Algebra k A] [Algebra k A']

/-- The direct image `φ_+ O` of the functions on `Spec A'` along `Spec A' → Spec A`, in degree zero. The
two exchanges of left and right modules belong to volume forms on `Spec A` and `Spec A'`; other forms
give an isomorphic module. -/
def distributionDModule (sA : SideChange k A) (sA' : SideChange k A') (φ : A →ₐ[k] A') :
    ModuleCat.{u} (diffOp k A) :=
  (directImage sA' sA φ).obj (ModuleCat.of (diffOp k A') A')

end Algebra

namespace HopfAlgebra.SplitReductiveGroup

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι X Y : Type*}
  [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X] [Module.Finite ℤ Y]
  (G : SplitReductiveGroup k H ι X Y) {V : Type v} [AddCommGroup V] [Module k V]

def comoduleWeightSpace (P : RightComodule k H V) (μ : X) : Submodule k V :=
  LinearMap.ker (((G.torus : H →ₐ[k] AddMonoidAlgebra k X).toLinearMap.lTensor V ∘ₗ P.coact) -
    (TensorProduct.mk k V (AddMonoidAlgebra k X)).flip (AddMonoidAlgebra.single μ 1))

def IsIrreducibleOfExtremeWeight (b : G.rootDatum.Base) (P : RightComodule k H V) (l : X) :
    Prop :=
  (∀ W : Submodule k V, (∀ x ∈ W, P.coact x ∈ LinearMap.range (W.subtype.rTensor H)) →
      W = ⊥ ∨ W = ⊤) ∧
    G.comoduleWeightSpace P l ≠ ⊥ ∧
    ∃ w : G.rootDatum.weylGroup, ∀ μ, G.comoduleWeightSpace P μ ≠ ⊥ →
      w • l - μ ∈ AddSubmonoid.closure (G.positiveRoots b)

end HopfAlgebra.SplitReductiveGroup

namespace Representation

variable {k : Type u} [Field k] {E : Type v} [AddCommGroup E] [Module k E] {V : Type*}
  [AddCommGroup V] [Module k V] {n : ℕ}

def IsGLHighestWeight [Infinite k] (e : Module.Basis (Fin n) k E) (l : Fin n → ℤ)
    (ρ : Representation k (LinearMap.GeneralLinearGroup k E) V) : Prop :=
  FiniteDimensional k V ∧
    (∃ N : ℕ, ∀ (f : Module.Dual k V) (x : V), ∃ Q : MvPolynomial (Fin n × Fin n) k,
      ∀ g : LinearMap.GeneralLinearGroup k E, LinearMap.det (g : E →ₗ[k] E) ^ N * f (ρ g x) =
        MvPolynomial.eval (fun ij => LinearMap.toMatrix e e g ij.1 ij.2) Q) ∧
    (∀ W : Submodule k V, (∀ g, W.map (ρ g) ≤ W) → W = ⊥ ∨ W = ⊤) ∧
    ∃ x ≠ 0, ∀ g : LinearMap.GeneralLinearGroup k E,
      (∀ i j, j < i → LinearMap.toMatrix e e g i j = 0) →
        ρ g x = (∏ i, LinearMap.toMatrix e e g i i ^ l i) • x

end Representation
