import Canon.CategoryTheory.Preadditive.KrullSchmidt
import Canon.RepresentationTheory.Soergel.GradedRing

universe u v w₁ w₂

open CategoryTheory CategoryTheory.Limits Module TensorProduct ChangeOfRings
open scoped LaurentPolynomial

namespace Bimodule

variable (k : Type*) {R : Type u} [CommRing k] [Ring R] [Algebra k R]

/-- An `R`-bimodule (an `R ⊗[k] Rᵐᵒᵖ`-module) is *right finite* if it is finitely generated as a
right `R`-module (an `Rᵐᵒᵖ`-module, by restriction along `b ↦ 1 ⊗ b`).
See more: Soergel, *Kazhdan–Lusztig polynomials and indecomposable bimodules over polynomial
rings*, Notation 1.9.
Catalogue: rt-con-category-graded-r-bimodules-r-v. -/
def IsRightFinite (M : ModuleCat.{v} (R ⊗[k] Rᵐᵒᵖ)) : Prop :=
  Module.Finite Rᵐᵒᵖ ((ModuleCat.restrictScalars
    (Algebra.TensorProduct.includeRight (R := k) (A := R) (B := Rᵐᵒᵖ)).toRingHom).obj M)

end Bimodule

namespace GradedBimodule

variable {k : Type*} {R : Type u} [CommRing k] [Ring R] [Algebra k R]
  (𝒜 : ℤ → Submodule k R) [GradedAlgebra 𝒜]

/-- Soergel's category `R_V`: the full subcategory of `ℤ`-graded `R`-bimodules finitely generated
both as left and as right `R`-modules. The left and right `k`-actions agree, a bimodule being an
`R ⊗[k] Rᵐᵒᵖ`-module. The ring structure on `⟨R_V⟩` (from `⊗_R`) is not carried.
See more: Soergel, *Kazhdan–Lusztig polynomials and indecomposable bimodules over polynomial
rings*, Notation 1.9.
Catalogue: rt-con-category-graded-r-bimodules-r-v. -/
abbrev BothFinite : Type _ :=
  ObjectProperty.FullSubcategory (C := GradedBimodule.{u, v} 𝒜)
    fun M => Bimodule.IsLeftFinite k M.bimod ∧ Bimodule.IsRightFinite k M.bimod

end GradedBimodule

namespace CoxeterMatrix.Realization

variable {B : Type u} {M : CoxeterMatrix B} {k : Type w₁} {h : Type w₂} [CommRing k]
  [AddCommGroup h] [Module k h] [Module.Free k h] [Module.Finite k h] (P : M.Realization k h)
  {W : Type*} [Group W] (cs : CoxeterSystem M W)

local notation "𝓡" => SymmetricAlgebra k (Dual k h)

/-- The ideal of `Gr(A) = ⋃_{x ∈ A} Gr(x) ⊆ V × V`, `Gr(x) = {(xλ, λ)}`: the intersection over
`x ∈ A` of the kernels of the maps `R ⊗ R → R`, `f ⊗ g ↦ f · x(g)` (the ideals of the
`Gr(x)`). For `k` infinite this is the ideal of functions vanishing on `Gr(A)`; for `A = ∅` it
is `R ⊗ R`.
See more: Soergel, *Kazhdan–Lusztig polynomials and indecomposable bimodules over polynomial
rings*, Notation 3.3.
Catalogue: rt-con-graded-r-bimodule-r-regular-functions-graph. -/
noncomputable def graphIdeal (A : Set W) : Ideal (𝓡 ⊗[k] 𝓡) :=
  ⨅ x ∈ A, RingHom.ker (Algebra.TensorProduct.productMap (AlgHom.id k 𝓡) (P.polyAction cs x))

/-- `R(A) = R(Gr(A))`, the regular functions on `Gr(A)`: the quotient `(R ⊗ R)/I(Gr(A))` as an
`R`-bimodule (`R ⊗ R`-module). `R(x) = R({x})`, `R(≤x) = R({y | y ≤ x})`. The value is ungraded:
the graded bimodule of the source is `gradedGraphBimodule` (`Classical.Basic.GradedGraph`). Here
`V = 𝔥` is the representation of a realization of `(W, S)`; the source allows any
finite-dimensional representation of any group, over an infinite field.
See more: Soergel, *Kazhdan–Lusztig polynomials and indecomposable bimodules over polynomial
rings*, Notation 3.3 (auxiliary; the printed notion is `gradedGraphBimodule`).
Catalogue: rt-con-graded-r-bimodule-r-regular-functions-graph. -/
noncomputable def graphBimodule (A : Set W) : ModuleCat.{max w₁ w₂} (𝓡 ⊗[k] 𝓡) :=
  ModuleCat.of _ ((𝓡 ⊗[k] 𝓡) ⧸ P.graphIdeal cs A)

/-- The degree-`i` piece of `R(A)`: the image of the span of the `f ⊗ g` with `f`, `g`
homogeneous and `deg f + deg g = i` (`𝔥^*` in degree two).
See more: Soergel, *Kazhdan–Lusztig polynomials and indecomposable bimodules over polynomial
rings*, Notation 3.3.
Catalogue: rt-con-graded-r-bimodule-r-regular-functions-graph. -/
noncomputable def graphBimoduleGrading (A : Set W) (i : ℤ) : AddSubgroup (P.graphBimodule cs A) :=
  AddSubgroup.closure {x | ∃ (a b : ℕ) (f g : 𝓡),
    f ∈ SymmetricAlgebra.doubledGrading k (Dual k h) a ∧
    g ∈ SymmetricAlgebra.doubledGrading k (Dual k h) b ∧ (a : ℤ) + b = i ∧
    x = Ideal.Quotient.mk (P.graphIdeal cs A) (f ⊗ₜ[k] g)}

/-- The grading of `θ_s M = R[1] ⊗_{R^s} M` (underlying bimodule `P.bottSamelsonStep cs s`) for
a bimodule `M` graded by `ℳ`: degree `i` is spanned by the `f ⊗ m` with `f ∈ R` of degree `a`,
`m ∈ ℳ b` and `a + b = i + 1` (the shift `(N[1])ⁱ = Nⁱ⁺¹`), so `1 ⊗ m` has degree `b - 1`.
See more: Soergel, *Kazhdan–Lusztig polynomials and indecomposable bimodules over polynomial
rings*, Notation 5.6.
Catalogue: rt-con-bott-samelson-functor-s. -/
noncomputable def bottSamelsonStepGrading (s : B) (N : ModuleCat.{max w₁ w₂} (𝓡 ⊗[k] 𝓡))
    (ℳ : ℤ → AddSubgroup N) (i : ℤ) : AddSubgroup ((P.bottSamelsonStep cs s).obj N) :=
  AddSubgroup.closure {x | ∃ (a : ℕ) (b : ℤ) (f : 𝓡) (m : N),
    f ∈ SymmetricAlgebra.doubledGrading k (Dual k h) a ∧ m ∈ ℳ b ∧ (a : ℤ) + b = i + 1 ∧
    x = (f ⊗ₜ[k] (1 : 𝓡)) ⊗ₜ[P.invariantSubalgebra cs s ⊗[k] 𝓡,
      (Algebra.TensorProduct.map (P.invariantSubalgebra cs s).val (AlgHom.id k 𝓡)).toRingHom]
      (show (ModuleCat.restrictScalars (R := P.invariantSubalgebra cs s ⊗[k] 𝓡)
        (Algebra.TensorProduct.map (P.invariantSubalgebra cs s).val
          (AlgHom.id k 𝓡)).toRingHom).obj N from m)}

end CoxeterMatrix.Realization

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- `B^{⊕p} = ⨁_{i ∈ ℤ} B(i)^{⊕aᵢ}` for `p = Σ aᵢ vⁱ ∈ ℤ_{≥0}[v^{±1}]`: the biproduct, over the
pairs `(i, c)` with `c < aᵢ`, of the shifts `B⟦i⟧`; `B^{⊕0} = 0`, `B^{⊕vⁿ} = B⟦n⟧`.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §3.3, unnumbered.
Catalogue: rt-def-bimodule-b-p-polynomial-p. -/
noncomputable def laurentSum [HasFiniteBiproducts C] [HasShift C ℤ] (p : ℕ[T;T⁻¹]) (X : C) : C :=
  ⨁ fun j : Σ i : p.coeff.support, Fin (p.coeff i) ↦ X⟦(j.1 : ℤ)⟧

namespace Soergel

variable {W : Type*} (b : W → C)

/-- For objects `b x = B_x` (`x ∈ W`) and `X ⊆ W`, the objects of `C^X`: those isomorphic to a
finite direct sum of `B_x` with `x ∈ X` (no shifts; the empty sum is allowed). `C^c` is the case
of a two-sided cell `X = c`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §18.15, unnumbered.
Catalogue: rt-con-truncated-soergel-bimodule-category-c-c-subcategories-c-x. -/
def finiteSums [HasFiniteBiproducts C] (X : Set W) : ObjectProperty C := fun N ↦
  ∃ (n : ℕ) (x : Fin n → W), (∀ a, x a ∈ X) ∧ Nonempty (N ≅ ⨁ fun a ↦ b (x a))

/-- `C^X`: the full subcategory of `C` on the finite direct sums of `B_x`, `x ∈ X`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §18.15, unnumbered.
Catalogue: rt-con-truncated-soergel-bimodule-category-c-c-subcategories-c-x. -/
abbrev FiniteSumCat [HasFiniteBiproducts C] (X : Set W) : Type u :=
  (finiteSums b X).FullSubcategory

/-- The family `b` is *Hom-orthonormal* over `k`: `Hom(B_x, B_y) = δ_{xy} k`, i.e. `c ↦ c • 𝟙`
is a bijection `k → End(B_x)` and `Hom(B_x, B_y) = 0` for `x ≠ y`. This holds for the
indecomposable Soergel bimodules with degree-zero morphisms over `ℂ` (Soergel, Elias–Williamson),
the setting of the source's `C`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §18.15, unnumbered.
Catalogue: rt-con-coefficient-vector-spaces-e-z-m-objects-c-c. -/
class IsHomOrthonormal (k : Type*) [Ring k] [Linear k C] : Prop where
  bijective_smul_id (x : W) : Function.Bijective fun c : k ↦ c • 𝟙 (b x)
  subsingleton_hom (x y : W) : x ≠ y → Subsingleton (b x ⟶ b y)

/-- `E_z^M = Hom_C(B_z, M)`, the `k`-module of morphisms `B_z ⟶ M` of the `k`-linear category `C`,
for a Hom-orthonormal family `z ↦ B_z` (`Hom(B_x, B_y) = δ_{xy} k`). There it is the multiplicity
space: `M ≅ ⨁_z E_z^M ⊗ B_z` for `M` a finite direct sum of `B_x`'s.
See more: Lusztig, *Hecke algebras with unequal parameters*, §18.15, unnumbered.
Catalogue: rt-con-coefficient-vector-spaces-e-z-m-objects-c-c. -/
def coefficientSpace (k : Type*) [Ring k] [Linear k C] [IsHomOrthonormal b k] (z : W) (N : C) :
    ModuleCat.{v} k :=
  ModuleCat.of k (b z ⟶ N)

end Soergel

end CategoryTheory
