import Canon.RepresentationTheory.Hecke.Distinguished
import Mathlib.Algebra.Algebra.Bilinear

noncomputable section

open LaurentPolynomial

namespace Module.Basis

variable {W H : Type*} [Group W] [Ring H] [Algebra ℤ[T;T⁻¹] H] (c : Module.Basis W ℤ[T;T⁻¹] H)
  (A : Type*) [CommRing A]

/-- Lusztig's ring `J_A = A ⊗ J`: the formal sums `Σ_w f(w) t_w` with `f : W → A` finitely
supported, with the product `t_x t_y = Σ_z γ_{x,y,z⁻¹} t_z` (the instances below); `J = J_ℤ`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §18.3, p. 79.
Catalogue: rt-con-lusztig-s-asymptotic-hecke-algebra-j. -/
@[nolint unusedArguments]
def AsymptoticRing (_c : Module.Basis W ℤ[T;T⁻¹] H) (A : Type*) [CommRing A] : Type _ := W →₀ A

/-- The product `t_x t_y = Σ_z γ_{x,y,z⁻¹} t_z`, as a finitely supported function of `z`; it is
finite since `γ_{x,y,z⁻¹} ≠ 0` forces `h_{x,y,z} ≠ 0`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §18.3, p. 79.
Catalogue: rt-con-lusztig-s-asymptotic-hecke-algebra-j. -/
def asymptoticMulBasis (x y : W) : W →₀ A :=
  Finsupp.onFinset (c.repr (c x * c y)).support (fun z ↦ (c.lusztigGamma x y z⁻¹ : A))
    fun z hz ↦ Finsupp.mem_support_iff.2 fun h ↦
      hz (by simp only [lusztigGamma, structureConst, inv_inv, h, AddMonoidAlgebra.coeff_zero,
        Finsupp.coe_zero, Pi.zero_apply, Int.cast_zero])

/-- The product of `J_A` as an `A`-bilinear map: `(Σ f(x) t_x)(Σ g(y) t_y) = Σ f(x) g(y) t_x t_y`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §18.3, p. 79.
Catalogue: rt-con-lusztig-s-asymptotic-hecke-algebra-j. -/
def asymptoticMul : (W →₀ A) →ₗ[A] (W →₀ A) →ₗ[A] (W →₀ A) :=
  Finsupp.basisSingleOne.constr A fun x ↦ Finsupp.basisSingleOne.constr A fun y ↦
    c.asymptoticMulBasis A x y

/-- `J_A` is the free `A`-module on the `t_w`, as an additive group.
See more: Lusztig, *Hecke algebras with unequal parameters*, §18.3, p. 79.
Catalogue: rt-con-lusztig-s-asymptotic-hecke-algebra-j. -/
instance : AddCommGroup (c.AsymptoticRing A) := inferInstanceAs (AddCommGroup (W →₀ A))

/-- `J_A` is an `A`-module (the free module on the `t_w`).
See more: Lusztig, *Hecke algebras with unequal parameters*, §18.3, p. 79.
Catalogue: rt-con-lusztig-s-asymptotic-hecke-algebra-j. -/
instance : Module A (c.AsymptoticRing A) := inferInstanceAs (Module A (W →₀ A))

/-- `J_A` is a non-unital, non-associative ring (associativity and the unit are results).
See more: Lusztig, *Hecke algebras with unequal parameters*, §18.3, p. 79.
Catalogue: rt-con-lusztig-s-asymptotic-hecke-algebra-j. -/
instance : NonUnitalNonAssocRing (c.AsymptoticRing A) :=
  { (inferInstance : AddCommGroup (c.AsymptoticRing A)) with
    mul := fun f g ↦ c.asymptoticMul A f g
    left_distrib := fun f g h ↦ map_add (c.asymptoticMul A f) g h
    right_distrib := fun f g h ↦ LinearMap.map_add₂ (c.asymptoticMul A) f g h
    zero_mul := fun f ↦ LinearMap.map_zero₂ (c.asymptoticMul A) f
    mul_zero := fun f ↦ map_zero (c.asymptoticMul A f) }

/-- The product of `J_A` is `A`-linear in the first factor.
See more: Lusztig, *Hecke algebras with unequal parameters*, §18.3, p. 79.
Catalogue: rt-con-lusztig-s-asymptotic-hecke-algebra-j. -/
instance : IsScalarTower A (c.AsymptoticRing A) (c.AsymptoticRing A) :=
  ⟨fun a f g ↦ LinearMap.map_smul₂ (c.asymptoticMul A) a f g⟩

/-- The product of `J_A` is `A`-linear in the second factor.
See more: Lusztig, *Hecke algebras with unequal parameters*, §18.3, p. 79.
Catalogue: rt-con-lusztig-s-asymptotic-hecke-algebra-j. -/
instance : SMulCommClass A (c.AsymptoticRing A) (c.AsymptoticRing A) :=
  ⟨fun a f g ↦ (map_smul (c.asymptoticMul A f) a g).symm⟩

/-- The basis `(t_w)_{w ∈ W}` of `J_A`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §18.3, p. 79.
Catalogue: rt-con-lusztig-s-asymptotic-hecke-algebra-j. -/
def asymptoticBasis : Module.Basis W A (c.AsymptoticRing A) :=
  Finsupp.basisSingleOne

/-- `J_A^X`, the `A`-submodule of `J_A` spanned by the `t_x`, `x ∈ X`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §18.3, p. 79.
Catalogue: rt-con-lusztig-s-asymptotic-hecke-algebra-j. -/
def asymptoticSubmodule (X : Set W) : Submodule A (c.AsymptoticRing A) :=
  Submodule.span A (c.asymptoticBasis A '' X)

/-- The inclusion `J_A ⊂ J̃_A = (W → A)` of the finite formal sums into all formal sums.
See more: Lusztig, *Hecke algebras with unequal parameters*, §18.13, unnumbered, p. 85.
Catalogue: rt-con-module-j-all-formal-sums-w. -/
def asymptoticToFormalSum : c.AsymptoticRing A →ₗ[A] (W → A) :=
  Finsupp.lcoeFun

/-- The product of formal sums `f'' = f f'`, `f''(z) = Σ_{x,y} f(x) f'(y) γ_{x,y,z⁻¹}`, the sum
taken over pairs `(x, y)`; it is `0` when infinitely many terms are nonzero.
See more: Lusztig, *Hecke algebras with unequal parameters*, §18.13, unnumbered, p. 86.
Catalogue: rt-con-algebras-j-j-j-left-right-two-sided-admissible-formal-sums. -/
def asymptoticConvolution (f g : W → A) : W → A :=
  fun z ↦ ∑ᶠ p : W × W, f p.1 * g p.2 * (c.lusztigGamma p.1 p.2 z⁻¹ : A)

/-- The `J_A`-module structure `∗` on `H` transported along `b_w ↦ t_w` (for the basis `b = c†`):
`j ∗ h` corresponds to `j · h` in `J_A`, so `t_x ∗ b_w = Σ_z γ_{x,w,z⁻¹} b_z`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §18.10, unnumbered, p. 83.
Catalogue: rt-con-j-module-structure-h-transported-j-itself. -/
def heckeAsymptoticAction (b : Module.Basis W ℤ[T;T⁻¹] H) :
    c.AsymptoticRing ℤ[T;T⁻¹] →ₗ[ℤ[T;T⁻¹]] Module.End ℤ[T;T⁻¹] H :=
  b.repr.symm.conj.toLinearMap ∘ₗ
    LinearMap.mul ℤ[T;T⁻¹] (c.AsymptoticRing ℤ[T;T⁻¹])

end Module.Basis

namespace CoxeterSystem

variable {B W H : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
  [Ring H] [Algebra ℤ[T;T⁻¹] H] (c : Module.Basis W ℤ[T;T⁻¹] H)

/-- `f : W → A` is left admissible: `supp f` meets every left cell in a finite set.
See more: Lusztig, *Hecke algebras with unequal parameters*, §18.13, unnumbered, p. 85.
Catalogue: rt-def-left-right-admissible-functions-w. -/
def IsLeftAdmissible {A : Type*} [Zero A] (f : W → A) : Prop :=
  ∀ Γ ∈ cs.klLeftCells c, (Function.support f ∩ Γ).Finite

/-- `f : W → A` is right admissible: `supp f` meets every right cell in a finite set.
See more: Lusztig, *Hecke algebras with unequal parameters*, §18.13, unnumbered, p. 85.
Catalogue: rt-def-left-right-admissible-functions-w. -/
def IsRightAdmissible {A : Type*} [Zero A] (f : W → A) : Prop :=
  ∀ Γ ∈ cs.klRightCells c, (Function.support f ∩ Γ).Finite

variable (A : Type*) [CommRing A]

/-- `ˇJ_A ⊆ J̃_A`: the formal sums `Σ f(w) t_w` with `f` left admissible.
See more: Lusztig, *Hecke algebras with unequal parameters*, §18.13, unnumbered, p. 86.
Catalogue: rt-con-algebras-j-j-j-left-right-two-sided-admissible-formal-sums. -/
def leftAdmissible : Submodule A (W → A) where
  carrier := {f | cs.IsLeftAdmissible c f}
  add_mem' {f g} hf hg := fun Γ hΓ ↦ ((hf Γ hΓ).union (hg Γ hΓ)).subset fun w hw ↦
    (Function.support_add f g hw.1).imp (⟨·, hw.2⟩) (⟨·, hw.2⟩)
  zero_mem' := fun Γ _ ↦ by
    simp only [Function.support_zero, Set.empty_inter, Set.finite_empty]
  smul_mem' a f hf := fun Γ hΓ ↦ (hf Γ hΓ).subset fun w hw ↦
    ⟨Function.support_const_smul_subset a f hw.1, hw.2⟩

/-- `J̌_A ⊆ J̃_A`: the formal sums `Σ f(w) t_w` with `f` right admissible.
See more: Lusztig, *Hecke algebras with unequal parameters*, §18.13, unnumbered, p. 86.
Catalogue: rt-con-algebras-j-j-j-left-right-two-sided-admissible-formal-sums. -/
def rightAdmissible : Submodule A (W → A) where
  carrier := {f | cs.IsRightAdmissible c f}
  add_mem' {f g} hf hg := fun Γ hΓ ↦ ((hf Γ hΓ).union (hg Γ hΓ)).subset fun w hw ↦
    (Function.support_add f g hw.1).imp (⟨·, hw.2⟩) (⟨·, hw.2⟩)
  zero_mem' := fun Γ _ ↦ by
    simp only [Function.support_zero, Set.empty_inter, Set.finite_empty]
  smul_mem' a f hf := fun Γ hΓ ↦ (hf Γ hΓ).subset fun w hw ↦
    ⟨Function.support_const_smul_subset a f hw.1, hw.2⟩

/-- `J̌A = ˇJ_A ∩ J̌_A`: the formal sums whose function is left and right admissible.
See more: Lusztig, *Hecke algebras with unequal parameters*, §18.13, unnumbered, p. 86.
Catalogue: rt-con-algebras-j-j-j-left-right-two-sided-admissible-formal-sums. -/
def twoSidedAdmissible : Submodule A (W → A) :=
  cs.leftAdmissible c A ⊓ cs.rightAdmissible c A

end CoxeterSystem
