/-
Tests for the fusion algebra of a monoidal category.
-/
import Canon.TensorCat.FusionAlgebra
import Canon.TensorCat.Grothendieck.Sanity
import Mathlib.LinearAlgebra.TensorProduct.Basis

namespace TensorCat

namespace FusionAlgebra

namespace Sanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module
open scoped TensorProduct

universe w v u

section General

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [MonoidalCategory C]

/-- Link. The underlying type of the fusion algebra is the tensor product over `ℤ` of `ℂ` with
the Grothendieck ring `TensorCat.GrothendieckRing C`, and the class of an object is `1 ⊗ [X]`,
with `[X]` its class in that ring. -/
theorem mk_eq_tmul (X : C) :
    (mk X : FusionAlgebra C) =
      ((1 : ℂ) ⊗ₜ[ℤ] GrothendieckRing.mk X : ℂ ⊗[ℤ] GrothendieckRing C) :=
  rfl

/-- Property. The product comes from the tensor product: `[X ⊗ Y] = [X] [Y]`. -/
theorem mk_tensorObj (X Y : C) : (mk (X ⊗ Y) : FusionAlgebra C) = mk X * mk Y := by
  unfold mk
  rw [GrothendieckRing.mk_tensor]
  exact map_mul _ _ _

/-- Property. The class of the unit object is the identity of the fusion algebra. -/
theorem mk_tensorUnit : (mk (𝟙_ C) : FusionAlgebra C) = 1 := by
  unfold mk
  rw [GrothendieckRing.mk_unit]
  exact map_one _

/-- Property. Isomorphic objects have the same class. -/
theorem mk_eq_of_iso {X Y : C} (e : X ≅ Y) : (mk X : FusionAlgebra C) = mk Y := by
  unfold mk
  rw [GrothendieckRing.mk_eq_of_iso e]

/-- Property. The class of the middle term of a short exact sequence is the sum of the classes
of its two ends. -/
theorem mk_shortExact {S : ShortComplex C} (hS : S.ShortExact) :
    (mk S.X₂ : FusionAlgebra C) = mk S.X₁ + mk S.X₃ := by
  unfold mk
  rw [GrothendieckRing.mk_shortExact hS]
  exact map_add _ _ _

/-- Property. The classes of the objects span the fusion algebra over `ℂ`. -/
theorem span_range_mk : Submodule.span ℂ (Set.range (mk : C → FusionAlgebra C)) = ⊤ := by
  have key : ∀ x : ℂ ⊗[ℤ] GrothendieckRing C,
      x ∈ Submodule.span ℂ (Set.range fun X : C => (1 : ℂ) ⊗ₜ[ℤ] GrothendieckRing.mk X) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => exact zero_mem _
    | tmul z a =>
      induction a using GrothendieckRing.induction_on with
      | h_mk X =>
        have h : z ⊗ₜ[ℤ] GrothendieckRing.mk X = z • ((1 : ℂ) ⊗ₜ[ℤ] GrothendieckRing.mk X) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [h]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨X, rfl⟩)
      | h_add a b ha hb =>
        rw [TensorProduct.tmul_add]
        exact add_mem ha hb
      | h_neg a ha =>
        rw [TensorProduct.tmul_neg]
        exact neg_mem ha
    | add x y hx hy => exact add_mem hx hy
  exact eq_top_iff.2 fun x _ => key x

/-- Property. The fusion algebra of a braided category is commutative. -/
theorem mul_comm_of_braided [BraidedCategory C] (x y : FusionAlgebra C) : x * y = y * x := by
  have key : ∀ x y : ℂ ⊗[ℤ] GrothendieckRing C, x * y = y * x := by
    intro x y
    induction x using TensorProduct.induction_on with
    | zero => rw [zero_mul, mul_zero]
    | tmul z a =>
      induction y using TensorProduct.induction_on with
      | zero => rw [zero_mul, mul_zero]
      | tmul z' b =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          mul_comm z, GrothendieckRing.Sanity.mul_comm_of_braided a]
      | add y₁ y₂ h₁ h₂ => rw [mul_add, add_mul, h₁, h₂]
    | add x₁ x₂ h₁ h₂ => rw [add_mul, mul_add, h₁, h₂]
  exact key x y

end General

section Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]

/-- Property. The class of a direct sum of two objects is the sum of their classes. -/
theorem mk_biprod [HasZeroObject C] (X Y : C) [HasBinaryBiproduct X Y] :
    (mk (X ⊞ Y) : FusionAlgebra C) = mk X + mk Y := by
  unfold mk
  rw [GrothendieckRing.Sanity.mk_biprod]
  exact map_add _ _ _

end Preadditive

section Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ U : C, PreservesFiniteLimits (tensorLeft U)]
  [∀ U : C, PreservesFiniteColimits (tensorLeft U)]
  [∀ U : C, PreservesFiniteLimits (tensorRight U)]
  [∀ U : C, PreservesFiniteColimits (tensorRight U)]

/-- Property. In an abelian monoidal category whose objects have finite length and whose tensor
product is exact in each variable, the classes of the simple objects form a basis of the fusion
algebra as a complex vector space: there is a basis indexed by the classes of the simple objects
in the Grothendieck ring whose vector at the class of a simple object `T` is `[T]`. -/
theorem exists_basis_simpleClasses (hfin : ∀ X : C, HasFiniteLength X) :
    ∃ b : Basis (GrothendieckRing.simpleClasses C) ℂ (FusionAlgebra C),
      ∀ (T : C) (hT : Simple T), b ⟨GrothendieckRing.mk T, T, hT, rfl⟩ = mk T := by
  obtain ⟨b, hb, -⟩ := GrothendieckRing.Sanity.exists_basis_simpleClasses hfin
  have key : ∃ b' : Basis (GrothendieckRing.simpleClasses C) ℂ (ℂ ⊗[ℤ] GrothendieckRing C),
      ∀ (T : C) (hT : Simple T),
        b' ⟨GrothendieckRing.mk T, T, hT, rfl⟩ = (1 : ℂ) ⊗ₜ[ℤ] GrothendieckRing.mk T :=
    ⟨b.baseChange ℂ, fun T hT => by rw [Basis.baseChange_apply, hb]⟩
  exact key

end Abelian

section Multitensor

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsMultitensor k C]

include k

/-- Example. The setting of the source: in a multitensor category, for instance a semisimple
rigid tensor category, the classes of the simple objects form a basis of the fusion algebra as a
complex vector space. -/
theorem multitensor_exists_basis_simpleClasses :
    ∃ b : Basis (GrothendieckRing.simpleClasses C) ℂ (FusionAlgebra C),
      ∀ (T : C) (hT : Simple T), b ⟨GrothendieckRing.mk T, T, hT, rfl⟩ = mk T := by
  obtain ⟨b, hb, -⟩ := GrothendieckRing.Sanity.multitensor_exists_basis_simpleClasses k (C := C)
  have key : ∃ b' : Basis (GrothendieckRing.simpleClasses C) ℂ (ℂ ⊗[ℤ] GrothendieckRing C),
      ∀ (T : C) (hT : Simple T),
        b' ⟨GrothendieckRing.mk T, T, hT, rfl⟩ = (1 : ℂ) ⊗ₜ[ℤ] GrothendieckRing.mk T :=
    ⟨b.baseChange ℂ, fun T hT => by rw [Basis.baseChange_apply, hb]⟩
  exact key

end Multitensor

section Vec

variable (k : Type u) [Field k]

/-- Example. The fusion algebra of the category of finite-dimensional vector spaces is the
algebra `ℂ`, the class of a vector space corresponding to its dimension. -/
theorem vec_exists_algEquiv :
    ∃ e : FusionAlgebra (FGModuleCat.{u} k) ≃ₐ[ℂ] ℂ,
      ∀ V : FGModuleCat.{u} k, e (mk V) = (finrank k V : ℂ) := by
  obtain ⟨e₀, he₀⟩ := GrothendieckRing.Sanity.vec_exists_ringEquiv k
  have key : ∃ e : (ℂ ⊗[ℤ] GrothendieckRing (FGModuleCat.{u} k)) ≃ₐ[ℂ] ℂ,
      ∀ V : FGModuleCat.{u} k, e ((1 : ℂ) ⊗ₜ[ℤ] GrothendieckRing.mk V) = (finrank k V : ℂ) := by
    refine ⟨(Algebra.TensorProduct.congr (AlgEquiv.refl : ℂ ≃ₐ[ℂ] ℂ) e₀.toIntAlgEquiv).trans
      (Algebra.TensorProduct.rid ℤ ℂ ℂ), fun V => ?_⟩
    rw [AlgEquiv.trans_apply, Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
    change Algebra.TensorProduct.rid ℤ ℂ ℂ ((1 : ℂ) ⊗ₜ[ℤ] e₀ (GrothendieckRing.mk V)) = _
    rw [he₀, Algebra.TensorProduct.rid_tmul]
    simp
  exact key

/-- Value. Two finite-dimensional vector spaces have the same class in the fusion algebra
exactly when they have the same dimension. -/
theorem vec_mk_eq_mk_iff (V W : FGModuleCat.{u} k) :
    (mk V : FusionAlgebra (FGModuleCat.{u} k)) = mk W ↔ finrank k V = finrank k W := by
  obtain ⟨e, he⟩ := vec_exists_algEquiv k
  constructor
  · intro h
    have h' := congrArg e h
    rw [he, he] at h'
    exact_mod_cast h'
  · intro h
    unfold mk
    rw [(GrothendieckRing.Sanity.vec_mk_eq_mk_iff k V W).2 h]

/-- Non-example. The classes of a plane and of a line are different. -/
theorem vec_mk_plane_ne_mk_line :
    (mk (FGModuleCat.of k (Fin 2 → k)) : FusionAlgebra (FGModuleCat.{u} k)) ≠
      mk (FGModuleCat.of k k) := by
  rw [Ne, vec_mk_eq_mk_iff]
  change finrank k (Fin 2 → k) ≠ finrank k k
  rw [Module.finrank_fin_fun, Module.finrank_self]
  decide

/-- Value. The class of a plane is twice the class of a line. -/
theorem vec_mk_plane_eq :
    (mk (FGModuleCat.of k (Fin 2 → k)) : FusionAlgebra (FGModuleCat.{u} k)) =
      mk (FGModuleCat.of k k) + mk (FGModuleCat.of k k) := by
  have h : (GrothendieckRing.mk (FGModuleCat.of k (Fin 2 → k)) :
      GrothendieckRing (FGModuleCat.{u} k)) =
        GrothendieckRing.mk (FGModuleCat.of k k) + GrothendieckRing.mk (FGModuleCat.of k k) := by
    rw [(GrothendieckRing.Sanity.vec_mk_values k).2,
      show (GrothendieckRing.mk (FGModuleCat.of k k) : GrothendieckRing (FGModuleCat.{u} k)) = 1
        from GrothendieckRing.mk_unit]
    norm_num
  unfold mk
  rw [h]
  exact map_add _ _ _

end Vec

section VecG

variable (k : Type u) [Field k] {G : Type v} [Group G] [Finite G]
  (ω : groupCohomology.mulCocycles₃ G kˣ)

omit [Finite G] in
/-- Value. In the fusion algebra of the category `Vec_G^ω` of `G`-graded vector spaces the
product of the classes of the one-dimensional objects of degrees `g` and `h` is the class of the
one of degree `g * h`, in this order. -/
theorem vecG_mk_single_mul (g h : G) :
    (mk (VecG.single k ω g) : FusionAlgebra (VecG k ω)) * mk (VecG.single k ω h) =
      mk (VecG.single k ω (g * h)) := by
  rw [← mk_tensorObj]
  exact mk_eq_of_iso (VecG.nonempty_single_tensor_single_iso (k := k) (ω := ω) g h).some

/-- Value. In the fusion algebra of `Vec_G^ω` the one-dimensional objects of degrees `g` and `h`
have the same class only for `g = h`. -/
theorem vecG_mk_single_eq_iff (g h : G) :
    (mk (VecG.single k ω g) : FusionAlgebra (VecG k ω)) = mk (VecG.single k ω h) ↔ g = h := by
  constructor
  · intro e
    obtain ⟨b, hb⟩ := multitensor_exists_basis_simpleClasses k (C := VecG k ω)
    have e' : b ⟨GrothendieckRing.mk (VecG.single k ω g), VecG.single k ω g, inferInstance, rfl⟩ =
        b ⟨GrothendieckRing.mk (VecG.single k ω h), VecG.single k ω h, inferInstance, rfl⟩ := by
      rw [hb _ inferInstance, hb _ inferInstance]
      exact e
    exact (GrothendieckRing.Sanity.vecG_mk_single_eq_iff k ω g h).1
      (congrArg Subtype.val (b.injective e'))
  · rintro rfl
    rfl

/-- Non-example. Without a braiding the fusion algebra need not be commutative: in the fusion
algebra of `Vec_G^ω` the classes of the one-dimensional objects of degrees `g` and `h` commute
only if `g` and `h` do. -/
theorem vecG_mk_single_mul_comm_iff (g h : G) :
    (mk (VecG.single k ω g) : FusionAlgebra (VecG k ω)) * mk (VecG.single k ω h) =
      mk (VecG.single k ω h) * mk (VecG.single k ω g) ↔ g * h = h * g := by
  rw [vecG_mk_single_mul, vecG_mk_single_mul, vecG_mk_single_eq_iff]

end VecG

end Sanity

end FusionAlgebra

end TensorCat
