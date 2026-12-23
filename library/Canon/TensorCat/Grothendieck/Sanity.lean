/-
Tests for the Grothendieck ring of a monoidal category.
-/
import Canon.TensorCat.Grothendieck
import Canon.RingTheory.ZPlusRing
import Canon.Lemmas.CategoryTheory.ShortExactAdditive
import Canon.Lemmas.Grothendieck.PrincipalIdealDomain
import Canon.Lemmas.RingTheory.RingQuotAddLift
import Canon.Lemmas.TensorCat.FiniteLength
import Canon.Lemmas.TensorCat.JordanHolder
import Canon.Lemmas.TensorCat.LocallyFinite
import Canon.Lemmas.TensorCat.VecFinrank
import Canon.Lemmas.TensorCat.VecG.Simples
import Canon.TensorCat.Basic
import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Action.Monoidal
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.LinearAlgebra.Basis.Basic

namespace TensorCat

namespace GrothendieckRing

namespace Sanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module

universe w v u v' u'

section General

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [MonoidalCategory C]

/-- Property. The class of a zero object is zero. -/
theorem mk_isZero {X : C} (hX : IsZero X) : (mk X : GrothendieckRing C) = 0 :=
  AdditiveOnShortExact.map_isZero mk (fun _ hS => mk_shortExact hS) hX

/-- Property. The class of a tensor product is the product of the classes: `[X ⊗ Y] = [X][Y]`,
in this order. -/
theorem mk_tensorObj_eq_mul (X Y : C) : (mk (X ⊗ Y) : GrothendieckRing C) = mk X * mk Y :=
  mk_tensor X Y

/-- Property. The class of the unit object is the identity of the ring: `[𝟙] = 1`. -/
theorem mk_tensorUnit_eq_one : (mk (𝟙_ C) : GrothendieckRing C) = 1 :=
  mk_unit

/-- Property. The universal property: a function on objects with values in a ring that is
constant on isomorphism classes, sends the unit object to `1`, tensor products to products
and is additive on short exact sequences factors through the classes of objects by exactly
one ring homomorphism. -/
theorem existsUnique_ringHom {R : Type*} [Ring R] (φ : C → R)
    (hiso : ∀ X Y : C, Nonempty (X ≅ Y) → φ X = φ Y) (hunit : φ (𝟙_ C) = 1)
    (hmul : ∀ X Y : C, φ (X ⊗ Y) = φ X * φ Y)
    (hadd : ∀ S : ShortComplex C, S.ShortExact → φ S.X₂ = φ S.X₁ + φ S.X₃) :
    ∃! f : GrothendieckRing C →+* R, ∀ X : C, f (mk X) = φ X := by
  let ψ : Skeleton C →* R :=
    { toFun := Quotient.lift φ fun X Y h => hiso X Y h
      map_one' := by
        rw [Skeleton.one_eq]
        exact hunit
      map_mul' := by
        intro x y
        induction x using Quotient.inductionOn with
        | _ X =>
          induction y using Quotient.inductionOn with
          | _ Y =>
            rw [show (toSkeleton X * toSkeleton Y : Skeleton C) = toSkeleton (X ⊗ Y) from
              (Skeleton.toSkeleton_tensorObj X Y).symm]
            exact hmul X Y }
  refine ⟨liftRingHom ψ fun S hS => hadd S hS, fun X => liftRingHom_mk ψ _ X, fun g hg => ?_⟩
  exact ringHom_ext fun X => (hg X).trans (liftRingHom_mk ψ _ X).symm

/-- Property. The Grothendieck ring of a braided category is commutative. -/
theorem mul_comm_of_braided [BraidedCategory C] (x y : GrothendieckRing C) : x * y = y * x := by
  induction x using induction_on with
  | h_mk X =>
    induction y using induction_on with
    | h_mk Y => rw [← mk_tensor, ← mk_tensor, mk_eq_of_iso (β_ X Y)]
    | h_add y z hy hz => rw [mul_add, add_mul, hy, hz]
    | h_neg y hy => rw [mul_neg, neg_mul, hy]
  | h_add x z hx hz => rw [mul_add, add_mul, hx, hz]
  | h_neg x hx => rw [mul_neg, neg_mul, hx]

end General

section Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]

/-- Property. The class of a direct sum of two objects is the sum of their classes. -/
theorem mk_biprod [HasZeroObject C] (X Y : C) [HasBinaryBiproduct X Y] :
    (mk (X ⊞ Y) : GrothendieckRing C) = mk X + mk Y :=
  AdditiveOnShortExact.map_biprod mk (fun _ hS => mk_shortExact hS) X Y

/-- Property. The class of a finite direct sum, given as a bicone, is the sum of the classes
of the summands. -/
theorem mk_bicone [HasFiniteBiproducts C] {n : ℕ} {S : Fin n → C} (b : Bicone S)
    (hb : b.IsBilimit) : (mk b.pt : GrothendieckRing C) = ∑ i, mk (S i) :=
  AdditiveOnShortExact.map_bicone mk (fun _ hS => mk_shortExact hS) b hb

end Preadditive

section Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C]

/-- Property. For a morphism `f : X ⟶ Y` of an abelian category the classes of source and
target differ by the classes of kernel and cokernel: `[X] + [coker f] = [Y] + [ker f]`. The
two short exact sequences through the image of `f` are used, neither of which needs to
split. -/
theorem mk_add_mk_cokernel {X Y : C} (f : X ⟶ Y) :
    (mk X : GrothendieckRing C) + mk (cokernel f) = mk Y + mk (kernel f) := by
  have h₁ : (ShortComplex.mk (kernel.ι f) (Abelian.factorThruImage f)
      (by rw [← cancel_mono (Abelian.image.ι f), Category.assoc, Abelian.image.fac,
        kernel.condition, zero_comp])).ShortExact :=
    { exact := ShortComplex.exact_of_f_is_kernel _
        (isKernelOfComp (Abelian.image.ι f) f (kernelIsKernel f) _ (Abelian.image.fac f)) }
  have h₂ : (ShortComplex.mk (Abelian.image.ι f) (cokernel.π f)
      (kernel.condition (cokernel.π f))).ShortExact :=
    { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel (cokernel.π f)) }
  have e₁ := mk_shortExact h₁
  have e₂ := mk_shortExact h₂
  dsimp at e₁ e₂
  rw [e₁, e₂]
  abel

/-- Property. The class of an object with a Jordan–Hölder series is the sum of the classes
of the simple quotients of the series: a series of `X` whose simple quotients have classes
adding up to `a` gives `[X] = a`. -/
theorem mk_eq_of_compositionValue {X : C} {a : GrothendieckRing C}
    (h : CompositionValue (fun S : C => (mk S : GrothendieckRing C)) X a) : mk X = a := by
  induction h with
  | zero X hX => exact mk_isZero hX
  | @step X Y Z a i p w hi hp hX hZ ih =>
    have : Epi p := epi_of_step i p w hp
    obtain ⟨hp⟩ := hp
    have hS : (ShortComplex.mk i p w).ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel _ hp }
    rw [← ih]
    exact mk_shortExact hS

/-- Property. In an abelian monoidal category whose objects have finite length the classes
of the simple objects span the Grothendieck ring as an abelian group. -/
theorem span_simpleClasses (hfin : ∀ X : C, HasFiniteLength X) :
    Submodule.span ℤ (simpleClasses C) = ⊤ := by
  have hmk : ∀ X : C, (mk X : GrothendieckRing C) ∈ Submodule.span ℤ (simpleClasses C) := by
    intro X
    induction hfin X with
    | zero X hX =>
      rw [mk_isZero hX]
      exact zero_mem _
    | @step X Y Z i p w hi hp _ hZ ih =>
      have : Epi p := epi_of_step i p w hp
      obtain ⟨hp⟩ := hp
      have hS : (ShortComplex.mk i p w).ShortExact :=
        { exact := ShortComplex.exact_of_g_is_cokernel _ hp }
      rw [show (mk Y : GrothendieckRing C) = mk X + mk Z from mk_shortExact hS]
      exact add_mem ih (Submodule.subset_span ⟨Z, hZ, rfl⟩)
  have hall : ∀ x : GrothendieckRing C, x ∈ Submodule.span ℤ (simpleClasses C) := by
    intro x
    induction x using induction_on with
    | h_mk X => exact hmk X
    | h_add x y hx hy => exact add_mem hx hy
    | h_neg x hx => exact neg_mem hx
  exact eq_top_iff.2 fun x _ => hall x

section Biexact

variable [MonoidalPreadditive C]
  [∀ U : C, PreservesFiniteLimits (tensorLeft U)]
  [∀ U : C, PreservesFiniteColimits (tensorLeft U)]
  [∀ U : C, PreservesFiniteLimits (tensorRight U)]
  [∀ U : C, PreservesFiniteColimits (tensorRight U)]

open Classical in
/-- Property. Multiplicities are additive. In an abelian monoidal category whose objects
have finite length and whose tensor product is exact in each variable, for every object `T`
there is an additive map on the Grothendieck ring whose value on the class of an object `X`
is the number of simple quotients isomorphic to `T` in any Jordan–Hölder series of `X`. -/
theorem exists_addMonoidHom_multiplicity (hfin : ∀ X : C, HasFiniteLength X) (T : C) :
    ∃ m : GrothendieckRing C →+ ℤ, ∀ (X : C) (n : ℤ),
      CompositionValue (fun Y : C => if Nonempty (Y ≅ T) then (1 : ℤ) else 0) X n →
        m (mk X) = n := by
  set φ : C → ℤ := fun Y : C => if Nonempty (Y ≅ T) then (1 : ℤ) else 0 with hφdef
  have hφ : ∀ {S S' : C}, Simple S → Simple S' → (S ≅ S') → φ S = φ S' := by
    intro S S' _ _ e
    have : Nonempty (S ≅ T) ↔ Nonempty (S' ≅ T) :=
      ⟨fun ⟨f⟩ => ⟨e.symm ≪≫ f⟩, fun ⟨f⟩ => ⟨e ≪≫ f⟩⟩
    simp only [hφdef, this]
  have hser : ∀ X : C, ∃ b : ℤ, CompositionValue φ X b := fun X =>
    (hasFiniteLength_iff_exists_compositionValue φ X).1 (hfin X)
  let g : Skeleton C → ℤ := fun x => compositionWeight φ ((fromSkeleton C).obj x)
  have hg : ∀ X : C, g (toSkeleton X) = compositionWeight φ X := fun X =>
    compositionWeight_of_iso (fromSkeletonToSkeletonIso X)
  have hof : ∀ U X V : C, MonoidAlgebra.of ℤ (Skeleton C) (toSkeleton U) *
      MonoidAlgebra.of ℤ (Skeleton C) (toSkeleton X) *
        MonoidAlgebra.of ℤ (Skeleton C) (toSkeleton V) =
      MonoidAlgebra.of ℤ (Skeleton C) (toSkeleton ((U ⊗ X) ⊗ V)) := by
    intro U X V
    rw [← map_mul, ← map_mul, ← Skeleton.toSkeleton_tensorObj, ← Skeleton.toSkeleton_tensorObj]
  have hrel : ∀ u v x y : MonoidAlgebra ℤ (Skeleton C), GrothendieckRing.Rel C x y →
      MonoidAlgebra.addLiftInt g (u * x * v) = MonoidAlgebra.addLiftInt g (u * y * v) := by
    rintro u v _ _ ⟨S, hS, rfl, rfl⟩
    refine MonoidAlgebra.map_mul_mul_eq_of_forall_of _ (fun m m' => ?_) u v
    obtain ⟨U, rfl⟩ : ∃ U, toSkeleton U = m := ⟨_, toSkeleton_fromSkeleton_obj m⟩
    obtain ⟨V, rfl⟩ : ∃ V, toSkeleton V = m' := ⟨_, toSkeleton_fromSkeleton_obj m'⟩
    have h5 : PreservesFiniteLimits (tensorLeft U ⋙ tensorRight V) :=
      comp_preservesFiniteLimits _ _
    have h6 : PreservesFiniteColimits (tensorLeft U ⋙ tensorRight V) :=
      comp_preservesFiniteColimits _ _
    have key := compositionWeight_shortExact hφ
      (hS.map_of_exact (tensorLeft U ⋙ tensorRight V)) (hser _)
    rw [mul_add, add_mul, map_add, hof, hof, hof, MonoidAlgebra.addLiftInt_of,
      MonoidAlgebra.addLiftInt_of, MonoidAlgebra.addLiftInt_of, hg, hg, hg]
    exact key
  refine ⟨RingQuot.addLift (GrothendieckRing.Rel C) (MonoidAlgebra.addLiftInt g) hrel,
    fun X n hn => ?_⟩
  rw [← compositionWeight_eq hφ hn, ← hg, ← MonoidAlgebra.addLiftInt_of g]
  exact RingQuot.addLift_mkRingHom _ _ _ _

open Classical in
/-- Property. In an abelian monoidal category whose objects have finite length and whose
tensor product is exact in each variable, two simple objects have the same class exactly
when they are isomorphic. -/
theorem mk_eq_mk_iff_of_simple (hfin : ∀ X : C, HasFiniteLength X) (X Y : C) [Simple X]
    [Simple Y] : (mk X : GrothendieckRing C) = mk Y ↔ Nonempty (X ≅ Y) := by
  refine ⟨fun h => ?_, fun ⟨e⟩ => mk_eq_of_iso e⟩
  obtain ⟨m, hm⟩ := exists_addMonoidHom_multiplicity hfin Y
  have hX := hm X _ (CompositionValue.of_simple _ X)
  have hY := hm Y _ (CompositionValue.of_simple _ Y)
  rw [h, hY, if_pos ⟨Iso.refl Y⟩] at hX
  by_contra hne
  rw [if_neg hne] at hX
  exact one_ne_zero hX

open Classical in
/-- Property. In an abelian monoidal category whose objects have finite length and whose
tensor product is exact in each variable, the classes of the simple objects are linearly
independent over `ℤ`. -/
theorem linearIndependent_simpleClasses (hfin : ∀ X : C, HasFiniteLength X) :
    LinearIndependent ℤ (Subtype.val : simpleClasses C → GrothendieckRing C) := by
  rw [linearIndependent_iff']
  rintro s c hc ⟨_, T, hT, rfl⟩ hi
  obtain ⟨m, hm⟩ := exists_addMonoidHom_multiplicity hfin T
  have hval : ∀ j : simpleClasses C,
      m (j : GrothendieckRing C) = if j = ⟨mk T, T, hT, rfl⟩ then 1 else 0 := by
    rintro ⟨_, Y, hY, rfl⟩
    rw [hm Y _ (CompositionValue.of_simple _ Y)]
    exact if_congr ((mk_eq_mk_iff_of_simple hfin Y T).symm.trans Subtype.mk_eq_mk.symm) rfl rfl
  have h := congrArg m hc
  rw [map_sum, map_zero] at h
  simp only [map_zsmul, hval, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    hi, if_true] at h
  exact h

open Classical in
/-- Property. The Grothendieck group as the source defines it. In an abelian monoidal
category whose objects have finite length and whose tensor product is exact in each
variable, the classes of the simple objects form a basis of the Grothendieck ring over `ℤ`,
and the coordinate of the class of an object `X` at the class of a simple object `T` is the
multiplicity of `T` in any Jordan–Hölder series of `X`. -/
theorem exists_basis_simpleClasses (hfin : ∀ X : C, HasFiniteLength X) :
    ∃ b : Basis (simpleClasses C) ℤ (GrothendieckRing C),
      (∀ x : simpleClasses C, b x = x) ∧
        ∀ (T X : C) (hT : Simple T) (n : ℤ),
          CompositionValue (fun Y : C => if Nonempty (Y ≅ T) then (1 : ℤ) else 0) X n →
            b.repr (mk X) ⟨mk T, T, hT, rfl⟩ = n := by
  let b : Basis (simpleClasses C) ℤ (GrothendieckRing C) :=
    Basis.mk (linearIndependent_simpleClasses hfin)
      (by rw [Subtype.range_coe, span_simpleClasses hfin])
  have hb : ∀ x : simpleClasses C, b x = x := fun x => Basis.mk_apply _ _ x
  refine ⟨b, hb, fun T X hT n hn => ?_⟩
  obtain ⟨m, hm⟩ := exists_addMonoidHom_multiplicity hfin T
  have hcoord : m.toIntLinearMap = b.coord ⟨mk T, T, hT, rfl⟩ := by
    refine b.ext fun j => ?_
    rw [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, hb]
    obtain ⟨_, Y, hY, rfl⟩ := j
    rw [AddMonoidHom.coe_toIntLinearMap, hm Y _ (CompositionValue.of_simple _ Y)]
    exact if_congr ((mk_eq_mk_iff_of_simple hfin Y T).symm.trans Subtype.mk_eq_mk.symm) rfl rfl
  rw [← Basis.coord_apply, ← hcoord, AddMonoidHom.coe_toIntLinearMap, hm X n hn]

end Biexact

end Abelian

section Multitensor

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsMultitensor k C]

include k

/-- Example. In a multitensor category two simple objects have the same class in the
Grothendieck ring exactly when they are isomorphic. -/
theorem multitensor_mk_eq_mk_iff_of_simple (X Y : C) [Simple X] [Simple Y] :
    (mk X : GrothendieckRing C) = mk Y ↔ Nonempty (X ≅ Y) := by
  let := IsLocallyFinite.toAbelian k C
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB k
  obtain ⟨_⟩ := IsMultitensor.rigid (k := k) (C := C)
  have := fun U : C => preservesFiniteLimits_tensorLeft_of_hasRightDual U
  have := fun U : C => preservesFiniteColimits_tensorLeft_of_hasLeftDual U
  have := fun U : C => preservesFiniteLimits_tensorRight_of_hasLeftDual U
  have := fun U : C => preservesFiniteColimits_tensorRight_of_hasRightDual U
  exact mk_eq_mk_iff_of_simple (fun X => IsLocallyFinite.hasFiniteLength k X) X Y

open Classical in
/-- Example. The Grothendieck ring of a multitensor category is the free abelian group on
the isomorphism classes of its simple objects, as the source defines it: the classes of the
simple objects form a basis over `ℤ`, and the coordinate of the class of an object `X` at
the class of a simple object `T` is the multiplicity of `T` in any Jordan–Hölder series of
`X`. -/
theorem multitensor_exists_basis_simpleClasses :
    ∃ b : Basis (simpleClasses C) ℤ (GrothendieckRing C),
      (∀ x : simpleClasses C, b x = x) ∧
        ∀ (T X : C) (hT : Simple T) (n : ℤ),
          CompositionValue (fun Y : C => if Nonempty (Y ≅ T) then (1 : ℤ) else 0) X n →
            b.repr (mk X) ⟨mk T, T, hT, rfl⟩ = n := by
  let := IsLocallyFinite.toAbelian k C
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB k
  obtain ⟨_⟩ := IsMultitensor.rigid (k := k) (C := C)
  have := fun U : C => preservesFiniteLimits_tensorLeft_of_hasRightDual U
  have := fun U : C => preservesFiniteColimits_tensorLeft_of_hasLeftDual U
  have := fun U : C => preservesFiniteLimits_tensorRight_of_hasLeftDual U
  have := fun U : C => preservesFiniteColimits_tensorRight_of_hasRightDual U
  exact exists_basis_simpleClasses fun X => IsLocallyFinite.hasFiniteLength k X

open Classical in
/-- Property. The Grothendieck ring of a multitensor category, with the classes of the simple
objects as its basis, is a `ℤ₊`-ring: the class of every object has non-negative
coordinates, so the products of two basis elements and the identity, the class of the unit
object, are combinations of basis elements with non-negative coefficients. -/
theorem multitensor_exists_basis_isZPlusRing :
    ∃ b : Basis (simpleClasses C) ℤ (GrothendieckRing C),
      (∀ x : simpleClasses C, b x = x) ∧ IsZPlusRing b ∧
        ∀ (X : C) (x : simpleClasses C), 0 ≤ b.repr (mk X) x := by
  obtain ⟨b, hb, hcoord⟩ := multitensor_exists_basis_simpleClasses k (C := C)
  have hnn : ∀ (X : C) (x : simpleClasses C), 0 ≤ b.repr (mk X) x := by
    rintro X ⟨_, T, hT, rfl⟩
    obtain ⟨n, hn⟩ := (hasFiniteLength_iff_exists_compositionValue
      (fun Y : C => if Nonempty (Y ≅ T) then (1 : ℤ) else 0) X).1
        (IsLocallyFinite.hasFiniteLength k X)
    rw [hcoord T X hT n hn]
    clear hcoord
    induction hn with
    | zero X hX => exact le_refl 0
    | step i p w hi hp _ hZ ih =>
      refine add_nonneg ih ?_
      split_ifs
      · exact zero_le_one
      · exact le_refl 0
  refine ⟨b, hb, ⟨fun i j l => ?_, fun l => ?_⟩, hnn⟩
  · obtain ⟨_, X, hX, rfl⟩ := i
    obtain ⟨_, Y, hY, rfl⟩ := j
    rw [hb, hb, ← mk_tensor]
    exact hnn _ l
  · rw [← mk_unit]
    exact hnn _ l

end Multitensor

section Vec

variable (k : Type u) [Field k]

/-- Value. In the category of finite-dimensional vector spaces the class of `V` is the
integer `finrank k V`. -/
theorem vec_mk_eq_natCast (V : FGModuleCat.{u} k) :
    (mk V : GrothendieckRing (FGModuleCat.{u} k)) = (finrank k V : ℕ) := by
  rw [fgModuleCat_additive_eq_nsmul mk (fun _ hS => mk_shortExact hS) V, nsmul_eq_mul]
  rw [show (mk (FGModuleCat.of k k) : GrothendieckRing (FGModuleCat.{u} k)) = 1 from mk_unit,
    mul_one]

/-- Example. The Grothendieck ring of the category of finite-dimensional vector spaces is
the ring of integers, the class of a vector space corresponding to its dimension. -/
theorem vec_exists_ringEquiv :
    ∃ e : GrothendieckRing (FGModuleCat.{u} k) ≃+* ℤ,
      ∀ V : FGModuleCat.{u} k, e (mk V) = (finrank k V : ℤ) := by
  let d : GrothendieckRing (FGModuleCat.{u} k) →+* ℤ :=
    liftRingHom (fgModuleCatFinrankHom k) (fgModuleCatFinrankHom_shortExact (k := k))
  have hd : ∀ V : FGModuleCat.{u} k, d (mk V) = (finrank k V : ℤ) := fun V =>
    liftRingHom_mk _ _ V
  refine ⟨RingEquiv.ofRingHom d (Int.castRingHom _) (RingHom.ext_int _ _) ?_, hd⟩
  refine ringHom_ext fun V => ?_
  rw [RingHom.comp_apply, hd, RingHom.id_apply, vec_mk_eq_natCast]
  simp

/-- Value. Two finite-dimensional vector spaces have the same class exactly when they have
the same dimension. -/
theorem vec_mk_eq_mk_iff (V W : FGModuleCat.{u} k) :
    (mk V : GrothendieckRing (FGModuleCat.{u} k)) = mk W ↔ finrank k V = finrank k W := by
  obtain ⟨e, he⟩ := vec_exists_ringEquiv k
  constructor
  · intro h
    have := congrArg e h
    rw [he, he] at this
    exact_mod_cast this
  · intro h
    rw [vec_mk_eq_natCast, vec_mk_eq_natCast, h]

/-- Non-example. The classes of a plane and of a line are different: the relations do not
collapse the ring. -/
theorem vec_mk_plane_ne_mk_line :
    (mk (FGModuleCat.of k (Fin 2 → k)) : GrothendieckRing (FGModuleCat.{u} k)) ≠
      mk (FGModuleCat.of k k) := by
  rw [Ne, vec_mk_eq_mk_iff]
  change finrank k (Fin 2 → k) ≠ finrank k k
  rw [Module.finrank_fin_fun, Module.finrank_self]
  decide

/-- Value. The integers embed in the Grothendieck ring of finite-dimensional vector spaces:
no multiple of the class of the unit object vanishes. -/
theorem vec_intCast_injective :
    Function.Injective (Int.cast : ℤ → GrothendieckRing (FGModuleCat.{u} k)) := by
  obtain ⟨e, -⟩ := vec_exists_ringEquiv k
  intro a b h
  have := congrArg e h
  simpa using this

/-- Value. The class of a zero-dimensional space is `0` and the class of a plane is `2`. -/
theorem vec_mk_values :
    (mk (FGModuleCat.of k PUnit.{u + 1}) : GrothendieckRing (FGModuleCat.{u} k)) = 0 ∧
      (mk (FGModuleCat.of k (Fin 2 → k)) : GrothendieckRing (FGModuleCat.{u} k)) = 2 := by
  constructor
  · rw [vec_mk_eq_natCast]
    change ((finrank k PUnit.{u + 1} : ℕ) : GrothendieckRing (FGModuleCat.{u} k)) = 0
    rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero]
  · rw [vec_mk_eq_natCast]
    change ((finrank k (Fin 2 → k) : ℕ) : GrothendieckRing (FGModuleCat.{u} k)) = 2
    rw [Module.finrank_fin_fun, Nat.cast_ofNat]

/-- Value. A class of finite-dimensional vector spaces is the class of a simple object
exactly for the spaces of dimension one. -/
theorem vec_mk_mem_simpleClasses_iff (V : FGModuleCat.{u} k) :
    mk V ∈ simpleClasses (FGModuleCat.{u} k) ↔ finrank k V = 1 := by
  constructor
  · rintro ⟨X, hX, h⟩
    rw [(vec_mk_eq_mk_iff k V X).1 h]
    exact fgModuleCat_finrank_eq_one_of_simple X
  · intro h
    exact ⟨V, fgModuleCat_simple_of_finrank_eq_one h, rfl⟩

/-- Example. The only class of a simple object in the Grothendieck ring of
finite-dimensional vector spaces is `1`, the class of the ground field. -/
theorem vec_simpleClasses : simpleClasses (FGModuleCat.{u} k) = {1} := by
  ext x
  constructor
  · rintro ⟨X, hX, rfl⟩
    rw [Set.mem_singleton_iff, vec_mk_eq_natCast, fgModuleCat_finrank_eq_one_of_simple X,
      Nat.cast_one]
  · rintro rfl
    exact ⟨FGModuleCat.of k k, fgModuleCat_simple_field, mk_unit.symm⟩

/-- Non-example. Neither `0`, the class of the zero space, nor `2`, the class of a plane, is
the class of a simple object. -/
theorem vec_not_mem_simpleClasses :
    (0 : GrothendieckRing (FGModuleCat.{u} k)) ∉ simpleClasses (FGModuleCat.{u} k) ∧
      (2 : GrothendieckRing (FGModuleCat.{u} k)) ∉ simpleClasses (FGModuleCat.{u} k) := by
  rw [vec_simpleClasses, Set.mem_singleton_iff, Set.mem_singleton_iff]
  have h := vec_intCast_injective k
  constructor
  · intro h0
    have : ((0 : ℤ) : GrothendieckRing (FGModuleCat.{u} k)) = ((1 : ℤ) : _) := by
      simpa using h0
    exact absurd (h this) (by decide)
  · intro h2
    have : ((2 : ℤ) : GrothendieckRing (FGModuleCat.{u} k)) = ((1 : ℤ) : _) := by
      simpa using h2
    exact absurd (h this) (by decide)

end Vec

section FGInt

/-- Value. In a category that is not semisimple the relations of the sequences that do not
split count: among finitely generated abelian groups the sequence `0 ⟶ ℤ ⟶ ℤ ⟶ ℤ/2 ⟶ 0`
does not split, and the class of `ℤ/2` is zero. -/
theorem fgInt_mk_zmod_two :
    (mk (FGModuleCat.of ℤ (ZMod 2)) : GrothendieckRing (FGModuleCat.{0} ℤ)) = 0 := by
  let f : FGModuleCat.of ℤ ℤ ⟶ FGModuleCat.of ℤ ℤ := FGModuleCat.ofHom ((2 : ℤ) • LinearMap.id)
  let g : FGModuleCat.of ℤ ℤ ⟶ FGModuleCat.of ℤ (ZMod 2) :=
    FGModuleCat.ofHom (Int.castAddHom (ZMod 2)).toIntLinearMap
  have hS : (ShortComplex.mk f g (by ext; simp [f, g]; decide)).ShortExact := by
    have hmono : Mono f := (forget₂ (FGModuleCat ℤ) (ModuleCat ℤ)).mono_of_mono_map
      ((ModuleCat.mono_iff_injective _).2 fun (a b : ℤ) (h : (2 : ℤ) • a = (2 : ℤ) • b) => by
        simpa using h)
    have hepi : Epi g := (forget₂ (FGModuleCat ℤ) (ModuleCat ℤ)).epi_of_epi_map
      ((ModuleCat.epi_iff_surjective _).2 fun y => ZMod.intCast_surjective (n := 2) y)
    refine ShortComplex.ShortExact.mk' ?_ hmono hepi
    refine (ShortComplex.exact_map_iff_of_faithful _ (forget₂ (FGModuleCat ℤ) (ModuleCat ℤ))).1 ?_
    rw [ShortComplex.moduleCat_exact_iff]
    intro (x : ℤ) (hx : (x : ZMod 2) = 0)
    obtain ⟨y, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x 2).1 hx
    exact ⟨y, show (2 : ℤ) • y = 2 * y from rfl⟩
  exact left_eq_add.1 (mk_shortExact hS)

/-- Value. The only class of a simple object in the Grothendieck ring of finitely generated
abelian groups is `0`: a simple group is cyclic of prime order. The class of the indecomposable
group `ℤ` is `1`, which is not among them. -/
theorem fgInt_simpleClasses :
    simpleClasses (FGModuleCat.{0} ℤ) = {0} ∧
      (mk (FGModuleCat.of ℤ ℤ) : GrothendieckRing (FGModuleCat.{0} ℤ)) ∉
        simpleClasses (FGModuleCat.{0} ℤ) := by
  refine ⟨simpleClasses_fgModuleCat_int, fun h => ?_⟩
  rw [simpleClasses_fgModuleCat_int, Set.mem_singleton_iff] at h
  have h1 := (rankHom_mk ℤ (FGModuleCat.of ℤ ℤ)).symm.trans (congrArg (rankHom ℤ) h)
  rw [map_zero, Nat.cast_eq_zero] at h1
  exact one_ne_zero ((Module.finrank_self ℤ).symm.trans h1)

end FGInt

section VecG

variable (k : Type u) [Field k] {G : Type v} [Group G] [Finite G]
  (ω : groupCohomology.mulCocycles₃ G kˣ)

/-- Example. For a finite group `G` and a 3-cocycle `ω`, the Grothendieck ring of the
category `Vec_G^ω` of `G`-graded vector spaces is the group ring of `G` over `ℤ`: the group
element `g` corresponds to the class of the one-dimensional object of degree `g`, and the
group elements correspond to the classes of the simple objects. The ring is not commutative
when `G` is not. -/
theorem vecG_exists_ringEquiv :
    ∃ e : MonoidAlgebra ℤ G ≃+* GrothendieckRing (VecG k ω),
      (∀ g : G, e (MonoidAlgebra.of ℤ G g) = mk (VecG.single k ω g)) ∧
        e '' Set.range (MonoidAlgebra.of ℤ G) = simpleClasses (VecG k ω) := by
  let φ : G →* GrothendieckRing (VecG k ω) :=
    { toFun := fun g => mk (VecG.single k ω g)
      map_one' := (mk_eq_of_iso (VecG.nonempty_unit_iso_single (k := k) (ω := ω)).some).symm.trans mk_unit
      map_mul' := fun g h => by
        rw [← mk_tensor]
        exact (mk_eq_of_iso (VecG.nonempty_single_tensor_single_iso (k := k) (ω := ω) g h).some).symm }
  let f : MonoidAlgebra ℤ G →+* GrothendieckRing (VecG k ω) :=
    (MonoidAlgebra.lift ℤ (GrothendieckRing (VecG k ω)) G φ : MonoidAlgebra ℤ G →+* _)
  have hf : ∀ g, f (MonoidAlgebra.of ℤ G g) = mk (VecG.single k ω g) := fun g => by
    simp only [f, RingHom.coe_coe, MonoidAlgebra.lift_of]
    rfl
  have hsimple : ∀ x : simpleClasses (VecG k ω), ∃ g : G, mk (VecG.single k ω g) = (x : GrothendieckRing (VecG k ω)) := by
    rintro ⟨_, X, hX, rfl⟩
    obtain ⟨g, hg⟩ := (VecG.simpleClassEquiv k ω).surjective (SimpleClass.mk X)
    rw [VecG.simpleClassEquiv_apply, SimpleClass.mk_eq_mk_iff] at hg
    obtain ⟨e⟩ := hg
    exact ⟨g, mk_eq_of_iso e⟩
  let ε : G ≃ simpleClasses (VecG k ω) :=
    Equiv.ofBijective (fun g => ⟨mk (VecG.single k ω g), VecG.single k ω g, inferInstance, rfl⟩)
      ⟨fun g h hgh => VecG.single_iso_iff.1
          ((multitensor_mk_eq_mk_iff_of_simple k _ _).1 (congrArg Subtype.val hgh)),
        fun x => by
          obtain ⟨g, hg⟩ := hsimple x
          exact ⟨g, Subtype.ext hg⟩⟩
  obtain ⟨b, hb, -⟩ := multitensor_exists_basis_simpleClasses k (C := VecG k ω)
  have hlin : (f : MonoidAlgebra ℤ G →+ GrothendieckRing (VecG k ω)).toIntLinearMap =
      ((MonoidAlgebra.basis G ℤ).equiv b ε).toLinearMap := by
    refine (MonoidAlgebra.basis G ℤ).ext fun g => ?_
    rw [LinearEquiv.coe_coe, Basis.equiv_apply, hb]
    exact hf g
  have hbij : Function.Bijective f := by
    have h : ⇑f = ⇑((MonoidAlgebra.basis G ℤ).equiv b ε) :=
      funext fun x => congrArg (fun l => l x) hlin
    rw [h]
    exact LinearEquiv.bijective _
  refine ⟨RingEquiv.ofBijective f hbij, hf, ?_⟩
  ext x
  constructor
  · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
    exact ⟨VecG.single k ω g, inferInstance, hf g⟩
  · rintro ⟨X, hX, rfl⟩
    obtain ⟨g, hg⟩ := hsimple ⟨mk X, X, hX, rfl⟩
    exact ⟨MonoidAlgebra.of ℤ G g, ⟨g, rfl⟩, (hf g).trans hg⟩

omit [Finite G] in
/-- Value. In the Grothendieck ring of `Vec_G^ω` the product of the classes of the
one-dimensional objects of degrees `g` and `h` is the class of the one of degree `g * h`, in
this order. -/
theorem vecG_mk_single_mul (g h : G) :
    (mk (VecG.single k ω g) : GrothendieckRing (VecG k ω)) * mk (VecG.single k ω h) =
      mk (VecG.single k ω (g * h)) := by
  rw [← mk_tensor]
  exact mk_eq_of_iso (VecG.nonempty_single_tensor_single_iso (k := k) (ω := ω) g h).some

/-- Value. In the Grothendieck ring of `Vec_G^ω` the one-dimensional objects of degrees `g`
and `h` have the same class only for `g = h`; so the classes of those of degrees `g * h` and
`h * g` differ when `g` and `h` do not commute. -/
theorem vecG_mk_single_eq_iff (g h : G) :
    (mk (VecG.single k ω g) : GrothendieckRing (VecG k ω)) = mk (VecG.single k ω h) ↔ g = h :=
  (multitensor_mk_eq_mk_iff_of_simple k _ _).trans VecG.single_iso_iff

end VecG

section Map

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [MonoidalCategory C]
  {D : Type u'} [Category.{v'} D] [HasZeroMorphisms D] [MonoidalCategory D]

/-- Property. Naturally isomorphic functors induce the same homomorphism of Grothendieck
rings. -/
theorem map_eq_of_iso (F G : C ⥤ D) [F.Monoidal] [F.PreservesZeroMorphisms]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] [G.Monoidal]
    [G.PreservesZeroMorphisms] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (α : F ≅ G) : map F = map G :=
  ringHom_ext fun X => by rw [map_mk, map_mk, mk_eq_of_iso (α.app X)]

/-- Property. The homomorphism induced by an equivalence of categories is bijective. -/
theorem map_bijective_of_equivalence (e : C ≌ D) [e.functor.Monoidal] [e.inverse.Monoidal] :
    Function.Bijective (map e.functor) := by
  have h₁ : ∀ x : GrothendieckRing C, map e.inverse (map e.functor x) = x := by
    intro x
    induction x using induction_on with
    | h_mk X =>
      rw [map_mk, map_mk]
      exact mk_eq_of_iso (e.unitIso.app X).symm
    | h_add x y hx hy => rw [map_add, map_add, hx, hy]
    | h_neg x hx => rw [map_neg, map_neg, hx]
  have h₂ : ∀ y : GrothendieckRing D, map e.functor (map e.inverse y) = y := by
    intro y
    induction y using induction_on with
    | h_mk Y =>
      rw [map_mk, map_mk]
      exact mk_eq_of_iso (e.counitIso.app Y)
    | h_add x y hx hy => rw [map_add, map_add, hx, hy]
    | h_neg x hx => rw [map_neg, map_neg, hx]
  exact ⟨Function.LeftInverse.injective h₁, Function.RightInverse.surjective h₂⟩

/-- Example. The functor that forgets the action of a group `G` on a finite-dimensional
representation induces the dimension homomorphism: composed with the identification of the
Grothendieck ring of vector spaces with `ℤ` it sends the class of a representation to its
dimension. The functor is not an equivalence when `G` is not trivial. -/
theorem map_forget_action (k : Type u) [Field k] (G : Type u) [Group G] :
    ∃ e : GrothendieckRing (FGModuleCat.{u} k) ≃+* ℤ,
      ∀ V : Action (FGModuleCat.{u} k) G,
        e (map (Action.forget (FGModuleCat.{u} k) G) (mk V)) = (finrank k V.V : ℤ) := by
  obtain ⟨e, he⟩ := vec_exists_ringEquiv k
  exact ⟨e, fun V => by rw [map_mk, he]; rfl⟩

end Map

end Sanity

end GrothendieckRing

end TensorCat
