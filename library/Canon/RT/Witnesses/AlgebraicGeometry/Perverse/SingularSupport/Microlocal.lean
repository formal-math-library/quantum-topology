import Canon.AlgebraicGeometry.Perverse.SingularSupport.Microlocal
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.MvPolynomial.Ideal

open CategoryTheory MonoidalCategory MvPolynomial

noncomputable section

namespace RT.Witnesses.AlgebraicGeometry.Perverse.SingularSupport.Microlocal

/-- `ℚ[x]`, the functions on `T*[1]Y` for `Y = pt ×_{𝔸¹} pt`. -/
abbrev A : Type := MvPolynomial Unit ℚ

/-- The weight `|x| = 2` of the coordinate of `T*[1]Y`. -/
def wt : Unit → ℤ := fun _ => 2

/-- The cohomological grading of `ℚ[x]`, `A_{2k} = ℚ x^k`. -/
def grading (n : ℤ) : AddSubgroup A :=
  (weightedHomogeneousSubmodule ℚ wt n).toAddSubgroup

theorem mem_grading {n : ℤ} {a : A} : a ∈ grading n ↔ IsWeightedHomogeneous wt a n :=
  mem_weightedHomogeneousSubmodule ℚ wt n a

/-- `ℚ[x]` as a `ℤ`-graded ring (Mathlib's weighted grading, weight `2`). -/
instance gradedRing : GradedRing grading :=
  letI := weightedGradedAlgebra ℚ wt
  { one_mem := (inferInstance : SetLike.GradedMonoid (weightedHomogeneousSubmodule ℚ wt)).one_mem
    mul_mem := fun _ _ _ _ ha hb =>
      (inferInstance : SetLike.GradedMonoid (weightedHomogeneousSubmodule ℚ wt)).mul_mem ha hb
    decompose' := (weightedDecomposition ℚ wt).decompose'
    left_inv := (weightedDecomposition ℚ wt).left_inv
    right_inv := (weightedDecomposition ℚ wt).right_inv }

theorem mem_grading_of_eq {i j : ℤ} (h : i = j) {a : A} (ha : a ∈ grading i) : a ∈ grading j :=
  h ▸ ha

theorem one_mem_grading {i : ℤ} (h : i = 0) : (1 : A) ∈ grading i :=
  mem_grading_of_eq h.symm SetLike.GradedOne.one_mem

theorem mul_mem_grading {i j k : ℤ} (h : i + j = k) {a b : A} (ha : a ∈ grading i)
    (hb : b ∈ grading j) : a * b ∈ grading k :=
  mem_grading_of_eq h (SetLike.GradedMul.mul_mem ha hb)

/-- The coordinate `x` is homogeneous of degree `2`. -/
theorem X_mem_grading : (X () : A) ∈ grading 2 :=
  mem_grading.2 (isWeightedHomogeneous_X ℚ wt ())

/-- The object `A[n]` of `H(Y)`, a shifted free graded `A`-module of rank one. -/
structure Obj where
  /-- The shift `n` of `A[n]`. -/
  deg : ℤ

/-- `Hom(A[m], A[n]) = A_{n-m}`, composition the product. -/
instance category : Category Obj where
  Hom m n := grading (n.deg - m.deg)
  id _ := ⟨1, one_mem_grading (sub_self _)⟩
  comp f g := ⟨f.1 * g.1, mul_mem_grading (by abel) f.2 g.2⟩
  id_comp _ := Subtype.ext (one_mul _)
  comp_id _ := Subtype.ext (mul_one _)
  assoc _ _ _ := Subtype.ext (mul_assoc _ _ _)

/-- The homogeneous element underlying a morphism. -/
def val {m n : Obj} (f : m ⟶ n) : A := Subtype.val (p := (· ∈ grading (n.deg - m.deg))) f

/-- A morphism from a homogeneous element. -/
def mkHom {m n : Obj} (a : A) (ha : a ∈ grading (n.deg - m.deg)) : m ⟶ n := ⟨a, ha⟩

theorem hom_ext {m n : Obj} {f g : m ⟶ n} (h : val f = val g) : f = g :=
  Subtype.ext h

@[simp] theorem val_mkHom {m n : Obj} (a : A) (ha) : val (mkHom (m := m) (n := n) a ha) = a := rfl
@[simp] theorem val_id (m : Obj) : val (𝟙 m) = 1 := rfl
@[simp] theorem val_comp {m n p : Obj} (f : m ⟶ n) (g : n ⟶ p) : val (f ≫ g) = val f * val g :=
  rfl

@[simp] theorem val_eqToHom {m n : Obj} (h : m = n) : val (eqToHom h) = 1 := by
  subst h; rfl

/-- The structural isomorphism `A[m] ≅ A[n]` for `m = n` (multiplication by `1`). -/
def isoOfDeg {m n : Obj} (h : m.deg = n.deg) : m ≅ n where
  hom := mkHom 1 (one_mem_grading (by omega))
  inv := mkHom 1 (one_mem_grading (by omega))
  hom_inv_id := hom_ext (by simp)
  inv_hom_id := hom_ext (by simp)

@[simp] theorem val_isoOfDeg_hom {m n : Obj} (h : m.deg = n.deg) : val (isoOfDeg h).hom = 1 := rfl
@[simp] theorem val_isoOfDeg_inv {m n : Obj} (h : m.deg = n.deg) : val (isoOfDeg h).inv = 1 := rfl

/-- `Hom(A[m], A[n])` is the additive group `A_{n-m}`. -/
instance preadditive : Preadditive Obj where
  homGroup m n := inferInstanceAs (AddCommGroup (grading (n.deg - m.deg)))
  add_comp _ _ _ _ _ _ := Subtype.ext (add_mul _ _ _)
  comp_add _ _ _ _ _ _ := Subtype.ext (mul_add _ _ _)

@[simp] theorem val_add {m n : Obj} (f g : m ⟶ n) : val (f + g) = val f + val g := rfl
@[simp] theorem val_zero (m n : Obj) : val (0 : m ⟶ n) = 0 := rfl

/-- `A[m] ⊗_A A[n] = A[m + n]`, and `a ⊗ b = ab` on homogeneous elements. -/
instance monoidal : MonoidalCategory Obj where
  tensorObj m n := ⟨m.deg + n.deg⟩
  whiskerLeft m _ _ f := mkHom (val f) (mem_grading_of_eq (by simp) f.2)
  whiskerRight f n := mkHom (val f) (mem_grading_of_eq (by simp) f.2)
  tensorHom f g := mkHom (val f * val g) (mul_mem_grading (by simp; abel) f.2 g.2)
  tensorUnit := ⟨0⟩
  associator _ _ _ := isoOfDeg (add_assoc _ _ _)
  leftUnitor _ := isoOfDeg (zero_add _)
  rightUnitor _ := isoOfDeg (add_zero _)
  tensorHom_def _ _ := hom_ext (by simp)
  id_tensorHom_id _ _ := hom_ext (by simp)
  tensorHom_comp_tensorHom _ _ _ _ := hom_ext (by simp; ring)
  whiskerLeft_id _ _ := hom_ext (by simp)
  id_whiskerRight _ _ := hom_ext (by simp)
  associator_naturality _ _ _ := hom_ext (by simp; ring)
  leftUnitor_naturality _ := hom_ext (by simp)
  rightUnitor_naturality _ := hom_ext (by simp)
  pentagon _ _ _ _ := hom_ext (by simp)
  triangle _ _ := hom_ext (by simp)

@[simp] theorem val_whiskerLeft (m : Obj) {n n' : Obj} (f : n ⟶ n') : val (m ◁ f) = val f := rfl
@[simp] theorem val_whiskerRight {m m' : Obj} (f : m ⟶ m') (n : Obj) : val (f ▷ n) = val f := rfl

/-- `⊗_A` is additive in each variable. -/
instance monoidalPreadditive : MonoidalPreadditive Obj where
  whiskerLeft_zero := by intros; exact hom_ext rfl
  zero_whiskerRight := by intros; exact hom_ext rfl
  whiskerLeft_add := by intros; exact hom_ext rfl
  add_whiskerRight := by intros; exact hom_ext rfl

/-- The shift `A[m] ↦ A[m + k]`, the identity on homogeneous elements. -/
def shiftF (k : ℤ) : Obj ⥤ Obj where
  obj m := ⟨m.deg + k⟩
  map f := mkHom (val f) (mem_grading_of_eq (by simp) f.2)

@[simp] theorem val_shiftF_map (k : ℤ) {m n : Obj} (f : m ⟶ n) : val ((shiftF k).map f) = val f :=
  rfl

instance shiftF_additive (k : ℤ) : (shiftF k).Additive :=
  ⟨hom_ext rfl⟩

/-- The shift functors of `H(Y)`, with structural isomorphisms multiplication by `1`. -/
def shiftCore : ShiftMkCore Obj ℤ where
  F := shiftF
  zero := NatIso.ofComponents
    (fun m => isoOfDeg (m := (shiftF 0).obj m) (n := (𝟭 Obj).obj m) (add_zero m.deg))
    fun _ => hom_ext (by simp [mul_comm]; exact Or.inl rfl)
  add a b := NatIso.ofComponents
    (fun m => isoOfDeg (m := (shiftF (a + b)).obj m) (n := (shiftF a ⋙ shiftF b).obj m)
      (add_assoc m.deg a b).symm)
    fun _ => hom_ext (by simp [mul_comm]; exact Or.inl rfl)
  assoc_hom_app _ _ _ _ := hom_ext (by simp; rfl)
  zero_add_hom_app _ _ := hom_ext (by simp; rfl)
  add_zero_hom_app _ _ := hom_ext (by simp; rfl)

/-- The shift `[1]` of `H(Y)`. -/
instance hasShift : HasShift Obj ℤ := hasShiftMk Obj ℤ shiftCore

instance shiftFunctor_additive (k : ℤ) : (shiftFunctor Obj k).Additive :=
  inferInstanceAs (shiftF k).Additive

/-- The shift functor of `H(Y)` on homogeneous elements. -/
@[simp] theorem val_shiftFunctor_map (k : ℤ) {m n : Obj} (f : m ⟶ n) :
    val ((shiftFunctor Obj k).map f) = val f := rfl

@[simp] theorem val_shiftFunctorZero_inv_app (m : Obj) :
    val ((shiftFunctorZero Obj ℤ).inv.app m) = 1 := rfl

@[simp] theorem val_shiftFunctorAdd_inv_app (a b : ℤ) (m : Obj) :
    val ((shiftFunctorAdd Obj a b).inv.app m) = 1 := rfl

/-- `a ∈ A_n` as the map `𝟙 = A[0] ⟶ 𝟙[n] = A[n]`. -/
def act (n : ℤ) : grading n →+ ShiftedHom (𝟙_ Obj) (𝟙_ Obj) n where
  toFun a := mkHom (m := 𝟙_ Obj) (n := (𝟙_ Obj)⟦n⟧) a.1 (mem_grading_of_eq (by
    change n = 0 + n - 0; simp) a.2)
  map_zero' := hom_ext rfl
  map_add' _ _ := hom_ext rfl

/-- The zero-section ideal `(x)` is spanned by the homogeneous elements of positive
degree (every monomial of positive weight is divisible by `x`). -/
theorem span_X_eq_span_pos :
    (Ideal.span {X ()} : Ideal A) = Ideal.span {a | ∃ n > (0 : ℤ), a ∈ grading n} := by
  apply le_antisymm
  · exact Ideal.span_mono (Set.singleton_subset_iff.2 ⟨2, by norm_num, X_mem_grading⟩)
  · refine Ideal.span_le.2 ?_
    rintro a ⟨n, hn, ha⟩
    have hX : (Ideal.span {X ()} : Ideal A) = Ideal.span (X '' Set.univ) := by
      rw [Set.image_univ, Set.range_unique]
    rw [SetLike.mem_coe, hX, MvPolynomial.mem_ideal_span_X_image]
    intro m hm
    refine ⟨(), Set.mem_univ _, fun h0 => ?_⟩
    have hw := (mem_grading.1 ha) (mem_support_iff.1 hm)
    have hm0 : m = 0 := Finsupp.ext fun u => by cases u; exact h0
    rw [hm0, map_zero] at hw
    omega

/-- The microlocal data of the quasi-smooth, non-smooth `Y = pt ×_{𝔸¹} pt`: `A = 𝒪(T*[1]Y) = ℚ[x]`
with `|x| = 2`, the homogeneous zero-section ideal `(x)`, `H(Y)` the graded free `A`-modules
`A[n]` under `⊗_A` with shift `A[n][1] = A[n + 1]`, and `a ∈ A_n` acting centrally through
`Hom(𝟙, 𝟙[n]) = A_n` by multiplication.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Remark 18.1.7. -/
def derivedZeroFiber : _root_.AlgebraicGeometry.QuasiSmoothMicrolocalData.{0, 0, 0} where
  H := Obj
  A := A
  grading := grading
  zeroSectionIdeal :=
    { toSubmodule := Ideal.span {X ()}
      is_homogeneous' := Ideal.homogeneous_span _ _ fun _ hx => by
        rw [Set.mem_singleton_iff.1 hx]; exact ⟨2, X_mem_grading⟩ }
  zeroSectionIdeal_eq := span_X_eq_span_pos
  act := act
  act_one := by
    apply hom_ext
    simp [act, ShiftedHom.mk₀, shiftFunctorZero']
  act_mul a b := by
    apply hom_ext
    simp [act, ShiftedHom.comp, shiftFunctorAdd']

/-- Nondegeneracy: the coordinate `x ∈ A_2` acts by a nonzero map `𝟙 ⟶ 𝟙[2]` of `H(Y)`. -/
theorem derivedZeroFiber_act_X_ne_zero : derivedZeroFiber.act 2 ⟨X (), X_mem_grading⟩ ≠ 0 :=
  fun h => X_ne_zero () (congrArg val h)

/-- Nondegeneracy: the zero-section ideal `(x)` is proper and nonzero. -/
theorem derivedZeroFiber_zeroSectionIdeal :
    derivedZeroFiber.zeroSectionIdeal.toIdeal ≠ ⊤ ∧
      derivedZeroFiber.zeroSectionIdeal.toIdeal ≠ ⊥ := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 : (1 : A) ∈ Ideal.span {(X () : A)} := by
      change (1 : A) ∈ derivedZeroFiber.zeroSectionIdeal.toIdeal
      rw [h]; trivial
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 h1
    have h0 := congrArg (eval fun _ => (0 : ℚ)) hc
    simp at h0
  · have h1 : (X () : A) ∈ Ideal.span {(X () : A)} := Ideal.subset_span rfl
    change Ideal.span {(X () : A)} = ⊥ at h
    rw [h, Ideal.mem_bot] at h1
    exact X_ne_zero () h1

end RT.Witnesses.AlgebraicGeometry.Perverse.SingularSupport.Microlocal
