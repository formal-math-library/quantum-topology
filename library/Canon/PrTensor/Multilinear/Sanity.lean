/-
Tests for functors of several variables that are cocontinuous and linear in each variable.
-/
import Canon.PrTensor.Multilinear
import Canon.PrTensor.DeligneKelly
import Canon.Lemmas.PrOperad.Multilinear
import Canon.Lemmas.PrTensor.CompactProjective
import Canon.Lemmas.PrTensor.LinearFunctorExamples
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
import Mathlib.CategoryTheory.Linear.Yoneda
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# Functors of several variables, cocontinuous and linear in each: tests

* The functor `single x i` has `y` in the `i`-th coordinate and `x j` elsewhere.
* With no variable every functor qualifies; with one variable the notion is that of a
  cocontinuous linear functor, and with two variables that of a cocontinuous bilinear functor.
* Such a functor is additive and homogeneous on morphisms in each coordinate, the other
  coordinates of the morphism being arbitrary, and kills a morphism with a zero coordinate.
* The tensor product of modules over a commutative ring is cocontinuous and linear in each of
  its two variables.
* A projection of a product of two categories of modules and a constant functor at a nonzero
  object are not additive in each variable; the functor `Hom(V, -)` for a vector space `V` of
  infinite dimension is additive and linear but not cocontinuous; complex conjugation of the
  scalars is additive and cocontinuous but not linear.
-/

namespace PrTensor

namespace MultilinearSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

/-! ### The functor that lets one coordinate vary -/

section Single

variable {I : Type} [DecidableEq I] {C : I → Type u} [∀ i, Category.{v} (C i)]

/-- The family `single x i` at `y` has `y` in the `i`-th coordinate. -/
theorem single_obj_apply_self (x : ∀ j, C j) (i : I) (y : C i) : (single x i).obj y i = y :=
  single_obj_self x i y

/-- The family `single x i` at `y` has `x j` in every coordinate `j` other than `i`. -/
theorem single_obj_apply_of_ne (x : ∀ j, C j) {i j : I} (h : i ≠ j) (y : C i) :
    (single x i).obj y j = x j :=
  single_obj_of_ne x h y

/-- The `i`-th coordinate of `single x i` is the identity functor: it lets this coordinate
vary. -/
theorem single_comp_eval (x : ∀ j, C j) (i : I) : single x i ⋙ Pi.eval C i = 𝟭 (C i) :=
  single_comp_eval_self x i

/-- The other coordinates of `single x i` are constant functors. -/
theorem single_comp_eval_ne (x : ∀ j, C j) {i j : I} (h : i ≠ j) :
    single x i ⋙ Pi.eval C j = (Functor.const (C i)).obj (x j) :=
  single_comp_eval_of_ne x h

end Single

/-! ### No variable, one variable -/

section Arity

variable (k : Type w) [Semiring k]

/-- With no variable, every functor is cocontinuous and linear in each variable: such a functor
is an object of the target. -/
theorem isCocontinuousMultilinear_of_isEmpty {I : Type} [DecidableEq I] [IsEmpty I]
    {C : I → Type u} [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
    {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D] (F : (∀ i, C i) ⥤ D) :
    IsCocontinuousMultilinear k F :=
  fun i => isEmptyElim i

variable {C D : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [Category.{v} D]
  [Preadditive D] [Linear k D]

/-- With one variable, the notion is that of a functor that is additive, linear and
cocontinuous. -/
theorem isCocontinuousMultilinear_eval_comp_iff (G : C ⥤ D) :
    IsCocontinuousMultilinear k (Pi.eval (fun _ : Fin 1 => C) 0 ⋙ G) ↔
      G.Additive ∧ G.Linear k ∧ PreservesColimitsOfSize.{v, v} G := by
  have key : ∀ x : Fin 1 → C, single x (0 : Fin 1) ⋙ Pi.eval (fun _ : Fin 1 => C) 0 ⋙ G = G :=
    fun x => by
      rw [← Functor.assoc, single_comp_eval_self]
      rfl
  constructor
  · intro h
    rcases isEmpty_or_nonempty C with hC | ⟨⟨c⟩⟩
    · exact ⟨⟨fun {X} => (IsEmpty.false X).elim⟩, ⟨fun {X} => (IsEmpty.false X).elim⟩,
        ⟨fun {J} _ => ⟨fun {K} => ⟨fun {c} _ => (IsEmpty.false c.pt).elim⟩⟩⟩⟩
    · have h' := h 0 (fun _ => c)
      rwa [key] at h'
  · intro h i x
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [key]
    exact h

/-- Following a functor that is cocontinuous and linear in each variable by a functor that is
additive, linear and cocontinuous gives a functor that is cocontinuous and linear in each
variable. -/
theorem isCocontinuousMultilinear_comp {I : Type} [DecidableEq I] {B : I → Type u}
    [∀ i, Category.{v} (B i)] [∀ i, Preadditive (B i)] [∀ i, Linear k (B i)]
    (F : (∀ i, B i) ⥤ C) (G : C ⥤ D) (hF : IsCocontinuousMultilinear k F)
    (hG : G.Additive ∧ G.Linear k ∧ PreservesColimitsOfSize.{v, v} G) :
    IsCocontinuousMultilinear k (F ⋙ G) := by
  intro i x
  obtain ⟨h₁, h₂, h₃⟩ := hF i x
  obtain ⟨h₄, h₅, h₆⟩ := hG
  rw [← Functor.assoc]
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- A constant functor at an object `V` that is not a zero object is not cocontinuous and
linear in each variable, as soon as there is a variable: it is not additive. -/
theorem not_isCocontinuousMultilinear_const {I : Type} [DecidableEq I] [Nonempty I]
    {B : I → Type u} [∀ i, Category.{v} (B i)] [∀ i, Preadditive (B i)] [∀ i, Linear k (B i)]
    [∀ i, Nonempty (B i)] (V : D) (hV : 𝟙 V ≠ 0) :
    ¬ IsCocontinuousMultilinear k ((Functor.const (∀ i, B i)).obj V) := by
  intro h
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  let x : ∀ j, B j := fun j => Classical.choice inferInstance
  have h₁ := (h i x).1
  exact hV ((single x i ⋙ (Functor.const (∀ i, B i)).obj V).map_zero (x i) (x i))

end Arity

/-! ### Linearity on morphisms in each coordinate -/

section Morphisms

variable {k : Type w} [Semiring k] {I : Type} [DecidableEq I] {C : I → Type u}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)] {D : Type u}
  [Category.{v} D] [Preadditive D] [Linear k D] {F : (∀ i, C i) ⥤ D}

/-- A functor that is cocontinuous and linear in each variable is additive on morphisms in
each coordinate: a morphism of families whose `i`-th coordinate is a sum `g + h` goes to the
sum of the images of the two morphisms with `i`-th coordinate `g` and `h` and the same other
coordinates, whatever these are. -/
theorem map_update_add (hF : IsCocontinuousMultilinear k F) {x y : ∀ j, C j} (f : x ⟶ y)
    (i : I) (g h : x i ⟶ y i) :
    F.map (Function.update f i (g + h)) =
      F.map (Function.update f i g) + F.map (Function.update f i h) :=
  hF.map_update_add f i g h

/-- A functor that is cocontinuous and linear in each variable is homogeneous on morphisms in
each coordinate: multiplying the `i`-th coordinate of a morphism of families by a scalar
multiplies its image by this scalar. -/
theorem map_update_smul (hF : IsCocontinuousMultilinear k F) {x y : ∀ j, C j} (f : x ⟶ y)
    (i : I) (r : k) (g : x i ⟶ y i) :
    F.map (Function.update f i (r • g)) = r • F.map (Function.update f i g) :=
  hF.map_update_smul f i r g

/-- A functor that is cocontinuous and linear in each variable sends a morphism of families
with a zero coordinate to zero. -/
theorem map_eq_zero_of_apply_eq_zero (hF : IsCocontinuousMultilinear k F) {x y : ∀ j, C j}
    (f : x ⟶ y) (i : I) (h : f i = 0) : F.map f = 0 := by
  have h₁ := hF.map_update_add f i 0 0
  rw [add_zero, ← h, Function.update_eq_self] at h₁
  exact left_eq_add.mp h₁

end Morphisms

/-! ### Two variables -/

section TwoVariables

variable (k : Type w) [Semiring k] {C D : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [Category.{v} D] [Preadditive D] [Linear k D]

/-- The functor of two variables `(x₀, x₁) ↦ T x₀ x₁` of the same category, as a functor on
the product of two copies of this category. -/
def twoVar (T : C ⥤ C ⥤ D) : (Fin 2 → C) ⥤ D :=
  Functor.prod' (Pi.eval (fun _ : Fin 2 => C) 0) (Pi.eval (fun _ : Fin 2 => C) 1) ⋙
    Functor.uncurry.obj T

/-- Letting the first variable of `(x₀, x₁) ↦ T x₀ x₁` vary gives `T(-, x₁)`. -/
def singleZeroCompTwoVarIso (T : C ⥤ C ⥤ D) (x : Fin 2 → C) :
    T.flip.obj (x 1) ≅ single x (0 : Fin 2) ⋙ twoVar T :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun f => bifunctor_map_fst T f (x 1)

/-- Letting the second variable of `(x₀, x₁) ↦ T x₀ x₁` vary gives `T(x₀, -)`. -/
def singleOneCompTwoVarIso (T : C ⥤ C ⥤ D) (x : Fin 2 → C) :
    T.obj (x 0) ≅ single x (1 : Fin 2) ⋙ twoVar T :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun f => bifunctor_map_snd T (x 0) f

/-- With two variables, the notion is that of a functor of two variables that is additive,
linear and cocontinuous in the second variable for every object in the first, and in the
first variable for every object in the second. -/
theorem isCocontinuousMultilinear_twoVar_iff (T : C ⥤ C ⥤ D) :
    IsCocontinuousMultilinear k (twoVar T) ↔
      (∀ a, (T.obj a).Additive ∧ (T.obj a).Linear k ∧
        PreservesColimitsOfSize.{v, v} (T.obj a)) ∧
      ∀ b, (T.flip.obj b).Additive ∧ (T.flip.obj b).Linear k ∧
        PreservesColimitsOfSize.{v, v} (T.flip.obj b) := by
  constructor
  · intro h
    refine ⟨fun a => ?_, fun b => ?_⟩
    · obtain ⟨h₁, h₂, h₃⟩ := h 1 fun _ => a
      have e := (singleOneCompTwoVarIso T fun _ => a).symm
      exact ⟨Functor.additive_of_iso e, Functor.linear_of_iso k e, preservesColimits_of_natIso e⟩
    · obtain ⟨h₁, h₂, h₃⟩ := h 0 fun _ => b
      have e := (singleZeroCompTwoVarIso T fun _ => b).symm
      exact ⟨Functor.additive_of_iso e, Functor.linear_of_iso k e, preservesColimits_of_natIso e⟩
  · rintro ⟨h₁, h₂⟩
    refine isCocontinuousMultilinear_of_forall_iso k _ fun i x => ?_
    fin_cases i
    · obtain ⟨h, h', h''⟩ := h₂ (x 1)
      exact ⟨T.flip.obj (x 1), h, h', h'', ⟨singleZeroCompTwoVarIso T x⟩⟩
    · obtain ⟨h, h', h''⟩ := h₁ (x 0)
      exact ⟨T.obj (x 0), h, h', h'', ⟨singleOneCompTwoVarIso T x⟩⟩

/-- The notion is symmetric in the two variables. -/
theorem isCocontinuousMultilinear_twoVar_flip_iff (T : C ⥤ C ⥤ D) :
    IsCocontinuousMultilinear k (twoVar T.flip) ↔ IsCocontinuousMultilinear k (twoVar T) := by
  rw [isCocontinuousMultilinear_twoVar_iff, isCocontinuousMultilinear_twoVar_iff]
  exact and_comm

end TwoVariables

/-! ### Agreement with cocontinuous linear and bilinear functors over a field -/

section Field

variable (k : Type u) [Field k] {M P : Type (u + 1)} [Category.{u} M] [Preadditive M]
  [Linear k M] [Category.{u} P] [Preadditive P] [Linear k P]

/-- A functor of one variable is cocontinuous and linear in its variable if and only if it is
a cocontinuous linear functor. -/
theorem isCocontinuousMultilinear_eval_comp_iff_isCocontinuousLinear (G : M ⥤ P) :
    IsCocontinuousMultilinear k (Pi.eval (fun _ : Fin 1 => M) 0 ⋙ G) ↔
      IsCocontinuousLinear k G :=
  isCocontinuousMultilinear_eval_comp_iff k G

/-- A functor of two variables is cocontinuous and linear in each variable if and only if it
is a cocontinuous bilinear functor. -/
theorem isCocontinuousMultilinear_twoVar_iff_isCocontinuousBilinear (T : M ⥤ M ⥤ P) :
    IsCocontinuousMultilinear k (twoVar T) ↔ IsCocontinuousBilinear k T :=
  isCocontinuousMultilinear_twoVar_iff k T

/-- The functor of two variables that exhibits a category as a Deligne–Kelly product of a
category with itself is cocontinuous and linear in each variable. -/
theorem isCocontinuousMultilinear_twoVar_of_isDeligneKellyProduct (T : M ⥤ M ⥤ P)
    (hT : IsDeligneKellyProduct k T) : IsCocontinuousMultilinear k (twoVar T) :=
  (isCocontinuousMultilinear_twoVar_iff k T).mpr hT.isCocontinuousBilinear

end Field

/-! ### Modules -/

section Modules

variable (k : Type w) [CommRing k]

/-- The tensor product of modules over a commutative ring, `(V, W) ↦ V ⊗ W`, is cocontinuous
and linear in each of its two variables. -/
theorem isCocontinuousMultilinear_tensor_moduleCat :
    IsCocontinuousMultilinear k (twoVar (curriedTensor (ModuleCat.{w} k))) := by
  rw [isCocontinuousMultilinear_twoVar_iff]
  refine ⟨fun a => ?_, fun b => ?_⟩
  · exact ⟨(inferInstance : (tensorLeft a).Additive), (inferInstance : (tensorLeft a).Linear k),
      (ihom.adjunction a).leftAdjoint_preservesColimits⟩
  · have := (ihom.adjunction b).leftAdjoint_preservesColimits
    exact ⟨(inferInstance : (tensorRight b).Additive),
      (inferInstance : (tensorRight b).Linear k),
      preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight b)⟩

/-- The projection `(V, W) ↦ V` of the product of two copies of the category of modules over
a nonzero ring is not cocontinuous and linear in each variable: for `V` the ring itself it is
constant in `W`, hence not additive in `W`. -/
theorem not_isCocontinuousMultilinear_eval_moduleCat [Nontrivial k] :
    ¬ IsCocontinuousMultilinear k (Pi.eval (fun _ : Fin 2 => ModuleCat.{w} k) 0) := by
  intro h
  let x : Fin 2 → ModuleCat.{w} k := fun _ => ModuleCat.of k k
  have h₁ := (h 1 x).1
  rw [single_comp_eval_of_ne x (by decide : (1 : Fin 2) ≠ 0)] at h₁
  have h₂ : 𝟙 (ModuleCat.of k k) = 0 :=
    ((Functor.const (ModuleCat.{w} k)).obj (ModuleCat.of k k)).map_zero (ModuleCat.of k k)
      (ModuleCat.of k k)
  exact one_ne_zero (congrArg (fun f => f.hom (1 : k)) h₂)

end Modules

section Vect

variable (k : Type u) [Field k]

/-- On vector spaces the functor `Hom(V, -)` is additive and linear, for every `V`. -/
theorem additive_linear_linearCoyoneda (V : ModuleCat.{u} k) :
    ((linearCoyoneda k (ModuleCat.{u} k)).obj (Opposite.op V)).Additive ∧
      ((linearCoyoneda k (ModuleCat.{u} k)).obj (Opposite.op V)).Linear k :=
  ⟨inferInstance, PrTensorLemmas.linear_linearCoyoneda_obj k _⟩

/-- For the space `V` of finitely supported sequences, the functor `Hom(V, -)` of one variable,
although additive and linear, is not cocontinuous and linear in its variable: it does not
preserve infinite direct sums. -/
theorem not_isCocontinuousMultilinear_linearCoyoneda_finsupp :
    ¬ IsCocontinuousMultilinear k (Pi.eval (fun _ : Fin 1 => ModuleCat.{u} k) 0 ⋙
      (linearCoyoneda k (ModuleCat.{u} k)).obj (Opposite.op (ModuleCat.of k (ℕ →₀ k)))) :=
  fun h => PrTensorLemmas.not_finite_finsupp_nat k
    (PrTensorLemmas.finite_of_preservesColimits_linearCoyoneda k _
      ((isCocontinuousMultilinear_eval_comp_iff k _).1 h).2.2)

/-- Complex conjugation of the scalars, `V ↦ V̄`, is additive and cocontinuous. -/
theorem additive_preservesColimits_restrictScalars_conj :
    (ModuleCat.restrictScalars.{0} (starRingEnd ℂ)).Additive ∧
      PreservesColimitsOfSize.{0, 0} (ModuleCat.restrictScalars.{0} (starRingEnd ℂ)) :=
  ⟨inferInstance,
    (ModuleCat.restrictCoextendScalarsAdj.{0} (starRingEnd ℂ)).leftAdjoint_preservesColimits⟩

/-- Complex conjugation of the scalars, as a functor of one variable, is not cocontinuous and
linear in its variable: it is conjugate-linear, sending multiplication by `i` on `ℂ` to
multiplication by `-i`. -/
theorem not_isCocontinuousMultilinear_restrictScalars_conj :
    ¬ IsCocontinuousMultilinear ℂ (Pi.eval (fun _ : Fin 1 => ModuleCat.{0} ℂ) 0 ⋙
      ModuleCat.restrictScalars.{0} (starRingEnd ℂ)) := by
  intro h
  obtain ⟨-, h', -⟩ := (isCocontinuousMultilinear_eval_comp_iff ℂ _).1 h
  have h1 := h'.map_smul (𝟙 (ModuleCat.of ℂ ℂ)) Complex.I
  have h2 : Complex.I * (1 : ℂ) = (starRingEnd ℂ) Complex.I * (1 : ℂ) :=
    congrArg (fun f => f.hom (1 : ℂ)) h1
  have h3 := congrArg Complex.im h2
  norm_num at h3

end Vect

end MultilinearSanity

end PrTensor
