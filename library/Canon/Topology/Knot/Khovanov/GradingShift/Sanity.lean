/-
Tests for the grading shifts of graded modules over the ring `ℤ[c]`.
-/
import Canon.Topology.Knot.Khovanov.GradingShift
import Canon.Topology.Knot.Khovanov.GradedRing.Sanity
import Canon.Lemmas.GradedModule.Examples

/-!
# Tests for `Khovanov.gradingShift`

* The formula of the source: the component of degree `i` of `N{n}` is the component of degree
  `i + n` of `N` (`gradingShift_functor_obj_deg`), so an element of degree `d` of `N` has degree
  `d - n` in `N{n}` (`mem_gradingShift_deg_sub`); the module and its maps do not change
  (`gradingShift_functor_obj_carrier`, `gradingShift_functor_map_val_apply`); the inverse is
  `{-n}` (`gradingShift_inverse_obj_deg`).
* `{n}` is an automorphism: `{n}` and `{-n}` are inverse to each other on the nose
  (`gradingShift_neg_obj_gradingShift_obj`, `gradingShift_obj_gradingShift_neg_obj`), so `{n}` is
  a bijection on objects (`gradingShift_functor_obj_bijective`) and on morphisms
  (`gradingShift_functor_map_bijective`); `{0}` is the identity and `{m}` followed by `{n}` is
  `{m + n}` (`gradingShift_zero_obj`, `gradingShift_obj_gradingShift_obj`,
  `nonempty_gradingShift_comp_iso`).
* The ring `R = ℤ[c]` as a module over itself: the component of degree `i` of `R{n}` is the
  component of degree `i + n` of `R` (`mem_gradingShift_regular_deg_iff`); in `R{2}` the element
  `1` has degree `-2` and not `2`, and `c` has degree `0`; multiplication by `c` is a morphism
  `R ⟶ R{-2}`, it is not a morphism `R ⟶ R`, and there is no nonzero morphism `R ⟶ R{2}`;
  `R{n}` is isomorphic to `R` only for `n = 0` (`nonempty_gradingShift_regular_iso_iff`).
* In every graded module, `c` raises degrees by `2` (`c_smul_mem_deg`), also after a shift.
* The shift agrees with `Khovanov.GradedModule.shift` (`gradingShift_ofGradedModule`).
-/

namespace Khovanov.GradingShiftSanity

open CategoryTheory GradedModuleCatB

/-! ### The formula -/

/-- The component of degree `i` of `N{n}` is the component of degree `i + n` of `N`. -/
theorem gradingShift_functor_obj_deg (N : GradedModuleCat) (n i : ℤ) :
    ((gradingShift n).functor.obj N).deg i = N.deg (i + n) :=
  congrArg N.deg (sub_neg_eq_add i n)

/-- `{n}` lowers degrees by `n`: an element of degree `d` of `N` has degree `d - n` in `N{n}`. -/
theorem mem_gradingShift_deg_sub (N : GradedModuleCat) (n d : ℤ) {x : N} (hx : x ∈ N.deg d) :
    x ∈ ((gradingShift n).functor.obj N).deg (d - n) := by
  rw [gradingShift_functor_obj_deg, sub_add_cancel]
  exact hx

/-- The module `N{n}` is the module `N`: only the grading changes. -/
theorem gradingShift_functor_obj_carrier (N : GradedModuleCat) (n : ℤ) :
    ((gradingShift n).functor.obj N).carrier = N.carrier :=
  rfl

/-- `{n}` sends a morphism to the same linear map. -/
theorem gradingShift_functor_map_val_apply {M N : GradedModuleCat} (f : M ⟶ N) (n : ℤ) (x : M) :
    ((gradingShift n).functor.map f).1 x = f.1 x :=
  rfl

/-- The inverse of `{n}` raises degrees by `n`. -/
theorem gradingShift_inverse_obj_deg (N : GradedModuleCat) (n i : ℤ) :
    ((gradingShift n).inverse.obj N).deg i = N.deg (i - n) :=
  rfl

/-! ### `{n}` is an automorphism -/

/-- Shifting the grading of a graded module twice is shifting it once by the sum. -/
theorem shift_shift_eq {A : Type} [Ring A] {𝒜 : ℤ → Submodule ℤ A} [GradedRing 𝒜]
    (M : GradedModuleCatB 𝒜) (a b c : ℤ) (h : a + b = c) : (M.shift a).shift b = M.shift c := by
  subst h
  unfold GradedModuleCatB.shift
  congr 1
  funext n
  exact congrArg M.deg (by ring)

/-- Shifting the grading of a graded module by `0` does not change it. -/
theorem shift_zero_eq {A : Type} [Ring A] {𝒜 : ℤ → Submodule ℤ A} [GradedRing 𝒜]
    (M : GradedModuleCatB 𝒜) : M.shift 0 = M := by
  obtain ⟨c, d, hI, hS⟩ := M
  unfold GradedModuleCatB.shift
  congr 1
  funext n
  exact congrArg d (sub_zero n)

/-- `{-n}` undoes `{n}`. -/
theorem gradingShift_neg_obj_gradingShift_obj (N : GradedModuleCat) (n : ℤ) :
    (gradingShift (-n)).functor.obj ((gradingShift n).functor.obj N) = N :=
  (shift_shift_eq N (-n) (- -n) 0 (by ring)).trans (shift_zero_eq N)

/-- `{n}` undoes `{-n}`. -/
theorem gradingShift_obj_gradingShift_neg_obj (N : GradedModuleCat) (n : ℤ) :
    (gradingShift n).functor.obj ((gradingShift (-n)).functor.obj N) = N :=
  (shift_shift_eq N (- -n) (-n) 0 (by ring)).trans (shift_zero_eq N)

/-- `{n}` is a bijection on the graded modules. -/
theorem gradingShift_functor_obj_bijective (n : ℤ) :
    Function.Bijective (gradingShift n).functor.obj :=
  Function.bijective_iff_has_inverse.2 ⟨(gradingShift (-n)).functor.obj,
    fun N => gradingShift_neg_obj_gradingShift_obj N n,
    fun N => gradingShift_obj_gradingShift_neg_obj N n⟩

/-- `{n}` is a bijection on the morphisms between two graded modules. -/
theorem gradingShift_functor_map_bijective (n : ℤ) (M N : GradedModuleCat) :
    Function.Bijective ((gradingShift n).functor.map : (M ⟶ N) → _) :=
  ⟨fun _ _ h => (gradingShift n).functor.map_injective h,
    fun g => (gradingShift n).functor.map_surjective g⟩

/-- `{0}` is the identity. -/
theorem gradingShift_zero_obj (N : GradedModuleCat) : (gradingShift 0).functor.obj N = N :=
  (congrArg (fun a : ℤ => N.shift a) neg_zero).trans (shift_zero_eq N)

/-- `{m}` followed by `{n}` is `{m + n}`, on the graded modules. -/
theorem gradingShift_obj_gradingShift_obj (N : GradedModuleCat) (m n : ℤ) :
    (gradingShift n).functor.obj ((gradingShift m).functor.obj N) =
      (gradingShift (m + n)).functor.obj N :=
  shift_shift_eq N (-m) (-n) (-(m + n)) (by ring)

/-- `{m}` followed by `{n}` is isomorphic to `{m + n}`, as functors. -/
theorem nonempty_gradingShift_comp_iso (m n : ℤ) :
    Nonempty ((gradingShift m).functor ⋙ (gradingShift n).functor ≅
      (gradingShift (m + n)).functor) :=
  ⟨(shiftFunctorAdd' GradedModuleCat (-m) (-n) (-(m + n)) (by ring)).symm⟩

/-! ### The ring `ℤ[c]` as a graded module over itself -/

/-- The component of degree `i` of `R{n}` is the component of degree `i + n` of the ring
`R = ℤ[c]`. -/
theorem mem_gradingShift_regular_deg_iff (n i : ℤ) (x : GroundRing) :
    x ∈ ((gradingShift n).functor.obj (regular GroundRing.grading)).deg i ↔
      x ∈ GroundRing.grading (i + n) := by
  rw [gradingShift_functor_obj_deg]
  exact mem_regular_deg

/-- In `R{2}` the element `1` has degree `-2`. -/
theorem one_mem_gradingShift_two_regular_deg :
    (1 : GroundRing) ∈ ((gradingShift 2).functor.obj (regular GroundRing.grading)).deg (-2) :=
  (mem_gradingShift_regular_deg_iff 2 (-2) 1).2 GroundRing.one_mem_grading_zero

/-- In `R{2}` the element `1` does not have degree `2`. -/
theorem one_notMem_gradingShift_two_regular_deg :
    (1 : GroundRing) ∉ ((gradingShift 2).functor.obj (regular GroundRing.grading)).deg 2 :=
  fun h => absurd (GroundRing.eq_of_mem_grading one_ne_zero
    ((mem_gradingShift_regular_deg_iff 2 2 1).1 h) GroundRing.one_mem_grading_zero) (by norm_num)

/-- In `R{2}` the variable `c` has degree `0`. -/
theorem c_mem_gradingShift_two_regular_deg :
    GroundRing.c ∈ ((gradingShift 2).functor.obj (regular GroundRing.grading)).deg 0 :=
  (mem_gradingShift_regular_deg_iff 2 0 _).2 GroundRing.c_mem_grading_two

/-- In every graded module over `R = ℤ[c]`, multiplication by `c` raises degrees by `2`. -/
theorem c_smul_mem_deg (N : GradedModuleCat) {i : ℤ} {x : N} (hx : x ∈ N.deg i) :
    GroundRing.c • x ∈ N.deg (i + 2) := by
  rw [add_comm]
  exact N.smul_mem GroundRing.c_mem_grading_two hx

/-- In `N{n}` too, multiplication by `c` raises degrees by `2`. -/
theorem c_smul_mem_gradingShift_deg (N : GradedModuleCat) (n : ℤ) {i : ℤ} {x : N}
    (hx : x ∈ ((gradingShift n).functor.obj N).deg i) :
    GroundRing.c • x ∈ ((gradingShift n).functor.obj N).deg (i + 2) :=
  c_smul_mem_deg ((gradingShift n).functor.obj N) hx

/-- Multiplication by `c` is a morphism `R ⟶ R{2}` of graded modules. -/
theorem exists_hom_regular_gradingShift_c :
    ∃ f : regular GroundRing.grading ⟶
        (gradingShift 2).functor.obj (regular GroundRing.grading),
      ∀ x : GroundRing, f.1 x = x * GroundRing.c := by
  refine ⟨ofLinearMap (M := regular GroundRing.grading)
    (N := (gradingShift 2).functor.obj (regular GroundRing.grading))
    (LinearMap.toSpanSingleton GroundRing GroundRing GroundRing.c) fun n x hx => ?_, fun x => rfl⟩
  have key : ∀ y : GroundRing, y ∈ GroundRing.grading n →
      y * GroundRing.c ∈ GroundRing.grading (n + 2) := fun y hy =>
    SetLike.mul_mem_graded hy GroundRing.c_mem_grading_two
  exact (mem_gradingShift_regular_deg_iff 2 n _).2 (key x hx)

/-- Multiplication by `c` is not a morphism `R ⟶ R` of graded modules: it does not preserve
the grading. -/
theorem not_exists_hom_regular_c :
    ¬ ∃ f : regular GroundRing.grading ⟶ regular GroundRing.grading,
      ∀ x : GroundRing, f.1 x = x * GroundRing.c := by
  rintro ⟨f, hf⟩
  have h1 : (1 : GroundRing) ∈ (regular GroundRing.grading).deg 0 :=
    GroundRing.one_mem_grading_zero
  have h := hom_mem_deg f h1
  rw [hf, one_mul] at h
  exact GroundRing.c_not_mem_grading_zero h

/-- A morphism out of `R{m}` vanishes as soon as it vanishes at `1`. -/
theorem hom_gradingShift_regular_eq_zero (m : ℤ) {N : GradedModuleCat}
    (f : (gradingShift m).functor.obj (regular GroundRing.grading) ⟶ N)
    (h : f.1 (1 : GroundRing) = 0) : f = 0 := by
  have key : ∀ φ : GroundRing →ₗ[GroundRing] N, φ 1 = 0 → φ = 0 := fun φ h1 =>
    LinearMap.ext fun y => by
      rw [← mul_one y, ← smul_eq_mul, map_smul, h1, smul_zero, LinearMap.zero_apply]
  exact hom_ext (key f.1 h)

/-- There is no nonzero morphism `R{m} ⟶ R{n}` for `n < m`: the image of `1` would be an element
of negative degree of `R`. -/
theorem hom_gradingShift_regular_eq_zero_of_lt {m n : ℤ} (hmn : n < m)
    (f : (gradingShift m).functor.obj (regular GroundRing.grading) ⟶
      (gradingShift n).functor.obj (regular GroundRing.grading)) : f = 0 := by
  refine hom_gradingShift_regular_eq_zero m f ?_
  have h1 : (1 : GroundRing) ∈
      ((gradingShift m).functor.obj (regular GroundRing.grading)).deg (-m) :=
    (mem_gradingShift_regular_deg_iff m (-m) 1).2 (by
      rw [neg_add_cancel]
      exact GroundRing.one_mem_grading_zero)
  have h := (mem_gradingShift_regular_deg_iff n (-m) _).1 (hom_mem_deg f h1)
  rw [GroundRing.grading_neg (by omega)] at h
  exact (Submodule.mem_bot ℤ).1 h

/-- `R{m}` and `R{n}` are isomorphic graded modules only for `m = n`. -/
theorem nonempty_gradingShift_regular_iso_iff (m n : ℤ) :
    Nonempty ((gradingShift m).functor.obj (regular GroundRing.grading) ≅
      (gradingShift n).functor.obj (regular GroundRing.grading)) ↔ m = n := by
  constructor
  · rintro ⟨e⟩
    by_contra hmn
    have key : ∀ {a b : ℤ} (e : (gradingShift a).functor.obj (regular GroundRing.grading) ≅
        (gradingShift b).functor.obj (regular GroundRing.grading)), b < a → False := by
      intro a b e hab
      have h0 : e.hom = 0 := hom_gradingShift_regular_eq_zero_of_lt hab e.hom
      have h1 : ∀ y : GroundRing, (e.hom ≫ e.inv).1 y = y := fun y => by
        rw [e.hom_inv_id]
        rfl
      rw [h0, Limits.zero_comp] at h1
      have h2 : (0 : GroundRing) = 1 := h1 1
      exact zero_ne_one h2
    rcases lt_or_gt_of_ne hmn with h | h
    · exact key e.symm h
    · exact key e h
  · rintro rfl
    exact ⟨Iso.refl _⟩

/-! ### Agreement with `Khovanov.GradedModule.shift` -/

/-- A graded module in the sense of `Khovanov.GradedModule`, as an object of `R-mod0`. -/
def ofGradedModule (M : Khovanov.GradedModule.{0}) : GradedModuleCat where
  carrier := M.carrier
  deg i := (M.grading i).toAddSubgroup
  isInternal := GradedModule.isInternal_of_coe_eq (fun _ => rfl) M.isInternal
  smul_mem ha hm := M.gradedSMul.smul_mem ha hm

/-- The automorphism `{n}` agrees with the shift `Khovanov.GradedModule.shift` of the graded
modules in the sense of `Khovanov.GradedModule`. -/
theorem gradingShift_ofGradedModule (M : Khovanov.GradedModule.{0}) (n : ℤ) :
    (gradingShift n).functor.obj (ofGradedModule M) = ofGradedModule (M.shift n) := by
  change (ofGradedModule M).shift (-n) = ofGradedModule (M.shift n)
  unfold GradedModuleCatB.shift ofGradedModule
  congr 1
  funext i
  exact congrArg (fun j => (M.grading j).toAddSubgroup) (sub_neg_eq_add i n)

end Khovanov.GradingShiftSanity
