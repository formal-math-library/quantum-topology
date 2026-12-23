/-
Tests of relative spherical categories.
-/
import Canon.RelativeModular.Spherical
import Canon.RelativeModular.Spherical.StateSum
import Canon.Lemmas.FurtherTheory.RelativeModular.SphericalBasicData
import Canon.Lemmas.FurtherTheory.RelativeModular.UnrolledGeneric
import Canon.Lemmas.FurtherTheory.RelativeModular.WeightRepWeight
import Canon.Lemmas.FurtherTheory.RelativeModular.WeightRepBasicData
import Canon.Lemmas.FurtherTheorems.RelativeSpherical.GradedLines
import Canon.Lemmas.FurtherTheorems.RelativeSpherical.ZeroLines
import Canon.Lemmas.FrobeniusSchur.PointedCenter
import Canon.Lemmas.FurtherNotions.RelativeSpherical.Lines
import Canon.Lemmas.TensorCat.SphericalExamples
import Canon.Lemmas.RelativeModular.StateSum.Basic.Representatives
import Canon.Lemmas.RelativeModular.ShiftedLine
import Canon.Lemmas.RelativeModular.CyclicTwoBrick
import Canon.Lemmas.TensorCat.PivotalDim
import Canon.Lemmas.StateSum.SphericalHypotheses
import Canon.TensorCat.SemisimpleSpherical
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.Analysis.Complex.Basic
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Canon.Lemmas.FurtherTheory.RelativeModular.SphericalWeight

/-!
# Tests of `RelativeModular.IsGenericSimple` and `RelativeModular.IsRelativeSpherical`

* Examples: the lines indexed by the integers with the pivotal character `n ↦ (-1) ^ n`, for
  `X = {0}` and the multiples of the signs, which are all their modified dimensions; the same lines
  in the even degrees alone, or all in the one degree of `X`.
* Example of the source's kind: the weight modules of quantum `sl(2)` at a root of unity, with the
  basic data `V_α`, `α ∉ ℤ`, their modified dimension and the weight `b = r⁻²`.
* The classical case: a finite semisimple spherical category with its dimension, the trivial group
  and `X = ∅`.
* Lines of order two, of which one has the Frobenius–Schur indicator `-1` and no basic data.
* Non-examples, one for each condition: the constants `0` and `1`; the character `2 ^ n`, for every
  `d`; `X` all of `ℤ`, the even integers or `{1}`; all lines in one generic degree; no unit in
  degree `0`; absolute values as degrees; lines with an odd morphism; the representations of the
  group of order two in characteristic two; a category without non-zero morphisms.
* Generic simple is not Mathlib's `Simple`: neither implies the other.
* The basic data of the source may have members in the degrees of `X`, and any representatives of
  the generic simple objects make basic data when those isomorphic to their duals have the
  Frobenius–Schur indicator `1`.
* The modified dimension is given by an ambidextrous trace when the generic degrees have simple
  objects without zero products, or a function `b` of the state sum has no zeros. In general it is
  not.
-/

namespace RelativeModular.SphericalSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat
open FurtherTheory (BasicData)
open FurtherTheory.IntegerLines FurtherTheorems.RelativeSpherical
open scoped Pointwise

noncomputable section

/-- The lines of degree `g`. -/
abbrev degree (g : ℤ) : ObjectProperty Line := fun V => V.deg = g

/-- Example and non-example. The line of degree `n` is generic simple exactly when `n ∉ X`. -/
theorem isGenericSimple_line_iff (X : Set ℤ) (n : ℤ) :
    IsGenericSimple ℚ degree X (line n) ↔ n ∉ X :=
  ⟨fun ⟨_, _, hg, h⟩ hn => hg (h ▸ hn), fun h => ⟨Pointed.isSimple _, n, h, rfl⟩⟩

/-- Non-example. A generic simple object has a degree: when all classes are empty no line is one. -/
theorem not_isGenericSimple_bot (V : Line) :
    ¬IsGenericSimple ℚ (fun _ : ℤ => (⊥ : ObjectProperty Line)) {0} V :=
  fun ⟨_, _, _, h⟩ => h

/-- Example. For the pivotal character `n ↦ (-1) ^ n` the lines are relative spherical for `X = {0}`
and every non-zero multiple of the signs. -/
theorem isRelativeSpherical_line (c : ℚ) (hc : c ≠ 0) :
    letI := pivotal (-1)
    IsRelativeSpherical ℚ degree {0} fun V => c * (-1) ^ V.deg := by
  let _ := pivotal (-1)
  exact {
    unit_simple := Pointed.isSimple _
    small := isSmallSymmetric_singleton_zero
    grading := Pointed.isGrading_degree (trivialBicharacter ℤ ℚ) (AddMonoidHom.id ℤ)
    unit_mem := rfl
    exists_family := exists_family_line id (-1) (fun g _ => Set.finite_singleton g)
      (fun _ => neg_ne_zero.2) fun n hn => ⟨Pointed.isSimple _, n, hn, rfl⟩
    isTrivalentAmbidextrous := isTrivalentAmbidextrous_sign c (fun V ⟨_, g, hg, h⟩ =>
      ⟨Pointed.isSimple _, -g, by simpa using hg, congrArg Neg.neg h⟩) fun _ _ => rfl
    dim_ne_zero := fun V _ => mul_ne_zero hc (zpow_ne_zero _ (by norm_num)) }

/-- Example. The values of a modified dimension at objects that are not generic do not matter: for
the signs and `X = {0}` the value at the line of degree `0` is free. -/
theorem isRelativeSpherical_ite (c : ℚ) :
    letI := pivotal (-1)
    IsRelativeSpherical ℚ degree {0} fun V => if V.deg = 0 then c else (-1) ^ V.deg := by
  let _ := pivotal (-1)
  have h := isRelativeSpherical_line 1 one_ne_zero
  have hd (V : Line) (hV : IsGenericSimple ℚ degree {0} V) :
      (if V.deg = 0 then c else (-1) ^ V.deg) = 1 * (-1) ^ V.deg := by
    obtain ⟨-, _, hg, rfl⟩ := hV
    rw [if_neg (c := V.deg = 0) hg, one_mul]
  exact { h with
    isTrivalentAmbidextrous :=
      isTrivalentAmbidextrous_sign 1 h.isTrivalentAmbidextrous.rightDual_mem hd
    dim_ne_zero := fun V hV => (hd V hV).trans_ne (h.dim_ne_zero V hV) }

/-- The condition that the law on the modified dimension puts on a pair of lines, for the pivotal
structure `P` of a character. -/
theorem IsRelativeSpherical.dim_mul_eq {a : ℚˣ} {P : PivotalCategoryB Line} (hP : P = pivotal a)
    {X : Set ℤ} {d : Line → ℚ} (h : IsRelativeSpherical ℚ degree X d) {m n : ℤ} (hm : m ∉ X)
    (hn : n ∉ X) (hmn : m + n ∉ X) :
    d (line m) * (a : ℚ) ^ n = d (line n) * ((a : ℚ) ^ m)⁻¹ := by
  subst hP
  let _ := pivotal a
  have h' := h.isTrivalentAmbidextrous.cut_eq_cut (line m) (line n) (line m ⊗ line n)
    ((isGenericSimple_line_iff X m).2 hm) ((isGenericSimple_line_iff X n).2 hn)
    ((isGenericSimple_line_iff X (m + n)).2 hmn) (𝟙 _) (𝟙 _) ((a : ℚ) ^ n) ((a : ℚ) ^ m)⁻¹ 1
    (Pointed.hom_ext ((scalar_partialTracePlus a _).trans (by simp)))
    (Pointed.hom_ext ((scalar_partialTraceMinus a _).trans (by simp))) (by simp)
  exact h'.1.trans h'.2.symm

/-- Value. The modified dimensions of the lines are the multiples of the signs. -/
theorem modifiedDim_line (d : Line → ℚ)
    (h : letI := pivotal (-1); IsRelativeSpherical ℚ degree {0} d) (n : ℤ) (hn : n ≠ 0) :
    d (line n) = -d (line 1) * (-1) ^ n := by
  let _ := pivotal (-1)
  rcases eq_or_ne n (-1) with rfl | hn'
  · exact (h.dim_rightDual (line 1) ((isGenericSimple_line_iff _ _).2 one_ne_zero)).trans (by simp)
  · have h' := IsRelativeSpherical.dim_mul_eq rfl h (m := 1) (n := n) one_ne_zero hn
      fun h => hn' (by simpa using eq_neg_of_add_eq_zero_right h)
    simp at h'
    linear_combination h'

/-- Non-example. The constant `1` is no modified dimension for the signs. -/
theorem not_isRelativeSpherical_one :
    ¬(letI := pivotal (-1); IsRelativeSpherical ℚ degree {0} fun _ => 1) := fun h => by
  have h' := IsRelativeSpherical.dim_mul_eq rfl h (m := 1) (n := 2) one_ne_zero two_ne_zero
    (by norm_num)
  norm_num at h'

/-- Non-example. A modified dimension does not vanish. -/
theorem not_isRelativeSpherical_zero :
    ¬(letI := pivotal (-1); IsRelativeSpherical ℚ degree {0} fun _ => 0) := fun h => by
  let _ := pivotal (-1)
  exact h.dim_ne_zero (line 1) ((isGenericSimple_line_iff _ _).2 one_ne_zero) rfl

/-- Non-example. With the character `2 ^ n` no function is a modified dimension. -/
theorem not_isRelativeSpherical_two {P : PivotalCategoryB Line}
    (hP : P = pivotal (Units.mk0 2 two_ne_zero)) (d : Line → ℚ) :
    ¬IsRelativeSpherical ℚ degree {0} d := fun h => by
  have h' := IsRelativeSpherical.dim_mul_eq hP h (m := 1) (n := 1) one_ne_zero one_ne_zero
    (by norm_num)
  have h0 : d (line 1) ≠ 0 :=
    h.dim_ne_zero _ ((isGenericSimple_line_iff _ _).2 one_ne_zero)
  refine h0 ?_
  norm_num at h'
  linarith

/-- Non-example. The set `X` is small. -/
theorem not_isRelativeSpherical_univ :
    ¬(letI := pivotal (-1)
      IsRelativeSpherical ℚ degree Set.univ fun V => (-1) ^ V.deg) := fun h => by
  let _ := pivotal (-1)
  exact h.small.2 {0} (by simp)

/-- Non-example. It is not enough that `X` is symmetric and not all of `G`: the even integers and
a translate of them cover the integers. -/
theorem not_isRelativeSpherical_even :
    ¬(letI := pivotal (-1)
      IsRelativeSpherical ℚ degree {n | Even n} fun V => (-1) ^ V.deg) := fun h => by
  let _ := pivotal (-1)
  refine h.small.2 {0, 1} (Set.eq_univ_of_forall fun n => Set.mem_iUnion₂.2 ?_)
  rcases Int.even_or_odd n with hn | hn
  · exact ⟨0, by simp, Set.mem_vadd_set.2 ⟨n, hn, zero_vadd _ _⟩⟩
  · exact ⟨1, by simp, Set.mem_vadd_set.2 ⟨n - 1, hn.sub_odd odd_one, by simp⟩⟩

/-- Non-example. The set `X` is symmetric. -/
theorem not_isRelativeSpherical_one_mem :
    ¬(letI := pivotal (-1)
      IsRelativeSpherical ℚ degree {1} fun V => (-1) ^ V.deg) := fun h => by
  let _ := pivotal (-1)
  have h1 := h.small.1
  rw [Set.neg_singleton, Set.singleton_eq_singleton_iff] at h1
  norm_num at h1

/-- Non-example. A generic degree has finitely many simple objects: all lines in one degree are
too many. -/
theorem not_isRelativeSpherical_punit :
    ¬(letI := pivotal (-1)
      IsRelativeSpherical ℚ (fun _ : PUnit.{1} => (⊤ : ObjectProperty Line)) ∅
        fun V => (-1) ^ V.deg) := fun h => by
  let _ := pivotal (-1)
  obtain ⟨N, S, -, hS⟩ := h.generic_finite PUnit.unit id
  choose i hi using fun m : Fin (N + 1) => hS (line m.1) trivial (Pointed.isSimple _)
  obtain ⟨m, m', hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt i (by simp)
  obtain ⟨e⟩ := hi m
  obtain ⟨e'⟩ := hi m'
  rw [← he] at e'
  have hd : ((m : ℕ) : ℤ) = ((m' : ℕ) : ℤ) :=
    (Pointed.deg_eq_of_iso e).trans (Pointed.deg_eq_of_iso e').symm
  exact hne (Fin.ext (by exact_mod_cast hd))

/-- Example. The degrees in `X` may have infinitely many simple objects: all lines may have the
degree `0`, the only one in `X`, and then there are no generic simple objects. -/
theorem isRelativeSpherical_zeroDegree :
    letI := pivotal (-1)
    IsRelativeSpherical ℚ (fun (g : ℤ) (_ : Line) => 0 = g) {0} fun V => (-1) ^ V.deg := by
  let _ := pivotal (-1)
  have hA (V : Line) : ¬IsGenericSimple ℚ (fun (g : ℤ) (_ : Line) => 0 = g) {0} V :=
    fun ⟨_, _, hg, h⟩ => hg h.symm
  exact {
    unit_simple := Pointed.isSimple _
    small := isSmallSymmetric_singleton_zero
    grading := Pointed.isGrading_degree (trivialBicharacter ℤ ℚ) (0 : ℤ →+ ℤ)
    unit_mem := rfl
    exists_family := exists_family_line (fun _ => (0 : ℤ)) (-1)
      (fun g hg => Set.finite_empty.subset fun n hn => hg (Eq.symm hn)) (fun _ => id)
      fun n hn => (hn rfl).elim
    isTrivalentAmbidextrous := isTrivalentAmbidextrous_sign 1 (fun V hV => (hA V hV).elim)
      fun V hV => (hA V hV).elim
    dim_ne_zero := fun V hV => (hA V hV).elim }

/-- Non-example. The unit object has the degree `0`: it has none when all classes are empty. -/
theorem not_isRelativeSpherical_bot :
    ¬(letI := pivotal (-1)
      IsRelativeSpherical ℚ (fun _ : ℤ => (⊥ : ObjectProperty Line)) {0}
        fun V => (-1) ^ V.deg) := fun h => by
  let _ := pivotal (-1)
  exact h.unit_mem

/-- Non-example. The classes form a grading: with the absolute values for degrees the tensor product
of the lines of degrees `1` and `-1` would have to be of degree `2`, and it is the unit object. -/
theorem not_isRelativeSpherical_abs :
    ¬(letI := pivotal (-1)
      IsRelativeSpherical ℚ (fun (g : ℤ) (V : Line) => |V.deg| = g) {0}
        fun V => (-1) ^ V.deg) := fun h => by
  let _ := pivotal (-1)
  have h2 := h.grading.tensor_mem (g := 1) (h := 1) (V := line 1) (W := line (-1)) abs_one (by simp)
  simp at h2

/-- The lines of degree `n`, given the degree `2 * n`. -/
abbrev doubleDegree (g : ℤ) : ObjectProperty Line := fun V => 2 * V.deg = g

/-- Example. A degree outside `X` need not have simple objects: when the line of degree `n` is given
the degree `2 * n`, the signs are still a modified dimension. -/
theorem isRelativeSpherical_doubleDegree :
    letI := pivotal (-1)
    IsRelativeSpherical ℚ doubleDegree {0} fun V => (-1) ^ V.deg := by
  let _ := pivotal (-1)
  exact {
    unit_simple := Pointed.isSimple _
    small := isSmallSymmetric_singleton_zero
    grading := Pointed.isGrading_degree (trivialBicharacter ℤ ℚ) (AddMonoidHom.mulLeft (2 : ℤ))
    unit_mem := rfl
    exists_family := exists_family_line (2 * ·) (-1) (fun g _ =>
      (Set.finite_singleton g).preimage (mul_right_injective₀ two_ne_zero).injOn)
      (fun n => by simp) fun n hn => ⟨Pointed.isSimple _, 2 * n, hn, rfl⟩
    isTrivalentAmbidextrous := isTrivalentAmbidextrous_sign 1 (fun V ⟨_, g, hg, h⟩ =>
      ⟨Pointed.isSimple _, -g, by simpa using hg, (mul_neg 2 V.deg).trans (congrArg Neg.neg h)⟩)
      fun _ _ => (one_mul _).symm
    dim_ne_zero := fun V _ => zpow_ne_zero _ (by norm_num) }

/-- Non-example. The set `X` is symmetric also when no object has a degree in it. -/
theorem not_isRelativeSpherical_doubleDegree_one :
    ¬(letI := pivotal (-1)
      IsRelativeSpherical ℚ doubleDegree {1} fun V => (-1) ^ V.deg) := fun h => by
  let _ := pivotal (-1)
  have h1 := h.small.1
  rw [Set.neg_singleton, Set.singleton_eq_singleton_iff] at h1
  norm_num at h1

/-- The degrees `(n, 0)` with `n` other than `1` and `-1`. -/
abbrev axis : Set (ℤ × ℤ) := {g | g.2 = 0 ∧ g.1 ≠ 1 ∧ g.1 ≠ -1}

/-- They are small: a finite union of translates meets finitely many of the sets `ℤ × {m}`. -/
theorem isSmallSymmetric_axis : IsSmallSymmetric axis := by
  refine ⟨Set.ext fun g => ?_, fun s h => ?_⟩
  · change -g.2 = 0 ∧ -g.1 ≠ 1 ∧ -g.1 ≠ -1 ↔ g.2 = 0 ∧ g.1 ≠ 1 ∧ g.1 ≠ -1
    omega
  · obtain ⟨m, hm⟩ := (s.image Prod.snd).exists_notMem
    have h0 : ((0, m) : ℤ × ℤ) ∈ ⋃ g ∈ s, g +ᵥ axis := h ▸ Set.mem_univ _
    simp only [Set.mem_iUnion, Set.mem_vadd_set] at h0
    obtain ⟨g, hg, x, hx, hgx⟩ := h0
    exact hm (Finset.mem_image.2 ⟨g, hg, by simpa [hx.1] using congrArg Prod.snd hgx⟩)

/-- The lines of degree `n`, given the degree `(n, 0)`. -/
abbrev axisDegree (g : ℤ × ℤ) : ObjectProperty Line := fun V => (V.deg, 0) = g

/-- The lines of degree `1` and `-1` are the generic ones for the degrees `axisDegree`. -/
theorem isGenericSimple_axisDegree_iff (V : Line) :
    IsGenericSimple ℚ axisDegree axis V ↔ V.deg = 1 ∨ V.deg = -1 := by
  have hX (n : ℤ) : (n, (0 : ℤ)) ∉ axis ↔ n = 1 ∨ n = -1 := by
    change ¬((0 : ℤ) = 0 ∧ n ≠ 1 ∧ n ≠ -1) ↔ _
    omega
  exact ⟨fun ⟨_, _, hg, h⟩ => (hX _).1 (h ▸ hg), fun h => ⟨Pointed.isSimple _, _, (hX _).2 h, rfl⟩⟩

/-- Example. When degrees outside `X` have no simple objects, the modified dimension need not come
from an ambidextrous trace: if the lines of degree `1` and `-1` are the only generic ones, no
trivalent graph joins them and the constant `1` is a modified dimension, also for the character
`2 ^ n`. But the partial traces of the identity of `V ⊗ V` differ for the line `V` of degree `1`. -/
theorem isRelativeSpherical_axisDegree :
    letI := pivotal (Units.mk0 2 two_ne_zero)
    IsRelativeSpherical ℚ axisDegree axis (fun _ => 1) ∧
      ¬∃ t : ∀ V : Line, (V ⟶ V) →ₗ[ℚ] ℚ,
        FurtherTheory.IsAmbidextrousTrace ℚ (IsGenericSimple ℚ axisDegree axis) t ∧
          ∀ V, IsGenericSimple ℚ axisDegree axis V → t V (𝟙 V) = 1 := by
  let _ := pivotal (Units.mk0 2 two_ne_zero)
  have h : IsRelativeSpherical ℚ axisDegree axis fun _ => 1 := by
    have hneg {n : ℤ} (hn : (n, (0 : ℤ)) ∉ axis) : (-n, (0 : ℤ)) ∉ axis := fun h => hn (by
      change (0 : ℤ) = 0 ∧ -n ≠ 1 ∧ -n ≠ -1 at h
      change (0 : ℤ) = 0 ∧ n ≠ 1 ∧ n ≠ -1
      omega)
    refine ⟨Pointed.isSimple _, isSmallSymmetric_axis,
      Pointed.isGrading_degree (trivialBicharacter ℤ ℚ) (AddMonoidHom.inl ℤ ℤ), rfl,
      exists_family_line (fun n => (n, (0 : ℤ))) (Units.mk0 2 two_ne_zero)
        (fun g _ => (Set.finite_singleton g).preimage (Prod.mk_left_injective (0 : ℤ)).injOn) (fun _
        => hneg) fun n hn => ⟨Pointed.isSimple _, _, hn, rfl⟩,
      ⟨fun V hV => hV.1, fun V hV => ?_, fun _ _ => rfl, fun _ _ _ _ _ => rfl,
        fun V W S hV hW hS f g a b c ha hb hc => ?_⟩, fun _ _ => one_ne_zero⟩
    · rw [isGenericSimple_axisDegree_iff] at hV ⊢
      change -V.deg = 1 ∨ -V.deg = -1
      omega
    · rw [isGenericSimple_axisDegree_iff] at hV hW hS
      have hf : Pointed.scalar f = 0 := Pointed.scalar_eq_zero f fun h => by
        change V.deg + W.deg = S.deg at h
        omega
      rw [← scalar_eq_of_eq_smul ha, ← scalar_eq_of_eq_smul hb, ← scalar_eq_of_eq_smul hc,
        scalar_partialTracePlus, scalar_partialTraceMinus, Pointed.scalar_comp, Pointed.scalar_comp]
      simp [hf]
  refine ⟨h, fun ht => ?_⟩
  have hV : IsGenericSimple ℚ axisDegree axis (line 1) :=
    (isGenericSimple_axisDegree_iff _).2 (.inl rfl)
  have h1 := (h.isAmbidextrousSpherical ht).ambidextrous (line 1) (line 1) hV hV (𝟙 _) 2 2⁻¹
    (Pointed.hom_ext ((scalar_partialTracePlus (Units.mk0 2 two_ne_zero) _).trans (by simp)))
    (Pointed.hom_ext ((scalar_partialTraceMinus (Units.mk0 2 two_ne_zero) _).trans (by simp)))
  norm_num at h1

/-- The lines indexed by the group of order two. -/
abbrev TwoLine : Type := Pointed (trivialBicharacter (ZMod 2) ℚ)

/-- The pivotal structure of the character of order two. -/
abbrev twoLinePivotal : PivotalCategoryB TwoLine :=
  Pointed.pivotalOfCharacter Pointed.signCharacter Pointed.signCharacter_add

/-- Example. A generic simple object may be its own dual with the Frobenius–Schur indicator `-1`:
the lines indexed by the group of order two, with the pivotal structure of the character of order
two, are relative spherical when all degrees are generic, with the signs as modified dimension. The
line of degree `1` is such an object, so no family with an object isomorphic to it has basic data.
-/
theorem isRelativeSpherical_twoLine :
    letI := twoLinePivotal
    IsRelativeSpherical ℚ (fun (g : ZMod 2) (V : TwoLine) => V.deg = g) ∅
        (fun V => Pointed.signCharacter V.deg) ∧
      FrobeniusSchur.indicator ℚ 2 (⟨1⟩ : TwoLine) = -1 ∧
      ∀ {I : Type} {V : I → TwoLine} {i : I}, ((⟨1⟩ : TwoLine) ≅ V i) →
        IsEmpty (BasicData ℚ V) := by
  let _ := twoLinePivotal
  have h1 : FrobeniusSchur.indicator ℚ 2 (⟨1⟩ : TwoLine) = -1 := by
    rw [FrobeniusSchur.indicator_succ_pointed, if_pos (by decide), Pointed.scalar_pivotalIso_hom,
      Pointed.signCharacter_one]
    norm_num
  refine ⟨?_, h1, fun e => ⟨fun D => ?_⟩⟩
  · simpa using (FurtherNotions.RelativeSpherical.isRelativeSpherical_lines (k := ℚ)
      Pointed.signCharacter_add Pointed.signCharacter_mul_self (AddMonoidHom.id (ZMod 2))
      Example.isSmallSymmetric_empty (fun _ _ => Set.toFinite _) one_ne_zero).toIsRelativeSpherical
  · have h := D.indicator_eq_one (Pointed.isSimple _) e (Pointed.isoOfUnit 1 (by decide))
    rw [h1] at h
    norm_num at h

/-- Non-example. Simple objects of a generic degree that are not isomorphic have no non-zero
morphism between them: two lines with an odd morphism of square zero are not relative
spherical. -/
theorem not_isRelativeSpherical_shiftedLine :
    ¬(letI := ShiftedLine.trivialPivotal
      IsRelativeSpherical ℚ (fun _ : PUnit.{1} => (⊤ : ObjectProperty ShiftedLine)) ∅
        fun _ => 1) := fun h => by
  let _ := ShiftedLine.trivialPivotal
  exact ShiftedLine.shift_ne_zero (h.generic_hom_eq_zero PUnit.unit id _ _ trivial trivial
    (ShiftedLine.isSimple _) (ShiftedLine.isSimple _) ShiftedLine.isEmpty_iso _)

/-- Non-example. Generic degrees are semisimple: the representations of the group of order two
over the field with two elements, in one degree and with the dimension, are not relative
spherical. -/
theorem not_isRelativeSpherical_regularRep :
    ¬(letI := Hopf.FDRep.pivotalCategory
        (Hopf.isPivotalElem_one_iff.2
          (Hopf.isInvolutory_monoidAlgebra (ZMod 2) (Multiplicative (ZMod 2))))
      IsRelativeSpherical (ZMod 2) (fun _ : PUnit.{1} => (⊤ : ObjectProperty CyclicTwo.Rep)) ∅
        (PivotalCategoryB.scalarDim (ZMod 2))) := fun h => by
  let _ := Hopf.FDRep.pivotalCategory
    (Hopf.isPivotalElem_one_iff.2
      (Hopf.isInvolutory_monoidAlgebra (ZMod 2) (Multiplicative (ZMod 2))))
  obtain ⟨n, W, b, hb, hl, hW⟩ := h.generic_semisimple PUnit.unit id CyclicTwo.regular trivial
  exact CyclicTwo.not_exists_bicone_regular ⟨n, W, b, hb, hl, fun i => (hW i).2⟩

section WeightModules

open QuantumGroup QuantumGroup.SemiRestricted

/-- Example and non-example. The weight module `V_α` of quantum `sl(2)` at `q = exp (π i / r)` is
generic simple exactly when `α` is not an integer. -/
theorem isGenericSimple_typical_iff (r : ℕ) [NeZero r] (α : ℂ) :
    IsGenericSimple ℂ (WeightRep.hasDegree r)
      (Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
      (WeightRep.typical r α) ↔ ∀ n : ℤ, α ≠ n :=
  FurtherTheory.WeightModules.isGenericSimple_typical_iff

/-- Non-example. The weight modules `S_i ⊗ ℂ^H_(k r)` of the unrolled quantum group, of degree
`i + k r`, are simple and not generic. -/
theorem not_isGenericSimple_standardModule_tensor (r : ℕ) [NeZero r] (i : Fin r) (k : ℤ) :
    ModifiedTrace.IsSimple ℂ
        (UnrolledSl2.standardModule r i ⊗ UnrolledSl2.oneDimModule r k) ∧
      UnrolledSl2.WeightModuleB.hasDegree r (((i : ℕ) + k * r : ℂ) : ℂ ⧸ _)
        (UnrolledSl2.standardModule r i ⊗ UnrolledSl2.oneDimModule r k) ∧
      ¬IsGenericSimple ℂ (UnrolledSl2.WeightModuleB.hasDegree r)
        (Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
        (UnrolledSl2.standardModule r i ⊗ UnrolledSl2.oneDimModule r k) :=
  ⟨FurtherTheory.isSimple_standardModule_tensor i k,
    FurtherTheory.hasDegree_standardModule_tensor i k,
    FurtherTheory.not_isGenericSimple_standardModule_tensor i k⟩

/-- Example. The weight modules of quantum `sl(2)` at `q = exp (π i / r)` are relative spherical
for the integral degrees, with the dimension `(-1) ^ (r - 1) r {α} / {r α}` at `α ∉ ℤ`. -/
theorem isRelativeSpherical_weightModules (r : ℕ) [NeZero r] :
    ∃ d : WeightRep r → ℂ,
      IsRelativeSpherical ℂ (WeightRep.hasDegree r)
        (Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) d ∧
      ∀ α : ℂ, (∀ n : ℤ, α ≠ n) →
        d (WeightRep.typical r α) =
          (-1) ^ (r - 1) * r * CGP.qBrace r α / CGP.qBrace r (r * α) :=
  WeightRep.exists_isRelativeSpherical.imp fun _ h => ⟨h.1.1, h.2⟩

/-- Example. All the data of the source for the weight modules: the dimension `d`, the basic data
`V_α` with `α` in `(ℂ ∖ ℤ) / 2rℤ`, one for each generic simple module, and the constant function
`b = r⁻²`. -/
theorem exists_data_weightModules (r : ℕ) [NeZero r] :
    ∃ d : WeightRep r → ℂ,
      IsRelativeSpherical ℂ (WeightRep.hasDegree r)
        (Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) d ∧
      Nonempty (BasicData ℂ fun i : {x : ℂ ⧸ AddSubgroup.zmultiples (2 * r : ℂ) //
        ∀ n : ℤ, x ≠ ((n : ℂ) : ℂ ⧸ _)} => WeightRep.typical r i.1.out) ∧
      (∀ W : WeightRep r, IsGenericSimple ℂ (WeightRep.hasDegree r)
        (Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) W →
        ∃! i : {x : ℂ ⧸ AddSubgroup.zmultiples (2 * r : ℂ) // ∀ n : ℤ, x ≠ ((n : ℂ) : ℂ ⧸ _)},
          Nonempty (W ≅ WeightRep.typical r i.1.out)) ∧
      IsStateSumWeight ℂ (WeightRep.hasDegree r)
        (Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
        fun _ => ((r : ℂ) ^ 2)⁻¹ := by
  obtain ⟨d, hC, -⟩ := WeightRep.exists_isRelativeSpherical (r := r)
  exact ⟨d, hC.1, FurtherTheory.WeightModules.nonempty_basicData,
    fun _ => FurtherTheory.WeightModules.existsUnique_iso_typical,
    FurtherTheory.WeightModules.isStateSumWeight⟩

end WeightModules

/-- Non-example. The endomorphisms of the unit object are the scalars: a category in which all
morphisms are zero is not relative spherical, although it has no generic objects to satisfy any
condition. -/
theorem not_isRelativeSpherical_null :
    ¬(letI := nullLinear
      letI := nullPivotal
      haveI := nullMonoidalLinear
      IsRelativeSpherical ℚ (fun (g : ℤ) (_ : Null) => g = 0) {0} fun _ => 1) := fun h => by
  let _ := nullLinear
  let _ := nullPivotal
  have := nullMonoidalLinear
  exact zero_ne_one (h.unit_simple.1 (a₁ := 0) (a₂ := 1) (null_hom_eq _ _))

section Simple

/-- Non-example. A plane is not generic simple, and a line is, when all degrees are generic. -/
theorem isGenericSimple_moduleCat :
    IsGenericSimple ℚ (fun _ : PUnit.{1} => (⊤ : ObjectProperty (ModuleCat.{0} ℚ))) ∅
        (ModuleCat.of ℚ ℚ) ∧
      ¬IsGenericSimple ℚ (fun _ : PUnit.{1} => (⊤ : ObjectProperty (ModuleCat.{0} ℚ))) ∅
        (ModuleCat.of ℚ (Fin 2 → ℚ)) := by
  refine ⟨⟨⟨fun a b h => ?_, fun f => ⟨f.hom 1, ?_⟩⟩, PUnit.unit, id, trivial⟩, fun h => ?_⟩
  · simpa using congrArg (fun g : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ => g.hom 1) h
  · refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    simp
  · obtain ⟨a, ha⟩ := h.1.2 (ModuleCat.ofHom
      (LinearMap.single ℚ (fun _ : Fin 2 => ℚ) 0 ∘ₗ LinearMap.proj 0))
    have h0 := congrArg (fun g : ModuleCat.of ℚ (Fin 2 → ℚ) ⟶ ModuleCat.of ℚ (Fin 2 → ℚ) =>
      g.hom (Pi.single 0 1) 0) ha
    have h1 := congrArg (fun g : ModuleCat.of ℚ (Fin 2 → ℚ) ⟶ ModuleCat.of ℚ (Fin 2 → ℚ) =>
      g.hom (Pi.single 1 1) 1) ha
    simp at h0 h1
    exact one_ne_zero (h0.symm.trans h1)

/-- Non-example. The zero module is not generic simple, though all its endomorphisms are scalars. -/
theorem not_isGenericSimple_zero :
    ¬IsGenericSimple ℚ (fun _ : PUnit.{1} => (⊤ : ObjectProperty (ModuleCat.{0} ℚ))) ∅
        (ModuleCat.of ℚ PUnit) := fun h =>
  zero_ne_one (h.1.1 (a₁ := 0) (a₂ := 1)
    (ModuleCat.hom_ext (LinearMap.ext fun _ => Subsingleton.elim _ _)))

/-- Non-example. A simple object in the categorical sense is not generic simple when it has more
endomorphisms than the scalars: the complex line over the reals. -/
theorem simple_not_isGenericSimple :
    Simple (ModuleCat.of ℂ ℂ) ∧
      ¬IsGenericSimple ℝ (fun _ : PUnit.{1} => (⊤ : ObjectProperty (ModuleCat.{0} ℂ))) ∅
        (ModuleCat.of ℂ ℂ) := by
  refine ⟨inferInstance, fun h => ?_⟩
  obtain ⟨a, ha⟩ := h.1.2 (Complex.I • 𝟙 (ModuleCat.of ℂ ℂ))
  have h1 := congrArg (fun f : ModuleCat.of ℂ ℂ ⟶ ModuleCat.of ℂ ℂ => (f.hom 1).im) ha
  simp at h1

/-- The arrows of vector spaces. -/
abbrev Arr : Type 1 := ComposableArrows (ModuleCat.{0} ℚ) 1

/-- The identity arrow of a line. -/
abbrev brick : Arr := ComposableArrows.mk₁ (𝟙 (ModuleCat.of ℚ ℚ))

/-- A generic simple object need not be simple in the categorical sense: the identity arrow of a
line has scalar endomorphisms and the proper subobject `0 ⟶ ℚ`. -/
theorem isGenericSimple_not_simple :
    IsGenericSimple ℚ (fun _ : PUnit.{1} => (⊤ : ObjectProperty Arr)) ∅ brick ∧
      ¬Simple brick := by
  refine ⟨⟨⟨fun a b h => ?_, fun f => ?_⟩, PUnit.unit, id, trivial⟩, fun h => ?_⟩
  · have h1 : (a • LinearMap.id : ℚ →ₗ[ℚ] ℚ) 1 = (b • LinearMap.id : ℚ →ₗ[ℚ] ℚ) 1 :=
      congrArg (fun g : brick ⟶ brick => (g.app 0).hom (1 : ℚ)) h
    simpa using h1
  · let c : ℚ := (f.app 0).hom (1 : ℚ)
    refine ⟨c, ?_⟩
    refine ComposableArrows.hom_ext₁ ?_ ?_
    · exact ModuleCat.hom_ext (LinearMap.ext_ring (mul_one c))
    · refine ModuleCat.hom_ext (LinearMap.ext_ring ((mul_one c).trans ?_))
      exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
        (f.naturality (homOfLE (Fin.zero_le 1)))) (1 : ℚ)).symm
  · let ι : ComposableArrows.mk₁ (0 : ModuleCat.of ℚ PUnit.{1} ⟶ ModuleCat.of ℚ ℚ) ⟶ brick :=
      ComposableArrows.homMk₁ 0 (𝟙 _) (by simp; rfl)
    have : ∀ i, Mono (ι.app i) := fun i => by
      fin_cases i
      · exact (ModuleCat.mono_iff_injective _).2 fun _ _ _ => Subsingleton.elim (α := PUnit) _ _
      · exact inferInstanceAs (Mono (𝟙 (ModuleCat.of ℚ ℚ)))
    have : Mono ι := NatTrans.mono_of_mono_app ι
    have hne : ι ≠ 0 := fun e => one_ne_zero (α := ℚ) (congrArg
      (fun g : _ ⟶ brick => (g.app 1).hom (1 : ℚ)) e)
    have : IsIso ι := isIso_of_mono_of_nonzero hne
    obtain ⟨x, hx⟩ := ((ConcreteCategory.isIso_iff_bijective (ι.app 0)).1 inferInstance).2 (1 : ℚ)
    exact zero_ne_one (α := ℚ) hx

end Simple

section General

universe w₁ w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {G : Type w₁} [AddCommGroup G] {𝒞 : G → ObjectProperty C} {X : Set G}
  {d : C → k}

/-- Property. A generic simple object has a unique degree. -/
theorem IsRelativeSpherical.existsUnique_degree (h : IsRelativeSpherical k 𝒞 X d) {V : C}
    (hV : IsGenericSimple k 𝒞 X V) : ∃! g, 𝒞 g V := by
  obtain ⟨g, -, hg⟩ := hV.2
  refine ⟨g, hg, fun g' hg' => by_contra fun hne => ?_⟩
  exact zero_ne_one (hV.1.1 (a₁ := (0 : k)) (a₂ := 1) (by
    simp only [zero_smul, one_smul]
    exact (h.grading.eq_zero_of_ne hg' hg hne (𝟙 V)).symm))

/-- Property. In a generic degree there are finitely many generic simple objects such that every
generic simple object of that degree is isomorphic to exactly one of them. -/
theorem IsRelativeSpherical.exists_representatives (h : IsRelativeSpherical k 𝒞 X d) {g : G}
    (hg : g ∉ X) :
    ∃ (n : ℕ) (S : Fin n → C), (∀ i, 𝒞 g (S i) ∧ IsGenericSimple k 𝒞 X (S i)) ∧
      ∀ V : C, 𝒞 g V → IsGenericSimple k 𝒞 X V → ∃! i, Nonempty (V ≅ S i) := by
  classical
  obtain ⟨n, S, hS, hSV⟩ := h.generic_finite g hg
  let r : Setoid (Fin n) := ⟨fun i j => Nonempty (S i ≅ S j), fun i => ⟨Iso.refl _⟩,
    fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨e'⟩ => ⟨e ≪≫ e'⟩⟩
  let e := Fintype.equivFin (Quotient r)
  refine ⟨_, fun q => S (e.symm q).out, fun q => ⟨(hS _).1, (hS _).2, g, hg, (hS _).1⟩,
    fun V hV hV' => ?_⟩
  obtain ⟨i, ⟨a⟩⟩ := hSV V hV hV'.1
  obtain ⟨b⟩ : Nonempty (S (Quotient.mk r i).out ≅ S i) := Quotient.mk_out (s := r) i
  refine ⟨e (Quotient.mk r i), ⟨by simpa using a ≪≫ b.symm⟩, fun q ⟨c⟩ => ?_⟩
  rw [← e.symm.injective.eq_iff, e.symm_apply_apply, ← Quotient.out_eq (e.symm q)]
  exact Quotient.sound (s := r) ⟨c.symm ≪≫ a⟩

/-- Property. A generic degree has finitely many generic simple objects, whose duals are generic
simple of the opposite degree, without non-zero morphisms between two different ones, of which every
object of the degree is a direct sum. -/
theorem IsRelativeSpherical.exists_generators (h : IsRelativeSpherical k 𝒞 X d) {g : G}
    (hg : g ∉ X) :
    ∃ (n : ℕ) (S : Fin n → C),
      (∀ i, 𝒞 g (S i) ∧ IsGenericSimple k 𝒞 X (S i) ∧ 𝒞 (-g) (S i)ᘁ ∧
        IsGenericSimple k 𝒞 X (S i)ᘁ) ∧
      (∀ i j, i ≠ j → ∀ f : S i ⟶ S j, f = 0) ∧
      ∀ V : C, 𝒞 g V → ∃ (m : ℕ) (s : Fin m → Fin n) (b : Bicone fun q => S (s q)),
        b.pt = V ∧ Nonempty b.IsBilimit := by
  classical
  obtain ⟨n, S, hS, hu⟩ := IsRelativeSpherical.exists_representatives h hg
  refine ⟨n, S, fun i => ⟨(hS i).1, (hS i).2, h.grading.rightDual_mem (hS i).1,
      h.isTrivalentAmbidextrous.rightDual_mem _ (hS i).2⟩,
    fun i j hij f => h.generic_hom_eq_zero g hg _ _ (hS i).1 (hS j).1 (hS i).2.1 (hS j).2.1
      ⟨fun e => hij ((hu _ (hS i).1 (hS i).2).unique ⟨Iso.refl _⟩ ⟨e⟩)⟩ f,
    fun V hV => ?_⟩
  obtain ⟨m, W, b, hb, ⟨hl⟩, hW⟩ := h.generic_semisimple g hg V hV
  choose s hs using fun q => (hu (W q) (hW q).1 ⟨(hW q).2, g, hg, (hW q).1⟩).exists
  refine ⟨m, s,
    { pt := b.pt
      π := fun q => b.π q ≫ (hs q).some.hom
      ι := fun q => (hs q).some.inv ≫ b.ι q
      ι_π := fun q q' => ?_ }, hb, ⟨isBilimitOfTotal _ ?_⟩⟩
  · rcases eq_or_ne q q' with rfl | hne
    · simp
    · simp [hne]
  · simpa using IsBilimit.total hl

section BasicData

variable {I : Type u} {V : I → C}

omit [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [AddCommGroup G] in
/-- A simple object of a degree is isomorphic to a member of a family of which the objects of this
degree are direct sums. -/
theorem exists_iso_of_family {g : G}
    (hI : ∀ W, 𝒞 g W → ∃ (n : ℕ) (s : Fin n → {i | 𝒞 g (V i)}) (b : Bicone fun q => V (s q)),
      b.pt = W ∧ Nonempty b.IsBilimit) {W : C} (hW : 𝒞 g W) (hs : ModifiedTrace.IsSimple k W) :
    ∃ i : {i | 𝒞 g (V i)}, Nonempty (W ≅ V i) := by
  obtain ⟨n, s, b, hb, ⟨hl⟩⟩ := hI W hW
  obtain ⟨q, hq⟩ := exists_iso_of_isBilimit hs hl hb
  exact ⟨s q, hq⟩

/-- Property. The basic data may have members in the degrees of `X`: a category is relative
spherical when it has basic data `V i` and a trivalent-ambidextrous pair such that in every degree
outside `X` there are finitely many `V i`, on which `d` is not zero and of which every object is a
direct sum. -/
theorem isRelativeSpherical_of_basicData (h1 : ModifiedTrace.IsSimple k (𝟙_ C)) (hC : IsGrading 𝒞)
    (h0 : 𝒞 0 (𝟙_ C)) (hX : IsSmallSymmetric X)
    (ht : FurtherTheory.IsTrivalentAmbidextrous k (IsGenericSimple k 𝒞 X) d) (D : BasicData k V)
    (hI : ∀ g, g ∉ X → {i | 𝒞 g (V i)}.Finite ∧ (∀ i, 𝒞 g (V i) → d (V i) ≠ 0) ∧
      ∀ W, 𝒞 g W → ∃ (n : ℕ) (s : Fin n → {i | 𝒞 g (V i)}) (b : Bicone fun q => V (s q)),
        b.pt = W ∧ Nonempty b.IsBilimit) :
    IsRelativeSpherical k 𝒞 X d := by
  refine ⟨h1, hX, hC, h0, ⟨{i // ∃ g, g ∉ X ∧ 𝒞 g (V i)}, fun i => V i,
    fun i => ⟨D.isSimple i, i.2⟩, fun i j hij => D.hom_eq_zero i j fun h => hij (Subtype.ext h),
    fun g hg => ⟨Set.Finite.preimage (f := Subtype.val) Subtype.val_injective.injOn (hI g hg).1,
      fun W hW => ?_⟩⟩, ht, fun W ⟨hs, g, hg, hW⟩ => ?_⟩
  · obtain ⟨n, s, b, hb, hl⟩ := (hI g hg).2.2 W hW
    exact ⟨n, fun q => ⟨⟨s q, g, hg, (s q).2⟩, (s q).2⟩, b, hb, hl⟩
  · obtain ⟨i, ⟨e⟩⟩ := exists_iso_of_family (hI g hg).2.2 hW hs
    rw [ht.apply_eq_of_iso W _ ⟨hs, g, hg, hW⟩ ⟨D.isSimple _, g, hg, i.2⟩ e]
    exact (hI g hg).2.1 _ i.2

end BasicData

/-- Property. One object of every isomorphism class of generic simple objects makes basic data when
those isomorphic to their duals have the Frobenius–Schur indicator `1`. -/
theorem IsRelativeSpherical.nonempty_basicData_representatives (h : IsRelativeSpherical k 𝒞 X d)
    {I : Type*} {V : I → C} (hV : ∀ i, IsGenericSimple k 𝒞 X (V i))
    (hu : ∀ W, IsGenericSimple k 𝒞 X W → ∃! i, Nonempty (W ≅ V i))
    (hν : ∀ i, Nonempty (V i ≅ ((V i)ᘁ : C)) → FrobeniusSchur.indicator k 2 (V i) = 1) :
    Nonempty (BasicData k V) :=
  h.nonempty_basicData hV hu hν

/-- Property. When every generic degree has a simple object and the tensor products of two generic
simple objects are not zero, the modified dimension is given by an ambidextrous trace. -/
theorem IsRelativeSpherical.exists_isAmbidextrousTrace (h : IsRelativeSpherical k 𝒞 X d)
    (hsimple : ∀ g, g ∉ X → ∃ V, 𝒞 g V ∧ ModifiedTrace.IsSimple k V)
    (htensor : ∀ V W : C, IsGenericSimple k 𝒞 X V → IsGenericSimple k 𝒞 X W → ¬IsZero (V ⊗ W)) :
    ∃ t : ∀ V : C, (V ⟶ V) →ₗ[k] k,
      FurtherTheory.IsAmbidextrousTrace k (IsGenericSimple k 𝒞 X) t ∧
        ∀ V, IsGenericSimple k 𝒞 X V → t V (𝟙 V) = d V :=
  (isPairwiseAmbidextrous_of_isGrading h.small h.grading h.isSemisimpleClass (fun _ => Iff.rfl)
    h.isTrivalentAmbidextrous hsimple htensor).exists_isAmbidextrousTrace

/-- Property. The modified dimension is given by an ambidextrous trace when there is a function `b`
of the state sum without zeros on the generic simple objects. -/
theorem IsRelativeSpherical.exists_isAmbidextrousTrace_of_weight (h : IsRelativeSpherical k 𝒞 X d)
    {b : C → k} (hb : IsStateSumWeight k 𝒞 X b) (hb0 : ∀ V, IsGenericSimple k 𝒞 X V → b V ≠ 0) :
    ∃ t : ∀ V : C, (V ⟶ V) →ₗ[k] k,
      FurtherTheory.IsAmbidextrousTrace k (IsGenericSimple k 𝒞 X) t ∧
        ∀ V, IsGenericSimple k 𝒞 X V → t V (𝟙 V) = d V := by
  have ht := h.isTrivalentAmbidextrous
  refine ModifiedTrace.IsPairwiseAmbidextrous.exists_isAmbidextrousTrace
    ⟨fun hW => hW.1, fun {W} hW => ht.rightDual_mem W hW, fun {W} hW => ht.apply_rightDual W hW,
      fun {U W} hU hW f => ?_⟩
  obtain ⟨A⟩ := h.nonempty_representativeSystem
  obtain ⟨u, hu, hgU⟩ := hU.2
  obtain ⟨w, hw, hgW⟩ := hW.2
  obtain ⟨g, hg, hug, hgw⟩ := exists_notMem_of_isSmallSymmetric h.small u w
  have hsum : g + (-g + w) = w := by simp
  obtain ⟨V, hV, ⟨e⟩⟩ := A.exists_iso w hw W hgW hW.1
  have hbV := hb0 V ⟨(A.mem w V hV).2, w, hw, (A.mem w V hV).1⟩
  rw [hb.fusion A g (-g + w) hg hgw (hsum.symm ▸ hw) V (hsum.symm ▸ hV)] at hbV
  obtain ⟨V₁, h₁, hbV⟩ := Finset.exists_ne_zero_of_sum_ne_zero hbV
  obtain ⟨V₂, h₂, hbV⟩ := Finset.exists_ne_zero_of_sum_ne_zero hbV
  rw [Set.Finite.mem_toFinset] at h₁ h₂
  obtain ⟨c, hc⟩ : ∃ c : V ⟶ V₁ ⊗ V₂, c ≠ 0 := by
    by_contra hn
    push Not at hn
    have : Subsingleton (V ⟶ V₁ ⊗ V₂) := subsingleton_of_forall_eq 0 hn
    exact hbV (by rw [Module.finrank_zero_of_subsingleton]; simp)
  refine mul_endScalar_eq_mul_endScalar h.grading h.isSemisimpleClass (fun _ => Iff.rfl) ht hU hW
    ⟨(A.mem g V₁ h₁).2, g, hg, (A.mem g V₁ h₁).1⟩ hgU hgW (A.mem g V₁ h₁).1
    (A.mem _ V₂ h₂).1 hw hug hgw (c := e.hom ≫ c) (fun h => hc ?_) f
  rw [← cancel_epi e.hom, h, comp_zero]

end General

section Classical

variable (k : Type) [Field k] {C : Type 1} [Category.{0} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

omit [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C]
  [MonoidalLinear k C] in
/-- A splitting family gives biproduct decompositions into simple objects. -/
theorem exists_bicone_of_isSplittingFamily {J : Type*} {S : J → C}
    (hS : IsSplittingFamily k S) [∀ X Y : C, Module.Finite k (X ⟶ Y)] [Fintype J] (V : C) :
    ∃ (n : ℕ) (W : Fin n → C) (b : Bicone W),
      b.pt = V ∧ Nonempty b.IsBilimit ∧ ∀ i, ModifiedTrace.IsSimple k (W i) := by
  classical
  let T := Σ j, Fin (Module.finrank k (V ⟶ S j))
  let B : ∀ j, Module.Basis (Fin (Module.finrank k (V ⟶ S j))) k (V ⟶ S j) := fun j =>
    Module.finBasis k (V ⟶ S j)
  obtain ⟨q, hq⟩ : ∃ q : ∀ t : T, S t.1 ⟶ V, ∑ t : T, B t.1 t.2 ≫ q t = 𝟙 V := by
    obtain ⟨n, a, ha⟩ := hS.exists_sum_comp_eq_id V
    refine ⟨fun t => ∑ m : Fin n, if h : (a m).1 = t.1 then
      (B t.1).repr ((a m).2.1 ≫ eqToHom (congrArg S h)) t.2 •
        (eqToHom (congrArg S h).symm ≫ (a m).2.2) else 0, ?_⟩
    simp only [Preadditive.comp_sum]
    rw [Finset.sum_comm]
    refine Eq.trans (Finset.sum_congr rfl fun m _ => ?_) ha
    rw [Fintype.sum_sigma, Finset.sum_eq_single (a m).1
      (fun j _ hj => Finset.sum_eq_zero fun i _ => by simp [Ne.symm hj]) (by simp)]
    simp only [dite_true, eqToHom_refl, Category.comp_id, Category.id_comp, Linear.comp_smul]
    simp only [← Linear.smul_comp, ← Preadditive.sum_comp, Module.Basis.sum_repr]
  have horth : ∀ s t : T, q s ≫ B t.1 t.2 =
      if h : s = t then eqToHom (by rw [h]) else 0 := by
    intro s t
    obtain ⟨i, a⟩ := s
    obtain ⟨j, c⟩ := t
    by_cases hij : i = j
    · subst hij
      obtain ⟨coef, hcoef⟩ := Classical.axiom_of_choice
        fun a' => hS.exists_smul_id_eq i (q ⟨i, a'⟩ ≫ B i c)
      have hexp : ∑ a', coef a' • B i a' = B i c := by
        conv_rhs => rw [← Category.id_comp (B i c), ← hq, Preadditive.sum_comp, Fintype.sum_sigma,
          Finset.sum_eq_single i (fun j _ hj => Finset.sum_eq_zero fun a' _ => by
            rw [Category.assoc, hS.eq_zero_of_ne hj (q ⟨j, a'⟩ ≫ B i c), comp_zero]) (by simp)]
        exact Finset.sum_congr rfl fun a' _ => by
          rw [Category.assoc, ← hcoef, Linear.comp_smul, Category.comp_id]
      have hc := congrArg (fun x => (B i).repr x a) hexp
      simp [Finsupp.single_apply] at hc
      change q ⟨i, a⟩ ≫ B i c = _
      rw [← hcoef a, hc]
      rcases eq_or_ne c a with rfl | hne
      · simp
      · rw [if_neg hne, zero_smul]
        split_ifs with h
        · exact absurd (eq_of_heq (Sigma.mk.inj_iff.1 h).2).symm hne
        · rfl
    · rw [dif_neg (fun h => hij (congrArg Sigma.fst h))]
      exact hS.eq_zero_of_ne hij _
  let e : T ≃ Fin (Fintype.card T) := Fintype.equivFin T
  refine ⟨_, fun m => S (e.symm m).1,
    { pt := V, π := fun m => B _ (e.symm m).2, ι := fun m => q (e.symm m),
      ι_π := fun m m' => ?_ }, rfl, ⟨isBilimitOfTotal _ ?_⟩, fun m => ?_⟩
  · rw [horth]
    by_cases h : m = m'
    · subst h; simp
    · rw [dif_neg h, dif_neg fun h' => h (e.symm.injective h')]
  · exact (e.symm.sum_comp fun t => B t.1 t.2 ≫ q t).trans hq
  · exact hS.isSimpleObject _

/-- The classical case. A finite semisimple spherical category, graded by the trivial group, with
`X = ∅` and the dimension as modified dimension, is relative spherical, and the dimension respects
the partial traces of all endomorphisms. -/
theorem isRelativeSpherical_of_isFiniteSemisimpleSpherical
    (hC : IsFiniteSemisimpleSpherical k C) :
    IsAmbidextrousSpherical k (fun _ : PUnit.{1} => (⊤ : ObjectProperty C)) ∅
      (PivotalCategoryB.scalarDim k) := by
  classical
  have := hC.1.1
  have hu : Function.Bijective (algebraMap k (End (𝟙_ C))) :=
    IsAdditiveSpherical.algebraMap_bijective
  obtain ⟨J, hJ⟩ := hC.1.2.2
  have : Finite J := hC.finite (S := fun a : J => (a : C)) (fun j => hJ.isSimpleObject j) hJ.2.1
  let _ := Fintype.ofFinite J
  have hfin := fun X Y : C => IsAdditiveSpherical.finite_hom (k := k) X Y
  exact .of_ambidextrous hu Example.isSmallSymmetric_empty
    ⟨fun _ _ => trivial, fun _ => trivial, fun _ _ h => absurd (Subsingleton.elim _ _) h⟩ trivial
    (fun g _ V _ => by
      obtain ⟨n, W, b, hb, hl, hW⟩ := exists_bicone_of_isSplittingFamily k hJ V
      exact ⟨n, W, b, hb, hl, fun i => ⟨trivial, hW i⟩⟩)
    (fun g _ V W _ _ hV hW he f => by
      obtain ⟨i, ⟨eV⟩⟩ := hJ.exists_iso hV
      obtain ⟨j, ⟨eW⟩⟩ := hJ.exists_iso hW
      have hij : i ≠ j := by rintro rfl; exact he.false (eV ≪≫ eW.symm)
      rw [← cancel_epi eV.inv, ← cancel_mono eW.hom, comp_zero, zero_comp]
      exact hJ.eq_zero_of_ne hij _)
    (fun g _ => ⟨Fintype.card J, fun m => ((Fintype.equivFin J).symm m : C), fun V _ hV => by
      obtain ⟨j, hj⟩ := hJ.exists_iso hV
      exact ⟨Fintype.equivFin J j, by simpa using hj⟩⟩)
    (fun V hV => StateSum.scalarDim_ne_zero_of_isSimpleObject k hu hC.1.2.1 hV.1)
    (fun V _ => PivotalCategoryB.scalarDim_rightDual_of_isSpherical k hu V)
    (fun V W _ _ f a b ha hb => by
      have h1 : PivotalCategoryB.rightTrace f = a • PivotalCategoryB.rightTrace (𝟙 V) := by
        rw [PivotalCategoryB.rightTrace_tensor, ← PivotalCategoryB.rightTrace_smul, ← ha,
          PivotalCategoryB.partialTracePlus_eq_ptrRight]
        rfl
      have h2 : PivotalCategoryB.leftTrace f = b • PivotalCategoryB.dim W := by
        rw [PivotalCategoryB.dim, PivotalCategoryB.leftTrace_tensor,
          ← PivotalCategoryB.leftTrace_smul, ← hb, PivotalCategoryB.partialTraceMinus_eq_ptrLeft]
        rfl
      rw [← IsSpherical.leftTrace_eq_rightTrace, ← IsSpherical.leftTrace_eq_rightTrace, h2] at h1
      have h3 := congrArg (TensorCat.endScalar k) h1
      rw [TensorCat.endScalar_smul hu, TensorCat.endScalar_smul hu] at h3
      simp only [PivotalCategoryB.scalarDim]
      rw [mul_comm, mul_comm _ b]
      exact h3.symm)

end Classical

end

end RelativeModular.SphericalSanity
