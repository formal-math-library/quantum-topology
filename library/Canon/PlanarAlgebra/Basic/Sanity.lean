/-
Tests for planar algebras.
-/
import Canon.PlanarAlgebra.Basic
import Canon.Lemmas.Checks.PlanarAlgebra.Extension
import Canon.Lemmas.Checks.PlanarAlgebra.StraightStrings
import Canon.Lemmas.Checks.PlanarAlgebra.TangleOperation
import Canon.Lemmas.PlanarAlgebra.TensorOperations
import Canon.Lemmas.PlanarAlgebra.AnnularOps
import Canon.Lemmas.PlanarAlgebra.Charge
import Canon.Lemmas.PlanarAlgebra.SphericalForm
import Canon.Lemmas.PlanarAlgebra.AddStrandInjective
import Canon.Lemmas.PlanarAlgebra.Dual
import Canon.Lemmas.PlanarAlgebra.PresentationOfHom
import Canon.Lemmas.PlanarAlgebra.RelabelOperations
import Canon.Lemmas.PlanarAlgebra.SelfLabelled
import Canon.Lemmas.PlanarAlgebra.TemperleyLiebPresentation
import Canon.PlanarAlgebra.Witnesses.TemperleyLieb
import Canon.PlanarAlgebra.OneBox.Sanity
import Canon.PlanarAlgebra.Presented.Sanity
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Two
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Tests for planar algebras

The planar algebra of tensors: the matrices on the colourings of `k` points by a finite set of
colours, presented on themselves as labels by the tensor evaluation of tangles.  It is a planar
algebra when the number of colours is invertible, with both loop parameters equal to that number,
and it is spherical.  The tests also record what every presentation satisfies and what the notions
exclude.  Every tangle with any number of boxes acts multilinearly on a presented algebra, every
map of labels to its levels extends to the tangles on these labels, and kernels that are stable
under the annular tangles without labelled boxes are stable under all.  A presentation is
spherical exactly when the closures of every tangle around the right and around the left have the
same partition function; in a spherical planar algebra the closure is compatible with the
inclusions of the levels up to the value of a closed loop, and the planar algebra is
non-degenerate exactly when the closure of products is a non-degenerate bilinear form on every
level.  In the planar algebra of tensors a straight string keeps its colour, whatever stands on
its right.  The presentation whose levels are zero algebras is spherical by the default value of
its partition function and is not a planar algebra.  The universal planar algebra on a set of
labels, the formal combinations of labelled tangles presented by the identity maps, is a general
planar algebra that is not a planar algebra.  Without labels, a presentation in which the two
closed loops are scalars that are not zero is a planar algebra as soon as its closed networks are
not the zero algebra; the quotient by the relations that a closed loop is twice the empty tangle,
the planar algebra of Temperley and Lieb with loop value `2`, is such a planar algebra.  The
Temperley–Lieb algebras with any loop value, presented without labels, are spherical, and over a
field they are a planar algebra exactly when the loop value is not zero.  The boxes on one string
labelled by an algebra with a linear functional that is not zero on the unit present a general
planar algebra.  The tensor products of the levels of two general planar algebras are a general
planar algebra, and one of planar algebras is a planar algebra, whose partition function is the
product.  The elements of a planar algebra whose first string is straight are a planar algebra too,
with the two loop parameters exchanged.
-/

namespace PlanarAlgebraB

namespace BasicSanity

open WordCalc

/-! ### What every presentation satisfies -/

section General

universe u v w

variable {K : Type w} [CommRing K] {L : ℕ → Type u} {P : ℕ → Type v} [∀ k, Ring (P k)]
  [∀ k, Algebra K (P k)] {incl : ∀ k, P k →ₐ[K] P (k + 1)}

/-- Every level of a presented algebra is spanned by the images of tangles. -/
theorem span_range_toFun (Φ : Presentation K L P incl) (k : ℕ) :
    Submodule.span K (Set.range fun T : TangleB L false k k => Φ.toFun k (MonoidAlgebra.of K _ T)) =
      ⊤ := by
  have key : ∀ x : MonoidAlgebra K (TangleB L false k k), Φ.toFun k x ∈
      Submodule.span K (Set.range fun T : TangleB L false k k =>
        Φ.toFun k (MonoidAlgebra.of K _ T)) := by
    intro x
    induction x using MonoidAlgebra.induction_linear with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add f g hf hg => rw [map_add]; exact Submodule.add_mem _ hf hg
    | single T c =>
      have e : MonoidAlgebra.single T c = c • MonoidAlgebra.of K (TangleB L false k k) T := by
        rw [MonoidAlgebra.of_apply, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [e, map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨T, rfl⟩)
  refine eq_top_iff.mpr fun y _ => ?_
  obtain ⟨x, rfl⟩ := Φ.surjective k y
  exact key x

/-- The presenting maps take a combination of tangles with one more string on the right to the
image of the combination under the inclusion. -/
theorem toFun_mapDomain_addStrand (Φ : Presentation K L P incl) (k : ℕ)
    (x : MonoidAlgebra K (TangleB L false k k)) :
    Φ.toFun (k + 1) (MonoidAlgebra.mapDomain TangleB.addStrand x) = incl k (Φ.toFun k x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp [MonoidAlgebra.mapDomain_zero]
  | add f g hf hg => rw [MonoidAlgebra.mapDomain_add, map_add, map_add, map_add, hf, hg]
  | single T c =>
    have e : ∀ (j : ℕ) (S : TangleB L false j j),
        MonoidAlgebra.single S c = c • MonoidAlgebra.of K (TangleB L false j j) S := by
      intro j S
      rw [MonoidAlgebra.of_apply, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [MonoidAlgebra.mapDomain_single, e, e, map_smul, map_smul, map_smul, Φ.map_addStrand]

/-- A combination of tangles lies in the kernel of the presenting map as soon as it does with
one more string on the right: the levels of the presented algebra are nested. -/
theorem toFun_eq_zero_of_addStrand (Φ : Presentation K L P incl) (k : ℕ)
    (x : MonoidAlgebra K (TangleB L false k k))
    (h : Φ.toFun (k + 1) (MonoidAlgebra.mapDomain TangleB.addStrand x) = 0) : Φ.toFun k x = 0 := by
  rw [toFun_mapDomain_addStrand] at h
  exact Φ.incl_injective k (h.trans (map_zero _).symm)

/-- Surrounding by an annular tangle is well defined on the presented algebra: combinations of
tangles with the same image have the same image after they are surrounded. -/
theorem toFun_act_congr (Φ : Presentation K L P incl) {j k : ℕ} (A : AnnularTangle L j k)
    (x y : MonoidAlgebra K (TangleB L false j j)) (h : Φ.toFun j x = Φ.toFun j y) :
    Φ.toFun k (MonoidAlgebra.mapDomain A.act x) = Φ.toFun k (MonoidAlgebra.mapDomain A.act y) := by
  have h0 : Φ.toFun j (x + -y) = 0 := by rw [map_add, map_neg, h, add_neg_cancel]
  have h1 := Φ.annular j k A (x + -y) h0
  have e : MonoidAlgebra.mapDomain A.act x =
      MonoidAlgebra.mapDomain A.act (x + -y) + MonoidAlgebra.mapDomain A.act y := by
    rw [← MonoidAlgebra.mapDomain_add, add_assoc, neg_add_cancel, add_zero]
  rw [e, map_add, h1, zero_add]

/-- A string on the left of every slice of a list passes the list without changing position. -/
theorem passWord_of_lt_pos {w : List (Slice L)} {p : ℕ} (h : ∀ g ∈ w, p < g.pos) :
    Presentation.straight.passWord w p = some p := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    have hg : Presentation.straight.pass g p = some p := if_pos (h g List.mem_cons_self)
    show (Presentation.straight.pass g p).bind (Presentation.straight.passWord w) = some p
    rw [hg]
    exact ih fun g' hg' => h g' (List.mem_cons_of_mem g hg')

/-- A string passes two lists of slices one after the other. -/
theorem passWord_append (w w' : List (Slice L)) (p : ℕ) :
    Presentation.straight.passWord (w ++ w') p =
      (Presentation.straight.passWord w p).bind (Presentation.straight.passWord w') := by
  induction w generalizing p with
  | nil => rfl
  | cons g w ih =>
    show (Presentation.straight.pass g p).bind (Presentation.straight.passWord (w ++ w')) =
      ((Presentation.straight.pass g p).bind (Presentation.straight.passWord w)).bind
        (Presentation.straight.passWord w')
    rw [Option.bind_assoc]
    exact congrArg (Presentation.straight.pass g p).bind (funext ih)

/-- A position on the right of all the strings is touched by no slice, and moves with the number
of strings. -/
theorem passWord_of_le {s : Bool} {a b : ℕ} {w : List (Slice L)} (h : Valid s a w b) {p : ℕ}
    (hp : a ≤ p) : Presentation.straight.passWord w p = some (p + b - a) := by
  induction w generalizing a p with
  | nil =>
    have e : a = b := h
    subst e
    show some p = some (p + a - a)
    rw [Nat.add_sub_cancel]
  | cons g w ih =>
    have h1 := h.1.pos_add_top_le
    have hg : Presentation.straight.pass g p = some (p + g.bot - g.top) := by
      unfold Presentation.straight.pass
      rw [if_neg (by omega), if_pos (by omega)]
    show (Presentation.straight.pass g p).bind (Presentation.straight.passWord w) = _
    rw [hg]
    show Presentation.straight.passWord w (p + g.bot - g.top) = _
    rw [ih h.2 (by omega)]
    exact congrArg some (by omega)

/-- A cap on the left of a string moves it two places to the right and a cup on its left moves
it two places to the left; a cup or a box that holds the string stops it; a box on its left or
on its right leaves its position. -/
theorem pass_examples {k : ℕ} (x : L (k + 1)) :
    Presentation.straight.pass (Slice.cap 0 : Slice L) 0 = some 2 ∧
      Presentation.straight.pass (Slice.cup 0 : Slice L) 2 = some 0 ∧
      Presentation.straight.pass (Slice.cup 0 : Slice L) 1 = none ∧
      Presentation.straight.pass (Slice.box 0 x) k = none ∧
      Presentation.straight.pass (Slice.box 0 x) (k + 1) = some (k + 1) ∧
      Presentation.straight.pass (Slice.box 1 x) 0 = some 0 := by
  refine ⟨rfl, rfl, rfl, ?_, ?_, rfl⟩
  · show (if k < 0 then some k else
      if 0 + (k + 1) ≤ k then some (k + (k + 1) - (k + 1)) else none) = none
    rw [if_neg (Nat.not_lt_zero k), if_neg (by omega)]
  · show (if k + 1 < 0 then some (k + 1) else
      if 0 + (k + 1) ≤ k + 1 then some (k + 1 + (k + 1) - (k + 1)) else none) = some (k + 1)
    rw [if_neg (Nat.not_lt_zero _), if_pos (by omega), Nat.add_sub_cancel]

/-- A closed loop on the left of a string, or on its right, leaves the string straight; a cup
and a cap on the string and its neighbour do not. -/
theorem passWord_examples :
    Presentation.straight.passWord [(Slice.cap 0 : Slice L), Slice.cup 0] 0 = some 0 ∧
      Presentation.straight.passWord [(Slice.cap 1 : Slice L), Slice.cup 1] 0 = some 0 ∧
      Presentation.straight.passWord [(Slice.cup 0 : Slice L), Slice.cap 0] 0 = none ∧
      Presentation.straight.passWord [(Slice.cup 0 : Slice L), Slice.cap 0] 1 = none ∧
      Presentation.straight.passWord [(Slice.cup 0 : Slice L), Slice.cap 0] 2 = some 2 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The tangles with no string required to be straight span everything. -/
theorem straight_zero (Φ : Presentation K L P incl) (k : ℕ) : Φ.straight 0 k = ⊤ := by
  refine Algebra.eq_top_iff.mpr fun y => ?_
  have hy : y ∈ Submodule.span K (Set.range fun T : TangleB L false k k =>
      Φ.toFun k (MonoidAlgebra.of K _ T)) := by rw [span_range_toFun]; exact Submodule.mem_top
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨T, rfl⟩ := hy
    obtain ⟨w, hw⟩ := T
    exact Algebra.subset_adjoin ⟨w, hw, fun p hp => absurd hp (Nat.not_lt_zero p), rfl⟩
  | zero => exact Subalgebra.zero_mem _
  | add a b _ _ ha hb => exact Subalgebra.add_mem _ ha hb
  | smul c a _ ha => exact Subalgebra.smul_mem _ ha c

/-- Requiring more strings to be straight gives a smaller subalgebra. -/
theorem straight_antitone (Φ : Presentation K L P incl) {j j' : ℕ} (h : j ≤ j') (k : ℕ) :
    Φ.straight j' k ≤ Φ.straight j k := by
  refine Algebra.adjoin_mono ?_
  rintro y ⟨w, hw, hpass, rfl⟩
  exact ⟨w, hw, fun p hp => hpass p (lt_of_lt_of_le hp h), rfl⟩

/-- The image of a tangle made of slices on the right of the first `j` strings lies in the
subalgebra of the tangles whose first `j` strings are straight. -/
theorem toFun_mem_straight_of_le_pos (Φ : Presentation K L P incl) {j k : ℕ}
    {w : List (Slice L)} (h : Valid false k w k) (hpos : ∀ g ∈ w, j ≤ g.pos) :
    Φ.toFun k (MonoidAlgebra.of K _ (TangleB.ofWord w h)) ∈ Φ.straight j k :=
  Algebra.subset_adjoin ⟨w, h, fun _ hp =>
    passWord_of_lt_pos fun g hg => lt_of_lt_of_le hp (hpos g hg), rfl⟩

/-- The image of a closed network, put on the left of a string, lies in the subalgebra of the
tangles on one string whose string is straight: closed networks may lie on either side of the
straight strings. -/
theorem toFun_addStrand_mem_straight (Φ : Presentation K L P incl) (N : TangleB L false 0 0) :
    Φ.toFun 1 (MonoidAlgebra.of K _ N.addStrand) ∈ Φ.straight 1 1 := by
  obtain ⟨w, hw⟩ := N
  refine Algebra.subset_adjoin ⟨w, hw.add_right 1, fun p hp => ?_, rfl⟩
  obtain rfl : p = 0 := Nat.lt_one_iff.mp hp
  exact passWord_of_le hw (Nat.le_refl 0)

/-- When more strings are required to be straight than there are, only the strings that there
are are constrained. -/
theorem straight_of_le (Φ : Presentation K L P incl) {j k : ℕ} (h : k ≤ j) :
    Φ.straight j k = Φ.straight k k := by
  refine le_antisymm (straight_antitone Φ h k) (Algebra.adjoin_mono ?_)
  rintro y ⟨w, hw, hpass, rfl⟩
  refine ⟨w, hw, fun p _ => ?_, rfl⟩
  by_cases hpk : p < k
  · exact hpass p hpk
  · rw [passWord_of_le hw (not_lt.mp hpk), Nat.add_sub_cancel]

/-- The subalgebra of the tangles whose first strings are straight is the linear span of their
images: these images contain the unit and are closed under products. -/
theorem straight_toSubmodule (Φ : Presentation K L P incl) (j k : ℕ) :
    Subalgebra.toSubmodule (Φ.straight j k) =
      Submodule.span K {y | ∃ (w : List (Slice L)) (h : Valid false k w k),
        (∀ p < j, Presentation.straight.passWord w p = some p) ∧
          Φ.toFun k (MonoidAlgebra.of K _ (TangleB.ofWord w h)) = y} := by
  have hS : ∀ y ∈ Submonoid.closure {y | ∃ (w : List (Slice L)) (h : Valid false k w k),
      (∀ p < j, Presentation.straight.passWord w p = some p) ∧
        Φ.toFun k (MonoidAlgebra.of K _ (TangleB.ofWord w h)) = y},
      ∃ (w : List (Slice L)) (h : Valid false k w k),
        (∀ p < j, Presentation.straight.passWord w p = some p) ∧
          Φ.toFun k (MonoidAlgebra.of K _ (TangleB.ofWord w h)) = y := by
    intro y hy
    induction hy using Submonoid.closure_induction with
    | mem y hy => exact hy
    | one => exact ⟨[], rfl, fun _ _ => rfl, map_one _⟩
    | mul a b _ _ ha hb =>
      obtain ⟨w, h, hpass, rfl⟩ := ha
      obtain ⟨w', h', hpass', rfl⟩ := hb
      refine ⟨w ++ w', h.append h', fun p hp => ?_, ?_⟩
      · rw [passWord_append, hpass p hp]
        exact hpass' p hp
      · rw [← map_mul, ← map_mul]
        rfl
  unfold Presentation.straight
  rw [Algebra.adjoin_eq_span]
  exact le_antisymm (Submodule.span_mono hS) (Submodule.span_mono Submonoid.subset_closure)

end General

/-! ### The partition function -/

section PartitionFunction

universe u v w

variable {K : Type w} [CommRing K] {L : ℕ → Type u} {P : ℕ → Type v} [∀ k, Ring (P k)]
  [∀ k, Algebra K (P k)] {incl : ∀ k, P k →ₐ[K] P (k + 1)}

/-- When the scalars embed into the closed networks, the partition function of a combination of
networks with unshaded outer region whose image is the scalar `c` is `c`: the scalar in its
definition is unique. -/
theorem partitionFunction_false_eq (Φ : Presentation K L P incl)
    (hinj : Function.Injective (algebraMap K (P 0))) (x : MonoidAlgebra K (TangleB L false 0 0))
    (c : K) (h : Φ.toFun 0 x = algebraMap K (P 0) c) : Φ.partitionFunction false x = c := by
  have hex : ∃! c : K, algebraMap K (P 0) c = Φ.toFun 0 x :=
    ⟨c, h.symm, fun d hd => hinj (hd.trans h)⟩
  rw [Presentation.partitionFunction, dif_pos hex]
  exact hinj (hex.exists.choose_spec.trans h)

/-- When the scalars embed into the level of one string, the partition function of a combination
of networks with shaded outer region whose image, on the right of a straight string, is the
scalar `c`, is `c`. -/
theorem partitionFunction_true_eq (Φ : Presentation K L P incl)
    (hinj : Function.Injective (algebraMap K (P 1))) (x : MonoidAlgebra K (TangleB L true 0 0))
    (c : K)
    (h : Φ.toFun 1 (MonoidAlgebra.mapDomain TangleB.addStrandLeft x) = algebraMap K (P 1) c) :
    Φ.partitionFunction true x = c := by
  have hex : ∃! c : K, algebraMap K (P 1) c =
      Φ.toFun 1 (MonoidAlgebra.mapDomain TangleB.addStrandLeft x) :=
    ⟨c, h.symm, fun d hd => hinj (hd.trans h)⟩
  rw [Presentation.partitionFunction, dif_pos hex]
  exact hinj (hex.exists.choose_spec.trans h)

/-- When the scalars do not embed into the closed networks no scalar is singled out, and the
partition function is zero. -/
theorem partitionFunction_false_eq_zero (Φ : Presentation K L P incl)
    (hinj : ¬ Function.Injective (algebraMap K (P 0))) (x : MonoidAlgebra K (TangleB L false 0 0)) :
    Φ.partitionFunction false x = 0 := by
  have hex : ¬ ∃! c : K, algebraMap K (P 0) c = Φ.toFun 0 x := by
    rintro ⟨c, hc, huniq⟩
    refine hinj fun a b hab => ?_
    have h1 : algebraMap K (P 0) (c + (a - b)) = Φ.toFun 0 x := by
      rw [map_add, map_sub, hab, sub_self, add_zero, hc]
    have h2 := huniq _ h1
    exact sub_eq_zero.mp (add_eq_left.mp h2)
  rw [Presentation.partitionFunction, dif_neg hex]

/-- The empty network has partition function one. -/
theorem partitionFunction_false_one (Φ : Presentation K L P incl)
    (hinj : Function.Injective (algebraMap K (P 0))) : Φ.partitionFunction false 1 = 1 :=
  partitionFunction_false_eq Φ hinj 1 1 (by rw [map_one, map_one])

/-- Adding a string on the left of tangles is compatible with stacking. -/
theorem addStrandLeft_mul {s : Bool} {k : ℕ} (T T' : TangleB L s k k) :
    (T * T').addStrandLeft = T.addStrandLeft * T'.addStrandLeft := by
  obtain ⟨w, hw⟩ := T
  obtain ⟨w', hw'⟩ := T'
  exact congrArg (Quot.mk _) (Subtype.ext List.map_append)

/-- The empty network with shaded outer region has partition function one. -/
theorem partitionFunction_true_one (Φ : Presentation K L P incl)
    (hinj : Function.Injective (algebraMap K (P 1))) : Φ.partitionFunction true 1 = 1 := by
  refine partitionFunction_true_eq Φ hinj 1 1 ?_
  have e : MonoidAlgebra.mapDomain (TangleB.addStrandLeft (L := L) (s := true) (a := 0) (b := 0))
      (1 : MonoidAlgebra K (TangleB L true 0 0)) = 1 := by
    rw [MonoidAlgebra.one_def, MonoidAlgebra.mapDomain_single]
    rfl
  rw [e, map_one, map_one]

/-- A closed loop is the closure of a straight string around the right, and also its closure
around the left. -/
theorem closeLeft_one (s : Bool) :
    TangleB.closeLeft (1 : TangleB L s 1 1) = TangleB.closeRight (1 : TangleB L (!s) 1 1) :=
  rfl

/-- In a spherical presentation the two closed loops, with unshaded and with shaded outer
region, have the same partition function. -/
theorem IsSpherical.loop_eq {Φ : Presentation K L P incl} (h : Φ.IsSpherical) :
    Φ.partitionFunction false
        (MonoidAlgebra.of K _ (TangleB.closeRight (1 : TangleB L false 1 1))) =
      Φ.partitionFunction true
        (MonoidAlgebra.of K _ (TangleB.closeRight (1 : TangleB L true 1 1))) :=
  h false 1

end PartitionFunction

/-! ### Planar algebras -/

section Planar

universe u v w

variable {K : Type w} [Field K] {L : ℕ → Type u} {P : ℕ → Type v} [∀ k, Ring (P k)]
  [∀ k, Algebra K (P k)] {incl : ∀ k, P k →ₐ[K] P (k + 1)}

/-- In a planar algebra every combination of closed networks with unshaded outer region is a
scalar. -/
theorem IsPlanar.exists_algebraMap_eq_false {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar)
    (x : MonoidAlgebra K (TangleB L false 0 0)) : ∃ c : K, algebraMap K (P 0) c = Φ.toFun 0 x := by
  have : Nontrivial (P 0) :=
    Module.nontrivial_of_finrank_pos (R := K) (by rw [hΦ.1]; exact Nat.one_pos)
  have h1 : (⊥ : Subalgebra K (P 0)) = ⊤ := Subalgebra.bot_eq_top_of_finrank_eq_one hΦ.1
  have h2 : Φ.toFun 0 x ∈ (⊥ : Subalgebra K (P 0)) := by rw [h1]; exact Algebra.mem_top
  exact Algebra.mem_bot.mp h2

/-- In a planar algebra the images of the tangles on one string whose string is straight are
scalars. -/
theorem IsPlanar.straight_one_one {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar) :
    Φ.straight 1 1 = ⊥ :=
  Subalgebra.eq_bot_of_finrank_one hΦ.2.1

/-- The image of a combination of closed networks, put on the right of a straight string, lies
in the part of the level of one string where the string is straight. -/
theorem toFun_addStrandLeft_mem_straight (Φ : Presentation K L P incl)
    (x : MonoidAlgebra K (TangleB L true 0 0)) :
    Φ.toFun 1 (MonoidAlgebra.mapDomain TangleB.addStrandLeft x) ∈ Φ.straight 1 1 := by
  induction x using MonoidAlgebra.induction_linear with
  | zero =>
    rw [MonoidAlgebra.mapDomain_zero, map_zero]
    exact Subalgebra.zero_mem _
  | add f g hf hg =>
    rw [MonoidAlgebra.mapDomain_add, map_add]
    exact Subalgebra.add_mem _ hf hg
  | single T c =>
    have e : ∀ S : TangleB L false 1 1,
        MonoidAlgebra.single S c = c • MonoidAlgebra.of K (TangleB L false 1 1) S := by
      intro S
      rw [MonoidAlgebra.of_apply, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [MonoidAlgebra.mapDomain_single, e, map_smul]
    refine Subalgebra.smul_mem _ ?_ c
    obtain ⟨w, hw⟩ := T
    refine toFun_mem_straight_of_le_pos Φ (hw.shift_left 1) fun g hg => ?_
    obtain ⟨g', -, rfl⟩ := List.mem_map.mp hg
    rw [Slice.pos_shift]
    exact Nat.le_add_right 1 _

/-- In a planar algebra every combination of closed networks with shaded outer region, put on
the right of a straight string, is a scalar. -/
theorem IsPlanar.exists_algebraMap_eq_true {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar)
    (x : MonoidAlgebra K (TangleB L true 0 0)) :
    ∃ c : K, algebraMap K (P 1) c =
      Φ.toFun 1 (MonoidAlgebra.mapDomain TangleB.addStrandLeft x) := by
  have h := toFun_addStrandLeft_mem_straight Φ x
  rw [IsPlanar.straight_one_one hΦ] at h
  exact Algebra.mem_bot.mp h

/-- In a planar algebra the scalars embed into the closed networks. -/
theorem IsPlanar.algebraMap_injective_zero {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar) :
    Function.Injective (algebraMap K (P 0)) := by
  have : Nontrivial (P 0) :=
    Module.nontrivial_of_finrank_pos (R := K) (by rw [hΦ.1]; exact Nat.one_pos)
  exact (algebraMap K (P 0)).injective

/-- In a planar algebra the scalars embed into the level of one string. -/
theorem IsPlanar.algebraMap_injective_one {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar) :
    Function.Injective (algebraMap K (P 1)) := by
  have : Nontrivial (P 1) := nontrivial_of_ne _ _ hΦ.2.2.2
  exact (algebraMap K (P 1)).injective

/-- In a planar algebra the image of a combination of closed networks with unshaded outer region
is its partition function times the unit. -/
theorem IsPlanar.toFun_zero {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar)
    (x : MonoidAlgebra K (TangleB L false 0 0)) :
    Φ.toFun 0 x = algebraMap K (P 0) (Φ.partitionFunction false x) := by
  obtain ⟨c, hc⟩ := IsPlanar.exists_algebraMap_eq_false hΦ x
  rw [partitionFunction_false_eq Φ (IsPlanar.algebraMap_injective_zero hΦ) x c hc.symm, hc]

/-- In a planar algebra the image of a combination of closed networks with shaded outer region,
put on the right of a straight string, is its partition function times the unit. -/
theorem IsPlanar.toFun_one {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar)
    (x : MonoidAlgebra K (TangleB L true 0 0)) :
    Φ.toFun 1 (MonoidAlgebra.mapDomain TangleB.addStrandLeft x) =
      algebraMap K (P 1) (Φ.partitionFunction true x) := by
  obtain ⟨c, hc⟩ := IsPlanar.exists_algebraMap_eq_true hΦ x
  rw [partitionFunction_true_eq Φ (IsPlanar.algebraMap_injective_one hΦ) x c hc.symm, hc]

/-- The partition function of a planar algebra is additive. -/
theorem IsPlanar.partitionFunction_add {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar) (s : Bool)
    (x y : MonoidAlgebra K (TangleB L s 0 0)) :
    Φ.partitionFunction s (x + y) = Φ.partitionFunction s x + Φ.partitionFunction s y := by
  cases s
  · refine partitionFunction_false_eq Φ (IsPlanar.algebraMap_injective_zero hΦ) _ _ ?_
    rw [map_add, map_add, IsPlanar.toFun_zero hΦ x, IsPlanar.toFun_zero hΦ y]
  · refine partitionFunction_true_eq Φ (IsPlanar.algebraMap_injective_one hΦ) _ _ ?_
    rw [MonoidAlgebra.mapDomain_add, map_add, map_add, IsPlanar.toFun_one hΦ x,
      IsPlanar.toFun_one hΦ y]

/-- The partition function of a planar algebra commutes with multiplication by scalars. -/
theorem IsPlanar.partitionFunction_smul {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar) (s : Bool)
    (c : K) (x : MonoidAlgebra K (TangleB L s 0 0)) :
    Φ.partitionFunction s (c • x) = c * Φ.partitionFunction s x := by
  cases s
  · refine partitionFunction_false_eq Φ (IsPlanar.algebraMap_injective_zero hΦ) _ _ ?_
    rw [map_smul, map_mul, IsPlanar.toFun_zero hΦ x, Algebra.smul_def]
  · refine partitionFunction_true_eq Φ (IsPlanar.algebraMap_injective_one hΦ) _ _ ?_
    rw [MonoidAlgebra.mapDomain_smul, map_smul, map_mul, IsPlanar.toFun_one hΦ x,
      Algebra.smul_def]

/-- The partition function of a planar algebra is multiplicative: two networks one above the
other have the product of their values. -/
theorem IsPlanar.partitionFunction_mul {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar) (s : Bool)
    (x y : MonoidAlgebra K (TangleB L s 0 0)) :
    Φ.partitionFunction s (x * y) = Φ.partitionFunction s x * Φ.partitionFunction s y := by
  cases s
  · refine partitionFunction_false_eq Φ (IsPlanar.algebraMap_injective_zero hΦ) _ _ ?_
    rw [map_mul, map_mul, IsPlanar.toFun_zero hΦ x, IsPlanar.toFun_zero hΦ y]
  · refine partitionFunction_true_eq Φ (IsPlanar.algebraMap_injective_one hΦ) _ _ ?_
    have e : MonoidAlgebra.mapDomain TangleB.addStrandLeft (x * y) =
        MonoidAlgebra.mapDomain TangleB.addStrandLeft x *
          MonoidAlgebra.mapDomain TangleB.addStrandLeft y :=
      MonoidAlgebra.mapDomain_mul
        (⟨TangleB.addStrandLeft, addStrandLeft_mul⟩ :
          TangleB L true 0 0 →ₙ* TangleB L false 1 1) x y
    rw [e, map_mul, map_mul, IsPlanar.toFun_one hΦ x, IsPlanar.toFun_one hΦ y]

/-- The empty network of a planar algebra has partition function one, for both shadings. -/
theorem IsPlanar.partitionFunction_one {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar) (s : Bool) :
    Φ.partitionFunction s 1 = 1 := by
  cases s
  · exact partitionFunction_false_one Φ (IsPlanar.algebraMap_injective_zero hΦ)
  · exact partitionFunction_true_one Φ (IsPlanar.algebraMap_injective_one hΦ)

/-- The two loop parameters of a planar algebra, the values of the partition function on a
closed loop with unshaded and with shaded outer region, are not zero. -/
theorem IsPlanar.partitionFunction_loop_ne_zero {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar)
    (s : Bool) :
    Φ.partitionFunction s
      (MonoidAlgebra.of K _ (TangleB.closeRight (1 : TangleB L s 1 1))) ≠ 0 := by
  intro h
  cases s
  · have h1 := IsPlanar.toFun_zero hΦ (MonoidAlgebra.of K _ (TangleB.closeRight 1))
    rw [h, map_zero] at h1
    exact hΦ.2.2.1 h1
  · have h1 := IsPlanar.toFun_one hΦ (MonoidAlgebra.of K _ (TangleB.closeRight 1))
    rw [h, map_zero, MonoidAlgebra.of_apply, MonoidAlgebra.mapDomain_single] at h1
    exact hΦ.2.2.2 h1

/-- In a planar algebra a closed network with unshaded outer region may be taken out of any
tangle as a scalar, its partition function: the partition function is multiplicative. -/
theorem IsPlanar.toFun_act_network {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar) {k : ℕ}
    (A : AnnularTangle L 0 k) (x : MonoidAlgebra K (TangleB L false 0 0)) :
    Φ.toFun k (MonoidAlgebra.mapDomain A.act x) =
      Φ.partitionFunction false x • Φ.toFun k (MonoidAlgebra.of K _ (A.act 1)) := by
  have h : Φ.toFun 0 x = Φ.toFun 0 (Φ.partitionFunction false x • 1) := by
    rw [map_smul, map_one, IsPlanar.toFun_zero hΦ x, Algebra.algebraMap_eq_smul_one]
  rw [toFun_act_congr Φ A _ _ h, MonoidAlgebra.mapDomain_smul, map_smul, MonoidAlgebra.one_def,
    MonoidAlgebra.mapDomain_single]
  rfl

/-- In a planar algebra a closed network with shaded outer region, on the right of a string, may
be taken out of any tangle as a scalar, its partition function. -/
theorem IsPlanar.toFun_act_network_shaded {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar) {k : ℕ}
    (A : AnnularTangle L 1 k) (x : MonoidAlgebra K (TangleB L true 0 0)) :
    Φ.toFun k (MonoidAlgebra.mapDomain A.act (MonoidAlgebra.mapDomain TangleB.addStrandLeft x)) =
      Φ.partitionFunction true x • Φ.toFun k (MonoidAlgebra.of K _ (A.act 1)) := by
  have h : Φ.toFun 1 (MonoidAlgebra.mapDomain TangleB.addStrandLeft x) =
      Φ.toFun 1 (Φ.partitionFunction true x • 1) := by
    rw [map_smul, map_one, IsPlanar.toFun_one hΦ x, Algebra.algebraMap_eq_smul_one]
  rw [toFun_act_congr Φ A _ _ h, MonoidAlgebra.mapDomain_smul, map_smul, MonoidAlgebra.one_def,
    MonoidAlgebra.mapDomain_single]
  rfl

end Planar

/-! ### Spherical presentations -/

section Spherical

universe u v w

variable {K : Type w} [CommRing K] {L : ℕ → Type u} {P : ℕ → Type v} [∀ k, Ring (P k)]
  [∀ k, Algebra K (P k)] {incl : ∀ k, P k →ₐ[K] P (k + 1)}

/-- Closing the last string around the right and the first string around the left can be done
in either order. -/
theorem closeLeft_closeRight {s : Bool} {a b : ℕ} (T : TangleB L s (a + 2) (b + 2)) :
    T.closeRight.closeLeft = T.closeLeft.closeRight := by
  obtain ⟨w, hw⟩ := T
  obtain ⟨hl, el⟩ : ∃ hv : Valid (!s) a (Slice.cap 0 ::
      ((Slice.cap (a + 1) :: (w ++ [Slice.cup (b + 1)])).map (Slice.shift 1) ++ [Slice.cup 0])) b,
      TangleB.closeLeft (TangleB.closeRight (Quot.mk _ ⟨w, hw⟩ : TangleB L s (a + 2) (b + 2))) =
        TangleB.ofWord _ hv := ⟨_, rfl⟩
  obtain ⟨hr, er⟩ : ∃ hv : Valid (!s) a (Slice.cap a ::
      ((Slice.cap 0 :: (w.map (Slice.shift 1) ++ [Slice.cup 0])) ++ [Slice.cup b])) b,
      TangleB.closeRight (TangleB.closeLeft (Quot.mk _ ⟨w, hw⟩ : TangleB L s (a + 2) (b + 2))) =
        TangleB.ofWord _ hv := ⟨_, rfl⟩
  rw [el, er]
  have e1 : (Slice.cap 0 :: ((Slice.cap (a + 1) :: (w ++ [Slice.cup (b + 1)])).map
      (Slice.shift 1) ++ [Slice.cup 0]) : List (Slice L)) =
      [] ++ [Slice.cap 0, Slice.cap (0 + 2 + a)] ++
        (w.map (Slice.shift 1) ++ [Slice.cup (0 + 2 + b), Slice.cup 0]) := by
    have ea : (1 + (a + 1) : ℕ) = 0 + 2 + a := by omega
    have eb : (1 + (b + 1) : ℕ) = 0 + 2 + b := by omega
    simp [Slice.shift_cap, Slice.shift_cup, ea, eb]
  have e3 : (Slice.cap a :: ((Slice.cap 0 :: (w.map (Slice.shift 1) ++ [Slice.cup 0])) ++
      [Slice.cup b]) : List (Slice L)) =
      ([Slice.cap (0 + 0 + a), Slice.cap 0] ++ w.map (Slice.shift 1)) ++
        [Slice.cup 0, Slice.cup (0 + 0 + b)] ++ [] := by simp
  refine IsotopicB.ofWord_eq ?_ hl hr
  rw [e1] at hl ⊢
  rw [e3] at hr ⊢
  have i1 := IsotopicB.of_exchange (l' := [Slice.cap (0 + 0 + a), Slice.cap 0])
    ⟨Slice.cap 0, Sum.inl true, a, rfl, rfl⟩ hl
  have i2 := IsotopicB.of_exchange (l' := [Slice.cup (0 + 2 + b), Slice.cup 0])
    ⟨Slice.cup 0, Sum.inl false, b, rfl, rfl⟩ hr
  have e2 : ([] ++ [Slice.cap (0 + 0 + a), Slice.cap 0] ++
      (w.map (Slice.shift 1) ++ [Slice.cup (0 + 2 + b), Slice.cup 0]) : List (Slice L)) =
      ([Slice.cap (0 + 0 + a), Slice.cap 0] ++ w.map (Slice.shift 1)) ++
        [Slice.cup (0 + 2 + b), Slice.cup 0] ++ [] := by simp
  rw [e2] at i1
  exact Relation.EqvGen.trans _ _ _ i1 (Relation.EqvGen.symm _ _ i2)

/-- In a spherical presentation the closing string of the first string of a tangle may be moved
from the right of the tangle to its left, the other strings staying closed around the right. -/
theorem IsSpherical.partitionFunction_closure_closeLeft {Φ : Presentation K L P incl}
    (h : Φ.IsSpherical) (k : ℕ) (s : Bool) (T : TangleB L s (k + 1) (k + 1)) :
    Φ.partitionFunction s (MonoidAlgebra.of K _ (TangleB.closure (k + 1) T)) =
      Φ.partitionFunction (!s) (MonoidAlgebra.of K _ (TangleB.closure k T.closeLeft)) := by
  induction k with
  | zero => exact h s T
  | succ k ih =>
    have e : TangleB.closure (k + 1) T.closeLeft = TangleB.closure k T.closeRight.closeLeft := by
      rw [closeLeft_closeRight]
      rfl
    rw [e]
    exact ih T.closeRight

theorem shade_not (s : Bool) (k : ℕ) : shade (!s) k = !shade s k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (fun c => !c) ih

/-- The partition function of a closed network depends only on its list of slices and on the
shading of its outer region. -/
theorem partitionFunction_ofWord_congr (Φ : Presentation K L P incl) {s s' : Bool} (hs : s = s')
    {w w' : List (Slice L)} (hww : w = w') (hw : Valid s 0 w 0) (hw' : Valid s' 0 w' 0) :
    Φ.partitionFunction s (MonoidAlgebra.of K _ (TangleB.ofWord w hw)) =
      Φ.partitionFunction s' (MonoidAlgebra.of K _ (TangleB.ofWord w' hw')) := by
  subst hs
  subst hww
  rfl

/-- In a spherical presentation the two closures of a tangle, all strings around the right and
all strings around the left, have the same partition function: the right and the left trace
agree. -/
theorem IsSpherical.partitionFunction_closure_eq_closureLeft {Φ : Presentation K L P incl}
    (h : Φ.IsSpherical) (k : ℕ) (s : Bool) (T : TangleB L s k k) :
    Φ.partitionFunction s (MonoidAlgebra.of K _ (TangleB.closure k T)) =
      Φ.partitionFunction (shade s k) (MonoidAlgebra.of K _ (TangleB.closureLeft k T)) := by
  induction k generalizing s with
  | zero =>
    obtain ⟨w, hw⟩ := T
    obtain ⟨hv, e⟩ : ∃ hv : Valid s 0 ((List.range 0).map Slice.cap ++
        (w.map (Slice.shift 0) ++ (List.range 0).reverse.map Slice.cup)) 0,
        TangleB.closureLeft 0 (Quot.mk _ ⟨w, hw⟩ : TangleB L s 0 0) = TangleB.ofWord _ hv :=
      ⟨_, rfl⟩
    rw [e]
    refine partitionFunction_ofWord_congr Φ rfl ?_ hw hv
    have e0 : ∀ g : Slice L, g.shift 0 = g := by
      rintro ⟨i, t⟩
      show (0 + i, t) = (i, t)
      rw [Nat.zero_add]
    have e1 : w.map (Slice.shift 0) = w :=
      (List.map_congr_left fun g _ => e0 g).trans (List.map_id' w)
    simp [e1]
  | succ k ih =>
    rw [IsSpherical.partitionFunction_closure_closeLeft h k s T, ih (!s) T.closeLeft]
    obtain ⟨w, hw⟩ := T
    obtain ⟨hv, e⟩ : ∃ hv : Valid (shade (!s) k) 0 ((List.range k).map Slice.cap ++
        ((Slice.cap 0 :: (w.map (Slice.shift 1) ++ [Slice.cup 0])).map (Slice.shift k) ++
          (List.range k).reverse.map Slice.cup)) 0,
        TangleB.closureLeft k
          (TangleB.closeLeft (Quot.mk _ ⟨w, hw⟩ : TangleB L s (k + 1) (k + 1))) =
          TangleB.ofWord _ hv := ⟨_, rfl⟩
    obtain ⟨hv', e'⟩ : ∃ hv : Valid (shade s (k + 1)) 0 ((List.range (k + 1)).map Slice.cap ++
        (w.map (Slice.shift (k + 1)) ++ (List.range (k + 1)).reverse.map Slice.cup)) 0,
        TangleB.closureLeft (k + 1) (Quot.mk _ ⟨w, hw⟩ : TangleB L s (k + 1) (k + 1)) =
          TangleB.ofWord _ hv := ⟨_, rfl⟩
    rw [e, e']
    refine partitionFunction_ofWord_congr Φ (shade_not s k) ?_ hv hv'
    have e1 : ∀ g : Slice L, (g.shift 1).shift k = g.shift (k + 1) := by
      rintro ⟨i, t⟩
      show (k + (1 + i), t) = (k + 1 + i, t)
      rw [Nat.add_assoc]
    simp [List.range_succ, Slice.shift_cap, Slice.shift_cup, e1]

/-- A presentation is spherical if and only if the two closures of every tangle, on any number
of strings and with either shading, all strings around the right and all strings around the
left, have the same partition function: the partition function does not see on which side of a
tangle its closing strings pass. -/
theorem isSpherical_iff_closure_eq_closureLeft (Φ : Presentation K L P incl) :
    Φ.IsSpherical ↔ ∀ (k : ℕ) (s : Bool) (T : TangleB L s k k),
      Φ.partitionFunction s (MonoidAlgebra.of K _ (TangleB.closure k T)) =
        Φ.partitionFunction (shade s k) (MonoidAlgebra.of K _ (TangleB.closureLeft k T)) := by
  refine ⟨fun h k s T => IsSpherical.partitionFunction_closure_eq_closureLeft h k s T,
    fun h s T => ?_⟩
  have e : (TangleB.closureLeft 1 T : TangleB L (!s) 0 0) = T.closeLeft := by
    obtain ⟨w, hw⟩ := T
    rfl
  exact (h 1 s T).trans
    (congrArg (fun X : TangleB L (!s) 0 0 => Φ.partitionFunction (!s) (MonoidAlgebra.of K _ X)) e)

/-- Annular tangles act on a presented algebra: surrounding by an annular tangle induces a
linear map between its levels. -/
theorem exists_annular_map (Φ : Presentation K L P incl) {j k : ℕ} (A : AnnularTangle L j k) :
    ∃ π : P j →ₗ[K] P k, ∀ x : MonoidAlgebra K (TangleB L false j j),
      π (Φ.toFun j x) = Φ.toFun k (MonoidAlgebra.mapDomain A.act x) := by
  let m : MonoidAlgebra K (TangleB L false j j) →ₗ[K] P k :=
    { toFun := fun x => Φ.toFun k (MonoidAlgebra.mapDomain A.act x)
      map_add' := fun x y => by rw [MonoidAlgebra.mapDomain_add, map_add]
      map_smul' := fun c x => by rw [MonoidAlgebra.mapDomain_smul, map_smul]; rfl }
  have hker : LinearMap.ker (Φ.toFun j).toLinearMap ≤ LinearMap.ker m := fun x hx =>
    Φ.annular j k A x hx
  refine ⟨((LinearMap.ker (Φ.toFun j).toLinearMap).liftQ m hker) ∘ₗ
    ((Φ.toFun j).toLinearMap.quotKerEquivOfSurjective (Φ.surjective j)).symm.toLinearMap,
    fun x => ?_⟩
  have e : ((Φ.toFun j).toLinearMap.quotKerEquivOfSurjective (Φ.surjective j)).symm
      (Φ.toFun j x) = Submodule.Quotient.mk x := by
    rw [LinearEquiv.symm_apply_eq]
    rfl
  show (LinearMap.ker (Φ.toFun j).toLinearMap).liftQ m hker
    (((Φ.toFun j).toLinearMap.quotKerEquivOfSurjective (Φ.surjective j)).symm (Φ.toFun j x)) = _
  rw [e]
  rfl

/-- The planar operations with two inputs are well defined on a presented algebra (Jones,
Proposition 1.13, for two inputs at separated heights): when two pairs of combinations have the
same images, so do the products of what two annular tangles make of them. -/
theorem toFun_act_mul_act_congr (Φ : Presentation K L P incl) {i j k : ℕ}
    (A : AnnularTangle L i k) (B : AnnularTangle L j k)
    {x x' : MonoidAlgebra K (TangleB L false i i)} {y y' : MonoidAlgebra K (TangleB L false j j)}
    (hx : Φ.toFun i x = Φ.toFun i x') (hy : Φ.toFun j y = Φ.toFun j y') :
    Φ.toFun k (MonoidAlgebra.mapDomain A.act x * MonoidAlgebra.mapDomain B.act y) =
      Φ.toFun k (MonoidAlgebra.mapDomain A.act x' * MonoidAlgebra.mapDomain B.act y') := by
  rw [map_mul, map_mul, toFun_act_congr Φ A x x' hx, toFun_act_congr Φ B y y' hy]

/-- Closing the last string is well defined on a presented algebra: it induces a linear map
from each level to the level below, the conditional expectation of the source up to the loop
parameter. -/
theorem exists_closeRight_map (Φ : Presentation K L P incl) (k : ℕ) :
    ∃ E : P (k + 1) →ₗ[K] P k, ∀ x : MonoidAlgebra K (TangleB L false (k + 1) (k + 1)),
      E (Φ.toFun (k + 1) x) = Φ.toFun k (MonoidAlgebra.mapDomain TangleB.closeRight x) := by
  obtain ⟨A, hA⟩ := AnnularTangle.exists_act_eq_closeRight (L := L) k
  obtain ⟨π, hπ⟩ := exists_annular_map Φ A
  refine ⟨π, fun x => ?_⟩
  rw [hπ, show A.act = TangleB.closeRight from funext hA]

end Spherical

/-! ### Tangles with several boxes and maps of labels -/

section Operations

universe u v w

variable {K : Type w} [CommRing K] {L : ℕ → Type u} {P : ℕ → Type v} [∀ k, Ring (P k)]
  [∀ k, Algebra K (P k)] {incl : ∀ k, P k →ₐ[K] P (k + 1)}

open Checks.PlanarAlgebra in
/-- **Planar operations with several inputs** (Jones, Proposition 1.13).  Let `T` be a tangle whose
boxes have names, each name being that of one box.  On a presented algebra there is exactly one
multilinear map that takes the elements presented by any labelled tangles `t i`, one for each name,
to the element presented by `T` with these tangles put into its boxes. -/
theorem existsUnique_multilinearMap (Φ : Presentation K L P incl) {ι : Type*} [Finite ι] {j : ι → ℕ}
    {k : ℕ} (T : TangleB (fun m => {i : ι // j i = m}) false k k) (hn : T.labels.Nodup)
    (hT : ∀ i, ⟨j i, i, rfl⟩ ∈ T.labels) :
    ∃! F : MultilinearMap K (fun i => P (j i)) (P k), ∀ w hw, TangleB.ofWord w hw = T →
      ∀ (t : ι → List (Slice L)) (ht : ∀ i, Valid false (j i) (t i) (j i)),
        ∃ h : Valid false k (substitute (fun _ n => t n.1) w) k,
          F (fun i => Φ.toFun (j i) (MonoidAlgebra.of K _ (TangleB.ofWord (t i) (ht i)))) =
            Φ.toFun k (MonoidAlgebra.of K _ (TangleB.ofWord _ h)) :=
  Checks.PlanarAlgebra.existsUnique_multilinearMap Φ T hn hT

/-- A linear map that does to the values of tangles what an annular tangle does to them does the
same to the values of their combinations. -/
theorem apply_eq_mapDomain_act (Θ : ∀ k, MonoidAlgebra K (TangleB L false k k) →ₐ[K] P k) {j k : ℕ}
    (A : AnnularTangle L j k) (F : P j →ₗ[K] P k)
    (hF : ∀ T, F (Θ j (MonoidAlgebra.of K _ T)) = Θ k (MonoidAlgebra.of K _ (A.act T)))
    (x : MonoidAlgebra K (TangleB L false j j)) :
    F (Θ j x) = Θ k (MonoidAlgebra.mapDomain A.act x) := by
  induction x using MonoidAlgebra.induction_on with
  | of T => simpa using hF T
  | add a b ha hb => rw [map_add, map_add, MonoidAlgebra.mapDomain_add, map_add, ha, hb]
  | smul r a ha => rw [map_smul, map_smul, MonoidAlgebra.mapDomain_smul, map_smul, ha]

open Checks.PlanarAlgebra in
/-- **Maps of labels extend** (Jones, Proposition 1.14).  Let `α` be a map from any sets `S` of
labels to the levels of a presented algebra.  There is exactly one homomorphism of filtered algebras
from the formal combinations of tangles on `S` that commutes with the annular tangles without
labelled boxes, takes the box labelled `R` to `α R` and has a kernel stable under all annular
tangles on `S`. -/
theorem existsUnique_extension (Φ : Presentation K L P incl) {S : ℕ → Type*} (α : ∀ k, S k → P k) :
    ∃! Θ : ∀ k, MonoidAlgebra K (TangleB S false k k) →ₐ[K] P k,
      (∀ k T, Θ (k + 1) (MonoidAlgebra.of K _ (TangleB.addStrand T)) =
        incl k (Θ k (MonoidAlgebra.of K _ T))) ∧
      (∀ j k (A : AnnularTangle (fun _ => Empty) j k) x y, Φ.toFun j x = Θ j y →
        Φ.toFun k (MonoidAlgebra.mapDomain (ofEmpty A).act x) =
          Θ k (MonoidAlgebra.mapDomain (ofEmpty A).act y)) ∧
      (∀ k R, Θ k (MonoidAlgebra.of K _ (TangleB.box R)) = α k R) ∧
      ∀ j k (A : AnnularTangle S j k) x,
        Θ j x = 0 → Θ k (MonoidAlgebra.mapDomain A.act x) = 0 := by
  refine (existsUnique_congr fun Θ => and_congr_right' (and_congr_left' ?_)).1
    (Checks.PlanarAlgebra.existsUnique_extension Φ α)
  refine forall₃_congr fun j k A => ⟨fun ⟨F, h, h'⟩ x y hxy => ?_, fun h => ?_⟩
  · rw [← apply_eq_mapDomain_act Φ.toFun _ F h, ← apply_eq_mapDomain_act Θ _ F h', hxy]
  · obtain ⟨F, hF⟩ := exists_annular_map Φ (ofEmpty A)
    refine ⟨F, fun T => by simpa using hF (MonoidAlgebra.of K _ T), fun T => ?_⟩
    obtain ⟨x, hx⟩ := Φ.surjective j (Θ j (MonoidAlgebra.of K _ T))
    rw [← hx, hF, h x _ hx]
    simp

/-- **The annular tangles without labelled boxes suffice.**  Surjective homomorphisms of filtered
algebras from the formal combinations of tangles are a presentation as soon as their kernels are
stable under the annular tangles without labelled boxes. -/
theorem exists_presentation_of_unlabelled
    (Φ : ∀ k, MonoidAlgebra K (TangleB L false k k) →ₐ[K] P k) (hs : ∀ k, Function.Surjective (Φ k))
    (hincl : ∀ k, Function.Injective (incl k))
    (hadd : ∀ (k : ℕ) (T : TangleB L false k k), Φ (k + 1) (MonoidAlgebra.of K _ T.addStrand) =
      incl k (Φ k (MonoidAlgebra.of K _ T)))
    (hann : ∀ (j k : ℕ) (A : AnnularTangle (fun _ => Empty) j k)
      (x : MonoidAlgebra K (TangleB L false j j)), Φ j x = 0 →
        Φ k (MonoidAlgebra.mapDomain (Checks.PlanarAlgebra.ofEmpty A).act x) = 0) :
    ∃ Ψ : Presentation K L P incl, Ψ.toFun = Φ :=
  ⟨⟨Φ, hs, hincl, hadd, fun _ _ A _ hx =>
    Checks.PlanarAlgebra.annular_of_ofEmpty hincl hadd hann A hx⟩, rfl⟩

end Operations

/-! ### Straight strings in the tensor evaluation -/

section TensorCalc

variable {K : Type*} [CommRing K] {I : Type*} [Fintype I] [DecidableEq I] {L : ℕ → Type*}

/-- An operator on one colour, applied below a list of slices at the position of a string that
no slice of the list touches, is the same operator applied above the list at the position of
that string there. -/
theorem wordOp_comp_locAt_of_passWord
    (τ : ∀ k, L k → Matrix (Fin k → I) (Fin k → I) K) {w : List (Slice L)} {p q : ℕ}
    (h : Presentation.straight.passWord w p = some q) {G : W K I →ₗ[K] W K I}
    (hG : MapsDeg G 1 1) :
    wordOp τ w ∘ₗ locAt q 1 G = locAt p 1 G ∘ₗ wordOp τ w := by
  induction w generalizing p with
  | nil =>
    obtain rfl : p = q := Option.some.inj h
    rfl
  | cons g w ih =>
    obtain ⟨r, hr, hw⟩ := Option.bind_eq_some_iff.mp h
    have hg : sliceOp τ g ∘ₗ locAt r 1 G = locAt p 1 G ∘ₗ sliceOp τ g := by
      unfold Presentation.straight.pass at hr
      split_ifs at hr with h1 h2
      · obtain rfl : p = r := Option.some.inj hr
        exact Tensor.sliceOp_comp_locAt_of_lt τ h1 hG
      · obtain rfl : p + g.bot - g.top = r := Option.some.inj hr
        exact Tensor.sliceOp_comp_locAt_of_le τ h2
    rw [wordOp_cons, LinearMap.comp_assoc, ih hw, ← LinearMap.comp_assoc, hg,
      LinearMap.comp_assoc]

end TensorCalc

/-! ### The planar algebra of tensors -/

section Tensor

variable (K : Type*) [CommRing K] (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I]

/-- The planar algebra of tensors on the colours `I`: the matrices on the colourings of `k`
points, with themselves as labels, presented by the tensor evaluation of tangles. -/
noncomputable def tensor :
    Presentation K (fun k => Matrix (Fin k → I) (Fin k → I) K)
      (fun k => Matrix (Fin k → I) (Fin k → I) K) (inclMat K I) where
  toFun := Tensor.toFun fun _ x => x
  surjective := Tensor.toFun_surjective _ fun _ => Function.surjective_id
  incl_injective := inclMat_injective
  map_addStrand := Tensor.toFun_addStrand _
  annular := fun _ _ A x h => Tensor.toFun_annular _ A x h

/-- The presenting maps of the planar algebra of tensors are the tensor evaluation. -/
theorem tensor_toFun_of {k : ℕ}
    (T : TangleB (fun k => Matrix (Fin k → I) (Fin k → I) K) false k k) :
    (tensor K I).toFun k (MonoidAlgebra.of K _ T) = Tensor.eval (fun _ x => x) T :=
  Tensor.toFun_of _ k T

/-- The tensor evaluation of tangles is a presentation of the algebras of matrices: its kernel
is stable under every annular tangle, also under those that close strings. -/
theorem exists_presentation_eval :
    ∃ Φ : Presentation K (fun k => Matrix (Fin k → I) (Fin k → I) K)
      (fun k => Matrix (Fin k → I) (Fin k → I) K) (inclMat K I),
      ∀ (k : ℕ) (T : TangleB (fun k => Matrix (Fin k → I) (Fin k → I) K) false k k),
        Φ.toFun k (MonoidAlgebra.of K _ T) = Tensor.eval (fun _ x => x) T :=
  ⟨tensor K I, fun _ T => tensor_toFun_of K I T⟩

/-- The tangle that is one box presents its label. -/
theorem tensor_toFun_box {k : ℕ} (x : Matrix (Fin k → I) (Fin k → I) K) :
    (tensor K I).toFun k (MonoidAlgebra.of K _ (TangleB.box x)) = x := by
  rw [tensor_toFun_of, Tensor.eval_box]

/-- A closed loop presents the number of colours. -/
theorem tensor_toFun_loop :
    (tensor K I).toFun 0 (MonoidAlgebra.of K _ (TangleB.closeRight 1)) =
      (Fintype.card I : K) • 1 := by
  rw [tensor_toFun_of, Tensor.eval_closeRight_one]

/-- Closing the last string of a box takes the partial trace of its label over the last
point. -/
theorem tensor_toFun_closeRight_box {k : ℕ} (x : Matrix (Fin (k + 1) → I) (Fin (k + 1) → I) K) :
    (tensor K I).toFun k (MonoidAlgebra.of K _ (TangleB.box x).closeRight) = partialTrace x := by
  rw [tensor_toFun_of, Tensor.eval_closeRight, Tensor.eval_box]

/-- The scalars embed into every level of the planar algebra of tensors. -/
theorem tensor_algebraMap_injective (k : ℕ) :
    Function.Injective (algebraMap K (Matrix (Fin k → I) (Fin k → I) K)) := by
  intro c d h
  have h' := congrFun (congrFun h fun _ => Classical.arbitrary I) fun _ => Classical.arbitrary I
  rw [Matrix.algebraMap_matrix_apply, Matrix.algebraMap_matrix_apply, if_pos rfl, if_pos rfl] at h'
  exact h'

/-- The partition function of the planar algebra of tensors is the tensor evaluation of closed
networks, for both shadings. -/
theorem tensor_partitionFunction (s : Bool)
    (x : MonoidAlgebra K (TangleB (fun k => Matrix (Fin k → I) (Fin k → I) K) s 0 0)) :
    (tensor K I).partitionFunction s x = Tensor.Z (fun _ x => x) s x := by
  cases s
  · exact partitionFunction_false_eq _ (tensor_algebraMap_injective K I 0) x _
      (Tensor.toFun_zero _ x)
  · exact partitionFunction_true_eq _ (tensor_algebraMap_injective K I 1) x _
      (Tensor.toFun_one_mapDomain_addStrandLeft _ x)

/-- A closed loop has the number of colours as its partition function, whatever the shading of
the outer region: both loop parameters of the planar algebra of tensors are the number of
colours. -/
theorem tensor_partitionFunction_loop (s : Bool) :
    (tensor K I).partitionFunction s (MonoidAlgebra.of K _ (TangleB.closeRight 1)) =
      Fintype.card I := by
  rw [tensor_partitionFunction, Tensor.Z_of, Tensor.eval_closeRight_one, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul, mul_one]

/-- The partition function of the closure of a tangle around the right is the trace of the
matrix that the tangle presents. -/
theorem tensor_partitionFunction_closure (k : ℕ)
    (T : TangleB (fun k => Matrix (Fin k → I) (Fin k → I) K) false k k) :
    (tensor K I).partitionFunction false (MonoidAlgebra.of K _ (TangleB.closure k T)) =
      Matrix.trace ((tensor K I).toFun k (MonoidAlgebra.of K _ T)) := by
  rw [tensor_partitionFunction, Tensor.Z_of, Tensor.eval_closure, tensor_toFun_of]

/-- The partition function of the closure of a tangle around the left is the trace of the
matrix that the tangle presents, too. -/
theorem tensor_partitionFunction_closureLeft (k : ℕ)
    (T : TangleB (fun k => Matrix (Fin k → I) (Fin k → I) K) false k k) :
    (tensor K I).partitionFunction (shade false k)
        (MonoidAlgebra.of K _ (TangleB.closureLeft k T)) =
      Matrix.trace ((tensor K I).toFun k (MonoidAlgebra.of K _ T)) := by
  rw [tensor_partitionFunction, Tensor.Z_of, Tensor.eval_closureLeft, tensor_toFun_of]

/-- The planar algebra of tensors is spherical. -/
theorem tensor_isSpherical : (tensor K I).IsSpherical := by
  intro s T
  rw [tensor_partitionFunction, tensor_partitionFunction]
  exact Tensor.Z_closeRight_eq_Z_closeLeft _ s T

/-- In the planar algebra of tensors the tangles on one string whose string is straight present
the scalar matrices only. -/
theorem tensor_straight_one_one : (tensor K I).straight 1 1 = ⊥ := by
  refine le_bot_iff.mp (Algebra.adjoin_le ?_)
  rintro y ⟨w, h, hpass, rfl⟩
  obtain ⟨c, hc⟩ := Tensor.eval_eq_smul_one_of_comm (K := K) (I := I) (fun _ x => x) h
    fun N => wordOp_comp_locAt_of_passWord _ (hpass 0 Nat.one_pos) (mapsDeg_matOp N)
  rw [tensor_toFun_of, hc]
  exact Algebra.mem_bot.mpr ⟨c, by rw [Algebra.algebraMap_eq_smul_one]⟩

/-- With two colours, a box on one string whose label is not a scalar matrix is not presented
by tangles whose string is straight. -/
theorem tensor_box_not_mem_straight [Nontrivial K] {p q : I} (hpq : p ≠ q) :
    (tensor K I).toFun 1 (MonoidAlgebra.of K _
      (TangleB.box (Matrix.single (fun _ => p) (fun _ => q) (1 : K)))) ∉
        (tensor K I).straight 1 1 := by
  rw [tensor_straight_one_one, tensor_toFun_box]
  intro h
  obtain ⟨c, hc⟩ := Algebra.mem_bot.mp h
  have hne : (fun _ : Fin 1 => p) ≠ fun _ => q := fun e => hpq (congrFun e 0)
  have h1 := congrFun (congrFun hc fun _ => p) fun _ => q
  rw [Matrix.algebraMap_matrix_apply, if_neg hne, Matrix.single_apply_same] at h1
  exact zero_ne_one h1

omit [Nonempty I] in
/-- The operator that keeps the words whose letter at a given position is a given colour and
kills the others, on the word of a colouring. -/
theorem locAt_proj_wd {k p : ℕ} (hp : p < k) (a : I) (β : Fin k → I) :
    locAt p 1 (matOp (Matrix.single (fun _ : Fin 1 => a) (fun _ : Fin 1 => a) (1 : K)))
        (wd (List.ofFn β)) =
      if a = β ⟨p, hp⟩ then wd (List.ofFn β) else 0 := by
  have hl : p < (List.ofFn β).length := by simpa using hp
  have hsplit : List.ofFn β =
      (List.ofFn β).take p ++ [β ⟨p, hp⟩] ++ (List.ofFn β).drop (p + 1) := by
    conv_lhs => rw [← List.take_append_drop p (List.ofFn β), List.drop_eq_getElem_cons hl]
    simp
  have hone : matOp (Matrix.single (fun _ : Fin 1 => a) (fun _ : Fin 1 => a) (1 : K))
      (wd [β ⟨p, hp⟩]) = if a = β ⟨p, hp⟩ then wd [β ⟨p, hp⟩] else 0 := by
    have e : [β ⟨p, hp⟩] = List.ofFn fun _ : Fin 1 => β ⟨p, hp⟩ := rfl
    rw [e, matOp_wd_ofFn, Finset.sum_eq_single fun _ : Fin 1 => a]
    · by_cases h : a = β ⟨p, hp⟩
      · subst h
        simp
      · have h' : (fun _ : Fin 1 => a) ≠ fun _ => β ⟨p, hp⟩ := fun e => h (congrFun e 0)
        simp [h, h']
    · intro γ _ hγ
      simp [Ne.symm hγ]
    · exact fun h => absurd (Finset.mem_univ _) h
  rw [hsplit, wd_append, wd_append, locAt_mul p 1 _ (wd_mem_Deg' (by simp; omega))
    (wd_mem_Deg' rfl), hone]
  split_ifs <;> simp

/-- In the planar algebra of tensors a tangle whose first strings are straight gives each of
these strings one colour: its matrix has no entry between colourings that differ at one of
them. -/
theorem tensor_straight_apply_eq_zero {j k : ℕ} {y : Matrix (Fin k → I) (Fin k → I) K}
    (hy : y ∈ (tensor K I).straight j k) {α β : Fin k → I} {p : Fin k} (hpj : (p : ℕ) < j)
    (hαβ : α p ≠ β p) : y α β = 0 := by
  induction hy using Algebra.adjoin_induction generalizing α β with
  | mem y hy =>
    obtain ⟨w, h, hpass, rfl⟩ := hy
    rw [tensor_toFun_of, Tensor.eval_ofWord, toMat_apply]
    have hM : MapsDeg (wordOp (fun (_ : ℕ) x => x) w : W K I →ₗ[K] W K I) k k :=
      (Tensor.wf_of_valid h).mapsDeg _
    have key := LinearMap.congr_fun (wordOp_comp_locAt_of_passWord (fun (_ : ℕ) x => x)
      (hpass p hpj)
      (mapsDeg_matOp (Matrix.single (fun _ : Fin 1 => α p) (fun _ : Fin 1 => α p) (1 : K))))
      (wd (List.ofFn β))
    rw [LinearMap.comp_apply, LinearMap.comp_apply, locAt_proj_wd K I p.2, if_neg hαβ, map_zero,
      Deg_expand (hM _ (by simp)), map_sum] at key
    have h1 := congrArg (cf (List.ofFn α)) key
    rw [cf_zero, cf_sum, Finset.sum_eq_single α] at h1
    · rw [map_smul, locAt_proj_wd K I p.2, if_pos rfl, cf_smul, cf_wd_ofFn, if_pos rfl,
        mul_one] at h1
      exact h1.symm
    · intro γ _ hγ
      rw [map_smul, locAt_proj_wd K I p.2, cf_smul]
      split_ifs
      · rw [cf_wd_ofFn, if_neg (Ne.symm hγ), mul_zero]
      · rw [cf_zero, mul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  | algebraMap c =>
    rw [Matrix.algebraMap_matrix_apply, if_neg fun e => hαβ (congrFun e p)]
  | add a b _ _ ha hb => rw [Matrix.add_apply, ha hαβ, hb hαβ, add_zero]
  | mul a b _ _ ha hb =>
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun γ _ => ?_
    by_cases h : α p = γ p
    · rw [hb fun e => hαβ (h.trans e), mul_zero]
    · rw [ha h, zero_mul]

end Tensor

section TensorField

variable (K : Type*) [Field K] (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I]

/-- The planar algebra of tensors is a planar algebra exactly when the number of colours is not
zero in the field of scalars. -/
theorem tensor_isPlanar_iff : (tensor K I).IsPlanar ↔ (Fintype.card I : K) ≠ 0 := by
  constructor
  · intro h hcard
    have h0 := IsPlanar.partitionFunction_loop_ne_zero h false
    rw [tensor_partitionFunction_loop] at h0
    exact h0 hcard
  · intro hcard
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Module.finrank_matrix, Fintype.card_unique, Module.finrank_self]
    · rw [tensor_straight_one_one]
      exact Subalgebra.finrank_bot
    · rw [tensor_toFun_loop]
      intro h
      have h1 := congrFun (congrFun h default) default
      rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h1
      exact hcard h1
    · rw [tensor_toFun_of, Tensor.eval_addStrandLeft, Tensor.eval_closeRight_one,
        addStrandLeftMat_eq_smul_one]
      intro h
      have h1 := congrFun (congrFun h fun _ => Classical.arbitrary I) fun _ =>
        Classical.arbitrary I
      rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.one_apply_eq,
        smul_eq_mul, mul_one, smul_eq_mul, mul_one] at h1
      exact hcard h1

/-- Over a field of characteristic zero the planar algebra of tensors is a planar algebra. -/
theorem tensor_isPlanar [CharZero K] : (tensor K I).IsPlanar :=
  (tensor_isPlanar_iff K I).mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

end TensorField

/-! ### A planar algebra with two different loop parameters -/

section Charged

universe u

variable {K : Type*} [CommRing K] (L : ℕ → Type u) (c : Kˣ)

/-- The planar algebra all of whose levels are the scalars, in which a tangle is presented by
the unit `c` raised to its charge: the number of its caps with shaded inside minus the number of
its cups with unshaded inside. -/
noncomputable def charged : Presentation K L (fun _ => K) (fun _ => AlgHom.id K K) where
  toFun := chargeFun c
  surjective := chargeFun_surjective c
  incl_injective := fun _ => Function.injective_id
  map_addStrand := chargeFun_addStrand c
  annular := fun _ _ A x h => chargeFun_annular c A x h

/-- The partition function of a closed network is the unit raised to its charge, for both
shadings of the outer region. -/
theorem charged_partitionFunction_of (s : Bool) (N : TangleB L s 0 0) :
    (charged L c).partitionFunction s (MonoidAlgebra.of K _ N) = ((c ^ N.charge : Kˣ) : K) := by
  cases s
  · exact partitionFunction_false_eq _ Function.injective_id _ _ (chargeFun_of c 0 N)
  · refine partitionFunction_true_eq _ Function.injective_id _ _ ?_
    rw [MonoidAlgebra.of_apply, MonoidAlgebra.mapDomain_single]
    exact (chargeFun_of c 1 N.addStrandLeft).trans (by rw [TangleB.charge_addStrandLeft]; rfl)

/-- The closed loop with unshaded outer region has the unit as its partition function, and the
closed loop with shaded outer region its inverse: the two loop parameters. -/
theorem charged_partitionFunction_loop :
    (charged L c).partitionFunction false (MonoidAlgebra.of K _ (TangleB.closeRight 1)) = c ∧
      (charged L c).partitionFunction true (MonoidAlgebra.of K _ (TangleB.closeRight 1)) =
        ((c⁻¹ : Kˣ) : K) := by
  constructor
  · rw [charged_partitionFunction_of, TangleB.charge_closeRight, TangleB.charge_one]
    simp
  · rw [charged_partitionFunction_of, TangleB.charge_closeRight, TangleB.charge_one]
    simp

/-- This presentation is spherical exactly when the unit is its own inverse. -/
theorem charged_isSpherical_iff : (charged L c).IsSpherical ↔ (c : K) = ((c⁻¹ : Kˣ) : K) := by
  constructor
  · intro h
    have h1 := IsSpherical.loop_eq h
    rw [(charged_partitionFunction_loop L c).1, (charged_partitionFunction_loop L c).2] at h1
    exact h1
  · intro h s T
    have hc : c = c⁻¹ := Units.ext h
    rw [charged_partitionFunction_of, charged_partitionFunction_of, TangleB.charge_closeRight,
      TangleB.charge_closeLeft, zpow_add, zpow_add]
    cases s
    · show ((c ^ T.charge * c ^ (1 : ℤ) : Kˣ) : K) = ((c ^ T.charge * c ^ (-1 : ℤ) : Kˣ) : K)
      rw [zpow_neg_one, zpow_one, ← hc]
    · show ((c ^ T.charge * c ^ (-1 : ℤ) : Kˣ) : K) = ((c ^ T.charge * c ^ (1 : ℤ) : Kˣ) : K)
      rw [zpow_neg_one, zpow_one, ← hc]

end Charged

section ChargedField

universe u

variable {K : Type*} [Field K] (L : ℕ → Type u) (c : Kˣ)

/-- Over a field this presentation is a planar algebra, for every unit. -/
theorem charged_isPlanar : (charged L c).IsPlanar := by
  have htop : (⊥ : Subalgebra K K) = ⊤ :=
    Subalgebra.bot_eq_top_of_finrank_eq_one (Module.finrank_self K)
  refine ⟨Module.finrank_self K, ?_, ?_, ?_⟩
  · have hb : (charged L c).straight 1 1 = ⊥ := eq_bot_iff.mpr (le_top.trans_eq htop.symm)
    rw [hb]
    exact Subalgebra.finrank_bot
  · exact (chargeFun_of c 0 _).trans_ne (Units.ne_zero _)
  · exact (chargeFun_of c 1 _).trans_ne (Units.ne_zero _)

/-- A planar algebra need not be spherical: with a unit that is not its own inverse the two loop
parameters differ. -/
theorem charged_not_isSpherical (h : (c : K) ≠ ((c⁻¹ : Kˣ) : K)) :
    (charged L c).IsPlanar ∧ ¬ (charged L c).IsSpherical :=
  ⟨charged_isPlanar L c, fun hs => h ((charged_isSpherical_iff L c).mp hs)⟩

end ChargedField

/-! ### Presentations that are not planar algebras -/

section Default

universe u v w

variable {K : Type w} [CommRing K] {L : ℕ → Type u} {P : ℕ → Type v} [∀ k, Ring (P k)]
  [∀ k, Algebra K (P k)] {incl : ∀ k, P k →ₐ[K] P (k + 1)}

/-- When the scalars do not embed into the level one no scalar is singled out, and the partition
function of the networks with shaded outer region is zero. -/
theorem partitionFunction_true_eq_zero (Φ : Presentation K L P incl)
    (hinj : ¬ Function.Injective (algebraMap K (P 1))) (x : MonoidAlgebra K (TangleB L true 0 0)) :
    Φ.partitionFunction true x = 0 := by
  have hex : ¬ ∃! c : K, algebraMap K (P 1) c =
      Φ.toFun 1 (MonoidAlgebra.mapDomain TangleB.addStrandLeft x) := by
    rintro ⟨c, hc, huniq⟩
    refine hinj fun a b hab => ?_
    have h1 : algebraMap K (P 1) (c + (a - b)) =
        Φ.toFun 1 (MonoidAlgebra.mapDomain TangleB.addStrandLeft x) := by
      rw [map_add, map_sub, hab, sub_self, add_zero, hc]
    have h2 := huniq _ h1
    exact sub_eq_zero.mp (add_eq_left.mp h2)
  rw [Presentation.partitionFunction, dif_neg hex]

/-- The spherical condition outside planar algebras: when the scalars embed neither into the
level zero nor into the level one of a presentation, its partition function takes the default
value zero on every network, and the presentation is spherical. -/
theorem isSpherical_of_not_injective (Φ : Presentation K L P incl)
    (h0 : ¬ Function.Injective (algebraMap K (P 0)))
    (h1 : ¬ Function.Injective (algebraMap K (P 1))) : Φ.IsSpherical := by
  have key : ∀ (s : Bool) (x : MonoidAlgebra K (TangleB L s 0 0)), Φ.partitionFunction s x = 0 := by
    intro s x
    cases s
    · exact partitionFunction_false_eq_zero Φ h0 x
    · exact partitionFunction_true_eq_zero Φ h1 x
  intro s T
  rw [key, key]

end Default

section Zero

universe u v w

/-- The presentation all of whose levels are the zero algebra is spherical, its partition
function taking the default value zero, but it is not a planar algebra: sphericity alone does
not make a presentation a planar algebra. -/
theorem exists_isSpherical_not_isPlanar (K : Type w) [Field K] (L : ℕ → Type u) :
    ∃ Φ : Presentation K L (fun _ => PUnit.{v + 1}) (fun _ => AlgHom.id K PUnit.{v + 1}),
      Φ.IsSpherical ∧ ¬ Φ.IsPlanar := by
  have hinj : ¬ Function.Injective (algebraMap K PUnit.{v + 1}) := fun h =>
    zero_ne_one
      (h (Subsingleton.elim (algebraMap K PUnit.{v + 1} 0) (algebraMap K PUnit.{v + 1} 1)))
  refine ⟨{ toFun := fun k =>
              { toFun := fun _ => PUnit.unit
                map_one' := rfl
                map_mul' := fun _ _ => rfl
                map_zero' := rfl
                map_add' := fun _ _ => rfl
                commutes' := fun _ => rfl }
            surjective := fun k y => ⟨0, rfl⟩
            incl_injective := fun k => Function.injective_id
            map_addStrand := fun k T => rfl
            annular := fun j k A x h => rfl }, ?_, ?_⟩
  · exact isSpherical_of_not_injective _ hinj hinj
  · intro h
    have h1 := h.1
    rw [Module.finrank_zero_of_subsingleton] at h1
    exact zero_ne_one h1

end Zero

/-! ### The closure form of a spherical planar algebra -/

section SphericalForm

universe u v w

variable {K : Type w} [Field K] {L : ℕ → Type u} {P : ℕ → Type v} [∀ k, Ring (P k)]
  [∀ k, Algebra K (P k)] {incl : ∀ k, P k →ₐ[K] P (k + 1)}

/-- In a spherical planar algebra the closure of a tangle with one more string on the right has
the value of a closed loop times the value of the closure of the tangle: divided by the powers
of the loop value, the closure is compatible with the inclusions of the levels. -/
theorem IsSpherical.partitionFunction_closure_addStrand {Φ : Presentation K L P incl}
    (hs : Φ.IsSpherical) (hΦ : Φ.IsPlanar) (k : ℕ) (T : TangleB L false k k) :
    Φ.partitionFunction false (MonoidAlgebra.of K _ (TangleB.closure (k + 1) T.addStrand)) =
      Φ.partitionFunction false
          (MonoidAlgebra.of K _ (TangleB.closeRight (1 : TangleB L false 1 1))) *
        Φ.partitionFunction false (MonoidAlgebra.of K _ (TangleB.closure k T)) := by
  have e : Φ.toFun k (MonoidAlgebra.of K _ T.addStrand.closeRight) =
      Φ.toFun k (Φ.loopParameter false • MonoidAlgebra.of K _ T) := by
    rw [Presentation.IsPlanar.toFun_closeRight_addStrand hΦ k T, map_smul,
      Presentation.IsSpherical.loopParameter_eq_false hs]
  have h := Φ.partitionFunction_closure_congr k e
  rw [MonoidAlgebra.mapDomain_smul, Presentation.IsPlanar.partitionFunction_smul hΦ] at h
  simp only [MonoidAlgebra.of_apply, MonoidAlgebra.mapDomain_single] at h ⊢
  exact h

/-- A spherical planar algebra is non-degenerate, a combination of tangles presenting zero as
soon as all its closures by annular tangles present zero, if and only if the closure of products
is a non-degenerate bilinear form on every level: a combination of tangles presents zero as
soon as the closure of its product with every combination of tangles has the value zero. -/
theorem IsSpherical.nondegenerate_iff {Φ : Presentation K L P incl} (hs : Φ.IsSpherical)
    (hΦ : Φ.IsPlanar) :
    (∀ (k : ℕ) (x : MonoidAlgebra K (TangleB L false k k)),
        (∀ A : AnnularTangle L k 0, Φ.toFun 0 (MonoidAlgebra.mapDomain A.act x) = 0) →
          Φ.toFun k x = 0) ↔
      ∀ (k : ℕ) (x : MonoidAlgebra K (TangleB L false k k)),
        (∀ y : MonoidAlgebra K (TangleB L false k k),
          Φ.partitionFunction false (MonoidAlgebra.mapDomain (TangleB.closure k) (x * y)) = 0) →
        Φ.toFun k x = 0 := by
  have single_eq : ∀ (S : TangleB L false 0 0) (c : K),
      MonoidAlgebra.single S c = c • MonoidAlgebra.of K (TangleB L false 0 0) S := by
    intro S c
    rw [MonoidAlgebra.of_apply, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  constructor
  · -- the closure by an annular tangle is the closure of the product with a fixed tangle
    intro hn k x hx
    refine hn k x fun A => ?_
    obtain ⟨E, hE⟩ := Presentation.IsSpherical.exists_partitionFunction_act_eq hs A
    have key : ∀ z : MonoidAlgebra K (TangleB L false k k),
        Φ.partitionFunction false (MonoidAlgebra.mapDomain A.act z) =
          Φ.partitionFunction false
            (MonoidAlgebra.mapDomain (TangleB.closure k) (z * MonoidAlgebra.single E 1)) := by
      intro z
      induction z using MonoidAlgebra.induction_linear with
      | zero => simp only [MonoidAlgebra.mapDomain_zero, zero_mul]
      | add f g hf hg =>
        rw [MonoidAlgebra.mapDomain_add, add_mul, MonoidAlgebra.mapDomain_add,
          Presentation.IsPlanar.partitionFunction_add hΦ,
          Presentation.IsPlanar.partitionFunction_add hΦ, hf, hg]
      | single T c =>
        rw [MonoidAlgebra.mapDomain_single, MonoidAlgebra.single_mul_single, mul_one,
          MonoidAlgebra.mapDomain_single, single_eq, single_eq,
          Presentation.IsPlanar.partitionFunction_smul hΦ,
          Presentation.IsPlanar.partitionFunction_smul hΦ, hE T]
    rw [Presentation.IsPlanar.toFun_zero hΦ, key, hx, map_zero]
  · -- the closure of the product with a fixed tangle is the closure by an annular tangle
    intro hc k x hx
    refine hc k x fun y => ?_
    have h0 : Φ.toFun 0 (MonoidAlgebra.mapDomain (TangleB.closure k) (x * y)) = 0 := by
      induction y using MonoidAlgebra.induction_linear with
      | zero => rw [mul_zero, MonoidAlgebra.mapDomain_zero, map_zero]
      | add f g hf hg => rw [mul_add, MonoidAlgebra.mapDomain_add, map_add, hf, hg, add_zero]
      | single S d =>
        obtain ⟨A, hA⟩ := AnnularTangle.exists_act_eq_closure_mul S
        have e : ∀ z : MonoidAlgebra K (TangleB L false k k),
            MonoidAlgebra.mapDomain (TangleB.closure k) (z * MonoidAlgebra.single S d) =
              d • MonoidAlgebra.mapDomain A.act z := by
          intro z
          induction z using MonoidAlgebra.induction_linear with
          | zero => rw [zero_mul, MonoidAlgebra.mapDomain_zero, MonoidAlgebra.mapDomain_zero,
              smul_zero]
          | add f g hf hg =>
            rw [add_mul, MonoidAlgebra.mapDomain_add, MonoidAlgebra.mapDomain_add, hf, hg,
              smul_add]
          | single T c =>
            rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.mapDomain_single,
              MonoidAlgebra.mapDomain_single, MonoidAlgebra.smul_single, smul_eq_mul,
              mul_comm c d, hA]
        rw [e, map_smul, hx A, smul_zero]
    exact Presentation.IsPlanar.closureValue_eq_zero hΦ k _ h0

end SphericalForm

/-! ### The universal planar algebra -/

section Universal

universe u w

variable (K : Type w) [CommRing K] (L : ℕ → Type u)

/-- The map between consecutive levels of the universal planar algebra on the labels `L`: a
string is added on the right of every tangle of a formal combination. -/
noncomputable def universalIncl (k : ℕ) :
    MonoidAlgebra K (TangleB L false k k) →ₐ[K] MonoidAlgebra K (TangleB L false (k + 1) (k + 1)) :=
  MonoidAlgebra.mapDomainAlgHom K K
    (⟨⟨TangleB.addStrand, rfl⟩, fun x y => by
      obtain ⟨x⟩ := x
      obtain ⟨y⟩ := y
      rfl⟩ : TangleB L false k k →* TangleB L false (k + 1) (k + 1))

/-- The universal planar algebra on the labels `L` is a general planar algebra: the algebras of
formal combinations of labelled tangles, with the maps that add a string on the right, are
presented on `L` by the identity maps.  The maps between the levels are injective because
adding a string is injective on tangles, so the algebra is the increasing union of its
levels. -/
theorem exists_presentation_universal :
    ∃ Φ : Presentation K L (fun k => MonoidAlgebra K (TangleB L false k k)) (universalIncl K L),
      ∀ k, Φ.toFun k = AlgHom.id K _ :=
  ⟨{ toFun := fun k => AlgHom.id K _
     surjective := fun _ => Function.surjective_id
     incl_injective := fun _ => MonoidAlgebra.mapDomain_injective TangleB.addStrand_injective
     map_addStrand := fun k T => by
       change MonoidAlgebra.of K _ T.addStrand =
         MonoidAlgebra.mapDomain TangleB.addStrand (MonoidAlgebra.of K _ T)
       rw [MonoidAlgebra.of_apply, MonoidAlgebra.of_apply, MonoidAlgebra.mapDomain_single]
     annular := fun j k A x hx => by
       change x = 0 at hx
       change MonoidAlgebra.mapDomain A.act x = 0
       rw [hx, MonoidAlgebra.mapDomain_zero] }, fun _ => rfl⟩

end Universal

section UniversalField

universe u w

variable (K : Type w) [Field K] (L : ℕ → Type u)

/-- The closed loop is not the empty network: the two have different charges. -/
theorem closeRight_one_ne_one :
    TangleB.closeRight (1 : TangleB L false 1 1) ≠ (1 : TangleB L false 0 0) := by
  intro h
  have hc := congrArg TangleB.charge h
  rw [TangleB.charge_closeRight, TangleB.charge_one, TangleB.charge_one] at hc
  exact absurd hc (by decide)

/-- The space of closed networks of the universal planar algebra is not one-dimensional: the
empty network and the closed loop are linearly independent in it. -/
theorem finrank_universal_zero_ne_one :
    Module.finrank K (MonoidAlgebra K (TangleB L false 0 0)) ≠ 1 := by
  intro h
  obtain ⟨v, -, hv⟩ := finrank_eq_one_iff'.1 h
  obtain ⟨c₁, h₁⟩ := hv (MonoidAlgebra.single (1 : TangleB L false 0 0) 1)
  obtain ⟨c₂, h₂⟩ := hv (MonoidAlgebra.single (TangleB.closeRight (1 : TangleB L false 1 1)) 1)
  have hne := closeRight_one_ne_one L
  have e₁ := congrArg (fun x : MonoidAlgebra K (TangleB L false 0 0) => x.coeff 1) h₁
  have e₂ := congrArg (fun x : MonoidAlgebra K (TangleB L false 0 0) =>
    x.coeff (TangleB.closeRight (1 : TangleB L false 1 1))) h₁
  have e₃ := congrArg (fun x : MonoidAlgebra K (TangleB L false 0 0) =>
    x.coeff (TangleB.closeRight (1 : TangleB L false 1 1))) h₂
  simp only [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, MonoidAlgebra.coeff_single,
    Finsupp.single_eq_same, smul_eq_mul] at e₁ e₂ e₃
  rw [Finsupp.single_eq_of_ne hne] at e₂
  have hc₁ : c₁ ≠ 0 := fun h0 => by simp [h0] at e₁
  have hv0 := (mul_eq_zero.1 e₂).resolve_left hc₁
  rw [hv0, mul_zero] at e₃
  exact zero_ne_one e₃

/-- The universal planar algebra is a general planar algebra that is not a planar algebra,
whatever the labels: no presentation of it is planar, since its closed networks span more than
a line. -/
theorem not_isPlanar_universal
    (Φ : Presentation K L (fun k => MonoidAlgebra K (TangleB L false k k)) (universalIncl K L)) :
    ¬ Φ.IsPlanar :=
  fun h => finrank_universal_zero_ne_one K L h.1

end UniversalField

/-! ### The planar algebras of Temperley and Lieb -/

section TemperleyLiebB

universe u v w

variable {K : Type w} [Field K] {L : ℕ → Type u} {P : ℕ → Type v} [∀ k, Ring (P k)]
  [∀ k, Algebra K (P k)] {incl : ∀ k, P k →ₐ[K] P (k + 1)}

/-- Temperley and Lieb (Jones, Example 2.1): every general planar algebra presented on the
empty set of labels in which the closed loop in an unshaded region is a scalar `d₁` and the
closed loop in a shaded region is a scalar `d₂`, neither of them zero, is a planar algebra as
soon as its level of closed networks is not the zero algebra, and its partition function takes
the values `d₁` and `d₂` on the two closed loops.  These presentations are the planar algebra
of Temperley and Lieb with the loop values `d₁` and `d₂` and its quotients. -/
theorem isPlanar_temperleyLieb [∀ k, IsEmpty (L k)] [Nontrivial (P 0)]
    (Φ : Presentation K L P incl) {d₁ d₂ : K}
    (h₁ : Φ.toFun 0 (MonoidAlgebra.of K _ (TangleB.closeRight (1 : TangleB L false 1 1))) =
      algebraMap K (P 0) d₁)
    (h₂ : Φ.toFun 1 (MonoidAlgebra.of K _
      (TangleB.addStrandLeft (TangleB.closeRight (1 : TangleB L true 1 1)))) =
        algebraMap K (P 1) d₂)
    (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) :
    Φ.IsPlanar ∧
      Φ.partitionFunction false (MonoidAlgebra.of K _ (TangleB.closeRight 1)) = d₁ ∧
      Φ.partitionFunction true (MonoidAlgebra.of K _ (TangleB.closeRight 1)) = d₂ := by
  have hΦ : Φ.IsPlanar := Presentation.isPlanar_of_isEmpty Φ h₁ h₂ hd₁ hd₂
  refine ⟨hΦ, partitionFunction_false_eq Φ (IsPlanar.algebraMap_injective_zero hΦ) _ d₁ h₁,
    partitionFunction_true_eq Φ (IsPlanar.algebraMap_injective_one hΦ) _ d₂ ?_⟩
  rw [MonoidAlgebra.of_apply, MonoidAlgebra.mapDomain_single, ← MonoidAlgebra.of_apply]
  exact h₂

/-- The planar algebra of Temperley and Lieb with loop value `2`: without labels and with the
two relations that make a closed loop twice the empty tangle, in an unshaded and in a shaded
region, the quotients are a planar algebra, presented by the quotient maps, and its partition
function is `2` on both closed loops. -/
theorem exists_isPlanar_loopRelations :
    ∃ Φ : Presentation ℚ Presented.NoLabel (fun k => Presented ℚ (Presented.loopRelations 2) k)
      (Presented.incl ℚ (Presented.loopRelations 2)),
      (∀ k, Φ.toFun k = Presented.mk ℚ (Presented.loopRelations 2) k) ∧ Φ.IsPlanar ∧
        Φ.partitionFunction false (MonoidAlgebra.of ℚ _ (TangleB.closeRight 1)) = 2 ∧
        Φ.partitionFunction true (MonoidAlgebra.of ℚ _ (TangleB.closeRight 1)) = 2 := by
  obtain ⟨Φ, hΦ⟩ := Presented.exists_presentation_loopRelations (d := 2) two_ne_zero
  have : Nontrivial (Presented ℚ (Presented.loopRelations 2) 0) :=
    nontrivial_of_ne _ _ (Presented.one_ne_zero_of_loopRelations 0)
  have h₁ : Φ.toFun 0 (MonoidAlgebra.of ℚ _
      (TangleB.closeRight (1 : TangleB Presented.NoLabel false 1 1))) = algebraMap ℚ _ 2 := by
    rw [hΦ]
    have h := Presented.mk_relation ℚ (Presented.loopRelations 2) 0
      (r := MonoidAlgebra.of ℚ _ (TangleB.closeRight 1) - algebraMap ℚ _ 2) (Set.mem_insert _ _)
    rwa [map_sub, AlgHom.commutes, sub_eq_zero] at h
  have h₂ : Φ.toFun 1 (MonoidAlgebra.of ℚ _ (TangleB.addStrandLeft
      (TangleB.closeRight (1 : TangleB Presented.NoLabel true 1 1)))) = algebraMap ℚ _ 2 := by
    rw [hΦ]
    have h := Presented.mk_relation ℚ (Presented.loopRelations 2) 1
      (r := MonoidAlgebra.of ℚ _ (TangleB.closeRight 1) - algebraMap ℚ _ 2)
      (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    rw [map_sub, AlgHom.commutes, sub_eq_zero] at h
    exact h
  exact ⟨Φ, hΦ, isPlanar_temperleyLieb Φ h₁ h₂ two_ne_zero two_ne_zero⟩

/-- The planar algebra of Temperley and Lieb over any field: the Temperley–Lieb algebras with loop
value `δ`, in which a tangle without labels is the diagram that is left when its closed loops are
removed, times a factor `δ` for each of them, are a planar algebra exactly when `δ` is not zero. -/
theorem temperleyLieb_isPlanar_iff (K : Type w) [Field K] (δ : K) :
    (TemperleyLiebB.TL.presentation K δ).IsPlanar ↔ δ ≠ 0 := by
  refine ⟨fun h hδ => h.2.2.1 ?_, TemperleyLiebB.TL.presentation_isPlanar⟩
  rw [Presentation.IsPlanar.toFun_zero h, TemperleyLiebB.TL.presentation_partitionFunction_loop, hδ,
    map_zero]

/-- In the planar algebra of Temperley and Lieb with loop value `δ` the two closed loops, with
unshaded and with shaded outer region, have the value `δ`. -/
theorem temperleyLieb_partitionFunction_loop (K : Type w) [CommRing K] (δ : K) (s : Bool) :
    (TemperleyLiebB.TL.presentation K δ).partitionFunction s
      (MonoidAlgebra.of K _ (TangleB.closeRight 1)) = δ :=
  TemperleyLiebB.TL.presentation_partitionFunction_loop K δ s

/-- The planar algebra of Temperley and Lieb is spherical, whatever the loop value: a tangle with
one string has the same value closed around the right and around the left. -/
theorem temperleyLieb_isSpherical (K : Type w) [CommRing K] (δ : K) :
    (TemperleyLiebB.TL.presentation K δ).IsSpherical :=
  TemperleyLiebB.TL.presentation_isSpherical K δ

end TemperleyLiebB

/-! ### Boxes on one string -/

section OneBox

universe u w

/-- **The planar algebra on `1`-boxes** (Jones, Example 2.2).  Let `A` be an algebra with a linear
functional `tr` that is not zero on the unit.  The algebras given by the boxes on one string with
elements of `A` as labels, and the relations that make the labels linear and multiplicative and a
closed string with the label `a` the scalar `tr a`, are a general planar algebra that the quotient
maps present. -/
theorem exists_presentation_oneBoxPlanar (K : Type w) [Field K] (A : Type u) [Ring A] [Algebra K A]
    (tr : A →ₗ[K] K) (h : tr 1 ≠ 0) :
    ∃ Φ : Presentation K (oneBoxLabels A) (fun k => oneBoxPlanar K A tr k)
        (Presented.incl K (oneBoxRelations K A tr)),
      ∀ k, Φ.toFun k = Presented.mk K (oneBoxRelations K A tr) k :=
  Presented.exists_presentation_of_injective_zero K _
    (Presented.incl_injective_of_mk_closeRight K _ 0 (isUnit_iff_ne_zero.2 h)
      (OneBoxSanity.cls_closeRight_one K A tr))

end OneBox

/-! ### Tensor products -/

section TensorProduct

open TensorProduct

universe u₁ u₂ w

variable {K : Type w} [Field K] {P₁ : ℕ → Type u₁} {P₂ : ℕ → Type u₂} [∀ k, Ring (P₁ k)]
  [∀ k, Algebra K (P₁ k)] {incl₁ : ∀ k, P₁ k →ₐ[K] P₁ (k + 1)} [∀ k, Ring (P₂ k)]
  [∀ k, Algebra K (P₂ k)] {incl₂ : ∀ k, P₂ k →ₐ[K] P₂ (k + 1)}

/-- **Tensor products** (Jones, section 3.4).  Let two general planar algebras be presented on
themselves, by maps that take a box to its label.  The tensor products of their levels are a
general planar algebra, presented on the pairs of elements: a tangle goes to the tensor product of
the images of the tangles that carry the first and the second members of its labels. -/
theorem exists_presentation_tensorProduct (Φ₁ : Presentation K P₁ P₁ incl₁)
    (Φ₂ : Presentation K P₂ P₂ incl₂)
    (h₁ : ∀ k x, Φ₁.toFun k (MonoidAlgebra.of K _ (TangleB.box x)) = x)
    (h₂ : ∀ k x, Φ₂.toFun k (MonoidAlgebra.of K _ (TangleB.box x)) = x) :
    ∃ Φ : Presentation K (fun k => P₁ k × P₂ k) (fun k => P₁ k ⊗[K] P₂ k)
        (fun k => Algebra.TensorProduct.map (incl₁ k) (incl₂ k)),
      ∀ k T, Φ.toFun k (MonoidAlgebra.of K _ T) =
        Φ₁.toFun k (MonoidAlgebra.of K _ (TangleB.relabel (fun _ => Prod.fst) T)) ⊗ₜ
          Φ₂.toFun k (MonoidAlgebra.of K _ (TangleB.relabel (fun _ => Prod.snd) T)) := by
  refine Presentation.exists_of_monoidHom (incl := fun k =>
    Algebra.TensorProduct.map (incl₁ k) (incl₂ k)) (fun k =>
    { toFun := fun T =>
        Φ₁.toFun k (MonoidAlgebra.of K _ (TangleB.relabel (fun _ => Prod.fst) T)) ⊗ₜ[K]
          Φ₂.toFun k (MonoidAlgebra.of K _ (TangleB.relabel (fun _ => Prod.snd) T))
      map_one' := by
        rw [TangleB.relabel_one, TangleB.relabel_one, map_one, map_one, map_one, map_one]
        rfl
      map_mul' := fun T T' => by
        rw [TangleB.relabel_mul, TangleB.relabel_mul, map_mul, map_mul, map_mul, map_mul,
          Algebra.TensorProduct.tmul_mul_tmul] }) (fun k y => ?_) (fun k => ?_) (fun k T => ?_)
    fun j k A => ?_
  · induction y using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | tmul x y =>
      refine ⟨MonoidAlgebra.single (TangleB.box (x, y)) 1, ?_⟩
      rw [MonoidAlgebra.lift_single, one_smul]
      exact congrArg₂ (fun a b => a ⊗ₜ[K] b) (h₁ k x) (h₂ k y)
    | add x y hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, map_add _ _ _⟩
  · exact TensorProduct.map_injective_of_flat_flat (incl₁ k).toLinearMap (incl₂ k).toLinearMap
      (Φ₁.incl_injective k) (Φ₂.incl_injective k)
  · show Φ₁.toFun (k + 1) (MonoidAlgebra.of K _ (TangleB.relabel _ T.addStrand)) ⊗ₜ[K]
      Φ₂.toFun (k + 1) (MonoidAlgebra.of K _ (TangleB.relabel _ T.addStrand)) = _
    rw [TangleB.relabel_addStrand, TangleB.relabel_addStrand, Φ₁.map_addStrand, Φ₂.map_addStrand]
    rfl
  · obtain ⟨U, V, p, c, hU, hp, hs, hV, hA⟩ := A.exists_act_eq_context
    obtain ⟨F₁, hF₁⟩ := Φ₁.exists_context ((valid_map_relabel fun _ => Prod.fst).2 hU) hp hs
      ((valid_map_relabel fun _ => Prod.fst).2 hV)
    obtain ⟨F₂, hF₂⟩ := Φ₂.exists_context ((valid_map_relabel fun _ => Prod.snd).2 hU) hp hs
      ((valid_map_relabel fun _ => Prod.snd).2 hV)
    refine ⟨TensorProduct.map F₁ F₂, fun T => ?_⟩
    obtain ⟨t, ht, rfl⟩ := T.exists_ofWord
    obtain ⟨h', e⟩ := hA t ht
    rw [e]
    show Φ₁.toFun k (MonoidAlgebra.of K _ (TangleB.relabel _ _)) ⊗ₜ[K]
      Φ₂.toFun k (MonoidAlgebra.of K _ (TangleB.relabel _ _)) = _ ⊗ₜ[K] _
    simp only [TangleB.relabel_ofWord, ← Presentation.wordValue_of_valid,
      hF₁ _ ((valid_map_relabel _).2 ht), hF₂ _ ((valid_map_relabel _).2 ht), List.map_append,
      TangleB.map_shift_relabel]

/-- Changing labels commutes with adding a string on the left of a closed network. -/
theorem relabel_addStrandLeft {L : ℕ → Type*} {L' : ℕ → Type*} (f : ∀ k, L k → L' k)
    (N : TangleB L true 0 0) :
    TangleB.relabel f N.addStrandLeft = (TangleB.relabel f N).addStrandLeft := by
  obtain ⟨w, hw, rfl⟩ := N.exists_ofWord
  exact TangleB.ofWord_congr (TangleB.map_shift_relabel f 1 w) _ _

/-- The tensor product of planar algebras is a planar algebra, whose partition function is the
product. -/
theorem isPlanar_tensorProduct {Φ₁ : Presentation K P₁ P₁ incl₁} {Φ₂ : Presentation K P₂ P₂ incl₂}
    (hΦ₁ : Φ₁.IsPlanar) (hΦ₂ : Φ₂.IsPlanar)
    {Φ : Presentation K (fun k => P₁ k × P₂ k) (fun k => P₁ k ⊗[K] P₂ k)
      (fun k => Algebra.TensorProduct.map (incl₁ k) (incl₂ k))}
    (h : ∀ k T, Φ.toFun k (MonoidAlgebra.of K _ T) =
      Φ₁.toFun k (MonoidAlgebra.of K _ (TangleB.relabel (fun _ => Prod.fst) T)) ⊗ₜ
        Φ₂.toFun k (MonoidAlgebra.of K _ (TangleB.relabel (fun _ => Prod.snd) T))) :
    Φ.IsPlanar ∧ ∀ s N, Φ.partitionFunction s (MonoidAlgebra.of K _ N) =
      Φ₁.partitionFunction s (MonoidAlgebra.of K _ (TangleB.relabel (fun _ => Prod.fst) N)) *
        Φ₂.partitionFunction s (MonoidAlgebra.of K _ (TangleB.relabel (fun _ => Prod.snd) N)) := by
  have hsc : ∀ {k} (c d : K), algebraMap K (P₁ k) c ⊗ₜ[K] algebraMap K (P₂ k) d =
      algebraMap K (P₁ k ⊗[K] P₂ k) (c * d) := fun c d => by
    rw [Algebra.TensorProduct.algebraMap_apply, map_mul, Algebra.algebraMap_eq_smul_one d,
      TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, Algebra.commutes]
  have hz : ∀ N, Φ.toFun 0 (MonoidAlgebra.of K _ N) = algebraMap K _
      (Φ₁.partitionFunction false (MonoidAlgebra.of K _ (TangleB.relabel (fun _ => Prod.fst) N)) *
        Φ₂.partitionFunction false
          (MonoidAlgebra.of K _ (TangleB.relabel (fun _ => Prod.snd) N))) := fun N => by
    rw [h, IsPlanar.toFun_zero hΦ₁, IsPlanar.toFun_zero hΦ₂, hsc]
  have ho : ∀ N : TangleB (fun k => P₁ k × P₂ k) true 0 0,
      Φ.toFun 1 (MonoidAlgebra.of K _ N.addStrandLeft) = algebraMap K _
        (Φ₁.partitionFunction true (MonoidAlgebra.of K _ (TangleB.relabel (fun _ => Prod.fst) N)) *
          Φ₂.partitionFunction true
            (MonoidAlgebra.of K _ (TangleB.relabel (fun _ => Prod.snd) N))) := fun N => by
    have h1 := IsPlanar.toFun_one hΦ₁
      (MonoidAlgebra.of K _ (TangleB.relabel (fun _ => Prod.fst) N))
    have h2 := IsPlanar.toFun_one hΦ₂
      (MonoidAlgebra.of K _ (TangleB.relabel (fun _ => Prod.snd) N))
    rw [MonoidAlgebra.of_apply, MonoidAlgebra.mapDomain_single] at h1 h2
    rw [h, relabel_addStrandLeft, relabel_addStrandLeft, MonoidAlgebra.of_apply,
      MonoidAlgebra.of_apply, h1, h2, hsc]
    rfl
  have n1 : Nontrivial (P₁ 1) := nontrivial_of_ne _ _ hΦ₁.2.2.2
  have n2 : Nontrivial (P₂ 1) := nontrivial_of_ne _ _ hΦ₂.2.2.2
  have hn : Nontrivial (P₁ 1 ⊗[K] P₂ 1) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_left K _ _
      (algebraMap K (P₂ 1)).injective
  have hf : Module.finrank K (P₁ 0 ⊗[K] P₂ 0) = 1 := by
    rw [Module.finrank_tensorProduct, hΦ₁.1, hΦ₂.1]
  have hn0 : Nontrivial (P₁ 0 ⊗[K] P₂ 0) :=
    Module.nontrivial_of_finrank_pos (R := K) (by rw [hf]; exact Nat.one_pos)
  have hpl : Φ.IsPlanar := by
    refine ⟨hf, ?_, ?_, ?_⟩
    · have e : Φ.straight 1 1 = ⊥ := by
        refine le_antisymm (Algebra.adjoin_le ?_) bot_le
        rintro _ ⟨w, hw, hp, rfl⟩
        have e1 : Φ₁.toFun 1 (MonoidAlgebra.of K _ (TangleB.relabel (fun _ => Prod.fst)
            (TangleB.ofWord w hw))) ∈ Φ₁.straight 1 1 :=
          Algebra.subset_adjoin ⟨_, _, fun p hp' => by
            rw [Checks.PlanarAlgebra.passWord_map_relabel, hp p hp'], rfl⟩
        have e2 : Φ₂.toFun 1 (MonoidAlgebra.of K _ (TangleB.relabel (fun _ => Prod.snd)
            (TangleB.ofWord w hw))) ∈ Φ₂.straight 1 1 :=
          Algebra.subset_adjoin ⟨_, _, fun p hp' => by
            rw [Checks.PlanarAlgebra.passWord_map_relabel, hp p hp'], rfl⟩
        rw [IsPlanar.straight_one_one hΦ₁] at e1
        rw [IsPlanar.straight_one_one hΦ₂] at e2
        obtain ⟨c, hc⟩ := Algebra.mem_bot.1 e1
        obtain ⟨d, hd⟩ := Algebra.mem_bot.1 e2
        refine Algebra.mem_bot.2 ⟨c * d, ?_⟩
        rw [h, ← hc, ← hd, hsc]
      rw [e]
      exact Subalgebra.finrank_bot
    · rw [hz]
      exact (map_ne_zero (algebraMap K (P₁ 0 ⊗[K] P₂ 0))).2 (mul_ne_zero
        (IsPlanar.partitionFunction_loop_ne_zero hΦ₁ false)
        (IsPlanar.partitionFunction_loop_ne_zero hΦ₂ false))
    · rw [ho]
      exact (map_ne_zero (algebraMap K (P₁ 1 ⊗[K] P₂ 1))).2 (mul_ne_zero
        (IsPlanar.partitionFunction_loop_ne_zero hΦ₁ true)
        (IsPlanar.partitionFunction_loop_ne_zero hΦ₂ true))
  refine ⟨hpl, fun s N => ?_⟩
  cases s
  · exact partitionFunction_false_eq Φ (IsPlanar.algebraMap_injective_zero hpl) _ _ (hz N)
  · refine partitionFunction_true_eq Φ (IsPlanar.algebraMap_injective_one hpl) _ _ ?_
    rw [MonoidAlgebra.of_apply, MonoidAlgebra.mapDomain_single]
    exact ho N

end TensorProduct

/-! ### Duality -/

section Duality

universe v w

/-- **Duality** (Jones, Proposition 3.2.2).  Let a planar algebra be presented on itself, by a map
that takes a box to its label.  The elements whose first string is straight are the levels of
another planar algebra, its dual, which is presented on itself with the two loop parameters
exchanged.  The dual takes a tangle to the value of the tangle on the right of a straight string,
in which the first string of the box of each label is closed around the left, divided by a closed
loop for each box. -/
theorem exists_presentation_dual {K : Type w} [Field K] {P : ℕ → Type v} [∀ k, Ring (P k)]
    [∀ k, Algebra K (P k)] {incl : ∀ k, P k →ₐ[K] P (k + 1)} {Φ : Presentation K P P incl}
    (hΦ : Φ.IsPlanar) (h : ∀ k x, Φ.toFun k (MonoidAlgebra.of K _ (TangleB.box x)) = x) :
    ∃ (ι : ∀ k, Φ.straight 1 (k + 1) →ₐ[K] Φ.straight 1 (k + 1 + 1))
      (Ψ : Presentation K (fun k => Φ.straight 1 (k + 1)) (fun k => Φ.straight 1 (k + 1)) ι),
      Ψ.IsPlanar ∧
      (∀ s, Ψ.partitionFunction s (MonoidAlgebra.of K _ (TangleB.closeRight 1)) =
        Φ.partitionFunction (!s) (MonoidAlgebra.of K _ (TangleB.closeRight 1))) ∧
      (∀ k y, (ι k y : P (k + 1 + 1)) = incl (k + 1) y) ∧
      (∀ k y, Ψ.toFun k (MonoidAlgebra.of K _ (TangleB.box y)) = y) ∧
      ∀ (k : ℕ) (w : List (Slice fun k => Φ.straight 1 (k + 1))) (hw : Valid false k w k),
        ∃ hw' : Valid false (k + 1) ((Checks.PlanarAlgebra.substitute (fun _ y =>
            [Slice.cap 0, Slice.box 1 y.1, Slice.cup 0]) w).map (Slice.shift 1)) (k + 1),
          (Ψ.toFun k (MonoidAlgebra.of K _ (TangleB.ofWord w hw)) : P (k + 1)) =
            (Φ.partitionFunction true (MonoidAlgebra.of K _ (TangleB.closeRight 1)))⁻¹ ^
              (boxLabels w).card •
                Φ.toFun (k + 1) (MonoidAlgebra.of K _ (TangleB.ofWord _ hw')) := by
  obtain ⟨Ψ, hΨ⟩ := Dual.exists_presentation hΦ h
  obtain ⟨h₁, h₂⟩ := Dual.isPlanar hΦ hΨ
  refine ⟨_, Ψ, h₁, h₂, fun k y => rfl, fun k y => (hΨ k _).trans (Dual.value_box hΦ h y),
    fun k w hw => ⟨Dual.valid_tilde hw, ?_⟩⟩
  exact (congrArg Subtype.val (hΨ k _)).trans
    (congrArg (_ • ·) (Φ.wordValue_of_valid (Dual.valid_tilde hw)))

end Duality

end BasicSanity

end PlanarAlgebraB
