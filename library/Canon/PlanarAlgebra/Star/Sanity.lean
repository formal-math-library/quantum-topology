/-
Tests for planar star algebras and C*-planar algebras.
-/
import Canon.PlanarAlgebra.Star
import Canon.PlanarAlgebra.Basic.Sanity
import Canon.Lemmas.PlanarAlgebra.Adjoint
import Canon.Lemmas.PlanarAlgebra.AnnularOps
import Canon.Lemmas.PlanarAlgebra.ChargePresentation
import Canon.Lemmas.PlanarAlgebra.JonesRelations
import Canon.Lemmas.PlanarAlgebra.PresentationOfHom
import Canon.Lemmas.PlanarAlgebra.StarModels
import Canon.Lemmas.PlanarAlgebra.TemperleyLiebCStar
import Canon.Lemmas.Algebra.StarSemisimple
import Mathlib.Analysis.RCLike.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Tests for C*-planar algebras

The adjoint of a tangle reverses stacking, is an involution, and is taken by the tensor
evaluation to the conjugate transpose.  In a C*-planar algebra the adjoints of the levels are
conjugate linear, the partition function is sesquilinear, and both closed loops have positive
real values.  The planar algebra of tensors over the real or complex numbers is a C*-planar
algebra: the closure of the adjoint of an element times the element is the sum of the squares
of the absolute values of its entries.  The Temperley–Lieb planar algebra with a loop value that is
at least two is a C*-planar algebra.  The planar algebra on the scalars in which a tangle is
presented by a unit raised to its charge is a C*-planar algebra exactly when the unit is a
positive real number; with minus one its partition function is not positive, and with a
positive unit other than one it is not spherical.  In every C*-planar algebra, spherical or not,
both closures make the form positive definite, positivity may be read on either side, and every
level is a semisimple algebra; in a spherical one the closed loop has a value that is at least
one.  Three further presentations are not C*-planar algebras, and each satisfies all the other
conditions: one is degenerate, in one the presenting maps do not respect the adjoints, and in
one the closed networks present a plane instead of a line.
-/

namespace PlanarAlgebraB

namespace StarSanity

open WordCalc BasicSanity

universe u

/-! ### The adjoint of a tangle -/

section Adjoint

variable {L : ℕ → Type u} [∀ k, Star (L k)]

/-- The adjoint of the class of a list of slices is the class of the reflected list. -/
theorem star_ofWord {s : Bool} {a b : ℕ} (w : List (Slice L)) (h : Valid s a w b) :
    (TangleB.ofWord w h).star = TangleB.ofWord (starWord w) h.star :=
  rfl

/-- The reflected list of a cup above a box above a cap: a cup above the box with adjoint label
above a cap, the slices coming in the opposite order. -/
theorem starWord_cup_box_cap {k : ℕ} (x : L k) :
    starWord [Slice.cup 0, Slice.box 2 x, Slice.cap 3] =
      [Slice.cup 3, Slice.box 2 (star x), Slice.cap 0] :=
  rfl

/-- The adjoint of the empty tangle is the empty tangle. -/
theorem star_one {s : Bool} {k : ℕ} : (1 : TangleB L s k k).star = 1 :=
  rfl

/-- The adjoint reverses stacking. -/
theorem star_mul {s : Bool} {k : ℕ} (T T' : TangleB L s k k) :
    (T * T').star = T'.star * T.star := by
  obtain ⟨w, hw⟩ := T
  obtain ⟨w', hw'⟩ := T'
  exact congrArg (Quot.mk _) (Subtype.ext (starWord_append w w'))

/-- The adjoint of a single box is the box with the adjoint label. -/
theorem star_box {k : ℕ} (x : L k) : (TangleB.box x).star = TangleB.box (star x) :=
  rfl

/-- The tangles `E i` are their own adjoints. -/
theorem star_jonesE {s : Bool} (k i : ℕ) :
    (TangleB.jonesE k i : TangleB L s k k).star = TangleB.jonesE k i := by
  unfold TangleB.jonesE
  split_ifs
  · rfl
  · rfl

/-- The adjoint commutes with adding a string on the right. -/
theorem star_addStrand {s : Bool} {a b : ℕ} (T : TangleB L s a b) :
    T.addStrand.star = T.star.addStrand := by
  obtain ⟨w, hw⟩ := T
  rfl

/-- The adjoint commutes with adding a string on the left. -/
theorem star_addStrandLeft {s : Bool} {a b : ℕ} (T : TangleB L s a b) :
    T.addStrandLeft.star = T.star.addStrandLeft := by
  obtain ⟨w, hw⟩ := T
  refine congrArg (Quot.mk _) (Subtype.ext ?_)
  show starWord (w.map (Slice.shift 1)) = (starWord w).map (Slice.shift 1)
  unfold starWord
  rw [List.map_reverse, List.map_map, List.map_map]
  refine congrArg List.reverse (List.map_congr_left fun g _ => ?_)
  rcases g with ⟨i, c | x⟩ <;> rfl

/-- The adjoint commutes with closing the last string around the right. -/
theorem star_closeRight {s : Bool} {a b : ℕ} (T : TangleB L s (a + 1) (b + 1)) :
    T.closeRight.star = T.star.closeRight := by
  obtain ⟨w, hw⟩ := T
  refine congrArg (Quot.mk _) (Subtype.ext ?_)
  show starWord (Slice.cap a :: (w ++ [Slice.cup b])) = Slice.cap b :: (starWord w ++ [Slice.cup a])
  rw [starWord_cons, starWord_append]
  rfl

end Adjoint

section Involutive

variable {L : ℕ → Type u} [∀ k, InvolutiveStar (L k)]

theorem starWord_starWord (w : List (Slice L)) : starWord (starWord w) = w := by
  have e : ∀ g : Slice L, g.star.star = g := by
    rintro ⟨i, (_ | _) | ⟨k, x⟩⟩
    · rfl
    · rfl
    · show ((i, Sum.inr ⟨k, star (star x)⟩) : Slice L) = (i, Sum.inr ⟨k, x⟩)
      rw [_root_.star_star]
  induction w with
  | nil => rfl
  | cons g w ih => rw [starWord_cons, starWord_append, ih]; exact congrArg (· :: w) (e g)

/-- The adjoint of tangles is an involution. -/
theorem star_star {s : Bool} {a b : ℕ} (T : TangleB L s a b) : T.star.star = T := by
  obtain ⟨w, hw⟩ := T
  exact congrArg (Quot.mk _) (Subtype.ext (starWord_starWord w))

end Involutive

/-! ### The adjoint of a combination of tangles -/

section Combination

variable {𝕜 : Type*} [RCLike 𝕜] {L : ℕ → Type u} [∀ k, InvolutiveStar (L k)]

/-- The adjoint of a multiple of a tangle is the conjugate multiple of its adjoint. -/
theorem starCombination_single {s : Bool} {a b : ℕ} (T : TangleB L s a b) (c : 𝕜) :
    TangleB.starCombination (MonoidAlgebra.single T c) =
      MonoidAlgebra.single T.star (starRingEnd 𝕜 c) := by
  unfold TangleB.starCombination
  rw [MonoidAlgebra.map_single, MonoidAlgebra.mapDomain_single]
  rfl

theorem starCombination_zero {s : Bool} {a b : ℕ} :
    TangleB.starCombination (0 : MonoidAlgebra 𝕜 (TangleB L s a b)) = 0 := by
  unfold TangleB.starCombination
  rw [MonoidAlgebra.map_zero, MonoidAlgebra.mapDomain_zero]

/-- The adjoint of combinations of tangles is additive. -/
theorem starCombination_add {s : Bool} {a b : ℕ} (x y : MonoidAlgebra 𝕜 (TangleB L s a b)) :
    TangleB.starCombination (x + y) = TangleB.starCombination x + TangleB.starCombination y := by
  unfold TangleB.starCombination
  rw [MonoidAlgebra.map_add, MonoidAlgebra.mapDomain_add]

/-- The adjoint of combinations of tangles is conjugate linear. -/
theorem starCombination_smul {s : Bool} {a b : ℕ} (c : 𝕜)
    (x : MonoidAlgebra 𝕜 (TangleB L s a b)) :
    TangleB.starCombination (c • x) = starRingEnd 𝕜 c • TangleB.starCombination x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => rw [smul_zero, starCombination_zero, smul_zero]
  | add f g hf hg => rw [smul_add, starCombination_add, hf, hg, starCombination_add, smul_add]
  | single T d =>
    rw [MonoidAlgebra.smul_single, starCombination_single, starCombination_single,
      MonoidAlgebra.smul_single, smul_eq_mul, smul_eq_mul, map_mul]

/-- The adjoint of combinations of tangles reverses products. -/
theorem starCombination_mul {s : Bool} {k : ℕ} (x y : MonoidAlgebra 𝕜 (TangleB L s k k)) :
    TangleB.starCombination (x * y) = TangleB.starCombination y * TangleB.starCombination x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => rw [zero_mul, starCombination_zero, mul_zero]
  | add f g hf hg => rw [add_mul, starCombination_add, hf, hg, starCombination_add, mul_add]
  | single T c =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => rw [mul_zero, starCombination_zero, zero_mul]
    | add f g hf hg => rw [mul_add, starCombination_add, hf, hg, starCombination_add, add_mul]
    | single T' d =>
      rw [MonoidAlgebra.single_mul_single, starCombination_single, starCombination_single,
        starCombination_single, MonoidAlgebra.single_mul_single, star_mul, map_mul, mul_comm]

/-- The adjoint of combinations of tangles is an involution. -/
theorem starCombination_starCombination {s : Bool} {a b : ℕ}
    (x : MonoidAlgebra 𝕜 (TangleB L s a b)) :
    TangleB.starCombination (TangleB.starCombination x) = x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => rw [starCombination_zero, starCombination_zero]
  | add f g hf hg => rw [starCombination_add, starCombination_add, hf, hg]
  | single T c =>
    rw [starCombination_single, starCombination_single, star_star, starRingEnd_self_apply]

end Combination

/-! ### The tensor evaluation of the adjoint -/

section Eval

variable {K : Type*} [CommRing K] [StarRing K] {I : Type*} [Fintype I] [DecidableEq I]
  {L : ℕ → Type u} [∀ k, Star (L k)]

/-- The reflected list of slices, in the form used for the tensor contraction. -/
theorem starWord_eq_adjWord (w : List (Slice L)) : starWord w = adjWord (fun _ => star) w := by
  refine congrArg List.reverse (List.map_congr_left fun g _ => ?_)
  rcases g with ⟨i, c | x⟩ <;> rfl

/-- The tensor evaluation of the adjoint of a tangle is the conjugate transpose of its
evaluation, when the matrices of adjoint labels are the conjugate transposes. -/
theorem eval_star (τ : ∀ k, L k → Matrix (Fin k → I) (Fin k → I) K)
    (hτ : ∀ k x, τ k (star x) = (τ k x).conjTranspose) {s : Bool} {a b : ℕ}
    (T : TangleB L s a b) : Tensor.eval τ T.star = (Tensor.eval τ T).conjTranspose := by
  obtain ⟨w, hw⟩ := T
  show toMat b a (wordOp τ (starWord w)) = (toMat a b (wordOp τ w)).conjTranspose
  rw [starWord_eq_adjWord]
  exact toMat_wordOp_adjWord τ _ hτ (Tensor.wf_of_valid hw)

end Eval

/-! ### Closing a tangle is surrounding it by an annular tangle -/

section Closure

variable {L : ℕ → Type u}

theorem ofWord_congr {s : Bool} {a b : ℕ} {w w' : List (Slice L)} (e : w = w')
    (h : Valid s a w b) (h' : Valid s a w' b) : TangleB.ofWord w h = TangleB.ofWord w' h' := by
  subst e
  rfl

/-- The closure of a tangle around the right: caps for all strings above its slices, cups below
them. -/
theorem closure_ofWord {s : Bool} (k : ℕ) (w : List (Slice L)) (h : Valid s k w k) :
    ∃ h' : Valid s 0
        ((List.range k).map Slice.cap ++ (w ++ (List.range k).reverse.map Slice.cup)) 0,
      TangleB.closure k (TangleB.ofWord w h) = TangleB.ofWord _ h' := by
  induction k generalizing w with
  | zero =>
    have e : w = (List.range 0).map Slice.cap ++ (w ++ (List.range 0).reverse.map Slice.cup) := by
      simp
    exact ⟨e ▸ h, ofWord_congr e _ _⟩
  | succ k ih =>
    obtain ⟨h1, e1⟩ : ∃ h1 : Valid s k (Slice.cap k :: (w ++ [Slice.cup k])) k,
        TangleB.closeRight (TangleB.ofWord w h) = TangleB.ofWord _ h1 := ⟨_, rfl⟩
    obtain ⟨h2, e2⟩ := ih _ h1
    have e : (List.range k).map Slice.cap ++ ((Slice.cap k :: (w ++ [Slice.cup k])) ++
        (List.range k).reverse.map Slice.cup) =
        (List.range (k + 1)).map Slice.cap ++ (w ++ (List.range (k + 1)).reverse.map Slice.cup) := by
      simp [List.range_succ]
    refine ⟨e ▸ h2, ?_⟩
    show TangleB.closure k (TangleB.closeRight (TangleB.ofWord w h)) = _
    rw [e1, e2]
    exact ofWord_congr e _ _

/-- Multiplying by a fixed tangle below and closing all strings around the right is surrounding
by an annular tangle. -/
theorem exists_act_eq_closure_mul {k : ℕ} (S : TangleB L false k k) :
    ∃ A : AnnularTangle L k 0, ∀ T : TangleB L false k k,
      A.act T = TangleB.closure k (T * S) := by
  obtain ⟨s, hs⟩ := S
  have hs' : Valid (L := Holed L) false (0 + (k + k) - k + k) (s.map Slice.unholed)
      (0 + (k + k)) := by
    rw [show 0 + (k + k) - k + k = k + k by omega, Nat.zero_add]
    exact (hs.add_right k).map_unholed
  have hv : Valid (L := Holed L) false 0 ((List.range k).map Slice.cap ++
      (((0, Sum.inr ⟨k, none⟩) :: s.map Slice.unholed) ++
        (List.range k).reverse.map Slice.cup)) 0 :=
    (valid_caps false 0 k).append (Valid.append (b := 0 + (k + k))
      ⟨⟨by show 0 + k ≤ 0 + (k + k); omega, rfl⟩, hs'⟩ (valid_cups false 0 k))
  have hh : holes (L := L) ((List.range k).map Slice.cap ++
      (((0, Sum.inr ⟨k, none⟩) :: s.map Slice.unholed) ++
        (List.range k).reverse.map Slice.cup)) = [k] := by
    have h1 : ∀ l : List ℕ, holes (L := L) (l.map Slice.cap) = [] := by
      intro l
      induction l with
      | nil => rfl
      | cons n l ih => rw [List.map_cons, holes_cons, ih]; rfl
    have h2 : ∀ l : List ℕ, holes (L := L) (l.map Slice.cup) = [] := by
      intro l
      induction l with
      | nil => rfl
      | cons n l ih => rw [List.map_cons, holes_cons, ih]; rfl
    rw [holes_append, holes_append, h1, h2, holes_cons, holes_map_unholed]
    rfl
  refine ⟨AnnularTangle.ofWord _ ⟨hv, hh⟩, ?_⟩
  rintro ⟨t, ht⟩
  obtain ⟨h', e'⟩ := closure_ofWord k (t ++ s) (ht.append hs)
  have e0 : t.map (Slice.shift 0) = t := by
    have e : ∀ g : Slice L, g.shift 0 = g := by
      rintro ⟨i, c⟩
      show (0 + i, c) = (i, c)
      rw [Nat.zero_add]
    exact (List.map_congr_left fun g _ => e g).trans (List.map_id' t)
  refine Eq.trans ?_ e'.symm
  refine ofWord_congr ?_ _ _
  have hc : fill t ((List.range k).map Slice.cap) = (List.range k).map Slice.cap :=
    fill_map_cap t id (List.range k)
  have hu : fill t ((List.range k).reverse.map Slice.cup) = (List.range k).reverse.map Slice.cup :=
    fill_map_cup t id (List.range k).reverse
  show fill t ((List.range k).map Slice.cap ++ (((0, Sum.inr ⟨k, none⟩) :: s.map Slice.unholed) ++
    (List.range k).reverse.map Slice.cup)) = _
  rw [fill_append, fill_append, hc, hu, fill_cons, fill_map_unholed]
  show (List.range k).map Slice.cap ++ (t.map (Slice.shift 0) ++ s ++
    (List.range k).reverse.map Slice.cup) = _
  rw [e0]

/-- Closing all strings around the right is surrounding by an annular tangle. -/
theorem exists_act_eq_closure (k : ℕ) :
    ∃ A : AnnularTangle L k 0, ∀ T : TangleB L false k k, A.act T = TangleB.closure k T := by
  obtain ⟨A, hA⟩ := exists_act_eq_closure_mul (1 : TangleB L false k k)
  exact ⟨A, fun T => (hA T).trans (by rw [mul_one])⟩

end Closure

/-! ### What every C*-planar algebra satisfies -/

section CStar

universe v

variable {𝕜 : Type*} [RCLike 𝕜] {L : ℕ → Type u} [∀ k, InvolutiveStar (L k)] {P : ℕ → Type v}
  [∀ k, Ring (P k)] [∀ k, StarRing (P k)] [∀ k, Algebra 𝕜 (P k)] [∀ k, StarModule 𝕜 (P k)]
  {incl : ∀ k, P k →ₐ[𝕜] P (k + 1)}

/-- The presenting maps of a C*-planar algebra take the adjoint of a tangle to the adjoint of
its image. -/
theorem IsCStar.toFun_star {Φ : Presentation 𝕜 L P incl} (h : Φ.IsCStar) (k : ℕ)
    (T : TangleB L false k k) :
    Φ.toFun k (MonoidAlgebra.of 𝕜 _ T.star) = star (Φ.toFun k (MonoidAlgebra.of 𝕜 _ T)) := by
  have e := h.2.2.2.1 k (MonoidAlgebra.of 𝕜 _ T)
  rw [MonoidAlgebra.of_apply, starCombination_single, map_one] at e
  exact e

/-- The inclusions of the levels of a C*-planar algebra respect the adjoints. -/
theorem IsCStar.incl_star {Φ : Presentation 𝕜 L P incl} (h : Φ.IsCStar) (k : ℕ) (p : P k) :
    incl k (star p) = star (incl k p) := by
  obtain ⟨y, rfl⟩ := Φ.surjective k p
  have e : MonoidAlgebra.mapDomain TangleB.addStrand (TangleB.starCombination y) =
      TangleB.starCombination (MonoidAlgebra.mapDomain TangleB.addStrand y) := by
    induction y using MonoidAlgebra.induction_linear with
    | zero => rw [starCombination_zero, MonoidAlgebra.mapDomain_zero, starCombination_zero]
    | add f g hf hg =>
      rw [starCombination_add, MonoidAlgebra.mapDomain_add, hf, hg, MonoidAlgebra.mapDomain_add,
        starCombination_add]
    | single T c =>
      rw [starCombination_single, MonoidAlgebra.mapDomain_single, MonoidAlgebra.mapDomain_single,
        starCombination_single, star_addStrand]
  rw [← h.2.2.2.1, ← toFun_mapDomain_addStrand, ← toFun_mapDomain_addStrand, e, h.2.2.2.1]

/-- The partition function of a C*-planar algebra is sesquilinear: the adjoint of a closed
network with unshaded outer region has the conjugate value. -/
theorem IsCStar.partitionFunction_star {Φ : Presentation 𝕜 L P incl} (h : Φ.IsCStar)
    (N : TangleB L false 0 0) :
    Φ.partitionFunction false (MonoidAlgebra.of 𝕜 _ N.star) =
      starRingEnd 𝕜 (Φ.partitionFunction false (MonoidAlgebra.of 𝕜 _ N)) := by
  apply IsPlanar.algebraMap_injective_zero h.1
  rw [← IsPlanar.toFun_zero h.1, IsCStar.toFun_star h, IsPlanar.toFun_zero h.1,
    Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, StarModule.star_smul,
    _root_.star_one]
  rfl

/-- In a C*-planar algebra the closed loop with shaded outer region has a positive real
value. -/
theorem IsCStar.loop_pos {Φ : Presentation 𝕜 L P incl} (h : Φ.IsCStar) :
    ∃ r : ℝ, 0 < r ∧ Φ.partitionFunction true
      (MonoidAlgebra.of 𝕜 _ (TangleB.closeRight (1 : TangleB L true 1 1))) = (r : 𝕜) := by
  obtain ⟨r, hr, e⟩ := h.2.2.2.2 1 1
  have e1 : TangleB.starCombination (1 : MonoidAlgebra 𝕜 (TangleB L false 1 1)) = 1 := by
    rw [MonoidAlgebra.one_def, starCombination_single, map_one]
    rfl
  rw [e1, one_mul, MonoidAlgebra.one_def, MonoidAlgebra.mapDomain_single] at e
  have e2 : Φ.partitionFunction true
      (MonoidAlgebra.of 𝕜 _ (TangleB.closeRight (1 : TangleB L true 1 1))) = (r : 𝕜) := e
  refine ⟨r, lt_of_le_of_ne hr fun h0 => ?_, e2⟩
  rw [← h0, RCLike.ofReal_zero] at e2
  exact IsPlanar.partitionFunction_loop_ne_zero h.1 true e2

/-- The partition function of a C*-planar algebra is sesquilinear on closed networks with shaded
outer region as well. -/
theorem IsCStar.partitionFunction_star_shaded {Φ : Presentation 𝕜 L P incl} (h : Φ.IsCStar)
    (N : TangleB L true 0 0) :
    Φ.partitionFunction true (MonoidAlgebra.of 𝕜 _ N.star) =
      starRingEnd 𝕜 (Φ.partitionFunction true (MonoidAlgebra.of 𝕜 _ N)) := by
  apply IsPlanar.algebraMap_injective_one h.1
  have e : ∀ M : TangleB L true 0 0, MonoidAlgebra.mapDomain TangleB.addStrandLeft
      (MonoidAlgebra.of 𝕜 _ M) = MonoidAlgebra.of 𝕜 (TangleB L false 1 1) M.addStrandLeft :=
    fun M => by
      rw [MonoidAlgebra.of_apply, MonoidAlgebra.mapDomain_single]
      rfl
  have e1 : (N.star.addStrandLeft : TangleB L false 1 1) =
      TangleB.star (N.addStrandLeft : TangleB L false 1 1) := (star_addStrandLeft N).symm
  rw [← IsPlanar.toFun_one h.1, e, e1, IsCStar.toFun_star h, ← e, IsPlanar.toFun_one h.1,
    Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, StarModule.star_smul,
    _root_.star_one]
  rfl

/-- In a C*-planar algebra the closed loop with unshaded outer region has a positive real value
as well: a loop around a loop is the closure of the adjoint of the unit on two strings times
that unit. -/
theorem IsCStar.loop_pos_unshaded {Φ : Presentation 𝕜 L P incl} (h : Φ.IsCStar) :
    ∃ r : ℝ, 0 < r ∧ Φ.partitionFunction false
      (MonoidAlgebra.of 𝕜 _ (TangleB.closeRight (1 : TangleB L false 1 1))) = (r : 𝕜) := by
  obtain ⟨r2, hr2, e2⟩ := IsCStar.loop_pos h
  obtain ⟨r, hr, e⟩ := h.2.2.2.2 2 1
  have e1 : TangleB.starCombination (1 : MonoidAlgebra 𝕜 (TangleB L false 2 2)) = 1 := by
    rw [MonoidAlgebra.one_def, starCombination_single, map_one]
    rfl
  rw [e1, one_mul, MonoidAlgebra.one_def, MonoidAlgebra.mapDomain_single] at e
  obtain ⟨A, hA⟩ := exists_act_eq_closure (L := L) 1
  have h3 := IsPlanar.toFun_act_network_shaded h.1 A
    (MonoidAlgebra.of 𝕜 _ (TangleB.closeRight (1 : TangleB L true 1 1)))
  rw [e2, MonoidAlgebra.of_apply, MonoidAlgebra.mapDomain_single, MonoidAlgebra.mapDomain_single,
    hA, hA] at h3
  have h4 : Φ.toFun 0 (MonoidAlgebra.of 𝕜 _ (TangleB.closure 1 (1 : TangleB L false 1 1))) =
      algebraMap 𝕜 (P 0) (Φ.partitionFunction false
        (MonoidAlgebra.of 𝕜 _ (TangleB.closeRight (1 : TangleB L false 1 1)))) :=
    IsPlanar.toFun_zero h.1 _
  rw [h4, Algebra.algebraMap_eq_smul_one, smul_smul, ← Algebra.algebraMap_eq_smul_one] at h3
  have h5 := partitionFunction_false_eq Φ (IsPlanar.algebraMap_injective_zero h.1) _ _ h3
  have h6 : Φ.partitionFunction false (MonoidAlgebra.single
      (TangleB.closure 1 (TangleB.addStrandLeft (TangleB.closeRight (1 : TangleB L true 1 1)))) 1) =
      (r : 𝕜) := e
  have hne := IsPlanar.partitionFunction_loop_ne_zero h.1 false
  set d := Φ.partitionFunction false
    (MonoidAlgebra.of 𝕜 _ (TangleB.closeRight (1 : TangleB L false 1 1))) with hd
  have h7 : (r2 : 𝕜) * d = (r : 𝕜) := h5.symm.trans h6
  have hr2' : (r2 : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hr2.ne'
  have h8 : d = ((r / r2 : ℝ) : 𝕜) := by
    rw [RCLike.ofReal_div, ← h7, mul_div_cancel_left₀ _ hr2']
  refine ⟨r / r2, lt_of_le_of_ne (div_nonneg hr hr2.le) fun h0 => hne ?_, h8⟩
  rw [h8, ← h0, RCLike.ofReal_zero]

/-- A C*-planar algebra is non-degenerate in the form of the source: a combination of tangles
presents zero exactly when the partition function vanishes on all its closures by annular
tangles, so the presenting maps are determined by the partition function. -/
theorem IsCStar.toFun_eq_zero_iff {Φ : Presentation 𝕜 L P incl} (h : Φ.IsCStar) (k : ℕ)
    (x : MonoidAlgebra 𝕜 (TangleB L false k k)) :
    Φ.toFun k x = 0 ↔ ∀ A : AnnularTangle L k 0,
      Φ.partitionFunction false (MonoidAlgebra.mapDomain A.act x) = 0 := by
  constructor
  · intro hx A
    exact partitionFunction_false_eq Φ (IsPlanar.algebraMap_injective_zero h.1) _ 0
      ((Φ.annular k 0 A x hx).trans (map_zero _).symm)
  · intro hx
    refine h.2.2.1 k x fun A => ?_
    rw [IsPlanar.toFun_zero h.1, hx A, map_zero]

/-- Two combinations of tangles present the same element of a C*-planar algebra exactly when
the partition function takes the same values on all their closures by annular tangles. -/
theorem IsCStar.toFun_eq_iff {Φ : Presentation 𝕜 L P incl} (h : Φ.IsCStar) (k : ℕ)
    (x y : MonoidAlgebra 𝕜 (TangleB L false k k)) :
    Φ.toFun k x = Φ.toFun k y ↔ ∀ A : AnnularTangle L k 0,
      Φ.partitionFunction false (MonoidAlgebra.mapDomain A.act x) =
        Φ.partitionFunction false (MonoidAlgebra.mapDomain A.act y) := by
  rw [← sub_eq_zero, ← map_sub, IsCStar.toFun_eq_zero_iff h]
  refine forall_congr' fun A => ?_
  have e : MonoidAlgebra.mapDomain A.act (x - y) + MonoidAlgebra.mapDomain A.act y =
      MonoidAlgebra.mapDomain A.act x := by
    rw [← MonoidAlgebra.mapDomain_add, sub_add_cancel]
  rw [← e, IsPlanar.partitionFunction_add h.1]
  exact add_eq_right.symm

/-- Every level of a C*-planar algebra is a finite-dimensional algebra. -/
theorem IsCStar.finiteDimensional {Φ : Presentation 𝕜 L P incl} (h : Φ.IsCStar) (k : ℕ) :
    FiniteDimensional 𝕜 (P k) :=
  h.2.1 k

end CStar

/-! ### The planar algebra of tensors is a C*-planar algebra -/

section TensorRing

variable (K : Type*) [CommRing K] (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I]

/-- Multiplying a combination of tangles by a box below and closing all strings around the
right presents the trace of the product of the two matrices. -/
theorem tensor_toFun_mapDomain_closure_mul_box (k : ℕ) (N : Matrix (Fin k → I) (Fin k → I) K)
    (x : MonoidAlgebra K (TangleB (fun k => Matrix (Fin k → I) (Fin k → I) K) false k k)) :
    (tensor K I).toFun 0
        (MonoidAlgebra.mapDomain (fun T => TangleB.closure k (T * TangleB.box N)) x) =
      algebraMap K _ (Matrix.trace ((tensor K I).toFun k x * N)) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp [MonoidAlgebra.mapDomain_zero]
  | add f g hf hg =>
    rw [MonoidAlgebra.mapDomain_add, map_add, map_add, add_mul, Matrix.trace_add, map_add, hf, hg]
  | single T c =>
    rw [MonoidAlgebra.mapDomain_single]
    show Tensor.toFun (fun _ x => x) 0 (MonoidAlgebra.single _ c) =
      algebraMap K _ (Matrix.trace (Tensor.toFun (fun _ x => x) k (MonoidAlgebra.single T c) * N))
    rw [Tensor.toFun_single, Tensor.toFun_single, Tensor.eval_closure, Tensor.eval_mul,
      Tensor.eval_box, Matrix.smul_mul, Matrix.trace_smul]
    ext α β
    rw [Matrix.algebraMap_matrix_apply, if_pos (Subsingleton.elim α β)]
    rfl

/-- The planar algebra of tensors is non-degenerate: a matrix whose product with every matrix
has trace zero is zero. -/
theorem tensor_isNondegenerate : (tensor K I).IsNondegenerate := by
  intro k x hx
  ext α β
  obtain ⟨A, hA⟩ := exists_act_eq_closure_mul
    (TangleB.box (L := fun k => Matrix (Fin k → I) (Fin k → I) K) (Matrix.single β α (1 : K)))
  have h1 := hx A
  rw [funext hA, tensor_toFun_mapDomain_closure_mul_box, Matrix.trace_mul_single] at h1
  have h2 := tensor_algebraMap_injective K I 0 (h1.trans (map_zero _).symm)
  rw [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, mul_one] at h2
  exact h2

end TensorRing

section Tensor

variable (𝕜 : Type*) [RCLike 𝕜] (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I]

/-- The presenting maps of the planar algebra of tensors take the adjoint of a tangle to the
conjugate transpose. -/
theorem tensor_toFun_star {k : ℕ}
    (T : TangleB (fun k => Matrix (Fin k → I) (Fin k → I) 𝕜) false k k) :
    (tensor 𝕜 I).toFun k (MonoidAlgebra.of 𝕜 _ T.star) =
      ((tensor 𝕜 I).toFun k (MonoidAlgebra.of 𝕜 _ T)).conjTranspose := by
  rw [tensor_toFun_of, tensor_toFun_of]
  exact eval_star _ (fun _ _ => rfl) T

/-- The presenting maps of the planar algebra of tensors take the adjoint of a combination of
tangles to the conjugate transpose. -/
theorem tensor_toFun_starCombination {k : ℕ}
    (y : MonoidAlgebra 𝕜 (TangleB (fun k => Matrix (Fin k → I) (Fin k → I) 𝕜) false k k)) :
    (tensor 𝕜 I).toFun k (TangleB.starCombination y) =
      ((tensor 𝕜 I).toFun k y).conjTranspose := by
  induction y using MonoidAlgebra.induction_linear with
  | zero => rw [starCombination_zero, map_zero, Matrix.conjTranspose_zero]
  | add f g hf hg => rw [starCombination_add, map_add, map_add, hf, hg, Matrix.conjTranspose_add]
  | single T c =>
    rw [starCombination_single]
    show Tensor.toFun (fun _ x => x) k (MonoidAlgebra.single T.star _) =
      (Tensor.toFun (fun _ x => x) k (MonoidAlgebra.single T c)).conjTranspose
    rw [Tensor.toFun_single, Tensor.toFun_single, Matrix.conjTranspose_smul,
      eval_star (fun _ x => x) (fun _ _ => rfl) T]
    rfl

/-- The partition function of the closure around the left of a combination of tangles is the
trace of the matrix that the combination presents. -/
theorem tensor_partitionFunction_mapDomain_closureLeft (k : ℕ)
    (x : MonoidAlgebra 𝕜 (TangleB (fun k => Matrix (Fin k → I) (Fin k → I) 𝕜) false k k)) :
    (tensor 𝕜 I).partitionFunction (shade false k)
        (MonoidAlgebra.mapDomain (TangleB.closureLeft k) x) =
      Matrix.trace ((tensor 𝕜 I).toFun k x) := by
  rw [tensor_partitionFunction]
  induction x using MonoidAlgebra.induction_linear with
  | zero => rw [MonoidAlgebra.mapDomain_zero, map_zero, map_zero, Matrix.trace_zero]
  | add f g hf hg => rw [MonoidAlgebra.mapDomain_add, map_add, map_add, Matrix.trace_add, hf, hg]
  | single T c =>
    rw [MonoidAlgebra.mapDomain_single, Tensor.Z_single, Tensor.eval_closureLeft]
    show c * _ = Matrix.trace (Tensor.toFun (fun _ x => x) k (MonoidAlgebra.single T c))
    rw [Tensor.toFun_single, Matrix.trace_smul, smul_eq_mul]

/-- The trace of the conjugate transpose of a matrix times the matrix is the sum of the squares
of the absolute values of its entries. -/
theorem trace_conjTranspose_mul_self {n : Type*} [Fintype n] (M : Matrix n n 𝕜) :
    Matrix.trace (M.conjTranspose * M) = ((∑ j, ∑ i, ‖M i j‖ ^ 2 : ℝ) : 𝕜) := by
  rw [Matrix.trace, RCLike.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, RCLike.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.conjTranspose_apply, RCLike.star_def, RCLike.conj_mul, RCLike.ofReal_pow]

/-- In the planar algebra of tensors the closure around the left of the adjoint of a combination
of tangles times the combination has the sum of the squares of the absolute values of the
entries of its matrix as partition function. -/
theorem tensor_partitionFunction_star_mul_self (k : ℕ)
    (y : MonoidAlgebra 𝕜 (TangleB (fun k => Matrix (Fin k → I) (Fin k → I) 𝕜) false k k)) :
    (tensor 𝕜 I).partitionFunction (shade false k)
        (MonoidAlgebra.mapDomain (TangleB.closureLeft k) (TangleB.starCombination y * y)) =
      ((∑ j, ∑ i, ‖(tensor 𝕜 I).toFun k y i j‖ ^ 2 : ℝ) : 𝕜) := by
  rw [tensor_partitionFunction_mapDomain_closureLeft, map_mul, tensor_toFun_starCombination,
    trace_conjTranspose_mul_self]

/-- The planar algebra of tensors over the real or complex numbers is a C*-planar algebra. -/
theorem tensor_isCStar : (tensor 𝕜 I).IsCStar := by
  refine ⟨tensor_isPlanar 𝕜 I, fun k => inferInstance, tensor_isNondegenerate 𝕜 I,
    fun k y => tensor_toFun_starCombination 𝕜 I y,
    fun k y => ⟨_, ?_, tensor_partitionFunction_star_mul_self 𝕜 I k y⟩⟩
  exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => sq_nonneg _

/-- Every presentation of the matrices on colourings whose presenting maps are the tensor
evaluation is a C*-planar algebra, over the real or complex numbers. -/
theorem isCStar_of_toFun_eq_tensor
    (Φ : Presentation 𝕜 (fun k => Matrix (Fin k → I) (Fin k → I) 𝕜)
      (fun k => Matrix (Fin k → I) (Fin k → I) 𝕜) (inclMat 𝕜 I))
    (hΦ : Φ.toFun = Tensor.toFun fun _ x => x) : Φ.IsCStar := by
  have e : Φ = tensor 𝕜 I := by
    cases Φ
    cases hΦ
    rfl
  rw [e]
  exact tensor_isCStar 𝕜 I

end Tensor

/-! ### The Temperley–Lieb planar algebra -/

/-- The Temperley–Lieb planar algebra with a loop value `δ ≥ 2` is a C*-planar algebra: the flat
tangles present the Temperley–Lieb algebras, whose adjoint reflects diagrams, and the closure is
the Markov trace, which is positive. -/
theorem temperleyLieb_isCStar [∀ k, InvolutiveStar (NoLabel k)] {δ : ℝ} (hδ : 2 ≤ δ) :
    (TemperleyLiebB.TL.presentation ℂ (δ : ℂ)).IsCStar :=
  TemperleyLiebB.TL.presentation_isCStar hδ

/-! ### Planar algebras on the scalars: C* exactly for positive units -/

section ChargeStar

variable {L : ℕ → Type u} [∀ k, Star (L k)]

/-- Reflecting a slice adds one to the charge of a cup, which becomes a cap, and removes one from
the charge of a cap. -/
theorem charge_star_slice (s : Bool) (g : Slice L) :
    2 * g.star.charge s = 2 * g.charge s + g.top - g.bot := by
  rcases g with ⟨i, (_ | _) | x⟩
  · show 2 * (if shade s (i + 1) then (1 : ℤ) else 0) =
      2 * (if shade s (i + 1) then (0 : ℤ) else -1) + ((2 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)
    cases shade s (i + 1) <;> simp
  · show 2 * (if shade s (i + 1) then (0 : ℤ) else -1) =
      2 * (if shade s (i + 1) then (1 : ℤ) else 0) + ((0 : ℕ) : ℤ) - ((2 : ℕ) : ℤ)
    cases shade s (i + 1) <;> simp
  · show 2 * (0 : ℤ) = 2 * 0 + (x.1 : ℤ) - x.1
    ring

/-- Reflecting a list of slices changes twice its charge by the number of its end points at the
top minus the number at the bottom. -/
theorem charge_starWord {s : Bool} {a b : ℕ} {w : List (Slice L)} (h : Valid s a w b) :
    2 * charge s (starWord w) = 2 * charge s w + a - b := by
  induction w generalizing a with
  | nil =>
    have h' : a = b := h
    subst h'
    show 2 * (0 : ℤ) = 2 * 0 + (a : ℤ) - a
    ring
  | cons g w ih =>
    obtain ⟨hg, hw⟩ := h
    have htop := hg.pos_add_top_le
    have e : ((a - g.top + g.bot : ℕ) : ℤ) = (a : ℤ) - g.top + g.bot := by
      have : g.top ≤ a := by omega
      push_cast [Nat.cast_sub this]
      ring
    rw [starWord_cons, charge_append, charge_cons, charge_cons, charge_nil, mul_add, ih hw, e,
      add_zero, charge_star_slice]
    ring

/-- A tangle with as many end points at the bottom as at the top and its adjoint have the same
charge. -/
theorem charge_star {s : Bool} {k : ℕ} (T : TangleB L s k k) : T.star.charge = T.charge := by
  obtain ⟨w, hw⟩ := T
  have h := charge_starWord hw
  show charge s (starWord w) = charge s w
  omega

end ChargeStar

section ChargedRing

variable {K : Type*} [CommRing K] (L : ℕ → Type u) (c : Kˣ)

/-- The partition function of a combination of closed networks: the combination of the powers of
the unit with the charges as exponents. -/
theorem charged_partitionFunction (s : Bool) (x : MonoidAlgebra K (TangleB L s 0 0)) :
    (charged L c).partitionFunction s x = MonoidAlgebra.lift K K _ (chargeHom c s 0) x := by
  cases s
  · exact partitionFunction_false_eq _ Function.injective_id _ _ rfl
  · refine partitionFunction_true_eq _ Function.injective_id _ _ ?_
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp [MonoidAlgebra.mapDomain_zero]
    | add f g hf hg => rw [MonoidAlgebra.mapDomain_add, map_add, map_add, map_add, hf, hg]
    | single T a =>
      rw [MonoidAlgebra.mapDomain_single]
      show chargeFun c 1 (MonoidAlgebra.single T.addStrandLeft a) = _
      rw [chargeFun_single, MonoidAlgebra.lift_single, TangleB.charge_addStrandLeft]
      rfl

/-- This presentation is non-degenerate: closing all strings multiplies the value by a unit. -/
theorem charged_isNondegenerate : (charged L c).IsNondegenerate := by
  intro k x hx
  obtain ⟨A, -⟩ := exists_act_eq_closure (L := L) k
  obtain ⟨n, hn⟩ := A.exists_charge_act
  have key : ∀ y : MonoidAlgebra K (TangleB L false k k),
      chargeFun c 0 (MonoidAlgebra.mapDomain A.act y) = ((c ^ n : Kˣ) : K) * chargeFun c k y := by
    intro y
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp [MonoidAlgebra.mapDomain_zero]
    | add f g hf hg => rw [MonoidAlgebra.mapDomain_add, map_add, map_add, hf, hg, mul_add]
    | single T a =>
      rw [MonoidAlgebra.mapDomain_single, chargeFun_single, chargeFun_single, hn, zpow_add,
        Units.val_mul]
      ring
  have h1 : chargeFun c 0 (MonoidAlgebra.mapDomain A.act x) = 0 := hx A
  rw [key] at h1
  exact (Units.mul_right_eq_zero _).mp h1

/-- Closing all strings around the left adds a constant to the charge. -/
theorem exists_charge_closureLeft (s : Bool) (k : ℕ) :
    ∃ m : ℤ, ∀ T : TangleB L s k k, (TangleB.closureLeft k T).charge = m + T.charge := by
  refine ⟨charge (shade s k) ((List.range k).map (Slice.cap (L := L))) +
    charge (shade s k) ((List.range k).reverse.map (Slice.cup (L := L))), ?_⟩
  rintro ⟨w, hw⟩
  show charge (shade s k) ((List.range k).map Slice.cap ++ (w.map (Slice.shift k) ++
    (List.range k).reverse.map Slice.cup)) = _ + charge s w
  rw [charge_append, charge_append, charge_map_shift, shade_shade]
  ring

/-- The partition function of the closure around the left of a combination of tangles is a
power of the unit times the value of the combination. -/
theorem exists_charged_partitionFunction_closureLeft (k : ℕ) :
    ∃ m : ℤ, ∀ z : MonoidAlgebra K (TangleB L false k k),
      (charged L c).partitionFunction (shade false k)
          (MonoidAlgebra.mapDomain (TangleB.closureLeft k) z) =
        ((c ^ m : Kˣ) : K) * (charged L c).toFun k z := by
  obtain ⟨m, hm⟩ := exists_charge_closureLeft L false k
  refine ⟨m, fun z => ?_⟩
  rw [charged_partitionFunction]
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp [MonoidAlgebra.mapDomain_zero]
  | add f g hf hg => rw [MonoidAlgebra.mapDomain_add, map_add, map_add, hf, hg, mul_add]
  | single T a =>
    rw [MonoidAlgebra.mapDomain_single, MonoidAlgebra.lift_single]
    show a • ((c ^ (TangleB.closureLeft k T).charge : Kˣ) : K) =
      ((c ^ m : Kˣ) : K) * chargeFun c k (MonoidAlgebra.single T a)
    rw [chargeFun_single, hm, zpow_add, Units.val_mul, smul_eq_mul]
    ring

end ChargedRing

section Charged

variable {𝕜 : Type*} [RCLike 𝕜] (L : ℕ → Type u) [∀ k, InvolutiveStar (L k)]

/-- With a real unit, this presentation takes the adjoint of a combination of tangles to the
conjugate of its value. -/
theorem charged_toFun_starCombination (c : 𝕜ˣ) (hc : star (c : 𝕜) = c) (k : ℕ)
    (y : MonoidAlgebra 𝕜 (TangleB L false k k)) :
    (charged L c).toFun k (TangleB.starCombination y) = star ((charged L c).toFun k y) := by
  induction y using MonoidAlgebra.induction_linear with
  | zero => rw [starCombination_zero, map_zero, star_zero]
  | add f g hf hg => rw [starCombination_add, map_add, map_add, hf, hg, star_add]
  | single T a =>
    rw [starCombination_single]
    show chargeFun c k (MonoidAlgebra.single T.star _) =
      star (chargeFun c k (MonoidAlgebra.single T a))
    rw [chargeFun_single, chargeFun_single, charge_star, star_mul', Units.val_zpow_eq_zpow_val,
      star_zpow₀, hc]
    rfl

/-- This presentation is a C*-planar algebra exactly when the unit is a positive real number. -/
theorem charged_isCStar_iff (c : 𝕜ˣ) :
    (charged L c).IsCStar ↔ ∃ r : ℝ, 0 < r ∧ (c : 𝕜) = (r : 𝕜) := by
  constructor
  · intro h
    obtain ⟨r, hr, e⟩ := IsCStar.loop_pos_unshaded h
    exact ⟨r, hr, (charged_partitionFunction_loop L c).1.symm.trans e⟩
  · rintro ⟨r, hr, e⟩
    have hc : star (c : 𝕜) = c := by rw [e, RCLike.star_def, RCLike.conj_ofReal]
    refine ⟨charged_isPlanar L c, fun k => inferInstanceAs (Module.Finite 𝕜 𝕜),
      charged_isNondegenerate L c, charged_toFun_starCombination L c hc, fun k y => ?_⟩
    obtain ⟨m, hm⟩ := exists_charged_partitionFunction_closureLeft L c k
    refine ⟨r ^ m * ‖(charged L c).toFun k y‖ ^ 2, mul_nonneg (zpow_nonneg hr.le m) (sq_nonneg _),
      ?_⟩
    rw [hm, map_mul, charged_toFun_starCombination L c hc, RCLike.star_def, RCLike.conj_mul,
      Units.val_zpow_eq_zpow_val, e, RCLike.ofReal_mul, RCLike.ofReal_zpow, RCLike.ofReal_pow]

/-- The planar algebra in which a tangle is presented by minus one raised to its charge is not a
C*-planar algebra: its closed loops have the value minus one. -/
theorem charged_neg_one_not_isCStar : ¬ (charged (K := 𝕜) L (-1)).IsCStar := by
  intro h
  obtain ⟨r, hr, e⟩ := IsCStar.loop_pos h
  rw [(charged_partitionFunction_loop L (-1 : 𝕜ˣ)).2] at e
  have e' := congrArg RCLike.re e
  rw [RCLike.ofReal_re, inv_neg_one, Units.val_neg, Units.val_one, map_neg, RCLike.one_re] at e'
  linarith

/-- A C*-planar algebra need not be spherical: with a positive unit other than one this
presentation is a C*-planar algebra whose two traces on one string differ, the left one being
the inverse unit and the right one the unit times the square of the absolute value of an
element. -/
theorem charged_isCStar_not_isSpherical (c : 𝕜ˣ) {r : ℝ} (hr : 0 < r) (hc : (c : 𝕜) = (r : 𝕜))
    (h1 : r ≠ 1) :
    (charged L c).IsCStar ∧ ¬ (charged L c).IsSpherical ∧
      ∀ y : MonoidAlgebra 𝕜 (TangleB L false 1 1),
        (charged L c).partitionFunction (shade false 1)
            (MonoidAlgebra.mapDomain (TangleB.closureLeft 1) (TangleB.starCombination y * y)) =
          ((r⁻¹ * ‖(charged L c).toFun 1 y‖ ^ 2 : ℝ) : 𝕜) ∧
        (charged L c).partitionFunction false
            (MonoidAlgebra.mapDomain (TangleB.closure 1) (TangleB.starCombination y * y)) =
          ((r * ‖(charged L c).toFun 1 y‖ ^ 2 : ℝ) : 𝕜) := by
  have hinv : ((c⁻¹ : 𝕜ˣ) : 𝕜) = ((r⁻¹ : ℝ) : 𝕜) := by
    rw [Units.val_inv_eq_inv_val, hc, RCLike.ofReal_inv]
  have hstar : star (c : 𝕜) = c := by rw [hc, RCLike.star_def, RCLike.conj_ofReal]
  refine ⟨(charged_isCStar_iff L c).2 ⟨r, hr, hc⟩, fun hs => h1 ?_, fun y => ?_⟩
  · have e := (charged_isSpherical_iff L c).1 hs
    rw [hc, hinv] at e
    have e' : r = r⁻¹ := RCLike.ofReal_injective e
    have e2 : r * r = 1 := (congrArg (r * ·) e').trans (mul_inv_cancel₀ hr.ne')
    nlinarith
  · have hz : chargeFun c 1 (TangleB.starCombination y * y) =
        ((‖(charged L c).toFun 1 y‖ ^ 2 : ℝ) : 𝕜) := by
      show (charged L c).toFun 1 (TangleB.starCombination y * y) = _
      rw [map_mul, charged_toFun_starCombination L c hstar, RCLike.star_def, RCLike.conj_mul,
        RCLike.ofReal_pow]
    constructor
    · refine (Presentation.ofCharge_partitionFunction_closureLeft_one L c _).trans ?_
      rw [hinv, hz, RCLike.ofReal_mul]
    · refine (Presentation.ofCharge_partitionFunction_closure_one L c _).trans ?_
      rw [hc, hz, RCLike.ofReal_mul]

end Charged

/-! ### The forms of a C*-planar algebra are positive definite -/

section Positive

universe v

variable {𝕜 : Type*} [RCLike 𝕜] {L : ℕ → Type u} [∀ k, InvolutiveStar (L k)] {P : ℕ → Type v}
  [∀ k, Ring (P k)] [∀ k, StarRing (P k)] [∀ k, Algebra 𝕜 (P k)] [∀ k, StarModule 𝕜 (P k)]
  {incl : ∀ k, P k →ₐ[𝕜] P (k + 1)}

/-- The form of the closure around the left is positive definite, with no assumption of
sphericity: the closure around the left of the adjoint of a combination of tangles times that
combination has a positive real value, unless the combination presents zero. -/
theorem IsCStar.partitionFunction_closureLeft_star_mul_self_pos {Φ : Presentation 𝕜 L P incl}
    (h : Φ.IsCStar) (k : ℕ) (y : MonoidAlgebra 𝕜 (TangleB L false k k))
    (hy : Φ.toFun k y ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ Φ.partitionFunction (shade false k)
      (MonoidAlgebra.mapDomain (TangleB.closureLeft k) (TangleB.starCombination y * y)) =
        (r : 𝕜) := by
  obtain ⟨r, hr, e⟩ := h.2.2.2.2 k y
  refine ⟨r, lt_of_le_of_ne hr fun h0 => hy ?_, e⟩
  refine Presentation.IsCStar.toFun_eq_zero_of_closureLeft_eq_zero h k y ?_
  rw [e, ← h0, RCLike.ofReal_zero]

/-- The form of the closure around the right is positive definite as well: Proposition 1.33 of
Jones, (i) implies (ii). -/
theorem IsCStar.partitionFunction_closure_star_mul_self_pos {Φ : Presentation 𝕜 L P incl}
    (h : Φ.IsCStar) (k : ℕ) (y : MonoidAlgebra 𝕜 (TangleB L false k k))
    (hy : Φ.toFun k y ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ Φ.partitionFunction false
      (MonoidAlgebra.mapDomain (TangleB.closure k) (TangleB.starCombination y * y)) =
        (r : 𝕜) := by
  obtain ⟨r, hr, e⟩ := Presentation.IsCStar.closureValue_star_mul_self h k y
  refine ⟨r, lt_of_le_of_ne hr fun h0 => hy ?_, e⟩
  refine Presentation.IsCStar.toFun_eq_zero_of_closureValue_eq_zero h k y ?_
  rw [e, ← h0, RCLike.ofReal_zero]

/-- The inequality of Cauchy and Schwarz at the combinations of length zero: if the closure
around the left of the adjoint of a combination of tangles times that combination has the value
zero, then so has the closure of its adjoint times any other combination. -/
theorem IsCStar.partitionFunction_closureLeft_star_mul_eq_zero {Φ : Presentation 𝕜 L P incl}
    (h : Φ.IsCStar) (k : ℕ) (x y : MonoidAlgebra 𝕜 (TangleB L false k k))
    (hx : Φ.partitionFunction (shade false k)
      (MonoidAlgebra.mapDomain (TangleB.closureLeft k) (TangleB.starCombination x * x)) = 0) :
    Φ.partitionFunction (shade false k)
      (MonoidAlgebra.mapDomain (TangleB.closureLeft k) (TangleB.starCombination x * y)) = 0 := by
  have h0 := Presentation.IsCStar.toFun_eq_zero_of_closureLeft_eq_zero h k x hx
  rw [Φ.partitionFunction_closureLeft_congr k (y' := (0 : 𝕜) • 1)
      (by rw [map_mul, h.2.2.2.1, h0, _root_.star_zero, zero_mul, zero_smul, map_zero]),
    MonoidAlgebra.mapDomain_smul, Presentation.IsPlanar.partitionFunction_smul h.1, zero_mul]

/-- Positivity may be read on either side: a presentation is a C*-planar algebra exactly when it
has the other properties and the closure around the right of the adjoint of every combination
of tangles times that combination has a non-negative real value. -/
theorem isCStar_iff_closure (Φ : Presentation 𝕜 L P incl) :
    Φ.IsCStar ↔ Φ.IsPlanar ∧ (∀ k, Module.Finite 𝕜 (P k)) ∧ Φ.IsNondegenerate ∧
      (∀ (k : ℕ) (y : MonoidAlgebra 𝕜 (TangleB L false k k)),
        Φ.toFun k (TangleB.starCombination y) = star (Φ.toFun k y)) ∧
      ∀ (k : ℕ) (y : MonoidAlgebra 𝕜 (TangleB L false k k)), ∃ r : ℝ, 0 ≤ r ∧
        Φ.partitionFunction false
          (MonoidAlgebra.mapDomain (TangleB.closure k) (TangleB.starCombination y * y)) =
            (r : 𝕜) :=
  ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, Presentation.IsCStar.closureValue_star_mul_self h⟩,
    fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
      Presentation.IsPlanar.closureLeft_star_mul_self_nonneg h.1 h.2.2.2.2⟩⟩

omit [∀ k, StarRing (P k)] [∀ k, StarModule 𝕜 (P k)] in
/-- Proposition 1.33 of Jones, (ii) implies (i): in a planar algebra with an involution on the
labels, a form that is positive definite makes the presentation non-degenerate. -/
theorem isNondegenerate_of_closure_pos (Φ : Presentation 𝕜 L P incl) (hΦ : Φ.IsPlanar)
    (hpos : ∀ (k : ℕ) (y : MonoidAlgebra 𝕜 (TangleB L false k k)), Φ.toFun k y ≠ 0 →
      ∃ r : ℝ, 0 < r ∧ Φ.partitionFunction false
        (MonoidAlgebra.mapDomain (TangleB.closure k) (TangleB.starCombination y * y)) = (r : 𝕜)) :
    Φ.IsNondegenerate := by
  intro k x hx
  have hzero : ∀ y : MonoidAlgebra 𝕜 (TangleB L false k k),
      Φ.toFun 0 (MonoidAlgebra.mapDomain (TangleB.closure k) (x * y)) = 0 := by
    intro y
    induction y using MonoidAlgebra.induction_linear with
    | zero => rw [mul_zero, MonoidAlgebra.mapDomain_zero, map_zero]
    | add f g hf hg => rw [mul_add, MonoidAlgebra.mapDomain_add, map_add, hf, hg, add_zero]
    | single S c =>
      obtain ⟨A, hA⟩ := exists_act_eq_closure_mul S
      have e : MonoidAlgebra.mapDomain (TangleB.closure k) (x * MonoidAlgebra.single S c) =
          c • MonoidAlgebra.mapDomain A.act x := by
        clear hx
        induction x using MonoidAlgebra.induction_linear with
        | zero => rw [zero_mul, MonoidAlgebra.mapDomain_zero, MonoidAlgebra.mapDomain_zero, smul_zero]
        | add f g hf hg =>
          rw [add_mul, MonoidAlgebra.mapDomain_add, MonoidAlgebra.mapDomain_add, hf, hg, smul_add]
        | single T d =>
          rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.mapDomain_single,
            MonoidAlgebra.mapDomain_single, MonoidAlgebra.smul_single, smul_eq_mul, hA, mul_comm d]
      rw [e, map_smul, hx A, smul_zero]
  by_contra hne
  obtain ⟨r, hr, e⟩ := hpos k x hne
  have h0 : Φ.partitionFunction false
      (MonoidAlgebra.mapDomain (TangleB.closure k) (TangleB.starCombination x * x)) = 0 := by
    rw [TangleB.mapDomain_closure_mul_comm]
    exact partitionFunction_false_eq Φ (IsPlanar.algebraMap_injective_zero hΦ) _ 0
      ((hzero _).trans (map_zero _).symm)
  rw [h0] at e
  exact hr.ne' (RCLike.ofReal_eq_zero.mp e.symm)

/-- In a C*-planar algebra an element whose adjoint times itself is zero is zero. -/
theorem IsCStar.eq_zero_of_star_mul_self {Φ : Presentation 𝕜 L P incl} (h : Φ.IsCStar)
    (k : ℕ) (a : P k) (ha : star a * a = 0) : a = 0 := by
  obtain ⟨y, rfl⟩ := Φ.surjective k a
  refine Presentation.IsCStar.toFun_eq_zero_of_closureValue_eq_zero h k y ?_
  refine Presentation.IsPlanar.closureValue_eq_zero h.1 k _
    (Φ.toFun_mapDomain_closure_eq_zero k _ ?_)
  rw [map_mul, h.2.2.2.1 k y, ha]

/-- Corollary 1.36 of Jones: every level of a C*-planar algebra is a semisimple algebra, whether
or not it is spherical: it is finite-dimensional, and an element whose adjoint times itself is
zero is zero, so there are no nilpotent ideals. -/
theorem IsCStar.isSemisimpleRing {Φ : Presentation 𝕜 L P incl} (h : Φ.IsCStar)
    (k : ℕ) : IsSemisimpleRing (P k) := by
  have : Module.Finite 𝕜 (P k) := h.2.1 k
  have : IsArtinianRing (P k) := IsArtinianRing.of_finite 𝕜 (P k)
  exact Canon.isSemisimpleRing_of_star_mul_self_eq_zero fun a =>
    IsCStar.eq_zero_of_star_mul_self h k a

/-- In a spherical C*-planar algebra the closed loop has a real value that is at least one: the
image of the tangle `E 1` on two strings divided by this value is a self-adjoint idempotent,
whose trace is the inverse square of the value, and its complement has non-negative trace. -/
theorem IsCStar.one_le_loop {Φ : Presentation 𝕜 L P incl} (h : Φ.IsCStar) (hs : Φ.IsSpherical) :
    ∃ r : ℝ, 1 ≤ r ∧ Φ.partitionFunction false
      (MonoidAlgebra.of 𝕜 _ (TangleB.closeRight (1 : TangleB L false 1 1))) = (r : 𝕜) :=
  Presentation.IsCStar.exists_one_le_loopParameter h hs

end Positive

/-! ### Presentations that miss one condition -/

section NearMisses

open StarModels

/-- The presenting maps of the model over the dual numbers take the adjoint of a combination of
tangles to the adjoint of its image. -/
theorem dual_toFun_starCombination (k : ℕ)
    (y : MonoidAlgebra ℝ (TangleB DualLabel false k k)) :
    dual.toFun k (TangleB.starCombination y) = star (dual.toFun k y) :=
  dual.toFun_starCombination_of_star k (fun T => by
    obtain ⟨w, hw⟩ := T
    have e := ofWord_congr (starWord_eq_adjWord w) hw.star (hw.adjWord fun _ x => x)
    exact (congrArg (fun S => dual.toFun k (MonoidAlgebra.of ℝ _ S)) e).trans
      (dual_toFun_adjWord w hw _)) y

/-- The form of the model over the dual numbers is positive. -/
theorem dual_form_nonneg (k : ℕ) (y : MonoidAlgebra ℝ (TangleB DualLabel false k k)) :
    ∃ r : ℝ, 0 ≤ r ∧ dual.partitionFunction (shade false k)
      (MonoidAlgebra.mapDomain (TangleB.closureLeft k) (TangleB.starCombination y * y)) = r :=
  dual_positive k y _ (dual_toFun_starCombination k y)

/-- The model over the dual numbers, a finite-dimensional planar algebra with a positive form
whose presenting maps respect the adjoints, is not a C*-planar algebra: its box is not zero,
although every closure of it vanishes. -/
theorem dual_not_isCStar : ¬ dual.IsCStar :=
  fun h => dual_not_isNondegenerate h.2.2.1

/-- The tensors over the complex numbers with twisted adjoints have a positive form. -/
theorem swapped_form_nonneg (k : ℕ) (y : MonoidAlgebra ℂ (TangleB SwapLabel false k k)) :
    ∃ r : ℝ, 0 ≤ r ∧ swapped.partitionFunction (shade false k)
      (MonoidAlgebra.mapDomain (TangleB.closureLeft k) (TangleB.starCombination y * y)) =
        (r : ℂ) :=
  swapped_positive k y _ (tensor_toFun_starCombination ℂ Bool y)

/-- The tensors over the complex numbers, with the adjoints twisted by exchanging the two
colours, a finite-dimensional non-degenerate planar algebra with a positive form, are not a
C*-planar algebra: the presenting maps do not respect these adjoints. -/
theorem swapped_not_isCStar : ¬ swapped.IsCStar := by
  refine fun h => swapped_box_ne ?_
  have e := h.2.2.2.1 1 (MonoidAlgebra.single
    (TangleB.box (Matrix.single (fun _ => true) (fun _ => true) (1 : ℂ) : SwapLabel 1)) 1)
  rw [starCombination_single, star_box, map_one] at e
  have hb : star (Matrix.single (fun _ => true) (fun _ => true) (1 : ℂ) : SwapLabel 1) =
      Matrix.single (fun _ => true) (fun _ => true) 1 := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_single, _root_.star_one]
  rw [hb] at e
  simpa [MonoidAlgebra.of_apply] using e

/-- The presenting maps of the model with two characters take the adjoint of a combination of
tangles to the adjoint of its image. -/
theorem twoChar_toFun_starCombination (k : ℕ)
    (y : MonoidAlgebra ℝ (TangleB NoBox false k k)) :
    twoChar.toFun k (TangleB.starCombination y) = star (twoChar.toFun k y) :=
  twoChar.toFun_starCombination_of_star k (fun T => by
    obtain ⟨w, hw⟩ := T
    have e := ofWord_congr (starWord_eq_adjWord w) hw.star (hw.adjWord fun _ x => x)
    exact (congrArg (fun S => twoChar.toFun k (MonoidAlgebra.of ℝ _ S)) e).trans
      (twoChar_toFun_adjWord w hw _)) y

/-- The form of the model with two characters is positive. -/
theorem twoChar_form_nonneg (k : ℕ) (y : MonoidAlgebra ℝ (TangleB NoBox false k k)) :
    ∃ r : ℝ, 0 ≤ r ∧ twoChar.partitionFunction (shade false k)
      (MonoidAlgebra.mapDomain (TangleB.closureLeft k) (TangleB.starCombination y * y)) = r :=
  twoChar_positive k y _
    ((twoChar_toFun_starCombination k y).trans (Prod.ext (star_trivial _) (star_trivial _)))

/-- Two characters of the charge at once, a finite-dimensional non-degenerate presentation of
star algebras with a positive form, are not a C*-planar algebra, as they are not a planar
algebra: the closed networks present a plane. -/
theorem twoChar_not_isCStar : ¬ twoChar.IsCStar :=
  fun h => twoChar_not_isPlanar h.1

end NearMisses

end StarSanity

end PlanarAlgebraB
