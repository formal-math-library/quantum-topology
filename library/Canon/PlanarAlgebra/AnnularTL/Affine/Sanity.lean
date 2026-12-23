import Canon.PlanarAlgebra.AnnularTL.Affine
import Canon.PlanarAlgebra.AnnularTL.Diagram.Sanity
import Canon.PlanarAlgebra.AnnularTL.Compose.Sanity
import Canon.PlanarAlgebra.AnnularTL.Witnesses.Sign
import Canon.Lemmas.FurtherTheory.AffineTurnbacks
import Canon.Lemmas.PlanarAlgebra.Annular.Structure.Elementary
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Tests of the affine Temperley–Lieb algebra

Diagrams are linearly independent, products carry `δ` to the erased circles in the stated order,
whole turns are not the unit, the algebra on no points is free on the closed curve, and a
representation of the annular category acts diagram by diagram: in the sign representation the
rotation by one point acts as `-1` and the cap and cup as `1`, in every representation the cap
and cup square to `δ` times themselves and reflected diagrams give adjoints. For real `δ` the
involution inverts rotations, conjugates scalars, fixes the cap and cup and becomes the Hilbert
space adjoint in every representation. Jones's tangles `F_i` give elements with the relations of
his annular algebra, fixed by the involution; the rotation carries each to the next, and they
generate a proper subalgebra, the image of the algebra presented on them by his relations. The
diagrams with a returning curve span an ideal with the Laurent
polynomials in the rotation as quotient, and at loop value `-A² - A⁻²` crossings resolved by the
Kauffman bracket are invertible and satisfy the braid relation.
-/

namespace AnnularTL.AffineTLSanity

open Sum

variable {δ : ℂ} {n : ℕ}

/-- The diagrams are a linearly independent spanning family. -/
theorem basisDiagram_basis :
    LinearIndependent ℂ (AffineTL.basisDiagram (n := n) δ) ∧
      Submodule.span ℂ (Set.range (AffineTL.basisDiagram (n := n) δ)) = ⊤ :=
  ⟨(Finsupp.basisSingleOne (R := ℂ) (ι := Diagram n n)).linearIndependent,
    (Finsupp.basisSingleOne (R := ℂ) (ι := Diagram n n)).span_eq⟩

/-- The unit is the radial diagram and scalars are its multiples. -/
theorem algebraMap_eq (r : ℂ) :
    algebraMap ℂ (AffineTL δ n) r = r • AffineTL.basisDiagram δ (Diagram.id n) :=
  (Algebra.algebraMap_eq_smul_one r).trans rfl

/-- Rotations multiply by adding. -/
theorem rotation_mul (a b : ℤ) :
    AffineTL.basisDiagram δ (Diagram.rotation n a) *
        AffineTL.basisDiagram δ (Diagram.rotation n b) =
      AffineTL.basisDiagram δ (Diagram.rotation n (a + b)) := by
  rw [AffineTL.basisDiagram_mul, (Diagram.rotation_comp_rotation b a).1,
    (Diagram.rotation_comp_rotation b a).2, pow_zero, one_smul]

/-- A whole turn is not the unit. -/
theorem rotation_full_turn_ne_one :
    AffineTL.basisDiagram δ (Diagram.rotation 4 4) ≠ 1 := by
  intro h
  have e : Diagram.rotation 4 4 = Diagram.id 4 :=
    (basisDiagram_basis (δ := δ)).1.injective h
  have := congrArg (fun D : Diagram 4 4 => D.arc (inl (0, 0))) e
  revert this; decide

/-- The algebra on at least one point is infinite-dimensional: the powers of the rotation are
independent, whereas the annular category up to whole turns sees only finitely many of them. -/
theorem rotation_linearIndependent (hn : n ≠ 0) :
    LinearIndependent ℂ (fun c : ℤ => AffineTL.basisDiagram δ (Diagram.rotation n c)) ∧
      ¬ FiniteDimensional ℂ (AffineTL δ n) := by
  have hinj : Function.Injective fun c : ℤ => Diagram.rotation n c := by
    intro a b h
    have x : Point n := (0, ⟨0, Nat.pos_of_ne_zero hn⟩)
    have e := congrArg (fun D : Diagram n n => D.arc (inl x)) h
    simp only [DiagramSanity.rotation_arc, Sum.inr.injEq] at e
    have := congrArg Point.pos e
    simpa [Point.pos_shift] using this
  have hli := (basisDiagram_basis (δ := δ) (n := n)).1.comp _ hinj
  refine ⟨hli, fun h => ?_⟩
  have : Finite ℤ := hli.finite
  exact not_finite ℤ

/-- The diagram with a cap on the inner circle and a cup on the outer one. -/
def capCup : Diagram 2 2 :=
  DiagramSanity.cup.comp DiagramSanity.cup.adjoint

/-- The square of the cup and cap is `δ` times itself. -/
theorem capCup_mul_self :
    AffineTL.basisDiagram δ capCup * AffineTL.basisDiagram δ capCup =
      δ • AffineTL.basisDiagram δ capCup := by
  have h1 : capCup.circles capCup = 1 := by decide
  have h2 : capCup.comp capCup = capCup := by
    refine Diagram.ext (funext fun x => ?_) (by decide)
    rcases x with ⟨q, i⟩ | ⟨q, i⟩
    all_goals
      have e : (q, i) = Point.translate q ((0, i) : Point 2) := by simp [Point.translate]
      rw [e]
      first
      | rw [show (inl (Point.translate q ((0, i) : Point 2)) : Boundary 2 2) =
            Boundary.translate q (inl (0, i)) from rfl]
      | rw [show (inr (Point.translate q ((0, i) : Point 2)) : Boundary 2 2) =
            Boundary.translate q (inr (0, i)) from rfl]
      rw [Diagram.arc_translate, Diagram.arc_translate]
      refine congrArg _ ?_
      clear e
      fin_cases i <;> decide
  rw [AffineTL.basisDiagram_mul, h1, h2, pow_one]

/-- The order of the factors: in `a * b` the inner diagram is `b`. -/
theorem mul_order :
    AffineTL.basisDiagram δ capCup * AffineTL.basisDiagram δ (Diagram.rotation 2 1) =
      AffineTL.basisDiagram δ (capCup.shiftInner 1) ∧
    capCup.shiftInner 1 ≠ capCup ∧
      (capCup.shiftInner 1).arc (inr (0, 0)) = inr (0, 1) := by
  refine ⟨?_, fun h => ?_, by decide⟩
  · rw [AffineTL.basisDiagram_mul, (Diagram.comp_rotation capCup 1).1,
      (Diagram.comp_rotation capCup 1).2, pow_zero, one_smul]
  · have := congrArg (fun D : Diagram 2 2 => D.arc (inl (0, 1))) h
    revert this; decide

/-- A curve around the hole formed in a product leaves no factor `δ`: the cup and cap times a
rotation by one times the cup and cap is, with coefficient one, the cup and cap with one closed
curve around the hole. -/
theorem capCup_rotation_capCup :
    ∃ D : Diagram 2 2, D.loops = 1 ∧ D.arc = capCup.arc ∧ D ≠ capCup ∧
      AffineTL.basisDiagram δ capCup * AffineTL.basisDiagram δ (Diagram.rotation 2 1) *
          AffineTL.basisDiagram δ capCup = AffineTL.basisDiagram δ D ∧
      AffineTL.basisDiagram δ D ≠ δ • AffineTL.basisDiagram δ capCup := by
  have hl : ((capCup.shiftInner 1).comp capCup).loops = 1 := by decide
  have hne : (capCup.shiftInner 1).comp capCup ≠ capCup := fun h => by
    have := congrArg Diagram.loops h
    revert this; decide
  have hc : (capCup.shiftInner 1).circles capCup = 0 := by decide
  have harc : ((capCup.shiftInner 1).comp capCup).arc = capCup.arc := by
    funext x
    rcases x with ⟨q, i⟩ | ⟨q, i⟩
    all_goals
      have e : (q, i) = Point.translate q ((0, i) : Point 2) := by simp [Point.translate]
      rw [e]
      first
      | rw [show (inl (Point.translate q ((0, i) : Point 2)) : Boundary 2 2) =
            Boundary.translate q (inl (0, i)) from rfl]
      | rw [show (inr (Point.translate q ((0, i) : Point 2)) : Boundary 2 2) =
            Boundary.translate q (inr (0, i)) from rfl]
      rw [Diagram.arc_translate, Diagram.arc_translate]
      refine congrArg _ ?_
      clear e
      fin_cases i <;> decide
  refine ⟨_, hl, harc, hne, ?_, fun h => hne ?_⟩
  · rw [mul_order.1, AffineTL.basisDiagram_mul, hc, pow_zero, one_smul]
  · have h' := congrArg (fun x : Diagram 2 2 →₀ ℂ => x ((capCup.shiftInner 1).comp capCup)) h
    by_contra hne'
    refine one_ne_zero (α := ℂ) (((Finsupp.single_eq_same).symm.trans h').trans ?_)
    show δ • (Finsupp.single capCup (1 : ℂ)) ((capCup.shiftInner 1).comp capCup) = 0
    rw [Finsupp.single_eq_of_ne hne', smul_zero]

/-- The turned cup and cap squares to `δ` times itself as well. -/
theorem turned_capCup_mul_self :
    let e := AffineTL.basisDiagram δ (Diagram.rotation 2 1) * AffineTL.basisDiagram δ capCup *
      AffineTL.basisDiagram δ (Diagram.rotation 2 (-1))
    e * e = δ • e := by
  intro e
  have hr : AffineTL.basisDiagram δ (Diagram.rotation 2 (-1)) *
      AffineTL.basisDiagram δ (Diagram.rotation 2 1) = 1 := by
    rw [rotation_mul, neg_add_cancel, Diagram.rotation_zero, AffineTL.one_eq]
  calc e * e = AffineTL.basisDiagram δ (Diagram.rotation 2 1) *
      (AffineTL.basisDiagram δ capCup * (AffineTL.basisDiagram δ (Diagram.rotation 2 (-1)) *
        AffineTL.basisDiagram δ (Diagram.rotation 2 1)) * AffineTL.basisDiagram δ capCup) *
      AffineTL.basisDiagram δ (Diagram.rotation 2 (-1)) := by simp only [e, mul_assoc]
    _ = δ • e := by rw [hr, mul_one, capCup_mul_self, mul_smul_comm, smul_mul_assoc]

/-- A diagram is determined by its arcs in one period and its closed curves. -/
theorem diagram_eq_of_period {D D' : Diagram n n} (hl : D.loops = D'.loops)
    (hi : ∀ i, D.arc (inl (0, i)) = D'.arc (inl (0, i)))
    (ho : ∀ i, D.arc (inr (0, i)) = D'.arc (inr (0, i))) : D = D' := by
  refine Diagram.ext (funext fun x => ?_) hl
  rcases x with ⟨q, i⟩ | ⟨q, i⟩
  · have e : (inl (q, i) : Boundary n n) = Boundary.translate q (inl (0, i)) := by
      simp [Boundary.translate, Point.translate]
    rw [e, D.arc_translate, D'.arc_translate, hi]
  · have e : (inr (q, i) : Boundary n n) = Boundary.translate q (inr (0, i)) := by
      simp [Boundary.translate, Point.translate]
    rw [e, D.arc_translate, D'.arc_translate, ho]

/-- The Temperley–Lieb relations of neighbouring generators on three points: with `E` the two
turnbacks and `F` the same turned by one point, `E * E = δ • E` and `E * F * E = E`. -/
theorem temperleyLieb_relations :
    let E := AffineTL.basisDiagram δ (DiagramSanity.twoTurnbacks 1)
    let F := AffineTL.basisDiagram δ (Diagram.rotation 3 (-1)) * E *
      AffineTL.basisDiagram δ (Diagram.rotation 3 1)
    E * E = δ • E ∧ F * F = δ • F ∧ E * F * E = E := by
  intro E F
  have h1 : E * E = δ • E := by
    rw [AffineTL.basisDiagram_mul,
      show (DiagramSanity.twoTurnbacks 1).circles (DiagramSanity.twoTurnbacks 1) = 1 by decide,
      diagram_eq_of_period (D := (DiagramSanity.twoTurnbacks 1).comp (DiagramSanity.twoTurnbacks 1))
        (D' := DiagramSanity.twoTurnbacks 1) (by decide) (by decide) (by decide), pow_one]
  have hr : AffineTL.basisDiagram δ (Diagram.rotation 3 1) *
      AffineTL.basisDiagram δ (Diagram.rotation 3 (-1)) = 1 := by
    rw [rotation_mul, show (1 : ℤ) + -1 = 0 by norm_num, Diagram.rotation_zero]
    rfl
  refine ⟨h1, ?_, ?_⟩
  · calc F * F = AffineTL.basisDiagram δ (Diagram.rotation 3 (-1)) * (E *
          (AffineTL.basisDiagram δ (Diagram.rotation 3 1) *
            AffineTL.basisDiagram δ (Diagram.rotation 3 (-1))) * E) *
          AffineTL.basisDiagram δ (Diagram.rotation 3 1) := by simp only [F, mul_assoc]
      _ = δ • F := by rw [hr, mul_one, h1, mul_smul_comm, smul_mul_assoc]
  · have hF : F = AffineTL.basisDiagram δ
        ((Diagram.rotation 3 (-1)).comp ((DiagramSanity.twoTurnbacks 1).shiftInner 1)) := by
      simp only [F, E]
      rw [mul_assoc, AffineTL.basisDiagram_mul (a := DiagramSanity.twoTurnbacks 1),
        (Diagram.comp_rotation _ 1).1, (Diagram.comp_rotation _ 1).2, pow_zero, one_smul,
        AffineTL.basisDiagram_mul, show (Diagram.rotation 3 (-1)).circles
          ((DiagramSanity.twoTurnbacks 1).shiftInner 1) = 0 by decide, pow_zero, one_smul]
    rw [hF, AffineTL.basisDiagram_mul, show (DiagramSanity.twoTurnbacks 1).circles
      ((Diagram.rotation 3 (-1)).comp ((DiagramSanity.twoTurnbacks 1).shiftInner 1)) = 0 by decide,
      pow_zero, one_smul, AffineTL.basisDiagram_mul, show ((DiagramSanity.twoTurnbacks 1).comp
      ((Diagram.rotation 3 (-1)).comp ((DiagramSanity.twoTurnbacks 1).shiftInner 1))).circles
        (DiagramSanity.twoTurnbacks 1) = 0 by decide, pow_zero, one_smul]
    exact congrArg _ (diagram_eq_of_period (by decide) (by decide) (by decide))

/-- A rotation on the right turns the inner circle of the left factor. -/
theorem mul_rotation_right (a : Diagram n n) (c : ℤ) :
    AffineTL.basisDiagram δ a * AffineTL.basisDiagram δ (Diagram.rotation n c) =
      AffineTL.basisDiagram δ (a.shiftInner c) := by
  rw [AffineTL.basisDiagram_mul, (Diagram.comp_rotation a c).1, (Diagram.comp_rotation a c).2,
    pow_zero, one_smul]

/-- On no points the closed curves multiply by adding. -/
theorem concentric_mul (a b : ℕ) :
    AffineTL.basisDiagram δ (Diagram.concentric a) *
        AffineTL.basisDiagram δ (Diagram.concentric b) =
      AffineTL.basisDiagram δ (Diagram.concentric (b + a)) := by
  rw [AffineTL.basisDiagram_mul, (Diagram.concentric_comp_concentric b a).1,
    (Diagram.concentric_comp_concentric b a).2, pow_zero, one_smul]

/-- At loop value `1` every diagram acting as the identity of a line is a Hilbert
representation. -/
noncomputable def lineRep : UnshadedRep 1 where
  space _ := ℂ
  map _ := ContinuousLinearMap.id ℂ ℂ
  map_eq_of_looselyEquivalent _ _ _ := rfl
  map_id _ _ := rfl
  map_comp _ _ _ := by simp
  inner_map _ _ _ _ := rfl

/-- A basis diagram acts as its operator, and a whole turn acts as the identity. -/
theorem affineRep_values (V : UnshadedRep 1) (m : ℕ) (a : Diagram (2 * m) (2 * m)) (v : V.space m) :
    V.affineRep m (AffineTL.basisDiagram _ a) v = V.map ⟨a, trivial⟩ v ∧
      V.affineRep m (AffineTL.basisDiagram _ (Diagram.rotation (2 * m) (2 * m))) v = v := by
  refine ⟨congrArg (fun f : Module.End ℂ _ => f v) (V.affineMap_basisDiagram m a), ?_⟩
  refine (congrArg (fun f : Module.End ℂ _ => f v) (V.affineMap_basisDiagram m _)).trans ?_
  have h : (Diagram.id (2 * m)).LooselyEquivalent (Diagram.rotation (2 * m) (2 * m)) :=
    Diagram.rotation_zero (n := 2 * m) ▸ Diagram.rotation_looselyEquivalent (by simp)
  have e := V.map_eq_of_looselyEquivalent (x := m) (y := m) ⟨_, trivial⟩ ⟨_, trivial⟩ h
  exact congrArg (fun f : V.space m →L[ℂ] V.space m => f v) (e.symm.trans (V.map_id m trivial))

/-- The action is not faithful: in the line representation a diagram minus the unit acts as
zero, and twice a diagram acts as two. -/
theorem lineRep_values (m : ℕ) (a : Diagram (2 * m) (2 * m)) :
    lineRep.affineRep m (AffineTL.basisDiagram _ a - 1) = 0 ∧
      lineRep.affineRep m ((2 : ℂ) • AffineTL.basisDiagram _ a) = (2 : ℂ) • 1 := by
  have h : lineRep.affineRep m (AffineTL.basisDiagram _ a) = 1 :=
    lineRep.affineMap_basisDiagram m a
  exact ⟨by rw [map_sub, map_one, h, sub_self], by rw [map_smul, h]⟩

/-- In the sign representation the rotation by one point and the closed curve around the hole act
as `-1`, and the cap and cup as `1`. -/
theorem signRep_values :
    Witnesses.signRep.affineRep 1 (AffineTL.basisDiagram _ (Diagram.rotation 2 1)) = -1 ∧
      Witnesses.signRep.affineRep 0 (AffineTL.basisDiagram _ (Diagram.concentric 1)) = -1 ∧
      Witnesses.signRep.affineRep 1 (AffineTL.basisDiagram _ capCup) = 1 := by
  have h1 : (Diagram.rotation 2 1).crossingParity = 1 := by decide
  have h2 : (Diagram.concentric 1).crossingParity = 1 := by decide
  have h3 : capCup.crossingParity = 0 := by decide
  refine ⟨?_, ?_, ?_⟩
  · refine (Witnesses.signRep.affineMap_basisDiagram 1 _).trans (LinearMap.ext fun v => ?_)
    simp [Witnesses.signRep, Witnesses.paritySign, h1]
    rfl
  · refine (Witnesses.signRep.affineMap_basisDiagram 0 _).trans (LinearMap.ext fun v => ?_)
    simp [Witnesses.signRep, Witnesses.paritySign, h2]
    rfl
  · refine (Witnesses.signRep.affineMap_basisDiagram 1 _).trans (LinearMap.ext fun v => ?_)
    simp [Witnesses.signRep, Witnesses.paritySign, h3]
    rfl

/-- At every loop value the cap and cup act by an operator whose square is `δ` times itself, and
a reflected diagram acts as the adjoint. -/
theorem affineRep_capCup_adjoint {δ : ℝ} (V : UnshadedRep.{0} δ) (m : ℕ)
    (a : Diagram (2 * m) (2 * m)) (v w : V.space m) :
    V.affineRep 1 (AffineTL.basisDiagram _ capCup) *
        V.affineRep 1 (AffineTL.basisDiagram _ capCup) =
        (δ : ℂ) • V.affineRep 1 (AffineTL.basisDiagram _ capCup) ∧
      inner ℂ (V.affineRep m (AffineTL.basisDiagram _ a) v) w =
        inner ℂ v (V.affineRep m (AffineTL.basisDiagram _ a.adjoint) w) := by
  refine ⟨?_, ?_⟩
  · rw [← map_mul, capCup_mul_self, map_smul]
  · show inner ℂ (V.affineMap m _ v) w = inner ℂ v (V.affineMap m _ w)
    rw [V.affineMap_basisDiagram, V.affineMap_basisDiagram]
    exact V.inner_map (x := m) (y := m) ⟨a, trivial⟩ trivial v w

/-- At loop value one the cap and cup act as the cap followed by the cup, through the circle
without points. -/
theorem affineRep_capCup_factor (V : UnshadedRep.{0} 1) (v : V.space 1) :
    V.affineRep 1 (AffineTL.basisDiagram _ capCup) v =
      V.map (x := 0) (y := 1) ⟨DiagramSanity.cup, trivial⟩
        (V.map (x := 1) (y := 0) ⟨DiagramSanity.cup.adjoint, trivial⟩ v) := by
  have h := DFunLike.congr_fun
    (V.map_comp (x := 1) (y := 0) (z := 1) ⟨DiagramSanity.cup, trivial⟩
      ⟨DiagramSanity.cup.adjoint, trivial⟩ trivial) v
  rw [show ((1 : ℝ) : ℂ) = 1 from Complex.ofReal_one, one_pow, one_smul] at h
  exact (congrArg (fun f : Module.End ℂ _ => f v) (V.affineMap_basisDiagram 1 capCup)).trans h.symm

/-- The involution inverts rotations, conjugates scalars and fixes the cap and cup. -/
theorem star_values (δ : ℝ) (c : ℤ) :
    star (AffineTL.basisDiagram (δ : ℂ) (Diagram.rotation n c)) =
        AffineTL.basisDiagram (δ : ℂ) (Diagram.rotation n (-c)) ∧
      star (Complex.I • (1 : AffineTL δ n)) = (-Complex.I) • (1 : AffineTL δ n) ∧
      star (AffineTL.basisDiagram (δ : ℂ) capCup) = AffineTL.basisDiagram (δ : ℂ) capCup := by
  refine ⟨?_, ?_, ?_⟩
  · rw [AffineTL.star_basisDiagram, (DiagramSanity.adjoint_rotation n c).1]
  · rw [star_smul, star_one, Complex.star_def, Complex.conj_I]
  · rw [AffineTL.star_basisDiagram, capCup, Diagram.adjoint_comp, Diagram.adjoint_adjoint]

/-- In every representation the involution becomes the adjoint. -/
theorem affineRep_star {δ : ℝ} (V : UnshadedRep.{0} δ) (m : ℕ) (x : AffineTL δ (2 * m))
    (v w : V.space m) :
    inner ℂ (V.affineRep m x v) w = inner ℂ v (V.affineRep m (star x) w) := by
  induction x using AffineTL.induction with
  | h0 => simp
  | hadd x y hx hy =>
    rw [map_add, star_add, map_add, LinearMap.add_apply, LinearMap.add_apply, inner_add_left,
      inner_add_right, hx, hy]
  | hbasis c a =>
    rw [star_smul, AffineTL.star_basisDiagram, map_smul, map_smul, LinearMap.smul_apply,
      LinearMap.smul_apply, inner_smul_left, inner_smul_right,
      (affineRep_capCup_adjoint V m a v w).2, Complex.star_def]

/-- The image of Jones's annular algebra: on `n + 2` points the tangles `F_i` are fixed by the
involution, square to `δ` times themselves and satisfy `F_i F_{i+1} F_i = F_i`. -/
theorem jones_generators (n : ℕ) (hn : 1 ≤ n) (δ : ℝ) (i : ℤ) :
    let e : ℤ → AffineTL (δ : ℂ) (n + 2) := fun j =>
      AffineTL.basisDiagram (δ : ℂ) (ComposeSanity.efAt n j)
    star (e i) = e i ∧ e i * e i = (δ : ℂ) • e i ∧ e i * (e (i + 1) * e i) = e i := by
  intro e
  obtain ⟨h, h'⟩ := ComposeSanity.efAt_sq n i
  obtain ⟨hc, -, hc', hc''⟩ := ComposeSanity.efAt_neighbours n hn i
  refine ⟨?_, ?_, ?_⟩
  · show star (AffineTL.basisDiagram (δ : ℂ) (ComposeSanity.efAt n i)) = _
    rw [AffineTL.star_basisDiagram, ComposeSanity.efAt, Diagram.adjoint_comp,
      Diagram.adjoint_adjoint]
    rfl
  · show AffineTL.basisDiagram (δ : ℂ) (ComposeSanity.efAt n i) * _ = _
    rw [AffineTL.basisDiagram_mul, h, h', pow_one]
  · show AffineTL.basisDiagram (δ : ℂ) (ComposeSanity.efAt n i) *
        (AffineTL.basisDiagram (δ : ℂ) (ComposeSanity.efAt n (i + 1)) *
          AffineTL.basisDiagram (δ : ℂ) (ComposeSanity.efAt n i)) = _
    rw [AffineTL.basisDiagram_mul, hc', pow_zero, one_smul, AffineTL.basisDiagram_mul, hc]
    obtain ⟨hz, hr, -, hr'⟩ := ComposeSanity.epsAt_comp_next n hn i
    have z : ∀ {m : ℕ} (l : ℤ) (D : Diagram m n),
        (ComposeSanity.epsAt n l).adjoint.circles D = 0 := fun l D =>
      ComposeSanity.circles_eq_zero_of_through _ _ (ComposeSanity.epsAt_adjoint_through n l)
    have hR : ∀ {m : ℕ} (D : Diagram m n), (Diagram.rotation n 1).circles D = 0 := fun D =>
      ComposeSanity.circles_eq_zero_of_through _ _ fun x => by
        simp [Diagram.rotation, Diagram.shiftInner, Diagram.id, Boundary.shiftInner]
    have h1 := Diagram.circles_assoc (ComposeSanity.epsAt n i).adjoint (ComposeSanity.epsAt n i)
      ((ComposeSanity.efAt n (i + 1)).comp (ComposeSanity.efAt n i))
    have h2 := Diagram.circles_assoc (ComposeSanity.epsAt n i)
      (ComposeSanity.epsAt n (i + 1)).adjoint
      ((Diagram.rotation n (-1)).comp (ComposeSanity.epsAt n i))
    rw [z, z] at h1
    rw [z, hz, hr, hR, ← hr', ← (ComposeSanity.circles_efAt n (i + 1) i).2] at h2
    have h3 : (ComposeSanity.efAt n i).circles
        ((ComposeSanity.efAt n (i + 1)).comp (ComposeSanity.efAt n i)) = 0 := by
      simp only [ComposeSanity.efAt] at h1 h2 ⊢
      omega
    rw [h3, pow_zero, one_smul]

/-- A whole turn commutes with every diagram. -/
theorem wholeTurn_central (a : Diagram n n) (k : ℤ) :
    AffineTL.basisDiagram δ (Diagram.rotation n (k * n)) * AffineTL.basisDiagram δ a =
      AffineTL.basisDiagram δ a * AffineTL.basisDiagram δ (Diagram.rotation n (k * n)) := by
  obtain ⟨h, h'⟩ := Diagram.twist_comp (Diagram.id n) a k
  rw [Diagram.id_comp] at h
  rw [Diagram.circles_id_left] at h'
  rw [mul_rotation_right, AffineTL.basisDiagram_mul,
    show Diagram.rotation n (k * n) = (Diagram.id n).twist k from rfl, h, h', pow_zero, one_smul]
  rfl

/-- Jones's tangle `F_i` as an element of the algebra. -/
noncomputable def turnback (δ : ℂ) (n : ℕ) (i : ℤ) : AffineTL δ (n + 2) :=
  AffineTL.basisDiagram δ (ComposeSanity.efAt n i)

/-- Conjugation by the rotation moves the turnbacks one point forward: `ρ F_i ρ⁻¹ = F_{i+1}`. -/
theorem rotation_turnback (n : ℕ) (i : ℤ) :
    AffineTL.basisDiagram δ (Diagram.rotation (n + 2) 1) * turnback δ n i *
        AffineTL.basisDiagram δ (Diagram.rotation (n + 2) (-1)) = turnback δ n (i + 1) := by
  have hR : ∀ {m : ℕ} (c : ℤ) (D : Diagram m (n + 2)), (Diagram.rotation (n + 2) c).circles D = 0 :=
    fun c D => ComposeSanity.circles_eq_zero_of_through _ _ fun x => by
      simp [Diagram.rotation, Diagram.shiftInner, Diagram.id, Boundary.shiftInner]
  have hd : (Diagram.rotation (n + 2) 1).comp ((ComposeSanity.efAt n i).comp
      (Diagram.rotation (n + 2) (-1))) = ComposeSanity.efAt n (i + 1) := by
    rw [ComposeSanity.efAt, ComposeSanity.efAt, (ComposeSanity.epsAt_eq n i).2,
      (ComposeSanity.epsAt_eq n (i + 1)).2, (ComposeSanity.epsAt_eq n i).1,
      (ComposeSanity.epsAt_eq n (i + 1)).1]
    simp only [← Diagram.comp_assoc]
    rw [(Diagram.rotation_comp_rotation i 1).1, add_comm 1 i]
    simp only [Diagram.comp_assoc]
    rw [(Diagram.rotation_comp_rotation (-1) (-i)).1, show -i + -1 = -(i + 1) by ring]
  rw [mul_assoc, turnback, AffineTL.basisDiagram_mul (a := ComposeSanity.efAt n i),
    (Diagram.comp_rotation _ _).2, pow_zero, one_smul, AffineTL.basisDiagram_mul, hR, pow_zero,
    one_smul, hd]
  rfl

/-- The turnbacks square to `δ` times themselves and absorb their neighbours, at every loop
value. -/
theorem turnback_relations (hn : 1 ≤ n) (i : ℤ) :
    turnback δ n i * turnback δ n i = δ • turnback δ n i ∧
      turnback δ n i * (turnback δ n (i + 1) * turnback δ n i) = turnback δ n i ∧
      turnback δ n (i + 1) * (turnback δ n i * turnback δ n (i + 1)) = turnback δ n (i + 1) := by
  obtain ⟨h, h'⟩ := ComposeSanity.efAt_sq n i
  obtain ⟨-, -, hc, hc'⟩ := ComposeSanity.efAt_neighbours n hn i
  have tri : ∀ j l, (j = l + 1 ∨ l = j + 1) →
      turnback δ n l * (turnback δ n j * turnback δ n l) = turnback δ n l := by
    intro j l hjl
    have t := ComposeSanity.efAt_triple n hn l j hjl
    simp only [ComposeSanity.monoMul, Prod.ext_iff] at t
    rw [turnback, turnback, AffineTL.basisDiagram_mul, mul_smul_comm, AffineTL.basisDiagram_mul,
      smul_smul, ← pow_add, t.2, show (ComposeSanity.efAt n j).circles (ComposeSanity.efAt n l) +
        (ComposeSanity.efAt n l).circles ((ComposeSanity.efAt n j).comp (ComposeSanity.efAt n l)) =
        0 by omega, pow_zero, one_smul]
  refine ⟨?_, tri (i + 1) i (Or.inl rfl), tri i (i + 1) (Or.inr rfl)⟩
  rw [turnback, AffineTL.basisDiagram_mul, h, h', pow_one]

/-- Two turnbacks that meet do not commute. -/
theorem turnback_neighbours_ne :
    turnback δ 4 0 * turnback δ 4 1 ≠ turnback δ 4 1 * turnback δ 4 0 := by
  obtain ⟨-, -, hne, -⟩ := ComposeSanity.efAt_far
  obtain ⟨-, -, c, c'⟩ := ComposeSanity.efAt_neighbours 4 (by norm_num) 0
  intro h
  refine hne ?_
  rw [turnback, turnback, AffineTL.basisDiagram_mul, AffineTL.basisDiagram_mul,
    show (ComposeSanity.efAt 4 0).circles (ComposeSanity.efAt 4 1) = 0 from c',
    show (ComposeSanity.efAt 4 1).circles (ComposeSanity.efAt 4 0) = 0 from c, pow_zero, one_smul,
    one_smul] at h
  exact (basisDiagram_basis (δ := δ)).1.injective h

/-- Two circles formed in one product give `δ²`. -/
theorem two_circles_mul :
    let P := AffineTL.basisDiagram δ (ComposeSanity.nested.comp ComposeSanity.nested.adjoint)
    P * P = δ ^ 2 • P := by
  intro P
  rw [AffineTL.basisDiagram_mul,
    show (ComposeSanity.nested.comp ComposeSanity.nested.adjoint).circles
      (ComposeSanity.nested.comp ComposeSanity.nested.adjoint) = 2 by decide,
    ComposeSanity.ext_period (D := (ComposeSanity.nested.comp ComposeSanity.nested.adjoint).comp
      (ComposeSanity.nested.comp ComposeSanity.nested.adjoint))
      (D' := ComposeSanity.nested.comp ComposeSanity.nested.adjoint)
      (by decide) (by decide) (by decide)]

/-- The skein algebra of the annulus: at `δ = -A ^ 2 - A⁻¹ ^ 2`, and only there, a crossing
resolved as `A + A⁻¹ F_i` is undone by the opposite one, and then neighbouring crossings satisfy
the braid relation; every loop value is of this form. -/
theorem kauffman_crossing (hn : 1 ≤ n) (A : ℂ) (hA : A ≠ 0) (i : ℤ) :
    let g : ℤ → AffineTL δ (n + 2) := fun j => A • 1 + A⁻¹ • turnback δ n j
    ((g i * (A⁻¹ • 1 + A • turnback δ n i) = 1) ↔ δ = -A ^ 2 - A⁻¹ ^ 2) ∧
      (δ = -A ^ 2 - A⁻¹ ^ 2 → g i * (g (i + 1) * g i) = g (i + 1) * (g i * g (i + 1))) ∧
      ∀ d : ℂ, ∃ B : ℂ, B ≠ 0 ∧ d = -B ^ 2 - B⁻¹ ^ 2 := by
  intro g
  obtain ⟨hs, h1, h2⟩ := turnback_relations (δ := δ) hn i
  obtain ⟨hs', -, -⟩ := turnback_relations (δ := δ) hn (i + 1)
  set x := turnback δ n i with hx
  set y := turnback δ n (i + 1) with hy
  have hprod : g i * (A⁻¹ • 1 + A • x) = 1 + (A ^ 2 + A⁻¹ ^ 2 + δ) • x := by
    simp only [g, ← hx, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hs,
      smul_smul]
    match_scalars <;> field_simp
    ring
  have hx0 : x ≠ 0 := (basisDiagram_basis (δ := δ)).1.ne_zero _
  refine ⟨?_, fun hδ => ?_, fun d => ?_⟩
  · rw [hprod, add_eq_left, smul_eq_zero, or_iff_left hx0]
    constructor <;> intro h <;> linear_combination h
  · simp only [g, ← hx, ← hy, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hs,
      hs', h1, h2, smul_smul, smul_add]
    match_scalars <;> subst hδ <;> field_simp <;> ring
  · obtain ⟨w, hw⟩ := IsAlgClosed.exists_eq_mul_self (d ^ 2 - 4)
    set u := (-d + w) / 2 with hu
    have hu1 : u * (-d - u) = 1 := by rw [hu]; linear_combination (1 / 4 : ℂ) * hw
    have hu0 : u ≠ 0 := fun h => by simp [h] at hu1
    obtain ⟨B, hB⟩ := IsAlgClosed.exists_eq_mul_self u
    refine ⟨B, fun h => hu0 (by simp [hB, h]), ?_⟩
    rw [inv_pow, show B ^ 2 = u by rw [hB]; ring, inv_eq_of_mul_eq_one_right hu1]
    ring

/-- The product of `F_i` with its next `k` neighbours on one side. -/
noncomputable def turnbackRun (δ : ℂ) (n : ℕ) (i d : ℤ) : ℕ → AffineTL δ (n + 2)
  | 0 => turnback δ n i
  | k + 1 => turnbackRun δ n i d k * turnback δ n (i + (k + 1) * d)

/-- Jones's Remark: a run of neighbouring turnbacks times its involution is `δ` times the first,
in either direction. -/
theorem turnbackRun_mul_star (δ : ℝ) (hn : 1 ≤ n) (i d : ℤ) (hd : d = 1 ∨ d = -1) (k : ℕ) :
    turnbackRun (δ : ℂ) n i d k * star (turnbackRun (δ : ℂ) n i d k) =
      (δ : ℂ) • turnback (δ : ℂ) n i := by
  have hrun : ∀ k, turnbackRun (δ : ℂ) n i d k = (δ : ℂ) ^ (ComposeSanity.efProd n i d k).1 •
      AffineTL.basisDiagram (δ : ℂ) (ComposeSanity.efProd n i d k).2 := by
    intro k
    induction k with
    | zero => exact ((congrArg (· • _) (pow_zero _)).trans (one_smul ℂ _)).symm
    | succ k ih =>
      rw [turnbackRun, ih, turnback, smul_mul_assoc, AffineTL.basisDiagram_mul, smul_smul,
        ← pow_add]
      simp only [ComposeSanity.efProd, ComposeSanity.monoMul, add_zero]
  obtain ⟨h0, h⟩ := ComposeSanity.efProd_mul_adjoint n hn i d hd k
  simp only [ComposeSanity.monoMul, h0, zero_add, Prod.ext_iff] at h
  rw [hrun, h0, pow_zero, one_smul, AffineTL.star_basisDiagram, AffineTL.basisDiagram_mul, h.1, h.2,
    pow_one]
  rfl

open LaurentPolynomial in
/-- The number of points by which a diagram turns the first one, if that is joined across. -/
noncomputable def turnWeight [NeZero n] (D : Diagram n n) : ℂ[T;T⁻¹] :=
  if D.throughCount = n then T (Sum.elim (fun _ => 0) Point.pos (D.arc (inl (0, 0)))) else 0

open LaurentPolynomial in
/-- A rotation has its number as weight, a diagram with a returning curve none. -/
theorem turnWeight_values [NeZero n] :
    (∀ c : ℤ, turnWeight (Diagram.rotation n c) = T c) ∧
      ∀ D : Diagram n n, D.throughCount ≠ n → turnWeight D = 0 := by
  refine ⟨fun c => ?_, fun D h => if_neg h⟩
  have ht : (Diagram.rotation n c).throughCount = n :=
    (Diagram.throughCount_eq_iff _).2 fun x => rfl
  rw [turnWeight, if_pos ht, Diagram.rotation_arc_inl]
  show T (Point.pos (Point.shift c ((0, 0) : Point n))) = _
  rw [Point.pos_shift]
  simp [Point.pos]

open LaurentPolynomial in
/-- The diagrams with a returning curve span a two-sided ideal, modulo which the algebra is free on
the rotations by all the integers: it maps onto the Laurent polynomials in the rotation with that
kernel. -/
theorem reduced_algebra [NeZero n] :
    ∃ f : AffineTL δ n →ₐ[ℂ] ℂ[T;T⁻¹], Function.Surjective f ∧
      (∀ c : ℤ, f (AffineTL.basisDiagram δ (Diagram.rotation n c)) = T c) ∧
      ∀ x, f x = 0 ↔ x ∈ Submodule.span ℂ
        (AffineTL.basisDiagram δ '' {D : Diagram n n | D.throughCount ≠ n}) := by
  obtain ⟨hw, hw0⟩ := turnWeight_values (n := n)
  let l : AffineTL δ n →ₗ[ℂ] ℂ[T;T⁻¹] := Finsupp.linearCombination ℂ turnWeight
  have hl : ∀ a, l (AffineTL.basisDiagram δ a) = turnWeight a := fun a =>
    (Finsupp.linearCombination_single ℂ (1 : ℂ) a).trans (one_smul ℂ _)
  have hle : ∀ D : Diagram n n, D.throughCount ≤ n := fun D =>
    (Finset.card_filter_le _ _).trans_eq (by simp)
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hmul : ∀ a b, l (AffineTL.basisDiagram δ a * AffineTL.basisDiagram δ b) =
      turnWeight a * turnWeight b := by
    intro a b
    rw [AffineTL.basisDiagram_mul, map_smul, hl]
    obtain ⟨hb', ha'⟩ := ComposeSanity.throughCount_comp_le n n n a b
    by_cases ha : a.throughCount = n
    · by_cases hb : b.throughCount = n
      · obtain ⟨c, rfl⟩ := a.exists_eq_rotation hn ha
        obtain ⟨d, rfl⟩ := b.exists_eq_rotation hn hb
        rw [(Diagram.rotation_comp_rotation d c).1, (Diagram.rotation_comp_rotation d c).2,
          pow_zero, one_smul, hw, hw, hw, T_add]
      · rw [hw0 _ hb, hw0 _ (by have := hle b; omega), smul_zero, mul_zero]
    · rw [hw0 _ ha, hw0 _ (by have := hle a; omega), smul_zero, zero_mul]
  let f : AffineTL δ n →ₐ[ℂ] ℂ[T;T⁻¹] := AlgHom.ofLinearMap l
    (by rw [AffineTL.one_eq, hl, ← Diagram.rotation_zero, hw, T_zero]) fun x y => by
      induction x using AffineTL.induction with
      | h0 => simp
      | hadd x x' hx hx' => rw [add_mul, map_add, hx, hx', map_add, add_mul]
      | hbasis r a =>
        induction y using AffineTL.induction with
        | h0 => simp
        | hadd y y' hy hy' => rw [mul_add, map_add, hy, hy', map_add, mul_add]
        | hbasis s b =>
          rw [smul_mul_smul_comm, map_smul, hmul, map_smul, map_smul, hl, hl, smul_mul_smul_comm]
  let back : ℂ[T;T⁻¹] →ₗ[ℂ] AffineTL δ n :=
    Finsupp.linearCombination ℂ (fun c : ℤ => AffineTL.basisDiagram δ (Diagram.rotation n c))
      ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap
  have hback : ∀ c, back (T c) = AffineTL.basisDiagram δ (Diagram.rotation n c) := fun c => by
    simp [back, LaurentPolynomial.T, -LaurentPolynomial.single_eq_C_mul_T]
  have hfb : ∀ p, f (back p) = p := by
    intro p
    induction p using LaurentPolynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | C_mul_T c r =>
      rw [show C r * T c = r • T c by rw [Algebra.smul_def]; rfl, map_smul, hback, map_smul]
      exact congrArg (r • ·) ((hl _).trans (hw c))
  refine ⟨f, fun p => ⟨back p, hfb p⟩, fun c => (hl _).trans (hw c), fun x => ⟨fun hx => ?_, ?_⟩⟩
  · suffices H : ∀ x, x - back (f x) ∈ Submodule.span ℂ
        (AffineTL.basisDiagram δ '' {D : Diagram n n | D.throughCount ≠ n}) by
      simpa [hx] using H x
    intro x
    induction x using AffineTL.induction with
    | h0 => simp
    | hadd x y hx hy => simpa [add_sub_add_comm] using add_mem hx hy
    | hbasis r a =>
      rw [map_smul, map_smul, ← smul_sub]
      refine Submodule.smul_mem _ r ?_
      show _ - back (l _) ∈ _
      rw [hl]
      by_cases ha : a.throughCount = n
      · obtain ⟨c, rfl⟩ := a.exists_eq_rotation hn ha
        simp [hw, hback]
      · simpa [hw0 _ ha] using Submodule.subset_span (Set.mem_image_of_mem _ ha)
  · intro hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨D, hD, rfl⟩ := hx
      exact (hl D).trans (hw0 D hD)
    | zero => exact map_zero f
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul r x _ hx => rw [map_smul, hx, smul_zero]

/-- Jones's annular algebra is smaller: the subalgebra generated by all the turnbacks does not
contain the rotation, and for real `δ` it is closed under the involution. -/
theorem rotation_not_mem_adjoin (δ : ℝ) (n : ℕ) :
    AffineTL.basisDiagram (δ : ℂ) (Diagram.rotation (n + 2) 1) ∉
        Algebra.adjoin ℂ (Set.range (turnback (δ : ℂ) n)) ∧
      (∀ x ∈ Algebra.adjoin ℂ (Set.range (turnback (δ : ℂ) n)),
        star x ∈ Algebra.adjoin ℂ (Set.range (turnback (δ : ℂ) n))) := by
  obtain ⟨f, -, hf, hker⟩ := reduced_algebra (δ := (δ : ℂ)) (n := n + 2)
  refine ⟨fun h => ?_, fun x hx => ?_⟩
  · have hF : ∀ x ∈ Algebra.adjoin ℂ (Set.range (turnback (δ : ℂ) n)),
        ∃ r : ℂ, f x = LaurentPolynomial.C r := by
      intro x hx
      induction hx using Algebra.adjoin_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        refine ⟨0, ?_⟩
        rw [map_zero, hker]
        refine Submodule.subset_span ⟨ComposeSanity.efAt n i, ?_, rfl⟩
        have h1 := (ComposeSanity.throughCount_comp_le (n + 2) n (n + 2)
          (ComposeSanity.epsAt n i).adjoint (ComposeSanity.epsAt n i)).2
        have h2 : (ComposeSanity.epsAt n i).adjoint.throughCount ≤ n :=
          (Finset.card_filter_le _ _).trans_eq (by simp)
        show (ComposeSanity.efAt n i).throughCount ≠ n + 2
        simp only [ComposeSanity.efAt] at h1 ⊢
        omega
      | algebraMap r => exact ⟨r, f.commutes r⟩
      | add x y _ _ hx hy =>
        obtain ⟨r, hr⟩ := hx
        obtain ⟨s, hs⟩ := hy
        exact ⟨r + s, by rw [map_add, hr, hs, map_add]⟩
      | mul x y _ _ hx hy =>
        obtain ⟨r, hr⟩ := hx
        obtain ⟨s, hs⟩ := hy
        exact ⟨r * s, by rw [map_mul, hr, hs, map_mul]⟩
    obtain ⟨r, hr⟩ := hF _ h
    rw [hf] at hr
    simpa [LaurentPolynomial.T, LaurentPolynomial.C, -LaurentPolynomial.single_eq_C_mul_T] using
      congrArg (fun p => AddMonoidAlgebra.coeff p 1) hr
  · induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      rw [turnback, AffineTL.star_basisDiagram, ComposeSanity.efAt, Diagram.adjoint_comp,
        Diagram.adjoint_adjoint]
      exact Algebra.subset_adjoin ⟨i, rfl⟩
    | algebraMap r =>
      rw [Algebra.algebraMap_eq_smul_one, star_smul, star_one, ← Algebra.algebraMap_eq_smul_one]
      exact Subalgebra.algebraMap_mem _ _
    | add x y _ _ hx hy => rw [star_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [star_mul]; exact mul_mem hy hx

/-- Jones's tangle `F_i` has the turnbacks at `i` and `i + 1` on both circles and straight strands
elsewhere. -/
theorem efAt_straight (n : ℕ) (i : ℤ) :
    FurtherTheory.IsStraight (ComposeSanity.efAt n i) (FurtherTheory.pairAt (n + 2) i) := by
  have h0 : FurtherTheory.IsStraight (DiagramSanity.twoTurnbacks n)
      (FurtherTheory.pairAt (n + 2) 0) := by
    constructor
    all_goals try rfl
    all_goals
      rintro ⟨q, r, hr⟩
      rw [FurtherTheory.pairAt_zero]
      by_cases h : 2 ≤ r
      · simp [DiagramSanity.twoTurnbacks, h]
      · simp [DiagramSanity.twoTurnbacks, h, Nat.mod_eq_of_lt (show 1 - r < n + 2 by omega),
          show 1 - r ≠ r by omega]
  have h : ComposeSanity.efAt n i = (Diagram.rotation (n + 2) i).comp
      ((DiagramSanity.twoTurnbacks n).comp (Diagram.rotation (n + 2) (-i))) := by
    rw [ComposeSanity.efAt, (ComposeSanity.epsAt_eq n i).2, (ComposeSanity.epsAt_eq n i).1,
      ← (ComposeSanity.adjoint_comp_eps n).2]
    simp only [Diagram.comp_assoc]
  rw [h, show FurtherTheory.pairAt (n + 2) i =
      fun x => (FurtherTheory.pairAt (n + 2) 0 (x.shift (-i))).shift i from
    funext fun x => by rw [FurtherTheory.pairAt_conj, zero_add]]
  exact h0.conj i

/-- The turnbacks depend on the point only: a whole turn further they are the same. -/
theorem turnback_periodic (n : ℕ) (i m : ℤ) :
    turnback δ n (i + m * (n + 2 : ℕ)) = turnback δ n i := by
  have h := efAt_straight n (i + m * (n + 2 : ℕ))
  rw [FurtherTheory.pairAt_add_period] at h
  rw [turnback, turnback, h.ext (efAt_straight n i)]

/-- On any number of points, turnbacks that do not meet commute. -/
theorem turnback_comm (n : ℕ) (i j : ℤ) (h₀ : ¬ ((n + 2 : ℕ) : ℤ) ∣ j - i)
    (h₁ : ¬ ((n + 2 : ℕ) : ℤ) ∣ j - i - 1) (h₂ : ¬ ((n + 2 : ℕ) : ℤ) ∣ j - i + 1) :
    turnback δ n i * turnback δ n j = turnback δ n j * turnback δ n i := by
  obtain ⟨e, c, c'⟩ := (efAt_straight n i).comp_comm (efAt_straight n j)
    (FurtherTheory.pairAt_disjoint h₀ h₁ h₂)
  rw [turnback, turnback, AffineTL.basisDiagram_mul, AffineTL.basisDiagram_mul, e, c, c']

/-- Jones's presented algebra on the generators `F_i`, the indices modulo the number of points,
maps uniquely onto the subalgebra of the turnbacks, whose generators the involution fixes; that
subalgebra does not contain the rotation. -/
theorem jones_presentation (δ : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    (∀ i, star (turnback (δ : ℂ) n i) = turnback (δ : ℂ) n i) ∧
    (∃! φ : RingQuot (FurtherTheory.CyclicRel (δ : ℂ) (n + 2)) →ₐ[ℂ] AffineTL (δ : ℂ) (n + 2),
      (∀ i : ℤ, φ (RingQuot.mkAlgHom ℂ _ (FreeAlgebra.ι ℂ (i : ZMod (n + 2)))) =
          turnback (δ : ℂ) n i) ∧
        φ.range = Algebra.adjoin ℂ (Set.range (turnback (δ : ℂ) n))) ∧
    AffineTL.basisDiagram (δ : ℂ) (Diagram.rotation (n + 2) 1) ∉
      Algebra.adjoin ℂ (Set.range (turnback (δ : ℂ) n)) :=
  ⟨fun i => by rw [turnback, AffineTL.star_basisDiagram, (efAt_straight n i).adjoint],
    FurtherTheory.existsUnique_cyclicAlgHom (δ : ℂ) (n + 2) (turnback (δ : ℂ) n)
      (fun i m => turnback_periodic n i m) (fun i => (turnback_relations hn i).1)
      (fun i => (turnback_relations hn i).2) (turnback_comm n),
    (rotation_not_mem_adjoin δ n).1⟩

/-- In every representation of the algebra the ranges of all the turnbacks have one dimension, the
rotation carrying each onto the next. -/
theorem rank_range_turnback {H : Type} [AddCommGroup H] [Module ℂ H]
    (f : AffineTL δ (n + 2) →ₐ[ℂ] Module.End ℂ H) (i : ℤ) :
    Module.rank ℂ (LinearMap.range (f (turnback δ n (i + 1)))) =
      Module.rank ℂ (LinearMap.range (f (turnback δ n i))) := by
  let r : ℤ → Module.End ℂ H := fun c => f (AffineTL.basisDiagram δ (Diagram.rotation (n + 2) c))
  have hr : ∀ a b : ℤ, a + b = 0 → r a ∘ₗ r b = LinearMap.id := fun a b h => by
    show f _ * f _ = 1
    rw [← map_mul, rotation_mul, h, Diagram.rotation_zero, ← AffineTL.one_eq, map_one]
  let e : H ≃ₗ[ℂ] H := LinearEquiv.ofLinearMap (r 1) (r (-1)) (hr 1 (-1) (by norm_num))
    (hr (-1) 1 (by norm_num))
  have h : f (turnback δ n (i + 1)) =
      e.toLinearMap ∘ₗ f (turnback δ n i) ∘ₗ e.symm.toLinearMap := by
    rw [← rotation_turnback, map_mul, map_mul]
    rfl
  rw [h, LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top _ e.symm.range]
  exact LinearEquiv.rank_eq (e.submoduleMap _).symm

/-- On no points the algebra is the polynomial algebra in the closed curve. -/
theorem polynomial_equiv :
    ∃ e : Polynomial ℂ ≃ₐ[ℂ] AffineTL δ 0, ∀ k : ℕ,
      e (Polynomial.X ^ k) = AffineTL.basisDiagram δ (Diagram.concentric k) := by
  let φ : Polynomial ℂ →ₐ[ℂ] AffineTL δ 0 :=
    Polynomial.aeval (AffineTL.basisDiagram δ (Diagram.concentric 1))
  have hX : ∀ k : ℕ, φ (Polynomial.X ^ k) = AffineTL.basisDiagram δ (Diagram.concentric k) := by
    intro k
    rw [map_pow, Polynomial.aeval_X]
    induction k with
    | zero =>
      rw [pow_zero, AffineTL.one_eq]
      exact congrArg _ (Diagram.eq_concentric _)
    | succ k ih => rw [pow_succ, ih, concentric_mul, add_comm]
  have hbij : Function.Bijective φ := by
    refine ⟨?_, fun x => ?_⟩
    · have hli := (basisDiagram_basis (δ := δ)).1.comp _ DiagramSanity.concentric_injective
      rw [injective_iff_map_eq_zero]
      intro p hp
      rw [p.as_sum_range_C_mul_X_pow, map_sum] at hp
      simp only [map_mul, hX, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
        one_mul, φ] at hp
      ext k
      rw [Polynomial.coeff_zero]
      by_cases hk : k ∈ Finset.range (p.natDegree + 1)
      · exact linearIndependent_iff'.1 hli _ _ hp k hk
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by simp at hk; omega)
    · induction x using AffineTL.induction with
      | h0 => exact ⟨0, map_zero φ⟩
      | hadd x y hx hy =>
        obtain ⟨p, rfl⟩ := hx
        obtain ⟨q, rfl⟩ := hy
        exact ⟨p + q, map_add φ p q⟩
      | hbasis r a =>
        exact ⟨r • Polynomial.X ^ a.loops, by rw [map_smul, hX, ← Diagram.eq_concentric]⟩
  exact ⟨AlgEquiv.ofBijective φ hbij, hX⟩

end AnnularTL.AffineTLSanity
