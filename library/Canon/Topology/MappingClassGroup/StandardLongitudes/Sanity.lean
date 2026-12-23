import Canon.Topology.MappingClassGroup.StandardLongitudes
import Canon.Lemmas.Topology.TorusChain.Connected
import Canon.Lemmas.Topology.TorusChain.Smooth

/-!
# Tests for `StandardSurface.longitude` and `StandardSurface.meridian`

* Every longitude is an embedded circle, and so are the two outer meridians; the inner ones are
  connected and pass through the neck.
* Longitudes are pairwise disjoint and so are meridians; a longitude meets exactly the two
  meridians on either side of its torus, each in one point.
-/

noncomputable section

namespace StandardLongitudesSanity

open Set Real Function StandardSurface

/-- The angle of `-1` is `π`. -/
theorem arg_exp_pi : Complex.arg ((Circle.exp π : Circle) : ℂ) = π :=
  Circle.arg_exp (by linarith [pi_pos]) le_rfl

/-- The circle contains `-1` apart from `1`. -/
theorem exp_pi_ne_one : Circle.exp π ≠ 1 := Circle.exp_pi_ne_one

/-- A point with second coordinate `-1` is far from both discs. -/
theorem far_of_snd {p : Circle × Circle} (h : p.2 = Circle.exp π) :
    1 ≤ distSqOne p ∧ 1 ≤ distSqNegOne p := by
  have h1 : (1 : ℝ) ≤ π ^ 2 := by nlinarith [two_le_pi]
  simp only [distSqOne, distSqNegOne, h, arg_exp_pi]
  constructor <;> nlinarith [sq_nonneg (Complex.arg (p.1 : ℂ)),
    sq_nonneg (Complex.arg (-(p.1 : ℂ)))]

/-- A point far from both discs is alone in its class. -/
theorem eq_of_far {g : ℕ} {a b : ChainPiece g} (h : 1 ≤ distSqOne a.1.2)
    (h' : 1 ≤ distSqNegOne a.1.2)
    (e : (Quot.mk _ a : ChainSpace g) = Quot.mk _ b) : a = b := by
  rcases TorusChain.Topo.mk_eq_mk_iff.1 e with e | e | e
  · exact e
  · linarith [e.2.2.1]
  · obtain ⟨-, h1, h2, h3⟩ := e
    have := (TorusChain.Topo.annNeg_neckMap ⟨h1, h2⟩).2
    rw [← h3] at this
    linarith

/-- Glued points with first coordinates `1` or `-1`: the first has `1`, the second `-1`. -/
theorem fst_of_neck {g : ℕ} {a b : ChainPiece g} (h : Neck g a b) :
    (a.1.2.1 = 1 ∨ a.1.2.1 = Circle.exp π) → a.1.2.1 = 1 ∧ b.1.2.1 = Circle.exp π := by
  rintro (e | e)
  · refine ⟨e, ?_⟩
    rw [h.2.2.2, neckMap, e]
    simp
  · have h1 := h.2.2.1
    simp only [distSqOne, e, arg_exp_pi] at h1
    nlinarith [two_le_pi, sq_nonneg (Complex.arg (a.1.2.2 : ℂ))]

/-- Every longitude is an embedded circle. -/
theorem longitude_is_circle (g : ℕ) (i : Fin (g + 1)) :
    ∃ c : Circle → StandardSurface (g + 1), Continuous c ∧ Injective c ∧
      range c = longitude g i := by
  have hmem : ∀ z : Circle, (z, Circle.exp π) ∈ chainRegion (g + 1) i := fun z => by
    have h := TorusChain.Conn.base_mem (g := g) i (Complex.arg (z : ℂ))
    rwa [Circle.exp_arg] at h
  let c : Circle → ChainSpace (g + 1) := fun z => Quot.mk _ ⟨(i, (z, Circle.exp π)), hmem z⟩
  refine ⟨c, continuous_quot_mk.comp ((continuous_const.prodMk
    (continuous_id.prodMk continuous_const)).subtype_mk _), fun z z' h => ?_, ?_⟩
  · have := eq_of_far (far_of_snd rfl).1 (far_of_snd rfl).2 h
    exact congrArg (fun a : ChainPiece (g + 1) => a.1.2.1) this
  · refine Subset.antisymm (range_subset_iff.2 fun z => ⟨_, rfl, rfl, rfl⟩) ?_
    rintro x ⟨⟨⟨k, z, w⟩, hk⟩, rfl, e1, e2⟩
    obtain rfl : k = i := Fin.ext e1
    obtain rfl : w = Circle.exp π := e2
    exact ⟨z, rfl⟩

/-- The first meridian is an embedded circle, `{-1} × S¹` of the first torus. -/
theorem meridian_zero_is_circle (g : ℕ) :
    ∃ c : Circle → StandardSurface (g + 1), Continuous c ∧ Injective c ∧
      range c = meridian g 0 := by
  have hmem : ∀ w : Circle, (Circle.exp π, w) ∈ chainRegion (g + 1) (0 : Fin (g + 1)) := fun w => by
    refine ⟨fun _ => ?_, fun h => absurd h (lt_irrefl 0)⟩
    simp only [distSqOne, arg_exp_pi]
    nlinarith [two_le_pi, sq_nonneg (Complex.arg (w : ℂ))]
  let c : Circle → ChainSpace (g + 1) := fun w =>
    Quot.mk _ ⟨((0 : Fin (g + 1)), (Circle.exp π, w)), hmem w⟩
  refine ⟨c, continuous_quot_mk.comp ((continuous_const.prodMk
    (continuous_const.prodMk continuous_id)).subtype_mk _), fun w w' h => ?_, ?_⟩
  · exact congrArg (fun a : ChainPiece (g + 1) => a.1.2.2)
      (TorusChain.Topo.mk_injective_piece (a := ⟨(_, (_, w)), hmem w⟩)
        (b := ⟨(_, (_, w')), hmem w'⟩) rfl h)
  · refine Subset.antisymm (range_subset_iff.2 fun w => ⟨_, rfl, Or.inr ⟨rfl, rfl⟩⟩) ?_
    rintro x ⟨⟨⟨k, z, w⟩, hk⟩, rfl, ⟨e1, -⟩ | ⟨e1, e2⟩⟩
    · simp at e1
    · obtain rfl : k = (0 : Fin (g + 1)) := Fin.ext e1
      obtain rfl : z = Circle.exp π := e2
      exact ⟨w, rfl⟩

/-- The last meridian is an embedded circle, `{1} × S¹` of the last torus. -/
theorem meridian_last_is_circle (g : ℕ) :
    ∃ c : Circle → StandardSurface (g + 1), Continuous c ∧ Injective c ∧
      range c = meridian g (Fin.last (g + 1)) := by
  have hmem : ∀ w : Circle, ((1 : Circle), w) ∈ chainRegion (g + 1) (Fin.last g) := fun w => by
    refine ⟨fun h => absurd h (by simp), fun _ => ?_⟩
    simp only [distSqNegOne, Circle.coe_one, Complex.arg_neg_one]
    nlinarith [two_le_pi, sq_nonneg (Complex.arg (w : ℂ))]
  let c : Circle → ChainSpace (g + 1) := fun w =>
    Quot.mk _ ⟨(Fin.last g, ((1 : Circle), w)), hmem w⟩
  refine ⟨c, continuous_quot_mk.comp ((continuous_const.prodMk
    (continuous_const.prodMk continuous_id)).subtype_mk _), fun w w' h => ?_, ?_⟩
  · exact congrArg (fun a : ChainPiece (g + 1) => a.1.2.2)
      (TorusChain.Topo.mk_injective_piece (a := ⟨(_, (_, w)), hmem w⟩)
        (b := ⟨(_, (_, w')), hmem w'⟩) rfl h)
  · refine Subset.antisymm
      (range_subset_iff.2 fun w => ⟨_, rfl, Or.inl ⟨by simp, rfl⟩⟩) ?_
    rintro x ⟨⟨⟨k, z, w⟩, hk⟩, rfl, ⟨e1, e2⟩ | ⟨e1, -⟩⟩
    · obtain rfl : k = Fin.last g := Fin.ext (by simpa using e1)
      obtain rfl : z = 1 := e2
      exact ⟨w, rfl⟩
    · have := k.isLt
      simp only [chainLength] at this
      simp at e1
      omega

/-- The endpoints: `(-1, 1)` of the first torus lies on the first meridian and `(1, 1)` of the
last torus on the last one, and neither lies on a longitude. -/
theorem endpoints (g : ℕ) (i : Fin (g + 1)) :
    ∃ p q : StandardSurface (g + 1),
      (∃ h, p = (Quot.mk _ ⟨((0 : Fin (g + 1)), (Circle.exp π, 1)), h⟩ : ChainSpace (g + 1))) ∧
      (∃ h, q = (Quot.mk _ ⟨(Fin.last g, ((1 : Circle), 1)), h⟩ : ChainSpace (g + 1))) ∧
      p ∈ meridian g 0 ∧ q ∈ meridian g (Fin.last (g + 1)) ∧
      p ∉ longitude g i ∧ q ∉ longitude g i := by
  have hp : (Circle.exp π, (1 : Circle)) ∈ chainRegion (g + 1) (0 : Fin (g + 1)) := by
    refine ⟨fun _ => ?_, fun h => absurd h (lt_irrefl 0)⟩
    simp only [distSqOne, arg_exp_pi]
    nlinarith [two_le_pi, sq_nonneg (Complex.arg ((1 : Circle) : ℂ))]
  have hq : ((1 : Circle), (1 : Circle)) ∈ chainRegion (g + 1) (Fin.last g) := by
    refine ⟨fun h => absurd h (by simp), fun _ => ?_⟩
    simp only [distSqNegOne, Circle.coe_one, Complex.arg_neg_one]
    nlinarith [two_le_pi, sq_nonneg (Complex.arg (1 : ℂ))]
  refine ⟨_, _, ⟨hp, rfl⟩, ⟨hq, rfl⟩, ⟨_, rfl, Or.inr ⟨rfl, rfl⟩⟩,
    ⟨_, rfl, Or.inl ⟨by simp, rfl⟩⟩, ?_, ?_⟩
  all_goals
    rintro ⟨a, e, -, e2⟩
    have := eq_of_far (far_of_snd e2).1 (far_of_snd e2).2 e
    rw [this] at e2
    exact exp_pi_ne_one e2.symm

/-- An inner meridian crosses the neck: the point at angles `(0, 1/2)` of torus `i - 1` and the
point at angles `(π, 1/2)` of torus `i` are the same point of it. -/
theorem meridian_crosses_neck (g : ℕ) (k : Fin g) :
    ∃ h h', (Quot.mk _ ⟨(k.castSucc, ((1 : Circle), Circle.exp (1 / 2))), h⟩ :
        ChainSpace (g + 1)) = Quot.mk _ ⟨(k.succ, (Circle.exp π, Circle.exp (1 / 2))), h'⟩ ∧
      (Quot.mk _ ⟨(k.castSucc, ((1 : Circle), Circle.exp (1 / 2))), h⟩ : ChainSpace (g + 1)) ∈
        meridian g k.succ.castSucc := by
  have ha : Complex.arg ((Circle.exp (1 / 2) : Circle) : ℂ) = 1 / 2 :=
    Circle.arg_exp (by linarith [pi_pos]) (by linarith [two_le_pi])
  have h : ((1 : Circle), Circle.exp (1 / 2)) ∈ chainRegion (g + 1) k.castSucc := by
    constructor <;> intro _ <;>
      simp only [distSqOne, distSqNegOne, Circle.coe_one, Complex.arg_one, Complex.arg_neg_one,
        ha] <;> nlinarith [sq_nonneg π]
  have h' : (Circle.exp π, Circle.exp (1 / 2)) ∈ chainRegion (g + 1) k.succ := by
    constructor <;> intro _ <;> simp only [distSqOne, distSqNegOne, ha] <;>
      nlinarith [sq_nonneg (Complex.arg ((Circle.exp π : Circle) : ℂ)),
        sq_nonneg (Complex.arg (-((Circle.exp π : Circle) : ℂ)))]
  refine ⟨h, h', Quot.sound ⟨by simp, ?_, ?_, ?_⟩, ⟨_, rfl, Or.inl ⟨by simp, rfl⟩⟩⟩ <;>
    simp only [neckMap, distSqOne, Circle.coe_one, Complex.arg_one, ha] <;> norm_num

/-- Different longitudes are disjoint. -/
theorem disjoint_longitude (g : ℕ) {i j : Fin (g + 1)} (hij : i ≠ j) :
    Disjoint (longitude g i) (longitude g j) := by
  rw [Set.disjoint_left]
  rintro x ⟨a, rfl, e1, e2⟩ ⟨b, e, e3, -⟩
  have := eq_of_far (far_of_snd e2).1 (far_of_snd e2).2 e.symm
  rw [this] at e1
  exact hij (Fin.ext (e1.symm.trans e3))

/-- Different meridians are disjoint. -/
theorem disjoint_meridian (g : ℕ) {i j : Fin (g + 2)} (hij : i ≠ j) :
    Disjoint (meridian g i) (meridian g j) := by
  rw [Set.disjoint_left]
  rintro x ⟨a, rfl, ha⟩ ⟨b, e, hb⟩
  rcases TorusChain.Topo.mk_eq_mk_iff.1 e with rfl | hn | hn
  · rcases ha with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases hb with ⟨b1, b2⟩ | ⟨b1, b2⟩
    · exact hij (Fin.ext (a1.symm.trans b1))
    · exact exp_pi_ne_one (b2.symm.trans a2)
    · exact exp_pi_ne_one (a2.symm.trans b2)
    · exact hij (Fin.ext (a1.symm.trans b1))
  all_goals
    have hk : _ = _ + 1 := hn.1
    obtain ⟨hu, hv⟩ := fst_of_neck hn (by
      first
        | exact hb.imp And.right And.right
        | exact ha.imp And.right And.right)
    rcases ha with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases hb with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
      first
        | exact exp_pi_ne_one (hu.symm.trans ‹_›).symm
        | exact exp_pi_ne_one (hv.symm.trans ‹_›)
        | exact hij (Fin.ext (by omega))

/-- A longitude meets exactly the meridians on either side of its torus, each in one point. -/
theorem longitude_inter_meridian (g : ℕ) (i : Fin (g + 1)) (j : Fin (g + 2)) :
    ((j.val = i.val ∨ j.val = i.val + 1) → ∃ x, longitude g i ∩ meridian g j = {x}) ∧
      (¬(j.val = i.val ∨ j.val = i.val + 1) → longitude g i ∩ meridian g j = ∅) := by
  have key : ∀ x ∈ longitude g i ∩ meridian g j, ∃ a : ChainPiece (g + 1),
      (Quot.mk _ a : ChainSpace (g + 1)) = x ∧ a.1.1.val = i.val ∧ a.1.2.2 = Circle.exp π ∧
        ((i.val + 1 = j.val ∧ a.1.2.1 = 1) ∨ (i.val = j.val ∧ a.1.2.1 = Circle.exp π)) := by
    rintro x ⟨⟨a, rfl, e1, e2⟩, ⟨b, e, hb⟩⟩
    have := eq_of_far (far_of_snd e2).1 (far_of_snd e2).2 e.symm
    subst this
    exact ⟨a, rfl, e1, e2, hb.imp (fun h => ⟨e1 ▸ h.1, h.2⟩) (fun h => ⟨e1 ▸ h.1, h.2⟩)⟩
  refine ⟨fun hj => ?_, fun hj => Set.eq_empty_of_forall_notMem fun x hx => ?_⟩
  · let z : Circle := if j.val = i.val then Circle.exp π else 1
    have hmem : (z, Circle.exp π) ∈ chainRegion (g + 1) i := by
      have h := TorusChain.Conn.base_mem (g := g) i (Complex.arg (z : ℂ))
      rwa [Circle.exp_arg] at h
    refine ⟨(Quot.mk _ ⟨(i, (z, Circle.exp π)), hmem⟩ : ChainSpace (g + 1)),
      Subset.antisymm (fun x hx => ?_) (singleton_subset_iff.2 ⟨⟨_, rfl, rfl, rfl⟩, _, rfl, ?_⟩)⟩
    · obtain ⟨⟨⟨k, z', w'⟩, hk⟩, rfl, e1, e2, e3⟩ := key x hx
      obtain rfl : k = i := Fin.ext e1
      obtain rfl : w' = Circle.exp π := e2
      have hz : z' = z := by
        rcases e3 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp only [z, if_neg (show ¬j.val = k.val by omega)]
          exact h2
        · simp only [z, if_pos h1.symm]
          exact h2
      subst hz
      rfl
    · by_cases h : j.val = i.val
      · exact Or.inr ⟨h.symm, if_pos h⟩
      · exact Or.inl ⟨(hj.resolve_left h).symm, if_neg h⟩
  · obtain ⟨a, -, -, -, h | h⟩ := key x hx <;> exact hj (by omega)

end StandardLongitudesSanity

end
