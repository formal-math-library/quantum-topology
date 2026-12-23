import Canon.Other.Proofs.Lemmas.TQFT.BHMV.CutSign
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PlanarRegion
import Mathlib.Topology.Homotopy.Lifting

/-!
# Maps of a standard handlebody to the circle

Each closed half of the standard handlebody of genus `g`, above or below the axis of the holes,
contracts within itself, so a map of the handlebody to the circle has an angle on both halves. On
each of the `g + 1` segments of the axis the two angles differ by a constant, and the angles round
the holes realise all such constants. So every map is the product of powers of the angles round
the holes and of a map with an angle, and the parity of the winding of a link under it is decided
by those round the holes.

## Main results

* `Canon.BHMVPlanar.exists_angle_mul_prod_holeAngle`
* `Canon.BHMVPlanar.windingSign_eq_one_of_holeAngle`
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology unitInterval

namespace Canon.BHMVPlanar

variable {g : ℕ}

private lemma height_eq (q : Hole [g]) : ((q.1 : ℕ) : ℝ) = 0 := by
  have h : (q.1 : ℕ) < 1 := q.1.2
  exact_mod_cast Nat.lt_one_iff.1 h

/-- A closed half of the handlebody. -/
private def half (g : ℕ) (sg : ℝ) : Set (standardHandlebodyUnion [g]) :=
  {x | 0 ≤ sg * (x : EuclideanSpace ℝ (Fin 3)) 1}

private lemma continuous_coord (k : Fin 3) :
    Continuous fun x : standardHandlebodyUnion [g] => (x : EuclideanSpace ℝ (Fin 3)) k :=
  (PiLp.continuous_apply 2 _ k).comp continuous_subtype_val

private lemma isClosed_half (sg : ℝ) : IsClosed (half g sg) :=
  isClosed_le continuous_const (continuous_const.mul (continuous_coord 1))

/-- A height above all the holes and inside the outer circle. -/
private def ridge (g : ℕ) (a : ℝ) : ℝ :=
  √((3 * g + 2) ^ 2 - a ^ 2 - min (((3 * g + 2) ^ 2 - a ^ 2) / 2) 1)

private lemma ridge_mem {a : ℝ} (ha : a ^ 2 < (3 * g + 2 : ℝ) ^ 2) :
    (a, ridge g a) ∈ planarRegion g := by
  set D : ℝ := (3 * g + 2) ^ 2 - a ^ 2
  have hD : 0 < D := sub_pos.2 ha
  have hm : 0 < D - min (D / 2) 1 := by linarith [min_le_left (D / 2) 1]
  have hs : ridge g a ^ 2 = D - min (D / 2) 1 := Real.sq_sqrt hm.le
  rw [mem_planarRegion]
  refine ⟨?_, fun i => ?_⟩
  · show a ^ 2 + ridge g a ^ 2 < _
    rw [hs]
    have : 0 < min (D / 2) 1 := lt_min (half_pos hD) one_pos
    simp only [D] at this ⊢
    linarith
  · show 1 < (a - 3 * ((i : ℝ) + 1)) ^ 2 + ridge g a ^ 2
    rw [hs]
    rcases lt_or_ge 1 ((a - 3 * ((i : ℝ) + 1)) ^ 2) with h | h
    · linarith
    · obtain ⟨h1, h2⟩ := abs_le.1 ((sq_le_one_iff_abs_le_one _).1 h)
      have hi : (i : ℝ) + 1 ≤ g := by exact_mod_cast i.2
      have hi0 : (0 : ℝ) ≤ i := (i : ℕ).cast_nonneg
      have hD3 : 3 ≤ D := by simp only [D]; nlinarith
      linarith [min_le_right (D / 2) 1, sq_nonneg (a - 3 * ((i : ℝ) + 1))]

private lemma ridge_nonneg (a : ℝ) : 0 ≤ ridge g a := Real.sqrt_nonneg _

private lemma continuous_ridge : Continuous (ridge g) := by
  unfold ridge
  fun_prop

private lemma blend_mem {a b b' t : ℝ} (h : (a, b) ∈ planarRegion g) (h' : (a, b') ∈ planarRegion g)
    (hbb : 0 ≤ b * b') (ht : t ∈ Icc (0 : ℝ) 1) : (a, (1 - t) * b + t * b') ∈ planarRegion g := by
  rw [mem_planarRegion] at h h' ⊢
  have h1 : 0 ≤ 1 - t := sub_nonneg.2 ht.2
  have hsq : min (b ^ 2) (b' ^ 2) ≤ ((1 - t) * b + t * b') ^ 2 ∧
      ((1 - t) * b + t * b') ^ 2 ≤ max (b ^ 2) (b' ^ 2) := by
    constructor
    · rcases le_total (b ^ 2) (b' ^ 2) with e | e
      · rw [min_eq_left e]
        have : b ^ 2 ≤ b * b' := by nlinarith
        nlinarith [mul_nonneg (mul_nonneg h1 ht.1) (sub_nonneg.2 this),
          mul_nonneg (sq_nonneg t) (sub_nonneg.2 e)]
      · rw [min_eq_right e]
        have : b' ^ 2 ≤ b * b' := by nlinarith
        nlinarith [mul_nonneg (mul_nonneg h1 ht.1) (sub_nonneg.2 this),
          mul_nonneg (sq_nonneg (1 - t)) (sub_nonneg.2 e)]
    · have : ((1 - t) * b + t * b') ^ 2 ≤ (1 - t) * b ^ 2 + t * b' ^ 2 := by
        nlinarith [mul_nonneg (mul_nonneg h1 ht.1) (sq_nonneg (b - b'))]
      refine this.trans ?_
      nlinarith [le_max_left (b ^ 2) (b' ^ 2), le_max_right (b ^ 2) (b' ^ 2), ht.1]
  refine ⟨?_, fun i => ?_⟩
  · have h2 : max (b ^ 2) (b' ^ 2) < (3 * g + 2 : ℝ) ^ 2 - a ^ 2 :=
      max_lt (by linarith [h.1]) (by linarith [h'.1])
    show a ^ 2 + ((1 - t) * b + t * b') ^ 2 < _
    linarith [hsq.2]
  · have h2 : 1 - (a - 3 * ((i : ℝ) + 1)) ^ 2 < min (b ^ 2) (b' ^ 2) :=
      lt_min (by linarith [h.2 i]) (by linarith [h'.2 i])
    show 1 < (a - 3 * ((i : ℝ) + 1)) ^ 2 + ((1 - t) * b + t * b') ^ 2
    linarith [hsq.1]

private lemma mem_point {a b z : ℝ} (h : (a, b) ∈ planarRegion g) (hz : z ∈ Ioo (0 : ℝ) 1) :
    (!₂[a, b, z] : EuclideanSpace ℝ (Fin 3)) ∈ standardHandlebodyUnion [g] :=
  mem_union_singleton.2 ⟨by simpa using h, by simpa using hz⟩

private lemma continuous_point {X : Type*} [TopologicalSpace X] {a b z : X → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hz : Continuous z) :
    Continuous fun x => (!₂[a x, b x, z x] : EuclideanSpace ℝ (Fin 3)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by fin_cases i <;> assumption)

/-- Homotopic maps to the circle have angles together. -/
private lemma exists_angle_end {A : Type*} [TopologicalSpace A] (H : C(I × A, Circle)) (θ : C(A, ℝ))
    (h : ∀ a, H (0, a) = Circle.exp (θ a)) :
    ∃ θ' : C(A, ℝ), ∀ a, Circle.exp (θ' a) = H (1, a) :=
  ⟨(Circle.isCoveringMap_exp.liftHomotopy H θ h).comp
      ⟨fun a => ((1 : I), a), by fun_prop⟩,
    fun a => congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts H θ h) (1, a)⟩

/-- A map of the handlebody to the circle has an angle on each closed half. -/
private lemma exists_angle_half (Θ : C(standardHandlebodyUnion [g], Circle)) {sg : ℝ}
    (hsg : sg = 1 ∨ sg = -1) :
    ∃ ψ : C(half g sg, ℝ), ∀ x, Circle.exp (ψ x) = Θ x := by
  have hsq : sg ^ 2 = 1 := by rcases hsg with rfl | rfl <;> norm_num
  have hmem : ∀ {a : ℝ}, a ^ 2 < (3 * g + 2 : ℝ) ^ 2 → (a, sg * ridge g a) ∈ planarRegion g :=
    fun {a} ha => by
      have h := mem_planarRegion.1 (ridge_mem (g := g) ha)
      simp only at h
      rw [mem_planarRegion]
      simpa [mul_pow, hsq] using h
  have hx : ∀ x : half g sg, ((x.1 : EuclideanSpace ℝ (Fin 3)) 0) ^ 2 < (3 * g + 2 : ℝ) ^ 2 :=
    fun x => by
      have h := (mem_planarRegion.1 (mem_union_singleton.1 x.1.2).1).1
      simp only at h
      nlinarith [sq_nonneg ((x.1 : EuclideanSpace ℝ (Fin 3)) 1)]
  let coord : Fin 3 → half g sg → ℝ := fun k x => (x.1 : EuclideanSpace ℝ (Fin 3)) k
  have hc : ∀ k, Continuous fun p : I × half g sg => coord k p.2 := fun k =>
    (continuous_coord k).comp (continuous_subtype_val.comp continuous_snd)
  have ht : Continuous fun p : I × half g sg => (p.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have m1 : ∀ p : I × half g sg, (!₂[(p.1 : ℝ) * coord 0 p.2,
      sg * ridge g ((p.1 : ℝ) * coord 0 p.2), (1 - (p.1 : ℝ)) * (1 / 2) + (p.1 : ℝ) * coord 2 p.2] :
        EuclideanSpace ℝ (Fin 3)) ∈ standardHandlebodyUnion [g] := fun p => by
    refine mem_point (hmem ?_) ?_
    · rw [mul_pow]
      exact (mul_le_of_le_one_left (sq_nonneg _)
        (pow_le_one₀ p.1.2.1 p.1.2.2)).trans_lt (hx p.2)
    · exact (convex_Ioo (0 : ℝ) 1) (by norm_num) (mem_union_singleton.1 p.2.1.2).2
        (sub_nonneg.2 p.1.2.2) p.1.2.1 (sub_add_cancel _ _)
  have m2 : ∀ p : I × half g sg, (!₂[coord 0 p.2,
      (1 - (p.1 : ℝ)) * (sg * ridge g (coord 0 p.2)) + (p.1 : ℝ) * coord 1 p.2, coord 2 p.2] :
        EuclideanSpace ℝ (Fin 3)) ∈ standardHandlebodyUnion [g] := fun p => by
    refine mem_point (blend_mem (hmem (hx p.2)) (mem_union_singleton.1 p.2.1.2).1 ?_ p.1.2)
      (mem_union_singleton.1 p.2.1.2).2
    have h := mul_nonneg (ridge_nonneg (g := g) (coord 0 p.2)) (p.2.2 : 0 ≤ sg * coord 1 p.2)
    linarith
  let H₁ : C(I × half g sg, standardHandlebodyUnion [g]) :=
    ⟨fun p => ⟨_, m1 p⟩, (continuous_point (ht.mul (hc 0))
      (continuous_const.mul (continuous_ridge.comp (ht.mul (hc 0))))
      (((continuous_const.sub ht).mul continuous_const).add (ht.mul (hc 2)))).subtype_mk _⟩
  let H₂ : C(I × half g sg, standardHandlebodyUnion [g]) :=
    ⟨fun p => ⟨_, m2 p⟩, (continuous_point (hc 0)
      (((continuous_const.sub ht).mul (continuous_const.mul (continuous_ridge.comp (hc 0)))).add
        (ht.mul (hc 1))) (hc 2)).subtype_mk _⟩
  rcases isEmpty_or_nonempty (half g sg) with h | ⟨⟨x₀⟩⟩
  · exact ⟨0, fun x => h.elim x⟩
  obtain ⟨a, ha⟩ := Circle.exp_surjective (Θ (H₁ (0, x₀)))
  obtain ⟨θ₁, hθ₁⟩ := exists_angle_end (Θ.comp H₁) (ContinuousMap.const _ a) fun x => by
    show Θ (H₁ (0, x)) = Circle.exp a
    rw [ha]
    congr 1
    exact Subtype.ext (by simp [H₁, coord])
  obtain ⟨θ₂, hθ₂⟩ := exists_angle_end (Θ.comp H₂) θ₁ fun x => by
    rw [hθ₁]
    show Θ (H₂ (0, x)) = Θ (H₁ (1, x))
    congr 1
    exact Subtype.ext (by simp [H₁, H₂, coord])
  refine ⟨θ₂, fun x => ?_⟩
  rw [hθ₂]
  show Θ (H₂ (1, x)) = Θ x
  congr 1
  refine Subtype.ext (PiLp.ext fun k => ?_)
  fin_cases k <;> simp [H₂, coord]

/-- The angle round a hole on a closed half. -/
private def halfAngle (sg : ℝ) (q : Hole [g]) (x : standardHandlebodyUnion [g]) : ℝ :=
  sg * (Real.pi / 2) + Complex.arg (-(sg : ℂ) * Complex.I * holeVec q x)

private lemma holeVec_eq (q : Hole [g]) (x : standardHandlebodyUnion [g]) :
    holeVec q x = planeCoord (x : EuclideanSpace ℝ (Fin 3)) - holeX q.1 q.2 := by
  rw [holeVec, if_pos]
  rw [height_eq q, mul_zero, sub_zero]
  exact (mem_union_singleton.1 x.2).2

private lemma re_turn (sg : ℝ) (q : Hole [g]) (x : standardHandlebodyUnion [g]) :
    (-(sg : ℂ) * Complex.I * holeVec q x).re = sg * (x : EuclideanSpace ℝ (Fin 3)) 1 ∧
      (-(sg : ℂ) * Complex.I * holeVec q x).im =
        -sg * ((x : EuclideanSpace ℝ (Fin 3)) 0 - holeX q.1 q.2) := by
  rw [holeVec_eq, planeCoord_apply]
  simp

private lemma turn_mem_slitPlane {sg : ℝ} (hsg : sg ≠ 0) (q : Hole [g])
    {x : standardHandlebodyUnion [g]} (hx : x ∈ half g sg) :
    -(sg : ℂ) * Complex.I * holeVec q x ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff, (re_turn sg q x).1, (re_turn sg q x).2]
  rcases (show 0 ≤ sg * _ from hx).lt_or_eq with h | h
  · exact Or.inl h
  · refine Or.inr (mul_ne_zero (neg_ne_zero.2 hsg) fun h0 => holeVec_ne_zero q x ?_)
    rw [holeVec_eq, planeCoord_apply]
    apply Complex.ext <;> simp [h0, (mul_eq_zero.1 h.symm).resolve_left hsg]

private lemma continuousOn_halfAngle {sg : ℝ} (hsg : sg ≠ 0) (q : Hole [g]) :
    ContinuousOn (halfAngle sg q) (half g sg) := by
  intro x hx
  refine (continuousAt_const.add ?_).continuousWithinAt
  exact ContinuousAt.comp (f := fun y => -(sg : ℂ) * Complex.I * holeVec q y)
    (Complex.continuousAt_arg (turn_mem_slitPlane hsg q hx))
    (continuous_const.mul (contMDiff_holeVec q).continuous).continuousAt

private lemma exp_halfAngle {sg : ℝ} (hsg : sg = 1 ∨ sg = -1) (q : Hole [g])
    (x : standardHandlebodyUnion [g]) : Circle.exp (halfAngle sg q x) = holeAngle q x := by
  refine Circle.coe_inj.1 ?_
  show _ = holeVec q x / (‖holeVec q x‖ : ℂ)
  rw [halfAngle, Circle.coe_exp, Complex.ofReal_add, add_mul, Complex.exp_add,
    eq_div_iff (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (holeVec_ne_zero q x)))]
  have hn : ‖-(sg : ℂ) * Complex.I * holeVec q x‖ = ‖holeVec q x‖ := by
    rcases hsg with rfl | rfl <;> simp
  have h1 : Complex.exp (((sg * (Real.pi / 2) : ℝ) : ℂ) * Complex.I) = sg * Complex.I := by
    rcases hsg with rfl | rfl
    · simp [Complex.exp_pi_div_two_mul_I]
    · simp only [neg_mul, one_mul, Complex.ofReal_neg, Complex.exp_neg, Complex.ofReal_one]
      rw [show ((Real.pi / 2 : ℝ) : ℂ) = (Real.pi : ℂ) / 2 by push_cast; rfl,
        Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  rw [h1, mul_assoc, ← hn, mul_comm (Complex.exp _), Complex.norm_mul_exp_arg_mul_I]
  have hsg2 : (sg : ℂ) * sg = 1 := by rcases hsg with rfl | rfl <;> simp
  linear_combination (-(holeVec q x) * ((sg : ℂ) * sg)) * Complex.I_mul_I + holeVec q x * hsg2

/-- On the axis the two angles round a hole differ by a turn exactly left of it. -/
private lemma halfAngle_sub (q : Hole [g]) {x : standardHandlebodyUnion [g]}
    (hx : (x : EuclideanSpace ℝ (Fin 3)) 1 = 0) :
    halfAngle 1 q x - halfAngle (-1) q x =
      if (x : EuclideanSpace ℝ (Fin 3)) 0 < holeX q.1 q.2 then 2 * Real.pi else 0 := by
  set r := (x : EuclideanSpace ℝ (Fin 3)) 0 - holeX q.1 q.2 with hr
  have hv : holeVec q x = (r : ℂ) := by
    rw [holeVec_eq, planeCoord_apply]
    apply Complex.ext <;> simp [hx, hr]
  have hr0 : r ≠ 0 := fun h => holeVec_ne_zero q x (by rw [hv, h, Complex.ofReal_zero])
  rw [halfAngle, halfAngle, hv]
  rcases hr0.lt_or_gt with h | h
  · rw [if_pos (by linarith [hr]),
      show -((1 : ℝ) : ℂ) * Complex.I * (r : ℂ) = ((-r : ℝ) : ℂ) * Complex.I by push_cast; ring,
      show -((-1 : ℝ) : ℂ) * Complex.I * (r : ℂ) = ((-r : ℝ) : ℂ) * -Complex.I by push_cast; ring,
      Complex.arg_real_mul _ (neg_pos.2 h), Complex.arg_real_mul _ (neg_pos.2 h), Complex.arg_I,
      Complex.arg_neg_I]
    ring
  · rw [if_neg (by linarith [hr]),
      show -((1 : ℝ) : ℂ) * Complex.I * (r : ℂ) = (r : ℂ) * -Complex.I by push_cast; ring,
      show -((-1 : ℝ) : ℂ) * Complex.I * (r : ℂ) = (r : ℂ) * Complex.I by push_cast; ring,
      Complex.arg_real_mul _ h, Complex.arg_real_mul _ h, Complex.arg_I, Complex.arg_neg_I]
    ring

private lemma sum_telescope (n : ℕ → ℤ) {j m : ℕ} (h : j ≤ m) :
    ∑ i ∈ Finset.range m, (if j ≤ i then n i - n (i + 1) else 0) = n j - n m := by
  induction m, h using Nat.le_induction with
  | base => rw [Finset.sum_eq_zero fun i hi => if_neg (not_le.2 (Finset.mem_range.1 hi)), sub_self]
  | succ m hm ih => rw [Finset.sum_range_succ, ih, if_pos hm]; ring

/-- The index of the segment of the axis that holds a point. -/
private lemma exists_segment (a : ℝ) :
    ∃ j ≤ g, ∀ i : Fin g, a < 3 * ((i : ℝ) + 1) ↔ j ≤ (i : ℕ) ∧ a ≠ 3 * ((i : ℝ) + 1) := by
  classical
  have hex : ∃ j : ℕ, g ≤ j ∨ a < 3 * ((j : ℝ) + 1) := ⟨g, Or.inl le_rfl⟩
  refine ⟨Nat.find hex, Nat.find_min' hex (Or.inl le_rfl), fun i => ⟨fun h => ?_,
    fun ⟨h, hne⟩ => ?_⟩⟩
  · exact ⟨Nat.find_min' hex (Or.inr h), h.ne⟩
  · refine lt_of_le_of_ne ?_ hne
    rcases Nat.find_spec hex with h' | h'
    · exact absurd i.2 (not_lt.2 (h'.trans h))
    · have : ((Nat.find hex : ℕ) : ℝ) ≤ ((i : ℕ) : ℝ) := by exact_mod_cast h
      linarith

/-- **Maps to the circle.** Every map of the standard handlebody to the circle is, up to a map
with an angle, a product of powers of the angles round the holes. -/
theorem exists_angle_mul_prod_holeAngle (Θ : C(standardHandlebodyUnion [g], Circle)) :
    ∃ (k : Hole [g] → ℤ) (ψ : standardHandlebodyUnion [g] → ℝ), Continuous ψ ∧
      ∀ x, Θ x = Circle.exp (ψ x) * ∏ q, holeAngle q x ^ k q := by
  classical
  obtain ⟨ψp, hψp⟩ := exists_angle_half Θ (Or.inl rfl : (1 : ℝ) = 1 ∨ _)
  obtain ⟨ψm, hψm⟩ := exists_angle_half Θ (Or.inr rfl : (-1 : ℝ) = 1 ∨ _)
  let Ψp : standardHandlebodyUnion [g] → ℝ := fun x =>
    if h : x ∈ half g 1 then ψp ⟨x, h⟩ else 0
  let Ψm : standardHandlebodyUnion [g] → ℝ := fun x =>
    if h : x ∈ half g (-1) then ψm ⟨x, h⟩ else 0
  have hΨp : ContinuousOn Ψp (half g 1) := continuousOn_iff_continuous_domRestrict.2 (by
    convert ψp.continuous using 1
    funext x
    exact dif_pos x.2)
  have hΨm : ContinuousOn Ψm (half g (-1)) := continuousOn_iff_continuous_domRestrict.2 (by
    convert ψm.continuous using 1
    funext x
    exact dif_pos x.2)
  have heΨp : ∀ x ∈ half g 1, Circle.exp (Ψp x) = Θ x := fun x hx => by
    simp only [Ψp, dif_pos hx]; exact hψp _
  have heΨm : ∀ x ∈ half g (-1), Circle.exp (Ψm x) = Θ x := fun x hx => by
    simp only [Ψm, dif_pos hx]; exact hψm _
  have haxis : ∀ x : standardHandlebodyUnion [g], (x : EuclideanSpace ℝ (Fin 3)) 1 = 0 →
      x ∈ half g 1 ∧ x ∈ half g (-1) := fun x h => by simp [half, h]
  -- the marked points of the segments
  have hmark : ∀ j ≤ g, ((3 * (j : ℝ) + 3 / 2, 0) : ℝ × ℝ) ∈ planarRegion g := fun j hj => by
    rw [mem_planarRegion]
    have hj' : (j : ℝ) ≤ g := by exact_mod_cast hj
    have hj0 : (0 : ℝ) ≤ j := j.cast_nonneg
    refine ⟨by simp only; nlinarith, fun i => ?_⟩
    simp only
    rcases le_or_gt j i with h | h
    · have : (j : ℝ) ≤ i := by exact_mod_cast h
      nlinarith
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      nlinarith
  let d : standardHandlebodyUnion [g] → ℝ := fun x => Ψp x - Ψm x
  have hint : ∀ j : ℕ, ∃ m : ℤ, ∀ hj : j ≤ g,
      d ⟨_, mem_point (hmark j hj) (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Ioo 0 1)⟩ =
        m * (2 * Real.pi) := fun j => by
    by_cases hj : j ≤ g
    · obtain ⟨h1, h2⟩ := haxis ⟨_, mem_point (hmark j hj)
        (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Ioo 0 1)⟩ (by simp)
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((heΨp _ h1).trans (heΨm _ h2).symm)
      exact ⟨m, fun _ => by simp only [d]; rw [hm]; ring⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose n hn using hint
  let k : Hole [g] → ℤ := fun q => n q.2 - n (q.2 + 1)
  let f : ℝ → standardHandlebodyUnion [g] → ℝ := fun sg x => ∑ q, (k q : ℝ) * halfAngle sg q x
  have hf : ∀ sg : ℝ, sg ≠ 0 → ContinuousOn (f sg) (half g sg) := fun sg hsg =>
    continuousOn_finsetSum _ fun q _ => continuousOn_const.mul (continuousOn_halfAngle hsg q)
  have key : ∀ x : standardHandlebodyUnion [g], (x : EuclideanSpace ℝ (Fin 3)) 1 = 0 →
      Ψp x - f 1 x = Ψm x - f (-1) x + (n g : ℝ) * (2 * Real.pi) := by
    intro x hx
    obtain ⟨hR, hx2⟩ := mem_union_singleton.1 x.2
    rw [mem_planarRegion, hx] at hR
    obtain ⟨j, hj, hji⟩ := exists_segment (g := g) ((x : EuclideanSpace ℝ (Fin 3)) 0)
    have hne : ∀ i : Fin g, (x : EuclideanSpace ℝ (Fin 3)) 0 ≠ 3 * ((i : ℝ) + 1) := fun i h => by
      have := hR.2 i
      simp [h] at this
      linarith
    have hseg : ∀ i : Fin g, if j ≤ (i : ℕ) then
        (x : EuclideanSpace ℝ (Fin 3)) 0 < 3 * ((i : ℝ) + 1) - 1 else
        3 * ((i : ℝ) + 1) + 1 < (x : EuclideanSpace ℝ (Fin 3)) 0 := fun i => by
      have h2 : 1 < ((x : EuclideanSpace ℝ (Fin 3)) 0 - 3 * ((i : ℝ) + 1)) ^ 2 := by
        simpa using hR.2 i
      split_ifs with h
      · have := (hji i).2 ⟨h, hne i⟩
        nlinarith
      · have : ¬ _ < _ := fun hlt => h ((hji i).1 hlt).1
        nlinarith [not_lt.1 this]
    have hpath : ∀ t : I, (((1 - (t : ℝ)) * (x : EuclideanSpace ℝ (Fin 3)) 0 +
        t * (3 * (j : ℝ) + 3 / 2), (0 : ℝ)) : ℝ × ℝ) ∈ planarRegion g := fun t => by
      have hm := mem_planarRegion.1 (hmark j hj)
      simp only at hm
      rw [mem_planarRegion]
      simp only
      refine ⟨?_, fun i => ?_⟩
      · have hX := hR.1
        simp only at hX
        have : ((1 - (t : ℝ)) * (x : EuclideanSpace ℝ (Fin 3)) 0 + t * (3 * (j : ℝ) + 3 / 2)) ^ 2 ≤
            (1 - (t : ℝ)) * (x : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 +
              t * (3 * (j : ℝ) + 3 / 2) ^ 2 := by
          nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 t.2.2) t.2.1)
            (sq_nonneg ((x : EuclideanSpace ℝ (Fin 3)) 0 - (3 * (j : ℝ) + 3 / 2)))]
        rcases t.2.1.lt_or_eq with ht | ht
        · nlinarith [mul_lt_mul_of_pos_left hm.1 ht, t.2.2,
            mul_le_mul_of_nonneg_left hX.le (sub_nonneg.2 t.2.2)]
        · rw [← ht] at this ⊢
          nlinarith
      · have h := hseg i
        split_ifs at h with h'
        · have : (j : ℝ) ≤ i := by exact_mod_cast h'
          have hle : (1 - (t : ℝ)) * (x : EuclideanSpace ℝ (Fin 3)) 0 +
              t * (3 * (j : ℝ) + 3 / 2) < 3 * ((i : ℝ) + 1) - 1 :=
            mem_Iio.1 ((convex_Iio (3 * ((i : ℝ) + 1) - 1)) (mem_Iio.2 h)
              (mem_Iio.2 (by linarith : 3 * (j : ℝ) + 3 / 2 < 3 * ((i : ℝ) + 1) - 1))
              (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel _ _))
          nlinarith
        · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast not_le.1 h'
          have hle : 3 * ((i : ℝ) + 1) + 1 < (1 - (t : ℝ)) * (x : EuclideanSpace ℝ (Fin 3)) 0 +
              t * (3 * (j : ℝ) + 3 / 2) :=
            mem_Ioi.1 ((convex_Ioi (3 * ((i : ℝ) + 1) + 1)) (mem_Ioi.2 h)
              (mem_Ioi.2 (by linarith : 3 * ((i : ℝ) + 1) + 1 < 3 * (j : ℝ) + 3 / 2))
              (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel _ _))
          nlinarith
    have hz : ∀ t : I, (1 - (t : ℝ)) * (x : EuclideanSpace ℝ (Fin 3)) 2 + t * (1 / 2) ∈
        Ioo (0 : ℝ) 1 := fun t =>
      (convex_Ioo (0 : ℝ) 1) hx2 (by norm_num) (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel _ _)
    let β : I → standardHandlebodyUnion [g] := fun t => ⟨_, mem_point (hpath t) (hz t)⟩
    have hβc : Continuous β := (continuous_point (by fun_prop) continuous_const
      (by fun_prop)).subtype_mk _
    have hβ0 : ∀ t, (β t : EuclideanSpace ℝ (Fin 3)) 1 = 0 := fun t => by simp [β]
    have hdc : Continuous fun t => d (β t) :=
      (hΨp.comp_continuous hβc fun t => (haxis _ (hβ0 t)).1).sub
        (hΨm.comp_continuous hβc fun t => (haxis _ (hβ0 t)).2)
    have hconst := congrFun (Circle.isCoveringMap_exp.eq_of_comp_eq hdc
      (continuous_const (y := d (β 0))) (funext fun t => by
        simp only [comp_apply, d, Circle.exp_sub, heΨp _ (haxis _ (hβ0 t)).1,
          heΨm _ (haxis _ (hβ0 t)).2, heΨp _ (haxis _ (hβ0 0)).1,
          heΨm _ (haxis _ (hβ0 0)).2, div_self']) 0 rfl) 1
    have hb0 : β 0 = x := Subtype.ext (PiLp.ext fun l => by fin_cases l <;> simp [β, hx])
    have hb1 : β 1 = ⟨_, mem_point (hmark j hj)
        (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Ioo 0 1)⟩ :=
      Subtype.ext (PiLp.ext fun l => by fin_cases l <;> simp [β])
    have hd : d x = (n j : ℝ) * (2 * Real.pi) := by
      rw [← hb0, ← hconst, hb1, hn j hj]
    have hfd : f 1 x - f (-1) x = ((n j - n g : ℤ) : ℝ) * (2 * Real.pi) := by
      simp only [f]
      rw [← Finset.sum_sub_distrib, Fintype.sum_sigma]
      erw [Fin.sum_univ_one]
      simp only [← mul_sub, halfAngle_sub _ hx, mul_ite, mul_zero]
      rw [← sum_telescope n hj]
      simp only [Int.cast_sum, apply_ite (Int.cast : ℤ → ℝ), Int.cast_zero, Finset.sum_mul, ite_mul,
        zero_mul]
      rw [← Fin.sum_univ_eq_sum_range
        (fun i => if j ≤ i then ((n i - n (i + 1) : ℤ) : ℝ) * (2 * Real.pi) else 0) g]
      refine Finset.sum_congr rfl fun i _ => ?_
      show (if _ < 3 * ((i : ℝ) + 1) then _ else _) = _
      by_cases h : j ≤ (i : ℕ)
      · rw [if_pos ((hji i).2 ⟨h, hne i⟩), if_pos h]
      · rw [if_neg fun hlt => h ((hji i).1 hlt).1, if_neg h]
    simp only [d] at hd
    push_cast at hfd
    linarith
  let ψ : standardHandlebodyUnion [g] → ℝ := fun x => if x ∈ half g 1 then Ψp x - f 1 x
    else Ψm x - f (-1) x + (n g : ℝ) * (2 * Real.pi)
  have hcover : half g 1 ∪ half g (-1) = univ := eq_univ_of_forall fun x => by
    rcases le_total 0 ((x : EuclideanSpace ℝ (Fin 3)) 1) with h | h
    · exact Or.inl (by simpa [half] using h)
    · exact Or.inr (by simpa [half] using h)
  have hm : EqOn ψ (fun x => Ψm x - f (-1) x + (n g : ℝ) * (2 * Real.pi)) (half g (-1)) :=
    fun x hx => by
      by_cases h : x ∈ half g 1
      · simp only [ψ, if_pos h]
        exact key x (le_antisymm (by simpa [half] using hx) (by simpa [half] using h))
      · simp only [ψ, if_neg h]
  refine ⟨k, ψ, ?_, fun x => ?_⟩
  · rw [← continuousOn_univ, ← hcover]
    exact ((hΨp.sub (hf 1 one_ne_zero)).congr fun x hx => if_pos hx).union_of_isClosed
      (((hΨm.sub (hf (-1) (by norm_num))).add continuousOn_const).congr hm)
      (isClosed_half 1) (isClosed_half (-1))
  · have hexp : ∀ sg : ℝ, (sg = 1 ∨ sg = -1) →
        Circle.exp (f sg x) = ∏ q, holeAngle q x ^ k q := fun sg hsg => by
      rw [show f sg x = ∑ q, (k q : ℝ) * halfAngle sg q x from rfl]
      rw [show Circle.exp (∑ q, (k q : ℝ) * halfAngle sg q x) =
        ∏ q, Circle.exp ((k q : ℝ) * halfAngle sg q x) from
          map_sum Circle.expHom _ Finset.univ]
      refine Finset.prod_congr rfl fun q _ => ?_
      rw [← exp_halfAngle hsg q x, ← zsmul_eq_mul]
      exact map_zsmul Circle.expHom _ _
    by_cases h : x ∈ half g 1
    · rw [show ψ x = Ψp x - f 1 x from if_pos h, Circle.exp_sub, hexp 1 (Or.inl rfl),
        div_mul_cancel, heΨp x h]
    · have h' : x ∈ half g (-1) := (hcover.ge (mem_univ x)).resolve_left h
      rw [show ψ x = _ from if_neg h, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one,
        Circle.exp_sub, hexp (-1) (Or.inr rfl), div_mul_cancel, heΨm x h']

/-- A link that winds evenly round every hole winds evenly under every map to the circle. -/
theorem windingSign_eq_one_of_holeAngle (L : FramedLink (𝓡 3) (standardHandlebodyUnion [g]))
    (hL : ∀ q : Hole [g], L.windingSign (holeAngle q) = 1)
    (Θ : C(standardHandlebodyUnion [g], Circle)) : L.windingSign Θ = 1 := by
  obtain ⟨k, ψ, hψ, hΘ⟩ := exists_angle_mul_prod_holeAngle Θ
  have hper : ∀ i, Function.Periodic (L.curve i) 1 := fun i t =>
    congrArg Bundle.TotalSpace.proj (L.isFramedLinkBand.periodic i t)
  have hcur : ∀ i, Continuous (L.curve i) := fun i =>
    (L.isFramedLinkBand.contMDiff_proj i).continuous
  have hone : ∀ i, loopSign (fun t => Θ (L.curve i t)) =
      ∏ q, loopSign (fun t => holeAngle q (L.curve i t)) ^ k q := fun i => by
    choose θ m hθ hl hk using fun q => exists_angle
      ((continuous_holeAngle q).comp (hcur i))
      (fun t => congrArg (holeAngle q) (hper i t) : Function.Periodic (holeAngle q ∘ L.curve i) 1)
    have hlog := hasLogShift_of_angle (g := fun t => Θ (L.curve i t))
      (θ := fun t => ψ (L.curve i t) + ∑ q, (k q : ℝ) * θ q t) (k := ∑ q, k q * m q)
      ((hψ.comp (hcur i)).add (continuous_finsetSum _ fun q _ => continuous_const.mul (hθ q)))
      (fun t => by
        rw [hΘ, Circle.exp_add]
        congr 1
        rw [show Circle.exp (∑ q, (k q : ℝ) * θ q t) = ∏ q, Circle.exp ((k q : ℝ) * θ q t) from
          map_sum Circle.expHom _ Finset.univ]
        refine Finset.prod_congr rfl fun q _ => ?_
        rw [← zsmul_eq_mul]
        exact (map_zsmul Circle.expHom _ _).trans (congrArg (· ^ k q) (hl q t)))
      (fun t => by
        simp only [hper i t, hk]
        push_cast
        rw [Finset.sum_mul, add_assoc, ← Finset.sum_add_distrib]
        exact congrArg _ (Finset.sum_congr rfl fun q _ => by ring))
    rw [loopSign_eq_negOnePow hlog,
      show (∑ q, k q * m q).negOnePow = ∏ q, (k q * m q).negOnePow from ?_]
    · refine Finset.prod_congr rfl fun q _ => ?_
      rw [show loopSign (fun t => holeAngle q (L.curve i t)) = (m q).negOnePow from
        loopSign_eq_negOnePow (hasLogShift_of_angle (hθ q) (hl q) (hk q))]
      simp only [Int.negOnePow_def, ← zpow_mul, mul_comm (k q)]
    · simp only [Int.negOnePow_def]
      exact Finset.induction_on (Finset.univ : Finset (Hole [g])) (by simp)
        fun q s hq ih => by rw [Finset.sum_insert hq, Finset.prod_insert hq, zpow_add, ih]
  show ∏ i, loopSign (fun t => Θ (L.curve i t)) = 1
  simp only [hone]
  rw [Finset.prod_comm]
  refine Finset.prod_eq_one fun q _ => ?_
  rw [Finset.prod_zpow]
  show (L.windingSign (holeAngle q)) ^ k q = 1
  rw [hL q, one_zpow]

end Canon.BHMVPlanar

end
