import Canon.Topology.Knot.FiniteType.Order
import Canon.Topology.Knot.FiniteType.ChordDiagram.Dashed
import Canon.Lemmas.Topology.FramedKnotLinking
import Canon.Lemmas.Topology.SelfLinkingOrder.Main
import Canon.Lemmas.Topology.SelfLinkingOrder.Unique
import Canon.Lemmas.Manifold.CircleCompExp

noncomputable section

open Set Function
open scoped ContDiff InnerProductSpace

namespace OrderSanity

/-- `K` with its framing multiplied by `e^u`. -/
def FramedKnot.scaleFrame (K : FramedKnot) (u : ℝ) : FramedKnot where
  toParametrizedKnot := K.toParametrizedKnot
  frame := Real.exp u • K.frame
  frame_contDiff := K.frame_contDiff.const_smul (Real.exp u)
  frame_normal t := by
    simp only [Pi.smul_apply, real_inner_smul_left, K.frame_normal t, mul_zero]
  frame_ne_zero z := smul_ne_zero (Real.exp_pos u).ne' (K.frame_ne_zero z)

/-- The zero vector field is not the framing of any framed knot. -/
theorem frame_ne_zero_fun (K : FramedKnot) : K.frame ≠ 0 :=
  fun h => K.frame_ne_zero 1 (congrFun h 1)

/-- A framed knot is a singular framed knot with the same curve and the same (normal) field. -/
theorem exists_singularFramedKnot (K : FramedKnot) :
    ∃ S : SingularFramedKnot, S.toFun = K.toFun ∧ S.frame.toFun = K.frame :=
  ⟨{ toFun := K.toFun
     contDiff' := K.contDiff'
     deriv_ne_zero' := K.deriv_ne_zero'
     isDoublePoint' := fun _ _ hzw h => absurd (K.injective' h) hzw
     frame := ⟨K.frame, K.frame_contDiff, K.frame_normal,
       by simp only [K.frame_ne_zero, Set.ofPred_false, Set.finite_empty],
       fun _ h => absurd h (K.frame_ne_zero _)⟩
     disjoint' := by
       simp only [K.frame_ne_zero, Set.ofPred_false, Set.image_empty, Set.empty_disjoint]
     finite_doublePoints' := Set.finite_empty.subset fun p hp => by
       obtain ⟨a, b, hab, hpre, -⟩ := hp
       have ha : a ∈ K.toFun ⁻¹' {p} := hpre ▸ Set.mem_insert a {b}
       have hb : b ∈ K.toFun ⁻¹' {p} := hpre ▸ Set.mem_insert_of_mem a (Set.mem_singleton b)
       exact hab (K.injective' (ha.trans hb.symm)) },
    rfl, rfl⟩

/-- Rescaling the framing by `e^s` is an isotopy of framed knots. -/
theorem isotopic_scaleFrame (K : FramedKnot) (s : ℝ) : K.Isotopic (FramedKnot.scaleFrame K s) := by
  have h0 : FramedKnot.scaleFrame K 0 = K := by
    cases K
    simp only [FramedKnot.scaleFrame, Real.exp_zero, one_smul]
  exact ⟨uIcc 0 s, FramedKnot.scaleFrame K,
    ⟨ordConnected_uIcc, (K.contDiff'.comp contDiff_snd).contDiffOn⟩,
    ⟨ordConnected_uIcc, ((Real.contDiff_exp.comp contDiff_fst).smul
      (K.frame_contDiff.comp contDiff_snd)).contDiffOn⟩,
    0, left_mem_uIcc, s, right_mem_uIcc, h0, rfl⟩

/-- Framed knots whose framings differ by a positive factor have the same framed knot type. -/
theorem mk_scaleFrame (K : FramedKnot) (s : ℝ) :
    (Quot.mk _ K : FramedKnotType) = Quot.mk _ (FramedKnot.scaleFrame K s) :=
  Quot.sound (isotopic_scaleFrame K s)

/-- Forgetting the framing of the class of `K` gives the knot type of its underlying knot. -/
theorem forget_mk (K : FramedKnot) :
    FramedKnotType.forget (Quot.mk _ K) = KnotType.mk K.toParametrizedKnot := rfl

/-- Rescaling the framing does not change the underlying knot type. -/
theorem forget_mk_scaleFrame (K : FramedKnot) (s : ℝ) :
    FramedKnotType.forget (Quot.mk _ (FramedKnot.scaleFrame K s)) =
      FramedKnotType.forget (Quot.mk _ K) := rfl

section Resolution
variable {K : SingularFramedKnot} {N : Set (EuclideanSpace ℝ (Fin 3))} {W : Set Circle}
  {L : FramedKnot}

/-- At a framing zero resolved negatively, `det(K', σ_K', σ_L) > 0`. -/
theorem det_pos_of_mem_neg (h : K.IsResolution N W L) (t : ℝ)
    (ht : K.frame.toFun (Circle.exp t) = 0) (hW : Circle.exp t ∈ W) :
    0 < Matrix.det (Matrix.of
      ![WithLp.ofLp (deriv (fun t => K.toFun (Circle.exp t)) t),
        WithLp.ofLp (deriv (fun t => K.frame.toFun (Circle.exp t)) t),
        WithLp.ofLp (L.frame (Circle.exp t))]) := by
  have := h.2.2 t ht
  rw [if_pos hW] at this
  exact sign_eq_one_iff.1 this

/-- At a framing zero resolved positively, `det(K', σ_K', σ_L) < 0`. -/
theorem det_neg_of_not_mem_neg (h : K.IsResolution N W L) (t : ℝ)
    (ht : K.frame.toFun (Circle.exp t) = 0) (hW : Circle.exp t ∉ W) :
    Matrix.det (Matrix.of
      ![WithLp.ofLp (deriv (fun t => K.toFun (Circle.exp t)) t),
        WithLp.ofLp (deriv (fun t => K.frame.toFun (Circle.exp t)) t),
        WithLp.ofLp (L.frame (Circle.exp t))]) < 0 := by
  have := h.2.2 t ht
  rw [if_neg hW] at this
  exact sign_eq_neg_one_iff.1 this

/-- At a double point resolved negatively, `det(K'(a), K'(b), L a - L b) < 0`. -/
theorem det_neg_of_doublePoint_mem (h : K.IsResolution N W L) (a b : ℝ)
    (hab : Circle.exp a ≠ Circle.exp b) (hK : K.toFun (Circle.exp a) = K.toFun (Circle.exp b))
    (hN : K.toFun (Circle.exp a) ∈ N) :
    Matrix.det (Matrix.of
      ![WithLp.ofLp (deriv (fun t => K.toFun (Circle.exp t)) a),
        WithLp.ofLp (deriv (fun t => K.toFun (Circle.exp t)) b),
        WithLp.ofLp (L.toFun (Circle.exp a) - L.toFun (Circle.exp b))]) < 0 := by
  have := h.2.1 a b hab hK
  rw [if_pos hN] at this
  exact sign_eq_neg_one_iff.1 this

end Resolution

section Extension
variable {K : SingularFramedKnot} (ρ : K.Resolutions) {R : Type*} [CommRing R]
  (v : FramedKnotType → R)

/-- Every member of a resolution family is joined to `K` by embeddings `K + s (L - K)`. -/
theorem resolution_injective (N : Finset (EuclideanSpace ℝ (Fin 3))) (hN : N ⊆ ρ.doubles)
    (W : Finset Circle) (hW : W ⊆ ρ.zeros) (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) 1) :
    Injective fun z => K.toFun z + s • ((ρ.resolution N W).toFun z - K.toFun z) :=
  ((ρ.isResolution N hN W hW).1 s hs).1

/-- The zeros listed by a resolution family are exactly the zeros of the framing. -/
theorem mem_zeros_iff (z : Circle) : z ∈ ρ.zeros ↔ K.frame.toFun z = 0 := by
  rw [← Finset.mem_coe, ρ.coe_zeros, Set.mem_ofPred_eq]

/-- With no singularities the extension is the value on the (only) resolution. -/
theorem extension_of_empty (hd : ρ.doubles = ∅) (hz : ρ.zeros = ∅) :
    ρ.extension v = v (Quot.mk _ (ρ.resolution ∅ ∅)) := by
  simp only [SingularFramedKnot.Resolutions.extension, hd, hz, Finset.powerset_empty,
    Finset.sum_singleton, Finset.card_empty, add_zero, pow_zero, one_mul]

/-- One framing zero `z`: the extension is `v(K₊) - v(K₋)`. -/
theorem extension_of_zero (hd : ρ.doubles = ∅) (z : Circle) (hz : ρ.zeros = {z}) :
    ρ.extension v = v (Quot.mk _ (ρ.resolution ∅ ∅)) - v (Quot.mk _ (ρ.resolution ∅ {z})) := by
  classical
  rw [SingularFramedKnot.Resolutions.extension, hd, hz, Finset.powerset_empty,
    Finset.sum_singleton, show ({z} : Finset Circle) = insert z ∅ from rfl,
    Finset.sum_powerset_insert (Finset.notMem_empty z)]
  simp only [Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, Finset.insert_empty,
    Finset.card_singleton]
  ring

/-- One double point `p`: the extension is `v(K₊) - v(K₋)`. -/
theorem extension_of_doublePoint (p : EuclideanSpace ℝ (Fin 3)) (hd : ρ.doubles = {p})
    (hz : ρ.zeros = ∅) :
    ρ.extension v = v (Quot.mk _ (ρ.resolution ∅ ∅)) - v (Quot.mk _ (ρ.resolution {p} ∅)) := by
  classical
  rw [SingularFramedKnot.Resolutions.extension, hz, hd,
    show ({p} : Finset (EuclideanSpace ℝ (Fin 3))) = insert p ∅ from rfl,
    Finset.sum_powerset_insert (Finset.notMem_empty p)]
  simp only [Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, Finset.insert_empty,
    Finset.card_singleton]
  ring

/-- Constant invariants are of order `0`. -/
theorem isVassilievOfOrder_const (c : R) :
    FramedKnotType.IsVassilievOfOrder (fun _ => c : FramedKnotType → R) 0 := by
  intro K ρ h
  have key : ρ.extension (fun _ => c : FramedKnotType → R) =
      (((∑ N ∈ ρ.doubles.powerset, (-1 : ℤ) ^ N.card) *
        ∑ W ∈ ρ.zeros.powerset, (-1 : ℤ) ^ W.card : ℤ) : R) * c := by
    simp only [SingularFramedKnot.Resolutions.extension, Int.cast_mul, Int.cast_sum,
      Int.cast_pow, Int.cast_neg, Int.cast_one, Finset.sum_mul]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [key]
  rcases (by omega : 0 < ρ.doubles.card ∨ 0 < ρ.zeros.card) with hd | hz
  · rw [Finset.sum_powerset_neg_one_pow_card_of_nonempty (Finset.card_pos.1 hd)]
    simp only [zero_mul, Int.cast_zero]
  · rw [Finset.sum_powerset_neg_one_pow_card_of_nonempty (Finset.card_pos.1 hz)]
    simp only [mul_zero, Int.cast_zero, zero_mul]

/-- Order `≤ n` implies order `≤ n + 1`. -/
theorem isVassilievOfOrder_succ {n : ℕ} (h : FramedKnotType.IsVassilievOfOrder v n) :
    FramedKnotType.IsVassilievOfOrder v (n + 1) :=
  fun K ρ hc => h K ρ (by omega)

/-- Framing zeros count as singularities: order `≤ n` kills `n + 1` zeros without double points. -/
theorem extension_eq_zero_of_zeros {n : ℕ} (h : FramedKnotType.IsVassilievOfOrder v n)
    (hd : ρ.doubles = ∅) (hz : n < ρ.zeros.card) : ρ.extension v = 0 :=
  h K ρ (by rw [hd, Finset.card_empty, zero_add]; exact hz)

end Extension

variable {R : Type*} [CommRing R]

/-- Membership in `Vₙ^fr` is being of order `≤ n`. -/
theorem mem_vassilievFiltration (v : FramedKnotType → R) (n : ℕ) :
    v ∈ FramedKnotType.vassilievFiltration R n ↔ FramedKnotType.IsVassilievOfOrder v n := Iff.rfl

/-- `Vₙ^fr ⊆ Vₙ₊₁^fr`. -/
theorem vassilievFiltration_le_succ (n : ℕ) :
    FramedKnotType.vassilievFiltration R n ≤ FramedKnotType.vassilievFiltration R (n + 1) :=
  fun v hv => isVassilievOfOrder_succ v hv

/-- `i(f)` takes the value of `f` on the underlying knot. -/
theorem ofUnframed_mk (f : KnotType → R) (K : FramedKnot) :
    FramedKnotType.ofUnframed R f (Quot.mk _ K) = f (KnotType.mk K.toParametrizedKnot) := rfl

/-- `i` sends constants to constants, which lie in `V₀^fr`. -/
theorem ofUnframed_const_mem (c : R) :
    FramedKnotType.ofUnframed R (fun _ => c) ∈ FramedKnotType.vassilievFiltration R 0 :=
  isVassilievOfOrder_const c

/-- Let `f : KnotType → R` and let `ρ` be a resolution datum of a singular framed knot with no
double points and a single zero `z`. If the resolutions at `∅` and at `{z}` have the same
underlying parametrized knot, then the extension along `ρ` of the framed invariant
`FramedKnotType.ofUnframed R f` vanishes. -/
theorem extension_ofUnframed_of_zero (f : KnotType → R) {K : SingularFramedKnot}
    (ρ : K.Resolutions) (hd : ρ.doubles = ∅) (z : Circle) (hz : ρ.zeros = {z})
    (hK : (ρ.resolution ∅ ∅).toParametrizedKnot = (ρ.resolution ∅ {z}).toParametrizedKnot) :
    ρ.extension (FramedKnotType.ofUnframed R f) = 0 := by
  rw [extension_of_zero ρ _ hd z hz, ofUnframed_mk, ofUnframed_mk, hK, sub_self]

namespace PrepWitness

open Real
open scoped Manifold

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem hasDerivAt_vec {f g h : ℝ → ℝ} {f' g' h' t : ℝ} (hf : HasDerivAt f f' t)
    (hg : HasDerivAt g g' t) (hh : HasDerivAt h h' t) :
    HasDerivAt (fun t => !₂[f t, g t, h t]) !₂[f', g', h'] t := by
  have hd : HasDerivAt (fun t => ![f t, g t, h t]) ![f', g', h'] t :=
    hasDerivAt_pi.2 fun i => by fin_cases i; exacts [hf, hg, hh]
  exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt.comp_hasDerivAt t hd

theorem re_exp (t : ℝ) : (Circle.exp t : ℂ).re = cos t := by
  simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

theorem im_exp (t : ℝ) : (Circle.exp t : ℂ).im = sin t := by
  simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

theorem standardCircle_exp (t : ℝ) :
    ParametrizedKnot.standardCircle.toFun (Circle.exp t) = !₂[cos t, sin t, 0] := by
  simp only [ParametrizedKnot.standardCircle, re_exp, im_exp]

theorem standardCircle_hasDerivAt (t : ℝ) :
    HasDerivAt (fun t => ParametrizedKnot.standardCircle.toFun (Circle.exp t))
      !₂[-sin t, cos t, 0] t := by
  simp only [standardCircle_exp]
  exact hasDerivAt_vec (hasDerivAt_cos t) (hasDerivAt_sin t) (hasDerivAt_const t 0)

/-- The field with coordinates `(c + x, y)` in the normal frame (radial, vertical) at `x + iy`. -/
def frameField (c : ℝ) (z : Circle) : ℝ³ :=
  !₂[(c + (z : ℂ).re) * (z : ℂ).re, (c + (z : ℂ).re) * (z : ℂ).im, (z : ℂ).im]

theorem frameField_exp (c t : ℝ) :
    frameField c (Circle.exp t) = !₂[(c + cos t) * cos t, (c + cos t) * sin t, sin t] := by
  simp only [frameField, re_exp, im_exp]

theorem frameField_hasDerivAt (c t : ℝ) :
    HasDerivAt (fun t => frameField c (Circle.exp t))
      !₂[-sin t * cos t + (c + cos t) * -sin t, -sin t * sin t + (c + cos t) * cos t, cos t] t := by
  simp only [frameField_exp]
  have hc : HasDerivAt (fun t => c + cos t) (-sin t) t := by
    simpa using (hasDerivAt_cos t).const_add c
  exact hasDerivAt_vec (hc.mul (hasDerivAt_cos t)) (hc.mul (hasDerivAt_sin t)) (hasDerivAt_sin t)

theorem frameField_contDiff (c : ℝ) : ContDiff ℝ ∞ fun t => frameField c (Circle.exp t) := by
  simp only [frameField_exp]
  exact contDiff_euclidean.2 fun i => by
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> fun_prop

theorem frameField_normal (c t : ℝ) :
    ⟪frameField c (Circle.exp t),
      deriv (fun t => ParametrizedKnot.standardCircle.toFun (Circle.exp t)) t⟫_ℝ = 0 := by
  rw [(standardCircle_hasDerivAt t).deriv, frameField_exp]
  simp only [PiLp.inner_apply, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, RCLike.inner_apply, conj_trivial]
  ring

theorem frameField_eq_zero_iff (c : ℝ) (z : Circle) :
    frameField c z = 0 ↔ (z : ℂ).im = 0 ∧ (c + (z : ℂ).re) * (z : ℂ).re = 0 := by
  constructor
  · intro h
    exact ⟨by simpa [frameField] using congrArg (· 2) h,
      by simpa [frameField] using congrArg (· 0) h⟩
  · rintro ⟨h1, h2⟩
    ext i; fin_cases i <;> simp [frameField, h1, h2]

/-- A point of the circle with `y = 0` has `x = ±1`. -/
theorem re_eq_one_or_of_im_eq_zero {z : Circle} (h : (z : ℂ).im = 0) :
    (z : ℂ).re = 1 ∨ (z : ℂ).re = -1 := by
  have hn := Circle.normSq_coe z
  rw [Complex.normSq_apply, h, mul_zero, add_zero] at hn
  have : ((z : ℂ).re - 1) * ((z : ℂ).re + 1) = 0 := by linear_combination hn
  rcases mul_eq_zero.1 this with h1 | h1
  · left; linarith
  · right; linarith

theorem frameField_ne_zero {c : ℝ} (h1 : c ≠ 1) (h2 : c ≠ -1) (z : Circle) :
    frameField c z ≠ 0 := by
  intro h
  obtain ⟨him, hre⟩ := (frameField_eq_zero_iff c z).1 h
  rcases re_eq_one_or_of_im_eq_zero him with h' | h' <;> rw [h'] at hre
  · exact h2 (by linarith)
  · exact h1 (by linarith)

theorem frameField_one_eq_zero_iff (z : Circle) : frameField 1 z = 0 ↔ z = Circle.exp π := by
  rw [frameField_eq_zero_iff]
  constructor
  · rintro ⟨him, hre⟩
    rcases re_eq_one_or_of_im_eq_zero him with h' | h'
    · rw [h'] at hre; norm_num at hre
    · apply Circle.ext; apply Complex.ext
      · rw [h', re_exp, cos_pi]
      · rw [him, im_exp, sin_pi]
  · rintro rfl
    rw [re_exp, im_exp, cos_pi, sin_pi]
    norm_num

theorem cos_sin_of_frameField_one {t : ℝ} (h : frameField 1 (Circle.exp t) = 0) :
    cos t = -1 ∧ sin t = 0 := by
  have h' := (frameField_one_eq_zero_iff _).1 h
  refine ⟨?_, ?_⟩
  · rw [← re_exp, h', re_exp, cos_pi]
  · rw [← im_exp, h', im_exp, sin_pi]

theorem not_isDoublePoint_standardCircle (p : ℝ³) :
    ¬ Manifold.IsDoublePoint (𝓡 1) ParametrizedKnot.standardCircle.toFun p := by
  rintro ⟨a, b, hab, hpre, -⟩
  have ha : a ∈ _ ⁻¹' {p} := hpre ▸ Set.mem_insert a {b}
  have hb : b ∈ _ ⁻¹' {p} := hpre ▸ Set.mem_insert_of_mem a (Set.mem_singleton b)
  exact hab (ParametrizedKnot.standardCircle.injective' (ha.trans hb.symm))

/-- The sign `δ` of the resolution at the framing zero: `-1` (negative) iff `-1 ∈ W`. -/
def resolutionSign (W : Finset Circle) : ℝ :=
  open Classical in if Circle.exp π ∈ W then -1 else 1

theorem resolutionSign_eq (W : Finset Circle) : resolutionSign W = 1 ∨ resolutionSign W = -1 := by
  unfold resolutionSign; split_ifs <;> simp

theorem one_add_smul_ne {δ s : ℝ} (hδ : δ = 1 ∨ δ = -1) (hs : s ∈ Ioc (0 : ℝ) 1) :
    1 + s * δ ≠ 1 ∧ 1 + s * δ ≠ -1 := by
  obtain ⟨hs0, hs1⟩ := hs
  rcases hδ with rfl | rfl <;> constructor <;> intro h <;> linarith

theorem frameField_interp (δ s : ℝ) (z : Circle) :
    frameField 1 z + s • (frameField (1 + δ) z - frameField 1 z) = frameField (1 + s * δ) z := by
  ext i; fin_cases i <;> simp [frameField] <;> ring

/-- The plane circle as a framed knot, framing `frameField c` (`c ≠ ±1`). -/
def framedCircle (c : ℝ) (h1 : c ≠ 1) (h2 : c ≠ -1) : FramedKnot where
  toParametrizedKnot := ParametrizedKnot.standardCircle
  frame := frameField c
  frame_contDiff := frameField_contDiff c
  frame_normal := frameField_normal c
  frame_ne_zero := frameField_ne_zero h1 h2

/-- The unknot `t ↦ (cos t, sin t, 0)` with the vertical (blackboard) framing `(0, 0, 1)`: an
embedded smooth knot with a nowhere-zero normal field, the framed unknot of framing number `0`.
Catalogue: qt-def-vassiliev-skein-relation-for-framed-knots. -/
def framedUnknot_prepWitness : FramedKnot where
  toParametrizedKnot := ParametrizedKnot.standardCircle
  frame _ := !₂[0, 0, 1]
  frame_contDiff := contDiff_const
  frame_normal t := by
    rw [(standardCircle_hasDerivAt t).deriv]
    simp [PiLp.inner_apply, Fin.sum_univ_three]
  frame_ne_zero _ h := by simpa using congrArg (· 2) h

/-- The plane circle with the singular framing `frameField 1`: one simple framing zero, at `-1`,
and no double point. -/
def singularCircle : SingularFramedKnot where
  toFun := ParametrizedKnot.standardCircle.toFun
  contDiff' := ParametrizedKnot.standardCircle.contDiff'
  deriv_ne_zero' := ParametrizedKnot.standardCircle.deriv_ne_zero'
  isDoublePoint' _ _ hzw h := absurd (ParametrizedKnot.standardCircle.injective' h) hzw
  frame :=
    { toFun := frameField 1
      contDiff' := frameField_contDiff 1
      normal' := frameField_normal 1
      finite_zeros' := (Set.finite_singleton (Circle.exp π)).subset
        fun z hz => (frameField_one_eq_zero_iff z).1 hz
      simple' := fun t ht => by
        rw [(frameField_hasDerivAt 1 t).deriv]
        intro h
        have := congrArg (· 2) h
        simp only [PiLp.zero_apply] at this
        have hc := (cos_sin_of_frameField_one ht).1
        simp [hc] at this }
  disjoint' := Set.disjoint_right.2 fun p hp _ => not_isDoublePoint_standardCircle p hp
  finite_doublePoints' := Set.finite_empty.subset fun p hp =>
    not_isDoublePoint_standardCircle p hp

/-- The resolution of `singularCircle` with framing `frameField (1 + δ)`. -/
def resolutionKnot (W : Finset Circle) : FramedKnot :=
  framedCircle (1 + resolutionSign W)
    (by simpa using (one_add_smul_ne (resolutionSign_eq W) ⟨one_pos, le_rfl⟩).1)
    (by simpa using (one_add_smul_ne (resolutionSign_eq W) ⟨one_pos, le_rfl⟩).2)

/-- `resolutionKnot W` resolves `singularCircle`, negatively at the framing zero iff `-1 ∈ W`. -/
theorem isResolution_resolutionKnot (N : Set ℝ³) (W : Finset Circle) :
    singularCircle.IsResolution N ↑W (resolutionKnot W) := by
  have hK : singularCircle.toFun = ParametrizedKnot.standardCircle.toFun := rfl
  have hL : (resolutionKnot W).toFun = ParametrizedKnot.standardCircle.toFun := rfl
  have hKf : singularCircle.frame.toFun = frameField 1 := rfl
  have hLf : (resolutionKnot W).frame = frameField (1 + resolutionSign W) := rfl
  refine ⟨fun s hs => ⟨?_, fun t => ?_⟩, fun a b hab h => ?_, fun t ht => ?_⟩
  · simp only [hK, hL, sub_self, smul_zero, add_zero]
    exact ParametrizedKnot.standardCircle.injective'
  · simp only [hK, hL, hKf, hLf, sub_self, smul_zero, add_zero, frameField_interp]
    obtain ⟨h1, h2⟩ := one_add_smul_ne (resolutionSign_eq W) hs
    refine linearIndependent_of_ne_zero_of_inner_eq_zero (fun i => ?_) fun i j hij => ?_
    · fin_cases i
      · exact ParametrizedKnot.standardCircle.deriv_ne_zero' t
      · exact frameField_ne_zero h1 h2 _
    · fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.mk_one,
          Matrix.cons_val_one]
        rw [real_inner_comm]; exact frameField_normal _ t
      · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Fin.zero_eta,
          Matrix.cons_val_zero]
        exact frameField_normal _ t
      · exact absurd rfl hij
  · exact absurd (ParametrizedKnot.standardCircle.injective' h) hab
  · rw [hKf] at ht
    obtain ⟨hc, hs⟩ := cos_sin_of_frameField_one ht
    have hexp : Circle.exp t = Circle.exp π := (frameField_one_eq_zero_iff _).1 ht
    have hmem : Circle.exp t ∈ (W : Set Circle) ↔ Circle.exp π ∈ W := by rw [hexp, Finset.mem_coe]
    simp only [hK, hKf, hLf]
    rw [(standardCircle_hasDerivAt t).deriv, (frameField_hasDerivAt 1 t).deriv, frameField_exp]
    simp only [hc, hs]
    unfold resolutionSign
    by_cases h₁ : Circle.exp π ∈ W
    · rw [if_pos h₁, if_pos (hmem.2 h₁)]; simp [Matrix.det_fin_three]
    · rw [if_neg h₁, if_neg (mt hmem.1 h₁)]; simp [Matrix.det_fin_three]

/-- The family of resolutions of `singularCircle` (no double point, one framing zero at `-1`),
resolved positively by `frameField 2` and negatively by `frameField 0`: a family with one genuine
singularity and two distinct resolutions.
Catalogue: qt-def-vassiliev-skein-relation-for-framed-knots. -/
def oneZeroFamily_prepWitness : SingularFramedKnot.Resolutions singularCircle where
  doubles := ∅
  zeros := {Circle.exp π}
  coe_doubles := by
    ext p
    simp only [Finset.coe_empty, Set.mem_empty_iff_false, false_iff]
    exact not_isDoublePoint_standardCircle p
  coe_zeros := by
    ext z
    simp only [Finset.coe_singleton, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    exact (frameField_one_eq_zero_iff z).symm
  resolution _ W := resolutionKnot W
  isResolution N _ W _ := isResolution_resolutionKnot (↑N) W

end PrepWitness

/-- `x - y ∈ p ⊔ q` is the equivalence relation generated by `x - y ∈ p` and `x - y ∈ q`. -/
theorem sub_mem_sup_iff_eqvGen {M : Type*} [AddCommGroup M] [Module R M] (p q : Submodule R M)
    (x y : M) : x - y ∈ p ⊔ q ↔ Relation.EqvGen (fun a b => a - b ∈ p ∨ a - b ∈ q) x y := by
  constructor
  · intro h
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 h
    refine Relation.EqvGen.trans _ (y + b) _ (Relation.EqvGen.rel _ _ (Or.inl ?_))
      (Relation.EqvGen.rel _ _ (Or.inr ?_))
    · rwa [sub_add_eq_sub_sub, ← hab, add_sub_cancel_right]
    · rwa [add_sub_cancel_left]
  · intro h
    induction h with
    | rel a b hab => exact hab.elim (fun h => Submodule.mem_sup_left h) Submodule.mem_sup_right
    | refl a => rw [sub_self]; exact zero_mem _
    | symm a b _ ih => rw [← neg_sub]; exact neg_mem ih
    | trans a b c _ _ ih1 ih2 => rw [← sub_add_sub_cancel a b c]; exact add_mem ih1 ih2

/-- `P O_k`, realised as the submodule `P_{k+1} ⊔ O_k` of `A°(X ∪ Y)` (`pairingRelation` and
`trivialCircleRelation`), relates `x` and `y` exactly when they are related by the equivalence
relation generated jointly by the relations `P_{k+1}` and `O_k`.
Catalogue: qt-not-the-abbreviation-p-o-k. -/
theorem sub_mem_pairingRelation_sup_iff_eqvGen (X : TangleSkeleton) (Y : Type*) (k : ℕ)
    (x y : CircledJacobiSpace R X Y) :
    x - y ∈ CircledJacobiSpace.pairingRelation R X Y (k + 1) ⊔
        CircledJacobiSpace.trivialCircleRelation R X Y k ↔
      Relation.EqvGen (fun a b => a - b ∈ CircledJacobiSpace.pairingRelation R X Y (k + 1) ∨
        a - b ∈ CircledJacobiSpace.trivialCircleRelation R X Y k) x y :=
  sub_mem_sup_iff_eqvGen _ _ x y

end OrderSanity

namespace OrderFurtherSanity

section Eight

open Set Function Real
open scoped ContDiff InnerProductSpace Manifold
open OrderSanity.PrepWitness (hasDerivAt_vec re_exp im_exp)

/-- The curve `t ↦ (sin t, sin t cos t, δ cos t)` on `z = e^{it}`: for `δ = 0` the plane
figure-eight, with one double point (at the origin, `t = 0` and `t = π`); for `δ ≠ 0` an embedded
lift of it, the branch through `t = 0` passing at height `δ` and the other at height `-δ`. -/
noncomputable def eightCurve (δ : ℝ) (z : Circle) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(z : ℂ).im, (z : ℂ).im * (z : ℂ).re, δ * (z : ℂ).re]

/-- The field `cos t · ν + (c + sin t) · μ` along `eightCurve δ`, where
`ν = (δ sin t cos t, δ sin t cos 2t, cos² t + cos² 2t)` and `μ = (-cos 2t, cos t, 0)` are normal to
the curve and to each other: it is normal to the curve and vanishes exactly where `cos t = 0` and
`sin t = -c` (nowhere if `c ≠ ±1`, and at `t = -π/2` only, a simple zero, if `c = 1`). -/
noncomputable def eightFrame (δ c : ℝ) (z : Circle) : EuclideanSpace ℝ (Fin 3) :=
  !₂[δ * ((z : ℂ).im * (z : ℂ).re ^ 2) - (c + (z : ℂ).im) * ((z : ℂ).re ^ 2 - (z : ℂ).im ^ 2),
    δ * ((z : ℂ).im * (z : ℂ).re * ((z : ℂ).re ^ 2 - (z : ℂ).im ^ 2)) +
      (c + (z : ℂ).im) * (z : ℂ).re,
    (z : ℂ).re * ((z : ℂ).re ^ 2 + ((z : ℂ).re ^ 2 - (z : ℂ).im ^ 2) ^ 2)]

/-- `eightCurve δ` at `e^{it}`. -/
lemma eightCurve_exp (δ t : ℝ) :
    eightCurve δ (Circle.exp t) = !₂[sin t, sin t * cos t, δ * cos t] := by
  simp only [eightCurve, re_exp, im_exp]

/-- `eightFrame δ c` at `e^{it}`. -/
lemma eightFrame_exp (δ c t : ℝ) :
    eightFrame δ c (Circle.exp t) =
      !₂[δ * (sin t * cos t ^ 2) - (c + sin t) * (cos t ^ 2 - sin t ^ 2),
        δ * (sin t * cos t * (cos t ^ 2 - sin t ^ 2)) + (c + sin t) * cos t,
        cos t * (cos t ^ 2 + (cos t ^ 2 - sin t ^ 2) ^ 2)] := by
  simp only [eightFrame, re_exp, im_exp]

/-- The velocity of `eightCurve δ` is `(cos t, cos² t - sin² t, -δ sin t)`. -/
lemma eightCurve_hasDerivAt (δ t : ℝ) :
    HasDerivAt (fun t => eightCurve δ (Circle.exp t))
      !₂[cos t, cos t * cos t + sin t * -sin t, δ * -sin t] t := by
  simp only [eightCurve_exp]
  exact hasDerivAt_vec (hasDerivAt_sin t) ((hasDerivAt_sin t).mul (hasDerivAt_cos t))
    ((hasDerivAt_cos t).const_mul δ)

/-- The derivative of `eightFrame δ c` along the curve. -/
lemma eightFrame_hasDerivAt (δ c t : ℝ) :
    HasDerivAt (fun t => eightFrame δ c (Circle.exp t))
      !₂[δ * (cos t ^ 3 - 2 * cos t * sin t ^ 2) - cos t * (cos t ^ 2 - sin t ^ 2) +
          4 * cos t * sin t * (c + sin t),
        δ * ((cos t ^ 2 - sin t ^ 2) ^ 2 - 4 * cos t ^ 2 * sin t ^ 2) + cos t ^ 2 -
          sin t * (c + sin t),
        -sin t * (cos t ^ 2 + (cos t ^ 2 - sin t ^ 2) ^ 2) - 2 * cos t ^ 2 * sin t -
          8 * cos t ^ 2 * sin t * (cos t ^ 2 - sin t ^ 2)] t := by
  have hs := hasDerivAt_sin t
  have hc := hasDerivAt_cos t
  simp only [eightFrame_exp]
  refine hasDerivAt_vec ?_ ?_ ?_
  · refine (((hs.mul (hc.pow 2)).const_mul δ).sub
      ((hs.const_add c).mul ((hc.pow 2).sub (hs.pow 2)))).congr_deriv ?_
    simp only [Pi.pow_apply, Pi.sub_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  · refine ((((hs.mul hc).mul ((hc.pow 2).sub (hs.pow 2))).const_mul δ).add
      ((hs.const_add c).mul hc)).congr_deriv ?_
    simp only [Pi.pow_apply, Pi.sub_apply, Pi.mul_apply, Nat.cast_ofNat, Nat.add_one_sub_one,
      pow_one]
    ring
  · refine (hc.mul ((hc.pow 2).add (((hc.pow 2).sub (hs.pow 2)).pow 2))).congr_deriv ?_
    simp only [Pi.pow_apply, Pi.sub_apply, Pi.add_apply, Nat.cast_ofNat, Nat.add_one_sub_one,
      pow_one]
    ring

/-- `eightCurve δ` is smooth. -/
lemma eightCurve_contDiff (δ : ℝ) : ContDiff ℝ ∞ fun t => eightCurve δ (Circle.exp t) := by
  simp only [eightCurve_exp]
  exact contDiff_euclidean.2 fun i => by
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> fun_prop

/-- `eightFrame δ c` is smooth. -/
lemma eightFrame_contDiff (δ c : ℝ) : ContDiff ℝ ∞ fun t => eightFrame δ c (Circle.exp t) := by
  simp only [eightFrame_exp]
  exact contDiff_euclidean.2 fun i => by
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> fun_prop

/-- `eightCurve δ` is an immersion. -/
lemma eightCurve_deriv_ne_zero (δ t : ℝ) :
    deriv (fun t => eightCurve δ (Circle.exp t)) t ≠ 0 := by
  rw [(eightCurve_hasDerivAt δ t).deriv]
  intro h
  have h0 : cos t = 0 := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have h1 : cos t * cos t + sin t * -sin t = 0 := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  nlinarith [sin_sq_add_cos_sq t]

/-- `eightFrame δ c` is normal to `eightCurve δ`. -/
lemma eightFrame_normal (δ c t : ℝ) :
    ⟪eightFrame δ c (Circle.exp t), deriv (fun t => eightCurve δ (Circle.exp t)) t⟫_ℝ = 0 := by
  rw [(eightCurve_hasDerivAt δ t).deriv, eightFrame_exp]
  simp only [PiLp.inner_apply, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, RCLike.inner_apply, conj_trivial]
  ring

/-- `eightFrame δ c` vanishes exactly at the points `x + iy` of the circle with `x = 0` and
`y = -c`. -/
lemma eightFrame_eq_zero_iff (δ c : ℝ) (z : Circle) :
    eightFrame δ c z = 0 ↔ (z : ℂ).re = 0 ∧ c + (z : ℂ).im = 0 := by
  have hn := Circle.normSq_coe z
  rw [Complex.normSq_apply] at hn
  constructor
  · intro h
    have h0 : δ * ((z : ℂ).im * (z : ℂ).re ^ 2) -
        (c + (z : ℂ).im) * ((z : ℂ).re ^ 2 - (z : ℂ).im ^ 2) = 0 := by
      simpa [eightFrame] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    have h2 : (z : ℂ).re * ((z : ℂ).re ^ 2 + ((z : ℂ).re ^ 2 - (z : ℂ).im ^ 2) ^ 2) = 0 := by
      simpa [eightFrame] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
    have hx : (z : ℂ).re = 0 := by
      rcases mul_eq_zero.1 h2 with hx | hq
      · exact hx
      · have h4 : (z : ℂ).re ^ 2 = 0 :=
          le_antisymm (by nlinarith [sq_nonneg ((z : ℂ).re ^ 2 - (z : ℂ).im ^ 2)]) (sq_nonneg _)
        exact pow_eq_zero_iff (two_ne_zero) |>.1 h4
    refine ⟨hx, ?_⟩
    rw [hx] at h0 hn
    have hy : (z : ℂ).im ^ 2 = 1 := by nlinarith
    have : (c + (z : ℂ).im) * (z : ℂ).im ^ 2 = 0 := by linear_combination h0
    rwa [hy, mul_one] at this
  · rintro ⟨hx, hy⟩
    ext i
    fin_cases i
    all_goals simp [eightFrame, hx, hy]

/-- For `c ≠ ±1` the field `eightFrame δ c` has no zero. -/
lemma eightFrame_ne_zero (δ : ℝ) {c : ℝ} (hc : c ^ 2 ≠ 1) (z : Circle) : eightFrame δ c z ≠ 0 := by
  intro h
  obtain ⟨hx, hy⟩ := (eightFrame_eq_zero_iff δ c z).1 h
  have hn := Circle.normSq_coe z
  rw [Complex.normSq_apply, hx] at hn
  exact hc (by linear_combination (c - (z : ℂ).im) * hy + hn)

/-- The only zero of `eightFrame δ 1` is `-i = e^{-iπ/2}`. -/
lemma eightFrame_one_eq_zero_iff (δ : ℝ) (z : Circle) :
    eightFrame δ 1 z = 0 ↔ z = Circle.exp (-(π / 2)) := by
  rw [eightFrame_eq_zero_iff]
  constructor
  · rintro ⟨hx, hy⟩
    refine Circle.ext (Complex.ext ?_ ?_)
    · rw [re_exp, cos_neg, cos_pi_div_two, hx]
    · rw [im_exp, sin_neg, sin_pi_div_two]; linarith
  · rintro rfl
    rw [re_exp, im_exp, cos_neg, cos_pi_div_two, sin_neg, sin_pi_div_two]
    exact ⟨rfl, by norm_num⟩

/-- For `δ ≠ 0` the lift `eightCurve δ` is injective. -/
lemma eightCurve_injective {δ : ℝ} (hδ : δ ≠ 0) : Injective (eightCurve δ) := by
  intro z w h
  have h0 : (z : ℂ).im = (w : ℂ).im := by
    simpa [eightCurve] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have h2 : δ * (z : ℂ).re = δ * (w : ℂ).re := by
    simpa [eightCurve] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  exact Circle.ext (Complex.ext (mul_left_cancel₀ hδ h2) h0)

/-- The lift `eightCurve δ`, `δ ≠ 0`, of the figure-eight as a framed knot, with the framing
`eightFrame δ c`, `c ≠ ±1`. -/
noncomputable def eightKnot (δ c : ℝ) (hδ : δ ≠ 0) (hc : c ^ 2 ≠ 1) : FramedKnot where
  toFun := eightCurve δ
  injective' := eightCurve_injective hδ
  contDiff' := eightCurve_contDiff δ
  deriv_ne_zero' := eightCurve_deriv_ne_zero δ
  frame := eightFrame δ c
  frame_contDiff := eightFrame_contDiff δ c
  frame_normal := eightFrame_normal δ c
  frame_ne_zero := eightFrame_ne_zero δ hc

/-- The figure-eight passes twice through the origin only: distinct parameters with the same
image have `sin t = 0`. -/
lemma im_eq_zero_of_eightCurve_zero_eq {z w : Circle} (hzw : z ≠ w)
    (h : eightCurve 0 z = eightCurve 0 w) : (z : ℂ).im = 0 ∧ (w : ℂ).im = 0 := by
  have h0 : (z : ℂ).im = (w : ℂ).im := by
    simpa [eightCurve] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have h1 : (z : ℂ).im * (z : ℂ).re = (w : ℂ).im * (w : ℂ).re := by
    simpa [eightCurve] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  have hz : (z : ℂ).im = 0 := by
    by_contra hne
    rw [← h0] at h1
    exact hzw (Circle.ext (Complex.ext (mul_left_cancel₀ hne h1) h0))
  exact ⟨hz, h0 ▸ hz⟩

/-- The figure-eight passes through the origin exactly at the parameters with `sin t = 0`. -/
lemma eightCurve_zero_eq_zero_iff (z : Circle) : eightCurve 0 z = 0 ↔ (z : ℂ).im = 0 := by
  constructor
  · intro h
    simpa [eightCurve] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  · intro h
    ext i; fin_cases i <;> simp [eightCurve, h]

/-- The points of the circle with `y = 0` are `1 = e^{i0}` and `-1 = e^{iπ}`. -/
lemma im_eq_zero_iff (z : Circle) : (z : ℂ).im = 0 ↔ z = 1 ∨ z = Circle.exp π := by
  constructor
  · intro h
    have hn := Circle.normSq_coe z
    rw [Complex.normSq_apply, h, mul_zero, add_zero] at hn
    have : ((z : ℂ).re - 1) * ((z : ℂ).re + 1) = 0 := by linear_combination hn
    rcases mul_eq_zero.1 this with h1 | h1
    · left
      exact Circle.ext (Complex.ext (by rw [Circle.coe_one, Complex.one_re]; linarith)
        (by rw [Circle.coe_one, Complex.one_im, h]))
    · right
      exact Circle.ext (Complex.ext (by rw [re_exp, cos_pi]; linarith) (by rw [im_exp, sin_pi, h]))
  · rintro (rfl | rfl)
    · simp
    · rw [im_exp, sin_pi]

/-- `1 ≠ -1` on the circle. -/
lemma one_ne_exp_pi : (1 : Circle) ≠ Circle.exp π := by
  intro h
  have := congrArg (fun z : Circle => (z : ℂ).re) h
  simp only [Circle.coe_one, Complex.one_re, re_exp, cos_pi] at this
  norm_num at this

/-- The origin is a double point of the figure-eight: its preimage is `{1, -1}` and the two
velocities there, `(1, 1, 0)` and `(-1, 1, 0)`, are independent. -/
lemma isDoublePoint_eightCurve_zero : Manifold.IsDoublePoint (𝓡 1) (eightCurve 0) 0 := by
  rw [Manifold.isDoublePoint_circle_iff
    (Manifold.mdifferentiable_circle_of_contDiff_comp_exp (eightCurve_contDiff 0))]
  refine ⟨0, π, ?_, ?_, ?_⟩
  · rw [Circle.exp_zero]
    exact one_ne_exp_pi
  · ext z
    rw [Circle.exp_zero, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff, ← im_eq_zero_iff, ← eightCurve_zero_eq_zero_iff]
  · have h1 : deriv (eightCurve 0 ∘ Circle.exp) 0 = !₂[1, 1, 0] := by
      show deriv (fun t => eightCurve 0 (Circle.exp t)) 0 = _
      rw [(eightCurve_hasDerivAt 0 0).deriv]
      simp
    have h2 : deriv (eightCurve 0 ∘ Circle.exp) π = !₂[-1, 1, 0] := by
      show deriv (fun t => eightCurve 0 (Circle.exp t)) π = _
      rw [(eightCurve_hasDerivAt 0 π).deriv]
      simp
    rw [h1, h2, LinearIndependent.pair_iff]
    intro s t h
    have e0 : s - t = 0 := by
      simpa [sub_eq_add_neg] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    have e1 : s + t = 0 := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
    constructor <;> linarith

/-- The origin is the only double point of the figure-eight. -/
lemma isDoublePoint_eightCurve_zero_iff (p : EuclideanSpace ℝ (Fin 3)) :
    Manifold.IsDoublePoint (𝓡 1) (eightCurve 0) p ↔ p = 0 := by
  constructor
  · rintro ⟨z, w, hzw, hpre, -⟩
    have ha : z ∈ eightCurve 0 ⁻¹' {p} := hpre ▸ Set.mem_insert z {w}
    have hb : w ∈ eightCurve 0 ⁻¹' {p} := hpre ▸ Set.mem_insert_of_mem z (Set.mem_singleton w)
    have ha' : eightCurve 0 z = p := ha
    have hb' : eightCurve 0 w = p := hb
    rw [← ha']
    exact (eightCurve_zero_eq_zero_iff z).2
      (im_eq_zero_of_eightCurve_zero_eq hzw (ha'.trans hb'.symm)).1
  · rintro rfl
    exact isDoublePoint_eightCurve_zero

/-- The figure-eight `t ↦ (sin t, sin t cos t, 0)` with the normal field `eightFrame 0 1`: a
singular framed knot with one double point (the origin) and one framing zero (at `-i`, where the
curve passes through `(-1, 0, 0)`). -/
noncomputable def eightSingular : SingularFramedKnot where
  toFun := eightCurve 0
  contDiff' := eightCurve_contDiff 0
  deriv_ne_zero' := eightCurve_deriv_ne_zero 0
  isDoublePoint' z w hzw h := by
    rw [(eightCurve_zero_eq_zero_iff z).2 (im_eq_zero_of_eightCurve_zero_eq hzw h).1]
    exact isDoublePoint_eightCurve_zero
  frame :=
    { toFun := eightFrame 0 1
      contDiff' := eightFrame_contDiff 0 1
      normal' := eightFrame_normal 0 1
      finite_zeros' := (Set.finite_singleton (Circle.exp (-(π / 2)))).subset
        fun z hz => (eightFrame_one_eq_zero_iff 0 z).1 hz
      simple' := fun t ht => by
        obtain ⟨hx, hy⟩ := (eightFrame_eq_zero_iff 0 1 _).1 ht
        rw [re_exp] at hx
        rw [im_exp] at hy
        rw [(eightFrame_hasDerivAt 0 1 t).deriv]
        intro h
        have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
        have hs : sin t = -1 := by linarith
        simp [hx, hs] at h2 }
  disjoint' := by
    rw [Set.disjoint_left]
    rintro p ⟨z, hz, rfl⟩ hp
    have h0 := (isDoublePoint_eightCurve_zero_iff _).1 hp
    have him := (eightCurve_zero_eq_zero_iff z).1 h0
    obtain ⟨-, hy⟩ := (eightFrame_eq_zero_iff 0 1 z).1 hz
    rw [him] at hy
    norm_num at hy
  finite_doublePoints' := (Set.finite_singleton 0).subset fun p hp =>
    (isDoublePoint_eightCurve_zero_iff p).1 hp

/-- The straight path from the figure-eight to its lift `eightCurve δ` runs through the lifts
`eightCurve (s δ)`. -/
lemma eightCurve_interp (δ s : ℝ) (z : Circle) :
    eightCurve 0 z + s • (eightCurve δ z - eightCurve 0 z) = eightCurve (s * δ) z := by
  ext i
  fin_cases i
  all_goals simp [eightCurve]
  all_goals ring

/-- The straight path from `eightFrame 0 1` to `eightFrame δ c` runs through the fields
`eightFrame (s δ) (1 + s (c - 1))`. -/
lemma eightFrame_interp (δ c s : ℝ) (z : Circle) :
    eightFrame 0 1 z + s • (eightFrame δ c z - eightFrame 0 1 z) =
      eightFrame (s * δ) (1 + s * (c - 1)) z := by
  ext i
  fin_cases i
  all_goals simp [eightFrame]
  all_goals ring

/-- An invariant in `V₁^fr = FramedKnotType.vassilievFiltration R 1`, that is of order `≤ 1`
(`FramedKnotType.IsVassilievOfOrder`), satisfies `v(K₊₊) - v(K₊₋) - v(K₋₊) + v(K₋₋) = 0` on the four
resolutions `eightKnot (±1) c`, `c = 2` or `0`, of the figure-eight singular knot `eightSingular`,
which has one double point and one framing zero (its family of resolutions is built in the proof):
double points and framing zeros are counted alike and the iterated skein relation is imposed on
them. -/
theorem skein_eightKnot_of_mem_vassilievFiltration_one {R : Type*} [CommRing R]
    (v : FramedKnotType → R) (hv : v ∈ FramedKnotType.vassilievFiltration R 1) :
    v (Quot.mk _ (eightKnot 1 2 (by norm_num) (by norm_num))) -
      v (Quot.mk _ (eightKnot 1 0 (by norm_num) (by norm_num))) -
      v (Quot.mk _ (eightKnot (-1) 2 (by norm_num) (by norm_num))) +
      v (Quot.mk _ (eightKnot (-1) 0 (by norm_num) (by norm_num))) = 0 := by
  classical
  have hK : eightSingular.toFun = eightCurve 0 := rfl
  have hKf : eightSingular.frame.toFun = eightFrame 0 1 := rfl
  have hres : ∀ {δ c : ℝ} (hδ : δ ≠ 0) (hc : c ^ 2 ≠ 1), c = 0 ∨ c = 2 →
      ∀ (N : Set (EuclideanSpace ℝ (Fin 3))) (W : Set Circle),
      ((0 : EuclideanSpace ℝ (Fin 3)) ∈ N ↔ δ < 0) → (Circle.exp (-(π / 2)) ∈ W ↔ c < 1) →
      eightSingular.IsResolution N W (eightKnot δ c hδ hc) := by
    intro δ c hδ hc hc02 N W hN hW
    have hL : (eightKnot δ c hδ hc).toFun = eightCurve δ := rfl
    have hLf : (eightKnot δ c hδ hc).frame = eightFrame δ c := rfl
    refine ⟨fun s hs => ⟨?_, fun t => ?_⟩, fun a b hab h => ?_, fun t ht => ?_⟩
    · simp only [hK, hL, eightCurve_interp]
      exact eightCurve_injective (mul_ne_zero hs.1.ne' hδ)
    · simp only [hK, hL, hKf, hLf, eightCurve_interp, eightFrame_interp]
      have hcs : (1 + s * (c - 1)) ^ 2 ≠ 1 := by
        intro h1
        rcases hc02 with rfl | rfl
        · nlinarith [mul_pos hs.1 (by linarith [hs.2] : (0 : ℝ) < 2 - s)]
        · nlinarith [hs.1]
      refine linearIndependent_of_ne_zero_of_inner_eq_zero (fun i => ?_) fun i j hij => ?_
      · fin_cases i
        · exact eightCurve_deriv_ne_zero _ t
        · exact eightFrame_ne_zero _ hcs _
      · fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.mk_one,
            Matrix.cons_val_one]
          rw [real_inner_comm]; exact eightFrame_normal _ _ t
        · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Fin.zero_eta,
            Matrix.cons_val_zero]
          exact eightFrame_normal _ _ t
        · exact absurd rfl hij
    · rw [hK] at h
      obtain ⟨ha, hb⟩ := im_eq_zero_of_eightCurve_zero_eq hab h
      rw [im_exp] at ha hb
      have hcab : cos a ≠ cos b := by
        intro hc'
        exact hab (Circle.ext (Complex.ext (by rw [re_exp, re_exp, hc'])
          (by rw [im_exp, im_exp, ha, hb])))
      have hdet : Matrix.det (Matrix.of
          ![WithLp.ofLp (deriv (fun t => eightSingular.toFun (Circle.exp t)) a),
            WithLp.ofLp (deriv (fun t => eightSingular.toFun (Circle.exp t)) b),
            WithLp.ofLp ((eightKnot δ c hδ hc).toFun (Circle.exp a) -
              (eightKnot δ c hδ hc).toFun (Circle.exp b))]) = δ * (cos a - cos b) ^ 2 := by
        simp only [hK, hL]
        rw [(eightCurve_hasDerivAt 0 a).deriv, (eightCurve_hasDerivAt 0 b).deriv, eightCurve_exp,
          eightCurve_exp]
        have hca : cos a * cos a = 1 := by nlinarith [sin_sq_add_cos_sq a]
        have hcb : cos b * cos b = 1 := by nlinarith [sin_sq_add_cos_sq b]
        simp [Matrix.det_fin_three, ha, hb, hca, hcb]
        ring
      rw [hdet, hK, (eightCurve_zero_eq_zero_iff _).2 (by rw [im_exp]; exact ha)]
      have hpos : 0 < (cos a - cos b) ^ 2 := by
        have : cos a - cos b ≠ 0 := sub_ne_zero.2 hcab
        positivity
      rcases lt_or_gt_of_ne hδ with hlt | hgt
      · rw [if_pos (hN.2 hlt), _root_.sign_neg (mul_neg_of_neg_of_pos hlt hpos)]
      · rw [if_neg (fun h0 => absurd (hN.1 h0) (not_lt.2 hgt.le)),
          _root_.sign_pos (mul_pos hgt hpos)]
    · rw [hKf] at ht
      have hexp : Circle.exp t = Circle.exp (-(π / 2)) := (eightFrame_one_eq_zero_iff 0 _).1 ht
      obtain ⟨hx, hy⟩ := (eightFrame_eq_zero_iff 0 1 _).1 ht
      rw [re_exp] at hx
      rw [im_exp] at hy
      have hs : sin t = -1 := by linarith
      have hdet : Matrix.det (Matrix.of
          ![WithLp.ofLp (deriv (fun t => eightSingular.toFun (Circle.exp t)) t),
            WithLp.ofLp (deriv (fun t => eightSingular.frame.toFun (Circle.exp t)) t),
            WithLp.ofLp ((eightKnot δ c hδ hc).frame (Circle.exp t))]) = 1 - c := by
        simp only [hK, hKf, hLf]
        rw [(eightCurve_hasDerivAt 0 t).deriv, (eightFrame_hasDerivAt 0 1 t).deriv, eightFrame_exp]
        simp [Matrix.det_fin_three, hx, hs]
        ring
      rw [hdet, hexp]
      rcases hc02 with rfl | rfl
      · rw [if_pos (hW.2 (by norm_num)), _root_.sign_pos (by norm_num)]
      · rw [if_neg (fun h0 => absurd (hW.1 h0) (by norm_num)), _root_.sign_neg (by norm_num)]
  let ρ : eightSingular.Resolutions :=
    { doubles := {0}
      zeros := {Circle.exp (-(π / 2))}
      coe_doubles := by
        ext p
        simp only [Finset.coe_singleton, Set.mem_singleton_iff]
        exact (isDoublePoint_eightCurve_zero_iff p).symm
      coe_zeros := by
        ext z
        simp only [Finset.coe_singleton, Set.mem_singleton_iff, Set.mem_ofPred_eq]
        exact (eightFrame_one_eq_zero_iff 0 z).symm
      resolution := fun N W => if (0 : EuclideanSpace ℝ (Fin 3)) ∈ N
        then (if Circle.exp (-(π / 2)) ∈ W then eightKnot (-1) 0 (by norm_num) (by norm_num)
          else eightKnot (-1) 2 (by norm_num) (by norm_num))
        else (if Circle.exp (-(π / 2)) ∈ W then eightKnot 1 0 (by norm_num) (by norm_num)
          else eightKnot 1 2 (by norm_num) (by norm_num))
      isResolution := fun N _ W _ => by
        split_ifs with h1 h2 h2
        · exact hres _ _ (by norm_num) _ _ (iff_of_true h1 (by norm_num))
            (iff_of_true h2 (by norm_num))
        · exact hres _ _ (by norm_num) _ _ (iff_of_true h1 (by norm_num))
            (iff_of_false h2 (by norm_num))
        · exact hres _ _ (by norm_num) _ _ (iff_of_false h1 (by norm_num))
            (iff_of_true h2 (by norm_num))
        · exact hres _ _ (by norm_num) _ _ (iff_of_false h1 (by norm_num))
            (iff_of_false h2 (by norm_num)) }
  have hd : ρ.doubles = insert 0 ∅ := rfl
  have hz : ρ.zeros = insert (Circle.exp (-(π / 2))) ∅ := rfl
  have hv1 : FramedKnotType.IsVassilievOfOrder v 1 := hv
  have h := hv1 eightSingular ρ (by rw [hd, hz]; simp)
  rw [SingularFramedKnot.Resolutions.extension, hd, hz,
    Finset.sum_powerset_insert (Finset.notMem_empty (0 : EuclideanSpace ℝ (Fin 3)))] at h
  simp only [Finset.sum_powerset_insert (Finset.notMem_empty (Circle.exp (-(π / 2)))),
    Finset.powerset_empty, Finset.sum_singleton] at h
  simp only [Finset.card_empty, Finset.insert_empty, Finset.card_singleton] at h
  have e1 : ρ.resolution ∅ ∅ = eightKnot 1 2 (by norm_num) (by norm_num) := by
    simp only [ρ, Finset.notMem_empty, ↓reduceIte]
  have e2 : ρ.resolution ∅ {Circle.exp (-(π / 2))} = eightKnot 1 0 (by norm_num) (by norm_num) := by
    simp only [ρ, Finset.notMem_empty, Finset.mem_singleton, ↓reduceIte]
  have e3 : ρ.resolution {0} ∅ = eightKnot (-1) 2 (by norm_num) (by norm_num) := by
    simp only [ρ, Finset.notMem_empty, Finset.mem_singleton, ↓reduceIte]
  have e4 : ρ.resolution {0} {Circle.exp (-(π / 2))} =
      eightKnot (-1) 0 (by norm_num) (by norm_num) := by
    simp only [ρ, Finset.mem_singleton, ↓reduceIte]
  rw [e1, e2, e3, e4] at h
  linear_combination h

end Eight

section Path

open Set Function Real
open scoped ContDiff InnerProductSpace

/-- The part normal to a closed curve `c` of a field `φ` along `c` that is nowhere tangent to it
is a smooth nowhere zero normal field along `c`. -/
lemma exists_normal_field {c φ : Circle → EuclideanSpace ℝ (Fin 3)}
    (hcs : ContDiff ℝ ∞ fun t => c (Circle.exp t))
    (hφs : ContDiff ℝ ∞ fun t => φ (Circle.exp t))
    (hli : ∀ t, LinearIndependent ℝ ![deriv (fun t => c (Circle.exp t)) t, φ (Circle.exp t)]) :
    ∃ ν : Circle → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ (fun t => ν (Circle.exp t)) ∧
      (∀ t, ⟪ν (Circle.exp t), deriv (fun t => c (Circle.exp t)) t⟫_ℝ = 0) ∧ (∀ z, ν z ≠ 0) ∧
      ∀ t, ν (Circle.exp t) = φ (Circle.exp t) -
        (⟪φ (Circle.exp t), deriv (fun t => c (Circle.exp t)) t⟫_ℝ /
          ⟪deriv (fun t => c (Circle.exp t)) t, deriv (fun t => c (Circle.exp t)) t⟫_ℝ) •
          deriv (fun t => c (Circle.exp t)) t := by
  have hTs : ContDiff ℝ ∞ (deriv fun t => c (Circle.exp t)) := (contDiff_infty_iff_deriv.1 hcs).2
  have hT0 : ∀ t, deriv (fun t => c (Circle.exp t)) t ≠ 0 := fun t => (hli t).ne_zero 0
  have hper : ∀ t t', Circle.exp t = Circle.exp t' →
      deriv (fun t => c (Circle.exp t)) t = deriv (fun t => c (Circle.exp t)) t' := by
    intro t t' h
    obtain ⟨m, rfl⟩ := Circle.exp_eq_exp.1 h
    have hf : (fun x => c (Circle.exp (x + m * (2 * π)))) = fun x => c (Circle.exp x) :=
      funext fun x => by rw [(Circle.periodic_exp.int_mul m) x]
    rw [← deriv_comp_add_const, hf]
  have hg : ContDiff ℝ ∞ fun t => φ (Circle.exp t) -
      (⟪φ (Circle.exp t), deriv (fun t => c (Circle.exp t)) t⟫_ℝ /
        ⟪deriv (fun t => c (Circle.exp t)) t, deriv (fun t => c (Circle.exp t)) t⟫_ℝ) •
        deriv (fun t => c (Circle.exp t)) t :=
    hφs.sub (((hφs.inner ℝ hTs).div (hTs.inner ℝ hTs)
      fun t => inner_self_ne_zero.2 (hT0 t)).smul hTs)
  refine ⟨fun z => φ z - (⟪φ z, deriv (fun t => c (Circle.exp t)) (Complex.arg z)⟫_ℝ /
      ⟪deriv (fun t => c (Circle.exp t)) (Complex.arg z),
        deriv (fun t => c (Circle.exp t)) (Complex.arg z)⟫_ℝ) •
      deriv (fun t => c (Circle.exp t)) (Complex.arg z), ?_, fun t => ?_, fun z hz => ?_,
    fun t => ?_⟩
  · simpa only [hper _ _ (Circle.exp_arg (Circle.exp _))] using hg
  · beta_reduce
    rw [hper _ _ (Circle.exp_arg (Circle.exp t)), inner_sub_left, real_inner_smul_left,
      div_mul_cancel₀ _ (inner_self_ne_zero.2 (hT0 t)), sub_self]
  · have hli' := hli (Complex.arg z)
    rw [Circle.exp_arg, LinearIndependent.pair_iff] at hli'
    refine one_ne_zero (hli' (-(⟪φ z, deriv (fun t => c (Circle.exp t)) (Complex.arg z)⟫_ℝ /
      ⟪deriv (fun t => c (Circle.exp t)) (Complex.arg z),
        deriv (fun t => c (Circle.exp t)) (Complex.arg z)⟫_ℝ)) 1 ?_).2
    rw [neg_smul, one_smul, neg_add_eq_sub]
    exact hz
  · simp only [hper _ _ (Circle.exp_arg (Circle.exp t))]

/-- Framed knots with the same curve and the same framing are equal. -/
lemma framedKnot_ext {K L : FramedKnot} (h1 : K.toFun = L.toFun) (h2 : K.frame = L.frame) :
    K = L := by
  rcases K with ⟨⟨f, _, _, _⟩, fr, _, _, _⟩
  rcases L with ⟨⟨g, _, _, _⟩, gr, _, _, _⟩
  simp only at h1 h2
  subst h1 h2
  rfl

/-- A resolution `L` of a singular framed knot `K` is joined to `K` by framed knots isotopic to `L`:
for `0 < s ≤ 1` the curve `K + s (L - K)`, framed by the normal part of `σ_K + s (σ_L - σ_K)`, is a
framed knot that is `FramedKnot.Isotopic` to `L`, by the first clause of
`SingularFramedKnot.IsResolution`. That clause makes the interpolated field `σ_K + s (σ_L - σ_K)`
nowhere tangent to the interpolated curve; the framing of a `FramedKnot` is normal to its curve
(`FramedKnot.frame_normal`), so the framing here is the normal part of the interpolated field, which
differs from it by a multiple of the velocity (the second conjunct). -/
theorem exists_isotopic_of_isResolution {K : SingularFramedKnot}
    {N : Set (EuclideanSpace ℝ (Fin 3))} {W : Set Circle} {L : FramedKnot}
    (h : K.IsResolution N W L) {s : ℝ} (hs : s ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ M : FramedKnot, (∀ z, M.toFun z = K.toFun z + s • (L.toFun z - K.toFun z)) ∧
      (∀ t, ∃ c : ℝ, M.frame (Circle.exp t) = K.frame.toFun (Circle.exp t) +
        s • (L.frame (Circle.exp t) - K.frame.toFun (Circle.exp t)) +
        c • deriv (fun t => M.toFun (Circle.exp t)) t) ∧
      M.Isotopic L := by
  have hκ : ContDiff ℝ ∞ fun t => K.toFun (Circle.exp t) := K.contDiff'
  have hl : ContDiff ℝ ∞ fun t => L.toFun (Circle.exp t) := L.contDiff'
  have hσ : ContDiff ℝ ∞ fun t => K.frame.toFun (Circle.exp t) := K.frame.contDiff'
  have hτ : ContDiff ℝ ∞ fun t => L.frame (Circle.exp t) := L.frame_contDiff
  have hκ' : ContDiff ℝ ∞ (deriv fun t => K.toFun (Circle.exp t)) :=
    (contDiff_infty_iff_deriv.1 hκ).2
  have hl' : ContDiff ℝ ∞ (deriv fun t => L.toFun (Circle.exp t)) :=
    (contDiff_infty_iff_deriv.1 hl).2
  have hderiv : ∀ u t : ℝ, deriv (fun t => K.toFun (Circle.exp t) +
      u • (L.toFun (Circle.exp t) - K.toFun (Circle.exp t))) t =
      deriv (fun t => K.toFun (Circle.exp t)) t + u • (deriv (fun t => L.toFun (Circle.exp t)) t -
        deriv (fun t => K.toFun (Circle.exp t)) t) := by
    intro u t
    have h1 := ((contDiff_infty_iff_deriv.1 hκ).1 t).hasDerivAt
    have h2 := ((contDiff_infty_iff_deriv.1 hl).1 t).hasDerivAt
    exact (h1.add ((h2.sub h1).const_smul u)).deriv
  have hex : ∀ u ∈ Ioc (0 : ℝ) 1, ∃ M : FramedKnot,
      M.toFun = (fun z => K.toFun z + u • (L.toFun z - K.toFun z)) ∧
      ∀ t, M.frame (Circle.exp t) =
        K.frame.toFun (Circle.exp t) + u • (L.frame (Circle.exp t) - K.frame.toFun (Circle.exp t)) -
        (⟪K.frame.toFun (Circle.exp t) +
              u • (L.frame (Circle.exp t) - K.frame.toFun (Circle.exp t)),
            deriv (fun t => K.toFun (Circle.exp t) +
              u • (L.toFun (Circle.exp t) - K.toFun (Circle.exp t))) t⟫_ℝ /
          ⟪deriv (fun t => K.toFun (Circle.exp t) +
              u • (L.toFun (Circle.exp t) - K.toFun (Circle.exp t))) t,
            deriv (fun t => K.toFun (Circle.exp t) +
              u • (L.toFun (Circle.exp t) - K.toFun (Circle.exp t))) t⟫_ℝ) •
          deriv (fun t => K.toFun (Circle.exp t) +
            u • (L.toFun (Circle.exp t) - K.toFun (Circle.exp t))) t := fun u hu => by
    obtain ⟨ν, hν, hn, h0, hf⟩ := exists_normal_field
      (c := fun z => K.toFun z + u • (L.toFun z - K.toFun z))
      (φ := fun z => K.frame.toFun z + u • (L.frame z - K.frame.toFun z))
      (hκ.add ((hl.sub hκ).const_smul u)) (hσ.add ((hτ.sub hσ).const_smul u)) (h.1 u hu).2
    exact ⟨⟨⟨fun z => K.toFun z + u • (L.toFun z - K.toFun z), (h.1 u hu).1,
      hκ.add ((hl.sub hκ).const_smul u), fun t => ((h.1 u hu).2 t).ne_zero 0⟩, ν, hν, hn, h0⟩,
      rfl, hf⟩
  choose M hMf hMfr using hex
  have h1 : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨one_pos, le_rfl⟩
  have hM1 : M 1 h1 = L := by
    refine framedKnot_ext ?_ ?_
    · rw [hMf 1 h1]
      funext z
      rw [one_smul, add_sub_cancel]
    · funext z
      obtain ⟨t, rfl⟩ := Circle.exp_surjective z
      rw [hMfr 1 h1 t, hderiv 1 t]
      simp only [one_smul, add_sub_cancel]
      rw [L.frame_normal t, zero_div, zero_smul, sub_zero]
  have hΦ : ContDiff ℝ ∞ fun p : ℝ × ℝ => K.frame.toFun (Circle.exp p.2) +
      p.1 • (L.frame (Circle.exp p.2) - K.frame.toFun (Circle.exp p.2)) :=
    (hσ.comp contDiff_snd).add
      (contDiff_fst.smul ((hτ.comp contDiff_snd).sub (hσ.comp contDiff_snd)))
  have hT : ContDiff ℝ ∞ fun p : ℝ × ℝ => deriv (fun t => K.toFun (Circle.exp t)) p.2 +
      p.1 • (deriv (fun t => L.toFun (Circle.exp t)) p.2 -
        deriv (fun t => K.toFun (Circle.exp t)) p.2) :=
    (hκ'.comp contDiff_snd).add
      (contDiff_fst.smul ((hl'.comp contDiff_snd).sub (hκ'.comp contDiff_snd)))
  have hTne : ∀ p ∈ Ioc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      deriv (fun t => K.toFun (Circle.exp t)) p.2 +
        p.1 • (deriv (fun t => L.toFun (Circle.exp t)) p.2 -
          deriv (fun t => K.toFun (Circle.exp t)) p.2) ≠ 0 := by
    intro p hp
    rw [← hderiv]
    exact ((h.1 p.1 hp.1).2 p.2).ne_zero 0
  have hMs : ∀ t, ∃ c : ℝ, (M s hs).frame (Circle.exp t) = K.frame.toFun (Circle.exp t) +
      s • (L.frame (Circle.exp t) - K.frame.toFun (Circle.exp t)) +
      c • deriv (fun t => (M s hs).toFun (Circle.exp t)) t := by
    intro t
    refine ⟨?_, ?_⟩
    swap
    · rw [hMfr s hs t, hMf s hs, sub_eq_add_neg, ← neg_smul]
  refine ⟨M s hs, fun z => by rw [hMf s hs], hMs, Ioc 0 1,
    fun u => if hu : u ∈ Ioc (0 : ℝ) 1 then M u hu else L, ⟨ordConnected_Ioc, ?_⟩,
    ⟨ordConnected_Ioc, ?_⟩, s, hs, 1, h1, dif_pos hs, (dif_pos h1).trans hM1⟩
  · refine ContDiffOn.congr (f := fun p : ℝ × ℝ => K.toFun (Circle.exp p.2) +
      p.1 • (L.toFun (Circle.exp p.2) - K.toFun (Circle.exp p.2)))
      ((hκ.comp contDiff_snd).add
        (contDiff_fst.smul ((hl.comp contDiff_snd).sub (hκ.comp contDiff_snd)))).contDiffOn
      fun p hp => ?_
    show (if hu : p.1 ∈ Ioc (0 : ℝ) 1 then M p.1 hu else L).toFun (Circle.exp p.2) = _
    rw [dif_pos hp.1, hMf p.1 hp.1]
  · refine ContDiffOn.congr (hΦ.contDiffOn.sub (((hΦ.inner ℝ hT).contDiffOn.div
      (hT.inner ℝ hT).contDiffOn fun p hp => inner_self_ne_zero.2 (hTne p hp)).smul
      hT.contDiffOn)) fun p hp => ?_
    show (if hu : p.1 ∈ Ioc (0 : ℝ) 1 then M p.1 hu else L).frame (Circle.exp p.2) = _
    rw [dif_pos hp.1, hMfr p.1 hp.1 p.2, hderiv]
    rfl

end Path

end OrderFurtherSanity

namespace OrderClassSanity

variable {K : SingularFramedKnot} (ρ : K.Resolutions)

/-- The double points listed by a resolution family are exactly the double points of the knot. -/
theorem mem_doubles_iff (p : EuclideanSpace ℝ (Fin 3)) : p ∈ ρ.doubles ↔ p ∈ K.doublePoints := by
  rw [← Finset.mem_coe, ρ.coe_doubles]

/-- The number of double points listed by a resolution family is the number of double points of
the knot. -/
theorem card_doubles : ρ.doubles.card = K.doublePoints.ncard := by
  rw [← ρ.coe_doubles, Set.ncard_coe_finset]

/-- An invariant of framed knots is a function on isotopy classes.  Take two singular framed knots
without singularities, each with its family of resolutions (one framed knot each).  If the two
framed knots are isotopic, the extension of every invariant takes the same value on both. -/
theorem extension_eq_of_isotopic {K₁ K₂ : SingularFramedKnot} (ρ₁ : K₁.Resolutions)
    (ρ₂ : K₂.Resolutions) {R : Type*} [CommRing R] (v : FramedKnotType → R)
    (hd₁ : ρ₁.doubles = ∅) (hz₁ : ρ₁.zeros = ∅) (hd₂ : ρ₂.doubles = ∅) (hz₂ : ρ₂.zeros = ∅)
    (h : (ρ₁.resolution ∅ ∅).Isotopic (ρ₂.resolution ∅ ∅)) : ρ₁.extension v = ρ₂.extension v := by
  rw [OrderSanity.extension_of_empty ρ₁ v hd₁ hz₁, OrderSanity.extension_of_empty ρ₂ v hd₂ hz₂,
    Quot.sound h]

end OrderClassSanity

namespace OrderLinkingSanity

open Real OrderSanity OrderSanity.PrepWitness

/-- The limiting Gauss linking integral of a framed knot with its push-off along the framing: `4π`
times the self-linking number. -/
def selfLinkingIntegral (K : FramedKnot) : ℝ := K.toParametrizedKnot.limPushLinking K.frame

/-- Isotopic framed knots have the same self-linking integral. -/
theorem selfLinkingIntegral_eq_of_isotopic {K L : FramedKnot} (h : K.Isotopic L) :
    selfLinkingIntegral K = selfLinkingIntegral L := by
  obtain ⟨I, F, hF, hFr, a, ha, b, hb, rfl, rfl⟩ := h
  exact ParametrizedKnot.limPushLinking_eq_of_family (F := fun u => (F u).toParametrizedKnot)
    hF hFr (fun u => (F u).frame_normal) (fun u => (F u).frame_ne_zero) ha hb

/-- The self-linking integral as a function on framed knot types. -/
def typeSelfLinkingIntegral : FramedKnotType → ℝ :=
  Quot.lift selfLinkingIntegral fun _ _ => selfLinkingIntegral_eq_of_isotopic

/-- The plane circle whose framing does not turn around it has self-linking integral `0`. -/
theorem selfLinkingIntegral_framedCircle_two (h1 : (2 : ℝ) ≠ 1) (h2 : (2 : ℝ) ≠ -1) :
    selfLinkingIntegral (framedCircle 2 h1 h2) = 0 :=
  ParametrizedKnot.limPushLinking_eq_zero_of_circle (fun _ => rfl) fun _ => rfl

/-- The plane circle whose framing turns once around it has self-linking integral `-4π`. -/
theorem selfLinkingIntegral_framedCircle_zero (h1 : (0 : ℝ) ≠ 1) (h2 : (0 : ℝ) ≠ -1) :
    selfLinkingIntegral (framedCircle 0 h1 h2) = -(4 * π) :=
  ParametrizedKnot.limPushLinking_eq_of_circle (fun _ => rfl) fun z => by
    simp only [framedCircle, frameField, zero_add]

/-- Two framings of the plane circle that differ by a full turn are not isotopic. -/
theorem not_isotopic_framedCircle (h1 : (0 : ℝ) ≠ 1) (h2 : (0 : ℝ) ≠ -1) (h3 : (2 : ℝ) ≠ 1)
    (h4 : (2 : ℝ) ≠ -1) : ¬ (framedCircle 0 h1 h2).Isotopic (framedCircle 2 h3 h4) := by
  intro h
  have e := selfLinkingIntegral_eq_of_isotopic h
  rw [selfLinkingIntegral_framedCircle_zero, selfLinkingIntegral_framedCircle_two] at e
  linarith [pi_pos]

/-- Two framings of the plane circle that differ by a full turn are different framed knot types,
over the same knot type: forgetting the framing is not injective. -/
theorem forget_not_injective : ¬ Injective FramedKnotType.forget := by
  intro h
  have h1 : (0 : ℝ) ≠ 1 := by norm_num
  have h2 : (0 : ℝ) ≠ -1 := by norm_num
  have h3 : (2 : ℝ) ≠ 1 := by norm_num
  have h4 : (2 : ℝ) ≠ -1 := by norm_num
  have e : (Quot.mk _ (framedCircle 0 h1 h2) : FramedKnotType) = Quot.mk _ (framedCircle 2 h3 h4) :=
    h rfl
  have e' := congrArg typeSelfLinkingIntegral e
  simp only [typeSelfLinkingIntegral, selfLinkingIntegral_framedCircle_zero,
    selfLinkingIntegral_framedCircle_two] at e'
  linarith [pi_pos]

/-- Resolving the framing zero of the plane circle with one framing zero changes the self-linking
integral by `4π`, that is, the self-linking number by `1`. -/
theorem extension_typeSelfLinkingIntegral :
    oneZeroFamily_prepWitness.extension typeSelfLinkingIntegral = 4 * π := by
  have hneg : resolutionSign {Circle.exp π} = -1 := by simp [resolutionSign]
  have hpos : resolutionSign ∅ = 1 := by simp [resolutionSign]
  have e0 : selfLinkingIntegral (resolutionKnot ∅) = 0 :=
    ParametrizedKnot.limPushLinking_eq_zero_of_circle (fun _ => rfl) fun z => by
      simp only [resolutionKnot, framedCircle, frameField, hpos]
      norm_num
  have e1 : selfLinkingIntegral (resolutionKnot {Circle.exp π}) = -(4 * π) :=
    ParametrizedKnot.limPushLinking_eq_of_circle (fun _ => rfl) fun z => by
      simp only [resolutionKnot, framedCircle, frameField, hneg]
      norm_num
  rw [extension_of_zero oneZeroFamily_prepWitness _ rfl (Circle.exp π) rfl]
  change selfLinkingIntegral (resolutionKnot ∅) -
    selfLinkingIntegral (resolutionKnot {Circle.exp π}) = 4 * π
  rw [e0, e1]
  ring

/-- The self-linking integral is not an invariant of order `0`: its extension to a framed knot with
one framing zero does not vanish. -/
theorem not_isVassilievOfOrder_zero :
    ¬ FramedKnotType.IsVassilievOfOrder typeSelfLinkingIntegral 0 := by
  intro h
  have e := h singularCircle oneZeroFamily_prepWitness (by
    change 0 < (∅ : Finset (EuclideanSpace ℝ (Fin 3))).card + ({Circle.exp π} : Finset Circle).card
    simp)
  rw [extension_typeSelfLinkingIntegral] at e
  linarith [pi_pos]

/-- The self-linking integral is an invariant of order at most `1`: its extension to a singular
framed knot with at least two singularities (double points and zeros of the framing) vanishes,
whatever the family of resolutions. Changing one crossing or resolving one framing zero changes the
self-linking number by an amount that does not depend on the other singularities
(`SelfLinkingOrder.sum_limPushLinking_eq_zero`). -/
theorem isVassilievOfOrder_one : FramedKnotType.IsVassilievOfOrder typeSelfLinkingIntegral 1 := by
  intro K ρ hcard
  exact SelfLinkingOrder.sum_limPushLinking_eq_zero K ρ.coe_doubles ρ.coe_zeros
    (fun N W => (ρ.resolution N W).toParametrizedKnot) (fun N W => (ρ.resolution N W).frame)
    (fun N W => (ρ.resolution N W).frame_contDiff) (fun N W => (ρ.resolution N W).frame_normal)
    (fun N hN W hW => (ρ.isResolution N hN W hW).1)
    (fun N hN W hW a b hne heq =>
      ⟨fun h => sign_eq_neg_one_iff.1 (((ρ.isResolution N hN W hW).2.1 a b hne heq).trans
          (if_pos (Finset.mem_coe.2 h))),
        fun h => sign_eq_one_iff.1 (((ρ.isResolution N hN W hW).2.1 a b hne heq).trans
          (if_neg fun h' => h (Finset.mem_coe.1 h')))⟩)
    (fun N hN W hW t ht =>
      ⟨fun h => sign_eq_one_iff.1 (((ρ.isResolution N hN W hW).2.2 t ht).trans
          (if_pos (Finset.mem_coe.2 h))),
        fun h => sign_eq_neg_one_iff.1 (((ρ.isResolution N hN W hW).2.2 t ht).trans
          (if_neg fun h' => h (Finset.mem_coe.1 h')))⟩)
    hcard

/-- The self-linking integral lies in the first step of the filtration by the order. -/
theorem typeSelfLinkingIntegral_mem_vassilievFiltration_one :
    typeSelfLinkingIntegral ∈ FramedKnotType.vassilievFiltration ℝ 1 :=
  isVassilievOfOrder_one

/-- The self-linking integral does not lie in step `0` of the filtration by the order. -/
theorem typeSelfLinkingIntegral_notMem_vassilievFiltration_zero :
    typeSelfLinkingIntegral ∉ FramedKnotType.vassilievFiltration ℝ 0 :=
  not_isVassilievOfOrder_zero

/-- Step `0` of the filtration by the order is strictly smaller than step `1`: the self-linking
integral is of order at most `1` and not of order `0`. -/
theorem vassilievFiltration_zero_lt_one :
    FramedKnotType.vassilievFiltration ℝ 0 < FramedKnotType.vassilievFiltration ℝ 1 :=
  lt_of_le_of_ne (vassilievFiltration_le_succ 0) fun h =>
    typeSelfLinkingIntegral_notMem_vassilievFiltration_zero
      (h ▸ typeSelfLinkingIntegral_mem_vassilievFiltration_one)

end OrderLinkingSanity

namespace OrderUniqueSanity

open Real OrderSanity.PrepWitness OrderLinkingSanity OrderFurtherSanity

variable {K : SingularFramedKnot}

/-- Two framed knots that resolve a singular framed knot with the same signs have the same framed
knot type: the signs at the singularities determine the resolution up to isotopy
(`SelfLinkingOrder.mk_eq_of_isResolution`: both are moved towards the singular knot along their
straight paths, and close to it the two displacements are joined by their convex combinations). -/
theorem mk_eq_of_isResolution {N : Set (EuclideanSpace ℝ (Fin 3))} {W : Set Circle}
    {L L' : FramedKnot} (h : K.IsResolution N W L) (h' : K.IsResolution N W L') :
    (Quot.mk FramedKnot.Isotopic L : FramedKnotType) = Quot.mk FramedKnot.Isotopic L' :=
  SelfLinkingOrder.mk_eq_of_isResolution h h'

/-- Two families of resolutions of a singular framed knot list the same double points. -/
theorem doubles_eq (ρ₁ ρ₂ : K.Resolutions) : ρ₁.doubles = ρ₂.doubles :=
  Finset.coe_injective (ρ₁.coe_doubles.trans ρ₂.coe_doubles.symm)

/-- Two families of resolutions of a singular framed knot list the same framing zeros. -/
theorem zeros_eq (ρ₁ ρ₂ : K.Resolutions) : ρ₁.zeros = ρ₂.zeros :=
  Finset.coe_injective (ρ₁.coe_zeros.trans ρ₂.coe_zeros.symm)

/-- The resolutions with the same signs in two families of resolutions of a singular framed knot
have the same framed knot type. -/
theorem mk_resolution_eq (ρ₁ ρ₂ : K.Resolutions) {N : Finset (EuclideanSpace ℝ (Fin 3))}
    (hN : N ⊆ ρ₁.doubles) {W : Finset Circle} (hW : W ⊆ ρ₁.zeros) :
    (Quot.mk FramedKnot.Isotopic (ρ₁.resolution N W) : FramedKnotType) =
      Quot.mk FramedKnot.Isotopic (ρ₂.resolution N W) :=
  SelfLinkingOrder.mk_eq_of_isResolution (ρ₁.isResolution N hN W hW)
    (ρ₂.isResolution N (doubles_eq ρ₁ ρ₂ ▸ hN) W (zeros_eq ρ₁ ρ₂ ▸ hW))

/-- The extension of an invariant to a singular framed knot does not depend on the family of
resolutions: any two families give the same alternating sum. -/
theorem extension_eq (ρ₁ ρ₂ : K.Resolutions) {R : Type*} [CommRing R] (v : FramedKnotType → R) :
    ρ₁.extension v = ρ₂.extension v := by
  rw [SingularFramedKnot.Resolutions.extension, SingularFramedKnot.Resolutions.extension,
    ← doubles_eq ρ₁ ρ₂, ← zeros_eq ρ₁ ρ₂]
  refine Finset.sum_congr rfl fun N hN => Finset.sum_congr rfl fun W hW => ?_
  rw [mk_resolution_eq ρ₁ ρ₂ (Finset.mem_powerset.1 hN) (Finset.mem_powerset.1 hW)]

/-- Whatever the family of resolutions of the plane circle with one framing zero, the extension of
the self-linking integral to it is `4π`: resolving the zero positively rather than negatively
raises the self-linking number by `1`. -/
theorem extension_typeSelfLinkingIntegral_eq (ρ : singularCircle.Resolutions) :
    ρ.extension typeSelfLinkingIntegral = 4 * π :=
  (extension_eq ρ oneZeroFamily_prepWitness typeSelfLinkingIntegral).trans
    extension_typeSelfLinkingIntegral

/-- Which lifts of the figure-eight resolve its double point negatively: `eightKnot δ c` resolves
the double point of `eightSingular` negatively exactly when `δ < 0`, that is when the branch
through `t = 0`, which runs north-east, passes below the branch through `t = π`, which runs
north-west: a negative crossing. -/
theorem mem_iff_of_isResolution_eightKnot {N : Set (EuclideanSpace ℝ (Fin 3))} {W : Set Circle}
    {δ c : ℝ} (hδ : δ ≠ 0) (hc : c ^ 2 ≠ 1)
    (h : eightSingular.IsResolution N W (eightKnot δ c hδ hc)) :
    (0 : EuclideanSpace ℝ (Fin 3)) ∈ N ↔ δ < 0 := by
  have hK : eightSingular.toFun = eightCurve 0 := rfl
  have hL : (eightKnot δ c hδ hc).toFun = eightCurve δ := rfl
  have h0 : eightCurve 0 (Circle.exp 0) = 0 :=
    (eightCurve_zero_eq_zero_iff _).2 (by rw [im_exp, sin_zero])
  have hπ : eightCurve 0 (Circle.exp π) = 0 :=
    (eightCurve_zero_eq_zero_iff _).2 (by rw [im_exp, sin_pi])
  have hne : Circle.exp 0 ≠ Circle.exp π := by
    rw [Circle.exp_zero]
    exact one_ne_exp_pi
  have key := h.2.1 0 π hne (by rw [hK, h0, hπ])
  have hdet : Matrix.det (Matrix.of
      ![WithLp.ofLp (deriv (fun t => eightSingular.toFun (Circle.exp t)) 0),
        WithLp.ofLp (deriv (fun t => eightSingular.toFun (Circle.exp t)) π),
        WithLp.ofLp ((eightKnot δ c hδ hc).toFun (Circle.exp 0) -
          (eightKnot δ c hδ hc).toFun (Circle.exp π))]) = 4 * δ := by
    simp only [hK, hL]
    rw [(eightCurve_hasDerivAt 0 0).deriv, (eightCurve_hasDerivAt 0 π).deriv, eightCurve_exp,
      eightCurve_exp]
    simp [Matrix.det_fin_three]
    ring
  rw [hdet, hK, h0] at key
  constructor
  · intro hN
    rw [if_pos hN] at key
    linarith [sign_eq_neg_one_iff.1 key]
  · intro hlt
    by_contra hN
    rw [if_neg hN] at key
    linarith [sign_eq_one_iff.1 key]

/-- Which lifts of the figure-eight resolve its framing zero positively: `eightKnot δ c` resolves
the framing zero of `eightSingular` positively exactly when `c < 1`. -/
theorem mem_iff_of_isResolution_eightKnot_zero {N : Set (EuclideanSpace ℝ (Fin 3))}
    {W : Set Circle} {δ c : ℝ} (hδ : δ ≠ 0) (hc : c ^ 2 ≠ 1)
    (h : eightSingular.IsResolution N W (eightKnot δ c hδ hc)) :
    Circle.exp (-(π / 2)) ∈ W ↔ c < 1 := by
  have hK : eightSingular.toFun = eightCurve 0 := rfl
  have hKf : eightSingular.frame.toFun = eightFrame 0 1 := rfl
  have hLf : (eightKnot δ c hδ hc).frame = eightFrame δ c := rfl
  have hz : eightFrame 0 1 (Circle.exp (-(π / 2))) = 0 := (eightFrame_one_eq_zero_iff 0 _).2 rfl
  have key := h.2.2 (-(π / 2)) (by rw [hKf, hz])
  have hdet : Matrix.det (Matrix.of
      ![WithLp.ofLp (deriv (fun t => eightSingular.toFun (Circle.exp t)) (-(π / 2))),
        WithLp.ofLp (deriv (fun t => eightSingular.frame.toFun (Circle.exp t)) (-(π / 2))),
        WithLp.ofLp ((eightKnot δ c hδ hc).frame (Circle.exp (-(π / 2))))]) = 1 - c := by
    simp only [hK, hKf, hLf]
    rw [(eightCurve_hasDerivAt 0 _).deriv, (eightFrame_hasDerivAt 0 1 _).deriv, eightFrame_exp]
    simp [Matrix.det_fin_three]
    ring
  rw [hdet] at key
  have hc1 : c ≠ 1 := fun h1 => hc (by rw [h1, one_pow])
  constructor
  · intro hW
    rw [if_pos hW] at key
    linarith [sign_eq_one_iff.1 key]
  · intro hlt
    by_contra hW
    rw [if_neg hW] at key
    linarith [sign_eq_neg_one_iff.1 key]

end OrderUniqueSanity
