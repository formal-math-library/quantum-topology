import Canon.Topology.ThreeManifold.QuantumInvariant.SpinNetwork
import Canon.Topology.ThreeManifold.QuantumInvariant.SpinNetwork.Sanity
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

noncomputable section

namespace QT.Witnesses.Topology.ThreeManifold.QuantumInvariant.SpinNetwork

open QuantumGroup QuantumGroup.SpinNetworkSanity

/-- The first fold of a half-band. -/
def foldA (t s : ℝ) : ℝ := max 0 (1 - 2 * s - t)

/-- The second fold of a half-band. -/
def foldB (t s : ℝ) : ℝ := max 0 (2 * s - 1 - t)

/-- The half-band of dart `h` at length `t` and width `s`, as a map `ℝ² → ℝ²`. -/
def bandXY (h : Fin 6) (t s : ℝ) : ℝ × ℝ :=
  (![-1, -1, -1, 1, 1, 1] h + ![2, 2, 2, -2, -2, -2] h * s + ![0, -5, 5, 0, 5, -5] h * t +
      ![0, 1, 2, 0, -1, -2] h * foldA t s + ![0, -2, -1, 0, 2, 1] h * foldB t s,
    ![0, 0, 0, 6, 6, 6] h + ![3, 3, 3, -3, -3, -3] h * t +
      ![1, -1, 1, -1, 1, -1] h * foldA t s + ![1, 1, -1, -1, -1, 1] h * foldB t s)

/-- The edge involution of the theta graph. -/
def ei : Fin 6 → Fin 6 := ![3, 5, 4, 0, 2, 1]

/-- The rotation of the theta graph. -/
def ro : Fin 6 → Fin 6 := ![1, 2, 0, 4, 5, 3]

theorem fold_cases {t s : ℝ} (ht : 0 ≤ t) :
    (0 ≤ 1 - 2 * s - t ∧ foldA t s = 1 - 2 * s - t ∧ foldB t s = 0) ∨
    (0 ≤ 2 * s - 1 - t ∧ foldA t s = 0 ∧ foldB t s = 2 * s - 1 - t) ∨
    (1 - 2 * s - t ≤ 0 ∧ 2 * s - 1 - t ≤ 0 ∧ foldA t s = 0 ∧ foldB t s = 0) := by
  unfold foldA foldB
  rcases le_total 0 (1 - 2 * s - t) with h1 | h1
  · left; exact ⟨h1, max_eq_right h1, max_eq_left (by linarith)⟩
  · rcases le_total 0 (2 * s - 1 - t) with h2 | h2
    · right; left; exact ⟨h2, max_eq_left h1, max_eq_right h2⟩
    · right; right; exact ⟨h1, h2, max_eq_left h1, max_eq_left h2⟩

/-- The conclusion of the gluing law, over the reals. -/
def Glued (h h' : Fin 6) (t s t' s' : ℝ) : Prop :=
  (h = h' ∧ t = t' ∧ s = s') ∨ (h' = ei h ∧ t = 1 ∧ t' = 1 ∧ s' = 1 - s) ∨
    (t = 0 ∧ t' = 0 ∧ s' = 1 - s ∧ ((h' = ro h ∧ s ≤ 1 / 2) ∨ (h = ro h' ∧ s' ≤ 1 / 2)))

/-- The gluing law for the half-bands at dart `h`, given their images agree. -/
abbrev GluedImp (h : Fin 6) : Prop :=
  ∀ (h' : Fin 6) (t s t' s' : ℝ), 0 ≤ t → t ≤ 1 → 0 ≤ s → s ≤ 1 → 0 ≤ t' → t' ≤ 1 → 0 ≤ s' →
    s' ≤ 1 → bandXY h t s = bandXY h' t' s' → Glued h h' t s t' s'

set_option maxHeartbeats 8000000 in
/-- The gluing law for every dart: case split on the two folds of each point and on `h'`. -/
theorem gluedImp (h : Fin 6) : GluedImp h := by
  intro h' t s t' s' ht ht1 hs hs1 ht' ht1' hs' hs1' heq
  rw [bandXY, bandXY, Prod.mk.injEq] at heq
  obtain ⟨ex, ey⟩ := heq
  unfold Glued
  rcases fold_cases (s := s) ht with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a0, a2, a3⟩ <;>
  rcases fold_cases (s := s') ht' with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ | ⟨b1, b0, b2, b3⟩ <;>
  rw [a2, a3, b2, b3] at ex ey <;>
  fin_cases h <;> fin_cases h' <;>
  simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, mul_zero,
    add_zero] at ex ey <;>
  first
    | (exfalso; linarith)
    | exact Or.inl ⟨by decide, by linarith, by linarith⟩
    | exact Or.inr (Or.inl ⟨by decide, by linarith, by linarith, by linarith⟩)
    | exact Or.inr (Or.inr ⟨by linarith, by linarith, by linarith,
        Or.inl ⟨by decide, by linarith⟩⟩)
    | exact Or.inr (Or.inr ⟨by linarith, by linarith, by linarith,
        Or.inr ⟨by decide, by linarith⟩⟩)

/-- The midpoint gluing: the far ends of the two half-bands of an edge agree, reversed. -/
theorem bandXY_edge (h : Fin 6) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    bandXY h 1 s = bandXY (ei h) 1 (1 - s) := by
  have a1 : foldA 1 s = 0 := max_eq_left (by linarith)
  have a2 : foldB 1 s = 0 := max_eq_left (by linarith)
  have a3 : foldA 1 (1 - s) = 0 := max_eq_left (by linarith)
  have a4 : foldB 1 (1 - s) = 0 := max_eq_left (by linarith)
  fin_cases h <;>
  simp only [bandXY, ei, a1, a2, a3, a4, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val, Prod.mk.injEq] <;> constructor <;> ring

/-- The vertex gluing: the lower half of the vertex end of `h` is the upper half of that of the
next dart. -/
theorem bandXY_vertex (h : Fin 6) {s : ℝ} (hs1 : s ≤ 1 / 2) :
    bandXY h 0 s = bandXY (ro h) 0 (1 - s) := by
  have a1 : foldA 0 s = 1 - 2 * s := by
    rw [foldA, max_eq_right (by linarith)]; ring
  have a2 : foldB 0 s = 0 := max_eq_left (by linarith)
  have a3 : foldA 0 (1 - s) = 0 := max_eq_left (by linarith)
  have a4 : foldB 0 (1 - s) = 1 - 2 * s := by
    rw [foldB, max_eq_right (by linarith)]; ring
  fin_cases h <;>
  simp only [bandXY, ro, a1, a2, a3, a4, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val, Prod.mk.injEq] <;> constructor <;> ring

theorem continuous_bandXY (h : Fin 6) :
    Continuous fun x : unitInterval × unitInterval => bandXY h x.1 x.2 := by
  unfold bandXY foldA foldB; fun_prop

/-- The planar theta net with labels `(2, 2, 2)`: the theta graph with its
ribbon surface (a pair of pants) embedded in the plane by six pentagonal half-bands.
Catalogue: qt-def-spin-network-2. -/
def planarTheta : PlanarSpinNetwork (Fin 6) where
  toSpinRibbonGraph := thetaNet
  band h := ⟨fun x => bandXY h x.1 x.2, continuous_bandXY h⟩
  band_eq_iff := by
    rintro ⟨h, x⟩ ⟨h', y⟩
    have ei_eq : ∀ k, thetaNet.edgeInv k = ei k := fun _ => rfl
    have ro_eq : ∀ k, thetaNet.rotation k = ro k := fun _ => rfl
    simp only [RibbonGlued, Prod.mk.injEq, ContinuousMap.coe_mk, ei_eq, ro_eq]
    have hsym : ∀ a b : unitInterval, b = unitInterval.symm a ↔ (b : ℝ) = 1 - a := fun a b => by
      rw [Subtype.ext_iff, unitInterval.coe_symm_eq]
    have hxy : x = y ↔ (x.1 : ℝ) = y.1 ∧ (x.2 : ℝ) = y.2 := by
      rw [Prod.ext_iff, Subtype.ext_iff, Subtype.ext_iff]
    rw [hsym, hxy]
    obtain ⟨⟨t, ht, ht1⟩, ⟨s, hs, hs1⟩⟩ := x
    obtain ⟨⟨t', ht', ht1'⟩, ⟨s', hs', hs1'⟩⟩ := y
    simp only
    constructor
    · intro heq
      exact gluedImp h h' t s t' s' ht ht1 hs hs1 ht' ht1' hs' hs1' heq
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, (⟨rfl, h5⟩ | ⟨rfl, h5⟩)⟩)
      · rfl
      · exact bandXY_edge h hs hs1
      · exact bandXY_vertex h h5
      · have := bandXY_vertex h' h5
        rw [sub_sub_cancel] at this
        exact this.symm

section JonesWenzl

open Classical Matrix

/-- The crossingless matchings of `2n` points form a finite type: a matching is its pairing. -/
instance fintypeMatching (n : ℕ) : Fintype (CrossinglessMatching n) :=
  haveI : Finite (CrossinglessMatching n) :=
    Finite.of_injective CrossinglessMatching.pair fun _ _ h => CrossinglessMatching.ext h
  Fintype.ofFinite _

variable {n : ℕ}

/-- The points of the circle `x` obtained by gluing `a` to `b`. -/
def circleFiber (a b : CrossinglessMatching n) (x : Quotient (a.circles b)) :
    Finset (Fin (2 * n)) :=
  Finset.univ.filter fun i => Quotient.mk _ i = x

/-- The `2n` points are partitioned into the circles. -/
theorem sum_card_circleFiber (a b : CrossinglessMatching n) :
    ∑ x, (circleFiber a b x).card = 2 * n := by
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin (2 * n))))
    (f := fun i => Quotient.mk (a.circles b) i) (t := Finset.univ) fun _ _ => Finset.mem_univ _
  rw [Finset.card_univ, Fintype.card_fin] at h
  exact h.symm

/-- `a.pair i` lies on the circle through `i`. -/
theorem mk_pair_left (a b : CrossinglessMatching n) (i : Fin (2 * n)) :
    Quotient.mk (a.circles b) (a.pair i) = Quotient.mk _ i :=
  (Quotient.sound (show Relation.EqvGen (fun i j => a.pair i = j ∨ b.pair i = j) i (a.pair i)
    from .rel _ _ (Or.inl rfl))).symm

/-- `b.pair i` lies on the circle through `i`. -/
theorem mk_pair_right (a b : CrossinglessMatching n) (i : Fin (2 * n)) :
    Quotient.mk (a.circles b) (b.pair i) = Quotient.mk _ i :=
  (Quotient.sound (show Relation.EqvGen (fun i j => a.pair i = j ∨ b.pair i = j) i (b.pair i)
    from .rel _ _ (Or.inr rfl))).symm

/-- Each circle passes through at least two points: `i` and `a.pair i`. -/
theorem two_le_card_circleFiber (a b : CrossinglessMatching n) (i : Fin (2 * n)) :
    2 ≤ (circleFiber a b (Quotient.mk _ i)).card := by
  have hsub : ({i, a.pair i} : Finset (Fin (2 * n))) ⊆ circleFiber a b (Quotient.mk _ i) := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · simp [circleFiber]
    · rw [Finset.mem_singleton.mp hj]
      simp only [circleFiber, Finset.mem_filter, Finset.mem_univ, true_and]
      exact mk_pair_left a b i
  have := Finset.card_le_card hsub
  rwa [Finset.card_pair (a.pair_ne i).symm] at this

/-- The number of circles is the number of classes. -/
theorem numCircles_eq_card (a b : CrossinglessMatching n) :
    a.numCircles b = Fintype.card (Quotient (a.circles b)) := by
  rw [CrossinglessMatching.numCircles, Nat.card_eq_fintype_card]

/-- Twice the number of circles is at most `2n`. -/
theorem two_mul_numCircles_le (a b : CrossinglessMatching n) :
    ∑ _x : Quotient (a.circles b), 2 ≤ ∑ x, (circleFiber a b x).card :=
  Finset.sum_le_sum fun x _ => by
    induction x using Quotient.inductionOn with
    | h i => exact two_le_card_circleFiber a b i

/-- Gluing two matchings of `2n` points closes at most `n` circles. -/
theorem numCircles_le (a b : CrossinglessMatching n) : a.numCircles b ≤ n := by
  have h := two_mul_numCircles_le a b
  rw [sum_card_circleFiber, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← numCircles_eq_card] at h
  omega

/-- Gluing closes `n` circles only when the two matchings agree. -/
theorem eq_of_numCircles_eq (a b : CrossinglessMatching n) (h : a.numCircles b = n) : a = b := by
  have hs : ∑ _x : Quotient (a.circles b), 2 = ∑ x, (circleFiber a b x).card := by
    rw [sum_card_circleFiber, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      ← numCircles_eq_card, h, mul_comm]
  have hall := (Finset.sum_eq_sum_iff_of_le fun x _ => by
    induction x using Quotient.inductionOn with
    | h i => exact two_le_card_circleFiber a b i).mp hs
  apply CrossinglessMatching.ext
  funext i
  by_contra hne
  have h2 := hall (Quotient.mk _ i) (Finset.mem_univ _)
  have hsub : ({i, a.pair i, b.pair i} : Finset (Fin (2 * n))) ⊆
      circleFiber a b (Quotient.mk _ i) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    simp only [circleFiber, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hj with rfl | rfl | rfl
    · rfl
    · exact mk_pair_left a b i
    · exact mk_pair_right a b i
  have h3 : ({i, a.pair i, b.pair i} : Finset (Fin (2 * n))).card = 3 :=
    Finset.card_eq_three.mpr ⟨_, _, _, (a.pair_ne i).symm, (b.pair_ne i).symm, hne, rfl⟩
  have := Finset.card_le_card hsub
  omega

/-- Gluing a matching to itself: the circle through `i` is `{i, a.pair i}`. -/
theorem eqvGen_self (a : CrossinglessMatching n) {i j : Fin (2 * n)}
    (h : Relation.EqvGen (fun i j => a.pair i = j ∨ a.pair i = j) i j) :
    j = i ∨ j = a.pair i := by
  induction h with
  | rel x y hxy => exact Or.inr (hxy.elim Eq.symm Eq.symm)
  | refl => exact Or.inl rfl
  | symm x y _ ih =>
    rcases ih with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (a.involutive x).symm
  | trans x y z _ _ ih₁ ih₂ =>
    rcases ih₁ with rfl | rfl
    · exact ih₂
    · rcases ih₂ with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl (a.involutive x)

/-- Gluing a matching of `2n` points to itself closes `n` circles. -/
theorem numCircles_self (a : CrossinglessMatching n) : a.numCircles a = n := by
  have hle : ∀ x, (circleFiber a a x).card ≤ 2 := fun x => by
    induction x using Quotient.inductionOn with
    | h i =>
      have hsub : circleFiber a a (Quotient.mk _ i) ⊆ {i, a.pair i} := by
        intro j hj
        simp only [circleFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        rcases eqvGen_self a (Quotient.exact hj).symm with rfl | rfl <;> simp
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have hs := two_mul_numCircles_le a a
  have hs' : ∑ x, (circleFiber a a x).card ≤ ∑ _x : Quotient (a.circles a), 2 :=
    Finset.sum_le_sum fun x _ => hle x
  rw [sum_card_circleFiber, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← numCircles_eq_card] at hs hs'
  omega

/-- The rescaled trace form of `TL_n` over `ℚ[t]`: entry `t^{n - numCircles D E}` at row `E`,
column `D`. -/
def gramPoly (n : ℕ) :
    Matrix (CrossinglessMatching n) (CrossinglessMatching n) (Polynomial ℚ) :=
  fun E D => Polynomial.X ^ (n - D.numCircles E)

/-- At `t = 0` the rescaled trace form is the identity matrix. -/
theorem gramPoly_map_eval_zero (n : ℕ) :
    (gramPoly n).map (Polynomial.evalRingHom 0) = 1 := by
  ext E D
  simp only [Matrix.map_apply, gramPoly, Polynomial.coe_evalRingHom, Polynomial.eval_pow,
    Polynomial.eval_X, Matrix.one_apply]
  by_cases h : E = D
  · subst h; rw [if_pos rfl, numCircles_self, Nat.sub_self, pow_zero]
  · rw [if_neg h]
    have h1 := numCircles_le D E
    have h2 := mt (eq_of_numCircles_eq D E) (Ne.symm h)
    exact zero_pow (by omega)

/-- A polynomial matrix that is the identity at `t = 0` has nonzero determinant. -/
theorem det_ne_zero_of_map_eval_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (Polynomial ℚ)) (h : M.map (Polynomial.evalRingHom 0) = 1) : M.det ≠ 0 := by
  intro h0
  have := congrArg (Polynomial.evalRingHom 0) h0
  rw [RingHom.map_det, RingHom.mapMatrix_apply, h, det_one, map_zero] at this
  exact one_ne_zero this

/-- The variable `t` of `ℚ(t)`. -/
def tVar : RatFunc ℚ := algebraMap (Polynomial ℚ) (RatFunc ℚ) Polynomial.X

theorem tVar_ne_zero : tVar ≠ 0 := fun h =>
  Polynomial.X_ne_zero (RatFunc.algebraMap_injective ℚ (h.trans (map_zero _).symm))

/-- The rescaled trace form over `ℚ(t)`. -/
def gram (n : ℕ) : Matrix (CrossinglessMatching n) (CrossinglessMatching n) (RatFunc ℚ) :=
  (gramPoly n).map (algebraMap (Polynomial ℚ) (RatFunc ℚ))

theorem det_gram_ne_zero (n : ℕ) : (gram n).det ≠ 0 := by
  rw [gram, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  intro h
  exact det_ne_zero_of_map_eval_zero _ (gramPoly_map_eval_zero n)
    (RatFunc.algebraMap_injective ℚ (h.trans (map_zero _).symm))

/-- `δ^{numCircles D E} = t^{-n} · t^{n - numCircles D E}` at `δ = t⁻¹`. -/
theorem inv_pow_numCircles (D E : CrossinglessMatching n) :
    tVar⁻¹ ^ D.numCircles E = (tVar ^ n)⁻¹ * gram n E D := by
  have hk := numCircles_le D E
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hk
  have ht := tVar_ne_zero
  simp only [gram, gramPoly, Matrix.map_apply, map_pow]
  rw [show n - D.numCircles E = m by omega, show tVar ^ n = tVar ^ D.numCircles E * tVar ^ m by
    rw [← pow_add, ← hm]]
  change _ = _ * tVar ^ m
  rw [inv_pow]
  field_simp

/-- The Cramer vector of the identity diagram: `gram n *ᵥ v = det (gram n) • e_{id}`. -/
def cramerId (n : ℕ) : CrossinglessMatching n → RatFunc ℚ :=
  cramer (gram n) (Pi.single (CrossinglessMatching.identity n) 1)

/-- The identity entry of the Cramer vector is nonzero: it is the determinant of a polynomial
matrix that is the identity at `t = 0`. -/
theorem cramerId_identity_ne_zero (n : ℕ) :
    cramerId n (CrossinglessMatching.identity n) ≠ 0 := by
  set i := CrossinglessMatching.identity n
  have hmap : (gram n).updateCol i (Pi.single i 1) =
      ((gramPoly n).updateCol i (Pi.single i 1)).map (algebraMap (Polynomial ℚ) (RatFunc ℚ)) := by
    ext E D
    simp only [gram, Matrix.map_apply, Matrix.updateCol_apply, Pi.single_apply]
    split_ifs <;> simp
  have hev : ((gramPoly n).updateCol i (Pi.single i 1)).map (Polynomial.evalRingHom 0) = 1 := by
    ext E D
    have := congrFun (congrFun (gramPoly_map_eval_zero n) E) D
    simp only [Matrix.map_apply, Matrix.updateCol_apply, Pi.single_apply, Matrix.one_apply] at *
    split_ifs at * <;> simp_all
  rw [cramerId, cramer_apply, hmap, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  intro h
  exact det_ne_zero_of_map_eval_zero _ hev
    (RatFunc.algebraMap_injective ℚ (h.trans (map_zero _).symm))

/-- The Jones–Wenzl projectors `f_n` over `ℚ(t)` at the generic loop value `δ = t⁻¹`: the
coefficient of `D` in `f_n` is the Cramer vector of the trace form for the identity column,
normalised to `1` on the identity diagram. Every `TL_n` trace form is nondegenerate since
`tⁿ δ^{numCircles}` is the identity at `t = 0`.
See more: ohtsuki-problems-invariants, §12.6, Remark (J. Roberts), p. 540. -/
def jonesWenzlRatFunc : JonesWenzlSystem (RatFunc ℚ) tVar⁻¹ where
  coeff n D := (cramerId n (CrossinglessMatching.identity n))⁻¹ * cramerId n D
  coeff_identity n := inv_mul_cancel₀ (cramerId_identity_ne_zero n)
  trace_eq_zero n E hE := by
    rw [finsum_eq_sum_of_fintype]
    have hmv := congrFun (mulVec_cramer (gram n)
      (Pi.single (CrossinglessMatching.identity n) 1)) E
    simp only [mulVec, dotProduct, Pi.smul_apply, Pi.single_apply, if_neg hE, smul_zero]
      at hmv
    calc ∑ D, (cramerId n (CrossinglessMatching.identity n))⁻¹ * cramerId n D *
          tVar⁻¹ ^ D.numCircles E
        = (tVar ^ n)⁻¹ * (cramerId n (CrossinglessMatching.identity n))⁻¹ *
          ∑ D, gram n E D * cramer (gram n) (Pi.single (CrossinglessMatching.identity n) 1) D := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun D _ => ?_
          rw [inv_pow_numCircles, cramerId]
          ring
      _ = 0 := by rw [hmv, mul_zero]
  trace_nondegenerate n c hc := by
    refine eq_zero_of_mulVec_eq_zero (det_gram_ne_zero n) (funext fun E => ?_)
    have h := hc E
    rw [finsum_eq_sum_of_fintype] at h
    have ht := pow_ne_zero n tVar_ne_zero
    simp only [mulVec, dotProduct, Pi.zero_apply]
    calc ∑ D, gram n E D * c D = tVar ^ n * ∑ D, c D * tVar⁻¹ ^ D.numCircles E := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun D _ => ?_
          rw [inv_pow_numCircles]
          field_simp
      _ = 0 := by rw [h, mul_zero]

end JonesWenzl

end QT.Witnesses.Topology.ThreeManifold.QuantumInvariant.SpinNetwork
