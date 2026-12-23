import Canon.Skein.TemperleyLieb.LinkState
import Canon.Lemmas.Planar.MultiplicationJoins
import Canon.Lemmas.Planar.NetworkUnion
import Canon.Lemmas.Planar.RoundNetwork
import Canon.Lemmas.Planar.ThreeBoxNetwork
import Canon.Skein.Planar.Examples.Sanity
import Mathlib.Algebra.Star.Prod
import Mathlib.Analysis.Complex.Order
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity

/-!
# Tests for normalised faithful traces and for the partition function of circles with `1`-boxes

`NormalizedFaithfulTrace A` is a faithful positive trace `TR` on a finite-dimensional
`*`-algebra `A` over `ℂ` with `TR 1 = 1`.  The tests

* derive the properties that such a functional has: its values on scalars, on commutators and on
  conjugates, strict positivity on `a* a` for `a ≠ 0`, and compatibility with the involutions;
* determine all of them on `ℂ` (the identity), on `ℂ × ℂ` (the weights `t, 1 - t` with
  `0 < t < 1`, so that a weight `0` or a negative weight is excluded) and on the matrix algebras
  (the matrix trace divided by the size, and nothing else).

For the partition function of an algebra with such a trace the tests

* read three boxes on an anticlockwise circle in the order of the circle, and separate this from
  the opposite order with `2 × 2` matrices;
* give the values `δ` of a circle without boxes and `δ TR a` of one with one box;
* evaluate the tangles whose discs close up on themselves and those with a cycle of three discs;
* show that the successor of a box is a permutation and that the value on a class is that of each
  of its tangles;
* show that the value of two networks side by side is the product of their values, and that two
  circles with the same labels count twice.
-/

namespace NormalizedTraceSanity

open scoped ComplexOrder

section General

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  [FiniteDimensional ℂ A]

/-- A normalised trace takes the scalar `c · 1` to `c`. -/
theorem map_algebraMap (TR : NormalizedFaithfulTrace A) (c : ℂ) :
    TR.toLinearMap (algebraMap ℂ A c) = c := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, TR.map_one', smul_eq_mul, mul_one]

/-- A normalised faithful trace vanishes on commutators. -/
theorem map_commutator (TR : NormalizedFaithfulTrace A) (a b : A) :
    TR.toLinearMap (a * b - b * a) = 0 := by
  rw [map_sub, TR.map_mul_comm' a b, sub_self]

/-- A trace is invariant under conjugation by a unit. -/
theorem map_units_conj (TR : NormalizedFaithfulTrace A) (u : Aˣ) (a : A) :
    TR.toLinearMap (u * a * u⁻¹) = TR.toLinearMap a := by
  rw [TR.map_mul_comm', ← mul_assoc, Units.inv_mul, one_mul]

/-- Faithfulness and positivity together: `TR (a* a) > 0` for `a ≠ 0`. -/
theorem pos_of_ne_zero (TR : NormalizedFaithfulTrace A) {a : A} (ha : a ≠ 0) :
    0 < TR.toLinearMap (star a * a) :=
  lt_of_le_of_ne (TR.nonneg' a) fun h => ha (TR.faithful' a h.symm)

/-- A positive functional is compatible with the involutions: `TR (a*)` is the complex conjugate
of `TR a`. -/
theorem map_star (TR : NormalizedFaithfulTrace A) (a : A) :
    TR.toLinearMap (star a) = star (TR.toLinearMap a) := by
  have key : ∀ x : A, (TR.toLinearMap (star x * x)).im = 0 := fun x =>
    (Complex.nonneg_iff.1 (TR.nonneg' x)).2.symm
  have h1 : star (1 + a) * (1 + a) = 1 + a + star a + star a * a := by
    rw [star_add, star_one]; noncomm_ring
  have h2 : star (1 + Complex.I • a) * (1 + Complex.I • a) =
      1 + Complex.I • a - Complex.I • star a + star a * a := by
    rw [star_add, star_one, star_smul, Complex.star_def, Complex.conj_I, add_mul, mul_add,
      mul_add, one_mul, mul_one, one_mul, smul_mul_smul_comm]
    simp only [neg_mul, Complex.I_mul_I, neg_neg, one_smul, neg_smul]
    abel
  have e1 := key (1 + a)
  have e2 := key (1 + Complex.I • a)
  have e3 := key a
  rw [h1] at e1
  rw [h2] at e2
  simp only [map_add, map_sub, map_smul, TR.map_one', Complex.add_im, Complex.sub_im,
    Complex.one_im, smul_eq_mul, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
    zero_add, e3, add_zero] at e1 e2
  apply Complex.ext
  · rw [Complex.star_def, Complex.conj_re]; linarith
  · rw [Complex.star_def, Complex.conj_im]; linarith

/-- An algebra with a normalised trace is not the zero algebra. -/
theorem nontrivial_of (TR : NormalizedFaithfulTrace A) : Nontrivial A := by
  refine ⟨⟨1, 0, fun h => ?_⟩⟩
  have h1 := TR.map_one'
  rw [h, map_zero] at h1
  exact zero_ne_one h1

end General


/-! ### The complex numbers -/

/-- The identity of `ℂ` is a normalised faithful trace. -/
theorem nonempty_complex : Nonempty (NormalizedFaithfulTrace ℂ) :=
  ⟨{  toLinearMap := LinearMap.id
      map_one' := rfl
      map_mul_comm' := fun a b => mul_comm a b
      nonneg' := fun a => star_mul_self_nonneg a
      faithful' := fun a h => by
        have h' : star a * a = 0 := h
        rcases mul_eq_zero.1 h' with h0 | h0
        · exact star_eq_zero.1 h0
        · exact h0 }⟩

/-- On `ℂ` the identity is the only one. -/
theorem eq_self_complex (TR : NormalizedFaithfulTrace ℂ) (z : ℂ) : TR.toLinearMap z = z :=
  map_algebraMap TR z

/-! ### Two summands: a family of traces, and functionals that are not faithful -/

/-- On `ℂ × ℂ` the functional `(a, b) ↦ t a + (1 - t) b` is a normalised faithful trace
exactly for `0 < t < 1`: the trace is not unique, and the weights `t = 0` and `t = 1`, which
forget a summand, are excluded by faithfulness, as are the negative weights by positivity. -/
theorem exists_prod_iff (t : ℝ) :
    (∃ TR : NormalizedFaithfulTrace (ℂ × ℂ), ∀ x : ℂ × ℂ,
      TR.toLinearMap x = t * x.1 + (1 - t) * x.2) ↔ 0 < t ∧ t < 1 := by
  constructor
  · rintro ⟨TR, hTR⟩
    have h1 := pos_of_ne_zero TR (a := ((1 : ℂ), (0 : ℂ))) (by simp)
    have h2 := pos_of_ne_zero TR (a := ((0 : ℂ), (1 : ℂ))) (by simp)
    rw [hTR] at h1 h2
    simp only [Prod.fst_mul, Prod.snd_mul, Prod.fst_star, Prod.snd_star, star_one, star_zero,
      mul_one, mul_zero, add_zero, zero_add] at h1 h2
    have h2' : (0 : ℂ) < ((1 - t : ℝ) : ℂ) := by
      rw [Complex.ofReal_sub, Complex.ofReal_one]; exact h2
    exact ⟨Complex.zero_lt_real.1 h1, by have := Complex.zero_lt_real.1 h2'; linarith⟩
  · rintro ⟨h0, h1⟩
    have hval : ∀ a : ℂ × ℂ, (t : ℂ) * (star a * a).1 + (1 - t) * (star a * a).2 =
        ((t * Complex.normSq a.1 + (1 - t) * Complex.normSq a.2 : ℝ) : ℂ) := fun a => by
      rw [Prod.fst_mul, Prod.snd_mul, Prod.fst_star, Prod.snd_star, Complex.star_def,
        ← Complex.normSq_eq_conj_mul_self, ← Complex.normSq_eq_conj_mul_self]
      push_cast
      ring
    refine ⟨{ toLinearMap := (t : ℂ) • LinearMap.fst ℂ ℂ ℂ + (1 - t : ℂ) • LinearMap.snd ℂ ℂ ℂ
              map_one' := ?_
              map_mul_comm' := ?_
              nonneg' := ?_
              faithful' := ?_ }, fun x => rfl⟩
    · show (t : ℂ) * 1 + (1 - t) * 1 = 1
      ring
    · intro a b
      show (t : ℂ) * (a * b).1 + (1 - t) * (a * b).2 = t * (b * a).1 + (1 - t) * (b * a).2
      rw [mul_comm a b]
    · intro a
      show (0 : ℂ) ≤ t * (star a * a).1 + (1 - t) * (star a * a).2
      rw [hval, Complex.zero_le_real]
      have := Complex.normSq_nonneg a.1
      have := Complex.normSq_nonneg a.2
      nlinarith
    · intro a ha
      have ha' : (t : ℂ) * (star a * a).1 + (1 - t) * (star a * a).2 = 0 := ha
      rw [hval, Complex.ofReal_eq_zero] at ha'
      have n1 := Complex.normSq_nonneg a.1
      have n2 := Complex.normSq_nonneg a.2
      have e1 : Complex.normSq a.1 = 0 := by nlinarith
      have e2 : Complex.normSq a.2 = 0 := by nlinarith
      exact Prod.ext (Complex.normSq_eq_zero.1 e1) (Complex.normSq_eq_zero.1 e2)

/-! ### Matrix algebras: the normalised trace is unique -/

/-- On the `n × n` complex matrices a normalised faithful trace is the matrix trace divided by
`n`: a trace kills the off-diagonal matrix units and takes one value on the diagonal ones. -/
theorem eq_trace_div {n : ℕ} (TR : NormalizedFaithfulTrace (Matrix (Fin n) (Fin n) ℂ))
    (a : Matrix (Fin n) (Fin n) ℂ) : TR.toLinearMap a = a.trace / n := by
  have hoff : ∀ i j : Fin n, i ≠ j → ∀ c : ℂ, TR.toLinearMap (Matrix.single i j c) = 0 :=
    fun i j hij c => by
      have h := TR.map_mul_comm' (Matrix.single i i 1) (Matrix.single i j c)
      rwa [Matrix.single_mul_single_same, one_mul,
        Matrix.single_mul_single_of_ne _ _ _ _ (Ne.symm hij), map_zero] at h
  have hdiag : ∀ i j : Fin n, TR.toLinearMap (Matrix.single i i 1) =
      TR.toLinearMap (Matrix.single j j 1) := fun i j => by
    have h := TR.map_mul_comm' (Matrix.single i j 1) (Matrix.single j i 1)
    rwa [Matrix.single_mul_single_same, Matrix.single_mul_single_same, one_mul] at h
  have hsum : ∀ b : Matrix (Fin n) (Fin n) ℂ,
      TR.toLinearMap b = ∑ i, b i i * TR.toLinearMap (Matrix.single i i 1) := fun b => by
    conv_lhs => rw [Matrix.matrix_eq_sum_single b]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum, Finset.sum_eq_single i (fun j _ hji => hoff i j (Ne.symm hji) _)
      (fun h => absurd (Finset.mem_univ i) h)]
    have hs : Matrix.single i i (b i i) = b i i • Matrix.single i i (1 : ℂ) := by
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    rw [hs, map_smul, smul_eq_mul]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Subsingleton.elim a 0, map_zero, Matrix.trace_zero, zero_div]
  · have i₀ : Fin n := ⟨0, hn⟩
    have h1 := hsum 1
    rw [TR.map_one', Finset.sum_congr rfl fun i _ => by
      rw [Matrix.one_apply_eq, one_mul, hdiag i i₀], Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at h1
    have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    rw [hsum a, Finset.sum_congr rfl fun i _ => by rw [hdiag i i₀], ← Finset.sum_mul,
      Matrix.trace, eq_div_iff hn']
    simp only [Matrix.diag_apply]
    rw [mul_assoc, mul_comm _ (n : ℂ), ← h1, mul_one]

/-- The matrix trace divided by `n` is a normalised faithful trace on the `n × n` matrices. -/
theorem exists_matrix (n : ℕ) [NeZero n] :
    ∃ TR : NormalizedFaithfulTrace (Matrix (Fin n) (Fin n) ℂ),
      ∀ a : Matrix (Fin n) (Fin n) ℂ, TR.toLinearMap a = a.trace / n := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have hn0 : (0 : ℂ) ≤ (n : ℂ)⁻¹ := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.zero_le_real]
    positivity
  refine ⟨{ toLinearMap := (n : ℂ)⁻¹ • Matrix.traceLinearMap (Fin n) ℂ ℂ
            map_one' := ?_
            map_mul_comm' := ?_
            nonneg' := ?_
            faithful' := ?_ }, fun a => ?_⟩
  · show (n : ℂ)⁻¹ * Matrix.trace (1 : Matrix (Fin n) (Fin n) ℂ) = 1
    rw [Matrix.trace_one, Fintype.card_fin, inv_mul_cancel₀ hn]
  · intro a b
    show (n : ℂ)⁻¹ * (a * b).trace = (n : ℂ)⁻¹ * (b * a).trace
    rw [Matrix.trace_mul_comm]
  · intro a
    show (0 : ℂ) ≤ (n : ℂ)⁻¹ * (star a * a).trace
    rw [Matrix.star_eq_conjTranspose]
    exact mul_nonneg hn0 (Matrix.posSemidef_conjTranspose_mul_self a).trace_nonneg
  · intro a ha
    have ha' : (n : ℂ)⁻¹ * (star a * a).trace = 0 := ha
    rw [Matrix.star_eq_conjTranspose] at ha'
    exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.1
      ((mul_eq_zero.1 ha').resolve_left (inv_ne_zero hn))
  · show (n : ℂ)⁻¹ * a.trace = a.trace / n
    rw [div_eq_inv_mul]

/-- The matrix trace itself is not normalised for `n = 2`. -/
theorem not_exists_matrix_trace :
    ¬ ∃ TR : NormalizedFaithfulTrace (Matrix (Fin 2) (Fin 2) ℂ),
      ∀ a : Matrix (Fin 2) (Fin 2) ℂ, TR.toLinearMap a = a.trace := by
  rintro ⟨TR, hTR⟩
  have h := hTR 1
  rw [TR.map_one', Matrix.trace_one, Fintype.card_fin] at h
  norm_num at h

end NormalizedTraceSanity

namespace OneBoxPartitionSanity

open scoped ComplexOrder
open PlanarAlgebra Set

universe u

/-! ### The order of the boxes on a circle -/

/-- The successor of a box is the box at the other end of its outgoing arc. -/
theorem boxAbove_eq (N : PlanarNetwork) (i j : Fin N.b) (a : Fin N.curves.m)
    (p : Fin (2 * N.size i)) (hp : (p : ℕ) = 0) (q : Fin (2 * N.size j)) (hq : (q : ℕ) = 1)
    (h₀ : N.curves.endpoint (a, false) = N.chart i (standardBoxMark _ p))
    (h₁ : N.curves.endpoint (a, true) = N.chart j (standardBoxMark _ q)) :
    N.boxAbove i = j := by
  have hex : ∃ (j : Fin N.b) (a : Fin N.curves.m),
      (∃ p : Fin (2 * N.size i), (p : ℕ) = 0 ∧
        N.curves.endpoint (a, false) = N.chart i (standardBoxMark _ p)) ∧
      ∃ q : Fin (2 * N.size j), (q : ℕ) = 1 ∧
        N.curves.endpoint (a, true) = N.chart j (standardBoxMark _ q) :=
    ⟨j, a, ⟨p, hp, h₀⟩, q, hq, h₁⟩
  obtain ⟨a', ⟨p', hp', h₀'⟩, q', hq', h₁'⟩ := hex.choose_spec
  obtain rfl : p' = p := Fin.ext (hp'.trans hp.symm)
  obtain rfl : a' = a :=
    congrArg Prod.fst (N.ends.injOn (mem_univ _) (mem_univ _) (h₀'.trans h₀.symm))
  have hmem : ∀ (k : Fin N.b) (r : Fin (2 * N.size k)),
      N.chart k (standardBoxMark _ r) ∈ N.chart k '' standardBox (N.size k) :=
    fun k r => mem_image_of_mem _ (PlanarAlgebra.standardBoxMark_mem _ r)
  rw [PlanarNetwork.boxAbove, dif_pos hex]
  by_contra hne
  exact Set.disjoint_left.1 (N.disjoint hne) (hmem hex.choose q')
    ((h₁'.symm.trans h₁) ▸ hmem j q)

/-- Out of the first marked point of a `1`-box an arc leads into the second one of its
successor. -/
theorem exists_arc_boxAbove (N : PlanarNetwork) (hN : ∀ i, N.size i = 1) (i : Fin N.b) :
    ∃ (a : Fin N.curves.m) (q : Fin (2 * N.size (N.boxAbove i))), (q : ℕ) = 1 ∧
      N.curves.endpoint (a, false) =
        N.chart i (standardBoxMark _ (⟨0, by rw [hN i]; norm_num⟩ : Fin (2 * N.size i))) ∧
      N.curves.endpoint (a, true) = N.chart (N.boxAbove i) (standardBoxMark _ q) := by
  have h2 : 0 < 2 * N.size i := by rw [hN i]; norm_num
  obtain ⟨⟨a, b⟩, -, ha⟩ := N.ends.surjOn ⟨i, ⟨0, h2⟩, rfl⟩
  cases b
  · obtain ⟨j, q, hj⟩ := N.ends.mapsTo (mem_univ (a, true))
    have hq : (q : ℕ) = 1 := by
      have hlt : (q : ℕ) < 2 * N.size j := q.isLt
      have hs := hN j
      by_contra hne
      exact N.exits a j q ⟨0, by omega⟩ hj.symm
    have he := boxAbove_eq N i j a ⟨0, h2⟩ rfl q hq ha hj.symm
    subst he
    exact ⟨a, q, hq, ha, hj.symm⟩
  · exact absurd ha (N.exits a i ⟨0, h2⟩ ⟨0, rfl⟩)

/-- A similarity keeps the successor of every `1`-box. -/
theorem boxAbove_similar (N : PlanarNetwork) (hN : ∀ i, N.size i = 1) (c v : ℂ) (hc : c ≠ 0)
    (i : Fin N.b) : (N.similar c v hc).boxAbove i = N.boxAbove i := by
  obtain ⟨a, q, hq, ha, hb⟩ := exists_arc_boxAbove N hN i
  exact boxAbove_eq (N.similar c v hc) i (N.boxAbove i) a
    (⟨0, by rw [hN i]; norm_num⟩ : Fin (2 * N.size i)) rfl q hq
    ((N.curves.similar_endpoint (a, false)).trans (congrArg (similarity c v hc) ha))
    ((N.curves.similar_endpoint (a, true)).trans (congrArg (similarity c v hc) hb))

/-- The three boxes and their translate by `4` lie on the two sides of a line. -/
theorem apart_threeBox :
    ThreeBox.threeBoxNetwork.Apart (ThreeBox.threeBoxNetwork.similar 1 4 one_ne_zero) 2 := by
  have hc : ThreeBox.threeBoxNetwork.curves.support ⊆ {z | z.re < 2 ∧ -2 < z.re} := by
    intro z hz
    obtain ⟨s, t, -, rfl⟩ := mem_iUnion.1 hz
    rcases s with s | s
    · have h := PlanarCurve.norm_circleArc_sub 0 1 (ThreeBox.dir s + ThreeBox.half)
        (ThreeBox.sweep s) t
      rw [sub_zero, abs_one] at h
      have h' : |(ThreeBox.arc s t).re| ≤ 1 := (Complex.abs_re_le_norm _).trans h.le
      rw [abs_le] at h'
      exact ⟨show (ThreeBox.arc s t).re < 2 by linarith [h'.2],
        show -2 < (ThreeBox.arc s t).re by linarith [h'.1]⟩
    · exact s.elim0
  have hb : boxUnion ThreeBox.threeBoxNetwork.size ThreeBox.threeBoxNetwork.chart ⊆
      {z | z.re < 2 ∧ -2 < z.re} := by
    intro z hz
    obtain ⟨(k : Fin 3), hk⟩ := mem_iUnion.1 hz
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := (ThreeBox.mem_box_iff k z).1 hk
    show z.re < 2 ∧ -2 < z.re
    fin_cases k <;> simp [ThreeBox.unit, div_neg] at h1 h2 h3 h4 <;> constructor <;> linarith
  have hP : ∃ P, ThreeBox.threeBoxNetwork.curves.IsCoherent
      (boxUnion ThreeBox.threeBoxNetwork.size ThreeBox.threeBoxNetwork.chart) P ∧
      P ⊆ {z | z.re < 2 ∧ -2 < z.re} := by
    obtain ⟨P, hP, hsub⟩ := ThreeBox.exists_coherent
    exact ⟨P, hP, hsub.trans fun z hz => by
      have h := Complex.abs_re_le_norm z
      rw [Metric.mem_ball, dist_zero_right] at hz
      rw [abs_le] at h
      exact ⟨by linarith, by linarith⟩⟩
  have hsim : ∀ {X : Set ℂ}, X ⊆ {z | z.re < 2 ∧ -2 < z.re} →
      similarity 1 4 one_ne_zero '' X ⊆ rightSide 2 := by
    rintro X hX _ ⟨z, hz, rfl⟩
    show 2 < (similarity 1 4 one_ne_zero z).re
    rw [similarity_apply]
    simp
    linarith [(hX hz).2]
  refine ⟨fun z hz => (hc hz).1, fun z hz => (hb hz).1, ?_, ?_, ?_, ?_⟩
  · show (ThreeBox.threeBoxNetwork.curves.similar 1 4 one_ne_zero).support ⊆ _
    rw [CurveSystem.support_similar]
    exact hsim hc
  · show boxUnion ThreeBox.threeBoxNetwork.size (fun i =>
      (ThreeBox.threeBoxNetwork.chart i).trans (similarity 1 4 one_ne_zero)) ⊆ _
    rw [boxUnion_trans_similarity]
    exact hsim hb
  · obtain ⟨P, hP, hsub⟩ := hP
    exact ⟨P, hP, fun z hz => (hsub hz).1⟩
  · obtain ⟨P, hP, hsub⟩ := hP
    refine ⟨similarity 1 4 one_ne_zero '' P, ?_, hsim hsub⟩
    show (ThreeBox.threeBoxNetwork.curves.similar 1 4 one_ne_zero).IsCoherent
      (boxUnion ThreeBox.threeBoxNetwork.size (fun i =>
        (ThreeBox.threeBoxNetwork.chart i).trans (similarity 1 4 one_ne_zero))) _
    rw [boxUnion_trans_similarity]
    exact hP.similar

/-- In a network of `1`-boxes the successor is a permutation of the boxes. -/
theorem boxAbove_bijective (N : PlanarNetwork) (hN : ∀ i, N.size i = 1) :
    Function.Bijective N.boxAbove := by
  have key := exists_arc_boxAbove N hN
  refine Finite.injective_iff_bijective.1 fun i i' h => ?_
  obtain ⟨a, q, hq, ha, hb⟩ := key i
  obtain ⟨a', q', hq', ha', hb'⟩ := key i'
  have hqq : N.chart (N.boxAbove i') (standardBoxMark _ q') =
      N.chart (N.boxAbove i) (standardBoxMark _ q) := by
    revert q'
    rw [← h]
    intro q' hq' _
    rw [Fin.ext (hq'.trans hq.symm)]
  have haa : a = a' := congrArg Prod.fst
    (N.ends.injOn (mem_univ _) (mem_univ _) (hb.trans (hqq.symm.trans hb'.symm)))
  subst haa
  by_contra hne
  have hm : ∀ (k : Fin N.b) (h2 : 0 < 2 * N.size k),
      N.chart k (standardBoxMark _ ⟨0, h2⟩) ∈ N.chart k '' standardBox (N.size k) :=
    fun k h2 => mem_image_of_mem _ (by simp [standardBox, standardBoxMark, hN k])
  exact Set.disjoint_left.1 (N.disjoint hne) (hm i _) ((ha.symm.trans ha') ▸ hm i' _)

/-- On three boxes along a circle the successor of the box `k` is the box `k + 1`. -/
theorem boxAbove_threeBox (k : Fin 3) :
    ThreeBox.threeBoxNetwork.boxAbove k = (k + 1 : Fin 3) :=
  boxAbove_eq ThreeBox.threeBoxNetwork k (k + 1 : Fin 3) k (⟨0, Nat.two_pos⟩ : Fin (2 * 1)) rfl
    (⟨1, Nat.one_lt_two⟩ : Fin (2 * 1)) rfl
    (ThreeBox.threeBoxNetwork_arc k ⟨0, Nat.two_pos⟩ ⟨1, Nat.one_lt_two⟩ rfl rfl).1
    (ThreeBox.threeBoxNetwork_arc k ⟨0, Nat.two_pos⟩ ⟨1, Nat.one_lt_two⟩ rfl rfl).2

/-- One cycle `0 ↦ 1 ↦ 2 ↦ 0` gives the one word `a 0, a 1, a 2`. -/
theorem orbitWords_three {α : Type*} (a : Fin 3 → α) (f : Fin 3 → Fin 3) (hf : ∀ k, f k = k + 1) :
    orbitWords f a = {(([a 0, a 1, a 2] : List α) : Cycle α)} := by
  have hper : ∀ i : Fin 3, Function.minimalPeriod f i = 3 := by
    intro i
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    refine Function.minimalPeriod_eq_prime ?_ ?_
    · simp only [Function.IsPeriodicPt, Function.IsFixedPt, Function.iterate_succ,
        Function.iterate_zero, Function.comp_apply, id, hf]
      revert i
      decide
    · simp only [Function.IsFixedPt, hf]
      revert i
      decide
  have him : (Finset.univ.image fun i : Fin 3 =>
      (((List.range (Function.minimalPeriod f i)).map fun m => f^[m] i : List (Fin 3)) :
        Cycle (Fin 3))) = {(([0, 1, 2] : List (Fin 3)) : Cycle (Fin 3))} := by
    have hl : ∀ i : Fin 3, ((List.range (Function.minimalPeriod f i)).map fun m => f^[m] i) =
        [i, i + 1, i + 1 + 1] := fun i => by simp [hper, List.range_succ, hf]
    simp only [hl]
    decide
  unfold orbitWords
  rw [him, Finset.singleton_val, Multiset.map_singleton, Cycle.map_coe]
  rfl

section Values

variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  [FiniteDimensional ℂ A] (TR : NormalizedFaithfulTrace A) (δ : ℝ)

/-- Three boxes labelled `a 0`, `a 1`, `a 2` in the order of their circle have the value
`δ TR (a 0 * a 1 * a 2)`. -/
theorem partitionFunction_threeBox (a : Fin 3 → A) :
    (ThreeBox.labelled (L := PlanarAlgebraB.oneBoxLabels A) a).partitionFunction TR δ
        (fun _ => rfl) = δ * TR.toLinearMap (a 0 * a 1 * a 2) := by
  have hw := orbitWords_three a ThreeBox.threeBoxNetwork.boxAbove boxAbove_threeBox
  show networkPartitionFunction TR δ (Multiset.replicate 0 Cycle.nil +
    orbitWords ThreeBox.threeBoxNetwork.boxAbove a) = _
  erw [hw]
  simp [networkPartitionFunction, mul_assoc]

/-- A circle without boxes has the value `δ`. -/
theorem partitionFunction_circle (N : LabelledPlanarNetwork (PlanarAlgebraB.oneBoxLabels A))
    (hb : N.b = 0) (hl : N.curves.l = 1) (hN : ∀ i, N.size i = 1) :
    N.partitionFunction TR δ hN = δ := by
  have : IsEmpty (Fin N.b) := by rw [hb]; infer_instance
  have hc : N.circleData hN = {Cycle.nil} := by
    simp [LabelledPlanarNetwork.circleData, orbitWords, Finset.univ_eq_empty, hl]
  rw [LabelledPlanarNetwork.partitionFunction, hc, networkPartitionFunction,
    Multiset.card_singleton, pow_one, Multiset.map_singleton, Multiset.prod_singleton,
    ← Cycle.coe_nil, NormalizedFaithfulTrace.cyclicTrace_coe, List.prod_nil, TR.map_one', mul_one]

/-- There is such a network, so the value `δ` is taken. -/
theorem exists_partitionFunction_eq_parameter :
    ∃ (N : LabelledPlanarNetwork (PlanarAlgebraB.oneBoxLabels A)) (hN : ∀ i, N.size i = 1),
      N.partitionFunction TR δ hN = δ :=
  ⟨{ roundNetwork 0 1 (2 * Real.pi) one_pos (Or.inl rfl) with label := fun i => i.elim0 },
    fun i => i.elim0, partitionFunction_circle TR δ _ rfl rfl _⟩

/-- Two families of circles side by side: the values multiply. -/
theorem networkPartitionFunction_add (c d : Multiset (Cycle A)) :
    networkPartitionFunction TR δ (c + d) =
      networkPartitionFunction TR δ c * networkPartitionFunction TR δ d := by
  simp only [networkPartitionFunction, Multiset.card_add, Multiset.map_add, Multiset.prod_add,
    pow_add]
  ring

/-- The first letter of a cyclic word does not matter. -/
theorem cyclicTrace_rotate (a : A) (l : List A) :
    TR.cyclicTrace ((a :: l : List A) : Cycle A) = TR.toLinearMap (l.prod * a) := by
  rw [NormalizedFaithfulTrace.cyclicTrace_coe, List.prod_cons, TR.map_mul_comm']

/-- The linear partition function on the class of a tangle is the value of that tangle, whichever
tangle of the class is given. -/
theorem partitionFunctionLinear_single (T : {T : LabelledPlanarTangle
    (PlanarAlgebraB.oneBoxLabels A) // T.diagram.colour 0 = 0 ∧ (0 = 0 → ¬T.IsOuterBlack)}) :
    partitionFunctionLinear TR δ
      (MonoidAlgebra.single (Quot.mk _ T : TangleClasses (PlanarAlgebraB.oneBoxLabels A) 0) 1) =
      networkPartitionFunction TR δ T.1.circleData := by
  change Finsupp.linearCombination ℂ (classPartitionFunction TR δ)
    (Finsupp.single (Quot.mk _ T : TangleClasses (PlanarAlgebraB.oneBoxLabels A) 0) 1) = _
  exact (Finsupp.linearCombination_single ℂ (1 : ℂ)
    (Quot.mk _ T : TangleClasses (PlanarAlgebraB.oneBoxLabels A) 0)).trans (one_smul _ _)

/-- A tangle made of closed strings has the value `δ` to their number. -/
theorem partitionFunctionLinear_of_discFree
    (T : LabelledPlanarTangle (PlanarAlgebraB.oneBoxLabels A)) (hc : T.diagram.colour 0 = 0)
    (hw : ¬T.IsOuterBlack) (hn : T.diagram.n = 0) :
    partitionFunctionLinear TR δ (MonoidAlgebra.single
      (Quot.mk _ ⟨T, hc, fun _ => hw⟩ : TangleClasses (PlanarAlgebraB.oneBoxLabels A) 0) 1) =
      (δ : ℂ) ^ T.diagram.curves.l := by
  have : IsEmpty (Fin T.diagram.n) := by rw [hn]; infer_instance
  rw [partitionFunctionLinear_single]
  have hnil : TR.cyclicTrace (Cycle.nil : Cycle A) = 1 := by
    rw [← Cycle.coe_nil, NormalizedFaithfulTrace.cyclicTrace_coe, List.prod_nil, TR.map_one']
  simp [LabelledPlanarTangle.circleData, orbitWords, Finset.univ_eq_empty,
    networkPartitionFunction, hnil]

/-- The round loop has the value `δ`. -/
theorem partitionFunctionLinear_loop :
    partitionFunctionLinear TR δ (MonoidAlgebra.single (Quot.mk _
      ⟨⟨ExamplesSanity.loopTangle, fun i => i.elim0⟩, rfl,
        fun _ => ExamplesSanity.not_isOuterBlack_loopTangle⟩ :
      TangleClasses (PlanarAlgebraB.oneBoxLabels A) 0) 1) = δ := by
  refine (partitionFunctionLinear_of_discFree TR δ _ rfl
    ExamplesSanity.not_isOuterBlack_loopTangle rfl).trans ?_
  exact pow_one _

/-- The label of the one disc of the beaded loop. -/
noncomputable def beadLabelled (a : A) : LabelledPlanarTangle (PlanarAlgebraB.oneBoxLabels A) :=
  ⟨ExamplesSanity.beadTangle, fun i => match i with
    | ⟨0, _⟩ => a
    | ⟨m + 1, h⟩ => absurd h (Nat.not_lt.2 (Nat.succ_le_succ (Nat.zero_le m)))⟩

/-- A loop through one disc labelled `a` has the value `δ TR a`. -/
theorem partitionFunctionLinear_bead (a : A) :
    partitionFunctionLinear TR δ (MonoidAlgebra.single (Quot.mk _
      ⟨beadLabelled a, rfl, fun _ => ExamplesSanity.not_isOuterBlack_beadTangle⟩ :
      TangleClasses (PlanarAlgebraB.oneBoxLabels A) 0) 1) = δ * TR.toLinearMap a := by
  rw [partitionFunctionLinear_single]
  have hw : ∀ f : Fin 1 → Fin 1, orbitWords f (fun _ => a) = {(([a] : List A) : Cycle A)} := by
    intro f
    have hp : ∀ i : Fin 1, Function.minimalPeriod f i = 1 := fun i =>
      Function.minimalPeriod_eq_one_iff_isFixedPt.2 (Subsingleton.elim _ _)
    unfold orbitWords
    simp only [hp, List.range_one, List.map_singleton, Function.iterate_zero, id]
    rfl
  show networkPartitionFunction TR δ (Multiset.replicate 0 Cycle.nil +
    orbitWords (beadLabelled a).toPlanarTangle.discAbove
      fun i => oneBoxElem ((beadLabelled a).label i)) = _
  have hl : (fun i => oneBoxElem ((beadLabelled a).label i)) = fun _ : Fin 1 => a := by
    funext i
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rfl
  erw [hl, hw]
  simp [networkPartitionFunction]

/-- A tangle in which every disc is joined to itself is a family of circles through one disc each:
its value is `δ` to the number of the circles times the product of the traces, every circle being
counted, also those with equal labels. -/
theorem partitionFunctionLinear_of_self_joined
    (T : LabelledPlanarTangle (PlanarAlgebraB.oneBoxLabels A)) (hc : T.diagram.colour 0 = 0)
    (hw : ¬T.IsOuterBlack) (hs : ∀ i : Fin T.diagram.n, T.Joins i.succ 0 i.succ 1) :
    partitionFunctionLinear TR δ (MonoidAlgebra.single
      (Quot.mk _ ⟨T, hc, fun _ => hw⟩ : TangleClasses (PlanarAlgebraB.oneBoxLabels A) 0) 1) =
      (δ : ℂ) ^ (T.diagram.curves.l + T.diagram.n) *
        ∏ i, TR.toLinearMap (oneBoxElem (T.label i)) := by
  rw [partitionFunctionLinear_single]
  have hf : ∀ i, T.discAbove i = i := by
    intro i
    rw [PlanarTangle.discAbove, dif_pos ⟨i, hs i⟩]
    exact RenumberingStrings.joins_unique
      (Exists.choose_spec (⟨i, hs i⟩ : ∃ j, T.Joins i.succ 0 (Fin.succ j) 1)) (hs i)
  have hp : ∀ i, Function.minimalPeriod T.discAbove i = 1 := fun i =>
    Function.minimalPeriod_eq_one_iff_isFixedPt.2 (hf i)
  have hinj : Function.Injective fun i : Fin T.diagram.n =>
      (([i] : List (Fin T.diagram.n)) : Cycle (Fin T.diagram.n)) := fun i j h => by
    simpa using (Cycle.coe_eq_coe.1 h).mem_iff (a := i)
  have ho : orbitWords T.discAbove (fun i => oneBoxElem (T.label i)) =
      (Finset.univ : Finset (Fin T.diagram.n)).val.map fun i =>
        (([oneBoxElem (T.label i)] : List A) : Cycle A) := by
    unfold orbitWords
    simp only [hp, List.range_one, List.map_singleton, Function.iterate_zero, id]
    rw [Finset.image_val_of_injOn hinj.injOn, Multiset.map_map]
    rfl
  have hnil : TR.cyclicTrace (Cycle.nil : Cycle A) = 1 := by
    rw [← Cycle.coe_nil, NormalizedFaithfulTrace.cyclicTrace_coe, List.prod_nil, TR.map_one']
  simp [LabelledPlanarTangle.circleData, ho, networkPartitionFunction,
    Function.comp_def, hnil, Finset.prod_eq_multiset_prod]

/-- In a tangle of three discs joined in a cycle the labels are multiplied in the order in which
the string leaves a disc at its mark `0` and enters the next at its mark `1`. -/
theorem partitionFunctionLinear_of_three_cycle
    (T : LabelledPlanarTangle (PlanarAlgebraB.oneBoxLabels A)) (hc : T.diagram.colour 0 = 0)
    (hw : ¬T.IsOuterBlack) (e : Fin T.diagram.n ≃ Fin 3)
    (hs : ∀ k, T.Joins (e.symm k).succ 0 (e.symm (k + 1)).succ 1) :
    partitionFunctionLinear TR δ (MonoidAlgebra.single
      (Quot.mk _ ⟨T, hc, fun _ => hw⟩ : TangleClasses (PlanarAlgebraB.oneBoxLabels A) 0) 1) =
      (δ : ℂ) ^ (T.diagram.curves.l + 1) *
        TR.toLinearMap (oneBoxElem (T.label (e.symm 0)) * oneBoxElem (T.label (e.symm 1)) *
          oneBoxElem (T.label (e.symm 2))) := by
  rw [partitionFunctionLinear_single]
  have hf : ∀ i, e (T.discAbove i) = e i + 1 := by
    intro i
    have hj := hs (e i)
    rw [e.symm_apply_apply] at hj
    rw [PlanarTangle.discAbove, dif_pos ⟨_, hj⟩]
    rw [RenumberingStrings.joins_unique
      (Exists.choose_spec (⟨_, hj⟩ : ∃ j, T.Joins i.succ 0 (Fin.succ j) 1)) hj]
    exact e.apply_symm_apply _
  have ho := (orbitWords_eq_of_conj T.discAbove (fun k => k + 1) e
    (fun i => oneBoxElem (T.label i)) (fun k => oneBoxElem (T.label (e.symm k))) hf
    (fun i => congrArg (fun j => oneBoxElem (T.label j)) (e.symm_apply_apply i))).trans
    (orbitWords_three _ _ fun _ => rfl)
  have hnil : TR.cyclicTrace (Cycle.nil : Cycle A) = 1 := by
    rw [← Cycle.coe_nil, NormalizedFaithfulTrace.cyclicTrace_coe, List.prod_nil, TR.map_one']
  simp [LabelledPlanarTangle.circleData, ho, networkPartitionFunction, hnil, mul_assoc]

end Values

/-- On `2 × 2` matrices the order of the circle can be told from the opposite one: with the
matrix units `e₀₁, e₁₀, e₀₀` on three boxes the value is `δ / 2`, while the opposite product has
trace `0`. -/
theorem partitionFunction_threeBox_matrix (δ : ℝ)
    (TR : NormalizedFaithfulTrace (Matrix (Fin 2) (Fin 2) ℂ))
    (a : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (ha : a = ![Matrix.single 0 1 1, Matrix.single 1 0 1,
      Matrix.single 0 0 1]) :
    (ThreeBox.labelled (L := PlanarAlgebraB.oneBoxLabels (Matrix (Fin 2) (Fin 2) ℂ))
        a).partitionFunction TR δ (fun _ => rfl) = δ / 2 ∧
      TR.toLinearMap (a 2 * a 1 * a 0) = 0 := by
  rw [partitionFunction_threeBox, NormalizedTraceSanity.eq_trace_div,
    NormalizedTraceSanity.eq_trace_div]
  subst ha
  refine ⟨?_, ?_⟩ <;> simp [div_eq_mul_inv]

/-- In the multiplication tangle the lower disc is followed by the upper one. -/
theorem discAbove_mulTangle : MulPicture.mulTangle.discAbove (1 : Fin 2) = (0 : Fin 2) := by
  have hex : ∃ j : Fin 2, MulPicture.mulTangle.Joins (1 : Fin 2).succ 0 j.succ 1 :=
    ⟨0, MulPicture.mulTangle_joins⟩
  unfold PlanarTangle.discAbove
  erw [dif_pos hex]
  exact RenumberingStrings.joins_unique hex.choose_spec MulPicture.mulTangle_joins

/-- When the mark `0` of every disc leads to a mark `1` of a disc, as on the oriented circles
of a tangle without outer marks, the successor is a permutation of the discs, so that every disc
is on exactly one circle. -/
theorem discAbove_bijective_of_joins (T : PlanarTangle)
    (h : ∀ i : Fin T.diagram.n, ∃ j : Fin T.diagram.n, T.Joins i.succ 0 j.succ 1) :
    Function.Bijective T.discAbove := by
  refine Finite.injective_iff_bijective.1 fun i i' he => ?_
  have hi : T.Joins i.succ 0 (T.discAbove i).succ 1 := by
    rw [PlanarTangle.discAbove, dif_pos (h i)]
    exact (h i).choose_spec
  have hi' : T.Joins i'.succ 0 (T.discAbove i).succ 1 := by
    rw [he, PlanarTangle.discAbove, dif_pos (h i')]
    exact (h i').choose_spec
  obtain ⟨s, b, h₀, h₁⟩ := hi
  obtain ⟨s', b', h₀', h₁'⟩ := hi'
  exact RenumberingStrings.joins_unique ⟨s, !b, h₁, by rwa [Bool.not_not]⟩
    ⟨s', !b', h₁', by rwa [Bool.not_not]⟩

/-! ### Several circles -/

/-- For two permutations side by side the cyclic words are those of both. -/
theorem orbitWords_append {α : Type*} {n n' : ℕ} (f : Fin (n + n') → Fin (n + n'))
    (g : Fin n → Fin n) (g' : Fin n' → Fin n') (hg : Function.Bijective g)
    (h₁ : ∀ i, f (Fin.castAdd n' i) = Fin.castAdd n' (g i))
    (h₂ : ∀ i, f (Fin.natAdd n i) = Fin.natAdd n (g' i)) (a : Fin (n + n') → α) :
    orbitWords f a =
      orbitWords g (a ∘ Fin.castAdd n') + orbitWords g' (a ∘ Fin.natAdd n) := by
  classical
  let W := fun {k : ℕ} (u : Fin k → Fin k) (i : Fin k) =>
    ((((List.range (Function.minimalPeriod u i)).map fun m => u^[m] i : List (Fin k))) :
      Cycle (Fin k))
  have hW : ∀ {k : ℕ} (e : Fin k → Fin (n + n')), Function.Injective e → ∀ (u : Fin k → Fin k),
      (∀ i, f (e i) = e (u i)) → ∀ i, W f (e i) = Cycle.map e (W u i) := by
    intro k e he u hu i
    have hs : Function.Semiconj e u f := fun x => (hu x).symm
    have hp : Function.minimalPeriod f (e i) = Function.minimalPeriod u i := by
      refine Function.minimalPeriod_eq_minimalPeriod_iff.2 fun m => ?_
      simp only [Function.IsPeriodicPt, Function.IsFixedPt, ← hs.iterate_right m i, he.eq_iff]
    simp only [W, hp, Cycle.map_coe, List.map_map]
    exact congrArg (fun l : List (Fin (n + n')) => (l : Cycle (Fin (n + n'))))
      (List.map_congr_left fun m _ => (hs.iterate_right m i).symm)
  have hmem : ∀ {k : ℕ} (u : Fin k → Fin k), Function.Bijective u → ∀ i, i ∈ W u i := by
    intro k u hu i
    have hp : 0 < Function.minimalPeriod u i :=
      Function.minimalPeriod_pos_of_mem_periodicPts (hu.injective.mem_periodicPts i)
    exact List.mem_map.2 ⟨0, List.mem_range.2 hp, rfl⟩
  have hinj : ∀ {β γ : Type} (e : β → γ), Function.Injective e →
      Function.Injective (Cycle.map e) := by
    intro β γ e he c c'
    refine Quotient.inductionOn₂' c c' fun l l' h => ?_
    have h' : (l.map e) ~r (l'.map e) := Cycle.coe_eq_coe.1 h
    obtain ⟨m, hm⟩ := h'
    exact Cycle.coe_eq_coe.2 ⟨m, (List.map_injective_iff.2 he) (by rw [List.map_rotate, hm])⟩
  have hcm : ∀ {k : ℕ} (e : Fin k → Fin (n + n')) (c : Cycle (Fin k)),
      Cycle.map a (Cycle.map e c) = Cycle.map (a ∘ e) c := by
    intro k e c
    refine Quotient.inductionOn' c fun l => ?_
    change Cycle.map a (Cycle.map e (l : Cycle (Fin k))) = Cycle.map (a ∘ e) (l : Cycle (Fin k))
    rw [Cycle.map_coe, Cycle.map_coe, Cycle.map_coe, List.map_map]
  have himg : Finset.univ.image (W f) =
      (Finset.univ.image (W g)).image (Cycle.map (Fin.castAdd n')) ∪
        (Finset.univ.image (W g')).image (Cycle.map (Fin.natAdd n)) := by
    ext c
    simp only [Finset.mem_image, Finset.mem_union, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      refine Fin.addCases ?_ ?_ i <;> intro j
      · exact Or.inl ⟨_, ⟨j, rfl⟩, (hW _ (Fin.castAdd_injective n n') g h₁ j).symm⟩
      · exact Or.inr ⟨_, ⟨j, rfl⟩, (hW _ (Fin.natAdd_injective n' n) g' h₂ j).symm⟩
    · rintro (⟨_, ⟨j, rfl⟩, rfl⟩ | ⟨_, ⟨j, rfl⟩, rfl⟩)
      · exact ⟨_, hW _ (Fin.castAdd_injective n n') g h₁ j⟩
      · exact ⟨_, hW _ (Fin.natAdd_injective n' n) g' h₂ j⟩
  have hdis : Disjoint ((Finset.univ.image (W g)).image (Cycle.map (Fin.castAdd n')))
      ((Finset.univ.image (W g')).image (Cycle.map (Fin.natAdd n))) := by
    rw [Finset.disjoint_left]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rintro c ⟨_, ⟨j, rfl⟩, rfl⟩ ⟨_, ⟨j', rfl⟩, he⟩
    have hl : List.map (Fin.castAdd n')
          ((List.range (Function.minimalPeriod g j)).map fun m => g^[m] j) ~r
        List.map (Fin.natAdd n)
          ((List.range (Function.minimalPeriod g' j')).map fun m => g'^[m] j') := by
      refine Cycle.coe_eq_coe.1 ?_
      simpa only [W, Cycle.map_coe] using he.symm
    have hin := (hl.mem_iff (a := Fin.castAdd n' j)).1
      (List.mem_map_of_mem (hmem g hg j))
    obtain ⟨x, -, hx⟩ := List.mem_map.1 hin
    have hv := congrArg Fin.val hx
    simp at hv
    omega
  show ((Finset.univ.image (W f)).val).map (Cycle.map a) = _
  rw [himg, ← Finset.disjUnion_eq_union _ _ hdis, Finset.disjUnion_val, Multiset.map_add,
    Finset.image_val_of_injOn (hinj _ (Fin.castAdd_injective n n')).injOn,
    Finset.image_val_of_injOn (hinj _ (Fin.natAdd_injective n' n)).injOn,
    Multiset.map_map, Multiset.map_map]
  simp only [Function.comp_def, hcm]
  rfl

/-- Side by side each box keeps its successor. -/
theorem boxAbove_besides (N M : PlanarNetwork) {r : ℝ} (h : N.Apart M r)
    (hN : ∀ i, N.size i = 1) (hM : ∀ i, M.size i = 1) :
    (∀ i, (N.besides M h).boxAbove (Fin.castAdd M.b i) = Fin.castAdd M.b (N.boxAbove i)) ∧
      ∀ i, (N.besides M h).boxAbove (Fin.natAdd N.b i) = Fin.natAdd N.b (M.boxAbove i) := by
  constructor <;> intro i
  · obtain ⟨a, q, hq, ha, hb⟩ := exists_arc_boxAbove N hN i
    obtain ⟨p', hp', hpe⟩ := mark_congr (Fin.addCases_left (motive := fun _ => ℕ)
      (right := M.size) i).symm (Fin.addCases_left (motive := fun _ => ℂ ≃ₜ ℂ)
      (right := M.chart) i).symm (⟨0, by rw [hN i]; norm_num⟩ : Fin (2 * N.size i))
    obtain ⟨q', hq', hqe⟩ := mark_congr (Fin.addCases_left (motive := fun _ => ℕ)
      (right := M.size) (N.boxAbove i)).symm (Fin.addCases_left (motive := fun _ => ℂ ≃ₜ ℂ)
      (right := M.chart) (N.boxAbove i)).symm q
    exact boxAbove_eq (N.besides M h) _ _ (Fin.castAdd M.curves.m a) p' hp' q' (hq'.trans hq)
      ((CurveSystem.endpoint_besides_left (hC := h.left_curves)
        (hD := h.right_curves) a false).trans (ha.trans hpe))
      ((CurveSystem.endpoint_besides_left (hC := h.left_curves)
        (hD := h.right_curves) a true).trans (hb.trans hqe))
  · obtain ⟨a, q, hq, ha, hb⟩ := exists_arc_boxAbove M hM i
    obtain ⟨p', hp', hpe⟩ := mark_congr (Fin.addCases_right (motive := fun _ => ℕ)
      (left := N.size) i).symm (Fin.addCases_right (motive := fun _ => ℂ ≃ₜ ℂ)
      (left := N.chart) i).symm (⟨0, by rw [hM i]; norm_num⟩ : Fin (2 * M.size i))
    obtain ⟨q', hq', hqe⟩ := mark_congr (Fin.addCases_right (motive := fun _ => ℕ)
      (left := N.size) (M.boxAbove i)).symm (Fin.addCases_right (motive := fun _ => ℂ ≃ₜ ℂ)
      (left := N.chart) (M.boxAbove i)).symm q
    exact boxAbove_eq (N.besides M h) _ _ (Fin.natAdd N.curves.m a) p' hp' q' (hq'.trans hq)
      ((CurveSystem.endpoint_besides_right (hC := h.left_curves)
        (hD := h.right_curves) a false).trans (ha.trans hpe))
      ((CurveSystem.endpoint_besides_right (hC := h.left_curves)
        (hD := h.right_curves) a true).trans (hb.trans hqe))

section Union

variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  [FiniteDimensional ℂ A] (TR : NormalizedFaithfulTrace A) (δ : ℝ)

/-- The partition function is multiplicative: its value on two networks side by side is the
product of their values. -/
theorem partitionFunction_besides
    (N M : LabelledPlanarNetwork (PlanarAlgebraB.oneBoxLabels A)) {r : ℝ}
    (h : N.Apart M.toPlanarNetwork r) (hN : ∀ i, N.size i = 1) (hM : ∀ i, M.size i = 1)
    (hU : ∀ i, (N.besides M h).size i = 1) :
    (N.besides M h).partitionFunction TR δ hU =
      N.partitionFunction TR δ hN * M.partitionFunction TR δ hM := by
  have hcast : ∀ {k k' : ℕ} (e : k' = k) (x : PlanarAlgebraB.oneBoxLabels A k'),
      oneBoxElem (cast (congrArg (PlanarAlgebraB.oneBoxLabels A) e) x) = oneBoxElem x := by
    intro k k' e x
    subst e
    rfl
  unfold LabelledPlanarNetwork.partitionFunction
  rw [← networkPartitionFunction_add]
  congr 1
  unfold LabelledPlanarNetwork.circleData
  obtain ⟨h₁, h₂⟩ := boxAbove_besides N.toPlanarNetwork M.toPlanarNetwork h hN hM
  have ho := orbitWords_append (n := N.b) (n' := M.b)
    (N.toPlanarNetwork.besides M.toPlanarNetwork h).boxAbove
    N.boxAbove M.boxAbove (boxAbove_bijective _ hN) h₁ h₂
    (fun i => oneBoxElem ((N.besides M h).label i (by rw [hU i]; exact ⟨(1 : A)⟩)))
  erw [ho]
  show Multiset.replicate (N.curves.l + M.curves.l) Cycle.nil + _ = _
  rw [Multiset.replicate_add, add_add_add_comm]
  congr 2 <;>
  · congr 1
    funext i
    simp [LabelledPlanarNetwork.besides]
    first
      | exact hcast (Fin.addCases_left (motive := fun _ => ℕ) (right := M.size) i).symm _
      | exact hcast (Fin.addCases_right (motive := fun _ => ℕ) (left := N.size) i).symm _

/-- Two copies of the three boxes, with the same labels, have the square of the value of one:
the two circles are both counted, although their words are equal. -/
theorem exists_partitionFunction_twice (a : Fin 3 → A) :
    ∃ (N : LabelledPlanarNetwork (PlanarAlgebraB.oneBoxLabels A)) (hN : ∀ i, N.size i = 1),
      N.b = 6 ∧ N.partitionFunction TR δ hN =
        (δ * TR.toLinearMap (a 0 * a 1 * a 2)) ^ 2 := by
  let M : LabelledPlanarNetwork (PlanarAlgebraB.oneBoxLabels A) :=
    { ThreeBox.threeBoxNetwork.similar 1 4 one_ne_zero with label := fun i _ => a i }
  have h := apart_threeBox
  refine ⟨(ThreeBox.labelled (L := PlanarAlgebraB.oneBoxLabels A) a).besides M h,
    fun i => ?_, rfl, ?_⟩
  · show Fin.addCases (motive := fun _ => ℕ) (fun _ : Fin 3 => 1) (fun _ : Fin 3 => 1) i = 1
    refine Fin.addCases (m := 3) (n := 3) ?_ ?_ i <;> intro j
    · exact Fin.addCases_left j
    · exact Fin.addCases_right j
  have hM : M.partitionFunction TR δ (fun _ => rfl) =
      δ * TR.toLinearMap (a 0 * a 1 * a 2) := by
    have hsucc : ∀ k : Fin 3,
        (ThreeBox.threeBoxNetwork.similar 1 4 one_ne_zero).boxAbove k = (k + 1 : Fin 3) :=
      fun k => (boxAbove_similar ThreeBox.threeBoxNetwork (fun _ => rfl) 1 4 one_ne_zero k).trans
        (boxAbove_threeBox k)
    show networkPartitionFunction TR δ (Multiset.replicate 0 Cycle.nil +
      orbitWords (ThreeBox.threeBoxNetwork.similar 1 4 one_ne_zero).boxAbove a) = _
    erw [orbitWords_three a _ hsucc]
    simp [networkPartitionFunction, mul_assoc]
  rw [partitionFunction_besides TR δ _ M h (fun _ => rfl) (fun _ => rfl),
    partitionFunction_threeBox, hM, sq]

end Union

end OneBoxPartitionSanity
