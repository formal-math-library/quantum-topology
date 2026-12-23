import Canon.Other.Proofs.Lemmas.Skein.Torus.Lattice.CrossinglessProduct
import Canon.Other.Proofs.Lemmas.Skein.Torus.Lattice.CycleEnds
import Canon.Other.Proofs.Lemmas.Skein.Torus.Lattice.MoveIsotopy
import Canon.Other.Proofs.Lemmas.Skein.Torus.Lattice.SquareEnds
import Canon.Other.Proofs.Lemmas.Skein.Torus.Lattice.Crossing
import Canon.Other.Proofs.Lemmas.Skein.Torus.LatticePaths.ToMosaic
import Canon.Other.Proofs.Lemmas.Skein.Torus.PuncturedIndependence
import Canon.Other.Proofs.Lemmas.Skein.Torus.PuncturedSlopes
import Canon.Other.Proofs.Lemmas.Topology.Plane.PeriodicMeeting

/-!
# Mosaics lie in the span of the loops and threaded lines

The curve of a lattice cycle is the peripheral loop, a trivial circle, or the line of the slope of
its translation. Disjoint periodic paths have parallel translations, so the components of a
mosaic without crossings that are lines all have one slope, and the mosaic is a power of the loop
times a power of that line, up to a scalar. Both lie in the span of the powers of the loop times
the threaded lines. As every link has, up to framing, the class of a mosaic, these span the skein
algebra of the punctured torus.
-/

noncomputable section

open scoped Manifold ContDiff
open Real Set

namespace Canon.Skein.Torus

open Canon.Skein.Torus.Lattice (Cycle sidePeriods punctureCell Moves)
open Vacuum (Half)

variable {R : Type*} [CommRing R] (A : Rˣ)

namespace Lattice

/-- Moves keep the translation of a cycle. -/
lemma shift_eq_of_reflTransGen {N : ℤ × ℤ} {H : Set (ℤ × ℤ)} {C C' : Cycle N}
    (h : Relation.ReflTransGen (Moves H) C C') : C'.shift = C.shift := by
  induction h with
  | refl => rfl
  | tail _ h ih =>
    rw [← ih]
    rcases h with ⟨i, -, -, -, -, hs, -⟩ | ⟨j, e, f, -, -, -, hs, -⟩ <;> exact hs

/-- The curve of a cycle is the peripheral loop or a trivial circle, or the line of the slope of
its translation. -/
theorem Cycle.puncturedClass_cases {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n)
    (C : Cycle (sidePeriods n)) :
    (puncturedClass A (C.puncturedCurve hn isRamp_edgeRamp) = puncturedClass A boundaryLoop ∨
        puncturedClass A (C.puncturedCurve hn isRamp_edgeRamp) =
          -((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2) • (1 : SkeinAlgebra puncturedOrientation R A)) ∨
      ∃ (p q : ℤ) (h : IsCoprime p q), C.shift = (p * n, q * n) ∧
        puncturedClass A (C.puncturedCurve hn isRamp_edgeRamp) = slopeClass A h := by
  obtain ⟨C', hC', hend⟩ := exists_reflTransGen_moves {punctureCell n}
    (fun a ha b hb => by rw [ha, hb]) (show IsWide (sidePeriods n) from
      ⟨by simpa [sidePeriods] using hn3, by simpa [sidePeriods] using hn3⟩) C
  have hcl : puncturedClass A (C.puncturedCurve hn isRamp_edgeRamp) =
      puncturedClass (R := R) A (C'.puncturedCurve hn isRamp_edgeRamp) :=
    SkeinAlgebra.mk_eq_of_isIsotopic _ R A (flatLift_isIsotopic_of_reflTransGen hn hn3 hC')
  rw [hcl]
  rcases hend with h | h
  · obtain ⟨p, q, hpq, hs, hi⟩ := C'.exists_isIsotopic_puncturedLine hn isRamp_edgeRamp h
    exact .inr ⟨p, q, hpq, (shift_eq_of_reflTransGen hC').symm.trans hs,
      SkeinAlgebra.mk_eq_of_isIsotopic _ R A hi⟩
  · exact .inl (C'.mk_puncturedCurve_square A hn hn3 isRamp_edgeRamp h)

/-- Cycles with disjoint curves have parallel translations. -/
theorem Cycle.det_shift_eq_zero {n : ℕ} (hn : Odd n) {r : ℝ → ℝ} (hr : IsRamp r)
    {C C' : Cycle (sidePeriods n)}
    (h : Disjoint (C.puncturedCurve hn hr).range (C'.puncturedCurve hn hr).range) :
    C.shift.1 * C'.shift.2 - C.shift.2 * C'.shift.1 = 0 := by
  have hl : ∀ (K : Cycle (sidePeriods n)) (t : ℝ),
      K.rounded r (K.length * (t + 1)) = K.rounded r (K.length * t) +
        Mosaic.latticePoint K.shift := fun K t => by
    rw [mul_add, mul_one, K.rounded_add_length]
  by_contra hd
  obtain ⟨s, t, hst⟩ := exists_eq_of_add_period
    (V := fun s => C.rounded r (C.length * s)) (W := fun t => C'.rounded r (C'.length * t))
    ((contDiff_cornerPath_curve hr _).continuous.comp (continuous_const.mul continuous_id))
    ((contDiff_cornerPath_curve hr _).continuous.comp (continuous_const.mul continuous_id))
    (hl C) (hl C') (by simp only [Mosaic.latticePoint]; exact_mod_cast hd)
  refine Set.disjoint_left.1 h ⟨s, rfl⟩ ⟨t, Subtype.ext ?_⟩
  rw [Cycle.coe_puncturedCurve, Cycle.coe_puncturedCurve, Cycle.angles, Cycle.angles, hst]

end Lattice

/-- Two primitive pairs with zero determinant are equal up to sign. -/
lemma eq_or_eq_neg_of_det_eq_zero {p q p' q' : ℤ} (h : IsCoprime p q) (h' : IsCoprime p' q')
    (hd : p * q' - q * p' = 0) : (p' = p ∧ q' = q) ∨ (p' = -p ∧ q' = -q) := by
  obtain ⟨a, b, hab⟩ := h
  obtain ⟨c, e, hce⟩ := h'
  set l := a * p' + b * q'
  have h1 : p' = l * p := by linear_combination -p' * hab - b * hd
  have h2 : q' = l * q := by linear_combination -q' * hab + a * hd
  have hu : IsUnit l := IsUnit.of_mul_eq_one (c * p + e * q)
    (by linear_combination hce - c * h1 - e * h2)
  rcases Int.isUnit_iff.1 hu with hl | hl <;> rw [hl] at h1 h2
  · exact .inl ⟨by linarith, by linarith⟩
  · exact .inr ⟨by linarith, by linarith⟩

/-- The classes of the index diagrams lie in the span of the loops times threaded lines. -/
lemma mk_indexDiagram_mem_span (a : Option Half × ℕ) :
    SkeinAlgebra.mk puncturedOrientation R A (indexDiagram a).flatLift ∈
      Submodule.span R (range (peripheralFamily A)) := by
  induction hn : lineCount a using Nat.strong_induction_on generalizing a with
  | _ n ih =>
    have h : ∀ x ∈ (fun c => SkeinAlgebra.mk puncturedOrientation R A (indexDiagram c).flatLift) ''
        {c | lineCount c < lineCount a}, x ∈ Submodule.span R (range (peripheralFamily A)) := by
      rintro x ⟨c, hc, rfl⟩
      exact ih _ (hn ▸ hc) c rfl
    rw [← sub_sub_cancel (peripheralFamily A a)
      (SkeinAlgebra.mk puncturedOrientation R A (indexDiagram a).flatLift)]
    exact sub_mem (Submodule.subset_span (mem_range_self a))
      (Submodule.span_le.2 h (peripheralFamily_sub_mem A a))

/-- A power of the loop times a power of a line lies in the span of the loops times threaded
lines. -/
lemma boundaryLoop_pow_mul_slopeClass_pow_mem_span {p q : ℤ} (h : IsCoprime p q) (k m : ℕ) :
    puncturedClass A boundaryLoop ^ k * slopeClass A h ^ m ∈
      Submodule.span R (range (peripheralFamily A)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine Submodule.subset_span ⟨(none, k), ?_⟩
    simp [peripheralFamily, puncturedFamily]
  · -- one of the two signs lies in the half plane
    obtain ⟨p', q', h', hhalf, he⟩ : ∃ (p' q' : ℤ) (h' : IsCoprime p' q'),
        (0 < p' ∨ p' = 0 ∧ 0 < q') ∧ slopeClass A h' = slopeClass A h := by
      by_cases hh : 0 < p ∨ p = 0 ∧ 0 < q
      · exact ⟨p, q, h, hh, rfl⟩
      · refine ⟨-p, -q, h.neg_neg, ?_, slopeClass_neg A h h.neg_neg⟩
        rcases eq_or_ne p 0 with rfl | hp
        · rcases eq_or_ne q 0 with rfl | hq
          · exact absurd h not_isCoprime_zero_zero
          · exact .inr ⟨neg_zero, by omega⟩
        · exact .inl (by omega)
    have hm' : (0 : ℤ) < m := by exact_mod_cast hm
    let w : Half := ⟨((m : ℤ) * p', (m : ℤ) * q'), by
      rcases hhalf with hp | ⟨hp, hq⟩
      · exact .inl (mul_pos hm' hp)
      · exact .inr ⟨by simp [hp], mul_pos hm' hq⟩⟩
    have hg : Int.gcd w.1.1 w.1.2 = m := by
      show Int.gcd ((m : ℤ) * p') ((m : ℤ) * q') = m
      rw [Int.gcd_mul_left, Int.isCoprime_iff_gcd_eq_one.1 h', mul_one, Int.natAbs_natCast]
    have key := mk_indexDiagram_mem_span A (some w, k)
    rw [mk_indexDiagram_some, puncturedLine_congr (isCoprime_div_gcd w) h'
      (by rw [hg]; exact Int.mul_ediv_cancel_left _ hm'.ne')
      (by rw [hg]; exact Int.mul_ediv_cancel_left _ hm'.ne'), hg] at key
    rw [← he]
    exact key

/-- A product of loops, trivial circles and lines of one slope lies in the span of the loops
times threaded lines. -/
lemma list_prod_mem_span {p q : ℤ} (h : IsCoprime p q)
    {l : List (SkeinAlgebra puncturedOrientation R A)}
    (hl : ∀ x ∈ l, x = puncturedClass A boundaryLoop ∨ x = slopeClass A h ∨ ∃ c : R, x = c • 1) :
    l.prod ∈ Submodule.span R (range (peripheralFamily A)) := by
  suffices ∃ (c : R) (k m : ℕ),
      l.prod = c • (puncturedClass A boundaryLoop ^ k * slopeClass A h ^ m) by
    obtain ⟨c, k, m, e⟩ := this
    exact e ▸ Submodule.smul_mem _ _ (boundaryLoop_pow_mul_slopeClass_pow_mem_span A h k m)
  induction l with
  | nil => exact ⟨1, 0, 0, by simp⟩
  | cons x l ih =>
    obtain ⟨c, k, m, e⟩ := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
    rw [List.prod_cons, e]
    rcases hl x List.mem_cons_self with rfl | rfl | ⟨a, rfl⟩
    · exact ⟨c, k + 1, m, by rw [mul_smul_comm, pow_succ', mul_assoc]⟩
    · refine ⟨c, k, m + 1, ?_⟩
      rw [mul_smul_comm, ← mul_assoc, ← ((boundaryLoop_commute_slopeClass A h).pow_left k).eq,
        mul_assoc, pow_succ']
    · exact ⟨a * c, k, m, by rw [smul_mul_assoc, one_mul, smul_smul]⟩

namespace Mosaic

variable {N : ℕ} [NeZero N] {D : Mosaic N}

/-- The class of a mosaic without crossings lies in the span of the loops times threaded lines. -/
theorem mk_puncturedLink_mem_span_of_isCrossingless (hD : D.IsCrossingless) (hN : Odd N)
    {r : ℝ → ℝ} (hr : IsRamp r) {c : ℝ} (hc : 0 < c) :
    SkeinAlgebra.mk puncturedOrientation R A (D.puncturedLink hN r hr c hc.ne') ∈
      Submodule.span R (range (peripheralFamily A)) := by
  have hN' : Odd (3 * N) := Odd.mul (by decide) hN
  have h3 : 3 ≤ 3 * N := by have := hN.pos; omega
  rw [SkeinAlgebra.mk_eq_of_isIsotopic _ R A
      (D.isIsotopic_puncturedLink hN hr isRamp_edgeRamp hc.ne' one_ne_zero (by simpa using hc)),
    mk_puncturedLink_eq_prod hD R A hN hN' isRamp_edgeRamp one_pos]
  set C : Fin D.numComponents → Cycle (sidePeriods (3 * N)) := componentCycle hD
  have hcases := fun i => (C i).puncturedClass_cases A hN' h3
  by_cases hex : ∃ i, ∃ (p q : ℤ) (h : IsCoprime p q),
      (C i).shift = (p * (3 * N : ℕ), q * (3 * N : ℕ))
  · obtain ⟨i, p, q, hpq, hi⟩ := hex
    refine list_prod_mem_span A hpq fun x hx => ?_
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
    rcases hcases j with (h | h) | ⟨p', q', hpq', hj, h⟩
    · exact .inl h
    · exact .inr (.inr ⟨_, h⟩)
    · refine .inr (.inl ?_)
      have hd : p * q' - q * p' = 0 := by
        rcases eq_or_ne i j with rfl | hij
        · rw [hi, Prod.mk.injEq] at hj
          have hn : ((3 * N : ℕ) : ℤ) ≠ 0 := by omega
          rw [mul_right_cancel₀ hn hj.1, mul_right_cancel₀ hn hj.2]
          ring
        · have h0 := Cycle.det_shift_eq_zero hN' isRamp_edgeRamp
            (disjoint_componentCycle hD hN' isRamp_edgeRamp hij)
          rw [hi, hj] at h0
          have : (p * q' - q * p') * (((3 * N : ℕ) : ℤ) * ((3 * N : ℕ) : ℤ)) = 0 := by
            linear_combination h0
          exact (mul_eq_zero.1 this).resolve_right (mul_self_ne_zero.2 (by omega))
      refine h.trans ?_
      rcases eq_or_eq_neg_of_det_eq_zero hpq hpq' hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact slopeClass_neg A hpq hpq'
  · refine list_prod_mem_span A isCoprime_one_left (q := 0) fun x hx => ?_
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
    rcases hcases j with (h | h) | ⟨p', q', hpq', hj, -⟩
    · exact .inl h
    · exact .inr (.inr ⟨_, h⟩)
    · exact absurd ⟨j, p', q', hpq', hj⟩ hex

/-- The class of every mosaic in the punctured torus lies in the span of the loops times threaded
lines. -/
theorem mk_puncturedLink_mem_span (hN : Odd N) (D : Mosaic N) :
    SkeinAlgebra.mk puncturedOrientation R A
      (D.puncturedLink hN modelRamp isRamp_modelRamp (1 / 8) (by norm_num)) ∈
      Submodule.span R (range (peripheralFamily A)) :=
  mk_puncturedLink_mem A hN
    (fun _ hD => mk_puncturedLink_mem_span_of_isCrossingless A hD hN isRamp_modelRamp
      (by norm_num)) D

end Mosaic

/-- The powers of the loop times the threaded lines span the skein algebra of the punctured
torus. -/
theorem top_le_span_peripheralFamily :
    ⊤ ≤ Submodule.span R (range (peripheralFamily (R := R) A)) := by
  rintro x -
  induction x using SkeinAlgebra.induction_on with
  | h0 => exact zero_mem _
  | hadd a b ha hb => exact add_mem ha hb
  | hmk r L =>
    obtain ⟨N, hN0, hN, D, k, hk⟩ := exists_mosaic_puncturedLink (A := A) L
    have hk' : SkeinAlgebra.mk puncturedOrientation R A L = ((-(A ^ 3)) ^ k : Rˣ).1 •
        SkeinAlgebra.mk puncturedOrientation R A
          (D.puncturedLink hN modelRamp isRamp_modelRamp (1 / 8) (by norm_num)) := hk
    rw [hk']
    exact Submodule.smul_mem _ _
      (Submodule.smul_mem _ _ (Mosaic.mk_puncturedLink_mem_span A hN D))

end Canon.Skein.Torus

end
