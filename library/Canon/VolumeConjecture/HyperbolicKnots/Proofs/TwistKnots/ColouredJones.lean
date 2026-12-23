import Canon.VolumeConjecture.HyperbolicKnots.Proofs.TwistKnots.DoubledCircle

/-!
# The coloured Jones polynomials of twist knots

The twist knot `J(2, 2 n)` is the double of a circle with `n` kinks, as far as the coloured Jones
polynomials see it.  So they are sums over the colours of the circle, in which the kinks only give
powers of the variable.

## Main results

* `KashaevVolumeConjecture.TwistKnots.coloredJones_twistWord_self`: the polynomials of the double.
* `KashaevVolumeConjecture.TwistKnots.exists_coloredJones_eq_sum`: the polynomials of twist knots.
-/

open VolumeConjecture.Expansion VolumeConjecture.Expansion.SignedWord Canon LaurentPolynomial Finset
open Canon.WhiteheadDouble Canon.QHolonomicity.WeightModule

namespace KashaevVolumeConjecture.TwistKnots

variable {t : Bool} {m N : ℕ}

/-- The writhe of the diagram of a word. -/
theorem writhe_diagram (W : SignedWord) :
    W.diagram.writhe = (W.signs.map fun b => if b then (1 : ℤ) else -1).sum :=
  Fin.sum_univ_fun_getElem W.signs fun b => if b then (1 : ℤ) else -1

/-- The writhe of a circle with kinks. -/
theorem writhe_kinkWord : (kinkWord t m).diagram.writhe = if t then (m : ℤ) else -m := by
  rw [writhe_diagram]
  cases t <;> simp [kinkWord]

/-- The writhe of a clasp with doubled kinks. -/
theorem writhe_twistWord_self : (twistWord t m m).diagram.writhe = -2 := by
  rw [writhe_diagram]
  cases t <;> simp [twistWord] <;> ring

/-- The coloured Jones polynomials of a circle with kinks. -/
theorem coloredJones_kinkWord_eq (c : ℕ) :
    (kinkWord t m).diagram.coloredJones ((c + 1 : ℕ) : ℤ) = bracketQInt ((c + 1 : ℕ) : ℤ) := by
  have hiso : (kinkWord t 0).diagram.IsIso (LinkDiagram.circles 1) :=
    ⟨rfl, finCongr rfl, fun c => c.elim0, fun x => x.1.elim0⟩
  exact ((coloredJones_kinkWord (t := t) (m := m)).2 _).trans
    ((hiso.coloredJones_eq _).trans (LinkDiagram.coloredJones_circle c))

/-- The even coloured brackets of a circle with kinks. -/
theorem coloredBracket_kinkWord (c : ℕ) :
    ((kinkWord t m).diagram.coloredBracket fun _ => ((2 * c : ℕ) : ℤ)) =
      T (4 * c * (c + 1) * (if t then (m : ℤ) else -m)) * bracketQInt ((2 * c + 1 : ℕ) : ℤ) := by
  rw [← coloredJones_kinkWord_eq (t := t) (m := m), LinkDiagram.coloredJones, writhe_kinkWord]
  set w : ℤ := if t then (m : ℤ) else -m
  rw [show ((2 * c + 1 : ℕ) : ℤ) - 1 = ((2 * c : ℕ) : ℤ) by push_cast; ring,
    show ((2 * c : ℕ) : ℤ) * (1 + w) = 2 * (c * (1 + w)) by push_cast; ring,
    Int.negOnePow_two_mul, Units.val_one, map_one, one_mul, ← mul_assoc, ← T_add,
    show 4 * (c : ℤ) * (c + 1) * w + -((((2 * c + 1 : ℕ) : ℤ) ^ 2 - 1) * w) = 0 by push_cast; ring,
    T_zero, one_mul]

/-- **The coloured Jones polynomials of a clasp with doubled kinks.** -/
theorem coloredJones_twistWord_self (hm : 0 < m) (h : (twistWord t m m).Valid) (hN : N ≠ 0) :
    (twistWord t m m).diagram.coloredJones N = ∑ c ∈ range N, invert (colourCoeff N c) *
      (T (4 * c * (c + 1) * (if t then (m : ℤ) else -m)) * bracketQInt ((2 * c + 1 : ℕ) : ℤ)) := by
  let φ := algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])
  have hφ : Function.Injective φ := IsFractionRing.injective _ _
  let A : (FractionRing ℤ[T;T⁻¹])ˣ := Units.map φ.toMonoidHom (isUnit_T (R := ℤ) 1).unit
  have ha : φ (T 1) = A := by simp [A, φ]
  have hTA : ∀ z : ℤ, φ (T z) = ((A ^ z : (FractionRing ℤ[T;T⁻¹])ˣ) : FractionRing ℤ[T;T⁻¹]) :=
    fun z => map_T_eq_zpow ha z
  have hb : φ (T (-1)) = ((A⁻¹ : (FractionRing ℤ[T;T⁻¹])ˣ) : FractionRing ℤ[T;T⁻¹]) := by
    rw [hTA, zpow_neg_one]
  have hd : φ circleValue = modelLoop A := by
    rw [circleValue, map_sub, map_neg, hTA, hTA, modelLoop, loopValue_forms, zpow_neg,
      ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, inv_pow]
    rfl
  have hd0 : modelLoop A ≠ 0 := by
    rw [← hd]
    simpa using (map_ne_zero_iff φ hφ).2 (chebyshevS_eval_circleValue_ne_zero 1)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
  have hsum := coloredBracket_eq_sum A hφ ha (isKnotDiagram coloredJones_kinkWord.1)
    (isKnotDiagram h) (kinkedArc t hm) (Equiv.refl _)
    (fun x => (UnorientedDiagram.closeEdge_cutAt _ x).symm) true
    (fun j => kauffmanBracket_cable_whiteheadDouble (kinkedArc t hm) true
      (isIso_whiteheadDouble hm h) φ ha hb hd hd0 j) (Nat.lt_succ_self n)
  have hA : ∀ k : ℤ, A⁻¹ ^ k = 1 → k = 0 := fun k hk => by
    have h1 : φ (T (-k)) = φ 1 := by rw [hTA, zpow_neg, ← inv_zpow, hk, Units.val_one, map_one]
    have h2 := congrArg (fun p : ℤ[T;T⁻¹] => p.coeff 0) (hφ h1)
    simp only [← T_zero (R := ℤ), T_apply] at h2
    by_contra hne
    rw [if_neg (by omega)] at h2
    exact zero_ne_one (h2.trans (if_pos trivial))
  have hcoeff : ∀ c < n + 1, claspTrace A⁻¹ (n + 1) (irreducible A⁻¹ (n + 1)) (2 * c) -
      claspTrace A⁻¹ (n + 1) (irreducible A⁻¹ (n + 1)) (2 * c + 2) =
        (-1) ^ n * φ (T (-(2 * (((n + 1 : ℕ) : ℤ) ^ 2 - 1))) *
          invert (colourCoeff (n + 1) c)) := fun c hc => by
    rw [claspTrace_irreducible_sub hA le_rfl hc, ← map_colourCoeff
      (ψ := φ.comp invert.toRingEquiv.toRingHom) (B := A⁻¹) ?_ hA, inv_zpow', map_mul, hTA,
      mul_assoc]
    · rfl
    · simp [hb]
  refine hφ ?_
  rw [LinkDiagram.coloredJones, writhe_twistWord_self, map_sum, map_mul,
    show ((n.succ : ℕ) : ℤ) - 1 = (n : ℤ) by push_cast; ring, hsum, mul_sum]
  refine sum_congr rfl fun c hc => ?_
  rw [if_pos rfl, hcoeff c (mem_range.1 hc), coloredBracket_kinkWord, map_mul φ (invert _)]
  have h1 : φ (LaurentPolynomial.C ((((n : ℤ) * (1 + -2)).negOnePow : ℤˣ) : ℤ)) = (-1) ^ n := by
    rw [show (n : ℤ) * (1 + -2) = -n by ring, Int.negOnePow_neg, Int.coe_negOnePow_natCast]
    simp
  have h2 : φ (T (-((((n.succ : ℕ) : ℤ) ^ 2 - 1) * -2))) *
      φ (T (-(2 * (((n + 1 : ℕ) : ℤ) ^ 2 - 1)))) = 1 := by
    rw [← map_mul, ← T_add, ← map_one φ, ← T_zero]
    congr 2
    push_cast
    ring
  have h3 : ((-1 : FractionRing ℤ[T;T⁻¹]) ^ n) * (-1) ^ n = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  rw [map_mul, h1, map_mul φ (T _) (invert _)]
  linear_combination (φ (invert (colourCoeff (n + 1) c)) *
    φ (T (4 * c * (c + 1) * (if t then (m : ℤ) else -m)) * bracketQInt ((2 * c + 1 : ℕ) : ℤ))) *
      ((-1) ^ n * (-1) ^ n * h2 + h3)

open scoped Manifold in
/-- **The coloured Jones polynomials of a twist knot**, as a sum over the colours of a circle. -/
theorem exists_coloredJones_eq_sum {n : ℤ} (hn : n ≠ 0)
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : Knot.IsDoubleTwist 2 (2 * n) K) :
    ∃ (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (D : LinkDiagram),
      L.toSphere.IsotopicB K ∧ D.Represents L.toPeriodOne ∧ ∀ N : ℕ, N ≠ 0 →
        D.coloredJones N = ∑ c ∈ range N, invert (colourCoeff N c) *
          (T (4 * c * (c + 1) * n) * bracketQInt ((2 * c + 1 : ℕ) : ℤ)) := by
  obtain ⟨o, ho⟩ := hK
  obtain ⟨L, hL, hD⟩ := Diagram.PD.isDiagramOfSphere_iff_represents.1 ho
  refine ⟨L, _, hL.symm, hD, fun N hN => ?_⟩
  set D := (Knot.doubleTwistDiagram 2 (2 * n)).toLinkDiagram o
  have hl0 : 2 * n ≠ 0 := by omega
  set m := n.natAbs with hm
  set t := !decide (2 * n < 0) with ht
  have hl : (2 * n).natAbs = 2 * m := by omega
  have hcode := Canon.TwistKnot.hasTwistCode_doubleTwistDiagram hl0
  have hiso := Knot.isIso_doubleTwistDiagram_toUnoriented 2 (2 * n)
  have h₁ : D.toUnorientedDiagram.IsIso
      (Canon.TwistKnot.orientedDiagram hl0 hcode).toUnorientedDiagram :=
    ((Diagram.PD.isIso_toLinkDiagram_toUnoriented _ o).trans hiso).trans
      (Canon.TwistKnot.isIso_orientedDiagram hl0 hcode).symm
  have h₂ : (Canon.TwistKnot.orientedDiagram hl0 hcode).IsIso (twistWord t m 0).diagram := by
    refine LinkDiagram.isIso_of_gaussDiagram ?_
    rw [gaussDiagram_diagram]
    exact isIso_gauss_twistWord_zero hl ht hl0 hcode (hiso.1.symm.trans
      (Published3.Links.TwistCode.loops_twistKnotDiagram hl0))
  obtain ⟨h₃, h₄⟩ := coloredJones_twistWord hl ht le_rfl
  have h₅ : D.coloredJones N = (Canon.TwistKnot.orientedDiagram hl0 hcode).coloredJones N := by
    rcases LinkDiagram.isIso_or_isIso_reverse (hD.isKnotDiagram_iff.2 rfl) h₁ with h | h
    · exact h.coloredJones_eq N
    · exact (h.coloredJones_eq N).trans (LinkDiagram.coloredJones_reverse _ _)
  rw [h₅, h₂.coloredJones_eq, ← h₄, coloredJones_twistWord_self (by omega) h₃ hN]
  have hsign : (if t then (m : ℤ) else -m) = n := by
    rw [ht, hm]
    rcases lt_or_ge (2 * n) 0 with h | h
    · rw [decide_eq_true h, if_neg (by decide)]
      omega
    · rw [decide_eq_false h.not_gt, if_pos (by decide)]
      omega
  rw [hsign]

end KashaevVolumeConjecture.TwistKnots
