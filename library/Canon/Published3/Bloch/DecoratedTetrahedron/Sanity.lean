/-
Tests for the flattening of a decorated ideal tetrahedron.
-/
import Canon.Published3.Bloch.DecoratedTetrahedron
import Canon.RingTheory.KTheory.PreBloch.Sanity

/-!
# Tests for decorated ideal tetrahedra

* The flattening of a decorated tetrahedron has its log-parameters; every shape occurs.
* The flattenings of the faces of a decorated `4`-simplex form a lifted five-term configuration.
* With logarithms of the determinants themselves `w₀` and `-w₁` are logarithms of numbers with sum
  `1`.
-/

noncomputable section

open Complex Matrix

open scoped Real

namespace Published3.DecoratedTetrahedronSanity

open DecoratedSimplex

/-! ### The points of the vectors -/

/-- Every point of `ℂ ∪ {∞}` is given by a vector. -/
theorem point_surjective : Function.Surjective SignedVector.point := by
  intro p
  induction p using OnePoint.rec with
  | infty =>
    refine ⟨SignedVector.ofMatrix 1, ?_⟩
    change (if (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 then _ else _) = _
    rw [if_pos (one_apply_ne (by decide))]
  | coe z =>
    refine ⟨SignedVector.ofMatrix ⟨!![z, -1; 1, 0], by simp [det_fin_two]⟩, ?_⟩
    change (if (1 : ℂ) = 0 then _ else ((z / 1 : ℂ) : OnePoint ℂ)) = _
    rw [if_neg one_ne_zero, div_one]

/-- The ends of an edge have different vectors, even different points of `ℂ ∪ {∞}`. -/
theorem point_ne (S : DecoratedSimplex (Fin 2)) : (S.vertex 0).point ≠ (S.vertex 1).point :=
  fun h => absurd (S.point_injective h) (by decide)

/-! ### The log-parameters and the flattening -/

/-- The determinants of vectors are those of homogeneous coordinates of their points, rescaled. -/
theorem exists_scale : ∃ s : SignedVector → ℂ, (∀ v, s v ≠ 0) ∧
    ∀ u v, u.detSq v = s u * s v * PreBloch.det u.point v.point ^ 2 := by
  have h : ∀ v : SignedVector, ∃ s : ℂ, s ≠ 0 ∧ ∃ w, ∃ hw, v = Quotient.mk signSetoid ⟨w, hw⟩ ∧
      w 0 = s * (PreBloch.coord v.point).1 ∧ w 1 = s * (PreBloch.coord v.point).2 := by
    intro v
    induction v using Quotient.inductionOn with
    | h v =>
      obtain ⟨v, hv⟩ := v
      by_cases h : v 1 = 0
      · have h0 : v 0 ≠ 0 := fun h' => hv (funext fun i => by fin_cases i <;> assumption)
        refine ⟨v 0, h0, v, hv, rfl, ?_⟩
        change v 0 = v 0 * (PreBloch.coord (if v 1 = 0 then _ else _)).1 ∧
          v 1 = v 0 * (PreBloch.coord (if v 1 = 0 then _ else _)).2
        rw [if_pos h]
        simp [PreBloch.coord, h]
      · refine ⟨v 1, h, v, hv, rfl, ?_⟩
        change v 0 = v 1 * (PreBloch.coord (if v 1 = 0 then _ else _)).1 ∧
          v 1 = v 1 * (PreBloch.coord (if v 1 = 0 then _ else _)).2
        rw [if_neg h]
        simp [PreBloch.coord, mul_div_cancel₀ _ h]
  choose s hs w hw hv h0 h1 using h
  refine ⟨fun v => s v ^ 2, fun v => pow_ne_zero _ (hs v), fun u v => ?_⟩
  have : u.detSq v = (w u 0 * w v 1 - w u 1 * w v 0) ^ 2 := by
    conv_lhs => rw [hv u, hv v]
    rfl
  rw [this, h0, h1, h0, h1, PreBloch.det]
  ring

/-- The first two log-parameters are logarithms of `z` and `1 / (1 - z)`, up to sign. -/
theorem shape_sq (S : DecoratedSimplex (Fin 4)) :
    S.shape.1 ^ 2 = exp (2 * S.logParam 0) ∧ ((1 - S.shape.1)⁻¹) ^ 2 = exp (2 * S.logParam 1) := by
  obtain ⟨s, hs, h⟩ := exists_scale
  have d : ∀ i j : Fin 4, i ≠ j → PreBloch.det (S.vertex i).point (S.vertex j).point ≠ 0 :=
    fun i j hij e => hij (S.point_injective ((PreBloch.det_eq_zero_iff _ _).1 e))
  have sw : ∀ i j : Fin 4, PreBloch.det (S.vertex j).point (S.vertex i).point =
      -PreBloch.det (S.vertex i).point (S.vertex j).point := fun i j => by
    simp only [PreBloch.det]; ring
  have c := PreBloch.crossRatio_spec (a := (S.vertex 0).point) (b := (S.vertex 1).point)
    (c := (S.vertex 2).point) (d := (S.vertex 3).point) (by
      convert S.point_injective using 1
      funext i
      fin_cases i <;> rfl)
  have z : S.shape.1 = PreBloch.crossRatio (S.vertex 0).point (S.vertex 1).point
    (S.vertex 2).point (S.vertex 3).point := rfl
  have E := fun i j hij => (S.exp_edgeLog i j hij).trans (h _ _)
  constructor
  · rw [z, PreBloch.crossRatio]
    simp only [logParam, cons_val_zero, mul_add, mul_sub, exp_add, exp_sub, E]
    rw [sw 0 3, sw 1 2, sw 1 3, sw 0 2]
    field_simp [hs, d 0 2 (by decide), d 1 3 (by decide)]
  · rw [z, c.2.2]
    simp only [logParam, cons_val_one, cons_val_zero, mul_add, mul_sub, exp_add, exp_sub, E]
    rw [sw 1 3, sw 0 2]
    field_simp [hs, d 0 1 (by decide), d 2 3 (by decide), d 0 2 (by decide), d 1 3 (by decide)]

/-- Two logarithms up to sign differ by an integer multiple of `π i`, found by rounding. -/
theorem eq_add_round (w l : ℂ) (h : exp (2 * w) = exp (2 * l)) :
    w = l + round ((w - l).im / π) * π * I := by
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h
  have e : w - l = n * π * I := by linear_combination hn / 2
  have : (w - l).im / π = n := by
    rw [e]
    simp [Real.pi_ne_zero]
  rw [this, round_intCast]
  linear_combination e

/-- The flattening of a decorated tetrahedron has its log-parameters. -/
theorem logParam_flattening (S : DecoratedSimplex (Fin 4)) :
    S.flattening.logParam = S.logParam := by
  obtain ⟨h0, h1⟩ := shape_sq S
  have e0 : S.logParam 0 = log S.shape.1 + S.flattening.p * π * I := eq_add_round _ _ (by
    rw [← h0, two_mul (log _), exp_add, exp_log S.shape.2.1, sq])
  have e1 : S.logParam 1 = -log (1 - S.shape.1) + S.flattening.q * π * I := by
    have := eq_add_round (S.logParam 1) (-log (1 - S.shape.1)) (by
      rw [← h1, two_mul (-log _), exp_add, exp_neg, exp_log (sub_ne_zero.2 S.shape.2.2.symm), sq])
    rwa [sub_neg_eq_add] at this
  have e2 : S.logParam 2 = -S.logParam 0 - S.logParam 1 := by
    simp only [logParam, cons_val_zero, cons_val_one, cons_val]
    ring
  funext i
  fin_cases i
  · exact e0.symm
  · exact e1.symm
  · refine Eq.trans ?_ e2.symm
    rw [e0, e1]
    rfl

/-- The flattenings of the five faces of a decorated `4`-simplex form a lifted five-term
configuration. -/
theorem isLiftedFiveTerm_faces (S : DecoratedSimplex (Fin 5)) :
    FlattenedBloch.IsLiftedFiveTerm fun i => (S.comap (Fin.succAboveEmb i)).flattening := by
  obtain ⟨v₁, v₂, v₃, v₄⟩ := PreBlochSanity.relation_values _ S.point_injective
  have sh := fun i : Fin 5 => (S.comap (Fin.succAboveEmb i)).shape.2
  refine ⟨⟨_, _, (sh 0).1, (sh 0).2, (sh 1).1, (sh 1).2, v₁, fun i => ?_⟩, ?_⟩
  · fin_cases i
    exacts [rfl, rfl, v₂, v₃, v₄]
  · simp only [logParam_flattening, logParam, cons_val_zero, cons_val_one, comap,
      Fin.succAboveEmb_apply]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [Fin.succAbove, Fin.lt_def] <;> ring

/-- Every number other than `0` and `1` is the shape of a decorated tetrahedron. -/
theorem exists_flattening_eq (z : PreBloch.Shape) :
    ∃ S : DecoratedSimplex (Fin 4), S.flattening.z = z := by
  obtain ⟨p, hp, rfl⟩ := PreBlochSanity.exists_shape z
  choose v hv using fun i => point_surjective (p i)
  refine ⟨ofVertices v fun i j hij h => hij (hp ?_), ?_⟩
  · rw [← hv, ← hv]
    exact (SignedVector.detSq_eq_zero_iff _ _).1 h
  · exact Subtype.ext (by simp [flattening, shape, ofVertices, hv, PreBloch.shape])

/-- The vertices `0`, `∞`, `1` and `z`, for `0 < z < 1`, with the vectors `(0, 1)`, `(1, 0)`, `(1,
1)` and `(z, 1)` and their real logarithms, give the flattening `(z; 0, 0)`. -/
theorem flattening_real (g : Fin 4 → SpecialLinearGroup (Fin 2) ℂ) (z : ℝ) (hz : 0 < z)
    (hz1 : z < 1)
    (hg : ∀ i, (g i).1 0 0 = ![0, 1, 1, (z : ℂ)] i ∧ (g i).1 1 0 = ![1, 0, 1, (1 : ℂ)] i)
    (h : Pairwise fun i j =>
      (SignedVector.ofMatrix (g i)).detSq (SignedVector.ofMatrix (g j)) ≠ 0) :
    (ofVertices _ h).flattening.z.1 = z ∧ (ofVertices _ h).flattening.p = 0 ∧
      (ofVertices _ h).flattening.q = 0 := by
  have hs : (ofVertices _ h).shape.1 = z := by
    refine Eq.trans ?_ (PreBlochSanity.crossRatio_zero_infty_one (z : ℂ))
    have p : ∀ i, (SignedVector.ofMatrix (g i)).point =
        if ![1, 0, 1, (1 : ℂ)] i = 0 then OnePoint.infty
        else ((![0, 1, 1, (z : ℂ)] i / ![1, 0, 1, (1 : ℂ)] i : ℂ) : OnePoint ℂ) := fun i => by
      rw [← (hg i).1, ← (hg i).2]
      rfl
    change PreBloch.crossRatio (SignedVector.ofMatrix (g 0)).point
      (SignedVector.ofMatrix (g 1)).point (SignedVector.ofMatrix (g 2)).point
      (SignedVector.ofMatrix (g 3)).point = _
    simp [p]
  have e : ∀ i j hij, (ofVertices _ h).edgeLog i j hij =
      Complex.log ((![0, 1, 1, (z : ℂ)] i * ![1, 0, 1, (1 : ℂ)] j -
        ![1, 0, 1, (1 : ℂ)] i * ![0, 1, 1, (z : ℂ)] j) ^ 2) / 2 := fun i j _ => by
    rw [← (hg i).1, ← (hg i).2, ← (hg j).1, ← (hg j).2]
    rfl
  have l : ∀ x : ℝ, 0 < x → Complex.log ((x : ℂ) ^ 2) / 2 = Real.log x := fun x hx => by
    rw [← ofReal_pow, ← ofReal_log (by positivity), Real.log_pow]
    push_cast
    ring
  have w : (ofVertices _ h).logParam 0 = Real.log z ∧
      (ofVertices _ h).logParam 1 = -(Real.log (1 - z) : ℝ) := by
    have h0 := l z hz
    have h1 := l (1 - z) (sub_pos.2 hz1)
    push_cast at h1
    constructor <;> simp [logParam, e, h0, h1]
  refine ⟨hs, ?_, ?_⟩
  · change round (((ofVertices _ h).logParam 0 - Complex.log (ofVertices _ h).shape.1).im / π) = 0
    rw [hs, w.1, ← ofReal_log hz.le, sub_self]
    simp
  · change round
      (((ofVertices _ h).logParam 1 + Complex.log (1 - (ofVertices _ h).shape.1)).im / π) = 0
    rw [hs, w.2, ← ofReal_one, ← ofReal_sub, ← ofReal_log (sub_pos.2 hz1).le, neg_add_cancel]
    simp

/-- If the vertices are given by matrices and the numbers at the edges are logarithms of the
determinants of their first columns themselves, then `w₀` and `-w₁` are logarithms of numbers with
sum `1`. -/
theorem exp_logParam_add (S : DecoratedSimplex (Fin 4)) (g : Fin 4 → SpecialLinearGroup (Fin 2) ℂ)
    (h : ∀ i j (hij : i < j), exp (S.edgeLog i j hij.ne) =
      (g i).1 0 0 * (g j).1 1 0 - (g i).1 1 0 * (g j).1 0 0) :
    exp (S.logParam 0) + exp (-S.logParam 1) = 1 := by
  have n2 := exp_ne_zero (S.edgeLog 0 2 (by decide))
  have n3 := exp_ne_zero (S.edgeLog 1 3 (by decide))
  have e : exp (S.logParam 0) + exp (-S.logParam 1) =
      (exp (S.edgeLog 0 3 (by decide)) * exp (S.edgeLog 1 2 (by decide)) +
        exp (S.edgeLog 0 1 (by decide)) * exp (S.edgeLog 2 3 (by decide))) /
      (exp (S.edgeLog 0 2 (by decide)) * exp (S.edgeLog 1 3 (by decide))) := by
    rw [add_div, ← exp_add, ← exp_add, ← exp_add, ← exp_sub, ← exp_sub]
    congr 2 <;> simp only [logParam, cons_val_zero, cons_val_one] <;> ring
  rw [e, div_eq_one_iff_eq (mul_ne_zero n2 n3)]
  rw [h 0 1 (by decide), h 0 2 (by decide), h 0 3 (by decide), h 1 2 (by decide),
    h 1 3 (by decide), h 2 3 (by decide)]
  ring

end Published3.DecoratedTetrahedronSanity

end
