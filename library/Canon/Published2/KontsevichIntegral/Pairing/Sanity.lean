import Canon.Published2.KontsevichIntegral.Levels.Sanity
import Canon.Published2.KontsevichIntegral.Pairing

/-!
# Tests for horizontal chords and the integrand of the Kontsevich integral

* Chords: they correspond to the unordered pairs of distinct points of the link at the given
  height; the round unknot has one at each level, the hump six or one.
* Signs: on the round unknot the rising point of a level has the sign `1` and the falling point
  `-1`; reversing the link changes the sign of every point that is not critical; the signs of a
  pairing multiply to `(-1)^↓`.
* The form: it is the logarithmic derivative of `z - z'` with respect to the height, along any two
  differentiable branches of the link; for the chord of the round unknot it is `-t / (1 - t²)`.
* The integrand: its value for the round unknot in every degree; with these notions the
  coefficients of `Kontsevich.integral` of a knot are
  `(2πi)⁻ᵐ ∫ ∑ (-1)^↓ ∏ (dz_j - dz_j') / (z_j - z_j')` over the domain of integration.
-/

namespace Published2.KontsevichIntegral.PairingSanity

open scoped Manifold
open MeasureTheory
open Kontsevich (integral roundUnknot hump upFoot downFoot)

variable {n : ℕ} (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)

/-! ### Horizontal chords -/

/-- The horizontal chords are those of `Kontsevich.integral`. -/
theorem mem_horizontalChords_iff_isChord (t : ℝ) (q : (Fin n × ℝ) × (Fin n × ℝ)) :
    q ∈ horizontalChords L t ↔ integral.IsChord L t q :=
  ⟨fun h => ⟨h.1.1, h.2.1.1, h.1.2, h.2.1.2, h.2.2⟩, fun h => ⟨⟨h.1, h.2.2.1⟩, ⟨h.2.1, h.2.2.2.1⟩,
    h.2.2.2.2⟩⟩

/-- A point of a link has only one parameter in `[0, 2π)`. -/
theorem eq_of_apply_eq {p q : Fin n × ℝ} (hp : p.2 ∈ Set.Ico 0 (2 * Real.pi))
    (hq : q.2 ∈ Set.Ico 0 (2 * Real.pi)) (h : L p.1 p.2 = L q.1 q.2) : p = q := by
  obtain ⟨hi, k, hk⟩ := L.injective h
  have hk0 : k = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hgt
    · have h4 : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
      nlinarith [hp.1, hp.2, hq.1, hq.2]
    · have h4 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
      nlinarith [hp.1, hp.2, hq.1, hq.2]
  rw [hk0, Int.cast_zero, zero_mul] at hk
  exact Prod.ext hi (sub_eq_zero.1 hk)

/-- The horizontal chords at a height are the unordered pairs of distinct points of the link at this
height, each listed once. -/
theorem bijOn_horizontalChords (t : ℝ) :
    Set.BijOn (fun q => s(L q.1.1 q.1.2, L q.2.1 q.2.2)) (horizontalChords L t)
      {c : Sym2 (EuclideanSpace ℝ (Fin 3)) | ¬ c.IsDiag ∧ ∀ p ∈ c, p ∈ L.carrier ∧ p 2 = t} := by
  refine ⟨fun q hq => ⟨fun hd => ?_, fun p hp => ?_⟩, fun q hq r hr h => ?_, fun c hc => ?_⟩
  · have e : q.1 = q.2 := eq_of_apply_eq L hq.1.1 hq.2.1.1 (Sym2.mk_isDiag_iff.1 hd)
    exact lt_irrefl _ (e ▸ hq.2.2)
  · rcases Sym2.mem_iff.1 hp with rfl | rfl
    · exact ⟨Set.mem_iUnion.2 ⟨_, _, rfl⟩, hq.1.2⟩
    · exact ⟨Set.mem_iUnion.2 ⟨_, _, rfl⟩, hq.2.1.2⟩
  · rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext (eq_of_apply_eq L hq.1.1 hr.1.1 h1) (eq_of_apply_eq L hq.2.1.1 hr.2.1.1 h2)
    · have e1 := eq_of_apply_eq L hq.1.1 hr.2.1.1 h1
      have e2 := eq_of_apply_eq L hq.2.1.1 hr.1.1 h2
      exact absurd hr.2.2 (not_lt.2 (e1 ▸ e2 ▸ hq.2.2.le))
  · induction c using Sym2.ind with
    | _ x y =>
      have key : ∀ z ∈ L.carrier, ∃ p : Fin n × ℝ, p.2 ∈ Set.Ico 0 (2 * Real.pi) ∧
          L p.1 p.2 = z := by
        intro z hz
        obtain ⟨i, s, rfl⟩ := Set.mem_iUnion.1 hz
        have hmem := toIcoMod_mem_Ico Real.two_pi_pos 0 s
        rw [zero_add] at hmem
        exact ⟨(i, toIcoMod Real.two_pi_pos 0 s), hmem, (L.periodic i).sub_zsmul_eq _⟩
      obtain ⟨hx, hxt⟩ := hc.2 x (Sym2.mem_mk_left x y)
      obtain ⟨hy, hyt⟩ := hc.2 y (Sym2.mem_mk_right x y)
      obtain ⟨p, hp, rfl⟩ := key x hx
      obtain ⟨q, hq, rfl⟩ := key y hy
      have hne : toLex p ≠ toLex q := fun h => hc.1 (by
        rw [show p = q from h]
        exact Sym2.mk_isDiag_iff.2 rfl)
      rcases lt_or_gt_of_ne hne with h | h
      · exact ⟨(p, q), ⟨⟨hp, hxt⟩, ⟨hq, hyt⟩, h⟩, rfl⟩
      · exact ⟨(q, p), ⟨⟨hq, hyt⟩, ⟨hp, hxt⟩, h⟩, Sym2.eq_swap⟩

/-- Value. At each of its levels the round unknot has one horizontal chord, between the rising and
the falling point. -/
theorem horizontalChords_roundUnknot {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    horizontalChords roundUnknot t = {((0, upFoot t), (0, downFoot t))} := by
  ext q
  rw [mem_horizontalChords_iff_isChord]
  refine (Kontsevich.IntegralSanity.isChord_roundUnknot_iff (by linarith) h1 q).trans ?_
  rw [if_pos h0]
  rfl

/-- Value. The hump has six horizontal chords at a height between its local minimum `1/2` and its
maxima `3/4`, and one below the local minimum. -/
theorem ncard_horizontalChords_hump {t : ℝ} (ht : t ∈ levels hump) :
    (horizontalChords hump t).ncard = if 1 / 2 < t then 6 else 1 := by
  rw [LevelsSanity.levels_knot_eq_isRegularLevel] at ht
  rw [show horizontalChords hump t = {q | integral.IsChord hump t q} from
    Set.ext (mem_horizontalChords_iff_isChord hump t)]
  exact Kontsevich.IntegralSanity.ncard_isChord_hump ht

/-! ### Signs -/

/-- The signs are those of `Kontsevich.integral`. -/
theorem descentSign_eq_sign (p : Fin n × ℝ) : descentSign L p = integral.sign L p := rfl

/-- Value. On the round unknot the rising point of a level has the sign `1` and the falling point
the sign `-1`. -/
theorem descentSign_roundUnknot {t : ℝ} (h1 : -1 < t) (h2 : t < 1) :
    descentSign roundUnknot (0, upFoot t) = 1 ∧ descentSign roundUnknot (0, downFoot t) = -1 :=
  ⟨Kontsevich.IntegralSanity.sign_roundUnknot_upFoot h1 h2,
    Kontsevich.IntegralSanity.sign_roundUnknot_downFoot h1 h2⟩

/-- Reversing the link changes the sign of every point that is not critical. -/
theorem descentSign_reverse {i : Fin n} {s : ℝ} (h : deriv (L.height i) s ≠ 0) :
    descentSign L.reverse (i, -s) = -descentSign L (i, s) := by
  have e : L.reverse.height i = fun u => L.height i (-u) := rfl
  unfold descentSign
  simp only [e, deriv_comp_neg, neg_neg]
  rcases lt_or_gt_of_ne h with h | h
  · rw [if_neg (by linarith), if_pos h, neg_neg]
  · rw [if_pos (by linarith), if_neg (by linarith)]

/-- The signs of the end points of a pairing multiply to `(-1)^↓`, where `↓` is the number of
end points at which the height decreases. -/
theorem prod_descentSign {m : ℕ} (P : Fin m → (Fin n × ℝ) × (Fin n × ℝ)) :
    ∏ j, descentSign L (P j).1 * descentSign L (P j).2 =
      (-1) ^ (Nat.card {j // deriv (L.height (P j).1.1) (P j).1.2 < 0} +
        Nat.card {j // deriv (L.height (P j).2.1) (P j).2.2 < 0}) := by
  classical
  have key : ∀ p : Fin m → Fin n × ℝ, ∏ j, descentSign L (p j) =
      (-1) ^ Nat.card {j // deriv (L.height (p j).1) (p j).2 < 0} := fun p => by
    unfold descentSign
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
  rw [Finset.prod_mul_distrib, key, key, pow_add]

/-! ### The form along a chord -/

/-- The form along a chord is the one of `Kontsevich.integral`. -/
theorem logForm_eq_chordForm (q : (Fin n × ℝ) × (Fin n × ℝ)) :
    logForm L q = integral.chordForm L q := rfl

/-- The form along a chord does not depend on the order of its end points. -/
theorem logForm_swap (q : (Fin n × ℝ) × (Fin n × ℝ)) : logForm L q.swap = logForm L q := by
  unfold logForm
  rw [← neg_div_neg_eq, neg_sub, neg_sub]
  rfl

/-- The form along a chord is the logarithmic derivative `d log (z - z') / dt` of the difference of
the complex coordinates, along any two branches of the link that have the height as parameter. -/
theorem logForm_eq_logDeriv {i i' : Fin n} {s s' : ℝ → ℝ} {t : ℝ} (hs : DifferentiableAt ℝ s t)
    (hs' : DifferentiableAt ℝ s' t) (h : ∀ᶠ u in nhds t, L.height i (s u) = u)
    (h' : ∀ᶠ u in nhds t, L.height i' (s' u) = u) :
    logForm L ((i, s t), (i', s' t)) =
      logDeriv (fun u => integral.planar L i (s u) - integral.planar L i' (s' u)) t := by
  have hz (j : Fin n) : Differentiable ℝ (integral.planar L j) := by
    have h0 := (L.contDiff_coord j 0).differentiable (by simp)
    have h1 := (L.contDiff_coord j 1).differentiable (by simp)
    have e : integral.planar L j = fun u => (L j u 0 : ℂ) + (L j u 1 : ℂ) * Complex.I :=
      funext fun u => Complex.mk_eq_add_mul_I _ _
    rw [e]
    exact (Complex.ofRealCLM.differentiable.comp h0).add
      ((Complex.ofRealCLM.differentiable.comp h1).mul_const _)
  have key {j : Fin n} {r : ℝ → ℝ} (hr : DifferentiableAt ℝ r t)
      (hj : ∀ᶠ u in nhds t, L.height j (r u) = u) :
      HasDerivAt (fun u => integral.planar L j (r u))
        (deriv (integral.planar L j) (r t) / deriv (L.height j) (r t)) t := by
    have hh : DifferentiableAt ℝ (L.height j) (r t) :=
      (L.contDiff_coord j 2).differentiable (by simp) _
    have h1 : deriv (L.height j) (r t) * deriv r t = 1 := by
      have := (hh.hasDerivAt.comp t hr.hasDerivAt).deriv
      rw [← this, Filter.EventuallyEq.deriv_eq (f₁ := L.height j ∘ r) (f := id) hj, deriv_id]
    have h2 := (hz j (r t)).hasDerivAt.scomp t hr.hasDerivAt
    have h3 : deriv r t • deriv (integral.planar L j) (r t) =
        deriv (integral.planar L j) (r t) / deriv (L.height j) (r t) := by
      have h4 : ((deriv (L.height j) (r t) : ℝ) : ℂ) * ((deriv r t : ℝ) : ℂ) = 1 := by
        exact_mod_cast h1
      rw [Complex.real_smul, eq_div_iff (left_ne_zero_of_mul_eq_one h4), mul_right_comm,
        mul_comm ((deriv r t : ℝ) : ℂ), h4, one_mul]
    exact h3 ▸ h2
  have h3 : HasDerivAt (fun u => integral.planar L i (s u) - integral.planar L i' (s' u)) _ t :=
    (key hs h).sub (key hs' h')
  rw [logDeriv_apply, h3.deriv]
  rfl

/-- Value. Along the chord of the round unknot at the height `t` we have `z - z' = 2 √(1 - t²)`, and
the form is `-t / (1 - t²)`. -/
theorem logForm_roundUnknot {t : ℝ} (h1 : -1 < t) (h2 : t < 1) :
    logForm roundUnknot ((0, upFoot t), (0, downFoot t)) = ((-t / (1 - t ^ 2) : ℝ) : ℂ) :=
  Kontsevich.IntegralSanity.chordForm_roundUnknot h1 h2

/-! ### The integrand of a pairing -/

/-- The integrand of the empty pairing is `1`. -/
theorem pairingWeight_zero (P : Fin 0 → (Fin n × ℝ) × (Fin n × ℝ)) : pairingWeight L P = 1 :=
  Finset.prod_of_isEmpty _

/-- Value. The pairing of the round unknot at the heights `t₁, …, t_m` has the integrand
`∏ t_j / (1 - t_j²)`: each chord has one descending end point. -/
theorem pairingWeight_roundUnknot {m : ℕ} {t : Fin m → ℝ} (h : ∀ j, -1 < t j ∧ t j < 1) :
    pairingWeight roundUnknot (fun j => ((0, upFoot (t j)), (0, downFoot (t j)))) =
      ((∏ j, t j / (1 - t j ^ 2) : ℝ) : ℂ) := by
  rw [Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  obtain ⟨e1, e2⟩ := descentSign_roundUnknot (h j).1 (h j).2
  rw [e1, e2, logForm_roundUnknot (h j).1 (h j).2, one_mul, neg_div, Complex.ofReal_neg, neg_mul_neg,
    one_mul]

/-- The integrand is the weight of a pairing in `Kontsevich.integral`. -/
theorem pairingWeight_eq_weight {m : ℕ} (P : Fin m → (Fin n × ℝ) × (Fin n × ℝ)) :
    pairingWeight L P = integral.weight L P := rfl

/-- The coefficient of a chord diagram in the Kontsevich integral of a knot, written with the
domain of integration, the horizontal chords and the integrand of a pairing. -/
theorem coefficient_knot
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (m : ℕ)
    (D : ChordDiagram.OnCircles 1) :
    integral.coefficient K m D = ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ m *
      ∫ t in domain K m, ∑ᶠ P ∈ {P : Fin m → (Fin 1 × ℝ) × (Fin 1 × ℝ) |
        (∀ j, P j ∈ horizontalChords K (t j)) ∧
          ChordDiagram.ofEndpoints (fun j b => bif b then (P j).2 else (P j).1) = D},
        pairingWeight K P := by
  rw [LevelsSanity.domain_knot, integral.coefficient_eq]
  simp only [mem_horizontalChords_iff_isChord]
  rfl

end Published2.KontsevichIntegral.PairingSanity
