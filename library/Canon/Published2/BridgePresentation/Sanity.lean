import Canon.Lemmas.Links2.BridgePresentation.Vertical
import Canon.Published2.BridgePresentation

/-!
# Tests for bridge presentations

Every presentation presents a link, which is unique up to a vertical homeomorphism of space. A
presented link is compact and meets the plane in the `2 n` end points, and its part above the plane
projects injectively. The round circle is presented by a segment, taken twice. Exchanging the two
families of arcs gives the mirror image.
-/

namespace Published2.BridgePresentation.Sanity

open unitInterval Set

variable {n : ℕ} {D D' : BridgePresentation n} {L L' : Set (EuclideanSpace ℝ (Fin 3))}

/-- Every bridge presentation presents a link. -/
theorem exists_presents (D : BridgePresentation n) : ∃ L, D.Presents L := by
  have hc : Continuous fun t : I => (t : ℝ) * (1 - t) :=
    continuous_subtype_val.mul (continuous_const.sub continuous_subtype_val)
  refine ⟨_, fun _ t => t * (1 - t), fun _ t => -(t * (1 - t)), fun _ => ⟨hc, hc.neg⟩,
    fun _ => by simp, fun _ t ht => ?_, rfl⟩
  have h := mul_pos (show (0 : ℝ) < t from ht.1) (sub_pos.2 (show (t : ℝ) < 1 from ht.2))
  exact ⟨h, neg_neg_iff_pos.2 h⟩

/-- Two links with the same bridge presentation differ by a homeomorphism that moves points only
vertically. -/
theorem exists_homeomorph (h : D.Presents L) (h' : D.Presents L') :
    ∃ Φ : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
      (∀ p, Φ p 0 = p 0 ∧ Φ p 1 = p 1) ∧ Φ '' L = L' :=
  h.exists_homeomorph h'

/-- Presented links are compact. -/
theorem isCompact_of_presents (h : D.Presents L) : IsCompact L := by
  obtain ⟨h, g, hc, -, -, rfl⟩ := h
  have key (f : Fin n → I → ℂ) (h : Fin n → I → ℝ) (hf : ∀ i, Continuous (f i))
      (hh : ∀ i, Continuous (h i)) :
      IsCompact (range fun q : Fin n × I =>
        (!₂[(f q.1 q.2).re, (f q.1 q.2).im, h q.1 q.2] : EuclideanSpace ℝ (Fin 3))) := by
    refine isCompact_range (continuous_prod_of_discrete_left.2 fun i =>
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_))
    fin_cases j
    exacts [Complex.continuous_re.comp (hf i), Complex.continuous_im.comp (hf i), hh i]
  convert (key D.over h D.continuous_over fun i => (hc i).1).union
    (key D.under g D.continuous_under fun i => (hc i).2) using 1
  ext p
  constructor
  · rintro ⟨i, t, rfl | rfl⟩
    exacts [.inl ⟨(i, t), rfl⟩, .inr ⟨(i, t), rfl⟩]
  · rintro (⟨⟨i, t⟩, rfl⟩ | ⟨⟨i, t⟩, rfl⟩)
    exacts [⟨i, t, .inl rfl⟩, ⟨i, t, .inr rfl⟩]

private theorem ends_or (t : I) : t = 0 ∨ t = 1 ∨ t ∈ Ioo 0 1 := by
  rcases (unitInterval.nonneg' (t := t)).eq_or_lt with e | e
  · exact .inl e.symm
  rcases (unitInterval.le_one' (t := t)).eq_or_lt with e' | e'
  · exact .inr (.inl e')
  · exact .inr (.inr ⟨e, e'⟩)

private theorem exists_over {h g : Fin n → I → ℝ}
    (he : ∀ i, h i 0 = 0 ∧ h i 1 = 0 ∧ g i 0 = 0 ∧ g i 1 = 0)
    (hp : ∀ i, ∀ t ∈ Ioo 0 1, 0 < h i t ∧ g i t < 0) {p : EuclideanSpace ℝ (Fin 3)}
    (hL : ∃ i t, p = !₂[(D.over i t).re, (D.over i t).im, h i t] ∨
      p = !₂[(D.under i t).re, (D.under i t).im, g i t]) (h0 : 0 ≤ p 2) :
    ∃ i t, p = !₂[(D.over i t).re, (D.over i t).im, h i t] := by
  obtain ⟨i, t, rfl | rfl⟩ := hL
  · exact ⟨i, t, rfl⟩
  have h0 : 0 ≤ g i t := h0
  have hm : D.under i t ∈ {z | ∃ i, z = D.over i 0 ∨ z = D.over i 1} ∧ g i t = 0 := by
    rw [D.ends_eq]
    rcases ends_or t with rfl | rfl | ht
    · exact ⟨⟨i, .inl rfl⟩, (he i).2.2.1⟩
    · exact ⟨⟨i, .inr rfl⟩, (he i).2.2.2⟩
    · exact absurd (hp i t ht).2 h0.not_gt
  obtain ⟨⟨j, e | e⟩, h3⟩ := hm
  · exact ⟨j, 0, by rw [e, h3, (he j).1]⟩
  · exact ⟨j, 1, by rw [e, h3, (he j).2.1]⟩

/-- The part of a presented link above the plane projects injectively to the plane. -/
theorem injOn_upper (hL : D.Presents L) :
    InjOn (fun p : EuclideanSpace ℝ (Fin 3) => (p 0, p 1)) (L ∩ {p | 0 ≤ p 2}) := by
  obtain ⟨h, g, -, he, hp, rfl⟩ := hL
  rintro p ⟨hp1, hp2⟩ q ⟨hq1, hq2⟩ e
  obtain ⟨i, t, rfl⟩ := exists_over he hp hp1 hp2
  obtain ⟨j, s, rfl⟩ := exists_over he hp hq1 hq2
  have e1 : D.over i t = D.over j s := Complex.ext (congrArg Prod.fst e) (congrArg Prod.snd e)
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (D.injective_over (a₁ := (i, t)) (a₂ := (j, s)) e1)
  rfl

/-- The points of a presented link above the plane lie over the bridges. -/
theorem exists_over_of_pos (hL : D.Presents L) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ L)
    (h0 : 0 < p 2) : ∃ i t, D.over i t = ⟨p 0, p 1⟩ := by
  obtain ⟨h, g, -, he, hp', rfl⟩ := hL
  obtain ⟨i, t, rfl⟩ := exists_over he hp' hp h0.le
  exact ⟨i, t, rfl⟩

/-- A link presented with `n` bridges meets the plane in `2 n` points. -/
theorem ncard_inter_plane (hL : D.Presents L) : (L ∩ {p | p 2 = 0}).ncard = 2 * n := by
  obtain ⟨h, g, -, he, hp, rfl⟩ := hL
  let b (e : Fin n × Bool) : I := if e.2 then 1 else 0
  let f (e : Fin n × Bool) : EuclideanSpace ℝ (Fin 3) :=
    !₂[(D.over e.1 (b e)).re, (D.over e.1 (b e)).im, 0]
  have hf : Function.Injective f := fun e e' h => by
    have e1 : D.over e.1 (b e) = D.over e'.1 (b e') :=
      Complex.ext (congrArg (fun p => p 0) h :) (congrArg (fun p => p 1) h :)
    have e2 := Prod.ext_iff.1 (D.injective_over (a₁ := (e.1, b e)) (a₂ := (e'.1, b e')) e1)
    refine Prod.ext e2.1 ?_
    have e3 : b e = b e' := e2.2
    obtain ⟨i, _ | _⟩ := e <;> obtain ⟨j, _ | _⟩ := e' <;> simp [b] at e3 ⊢
  have hr : ({p | ∃ i t, p = !₂[(D.over i t).re, (D.over i t).im, h i t] ∨
      p = !₂[(D.under i t).re, (D.under i t).im, g i t]} : Set (EuclideanSpace ℝ (Fin 3))) ∩
      {p | p 2 = 0} = range f := by
    ext p
    constructor
    · rintro ⟨hp1, hp2⟩
      obtain ⟨i, t, rfl⟩ := exists_over he hp hp1 (hp2 : _ = _).ge
      have h0 : h i t = 0 := hp2
      rcases ends_or t with rfl | rfl | ht
      · exact ⟨(i, false), by simp [f, b, h0]⟩
      · exact ⟨(i, true), by simp [f, b, h0]⟩
      · exact absurd h0 (hp i t ht).1.ne'
    · rintro ⟨⟨i, c⟩, rfl⟩
      refine ⟨⟨i, b (i, c), .inl ?_⟩, rfl⟩
      cases c
      · simp [f, b, (he i).1]
      · simp [f, b, (he i).2.1]
  rw [hr, ← Nat.card_coe_set_eq, Nat.card_range_of_injective hf, Nat.card_prod, Nat.card_fin,
    Nat.card_eq_fintype_card, Fintype.card_bool, mul_comm]

/-- The unit circle in a vertical plane has a presentation with one bridge. -/
theorem exists_presents_circle :
    ∃ D : BridgePresentation 1, D.Presents {p | p 1 = 0 ∧ p 0 ^ 2 + p 2 ^ 2 = 1} := by
  have hc : Continuous fun t : I => ((2 * t - 1 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp ((continuous_const.mul continuous_subtype_val).sub
      continuous_const)
  have hi : Function.Injective fun p : Fin 1 × I => ((2 * p.2 - 1 : ℝ) : ℂ) := fun p q h => by
    have h1 : (2 * p.2 - 1 : ℝ) = 2 * q.2 - 1 := Complex.ofReal_injective h
    exact Prod.ext (Subsingleton.elim _ _) (Subtype.ext (by linarith))
  have hr : Continuous fun t : I => 2 * √((t : ℝ) * (1 - t)) := continuous_const.mul
    (continuous_subtype_val.mul (continuous_const.sub continuous_subtype_val)).sqrt
  refine ⟨⟨fun _ t => ((2 * t - 1 : ℝ) : ℂ), fun _ t => ((2 * t - 1 : ℝ) : ℂ), fun _ => hc,
    fun _ => hc, hi, hi, rfl⟩, fun _ t => 2 * √(t * (1 - t)), fun _ t => -(2 * √(t * (1 - t))),
    fun _ => ⟨hr, hr.neg⟩, fun _ => by simp, fun _ t ht => ?_, ?_⟩
  · have h := mul_pos (show (0 : ℝ) < t from ht.1) (sub_pos.2 (show (t : ℝ) < 1 from ht.2))
    have h' := mul_pos two_pos (Real.sqrt_pos.2 h)
    exact ⟨h', neg_neg_iff_pos.2 h'⟩
  · have key (t : I) : (2 * √((t : ℝ) * (1 - t))) ^ 2 = 4 * (t * (1 - t)) := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg t.2.1 (sub_nonneg.2 t.2.2))]
      norm_num
    ext p
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : 0 ≤ (p 0 + 1) / 2 ∧ (p 0 + 1) / 2 ≤ 1 := by
        constructor <;> nlinarith [sq_nonneg (p 2)]
      have h4 := key ⟨_, h3⟩
      have h5 : p 2 ^ 2 = (2 * √((p 0 + 1) / 2 * (1 - (p 0 + 1) / 2))) ^ 2 := by
        rw [h4]
        linarith
      refine ⟨0, ⟨_, h3⟩, (sq_eq_sq_iff_eq_or_eq_neg.1 h5).imp (fun h => ?_) fun h => ?_⟩ <;>
      · ext k
        fin_cases k
        · simp
          ring
        · simpa using h1
        · exact h
    · rintro ⟨i, t, rfl | rfl⟩
      · exact ⟨Complex.ofReal_im (2 * (t : ℝ) - 1), by
          change (2 * (t : ℝ) - 1) ^ 2 + (2 * √((t : ℝ) * (1 - t))) ^ 2 = 1
          rw [key]
          ring⟩
      · exact ⟨Complex.ofReal_im (2 * (t : ℝ) - 1), by
          change (2 * (t : ℝ) - 1) ^ 2 + (-(2 * √((t : ℝ) * (1 - t)))) ^ 2 = 1
          rw [neg_sq, key]
          ring⟩

/-- Exchanging the bridges with the other arcs gives the mirror image of the link. -/
theorem presents_mirror (h : D'.over = D.under) (h' : D'.under = D.over) (hL : D.Presents L) :
    D'.Presents {p | !₂[p 0, p 1, -p 2] ∈ L} := by
  obtain ⟨a, b, hc, he, hp, rfl⟩ := hL
  refine ⟨fun i t => -b i t, fun i t => -a i t, fun i => ⟨(hc i).2.neg, (hc i).1.neg⟩,
    fun i => by simp [he i],
    fun i t ht => ⟨neg_pos.2 (hp i t ht).2, neg_neg_iff_pos.2 (hp i t ht).1⟩, ?_⟩
  rw [h, h']
  ext p
  have e (x y a : ℝ) :
      (!₂[p 0, p 1, -p 2] : EuclideanSpace ℝ (Fin 3)) = !₂[x, y, a] ↔ p = !₂[x, y, -a] := by
    constructor
    · intro h
      ext k
      fin_cases k
      exacts [(congrArg (fun q => q 0) h :), (congrArg (fun q => q 1) h :),
        neg_eq_iff_eq_neg.1 (congrArg (fun q => q 2) h :)]
    · rintro rfl
      simp
  exact exists_congr fun i => exists_congr fun t =>
    (or_congr (e _ _ _) (e _ _ _)).trans or_comm

end Published2.BridgePresentation.Sanity
