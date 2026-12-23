import Canon.Other.Proofs.Lemmas.Skein.Bigon.CanonicalBasis
import Canon.Other.Proofs.Lemmas.Skein.Bigon.EdgeMoves
import Canon.Other.Proofs.Lemmas.Skein.Stated.Relators

/-!
# Exchanging the left ends of two chords

Two chords whose left heights are consecutive, the lower one at the bottom, equal a power of `u²`
times the chords with these heights exchanged, provided that the bottom sign on the left is not
below the top one.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Skein.Bigon

variable {bl bt : ℝ}

/-- Two chords at `y = ±1/4` whose heights rise with the position on the left. -/
def risingChords (bl bt : ℝ) : Fin 2 → StripCurve := fun i =>
  graphCurve (![fun _ => -(1 / 4), fun _ => 1 / 4] i)
    (![pairChordHeight (7 / 16) bl, pairChordHeight (9 / 16) bt] i)

lemma isPairPart_risingChords (hl : bl ∈ Ioo (0 : ℝ) 1) (ht : bt ∈ Ioo (0 : ℝ) 1) (hne : bl ≠ bt) :
    IsPairPart bl bt (fun i : Fin 0 => i.elim0) (risingChords bl bt) :=
  (isGraphPair_chords hl ht (by norm_num) (by norm_num) (by norm_num)).isPairPart hne

/-- A linear family of caps next to a fixed turnback. -/
lemma isPairPart_mix_cap {ξ η ζ ξ' η' ζ' : ℝ → ℝ} (h : IsCap ξ η ζ) (h' : IsCap ξ' η' ζ')
    (hl : bl ∈ Ioo (0 : ℝ) 1) (ht : bt ∈ Ioo (0 : ℝ) 1) (hne : bl ≠ bt) {p : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) 1) :
    IsPairPart bl bt (fun i : Fin 0 => StripCurve.mix p i.elim0 i.elim0) fun i =>
      StripCurve.mix p (![uCurve ξ η ζ, turnedArc bl bt 0] i)
        (![uCurve ξ' η' ζ', turnedArc bl bt 0] i) := by
  have hm := isPairPart_cap_turn (h.mix h' hp) (isTurn_smoothing (bl := bl) (bt := bt) hl ht) hne
    fun s _ => turned_ge s
  convert hm using 1
  funext i
  fin_cases i
  · rfl
  · show StripCurve.mix p (turnedArc bl bt 0) (turnedArc bl bt 0) = turnedArc bl bt 0
    simp [StripCurve.mix, sub_mul, sub_add_cancel]

open BigonSkeinAlgebra (mk_eq_of_isIsotopic)
open StatedSkeinAlgebra

variable {R : Type*} [CommRing R] {u : Rˣ} {k : ℕ} (K : Bystanders k bl bt)
  (hl : bl ∈ Ioo (0 : ℝ) 1) (ht : bt ∈ Ioo (0 : ℝ) 1) (hne : bl ≠ bt) (η η' μ μ' : ℤˣ)

lemma mk_risingChords :
    mk bigon.puncturedOrientation u
        (K.stated (isPairPart_risingChords hl ht hne) ![η, η'] ![μ, μ']) =
      ((u ^ 2 : Rˣ) : R) • mk bigon.puncturedOrientation u
          (K.stated (isPairPart_turned hl ht hne) ![η', μ] ![η, μ']) +
        (↑(u ^ 2)⁻¹ : R) • mk bigon.puncturedOrientation u
          (K.stated (isPairPart_edgeChords hl ht hne) ![η', η] ![μ, μ']) := by
  have hc := isGraphPair_chords hl ht (show (7 / 16 : ℝ) ∈ Ioo (1 / 4 : ℝ) (3 / 4) by norm_num)
    (show (9 / 16 : ℝ) ∈ Ioo (1 / 4 : ℝ) (3 / 4) by norm_num) (by norm_num)
  have hx := isGraphPair_crossing (bl := bl) (bt := bt) hl ht
  have hs := isGraphPair_split (bl := bl) (bt := bt) hl ht
  have he := isGraphPair_chords hl ht (show (9 / 16 : ℝ) ∈ Ioo (1 / 4 : ℝ) (3 / 4) by norm_num)
    (show (7 / 16 : ℝ) ∈ Ioo (1 / 4 : ℝ) (3 / 4) by norm_num) (by norm_num)
  rw [mk_eq_of_isIsotopic (K.isIsotopic _ (hx.isPairPart hne) ![η, η'] ![μ, μ'] fun p hp => ?_),
    mk_kauffman (K.isStatedKauffmanTriple hl ht hne η η' μ μ'),
    mk_eq_of_isIsotopic (K.isIsotopic (hs.isPairPart hne) (isPairPart_edgeChords hl ht hne)
      ![η', η] ![μ, μ'] fun p hp => ?_)]
  · have e : splitTop 0 = 1 / 4 := by
      rw [splitTop_eq (by norm_num [crossParam]), crossY_of_le_neg_two (by norm_num [crossParam])]
      norm_num
    have hm := hs.mix he hp
      (fun t _ => .inl ⟨show -splitTop t < splitTop t by linarith [splitTop_pos t], by simp⟩)
      (.inr ⟨by norm_num [splitHeight, pairHeight_zero, e],
        by norm_num [pairChordHeight, isProfile_lateRamp.zero]⟩)
    convert hm.isPairPart hne using 1
    funext i
    simp only [StripCurve.mix, edgeChords, graphCurve, StripCurve.mk.injEq]
    exact ⟨funext fun t => by simp only [id_eq]; ring, trivial, trivial⟩
  · have e : crossY (crossParam 0) = -(1 / 4) := crossY_of_le_neg_two (by norm_num [crossParam])
    have b : bend (crossParam 0 ^ 2) = 0 := bend_sq_eq_zero (by norm_num [crossParam])
    have hm := hc.mix hx hp
      (fun t h => .inr ⟨by norm_num [pairChordHeight, lateRamp_of_le h.2],
        crossingHeight_zero_lt_one h.2⟩)
      (.inl ⟨by norm_num [pairChordHeight, isProfile_lateRamp.zero],
        by norm_num [crossingHeight, pairHeight_zero, e, b]⟩)
    convert hm.isPairPart hne using 1
    funext i
    simp only [StripCurve.mix, risingChords, graphCurve, StripCurve.mk.injEq]
    exact ⟨funext fun t => by simp only [id_eq]; ring, trivial, trivial⟩

lemma mk_farArc :
    mk bigon.puncturedOrientation u
        (K.stated (isPairPart_farArc hl ht hne) (fun _ => μ) fun _ => μ') =
      mk bigon.puncturedOrientation u
        (K.stated ((isTurn_smoothing hl ht).isPairPart hne) (fun _ => μ) fun _ => μ') := by
  refine mk_eq_of_isIsotopic (K.isIsotopic _ _ _ _ fun p hp => ?_)
  convert ((isTurn_far hl ht).mix (isTurn_smoothing hl ht) hp).isPairPart hne using 1
  funext i; rfl

lemma mk_turned (ε ε' : ℤˣ) :
    mk bigon.puncturedOrientation u
        (K.stated (isPairPart_turned hl ht hne) ![ε, μ] ![ε', μ']) =
      mk bigon.puncturedOrientation u
        (K.stated (isPairPart_roundCap hl ht hne) ![ε, μ] ![ε', μ']) :=
  mk_eq_of_isIsotopic (K.isIsotopic _ _ _ _ fun _ hp =>
    isPairPart_mix_cap isCap_smoothing isCap_round hl ht hne hp)

lemma mk_strandCap (ε ε' : ℤˣ) :
    mk bigon.puncturedOrientation u
        (K.stated (isPairPart_strandCap hl ht hne) ![ε, μ] ![ε', μ']) =
      mk bigon.puncturedOrientation u
        (K.stated (isPairPart_roundCap hl ht hne) ![ε, μ] ![ε', μ']) :=
  mk_eq_of_isIsotopic (K.isIsotopic _ _ _ _ fun _ hp =>
    isPairPart_mix_cap isCap_strands isCap_round hl ht hne hp)

lemma mk_strandOval :
    mk bigon.puncturedOrientation u
        (K.stated (isPairPart_strandOval hl ht hne) (fun _ => μ) fun _ => μ') =
      -(((u ^ 2 : Rˣ) : R) ^ 2 + (↑(u ^ 2)⁻¹ : R) ^ 2) • mk bigon.puncturedOrientation u
        (K.stated ((isTurn_smoothing hl ht).isPairPart hne) (fun _ => μ) fun _ => μ') := by
  rw [← mk_trivialLoop (K.isStatedTrivialLoop hl ht hne (fun _ => μ) fun _ => μ')]
  refine mk_eq_of_isIsotopic (K.isIsotopic _ _ _ _ fun p hp => ?_)
  convert (isOval_strands.mix isOval_round hp).isPairPart
    (isTurn_smoothing (bl := bl) (bt := bt) hl ht) hne (fun s _ => turned_ge s) using 1
  · funext i
    simp only [StripCurve.mix, strandOval, roundOval, ovalCurve, StripCurve.mk.injEq]
    exact ⟨funext fun t => by ring, trivial, trivial⟩
  · funext i
    simp [StripCurve.mix, turnedArc, sub_mul, sub_add_cancel]

/-- The exchange of the left heights of two chords. -/
theorem mk_exchange (h : η' ≤ η) :
    mk bigon.puncturedOrientation u
        (K.stated (isPairPart_risingChords hl ht hne) ![η, η'] ![μ, μ']) =
      (((u ^ 2) ^ (if η = η' then (-1 : ℤ) else 1) : Rˣ) : R) •
        mk bigon.puncturedOrientation u
          (K.stated (isPairPart_edgeChords hl ht hne) ![η, η'] ![μ, μ']) := by
  rw [mk_risingChords K hl ht hne, mk_turned K hl ht hne]
  rcases eq_or_ne η η' with rfl | hη
  · rw [mk_capExtension_self (K.isCapExtension hl ht hne μ μ' η η), smul_zero, zero_add,
      if_pos rfl, zpow_neg_one]
  obtain ⟨rfl, rfl⟩ : η = 1 ∧ η' = -1 := by
    rcases Int.units_eq_one_or η with rfl | rfl <;> rcases Int.units_eq_one_or η' with rfl | rfl
    · exact absurd rfl hη
    · exact ⟨rfl, rfl⟩
    · exact absurd h (by decide)
    · exact absurd rfl hη
  rw [← mk_strandCap K hl ht hne, mk_boundaryTriple (K.isBoundaryTriple_cap hl ht hne μ μ'),
    mk_boundaryTriple (K.isBoundaryTriple_chords hl ht hne μ μ'), mk_strandCap K hl ht hne,
    mk_capExtension (K.isCapExtension hl ht hne μ μ' 1 (-1)), mk_strandOval K hl ht hne,
    mk_farArc K hl ht hne,
    if_neg hη, zpow_one]
  have hu : (u : R) * (↑u⁻¹ : R) = 1 := by simp
  set x := (u : R)
  set y := (↑u⁻¹ : R)
  have e1 : ((u ^ 2 : Rˣ) : R) = x ^ 2 := Units.val_pow_eq_pow_val u 2
  have e2 : (↑(u ^ 2)⁻¹ : R) = y ^ 2 := by rw [← inv_pow, Units.val_pow_eq_pow_val]
  rw [e1, e2]
  match_scalars
  · linear_combination (-(y ^ 3) * (x * y + 1)) * hu
  · linear_combination (x ^ 2 * (x * y + 1)) * hu

end Canon.Skein.Bigon

end
