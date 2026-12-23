/-
Tests of `TangleB.IsStringLink.meridianHom` and `TangleB.IsStringLink.IsZeroFramedLongitudeWord`: the
framing, the dependence on the term of the lower central series, the longitudes of the trivial
string link, the class of a string in the complement of the other strings, the direction, the
independence and the order of the product of the meridians, the linking number of the full
twist, a parallel and longitude words of its strings, the longitude loops of its parallels, and
its two longitudes as words in the meridians modulo every term of the lower central series.  For
every string link: the meridians are induced by the inclusion of the punctured top face and are
isomorphisms modulo each term of the lower central series, and the longitude of a string, modulo
such a term, exists and is unique.
-/
import Canon.Tangle.Longitude
import Canon.Lemmas.Checks.StringLinkMeridians
import Canon.Lemmas.Checks.TopFaceMeridians
import Canon.Lemmas.GroupTheory.MagnusOrder
import Canon.Lemmas.Tangle.LongitudeLoop
import Canon.Lemmas.Tangle.LongitudeWinding
import Canon.Lemmas.Tangle.StrandClass
import Canon.Lemmas.Tangle.TwoHelixLongitudeLoop
import Canon.Lemmas.Tangle.TwoHelixParallel
import Canon.Lemmas.Tangle.TwoHelixWord

namespace TangleB

open Set unitInterval
open scoped Real

/-! ### Longitude words: general properties -/

namespace IsStringLink

variable {n : ℕ} {p : Fin n → ℝ} {L : TangleB n 0}

/-- The framing is zero: in a word for the longitude of the `j`-th string, modulo any term of
the lower central series, the exponent sum of `x_j` vanishes. -/
theorem IsZeroFramedLongitudeWord.sum_map_eq_zero {hL : L.IsStringLink p} {k : ℕ} {j : Fin n}
    {w : FreeGroup (Fin n)} (hw : hL.IsZeroFramedLongitudeWord k j w) :
    FreeGroup.sum (FreeGroup.map (fun i => if i = j then (1 : ℤ) else 0) w) = 0 := by
  have h := hw.1
  rw [FreeGroup.lift_ofAdd_eq] at h
  exact h

/-- The letter `x_j` is not a word for the longitude of the `j`-th string, modulo any term of
the lower central series: its framing is one. -/
theorem not_isZeroFramedLongitudeWord_of (hL : L.IsStringLink p) (k : ℕ) (j : Fin n) :
    ¬hL.IsZeroFramedLongitudeWord k j (FreeGroup.of j) := by
  intro hw
  have h := hw.sum_map_eq_zero
  simp at h

/-- Modulo the first term of the lower central series, the whole group, the condition is only
that of the framing: if the `j`-th string has a parallel, the words for its longitude modulo
the first term are the words in which `x_j` has exponent sum zero. -/
theorem isZeroFramedLongitudeWord_zero_iff (hL : L.IsStringLink p) {j : Fin n} {d : ℝ}
    {c : C(I, ℝ × ℝ × ℝ)} (hc : L.IsParallel p j d c) (w : FreeGroup (Fin n)) :
    hL.IsZeroFramedLongitudeWord 0 j w ↔
      FreeGroup.sum (FreeGroup.map (fun i => if i = j then (1 : ℤ) else 0) w) = 0 := by
  refine ⟨fun hw => hw.sum_map_eq_zero, fun hw => ⟨?_, d, c, hc, ?_⟩⟩
  · rw [FreeGroup.lift_ofAdd_eq, hw]
    rfl
  · rw [Subgroup.lowerCentralSeries_zero]
    exact Subgroup.mem_top _

/-- A word for the longitude modulo a term of the lower central series is one modulo every
earlier term. -/
theorem IsZeroFramedLongitudeWord.of_le {hL : L.IsStringLink p} {k k' : ℕ} {j : Fin n}
    {w : FreeGroup (Fin n)} (hw : hL.IsZeroFramedLongitudeWord k j w) (hk : k' ≤ k) :
    hL.IsZeroFramedLongitudeWord k' j w := by
  obtain ⟨h1, d, c, hc, h2⟩ := hw
  exact ⟨h1, d, c, hc, Subgroup.lowerCentralSeries_antitone _ hk h2⟩

/-- The words for the longitude modulo `Γ_(k+2)` form cosets of the `(k + 2)`-nd term of the
lower central series of the free group: multiplying such a word by an element of that term
gives another one. -/
theorem IsZeroFramedLongitudeWord.mul_right {hL : L.IsStringLink p} {k : ℕ} {j : Fin n}
    {w u : FreeGroup (Fin n)} (hw : hL.IsZeroFramedLongitudeWord (k + 1) j w)
    (hu : u ∈ (⊤ : Subgroup (FreeGroup (Fin n))).lowerCentralSeries (k + 1)) :
    hL.IsZeroFramedLongitudeWord (k + 1) j (w * u) := by
  obtain ⟨h1, d, c, hc, h2⟩ := hw
  refine ⟨?_, d, c, hc, ?_⟩
  · rw [FreeGroup.lift_ofAdd_eq] at h1 ⊢
    rw [map_mul, FreeGroup.sum.map_mul, FreeGroup.sum_map_eq_zero_of_mem_lowerCentralSeries _ hu,
      add_zero]
    exact h1
  · rw [map_mul, mul_inv_rev, mul_assoc]
    exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (hL.meridianHom_mem_lowerCentralSeries hu)) h2

/-- The meridian of a string dies in the complement of the other strings: its image in the
fundamental group of the complement, in the box, of the strings other than the `j`-th is
trivial. So the images there of the words in the meridians are those of the words in the
meridians of the other strings. -/
theorem othersMeridianHom_of (hL : L.IsStringLink p) (j : Fin n) :
    hL.othersMeridianHom j (FreeGroup.of j) = 1 :=
  hL.othersMeridianHom_of_self j

/-- The homotopy class of a string in the complement of the other strings, the invariant of
Chmutov–Duzhin–Mostovoy, 12.7.2, is the image of the longitude. Delete the letters `x_j` from a
word for the longitude of the `j`-th string modulo `Γ_(k+1)`: the word in the meridians of the
other strings that remains represents, in the fundamental group of the complement of the other
strings and modulo its `(k + 1)`-st lower central term, the class of the loop that runs from the
base point through the top face to the initial point of the string, down the string itself, and
back through the bottom face and up the front face. -/
theorem IsZeroFramedLongitudeWord.strandLoop_mem {hL : L.IsStringLink p} {k : ℕ} {j : Fin n}
    {w : FreeGroup (Fin n)} (hw : hL.IsZeroFramedLongitudeWord k j w) :
    (hL.othersMeridianHom j (FreeGroup.lift
        (fun i => if i = j then (1 : FreeGroup (Fin n)) else FreeGroup.of i) w))⁻¹ *
      MulOpposite.op (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (hL.strandLoop j))) ∈
        (⊤ : Subgroup (FundamentalGroup ↥(L.othersComplement j)
          (L.othersInclusion j L.basePoint))ᵐᵒᵖ).lowerCentralSeries k := by
  rw [hL.othersMeridianHom_lift_delete j w]
  exact hw.othersMeridianHom_inv_mul_strandLoop_mem

/-- The order of the product: the image of `x_i x_l` under the meridians is the class of the
loop that runs first along the loop of `x_i` and then along the loop of `x_l`. -/
theorem meridianHom_of_mul_of (hL : L.IsStringLink p) (i l : Fin n) :
    hL.meridianHom (FreeGroup.of i * FreeGroup.of l) =
      MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((hL.meridianLoop i).trans (hL.meridianLoop l)))) := by
  rw [map_mul]
  show FreeGroup.lift _ (FreeGroup.of i) * FreeGroup.lift _ (FreeGroup.of l) = _
  rw [FreeGroup.lift_apply_of, FreeGroup.lift_apply_of, ← MulOpposite.op_mul,
    FundamentalGroup.mul_def]
  rfl

end IsStringLink

/-! ### The trivial string link -/

section Vertical

variable {n : ℕ} (h : ℝ) (hh : 0 < h) (p : Fin n → ℝ) (hp : Function.Injective p)
  (hpw : ∀ i, p i ∈ Ioo (0 : ℝ) 1)

/-- In the group of the trivial string link, the loop of the straight parallel in front of a
strand is trivial. -/
theorem fromPath_longitudeLoop_verticalStrands
    (hL : (verticalStrands 1 h one_pos hh p hp hpw).IsStringLink p) (j : Fin n) {d : ℝ}
    (hd : 0 < d) (hd1 : d ≤ 1) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      (hL.longitudeLoop (isParallel_verticalStrands h hh p hp hpw j hd hd1))) = 1 :=
  hL.fromPath_longitudeLoop_eq_one _ (fun _ => neg_neg_of_pos hd)
    fun _ hq => (verticalStrands_carrier_snd h hh p hp hpw hq).ge

/-- The trivial string link: the trivial word is a word for the longitude of every strand,
modulo every term of the lower central series. -/
theorem isZeroFramedLongitudeWord_verticalStrands_one
    (hL : (verticalStrands 1 h one_pos hh p hp hpw).IsStringLink p) (k : ℕ) (j : Fin n) :
    hL.IsZeroFramedLongitudeWord k j 1 := by
  refine ⟨map_one _, 1, _, isParallel_verticalStrands h hh p hp hpw j one_pos le_rfl, ?_⟩
  rw [map_one, inv_one, one_mul,
    fromPath_longitudeLoop_verticalStrands h hh p hp hpw hL j one_pos le_rfl, MulOpposite.op_one]
  exact Subgroup.one_mem _

/-- The trivial string link: every element of the `(k + 1)`-st term of the lower central series
of the free group is a word for the longitude of every strand modulo `Γ_(k+1)`. -/
theorem isZeroFramedLongitudeWord_verticalStrands_of_mem
    (hL : (verticalStrands 1 h one_pos hh p hp hpw).IsStringLink p) (k : ℕ) (j : Fin n)
    {u : FreeGroup (Fin n)}
    (hu : u ∈ (⊤ : Subgroup (FreeGroup (Fin n))).lowerCentralSeries (k + 1)) :
    hL.IsZeroFramedLongitudeWord (k + 1) j u := by
  have h1 := (isZeroFramedLongitudeWord_verticalStrands_one h hh p hp hpw hL (k + 1) j).mul_right hu
  rwa [one_mul] at h1

end Vertical

/-- The trivial long knot: modulo every term of the lower central series, the only word for the
longitude of the vertical strand is the trivial word. -/
theorem isZeroFramedLongitudeWord_verticalStrands_single_iff (h : ℝ) (hh : 0 < h) (p : Fin 1 → ℝ)
    (hp : Function.Injective p) (hpw : ∀ i, p i ∈ Ioo (0 : ℝ) 1)
    (hL : (verticalStrands 1 h one_pos hh p hp hpw).IsStringLink p) (k : ℕ)
    (w : FreeGroup (Fin 1)) : hL.IsZeroFramedLongitudeWord k 0 w ↔ w = 1 := by
  refine ⟨fun hw => FreeGroup.eq_one_of_sum_map_eq_zero_of_unique ?_, fun hw => ?_⟩
  · have h1 := hw.sum_map_eq_zero
    have h2 : (fun i : Fin 1 => if i = 0 then (1 : ℤ) else 0) = fun _ => 1 := by
      funext i
      simp [Subsingleton.elim i 0]
    rwa [h2] at h1
  · rw [hw]
    exact isZeroFramedLongitudeWord_verticalStrands_one h hh p hp hpw hL k 0

/-! ### The meridians of the trivial string link and of the full twist -/

section VerticalMeridians

variable {n : ℕ} (h : ℝ) (hh : 0 < h) (p : Fin n → ℝ) (hp : Function.Injective p)
  (hpw : ∀ i, p i ∈ Ioo (0 : ℝ) 1)

/-- The meridians turn clockwise. Every loop that represents the meridian `x_l` of the trivial
string link turns once clockwise around the `l`-th strand and does not turn around the other
strands: the horizontal position `(x - p i) + y i` of the loop relative to the `i`-th strand has
a continuous logarithm, which changes along the loop by `-2 π i` if `l = i` and by `0`
otherwise. -/
theorem exists_log_of_meridianHom_of_eq
    (hL : (verticalStrands 1 h one_pos hh p hp hpw).IsStringLink p) (i l : Fin n)
    (γ : Path (verticalStrands 1 h one_pos hh p hp hpw).basePoint
      (verticalStrands 1 h one_pos hh p hp hpw).basePoint)
    (hγ : hL.meridianHom (FreeGroup.of l) =
      MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) :
    ∃ ℓ : I → ℂ, Continuous ℓ ∧
      (∀ t, Complex.exp (ℓ t) =
        (((γ t : ℝ × ℝ × ℝ).1 - p i : ℝ) : ℂ) + ((γ t : ℝ × ℝ × ℝ).2.1 : ℂ) * Complex.I) ∧
      ℓ 1 - ℓ 0 = if l = i then -(2 * π * Complex.I) else 0 := by
  have hi := verticalStrands_arc_eq 1 h one_pos hh p hp hpw i
  have h1 := hL.helixHom_meridianHom_of hi l
  rw [hγ] at h1
  have h2 : Complex.pathLogChange (fun q : (verticalStrands 1 h one_pos hh p hp hpw).complement =>
      helixPhase (p i) 0 (verticalStrands 1 h one_pos hh p hp hpw).height 0 q) γ =
      if l = i then -(2 * π * Complex.I) else 0 := Multiplicative.ofAdd.injective h1
  obtain ⟨ℓ, hℓ, hexp⟩ := Complex.exists_continuous_log_of_ne_zero
    (γ := fun t => helixPhase (p i) 0 (verticalStrands 1 h one_pos hh p hp hpw).height 0 (γ t))
    ((continuous_helixPhase _ _ _ _).comp (continuous_subtype_val.comp γ.continuous))
    fun t => helixPhase_ne_zero_of_mem_complement _ i hi (γ t).2
  refine ⟨ℓ, hℓ, fun t => ?_, ?_⟩
  · rw [hexp]
    simp [helixPhase]
  · rw [← Complex.logChange_eq hℓ hexp]
    exact h2

/-- The meridians of the trivial string link are independent: in a word whose image under the
meridians is trivial, every letter has exponent sum zero. -/
theorem sum_map_eq_zero_of_meridianHom_eq_one
    (hL : (verticalStrands 1 h one_pos hh p hp hpw).IsStringLink p) {w : FreeGroup (Fin n)}
    (hw : hL.meridianHom w = 1) (i : Fin n) :
    FreeGroup.sum (FreeGroup.map (fun l => if l = i then (1 : ℤ) else 0) w) = 0 := by
  have h1 := hL.helixHom_meridianHom (verticalStrands_arc_eq 1 h one_pos hh p hp hpw i) w
  rw [hw, map_one, FreeGroup.lift_ofAdd_eq] at h1
  have h2 : -(2 * π * Complex.I) * ((FreeGroup.sum (FreeGroup.map
      (fun l => if l = i then (1 : ℤ) else 0) w) : ℤ) : ℂ) = 0 :=
    (Multiplicative.ofAdd.injective h1).symm
  have h3 : (2 * π * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero]
  rcases mul_eq_zero.1 h2 with h4 | h4
  · exact absurd (neg_eq_zero.1 h4) h3
  · exact_mod_cast h4

/-- The meridians of the trivial string link are not trivial, and the meridians of different
strands are different elements of the group. -/
theorem meridianHom_of_ne (hL : (verticalStrands 1 h one_pos hh p hp hpw).IsStringLink p)
    (i l : Fin n) :
    hL.meridianHom (FreeGroup.of i) ≠ 1 ∧
      (i ≠ l → hL.meridianHom (FreeGroup.of i) ≠ hL.meridianHom (FreeGroup.of l)) := by
  refine ⟨fun h1 => ?_, fun hil h1 => ?_⟩
  · have h2 := sum_map_eq_zero_of_meridianHom_eq_one h hh p hp hpw hL h1 i
    simp at h2
  · have h2 : hL.meridianHom (FreeGroup.of i * (FreeGroup.of l)⁻¹) = 1 := by
      rw [map_mul, map_inv, h1, mul_inv_cancel]
    have h3 := sum_map_eq_zero_of_meridianHom_eq_one h hh p hp hpw hL h2 i
    simp [Ne.symm hil] at h3

end VerticalMeridians

/-- The meridians of the full twist of two strands are independent as well: in a word whose
image under the meridians is trivial, both letters have exponent sum zero. -/
theorem sum_map_eq_zero_of_meridianHom_twoHelix_eq_one (h : ℝ) (hh : 0 < h) {p : Fin 2 → ℝ}
    (hL : (twoHelix h hh (2 * π) Real.sin_two_pi).IsStringLink p) {w : FreeGroup (Fin 2)}
    (hw : hL.meridianHom w = 1) (i : Fin 2) :
    FreeGroup.sum (FreeGroup.map (fun l => if l = i then (1 : ℤ) else 0) w) = 0 := by
  have h1 := hL.helixHom_meridianHom (twoHelix_arc_eq h hh (2 * π) Real.sin_two_pi i) w
  rw [hw, map_one, FreeGroup.lift_ofAdd_eq] at h1
  have h2 : -(2 * π * Complex.I) * ((FreeGroup.sum (FreeGroup.map
      (fun l => if l = i then (1 : ℤ) else 0) w) : ℤ) : ℂ) = 0 :=
    (Multiplicative.ofAdd.injective h1).symm
  have h3 : (2 * π * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero]
  rcases mul_eq_zero.1 h2 with h4 | h4
  · exact absurd (neg_eq_zero.1 h4) h3
  · exact_mod_cast h4

/-! ### Longitudes and linking numbers -/

/-- The trivial string link, modulo the second and the later terms of the lower central series:
in a word for the longitude of a strand every letter has exponent sum zero, the linking numbers
of the strands. -/
theorem IsStringLink.IsZeroFramedLongitudeWord.sum_map_eq_zero_verticalStrands {n : ℕ} {h : ℝ}
    {hh : 0 < h} {p : Fin n → ℝ} {hp : Function.Injective p} {hpw : ∀ i, p i ∈ Ioo (0 : ℝ) 1}
    {hL : (verticalStrands 1 h one_pos hh p hp hpw).IsStringLink p} {k : ℕ} {j : Fin n}
    {w : FreeGroup (Fin n)} (hw : hL.IsZeroFramedLongitudeWord (k + 1) j w) (i : Fin n) :
    FreeGroup.sum (FreeGroup.map (fun l => if l = i then (1 : ℤ) else 0) w) = 0 := by
  by_cases hij : i = j
  · rw [hij]
    exact hw.sum_map_eq_zero
  · have h1 := verticalStrands_lift_of_isZeroFramedLongitudeWord hL hij (Nat.le_add_left 1 k) hw
    rw [FreeGroup.lift_ofAdd_eq] at h1
    exact Multiplicative.ofAdd.injective h1

/-- The trivial string link modulo the second term of the lower central series: the words for
the longitude of a strand are the words in which every letter has exponent sum zero, which are
the elements of the commutator subgroup of the free group. -/
theorem isZeroFramedLongitudeWord_one_verticalStrands_iff {n : ℕ} (h : ℝ) (hh : 0 < h)
    (p : Fin n → ℝ) (hp : Function.Injective p) (hpw : ∀ i, p i ∈ Ioo (0 : ℝ) 1)
    (hL : (verticalStrands 1 h one_pos hh p hp hpw).IsStringLink p) (j : Fin n)
    (w : FreeGroup (Fin n)) :
    hL.IsZeroFramedLongitudeWord 1 j w ↔
      ∀ i : Fin n, FreeGroup.sum (FreeGroup.map (fun l => if l = i then (1 : ℤ) else 0) w) = 0 := by
  refine ⟨fun hw i => hw.sum_map_eq_zero_verticalStrands i, fun hw => ?_⟩
  refine isZeroFramedLongitudeWord_verticalStrands_of_mem h hh p hp hpw hL 0 j ?_
  rw [zero_add, Subgroup.top_lowerCentralSeries_one]
  exact FreeGroup.mem_commutator_of_sum_map_eq_zero hw

/-- The full twist of two strands, which turn once around each other in the negative sense
(linking number `-1`): modulo the second and the later terms of the lower central series, in a
word for the longitude of one strand the letter of the other strand has exponent sum `-1`. -/
theorem IsStringLink.IsZeroFramedLongitudeWord.sum_map_twoHelix {h : ℝ} {hh : 0 < h}
    {p : Fin 2 → ℝ} {hL : (twoHelix h hh (2 * π) Real.sin_two_pi).IsStringLink p} {k : ℕ}
    {i j : Fin 2} {w : FreeGroup (Fin 2)} (hw : hL.IsZeroFramedLongitudeWord (k + 1) j w)
    (hij : i ≠ j) :
    FreeGroup.sum (FreeGroup.map (fun l => if l = i then (1 : ℤ) else 0) w) = -1 := by
  have h1 := twoHelix_lift_of_isZeroFramedLongitudeWord (m := 1) (by push_cast; ring) hL hij
    (Nat.le_add_left 1 k) hw
  rw [FreeGroup.lift_ofAdd_eq] at h1
  exact Multiplicative.ofAdd.injective h1

/-- The full twist in the other sense (linking number `1`): the exponent sum is `1`. -/
theorem IsStringLink.IsZeroFramedLongitudeWord.sum_map_twoHelix_neg {h : ℝ} {hh : 0 < h}
    {p : Fin 2 → ℝ} {ha : Real.sin (-(2 * π)) = 0}
    {hL : (twoHelix h hh (-(2 * π)) ha).IsStringLink p} {k : ℕ} {i j : Fin 2}
    {w : FreeGroup (Fin 2)} (hw : hL.IsZeroFramedLongitudeWord (k + 1) j w) (hij : i ≠ j) :
    FreeGroup.sum (FreeGroup.map (fun l => if l = i then (1 : ℤ) else 0) w) = 1 := by
  have h1 := twoHelix_lift_of_isZeroFramedLongitudeWord (m := -1) (by push_cast; ring) hL hij
    (Nat.le_add_left 1 k) hw
  rw [FreeGroup.lift_ofAdd_eq] at h1
  exact Multiplicative.ofAdd.injective h1

/-- The trivial word, and every word of the commutator subgroup, is not a word for a longitude
of the full twist modulo the second term of the lower central series: the strands are linked. -/
theorem not_isZeroFramedLongitudeWord_twoHelix_of_mem_commutator (h : ℝ) (hh : 0 < h)
    {p : Fin 2 → ℝ}
    (hL : (twoHelix h hh (2 * π) Real.sin_two_pi).IsStringLink p) (k : ℕ) (j : Fin 2)
    {w : FreeGroup (Fin 2)} (hw : w ∈ commutator (FreeGroup (Fin 2))) :
    ¬hL.IsZeroFramedLongitudeWord (k + 1) j w := by
  intro h1
  obtain ⟨i, hij⟩ : ∃ i : Fin 2, i ≠ j := ⟨j + 1, by omega⟩
  have h2 := h1.sum_map_twoHelix hij
  rw [← Subgroup.top_lowerCentralSeries_one] at hw
  rw [FreeGroup.sum_map_eq_zero_of_mem_lowerCentralSeries (k := 0) _ hw] at h2
  norm_num at h2

/-! ### The meridians of the trivial long knot and of the full twist -/

/-- The trivial long knot: the meridian is an element of infinite order, so that the
homomorphism of the meridians is injective on the free group on one letter. -/
theorem meridianHom_eq_one_iff_verticalStrands_single (h : ℝ) (hh : 0 < h) (p : Fin 1 → ℝ)
    (hp : Function.Injective p) (hpw : ∀ i, p i ∈ Ioo (0 : ℝ) 1)
    (hL : (verticalStrands 1 h one_pos hh p hp hpw).IsStringLink p) (w : FreeGroup (Fin 1)) :
    hL.meridianHom w = 1 ↔ w = 1 := by
  refine ⟨fun hw => FreeGroup.eq_one_of_sum_map_eq_zero_of_unique ?_, fun hw => ?_⟩
  · have h1 := sum_map_eq_zero_of_meridianHom_eq_one h hh p hp hpw hL hw 0
    have h2 : (fun i : Fin 1 => if i = 0 then (1 : ℤ) else 0) = fun _ => 1 := by
      funext i
      simp [Subsingleton.elim i 0]
    rwa [h2] at h1
  · rw [hw, map_one]

/-- The meridians of the full twist of two strands are not trivial, and the meridians of the two
strands are different elements of the group. -/
theorem meridianHom_of_ne_twoHelix (h : ℝ) (hh : 0 < h) {p : Fin 2 → ℝ}
    (hL : (twoHelix h hh (2 * π) Real.sin_two_pi).IsStringLink p) (i l : Fin 2) :
    hL.meridianHom (FreeGroup.of i) ≠ 1 ∧
      (i ≠ l → hL.meridianHom (FreeGroup.of i) ≠ hL.meridianHom (FreeGroup.of l)) := by
  refine ⟨fun h1 => ?_, fun hil h1 => ?_⟩
  · have h2 := sum_map_eq_zero_of_meridianHom_twoHelix_eq_one h hh hL h1 i
    simp at h2
  · have h2 : hL.meridianHom (FreeGroup.of i * (FreeGroup.of l)⁻¹) = 1 := by
      rw [map_mul, map_inv, h1, mul_inv_cancel]
    have h3 := sum_map_eq_zero_of_meridianHom_twoHelix_eq_one h hh hL h2 i
    simp [Ne.symm hil] at h3

/-- Each meridian of the full twist of two strands has infinite order: the image of a power of
a letter is trivial only for the exponent zero. -/
theorem meridianHom_of_zpow_eq_one_iff_twoHelix (h : ℝ) (hh : 0 < h) {p : Fin 2 → ℝ}
    (hL : (twoHelix h hh (2 * π) Real.sin_two_pi).IsStringLink p) (i : Fin 2) (k : ℤ) :
    hL.meridianHom (FreeGroup.of i ^ k) = 1 ↔ k = 0 := by
  refine ⟨fun h1 => ?_, fun hk => ?_⟩
  · have h2 := sum_map_eq_zero_of_meridianHom_twoHelix_eq_one h hh hL h1 i
    have h3 : FreeGroup.sum (FreeGroup.map (fun l => if l = i then (1 : ℤ) else 0)
        (FreeGroup.of i ^ k)) = k := by
      have h4 : FreeGroup.sum (FreeGroup.map (fun l => if l = i then (1 : ℤ) else 0)
          (FreeGroup.of i ^ k)) = Multiplicative.toAdd (FreeGroup.lift
            (fun l => Multiplicative.ofAdd (if l = i then (1 : ℤ) else 0))
            (FreeGroup.of i ^ k)) := by
        rw [FreeGroup.lift_ofAdd_eq]
        rfl
      rw [h4, map_zpow, FreeGroup.lift_apply_of, if_pos rfl, ← ofAdd_zsmul, toAdd_ofAdd]
      simp
    rwa [h3] at h2
  · rw [hk, zpow_zero, map_one]

/-! ### A parallel and longitude words of the full twist -/

/-- Each string of the full twist of two strands has a parallel: the string moved towards the
front by `1/4`, which stays in the box and meets neither string. -/
theorem exists_isParallel_twoHelix (h : ℝ) (hh : 0 < h) {p : Fin 2 → ℝ}
    (hL : (twoHelix h hh (2 * π) Real.sin_two_pi).IsStringLink p) (j : Fin 2) :
    ∃ c : C(I, ℝ × ℝ × ℝ),
      (∀ t : I, c t = (1 / 2 + twoHelixRadius j * Real.cos (2 * π * t),
        twoHelixRadius j * Real.sin (2 * π * t) - 1 / 4, h * (1 - t))) ∧
      (twoHelix h hh (2 * π) Real.sin_two_pi).IsParallel p j (1 / 4) c :=
  ⟨twoHelixParallel h (2 * π) j, fun _ => rfl, twoHelix_isParallel hL j⟩

/-- The full twist of two strands: modulo the first term of the lower central series, the whole
group, the words for the longitude of a string are exactly the words in which its letter has
exponent sum zero. In particular the twisted strings have longitude words. -/
theorem isZeroFramedLongitudeWord_zero_twoHelix_iff (h : ℝ) (hh : 0 < h) {p : Fin 2 → ℝ}
    (hL : (twoHelix h hh (2 * π) Real.sin_two_pi).IsStringLink p) (j : Fin 2)
    (w : FreeGroup (Fin 2)) :
    hL.IsZeroFramedLongitudeWord 0 j w ↔
      FreeGroup.sum (FreeGroup.map (fun i => if i = j then (1 : ℤ) else 0) w) = 0 :=
  IsStringLink.isZeroFramedLongitudeWord_zero_iff hL (twoHelix_isParallel hL j) w

/-- The full twist of two strands over the points `1/4` and `3/4` is a string link, and modulo
the first term of the lower central series the inverse of the letter of the other string is a
word for the longitude of each string. -/
theorem exists_isZeroFramedLongitudeWord_zero_twoHelix (h : ℝ) (hh : 0 < h) :
    ∃ hL : (twoHelix h hh (2 * π) Real.sin_two_pi).IsStringLink ![1 / 4, 3 / 4],
      hL.IsZeroFramedLongitudeWord 0 0 (FreeGroup.of 1)⁻¹ ∧
        hL.IsZeroFramedLongitudeWord 0 1 (FreeGroup.of 0)⁻¹ := by
  have hL : (twoHelix h hh (2 * π) Real.sin_two_pi).IsStringLink ![1 / 4, 3 / 4] := by
    refine ⟨rfl, fun i => ⟨?_, ?_⟩⟩
    · fin_cases i <;> simp [twoHelix_arc, twoHelixRadius] <;> norm_num
    · fin_cases i <;> simp [twoHelix_arc, twoHelixRadius] <;> norm_num
  refine ⟨hL, ?_, ?_⟩
  · rw [isZeroFramedLongitudeWord_zero_twoHelix_iff]
    simp
  · rw [isZeroFramedLongitudeWord_zero_twoHelix_iff]
    simp

/-! ### The longitude loops of the full twist -/

section FullTwist

variable (h : ℝ) (hh : 0 < h) {p : Fin 2 → ℝ}

/-- The direction of the longitude, against that of the meridians. Let `φ` be the horizontal
position of a point relative to the point of the `i`-th string of the full twist at the same
height, as a complex number. Along the loop of every parallel of the other string, `φ` has a
continuous logarithm that changes by `2 π i`: the loop turns once around the `i`-th string,
counterclockwise seen from above. Along every loop in the class of the meridian `x_i` the
logarithm of `φ` changes by `-2 π i`. So the longitude of the other string turns around the
`i`-th string as the word `x_i⁻¹` does. -/
theorem exists_log_longitudeLoop_twoHelix
    (hL : (twoHelix h hh (2 * π) Real.sin_two_pi).IsStringLink p) {i j : Fin 2} (hij : i ≠ j)
    {d : ℝ} {c : C(I, ℝ × ℝ × ℝ)}
    (hc : (twoHelix h hh (2 * π) Real.sin_two_pi).IsParallel p j d c)
    (γ : Path (twoHelix h hh (2 * π) Real.sin_two_pi).basePoint
      (twoHelix h hh (2 * π) Real.sin_two_pi).basePoint)
    (hγ : hL.meridianHom (FreeGroup.of i) =
      MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))
    (φ : ℝ × ℝ × ℝ → ℂ)
    (hφ : ∀ q : ℝ × ℝ × ℝ, φ q =
      ((q.1 - ((twoHelix h hh (2 * π) Real.sin_two_pi).arc i (1 - q.2.2 / h)).1 : ℝ) : ℂ) +
        ((q.2.1 - ((twoHelix h hh (2 * π) Real.sin_two_pi).arc i (1 - q.2.2 / h)).2.1 : ℝ) : ℂ) *
          Complex.I) :
    ∃ ℓ ℓ' : I → ℂ, Continuous ℓ ∧ Continuous ℓ' ∧
      (∀ t, Complex.exp (ℓ t) = φ (hL.longitudeLoop hc t)) ∧
      (∀ t, Complex.exp (ℓ' t) = φ (γ t)) ∧
      ℓ 1 - ℓ 0 = 2 * π * Complex.I ∧ ℓ' 1 - ℓ' 0 = -(2 * π * Complex.I) := by
  obtain ⟨ℓ, hℓ, hexp, hval⟩ :=
    exists_log_twoHelix h hh (2 * π) Real.sin_two_pi i (hL.longitudeLoop hc)
  obtain ⟨ℓ', hℓ', hexp', hval'⟩ := exists_log_twoHelix h hh (2 * π) Real.sin_two_pi i γ
  refine ⟨ℓ, ℓ', hℓ, hℓ', fun t => by rw [hexp, hφ], fun t => by rw [hexp', hφ], ?_, ?_⟩
  · rw [hval, pathLogChange_longitudeLoop_twoHelix Real.cos_two_pi hL hij hc]
    push_cast
    ring
  · have h1 := hL.helixHom_meridianHom_of (twoHelix_arc_eq h hh (2 * π) Real.sin_two_pi i) i
    rw [hγ, if_pos rfl, helixHom_op_mk] at h1
    rw [hval']
    exact Multiplicative.ofAdd.injective h1

/-- The framing of a string of the full twist moved towards the front, such as the parallel of
`TangleB.exists_isParallel_twoHelix`, is zero. Let `φ` be the horizontal position of a point
relative to the point of the `j`-th string at the same height. Along the loop of the moved
`j`-th string `φ` has a continuous logarithm that returns to its initial value: the loop does
not turn around its own string. Along every loop in the class of the meridian `x_j` of the
string the logarithm of `φ` changes by `-2 π i`. So a word for this longitude has exponent sum
zero in `x_j`. -/
theorem exists_log_longitudeLoop_twoHelix_self
    (hL : (twoHelix h hh (2 * π) Real.sin_two_pi).IsStringLink p) {j : Fin 2} {d : ℝ}
    {c : C(I, ℝ × ℝ × ℝ)} (hc : (twoHelix h hh (2 * π) Real.sin_two_pi).IsParallel p j d c)
    (hcd : ∀ t : I, c t = (twoHelix h hh (2 * π) Real.sin_two_pi).arc j t + (0, -d, 0))
    (γ : Path (twoHelix h hh (2 * π) Real.sin_two_pi).basePoint
      (twoHelix h hh (2 * π) Real.sin_two_pi).basePoint)
    (hγ : hL.meridianHom (FreeGroup.of j) =
      MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))
    (φ : ℝ × ℝ × ℝ → ℂ)
    (hφ : ∀ q : ℝ × ℝ × ℝ, φ q =
      ((q.1 - ((twoHelix h hh (2 * π) Real.sin_two_pi).arc j (1 - q.2.2 / h)).1 : ℝ) : ℂ) +
        ((q.2.1 - ((twoHelix h hh (2 * π) Real.sin_two_pi).arc j (1 - q.2.2 / h)).2.1 : ℝ) : ℂ) *
          Complex.I) :
    ∃ ℓ ℓ' : I → ℂ, Continuous ℓ ∧ Continuous ℓ' ∧
      (∀ t, Complex.exp (ℓ t) = φ (hL.longitudeLoop hc t)) ∧
      (∀ t, Complex.exp (ℓ' t) = φ (γ t)) ∧
      ℓ 1 - ℓ 0 = 0 ∧ ℓ' 1 - ℓ' 0 = -(2 * π * Complex.I) := by
  obtain ⟨ℓ, hℓ, hexp, hval⟩ :=
    exists_log_twoHelix h hh (2 * π) Real.sin_two_pi j (hL.longitudeLoop hc)
  obtain ⟨ℓ', hℓ', hexp', hval'⟩ := exists_log_twoHelix h hh (2 * π) Real.sin_two_pi j γ
  refine ⟨ℓ, ℓ', hℓ, hℓ', fun t => by rw [hexp, hφ], fun t => by rw [hexp', hφ], ?_, ?_⟩
  · rw [hval]
    refine pathLogChange_longitudeLoop_twoHelix_self Real.cos_two_pi hL hc fun t => ?_
    rw [hcd, twoHelix_arc]
    ext <;> simp [sub_eq_add_neg]
  · have h1 := hL.helixHom_meridianHom_of (twoHelix_arc_eq h hh (2 * π) Real.sin_two_pi j) j
    rw [hγ, if_pos rfl, helixHom_op_mk] at h1
    rw [hval']
    exact Multiplicative.ofAdd.injective h1

/-- The strings of the full twist are linked: the class of the loop of a parallel of a string,
unlike that of a parallel of a vertical strand, is not trivial, and it is not a power of the
meridian of its own string. -/
theorem longitudeLoop_twoHelix_ne
    (hL : (twoHelix h hh (2 * π) Real.sin_two_pi).IsStringLink p) {j : Fin 2} {d : ℝ}
    {c : C(I, ℝ × ℝ × ℝ)} (hc : (twoHelix h hh (2 * π) Real.sin_two_pi).IsParallel p j d c)
    (m : ℤ) :
    MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      (hL.longitudeLoop hc))) ≠ hL.meridianHom (FreeGroup.of j ^ m) := by
  obtain ⟨i, hij⟩ : ∃ i : Fin 2, i ≠ j := ⟨j + 1, by omega⟩
  intro heq
  have h1 := twoHelix_helixHom_longitudeLoop Real.cos_two_pi hL hij hc
  rw [heq, hL.helixHom_meridianHom, map_zpow, FreeGroup.lift_apply_of, if_neg hij.symm] at h1
  have h2 := Multiplicative.ofAdd.injective h1
  have h3 : (2 * π * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  apply h3
  simp only [ofAdd_zero, one_zpow, toAdd_one, Int.cast_zero, mul_zero] at h2
  rw [h2]
  push_cast
  ring

end FullTwist

/-! ### The longitudes of the full twist as words in the meridians -/

section FullTwistWord

variable {h : ℝ} {hh : 0 < h} {p : Fin 2 → ℝ}

/-- The full twist of two strands: the loop of the parallel of the `j`-th string that is the
string moved towards the front by `1/8` represents the image under the meridians of the word
`x_j (x_0 x_1)⁻¹`. It is homotopic to the loop that runs along the meridian of the string and
then backwards along the meridians of both strings. -/
theorem exists_longitudeLoop_twoHelix_eq_meridianHom
    (hL : (twoHelix h hh (2 * π) Real.sin_two_pi).IsStringLink p) (j : Fin 2) :
    ∃ (c : C(I, ℝ × ℝ × ℝ))
      (hc : (twoHelix h hh (2 * π) Real.sin_two_pi).IsParallel p j (1 / 8) c),
      (∀ t : I, c t = (twoHelix h hh (2 * π) Real.sin_two_pi).arc j t + (0, -(1 / 8), 0)) ∧
        MulOpposite.op (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (hL.longitudeLoop hc))) =
            hL.meridianHom (FreeGroup.of j * (FreeGroup.of 0 * FreeGroup.of 1)⁻¹) := by
  refine ⟨_, isParallel_twoHelix Real.cos_two_pi hL j (by norm_num) (by norm_num), fun t => ?_, ?_⟩
  · rw [twoHelix_arc]
    ext <;> simp
    ring
  · rw [hL.meridianHom_of_mul_inv,
      Path.Homotopic.Quotient.eq.2 (homotopic_longitudeLoop_twoHelix hL j _ fun _ => rfl)]

/-- The longitudes of the full twist of two strands, modulo every term of the lower central
series: the word `x_j (x_0 x_1)⁻¹` is a word for the zero-framed longitude of the `j`-th
string. -/
theorem isZeroFramedLongitudeWord_twoHelix
    (hL : (twoHelix h hh (2 * π) Real.sin_two_pi).IsStringLink p) (k : ℕ) (j : Fin 2) :
    hL.IsZeroFramedLongitudeWord k j
      (FreeGroup.of j * (FreeGroup.of 0 * FreeGroup.of 1)⁻¹) :=
  isZeroFramedLongitudeWord_mul_inv_twoHelix hL k j

/-- The two longitudes of the full twist, modulo every term of the lower central series: the
inverse `x_0⁻¹` of the meridian of the first string is a word for the longitude of the second
string, and its conjugate `x_0 x_1⁻¹ x_0⁻¹` of the inverse of the meridian of the second string
is a word for the longitude of the first string. -/
theorem isZeroFramedLongitudeWord_twoHelix_inv
    (hL : (twoHelix h hh (2 * π) Real.sin_two_pi).IsStringLink p) (k : ℕ) :
    hL.IsZeroFramedLongitudeWord k 1 (FreeGroup.of 0)⁻¹ ∧
      hL.IsZeroFramedLongitudeWord k 0
        (FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ * (FreeGroup.of 0)⁻¹) := by
  have h1 := isZeroFramedLongitudeWord_twoHelix hL k 1
  have h0 := isZeroFramedLongitudeWord_twoHelix hL k 0
  have e1 : (FreeGroup.of 1 * (FreeGroup.of 0 * FreeGroup.of 1)⁻¹ : FreeGroup (Fin 2)) =
      (FreeGroup.of 0)⁻¹ := by group
  have e0 : (FreeGroup.of 0 * (FreeGroup.of 0 * FreeGroup.of 1)⁻¹ : FreeGroup (Fin 2)) =
      FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ * (FreeGroup.of 0)⁻¹ := by group
  rw [e1] at h1
  rw [e0] at h0
  exact ⟨h1, h0⟩

/-- The full twist modulo the second term of the lower central series: the words for the
longitude of a string are exactly the words in which the letter of the string has exponent sum
zero, the framing, and the letter of the other string has exponent sum `-1`, the linking
number. -/
theorem isZeroFramedLongitudeWord_one_twoHelix_iff
    (hL : (twoHelix h hh (2 * π) Real.sin_two_pi).IsStringLink p) (j : Fin 2)
    (w : FreeGroup (Fin 2)) :
    hL.IsZeroFramedLongitudeWord 1 j w ↔
      ∀ i : Fin 2, FreeGroup.sum (FreeGroup.map (fun l => if l = i then (1 : ℤ) else 0) w) =
        if i = j then 0 else -1 := by
  constructor
  · intro hw i
    by_cases hij : i = j
    · rw [if_pos hij, hij]
      exact hw.sum_map_eq_zero
    · rw [if_neg hij]
      exact IsStringLink.IsZeroFramedLongitudeWord.sum_map_twoHelix (k := 0) hw hij
  · intro hw
    have h0 := isZeroFramedLongitudeWord_twoHelix hL 1 j
    have e : w = FreeGroup.of j * (FreeGroup.of 0 * FreeGroup.of 1)⁻¹ *
        ((FreeGroup.of j * (FreeGroup.of 0 * FreeGroup.of 1)⁻¹)⁻¹ * w) := by group
    rw [e]
    refine IsStringLink.IsZeroFramedLongitudeWord.mul_right (k := 0) h0 ?_
    rw [zero_add, Subgroup.top_lowerCentralSeries_one]
    refine FreeGroup.mem_commutator_of_sum_map_eq_zero fun i => ?_
    rw [map_mul, FreeGroup.sum.map_mul, hw i]
    fin_cases i <;> fin_cases j <;> simp

end FullTwistWord

/-! ### Every string link -/

namespace IsStringLink

open FreeAlgebra GradedCompletion

variable {n : ℕ} {p : Fin n → ℝ} {L : TangleB n 0}

/-- The meridians are the homomorphism induced by the inclusion of the top face without the initial
points of the strings, whose fundamental group is free on the strings. -/
theorem exists_meridianHom_eq_inclHom_comp (hL : L.IsStringLink p) :
    ∃ e : FreeGroup (Fin n) ≃*
        (FundamentalGroup (Checks.TopFace.face L) (Checks.TopFace.base L))ᵐᵒᵖ,
      hL.meridianHom = (Checks.TopFace.inclHom L).comp e.toMonoidHom :=
  Checks.TopFace.exists_mulEquiv hL

/-- The theorem of Stallings for string links: the meridians induce an isomorphism of the free group
on the strings with the group of the string link modulo each term of the lower central series. -/
theorem bijective_map_meridianHom (hL : L.IsStringLink p) (k : ℕ) :
    Function.Bijective (QuotientGroup.map ((⊤ : Subgroup (FreeGroup (Fin n))).lowerCentralSeries k)
      ((⊤ : Subgroup (FundamentalGroup ↥L.complement L.basePoint)ᵐᵒᵖ).lowerCentralSeries k)
      hL.meridianHom fun _ => hL.meridianHom_mem_lowerCentralSeries) :=
  Checks.StringLinkMeridians.bijective_map_meridianHom hL k

/-- Two words for the longitude of a string modulo a term of the lower central series are congruent
modulo that term of the lower central series of the free group. -/
theorem IsZeroFramedLongitudeWord.inv_mul_mem {hL : L.IsStringLink p} {k : ℕ} {j : Fin n}
    {w w' : FreeGroup (Fin n)} (hw : hL.IsZeroFramedLongitudeWord k j w)
    (hw' : hL.IsZeroFramedLongitudeWord k j w') :
    w⁻¹ * w' ∈ (⊤ : Subgroup (FreeGroup (Fin n))).lowerCentralSeries k := by
  refine Checks.StringLinkMeridians.mem_lowerCentralSeries_of_magnus (mem_degreeGE_iff.2 ?_)
  have hcoeff : ∀ v : FreeMonoid (Fin n), v.length < k + 1 →
      wordCoeffL ℂ v ((FreeGroup.magnus ℂ (Fin n) w' : GradedCompletion (gradedPart ℂ (Fin n))) -
        FreeGroup.magnus ℂ (Fin n) w) = 0 := by
    intro v hv
    rw [map_sub, sub_eq_zero, FreeGroup.wordCoeffL_magnus_intCast ℂ w',
      FreeGroup.wordCoeffL_magnus_intCast ℂ w]
    by_cases h : FreeMonoid.toList v = []
    · obtain rfl : v = 1 := h
      rw [wordCoeffL_apply, wordCoeffL_apply, FreeMonoid.length_one,
        FreeGroup.component_zero_magnus, FreeGroup.component_zero_magnus]
    · exact congrArg Int.cast (IsMilnorInvariant.eq (hL := hL)
        ⟨h, k, w', Nat.lt_succ_iff.1 hv, hw', rfl⟩ ⟨h, k, w, Nat.lt_succ_iff.1 hv, hw, rfl⟩)
  intro v hv
  have e : ((FreeGroup.magnus ℂ (Fin n) (w⁻¹ * w') : (GradedCompletion (gradedPart ℂ (Fin n)))ˣ) :
      GradedCompletion (gradedPart ℂ (Fin n))) - 1 =
      (FreeGroup.magnus ℂ (Fin n) w⁻¹ : GradedCompletion (gradedPart ℂ (Fin n))) *
        ((FreeGroup.magnus ℂ (Fin n) w' : GradedCompletion (gradedPart ℂ (Fin n))) -
          FreeGroup.magnus ℂ (Fin n) w) := by
    rw [mul_sub, map_mul, Units.val_mul, map_inv, Units.inv_mul]
  rw [e, wordCoeffL_mul]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [hcoeff _ (lt_of_le_of_lt ?_ hv), mul_zero]
  exact (List.length_drop ..).trans_le (Nat.sub_le _ _)

/-- The zero-framed longitude of a string, modulo a term of the lower central series after the first,
exists and is unique: the words for it are one coset of that term of the free group. -/
theorem exists_forall_isZeroFramedLongitudeWord_iff (hL : L.IsStringLink p) (k : ℕ) (j : Fin n) :
    ∃ w : FreeGroup (Fin n), ∀ w' : FreeGroup (Fin n),
      hL.IsZeroFramedLongitudeWord (k + 1) j w' ↔
        w⁻¹ * w' ∈ (⊤ : Subgroup (FreeGroup (Fin n))).lowerCentralSeries (k + 1) := by
  obtain ⟨w, hw⟩ := hL.exists_isZeroFramedLongitudeWord (k + 1) j
  refine ⟨w, fun w' => ⟨hw.inv_mul_mem, fun h => ?_⟩⟩
  simpa using hw.mul_right h

end IsStringLink

end TangleB
