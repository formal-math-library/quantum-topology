/-
Tests of the Turaev genus and of alternation of combinatorial links.
-/
import Canon.Knot.Alternating
import Canon.Knot.TuraevGenus
import Canon.Diagram.Witnesses.Standard
import Canon.Lemmas.Diagram.ExistsCode
import Canon.Lemmas.Diagram.OrientedMoves
import Canon.Lemmas.Knot.AlternatingDiagrams
import Canon.Lemmas.LinkPoly.JonesBridge
import Canon.Lemmas.LinkPoly.ReidemeisterBracket
import Canon.Lemmas.Reidemeister.Assembly
import Canon.Lemmas.TuraevGenus.JonesSigns
import Canon.Lemmas.TuraevGenus.RibbonGraph
import Canon.StandardForms.TuraevGenusZero
import Mathlib.Tactic

/-!
# Tests of the Turaev genus and of alternation of combinatorial links

* The minimum is attained, bounds every diagram of the class from below and depends only on the
  class; so does alternation.
* Examples: the Hopf link, the figure-eight knot, a split link, and a diagram of genus one whose
  link is alternating.
* A diagram of the torus knot `T(5, 3)` gives a link that is not alternating and of positive
  genus.
* Comparison with the notions for links in `ℝ³`: for a diagram of such a link the genus is at
  most that of the link, and an alternating link gives an alternating class.
-/

namespace StandardForms.TuraevGenusZero.Sanity

open Diagram Diagram.Example LinkPoly LaurentPolynomial
open scoped Manifold

/-- The minimum is attained. -/
theorem exists_turaevGenus_eq (D : PD) :
    ∃ D', D.ReidemeisterEquivalent D' ∧ D'.turaevGenus = (linkTuraevGenus D : ℤ) :=
  Nat.sInf_mem (s := {g : ℕ | ∃ D' : PD, D.ReidemeisterEquivalent D' ∧ D'.turaevGenus = (g : ℤ)})
    ⟨D.turaevGenus.toNat, D, PD.ReidemeisterEquivalent.refl D,
      (Int.toNat_of_nonneg D.turaevGenus_nonneg).symm⟩

/-- The genus of the link is at most that of every diagram of the link. -/
theorem linkTuraevGenus_le {D D' : PD} (h : D.ReidemeisterEquivalent D') :
    (linkTuraevGenus D : ℤ) ≤ D'.turaevGenus := by
  have h0 := D'.turaevGenus_nonneg
  have := Nat.sInf_le (s := {g : ℕ | ∃ D' : PD, D.ReidemeisterEquivalent D' ∧
      D'.turaevGenus = (g : ℤ)})
    (show D'.turaevGenus.toNat ∈ _ from ⟨D', h, (Int.toNat_of_nonneg h0).symm⟩)
  show ((sInf _ : ℕ) : ℤ) ≤ _
  omega

/-- The genus depends only on the class of the diagram. -/
theorem linkTuraevGenus_eq_of_equivalent {D D' : PD} (h : D.ReidemeisterEquivalent D') :
    linkTuraevGenus D = linkTuraevGenus D' := by
  obtain ⟨E, hE, hg⟩ := exists_turaevGenus_eq D
  obtain ⟨E', hE', hg'⟩ := exists_turaevGenus_eq D'
  have h1 := linkTuraevGenus_le (h.trans hE')
  have h2 := linkTuraevGenus_le (h.symm.trans hE)
  omega

/-- The genus of the link is zero exactly when one of its diagrams has genus zero. -/
theorem linkTuraevGenus_eq_zero_iff (D : PD) :
    linkTuraevGenus D = 0 ↔ ∃ D', D.ReidemeisterEquivalent D' ∧ D'.turaevGenus = 0 := by
  refine ⟨fun h => ?_, fun ⟨D', hD', h⟩ => ?_⟩
  · simpa [h] using exists_turaevGenus_eq D
  · have := linkTuraevGenus_le hD'
    omega

/-- Alternation depends only on the class of the diagram. -/
theorem isAlternatingLink_iff_of_equivalent {D D' : PD} (h : D.ReidemeisterEquivalent D') :
    IsAlternatingLink D ↔ IsAlternatingLink D' :=
  ⟨fun ⟨E, hE, ha⟩ => ⟨E, h.symm.trans hE, ha⟩, fun ⟨E, hE, ha⟩ => ⟨E, h.trans hE, ha⟩⟩

/-- The link of an alternating diagram is alternating. -/
theorem isAlternatingLink_of_isAlternating {D : PD} (h : D.IsAlternating) : IsAlternatingLink D :=
  ⟨D, PD.ReidemeisterEquivalent.refl D, h⟩

/-- The Hopf link, the figure-eight knot and the trivial link with two components have genus zero
and are alternating. -/
theorem examples :
    (linkTuraevGenus hopf = 0 ∧ IsAlternatingLink hopf) ∧
      (linkTuraevGenus figureEight = 0 ∧ IsAlternatingLink figureEight) ∧
      (linkTuraevGenus (unlink 2) = 0 ∧ IsAlternatingLink (unlink 2)) := by
  have key : ∀ D : PD, D.turaevGenus = 0 → linkTuraevGenus D = 0 := fun D h => by
    have := linkTuraevGenus_le (PD.ReidemeisterEquivalent.refl D)
    omega
  exact ⟨⟨key _ (by decide), isAlternatingLink_of_isAlternating (by decide)⟩,
    ⟨key _ (by decide), isAlternatingLink_of_isAlternating (by decide)⟩,
    ⟨key _ (by decide), isAlternatingLink_of_isAlternating (by decide)⟩⟩

/-- The minimum is taken over the whole class, and so is alternation: two circles lying one above
the other form a diagram of genus one that is not alternating, and a single second move turns it
into two circles side by side. -/
theorem changed_hopf :
    (hopf.crossingChange ⟨0, by decide⟩).turaevGenus = 1 ∧
      ¬ (hopf.crossingChange ⟨0, by decide⟩).IsAlternating ∧
      linkTuraevGenus (hopf.crossingChange ⟨0, by decide⟩) = 0 ∧
      IsAlternatingLink (hopf.crossingChange ⟨0, by decide⟩) := by
  have h : (hopf.crossingChange ⟨0, by decide⟩).ReidemeisterEquivalent (unlink 2) :=
    Relation.ReflTransGen.single (Or.inr (Or.inr (Or.inl (by decide))))
  refine ⟨by decide, by decide, ?_, ?_⟩
  · rw [linkTuraevGenus_eq_of_equivalent h]
    exact examples.2.2.1
  · exact (isAlternatingLink_iff_of_equivalent h).2 examples.2.2.2

variable {n : ℕ} {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {P : PD} {o : P.Orientation}

/-- For a diagram of a link in `ℝ³` the genus of the class is at most the genus of the link: all
diagrams of the link lie in the class. -/
theorem linkTuraevGenus_le_link (h : P.IsDiagramOf o L) :
    linkTuraevGenus P ≤ L.turaevGenus := by
  obtain ⟨Q, q, hQ⟩ := PD.exists_isDiagramOf_link L
  obtain ⟨Q', q', hQ', hg⟩ := Nat.sInf_mem (s := {g : ℕ | ∃ (P : PD) (o : P.Orientation),
    P.IsDiagramOf o L ∧ P.turaevGenus = (g : ℤ)})
    ⟨Q.turaevGenus.toNat, Q, q, hQ, (Int.toNat_of_nonneg Q.turaevGenus_nonneg).symm⟩
  have := linkTuraevGenus_le (h.reidemeisterEquivalent hQ')
  show linkTuraevGenus P ≤ sInf _
  omega

/-- The class of a diagram of an alternating link of `ℝ³` is alternating. -/
theorem isAlternatingLink_of_link (h : P.IsDiagramOf o L) (hL : L.IsAlternating) :
    IsAlternatingLink P := by
  obtain ⟨Q, q, hQ, ha⟩ := hL
  exact ⟨Q, h.reidemeisterEquivalent hQ, ha⟩

/-- The substitution `T ↦ T ^ (-2)` moves the coefficient of `T ^ n` to `T ^ (-2 n)`, and nothing
reaches an odd power. -/
theorem coeff_eval₂_T_neg_two (f : ℤ[T;T⁻¹]) (n : ℤ) :
    (eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T (-2)).unit f).coeff (-2 * n) = f.coeff n ∧
      (eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T (-2)).unit f).coeff (2 * n + 1) = 0 := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp.1, hq.1, hp.2, hq.2,
      add_zero, and_self]
  | C_mul_T m a =>
    have h : (eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T (-2)).unit (C a * T m)) =
        C a * T (-2 * m) := by
      rw [map_mul, eval₂_C, eval₂_T, eq_intCast, ← map_intCast (C : ℤ →+* ℤ[T;T⁻¹]), Int.cast_id]
      congr 1
      rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
      · rw [zpow_natCast, Units.val_pow_eq_pow_val, IsUnit.unit_spec, T_pow, mul_comm]
      · rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val,
          show ((isUnit_T (R := ℤ) (-2)).unit⁻¹ : ℤ[T;T⁻¹]ˣ) = (isUnit_T (R := ℤ) 2).unit from
            inv_eq_of_mul_eq_one_right (Units.ext (by
              rw [Units.val_mul, IsUnit.unit_spec, IsUnit.unit_spec, ← T_add]; rfl)),
          IsUnit.unit_spec, T_pow]
        congr 1
        ring
    rw [h, ← single_eq_C_mul_T, ← single_eq_C_mul_T]
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    constructor
    · split_ifs with h1 h2 h2 <;> omega
    · rw [if_neg (by omega)]

/-- Reidemeister equivalent diagrams with a crossing or a loop have Jones polynomials whose
coefficients agree up to one sign and one shift, whatever the orientations. -/
theorem exists_coeff_jones_eq {D D' : PD} (h : D.ReidemeisterEquivalent D')
    (o : D.Orientation) (o' : D'.Orientation) (hD : 0 < D.numCrossings ∨ 0 < D.loops)
    (hD' : 0 < D'.numCrossings ∨ 0 < D'.loops) {a : ℤ} (ha : (jones D o).coeff a ≠ 0) :
    ∃ ε s : ℤ, ε * ε = 1 ∧ ∀ i, (jones D o).coeff i = ε * (jones D' o').coeff (i + s) := by
  obtain ⟨k, hk⟩ := exists_kauffmanBracket_eq_of_reidemeisterEquivalent h.symm
  have e := delta_mul_eval₂_jonesSum D o hD
  have e' := delta_mul_eval₂_jonesSum D' o' hD'
  change _ * eval₂ _ _ (jones D o) = _ at e
  change _ * eval₂ _ _ (jones D' o') = _ at e'
  set S := eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T (-2)).unit (jones D o) with hS
  set S' := eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T (-2)).unit (jones D' o') with hS'
  have hsq : ∀ m : ℕ, ((-1 : ℤ[T;T⁻¹]) ^ m) * (-1) ^ m = 1 := fun m => by
    rw [← mul_pow]; simp
  have hB : kauffmanBracket D' =
      (-1) ^ (D'.writhe o').natAbs * T (3 * D'.writhe o') * ((-T 2 - T (-2)) * S') := by
    rw [e', show ∀ a b c d : ℤ[T;T⁻¹], a * b * (a * c * d) = (a * a) * (b * c) * d from
      fun _ _ _ _ => by ring, hsq, ← T_add, show 3 * D'.writhe o' + -3 * D'.writhe o' = 0 by ring,
      T_zero, one_mul, one_mul]
  obtain ⟨ε, hε, hk'⟩ : ∃ ε : ℤ, ε * ε = 1 ∧
      kauffmanBracket D = C ε * T k * kauffmanBracket D' := by
    rcases hk with hk | hk
    · exact ⟨1, one_mul 1, by simpa using hk⟩
    · exact ⟨-1, by norm_num, by simpa using hk⟩
  obtain ⟨u, l, hu, hSS⟩ : ∃ u l : ℤ, u * u = 1 ∧ S = C u * T l * S' := by
    refine ⟨(-1) ^ (D.writhe o).natAbs * ε * (-1) ^ (D'.writhe o').natAbs,
      -3 * D.writhe o + k + 3 * D'.writhe o', ?_, ?_⟩
    · have h1 : ∀ m : ℕ, ((-1 : ℤ) ^ m) * (-1) ^ m = 1 := fun m => by rw [← mul_pow]; simp
      linear_combination (h1 (D.writhe o).natAbs) * (ε * ε) *
        (((-1 : ℤ) ^ (D'.writhe o').natAbs) ^ 2) +
        (h1 (D'.writhe o').natAbs) * (ε * ε) + hε
    · have hne : (-T 2 - T (-2) : ℤ[T;T⁻¹]) ≠ 0 := by
        intro h0
        have := congrArg (fun f : ℤ[T;T⁻¹] => f.coeff 2) h0
        simp at this
      apply mul_left_cancel₀ hne
      rw [e, hk', hB]
      simp only [map_mul, map_pow, map_neg, map_one, T_add]
      ring
  have hc : ∀ i, S.coeff i = u * S'.coeff (i - l) := fun i => by
    rw [hSS, ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single_mul_apply, neg_add_eq_sub]
  rcases Int.even_or_odd l with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · refine ⟨u, j, hu, fun i => ?_⟩
    rw [← (coeff_eval₂_T_neg_two (jones D o) i).1, ← hS, hc,
      show -2 * i - (j + j) = -2 * (i + j) by ring, hS', (coeff_eval₂_T_neg_two _ _).1]
  · refine absurd ?_ ha
    rw [← (coeff_eval₂_T_neg_two (jones D o) a).1, ← hS, hc,
      show -2 * a - (2 * j + 1) = 2 * (-a - j - 1) + 1 by ring, hS',
      (coeff_eval₂_T_neg_two _ _).2, mul_zero]

/-- **A link that is not alternating.**  A diagram of the torus knot `T(5, 3)`, with Jones
polynomial `t ^ 4 + t ^ 6 - t ^ 10`, is equivalent to no alternating diagram and to no diagram of
genus zero. -/
theorem exists_not_isAlternatingLink :
    ∃ D : PD, ¬ IsAlternatingLink D ∧ 0 < linkTuraevGenus D := by
  obtain ⟨K, hK, -⟩ := Knot.isDiagramOfSphere_closureDiagram_torusKnot (p := 5) (q := 3)
    (by norm_num) (by norm_num) (by decide)
  obtain ⟨P, o, hP⟩ := PD.exists_isDiagramOf_link K
  have hpc : P.IsConnected := PD.isConnected_of_numComponents_eq_one P hP.numComponents_eq
  have key : ∀ D', P.ReidemeisterEquivalent D' → ¬ D'.HasMaxCircles := by
    intro D' hD' hm
    obtain ⟨o'⟩ := D'.exists_orientation_of_pairings
    have h2 : P.IsDiagramOfSphere o (Knot.torusKnot ((5 : ℕ) : ℤ) ((3 : ℕ) : ℤ) (by decide)) :=
      ⟨K, hK, hP⟩
    have hj := h2.jones_eq (Knot.isDiagramOfSphere_closureDiagram_torusKnot (by norm_num)
      (by norm_num) _) (Knot.Link.IsotopicB.refl _)
    rw [PD.jones_closureDiagram_torus_five_three] at hj
    obtain ⟨ε, s, hε, hc⟩ := exists_coeff_jones_eq hD' o o' hpc.crossing_or_loop
      hm.isConnected.crossing_or_loop (a := 8)
      (by rw [hj]; simp [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub])
    have hn := hm.coeff_jones_mul_nonneg o' (a := 8 + s) (b := 20 + s)
      ⟨3, by ring⟩
    have h8 := hc 8
    have h20 := hc 20
    rw [hj] at h8 h20
    simp [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub] at h8 h20
    nlinarith [hn, hε]
  have hone : ∀ D', P.ReidemeisterEquivalent D' → D'.IsConnected := fun D' h =>
    PD.isConnected_of_numComponents_eq_one D' (h.numComponents_eq.symm.trans hP.numComponents_eq)
  refine ⟨P, fun ⟨D', h, ha⟩ => key D' h (PD.hasMaxCircles_of_isAlternating (hone D' h) ha), ?_⟩
  obtain ⟨D', h, hg⟩ := exists_turaevGenus_eq P
  by_contra h0
  exact key D' h ⟨hone D' h, (hone D' h).turaevGenus_eq_zero_iff_numCircles.1 (by omega)⟩

end StandardForms.TuraevGenusZero.Sanity
