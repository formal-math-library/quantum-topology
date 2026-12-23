import Canon.Braid.ClosureDiagram.Sanity
import Canon.Diagram.Positive
import Canon.Diagram.Witnesses.Standard
import Canon.Lemmas.Braid.ClosureDiagram.Moves
import Canon.Lemmas.Checks.TorusLinkBraids
import Canon.Lemmas.Knot.TorusKnotDiagram
import Canon.Lemmas.Knot.TorusKnotSwap
import Canon.LinkPoly.Conway.Sanity
import Canon.Published5.TorusLinkDiagram

/-!
# Tests of the standard diagrams of torus links

* For positive `p` and `q` the standard diagram of `T(p, q)` with its orientation is a diagram of
  the torus link on the unknotted torus of the three-sphere.  It has `gcd p q` components and
  `(p - 1) q` crossings, all of them positive.
* Small cases: `T(2, 2)` is the Hopf link, `T(2, 3)` the right-handed trefoil, `T(p, 0)` consists
  of `p` circles, and the diagram of `T(1, q)` is a circle.
* The torus knot `T(3, 4)`: its diagram has eight crossings, it is related by Reidemeister moves
  to the diagram of the knot `8₁₉` in the tables, and its Conway polynomial is
  `1 + 5 z² + 5 z⁴ + z⁶`.
-/

namespace Published5

namespace TorusLinkDiagramSanity

open Diagram Polynomial

/-! ### The torus link of the diagram -/

/-- The word of the standard diagram represents the torus braid. -/
theorem mk_torusWord (p q : ℕ) :
    Braid.BraidGroup.mk p (FreeGroup.mk (torusWord p q)) = Braid.torusBraid p q := by
  rw [torusWord, Braid.ClosedBraid.mk_flatten_replicate, Braid.mk_map_true_eq_prod,
    Braid.torusBraid_natCast]

/-- The standard diagram of `T(p, q)` with its orientation is a diagram of the torus link that lies
on the unknotted torus of the three-sphere and winds `p` times in one direction and `q` times in the
other. -/
theorem isDiagramOfSphere_torusLinkDiagram {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    (torusLinkDiagram p q).IsDiagramOfSphere (torusLinkOrientation p q) (Knot.torusLink q p) := by
  obtain ⟨K₀, ⟨w₀, L', hw₀, hL', hiso⟩, hK₀⟩ :=
    Checks.TorusLinkBraids.exists_isClosure_torusBraid hp hq
  obtain ⟨L'', hL'', hiso'⟩ := hL'.exists_isotopic_of_mk_eq (w' := torusWord p q)
    (hw₀.trans (mk_torusWord p q).symm)
  obtain ⟨D, hP, L₃, h1, h2⟩ := hL''.isDiagramOf
  rw [← hK₀]
  exact ⟨K₀, Knot.Link.IsotopicB.refl _, D, hP, L₃, (hiso.symm.trans hiso').trans h1, h2⟩

/-- The standard diagram of `T(p, q)` has `(p - 1) q` crossings and `gcd p q` components. -/
theorem numComponentsB_torusLinkDiagram {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    (torusLinkDiagram p q).numCrossings = (p - 1) * q ∧
      (torusLinkDiagram p q).numComponentsB = Nat.gcd p q := by
  refine ⟨?_, ?_⟩
  · rw [show (torusLinkDiagram p q).numCrossings = (torusWord p q).length from rfl, torusWord,
      List.length_flatten, List.map_replicate, List.sum_replicate, List.length_map,
      List.length_finRange, smul_eq_mul, mul_comm]
  · rw [(isDiagramOfSphere_torusLinkDiagram hp hq).numComponents_eq, Int.gcd_natCast_natCast,
      Nat.gcd_comm]

/-- All crossings of the standard diagram of `T(p, q)` are positive. -/
theorem isPositive_torusLinkDiagram (p q : ℕ) :
    (torusLinkDiagram p q).IsPositive (torusLinkOrientation p q) := fun c => by
  refine (Braid.sign_closureOrientation (torusWord p q) c).trans (if_pos ?_)
  obtain ⟨l, hl, hal⟩ := List.mem_flatten.1 (List.get_mem (torusWord p q) c)
  rw [List.eq_of_mem_replicate hl] at hal
  obtain ⟨i, -, hi⟩ := List.mem_map.1 hal
  exact (congrArg Prod.snd hi).symm

/-- The strands run down the braid: a strand leaves a crossing at the two ends below it. -/
theorem out_torusLinkOrientation (p q : ℕ) (c : (torusLinkDiagram p q).Crossing) :
    (torusLinkOrientation p q).out (c, 0) = true ∧ (torusLinkOrientation p q).out (c, 3) = true ∧
      (torusLinkOrientation p q).out (c, 1) = false ∧
        (torusLinkOrientation p q).out (c, 2) = false := by
  refine ⟨rfl, rfl, rfl, rfl⟩

/-- The circles without crossings are all directed alike. -/
theorem loopDir_torusLinkOrientation (p q : ℕ) (i j : Fin (torusLinkDiagram p q).loops) :
    (torusLinkOrientation p q).loopDir i = (torusLinkOrientation p q).loopDir j :=
  rfl

/-! ### Small cases -/

/-- The standard diagram of `T(p, 0)` consists of `p` circles. -/
theorem torusLinkDiagram_zero (p : ℕ) :
    (torusLinkDiagram p 0).numCrossings = 0 ∧ (torusLinkDiagram p 0).loops = p :=
  ⟨rfl, (Braid.ClosureDiagramSanity.closureDiagram_nil (n := p)).2.1⟩

/-- The standard diagram of `T(1, q)` is a circle: on one strand there is nothing to cross. -/
theorem torusLinkDiagram_one (q : ℕ) :
    (torusLinkDiagram 1 q).numCrossings = 0 ∧ (torusLinkDiagram 1 q).numComponentsB = 1 := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · decide
  · simpa using numComponentsB_torusLinkDiagram one_pos hq

/-- The standard diagram of `T(2, 2)` is that of the Hopf link. -/
theorem torusLinkDiagram_two_two : (torusLinkDiagram 2 2).Iso Example.hopf :=
  Braid.ClosureDiagramSanity.closureDiagram_hopfWord_iso

/-- The standard diagram of `T(2, 3)` is that of the right-handed trefoil. -/
theorem torusLinkDiagram_two_three : (torusLinkDiagram 2 3).Iso Example.trefoilRight :=
  Braid.ClosureDiagramSanity.closureDiagram_trefoilWord_iso

/-- The standard diagram of `T(2, 3)` is not that of the left-handed trefoil. -/
theorem not_iso_trefoilLeft : ¬ (torusLinkDiagram 2 3).Iso Example.trefoilLeft := fun h => by
  have h1 := LinkPoly.kauffmanBracket_eq_of_iso (torusLinkDiagram_two_three)
  rw [LinkPoly.kauffmanBracket_eq_of_iso h] at h1
  exact LinkPoly.KauffmanBracketSanity.kauffmanBracket_trefoilLeft_ne_trefoilRight h1

/-! ### The torus knot `T(3, 4)` -/

set_option maxRecDepth 20000 in
/-- The standard diagram of `T(3, 4)` has eight crossings, no circle without crossings, one
component and writhe `8`. -/
theorem torusLinkDiagram_three_four :
    (torusLinkDiagram 3 4).numCrossings = 8 ∧ (torusLinkDiagram 3 4).loops = 0 ∧
      (torusLinkDiagram 3 4).numComponentsB = 1 ∧
      (torusLinkDiagram 3 4).writhe (torusLinkOrientation 3 4) = 8 := by
  decide

/-- The standard diagram of `T(3, 4)` with its orientation is a diagram of the torus knot `T(3, 4)`
of the three-sphere. -/
theorem isDiagramOfSphere_torusKnot_three_four :
    (torusLinkDiagram 3 4).IsDiagramOfSphere (torusLinkOrientation 3 4)
      (Knot.torusKnot 3 4 (by decide)) := by
  obtain ⟨L, hL, hD⟩ := Knot.isDiagramOfSphere_closureDiagram_torusKnot (p := 4) (q := 3)
    (by decide) (by decide) (by decide)
  exact ⟨L, (Knot.torusKnot_isotopic_swap 3 4 (by decide) (by decide)).trans hL, hD⟩

/-- In a group with two elements `a`, `b` that satisfy the braid relation, the fourth power of
`a b` is conjugate to `a³ b² a² b`. -/
theorem conj_word {G : Type*} [Group G] (a b : G) (h : a * b * a = b * a * b) :
    (a * a * b * a⁻¹)⁻¹ * (a * b * a * b * a * b * a * b) * (a * a * b * a⁻¹) =
      a * a * a * b * b * a * a * b := by
  have h' : ∀ x, a * (b * (a * x)) = b * (a * (b * x)) := fun x => by
    simpa only [mul_assoc] using congrArg (· * x) h
  have h1 : a * b * a * b * a * b * a * b * (a * a * b) =
      a * a * b * (a * a * b * b * a * a * b * a) := by
    simp only [mul_assoc] at h ⊢
    grind
  rw [mul_assoc, inv_mul_eq_iff_eq_mul, ← mul_assoc, h1]
  simp only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel, mul_one]

/-- The standard diagram of `T(3, 4)` is related by Reidemeister moves to the diagram of the knot
`8₁₉` in the tables: the braids of the two diagrams are conjugate. -/
theorem reidemeisterEquivalent_knot819 :
    (torusLinkDiagram 3 4).ReidemeisterEquivalent Example.knot819 := by
  have e1 : Braid.BraidGroup.mk 3 (FreeGroup.mk (torusWord 3 4)) =
      .σ 0 * .σ 1 * .σ 0 * .σ 1 * .σ 0 * .σ 1 * .σ 0 * .σ 1 := by
    rw [Braid.BraidGroup.mk_eq_lift, FreeGroup.lift_mk]
    rfl
  have e2 : Braid.BraidGroup.mk 3 (FreeGroup.mk Braid.ClosureDiagramSanity.knot819Word) =
      .σ 0 * .σ 0 * .σ 0 * .σ 1 * .σ 1 * .σ 0 * .σ 0 * .σ 1 := by
    rw [Braid.BraidGroup.mk_eq_lift, FreeGroup.lift_mk]
    simp [Braid.ClosureDiagramSanity.knot819Word, mul_assoc]
  have h : Braid.MarkovEquiv ⟨3, Braid.BraidGroup.mk 3 (FreeGroup.mk (torusWord 3 4))⟩
      ⟨3, Braid.BraidGroup.mk 3 (FreeGroup.mk Braid.ClosureDiagramSanity.knot819Word)⟩ := by
    rw [e1, e2, ← conj_word (Braid.BraidGroup.σ (n := 3) 0) (.σ 1) (Braid.BraidGroup.σ_braid rfl)]
    exact .rel _ _ (.inl ⟨_, rfl⟩)
  have h' := Braid.orientedReidemeisterEquivalent_of_markovEquiv (S := Set.univ)
    (fun _ => Set.mem_univ _) (fun _ => Set.mem_univ _) (Set.mem_univ _) h
  exact h'.reidemeisterEquivalent.tail
    (.inl Braid.ClosureDiagramSanity.closureDiagram_knot819Word_iso)

set_option maxRecDepth 100000 in
/-- The Conway polynomial of the standard diagram of `T(3, 4)` is `1 + 5 z² + 5 z⁴ + z⁶`; with
`z² = t - 2 + t⁻¹` this is the Alexander polynomial `t³ - t² + 1 - t⁻² + t⁻³`. -/
theorem conway_torusLinkDiagram_three_four :
    LinkPoly.conway (torusLinkDiagram 3 4) (torusLinkOrientation 3 4) =
      1 + 5 * X ^ 2 + 5 * X ^ 4 + X ^ 6 := by
  rw [LinkPoly.ConwaySanity.conway_eq_sum_of_coeff _ _ [1, 0, 5, 0, 5, 0, 1, 0, 0]
    (by decide +kernel)]
  change ∑ k ∈ Finset.range 9, _ = _
  simp [Finset.sum_range_succ, ← C_mul_X_pow_eq_monomial]

end TorusLinkDiagramSanity

end Published5
