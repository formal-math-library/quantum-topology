/-
Tests for the standard diagrams of small knots and links.
-/
import Canon.Braid.ClosureDiagram.Sanity
import Canon.Diagram.Alternating
import Canon.Diagram.Linking
import Canon.Diagram.Resolve
import Canon.Knot.SplittingNumber.Sanity
import Canon.Lemmas.Diagram.CodeLink
import Canon.Lemmas.Diagram.HopfProjection
import Canon.Lemmas.Knot.PositiveDiagrams
import Canon.Lemmas.Knot.TorusKnotDiagram
import Canon.Lemmas.Knot.TrivialLink
import Canon.Published2.StandardDiagram

/-!
# Tests for the standard diagrams

The diagrams are shown to be diagrams of the knots and links in space after which they are named,
with the numbers of their crossings and components, the signs of the crossings and the linking
numbers.  The Hopf link, the trefoil and the Whitehead link are not trivial.
-/

namespace Published2.StandardDiagram.Sanity

open Diagram

open scoped Manifold

/-! ### Trivial links -/

/-- Value. The diagram of the unlink with `k` components has `k` components. -/
theorem numComponents_unlink (k : ℕ) : (unlink k).numComponentsB = k := by
  have : IsEmpty (unlink k).Dart := inferInstanceAs (IsEmpty (Fin 0 × ZMod 4))
  rw [PD.numComponentsB, numCycles_eq_natCard, Nat.card_of_isEmpty]
  simp [unlink]

/-- Value. The diagrams of the empty link, of the unknot and of the unlink with three components
have no component, one and three. -/
theorem numComponents_trivial :
    empty.numComponentsB = 0 ∧ unknot.numComponentsB = 1 ∧ (unlink 3).numComponentsB = 3 := by
  decide

/-- Property. A diagram is the standard diagram of the unlink with `k` components, up to
relabelling, exactly when it has no crossing and `k` circles. -/
theorem iso_unlink_iff (P : PD) (k : ℕ) :
    P.Iso (unlink k) ↔ P.numCrossings = 0 ∧ P.loops = k := by
  constructor
  · rintro ⟨h, e, -⟩
    exact ⟨(Fintype.card_fin _).symm.trans ((Fintype.card_congr e).trans (Fintype.card_fin 0)), h⟩
  · rintro ⟨h0, hk⟩
    have hP : IsEmpty P.Crossing := by rw [PD.Crossing, h0]; infer_instance
    have hU : IsEmpty (unlink k).Crossing := inferInstanceAs (IsEmpty (Fin 0))
    exact ⟨hk, Equiv.equivOfIsEmpty _ _, fun _ => 0, fun c => isEmptyElim c, fun c => isEmptyElim c⟩

/-- Property. Adding a circle to the unlink gives the unlink with one more component. -/
theorem addLoop_unlink (k : ℕ) : (unlink k).addLoop = unlink (k + 1) := rfl

/-- Example. In any direction the diagram of the unlink is a diagram of the trivial link. -/
theorem isDiagramOf_unlink (k : ℕ) (o : (unlink k).Orientation) :
    (unlink k).IsDiagramOf o (Knot.trivialLink k) := by
  obtain ⟨D, hD, hc⟩ := Knot.exists_isDiagramOf_unlink_crossingNumber_eq_zero k
  have h := PD.presents_of_numCrossings_eq_zero (unlink k) o D rfl rfl
    (D.crossingNumber_eq_zero_iff.1 hc)
  obtain ⟨L, h1, h2⟩ := hD
  exact ⟨D, h, L, (Knot.trivialLink_isotopic_unlink k).trans h1, h2⟩

/-- Example. The empty diagram has no crossing and no component, and it is a diagram of the link
without components. -/
theorem isDiagramOf_empty (o : empty.Orientation)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 0) :
    empty.numCrossings = 0 ∧ empty.numComponentsB = 0 ∧ empty.IsDiagramOf o L := by
  refine ⟨rfl, numComponents_unlink 0, ?_⟩
  have h : Knot.trivialLink 0 = L := Knot.Link.ext fun i => i.elim0
  exact h ▸ isDiagramOf_unlink 0 o

/-- Example. The circle without crossings has one component, and it is a diagram of the unknot. -/
theorem isDiagramOf_unknot (o : unknot.Orientation) :
    unknot.numCrossings = 0 ∧ unknot.numComponentsB = 1 ∧ unknot.IsDiagramOf o Knot.unknot := by
  refine ⟨rfl, numComponents_unlink 1, ?_⟩
  obtain ⟨D, hD, hc⟩ := Knot.exists_isDiagramOf_unknot_crossingNumber_eq_zero
  exact ⟨D, PD.presents_of_numCrossings_eq_zero unknot o D rfl rfl
    (D.crossingNumber_eq_zero_iff.1 hc), hD⟩

/-! ### The Hopf link -/

/-- Value. The diagram of the Hopf link has two alternating crossings and two components, each of
which meets the other. -/
theorem hopf_values :
    hopf.numCrossings = 2 ∧ hopf.loops = 0 ∧ hopf.numComponentsB = 2 ∧ hopf.IsAlternating := by
  decide

/-- Value. Both crossings of the positive Hopf link are positive, and its components have linking
number `1`. -/
theorem sign_hopf :
    (∀ c, hopf.sign hopfOrientation c = 1) ∧
      ∀ a b, a ≠ b → hopf.linking hopfOrientation a b = 1 := by
  decide

/-- Example. The positive Hopf link is the mirror image of the standard Hopf link in space, whose
components have linking number `-1`. -/
theorem isDiagramOf_hopf : hopf.IsDiagramOf hopfOrientation Knot.hopfLink.mirror :=
  PD.isDiagramOf_hopfCode_hopfLink.mirror.of_isoCarrying (by decide)

/-- Non-example. The Hopf link is linked: no Reidemeister moves lead from its diagram to the unlink
with two components. -/
theorem not_reidemeisterEquivalent_hopf : ¬ hopf.ReidemeisterEquivalent (unlink 2) := fun h =>
  Braid.ClosureDiagramSanity.not_reidemeisterEquivalent_hopfWord_nil <| h.trans <|
    Relation.ReflTransGen.single <| Or.inl <| PD.Iso.symm <|
      (iso_unlink_iff _ 2).2 ⟨rfl, by decide⟩

/-! ### The left-handed trefoil -/

/-- Value. The diagram of the left-handed trefoil has three alternating crossings and one
component. -/
theorem trefoilLeft_values :
    trefoilLeft.numCrossings = 3 ∧ trefoilLeft.loops = 0 ∧ trefoilLeft.numComponentsB = 1 ∧
      trefoilLeft.IsAlternating := by
  decide

/-- Value. The crossings of the left-handed trefoil are negative. -/
theorem sign_trefoilLeft : ∀ c, trefoilLeft.sign trefoilLeftOrientation c = -1 := by
  decide

/-- Value. The strand of the trefoil leaves each crossing below, at the darts `0` and `3`, so it runs
down the braid. -/
theorem out_trefoilLeft :
    ∀ (c : trefoilLeft.Crossing) (i : ZMod 4),
      trefoilLeftOrientation.out (c, i) = true ↔ i = 0 ∨ i = 3 := by
  decide

/-- Example. The diagram is one of the left-handed trefoil in space. -/
theorem isDiagramOf_trefoilLeft :
    trefoilLeft.IsDiagramOf trefoilLeftOrientation Knot.leftTrefoil :=
  PD.isDiagramOf_trefoilCode_leftTrefoil.of_isoCarrying (by decide)

/-- Non-example. The left-handed trefoil is not its mirror image, the right-handed one: no
Reidemeister moves lead from one diagram to the other. -/
theorem not_reidemeisterEquivalent_mirror_trefoilLeft :
    ¬ trefoilLeft.mirror.ReidemeisterEquivalent trefoilLeft := by
  intro h
  have h0 : (Braid.closureDiagram Braid.ClosureDiagramSanity.trefoilWord).ReidemeisterEquivalent
      trefoilLeft.mirror :=
    Relation.ReflTransGen.single <| Or.inl ⟨rfl, Equiv.refl _, fun _ => 0, by decide, by decide⟩
  exact Braid.ClosureDiagramSanity.not_reidemeisterEquivalent_trefoilWord_leftTrefoilWord
    (h0.trans h)

/-! ### The Whitehead link -/

/-- Value. The diagram of the Whitehead link has five alternating crossings and two components. -/
theorem whitehead_values :
    whitehead.numCrossings = 5 ∧ whitehead.loops = 0 ∧ whitehead.numComponentsB = 2 ∧
      whitehead.IsAlternating := by
  decide

/-- Value. The components of the Whitehead link have linking number zero. -/
theorem linking_whitehead :
    ∀ a b, a ≠ b → whitehead.linking (Braid.closureOrientation _) a b = 0 := by
  decide +kernel

/-- Value. Directed along the braid, the Whitehead link has two positive and three negative
crossings. -/
theorem sign_whitehead :
    (List.finRange 5).map (whitehead.sign (Braid.closureOrientation _)) = [1, -1, 1, -1, -1] := by
  decide +kernel

/-- The directions of the strands at the darts of the diagram of the Whitehead link, when the
components leave the first crossing at the darts `0` and `1` if `a` and `b` are true. -/
def whiteheadOut (a b : Bool) (d : whitehead.Dart) : Bool :=
  let next := fun x => whitehead.opp (whitehead.edge x)
  if ∃ k : Fin 10, next^[k] ((0 : Fin 5), (0 : ZMod 4)) = d then a
  else if ∃ k : Fin 10, next^[k] ((0 : Fin 5), (1 : ZMod 4)) = d then b
  else if ∃ k : Fin 10, whitehead.edge (next^[k] ((0 : Fin 5), (0 : ZMod 4))) = d then !a else !b

/-- A strand keeps its direction from one crossing to the next. -/
theorem out_iterate {D : PD} (o : D.Orientation) (d : D.Dart) (k : ℕ) :
    o.out ((fun x => D.opp (D.edge x))^[k] d) = o.out d := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', o.out_opp, o.out_edge, Bool.not_not, ih]

/-- An orientation of the diagram of the Whitehead link is given by the directions of the two
strands at the first crossing. -/
theorem out_whitehead (o : whitehead.Orientation) :
    o.out = whiteheadOut (o.out ((0 : Fin 5), (0 : ZMod 4)))
      (o.out ((0 : Fin 5), (1 : ZMod 4))) := by
  have key : ∀ d : whitehead.Dart, ∃ k : Fin 10,
      let x := (fun x => whitehead.opp (whitehead.edge x))^[k] ((0 : Fin 5), (0 : ZMod 4))
      let y := (fun x => whitehead.opp (whitehead.edge x))^[k] ((0 : Fin 5), (1 : ZMod 4))
      x = d ∨ y = d ∨ whitehead.edge x = d ∨ whitehead.edge y = d := by
    decide +kernel
  funext d
  unfold whiteheadOut
  dsimp only
  split_ifs with h1 h2 h3
  · obtain ⟨k, rfl⟩ := h1
    exact out_iterate o _ _
  · obtain ⟨k, rfl⟩ := h2
    exact out_iterate o _ _
  · obtain ⟨k, rfl⟩ := h3
    rw [o.out_edge, out_iterate]
  · obtain ⟨k, hk | hk | hk | rfl⟩ := key d
    · exact absurd ⟨k, hk⟩ h1
    · exact absurd ⟨k, hk⟩ h2
    · exact absurd ⟨k, hk⟩ h3
    · rw [o.out_edge, out_iterate]

/-- Value. The diagram of the Whitehead link has writhe `-1` for each of its orientations. -/
theorem writhe_whitehead (o : whitehead.Orientation) : whitehead.writhe o = -1 := by
  have key : ∀ a b, (∑ c : whitehead.Crossing,
      if (whiteheadOut a b (c, 0) == whiteheadOut a b (c, 1)) != whitehead.oddOver c then (1 : ℤ)
        else -1) = -1 := by
    decide +kernel
  unfold PD.writhe PD.sign
  rw [out_whitehead o]
  exact key _ _

/-- Value. In a Fox colouring of the unlink every component has a colour of its own. -/
theorem numFoxColourings_unlink (k p : ℕ) : (unlink k).numFoxColourings p = p ^ k := by
  have : IsEmpty (unlink k).Dart := inferInstanceAs (IsEmpty (Fin 0 × ZMod 4))
  have e : (unlink k).FoxColouring p ≃ (Fin k → ZMod p) :=
    { toFun := fun c => c.loop
      invFun := fun g => ⟨isEmptyElim, g, isEmptyElim, isEmptyElim, isEmptyElim⟩
      left_inv := fun c => PD.FoxColouring.ext (funext isEmptyElim) rfl
      right_inv := fun _ => rfl }
  rw [PD.numFoxColourings, Nat.card_congr e, Nat.card_fun, Nat.card_zmod, Nat.card_fin]

/-- Non-example. The Whitehead link is linked, although its linking number is zero: it has fewer
Fox colourings with three colours than the unlink with two components, so that no Reidemeister moves
lead from one to the other. -/
theorem not_reidemeisterEquivalent_whitehead :
    ¬ whitehead.ReidemeisterEquivalent (unlink 2) := by
  intro h
  have h1 := h.numFoxColourings_eq 3
  have h2 : whitehead.numFoxColourings 3 ≤ 3 :=
    (Braid.ClosureDiagramSanity.closureDiagram_whiteheadWord_iso.numFoxColourings_eq 3).trans_le
      Knot.SplittingNumberSanity.numFoxColourings_whitehead_le
  rw [numFoxColourings_unlink] at h1
  omega

/-! ### The knot `8_19` -/

/-- Value. The diagram of `8_19` has eight crossings, which do not alternate, and one component. -/
theorem knot819_values :
    knot819.numCrossings = 8 ∧ knot819.loops = 0 ∧ knot819.numComponentsB = 1 ∧
      ¬ knot819.IsAlternating := by
  decide +kernel

/-- Value. Directed along the braid, all crossings of `8_19` are positive. -/
theorem sign_knot819 : ∀ c, knot819.sign (Braid.closureOrientation _) c = 1 := by
  decide +kernel

/-- The braid `σ₁³ σ₂² σ₁² σ₂` is conjugate to the torus braid `(σ₁ σ₂)⁴`. -/
theorem conj_torusBraid :
    Braid.BraidGroup.mk 3 (FreeGroup.mk [(0, true), (0, true), (0, true), (1, true), (1, true),
      (0, true), (0, true), (1, true)]) =
      Braid.BraidGroup.σ (n := 3) 0 ^ 2 * Braid.torusBraid 3 4 *
        (Braid.BraidGroup.σ (n := 3) 0 ^ 2)⁻¹ := by
  obtain ⟨a, ha⟩ : ∃ a, a = Braid.BraidGroup.σ (n := 3) 0 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = Braid.BraidGroup.σ (n := 3) 1 := ⟨_, rfl⟩
  have hab : a * (b * a) = b * (a * b) := by
    rw [ha, hb, ← mul_assoc, ← mul_assoc]
    exact Braid.BraidGroup.σ_braid (n := 3) (i := 0) (j := 1) rfl
  have hab' : ∀ x, a * (b * (a * x)) = b * (a * (b * x)) := fun x => by
    simpa only [mul_assoc] using congrArg (· * x) hab
  have h1 : Braid.BraidGroup.mk 3 (FreeGroup.mk [(0, true), (0, true), (0, true), (1, true),
      (1, true), (0, true), (0, true), (1, true)]) = a * (a * (a * (b * (b * (a * (a * b)))))) := by
    rw [ha, hb]
    rfl
  have h2 : Braid.torusBraid 3 4 = a * (b * (a * (b * (a * (b * (a * b)))))) := by
    have h : Braid.torusBraid 3 4 = (a * (b * 1)) ^ 4 := by rw [ha, hb]; rfl
    rw [h]
    simp only [pow_succ, pow_zero, one_mul, mul_one, mul_assoc]
  rw [h1, h2, ← ha, eq_mul_inv_iff_mul_eq]
  simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  rw [hab' a, ← hab' (a * (b * a)), hab]

/-- Example. The diagram of `8_19`, directed along the braid, is a diagram of the torus knot
`T(4, 3)` in the 3-sphere. -/
theorem isDiagramOfSphere_knot819 :
    knot819.IsDiagramOfSphere (Braid.closureOrientation _) (Knot.torusKnot 4 3 rfl) := by
  obtain ⟨K₀, hc, hK₀⟩ := Braid.exists_isClosure_torusBraid 3 4 (by decide) (by decide) rfl
  obtain ⟨w₀, L', hw₀, hL', hiso⟩ := hc.conj (Braid.BraidGroup.σ (n := 3) 0 ^ 2)
  obtain ⟨L'', hL'', hiso'⟩ := hL'.exists_isotopic_of_mk_eq (hw₀.trans conj_torusBraid.symm)
  obtain ⟨D, hP, L₃, h1, h2⟩ := hL''.isDiagramOf
  have e : Knot.torusKnot 4 3 rfl = K₀.toSphere := hK₀.symm
  rw [e]
  exact ⟨K₀, Knot.Link.IsotopicB.refl _, D, hP, L₃, (hiso.symm.trans hiso').trans h1, h2⟩

end Published2.StandardDiagram.Sanity
