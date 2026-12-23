import Canon.Other.Proofs.Lemmas.QuantumInvariant.LoopOperator.Picture
import Canon.Other.Proofs.Lemmas.Skein.SpaceBracket
import Canon.Other.Proofs.TQFT.BHMV.PairingRadical

/-!
# The pairing of loop monomials with strands outside the handlebody

The strands of the picture do not depend on the loops. So one outside link pairs every combination
of loop monomials, and a combination in the radical of the pairing gives a vanishing combination
of weighted traces of the loop words.

## Main results

* `Canon.LoopOperator.pairing_loopLink`: the pairing is the weighted trace;
* `Canon.LoopOperator.sum_axisTrace_eq_zero`: combinations in the radical have zero traces.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.LoopOperator

open BraidSchedule DiscPolar Picture Skein.SpaceBracket

variable {g k : ℕ} (S : Fin k → Finset (Fin g)) (n : Fin g → ℕ)

namespace Picture

/-- The steps of the strands do not depend on the loops. -/
lemma passSteps_eq_map (N : ℕ) (d : ℝ) (q : ℕ) :
    passSteps g k N d q =
      (passSteps g 0 N d q).map (Prod.map (Fin.castLE (Nat.le_add_right _ k)) id) := by
  unfold passSteps
  split_ifs <;> rfl

lemma outSteps_eq_map (N : ℕ) : outSteps g k N =
    (outSteps g 0 N).map (Prod.map (Fin.castLE (Nat.le_add_right _ k)) id) := by
  simp only [outSteps, List.map_map]
  rfl

lemma squareSteps_eq_map {N : ℕ} (b : Fin (N - 1) × Bool) : squareSteps g k b =
    (squareSteps g 0 b).map (Prod.map (Fin.castLE (Nat.le_add_right _ k)) id) := rfl

/-- A strand has the same track whatever the loops. -/
lemma track_castAdd_moves (bs : List (Fin ((∑ i, n i) - 1) × Bool)) (q : Fin (∑ i, n i)) :
    track (Fin.castAdd k q) (moves S n bs) =
      track (Fin.castAdd 0 q) (moves (fun a : Fin 0 => a.elim0) n bs) := by
  have hinj := Fin.castLE_injective (Nat.le_add_right (∑ i, n i) k)
  have hne : ∀ {k' : ℕ} (a : Fin k'), Fin.natAdd (∑ i, n i) a ≠ Fin.castAdd k' q := fun a e => by
    have := congrArg Fin.val e
    simp at this
    omega
  have hloops : ∀ {k' : ℕ} (S' : Fin k' → Finset (Fin g)),
      track (Fin.castAdd k' q) ((List.finRange g).flatMap (holeMoves S' n)) =
        (List.finRange g).flatMap fun e => track (Fin.castAdd k' q)
          (spread (sectorTime g (holeCentre e + 9 / 20)) (sectorTime g (holeCentre e - 9 / 20))
            ((List.range (n e)).flatMap fun j => passSteps g k' (∑ i, n i)
              (holeDistance g e.rev) (strandsBefore n e + j))) := by
    intro k' S'
    rw [track_flatMap]
    refine congrArg List.flatten (List.map_congr_left fun e _ => ?_)
    simp only [holeMoves, track_append]
    rw [track_spread_eq_nil _ (sectorTime g (holeCentre e + 3 / 2)) _ _ ?_,
      track_spread_eq_nil _ (sectorTime g (holeCentre e - 29 / 20)) _ _ ?_, List.nil_append,
      List.append_nil]
    all_goals
      intro s hs
      simp only [returnSteps, riseSteps, List.mem_map] at hs
      obtain ⟨a, -, rfl⟩ := hs
      exact hne a
  rw [moves, moves, track_append, track_append, track_append, track_append, hloops, hloops]
  have hq : Fin.castAdd k q = Fin.castLE (Nat.le_add_right _ k) (Fin.castAdd 0 q) := rfl
  refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·)
    (congrArg List.flatten (List.map_congr_left fun e _ => ?_)) ?_) ?_
  · simp only [hq, passSteps_eq_map (k := k), ← List.map_flatMap, track_spread_map hinj]
  · rw [hq, outSteps_eq_map, track_spread_map hinj]
  · rw [show squareSteps g k (N := ∑ i, n i) = fun b => _ from funext squareSteps_eq_map, hq,
      ← List.map_flatMap, track_spread_map hinj]

end Picture

/-- The strands of the picture with no loops, as a framed link of space. -/
def outerLink (bs : List (Fin ((∑ i, n i) - 1) × Bool)) :
    FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  strandPart (fun a : Fin 0 => a.elim0) n bs

lemma strandPart_eq_outerLink (bs : List (Fin ((∑ i, n i) - 1) × Bool)) :
    strandPart S n bs = outerLink n bs := by
  simp only [outerLink, strandPart, FramedLink.sublink]
  congr 1
  funext q t
  refine Bundle.TotalSpace.ext ?_ HEq.rfl
  show shift g + (Picture.graphs S n bs).spaceCurve (Fin.castAdd k q) t =
    shift g + (Picture.graphs (fun a : Fin 0 => a.elim0) n bs).spaceCurve (Fin.castAdd 0 q) t
  have h : ∀ {k' : ℕ} (S' : Fin k' → Finset (Fin g)),
      ((Picture.graphs S' n bs).radius (Fin.castAdd k' q) t,
        (Picture.graphs S' n bs).height (Fin.castAdd k' q) t) =
        follow (outLane g q, 3 / 2)
          (track (Fin.castAdd 0 q) (moves (fun a : Fin 0 => a.elim0) n bs)) (Int.fract t) := by
    intro k' S'
    rw [Picture.graphs, graphs_position, path_apply, track_castAdd_moves]
    simp
  obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 ((h S).trans (h fun a : Fin 0 => a.elim0).symm)
  simp only at e₁ e₂
  simp only [BraidedGraphs.spaceCurve, e₁, e₂]

/-- The outer strands lie outside the handlebody. -/
lemma disjoint_outerLink (bs : List (Fin ((∑ i, n i) - 1) × Bool)) :
    Disjoint (outerLink n bs).image
      (Set.range (Subtype.val : standardHandlebodyUnion [g] → EuclideanSpace ℝ (Fin 3))) := by
  rw [Subtype.range_coe_subtype]
  exact disjoint_strandPart _ n bs

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- The bracket of the union of a loop monomial with the outer strands is the weighted trace of
the loop word followed by the squares. -/
theorem pairing_loopLink (bs : List (Fin ((∑ i, n i) - 1) × Bool)) :
    spaceBracket A (SkeinModule.unionMap R A
      (contMDiff_subtype_val (I := 𝓡 3) (U := standardHandlebodyUnion [g])) Subtype.val_injective
      (isOrientationPreserving_standardHandlebodyOrientation [g]) (outerLink n bs)
      (disjoint_outerLink n bs) (SkeinModule.mk _ R A (loopLink S))) =
      ClosureTrace.axisTrace A
        (ClosureTrace.bracketMatrix A (loopWord S n ++ signedSquareWord k bs)) := by
  have hw := ClosureTrace.map_kauffmanBracket_closureDiagram (evalAt A)
    (loopWord S n ++ signedSquareWord k bs)
  rw [map_evalAt_laurentVariable] at hw
  rw [SkeinModule.unionMap_mk, spaceBracket_mk, ← hw]
  rw [linkValue_eq_of_isIsotopic A (L' := fullLink S n bs)
    (FramedLink.isIsotopic_of_support_eq (by
      rw [FramedLink.support_union, support_fullLink, map_loopLink S n bs,
        strandPart_eq_outerLink])), fullLink,
    ← linkValue_eq_of_isIsotopic A (verticalLink_isIsotopic_translateBy
      (Picture.graphs S n bs).isGeneric.immersed one_ne_zero (shift g) _)]
  exact linkValue_verticalLink A (isProjectionOf_graphs S n bs) (UnorientedDiagram.isIso_refl _)

/-- A combination of loop monomials in the radical of the pairing has zero weighted traces. -/
theorem sum_axisTrace_eq_zero {ι : Type*} (s : Finset ι) (c : ι → R) (κ : ι → ℕ)
    (T : ∀ i, Fin (κ i) → Finset (Fin g))
    (hz : ∑ i ∈ s, c i • SkeinModule.mk (standardHandlebodyOrientation [g]) R A (loopLink (T i)) ∈
      pairingRadical R A (contMDiff_subtype_val (I := 𝓡 3) (U := standardHandlebodyUnion [g]))
        Subtype.val_injective (isOrientationPreserving_standardHandlebodyOrientation [g]))
    (bs : List (Fin ((∑ i, n i) - 1) × Bool)) :
    ∑ i ∈ s, c i * ClosureTrace.axisTrace A
      (ClosureTrace.bracketMatrix A (loopWord (T i) n ++ signedSquareWord (κ i) bs)) = 0 := by
  have h := congrArg (spaceBracket A)
    (mem_pairingRadical.1 hz (outerLink n bs) (disjoint_outerLink n bs))
  simpa [map_sum, map_smul, pairing_loopLink _ n A bs] using h

end Canon.LoopOperator
