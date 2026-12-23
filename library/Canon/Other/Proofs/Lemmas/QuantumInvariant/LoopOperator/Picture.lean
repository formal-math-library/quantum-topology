import Canon.Other.Proofs.Lemmas.Braid.BraidedLink.Track
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ClosureTrace
import Canon.Other.Proofs.Lemmas.QuantumInvariant.LoopOperator.Picture.Schedule
import Canon.Other.Proofs.Lemmas.Skein.SurfaceAlgebra.Components
import Canon.Other.Proofs.Lemmas.Skein.FramedLink.Pullback
import Canon.Other.Proofs.Lemmas.Skein.SpaceBracket.Vertical
import Canon.Other.Proofs.TQFT.BHMV.StateSpace

/-!
# Loops in a handlebody paired with strands outside

The schedule of loops and strands gives vertically framed curves in space: the loops lie in the
open standard handlebody and do not depend on the strands, and the strands lie outside it. The
bracket of the union is that of the closure of the loop word followed by squares of the strands,
so a weighted trace.

## Main definitions

* `Canon.LoopOperator.loopLink`: the loops as a framed link of the handlebody;
* `Canon.LoopOperator.signedSquareWord`: squares on the strands.

## Main results

* `Canon.LoopOperator.Picture.isProjectionOf_graphs`: the diagram of the picture;
* `Canon.LoopOperator.map_loopLink`: the loops are the same whatever the strands.
-/

noncomputable section

open Finset
open scoped Manifold ContDiff Real

namespace Canon

/-- A link moved by a vector. -/
def Link.translateBy (L : Link) (v : EuclideanSpace ℝ (Fin 3)) : Link where
  numComponents := L.numComponents
  curve i t := v + L.curve i t
  smooth i := contDiff_const.add (L.smooth i)
  periodic i t := congrArg (v + ·) (L.periodic i t)
  deriv_ne_zero i t := by rw [deriv_const_add]; exact L.deriv_ne_zero i t
  eq_imp i j s t h := L.eq_imp i j s t (add_left_cancel h)

lemma Link.deriv_shadow_translateBy (L : Link) (v : EuclideanSpace ℝ (Fin 3))
    (i : Fin (L.translateBy v).numComponents) (t : ℝ) :
    deriv ((L.translateBy v).shadow i) t = deriv (L.shadow i) t := by
  refine (Link.deriv_shadow _ i t).trans (Eq.trans ?_ (Link.deriv_shadow L i t).symm)
  simp only [Link.translateBy, deriv_const_add]

namespace Skein.SpaceBracket

open FrameParity WritheForm

/-- A moved vertical link is isotopic to the link. -/
lemma verticalLink_isIsotopic_translateBy {L : Link} (h : ∀ i t, deriv (L.shadow i) t ≠ 0) {c : ℝ}
    (hc : c ≠ 0) (v : E3) (h' : ∀ i t, deriv ((L.translateBy v).shadow i) t ≠ 0) :
    (verticalLink L h hc).IsIsotopic (verticalLink (L.translateBy v) h' hc) := by
  refine .rel _ _ ⟨Equiv.refl _, fun _ => false,
    fun i p => ⟨p.1 • v + L.curve i p.2, c • vertical⟩, fun i => contMDiff_mk_const
      ((contDiff_fst.smul contDiff_const).add ((L.smooth i).comp contDiff_snd)) _,
    fun u => isFramedLinkBand_vertical (L := L.translateBy (u • v))
      (fun i t => by rw [Link.deriv_shadow_translateBy]; exact h i t) hc, fun i t => ?_,
    fun i t => ?_⟩
  · refine Bundle.TotalSpace.ext ?_ HEq.rfl
    show (0 : ℝ) • v + L.curve i t = L.curve i t
    rw [zero_smul, zero_add]
  · refine Bundle.TotalSpace.ext ?_ HEq.rfl
    show (1 : ℝ) • v + L.curve i t = v + L.curve i t
    rw [one_smul]

lemma map_evalAt_laurentVariable {R : Type*} [CommRing R] (A : Rˣ) :
    Units.map (evalAt A : LaurentPolynomial ℤ →* R) laurentVariable = A :=
  Units.ext (by simpa [laurentVariable] using evalAt_T A 1)

end Skein.SpaceBracket

namespace LoopOperator

open BraidSchedule DiscPolar Picture Skein.SpaceBracket

variable {g k : ℕ} (S : Fin k → Finset (Fin g)) (n : Fin g → ℕ)

/-- Squares on the strands, as a word on all positions. -/
def signedSquareWord {N : ℕ} (k : ℕ) (bs : List (Fin (N - 1) × Bool)) : BraidWord (N + k) :=
  bs.flatMap fun b => List.replicate 2 (Fin.castLE (by omega) b.1, b.2)

lemma signedSquareWord_map_val {N : ℕ} (bs : List (Fin (N - 1) × Bool)) :
    (signedSquareWord k bs).map (Prod.map Fin.val id) = signedSquareLevels bs := by
  simp [signedSquareWord, signedSquareLevels, List.map_flatMap]

namespace Picture

/-- The radii and heights of loops and strands over the circle of angles. -/
def graphs (bs : List (Fin ((∑ i, n i) - 1) × Bool)) : BraidedGraphs ((∑ i, n i) + k) :=
  BraidSchedule.graphs
    ((isStretch_moves S n bs).valid_schedule (by norm_num)
      (state_injective le_rfl (by positivity) ∅ 0) (state_pos le_rfl ∅ 0))
    (isStretch_moves S n bs).final_eq

/-- The closure of the loop word followed by the squares is the diagram of the graphs. -/
lemma isProjectionOf_graphs (bs : List (Fin ((∑ i, n i) - 1) × Bool)) :
    (loopWord S n ++ signedSquareWord k bs).closureDiagram.IsProjectionOf (graphs S n bs).link :=
  (graphs S n bs).isProjectionOf_closureDiagram (by
    rw [List.map_append, loopWord_map_val, signedSquareWord_map_val, graphs, word_graphs,
      (isStretch_moves S n bs).levels_schedule])

/-- At every angle the loops are inside and the strands outside. -/
lemma placed_graphs (bs : List (Fin ((∑ i, n i) - 1) × Bool)) (i : Fin ((∑ i, n i) + k)) (t : ℝ) :
    Placed g t i ((graphs S n bs).radius i t, (graphs S n bs).height i t) := by
  have h := isStretch_moves S n bs
  have hr : Valid (3 / 4) (state g (∑ i, n i) 0 (∅ : Finset (Fin k)) 0) [] :=
    ⟨by norm_num, state_injective le_rfl (by positivity) ∅ 0, state_pos le_rfl ∅ 0⟩
  have hp : ∀ u ∈ Set.Ico (0 : ℝ) 1,
      Placed g u i (path (state g (∑ i, n i) 0 (∅ : Finset (Fin k)) 0) (moves S n bs) u i) := by
    intro u hu
    rw [← List.append_nil (moves S n bs)]
    rcases le_or_gt u (3 / 4) with hu' | hu'
    · exact h.path_mem hr u ⟨hu.1, hu'⟩ i
    · rw [h.path_of_ge hr u hu'.le]
      exact placed_base 0 u i
  rw [graphs, graphs_position]
  have e : ∀ r, polar g r (Int.fract t) = polar g r t := fun r => by
    simp only [polar, Int.fract, mul_sub, mul_comm (2 * π) (⌊t⌋ : ℝ),
      Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi]
  have := hp _ ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
  induction i using Fin.addCases with
  | left q => simpa only [placed_castAdd, e] using this
  | right a => simpa only [placed_natAdd, e] using this

/-- The track of a loop, which does not depend on the strands. -/
def loopTrack (a : Fin k) : List (ℝ × ℝ × ℝ × ℝ) :=
  (List.finRange g).flatMap fun e =>
    let c := holeCentre e
    track a (spread (sectorTime g (c + 3 / 2)) (sectorTime g (c + 29 / 20))
      ((outerLoops S e).reverse.map fun b =>
        (b, (beyondLane (holeDistance g e.rev) b, loopHeight b)))) ++
    track a (spread (sectorTime g (c - 29 / 20)) (sectorTime g (c - 3 / 2))
      ((outerLoops S e).map fun b => (b, (loopLane b, loopHeight b))))

/-- A loop has its track whatever the strands. -/
lemma track_natAdd_moves (bs : List (Fin ((∑ i, n i) - 1) × Bool)) (a : Fin k) :
    track (Fin.natAdd (∑ i, n i) a) (moves S n bs) = loopTrack S a := by
  have hne : ∀ q : Fin (∑ i, n i), Fin.castAdd k q ≠ Fin.natAdd (∑ i, n i) a := fun q e => by
    have := congrArg Fin.val e
    simp at this
    omega
  have hinj : Function.Injective (Fin.natAdd (∑ i, n i) : Fin k → _) := fun a b h => by
    simpa using h
  rw [moves, track_append, track_append, track_spread_eq_nil _ _ _ (outSteps g k _) ?_,
    track_spread_eq_nil _ _ _ (bs.flatMap (squareSteps g k)) ?_, List.append_nil, List.append_nil,
    track_flatMap, loopTrack]
  · refine congrArg List.flatten (List.map_congr_left fun e _ => ?_)
    simp only [holeMoves, track_append]
    rw [track_spread_eq_nil _ (sectorTime g (holeCentre e + 9 / 20)) _ _ ?_, List.append_nil]
    · refine congrArg₂ (· ++ ·) ?_ ?_
      · rw [← track_spread_map hinj a, riseSteps, List.map_map]
        rfl
      · rw [← track_spread_map hinj a, returnSteps, List.map_map]
        rfl
    · intro s hs
      simp only [List.mem_flatMap, passSteps] at hs
      obtain ⟨j, -, hs⟩ := hs
      split_ifs at hs with hq
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl | rfl <;> exact hne _
      · simp at hs
  · intro s hs
    simp only [List.mem_flatMap, squareSteps] at hs
    obtain ⟨b, -, hs⟩ := hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl <;> exact hne _
  · intro s hs
    simp only [outSteps, List.mem_map] at hs
    obtain ⟨q, -, rfl⟩ := hs
    exact hne q

/-- The radius and the height of a loop at an angle. -/
def loopPosition (a : Fin k) (t : ℝ) : ℝ × ℝ :=
  follow (loopLane a, loopHeight a) (loopTrack S a) (Int.fract t)

lemma graphs_natAdd (bs : List (Fin ((∑ i, n i) - 1) × Bool)) (a : Fin k) (t : ℝ) :
    ((graphs S n bs).radius (Fin.natAdd _ a) t, (graphs S n bs).height (Fin.natAdd _ a) t) =
      loopPosition S a t := by
  rw [graphs, graphs_position, path_apply, track_natAdd_moves, loopPosition]
  simp

/-- From the axis of the graphs to their place in space. -/
def shift (g : ℕ) : EuclideanSpace ℝ (Fin 3) := !₂[0, -axisDepth g, 0]

lemma spaceToPlaneTimesLine_shift {m : ℕ} (G : BraidedGraphs m) (i : Fin m) (t : ℝ) :
    spaceToPlaneTimesLine (shift g + G.spaceCurve i t) =
      (polar g (G.radius i t) t, G.height i t) := by
  simp [spaceToPlaneTimesLine, shift, BraidedGraphs.spaceCurve, polar, polarPoint]
  ring

/-- The vertical framed link of the picture. -/
def fullLink (bs : List (Fin ((∑ i, n i) - 1) × Bool)) :
    FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  verticalLink ((graphs S n bs).link.translateBy (shift g))
    (fun i t => by
      rw [Link.deriv_shadow_translateBy]; exact (graphs S n bs).isGeneric.immersed i t)
    one_ne_zero

/-- The loops of the picture in space. -/
def loopPart (bs : List (Fin ((∑ i, n i) - 1) × Bool)) :
    FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  (fullLink S n bs).sublink
    ⟨Fin.natAdd (∑ i, n i), fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩

/-- The strands of the picture in space. -/
def strandPart (bs : List (Fin ((∑ i, n i) - 1) × Bool)) :
    FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  (fullLink S n bs).sublink
    ⟨Fin.castAdd k, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩

lemma mem_standardHandlebodyUnion_singleton {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ standardHandlebodyUnion [g] ↔
      (spaceToPlaneTimesLine p).1 ∈ interior (discWithHoles g) ∧
        (spaceToPlaneTimesLine p).2 ∈ Set.Ioo (0 : ℝ) 1 := by
  show p ∈ (⋃ j : Fin [g].length, _ : Set _) ↔ _
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨j, hj⟩
    obtain rfl : j = ⟨0, by simp⟩ := by
      ext; have := j.isLt; simp at this; simp
    simpa [standardHandlebodyInterior, standardHandlebody, interior_prod_eq] using hj
  · intro h
    refine ⟨⟨0, by simp⟩, ?_⟩
    simpa [standardHandlebodyInterior, standardHandlebody, interior_prod_eq] using h

lemma image_loopPart_subset (bs : List (Fin ((∑ i, n i) - 1) × Bool)) :
    (loopPart S n bs).image ⊆ standardHandlebodyUnion [g] := by
  intro x hx
  obtain ⟨a, t, rfl⟩ := FramedLink.mem_image.1 hx
  show shift g + (graphs S n bs).spaceCurve (Fin.natAdd _ a) t ∈ standardHandlebodyUnion [g]
  rw [mem_standardHandlebodyUnion_singleton, spaceToPlaneTimesLine_shift]
  exact (placed_natAdd t a _).1 (placed_graphs S n bs (Fin.natAdd _ a) t)

lemma disjoint_strandPart (bs : List (Fin ((∑ i, n i) - 1) × Bool)) :
    Disjoint (strandPart S n bs).image
      (standardHandlebodyUnion [g] : Set (EuclideanSpace ℝ (Fin 3))) := by
  refine Set.disjoint_left.2 fun x hx hU => ?_
  obtain ⟨q, t, rfl⟩ := FramedLink.mem_image.1 hx
  have hU' : shift g + (graphs S n bs).spaceCurve (Fin.castAdd k q) t ∈
    standardHandlebodyUnion [g] := hU
  rw [mem_standardHandlebodyUnion_singleton, spaceToPlaneTimesLine_shift] at hU'
  rcases (placed_castAdd t q _).1 (placed_graphs S n bs (Fin.castAdd k q) t) with h | h | h
  · linarith [hU'.2.1]
  · linarith [hU'.2.2]
  · exact h (interior_subset hU'.1)

lemma support_fullLink (bs : List (Fin ((∑ i, n i) - 1) × Bool)) :
    (fullLink S n bs).support = (loopPart S n bs).support ∪ (strandPart S n bs).support := by
  ext v
  simp only [FramedLink.support, Set.mem_iUnion, Set.mem_union]
  constructor
  · rintro ⟨i, hi⟩
    revert hi
    refine Fin.addCases (m := ∑ i, n i) (n := k) (fun q hi => ?_) (fun a hi => ?_) i
    exacts [.inr ⟨q, hi⟩, .inl ⟨a, hi⟩]
  · rintro (⟨a, ha⟩ | ⟨q, hq⟩)
    exacts [⟨_, ha⟩, ⟨_, hq⟩]

/-- The loops in space do not depend on the strands. -/
lemma loopPart_eq (bs : List (Fin ((∑ i, n i) - 1) × Bool))
    (n' : Fin g → ℕ) (bs' : List (Fin ((∑ i, n' i) - 1) × Bool)) :
    loopPart S n bs = loopPart S n' bs' := by
  simp only [loopPart, FramedLink.sublink]
  congr 1
  funext a t
  refine Bundle.TotalSpace.ext ?_ HEq.rfl
  show shift g + (graphs S n bs).spaceCurve (Fin.natAdd _ a) t =
    shift g + (graphs S n' bs').spaceCurve (Fin.natAdd _ a) t
  obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 ((graphs_natAdd S n bs a t).trans
    (graphs_natAdd S n' bs' a t).symm)
  simp only at e₁ e₂
  simp only [BraidedGraphs.spaceCurve, e₁, e₂]

end Picture

lemma exists_loopLink : ∃ L : FramedLink (𝓡 3) (standardHandlebodyUnion [g]),
    L.map contMDiff_subtype_val Subtype.val_injective
      (isOrientationPreserving_standardHandlebodyOrientation [g]).injective_mfderiv =
      loopPart S 0 [] :=
  FramedLink.exists_map_eq contMDiff_subtype_val Subtype.val_injective
    (ManifoldOrientation.bijective_differential_val _) (loopPart S 0 [])
    (by rw [Subtype.range_coe_subtype]; exact image_loopPart_subset S 0 [])

/-- The loops as a framed link of the open standard handlebody. -/
def loopLink : FramedLink (𝓡 3) (standardHandlebodyUnion [g]) := (exists_loopLink S).choose

/-- The image of the loops in space is their part of the picture, whatever the strands. -/
lemma map_loopLink (bs : List (Fin ((∑ i, n i) - 1) × Bool)) :
    (loopLink S).map contMDiff_subtype_val Subtype.val_injective
        (isOrientationPreserving_standardHandlebodyOrientation [g]).injective_mfderiv =
      loopPart S n bs :=
  (exists_loopLink S).choose_spec.trans (loopPart_eq S 0 [] n bs)

end LoopOperator

end Canon
