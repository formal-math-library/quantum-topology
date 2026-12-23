import Canon.Other.Proofs.Knot.Tangle.BraidTangle
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.ClosureSide
import Canon.Other.Proofs.Lemmas.Knot.Tangle.ClosureColours
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.ProjectiveTrace
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ADOEvaluation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.UnrolledLinkInvariant
import Canon.Other.Proofs.Lemmas.QuantumInvariant.UnrolledPlainInvariance
import Canon.Other.Proofs.QuantumInvariant.KirbyColouredValue

/-!
# The renormalised value of a closed braid of one typical colour

A plain diagram that is isotopic to a word of upward strands closed up on the right has, with all
strands coloured `V_α` for typical `α`, the open state sum of the word as its renormalised value,
up to the modified dimension of `V_α` and the twist scalar to the difference of the writhes.

## Main result

* `Canon.UnrolledWeightModule.isProjectiveRenormalizedValue_closure_iff`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon

namespace BraidWord

open SlicedTangle

universe u u' v'

variable {κ : Type u} {κ' : Type u'} {Coupon' : List (TangleEnd κ') → List (TangleEnd κ') → Type v'}
  {m : ℕ}

/-- With one colour the colours on top are those at the bottom. -/
theorem topColours_one_colour (a : κ) : ∀ w : BraidWord (m + 1),
    topColours (fun _ => a) w = fun _ => a
  | [] => rfl
  | _ :: w => topColours_one_colour a w

/-- Colouring a word of one colour. -/
theorem wordSlices_colourStrands (f : κ → κ') (a : κ) : ∀ w : BraidWord (m + 1),
    (wordSlices (Coupon := NoCoupon κ) (fun _ => a) w).map
        (Slice.colourStrands (Coupon := Coupon') f) = wordSlices (fun _ => f a) w
  | [] => rfl
  | l :: w => by
    refine congrArg₂ List.cons ?_ (wordSlices_colourStrands f a w)
    simp [letterSlice, Slice.colourStrands, Generator.colourStrands, upEnds_eq_ofFn,
      List.map_take, List.ofFn_const]

/-- A word of one colour closed up on the right is, coloured, the closed-up cut closure. -/
theorem rightClosure_colourStrands {κ : Type} (f : κ → κ') (a : κ) (w : BraidWord (m + 1))
    (h : topColours (fun _ : Fin (m + 1) => f a) w = fun _ => f a) :
    (rightClosure (List.replicate (m + 1) (a, true)) (wordSlices (fun _ => a) w)).map
        (Slice.colourStrands (Coupon := Coupon') f) =
      (cutClosure (fun _ : Fin (m + 1) => f a) w h).closeUp.slices := by
  have hu : upEnds (fun _ : Fin m => f a) = List.replicate m (f a, true) := by
    simp [upEnds_eq_ofFn, List.ofFn_const]
  simp only [closeUp, comp, ofGenerator, SlicedTangle.whiskerRight]
  simp only [rightClosure, List.map_append, BraidWord.colourStrands_cupsWord,
      BraidWord.colourStrands_capsWord,
    List.replicate_succ]
  simp [cutClosure, cupsWord, capsWord, Fin.tail_def, hu, Slice.whisker, TangleEnd.flip,
    Slice.colourStrands, Function.comp_def, dualEnds]
  rw [← wordSlices_colourStrands f a w, List.map_map]
  simp [Function.comp_def, Slice.colourStrands]

end BraidWord

namespace UnrolledWeightModule

open SlicedTangle RenormalizedInvariant ModifiedTraceConstruction

variable {r : ℕ} [r.AtLeastTwo]

/-- A plain diagram isotopic to an upward word closed up on the right has, with all strands
coloured `V_α`, the open state sum of the word as value, corrected by modified dimension and
twists. -/
theorem isProjectiveRenormalizedValue_closure_iff {α : ℂ} (hα : α ∈ typicalParameters r) {m : ℕ}
    (v : BraidWord (m + 1)) {d : SlicedTangle Unit (NoCoupon Unit) [] []}
    (h : PlainIsotopic [] [] d.slices (rightClosure (List.replicate (m + 1) ((), true))
      (BraidWord.wordSlices (fun _ => ()) v))) (x : ℂ) :
    IsProjectiveRenormalizedValue r (d.colourStrands fun _ => highestWeightModule r α) x ↔
      x = twistScalar r α ^ (wordWrithe d.slices -
          wordWrithe (BraidWord.wordSlices (fun _ : Fin (m + 1) => ()) v)) *
        (ADO.openTrace r (fun _ => α) v ⟨0, NeZero.pos r⟩ ⟨0, NeZero.pos r⟩ * modifiedDim r α) := by
  set U : List (TangleEnd Unit) := List.replicate (m + 1) ((), true) with hU
  set V := highestWeightModule r α
  have hwr : wordWrithe (rightClosure U (BraidWord.wordSlices (fun _ => ()) v)) =
      wordWrithe (BraidWord.wordSlices (fun _ : Fin (m + 1) => ()) v) := by
    simp [rightClosure]
  have hp : IsPath [] (rightClosure U (BraidWord.wordSlices (fun _ => ()) v)) [] :=
    h.2.1
  let d' : SlicedTangle Unit (NoCoupon Unit) [] [] := ⟨_, hp⟩
  have ht : BraidWord.topColours (highestWeightModule r ∘ fun _ : Fin (m + 1) => α) v =
      highestWeightModule r ∘ fun _ : Fin (m + 1) => α := BraidWord.topColours_one_colour V v
  let T := BraidWord.cutClosure (Coupon := CouponColour (UnrolledWeightModule r))
    (highestWeightModule r ∘ fun _ : Fin (m + 1) => α) v ht
  have hI := isObjectIdeal_rightIdealGeneratedBy (idealGenerator r)
  have hV : rightIdealGeneratedBy (idealGenerator r) V := generated_highestWeightModule hα
  have e : (d'.colourStrands fun _ => V).slices = T.closeUp.slices :=
    BraidWord.rightClosure_colourStrands (fun _ => V) () v ht
  have hT : IsLevelValue (typicalTrace r) (d'.colourStrands fun _ => V)
      (ADO.openTrace r (fun _ => α) v ⟨0, NeZero.pos r⟩ ⟨0, NeZero.pos r⟩ * modifiedDim r α) := by
    rw [SlicedTangle.ext e]
    have h := isLevelValue_closeUp hI isModifiedTrace_typicalTrace hV T
    rwa [ADO.cutEndomorphism_cutClosure (fun _ => α) v ht (BraidWord.topColours_one_colour α v),
      map_smul, smul_eq_mul,
      show typicalTrace r V hV (𝟙 ((highestWeightModule r ∘ fun _ : Fin (m + 1) => α) 0)) = _ from
        typicalTrace_highestWeightModule hα hV] at h
  have hd : IsLevelValue (typicalTrace r) (d.colourStrands fun _ => V)
      (twistScalar r α ^ (wordWrithe d.slices -
          wordWrithe (BraidWord.wordSlices (fun _ : Fin (m + 1) => ()) v)) *
        (ADO.openTrace r (fun _ => α) v ⟨0, NeZero.pos r⟩ ⟨0, NeZero.pos r⟩ *
          modifiedDim r α)) := by
    rw [← hwr]
    exact (isLevelValue_of_plainIsotopic (d := d') (d' := d) h.symm _).1 hT
  have hunique : ∀ y, IsProjectiveRenormalizedValue r (d.colourStrands fun _ => V) y →
      y = _ := fun y hy => by
    obtain ⟨t, ht', hd', P, hP, S, hS, rfl⟩ := hy
    refine isLevelValue_unique isModifiedTrace_typicalTrace ?_ hd
    rw [eq_projectiveTrace ht' hd']
    exact isLevelValue_of_isRenormalizedValue (respectsCouponMoves _root_.id couponColour)
      hI isModifiedTrace_typicalTrace ⟨P, generated_of_projective P, S, hS, rfl⟩
  refine ⟨hunique x, fun hx => ?_⟩
  have hedge : HasEdgeColouredIn (d.colourStrands fun _ => V) fun P => Projective P := by
    obtain ⟨s, p, q, hp, hq, -, hsl, ⟨a, ha, -⟩, -⟩ := hd
    obtain ⟨y, p', rfl⟩ : ∃ y p', p = y :: p' := by
      cases p with
      | nil => simp [← (show ([] : List (TangleEnd (UnrolledWeightModule r))) = s from hp)] at ha
      | cons y p' => exact ⟨y, p', rfl⟩
    have hy : y ∈ (d.colourStrands fun _ => V).slices := by simp [hsl]
    refine ⟨y, hy, ?_⟩
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 hy
    have hne : z.src ++ z.tgt ≠ [] := by
      obtain ⟨l, g, k⟩ := z
      cases g with
      | coupon box => exact nomatch box
      | _ => simp [Slice.src, Slice.tgt, Generator.src, Generator.tgt]
    obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ hne
    refine ⟨Prod.map (fun _ => V) _root_.id c, ?_, projective_of_iso_typical hα (Iso.refl _)⟩
    rw [Slice.src_colourStrands, Slice.tgt_colourStrands, ← List.map_append]
    exact List.mem_map_of_mem hc
  obtain ⟨P, hP, S, hS⟩ := exists_isCuttingPresentation _ hedge
  have hy : IsProjectiveRenormalizedValue r (d.colourStrands fun _ => V) _ :=
    ⟨projectiveTrace r, isModifiedTrace_projectiveTrace,
      fun β hβ h => projectiveTrace_highestWeightModule hβ h, P, hP, S, hS, rfl⟩
  exact hx ▸ hunique _ hy ▸ hy

end UnrolledWeightModule

end Canon
