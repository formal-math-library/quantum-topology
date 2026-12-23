import Canon.Other.Proofs.Lemmas.QuantumInvariant.Abelian.Link
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Block.CablePicture
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CableColour

/-!
# Signs and weights of parallels of a two-dimensional component

In the closure of the blocks of parallels of one component of the two-dimensional colour, the
turning parity and the weights of the crossings multiply up to a factor that does not see the
parallels times a power read from the linking sums. The value of a framed link of parallels is
the value of this closure times the weights.

## Main definitions

* `Canon.UnrolledWeightModule.parallelEnds`, `Canon.UnrolledWeightModule.doubletCount`

## Main results

* `Canon.UnrolledWeightModule.exists_framedWeight_parallelEnds`
* `Canon.UnrolledWeightModule.linkValue_eq_blockClosure`
-/

noncomputable section

namespace Canon.UnrolledWeightModule

open SlicedTangle BraidWord BraidGroup

variable {r : ℕ} [r.AtLeastTwo] {ι : Type} [DecidableEq ι] {N n : ℕ} (χ : Fin N → ι ⊕ Unit)
  (K : Fin N)

/-- The upward ends of the parallels of a component. -/
def parallelEnds (j : ℕ) (i : Fin N) : List (TangleEnd (ι ⊕ Unit)) :=
  (parallelBlock χ K j i).map (·, true)

/-- The number of parallels of a component of the two-dimensional colour; none for other
components. -/
def doubletCount (j : ℕ) (i : Fin N) : ℕ :=
  if χ i = Sum.inr () then parallelCount K j i else 0

/-- The weight of the crossing of two upward strands. -/
theorem framedWeight_crossing (θ : ι ⊕ Unit → ℂˣ) (x y : ι ⊕ Unit) (o : Bool) :
    framedWeight (Sum.inr ()) θ [⟨[], .crossing (x, true) (y, true) o, []⟩] =
      (if x = Sum.inr () ∧ y = Sum.inr () then -1 else 1) *
        (if x = y then θ x ^ (if o then (1 : ℤ) else -1) else 1) := by
  simp [framedWeight, turningParity, selfWeight, Slice.turningFactor, Slice.selfFactor,
    crossingIsPositive]

variable (hK : χ K = Sum.inr ())

include hK in
/-- The crossings of the parallels weigh a factor that does not see them times a power of the
linking sum of their numbers. -/
theorem exists_framedWeight_parallelEnds (θ : ι ⊕ Unit → ℂˣ) :
    ∀ (w : BraidWord (n + 1)) (f : Fin (n + 1) → Fin N),
    ∃ L : ℂˣ, ((∀ a, θ (Sum.inl a) = 1) → L = 1) ∧ ∀ j,
      framedWeight (Sum.inr ()) θ (blockSlices (parallelEnds χ K j) (f ∘ Fin.rev)
          (w.map (Prod.map Fin.rev _root_.id))) =
        L * (-θ (Sum.inr ())) ^
          crossingLabelSum (fun a b => (doubletCount χ K j a : ℤ) * doubletCount χ K j b) w f
  | [], f => ⟨1, fun _ => rfl, fun j => by
      simp [blockSlices, blockWordLetters, natSlices, crossingLabelSum, framedWeight,
        turningParity, selfWeight]⟩
  | (e, o) :: w, f => by
    obtain ⟨L, hL, ih⟩ := exists_framedWeight_parallelEnds θ w (labelBelow (e, o) f)
    refine ⟨(if χ (f (left e)) = χ (f (right e)) ∧ χ (f (left e)) ≠ Sum.inr () then
      θ (χ (f (left e))) ^ (if o then (1 : ℤ) else -1) else 1) * L, fun h => ?_, fun j => ?_⟩
    · rw [hL h, mul_one]
      rcases χ (f (left e)) with a | u
      · simp [h a]
      · simp
    have hc : coloursAbove (f ∘ Fin.rev) e.rev = labelBelow (e, o) f ∘ Fin.rev := funext fun q => by
      conv_lhs => rw [← Fin.rev_rev q]
      rw [coloursAbove_rev]
      simp [labelBelow, Function.comp]
    have h₁ : (f ∘ Fin.rev) (Fin.rev e).castSucc = f (right e) := congrArg f (Fin.ext (by
      have := e.isLt
      simp [right]
      omega))
    have h₂ : (f ∘ Fin.rev) (Fin.rev e).succ = f (left e) := congrArg f (Fin.ext (by
      have := e.isLt
      simp [left]
      omega))
    rw [List.map_cons, Prod.map_apply, framedWeight_blockSlices_cons, hc, ih j, h₁, h₂,
      crossingLabelSum, zpow_add]
    have hone : ∀ i a, χ i = Sum.inl a → parallelCount K j i = 1 := fun i a hi =>
      if_neg fun he => Sum.inl_ne_inr ((he ▸ hi).symm.trans hK)
    have key : (((parallelEnds χ K j (f (right e))).map fun x =>
        ((parallelEnds χ K j (f (left e))).map fun y => framedWeight (Sum.inr ()) θ
          [⟨[], .crossing x y o, []⟩]).prod).prod : ℂˣ) =
      (if χ (f (left e)) = χ (f (right e)) ∧ χ (f (left e)) ≠ Sum.inr () then
          θ (χ (f (left e))) ^ (if o then (1 : ℤ) else -1) else 1) *
        (-θ (Sum.inr ())) ^ ((if o then (1 : ℤ) else -1) •
          ((doubletCount χ K j (f (left e)) : ℤ) * doubletCount χ K j (f (right e)))) := by
      simp only [parallelEnds, parallelBlock, List.map_replicate, List.prod_replicate,
        framedWeight_crossing]
      rw [← pow_mul]
      rcases hl : χ (f (left e)) with a | u <;> rcases hr : χ (f (right e)) with b | u'
      · rw [hone _ a hl, hone _ b hr]
        by_cases hab : b = a
        · subst hab
          simp [doubletCount, hl, hr]
        · simp [doubletCount, hl, hr, hab, Ne.symm hab]
      · simp [doubletCount, hl, hr]
      · simp [doubletCount, hl, hr]
      · simp only [doubletCount, hl, hr, ne_eq, not_true_eq_false, and_false, and_self, if_true,
          if_false, one_mul, smul_eq_mul]
        have hu : (-1 : ℂˣ) * θ (Sum.inr ()) ^ (if o then (1 : ℤ) else -1) =
            (-θ (Sum.inr ())) ^ (if o then (1 : ℤ) else -1) := by
          cases o <;> simp
        rw [hu, ← zpow_natCast, ← zpow_mul]
        congr 1
    dsimp only [_root_.id]
    rw [key]
    ac_rfl

/-- The closure adds a sign for each strand of the two-dimensional colour. -/
theorem countP_blockLine_parallelEnds (j : ℕ) (f : Fin (n + 1) → Fin N) :
    (blockLine (parallelEnds χ K j) (upEnds (f ∘ Fin.rev))).countP
        (fun a => decide (a.1 = Sum.inr ())) = ∑ p, doubletCount χ K j (f p) := by
  rw [blockLine, List.countP_flatMap, upEnds_eq_ofFn, List.map_ofFn, List.sum_ofFn,
    ← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Function.comp_apply, Fin.revPerm_apply, Fin.rev_rev, parallelEnds, parallelBlock,
    doubletCount, List.map_replicate, List.countP_replicate, decide_eq_true_eq]

include hK in
/-- The sign and weights of the closure of the parallels. -/
theorem exists_framedWeight_blockClosure (θ : ι ⊕ Unit → ℂˣ) (w : BraidWord (n + 1))
    (f : Fin (n + 1) → Fin N) :
    ∃ L : ℂˣ, ((∀ a, θ (Sum.inl a) = 1) → L = 1) ∧ ∀ j,
      framedWeight (Sum.inr ()) θ (blockClosure (parallelEnds χ K j) (f ∘ Fin.rev)
          (w.map (Prod.map Fin.rev _root_.id))) =
        L * (-1) ^ (∑ p, doubletCount χ K j (f p)) * (-θ (Sum.inr ())) ^
          crossingLabelSum (fun a b => (doubletCount χ K j a : ℤ) * doubletCount χ K j b) w f := by
  obtain ⟨L, hL, h⟩ := exists_framedWeight_parallelEnds χ K hK θ w f
  refine ⟨L, hL, fun j => ?_⟩
  rw [framedWeight_blockClosure, countP_blockLine_parallelEnds, h]
  ac_rfl

include hK in
/-- The weights alone, when those of the other colours are trivial. -/
theorem selfWeight_blockClosure (θ : ι ⊕ Unit → ℂˣ) (hθ : ∀ a, θ (Sum.inl a) = 1)
    (w : BraidWord (n + 1)) (f : Fin (n + 1) → Fin N) (j : ℕ) :
    selfWeight θ (blockClosure (parallelEnds χ K j) (f ∘ Fin.rev)
        (w.map (Prod.map Fin.rev _root_.id))) =
      θ (Sum.inr ()) ^
        crossingLabelSum (fun a b => (doubletCount χ K j a : ℤ) * doubletCount χ K j b) w f := by
  obtain ⟨L, hL, h⟩ := exists_framedWeight_blockClosure χ K hK θ w f
  obtain ⟨L', hL', h'⟩ := exists_framedWeight_blockClosure χ K hK (1 : ι ⊕ Unit → ℂˣ) w f
  have e := h j
  have e' := h' j
  rw [hL hθ, one_mul] at e
  rw [hL' fun _ => rfl, one_mul] at e'
  have h1 : ∀ W : List (Slice (ι ⊕ Unit) (NoCoupon (ι ⊕ Unit))), selfWeight (1 : ι ⊕ Unit → ℂˣ) W =
      1 := fun W =>
    mul_eq_left.1 ((selfWeight_mul 1 1 W).symm.trans (by rw [one_mul]))
  rw [framedWeight] at e e'
  rw [h1, mul_one, Pi.one_apply] at e'
  rw [e', neg_eq_neg_one_mul (θ (Sum.inr ())), mul_zpow, mul_assoc] at e
  exact mul_left_cancel (mul_left_cancel e)

variable {F : SpatialFramedLink}

/-- The value of a link of parallels drawn by the block cable is that of the closure of the
blocks times the weights. -/
theorem linkValue_eq_blockClosure {α : ι → ℂ} {ω : ℂˣ} {w : BraidWord (n + 1)}
    {f : Fin (n + 1) → Fin F.numComponents} (χ : Fin F.numComponents → ι ⊕ Unit)
    (K : Fin F.numComponents) (hne : ∃ p, f p ≠ K) (j : ℕ) {G : SpatialFramedLink}
    (e : (Σ i, Fin (parallelCount K j i)) ≃ Fin G.numComponents)
    (hG : ∃ (M : Link) (hg : M.IsGeneric)
      (strand : Fin (w.blockCable (parallelCount K j ∘ f)).closureDiagram.numCrossings × Bool →
        Fin M.numComponents × ℝ) (e' : Fin M.numComponents ≃ Fin G.numComponents),
      (w.blockCable (parallelCount K j ∘ f)).closureDiagram.IsProjectionVia M strand ∧
        (w.blockCable (parallelCount K j ∘ f)).LabelsPositions M strand (e'.symm ∘ fun P =>
          e ⟨f (finSigmaFinEquiv.symm P).1, (finSigmaFinEquiv.symm P).2.rev⟩) ∧
        (M.blackboard hg.immersed).IsIsotopicVia G e') :
    linkValue r α ω G (fun a => χ (e.symm a).1) =
      wordValue r α (blockClosure (parallelEnds χ K j) (f ∘ Fin.rev)
          (w.map (Prod.map Fin.rev _root_.id))) *
        ((selfWeight (framingUnit r ω) (blockClosure (parallelEnds χ K j) (f ∘ Fin.rev)
          (w.map (Prod.map Fin.rev _root_.id))) : ℂˣ) : ℂ) := by
  set g : Fin G.numComponents → ι ⊕ Unit := fun a => χ (e.symm a).1 with hg
  obtain ⟨p₀, hp₀⟩ := hne
  have hpos : 0 < ∑ p, parallelCount K j (f p) :=
    lt_of_lt_of_le (by simp [parallelCount, hp₀])
      (Finset.single_le_sum (fun p _ => Nat.zero_le _) (Finset.mem_univ p₀))
  have hflat : List.ofFn ((g ∘ fun P => e ⟨f (finSigmaFinEquiv.symm P).1,
      (finSigmaFinEquiv.symm P).2.rev⟩) ∘ (Fin.rev : Fin (∑ p, parallelCount K j (f p)) → _)) =
      (List.ofFn (f ∘ Fin.rev)).flatMap (parallelBlock χ K j) := by
    refine Eq.trans ?_ ((ofFn_blockLabels_rev f (parallelCount K j) fun x => χ x.1).trans ?_)
    · exact congrArg List.ofFn (funext fun P => by simp [g])
    · exact congrArg (List.flatMap · _) (funext fun i => List.ofFn_const
          (parallelCount K j i) (χ i))
  suffices key : ∀ (m : ℕ) (v : BraidWord m) (lab : Fin m → Fin G.numComponents),
      (∃ (M : Link) (hg : M.IsGeneric)
        (strand : Fin v.closureDiagram.numCrossings × Bool → Fin M.numComponents × ℝ)
        (e' : Fin M.numComponents ≃ Fin G.numComponents),
        v.closureDiagram.IsProjectionVia M strand ∧ v.LabelsPositions M strand (e'.symm ∘ lab) ∧
          (M.blackboard hg.immersed).IsIsotopicVia G e') →
      List.ofFn ((g ∘ lab) ∘ Fin.rev) = (List.ofFn (f ∘ Fin.rev)).flatMap (parallelBlock χ K j) →
      CableFormula.natLetters v = blockLetters w (parallelCount K j ∘ f) →
      ∑ p, parallelCount K j (f p) = m → 0 < m →
      linkValue r α ω G g =
        wordValue r α (blockClosure (parallelEnds χ K j) (f ∘ Fin.rev)
            (w.map (Prod.map Fin.rev _root_.id))) *
          ((selfWeight (framingUnit r ω) (blockClosure (parallelEnds χ K j) (f ∘ Fin.rev)
            (w.map (Prod.map Fin.rev _root_.id))) : ℂˣ) : ℂ) from
    key _ _ _ hG hflat (natLetters_blockCable _ _) rfl hpos
  rintro (_ | m) v lab ⟨M, hM, strand, e', hs, hl, hiso⟩ hfl hnat hm hm0
  · exact absurd hm0 (Nat.lt_irrefl 0)
  have hc : topColours (lab ∘ Fin.rev) (v.map (Prod.map Fin.rev _root_.id) : BraidWord (m + 1)) =
      lab ∘ Fin.rev :=
    IsLabelledClosure.topColours_rev ⟨v, rfl, M, hM, strand, e', hs, hl, hiso⟩
  have hd := isNumberedDiagram_closeUp_of_drawn hM hs hl hiso hc
  rw [linkValue_eq g hd, ← selfWeight_isNumberedDiagram g hd]
  have hcg : topColours (g ∘ lab ∘ Fin.rev) (v.map (Prod.map Fin.rev _root_.id) : BraidWord
      (m + 1)) =
      g ∘ lab ∘ Fin.rev := by
    rw [BraidWord.topColours_comp, hc]
  have hslices : (closeUp (cutClosure (Coupon := NoCoupon (Fin G.numComponents)) (lab ∘ Fin.rev)
        (v.map (Prod.map Fin.rev _root_.id)) hc)).slices.map (Slice.redirect g fun _ => false) =
      blockClosure (parallelEnds χ K j) (f ∘ Fin.rev) (w.map (Prod.map Fin.rev _root_.id)) := by
    rw [funext (Slice.redirect_false g)]
    refine (congrArg SlicedTangle.slices (colourStrands_closeUp_cutClosure
      (Coupon := NoCoupon (ι ⊕ Unit)) (g := g) (lab ∘ Fin.rev) _ hc hcg)).trans ?_
    rw [slices_closeUp_eq_rightClosure, (wordSlices_eq_natSlices _ _).1, map_rev_natLetters, hnat,
      blockClosure, blockSlices]
    have hline : upEnds (g ∘ lab ∘ Fin.rev) =
        blockLine (parallelEnds χ K j) (upEnds (f ∘ Fin.rev)) := by
      rw [upEnds_eq_ofFn, ← Function.comp_def (fun x => (x, true)) (g ∘ lab ∘ Fin.rev),
        ← List.map_ofFn, ← Function.comp_assoc, hfl, List.map_flatMap, blockLine, upEnds_eq_ofFn,
        ← Function.comp_def (fun i => (i, true)) (f ∘ Fin.rev), ← List.map_ofFn, List.flatMap_map]
      simp [parallelEnds, List.flatMap_def, List.map_ofFn, Function.comp_def]
    have hletters : (blockLetters w (parallelCount K j ∘ f)).map
        (Prod.map (m + 1 - 2 - ·) _root_.id) =
        blockWordLetters (parallelEnds χ K j) (f ∘ Fin.rev)
            (w.map (Prod.map Fin.rev _root_.id)) := by
      rw [← hm]
      exact blockLetters_map_rev (parallelEnds χ K j) w (parallelCount K j ∘ f) _ fun p => by
        simp [parallelEnds, parallelBlock]
    rw [hline, hletters]
  rw [hslices]

end Canon.UnrolledWeightModule

end
