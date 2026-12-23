import Canon.Other.Proofs.Lemmas.Braid.BlockCable.Deletion
import Canon.Other.Proofs.Lemmas.Braid.BraidedLink.Alexander
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Abelian.Code
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ClosedTraceAnalytic
import Canon.Other.Proofs.Lemmas.QuantumInvariant.TypicalWordValue

/-!
# Two-dimensional strands that see a link

Every link has, beside it, strands of the two-dimensional colour such that the renormalised value
of the two together, the link in one typical colour with parameter `i`, is not zero. For any other
parameters of the components the value is the same trace with other colours, so it is given by
one analytic function of them.

## Main results

* `Canon.UnrolledWeightModule.exists_beside_closedTrace_ne_zero`
* `Canon.UnrolledWeightModule.isLevelValue_colourStrands_closedTrace`
* `Canon.UnrolledWeightModule.eventually_closedTrace_line_ne_zero`
-/

noncomputable section

open CategoryTheory MonoidalCategory Set
open scoped Topology

namespace Canon

namespace UnrolledWeightModule

open SlicedTangle BraidWord RenormalizedInvariant CableFormula

variable {r : ℕ} [r.AtLeastTwo]

private theorem topColours_const {κ : Type*} {n : ℕ} (w : BraidWord (n + 1)) (a : κ) :
    topColours (fun _ => a) w = fun _ => a :=
  topColours_comp (g := fun _ : Unit => a) w fun _ => ()

private theorem sum_padTail_zero {n : ℕ} : ∀ (k : ℕ) (s : Fin n → ℕ),
    ∑ p, padTail 0 k s p = ∑ p, s p
  | 0, _ => rfl
  | k + 1, s => by
    show ∑ p : Fin (n + k + 1), Fin.cons 0 (padTail 0 k s) p = _
    rw [Fin.sum_univ_succ, Fin.cons_zero, zero_add]
    exact (Finset.sum_congr rfl fun i _ => Fin.cons_succ _ _ i).trans (sum_padTail_zero k s)

/-- The blocks of one strand in place of every position keep the letters. -/
theorem _root_.Canon.BraidWord.blockLetters_one {n : ℕ} : ∀ w : BraidWord n,
    blockLetters w (fun _ => 1) = natLetters w
  | [] => rfl
  | a :: w => by
    rw [blockLetters_cons]
    show _ ++ blockLetters w (fun _ => 1) = [Prod.map Fin.val _root_.id a] ++ natLetters w
    refine congrArg₂ (· ++ ·) ?_ (blockLetters_one w)
    have h : blockStart (fun _ : Fin n => 1) (BraidGroup.left a.1) = a.1.1 := by
      simp [blockStart, BraidGroup.left]
    simp [blockGrid, gridLetters, rowLetters, List.range_succ, h, Prod.map]

/-- The value of a numbered closed word whose first strand is typical, as a weighted trace. -/
theorem isLevelValue_colourStrands_closedTrace {ι κ : Type} (α : ι → ℂ) (χ : κ → ι ⊕ Unit)
    {N : ℕ} {v : BraidWord (N + 1)} {c : Fin (N + 1) → κ} (hc : topColours c v = c)
    (hχ : topColours (χ ∘ c) v = χ ∘ c) {i : ι} (hi : χ (c 0) = Sum.inl i)
    (hα : α i ∈ typicalParameters r) :
    IsLevelValue (typicalTrace r)
      ((closeUp (cutClosure (Coupon := NoCoupon κ) c v hc)).colourStrands (abelianColour r α ∘ χ))
      (modifiedDim r (α i) / r * closedTrace (abelianColour r α) v (χ ∘ c) hχ) := by
  have hV : topColours (abelianColour r α ∘ χ ∘ c) v = abelianColour r α ∘ χ ∘ c := by
    rw [topColours_comp, hχ]
  have h0 : abelianColour r α ((χ ∘ c) 0) = highestWeightModule r (α i) := by
    show abelianColour r α (χ (c 0)) = _
    rw [hi]
    rfl
  rw [colourStrands_closeUp_cutClosure (g := abelianColour r α ∘ χ) c v hc hV]
  exact isLevelValue_closeUp_closedTrace (abelianColour r α) (χ ∘ c) hα h0 hχ hV

/-- A trace that is not zero at some parameters is not zero at all parameters near given ones
on the line towards them, the given ones themselves excepted. -/
theorem eventually_closedTrace_line_ne_zero {ι : Type} {N : ℕ} {v : BraidWord (N + 1)}
    {c : Fin (N + 1) → ι ⊕ Unit} {hc : topColours c v = c} {β : ι → ℂ}
    (h : closedTrace (abelianColour r β) v c hc ≠ 0) (α : ι → ℂ) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      closedTrace (abelianColour r fun i => α i + s * (β i - α i)) v c hc ≠ 0 := by
  have ha : AnalyticOnNhd ℂ
      (fun s => closedTrace (abelianColour r fun i => α i + s * (β i - α i)) v c hc) Set.univ :=
    fun z _ => analyticAt_closedTrace_highestWeight (a := fun i s => α i + s * (β i - α i))
      (fun i => analyticAt_const.add (analyticAt_id.mul analyticAt_const)) v c hc
  refine ((ha 0 trivial).eventually_eq_zero_or_eventually_ne_zero).resolve_left fun h0 => h ?_
  have := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ trivial h0
    (Set.mem_univ (1 : ℂ))
  simpa using this

/-- **Strands beside a link with a value that is not zero.** A framed link consists of
components carried onto `P` by an ambient isotopy and of further ones, and a numbered diagram of
it, a closed word whose first strand is one of the former, has a trace that is not zero when the
former are coloured by the typical module of parameter `i` and the others by the two-dimensional
one. -/
theorem exists_beside_closedTrace_ne_zero (P : Link) (hP : 0 < P.numComponents) :
    ∃ (F : SpatialFramedLink) (χ : Fin F.numComponents → Fin P.numComponents ⊕ Unit)
      (ι : Fin P.numComponents → Fin F.numComponents) (N : ℕ) (v : BraidWord (N + 1))
      (c : Fin (N + 1) → Fin F.numComponents) (hc : topColours c v = c)
      (hχ : topColours (χ ∘ c) v = χ ∘ c),
      (closeUp (cutClosure (Coupon := NoCoupon (Fin F.numComponents)) c v hc)).IsNumberedDiagram ∧
      (∀ j i, χ j = Sum.inl i ↔ j = ι i) ∧ (∃ i, χ (c 0) = Sum.inl i) ∧
      (∃ (ψ : AmbientIsotopy) (h : Fin P.numComponents → CircleReparam),
        ∀ i t, ψ.toFun 1 (F.curve (ι i) t) = P.curve i ((h i).toFun t)) ∧
      closedTrace (abelianColour r fun _ => Complex.I) v (χ ∘ c) hχ ≠ 0 := by
  classical
  obtain ⟨n, β, w₀, -, hw₀⟩ := P.exists_closure
  rcases n with _ | n
  · obtain ⟨L, hL, hproj⟩ := hw₀
    obtain ⟨e, -⟩ := hL
    obtain ⟨hg, strand, hs⟩ := hproj
    obtain ⟨f, hf⟩ := w₀.exists_labelsPositions hs
    exact (hf.surjective hs (e ⟨0, hP⟩)).choose.elim0
  let w : BraidWord (n + 1) := w₀.map (Prod.map Fin.rev _root_.id)
  let V : Bool → UnrolledWeightModule r :=
    fun b => bif b then doublet r else highestWeightModule r Complex.I
  have hsum : ∀ i : Fin (n + 1), ∀ z : ℤ, ∑ _j ∈ Finset.Ici i, Complex.I ≠ (z : ℂ) :=
      fun i z h => by
    simp only [Finset.sum_const, Fin.card_Ici, nsmul_eq_mul] at h
    have h' := congrArg Complex.im h
    simp at h'
    have hi : ((i : ℕ) : ℝ) = (n + 1 : ℕ) := by push_cast; linarith
    have := Nat.cast_injective hi
    omega
  obtain ⟨k, v, hv, y, hy, hval, htop, hblock⟩ := exists_closeUp_value_ne_zero V (x := true) rfl
    (fun _ : Fin (n + 1) => false) (fun _ => Complex.I) rfl hsum I_mem_typicalParameters
    (topColours_const w false)
  set d : Fin (n + k + 1) → Bool :=
    Fin.cons false (padTail true k (Fin.tail fun _ : Fin (n + 1) => false)) with hd_def
  have hd : topColours d v = d := htop true _ (topColours_const w false)
  have hsizes : (fun p => bif d p then 0 else 1) =
      (Fin.cons 1 (padTail 0 k (Fin.tail fun _ : Fin (n + 1) => 1)) : Fin (n + k + 1) → ℕ) := by
    show (fun b : Bool => bif b then 0 else 1) ∘ d = _
    rw [hd_def, Fin.comp_cons, comp_padTail]
    rfl
  obtain ⟨F, c, ι, hc, hnum, hιinj, hιd, hiso⟩ := exists_numberedDiagram_of_deletion hw₀ hd
    (by
      show ∑ p, (fun p => bif d p then 0 else 1) p = _
      rw [hsizes, Fin.sum_univ_succ, Fin.cons_zero,
        Finset.sum_congr rfl fun i _ => Fin.cons_succ _ _ i, sum_padTail_zero]
      simp [Fin.tail, add_comm])
    ((congrArg (blockLetters v) hsizes).trans ((hblock _ (topColours_const w 1)).trans
      (blockLetters_one w)))
  let χ : Fin F.numComponents → Fin P.numComponents ⊕ Unit := fun j =>
    if h : ∃ i, ι i = j then Sum.inl h.choose else Sum.inr ()
  have hχι : ∀ j i, χ j = Sum.inl i ↔ j = ι i := fun j i => by
    by_cases h : ∃ i, ι i = j
    · rw [show χ j = Sum.inl h.choose from dif_pos h, Sum.inl.injEq]
      exact ⟨fun e => e ▸ h.choose_spec.symm, fun e => hιinj (h.choose_spec.trans e)⟩
    · rw [show χ j = Sum.inr () from dif_neg h]
      exact iff_of_false (by simp) fun e => h ⟨i, e.symm⟩
  have hχc : topColours (χ ∘ c) v = χ ∘ c := by rw [topColours_comp, hc]
  let U := abelianColour r fun _ : Fin P.numComponents => Complex.I
  have hcol : V ∘ d = U ∘ χ ∘ c := funext fun p => by
    cases hp : d p with
    | false =>
      obtain ⟨i, hi⟩ := (hιd p).1 hp
      simp [U, V, hp, Function.comp, (hχι (c p) i).2 hi.symm, abelianColour]
    | true =>
      have : χ (c p) = Sum.inr () := dif_neg fun ⟨i, hi⟩ => by
        simp [(hιd p).2 ⟨i, hi⟩] at hp
      simp [U, V, hp, Function.comp, this, abelianColour]
  obtain ⟨i₀, hi₀⟩ := (hιd 0).1 (by simp [hd_def])
  refine ⟨F, χ, ι, n + k, v, c, hc, hχc, hnum, hχι, ⟨i₀, (hχι _ _).2 hi₀.symm⟩, hiso,
    fun htrace => hy ?_⟩
  have gen : ∀ (e : Fin (n + k + 1) → UnrolledWeightModule r) (he : U ∘ χ ∘ c = e)
      (h' : topColours e v = e), IsLevelValue (typicalTrace r)
        (cutClosure (Coupon := CouponColour (UnrolledWeightModule r)) e v h').closeUp
        (modifiedDim r Complex.I / r * closedTrace U v (χ ∘ c) hχc) := by
    rintro _ rfl h'
    exact isLevelValue_closeUp_closedTrace U (χ ∘ c) I_mem_typicalParameters
      (show U (χ (c 0)) = _ by rw [(hχι _ _).2 hi₀.symm]; rfl) hχc h'
  rw [isLevelValue_unique isModifiedTrace_typicalTrace hval (gen _ hcol.symm hv)]
  show modifiedDim r Complex.I / r * closedTrace U v (χ ∘ c) hχc = 0
  rw [htrace, mul_zero]

end UnrolledWeightModule

end Canon

end
