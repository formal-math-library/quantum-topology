import Canon.Other.Proofs.Lemmas.Knot.Tangle.ClosureRotation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Abelian.Link
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ClosedTraceAnalytic
import Canon.Other.Proofs.Lemmas.QuantumInvariant.TypicalLinkWitness
import Canon.Other.Proofs.Lemmas.QuantumInvariant.TypicalWordValue

/-!
# The value of a coloured link is analytic in the parameters of its typical colours

With one component coloured by a typical module a link has a plain diagram that is a closed word
with this colour on its first strand. So its normalised value is the modified dimension times a
weighted trace, over twist scalars, and all three are analytic in the parameters.

## Main results

* `Canon.UnrolledWeightModule.linkValue_eq_closedTrace`
* `Canon.UnrolledWeightModule.analyticAt_linkValue`
* `Canon.UnrolledWeightModule.exists_beside_linkValue_ne_zero`
-/

noncomputable section

open Filter
open scoped Topology

namespace Canon.UnrolledWeightModule

open SlicedTangle BraidWord RenormalizedInvariant CodeValue UnrolledQuantumGroup

variable {r : ℕ} [r.AtLeastTwo] {ι : Type} [DecidableEq ι] {ω : ℂˣ}

/-- The value of a link on a plain diagram of it that is a closed word with a typical first
colour. -/
theorem linkValue_eq_closedTrace {F : SpatialFramedLink} (f : Fin F.numComponents → ι ⊕ Unit)
    {d : SlicedTangle (Fin F.numComponents) (NoCoupon _) [] []} (hd : d.IsNumberedDiagram) {N : ℕ}
    {v : BraidWord (N + 1)} {c : Fin (N + 1) → Fin F.numComponents} {hc : topColours c v = c}
    (hplain : PlainIsotopic [] [] d.slices
      (closeUp (cutClosure (Coupon := NoCoupon (Fin F.numComponents)) c v hc)).slices)
    (hfc : topColours (f ∘ c) v = f ∘ c) {i : ι} (hi : f (c 0) = Sum.inl i) {α : ι → ℂ}
    (hα : α i ∈ typicalParameters r) :
    linkValue r α ω F f = modifiedDim r (α i) / r * closedTrace (abelianColour r α) v (f ∘ c) hfc *
      (((selfWeight (abelianTwist r α)
          (closeUp (cutClosure (Coupon := NoCoupon (ι ⊕ Unit)) (f ∘ c) v hfc)).slices)⁻¹ *
        turningParity (Sum.inr ())
          (closeUp (cutClosure (Coupon := NoCoupon (ι ⊕ Unit)) (f ∘ c) v hfc)).slices : ℂˣ) : ℂ) *
      (((-(ω * halfQ r) ^ 3) ^ linkingExponent F f : ℂˣ) : ℂ) := by
  have hV : topColours (abelianColour r α ∘ f ∘ c) v = abelianColour r α ∘ f ∘ c := by
    rw [topColours_comp, hfc]
  have hx := isLevelValue_closeUp_closedTrace (abelianColour r α) (f ∘ c) hα
    (show abelianColour r α (f (c 0)) = _ by rw [hi]; rfl) hfc hV
  rw [← colourStrands_closeUp_cutClosure (g := abelianColour r α) (f ∘ c) v hfc hV] at hx
  rw [linkValue_eq f hd, wordValue_congr (hplain.recolour f)]
  have e : (closeUp (cutClosure (Coupon := NoCoupon (Fin F.numComponents)) c v hc)).slices.map
      (Slice.redirect f fun _ => false) =
        (closeUp (cutClosure (Coupon := NoCoupon (ι ⊕ Unit)) (f ∘ c) v hfc)).slices :=
    congrArg SlicedTangle.slices ((colourStrands_eq_redirect (g := f)
      (closeUp (cutClosure (Coupon := NoCoupon (Fin F.numComponents)) c v hc))).symm.trans
        (colourStrands_closeUp_cutClosure (g := f) c v hc hfc))
  rw [e, wordValue_eq (closeUp (cutClosure (Coupon := NoCoupon (ι ⊕ Unit))
      (f ∘ c) v hfc)).isPath hx]

omit [r.AtLeastTwo] in
/-- The twist weights of a word are analytic in the parameters. -/
theorem analyticAt_selfWeight_abelianTwist {α : ℂ → ι → ℂ} {z : ℂ}
    (ha : ∀ i, AnalyticAt ℂ (fun s => α s i) z) : ∀ w : CodeValue.Word (ι ⊕ Unit),
    AnalyticAt ℂ (fun s => ((selfWeight (abelianTwist r (α s)) w : ℂˣ) : ℂ)) z
  | [] => by simpa [selfWeight] using analyticAt_const
  | x :: w => by
    have h₀ : ∀ k, AnalyticAt ℂ (fun s => ((abelianTwist r (α s) k : ℂˣ) : ℂ)) z
      | .inl i => analyticAt_qPow r
          ((((ha i).pow 2).sub analyticAt_const).div analyticAt_const (by norm_num))
      | .inr _ => analyticAt_const
    have h₁ : AnalyticAt ℂ (fun s => ((x.selfFactor (abelianTwist r (α s)) : ℂˣ) : ℂ)) z := by
      obtain ⟨l, g, m⟩ := x
      cases g with
      | crossing a b o =>
        simp only [Slice.selfFactor]
        split_ifs
        · simpa using h₀ a.1
        · simp only [zpow_neg, zpow_one, Units.val_inv_eq_inv_val]
          exact (h₀ a.1).inv (Units.ne_zero _)
        · simpa using analyticAt_const
      | _ => simpa [Slice.selfFactor] using analyticAt_const
    simp only [selfWeight, List.map_cons, List.prod_cons, Units.val_mul]
    exact h₁.mul (analyticAt_selfWeight_abelianTwist ha w)

/-- **The value of a link is analytic in the parameters**, at parameters that are not integers,
if one component has a typical colour. -/
theorem analyticAt_linkValue {α : ℂ → ι → ℂ} {z : ℂ} (ha : ∀ i, AnalyticAt ℂ (fun s => α s i) z)
    (hz : ∀ i, ∀ n : ℤ, α z i ≠ n) (F : SpatialFramedLink) {f : Fin F.numComponents → ι ⊕ Unit}
    {j : Fin F.numComponents} {i : ι} (hj : f j = Sum.inl i) :
    AnalyticAt ℂ (fun s => linkValue r (α s) ω F f) z := by
  obtain ⟨n, β, g, hg⟩ := BraidGroup.exists_isLabelledClosure F
  obtain ⟨p, hp⟩ := hg.surjective j
  rcases n with _ | n
  · exact p.elim0
  obtain ⟨w, -, hc₀, hd⟩ := hg.exists_isNumberedDiagram
  obtain ⟨c, v, hc, h0, hplain⟩ :=
    exists_plainIsotopic_firstLabel (p.rev : ℕ) p.rev.isLt _ _ hc₀
  have hfc : topColours (f ∘ c) v = f ∘ c := by rw [topColours_comp, hc]
  have hi : f (c 0) = Sum.inl i := by
    rw [h0]
    show f (g p.rev.rev) = _
    rw [Fin.rev_rev, hp, hj]
  have hev : ∀ᶠ s in 𝓝 z, α s i ∈ typicalParameters r := by
    have hopen : IsOpen (Set.range ((↑) : ℤ → ℂ))ᶜ :=
      Complex.isClosedEmbedding_intCast.isClosed_range.isOpen_compl
    filter_upwards [(ha i).continuousAt.preimage_mem_nhds
      (hopen.mem_nhds fun ⟨n, hn⟩ => hz i n hn.symm)] with s hs
    exact Or.inl fun n hn => hs ⟨n, hn.symm⟩
  have hval : (fun s => linkValue r (α s) ω F f) =ᶠ[𝓝 z] _ :=
    hev.mono fun s hs => linkValue_eq_closedTrace f hd hplain hfc hi hs
  refine AnalyticAt.congr ?_ hval.symm
  simp only [Units.val_mul, Units.val_inv_eq_inv_val]
  exact ((((analyticAt_modifiedDim (ha i) (hz i)).div analyticAt_const
    (Nat.cast_ne_zero.2 (NeZero.ne r))).mul
      (analyticAt_closedTrace_highestWeight (a := fun i s => α s i) ha v (f ∘ c) hfc)).mul
        (((analyticAt_selfWeight_abelianTwist ha _).inv (Units.ne_zero _)).mul
          analyticAt_const)).mul analyticAt_const

omit [DecidableEq ι] in
/-- **Two-dimensional strands that see a link along a line.** Beside any link some components
of the two-dimensional colour give a value that is not zero near the end `α` of the line of
parameters towards `i`, the end itself excepted. -/
theorem exists_beside_linkValue_ne_zero (P : Link) (hP : 0 < P.numComponents)
    (α : Fin P.numComponents → ℂ) (hα : ∀ i, ∀ n : ℤ, α i ≠ n) (η : ℂˣ) :
    ∃ (F : SpatialFramedLink) (χ : Fin F.numComponents → Fin P.numComponents ⊕ Unit)
      (e : Fin P.numComponents → Fin F.numComponents),
      (∀ j i, χ j = Sum.inl i ↔ j = e i) ∧
      (∃ (ψ : AmbientIsotopy) (h : Fin P.numComponents → CircleReparam),
        ∀ i t, ψ.toFun 1 (F.curve (e i) t) = P.curve i ((h i).toFun t)) ∧
      ∀ᶠ s in 𝓝[≠] (0 : ℂ),
        linkValue r (fun i => α i + s * (Complex.I - α i)) η F χ ≠ 0 := by
  obtain ⟨F, χ, e, N, v, c, hc, hχ, hnum, hinl, ⟨i, hi⟩, hiso, hne⟩ :=
    exists_beside_closedTrace_ne_zero (r := r) P hP
  refine ⟨F, χ, e, hinl, hiso, ?_⟩
  have htyp : ∀ᶠ s in 𝓝 (0 : ℂ),
      α i + s * (Complex.I - α i) ∈ typicalParameters r := by
    have hopen : IsOpen (Set.range ((↑) : ℤ → ℂ))ᶜ :=
      Complex.isClosedEmbedding_intCast.isClosed_range.isOpen_compl
    have hcont : ContinuousAt (fun s : ℂ => α i + s * (Complex.I - α i)) 0 := by fun_prop
    filter_upwards [hcont.preimage_mem_nhds (hopen.mem_nhds fun ⟨n, hn⟩ =>
      hα i n (by simpa using hn.symm))] with s hs
    exact Or.inl fun n hn => hs ⟨n, hn.symm⟩
  filter_upwards [eventually_closedTrace_line_ne_zero hne α,
    eventually_nhdsWithin_of_eventually_nhds htyp] with s hs ht
  rw [linkValue_eq_closedTrace χ hnum (PlainIsotopic.refl (closeUp (cutClosure c v hc)).isPath)
    hχ hi ht]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (div_ne_zero (modifiedDim_ne_zero ht)
    (Nat.cast_ne_zero.2 (NeZero.ne r))) hs) (Units.ne_zero _)) (Units.ne_zero _)

end Canon.UnrolledWeightModule

end
