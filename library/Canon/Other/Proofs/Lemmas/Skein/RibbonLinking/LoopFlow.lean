import Canon.Other.Proofs.Knot.Framed.FramingNumber
import Canon.Other.Proofs.Knot.Framed.Sphere
import Canon.Other.Proofs.Lemmas.Knot.Chain.SmallPush
import Canon.Other.Proofs.Lemmas.Knot.FramingNumber
import Canon.Other.Proofs.Lemmas.Skein.RibbonExamples
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Union
import Canon.Other.Proofs.Lemmas.Skein.RibbonLinking.FlowSet
import Canon.Other.Proofs.Lemmas.Skein.RibbonLinking.SelfLinking

/-!
# The flow of a graph with loops beside it

The flow of a graph with framed loops added is that of the graph plus the loops. With degree one
on one loop and zero elsewhere the self-linking is the framing number of the loop, and with a
balanced degree on the graph added it grows by the self-linking of the latter and twice the
pairing of the loop with the flow.

## Main statements

* `Canon.Skein.RibbonLinking.selfLinking_eq_framingNumber`
* `Canon.Skein.RibbonLinking.selfLinking_withLoop`
* `Canon.Skein.RibbonLinking.selfLinking_withLoop_add`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein.RibbonLinking

open ChainLinking RibbonTangle GaussIntegral

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- The flow is additive in the degrees. -/
lemma flowChain_add {T : Tangle κ Coupon} (δ w : κ → ℤ) :
    (ownPlacement T).flowChain (δ + w) =
      (ownPlacement T).flowChain δ + (ownPlacement T).flowChain w := by
  simp only [Placement.flowChain, family, ← Finset.sum_add_distrib, ← Finsupp.single_add]
  refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
  rcases i with e | ⟨c, p⟩
  · rfl
  · simp only [flowWeight, Sum.elim_inr, outWeight, Pi.add_apply]
    cases (T.label c).arrives p <;> simp [add_comm]

/-- Sums of balanced degrees are balanced. -/
lemma IsBalanced.add {T : Tangle κ Coupon} {δ w : κ → ℤ} (hδ : IsBalanced T δ)
    (hw : IsBalanced T w) : IsBalanced T (δ + w) := fun c => by
  have h : ∀ p, outWeight (δ + w) (T.label c) p =
      outWeight δ (T.label c) p + outWeight w (T.label c) p := fun p => by
    simp only [outWeight, Pi.add_apply]
    cases (T.label c).arrives p <;> simp [add_comm]
  simp only [h, Finset.sum_add_distrib, hδ c, hw c, add_zero]

/-- Degrees that vanish on the strands of a graph give no flow and are balanced. -/
lemma flowChain_eq_zero {T : Tangle κ Coupon} {δ : κ → ℤ}
    (h : ∀ e, δ (T.strandColour e) = 0) :
    (ownPlacement T).flowChain δ = 0 ∧ IsBalanced T δ := by
  have hout : ∀ c p, outWeight δ (T.label c) p = 0 := fun c p => by
    obtain ⟨x, hx⟩ := T.endpoint.surjective (Sum.inl ⟨c, p⟩)
    have : δ ((T.label c).portEnd p).1 = 0 :=
      (T.attached x.1 x.2 c p hx).1 ▸ h (.inr x.1)
    simp [outWeight, this]
  refine ⟨Finset.sum_eq_zero ?_, fun c => Finset.sum_eq_zero fun p _ => hout c p⟩
  rintro (e | ⟨c, p⟩) -
  · simp [flowWeight, h e]
  · simp [flowWeight, hout c p]

variable (U : SpatialFramedLink) (u : κ) (R : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) V)
  (h : Disjoint (U.toFramedLink.toRibbonGraph (Coupon := Coupon) fun _ => u).1.image R.1.image)

/-- The graph with the loops of a framed link added, all of one colour. -/
abbrev withLoop : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) V :=
  ⟨(U.toFramedLink.toRibbonGraph fun _ => u).1.union R.1 h, by
    change (U.toFramedLink.toRibbonGraph (Coupon := Coupon) fun _ => u).1.numEnds +
      R.1.numEnds = 0
    rw [(U.toFramedLink.toRibbonGraph (Coupon := Coupon) fun _ => u).2, R.2]⟩

/-- The flow of a graph with loops added. -/
theorem flowChain_withLoop (deg : κ → ℤ) :
    (ownPlacement (withLoop U u R h).1).flowChain deg =
      ∑ i, Finsupp.single (fun s => U.curve i (flat s)) (deg u) +
        (ownPlacement R.1).flowChain deg := by
  let W := (withLoop U u R h).1
  have hL : ∀ i, (Finsupp.single (fun s => (ownPlacement W).curve (.inl (.inl i)) (flat s))
      (flowWeight W deg (.inl (.inl i))) : Chain) =
      Fin.append (fun j => Finsupp.single (fun s => U.curve j (flat s)) (deg u))
        (fun j => Finsupp.single (fun s => (ownPlacement R.1).curve (.inl (.inl j)) (flat s))
          (flowWeight R.1 deg (.inl (.inl j)))) i := by
    refine Fin.addCases (m := U.numComponents) (fun j => ?_) fun j => ?_
    · rw [Fin.append_left]
      refine congrArg₂ Finsupp.single (funext fun s => ?_) ?_
      · show ((Fin.append U.toFramedLink.band R.1.loop (Fin.castAdd _ j)) (flat s)).proj = _
        erw [Fin.append_left]
        rfl
      · show deg (Fin.append (fun _ => u) R.1.loopColour (Fin.castAdd _ j)) = _
        rw [Fin.append_left]
    · rw [Fin.append_right]
      refine congrArg₂ Finsupp.single (funext fun s => ?_) ?_
      · show ((Fin.append U.toFramedLink.band R.1.loop (Fin.natAdd _ j)) (flat s)).proj = _
        rw [Fin.append_right]
        rfl
      · show deg (Fin.append (fun _ => u) R.1.loopColour (Fin.natAdd _ j)) = _
        rw [Fin.append_right]
        rfl
  have hE : ∀ j : Fin R.1.numEdges,
      (Finsupp.single (fun s => (ownPlacement W).curve (.inl (.inr (Fin.natAdd 0 j))) (flat s))
        (flowWeight W deg (.inl (.inr (Fin.natAdd 0 j)))) : Chain) =
        Finsupp.single (fun s => (ownPlacement R.1).curve (.inl (.inr j)) (flat s))
          (flowWeight R.1 deg (.inl (.inr j))) := fun j => by
    refine congrArg₂ Finsupp.single (funext fun s => ?_) ?_
    · show (Sum.elim (fun i => i.elim0) R.1.edge
        (finSumFinEquiv.symm (Fin.natAdd 0 j)) (flat s)).proj = _
      rw [finSumFinEquiv_symm_apply_natAdd]
      rfl
    · show deg (Sum.elim (fun i => i.elim0) R.1.edgeColour
        (finSumFinEquiv.symm (Fin.natAdd 0 j))) = _
      rw [finSumFinEquiv_symm_apply_natAdd]
      rfl
  let G : CouponLabel κ Coupon → (ℝ × ℝ → V) → Chain := fun l q =>
    ∑ p, Finsupp.single (fun s => q (spoke (l.portPoint p) (flat s))) (outWeight deg l p)
  have hC : ∀ c : Fin R.1.numCoupons,
      G (W.label (Fin.natAdd 0 c)) (W.coupon (Fin.natAdd 0 c)) =
        G (R.1.label c) (R.1.coupon c) := fun c => by
    show G (Sum.elim (fun i => i.elim0) R.1.label (finSumFinEquiv.symm (Fin.natAdd 0 c)))
      (Sum.elim (fun i => i.elim0) R.1.coupon (finSumFinEquiv.symm (Fin.natAdd 0 c))) = _
    rw [finSumFinEquiv_symm_apply_natAdd]
    rfl
  simp only [Placement.flowChain, family, Fintype.sum_sum_type]
  rw [Fintype.sum_sigma, Fintype.sum_sigma]
  show (∑ i : Fin (U.numComponents + R.1.numLoops), _) + (∑ i : Fin (0 + R.1.numEdges), _) +
    (∑ c : Fin (0 + R.1.numCoupons), G (W.label c) (W.coupon c)) = _
  refine Eq.trans (congrArg₂ (· + ·) (congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => hL i) rfl)
    rfl) ?_
  rw [Fin.sum_univ_add, Fin.sum_univ_add, Fin.sum_univ_add]
  refine Eq.trans (congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) rfl
    (Finset.sum_congr rfl fun j _ => hE j))) (congrArg₂ (· + ·) rfl
    (Finset.sum_congr rfl fun c _ => hC c))) ?_
  simp only [Fin.append_left, Fin.append_right, Finset.univ_eq_empty, Finset.sum_empty, zero_add]
  simp only [G, add_assoc]
  rfl

/-- A degree balanced on the graph is balanced with loops added. -/
theorem isBalanced_withLoop (deg : κ → ℤ) (hR : IsBalanced R.1 deg) :
    IsBalanced (withLoop U u R h).1 deg := fun c => by
  revert c
  refine Fin.addCases (m := 0) (fun i => i.elim0) fun c => ?_
  show (fun l => ∑ p, outWeight deg l p) (Sum.elim (fun i => i.elim0) R.1.label
    (finSumFinEquiv.symm (Fin.natAdd 0 c))) = 0
  rw [finSumFinEquiv_symm_apply_natAdd]
  exact hR c

variable {U u R h} {δ : κ → ℤ} (i₀ : Fin U.numComponents) (hU : U.numComponents = 1)
  (hu : δ u = 1) (hR : ∀ e, δ (R.1.strandColour e) = 0)

include hU hu hR in
lemma flowChain_one : (ownPlacement (withLoop U u R h).1).flowChain δ =
    Finsupp.single (fun s => U.curve i₀ (flat s)) 1 := by
  rw [flowChain_withLoop, (flowChain_eq_zero (T := R.1) hR).1, add_zero]
  exact (Finset.sum_eq_single i₀
    (fun j _ hj => absurd (Fin.ext (by omega : (j : ℕ) = i₀)) hj)
    fun hn => absurd (Finset.mem_univ _) hn).trans (by rw [hu])

/-- A vector in the span of the first two of a positive triple does not complete it. -/
lemma triple_ne_zero_combination {a b n : V} (h : 0 < triple a b n) {x y z : ℝ}
    (e : x • a + y • b + z • n = 0) : z = 0 := by
  have h1 : triple a b (x • a + y • b + z • n) = z * triple a b n := by
    simp [triple_def]; ring
  rw [e] at h1
  have h0 : triple a b (0 : V) = 0 := by simp [triple_def]
  exact (mul_eq_zero.1 (h1.symm.trans h0)).resolve_right h.ne'

/-- **The self-linking with degree one on a loop alone is its framing number.** Here the loop `j`
of a closed graph is the component `i` of a framed link. -/
theorem selfLinking_eq_framingNumber (T : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) V)
    (j : Fin T.1.numLoops) (U : SpatialFramedLink) (i₀ : Fin U.numComponents)
    (hband : ∀ t, T.1.loop j t = ⟨U.curve i₀ t, U.framing i₀ t⟩)
    (hj : δ (T.1.loopColour j) = 1) (hR : ∀ e, e ≠ .inl j → δ (T.1.strandColour e) = 0) :
    selfLinking δ T.1 = U.framingNumber i₀ := by
  obtain ⟨N, hN, hpos⟩ := (constFamily (T := T.1)).exists_positiveField T.2
  set M : V → V := N 0
  have hMs : ContDiff ℝ ∞ M := hN.comp (contDiff_const.prodMk contDiff_id)
  have hP := hpos 0 (left_mem_Icc.2 zero_le_one)
  let γ := U.curve i₀
  let v := U.framing i₀
  have hper : Periodic γ 1 := U.periodic i₀
  have hd : Differentiable ℝ γ := (U.smooth i₀).differentiable (by simp)
  have htr : ∀ t ∈ Icc (0 : ℝ) 1, 0 < triple (deriv γ t) (v t) (M (γ t)) := fun t ht => by
    have hc := hP.core (.inl j) t ht
    have hcore : (ownPlacement T.1).core (.inl j) = γ :=
      funext fun s => congrArg Bundle.TotalSpace.proj (hband s)
    have hframe : (ownPlacement T.1).frame (.inl j) t = v t := by
      show (T.1.loop j t).2 = _
      rw [hband]
    change 0 < triple (derivWithin ((ownPlacement T.1).core (.inl j)) (Icc 0 1) t)
      ((ownPlacement T.1).frame (.inl j) t) (M ((ownPlacement T.1).core (.inl j) t)) at hc
    rwa [hcore, hframe, ((hd t).hasDerivAt.hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Icc zero_lt_one t ht)] at hc
  let σ := Real.smoothTransition
  have hfr : ∀ s, IsFraming γ fun t => (1 - σ s) • v t + σ s • M (γ t) := fun s => by
    refine ⟨((U.isFraming i₀).smooth.const_smul _).add ((hMs.comp (U.smooth i₀)).const_smul _),
      fun t => by simp only [(U.isFraming i₀).periodic t, hper t, v], fun t c e => ?_⟩
    rw [← Int.fract_add_floor t] at e
    have hdp : Periodic (deriv γ) 1 := fun x => by
      rw [← deriv_comp_add_const, show (fun y => γ (y + 1)) = γ from funext hper]
    have p1 : ∀ {f : ℝ → V}, Periodic f 1 → ∀ (n : ℤ) x, f (x + n) = f x := fun hf n x => by
      simpa using hf.int_mul n x
    simp only [p1 (U.isFraming i₀).periodic, p1 hper, p1 hdp, v] at e
    have hI : Int.fract t ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    have hz : σ s = 0 := triple_ne_zero_combination (htr _ hI) (x := -c) (y := 1 - σ s)
      (z := σ s) (by
        rw [add_assoc, e]
        simp [γ, neg_smul])
    rw [hz, zero_smul, add_zero, sub_zero, one_smul] at e
    exact (U.isFraming i₀).ne_smul_deriv _ c e
  have hW : ContDiff ℝ ∞ (uncurry fun (s t : ℝ) => (1 - σ s) • v t + σ s • M (γ t)) :=
    ((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).smul
      ((U.isFraming i₀).smooth.comp contDiff_snd)).add
      ((Real.smoothTransition.contDiff.comp contDiff_fst).smul
        ((hMs.comp (U.smooth i₀)).comp contDiff_snd))
  have hσ0 : σ 0 = 0 := Real.smoothTransition.zero_of_nonpos le_rfl
  have hσ1 : σ 1 = 1 := Real.smoothTransition.one_of_one_le le_rfl
  have hlink : HasPushOffLinking γ (fun t => M (γ t)) (U.framingNumber i₀) := by
    have h1 := HasPushOffLinking.of_family (Γ := fun _ => γ)
      (W := fun s t => (1 - σ s) • v t + σ s • M (γ t))
      ((U.smooth i₀).comp contDiff_snd) hW (fun _ => hper)
      (fun _ s t e => (U.eq_imp i₀ i₀ s t e).2) (fun _ => U.deriv_ne_zero i₀) hfr
      (k := U.framingNumber i₀) (by
        simpa [hσ0, γ, v] using U.hasPushOffLinking_framingNumber i₀)
    simpa [hσ1] using h1
  have hdis : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AreDisjointLoops γ fun t => γ t + ε • M (γ t) :=
    ((Canon.eventually_areDisjointLoops_pushOff (Γ := fun _ => γ)
      (W := fun s t => (1 - σ s) • v t + σ s • M (γ t))
      ((U.smooth i₀).comp contDiff_snd) hW (fun _ => hper)
      (fun s => (hfr s).periodic) (fun _ s t e => (U.eq_imp i₀ i₀ s t e).2)
      (fun _ => U.deriv_ne_zero i₀) fun s => (hfr s).ne_smul_deriv).filter_mono
      (nhdsWithin_mono _ fun _ => ne_of_gt)).mono fun ε hε => by
        simpa [hσ1] using hε 1 (right_mem_Icc.2 zero_le_one)
  let Ψ : ℝ → V → V := fun ε x => x + ε • M x
  have hderiv : ∀ x, deriv (fun η => Ψ η x) 0 = M x := fun x =>
    ((((hasDerivAt_id (0 : ℝ)).smul_const (M x)).const_add x).congr_deriv (one_smul ℝ _)).deriv
  have hΨ : (ownPlacement T.1).IsPushOff Ψ :=
    ⟨contDiff_snd.add (contDiff_fst.smul ((hMs.of_le (by simp)).comp contDiff_snd)),
      fun x => by simp [Ψ], by simp only [hderiv]; exact hP⟩
  have hout : ∀ c p, outWeight δ (T.1.label c) p = 0 := fun c p => by
    obtain ⟨x, hx⟩ := T.1.endpoint.surjective (Sum.inl ⟨c, p⟩)
    have : δ ((T.1.label c).portEnd p).1 = 0 :=
      (T.1.attached x.1 x.2 c p hx).1 ▸ hR (.inr x.1) Sum.inr_ne_inl
    simp [outWeight, this]
  have hbal : IsBalanced T.1 δ := fun c => Finset.sum_eq_zero fun p _ => hout c p
  have hflow : (ownPlacement T.1).flowChain δ = Finsupp.single (fun s => γ (flat s)) 1 := by
    refine (Finset.sum_eq_single (.inl (.inl j)) (fun x _ hx => ?_)
      fun hn => absurd (Finset.mem_univ _) hn).trans ?_
    swap
    · exact congrArg₂ Finsupp.single (funext fun s =>
        congrArg Bundle.TotalSpace.proj (hband (flat s))) hj
    rcases x with e | ⟨c, p⟩
    · simp [flowWeight, hR e fun he => hx (he ▸ rfl)]
    · simp [flowWeight, hout c p]
  obtain ⟨ε, hε, hl, hj⟩ := ((selfLinking_spec δ T.2 hbal hΨ).and (hlink.and hdis)).exists
  rw [← hε, Placement.pushedPairing, hflow, mapChain_single, ← hl]
  have hγ1 : ContDiff ℝ 1 γ := hj.contDiff_left
  have hΔ : ContDiff ℝ 1 fun t => γ t + ε • M (γ t) := hj.contDiff_right
  simp only [pairing, Finsupp.linearCombination_single, one_smul]
  show gaussLinkingIntegral ((fun t => γ t + ε • M (γ t)) ∘ flat) (γ ∘ flat) = _
  rw [gauss_comp_flat hΔ (hγ1.comp contDiff_flat) fun s t e => hj.apply_ne _ s e.symm,
    gauss_comm (hγ1.comp contDiff_flat) hΔ fun s t => hj.apply_ne (flat s) t,
    gauss_comp_flat hγ1 hΔ hj.apply_ne]

include hU hu hR in
/-- The self-linking with degree one on an added loop alone is its framing number. -/
theorem selfLinking_withLoop :
    selfLinking δ (withLoop U u R h).1 = U.framingNumber i₀ := by
  refine selfLinking_eq_framingNumber (withLoop U u R h) (Fin.castAdd _ i₀) U i₀ (fun t => ?_) ?_ ?_
  · show (Fin.append U.toFramedLink.band R.1.loop (Fin.castAdd _ i₀)) t = _
    erw [Fin.append_left]
    rfl
  · show δ (Fin.append (fun _ => u) R.1.loopColour (Fin.castAdd _ i₀)) = 1
    rw [Fin.append_left, hu]
  · rintro (e | e) he
    · revert he
      refine Fin.addCases (fun k hk => absurd ?_ hk) (fun k _ => ?_) e
      · exact congrArg _ (congrArg _ (Fin.ext (by
          have : (k : ℕ) < U.numComponents := k.isLt
          have := i₀.isLt
          omega)))
      · show δ (Fin.append (fun _ => u) R.1.loopColour (Fin.natAdd _ k)) = 0
        rw [Fin.append_right]
        exact hR (.inl k)
    · clear he
      revert e
      refine Fin.addCases (m := 0) (fun k => k.elim0) fun k => ?_
      show δ (Sum.elim (fun i => i.elim0) R.1.edgeColour
        (finSumFinEquiv.symm (Fin.natAdd 0 k))) = 0
      rw [finSumFinEquiv_symm_apply_natAdd]
      exact hR (.inr k)

include hU hu hR in
/-- **With a balanced degree on the graph added, the self-linking grows by that of the degree and
twice the pairing of the loop with its flow.** -/
theorem selfLinking_withLoop_add {w : κ → ℤ} (hw : IsBalanced R.1 w) (hwu : w u = 0) :
    selfLinking (δ + w) (withLoop U u R h).1 =
      selfLinking δ (withLoop U u R h).1 + selfLinking w (withLoop U u R h).1 +
        2 * pairing (Finsupp.single (U.curve i₀) 1) ((ownPlacement R.1).flowChain w) := by
  set W := withLoop U u R h
  obtain ⟨N, hN, hpos⟩ := (constFamily (T := W.1)).exists_positiveField W.2
  let Ψ : ℝ → V → V := fun ε x => x + ε • N 0 x
  have hderiv : ∀ x, deriv (fun η => Ψ η x) 0 = N 0 x := fun x =>
    ((((hasDerivAt_id (0 : ℝ)).smul_const (N 0 x)).const_add x).congr_deriv (one_smul ℝ _)).deriv
  have hsm : ContDiff ℝ 1 (uncurry Ψ) := contDiff_snd.add (contDiff_fst.smul
    ((hN.of_le (by simp)).comp (contDiff_const.prodMk contDiff_snd)))
  have h0 : ∀ x, Ψ 0 x = x := fun x => by simp [Ψ]
  have hΨ : (ownPlacement W.1).IsPushOff Ψ :=
    ⟨hsm, h0, by simp only [hderiv]; exact hpos 0 (left_mem_Icc.2 zero_le_one)⟩
  have hδb : IsBalanced W.1 δ := isBalanced_withLoop U u R h δ (flowChain_eq_zero (T := R.1) hR).2
  have hwb : IsBalanced W.1 w := isBalanced_withLoop U u R h w hw
  set α : Unit → ℝ → V := fun _ s => U.curve i₀ (flat s)
  set β : FlowPiece R.1 → ℝ → V := fun p s => (ownPlacement R.1).curve p (flat s)
  have hA : (ownPlacement W.1).flowChain δ = family (fun _ => 1) α := by
    rw [flowChain_one i₀ hU hu hR]
    simp [family, α]
  have hB : (ownPlacement W.1).flowChain w = family (flowWeight R.1 w) β := by
    rw [flowChain_withLoop, hwu]
    simp [Placement.flowChain, β]
  set A : Set V := range (U.curve i₀)
  set B : Set V := flowSet R.1
  have hAc : IsCompact A := by
    simpa [A] using (U.periodic i₀).compact_of_continuous one_ne_zero (U.smooth i₀).continuous
  have hflow : B ⊆ R.1.image := by
    refine iUnion_subset fun p => ?_
    rintro _ ⟨s, hs, rfl⟩
    rcases p with e | ⟨c, q⟩
    · refine .inl (mem_iUnion.2 ⟨e, s, ?_, rfl⟩)
      rcases e with i | i
      exacts [mem_univ _, hs]
    · exact .inr (mem_iUnion.2 ⟨c, _, spoke_mem _ (portPoint_mem _ _) hs, rfl⟩)
  have hAB : Disjoint A B := by
    refine h.mono ?_ hflow
    rintro _ ⟨t, rfl⟩
    exact .inl (mem_iUnion.2 ⟨.inl i₀, t, mem_univ _, rfl⟩)
  have hAm : ∀ (a : Unit) s, α a s ∈ A := fun _ s => ⟨flat s, rfl⟩
  have hBm : ∀ p s, β p s ∈ B := fun p s => mem_iUnion.2 ⟨p, flat s, flat_mem_Icc s, rfl⟩
  have hα : ∀ a, ContDiff ℝ 1 (α a) := fun _ =>
    ((U.smooth i₀).of_le (by simp)).comp contDiff_flat
  have hβ : ∀ p, ContDiff ℝ 1 (β p) := contDiff_curve_flat R.1
  have hα0 : boundary (family (fun _ : Unit => (1 : ℤ)) α) = 0 :=
    hA ▸ Placement.boundary_flowChain W.2 ownPlacement_isEmbedded ownPlacement_isAttached δ hδb
  have hβ0 : boundary (family (flowWeight R.1 w) β) = 0 :=
    hB ▸ Placement.boundary_flowChain W.2 ownPlacement_isEmbedded ownPlacement_isAttached w hwb
  have hne : ∀ a p s t, α a s ≠ β p t := fun a p s t =>
    hAB.ne_of_mem (hAm a s) (hBm p t)
  have e1 := eventually_pairing_push hAc (isCompact_flowSet R.1) hAB hAm hBm hα0 hβ0 hα hβ hsm h0
  have e2 := eventually_pairing_push (isCompact_flowSet R.1) hAc hAB.symm hBm hAm hβ0 hα0 hβ hα
    hsm h0
  obtain ⟨ε, s1, s2, s3, p1, p2⟩ := ((selfLinking_spec (δ + w) W.2 (hδb.add hwb) hΨ).and
    ((selfLinking_spec δ W.2 hδb hΨ).and ((selfLinking_spec w W.2 hwb hΨ).and
      (e1.and e2)))).exists
  have hsingle : pairing (family (fun _ : Unit => (1 : ℤ)) α) (family (flowWeight R.1 w) β) =
      pairing (Finsupp.single (U.curve i₀) 1) ((ownPlacement R.1).flowChain w) := by
    have e : Finsupp.single (U.curve i₀) 1 =
        family (fun _ : Unit => (1 : ℤ)) fun _ => U.curve i₀ := by simp [family]
    rw [e, show (ownPlacement R.1).flowChain w = family (flowWeight R.1 w) β from rfl,
      pairing_family, pairing_family]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun p _ => congrArg _ ?_
    exact gauss_comp_flat ((U.smooth i₀).of_le (by simp)) (hβ p) fun s t =>
      hAB.ne_of_mem ⟨s, rfl⟩ (hBm p t)
  rw [← s1, ← s2, ← s3]
  simp only [Placement.pushedPairing, flowChain_add, map_add, LinearMap.add_apply, hA, hB]
  rw [p1, p2, pairing_family_comm hα hβ hne, hsingle]
  ring

end Canon.Skein.RibbonLinking

end
