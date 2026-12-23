import Canon.Other.Proofs.Lemmas.Skein.RibbonLinking.PlacedFlow

/-!
# The self-linking of the flow of a ribbon graph

For a closed balanced graph in space the pairing of the flow, pushed a little to the positive side
of the ribbons and coupons, with the flow is one number, the self-linking. Isotopic graphs have
one self-linking.

## Main statements

* `Canon.Skein.RibbonLinking.selfLinking_spec`, `Canon.Skein.RibbonLinking.selfLinking_isotopic`.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein.RibbonLinking

open ChainLinking RibbonTangle GaussIntegral

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {T S : Tangle κ Coupon}

/-- Different places are different points of the square. -/
lemma portPoint_injective (l : CouponLabel κ Coupon) : Injective l.portPoint := fun p p' h => by
  rcases spoke_dir_inj l zero_le_one zero_le_one
    (congrArg (fun q => (1 : ℝ) • (q - middlePoint)) h) with ⟨h0, -⟩ | ⟨h1, -⟩
  exacts [absurd h0 one_ne_zero, h1]

lemma ownPlacement_coreVelocity (e : T.Strand) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (ownPlacement T).coreVelocity e t = speed T e t := by
  rcases e with i | i
  · exact ((hasDerivWithinAt_curve T (.inl i) (mem_univ t)).mono (subset_univ _)).derivWithin
      (uniqueDiffOn_Icc zero_lt_one t ht)
  · exact (speed_eq_derivWithin T (.inr i) t).symm

lemma ownPlacement_squareDeriv (c : Fin T.numCoupons) {q : ℝ × ℝ}
    (hq : q ∈ Icc (0 : ℝ × ℝ) 1) :
    ((ownPlacement T).squareDeriv c q : ℝ × ℝ → V) =
      differential 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (T.coupon c) q := by
  have hd : DifferentiableAt ℝ (T.coupon c) q :=
    (contMDiff_iff_contDiff.1 (T.smooth_coupon c)).differentiable (by simp) q
  funext w
  show fderivWithin ℝ (T.coupon c) (Icc 0 1) q w = _
  rw [hd.fderivWithin (PlacedFamily.uniqueDiffOn_square q hq), differential, mfderiv_eq_fderiv]

/-- A graph is placed as an embedded graph. -/
theorem ownPlacement_isEmbedded : (ownPlacement T).IsEmbedded where
  smooth_core e := (contDiffOn_curve T e).of_le (by simp) |>.mono (by
    rcases e with i | i
    exacts [subset_univ _, subset_rfl])
  smooth_square c := ((contMDiff_iff_contDiff.1 (T.smooth_coupon c)).of_le (by simp)).contDiffOn
  independent e t ht := by
    rw [ownPlacement_coreVelocity e ht]
    exact independent T e (by rcases e with i | i; exacts [trivial, ht])
  periodic i := by
    refine ⟨?_, ?_, ?_⟩
    · have := periodic_curve T i 0
      rw [zero_add] at this
      exact this
    · rw [ownPlacement_coreVelocity _ (right_mem_Icc.2 zero_le_one),
        ownPlacement_coreVelocity _ (left_mem_Icc.2 zero_le_one)]
      simpa using periodic_speed T i 0
    · simpa [ownPlacement] using periodic_framing T i 0
  injective_squareDeriv c q hq := by
    rw [ownPlacement_squareDeriv c hq]
    exact T.immersed_coupon c q hq
  injOn_square := T.injOn_coupon
  core_eq e e' t ht t' ht' h := by
    have hdom : ∀ (e : T.Strand) {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → t ∈ T.domain e := fun e t ht => by
      rcases e with i | i
      exacts [trivial, ht]
    obtain ⟨he, hk⟩ := sameParam_of_curve_eq T (a := (e, t)) (b := (e', t')) (hdom e ht)
      (hdom e' ht') h
    obtain rfl : e = e' := he
    refine ⟨rfl, ?_⟩
    rcases hk with hk | ⟨i, hi, k, hk⟩
    · exact .inl hk
    dsimp only at hi hk
    subst hi
    obtain ⟨t0, t1⟩ := ht
    obtain ⟨t0', t1'⟩ := ht'
    have hk1 : ((-1 : ℤ) : ℝ) ≤ k := by push_cast; linarith
    have hk2 : (k : ℝ) ≤ ((1 : ℤ) : ℝ) := by push_cast; linarith
    rw [Int.cast_le] at hk1 hk2
    interval_cases k
    · exact .inr ⟨i, rfl, .inr ⟨by push_cast at hk; linarith, by push_cast at hk; linarith⟩⟩
    · exact .inl (by simpa using hk.symm)
    · exact .inr ⟨i, rfl, .inl ⟨by push_cast at hk; linarith, by push_cast at hk; linarith⟩⟩
  core_eq_square e t ht c q hq h := by
    rcases e with i | j
    · exact absurd ⟨q, hq, h.symm⟩ (T.loop_notMem_coupon i t c)
    refine ⟨j, rfl, ?_⟩
    by_contra hne
    push Not at hne
    exact T.edge_notMem_coupon j t
      ⟨lt_of_le_of_ne ht.1 (Ne.symm hne.1), lt_of_le_of_ne ht.2 hne.2⟩ c ⟨q, hq, h.symm⟩

/-- A graph is placed with its arcs attached. -/
theorem ownPlacement_isAttached : (ownPlacement T).IsAttached := fun i b x hx => by
  obtain ⟨hc, harr, hp, a, e, h1, h2, h3, h4⟩ := T.attached i b x.1 x.2 hx
  have hb : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := by fin_cases b <;> simp
  refine ⟨hc, harr, hp, a, e, h1, h2, ?_, ?_⟩
  · rw [ownPlacement_squareDeriv x.1 (portPoint_mem _ _), ownPlacement_coreVelocity _ hb]
    exact h3
  · rw [ownPlacement_squareDeriv x.1 (portPoint_mem _ _)]
    exact h4

/-- The places of two equal labels correspond. -/
lemma exists_port_equiv {l l' : CouponLabel κ Coupon} (h : l = l') :
    ∃ g : l.Port ≃ l'.Port, ∀ p, l'.portEnd (g p) = l.portEnd p ∧
      l'.portPoint (g p) = l.portPoint p ∧ l'.arrives (g p) = l.arrives p := by
  subst h
  exact ⟨Equiv.refl _, fun _ => ⟨rfl, rfl, rfl⟩⟩

/-- The placement shows the graph `S` under a numbering that keeps colours and labels. -/
structure Placement.Shows (Q : Placement T) (S : Tangle κ Coupon)
    (e : T.Strand ≃ S.Strand) (eC : Fin T.numCoupons ≃ Fin S.numCoupons) : Prop where
  loops : ∀ x, (e x).isLeft = x.isLeft
  colour : ∀ x, S.strandColour (e x) = T.strandColour x
  label : ∀ c, S.label (eC c) = T.label c
  core : ∀ x, EqOn (Q.core x) (S.curve (e x)) (Icc 0 1)
  frame : ∀ x, EqOn (Q.frame x) (framing S (e x)) (Icc 0 1)
  square : ∀ c, EqOn (Q.square c) (S.coupon (eC c)) (Icc 0 1)

namespace Placement.Shows

variable {Q : Placement T} {e : T.Strand ≃ S.Strand}
  {eC : Fin T.numCoupons ≃ Fin S.numCoupons} (h : Q.Shows S e eC)
include h

lemma coreVelocity_eq (x : T.Strand) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Q.coreVelocity x t = (ownPlacement S).coreVelocity (e x) t :=
  derivWithin_congr (h.core x) (h.core x ht)

lemma squareDeriv_eq (c : Fin T.numCoupons) {q : ℝ × ℝ} (hq : q ∈ Icc (0 : ℝ × ℝ) 1) :
    Q.squareDeriv c q = (ownPlacement S).squareDeriv (eC c) q :=
  fderivWithin_congr (h.square c) (h.square c hq)

lemma isEmbedded : Q.IsEmbedded := by
  have hO := ownPlacement_isEmbedded (T := S)
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hloop : ∀ i, ∃ j, e (.inl i) = .inl j := fun i => Sum.isLeft_iff.1 (h.loops (.inl i))
  have hedge : ∀ (x : T.Strand) j, e x = .inl j → ∃ i, x = .inl i := fun x j hx =>
    Sum.isLeft_iff.1 (by rw [← h.loops, hx]; rfl)
  refine
    { smooth_core := fun x => (hO.smooth_core (e x)).congr (h.core x)
      smooth_square := fun c => (hO.smooth_square (eC c)).congr (h.square c)
      independent := fun x t ht => by
        rw [h.coreVelocity_eq x ht, h.frame x ht]
        exact hO.independent (e x) t ht
      periodic := fun i => by
        obtain ⟨j, hj⟩ := hloop i
        rw [h.core _ h1, h.core _ h0, h.coreVelocity_eq _ h1, h.coreVelocity_eq _ h0, h.frame _ h1,
          h.frame _ h0, hj]
        exact hO.periodic j
      injective_squareDeriv := fun c q hq => by
        rw [h.squareDeriv_eq c hq]
        exact hO.injective_squareDeriv (eC c) q hq
      injOn_square := ?_
      core_eq := ?_
      core_eq_square := ?_ }
  · rintro ⟨c, q⟩ hq ⟨c', q'⟩ hq' he
    dsimp only at he
    rw [h.square c hq, h.square c' hq'] at he
    have := hO.injOn_square (x₁ := (eC c, q)) (x₂ := (eC c', q')) hq hq' he
    simp only [Prod.mk.injEq, eC.injective.eq_iff] at this
    rw [this.1, this.2]
  · intro x x' t ht t' ht' he
    rw [h.core x ht, h.core x' ht'] at he
    obtain ⟨hx, hcase⟩ := hO.core_eq (e x) (e x') t ht t' ht' he
    refine ⟨e.injective hx, hcase.imp_right fun ⟨j, hj, hends⟩ => ?_⟩
    obtain ⟨i, rfl⟩ := hedge x j hj
    exact ⟨i, rfl, hends⟩
  · intro x t ht c q hq he
    rw [h.core x ht, h.square c hq] at he
    obtain ⟨j, hj, hends⟩ := hO.core_eq_square (e x) t ht (eC c) q hq he
    rcases x with i | i
    · obtain ⟨j', hj'⟩ := hloop i
      rw [hj'] at hj
      exact absurd hj Sum.inl_ne_inr
    · exact ⟨i, rfl, hends⟩

/-- Every end of an arc lies at some place as in a graph. -/
lemma exists_isAt (hS : S.numEnds = 0) (i : Fin T.numEdges) (b : Fin 2) :
    ∃ x, Q.IsAt i b x := by
  obtain ⟨j, hj⟩ : ∃ j, e (.inr i) = .inr j := by
    rcases he : e (.inr i) with j | j
    · have := h.loops (.inr i)
      rw [he] at this
      simp at this
    · exact ⟨j, rfl⟩
  have hb : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := by fin_cases b <;> simp
  have hA := ownPlacement_isAttached j b _ (endpoint_eq hS j b)
  generalize portAt hS j b = y at hA
  obtain ⟨c', p'⟩ := y
  obtain ⟨c, rfl⟩ := eC.surjective c'
  obtain ⟨g, hg⟩ := exists_port_equiv (h.label c)
  obtain ⟨h1, h2, h3⟩ := hg p'
  obtain ⟨hc, harr, hp, a, r, ha, har, hv, hf⟩ := hA
  refine ⟨⟨c, g p'⟩, ?_, harr.trans h3.symm, ?_, a, r, ?_, har, ?_, ?_⟩
  · have hcol := h.colour (.inr i)
    rw [hj] at hcol
    rw [h1]
    exact hcol.symm.trans hc
  · show Q.core _ _ = Q.square c _
    rw [h.core _ hb, hj, h.square c (portPoint_mem _ _), h2]
    exact hp
  · show 0 < if (CouponLabel.portEnd _ (g p')).2 then a else -a
    rw [h1]
    exact ha
  · show _ = a • Q.squareDeriv c _ _
    rw [h.coreVelocity_eq _ hb, hj, h.squareDeriv_eq c (portPoint_mem _ _), h2]
    exact hv
  · show _ = r • Q.squareDeriv c _ _
    rw [h.frame _ hb, hj, h.squareDeriv_eq c (portPoint_mem _ _), h2]
    exact hf

lemma isPositiveField_iff {N : V → V} :
    Q.IsPositiveField N ↔ (ownPlacement S).IsPositiveField N := by
  refine ⟨fun hN => ⟨fun y t ht => ?_, fun c q hq => ?_⟩,
    fun hN => ⟨fun x t ht => ?_, fun c q hq => ?_⟩⟩
  · obtain ⟨x, rfl⟩ := e.surjective y
    have := hN.core x t ht
    rwa [h.coreVelocity_eq x ht, h.frame x ht, h.core x ht] at this
  · obtain ⟨c, rfl⟩ := eC.surjective c
    have := hN.square c q hq
    rwa [h.squareDeriv_eq c hq, h.square c hq] at this
  · rw [h.coreVelocity_eq x ht, h.frame x ht, h.core x ht]
    exact hN.core (e x) t ht
  · rw [h.squareDeriv_eq c hq, h.square c hq]
    exact hN.square (eC c) q hq

lemma flowChain_eq (deg : κ → ℤ) : Q.flowChain deg = (ownPlacement S).flowChain deg := by
  choose g hg using fun c => exists_port_equiv (h.label c).symm
  let E : FlowPiece T ≃ FlowPiece S := Equiv.sumCongr e (Equiv.sigmaCongr eC g)
  refine Fintype.sum_equiv E _ _ fun x => ?_
  rcases x with x | ⟨c, p⟩
  · refine congrArg₂ Finsupp.single (funext fun s => h.core x (flat_mem_Icc s)) ?_
    exact congrArg deg (h.colour x).symm
  · obtain ⟨h1, h2, h3⟩ := hg c p
    have hw : flowWeight T deg (.inr ⟨c, p⟩) = flowWeight S deg (.inr ⟨eC c, g c p⟩) := by
      simp [flowWeight, outWeight, h1, h3]
    refine congrArg₂ Finsupp.single (funext fun s => ?_) hw
    show Q.square c (spoke ((T.label c).portPoint p) (flat s)) =
      S.coupon (eC c) (spoke ((S.label (eC c)).portPoint (g c p)) (flat s))
    rw [h.square c (spoke_mem _ (portPoint_mem _ _) (flat_mem_Icc s)), h2]

lemma isBalanced_iff {deg : κ → ℤ} : IsBalanced T deg ↔ IsBalanced S deg := by
  refine Equiv.forall_congr eC @fun c => ?_
  obtain ⟨g, hg⟩ := exists_port_equiv (h.label c).symm
  rw [← g.sum_comp (fun p => outWeight deg (S.label (eC c)) p)]
  refine Eq.congr_left (Finset.sum_congr rfl fun p _ => ?_)
  simp [outWeight, (hg p).1, (hg p).2.2]

end Placement.Shows

/-- A deformation of space that starts to the positive side of a placed graph. -/
structure Placement.IsPushOff (Q : Placement T) (Ψ : ℝ → V → V) : Prop where
  contDiff : ContDiff ℝ 1 (uncurry Ψ)
  zero : ∀ x, Ψ 0 x = x
  positive : Q.IsPositiveField fun x => deriv (fun η => Ψ η x) 0

/-- The pairing of the pushed flow of a placed graph with the flow. -/
def Placement.pushedPairing (Q : Placement T) (deg : κ → ℤ) (Ψ : ℝ → V → V) (ε : ℝ) : ℝ :=
  pairing (mapChain (Ψ ε) (Q.flowChain deg)) (Q.flowChain deg)

variable (deg : κ → ℤ)

/-- The family with one placement. -/
def constFamily : PlacedFamily T where
  at' _ := ownPlacement T
  smooth_core e := (ownPlacement_isEmbedded.smooth_core e).comp contDiffOn_snd fun _ hz => hz.2
  continuous_frame e := ((contDiffOn_framing T e).continuousOn.mono (by
    rcases e with i | i
    exacts [subset_univ _, subset_rfl])).comp continuousOn_snd fun _ hz => hz.2
  smooth_square c := (ownPlacement_isEmbedded.smooth_square c).comp contDiffOn_snd
    fun _ hz => hz.2
  embedded _ _ := ownPlacement_isEmbedded
  attached _ _ := ownPlacement_isAttached

/-- All positive pushes give one number for small times. -/
theorem exists_pushedPairing_eq (hT : T.numEnds = 0) (hbal : IsBalanced T deg) :
    ∃ l : ℝ, ∀ Ψ, (ownPlacement T).IsPushOff Ψ →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), (ownPlacement T).pushedPairing deg Ψ ε = l := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨N, hN, hNpos⟩ := constFamily (T := T).exists_positiveField hT
  replace hN : ContDiff ℝ 1 (uncurry N) := hN.of_le (by simp)
  set Ψ₀ : ℝ → V → V := fun η x => x + η • N 0 x
  have hΨ₀ : ContDiff ℝ 1 (uncurry Ψ₀) :=
    contDiff_snd.add (contDiff_fst.smul (hN.comp (contDiff_const.prodMk contDiff_snd)))
  have hd₀ : ∀ x, HasDerivAt (fun η => Ψ₀ η x) (N 0 x) 0 := fun x =>
    (((hasDerivAt_id (0 : ℝ)).smul_const (N 0 x)).const_add x).congr_deriv (one_smul ℝ _)
  have hP₀ : (ownPlacement T).IsPushOff Ψ₀ := by
    refine ⟨hΨ₀, fun x => by simp [Ψ₀], ?_⟩
    simp only [fun x => (hd₀ x).deriv]
    exact hNpos 0 h0
  have key : ∀ Ψ, (ownPlacement T).IsPushOff Ψ → ∃ l : ℝ,
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), (ownPlacement T).pushedPairing deg Ψ ε = l) ∧
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), (ownPlacement T).pushedPairing deg Ψ₀ ε = l := fun Ψ hΨ => by
    have hd : ∀ x, HasDerivAt (fun η => Ψ η x) (deriv (fun η => Ψ η x) 0) 0 := fun x =>
      ((hΨ.contDiff.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero
        0).hasDerivAt
    obtain ⟨l, hl⟩ := constFamily (T := T).exists_eventually_eq hT deg hbal
      (fun σ η x => (1 - σ) • Ψ η x + σ • Ψ₀ η x)
      (((contDiff_const.sub contDiff_fst).smul (hΨ.contDiff.comp contDiff_snd)).add
        (contDiff_fst.smul (hΨ₀.comp contDiff_snd)))
      (fun σ x => by simp [hΨ.zero, hP₀.zero, ← add_smul]) fun σ hσ => by
        have hder : ∀ x, deriv (fun η => (1 - σ) • Ψ η x + σ • Ψ₀ η x) 0 =
            (1 - σ) • deriv (fun η => Ψ η x) 0 + σ • N 0 x := fun x =>
          (((hd x).const_smul (1 - σ)).add ((hd₀ x).const_smul σ)).deriv
        simp only [hder]
        have htr : ∀ a b x y : V, triple a b ((1 - σ) • x + σ • y) =
            (1 - σ) * triple a b x + σ * triple a b y := fun a b x y => by
          simp [triple_def]; ring
        refine ⟨fun e t ht => ?_, fun c q hq => ?_⟩ <;> rw [htr]
        · have a1 := hΨ.positive.core e t ht
          have a2 := (hNpos 0 h0).core e t ht
          rcases hσ.1.eq_or_lt with rfl | h
          · simpa [constFamily] using a1
          · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [hσ.2]) a1.le) (mul_pos h a2)
        · have a1 := hΨ.positive.square c q hq
          have a2 := (hNpos 0 h0).square c q hq
          rcases hσ.1.eq_or_lt with rfl | h
          · simpa [constFamily] using a1
          · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [hσ.2]) a1.le) (mul_pos h a2)
    refine ⟨l, ?_, ?_⟩
    · simpa [Placement.pushedPairing, constFamily] using hl 0 h0
    · simpa [Placement.pushedPairing, constFamily] using hl 1 h1
  obtain ⟨l, hl, -⟩ := key Ψ₀ hP₀
  refine ⟨l, fun Ψ hΨ => ?_⟩
  obtain ⟨l', hl', hl₀⟩ := key Ψ hΨ
  obtain ⟨ε, e1, e2⟩ := (hl.and hl₀).exists
  rwa [← e1.symm.trans e2] at hl'

open scoped Classical in
/-- The self-linking of the flow of a closed balanced graph, zero for other graphs. -/
def selfLinking (T : Tangle κ Coupon) : ℝ :=
  if h : T.numEnds = 0 ∧ IsBalanced T deg then
    (exists_pushedPairing_eq deg h.1 h.2).choose
  else 0

/-- The self-linking is the pairing of any small positive push of the flow with the flow. -/
theorem selfLinking_spec (hT : T.numEnds = 0) (hbal : IsBalanced T deg) {Ψ : ℝ → V → V}
    (hΨ : (ownPlacement T).IsPushOff Ψ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), (ownPlacement T).pushedPairing deg Ψ ε = selfLinking deg T := by
  rw [selfLinking, dif_pos ⟨hT, hbal⟩]
  exact (exists_pushedPairing_eq deg hT hbal).choose_spec Ψ hΨ

/-- One step of isotopy keeps balance and self-linking. -/
theorem selfLinking_step {T T' : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) V}
    (h : ClosedEmbeddedRibbonGraph.IsotopyStep T T') :
    (IsBalanced T.1 deg ↔ IsBalanced T'.1 deg) ∧ selfLinking deg T.1 = selfLinking deg T'.1 := by
  obtain ⟨loop, edge, coupon, hl, he, hc, hS, hl0, he0, hc0, hT'⟩ := h
  let band : T.1.Strand → ℝ × ℝ → TangentBundle (𝓡 3) V := Sum.elim loop edge
  let at' : ℝ → Placement T.1 := fun σ =>
    ⟨fun x t => (band x (σ, t)).proj, fun x t => (band x (σ, t)).2, fun c q => coupon c (σ, q)⟩
  have hband : ∀ x, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 3).tangent ∞ (band x)
      (univ ×ˢ Icc (0 : ℝ) 1) := fun x => by
    rcases x with i | i
    exacts [(hl i).contMDiffOn, he i]
  have shows : ∀ (σ : ℝ) {S : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) V},
      (S.1.HasPieces T.1 (fun i t => loop i (σ, t)) (fun i t => edge i (σ, t))
        fun c p => coupon c (σ, p)) → ∃ e eC, (at' σ).Shows S.1 e eC := fun σ S hS => by
    obtain ⟨eL, eE, eC, hcL, hcE, hlab, hL, hE, hC⟩ := hS
    refine ⟨Equiv.sumCongr eL eE, eC, fun x => by cases x <;> rfl, ?_, hlab, ?_, ?_,
      fun c q hq => (hC c q hq).symm⟩
    · rintro (i | i)
      exacts [hcL i, hcE i]
    · rintro (i | i) t ht
      exacts [congrArg Bundle.TotalSpace.proj (hL i t).symm,
        congrArg Bundle.TotalSpace.proj (hE i t ht).symm]
    · rintro (i | i) t ht
      exacts [congrArg (fun z : TangentBundle (𝓡 3) V => (z.2 : V)) (hL i t).symm,
        congrArg (fun z : TangentBundle (𝓡 3) V => (z.2 : V)) (hE i t ht).symm]
  choose S hS using hS
  have hemb : ∀ σ, (at' σ).IsEmbedded := fun σ => by
    obtain ⟨e, eC, hsh⟩ := shows σ (hS σ)
    exact hsh.isEmbedded
  have hsome : ∀ σ i b, ∃ x, (at' σ).IsAt i b x := fun σ i b => by
    obtain ⟨e, eC, hsh⟩ := shows σ (hS σ)
    exact hsh.exists_isAt (S σ).2 i b
  have hsq : ∀ c, ContDiffOn ℝ 1 (uncurry fun σ => (at' σ).square c)
      (univ ×ˢ Icc (0 : ℝ × ℝ) 1) := fun c =>
    ((contMDiff_iff_contDiff.1 (hc c)).of_le (by simp)).contDiffOn
  have hcore : ∀ x, ContDiffOn ℝ 1 (uncurry fun σ => (at' σ).core x)
      (univ ×ˢ Icc (0 : ℝ) 1) := fun x =>
    (contMDiffOn_iff_contDiffOn.1
      ((Bundle.contMDiff_proj (TangentSpace (𝓡 3) : V → Type _)).comp_contMDiffOn
        (hband x))).of_le (by simp)
  have hframe : ∀ x, ContinuousOn (uncurry fun σ => (at' σ).frame x)
      (univ ×ˢ Icc (0 : ℝ) 1) := fun x =>
    (contMDiffOn_iff_contDiffOn.1
      ((contMDiff_snd_tangentBundle_modelSpace V (𝓡 3)).comp_contMDiffOn (hband x))).continuousOn
  choose place hplace using hsome
  have hattach : ∀ σ ∈ Icc (0 : ℝ) 1, (at' σ).IsAttached := fun σ hσ i b x hx => by
    have hcl : ∀ y : Σ c, (T.1.label c).Port,
        IsClosed {τ : Icc (0 : ℝ) 1 | place (τ : ℝ) i b = y} := fun y => by
      have he : {τ : Icc (0 : ℝ) 1 | place (τ : ℝ) i b = y} = {τ : Icc (0 : ℝ) 1 |
          (at' τ).core (.inr i) ((b : ℕ) : ℝ) =
            (at' τ).square y.1 ((T.1.label y.1).portPoint y.2)} := by
        ext τ
        refine ⟨fun e => e ▸ (hplace _ i b).position, fun e => ?_⟩
        have hpos := (hplace (τ : ℝ) i b).position
        show place (τ : ℝ) i b = y
        generalize place (τ : ℝ) i b = z at hpos ⊢
        obtain ⟨c, p⟩ := z
        obtain ⟨c', p'⟩ := y
        have := (hemb τ).injOn_square (x₁ := (c, _)) (x₂ := (c', _)) (portPoint_mem _ p)
          (portPoint_mem _ p') (hpos.symm.trans e)
        simp only [Prod.mk.injEq] at this
        obtain ⟨rfl, hp⟩ := this
        obtain rfl := portPoint_injective _ hp
        rfl
      rw [he]
      exact isClosed_eq ((hcore _).continuousOn.comp_continuous
        (f := fun τ : Icc (0 : ℝ) 1 => ((τ : ℝ), ((b : ℕ) : ℝ))) (by fun_prop)
          fun _ => ⟨trivial, by fin_cases b <;> simp⟩)
        ((hsq _).continuousOn.comp_continuous
          (f := fun τ : Icc (0 : ℝ) 1 => ((τ : ℝ), (T.1.label y.1).portPoint y.2)) (by fun_prop)
          fun _ => ⟨trivial, portPoint_mem _ _⟩)
    have hconst : IsLocallyConstant fun τ : Icc (0 : ℝ) 1 => place (τ : ℝ) i b :=
      IsLocallyConstant.iff_isOpen_fiber.2 fun y => by
        rw [show (fun τ : Icc (0 : ℝ) 1 => place (τ : ℝ) i b) ⁻¹' {y} =
          (⋃ z ∈ {z | z ≠ y}, {τ : Icc (0 : ℝ) 1 | place (τ : ℝ) i b = z})ᶜ by ext; simp; grind]
        exact ((toFinite _).isClosed_biUnion fun z _ => hcl z).isOpen_compl
    have hσ0 : place σ i b = place 0 i b :=
      hconst.apply_eq_of_preconnectedSpace ⟨σ, hσ⟩ ⟨0, left_mem_Icc.2 zero_le_one⟩
    have h0 : place 0 i b = x := by
      have hpos := (hplace 0 i b).position
      generalize place 0 i b = z at hpos
      obtain ⟨c, p⟩ := z
      obtain ⟨c', p'⟩ := x
      have hT := (T.1.attached i b c' p' hx).2.2.1
      have hb : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := by fin_cases b <;> simp
      have : T.1.coupon c ((T.1.label c).portPoint p) =
          T.1.coupon c' ((T.1.label c').portPoint p') := by
        rw [← hc0 c _ (portPoint_mem _ p)]
        refine hpos.symm.trans ?_
        show (edge i (0, ((b : ℕ) : ℝ))).proj = _
        rw [he0 i _ hb]
        exact hT
      have := T.1.injOn_coupon (x₁ := (c, _)) (x₂ := (c', _)) (portPoint_mem _ p)
        (portPoint_mem _ p') this
      simp only [Prod.mk.injEq] at this
      obtain ⟨rfl, hp⟩ := this
      obtain rfl := portPoint_injective _ hp
      rfl
    exact h0 ▸ hσ0 ▸ hplace σ i b
  let F : PlacedFamily T.1 := ⟨at', hcore, hframe, hsq, fun σ _ => hemb σ, hattach⟩
  obtain ⟨e, eC, h1⟩ := shows 1 hT'
  refine ⟨h1.isBalanced_iff, ?_⟩
  by_cases hbal : IsBalanced T.1 deg
  swap
  · simp [selfLinking, hbal, mt h1.isBalanced_iff.2 hbal]
  obtain ⟨N, hN, hNpos⟩ := F.exists_positiveField T.2
  replace hN : ContDiff ℝ 1 (uncurry N) := hN.of_le (by simp)
  have hd : ∀ σ x, deriv (fun η : ℝ => x + η • N σ x) 0 = N σ x := fun σ x =>
    ((((hasDerivAt_id (0 : ℝ)).smul_const (N σ x)).const_add x).congr_deriv (one_smul ℝ _)).deriv
  obtain ⟨l, hl'⟩ := F.exists_eventually_eq T.2 deg hbal (fun σ η x => x + η • N σ x)
    ((contDiff_snd.comp contDiff_snd).add ((contDiff_fst.comp contDiff_snd).smul
      (hN.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)))))
    (fun σ x => by simp) fun σ hσ => by simpa only [hd] using hNpos σ hσ
  have hside : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ {U : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) V} {e eC},
      (at' σ).Shows U.1 e eC → selfLinking deg U.1 = l := fun σ hσ U e eC hsh => by
    have hP : (ownPlacement U.1).IsPushOff fun η x => x + η • N σ x :=
      ⟨contDiff_snd.add (contDiff_fst.smul (hN.comp (contDiff_const.prodMk contDiff_snd))),
        fun x => by simp, by simpa only [hd] using hsh.isPositiveField_iff.1 (hNpos σ hσ)⟩
    obtain ⟨ε, e1, e2⟩ :=
      ((hl' σ hσ).and (selfLinking_spec deg U.2 (hsh.isBalanced_iff.1 hbal) hP)).exists
    rw [← e1, ← e2]
    exact (congrArg (fun C => pairing (mapChain _ C) C) (hsh.flowChain_eq deg)).symm
  have h0 : (at' 0).Shows T.1 (Equiv.refl _) (Equiv.refl _) := by
    refine ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_, ?_, fun c q hq => hc0 c q hq⟩
    · rintro (i | i) t ht
      exacts [congrArg Bundle.TotalSpace.proj (hl0 i t),
        congrArg Bundle.TotalSpace.proj (he0 i t ht)]
    · rintro (i | i) t ht
      exacts [congrArg (fun z : TangentBundle (𝓡 3) V => (z.2 : V)) (hl0 i t),
        congrArg (fun z : TangentBundle (𝓡 3) V => (z.2 : V)) (he0 i t ht)]
  exact (hside 0 (left_mem_Icc.2 zero_le_one) h0).trans
    (hside 1 (right_mem_Icc.2 zero_le_one) h1).symm

/-- Isotopy keeps balance and self-linking. -/
theorem selfLinking_isotopic {T T' : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) V}
    (h : ClosedEmbeddedRibbonGraph.IsIsotopic T T') :
    (IsBalanced T.1 deg ↔ IsBalanced T'.1 deg) ∧ selfLinking deg T.1 = selfLinking deg T'.1 := by
  induction h with
  | rel T T' h => exact selfLinking_step deg h
  | refl T => exact ⟨Iff.rfl, rfl⟩
  | symm T T' _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
  | trans T T' T'' _ _ ih ih' => exact ⟨ih.1.trans ih'.1, ih.2.trans ih'.2⟩

end Canon.Skein.RibbonLinking
