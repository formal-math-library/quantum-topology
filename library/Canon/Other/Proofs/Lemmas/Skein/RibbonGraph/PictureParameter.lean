import Canon.Other.Proofs.Lemmas.Manifold.Curve.Reparam
import Canon.Other.Proofs.Lemmas.Skein.FramedLinkSupport
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.LocalParameter
import Canon.Other.Proofs.Lemmas.Skein.RibbonModule.Picture

/-!
# Ribbon graphs with one picture

Two ribbon graphs whose strands cover the same points with the same colours and directions, the
initial ends of the arcs of each lying off the closed strands of the other, have strands that differ
by numbering and increasing changes of parameter. If the graphs have one picture they also have the
same framings and, up to numbering, the same coupons.

## Main results

* `Canon.EmbeddedRibbonGraph.exists_strandParameters`;
* `Canon.EmbeddedRibbonGraph.exists_parameters_of_ofGraph_eq`.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.EmbeddedRibbonGraph

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {T T' : EmbeddedRibbonGraph κ Coupon I M}

/-- Every point of a strand of `T` lies on a strand of `T'` with the same colour and direction. -/
def CoresLie (T T' : EmbeddedRibbonGraph κ Coupon I M) : Prop :=
  ∀ e : T.Strand, ∀ t ∈ T.domain e, ∃ (e' : T'.Strand) (t' : ℝ), t' ∈ T'.domain e' ∧
    T'.curve e' t' = T.curve e t ∧ T'.strandColour e' = T.strandColour e ∧
    ∃ r : ℝ, 0 < r ∧ (T.velocity e t : E) = r • T'.velocity e' t'

section Picture

variable (h : Skein.RibbonPicture.ofGraph T = Skein.RibbonPicture.ofGraph T')

include h

/-- Every point of a strand is a point of a strand of the other graph with the same colour,
framing and direction. -/
lemma exists_band_eq (e : T.Strand) {t : ℝ} (ht : t ∈ T.domain e) :
    ∃ (e' : T'.Strand) (t' : ℝ), t' ∈ T'.domain e' ∧ T'.band e' t' = T.band e t ∧
      T'.strandColour e' = T.strandColour e ∧
      ∃ r : ℝ, 0 < r ∧ (T.velocity e t : E) = r • T'.velocity e' t' := by
  have hm : ((T.band e t, ⟨T.curve e t, (1 : ℝ) • T.velocity e t⟩, T.strandColour e) :
      Skein.RibbonPoint κ I M) ∈ (Skein.RibbonPicture.ofGraph T).ribbons :=
    ⟨e, t, ht, 1, one_pos, rfl⟩
  rw [h] at hm
  obtain ⟨e', t', ht', r, hr, he⟩ := hm
  refine ⟨e', t', ht', (congrArg (fun d : Skein.RibbonPoint κ I M => d.1) he).symm,
    (congrArg (fun d : Skein.RibbonPoint κ I M => d.2.2) he).symm, r, hr, ?_⟩
  exact (one_smul ℝ (T.velocity e t : E)).symm.trans
    (congrArg (fun d : Skein.RibbonPoint κ I M => (d.2.1.2 : E)) he)

/-- Graphs with one picture have the same cores. -/
lemma coresLie_of_ofGraph_eq : CoresLie T T' := fun e _ ht =>
  let ⟨e', t', ht', hb, hcol, hr⟩ := exists_band_eq h e ht
  ⟨e', t', ht', congrArg Bundle.TotalSpace.proj hb, hcol, hr⟩

end Picture

variable (h : CoresLie T T')

include h

/-- At a common point the velocities differ by a positive factor. -/
lemma exists_velocity_eq_smul {e : T.Strand} {e' : T'.Strand} {t t' : ℝ} (ht : t ∈ T.domain e)
    (ht' : t' ∈ T'.domain e') (hc : T'.curve e' t' = T.curve e t) :
    ∃ r : ℝ, 0 < r ∧ (T.velocity e t : E) = r • T'.velocity e' t' := by
  obtain ⟨e₁, t₁, ht₁, hb, -, r, hr, hv⟩ := h e t ht
  exact ⟨r, hr, hv.trans (congrArg (r • ·) (T'.velocity_eq_of_curve_eq ht₁ ht'
    (hb.trans hc.symm)))⟩

/-- A change of parameter between strands of the two graphs is increasing. -/
lemma derivWithin_parameter_pos {e : T.Strand} {e' : T'.Strand} {ψ : ℝ → ℝ}
    (hψ : DifferentiableOn ℝ ψ (T.domain e)) (hm : MapsTo ψ (T.domain e) (T'.domain e'))
    (hc : ∀ t ∈ T.domain e, T'.curve e' (ψ t) = T.curve e t) {t : ℝ} (ht : t ∈ T.domain e) :
    0 < derivWithin ψ (T.domain e) t := by
  obtain ⟨r, hr, hv⟩ := exists_velocity_eq_smul h ht (hm ht)
    (hc t ht)
  have heq : (T.velocity e t : E) =
      derivWithin ψ (T.domain e) t • (T'.velocity e' (ψ t) : E) :=
    mfderivWithin_curve_of_eventuallyEq
      (((T'.contMDiffOn_curve e') _ (hm ht)).mdifferentiableWithinAt (by simp)) (hψ t ht)
      (T.uniqueMDiffOn_domain e t ht).uniqueDiffWithinAt ht
      (eventually_nhdsWithin_of_forall fun u hu =>
        ⟨hm hu, (hc u hu).symm⟩)
  have hne : (T'.velocity e' (ψ t) : E) ≠ 0 :=
    (T'.linearIndependent_band e' (hm ht)).ne_zero (0 : Fin 2)
  exact (smul_left_injective ℝ hne (heq.symm.trans hv)).symm ▸ hr

variable [T2Space M]

/-- Each strand runs inside one strand of the other graph with its colour. -/
lemma exists_strand_covering (e : T.Strand) :
    ∃ e' : T'.Strand, T'.strandColour e' = T.strandColour e ∧
      ∀ t ∈ T.domain e, ∃ t' ∈ T'.domain e', T'.curve e' t' = T.curve e t := by
  choose j q hq hb hcol _ using fun t (ht : t ∈ T.domain e) => h e t ht
  have h0 : (0 : ℝ) ∈ T.domain e := by
    rcases e with i | i
    exacts [mem_univ _, left_mem_Icc.2 zero_le_one]
  have hloc : ∀ a : T.domain e, ∀ᶠ b in 𝓝 a, j b.1 b.2 = j a.1 a.2 := fun a => by
    obtain ⟨L, N, hN, haN, -, -, honly⟩ := T'.exists_localParameter _ (hq a.1 a.2)
    have hca : T'.curve (j a.1 a.2) (q a.1 a.2) = T.curve e a.1 := hb a.1 a.2
    have hcont : Continuous fun b : T.domain e => T.curve e b :=
      (T.contMDiffOn_curve e).continuousOn.domRestrict
    filter_upwards [hcont.continuousAt.preimage_mem_nhds (hN.mem_nhds (hca ▸ haN))] with b hbN
    have hcb : T'.curve (j b.1 b.2) (q b.1 b.2) = T.curve e b.1 := hb b.1 b.2
    exact (honly _ _ (hq b.1 b.2) (hcb ▸ hbN)).1
  have : PreconnectedSpace (T.domain e) := Subtype.preconnectedSpace <| by
    rcases e with i | i
    exacts [isPreconnected_univ, isPreconnected_Icc]
  have hj : IsLocallyConstant fun b : T.domain e => j b.1 b.2 :=
    IsLocallyConstant.iff_eventually_eq _ |>.2 hloc
  refine ⟨j 0 h0, hcol 0 h0, fun t ht => ?_⟩
  obtain heq : j t ht = j 0 h0 := hj.apply_eq_of_preconnectedSpace ⟨t, ht⟩ ⟨0, h0⟩
  exact ⟨q t ht, heq ▸ hq t ht, heq ▸ hb t ht⟩

/-- Inside an arc of the other graph an arc runs with an increasing change of parameter. -/
lemma exists_edge_parameter {i : Fin T.numEdges} {j : Fin T'.numEdges}
    (hcov : ∀ t ∈ Icc (0 : ℝ) 1, ∃ t' ∈ Icc (0 : ℝ) 1,
      T'.curve (Sum.inr j) t' = T.curve (Sum.inr i) t)
    (hrev : ∀ t' ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1,
      T.curve (Sum.inr i) t = T'.curve (Sum.inr j) t') :
    ∃ ψ : ℝ → ℝ, ContDiffOn ℝ ∞ ψ (Icc 0 1) ∧ (ψ 0 = 0 ∧ ψ 1 = 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, 0 < derivWithin ψ (Icc 0 1) t) ∧
      MapsTo ψ (Icc 0 1) (Icc 0 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, T'.curve (Sum.inr j) (ψ t) = T.curve (Sum.inr i) t := by
  choose! ψ hm hψ using hcov
  have huniq : ∀ {t t' : ℝ}, t ∈ Icc (0 : ℝ) 1 → t' ∈ Icc (0 : ℝ) 1 →
      (T'.edge j t').proj = (T.edge i t).proj → t' = ψ t := fun {t t'} ht ht' he =>
    congrArg Prod.snd (T'.injOn_edge (x₁ := (j, t')) (x₂ := (j, ψ t)) ht' (hm t ht)
      (he.trans (hψ t ht).symm))
  have hsm : ContDiffOn ℝ ∞ ψ (Icc 0 1) := fun a ha => by
    obtain ⟨L, N, hN, haN, hL, -, honly⟩ := T'.exists_localParameter (Sum.inr j) (hm a ha)
    have hca : T'.curve (Sum.inr j) (ψ a) = T.curve (Sum.inr i) a := hψ a ha
    rw [hca] at haN
    have hcont := (T.contMDiffOn_curve (Sum.inr i)).continuousOn a ha
    have hev : ∀ᶠ t in 𝓝[Icc 0 1] a, L (T.curve (Sum.inr i) t) = ψ t := by
      filter_upwards [hcont.preimage_mem_nhdsWithin (hN.mem_nhds haN), self_mem_nhdsWithin]
        with t htN ht
      have hct : T'.curve (Sum.inr j) (ψ t) = T.curve (Sum.inr i) t := hψ t ht
      obtain ⟨-, hdom, hband⟩ := honly (Sum.inr j) (ψ t) (hm t ht) (hct ▸ htN)
      rw [hct] at hdom hband
      have hp : (T'.edge j (L (T.curve (Sum.inr i) t))).proj = (T.edge i t).proj :=
        (congrArg (fun b : TangentBundle I M => b.proj) hband).trans hct
      exact huniq ht hdom hp
    exact ((hL.contMDiffAt (hN.mem_nhds haN)).comp_contMDiffWithinAt a
      (T.contMDiffOn_curve (Sum.inr i) a ha)).contDiffWithinAt.congr_of_eventuallyEq
      (EventuallyEq.symm hev) (hev.self_of_nhdsWithin ha).symm
  have hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < derivWithin ψ (Icc 0 1) t := fun t ht =>
    derivWithin_parameter_pos h (e := Sum.inr i) (e' := Sum.inr j)
      (hsm.differentiableOn (by simp)) hm hψ ht
  have hmono : StrictMonoOn ψ (Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) hsm.continuousOn fun u hu => ?_
    rw [interior_Icc] at hu
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hu.1 hu.2)]
    exact hpos u (Ioo_subset_Icc_self hu)
  have hsurj : SurjOn ψ (Icc 0 1) (Icc 0 1) := fun t' ht' =>
    let ⟨t, ht, e⟩ := hrev t' ht'
    ⟨t, ht, (huniq ht ht' e.symm).symm⟩
  obtain ⟨a, ha, ha0⟩ := hsurj (left_mem_Icc.2 (zero_le_one' ℝ))
  obtain ⟨b, hb, hb1⟩ := hsurj (right_mem_Icc.2 (zero_le_one' ℝ))
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  refine ⟨ψ, hsm, ⟨?_, ?_⟩, hpos, hm, hψ⟩
  · linarith [hmono.monotoneOn h0 ha ha.1, (hm 0 h0).1]
  · linarith [hmono.monotoneOn hb h1 hb.2, (hm 1 h1).2]

/-- Inside a closed strand of the other graph a closed strand runs with an increasing change of
parameter of degree one. -/
lemma exists_loop_parameter {i : Fin T.numLoops} {j : Fin T'.numLoops}
    (hcov : ∀ t, ∃ t', T'.curve (Sum.inl j) t' = T.curve (Sum.inl i) t) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, φ (t + 1) = φ t + 1) ∧ (∀ t, 0 < deriv φ t) ∧
      ∀ t, T'.curve (Sum.inl j) (φ t) = T.curve (Sum.inl i) t := by
  obtain ⟨φ, d, hu, hsm, hd, hshift⟩ := exists_reparam_of_range_subset
    (T.isFramedLinkBand.contMDiff_proj i) (T'.isFramedLinkBand.contMDiff_proj j)
    (fun t => congrArg Bundle.TotalSpace.proj (T.isFramedLinkBand.periodic i t))
    (fun t => congrArg Bundle.TotalSpace.proj (T'.isFramedLinkBand.periodic j t))
    (fun t => (T.isFramedLinkBand.independent i t).ne_zero 0)
    (fun t => (T'.isFramedLinkBand.independent j t).ne_zero 0)
    (fun s t e => (T.isFramedLinkBand.injective i i s t e).2)
    (fun s t e => (T'.isFramedLinkBand.injective j j s t e).2)
    (range_subset_iff.2 fun t => (hcov t).imp fun _ e => e)
  have hb : ∀ t, T'.curve (Sum.inl j) (φ t) = T.curve (Sum.inl i) t := hu
  have hpos : ∀ t, 0 < deriv φ t := fun t => by
    have := derivWithin_parameter_pos h (e := Sum.inl i) (e' := Sum.inl j)
      (hsm.differentiable (by simp)).differentiableOn (mapsTo_univ _ _) (fun t _ => hb t)
      (mem_univ t)
    rwa [show T.domain (Sum.inl i) = univ from rfl, derivWithin_univ] at this
  obtain ⟨rfl, -⟩ | ⟨-, hneg⟩ := hd
  · exact ⟨φ, hsm, hshift, hpos, hb⟩
  · exact absurd (hpos 0) (hneg 0).asymm

/-- Graphs with the same cores, the initial ends of the arcs of each lying off the closed strands
of the other, have strands that differ by numbering and increasing changes of parameter. -/
theorem exists_strandParameters (h' : CoresLie T' T)
    (hT : ∀ i k s, (T'.loop k s).proj ≠ (T.edge i 0).proj)
    (hT' : ∀ i k s, (T.loop k s).proj ≠ (T'.edge i 0).proj) :
    ∃ (eL : Fin T.numLoops ≃ Fin T'.numLoops) (eE : Fin T.numEdges ≃ Fin T'.numEdges)
      (φ : Fin T.numLoops → ℝ → ℝ) (ψ : Fin T.numEdges → ℝ → ℝ),
      (∀ i, T'.loopColour (eL i) = T.loopColour i) ∧
      (∀ i, T'.edgeColour (eE i) = T.edgeColour i) ∧
      (∀ i, ContDiff ℝ ∞ (φ i) ∧ (∀ t, φ i (t + 1) = φ i t + 1) ∧ ∀ t, 0 < deriv (φ i) t) ∧
      (∀ i, ContDiffOn ℝ ∞ (ψ i) (Icc 0 1) ∧ (ψ i 0 = 0 ∧ ψ i 1 = 1) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, 0 < derivWithin (ψ i) (Icc 0 1) t) ∧
      (∀ i, MapsTo (ψ i) (Icc 0 1) (Icc 0 1)) ∧
      (∀ i t, T'.curve (Sum.inl (eL i)) (φ i t) = T.curve (Sum.inl i) t) ∧
      ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, T'.curve (Sum.inr (eE i)) (ψ i t) = T.curve (Sum.inr i) t := by
  choose σ hcol hσ using exists_strand_covering h
  choose τ _ hτ using exists_strand_covering h'
  have hτσ : ∀ e, τ (σ e) = e := fun e => by
    have h0 : (0 : ℝ) ∈ T.domain e := by
      rcases e with i | i
      exacts [mem_univ _, left_mem_Icc.2 zero_le_one]
    obtain ⟨t', ht', e'⟩ := hσ e 0 h0
    obtain ⟨t, ht, e''⟩ := hτ (σ e) t' ht'
    exact (T.exists_shift_of_curve_eq ht h0 (e''.trans e')).1
  have hστ : ∀ e', σ (τ e') = e' := fun e' => by
    have h0 : (0 : ℝ) ∈ T'.domain e' := by
      rcases e' with i | i
      exacts [mem_univ _, left_mem_Icc.2 zero_le_one]
    obtain ⟨t, ht, e⟩ := hτ e' 0 h0
    obtain ⟨t', ht', e''⟩ := hσ (τ e') t ht
    exact (T'.exists_shift_of_curve_eq ht' h0 (e''.trans e)).1
  have hE : ∀ i, ∃ j, σ (Sum.inr i) = Sum.inr j := fun i => by
    obtain ⟨t', -, e⟩ := hσ (Sum.inr i) 0 (left_mem_Icc.2 zero_le_one)
    rcases hk : σ (Sum.inr i) with k | j
    · rw [hk] at e
      exact absurd e (hT i k t')
    · exact ⟨j, rfl⟩
  have hE' : ∀ j, ∃ i, τ (Sum.inr j) = Sum.inr i := fun j => by
    obtain ⟨t, -, e⟩ := hτ (Sum.inr j) 0 (left_mem_Icc.2 zero_le_one)
    rcases hk : τ (Sum.inr j) with k | i
    · rw [hk] at e
      exact absurd e (hT' j k t)
    · exact ⟨i, rfl⟩
  have hL : ∀ i, ∃ j, σ (Sum.inl i) = Sum.inl j := fun i => by
    rcases hk : σ (Sum.inl i) with k | j
    · exact ⟨k, rfl⟩
    · obtain ⟨k, hk'⟩ := hE' j
      exact absurd ((hτσ (Sum.inl i)).symm.trans ((congrArg τ hk).trans hk')) Sum.inl_ne_inr
  have hL' : ∀ j, ∃ i, τ (Sum.inl j) = Sum.inl i := fun j => by
    rcases hk : τ (Sum.inl j) with k | i
    · exact ⟨k, rfl⟩
    · obtain ⟨k, hk'⟩ := hE i
      exact absurd ((hστ (Sum.inl j)).symm.trans ((congrArg σ hk).trans hk')) Sum.inl_ne_inr
  choose σE hσE using hE
  choose τE hτE using hE'
  choose σL hσL using hL
  choose τL hτL using hL'
  let eL : Fin T.numLoops ≃ Fin T'.numLoops :=
    ⟨σL, τL, fun i => Sum.inl_injective (by rw [← hτL, ← hσL, hτσ]),
      fun j => Sum.inl_injective (by rw [← hσL, ← hτL, hστ])⟩
  let eE : Fin T.numEdges ≃ Fin T'.numEdges :=
    ⟨σE, τE, fun i => Sum.inr_injective (by rw [← hτE, ← hσE, hτσ]),
      fun j => Sum.inr_injective (by rw [← hσE, ← hτE, hστ])⟩
  choose φ hφ hφ1 hφd hφb using fun i => exists_loop_parameter h (i := i) (j := eL i) fun t => by
    obtain ⟨t', -, e⟩ := hσ (Sum.inl i) t (mem_univ _)
    rw [hσL i] at e
    exact ⟨t', e⟩
  choose ψ hψ hψ01 hψd hψm hψb using fun i => exists_edge_parameter h (i := i) (j := eE i)
    (fun t ht => by
      have := hσ (Sum.inr i) t ht
      rwa [hσE i] at this)
    (fun t' ht' => by
      have := hτ (Sum.inr (eE i)) t' ht'
      rw [show τ (Sum.inr (eE i)) = Sum.inr i from
        (congrArg τ (hσE i).symm).trans (hτσ _)] at this
      exact this)
  exact ⟨eL, eE, φ, ψ, fun i => (congrArg _ (hσL i).symm).trans (hcol (Sum.inl i)),
    fun i => (congrArg _ (hσE i).symm).trans (hcol (Sum.inr i)),
    fun i => ⟨hφ i, hφ1 i, hφd i⟩, fun i => ⟨hψ i, hψ01 i, hψd i⟩, hψm, hφb, hψb⟩

omit h in
/-- Graphs with one picture, the initial ends of the arcs of each lying off the closed strands of
the other, differ by numbering and increasing changes of parameter. -/
theorem exists_parameters_of_ofGraph_eq
    (h : Skein.RibbonPicture.ofGraph T = Skein.RibbonPicture.ofGraph T')
    (hT : ∀ i k s, (T'.loop k s).proj ≠ (T.edge i 0).proj)
    (hT' : ∀ i k s, (T.loop k s).proj ≠ (T'.edge i 0).proj) :
    ∃ (eL : Fin T.numLoops ≃ Fin T'.numLoops) (eE : Fin T.numEdges ≃ Fin T'.numEdges)
      (eC : Fin T.numCoupons ≃ Fin T'.numCoupons) (φ : Fin T.numLoops → ℝ → ℝ)
      (ψ : Fin T.numEdges → ℝ → ℝ),
      (∀ i, T'.loopColour (eL i) = T.loopColour i) ∧
      (∀ i, T'.edgeColour (eE i) = T.edgeColour i) ∧ (∀ c, T'.label (eC c) = T.label c) ∧
      (∀ i, ContDiff ℝ ∞ (φ i) ∧ (∀ t, φ i (t + 1) = φ i t + 1) ∧ ∀ t, 0 < deriv (φ i) t) ∧
      (∀ i, ContDiffOn ℝ ∞ (ψ i) (Icc 0 1) ∧ (ψ i 0 = 0 ∧ ψ i 1 = 1) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, 0 < derivWithin (ψ i) (Icc 0 1) t) ∧
      (∀ i t, T'.loop (eL i) (φ i t) = T.loop i t) ∧
      (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, T'.edge (eE i) (ψ i t) = T.edge i t) ∧
      ∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, T'.coupon (eC c) p = T.coupon c p := by
  obtain ⟨eL, eE, φ, ψ, hLc, hEc, hφ, hψ, hm, hφb, hψb⟩ :=
    exists_strandParameters (coresLie_of_ofGraph_eq h) (coresLie_of_ofGraph_eq h.symm) hT hT'
  have hband : ∀ (e : T.Strand) (e' : T'.Strand) (t t' : ℝ), t ∈ T.domain e →
      t' ∈ T'.domain e' → T'.curve e' t' = T.curve e t → T'.band e' t' = T.band e t :=
    fun e e' t t' ht ht' hc => by
      obtain ⟨e₁, t₁, ht₁, hb, -⟩ := exists_band_eq h e ht
      exact (T'.band_eq_of_curve_eq ht' ht₁
        (hc.trans (congrArg Bundle.TotalSpace.proj hb).symm)).trans hb
  have hcp : range (fun c => ((fun p : Icc (0 : ℝ × ℝ) 1 => T.coupon c p), T.label c)) =
      range fun c => ((fun p : Icc (0 : ℝ × ℝ) 1 => T'.coupon c p), T'.label c) :=
    congrArg Prod.snd h
  have hinj : ∀ G : EmbeddedRibbonGraph κ Coupon I M, ∀ c c', ((fun p : Icc (0 : ℝ × ℝ) 1 =>
      G.coupon c p), G.label c) = ((fun p : Icc (0 : ℝ × ℝ) 1 => G.coupon c' p), G.label c') →
      c = c' := fun G c c' e => congrArg Prod.fst (G.injOn_coupon (x₁ := (c, 0)) (x₂ := (c', 0))
    (left_mem_Icc.2 zero_le_one) (left_mem_Icc.2 zero_le_one)
    (congrFun (congrArg Prod.fst e) ⟨0, left_mem_Icc.2 zero_le_one⟩))
  let eC : Fin T.numCoupons ≃ Fin T'.numCoupons :=
    (Equiv.ofInjective _ (hinj T)).trans
      ((Equiv.setCongr hcp).trans (Equiv.ofInjective _ (hinj T')).symm)
  have heC : ∀ c, ((fun p : Icc (0 : ℝ × ℝ) 1 => T'.coupon (eC c) p), T'.label (eC c)) =
      ((fun p : Icc (0 : ℝ × ℝ) 1 => T.coupon c p), T.label c) := fun c =>
    Equiv.apply_ofInjective_symm (hinj T') _
  exact ⟨eL, eE, eC, φ, ψ, hLc, hEc, fun c => congrArg Prod.snd (heC c), hφ, hψ,
    fun i t => hband (Sum.inl i) (Sum.inl (eL i)) t (φ i t) (mem_univ _) (mem_univ _) (hφb i t),
    fun i t ht => hband (Sum.inr i) (Sum.inr (eE i)) t (ψ i t) ht (hm i ht) (hψb i t ht),
    fun c p hp => congrFun (congrArg Prod.fst (heC c)) ⟨p, hp⟩⟩

end Canon.EmbeddedRibbonGraph

end
