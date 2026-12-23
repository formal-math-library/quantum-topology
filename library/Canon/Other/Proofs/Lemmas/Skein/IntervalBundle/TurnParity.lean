import Canon.Other.Proofs.Lemmas.Skein.Diagram.FramedLiftExistence
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.MemberClass
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.HalfTurns
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.TurnPhase

/-!
# The parity of the half turns depends on the shadow up to isotopy

Two closed bands over homotopic loops of the surface, through loops that carry closed bands, make
numbers of half turns of one parity. A simple closed curve carries a closed band, and the half
turns of a component are even in number when its shadow lies in a window.
-/

noncomputable section

open Bundle Filter Function Module Set
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {o : ManifoldOrientation J M} {p : M → F} {s : F → M}

namespace Skein

/-- A loop in one window makes an even number of half turns. -/
theorem even_framingTurn_of_mem_window (hp : IsLineFibred I J p) {w : TurnForms o}
    {P : ℝ → TangentBundle J M} (hper : Periodic P 1) (h : ∀ t, IsShadowBandAt I p P t)
    (W : FibreWindow I o p) (hW : ∀ t, p (P t).proj ∈ range W.base) {n : ℤ}
    (hn : framingTurn I w p P 0 1 = n) : Even n := by
  have key := exp_pi_mul_framingTurn_eq_prod (w := w) hp hper h (N := 1) (t := fun k => (k : ℝ))
    Nat.mono_cast (by simp) (W := fun _ => W) rfl fun k _ u _ => hW u
  simp only [Nat.cast_zero, Nat.cast_one, Finset.prod_range_one, zero_add, hn] at key
  obtain ⟨q, -, hqb⟩ := W.exists_space_eq (hW 1)
  have hs := W.abs_stretch_mul_fibreSign W hp (q := q) (by rw [hqb]; exact hW 1)
  have he : W.spaceChange W = id := funext fun x =>
    leftInverse_invFun W.isPositiveEmbedding.1.injective x
  have h1 : W.stretch W q = 1 := by
    simp [FibreWindow.stretch, he, Skein.vertical]
  rw [hqb, h1, abs_one, one_mul] at hs
  rw [hs, Complex.ofReal_one] at key
  have := even_sub_of_exp_pi_eq (m := n) (n := 0) (Subtype.ext (by simpa using key))
  simpa using this

/-- **Parity.** Closed bands over the two ends of a homotopy of loops of interior points, each
loop of which carries a closed band, make numbers of half turns of one parity. -/
theorem even_sub_of_homotopy (hE : finrank ℝ E = 2) (hps : IsIntervalBundleWithZeroSection I J p s)
    {w : TurnForms o} {Γ : ℝ × ℝ → F} (hΓ : Continuous Γ) (hint : ∀ q, I.IsInteriorPoint (Γ q))
    (hlift : ∀ a ∈ Icc (0 : ℝ) 1, ∃ P : ℝ → TangentBundle J M, Periodic P 1 ∧
      (∀ t, IsShadowBandAt I p P t) ∧ ∀ t, p (P t).proj = Γ (a, t))
    {P₀ P₁ : ℝ → TangentBundle J M} (hper₀ : Periodic P₀ 1) (hper₁ : Periodic P₁ 1)
    (h₀ : ∀ t, IsShadowBandAt I p P₀ t) (h₁ : ∀ t, IsShadowBandAt I p P₁ t)
    (hs₀ : ∀ t, p (P₀ t).proj = Γ (0, t)) (hs₁ : ∀ t, p (P₁ t).proj = Γ (1, t)) {m n : ℤ}
    (hm : framingTurn I w p P₀ 0 1 = m) (hn : framingTurn I w p P₁ 0 1 = n) : Even (m - n) := by
  have hp := hps.isLineFibred
  choose P hPper hP hPs using hlift
  let f : Icc (0 : ℝ) 1 → ℂ := fun a =>
    (Circle.exp (Real.pi * framingTurn I w p (P a a.2) 0 1) : ℂ)
  -- near every parameter the phases of all bands over the loops are one product of signs
  have hloc : ∀ a₀ ∈ Icc (0 : ℝ) 1, ∃ c : ℂ, ∀ᶠ a in 𝓝[Icc (0 : ℝ) 1] a₀,
      ∀ Q : ℝ → TangentBundle J M, Periodic Q 1 → (∀ t, IsShadowBandAt I p Q t) →
        (∀ t, p (Q t).proj = Γ (a, t)) →
          (Circle.exp (Real.pi * framingTurn I w p Q 0 1) : ℂ) = c := by
    intro a₀ ha₀
    have hend : Γ (a₀, 1) = Γ (a₀, 0) := by
      rw [← hPs a₀ ha₀ 1, ← hPs a₀ ha₀ 0]
      simpa using congrArg (fun z : TangentBundle J M => p z.proj) (hPper a₀ ha₀ 0)
    have hwin : ∀ u : Icc (0 : ℝ) 1, ∃ W : FibreWindow I o p, W.base 0 = Γ (a₀, (u : ℝ)) :=
      fun u => by
        obtain ⟨W, hW, -⟩ := exists_fibreWindow hE o hps (hint (a₀, u)) univ_mem
        exact ⟨W, hW⟩
    choose Wc hWc using hwin
    have hcov : ∀ u : Icc (0 : ℝ) 1,
        IsOpen {v : Icc (0 : ℝ) 1 | Γ (a₀, (v : ℝ)) ∈ range (Wc u).base} := fun u =>
      ((Wc u).isSurfaceWindow.isOpen_range hE).preimage
        (hΓ.comp (continuous_const.prodMk continuous_subtype_val))
    obtain ⟨t, ht0, htm, ⟨N, hN⟩, hti⟩ := exists_monotone_Icc_subset_open_cover_Icc zero_le_one
      hcov fun v _ => mem_iUnion.2 ⟨v, ⟨0, hWc v⟩⟩
    choose i hi using hti
    let W : ℕ → FibreWindow I o p := fun k => Wc (i (if k < N then k else 0))
    have h0 : (t 0 : ℝ) = 0 := ht0
    have h1 : (t N : ℝ) = 1 := hN N le_rfl
    have hN0 : 0 < N := Nat.pos_of_ne_zero fun h => by
      subst h
      linarith
    have hpiece : ∀ k < N, ∀ u ∈ Icc (t k : ℝ) (t (k + 1)), Γ (a₀, u) ∈ range (W k).base :=
      fun k hk u hu => by
        have hmem : u ∈ Icc (0 : ℝ) 1 := ⟨(t k).2.1.trans hu.1, hu.2.trans (t (k + 1)).2.2⟩
        have := hi k (show (⟨u, hmem⟩ : Icc (0 : ℝ) 1) ∈ Icc (t k) (t (k + 1)) from hu)
        simpa [W, hk] using this
    have hnext : ∀ k < N, Γ (a₀, (t (k + 1) : ℝ)) ∈ range (W (k + 1)).base := fun k hk => by
      rcases (Nat.succ_le_of_lt hk).lt_or_eq with h | h
      · exact hpiece _ h _ ⟨le_rfl, htm (Nat.le_succ _)⟩
      · change k + 1 = N at h
        have := hpiece 0 hN0 (t 0) ⟨le_rfl, htm (Nat.le_succ _)⟩
        rw [h0] at this
        rw [h, h1, hend]
        simpa [W, hN0] using this
    have hev : ∀ᶠ a in 𝓝 a₀, ∀ k < N, (∀ u ∈ Icc (t k : ℝ) (t (k + 1)),
        Γ (a, u) ∈ range (W k).base) ∧ (W k).fibreSign (W (k + 1)) (Γ (a, (t (k + 1) : ℝ))) =
          (W k).fibreSign (W (k + 1)) (Γ (a₀, (t (k + 1) : ℝ))) :=
      (Set.finite_lt_nat N).eventually_all.2 fun k hk =>
        (isCompact_Icc.eventually_forall_of_forall_eventually fun u hu =>
          hΓ.continuousAt.eventually_mem
            (((W k).isSurfaceWindow.isOpen_range hE).mem_nhds (hpiece k hk u hu))).and
        ((hΓ.comp (continuous_id.prodMk continuous_const)).continuousAt.eventually
          ((W k).eventually_fibreSign_eq (W (k + 1)) hp hE
            (hpiece k hk _ ⟨htm (Nat.le_succ _), le_rfl⟩) (hnext k hk)))
    refine ⟨∏ k ∈ Finset.range N, ((W k).fibreSign (W (k + 1)) (Γ (a₀, (t (k + 1) : ℝ))) : ℂ),
      ?_⟩
    filter_upwards [nhdsWithin_le_nhds hev] with a ha Q hQper hQ hQs
    have key := exp_pi_mul_framingTurn_eq_prod (w := w) hp hQper hQ (t := fun k => (t k : ℝ))
      (fun k l h => htm h) (show (t N : ℝ) = t 0 + 1 by rw [h0, h1, zero_add]) (W := W)
      (show W N = W 0 by simp [W, hN0]) fun k hk u hu => hQs u ▸ (ha k hk).1 u hu
    simp only [h0, h1] at key
    refine key.trans (Finset.prod_congr rfl fun k hk => ?_)
    rw [hQs, (ha k (Finset.mem_range.1 hk)).2]
  have hconst : IsLocallyConstant f := (IsLocallyConstant.iff_eventually_eq f).2 fun a => by
    obtain ⟨c, hc⟩ := hloc a a.2
    have hfa : f a = c := hc.self_of_nhdsWithin a.2 _ (hPper _ _) (hP _ _) (hPs _ _)
    rw [nhdsWithin_eq_map_subtype_coe a.2, eventually_map] at hc
    filter_upwards [hc] with b hb
    rw [hfa]
    exact hb _ (hPper _ _) (hP _ _) (hPs _ _)
  have : PreconnectedSpace (Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  have hend : ∀ (a : Icc (0 : ℝ) 1) (Q : ℝ → TangentBundle J M), Periodic Q 1 →
      (∀ t, IsShadowBandAt I p Q t) → (∀ t, p (Q t).proj = Γ ((a : ℝ), t)) →
        (Circle.exp (Real.pi * framingTurn I w p Q 0 1) : ℂ) = f a := fun a Q hQper hQ hQs => by
    obtain ⟨c, hc⟩ := hloc a a.2
    rw [hc.self_of_nhdsWithin a.2 _ hQper hQ hQs,
      show f a = c from hc.self_of_nhdsWithin a.2 _ (hPper _ _) (hP _ _) (hPs _ _)]
  refine even_sub_of_exp_pi_eq (Subtype.ext ?_)
  rw [← hm, ← hn, hend ⟨0, left_mem_Icc.2 zero_le_one⟩ P₀ hper₀ h₀ hs₀,
    hend ⟨1, right_mem_Icc.2 zero_le_one⟩ P₁ hper₁ h₁ hs₁]
  exact hconst.apply_eq_of_preconnectedSpace _ _

/-- Every immersed simple closed loop of interior points of the surface carries a closed band. -/
theorem exists_band_over (hE : finrank ℝ E = 2) [T2Space M]
    (hps : IsIntervalBundleWithZeroSection I J p s) (γ : SimpleClosedCurve I F) :
    ∃ P : ℝ → TangentBundle J M, Periodic P 1 ∧ (∀ t, IsShadowBandAt I p P t) ∧
      ∀ t, p (P t).proj = γ t := by
  have hp := hps.isLineFibred
  have hps' := hps
  obtain ⟨hpc, hs, hsec, -⟩ := hps'
  let Φ : Fin 1 → ℝ × ℝ → TangentBundle J M := fun _ q => ⟨s (γ q.2), 0⟩
  have hΦ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) J.tangent ∞ (Φ i) := fun _ =>
    (contMDiff_zeroSection ℝ (TangentSpace J : M → Type _)).comp
      (hs.comp (γ.contMDiff_toFun.comp contDiff_snd.contMDiff))
  have hper : ∀ i r, Periodic (fun t => Φ i (r, t)) 1 := fun _ _ t =>
    congrArg (fun x : F => (⟨s x, 0⟩ : TangentBundle J M)) (γ.periodic t)
  have hvel : ∀ t, differential J I p (s (γ t)) (curveVelocity J (fun v => s (γ v)) t) =
      mfderiv 𝓘(ℝ) I γ.toFun t (1 : ℝ) := fun t => by
    have hc := mfderiv_comp (I := 𝓘(ℝ)) (I' := J) (I'' := I) (f := fun v => s (γ v))
      (g := p) t (hpc.mdifferentiableAt (by simp))
      ((hs.comp γ.contMDiff_toFun).mdifferentiableAt (by simp))
    rw [show p ∘ (fun v => s (γ v)) = γ.toFun from funext fun v => hsec _] at hc
    exact (congrArg (fun l => l (1 : ℝ)) hc).symm
  have hemb : ∀ i t, IsEmbeddedAt J Φ (i, (0 : ℝ), t) := fun i t => by
    refine ⟨fun h0 => γ.immersion t ((hvel t).symm.trans ?_), fun j u eq =>
      ⟨Subsingleton.elim _ _, γ.injective_mod t u ?_⟩⟩
    · exact (congrArg (differential J I p _) h0).trans (map_zero _)
    · exact (hsec _).symm.trans ((congrArg p eq).trans (hsec _))
  obtain ⟨L, e, he⟩ := exists_isMemberAt
    (show finrank ℝ E' = 3 by rw [hps.finrank_eq (γ 0), hE]) hΦ hper (s := 0) hemb
  refine ⟨L.band (e.symm 0), L.isFramedLinkBand.periodic _, fun t => ?_, fun t => ?_⟩
  · refine isShadowBandAt_band hpc fun h0 => γ.immersion t ((hvel t).symm.trans ?_)
    rw [shadowVelocity_eq_differential hpc] at h0
    rw [show L.curve (e.symm 0) = fun v => s (γ v) from funext fun v => by rw [he]] at h0
    exact h0
  · show p (L.curve (e.symm 0) t) = γ t
    rw [he]
    exact hsec _

/-- A component over a window makes an even number of half turns. -/
theorem even_round_of_mem_window (hp : IsLineFibred I J p) {w : TurnForms o}
    {L : FramedLink J M} {i : Fin L.numComponents} (h : ∀ t, L.shadowVelocity I p i t ≠ 0)
    (W : FibreWindow I o p) (hW : ∀ t, p (L.curve i t) ∈ range W.base) :
    Even (round (framingTurn I w p (L.band i) 0 1)) :=
  even_framingTurn_of_mem_window hp (L.isFramedLinkBand.periodic i)
    (fun t => isShadowBandAt_band hp.contMDiff (h t)) W hW (framingTurn_band_eq_round hp h).symm

end Skein

end Canon
