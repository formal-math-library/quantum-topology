import Canon.Other.Proofs.Lemmas.Skein.Homotopy.GeneralPosition

/-!
# Families of closed curves in general position

Generality is an open condition on compact sets of parameters. So finitely many small pushes make
a family of closed curves general on a compact set of parameters, without moving it on a given
closed set, without losing generality where it was general, and by homotopies.
-/

noncomputable section

open Set Filter Bundle Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}

omit [IsManifold I ∞ M] in
/-- The velocity of a periodic curve is periodic. -/
lemma curveVelocity_add_intCast {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) I ∞ γ) (hper : Periodic γ 1)
    (t : ℝ) (k : ℤ) :
    (curveVelocity I γ (t + k) : E) = curveVelocity I γ t := by
  have he : γ = γ ∘ fun u => u + (k : ℝ) := funext fun u => by
    simpa using ((hper.int_mul k) u).symm
  conv_rhs => rw [he, curveVelocity_comp (h := fun u : ℝ => u + (k : ℝ))
    ((hγ _).mdifferentiableAt (by simp)) (by fun_prop)]
  rw [deriv_add_const, deriv_id'', one_smul]

/-- A smooth family of curves of framed points has smooth members. -/
lemma contMDiff_slice {Φ : ℝ × ℝ → TangentBundle I M}
    (hΦ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ Φ) (s : ℝ) :
    ContMDiff 𝓘(ℝ) I ∞ fun u => (Φ (s, u)).proj :=
  (Bundle.contMDiff_proj (IB := I) (TangentSpace I : M → Type _)).comp
    (hΦ.comp (f := fun u => (s, u)) (contDiff_const.prodMk contDiff_id).contMDiff)

/-- Regularity of a coincidence only depends on the second parameter up to the period. -/
lemma IsRegularPair.add_intCast {Φ Ψ : ℝ × ℝ → TangentBundle I M}
    (hΨ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ Ψ) (hper : ∀ s, Periodic (fun t => Ψ (s, t)) 1)
    {s t u : ℝ} (h : IsRegularPair I Φ Ψ (s, t, u)) (k : ℤ) :
    IsRegularPair I Φ Ψ (s, t, u + k) := by
  have he : ∀ s', (Ψ (s', u + k)).proj = (Ψ (s', u)).proj := fun s' => by
    simpa using congrArg TotalSpace.proj (((hper s').int_mul k) u)
  intro hhit
  obtain ⟨h1, h2⟩ := h (hhit.trans (he s))
  have e1 : (curveVelocity I (fun s' => (Ψ (s', u + k)).proj) s : E) =
      curveVelocity I (fun s' => (Ψ (s', u)).proj) s := by
    rw [show (fun s' => (Ψ (s', u + k)).proj) = fun s' => (Ψ (s', u)).proj from funext he]
  have e2 := curveVelocity_add_intCast (I := I) (contMDiff_slice hΨ s)
    (fun t => congrArg TotalSpace.proj (hper s t)) u k
  exact ⟨h1, by simpa only [e1, e2] using h2⟩

omit [IsManifold I ∞ M] in
private lemma linearIndependent_sub_swap {a a' b b' : E}
    (h : LinearIndependent ℝ ![a - a', b, b']) : LinearIndependent ℝ ![a' - a, b', b] := by
  refine Fintype.linearIndependent_iff.2 fun g hg => ?_
  have := Fintype.linearIndependent_iff.1 h ![-g 0, g 2, g 1] (by
    rw [← hg, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    module)
  intro i; fin_cases i
  exacts [by simpa using this 0, this 2, this 1]

omit [IsManifold I ∞ M] in
/-- A coincidence is regular from either side. -/
lemma IsRegularPair.symm {Φ Ψ : ℝ × ℝ → TangentBundle I M} {s t u : ℝ}
    (h : IsRegularPair I Φ Ψ (s, t, u)) : IsRegularPair I Ψ Φ (s, u, t) := by
  intro hhit
  obtain ⟨h1, h2⟩ := h hhit.symm
  exact ⟨hhit ▸ h1, linearIndependent_sub_swap h2⟩

variable [FiniteDimensional ℝ E] [T2Space M]

section Open

variable {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] {U : Set Θ}
  {G : Fin n → Θ × ℝ × ℝ → TangentBundle I M} {θ₀ : Θ} (hU : IsOpen U)
  (hG : ∀ i, ContMDiffOn 𝓘(ℝ, Θ × ℝ × ℝ) I.tangent ∞ (G i) (U ×ˢ univ))
  (hper : ∀ i, ∀ θ ∈ U, ∀ s, Periodic (fun t => G i (θ, s, t)) 1) (h0 : θ₀ ∈ U)

include hU hG hper h0 in
/-- Immersion, and any condition on the coincidences that is open at each of the parameters, hold
nearby for all partners as soon as they hold at one parameter. -/
private lemma eventually_partners {i : Fin n} {s t : ℝ}
    (himm : curveVelocity I (fun u => (G i (θ₀, s, u)).proj) t ≠ 0)
    {Q : Θ → Fin n → ℝ × ℝ × ℝ → Prop}
    (hQper : ∀ θ ∈ U, ∀ j s t u (k : ℤ), Q θ j (s, t, u) → Q θ j (s, t, u + k))
    (hQ : ∀ j u, (G i (θ₀, s, t)).proj = (G j (θ₀, s, u)).proj →
      ¬(i = j ∧ ∃ k : ℤ, u = t + k) → ∀ᶠ z in 𝓝 (θ₀, s, t, u), Q z.1 j z.2) :
    ∀ᶠ r in 𝓝 (θ₀, s, t), curveVelocity I (fun u => (G i (r.1, r.2.1, u)).proj) r.2.2 ≠ 0 ∧
      ∀ j u, (G i r).proj = (G j (r.1, r.2.1, u)).proj →
        (i = j ∧ ∃ k : ℤ, u = r.2.2 + k) ∨ Q r.1 j (r.2.1, r.2.2, u) := by
  -- the curves as families with the time as a parameter
  let K : Fin n → (Θ × ℝ) × ℝ → TangentBundle I M := fun j r => G j (r.1.1, r.1.2, r.2)
  have hK : ∀ j, ContMDiffOn 𝓘(ℝ, (Θ × ℝ) × ℝ) I.tangent ∞ (K j) ((U ×ˢ univ) ×ˢ univ) :=
    fun j => (hG j).comp ((contDiff_fst.comp contDiff_fst).prodMk
      ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)).contMDiff.contMDiffOn
      fun r hr => ⟨hr.1.1, trivial⟩
  have hU' : IsOpen (U ×ˢ (univ : Set ℝ)) := hU.prod isOpen_univ
  have hloc := eventually_locally_injective hU' (hK i) (θ₀ := (θ₀, s)) ⟨h0, trivial⟩ (t₀ := t) himm
  set x := (G i (θ₀, s, t)).proj
  have hx : x ∈ (extChartAt I x).source := mem_extChartAt_source x
  have hKat : ∀ θ ∈ U, ∀ (s t : ℝ) (j : Fin n),
      ContMDiffAt 𝓘(ℝ, (Θ × ℝ) × ℝ) I.tangent ∞ (K j) ((θ, s), t) := fun θ hθ s t j =>
    (hK j).contMDiffAt ((hU'.prod isOpen_univ).mem_nhds ⟨⟨hθ, trivial⟩, trivial⟩)
  have hsl : ∀ r : Θ × ℝ × ℝ, r.1 ∈ U → (G i r).proj ∈ (extChartAt I x).source →
      mfderiv I 𝓘(ℝ, E) (extChartAt I x) (G i r).proj
          (curveVelocity I (fun u => (G i (r.1, r.2.1, u)).proj) r.2.2) =
        fderiv ℝ (fun r' => (tangentCoord I x (K i r')).1) ((r.1, r.2.1), r.2.2) (0, 1) :=
    fun r hr hx' => mfderiv_extChartAt_curveVelocity_comp (G := K i)
      (γ := fun u => ((r.1, r.2.1), u)) (r := r.2.2) (hKat r.1 hr _ _ i)
      (hasDerivAt_slice (r.1, r.2.1) r.2.2) hx'
  have hc : ContinuousAt (fun r : Θ × ℝ × ℝ =>
      fderiv ℝ (fun r' => (tangentCoord I x (K i r')).1) ((r.1, r.2.1), r.2.2) (0, 1))
      (θ₀, s, t) :=
    (continuousAt_timeDeriv (hKat θ₀ h0 s t i) hx).comp_of_eq
      (f := fun r : Θ × ℝ × ℝ => ((r.1, r.2.1), r.2.2)) (by fun_prop) rfl
  have hc0 : fderiv ℝ (fun r' => (tangentCoord I x (K i r')).1) ((θ₀, s), t) (0, 1) ≠ 0 := by
    rw [← hsl (θ₀, s, t) h0 hx]
    intro he
    exact himm (injective_mfderiv_extChartAt hx (he.trans (map_zero _).symm))
  have hi : ContinuousAt (fun r : Θ × ℝ × ℝ => (G i r).proj) (θ₀, s, t) :=
    (contMDiffAt_proj_comp ((hG i).contMDiffAt ((hU.prod isOpen_univ).mem_nhds
      ⟨h0, trivial⟩))).continuousAt
  have himm' : ∀ᶠ r in 𝓝 (θ₀, s, t),
      curveVelocity I (fun u => (G i (r.1, r.2.1, u)).proj) r.2.2 ≠ 0 := by
    filter_upwards [continuous_fst.continuousAt.eventually_mem (hU.mem_nhds h0),
      hi.preimage_mem_nhds ((isOpen_extChartAt_source x).mem_nhds hx), hc.eventually_ne hc0]
      with r hr hr1 hr2 he
    exact hr2 ((hsl r hr hr1).symm.trans ((congrArg _ he).trans (map_zero _)))
  have hpair : ∀ j, ∀ᶠ r in 𝓝 (θ₀, s, t), ∀ u ∈ Icc (0 : ℝ) 1,
      (G i r).proj = (G j (r.1, r.2.1, u)).proj →
        (i = j ∧ ∃ k : ℤ, u = r.2.2 + k) ∨ Q r.1 j (r.2.1, r.2.2, u) := by
    intro j
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun u _ => ?_
    by_cases hhit : (G i (θ₀, s, t)).proj = (G j (θ₀, s, u)).proj
    · by_cases hsame : i = j ∧ ∃ k : ℤ, u = t + k
      · obtain ⟨rfl, k, rfl⟩ := hsame
        have hl : Continuous fun z : (Θ × ℝ × ℝ) × ℝ =>
            ((z.1.1, z.1.2.1), z.1.2.2, z.2 - k) := by fun_prop
        filter_upwards [(hl.tendsto' ((θ₀, s, t), t + k) ((θ₀, s), t, t) (by simp)).eventually
            hloc, (continuous_fst.comp continuous_fst).continuousAt.eventually_mem
              (hU.mem_nhds h0)] with z hz hzU hh
        refine .inl ⟨rfl, k, ?_⟩
        have e : (G i (z.1.1, z.1.2.1, z.2 - k)).proj = (G i (z.1.1, z.1.2.1, z.2)).proj := by
          simpa using congrArg TotalSpace.proj
            ((((hper i z.1.1 hzU z.1.2.1).int_mul k) (z.2 - k)).symm)
        linarith [hz (hh.trans e.symm)]
      · have hl : Continuous fun z : (Θ × ℝ × ℝ) × ℝ => (z.1.1, z.1.2.1, z.1.2.2, z.2) := by
          fun_prop
        filter_upwards [(hl.tendsto' ((θ₀, s, t), u) (θ₀, s, t, u) rfl).eventually
          (hQ j u hhit hsame)] with z hz _
        exact .inr hz
    · have hcont : ContinuousAt (fun z : (Θ × ℝ × ℝ) × ℝ =>
          ((G i z.1).proj, (G j (z.1.1, z.1.2.1, z.2)).proj)) ((θ₀, s, t), u) := by
        refine ContinuousAt.prodMk (hi.comp_of_eq (f := fun z : (Θ × ℝ × ℝ) × ℝ => z.1)
          (by fun_prop) rfl) ?_
        exact ((contMDiffAt_proj_comp ((hG j).contMDiffAt ((hU.prod isOpen_univ).mem_nhds
          (show (θ₀, s, u) ∈ _ from ⟨h0, trivial⟩)))).continuousAt).comp_of_eq
          (f := fun z : (Θ × ℝ × ℝ) × ℝ => (z.1.1, z.1.2.1, z.2)) (by fun_prop) rfl
      filter_upwards [hcont.eventually_mem (isClosed_diagonal.isOpen_compl.mem_nhds hhit)]
        with z hz hh using absurd hh hz
  filter_upwards [himm', eventually_all.2 hpair,
    continuous_fst.continuousAt.eventually_mem (hU.mem_nhds h0)] with r h1 h2 hrU
  refine ⟨h1, fun j u hhit => ?_⟩
  have e : (G j (r.1, r.2.1, Int.fract u)).proj = (G j (r.1, r.2.1, u)).proj := by
    have := ((hper j r.1 hrU r.2.1).int_mul ⌊u⌋) (Int.fract u)
    simp only [mul_one, Int.fract_add_floor] at this
    rw [this]
  rcases h2 j (Int.fract u) ⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩ (hhit.trans e.symm)
    with ⟨hij, k, hk⟩ | hq
  · refine .inl ⟨hij, k + ⌊u⌋, ?_⟩
    have : (Int.fract u : ℝ) = u - ⌊u⌋ := rfl
    push_cast
    linarith
  · exact .inr (by simpa using hQper r.1 hrU j r.2.1 r.2.2 (Int.fract u) ⌊u⌋ hq)

include hU hG hper h0 in
/-- A general parameter stays general when the family and the parameter change slightly. -/
lemma eventually_isGeneralAt {i : Fin n} {p : ℝ × ℝ}
    (h : IsGeneralAt I (fun i p => G i (θ₀, p)) (i, p)) :
    ∀ᶠ r in 𝓝 (θ₀, p), IsGeneralAt I (fun i p => G i (r.1, p)) (i, r.2) :=
  eventually_partners (Q := fun θ j q => IsRegularPair I (fun p => G i (θ, p))
      (fun p => G j (θ, p)) q) hU hG hper h0 h.1
    (fun θ hθ j _ _ _ k hq => hq.add_intCast ((hG j).comp_contMDiff
      (contDiff_const.prodMk contDiff_id).contMDiff fun _ => ⟨hθ, trivial⟩) (hper j θ hθ) k)
    fun j u e hne => eventually_isRegularPair hU (hG i) (hG j) h0
      (q := (p.1, p.2, u)) ((h.2 j u e).resolve_left hne)

include hU hG hper h0 in
/-- An embedded parameter stays embedded when the family and the parameter change slightly. -/
lemma eventually_isEmbeddedAt {i : Fin n} {p : ℝ × ℝ}
    (h : IsEmbeddedAt I (fun i p => G i (θ₀, p)) (i, p)) :
    ∀ᶠ r in 𝓝 (θ₀, p), IsEmbeddedAt I (fun i p => G i (r.1, p)) (i, r.2) :=
  (eventually_partners (Q := fun _ _ _ => False) hU hG hper h0 h.1 (fun _ _ _ _ _ _ _ hq => hq)
    fun j u e hne => absurd (h.2 j u e) hne).mono
      fun _ hr => ⟨hr.1, fun j u e => (hr.2 j u e).resolve_right id⟩

end Open

/-- A family of closed curves becomes general on a compact set of parameters by a homotopy that
fixes a given closed set, keeps the parameters that are general and, at one given time, those that
are embedded, and keeps a property that such homotopies keep; at that time the parameters of the
compact set become embedded. -/
theorem exists_general_family (hE : Module.finrank ℝ E = 3)
    {Φ : Fin n → ℝ × ℝ → TangentBundle I M} (hΦ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (Φ i))
    (hper : ∀ i s, Periodic (fun t => Φ i (s, t)) 1) {D C : Set (Fin n × ℝ × ℝ)} (hD : IsCompact D)
    (hgen : ∀ x ∈ D, IsGeneralAt I Φ x) {D' : Set (Fin n × ℝ × ℝ)} (hD' : IsCompact D') {s₀ : ℝ}
    (hemb : ∀ x ∈ D', x.2.1 = s₀ → IsEmbeddedAt I Φ x) (hC : IsCompact C) {F : Fin n → Set (ℝ × ℝ)}
    (hF : ∀ i, IsClosed (F i)) (hFper : ∀ i p (k : ℤ), p ∈ F i → (p.1, p.2 + k) ∈ F i)
    (hCF : ∀ x ∈ C, x.2 ∉ F x.1) {P : (Fin n → ℝ × ℝ → TangentBundle I M) → Prop} (hP : P Φ)
    (hPstep : ∀ (Φ₀ Φ₁ : Fin n → ℝ × ℝ → TangentBundle I M) (G : Fin n → C(ℝ × ℝ × ℝ, M)),
      (∀ i l s, Periodic (fun t => G i (l, s, t)) 1) → (∀ i p, G i (0, p) = (Φ₀ i p).proj) →
      (∀ i p, G i (1, p) = (Φ₁ i p).proj) →
      (∀ i l, ∀ p ∈ F i, G i (l, p) = (Φ₀ i p).proj) → P Φ₀ → P Φ₁) :
    ∃ Ψ : Fin n → ℝ × ℝ → TangentBundle I M, (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (Ψ i)) ∧
      (∀ i s, Periodic (fun t => Ψ i (s, t)) 1) ∧ (∀ i, ∀ p ∈ F i, Ψ i p = Φ i p) ∧ P Ψ ∧
      (∀ x ∈ D ∪ C, IsGeneralAt I Ψ x) ∧
      ∀ x ∈ D' ∪ C, x.2.1 = s₀ → IsEmbeddedAt I Ψ x := by
  classical
  have hspot : ∀ x : C, ∃ (W : PushWindow I M) (r : ℝ), 0 < r ∧ 2 * r ≤ 1 / 4 ∧
      ∀ p ∈ periodicSquare x.1.2.1 x.1.2.2 (2 * r),
        (Φ x.1.1 p).proj ∈ W.dom ∧ p ∉ F x.1.1 := by
    rintro ⟨⟨i, a, b⟩, hx⟩
    obtain ⟨W, hW⟩ := exists_pushWindow (I := I) (Φ i (a, b)).proj
    have hopen : IsOpen ({p | (Φ i p).proj ∈ W.dom} ∩ (F i)ᶜ) :=
      (W.isOpen_dom.preimage ((FiberBundle.continuous_proj E _).comp (hΦ i).continuous)).inter
        (hF i).isOpen_compl
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
      (hopen.mem_nhds ⟨show (Φ i (a, b)).proj ∈ W.dom from hW ▸ W.centre_mem_dom, hCF _ hx⟩)
    refine ⟨W, min δ (1 / 4) / 4, by positivity, by linarith [min_le_right δ (1 / 4)],
      fun p hp => ?_⟩
    obtain ⟨m, hm⟩ := exists_int_dist_le hp
    obtain ⟨h1, h2⟩ := hball (show (p.1, p.2 - m) ∈ Metric.ball (a, b) δ from
      hm.trans_lt (by linarith [min_le_left δ (1 / 4)]))
    have e : Φ i (p.1, p.2 - m) = Φ i p := by
      simpa using (hper i p.1).sub_int_mul_eq (x := p.2) m
    refine ⟨e ▸ h1, fun hp' => h2 ?_⟩
    have := hFper i p (-m) hp'
    simpa [sub_eq_add_neg] using this
  choose W r hr0 hr hval using hspot
  let U : C → Set (Fin n × ℝ × ℝ) := fun x => {y | y.1 = x.1.1 ∧
    |y.2.1 - x.1.2.1| < r x / 2 ∧ |Real.sin (Real.pi * (y.2.2 - x.1.2.2))| < r x / 2}
  have hU : ∀ x, IsOpen (U x) := fun x =>
    ((isOpen_discrete {x.1.1}).preimage continuous_fst).inter
      ((isOpen_lt (f := fun y : Fin n × ℝ × ℝ => |y.2.1 - x.1.2.1|) (g := fun _ => r x / 2)
        (by fun_prop) continuous_const).inter (isOpen_lt
        (f := fun y : Fin n × ℝ × ℝ => |Real.sin (Real.pi * (y.2.2 - x.1.2.2))|)
        (g := fun _ => r x / 2) (by fun_prop) continuous_const))
  obtain ⟨all, hall⟩ := hC.elim_finite_subcover U hU fun x hx => mem_iUnion.2
    ⟨⟨x, hx⟩, rfl, by simp [half_pos (hr0 ⟨x, hx⟩)], by simp [half_pos (hr0 ⟨x, hx⟩)]⟩
  let core : C → Set (Fin n × ℝ × ℝ) := fun x => C ∩ {y | y.1 = x.1.1 ∧
    y.2 ∈ periodicSquare x.1.2.1 x.1.2.2 (r x / 2)}
  have hcore : ∀ x, IsCompact (core x) := fun x => hC.inter_right
    ((isClosed_eq continuous_fst continuous_const).inter
      ((isClosed_periodicSquare _ _ _).preimage continuous_snd))
  obtain ⟨R, hR⟩ := (hC.image (f := fun x : Fin n × ℝ × ℝ => x.2.1) (by fun_prop)).isBounded
    |>.subset_closedBall 0
  set B : Set (ℝ × ℝ) := Icc (-(R + 1)) (R + 1) ×ˢ Icc (0 : ℝ) 1
  have hsq : ∀ (x : C) (p : ℝ × ℝ), p ∈ periodicSquare x.1.2.1 x.1.2.2 (2 * r x) →
      (p.1, Int.fract p.2) ∈ B ∩ periodicSquare x.1.2.1 x.1.2.2 (2 * r x) := by
    intro x p hp
    have h1 : |x.1.2.1| ≤ R := by simpa using hR (mem_image_of_mem _ x.2)
    have h2 := abs_le.1 h1
    have h3 := abs_le.1 hp.1
    refine ⟨⟨⟨by linarith [hr x], by linarith [hr x]⟩, Int.fract_nonneg _,
      (Int.fract_lt_one _).le⟩, hp.1, ?_⟩
    rw [show Real.pi * (Int.fract p.2 - x.1.2.2) =
        Real.pi * (p.2 - x.1.2.2) - ⌊p.2⌋ * Real.pi by rw [Int.fract]; ring,
      Real.sin_sub_int_mul_pi, abs_mul, abs_neg_one_zpow, one_mul]
    exact hp.2
  let O : Fin n → Set ((ℝ × ℝ) × M) := fun i => ⋂ x ∈ all,
    {y | x.1.1 = i → y.1 ∉ periodicSquare x.1.2.1 x.1.2.2 (2 * r x) ∨ y.2 ∈ (W x).dom}
  have hO : ∀ i, IsOpen (O i) := fun i => isOpen_biInter_finset fun x _ => by
    by_cases h : x.1.1 = i
    · simp only [h, true_implies]
      exact ((isClosed_periodicSquare _ _ _).isOpen_compl.preimage continuous_fst).union
        ((W x).isOpen_dom.preimage continuous_snd)
    · simp [h]
  suffices key : ∀ part ⊆ all, ∃ Ψ : Fin n → ℝ × ℝ → TangentBundle I M,
      (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (Ψ i)) ∧
      (∀ i s, Periodic (fun t => Ψ i (s, t)) 1) ∧ (∀ i, ∀ p ∈ F i, Ψ i p = Φ i p) ∧ P Ψ ∧
      (∀ i, ∀ p ∈ B, (p, (Ψ i p).proj) ∈ O i) ∧
      (∀ y ∈ D ∪ ⋃ x ∈ part, core x, IsGeneralAt I Ψ y) ∧
      ∀ y ∈ D' ∪ ⋃ x ∈ part, core x, y.2.1 = s₀ → IsEmbeddedAt I Ψ y by
    obtain ⟨Ψ, h1, h2, h3, h4, -, h5, h6⟩ := key all subset_rfl
    have hcov : ∀ y ∈ C, y ∈ ⋃ x ∈ all, core x := fun y hy => by
      obtain ⟨x, hx, hx'⟩ := mem_iUnion₂.1 (hall hy)
      exact mem_iUnion₂.2 ⟨x, hx, hy, hx'.1, hx'.2.1.le, hx'.2.2.le⟩
    exact ⟨Ψ, h1, h2, h3, h4, fun y hy => h5 y (hy.imp_right (hcov y)),
      fun y hy => h6 y (hy.imp_right (hcov y))⟩
  intro part
  induction part using Finset.induction_on with
  | empty =>
    refine fun _ => ⟨Φ, hΦ, hper, fun _ _ _ => rfl, hP, fun i p _ => mem_iInter₂.2 fun x _ hi =>
      ?_, by simpa using hgen, by simpa using hemb⟩
    by_cases hp : p ∈ periodicSquare x.1.2.1 x.1.2.2 (2 * r x)
    exacts [.inr (hi ▸ (hval x p hp).1), .inl hp]
  | insert x part _ ih =>
    intro hsub
    obtain ⟨hx, hpart⟩ := Finset.insert_subset_iff.1 hsub
    obtain ⟨Ψ, hΨ, hΨper, hΨF, hΨP, hΨO, hΨgen, hΨemb⟩ := ih hpart
    set i₀ := x.1.1
    set a := x.1.2.2
    set β : ℝ × ℝ → ℝ := squareBump x.1.2.1 a (r x) (hr0 x)
    have hts := tsupport_squareBump_subset (a := x.1.2.1) (b := a) (hr0 x)
    have hdom : ∀ p ∈ tsupport β, (Ψ i₀ p).proj ∈ (W x).dom := fun p hp => by
      obtain ⟨hB, hps⟩ := hsq x p (hts hp)
      have e : Ψ i₀ (p.1, Int.fract p.2) = Ψ i₀ p := by
        have := (hΨper i₀ p.1).sub_int_mul_eq (x := p.2) ⌊p.2⌋
        rw [mul_one] at this
        rw [Int.fract]
        exact this
      exact e ▸ (mem_iInter₂.1 (hΨO i₀ _ hB) x hx rfl).resolve_left (not_not.2 hps)
    have hβF : ∀ p ∈ F i₀, β p = 0 := fun p hp => by
      by_contra h
      exact (hval x p (hts (subset_closure h))).2 hp
    have hβ : ContDiff ℝ ∞ β := contDiff_squareBump (hr0 x)
    have hβ01 : ∀ p, β p ∈ Icc (0 : ℝ) 1 := fun p => squareBump_mem_Icc (hr0 x) p
    let G : Fin n → (ℝ × E × E) × ℝ × ℝ → TangentBundle I M := fun i q =>
      if i = i₀ then familyPush I (W x) β a (Ψ i₀) q else Ψ i q.2
    have hGsm : ∀ i, ContMDiffOn 𝓘(ℝ, (ℝ × E × E) × ℝ × ℝ) I.tangent ∞ (G i)
        (pairParams (W x) ×ˢ univ) := fun i => by
      by_cases h : i = i₀
      · simpa only [G, h, if_true] using contMDiffOn_familyPush hβ01 hdom (hΨ i₀) hβ
      · simp only [G, h, if_false]
        exact ((hΨ i).comp contDiff_snd.contMDiff).contMDiffOn
    have hGper : ∀ i θ s, Periodic (fun t => G i (θ, s, t)) 1 := fun i θ s t => by
      have hB : β (s, t + 1) = β (s, t) := periodic_squareBump (hr0 x) s t
      have hS : phaseSin a (t + 1) = phaseSin a t := by
        simp [phaseSin, show 2 * Real.pi * (t + 1 - a) =
          2 * Real.pi * (t - a) + 2 * Real.pi by ring]
      have hPer : ∀ i, Ψ i (s, t + 1) = Ψ i (s, t) := fun i => hΨper i s t
      by_cases h : i = i₀
      · simp only [G, h, if_true, familyPush, pushed, hB, hS, hPer]
      · simp only [G, h, if_false, hPer]
    have hG0 : (fun i p => G i ((0 : ℝ × E × E), p)) = Ψ := by
      funext i p
      by_cases h : i = i₀
      · subst h; simp [G, familyPush_zero hdom]
      · simp [G, h]
    have hGF : ∀ i θ, ∀ p ∈ F i, G i (θ, p) = Ψ i p := fun i θ p hp => by
      by_cases h : i = i₀
      · subst h; simp [G, familyPush, pushed, hβF p hp]
      · simp [G, h]
    have hDpart : IsCompact (D ∪ ⋃ y ∈ part, core y) :=
      hD.union (part.isCompact_biUnion fun y _ => hcore y)
    have hkeep : ∀ᶠ θ in 𝓝 (0 : ℝ × E × E), ∀ y ∈ D ∪ ⋃ y ∈ part, core y,
        IsGeneralAt I (fun i p => G i (θ, p)) y := by
      refine hDpart.eventually_forall_of_forall_eventually fun y hy => ?_
      have hev := eventually_isGeneralAt (isOpen_pairParams (W x)) hGsm
        (fun i θ _ s => hGper i θ s) (zero_mem_pairParams (W x)) (i := y.1) (p := y.2)
        (by rw [hG0]; exact hΨgen y hy)
      have hl : Continuous fun z : (ℝ × E × E) × Fin n × ℝ × ℝ => (z.1, z.2.2) := by fun_prop
      filter_upwards [(hl.tendsto' (0, y) (0, y.2) rfl).eventually hev,
        (continuous_fst.comp continuous_snd).continuousAt.eventually_mem
          ((isOpen_discrete {y.1}).mem_nhds rfl)] with z hz hi
      have hi' : z.2.1 = y.1 := hi
      rw [show z.2 = (y.1, z.2.2) from Prod.ext hi' rfl]
      exact hz
    have hkeep' : ∀ᶠ θ in 𝓝 (0 : ℝ × E × E), ∀ y ∈ (D' ∪ ⋃ y ∈ part, core y) ∩ {y | y.2.1 = s₀},
        IsEmbeddedAt I (fun i p => G i (θ, p)) y := by
      refine ((hD'.union (part.isCompact_biUnion fun y _ => hcore y)).inter_right
        (isClosed_eq (by fun_prop) continuous_const)).eventually_forall_of_forall_eventually
        fun y hy => ?_
      have hev := eventually_isEmbeddedAt (isOpen_pairParams (W x)) hGsm
        (fun i θ _ s => hGper i θ s) (zero_mem_pairParams (W x)) (i := y.1) (p := y.2)
        (by rw [hG0]; exact hΨemb y hy.1 hy.2)
      have hl : Continuous fun z : (ℝ × E × E) × Fin n × ℝ × ℝ => (z.1, z.2.2) := by fun_prop
      filter_upwards [(hl.tendsto' (0, y) (0, y.2) rfl).eventually hev,
        (continuous_fst.comp continuous_snd).continuousAt.eventually_mem
          ((isOpen_discrete {y.1}).mem_nhds rfl)] with z hz hi
      have hi' : z.2.1 = y.1 := hi
      rw [show z.2 = (y.1, z.2.2) from Prod.ext hi' rfl]
      exact hz
    have hopen : ∀ᶠ θ in 𝓝 (0 : ℝ × E × E), ∀ i, ∀ p ∈ B, (p, (G i (θ, p)).proj) ∈ O i := by
      refine eventually_all.2 fun i =>
        (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually fun p hp => ?_
      exact (continuous_snd.continuousAt.prodMk (contMDiffAt_proj_comp ((hGsm i).contMDiffAt
        (((isOpen_pairParams (W x)).prod isOpen_univ).mem_nhds
          (show ((0 : ℝ × E × E), p) ∈ _ from ⟨zero_mem_pairParams (W x), trivial⟩)))).continuousAt)
        |>.eventually_mem ((hO i).mem_nhds
          (by rw [show G i (0, p) = Ψ i p from congrFun (congrFun hG0 i) p]; exact hΨO i p hp))
    obtain ⟨θ, ⟨⟨hθgen, hθemb⟩, hθO⟩, hθ, hnew⟩ := exists_familyPush_core (a := a) hE hΨ
      (i₀ := i₀) hβ hβ01
      hdom (hr x) (fun p hp => (hts (subset_closure hp)).2)
      (C := {p | |p.1 - x.1.2.1| < r x ∧ |Real.sin (Real.pi * (p.2 - a))| < r x})
      ((isOpen_lt (f := fun p : ℝ × ℝ => |p.1 - x.1.2.1|) (g := fun _ => r x) (by fun_prop)
        continuous_const).inter (isOpen_lt
        (f := fun p : ℝ × ℝ => |Real.sin (Real.pi * (p.2 - a))|) (g := fun _ => r x) (by fun_prop)
        continuous_const))
      (fun p hp => squareBump_eq_one _ ⟨hp.1.le, hp.2.le⟩) s₀
      (inter_mem (inter_mem hkeep hkeep') hopen)
    have hΨ'eq : update Ψ i₀ (fun p => familyPush I (W x) β a (Ψ i₀) (θ, p)) =
        fun i p => G i (θ, p) := by
      funext i p
      by_cases h : i = i₀
      · subst h; simp [G]
      · simp [G, h]
    rw [hΨ'eq] at hnew
    refine ⟨fun i p => G i (θ, p), fun i => (hGsm i).comp_contMDiff
      (contDiff_const.prodMk contDiff_id).contMDiff fun _ => ⟨hθ, trivial⟩, fun i s => hGper i θ s,
      fun i p hp => (hGF i θ p hp).trans (hΨF i p hp), ?_, hθO, fun y hy => ?_, fun y hy hys => ?_⟩
    · let sc : ℝ × ℝ × ℝ → ℝ × E × E := fun z => (projIcc (0 : ℝ) 1 zero_le_one z.1 : ℝ) • θ
      have hsc : ∀ z, sc z ∈ pairParams (W x) := fun z => by
        have := smul_mem_bandParams (θ := (θ.1, θ.2.1, θ.2.2, (0 : E))) hθ
          (projIcc (0 : ℝ) 1 zero_le_one z.1).2.1 (projIcc (0 : ℝ) 1 zero_le_one z.1).2.2
        simpa [pairParams, sc] using this
      let H : Fin n → C(ℝ × ℝ × ℝ, M) := fun i => ⟨fun z => (G i (sc z, z.2)).proj,
        (FiberBundle.continuous_proj E _).comp ((hGsm i).continuousOn.comp_continuous
          (by fun_prop) fun z => ⟨hsc z, trivial⟩)⟩
      refine hPstep Ψ _ H (fun i l s t => congrArg TotalSpace.proj (hGper i _ s t))
        (fun i p => ?_) (fun i p => ?_) (fun i l p hp => congrArg TotalSpace.proj (hGF i _ p hp))
        hΨP
      · simp [H, sc, ← congrFun (congrFun hG0 i) p]
      · simp [H, sc]
    · rcases hy with hy | hy
      · exact hθgen y (.inl hy)
      obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 hy
      rcases Finset.mem_insert.1 hz with rfl | hz
      · obtain ⟨-, h1, h2, h3⟩ := hyz
        rw [show y = (i₀, y.2) from Prod.ext h1 rfl]
        exact (hnew y.2
          ⟨h2.trans_lt (half_lt_self (hr0 _)), h3.trans_lt (half_lt_self (hr0 _))⟩).1
      · exact hθgen y (.inr (mem_iUnion₂.2 ⟨z, hz, hyz⟩))
    · rcases hy with hy | hy
      · exact hθemb y ⟨.inl hy, hys⟩
      obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 hy
      rcases Finset.mem_insert.1 hz with rfl | hz
      · obtain ⟨-, h1, h2, h3⟩ := hyz
        rw [show y = (i₀, y.2) from Prod.ext h1 rfl]
        exact (hnew y.2
          ⟨h2.trans_lt (half_lt_self (hr0 _)), h3.trans_lt (half_lt_self (hr0 _))⟩).2 hys
      · exact hθemb y ⟨.inr (mem_iUnion₂.2 ⟨z, hz, hyz⟩), hys⟩

end Canon.Skein
