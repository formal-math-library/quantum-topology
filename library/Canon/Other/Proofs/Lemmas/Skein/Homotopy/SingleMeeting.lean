import Canon.Other.Proofs.Lemmas.Skein.Homotopy.MemberClass
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.PairHits

/-!
# A single coincidence does not change the class

At a single regular coincidence of a family one of the two branches can be brought to rest without
creating others. The members on either side are then those of a crossing and of the switched
crossing, and so have the same class.
-/

noncomputable section

open Set Filter Bundle Function Module
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ}

omit [FiniteDimensional ℝ E] in
/-- Of two branches with transversal meeting one can be slowed down to rest with the meeting
staying transversal. -/
lemma exists_rest_branch (hE : finrank ℝ E = 3) {A B b b' : E}
    (h : LinearIndependent ℝ ![A - B, b, b']) :
    (∀ l ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ ![A - (1 - l) • B, b, b']) ∨
      ∀ l ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ ![B - (1 - l) • A, b', b] := by
  let Bs := basisOfLinearIndependentOfCardEqFinrank h (by simp [hE])
  have hBs : ∀ k, Bs.coord 0 (![A - B, b, b'] k) = if k = 0 then 1 else 0 := fun k => by
    rw [← coe_basisOfLinearIndependentOfCardEqFinrank h (by simp [hE]), Basis.coord_apply,
      Basis.repr_self, Finsupp.single_apply]
  set f := Bs.coord 0
  have h1 : f A - f B = 1 := by simpa using hBs 0
  have hb : f b = 0 := by simpa using hBs 1
  have hb' : f b' = 0 := by simpa using hBs 2
  have hne : ∀ {v c d : E}, f v ≠ 0 → f c = 0 → f d = 0 → LinearIndependent ℝ ![c, d] →
      LinearIndependent ℝ ![v, c, d] := fun {v c d} hv hc hd hcd => by
    refine Fintype.linearIndependent_iff.2 fun g hg => ?_
    rw [Fin.sum_univ_three] at hg
    have h0 := congrArg f hg
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, map_add, map_smul, map_zero, smul_eq_mul, hc, hd, mul_zero, add_zero,
      mul_eq_zero, hv, or_false] at h0 hg
    rw [h0, zero_smul, zero_add] at hg
    have := LinearIndependent.pair_iff.1 hcd _ _ hg
    intro i; fin_cases i
    exacts [h0, this.1, this.2]
  have hpair : LinearIndependent ℝ ![b, b'] := LinearIndependent.pair_iff.2 fun p q hpq => by
    have := Fintype.linearIndependent_iff.1 h ![0, p, q] (by simpa [Fin.sum_univ_three] using hpq)
    exact ⟨by simpa using this 1, by simpa using this 2⟩
  have hpair' : LinearIndependent ℝ ![b', b] := LinearIndependent.pair_iff.2 fun p q hpq =>
    (LinearIndependent.pair_iff.1 hpair q p (by rwa [add_comm] at hpq)).symm
  rcases lt_or_ge 0 (f A) with hA | hA
  · refine .inl fun l hl => hne ?_ hb hb' hpair
    simp only [map_sub, map_smul, smul_eq_mul]
    rcases hl.2.eq_or_lt with rfl | hl'
    · simpa using hA.ne'
    · nlinarith [hl.1]
  · refine .inr fun l hl => hne ?_ hb' hb hpair'
    simp only [map_sub, map_smul, smul_eq_mul]
    nlinarith [hl.1, hl.2]

omit [FiniteDimensional ℝ E] in
/-- A parameter stays general when it moves by a period. -/
lemma IsGeneralAt.add_intCast {Φ : Fin n → ℝ × ℝ → TangentBundle I M}
    (hΦ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (Φ i))
    (hper : ∀ i s, Periodic (fun t => Φ i (s, t)) 1) {i : Fin n} {s t : ℝ}
    (h : IsGeneralAt I Φ (i, s, t)) (k : ℤ) : IsGeneralAt I Φ (i, s, t + k) := by
  have e : Φ i (s, t + k) = Φ i (s, t) := by simpa using ((hper i s).int_mul k) t
  refine ⟨fun he => h.1 ?_, fun j u hu => ?_⟩
  · exact (curveVelocity_add_intCast (I := I) (contMDiff_slice (hΦ i) s)
      (fun t => congrArg TotalSpace.proj (hper i s t)) t k).symm.trans he
  · refine (h.2 j u (by simpa only [e] using hu)).imp (fun ⟨hij, m, hm⟩ => ⟨hij, m - k, ?_⟩)
      fun hr => (hr.symm.add_intCast (hΦ i) (hper i) k).symm
    simp only at hm ⊢
    push_cast
    linarith

variable [T2Space M] {o : ManifoldOrientation I M} {R : Type*} [CommRing R] {A : Rˣ}
  (hfree : ∀ (L L' : FramedLink I M) (e : Fin L.numComponents ≃ Fin L'.numComponents),
    (∀ i t, L'.curve (e i) t = L.curve i t) → SkeinModule.mk o R A L = SkeinModule.mk o R A L')
  (hcross : ∀ {Φ : Fin n → ℝ × ℝ → TangentBundle I M} {i₀ j₀ : Fin n} {s₀ t₀ u₀ ε r : ℝ},
    (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (Φ i)) →
    (∀ i s, Periodic (fun t => Φ i (s, t)) 1) → 0 < ε → 0 < r →
    (∀ i t, curveVelocity I (fun t => (Φ i (s₀, t)).proj) t ≠ 0) →
    (Φ i₀ (s₀, t₀)).proj = (Φ j₀ (s₀, u₀)).proj →
    (∀ s u, |s - s₀| ≤ ε → |u - u₀| < r → (Φ j₀ (s, u)).proj = (Φ j₀ (s₀, u)).proj) →
    IsRegularHit I (Φ i₀) (fun u => (Φ j₀ (s₀, u)).proj) (s₀, t₀, u₀) →
    (i₀ = j₀ → ∀ k : ℤ, u₀ ≠ t₀ + k) →
    (∀ i j s t u, |s - s₀| ≤ ε → (Φ i (s, t)).proj = (Φ j (s, u)).proj →
      (i = j ∧ ∃ k : ℤ, u = t + k) ∨ (s = s₀ ∧
        ((i = i₀ ∧ (∃ k : ℤ, t = t₀ + k) ∧ j = j₀ ∧ ∃ k : ℤ, u = u₀ + k) ∨
         (i = j₀ ∧ (∃ k : ℤ, t = u₀ + k) ∧ j = i₀ ∧ ∃ k : ℤ, u = t₀ + k)))) →
    ∃ c, c ≠ 0 ∧ |c| ≤ ε ∧ ∀ L L' : FramedLink I M, IsMemberAt Φ (s₀ + c) L →
      IsMemberAt Φ (s₀ - c) L' → SkeinModule.mk o R A L = SkeinModule.mk o R A L')

include hfree hcross in
/-- The case in which the second branch can be brought to rest. -/
private lemma mk_eq_of_single_pair_aux (hE : finrank ℝ E = 3)
    {Φ : Fin n → ℝ × ℝ → TangentBundle I M} (hΦ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (Φ i))
    (hper : ∀ i s, Periodic (fun t => Φ i (s, t)) 1) {a b s₀ t₀ u₀ : ℝ} (hs₀ : s₀ ∈ Ioo a b)
    (hgen : ∀ i, ∀ s ∈ Icc a b, ∀ t, IsGeneralAt I Φ (i, s, t)) {i₀ j₀ : Fin n}
    (hhit : IsPairHit Φ (i₀, j₀, s₀, t₀, u₀))
    (honly : ∀ i j s t u, s ∈ Icc a b → IsPairHit Φ (i, j, s, t, u) → s = s₀ ∧
      ((i = i₀ ∧ (∃ k : ℤ, t = t₀ + k) ∧ j = j₀ ∧ ∃ k : ℤ, u = u₀ + k) ∨
       (i = j₀ ∧ (∃ k : ℤ, t = u₀ + k) ∧ j = i₀ ∧ ∃ k : ℤ, u = t₀ + k)))
    (hli : ∀ l ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ (M := E)
      ![HSub.hSub (α := E) (β := E) (curveVelocity I (fun s => (Φ i₀ (s, t₀)).proj) s₀)
          ((1 - l) • (curveVelocity I (fun s => (Φ j₀ (s, u₀)).proj) s₀ : E)),
        curveVelocity I (fun t => (Φ i₀ (s₀, t)).proj) t₀,
        curveVelocity I (fun u => (Φ j₀ (s₀, u)).proj) u₀])
    {L L' : FramedLink I M} (hL : IsMemberAt Φ a L) (hL' : IsMemberAt Φ b L') :
    SkeinModule.mk o R A L = SkeinModule.mk o R A L' := by
  classical
  -- a bump that is one near the resting branch and zero near the moving one
  have hsin : i₀ = j₀ → Real.sin (Real.pi * (t₀ - u₀)) ≠ 0 := fun e h0 => by
    obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.1 h0
    refine hhit.2 ⟨e, -m, ?_⟩
    rw [mul_comm] at hm
    have := mul_left_cancel₀ Real.pi_ne_zero hm
    simp only
    push_cast
    linarith
  set r : ℝ := if i₀ = j₀ then |Real.sin (Real.pi * (t₀ - u₀))| / 4 else 1 / 8
  have hr : 0 < r := by
    by_cases h : i₀ = j₀ <;> simp [r, h]
    exact hsin h
  let χ : ℝ → ℝ := fun t => squareBump 0 u₀ r hr (0, t)
  have hχ01 : ∀ t, χ t ∈ Icc (0 : ℝ) 1 := fun t => squareBump_mem_Icc hr _
  have hχt₀ : i₀ = j₀ → χ t₀ = 0 := fun e => by
    by_contra h0
    have := (tsupport_squareBump_subset hr (subset_closure h0)).2
    simp only [r, e, if_true] at this
    linarith [abs_pos.2 (hsin e)]
  let G : Fin n → ℝ × ℝ × ℝ → TangentBundle I M := fun i q =>
    Φ i (if i = j₀ then s₀ + (q.2.1 - s₀) * (1 - q.1 * χ q.2.2) else q.2.1, q.2.2)
  have hGsm : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I.tangent ∞ (G i) (univ ×ˢ univ) := fun i => by
    refine ((hΦ i).comp (f := fun q : ℝ × ℝ × ℝ =>
      (if i = j₀ then s₀ + (q.2.1 - s₀) * (1 - q.1 * χ q.2.2) else q.2.1, q.2.2))
      (ContDiff.contMDiff ?_)).contMDiffOn
    refine ContDiff.prodMk ?_ (contDiff_snd.comp contDiff_snd)
    by_cases h : i = j₀ <;> simp only [h, if_true, if_false]
    · exact contDiff_const.add (((contDiff_fst.comp contDiff_snd).sub contDiff_const).mul
        (contDiff_const.sub (contDiff_fst.mul ((contDiff_squareBump hr).comp
          (contDiff_const.prodMk (contDiff_snd.comp contDiff_snd))))))
    · exact contDiff_fst.comp contDiff_snd
  have hGl : ∀ (i : Fin n) (l : ℝ), ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ fun p => G i (l, p) :=
    fun i l => (hGsm i).comp_contMDiff (contDiff_const.prodMk contDiff_id).contMDiff
      fun _ => ⟨trivial, trivial⟩
  have hGper : ∀ i (l s : ℝ), Periodic (fun t => G i (l, s, t)) 1 := fun i l s t => by
    have hB : χ (t + 1) = χ t := periodic_squareBump hr 0 t
    simp only [G, hB]
    exact hper i _ t
  have hG0 : ∀ i p, G i (0, p) = Φ i p := fun i p => by simp [G]
  have hGs : ∀ i l t, G i (l, s₀, t) = Φ i (s₀, t) := fun i l t => by simp [G]
  have hat : ∀ i l, (fun t => (G i (l, s₀, t)).proj) = fun t => (Φ i (s₀, t)).proj :=
    fun i l => funext fun t => congrArg _ (hGs i l t)
  have hregG : ∀ l ∈ Icc (0 : ℝ) 1,
      IsRegularPair I (fun p => G i₀ (l, p)) (fun p => G j₀ (l, p)) (s₀, t₀, u₀) := by
    intro l hl _
    obtain ⟨hint, -⟩ := (hgen i₀ s₀ (Ioo_subset_Icc_self hs₀) t₀).isRegularPair hhit hhit.1
    have ea : (fun s => (G i₀ (l, s, t₀)).proj) = fun s => (Φ i₀ (s, t₀)).proj := funext fun s => by
      by_cases h : i₀ = j₀ <;> simp [G, h, hχt₀]
    have hχu : χ u₀ = 1 := squareBump_eq_one hr ⟨by simp [hr.le], by simp [hr.le]⟩
    have eb : (fun s => (G j₀ (l, s, u₀)).proj) =
        (fun s => (Φ j₀ (s, u₀)).proj) ∘ fun s => s₀ + (s - s₀) * (1 - l) := funext fun s => by
      simp [G, hχu]
    refine ⟨(congrArg (fun p : TangentBundle I M => I.IsInteriorPoint p.proj) (hGs i₀ l t₀)).mpr
      hint, ?_⟩
    show LinearIndependent ℝ ![HSub.hSub (α := E) (β := E)
      (curveVelocity I (fun s => (G i₀ (l, s, t₀)).proj) s₀)
      (curveVelocity I (fun s => (G j₀ (l, s, u₀)).proj) s₀),
      (curveVelocity I (fun t => (G i₀ (l, s₀, t)).proj) t₀ : E),
      (curveVelocity I (fun t => (G j₀ (l, s₀, t)).proj) u₀ : E)]
    have hd : deriv (fun s => s₀ + (s - s₀) * (1 - l)) s₀ = 1 - l := by simp
    have hv : (curveVelocity I (fun s => (G j₀ (l, s, u₀)).proj) s₀ : E) =
        (1 - l) • (curveVelocity I (fun s => (Φ j₀ (s, u₀)).proj) s₀ : E) := by
      rw [eb, curveVelocity_comp (γ := fun s => (Φ j₀ (s, u₀)).proj)
        (h := fun s => s₀ + (s - s₀) * (1 - l))
        ((contMDiffAt_proj_comp ((hΦ j₀).comp (f := fun s => (s, u₀))
          (contDiff_id.prodMk contDiff_const).contMDiff _)).mdifferentiableAt (by simp))
        (by fun_prop), hd]
      exact congrArg (fun x : ℝ =>
        (1 - l) • (curveVelocity I (fun s => (Φ j₀ (s, u₀)).proj) x : E)) (by ring)
    rw [hv, ea, hat, hat]
    exact hli l hl
  have hgenG : ∀ l ∈ Icc (0 : ℝ) 1, ∀ i t, IsGeneralAt I (fun i p => G i (l, p)) (i, s₀, t) := by
    intro l hl i t
    refine ⟨?_, fun j u he => ?_⟩
    · show curveVelocity I (fun u => (G i (l, s₀, u)).proj) t ≠ 0
      rw [hat]
      exact (hgen i s₀ (Ioo_subset_Icc_self hs₀) t).1
    by_cases hh : i = j ∧ ∃ k : ℤ, u = t + k
    · exact .inl hh
    refine .inr ?_
    have he' : (Φ i (s₀, t)).proj = (Φ j (s₀, u)).proj := by simpa only [hGs] using he
    rcases (honly i j s₀ t u (Ioo_subset_Icc_self hs₀) ⟨he', hh⟩).2 with
      ⟨rfl, ⟨k, rfl⟩, rfl, m, rfl⟩ | ⟨rfl, ⟨k, rfl⟩, rfl, m, rfl⟩
    · exact ((((hregG l hl).add_intCast (hGl _ l) (hGper _ l) m).symm).add_intCast (hGl _ l)
        (hGper _ l) k).symm
    · exact ((((hregG l hl).symm.add_intCast (hGl _ l) (hGper _ l) m).symm).add_intCast (hGl _ l)
        (hGper _ l) k).symm
  -- no other coincidences near the time of the meeting
  have hnear : ∀ᶠ s in 𝓝 s₀, ∀ i j, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      curveVelocity I (fun u => (G i (z.1, s, u)).proj) z.2.1 ≠ 0 ∧
      (IsPairHit (fun i p => G i (z.1, p)) (i, j, s, z.2.1, z.2.2) → s = s₀) := by
    refine eventually_all.2 fun i => eventually_all.2 fun j =>
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
        ).eventually_forall_of_forall_eventually ?_
    rintro ⟨l, t, u⟩ ⟨hl, -, -⟩
    have hl₁ : Continuous fun w : ℝ × ℝ × ℝ × ℝ => (w.2.1, w.1, w.2.2.1) := by fun_prop
    have himm' : ∀ᶠ w in 𝓝 (s₀, l, t, u),
        curveVelocity I (fun u => (G i (w.2.1, w.1, u)).proj) w.2.2.1 ≠ 0 :=
      ((hl₁.tendsto' (s₀, l, t, u) (l, s₀, t) rfl).eventually (eventually_isGeneralAt isOpen_univ
        hGsm (fun i l _ => hGper i l) trivial (hgenG l hl i t))).mono fun _ h => h.1
    refine himm'.and ?_
    by_cases hh : IsPairHit (fun i p => G i (l, p)) (i, j, s₀, t, u)
    · have hl₂ : Continuous fun w : ℝ × ℝ × ℝ × ℝ =>
          (w.2.1, (w.1, w.2.2.1, w.2.2.2), (s₀, t, u)) := by fun_prop
      filter_upwards [(hl₂.tendsto' (s₀, l, t, u) (l, (s₀, t, u), (s₀, t, u)) rfl).eventually
        (eventually_pair_unique isOpen_univ (hGsm i) (hGsm j) trivial
          ((hgenG l hl i t).isRegularPair hh) hh.1)] with w hw h'
      exact congrArg Prod.fst (hw h'.1 (by simpa only [hGs] using hh.1))
    · have hl₃ : Continuous fun w : ℝ × ℝ × ℝ × ℝ => (w.2.1, w.1, w.2.2.1, w.2.2.2) := by fun_prop
      filter_upwards [(hl₃.tendsto' (s₀, l, t, u) (l, s₀, t, u) rfl).eventually
        (eventually_not_isPairHit isOpen_univ hGsm (fun i l _ => hGper i l) trivial
          (q := (s₀, t, u))
          (hgenG l hl i t).1 hh)] with w hw h' using absurd h' hw
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 hnear
  set ε := min (η / 2) (min (s₀ - a) (b - s₀))
  have hε : 0 < ε := lt_min (half_pos hη) (lt_min (sub_pos.2 hs₀.1) (sub_pos.2 hs₀.2))
  have hεa : a ≤ s₀ - ε := by
    linarith [(min_le_right (η / 2) _).trans (min_le_left (s₀ - a) (b - s₀))]
  have hεb : s₀ + ε ≤ b := by
    linarith [(min_le_right (η / 2) _).trans (min_le_right (s₀ - a) (b - s₀))]
  have hfract : ∀ i l s t, G i (l, s, Int.fract t) = G i (l, s, t) := fun i l s t => by
    have := (hGper i l s).sub_int_mul_eq (x := t) ⌊t⌋
    rwa [mul_one] at this
  have himmG : ∀ l ∈ Icc (0 : ℝ) 1, ∀ s, |s - s₀| ≤ ε → ∀ i t,
      curveVelocity I (fun u => (G i (l, s, u)).proj) t ≠ 0 := fun l hl s hs i t => by
    have := (hball (show dist s s₀ < η by
      rw [Real.dist_eq]; linarith [min_le_left (η / 2) (min (s₀ - a) (b - s₀))]) i i
      (l, Int.fract t, 0) ⟨hl, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩,
        left_mem_Icc.2 zero_le_one⟩).1
    rw [← Int.fract_add_floor t, curveVelocity_add_intCast (I := I) (contMDiff_slice (hGl i l) s)
      (fun t => congrArg TotalSpace.proj (hGper i l s t))]
    exact this
  have hG : ∀ l ∈ Icc (0 : ℝ) 1, ∀ i j s t u, |s - s₀| ≤ ε →
      IsPairHit (fun i p => G i (l, p)) (i, j, s, t, u) → s = s₀ := fun l hl i j s t u hs h => by
    refine (hball (show dist s s₀ < η by
      rw [Real.dist_eq]; linarith [min_le_left (η / 2) (min (s₀ - a) (b - s₀))]) i j
      (l, Int.fract t, Int.fract u) ⟨hl, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩,
        ⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩⟩).2 ?_
    simpa [Int.fract, sub_eq_add_neg] using h.add_intCast (fun i s => hGper i l s) (-⌊t⌋) (-⌊u⌋)
  have hembG : ∀ l ∈ Icc (0 : ℝ) 1, ∀ s, |s - s₀| ≤ ε → s ≠ s₀ → ∀ i t,
      IsEmbeddedAt I (fun i p => G i (l, p)) (i, s, t) := fun l hl s hs hne i t =>
    ⟨himmG l hl s hs i t, fun j u e => by_contra fun h => hne (hG l hl i j s t u hs ⟨e, h⟩)⟩
  have hembΦ : ∀ s ∈ Icc a b, s ≠ s₀ → ∀ i t, IsEmbeddedAt I Φ (i, s, t) := fun s hs hne i t =>
    ⟨(hgen i s hs t).1, fun j u e => by_contra fun h => hne (honly i j s t u hs ⟨e, h⟩).1⟩
  -- the crossing
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hχone : ∀ u, |u - u₀| < r / 4 → χ u = 1 := fun u hu => by
    refine squareBump_eq_one hr ⟨by simp [hr.le], Real.abs_sin_le_abs.trans ?_⟩
    rw [abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_le_four, Real.pi_pos, abs_nonneg (u - u₀)]
  have hk : ∀ᶠ p in 𝓝 (s₀, u₀), (G j₀ (1, p)).proj = (G j₀ (1, s₀, p.2)).proj := by
    filter_upwards [(continuous_snd.tendsto (s₀, u₀)).eventually
      (Metric.ball_mem_nhds u₀ (show 0 < r / 4 by linarith))] with p hp
    simp [G, hχone p.2 (Real.dist_eq _ _ ▸ hp)]
  obtain ⟨c, hc, hcε, hceq⟩ := hcross (Φ := fun i p => G i (1, p)) (i₀ := i₀) (j₀ := j₀)
    (t₀ := t₀) (u₀ := u₀) (r := r / 4) (fun i => hGl i 1) (fun i s => hGper i 1 s) hε
    (by linarith) (fun i t => (hgenG 1 h1 i t).1) (by simpa only [hGs] using hhit.1)
    (fun s u _ hu => by simp [G, hχone u hu])
    ((hregG 1 h1).isRegularHit (k := fun u => (G j₀ (1, s₀, u)).proj) hk)
    (fun e k he => hhit.2 ⟨e, k, he⟩) (fun i j s t u hs e => by
      by_cases hh : i = j ∧ ∃ k : ℤ, u = t + k
      · exact .inl hh
      have hss := hG 1 h1 i j s t u hs ⟨e, hh⟩
      rw [hss] at e ⊢
      exact .inr (honly i j s₀ t u (Ioo_subset_Icc_self hs₀)
        ⟨by simpa only [hGs] using e, hh⟩))
  -- a member on one side of the meeting
  have side : ∀ s₁, |s₁ - s₀| ≤ ε → s₁ ≠ s₀ → ∀ {K K' : FramedLink I M}, IsMemberAt Φ s₁ K →
      IsMemberAt (fun i p => G i (1, p)) s₁ K' →
      SkeinModule.mk o R A K = SkeinModule.mk o R A K' := by
    intro s₁ hs hne K K' hK hK'
    refine mk_eq_of_forall_isEmbeddedAt hfree hE (Φ := fun i p => G i (p.1, s₁, p.2))
      (fun i => (hGsm i).comp_contMDiff (contDiff_fst.prodMk
        (contDiff_const.prodMk contDiff_snd)).contMDiff fun _ => ⟨trivial, trivial⟩)
      (fun i l => hGper i l s₁) (a := 0) (b := 1) (fun l hl i t => ?_)
      (hK.congr fun i t => by rw [hG0]) (hK'.congr fun i t => rfl)
    rw [uIcc_of_le zero_le_one] at hl
    exact isEmbeddedAt_congr (fun _ _ => rfl) (hembG l hl s₁ hs hne i t)
  have hcpos : 0 < |c| := abs_pos.2 hc
  have habs : ∀ {x : ℝ}, 0 ≤ x → |s₀ - x - s₀| = x ∧ |s₀ + x - s₀| = x := fun {x} hx => by
    simp [abs_of_nonneg hx]
  have emb1 : ∀ s, |s - s₀| ≤ ε → s ≠ s₀ → ∀ i t,
      IsEmbeddedAt I (fun i p => G i (1, p)) (i, s, t) := hembG 1 h1
  have hl : ∀ s ∈ uIcc (s₀ - ε) (s₀ - |c|), |s - s₀| ≤ ε ∧ s ≠ s₀ := fun s hs => by
    rw [uIcc_of_le (by linarith)] at hs
    exact ⟨abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩, by linarith [hs.2]⟩
  have hr' : ∀ s ∈ uIcc (s₀ + |c|) (s₀ + ε), |s - s₀| ≤ ε ∧ s ≠ s₀ := fun s hs => by
    rw [uIcc_of_le (by linarith)] at hs
    exact ⟨abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩, by linarith [hs.1]⟩
  obtain ⟨K₁, hK₁⟩ := exists_isMemberAt hE hΦ hper
    (hembΦ (s₀ - ε) ⟨hεa, by linarith⟩ (by linarith))
  obtain ⟨K₂, hK₂⟩ := exists_isMemberAt hE hΦ hper
    (hembΦ (s₀ + ε) ⟨by linarith, hεb⟩ (by linarith))
  have hmem : ∀ s, |s - s₀| ≤ ε → s ≠ s₀ →
      ∃ K : FramedLink I M, IsMemberAt (fun i p => G i (1, p)) s K := fun s hs hne =>
    exists_isMemberAt hE (fun i => hGl i 1) (fun i s => hGper i 1 s) (emb1 s hs hne)
  obtain ⟨G₁, hG₁⟩ := hmem _ (habs hε.le).1.le (by linarith)
  obtain ⟨G₂, hG₂⟩ := hmem _ ((habs hcpos.le).1.le.trans hcε) (by linarith)
  obtain ⟨G₃, hG₃⟩ := hmem _ ((habs hcpos.le).2.le.trans hcε) (by linarith)
  obtain ⟨G₄, hG₄⟩ := hmem _ (habs hε.le).2.le (by linarith)
  have hmid : SkeinModule.mk o R A G₂ = SkeinModule.mk o R A G₃ := by
    rcases abs_choice c with h | h <;> rw [h] at hG₂ hG₃
    · exact (hceq G₃ G₂ hG₃ hG₂).symm
    · exact hceq G₂ G₃ (by rwa [sub_neg_eq_add] at hG₂) (by rwa [← sub_eq_add_neg] at hG₃)
  calc SkeinModule.mk o R A L = SkeinModule.mk o R A K₁ :=
        mk_eq_of_forall_isEmbeddedAt hfree hE hΦ hper (fun s hs i t => by
          rw [uIcc_of_le hεa] at hs
          exact hembΦ s ⟨hs.1, by linarith [hs.2]⟩ (by linarith [hs.2]) i t) hL hK₁
    _ = SkeinModule.mk o R A G₁ := side _ (habs hε.le).1.le (by linarith) hK₁ hG₁
    _ = SkeinModule.mk o R A G₂ := mk_eq_of_forall_isEmbeddedAt hfree hE (fun i => hGl i 1)
        (fun i s => hGper i 1 s) (fun s hs => emb1 s (hl s hs).1 (hl s hs).2) hG₁ hG₂
    _ = SkeinModule.mk o R A G₃ := hmid
    _ = SkeinModule.mk o R A G₄ := mk_eq_of_forall_isEmbeddedAt hfree hE (fun i => hGl i 1)
        (fun i s => hGper i 1 s) (fun s hs => emb1 s (hr' s hs).1 (hr' s hs).2) hG₃ hG₄
    _ = SkeinModule.mk o R A K₂ := (side _ (habs hε.le).2.le (by linarith) hK₂ hG₄).symm
    _ = SkeinModule.mk o R A L' := mk_eq_of_forall_isEmbeddedAt hfree hE hΦ hper (fun s hs i t => by
          rw [uIcc_of_le hεb] at hs
          exact hembΦ s ⟨by linarith [hs.1], hs.2⟩ (by linarith [hs.1]) i t) hK₂ hL'

include hfree hcross in
/-- A family in general position with a single coincidence, up to periods, between two times has
the same class at both. -/
theorem mk_eq_of_single_pair (hE : finrank ℝ E = 3)
    {Φ : Fin n → ℝ × ℝ → TangentBundle I M} (hΦ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (Φ i))
    (hper : ∀ i s, Periodic (fun t => Φ i (s, t)) 1) {a b s₀ t₀ u₀ : ℝ} (hs₀ : s₀ ∈ Ioo a b)
    (hgen : ∀ i, ∀ s ∈ Icc a b, ∀ t, IsGeneralAt I Φ (i, s, t)) {i₀ j₀ : Fin n}
    (hhit : IsPairHit Φ (i₀, j₀, s₀, t₀, u₀))
    (honly : ∀ i j s t u, s ∈ Icc a b → IsPairHit Φ (i, j, s, t, u) → s = s₀ ∧
      ((i = i₀ ∧ (∃ k : ℤ, t = t₀ + k) ∧ j = j₀ ∧ ∃ k : ℤ, u = u₀ + k) ∨
       (i = j₀ ∧ (∃ k : ℤ, t = u₀ + k) ∧ j = i₀ ∧ ∃ k : ℤ, u = t₀ + k)))
    {L L' : FramedLink I M} (hL : IsMemberAt Φ a L) (hL' : IsMemberAt Φ b L') :
    SkeinModule.mk o R A L = SkeinModule.mk o R A L' := by
  rcases exists_rest_branch hE
    ((hgen i₀ s₀ (Ioo_subset_Icc_self hs₀) t₀).isRegularPair hhit hhit.1).2 with h | h
  · exact mk_eq_of_single_pair_aux hfree hcross hE hΦ hper hs₀ hgen hhit honly h hL hL'
  · exact mk_eq_of_single_pair_aux hfree hcross hE hΦ hper hs₀ hgen hhit.swap
      (fun i j s t u hs e => (honly i j s t u hs e).imp_right Or.symm) h hL hL'

end Canon.Skein
