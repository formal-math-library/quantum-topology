import Canon.Other.Proofs.Lemmas.Skein.Homotopy.FramingAtHit
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.Translation
import Canon.Other.Proofs.Lemmas.Skein.IsotopyFamily
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# A perturbation of a family of framed links in every direction

A family of closed curves of framed points in the interior is translated in finitely many boxes of
its parameters, each box mapped into a chart and into a set of a given open cover. The result
depends smoothly on the finitely many translation vectors, each vector moves only the points of
its box, and together they move every point of the times in `[0, 1]` in every direction.
-/

noncomputable section

open Set Filter Bundle Topology Function
open scoped Manifold ContDiff

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n m : ℕ}

/-- A smooth family `Q` of curves of framed points in the parameters `p` and the vectors `v`,
defined for `v` near zero, that equals `Φ` at `v = 0`, is periodic, stays in the interior, and
in which the vector `v l` moves only component `comp l` and only inside the box `box l`. -/
structure IsPerturbation (Φ : Fin n → ℝ × ℝ → TangentBundle I M) (comp : Fin m → Fin n)
    (box : Fin m → Set (ℝ × ℝ)) (V : Set (Fin m → E))
    (Q : Fin n → (ℝ × ℝ) × (Fin m → E) → TangentBundle I M) : Prop where
  isOpen : IsOpen V
  zero_mem : 0 ∈ V
  smooth : ∀ i, ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin m → E)) I.tangent ∞ (Q i) (univ ×ˢ V)
  apply_zero : ∀ i p, Q i (p, 0) = Φ i p
  periodic : ∀ i s v, Periodic (fun t => Q i ((s, t), v)) 1
  interior : ∀ i p, ∀ v ∈ V, I.IsInteriorPoint (Q i (p, v)).proj
  depends : ∀ i p v v', (∀ l, comp l = i → p ∈ box l → v l = v' l) → Q i (p, v) = Q i (p, v')

omit [NormedSpace ℝ E] in
/-- An open condition invariant under periods holds on a periodic square for all small
parameters. -/
private lemma exists_forall_box {G : ℝ × ℝ → (Fin m → E) → Prop} {a b r : ℝ}
    (hper : ∀ (p : ℝ × ℝ) (k : ℤ) v, G (p.1, p.2 - k) v → G p v)
    (h : ∀ p ∈ periodicSquare a b r, ∀ᶠ z in 𝓝 (p, (0 : Fin m → E)), G z.1 z.2) :
    ∀ᶠ v in 𝓝 (0 : Fin m → E), ∀ p ∈ periodicSquare a b r, G p v := by
  have hK : IsCompact (periodicSquare a b r ∩ Icc (a - r) (a + r) ×ˢ Icc (0 : ℝ) 1) :=
    (isCompact_Icc.prod isCompact_Icc).inter_left (isClosed_periodicSquare a b r)
  have := hK.eventually_forall_of_forall_eventually (x₀ := (0 : Fin m → E))
    (P := fun v p => G p v) fun p hp => by
      refine (continuous_swap.tendsto' ((0 : Fin m → E), p) (p, 0) rfl).eventually (h p hp.1)
  filter_upwards [this] with v hv p hp
  refine hper p ⌊p.2⌋ v (hv _ ⟨?_, ?_, Int.fract_nonneg p.2, (Int.fract_lt_one p.2).le⟩)
  · refine ⟨hp.1, ?_⟩
    show |Real.sin (Real.pi * (p.2 - ⌊p.2⌋ - b))| ≤ r
    rw [show Real.pi * (p.2 - ⌊p.2⌋ - b) = Real.pi * (p.2 - b) - ⌊p.2⌋ * Real.pi by ring,
      Real.sin_sub_int_mul_pi, abs_mul]
    simpa using hp.2
  · have := abs_le.1 hp.1
    constructor <;> linarith

/-- Finitely many boxes: their vectors move the points where a bump is not zero in every
direction. -/
theorem exists_isPerturbation {Φ : Fin n → ℝ × ℝ → TangentBundle I M}
    (hΦ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (Φ i))
    (hper : ∀ i s, Periodic (fun t => Φ i (s, t)) 1) (hint : ∀ i p, I.IsInteriorPoint (Φ i p).proj)
    (comp : Fin m → Fin n) (x : Fin m → M) (a b r : Fin m → ℝ) (hr : ∀ l, 0 < r l)
    (hbox : ∀ l, ∀ p ∈ periodicSquare (a l) (b l) (2 * r l),
      (Φ (comp l) p).proj ∈ (extChartAt I (x l)).source) :
    ∃ V Q, IsPerturbation Φ comp (fun l => periodicSquare (a l) (b l) (2 * r l)) V Q ∧
      ∀ i p, ∀ v ∈ V, (∃ l, comp l = i ∧ p ∈ periodicSquare (a l) (b l) (r l)) →
        Surjective (mfderiv 𝓘(ℝ, Fin m → E) I (fun w => (Q i (p, w)).proj) v) := by
  classical
  suffices key : ∀ k ≤ m, ∃ V Q, IsPerturbation Φ comp
      (fun l => periodicSquare (a l) (b l) (2 * r l)) V Q ∧
      (∀ i p v v', (∀ l : Fin m, (l : ℕ) < k → v l = v' l) → Q i (p, v) = Q i (p, v')) ∧
      ∀ i p, ∀ v ∈ V, (∃ l : Fin m, (l : ℕ) < k ∧ comp l = i ∧
        squareBump (a l) (b l) (r l) (hr l) p ≠ 0) →
        Surjective (mfderiv 𝓘(ℝ, Fin m → E) I (fun w => (Q i (p, w)).proj) v) by
    obtain ⟨V, Q, hQ, -, hsurj⟩ := key m le_rfl
    exact ⟨V, Q, hQ, fun i p v hv ⟨l, hl, hp⟩ => hsurj i p v hv
      ⟨l, l.isLt, hl, by simp [squareBump_eq_one (hr l) hp]⟩⟩
  intro k
  induction k with
  | zero =>
    exact fun _ => ⟨univ, fun i z => Φ i z.1, ⟨isOpen_univ, trivial,
      fun i => ((hΦ i).comp contDiff_fst.contMDiff).contMDiffOn, fun _ _ => rfl,
      fun i s _ => hper i s, fun i p _ _ => hint i p, fun _ _ _ _ _ => rfl⟩, fun _ _ _ _ _ => rfl,
      fun i p v _ ⟨l, hl, _⟩ => absurd hl (Nat.not_lt_zero _)⟩
  | succ k ih =>
    intro hk
    obtain ⟨V, Q, hQ, hdep, hsurj⟩ := ih (by omega)
    let l : Fin m := ⟨k, hk⟩
    let β : ℝ × ℝ → ℝ := squareBump (a l) (b l) (r l) (hr l)
    let χ : (ℝ × ℝ) × (Fin m → E) → ℝ := fun z => β z.1
    let w : (ℝ × ℝ) × (Fin m → E) → E := fun z => z.2 l
    let G : ℝ × ℝ → (Fin m → E) → Prop := fun p v => v ∈ V ∧
      (Q (comp l) (p, v)).proj ∈ (extChartAt I (x l)).source ∧
      (tangentCoord I (x l) (Q (comp l) (p, v))).1 + β p • v l ∈ interiorTarget I (x l)
    have hQat : ∀ i p, ∀ v ∈ V, ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × (Fin m → E)) I.tangent ∞ (Q i) (p, v) :=
      fun i p v hv =>
        (hQ.smooth i).contMDiffAt ((isOpen_univ.prod hQ.isOpen).mem_nhds ⟨trivial, hv⟩)
    have hG : ∀ᶠ v in 𝓝 (0 : Fin m → E), ∀ p ∈ periodicSquare (a l) (b l) (2 * r l), G p v := by
      refine exists_forall_box (fun p j v hv => ?_) fun p hp => ?_
      · have e : Q (comp l) ((p.1, p.2 - j), v) = Q (comp l) (p, v) := by
          simpa using (hQ.periodic (comp l) p.1 v).sub_int_mul_eq (x := p.2) j
        have e' : β (p.1, p.2 - j) = β p := by
          simpa using (periodic_squareBump (hr l) p.1).sub_int_mul_eq (x := p.2) j
        simpa only [G, e, e'] using hv
      · have hs : (Q (comp l) (p, 0)).proj ∈ (extChartAt I (x l)).source := by
          rw [hQ.apply_zero]; exact hbox l p hp
        have hm : (tangentCoord I (x l) (Q (comp l) (p, 0))).1 + β p • (0 : Fin m → E) l ∈
            interiorTarget I (x l) := by
          simp only [Pi.zero_apply, smul_zero, add_zero]
          exact mem_interiorTarget hs (hQ.interior _ _ _ hQ.zero_mem)
        have hc := contDiffAt_tangentCoord (hQat (comp l) p 0 hQ.zero_mem) hs
        refine (continuous_snd.continuousAt.eventually_mem (hQ.isOpen.mem_nhds hQ.zero_mem)).and
          (((contMDiffAt_proj_comp (hQat (comp l) p 0 hQ.zero_mem)).continuousAt.eventually_mem
            ((isOpen_extChartAt_source _).mem_nhds hs)).and ?_)
        exact (hc.continuousAt.fst.add (((contDiff_squareBump (hr l)).continuous.comp
          continuous_fst).continuousAt.smul
            ((continuous_apply l).comp continuous_snd).continuousAt)).eventually_mem
              (isOpen_interior.mem_nhds hm)
    obtain ⟨V', hV', hV'o, h0⟩ := mem_nhds_iff.1 (hG.and (hQ.isOpen.mem_nhds hQ.zero_mem))
    have htsupp : ∀ z ∈ tsupport χ, z.1 ∈ periodicSquare (a l) (b l) (2 * r l) := fun z hz =>
      tsupport_squareBump_subset (hr l) (tsupport_comp_subset_preimage β continuous_fst hz)
    have hin : ∀ p, ∀ v ∈ V', χ (p, v) ≠ 0 → (Q (comp l) (p, v)).proj ∈
        (extChartAt I (x l)).source ∧ (tangentCoord I (x l) (Q (comp l) (p, v))).1 +
          χ (p, v) • w (p, v) ∈ interiorTarget I (x l) := fun p v hv h =>
      ((hV' hv).1 p (tsupport_squareBump_subset (hr l) (subset_closure h))).2
    let Q' : Fin n → (ℝ × ℝ) × (Fin m → E) → TangentBundle I M := fun i z =>
      if i = comp l then translate I (x l) χ w (Q i) z else Q i z
    refine ⟨V', Q', ⟨hV'o, h0, fun i => ?_, fun i p => ?_, fun i s v t => ?_, fun i p v hv => ?_,
      fun i p v v' hvv => ?_⟩, fun i p v v' hvv => ?_, fun i p v hv hl' => ?_⟩
    · by_cases hi : i = comp l
      · simp only [Q', if_pos hi]
        subst hi
        intro z hz
        refine (contMDiffAt_translate (hQat _ z.1 z.2 (hV' hz.2).2)
          ((contDiff_squareBump (hr l)).comp contDiff_fst).contDiffAt
          ((contDiff_apply ℝ E l).comp contDiff_snd).contDiffAt
          fun h => ((hV' hz.2).1 z.1 (htsupp z h)).2).contMDiffWithinAt
      · simp only [Q', if_neg hi]
        exact (hQ.smooth i).mono (prod_mono_right fun v hv => (hV' hv).2)
    · simp only [Q']
      split_ifs with hi
      · subst hi
        rw [translate_of_smul_eq_zero (by simp [w]) fun h => (hin p 0 h0 h).1, hQ.apply_zero]
      · exact hQ.apply_zero i p
    · simp only [Q']
      split_ifs with hi
      · have e : χ ((s, t + 1), v) = χ ((s, t), v) := periodic_squareBump (hr l) s t
        have e' : Q i ((s, t + 1), v) = Q i ((s, t), v) := hQ.periodic i s v t
        simp only [translate, e, e', w]
      · exact hQ.periodic i s v t
    · simp only [Q']
      split_ifs with hi
      · subst hi
        exact isInteriorPoint_translate (hin p v hv) (hQ.interior _ p v (hV' hv).2)
      · exact hQ.interior i p v (hV' hv).2
    · have e : Q i (p, v) = Q i (p, v') := hQ.depends i p v v' hvv
      simp only [Q']
      split_ifs with hi
      · by_cases hp : p ∈ periodicSquare (a l) (b l) (2 * r l)
        · simp only [translate, χ, w, e, hvv l hi.symm hp]
        · have : β p = 0 := by
            by_contra h
            exact hp (tsupport_squareBump_subset (hr l) (subset_closure h))
          simp only [translate, χ, this, if_true, e]
      · exact e
    · have e : Q i (p, v) = Q i (p, v') := hdep i p v v' fun j hj => hvv j (by omega)
      simp only [Q']
      split_ifs with hi
      · simp only [translate, χ, w, e, hvv l (show k < k + 1 by omega)]
      · exact e
    · by_cases hi : i = comp l ∧ β p ≠ 0
      · obtain ⟨rfl, hβ⟩ := hi
        obtain ⟨hs, hm⟩ := hin p v hv hβ
        -- along the new vector the point runs through the chart
        let u : E → (Fin m → E) := update v l
        have hu : HasFDerivAt u _ (v l) := hasFDerivAt_update (𝕜 := ℝ) v (v l)
        have hline : (fun c => (Q' (comp l) (p, u c)).proj) = fun c =>
            (extChartAt I (x l)).symm ((tangentCoord I (x l) (Q (comp l) (p, v))).1 + β p • c) := by
          funext c
          have e : Q (comp l) (p, u c) = Q (comp l) (p, v) :=
            hdep _ _ _ _ fun j hj => update_of_ne (fun h => by simp [h, l] at hj) _ _
          simp only [Q', if_pos, translate, χ, if_neg hβ, w, e, u, update_self, proj_tangentPoint]
        have hd : MDifferentiableAt 𝓘(ℝ, Fin m → E) I (fun w => (Q' (comp l) (p, w)).proj) v := by
          have h1 : ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × (Fin m → E)) I.tangent ∞ (Q' (comp l)) (p, v) := by
            simp only [Q', if_pos]
            exact contMDiffAt_translate (hQat _ p v (hV' hv).2)
              ((contDiff_squareBump (hr l)).comp contDiff_fst).contDiffAt
              ((contDiff_apply ℝ E l).comp contDiff_snd).contDiffAt
              fun h => ((hV' hv).1 p (htsupp _ h)).2
          exact ((contMDiffAt_proj_comp h1).comp v
            (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffAt).mdifferentiableAt (by simp)
        have hcomp := mfderiv_comp (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, Fin m → E)) (I'' := I) (v l)
          (f := u) (g := fun w => (Q' (comp l) (p, w)).proj)
          (by rw [show u (v l) = v from update_eq_self l v]; exact hd)
          hu.differentiableAt.mdifferentiableAt
        have hsur := surjective_mfderiv_translate (I := I) (x := x l) hβ (a := v l) hm
        rw [← hline, show (fun c => (Q' (comp l) (p, u c)).proj) =
          (fun w => (Q' (comp l) (p, w)).proj) ∘ u from rfl, hcomp] at hsur
        rw [show u (v l) = v from update_eq_self l v] at hsur
        exact fun z => (hsur z).elim fun y hy => ⟨_, hy⟩
      · have e : (fun w => (Q' i (p, w)).proj) = fun w => (Q i (p, w)).proj := by
          funext c
          simp only [Q']
          split_ifs with hi'
          · rw [translate_of_eq_zero (q := (p, c)) (not_not.1 fun h => hi ⟨hi', h⟩)]
          · rfl
        rw [e]
        obtain ⟨j, hj, hji, hjp⟩ := hl'
        refine hsurj i p v (hV' hv).2 ⟨j, ?_, hji, hjp⟩
        refine lt_of_le_of_ne (Nat.lt_succ_iff.1 hj) fun h => hi ⟨?_, ?_⟩
        · rw [show l = j from Fin.ext h.symm, hji]
        · rw [show β = squareBump (a j) (b j) (r j) (hr j) by
            rw [show j = l from Fin.ext h]]
          exact hjp

/-- A family of curves of framed points in the interior has a perturbation whose boxes are mapped
into compact parts of members of a given open cover, and which moves every point of the times in
`[0, 1]` in every direction. -/
theorem exists_isPerturbation_cover [FiniteDimensional ℝ E] [T2Space M]
    {Φ : Fin n → ℝ × ℝ → TangentBundle I M}
    (hΦ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (Φ i))
    (hper : ∀ i s, Periodic (fun t => Φ i (s, t)) 1) (hint : ∀ i p, I.IsInteriorPoint (Φ i p).proj)
    (𝒲 : Set (Set M)) (hopen : ∀ U ∈ 𝒲, IsOpen U)
    (hcover : ∀ y, I.IsInteriorPoint y → ∃ U ∈ 𝒲, y ∈ U) :
    ∃ (m : ℕ) (comp : Fin m → Fin n) (box : Fin m → Set (ℝ × ℝ)) (V : Set (Fin m → E))
      (Q : Fin n → (ℝ × ℝ) × (Fin m → E) → TangentBundle I M) (K : Fin m → Set M),
      IsPerturbation Φ comp box V Q ∧ (∀ l, IsClosed (box l)) ∧
      (∀ l, IsCompact (K l) ∧ ∃ U ∈ 𝒲, K l ⊆ U) ∧
      (∀ l, ∀ p ∈ box l, ∀ v ∈ V, (Q (comp l) (p, v)).proj ∈ K l) ∧
      ∀ i, ∀ p : ℝ × ℝ, p.1 ∈ Icc (0 : ℝ) 1 → ∀ v ∈ V,
        Surjective (mfderiv 𝓘(ℝ, Fin m → E) I (fun w => (Q i (p, w)).proj) v) := by
  classical
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have hcont : ∀ i, Continuous fun p => (Φ i p).proj := fun i =>
    (FiberBundle.continuous_proj E _).comp (hΦ i).continuous
  have hspot : ∀ c : Fin n × ℝ × ℝ, ∃ (x : M) (U K : Set M) (r : ℝ), 0 < r ∧ U ∈ 𝒲 ∧
      IsCompact K ∧ K ⊆ U ∧ ∀ p ∈ periodicSquare c.2.1 c.2.2 (2 * r),
        (Φ c.1 p).proj ∈ interior K ∩ (extChartAt I x).source := by
    rintro ⟨i, s, t⟩
    obtain ⟨U, hU, hyU⟩ := hcover _ (hint i (s, t))
    obtain ⟨K, hKc, hK, hKU⟩ := exists_compact_subset
      ((hopen U hU).inter (isOpen_extChartAt_source (I := I) ((Φ i (s, t)).proj)))
      (show (Φ i (s, t)).proj ∈ U ∩ _ from ⟨hyU, mem_extChartAt_source _⟩)
    obtain ⟨r, hr, hr'⟩ := exists_periodicSquare_subset (s₀ := s) (t₀ := t)
      (Q := fun p => (Φ i p).proj ∈ interior K) (fun p k hp => by
        rwa [show Φ i (p.1, p.2 - k) = Φ i p by
          simpa using (hper i p.1).sub_int_mul_eq (x := p.2) k] at hp)
      ((hcont i).continuousAt.eventually_mem (isOpen_interior.mem_nhds hK))
    refine ⟨(Φ i (s, t)).proj, U, K, r / 2, half_pos hr, hU, hKc, hKU.trans inter_subset_left,
      fun p hp => ?_⟩
    have h := hr' p (by rwa [show 2 * (r / 2) = r by ring] at hp)
    exact ⟨h, (hKU (interior_subset h)).2⟩
  choose x U K r hr hU hKc hKU hbox using hspot
  let core : Fin n × ℝ × ℝ → Set (Fin n × ℝ × ℝ) := fun c =>
    {c.1} ×ˢ {p : ℝ × ℝ | |p.1 - c.2.1| < r c ∧ |Real.sin (Real.pi * (p.2 - c.2.2))| < r c}
  obtain ⟨S, hS⟩ := ((isCompact_univ (X := Fin n)).prod
    (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))).elim_finite_subcover
    core (fun c => (isOpen_discrete _).prod
      ((isOpen_lt (f := fun p : ℝ × ℝ => |p.1 - c.2.1|) (g := fun _ => r c) (by fun_prop)
        continuous_const).inter
          (isOpen_lt (f := fun p : ℝ × ℝ => |Real.sin (Real.pi * (p.2 - c.2.2))|)
            (g := fun _ => r c) (by fun_prop) continuous_const)))
    fun c _ => mem_iUnion.2 ⟨c, rfl, by simp [hr c], by simp [hr c]⟩
  let e : Fin S.card ≃ S := S.equivFin.symm
  let comp : Fin S.card → Fin n := fun l => (e l).1.1
  obtain ⟨V, Q, hQ, hsurj⟩ := exists_isPerturbation hΦ hper hint comp (fun l => x (e l).1)
    (fun l => (e l).1.2.1) (fun l => (e l).1.2.2) (fun l => r (e l).1) (fun l => hr _)
    fun l p hp => (hbox _ p hp).2
  have hwin : ∀ l : Fin S.card, ∀ᶠ v in 𝓝 (0 : Fin S.card → E),
      ∀ p ∈ periodicSquare (e l).1.2.1 (e l).1.2.2 (2 * r (e l).1),
        (Q (comp l) (p, v)).proj ∈ interior (K (e l).1) := fun l => by
    refine exists_forall_box (fun p k v hv => ?_) fun p hp => ?_
    · rwa [show Q (comp l) ((p.1, p.2 - k), v) = Q (comp l) (p, v) by
        simpa using (hQ.periodic (comp l) p.1 v).sub_int_mul_eq (x := p.2) k] at hv
    · refine (contMDiffAt_proj_comp ((hQ.smooth (comp l)).contMDiffAt
        ((isOpen_univ.prod hQ.isOpen).mem_nhds ⟨trivial, hQ.zero_mem⟩))).continuousAt.eventually_mem
          (isOpen_interior.mem_nhds ?_)
      rw [hQ.apply_zero]
      exact (hbox _ p hp).1
  obtain ⟨V', hV', hV'o, h0⟩ :=
    mem_nhds_iff.1 ((eventually_all.2 hwin).and (hQ.isOpen.mem_nhds hQ.zero_mem))
  refine ⟨S.card, comp, fun l => periodicSquare (e l).1.2.1 (e l).1.2.2 (2 * r (e l).1), V', Q,
    fun l => K (e l).1, ⟨hV'o, h0, fun i => (hQ.smooth i).mono
      (prod_mono_right fun v hv => (hV' hv).2), hQ.apply_zero, hQ.periodic,
      fun i p v hv => hQ.interior i p v (hV' hv).2, hQ.depends⟩,
    fun l => isClosed_periodicSquare _ _ _, fun l => ⟨hKc _, _, hU _, hKU _⟩,
    fun l p hp v hv => interior_subset ((hV' hv).1 l p hp), fun i p hp v hv => ?_⟩
  refine hsurj i p v (hV' hv).2 ?_
  obtain ⟨c, hc, hci, h1, h2⟩ := mem_iUnion₂.1
    (hS (show (i, p.1, Int.fract p.2) ∈ _ from ⟨trivial, hp, Int.fract_nonneg _,
      (Int.fract_lt_one _).le⟩))
  refine ⟨S.equivFin ⟨c, hc⟩, by simp [comp, e]; exact hci.symm, ?_⟩
  simp only [e, Equiv.symm_apply_apply]
  refine ⟨h1.le, ?_⟩
  show |Real.sin (Real.pi * (p.2 - c.2.2))| ≤ r c
  have hfr : |Real.sin (Real.pi * (Int.fract p.2 - c.2.2))| =
      |Real.sin (Real.pi * (p.2 - c.2.2))| := by
    rw [show Real.pi * (Int.fract p.2 - c.2.2) = Real.pi * (p.2 - c.2.2) - ⌊p.2⌋ * Real.pi by
      rw [Int.fract]; ring, Real.sin_sub_int_mul_pi, abs_mul]
    simp
  exact hfr ▸ h2.le

end Canon.Skein
