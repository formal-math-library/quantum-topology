import Canon.Bridge.Proofs.HigherBord.Smoothing.Approximation
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Approximation along fibres in any finite order

A map smooth along fibres, smooth relative to a closed set of parameters, has jointly smooth
approximations equal to it over that set and as close to it as desired along the fibres, in any
finite order, on each member of a locally finite family of compact sets.

## Main definitions

* `TangleGeneral.Continuous.fibreIterate`: the derivatives along the fibre of a given order.

## Main results

* `TangleGeneral.Continuous.exists_smoothApproximation_order`: the approximations.
-/

open Set Filter Canon.Bordism HigherBord
open scoped ContDiff Topology

namespace TangleGeneral.Continuous

variable {E F V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {P : Type*} [TopologicalSpace P]

/-- The derivative of order `i` along the fibre. -/
noncomputable def fibreIterate (i : ℕ) (f : E × P → F) (q : E × P) : E [×i]→L[ℝ] F :=
  iteratedFDeriv ℝ i (fun e ↦ f (e, q.2)) q.1

/-- Maps equal near a point have the same derivatives along the fibre there. -/
theorem fibreIterate_congr {f g : E × P → F} {N : Set (E × P)} (hN : IsOpen N) (h : EqOn f g N)
    {q : E × P} (hq : q ∈ N) (i : ℕ) : fibreIterate i f q = fibreIterate i g q :=
  ((eventuallyEq_slice_of_eqOn hN h hq).iteratedFDeriv (𝕜 := ℝ) i).eq_of_nhds

/-- The derivatives along the fibre of a difference. -/
theorem fibreIterate_sub {f g : E × P → F} {N : Set (E × P)} (hf : IsSmoothAlongFibres f N)
    (hg : IsSmoothAlongFibres g N) {q : E × P} (hq : q ∈ N) (i : ℕ) :
    fibreIterate i (fun x ↦ f x - g x) q = fibreIterate i f q - fibreIterate i g q :=
  iteratedFDeriv_sub_apply ((hf.1 q hq).of_le (mod_cast le_top))
    ((hg.1 q hq).of_le (mod_cast le_top))

/-- The derivatives along the fibre of a finite sum. -/
theorem fibreIterate_sum {ι : Type} (t : Finset ι) {g : ι → E × P → F} {N : Set (E × P)}
    (hg : ∀ j ∈ t, IsSmoothAlongFibres (g j) N) {q : E × P} (hq : q ∈ N) (i : ℕ) :
    fibreIterate i (fun x ↦ ∑ j ∈ t, g j x) q = ∑ j ∈ t, fibreIterate i (g j) q := by
  classical
  induction t using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty, fibreIterate]
    rcases i with _ | i
    · ext; simp
    · rw [iteratedFDeriv_succ_const]; rfl
  | insert j t hj ih =>
    have ht := fun a ha ↦ hg a (Finset.mem_insert_of_mem ha)
    simp only [Finset.sum_insert hj]
    rw [← ih ht]
    exact iteratedFDeriv_add_apply (((hg j (Finset.mem_insert_self j t)).1 q hq).of_le
      (mod_cast le_top)) (((isSmoothAlongFibres_sum t ht).1 q hq).of_le (mod_cast le_top))

/-- A factor depending on the parameter alone comes out. -/
theorem fibreIterate_param_smul {c : P → ℝ} {f : E × P → F} {N : Set (E × P)}
    (hf : IsSmoothAlongFibres f N) {q : E × P} (hq : q ∈ N) (i : ℕ) :
    fibreIterate i (fun x ↦ c x.2 • f x) q = c q.2 • fibreIterate i f q :=
  iteratedFDeriv_const_smul_apply' (a := c q.2) (f := fun e ↦ f (e, q.2))
    ((hf.1 q hq).of_le (mod_cast le_top))

/-- The derivatives along the fibre of a product with a function. -/
theorem norm_fibreIterate_smul_le {c : E × P → ℝ} {f : E × P → F} {N : Set (E × P)}
    (hN : IsOpen N) (hc : IsSmoothAlongFibres c N) (hf : IsSmoothAlongFibres f N) {q : E × P}
    (hq : q ∈ N) (i : ℕ) :
    ‖fibreIterate i (fun x ↦ c x • f x) q‖ ≤ ∑ a ∈ Finset.range (i + 1),
      (i.choose a : ℝ) * ‖fibreIterate a c q‖ * ‖fibreIterate (i - a) f q‖ := by
  let s : Set E := (fun e ↦ (e, q.2)) ⁻¹' N
  have ho : IsOpen s := hN.preimage (Continuous.prodMk_left q.2)
  have he : q.1 ∈ s := hq
  have h := norm_iteratedFDerivWithin_smul_le (f := fun e ↦ c (e, q.2)) (g := fun e ↦ f (e, q.2))
    (N := ∞) (s := s) (fun e hs ↦ (hc.1 (e, q.2) hs).contDiffWithinAt)
    (fun e hs ↦ (hf.1 (e, q.2) hs).contDiffWithinAt) ho.uniqueDiffOn he
    (n := i) (mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen i ho he] at h
  refine h.trans_eq (Finset.sum_congr rfl fun a _ ↦ ?_)
  rw [iteratedFDerivWithin_of_isOpen a ho he, iteratedFDerivWithin_of_isOpen (i - a) ho he]
  rfl

variable [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
  {g : E × V → F} {W : Set (E × V)}

/-- On a small box a map smooth along fibres is approximated, in a finite order along the fibres,
by a jointly smooth one equal to it over the relative set. -/
theorem exists_approximation_box_order (hW : IsOpen W) (hg : IsSmoothAlongFibres g W) {H : Set V}
    (hH : IsClosed H) (hgH : IsRelSmooth g W H) {p : E × V} {r : ℝ}
    (hr : Metric.closedBall p.1 r ×ˢ Metric.closedBall p.2 r ⊆ W) (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ h : E × V → F, ContDiffOn ℝ ∞ h (Metric.ball p.1 r ×ˢ Metric.ball p.2 r) ∧
      (∀ q ∈ Metric.ball p.1 r ×ˢ Metric.ball p.2 r, q.2 ∈ H → h q = g q) ∧
      ∀ q ∈ Metric.ball p.1 r ×ˢ Metric.ball p.2 r, ∀ i ≤ m,
        ‖fibreIterate i h q - fibreIterate i g q‖ ≤ δ := by
  classical
  have := FiniteDimensional.proper ℝ E
  have hU : ∀ s₀ : Metric.ball p.2 r, ∃ (k : E × V → F) (U : Set V), IsOpen U ∧ (s₀ : V) ∈ U ∧
      ContDiffOn ℝ ∞ k (Metric.ball p.1 r ×ˢ U) ∧ ∀ x ∈ Metric.ball p.1 r ×ˢ U,
        (x.2 ∈ H → k x = g x) ∧ ∀ i ≤ m, ‖fibreIterate i k x - fibreIterate i g x‖ ≤ δ := by
    rintro ⟨s₀, hs₀⟩
    obtain ⟨a, c, ψ, O, hO, hsO, hc, hψ, hexact⟩ := hgH.exists_everywhere hH hg s₀
    have hev : ∀ᶠ s in 𝓝 s₀, ∀ e ∈ Metric.closedBall p.1 r, (∀ j, (e, ψ j s) ∈ W) ∧
        ∀ i : Fin (m + 1),
          ‖∑ j, c j • fibreIterate i g (e, ψ j s) - fibreIterate i g (e, s)‖ < δ := by
      refine (ProperSpace.isCompact_closedBall _ _).eventually_forall_of_forall_eventually
        fun e he ↦ ?_
      have hmem : (e, s₀) ∈ W := hr ⟨he, Metric.ball_subset_closedBall hs₀⟩
      have hcont : ∀ j, ContinuousAt (fun z : V × E ↦ (z.2, ψ j z.1)) (s₀, e) := fun j ↦
        (continuous_snd.prodMk ((hψ j).2.1.comp continuous_fst)).continuousAt
      refine (eventually_all.2 fun j ↦ (hcont j).eventually_mem
        (hW.mem_nhds (by rw [(hψ j).1]; exact hmem))).and
          (eventually_all.2 fun i : Fin (m + 1) ↦ ?_)
      have hj : ContinuousAt (fibreIterate (i : ℕ) g) (e, s₀) :=
        (hg.2 i).continuousAt (hW.mem_nhds hmem)
      have h : ContinuousAt (fun z : V × E ↦
          ∑ j, c j • fibreIterate i g (z.2, ψ j z.1) - fibreIterate i g (z.2, z.1)) (s₀, e) :=
        (tendsto_finsetSum _ fun j _ ↦ (hj.comp_of_eq (hcont j) (by simp [(hψ j).1])).const_smul
          (c j)).sub (hj.comp_of_eq (f := fun z : V × E ↦ (z.2, z.1))
            (continuous_snd.prodMk continuous_fst).continuousAt rfl)
      refine h.norm.eventually_lt continuousAt_const ?_
      simp only [(hψ _).1, ← Finset.sum_smul, hc, one_smul, sub_self, norm_zero]
      exact hδ
    obtain ⟨U, hUsub, hUo, hsU⟩ := eventually_nhds_iff.1 (hev.and (hO.mem_nhds hsO))
    have hdom : ∀ j, ∀ x ∈ Metric.ball p.1 r ×ˢ U, (x.1, ψ j x.2) ∈ W := fun j x hx ↦
      ((hUsub x.2 hx.2).1 x.1 (Metric.ball_subset_closedBall hx.1)).1 j
    have hBU : IsOpen (Metric.ball p.1 r ×ˢ U) := Metric.isOpen_ball.prod hUo
    have hterm : ∀ j, ContDiffOn ℝ ∞ (fun x : E × V ↦ g (x.1, ψ j x.2))
        (Metric.ball p.1 r ×ˢ U) := fun j ↦ (hψ j).2.2.mono fun x hx ↦ hdom j x hx
    refine ⟨fun x ↦ ∑ j, c j • g (x.1, ψ j x.2), U, hUo, hsU,
      ContDiffOn.sum fun j _ ↦ (hterm j).const_smul _,
      fun x hx ↦ ⟨fun hxH ↦ hexact x.2 ⟨(hUsub x.2 hx.2).2, hxH⟩ x.1 fun j ↦ hdom j x hx,
        fun i hi ↦ ?_⟩⟩
    rw [fibreIterate_sum Finset.univ (g := fun j (x : E × V) ↦ c j • g (x.1, ψ j x.2))
      (fun j _ ↦ isSmoothAlongFibres_of_contDiffOn hBU ((hterm j).const_smul _)) hx i]
    refine le_of_eq_of_le (congrArg (fun v ↦ ‖v - fibreIterate i g x‖) ?_)
      (((hUsub x.2 hx.2).1 x.1 (Metric.ball_subset_closedBall hx.1)).2
        ⟨i, Nat.lt_succ_of_le hi⟩).le
    exact Finset.sum_congr rfl fun j _ ↦ fibreIterate_param_smul (c := fun _ ↦ c j)
      (isSmoothAlongFibres_of_contDiffOn hBU (hterm j)) hx i
  choose k U hUo hsU hk hkU using hU
  obtain ⟨β, hβ⟩ := exists_smoothPartition Metric.isOpen_ball U hUo
    fun s hs ↦ mem_iUnion.2 ⟨⟨s, hs⟩, hsU _⟩
  have hρ : IsSmoothPartition (Metric.ball p.1 r ×ˢ Metric.ball p.2 r)
      (fun j ↦ Metric.ball p.1 r ×ˢ U j) (fun j x ↦ β j x.2) := by
    refine ⟨fun j ↦ (hβ.contDiffOn j).comp contDiffOn_snd fun x hx ↦ hx.2,
      fun j x ↦ hβ.nonneg j _, fun x hx ↦ ?_⟩
    obtain ⟨t, N, hN, hxN, hNM, hNU, hy⟩ := hβ.exists_finset x.2 hx.2
    exact ⟨t, Metric.ball p.1 r ×ˢ N, Metric.isOpen_ball.prod hN, ⟨hx.1, hxN⟩,
      Set.prod_mono Subset.rfl hNM, fun j hj ↦ Set.prod_mono Subset.rfl (hNU j hj),
      fun y hy' ↦ hy y.2 hy'.2⟩
  refine ⟨fun x ↦ ∑ᶠ j, β j x.2 • k j x, ?_, fun q hq hqH ↦ hρ.glue_mem_convex k hq
    (convex_singleton (g q)) fun j hj ↦ (hkU j q hj).1 hqH, fun q hq i hi ↦ ?_⟩
  · have := hρ.contDiffOn_glue (g := k) isOpen_univ (fun j ↦ Metric.isOpen_ball.prod (hUo j))
      fun j ↦ (hk j).mono inter_subset_left
    rwa [inter_univ] at this
  obtain ⟨t, N, hN, hqN, hNB, hNU, hsum, heq⟩ := hρ.exists_eqOn_sum k hq
  have hsm : ∀ j ∈ t, IsSmoothAlongFibres (k j) N := fun j hj ↦
    (isSmoothAlongFibres_of_contDiffOn (Metric.isOpen_ball.prod (hUo j)) (hk j)).mono (hNU j hj)
  have hjet : fibreIterate i (fun x : E × V ↦ ∑ᶠ j, β j x.2 • k j x) q =
      ∑ j ∈ t, β j q.2 • fibreIterate i (k j) q := by
    rw [fibreIterate_congr hN heq hqN, fibreIterate_sum t (fun j hj ↦ isSmoothAlongFibres_smul hN
      (isSmoothAlongFibres_of_contDiffOn hN ((hρ.contDiffOn j).mono hNB)) (hsm j hj)) hqN]
    exact Finset.sum_congr rfl fun j hj ↦ fibreIterate_param_smul (hsm j hj) hqN i
  rw [hjet, ← dist_eq_norm]
  exact Metric.mem_closedBall.1 ((convex_closedBall (fibreIterate i g q) δ).sum_mem
    (fun j _ ↦ hβ.nonneg j _) (hsum q hqN) fun j hj ↦ Metric.mem_closedBall.2
      ((dist_eq_norm _ _).trans_le ((hkU j q (hNU j hj hqN)).2 i hi)))

/-- A map smooth along fibres, smooth relative to a closed set of parameters, has a jointly smooth
approximation equal to it over that set and close to it along the fibres, in prescribed orders up
to prescribed bounds, on the members of a locally finite family of compact sets. -/
theorem exists_smoothApproximation_order (hW : IsOpen W) (hg : IsSmoothAlongFibres g W)
    {H : Set V} (hH : IsClosed H) (hgH : IsRelSmooth g W H) {K : ℕ → Set (E × V)}
    (hK : ∀ ν, IsCompact (K ν)) (hKW : ∀ ν, K ν ⊆ W)
    (hfin : ∀ L ⊆ W, IsCompact L → {ν | (K ν ∩ L).Nonempty}.Finite) (m : ℕ → ℕ) {ε : ℕ → ℝ}
    (hε : ∀ ν, 0 < ε ν) :
    ∃ g' : E × V → F, ContDiffOn ℝ ∞ g' W ∧ EqOn g' g (W ∩ Prod.snd ⁻¹' H) ∧
      ∀ ν, ∀ q ∈ K ν, ∀ i ≤ m ν, ‖fibreIterate i g' q - fibreIterate i g q‖ ≤ ε ν := by
  classical
  have := FiniteDimensional.proper ℝ E
  have := FiniteDimensional.proper ℝ V
  have hbox : ∀ p : W, ∃ r > 0, Metric.closedBall p.1.1 r ×ˢ Metric.closedBall p.1.2 r ⊆ W := by
    rintro ⟨p, hp⟩
    obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hW.mem_nhds hp)
    exact ⟨r, hr, by rwa [closedBall_prod_same]⟩
  choose r hr hrsub using hbox
  let Wp : W → Set (E × V) := fun p ↦ Metric.ball p.1.1 (r p) ×ˢ Metric.ball p.1.2 (r p)
  let Kp : W → Set (E × V) := fun p ↦
    Metric.closedBall p.1.1 (r p) ×ˢ Metric.closedBall p.1.2 (r p)
  have hKp : ∀ p, IsCompact (Kp p) := fun p ↦
    (ProperSpace.isCompact_closedBall _ _).prod (ProperSpace.isCompact_closedBall _ _)
  have hWKp : ∀ p, Wp p ⊆ Kp p := fun p ↦
    Set.prod_mono Metric.ball_subset_closedBall Metric.ball_subset_closedBall
  have hWp : ∀ p, IsOpen (Wp p) := fun p ↦ Metric.isOpen_ball.prod Metric.isOpen_ball
  obtain ⟨ρ, hρ⟩ := exists_smoothPartition hW Wp hWp fun q hq ↦
    mem_iUnion.2 ⟨⟨q, hq⟩, Metric.mem_ball_self (hr _), Metric.mem_ball_self (hr _)⟩
  have hρs : ∀ p, IsSmoothAlongFibres (ρ p) W := fun p ↦
    isSmoothAlongFibres_of_contDiffOn hW (hρ.contDiffOn p)
  -- near each of the compact sets finitely many of the functions matter
  have hT : ∀ ν, ∃ T : Finset W, ∀ q ∈ K ν, ∀ p ∉ T, ρ p =ᶠ[𝓝 q] 0 := fun ν ↦ by
    refine (hK ν).induction_on ⟨∅, fun _ h ↦ h.elim⟩ (fun _ _ hst ⟨T, hT⟩ ↦
      ⟨T, fun q hq ↦ hT q (hst hq)⟩) (fun _ _ ⟨T, hT⟩ ⟨T', hT'⟩ ↦ ⟨T ∪ T', fun q hq p hp ↦ ?_⟩)
      fun q hq ↦ ?_
    · rw [Finset.notMem_union] at hp
      exact hq.elim (fun h ↦ hT q h p hp.1) fun h ↦ hT' q h p hp.2
    · obtain ⟨t, N, hN, hqN, -, -, hy⟩ := hρ.exists_finset q (hKW ν hq)
      exact ⟨N, mem_nhdsWithin_of_mem_nhds (hN.mem_nhds hqN), t, fun y hyN p hp ↦
        eventually_of_mem (hN.mem_nhds hyN) fun z hz ↦ (hy z hz).1 p hp⟩
  choose T hT using hT
  -- each box meets finitely many of the compact sets, so one order and one bound serve there
  have hδ : ∀ p : W, ∃ (M : ℕ) (δ : ℝ), 0 < δ ∧ ∀ ν, (K ν ∩ Kp p).Nonempty → m ν ≤ M ∧
      ∀ q ∈ Kp p, ∀ i ≤ m ν, (∑ a ∈ Finset.range (i + 1),
        (i.choose a : ℝ) * ‖fibreIterate a (ρ p) q‖ * δ) ≤ ε ν / ((T ν).card + 1) := fun p ↦ by
    let S := (hfin _ (hrsub p) (hKp p)).toFinset
    have hS : ∀ ν, (K ν ∩ Kp p).Nonempty → ν ∈ S := fun ν h ↦
      (hfin _ (hrsub p) (hKp p)).mem_toFinset.2 h
    have hb : ∀ i, ∃ C, ∀ q ∈ Kp p, (∑ a ∈ Finset.range (i + 1),
        (i.choose a : ℝ) * ‖fibreIterate a (ρ p) q‖) ≤ C := fun i ↦
      (hKp p).bddAbove_image (continuousOn_finsetSum _ fun a _ ↦
        (((hρs p).2 a).mono (hrsub p)).norm.const_mul (i.choose a : ℝ)) |>.imp
          fun C hC q hq ↦ hC (mem_image_of_mem _ hq)
    choose C hC using hb
    obtain ⟨δ, hδpos, hδ⟩ : ∃ δ > 0, ∀ ν ∈ S, ∀ i ∈ Finset.range (m ν + 1),
        C i * δ ≤ ε ν / ((T ν).card + 1) := by
      have h : ∀ ν ∈ S, ∀ i ∈ Finset.range (m ν + 1),
          ∀ᶠ δ in 𝓝[>] (0 : ℝ), C i * δ ≤ ε ν / ((T ν).card + 1) := fun ν _ i _ ↦ by
        refine eventually_nhdsWithin_of_eventually_nhds (Tendsto.eventually_le_const
          (div_pos (hε ν) (Nat.cast_add_one_pos _)) ?_)
        simpa using (tendsto_id (α := ℝ) (x := 𝓝 0)).const_mul (C i)
      obtain ⟨δ, hδ, hδpos⟩ := (((Finset.eventually_all S).2 fun ν hν ↦
        (Finset.eventually_all _).2 (h ν hν)).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
      exact ⟨δ, hδpos, hδ⟩
    refine ⟨S.sup m, δ, hδpos, fun ν hν ↦ ⟨Finset.le_sup (hS ν hν), fun q hq i hi ↦ ?_⟩⟩
    rw [← Finset.sum_mul]
    exact (mul_le_mul_of_nonneg_right (hC i q hq) hδpos.le).trans
      (hδ ν (hS ν hν) i (Finset.mem_range.2 (Nat.lt_succ_of_le hi)))
  choose M δ hδpos hδ using hδ
  choose h hh hhH hhδ using fun p : W ↦
    exists_approximation_box_order hW hg hH hgH (hrsub p) (M p) (hδpos p)
  refine ⟨fun x ↦ ∑ᶠ p, ρ p x • h p x, ?_, fun q hq ↦ hρ.glue_mem_convex h hq.1
    (convex_singleton (g q)) fun p hp ↦ hhH p q hp hq.2, fun ν q hqK i hi ↦ ?_⟩
  · have := hρ.contDiffOn_glue (g := h) isOpen_univ hWp fun p ↦ (hh p).mono inter_subset_left
    rwa [inter_univ] at this
  obtain ⟨t, N, hN, hqN, hNW, hNU, hsum, heq⟩ := hρ.exists_eqOn_sum h (hKW ν hqK)
  have hsh : ∀ p ∈ t, IsSmoothAlongFibres (h p) N := fun p hp ↦
    (isSmoothAlongFibres_of_contDiffOn (hWp p) (hh p)).mono (hNU p hp)
  have hgN := hg.mono hNW
  have hd : ∀ p ∈ t, IsSmoothAlongFibres (fun x ↦ h p x - g x) N := fun p hp ↦
    IsSmoothAlongFibres.congr ((hsh p hp).add (hgN.comp_left (-ContinuousLinearMap.id ℝ F))) hN
      fun x _ ↦ by simp [sub_eq_add_neg]
  have hρd := fun p hp ↦ isSmoothAlongFibres_smul hN ((hρs p).mono hNW) (hd p hp)
  have hg' := (hρ.isSmoothAlongFibres_glue fun p ↦
    isSmoothAlongFibres_of_contDiffOn (hWp p) (hh p)).mono hNW
  have hD : fibreIterate i (fun x ↦ ∑ᶠ p, ρ p x • h p x) q - fibreIterate i g q =
      ∑ p ∈ t, fibreIterate i (fun x ↦ ρ p x • (h p x - g x)) q := by
    rw [← fibreIterate_sub hg' hgN hqN, ← fibreIterate_sum t hρd hqN]
    refine fibreIterate_congr hN (fun x hx ↦ ?_) hqN i
    change (∑ᶠ p, ρ p x • h p x) - g x = _
    rw [show (∑ᶠ p, ρ p x • h p x) = _ from heq hx]
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum x hx, one_smul]
  have hzero : ∀ p ∈ t, p ∉ T ν → fibreIterate i (fun x ↦ ρ p x • (h p x - g x)) q = 0 := by
    intro p _ hp
    obtain ⟨O, hOz, hO, hqO⟩ := eventually_nhds_iff.1 (hT ν q hqK p hp)
    rw [fibreIterate_congr hO (g := fun _ ↦ (0 : F)) (fun x hx ↦ ?_) hqO]
    · simpa using fibreIterate_sum (P := V) (∅ : Finset ℕ) (g := fun _ _ ↦ (0 : F))
        (N := univ) (by simp) (mem_univ q) i
    · change ρ p x • (h p x - g x) = 0
      rw [show ρ p x = 0 from hOz x hx, zero_smul]
  rw [hD, ← Finset.sum_filter_of_ne (p := (· ∈ T ν)) fun p hp hne ↦
    by_contra fun h ↦ hne (hzero p hp h)]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (ε ν / ((T ν).card + 1))
    fun p hp ↦ ?_).trans ?_)
  · obtain ⟨hpt, -⟩ := Finset.mem_filter.1 hp
    have hqp : q ∈ Wp p := hNU p hpt hqN
    obtain ⟨hM, hb⟩ := hδ p ν ⟨q, hqK, hWKp p hqp⟩
    refine (norm_fibreIterate_smul_le hN ((hρs p).mono hNW) (hd p hpt) hqN i).trans
      (le_trans (Finset.sum_le_sum fun a ha ↦ ?_) (hb q (hWKp p hqp) i hi))
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [fibreIterate_sub (hsh p hpt) hgN hqN]
    exact hhδ p q hqp (i - a) ((Nat.sub_le i a).trans (hi.trans hM))
  · rw [nsmul_eq_mul, mul_div_assoc']
    refine (div_le_iff₀ (Nat.cast_add_one_pos _)).2 ?_
    rw [mul_comm (ε ν)]
    refine mul_le_mul_of_nonneg_right ?_ (hε ν).le
    exact (Nat.cast_le.2 (Finset.card_le_card fun p hp ↦ (Finset.mem_filter.1 hp).2)).trans
      (le_add_of_nonneg_right zero_le_one)

end TangleGeneral.Continuous
