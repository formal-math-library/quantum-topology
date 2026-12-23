import Canon.Other.Proofs.Lemmas.Manifold.ArchPush
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.AdaptedPush
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.Finger.Placing
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.Finger.Window

/-!
# Fingers pushed down to the boundary

After pieces of strands are placed in the collar over the planes, each is pushed down in its
window: a diffeomorphism fixing the boundary makes the graph, below some height `ε` over each
plane, one arch of heights `ε (1 - height b)`, of the given colour, framed across the plane.

## Main results

* `Canon.DecoratedCobordism.exists_fingerPush`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.DecoratedCobordism

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E1 := EuclideanSpace ℝ (Fin 1)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

open Canon.Manifold (halfLineMk halfLineCoord)
open DiscThickening (splitting)

variable {r : ℕ} [r.AtLeastTwo] {R S : DecoratedSurface r} (W : DecoratedCobordism R S)
  {n : ℕ} {κ : Fin n → E2 → S.surface.carrier}

private lemma norm_lt_of_coord {a : E2} {η : ℝ} (h0 : |a 0| < η / 2) (h1 : |a 1| < η / 2) :
    ‖a‖ < η := by
  have e : a = a 0 • EuclideanSpace.single 0 (1 : ℝ) + a 1 • EuclideanSpace.single 1 1 := by
    ext k; fin_cases k <;> simp
  rw [e]
  refine (norm_add_le _ _).trans_lt ?_
  simp [norm_smul]
  linarith

private lemma splitting_symm_apply (a : E2) (u : ℝ) :
    splitting.symm (a, u) = !₂[a 0, a 1, u] := rfl

/-- A strand point over an open upper window, pulled into it, is an inner one. -/
private lemma mem_interior_domain {ψ : W.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ W.Carrier}
    (hψb : ∀ p ∈ (collarModel 2).boundary W.Carrier, ψ p = p)
    (hψc : ∀ k, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, ψ (W.graph.coupon k p) ∉ range W.bordism.outCollar)
    {e : W.graph.Strand} {t : ℝ} (ht : t ∈ W.graph.domain e)
    (hr : ψ (W.graph.curve e t) ∈ range W.bordism.outCollar)
    (hi : ψ (W.graph.curve e t) ∈ (collarModel 2).interior W.Carrier) :
    t ∈ interior (W.graph.domain e) := by
  rcases e with i | i
  · show t ∈ interior (univ : Set ℝ)
    simp
  show t ∈ interior (Icc (0 : ℝ) 1)
  rw [interior_Icc]
  by_contra hn
  obtain ⟨b, rfl⟩ : ∃ b : Fin 2, ((b : ℕ) : ℝ) = t := by
    have ht' : t ∈ Icc (0 : ℝ) 1 := ht
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht' with h | h | h
    exacts [⟨0, by simp [h]⟩, ⟨1, by simp [h]⟩, absurd h hn]
  cases he : W.graph.endpoint (i, b) with
  | inl q =>
    obtain ⟨k, p⟩ := q
    obtain ⟨-, -, h, -⟩ := W.graph.attached i b k p he
    exact hψc k _ ((W.graph.label k).portPoint_mem p) (h ▸ hr)
  | inr q =>
    have hb := W.free_mem_boundary he
    have hfix : ψ (W.graph.curve (Sum.inr i) ((b : ℕ) : ℝ)) =
        W.graph.curve (Sum.inr i) ((b : ℕ) : ℝ) := hψb _ hb
    rw [hfix] at hi
    rw [← (collarModel 2).compl_boundary] at hi
    exact hi hb

/-- Placed strands are pushed down to arches below some height over the planes. -/
theorem exists_fingerPush (hκ : S.IsFingerPlanes κ) (V : UnrolledWeightModule r)
    (hW : W.HasAdaptedCollar)
    (hsite : ∀ i, ∃ e, W.graph.strandColour e = V ∧
      W.graph.curve e 0 ∈ connectedComponent (W.bordism.outFace (κ i 0))) :
    ∃ (Ψ : W.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ W.Carrier) (ε : ℝ), 0 < ε ∧
      IsOrientationPreserving W.bordism.orientation W.bordism.orientation Ψ ∧
      (∀ p ∈ (collarModel 2).boundary W.Carrier, Ψ p = p) ∧
      (∀ k, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, Ψ (W.graph.coupon k p) ∉ range W.bordism.outCollar) ∧
      (∀ (x : S.surface.carrier) (z : EuclideanHalfSpace 1), z.1 0 ≤ ε →
        (∀ i, x ∉ range (κ i)) → ⇑Ψ =ᶠ[𝓝 (W.bordism.outCollar (x, z))] id) ∧
      (∀ i (a : E2) (z : EuclideanHalfSpace 1), z.1 0 ≤ ε →
        (W.bordism.outCollar (κ i a, z) ∈ Ψ '' W.graph.image ↔
          a 0 = 0 ∧ |a 1| ≤ 1 ∧ z.1 0 = ε * (1 - Arch.height (a 1)))) ∧
      ∀ i e, ∀ t ∈ W.graph.domain e, ∀ (a : E2) (z : EuclideanHalfSpace 1), z.1 0 ≤ ε →
        Ψ (W.graph.curve e t) = W.bordism.outCollar (κ i a, z) →
          W.graph.strandColour e = V ∧
          differential (collarModel 2) (collarModel 2) Ψ (W.graph.curve e t)
              (W.graph.band e t).2 =
            differential (collarModel 2) (collarModel 2) W.bordism.outCollar (κ i a, z)
              (differential (𝓡 2) (𝓡 2) (κ i) a (EuclideanSpace.single 0 1), 0) ∧
          ∃ l : ℝ, 0 < l ∧ differential (collarModel 2) (collarModel 2) Ψ (W.graph.curve e t)
              (W.graph.velocity e t) =
            l • differential (collarModel 2) (collarModel 2) W.bordism.outCollar (κ i a, z)
              (differential (𝓡 2) (𝓡 2) (κ i) a (EuclideanSpace.single 1 1),
                (ε * a 1) • EuclideanSpace.single 0 1) := by
  classical
  obtain ⟨ψ, δ, z₀, η, hψo, hψb, hδ, hδz, hη, hψlow, hψc, hbox, hdata⟩ :=
    W.exists_fingerPlacing hκ V hW hsite
  set c := W.bordism.outCollar
  have hc := W.bordism.isOpenEmbedding_outCollar
  set η' := min (η / 2) z₀ with hη'def
  have hη' : 0 < η' := lt_min (half_pos hη) (hδ.trans hδz)
  have hz : ∀ p : E3, 0 ≤ p 2 → halfLineCoord (halfLineMk (splitting p).2) = p 2 := fun p hp =>
    (Manifold.halfLineCoord_mk _).trans (max_eq_left hp)
  have hwin : ∀ (i : Fin n) (a : E2) (z : EuclideanHalfSpace 1),
      c (κ i a, z) = W.window (κ i) (splitting.symm (a, z.1 0)) := fun i a z => by
    rw [W.window_symm, show halfLineMk (z.1 0) = z from Manifold.halfLineMk_coord z]
  set Q : Fin n → E3 → W.Carrier := fun i => W.window (κ i)
  have hQpos : ∀ i (p : E3), 0 < p 2 →
      Q i p ∈ (collarModel 2).interior W.Carrier := fun i p hp => by
    rw [← (collarModel 2).compl_boundary, mem_compl_iff]
    intro hb
    rcases W.bordism.boundary_eq ▸ hb with ⟨q, -, hq⟩ | ⟨q, hq0, hq⟩
    · exact disjoint_left.1 W.bordism.disjoint_collars ⟨q, rfl⟩ ⟨_, hq.symm⟩
    · obtain rfl := hc.injective hq
      have := congrArg halfLineCoord hq0
      rw [hz p hp.le, Manifold.halfLineCoord_zero] at this
      exact hp.ne' this
  -- the placed graph in each window
  set G : Fin n → Set E3 := fun i => {p | 0 ≤ p 2 ∧ Q i p ∈ ψ '' W.graph.image}
  have hGc : ∀ i, IsClosed (G i) := fun i =>
    (isClosed_le continuous_const (EuclideanSpace.proj (2 : Fin 3)).continuous).inter
      (((W.graph.isCompact_image).image ψ.continuous).isClosed.preimage
        (W.continuous_window (hκ.isLocalDiffeomorph i).contMDiff.continuous))
  have hlow : ∀ i, ∀ p ∈ G i, δ ≤ p 2 := fun i p hp => by
    by_contra hlt
    obtain ⟨hp0, m, hm, he⟩ := hp
    have hfix : ψ (Q i p) = Q i p := hψlow _ _ (by
      change halfLineCoord (halfLineMk (splitting p).2) < δ
      rw [hz p hp0]
      exact not_le.1 hlt)
    have hmem : Q i p ∈ W.graph.image := by rwa [ψ.injective (he.trans hfix.symm)] at hm
    obtain ⟨j, hj⟩ := hW.mem_range_point hmem
    exact disjoint_left.1 (hκ.disjoint_points i) ⟨_, rfl⟩ ⟨j, hj⟩
  set Sdom : Fin n → W.graph.Strand → Set ℝ := fun i e =>
    {t | t ∈ interior (W.graph.domain e) ∧ ∃ p, 0 < p 2 ∧ Q i p = ψ (W.graph.curve e t)}
  set γ : Fin n → W.graph.Strand → ℝ → E3 := fun i e t =>
    invFunOn (Q i) {p | 0 ≤ p 2} (ψ (W.graph.curve e t))
  have hleft : ∀ i (p : E3), 0 ≤ p 2 → invFunOn (Q i) {p | 0 ≤ p 2} (Q i p) = p := fun i p hp =>
    (W.injOn_window (hκ.injective i)).leftInvOn_invFunOn hp
  have hγ : ∀ i e, ∀ t ∈ Sdom i e, ContDiffAt ℝ 1 (γ i e) t := by
    rintro i e t ⟨ht, p, hp, he⟩
    have hl := W.isLocalDiffeomorphAt_window (hκ.isLocalDiffeomorph i) hp
    have hR : ContMDiffAt (collarModel 2) (𝓡 3) ∞ (invFunOn (Q i) {p | 0 ≤ p 2}) (Q i p) := by
      refine hl.localInverse_contMDiffAt.congr_of_eventuallyEq ?_
      have h0 : hl.localInverse (Q i p) = p := hl.localInverse_left_inv hl.localInverse_mem_target
      have hpos : ∀ᶠ y in 𝓝 (Q i p), 0 < hl.localInverse y 2 :=
        ((EuclideanSpace.proj (2 : Fin 3)).continuous.continuousAt.comp
          hl.localInverse_contMDiffAt.continuousAt).eventually_mem
          (isOpen_Ioi.mem_nhds (show 0 < hl.localInverse (Q i p) 2 by rw [h0]; exact hp))
      filter_upwards [hpos, hl.localInverse.open_source.mem_nhds hl.localInverse_mem_source]
        with y hy hys
      conv_lhs => rw [← hl.localInverse_right_inv hys]
      exact hleft i _ hy.le
    have hcurve : ContMDiffAt 𝓘(ℝ) (collarModel 2) ∞ (fun u => ψ (W.graph.curve e u)) t :=
      (ψ.contMDiff _).comp t
        ((W.graph.contMDiffOn_curve e).contMDiffAt (mem_interior_iff_mem_nhds.1 ht))
    rw [he] at hR
    exact (contMDiffAt_iff_contDiffAt.1 (hR.comp t hcurve)).of_le
      (show (1 : ℕ∞ω) ≤ ∞ by simp)
  have hGγ : ∀ i, G i ⊆ ⋃ e, γ i e '' Sdom i e := fun i p hp => by
    obtain ⟨hp0, m, hm, he⟩ := id hp
    have hppos : 0 < p 2 := hδ.trans_le (hlow i p hp)
    rcases hm with h | h
    · obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 h
      refine mem_iUnion.2 ⟨e, t, ⟨W.mem_interior_domain hψb hψc ht (he ▸ ⟨_, rfl⟩)
        (he ▸ hQpos i p hppos), p, hppos, he.symm⟩, ?_⟩
      show invFunOn _ _ (ψ (W.graph.curve e t)) = p
      rw [he]
      exact hleft i p hp0
    · obtain ⟨k, q, hq, rfl⟩ := mem_iUnion.1 h
      exact absurd ⟨_, he.symm⟩ (hψc k q hq)
  have hbox' : ∀ i (p : E3), |p 0| < η' → |p 1| < η' → |p 2 - z₀| < η' →
      (p ∈ G i ↔ p 0 = 0 ∧ p 2 = z₀) := fun i p h0 h1 h2 => by
    have hp : 0 ≤ p 2 := by
      linarith [(abs_lt.1 h2).1, min_le_right (η / 2) z₀]
    have hz' : (halfLineMk (splitting p).2).1 0 = p 2 := hz p hp
    have h := hbox i (splitting p).1 (halfLineMk (splitting p).2)
      (norm_lt_of_coord (h0.trans_le (min_le_left _ _)) (h1.trans_le (min_le_left _ _)))
      (by rw [hz']; linarith [min_le_left (η / 2) z₀])
    rw [hz'] at h
    exact (and_iff_right hp).trans h
  choose ε₀ hε₀ hpush using fun i => Arch.exists_fingerDiffeomorph (hGc i) (hγ i) (hGγ i) hδ hδz
    hη' (fun p hp _ => hlow i p hp) (hbox' i)
  obtain ⟨ε, hεi, hε, hεδ⟩ := ((eventually_all.2 fun i => Ioo_mem_nhdsGT (hε₀ i)).and
    (Ioo_mem_nhdsGT hδ)).exists
  choose Φ K s hK hKpos hΦ _hdet hs hs' hline harch using fun i => hpush i ε (hεi i)
  choose Λ hΛo hΛ hΛfix using fun i => W.exists_windowDiffeomorph (hκ.isLocalDiffeomorph i)
    (hκ.injective i) (Φ i) (hK i) (fun p hp => (hKpos i p hp).1) (hΦ i)
  have hsep : ∀ i j, i ≠ j → ∀ p : E3, Q i p ∉ Q j '' K j := fun i j hij p ⟨q, _, e⟩ =>
    disjoint_left.1 (hκ.pairwise_disjoint hij) ⟨_, rfl⟩
      ⟨_, congrArg Prod.fst (hc.injective e)⟩
  -- one diffeomorphism for all windows
  obtain ⟨Θ, hΘo, hΘ, hΘfix⟩ : ∃ Θ : W.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ W.Carrier,
      IsOrientationPreserving W.bordism.orientation W.bordism.orientation Θ ∧
      (∀ i p, 0 ≤ p 2 → Θ (Q i p) = Q i (Φ i p)) ∧
      ∀ m, (∀ i, m ∉ Q i '' K i) → Θ m = m := by
    suffices h : ∀ A : Finset (Fin n), ∃ Θ : W.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ W.Carrier,
        IsOrientationPreserving W.bordism.orientation W.bordism.orientation Θ ∧
        (∀ i ∈ A, ∀ p, 0 ≤ p 2 → Θ (Q i p) = Q i (Φ i p)) ∧
        ∀ m, (∀ i ∈ A, m ∉ Q i '' K i) → Θ m = m by
      obtain ⟨Θ, h1, h2, h3⟩ := h Finset.univ
      exact ⟨Θ, h1, fun i => h2 i (Finset.mem_univ i), fun m hm => h3 m fun i _ => hm i⟩
    intro A
    induction A using Finset.induction with
    | empty =>
      exact ⟨Diffeomorph.refl _ _ _, isOrientationPreserving_id _,
        fun i hi => absurd hi (Finset.notMem_empty i), fun _ _ => rfl⟩
    | @insert j A hj ih =>
      obtain ⟨Θ, hΘo, hΘA, hΘfix⟩ := ih
      refine ⟨Θ.trans (Λ j), ?_, fun i hi p hp => ?_, fun m hm => ?_⟩
      · rw [Diffeomorph.coe_trans]
        exact (hΛo j).comp hΘo ((Λ j).mdifferentiable (by simp)) (Θ.mdifferentiable (by simp))
      · rw [Diffeomorph.coe_trans, comp_apply]
        rcases Finset.mem_insert.1 hi with rfl | hiA
        · rw [hΘfix _ fun k hk => hsep i k (fun e => hj (e ▸ hk)) p]
          exact hΛ i p hp
        · rw [hΘA i hiA p hp]
          exact hΛfix j _ (hsep i j (fun e => hj (e ▸ hiA)) _)
      · rw [Diffeomorph.coe_trans, comp_apply,
          hΘfix m fun i hi => hm i (Finset.mem_insert_of_mem hi)]
        exact hΛfix j m (hm j (Finset.mem_insert_self j A))
  have hrange : ∀ m ∉ range c, Θ m = m := fun m hm => hΘfix m fun i ⟨p, _, e⟩ => hm ⟨_, e⟩
  have hΘinj : Injective (⇑Θ) := Θ.injective
  have hΨapply : ∀ m, (ψ.trans Θ) m = Θ (ψ m) := fun m => rfl
  -- what is in the pushed graph over a plane
  have himage : ∀ i (a : E2) (z : EuclideanHalfSpace 1), z.1 0 ≤ ε →
      (c (κ i a, z) ∈ (ψ.trans Θ) '' W.graph.image ↔
        a 0 = 0 ∧ |a 1| ≤ 1 ∧ z.1 0 = ε * (1 - Arch.height (a 1))) := fun i a z hzε => by
    set p : E3 := splitting.symm (a, z.1 0) with hpdef
    have hp0 : p 0 = a 0 := rfl
    have hp1 : p 1 = a 1 := rfl
    have hp2 : p 2 = z.1 0 := rfl
    have hkey : c (κ i a, z) ∈ (ψ.trans Θ) '' W.graph.image ↔ p ∈ Φ i '' G i := by
      rw [hwin]
      constructor
      · rintro ⟨m, hm, e⟩
        set q := (Φ i).symm p
        have hq : 0 ≤ q 2 := by
          by_cases hqK : q ∈ K i
          · exact (hKpos i q hqK).1.le
          · have := hΦ i q hqK
            rw [(Φ i).apply_symm_apply] at this
            rw [← this, hp2]
            exact z.2
        have hΦq : Φ i q = p := (Φ i).apply_symm_apply p
        refine ⟨q, ⟨hq, m, hm, hΘinj ?_⟩, hΦq⟩
        rw [hΘ i q hq, hΦq]
        exact e
      · rintro ⟨q, ⟨hq, m, hm, e⟩, hqp⟩
        refine ⟨m, hm, ?_⟩
        rw [hΨapply, e, hΘ i q hq, hqp]
    rw [hkey]
    refine (and_iff_left (show p ∈ {p : E3 | p 2 ≤ ε} from hzε)).symm.trans ?_
    rw [← mem_inter_iff, harch i]
    show p 0 = 0 ∧ |p 1| ≤ 1 ∧ p 2 = _ ↔ _
    rw [hp0, hp1, hp2]
  refine ⟨ψ.trans Θ, ε, hε, ?_, fun p hp => ?_, fun k p hp => ?_, fun x z hzε hx => ?_, himage,
    fun i e t ht a z hzε he => ?_⟩
  · rw [Diffeomorph.coe_trans]
    exact hΘo.comp hψo (Θ.mdifferentiable (by simp)) (ψ.mdifferentiable (by simp))
  · rw [hΨapply, hψb p hp]
    refine hΘfix p fun i ⟨q, hq, e⟩ => ?_
    have := hQpos i q (hKpos i q hq).1
    rw [← (collarModel 2).compl_boundary] at this
    exact this (e ▸ hp)
  · rw [hΨapply, hrange _ (hψc k p hp)]
    exact hψc k p hp
  · have hclosed : IsClosed (⋃ i, Q i '' K i) := isClosed_iUnion_of_finite fun i =>
      ((hK i).image (W.continuous_window (hκ.isLocalDiffeomorph i).contMDiff.continuous)).isClosed
    have hopen : IsOpen (c '' {q | halfLineCoord q.2 < δ}) :=
      hc.isOpenMap _ (isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_snd)
        continuous_const)
    filter_upwards [hclosed.isOpen_compl.mem_nhds (fun h => by
        obtain ⟨i, q, -, e⟩ := mem_iUnion.1 h
        exact hx i ⟨_, congrArg Prod.fst (hc.injective e)⟩),
      hopen.mem_nhds ⟨(x, z), show halfLineCoord z < δ from lt_of_le_of_lt hzε hεδ, rfl⟩]
      with m hm ⟨q, hq, hqm⟩
    show Θ (ψ m) = m
    have hfix : ψ m = m := by rw [← hqm]; exact hψlow q.1 q.2 hq
    rw [hfix]
    exact hΘfix m fun i hi => hm (mem_iUnion.2 ⟨i, hi⟩)
  -- what a strand carries along an arch
  obtain ⟨ha0, hb, hzb⟩ := (himage i a z hzε).1
    ⟨_, Or.inl (mem_iUnion.2 ⟨e, t, ht, rfl⟩), he⟩
  set b := a 1
  obtain ⟨hsb, hΦline, hΦe0⟩ := hline i b (abs_le.1 hb)
  set p₀ : E3 := !₂[0, s i b, z₀]
  have hp₀ : 0 < p₀ 2 := by simpa [p₀] using hδ.trans hδz
  have htop : (!₂[0, b, ε * (1 - Arch.height b)] : E3) = splitting.symm (a, z.1 0) := by
    rw [splitting_symm_apply, ha0, hzb]
  have hψeq : ψ (W.graph.curve e t) = Q i p₀ := hΘinj (by
    rw [hΘ i p₀ hp₀.le, hΦline, htop]
    exact he.trans (hwin i a z))
  set a' : E2 := !₂[0, s i b]
  have hp₀a : splitting.symm (a', z₀) = p₀ := by simp [splitting_symm_apply, a', p₀]
  have hmk₀ : (halfLineMk z₀).1 0 = z₀ :=
    (Manifold.halfLineCoord_mk _).trans (max_eq_left (hδ.trans hδz).le)
  obtain ⟨hcol, hband, l, hl, hvel⟩ := hdata i e t ht a' (halfLineMk z₀)
    (by rw [hψeq, hwin, hmk₀, hp₀a])
    (norm_lt_of_coord (by simpa [a'] using half_pos hη)
      (by simpa [a'] using hsb.trans_le (min_le_left _ _)))
    (by rw [hmk₀]; simpa using hη)
  have hsp₀ : splitting p₀ = (a', z₀) := by rw [← hp₀a, splitting.apply_symm_apply]
  have hdQ : ∀ v u, differential (𝓡 3) (collarModel 2) (Q i) p₀ (splitting.symm (v, u)) =
      differential (collarModel 2) (collarModel 2) c (κ i a', halfLineMk z₀)
        (differential (𝓡 2) (𝓡 2) (κ i) a' v, u • EuclideanSpace.single 0 1) := fun v u => by
    rw [W.differential_window (hκ.isLocalDiffeomorph i) hp₀, hsp₀]
  have harchpos : 0 < (Φ i p₀) 2 := by
    rw [hΦline]
    have := Arch.height_le_half b
    simp only [Matrix.cons_val]
    nlinarith
  have hdQ' : ∀ v u, differential (𝓡 3) (collarModel 2) (Q i) (Φ i p₀) (splitting.symm (v, u)) =
      differential (collarModel 2) (collarModel 2) c (κ i a, z)
        (differential (𝓡 2) (𝓡 2) (κ i) a v, u • EuclideanSpace.single 0 1) := fun v u => by
    rw [W.differential_window (hκ.isLocalDiffeomorph i) harchpos, hΦline, htop,
      splitting.apply_symm_apply,
      show halfLineMk (z.1 0) = z from Manifold.halfLineMk_coord z]
  have hchain : ∀ w, differential (collarModel 2) (collarModel 2) Θ (Q i p₀)
      (differential (𝓡 3) (collarModel 2) (Q i) p₀ w) =
        differential (𝓡 3) (collarModel 2) (Q i) (Φ i p₀) (fderiv ℝ (Φ i) p₀ w) := fun w => by
    have hQd := (W.isLocalDiffeomorphAt_window (hκ.isLocalDiffeomorph i) hp₀).mdifferentiableAt
      (show (∞ : ℕ∞ω) ≠ 0 by simp)
    have hQd' := (W.isLocalDiffeomorphAt_window (hκ.isLocalDiffeomorph i) harchpos
      ).mdifferentiableAt (show (∞ : ℕ∞ω) ≠ 0 by simp)
    have e1 := mfderiv_comp p₀ (Θ.mdifferentiable (by simp) (Q i p₀)) hQd
    have e2 := mfderiv_comp p₀ hQd' ((Φ i).mdifferentiable (by simp) p₀)
    have hev : ⇑Θ ∘ Q i =ᶠ[𝓝 p₀] Q i ∘ ⇑(Φ i) := by
      filter_upwards [(EuclideanSpace.proj (2 : Fin 3)).continuous.continuousAt.eventually_mem
        (isOpen_Ioi.mem_nhds (show (0 : ℝ) < p₀ 2 from hp₀))] with y hy
      exact hΘ i y (le_of_lt (show (0 : ℝ) < y 2 from hy))
    rw [hev.mfderiv_eq, e2, mfderiv_eq_fderiv] at e1
    exact (DFunLike.congr_fun e1 w).symm
  have hΨd : ∀ w, differential (collarModel 2) (collarModel 2) (ψ.trans Θ) (W.graph.curve e t) w =
      differential (collarModel 2) (collarModel 2) Θ (Q i p₀)
        (differential (collarModel 2) (collarModel 2) ψ (W.graph.curve e t) w) := fun w => by
    rw [Diffeomorph.coe_trans, differential_comp (Θ.mdifferentiable (by simp) _)
      (ψ.mdifferentiable (by simp) _), hψeq]
    rfl
  have he0 : (EuclideanSpace.single 0 1 : E3) =
      splitting.symm ((EuclideanSpace.single 0 1 : E2), 0) := by
    rw [splitting_symm_apply]
    ext k; fin_cases k <;> simp
  have he1 : (EuclideanSpace.single 1 1 : E3) =
      splitting.symm ((EuclideanSpace.single 1 1 : E2), 0) := by
    rw [splitting_symm_apply]
    ext k; fin_cases k <;> simp
  have hΦe1 : deriv (s i) b • fderiv ℝ (Φ i) p₀ (EuclideanSpace.single 1 1) =
      splitting.symm ((EuclideanSpace.single 1 1 : E2), ε * b) := by
    have hline' : HasDerivAt (fun u => (!₂[0, s i u, z₀] : E3))
        (deriv (s i) b • EuclideanSpace.single 1 1) b := by
      refine ((((hs i).differentiable (by simp) b).hasDerivAt.smul_const
        (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))).add_const
          (!₂[0, 0, z₀] : E3)).congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
      ext k; fin_cases k <;> simp
    have h1 : HasDerivAt (fun u => Φ i !₂[0, s i u, z₀])
        (deriv (s i) b • fderiv ℝ (Φ i) p₀ (EuclideanSpace.single 1 1)) b :=
      (((Φ i).contDiff.differentiable (by simp) p₀).hasFDerivAt.comp_hasDerivAt b hline'
        ).congr_deriv ((fderiv ℝ (Φ i) p₀).map_smul _ _)
    have h2 : HasDerivAt (fun u => (!₂[0, u, ε * (1 - Arch.height u)] : E3))
        (splitting.symm ((EuclideanSpace.single 1 1 : E2), ε * b)) b := by
      have hh : HasDerivAt (fun u => ε * (1 - Arch.height u)) (ε * b) b := by
        have h := ((((hasDerivAt_pow 2 b).const_sub 1).div_const 2).const_sub 1).const_mul ε
        refine h.congr_deriv ?_
        ring
      refine (((hasDerivAt_id b).smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))).add
        (hh.smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))).congr_of_eventuallyEq
          (Eventually.of_forall fun u => ?_) |>.congr_deriv ?_
      · ext k; fin_cases k <;> simp
      · rw [splitting_symm_apply]
        ext k; fin_cases k <;> simp
    refine (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1) b (abs_le.1 hb)).eq_deriv _
      h1.hasDerivWithinAt (h2.hasDerivWithinAt.congr (fun u hu => (hline i u hu).2.1) hΦline)
  refine ⟨hcol, ?_, l / deriv (s i) b, div_pos hl (hs' i b), ?_⟩
  · refine (hΨd _).trans ((congrArg _ hband).trans ?_)
    rw [← zero_smul ℝ (EuclideanSpace.single 0 1 : E1), ← hdQ, ← he0, hchain, hΦe0, he0, hdQ']
  · refine (hΨd _).trans ((congrArg _ hvel).trans ?_)
    rw [← zero_smul ℝ (EuclideanSpace.single 0 1 : E1), ← hdQ, ← he1, map_smul, hchain,
      ← hdQ', ← hΦe1, map_smul, smul_smul, div_mul_cancel₀ _ (hs' i b).ne']

end Canon.DecoratedCobordism
