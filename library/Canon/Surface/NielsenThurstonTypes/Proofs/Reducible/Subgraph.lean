/-
A subgraph with a branch which a homeomorphism preserves reduces its class.
-/
import Canon.Lemmas.Surface.FatGraph.BesideLoop
import Canon.Lemmas.Surface.FatGraph.Core
import Canon.Lemmas.Surface.FatGraph.CyclicReduce
import Canon.Lemmas.Surface.FatGraph.EndLoops
import Canon.Bridge.Proofs.Surface.CurveGraph.HomotopicIsotopic
import Canon.Surface.NielsenThurstonTypes.Proofs.Reducible.Multicurve

/-!
# Preserved subgraphs

* `Surface.FatGraph.isReducibleClass_or_forall_isCircleDart`: if a homeomorphism carries the
  closed paths of a proper subgraph into it, up to free homotopy, it is reducible or the core of
  the subgraph consists of boundary circles.
* `Surface.FatGraph.isReducibleClass_of_branch`: with a branch in the subgraph it is reducible.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Surface

namespace FatGraph

variable {X : FatGraph}

theorem isChain_rotate {α : Type*} {R : α → α → Prop} {l : List α} (h : (l ++ l).IsChain R)
    (n : ℕ) : (l.rotate n ++ l.rotate n).IsChain R := by
  induction n generalizing l with
  | zero => simpa using h
  | succ n ih =>
    cases l with
    | nil => simp
    | cons b l =>
      rw [List.rotate_cons_succ]
      refine ih ?_
      have h3 : ((b :: l) ++ (b :: l) ++ (b :: l)).IsChain R :=
        List.IsChain.append_overlap h h (List.cons_ne_nil b l)
      rw [show (b :: l) ++ (b :: l) ++ (b :: l) = [b] ++ ((l ++ [b]) ++ (l ++ [b])) ++ l by simp]
        at h3
      exact (List.isChain_append.1 (List.isChain_append.1 h3).1).2.1

variable {S Sbar : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) 1 S] [TopologicalSpace Sbar] {ι : S → Sbar} {g n : ℕ}
  {o : Manifold.Orientation (𝓡 2) S} {A : Set X.Dart}

/-- A peripheral loop is freely homotopic to a loop off the graph. -/
theorem exists_loopHomotopic_height_ne_zero {γ : ℝ → X.Thickening} (hγ : Continuous γ)
    (hp : Periodic γ 1) (h : IsPeripheralLoop (range γ)) :
    ∃ δ : ℝ → X.Thickening, Continuous δ ∧ Periodic δ 1 ∧ (∀ t, X.height (δ t) ≠ 0) ∧
      LoopHomotopic γ δ := by
  obtain ⟨f, hf, hfC⟩ := h
  have hmem : ∀ t, γ t ∈ range f := fun t =>
    (image_subset_range _ _ : f '' _ ⊆ range f) (hfC.symm ▸ mem_range_self t)
  have hnorm : ∀ t, ∀ z, f z = γ t → ‖(z : ℂ)‖ = 1 := fun t z hz => by
    obtain ⟨z', hz', he⟩ := hfC.symm.subset (mem_range_self t)
    rw [hf.injective (hz.trans he.symm)]
    exact hz'
  let g : ℝ → ↥(Metric.closedBall (0 : ℂ) 1 \ {0}) := fun t =>
    hf.isEmbedding.toHomeomorph.symm ⟨γ t, hmem t⟩
  have hg : Continuous g := hf.isEmbedding.toHomeomorph.symm.continuous.comp (hγ.subtype_mk hmem)
  have hfg : ∀ t, f (g t) = γ t := fun t =>
    congrArg Subtype.val (hf.isEmbedding.toHomeomorph.apply_symm_apply ⟨γ t, hmem t⟩)
  have hgp : ∀ t, g (t + 1) = g t := fun t =>
    hf.injective ((hfg _).trans ((hp t).trans (hfg t).symm))
  -- the part of the punctured disc over the graph is compact, so it keeps away from the centre
  obtain ⟨r, hr0, hr1, hr⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
      ∀ z, X.height (f z) ≤ 0 → r < ‖(z : ℂ)‖ := by
    have hK : IsCompact (f ⁻¹' {z | X.height z ≤ 0}) :=
      hf.isCompact_preimage (X.isCompact_height_le 0)
    rcases (f ⁻¹' {z | X.height z ≤ 0}).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, le_rfl, fun z hz => absurd (show z ∈ (∅ : Set _) from he ▸ hz) (by simp)⟩
    · obtain ⟨z₀, -, hz₀⟩ := hK.exists_isMinOn hne
        (continuous_norm.comp continuous_subtype_val).continuousOn
      have hpos : 0 < ‖(z₀ : ℂ)‖ := norm_pos_iff.2 z₀.2.2
      refine ⟨‖(z₀ : ℂ)‖ / 2, by positivity, ?_, fun z hz => ?_⟩
      · linarith [mem_closedBall_zero_iff.1 z₀.2.1]
      · have : ‖(z₀ : ℂ)‖ ≤ ‖(z : ℂ)‖ := hz₀ hz
        linarith
  let s : ℝ → ℝ := fun u => 1 - (projIcc 0 1 zero_le_one u : ℝ) * (1 - r)
  have hs : ∀ u, r ≤ s u ∧ s u ≤ 1 := fun u => by
    have h0 := (projIcc (0 : ℝ) 1 zero_le_one u).2.1
    have h1 := (projIcc (0 : ℝ) 1 zero_le_one u).2.2
    refine ⟨?_, by simp only [s]; nlinarith⟩
    simp only [s]
    nlinarith
  have hball : ∀ q : ℝ × ℝ, (s q.1 : ℂ) * (g q.2 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 \ {0} :=
    fun q => by
      have h1 := hnorm q.2 _ (hfg q.2)
      refine ⟨?_, fun e => ?_⟩
      · rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, h1, mul_one, Real.norm_eq_abs,
          abs_of_pos (hr0.trans_le (hs q.1).1)]
        exact (hs q.1).2
      · rcases mul_eq_zero.1 (mem_singleton_iff.1 e) with e | e
        · exact (hr0.trans_le (hs q.1).1).ne' (Complex.ofReal_eq_zero.1 e)
        · exact (g q.2).2.2 e
  let H : ℝ × ℝ → X.Thickening := fun q => f ⟨_, hball q⟩
  have hH : Continuous H := hf.continuous.comp (Continuous.subtype_mk
    ((Complex.continuous_ofReal.comp ((continuous_const.sub
      ((continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).mul
        continuous_const)))).mul (continuous_subtype_val.comp (hg.comp continuous_snd))) hball)
  have hHp : ∀ u t, H (u, t + 1) = H (u, t) := fun u t =>
    congrArg f (Subtype.ext (show (s u : ℂ) * (g (t + 1) : ℂ) = _ by rw [hgp]))
  refine ⟨fun t => H (1, t), hH.comp (continuous_const.prodMk continuous_id), hHp 1,
    fun t e => ?_, H, hH, fun t => ?_, fun t => rfl, hHp⟩
  · have h1 := hr _ (le_of_eq e)
    have h2 : ‖(g t : ℂ)‖ = 1 := hnorm t _ (hfg t)
    simp [s, h2, abs_of_pos hr0] at h1
  · refine Eq.trans (congrArg f (Subtype.ext ?_)) (hfg t)
    simp [s]

/-- A closed path of first returns which runs around a boundary cycle in one of the two directions
shows that the cycle stays in the set, or that the other side is a circle of the set. -/
theorem forall_next_mem_or_isCircleDart {B : Set X.Dart} (hB : ∀ d ∈ B, X.τ d ∈ B) {e d : X.Dart}
    {c : List X.Dart} (hec : e ∈ c) (hcB : ∀ x ∈ c, x ∈ B)
    (hchain : (c ++ c).IsChain fun x y => IsReturn X.σ B (X.τ x) y) {n r : ℕ} (hn : 0 < n)
    (hd : X.next^[n] d = d)
    (hc : c = ((List.range n).map (X.next^[·] d)).rotate r ∨
      c = (X.revWalk ((List.range n).map (X.next^[·] d))).rotate r) :
    (∀ k, X.next^[k] e ∈ B) ∨ X.IsCircleDart B (X.τ e) := by
  set P := (List.range n).map (X.next^[·] d) with hP
  have hmemP : ∀ k, X.next^[k] d ∈ P := fun k =>
    List.mem_map.2 ⟨k % n, List.mem_range.2 (Nat.mod_lt _ hn),
      (show IsPeriodicPt X.next n d from hd).iterate_mod_apply k⟩
  rcases hc with rfl | rfl
  · left
    intro k
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 (List.mem_rotate.1 hec)
    rw [← iterate_add_apply]
    exact hcB _ (List.mem_rotate.2 (hmemP _))
  right
  have hPB : ∀ k, X.next^[k] d ∈ B := fun k => by
    have := hB _ (hcB (X.τ (X.next^[k] d))
      (List.mem_rotate.2 (List.mem_map.2 ⟨_, List.mem_reverse.2 (hmemP k), rfl⟩)))
    rwa [X.τ_τ] at this
  obtain ⟨i, hi, hie⟩ : ∃ i, i < n ∧ X.next^[i] d = X.τ e := by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (List.mem_rotate.1 hec)
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hy)
    exact ⟨i, List.mem_range.1 hi, (X.τ_τ _).symm⟩
  set L := X.revWalk P with hL
  have hLchain : (L ++ L).IsChain fun x y => IsReturn X.σ B (X.τ x) y := by
    have hlen : L.length = n := by simp [hL, hP]
    have := isChain_rotate hchain (n - r % n)
    rwa [List.rotate_rotate, ← List.rotate_mod (l := L), hlen,
      show (r + (n - r % n)) % n = 0 by
        conv_lhs => rw [Nat.add_mod]
        rcases Nat.eq_zero_or_pos (r % n) with h0 | h0
        · simp [h0]
        · rw [Nat.mod_eq_of_lt (show n - r % n < n by omega), Nat.add_sub_cancel'
            (Nat.mod_lt _ hn).le, Nat.mod_self],
      List.rotate_zero] at this
  rw [hL, ← revWalk_append, revWalk, List.isChain_map, List.isChain_reverse] at hLchain
  have hstep : ∀ j, IsReturn X.σ B (X.next (X.next^[j] d)) (X.τ (X.next^[j] d)) := fun j => by
    have hj : j % n + 1 < (P ++ P).length := by
      have := Nat.mod_lt j hn
      simp [hP]
      omega
    have := List.isChain_iff_getElem.1 hLchain (j % n) hj
    have e : P ++ P = (List.range (n + n)).map (X.next^[·] d) := by
      rw [hP, List.range_add, List.map_append, List.map_map]
      congr 1
      refine List.map_congr_left fun i _ => ?_
      show _ = X.next^[n + i] _
      rw [add_comm n i, iterate_add_apply, hd]
    simp only [e, List.getElem_map, List.getElem_range, iterate_succ_apply', X.τ_τ,
      (show IsPeriodicPt X.next n d from hd).iterate_mod_apply j] at this
    exact this
  intro k
  rw [← hie, ← iterate_add_apply, ← iterate_add_apply, show k + 1 + i = k + i + 1 by ring]
  refine ⟨hPB _, fun z hz hzv => ?_⟩
  set x := X.next^[k + i] d with hx
  rw [iterate_succ_apply', ← hx] at hzv ⊢
  obtain ⟨m, hm, -, hlt⟩ := hstep (k + i)
  rw [← hx] at hm hlt
  have hper : IsPeriodicPt X.σ (m + 2) (X.τ x) := by
    show (⇑X.σ)^[m + 2] (X.τ x) = X.τ x
    rw [iterate_succ_apply]
    exact hm
  obtain ⟨q, hq⟩ := ((sameVertex_σ (X.τ x)).trans hzv.symm).exists_nat_pow_eq
  rw [Equiv.Perm.coe_pow, ← hper.iterate_mod_apply] at hq
  have hq' := Nat.mod_lt q (show 0 < m + 2 by omega)
  rcases hcase : q % (m + 2) with _ | _ | j <;> rw [hcase] at hq hq'
  · exact Or.inr hq.symm
  · exact Or.inl hq.symm
  · rw [iterate_succ_apply] at hq
    exact absurd hz (hq ▸ hlt j (by omega))

/-- **Preserved subgraphs.**  A homeomorphism which carries the closed paths of a proper subgraph
of a spine into it, up to free homotopy, is reducible, or every edge of the core lies on a circle
which is a boundary cycle on one side only. -/
theorem isReducibleClass_or_forall_isCircleDart (hS : IsPuncturedSurface ι g n)
    (θ : X.Thickening ≃ₜ S) (hleaf : ∀ d, X.σ d ≠ d) (hA : X.IsSubgraph A) (hA' : A ≠ univ)
    (φ : homeoGroup o (∅ : Set S))
    (hinv : ∀ u l, X.IsWalk u l u → (∀ x ∈ l, x ∈ A) → ∃ v m, X.IsWalk v m v ∧ (∀ x ∈ m, x ∈ A) ∧
      LoopHomotopic (φ.1 ∘ θ ∘ X.walkLoop u l) (θ ∘ X.walkLoop v m)) :
    IsReducibleClass (QuotientGroup.mk φ : HomeoMod o (∅ : Set S)) ∨
      ∀ e ∈ X.core A, (X.IsCircleDart (X.core A) e ∨ X.IsCircleDart (X.core A) (X.τ e)) ∧
        ¬ ((∀ k, X.next^[k] e ∈ X.core A) ∧ ∀ k, X.next^[k] (X.τ e) ∈ X.core A) := by
  have hS' := hS
  obtain ⟨hbar, hι, -, -⟩ := hS'
  have hType := hS.isOfType
  have : T2Space S := hType.t2Space
  have : ConnectedSpace S := hType.connectedSpace
  have : PreconnectedSpace X.Thickening :=
    ⟨θ.isPreconnected_preimage.2 (PreconnectedSpace.isPreconnected_univ (α := S))⟩
  have hτB : ∀ d ∈ X.core A, X.τ d ∈ X.core A := fun d hd => τ_mem_core hA hd
  by_contra hcon
  push Not at hcon
  obtain ⟨hred, e₀, he₀, hbad⟩ := hcon
  suffices hside : ∀ e ∈ X.core A, (∀ k, X.next^[k] e ∈ X.core A) ∨
      X.IsCircleDart (X.core A) (X.τ e) by
    obtain ⟨h1, h2'⟩ := isCircleDart_or_of_sides
      (fun Q hQ hne => eq_univ_of_preconnectedSpace hQ hne) hleaf hτB
      (fun hu => hA' (univ_subset_iff.1 (hu ▸ core_subset A))) hside he₀
    obtain ⟨k, hk⟩ := hbad h1
    exact h2' ⟨k, hk⟩
  intro e he
  obtain ⟨c, γ, hc, hec, hcB, hcr, hchain, hγc, hγp, hγi, hhom, hoffB⟩ :=
    exists_besideLoop hτB (fun x hx => by
      obtain ⟨y, hy, hxy, hne⟩ := exists_mem_core_head hx
      exact ⟨y, hy, hxy, hne⟩) he
  have hcne : c ≠ [] := List.ne_nil_of_mem hec
  by_cases hper : IsPeripheralLoop (range γ)
  · obtain ⟨δ, hδ, hδp, hδh, hγδ⟩ := exists_loopHomotopic_height_ne_zero hγc hγp hper
    obtain ⟨d, m, r, hm, hd, hcase⟩ := exists_eq_rotate_of_height_ne_zero hleaf hc hcr hcne hδ hδp
      hδh (hhom.symm.trans hγδ)
    exact forall_next_mem_or_isCircleDart hτB hec hcB hchain hm hd hcase
  refine absurd ?_ hred
  -- the curve beside the core is essential
  have hess : IsEssentialCurve (range (θ ∘ γ)) := by
    refine ⟨isSimpleClosedCurve_range_of_periodic (θ.continuous.comp hγc) (hγp.comp θ)
      fun s t h => hγi s t (θ.injective h), fun hb => ?_, fun hp => hper ?_⟩
    · obtain ⟨z, hz⟩ := hb.exists_loopHomotopic_const (θ.continuous.comp hγc) (hγp.comp θ)
        fun t => mem_range_self t
      refine not_loopHomotopic_const hc hcr hcne (θ.symm z) (hhom.symm.trans ?_)
      simpa [comp_def] using hz.comp θ.symm.continuous
    · obtain ⟨f, hf, hfC⟩ := hp
      refine ⟨θ.symm ∘ f, θ.symm.isClosedEmbedding.comp hf, ?_⟩
      rw [image_comp, hfC, ← range_comp]
      simp [comp_def]
  -- its images are freely homotopic to loops in the core
  have hoff : ∀ k, ∃ v m, X.IsWalk v m v ∧ (∀ x ∈ m, x ∈ X.core A) ∧
      LoopHomotopic (⇑(φ.1 ^ k) ∘ θ ∘ γ) (θ ∘ X.walkLoop v m) := fun k => by
    induction k with
    | zero => exact ⟨e, c, hc, hcB, by simpa [comp_def] using hhom.comp θ.continuous⟩
    | succ k ih =>
      obtain ⟨v, m, hv, hm, hh⟩ := ih
      obtain ⟨v', m', hv', hm', hh'⟩ := hinv v m hv fun x hx => core_subset A (hm x hx)
      obtain ⟨w, m'', hw, hwr, hsub, hh''⟩ := exists_isReduced_loopHomotopic hv'
      refine ⟨w, m'', hw, fun x hx => ⟨w, m'', hw, hwr, fun y hy => hm' y (hsub y hy), hx⟩, ?_⟩
      have h1 := hh.comp φ.1.continuous
      have h2'' := hh''.comp θ.continuous
      simp only [comp_def] at h1 h2'' hh' ⊢
      simpa [pow_succ'] using (h1.trans hh').trans h2''
  obtain ⟨𝒞, h𝒞, hiso⟩ := hS.exists_isEssentialMulticurve_of_orbit φ.1
    (θ.continuous.comp hγc) (hγp.comp θ) (fun s t h => hγi s t (θ.injective h)) hess
    fun k _ => by
      obtain ⟨v, m, -, hm, hh⟩ := hoff k
      refine ⟨_, hh, disjoint_left.2 ?_⟩
      rintro _ ⟨t, rfl⟩ ⟨a, ha⟩
      exact hoffB v m hm a _ (θ.injective ha)
  exact ⟨φ, rfl, 𝒞, h𝒞, hiso⟩

/-- **Preserved subgraphs with a branch.**  A homeomorphism which carries the closed paths of a
proper subgraph of a spine into it, up to free homotopy, is reducible if the subgraph has two
darts or more at each of its vertices and three at one of them. -/
theorem isReducibleClass_of_branch (hS : IsPuncturedSurface ι g n) (θ : X.Thickening ≃ₜ S)
    (hleaf : ∀ d, X.σ d ≠ d) (hA : X.IsSubgraph A) (hA' : A ≠ univ) (φ : homeoGroup o (∅ : Set S))
    (hinv : ∀ u l, X.IsWalk u l u → (∀ x ∈ l, x ∈ A) → ∃ v m, X.IsWalk v m v ∧ (∀ x ∈ m, x ∈ A) ∧
      LoopHomotopic (φ.1 ∘ θ ∘ X.walkLoop u l) (θ ∘ X.walkLoop v m))
    (htwo : ∀ a ∈ A, ∃ z ∈ A, X.SameVertex (X.τ a) z ∧ z ≠ X.τ a) {a b c : X.Dart} (ha : a ∈ A)
    (hb : b ∈ A) (hc : c ∈ A) (hab : X.SameVertex a b) (hac : X.SameVertex a c) (hne : a ≠ b)
    (hca : c ≠ a) (hcb : c ≠ b) :
    IsReducibleClass (QuotientGroup.mk φ : HomeoMod o (∅ : Set S)) := by
  have hcore : X.core A = A := Subset.antisymm (core_subset A) fun e he => by
    obtain ⟨l, γ, hl, hel, hlA, hr, -⟩ := exists_besideLoop hA htwo he
    exact ⟨e, l, hl, hr, hlA, hel⟩
  refine (isReducibleClass_or_forall_isCircleDart hS θ hleaf hA hA' φ hinv).resolve_right
    fun h => ?_
  rw [hcore] at h
  rcases eq_or_eq_of_circles (A := A) (hcore.symm ▸ fun e he => (h e he).1) (hcore.symm ▸ ha)
    (hcore.symm ▸ hb) (hcore.symm ▸ hc) hab hac hne with e | e
  exacts [hca e, hcb e]

end FatGraph

end Surface

end
