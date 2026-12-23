import Canon.Other.Proofs.TQFT.Extended.Diffeomorphism
import Canon.Other.Proofs.TQFT.Extended.OneBordism
import Canon.Other.Proofs.TQFT.Extended.Transport

/-!
# Diffeomorphisms assembled along a cut, and transport of diffeomorphisms

Two pairs of relative diffeomorphisms which are the identity on a band between two levels of a
function combine to one. Relative diffeomorphisms are carried along diffeomorphisms of the ambient
space.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace Canon.SignedSubmanifold

variable {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
  [NormedSpace ℝ V'] {ε : Type*} [InvolutiveNeg ε] {d : ℕ}

/-- One direction of the assembly of two relative diffeomorphisms along a cut. -/
theorem isSignedMap_of_cut {π : V → ℝ} (hπ : Continuous π) {k₁ m k₂ : ℝ} (hk₁ : k₁ < m)
    (hk₂ : m < k₂) {P P' A A' B B' : SignedSubmanifold ε d V}
    (hA : AgreeOn {q | π q < k₂} P A) (hA' : AgreeOn {q | π q < k₂} P' A')
    (hB : AgreeOn {q | k₁ < π q} P B) (hB' : AgreeOn {q | k₁ < π q} P' B') {f f' g g' : V → V}
    (hf : IsSignedMap f A A') (hg : IsSignedMap g B B')
    (hf' : MapsTo f A.carrier A'.carrier ∧ LeftInvOn f' f A.carrier)
    (hg' : MapsTo g B.carrier B'.carrier ∧ LeftInvOn g' g B.carrier)
    (hfA : EqOn f id (A.carrier ∩ {q | k₁ < π q})) (hfA' : EqOn f' id (A'.carrier ∩ {q | k₁ < π q}))
    (hgB : EqOn g id (B.carrier ∩ {q | π q < k₂}))
    (hgB' : EqOn g' id (B'.carrier ∩ {q | π q < k₂})) :
    IsSignedMap (fun q => if π q ≤ m then f q else g q) P P' ∧
      (∀ q ∈ P.carrier, (π q ≤ m → π (f q) ≤ m) ∧ (m < π q → m < π (g q))) := by
  have hmA : ∀ {q}, q ∈ P.carrier → π q < k₂ → q ∈ A.carrier := fun hq h => (hA _ h).1.1 hq
  have hmB : ∀ {q}, q ∈ P.carrier → k₁ < π q → q ∈ B.carrier := fun hq h => (hB _ h).1.1 hq
  have hfix : ∀ {q}, q ∈ A.carrier → k₁ < π (f q) → f q = q := fun {q} hq h => by
    have h1 : f' (f q) = f q := hfA' ⟨hf'.1 hq, h⟩
    rw [hf'.2 hq] at h1
    exact h1.symm
  have hgix : ∀ {q}, q ∈ B.carrier → π (g q) < k₂ → g q = q := fun {q} hq h => by
    have h1 : g' (g q) = g q := hgB' ⟨hg'.1 hq, h⟩
    rw [hg'.2 hq] at h1
    exact h1.symm
  have hside : ∀ q ∈ P.carrier, (π q ≤ m → π (f q) ≤ m) ∧ (m < π q → m < π (g q)) := by
    refine fun q hq => ⟨fun h => ?_, fun h => ?_⟩
    · by_contra hc
      rw [hfix (hmA hq (h.trans_lt hk₂)) (hk₁.trans (not_le.1 hc))] at hc
      exact hc h
    · by_contra hc
      rw [hgix (hmB hq (hk₁.trans h)) ((not_lt.1 hc).trans_lt hk₂)] at hc
      exact hc h
  refine ⟨.of_local (fun q hq => ?_) fun p hp => ?_, hside⟩
  · by_cases h : π q ≤ m
    · simp only [h, if_true]
      exact (hA' _ (((hside q hq).1 h).trans_lt hk₂)).1.2 (hf.1 (hmA hq (h.trans_lt hk₂)))
    · simp only [h, if_false]
      exact (hB' _ (hk₁.trans ((hside q hq).2 (not_le.1 h)))).1.2
        (hg.1 (hmB hq (hk₁.trans (not_le.1 h))))
  rcases lt_or_ge (π p) k₂ with hpk | hpk
  · have heq : ∀ q ∈ P.carrier, π q < k₂ → (if π q ≤ m then f q else g q) = f q := fun q hq h => by
      split_ifs with hm
      · rfl
      · have h1 : g q = q := hgB ⟨hmB hq (hk₁.trans (not_le.1 hm)), h⟩
        have h2 : f q = q := hfA ⟨hmA hq h, hk₁.trans (not_le.1 hm)⟩
        rw [h1, h2]
    refine ⟨A, A', f, hf, ?_, fun v a h => ?_⟩
    · filter_upwards [hπ.continuousAt.eventually (eventually_lt_nhds hpk)] with q hq
      exact ⟨(hA q hq).1, (hA q hq).2, fun h => heq q h hq⟩
    · simp only [heq p hp hpk] at h ⊢
      refine ((hA' (f p) ?_).2 v a).2 h
      show π (f p) < k₂
      rcases le_or_gt (π (f p)) k₁ with h' | h'
      · linarith
      · rwa [hfix (hmA hp hpk) h']
  · have hpk₁ : k₁ < π p := by linarith
    have heq : ∀ q ∈ P.carrier, k₁ < π q → (if π q ≤ m then f q else g q) = g q := fun q hq h => by
      split_ifs with hm
      · have h1 : g q = q := hgB ⟨hmB hq h, hm.trans_lt hk₂⟩
        have h2 : f q = q := hfA ⟨hmA hq (hm.trans_lt hk₂), h⟩
        rw [h1, h2]
      · rfl
    refine ⟨B, B', g, hg, ?_, fun v a h => ?_⟩
    · filter_upwards [hπ.continuousAt.eventually (eventually_gt_nhds hpk₁)] with q hq
      exact ⟨(hB q hq).1, (hB q hq).2, fun h => heq q h hq⟩
    · simp only [heq p hp hpk₁] at h ⊢
      refine ((hB' (g p) ?_).2 v a).2 h
      exact hk₁.trans ((hside p hp).2 (hk₂.trans_le hpk))

/-- Two relative diffeomorphisms which are the identity on the band `k₁ < π < k₂` assemble to one
between submanifolds made of their sources and of their targets. -/
theorem IsDiffeomorphicRel.of_cut {π : V → ℝ} (hπ : Continuous π) {k₁ k₂ : ℝ} (hk : k₁ < k₂)
    {F : Set V} {P P' A A' B B' : SignedSubmanifold ε d V}
    (hA : AgreeOn {q | π q < k₂} P A) (hA' : AgreeOn {q | π q < k₂} P' A')
    (hB : AgreeOn {q | k₁ < π q} P B) (hB' : AgreeOn {q | k₁ < π q} P' B')
    (hAA : IsDiffeomorphicRel (F ∪ {q | k₁ < π q}) A A')
    (hBB : IsDiffeomorphicRel (F ∪ {q | π q < k₂}) B B') : IsDiffeomorphicRel F P P' := by
  obtain ⟨f, f', hf, hf', hff, hff', hfF, hfF'⟩ := hAA
  obtain ⟨g, g', hg, hg', hgg, hgg', hgF, hgF'⟩ := hBB
  obtain ⟨m, hk₁, hk₂⟩ := exists_between hk
  have hl : ∀ {S : SignedSubmanifold ε d V} {G : Set V} {h : V → V},
      EqOn h id (S.carrier ∩ (F ∪ G)) → EqOn h id (S.carrier ∩ G) :=
    fun h => h.mono (inter_subset_inter_right _ subset_union_right)
  obtain ⟨h₁, s₁⟩ := isSignedMap_of_cut hπ hk₁ hk₂ hA hA' hB hB' hf hg ⟨hf.1, hff⟩ ⟨hg.1, hgg⟩
    (hl hfF) (hl hfF') (hl hgF) (hl hgF')
  obtain ⟨h₂, s₂⟩ := isSignedMap_of_cut hπ hk₁ hk₂ hA' hA hB' hB hf' hg' ⟨hf'.1, hff'⟩
    ⟨hg'.1, hgg'⟩ (hl hfF') (hl hfF) (hl hgF') (hl hgF)
  refine ⟨_, _, h₁, h₂, fun q hq => ?_, fun q hq => ?_, fun q hq => ?_, fun q hq => ?_⟩
  · by_cases h : π q ≤ m
    · simp only [h, if_true, (s₁ q hq).1 h]
      exact hff ((hA q (h.trans_lt hk₂)).1.1 hq)
    · simp only [h, if_false, not_le.2 ((s₁ q hq).2 (not_le.1 h))]
      exact hgg ((hB q (hk₁.trans (not_le.1 h))).1.1 hq)
  · by_cases h : π q ≤ m
    · simp only [h, if_true, (s₂ q hq).1 h]
      exact hff' ((hA' q (h.trans_lt hk₂)).1.1 hq)
    · simp only [h, if_false, not_le.2 ((s₂ q hq).2 (not_le.1 h))]
      exact hgg' ((hB' q (hk₁.trans (not_le.1 h))).1.1 hq)
  · by_cases h : π q ≤ m
    · simp only [h, if_true]
      exact hfF ⟨(hA q (h.trans_lt hk₂)).1.1 hq.1, Or.inl hq.2⟩
    · simp only [h, if_false]
      exact hgF ⟨(hB q (hk₁.trans (not_le.1 h))).1.1 hq.1, Or.inl hq.2⟩
  · by_cases h : π q ≤ m
    · simp only [h, if_true]
      exact hfF' ⟨(hA' q (h.trans_lt hk₂)).1.1 hq.1, Or.inl hq.2⟩
    · simp only [h, if_false]
      exact hgF' ⟨(hB' q (hk₁.trans (not_le.1 h))).1.1 hq.1, Or.inl hq.2⟩

/-- Transport carries relative diffeomorphisms to relative diffeomorphisms. -/
theorem IsDiffeomorphicRel.transport {e : V ≃ₜ V'} (h : ContDiff ℝ ∞ e) (h' : ContDiff ℝ ∞ e.symm)
    {F : Set V} {M N : SignedSubmanifold ε d V} (hMN : IsDiffeomorphicRel F M N) :
    IsDiffeomorphicRel (e.symm ⁻¹' F) (M.transport e h h') (N.transport e h h') := by
  obtain ⟨f, g, hf, hg, hgf, hfg, hfF, hgF⟩ := hMN
  refine ⟨e ∘ f ∘ e.symm, e ∘ g ∘ e.symm,
    (isSignedMap_map _ (subset_univ _)).comp (hf.comp (isSignedMap_map_inv _ (subset_univ _))),
    (isSignedMap_map _ (subset_univ _)).comp (hg.comp (isSignedMap_map_inv _ (subset_univ _))),
    fun q hq => ?_, fun q hq => ?_, fun q hq => ?_, fun q hq => ?_⟩
  · simp [hgf ((mem_transport e h h' M q).1 hq)]
  · simp [hfg ((mem_transport e h h' N q).1 hq)]
  · have := hfF ⟨(mem_transport e h h' M q).1 hq.1, hq.2⟩
    simp [this]
  · have := hgF ⟨(mem_transport e h h' N q).1 hq.1, hq.2⟩
    simp [this]

/-- A submanifold is diffeomorphic to its transport relative to the fixed points. -/
theorem isDiffeomorphicRel_transport {e : V ≃ₜ V} (h : ContDiff ℝ ∞ e)
    (h' : ContDiff ℝ ∞ e.symm) (M : SignedSubmanifold ε d V) {F : Set V}
    (hF : ∀ q ∈ F, e q = q) : IsDiffeomorphicRel F M (M.transport e h h') :=
  isDiffeomorphicRel_map _ _ fun q hq =>
    ⟨hF q hq, e.symm_apply_eq.2 (hF q hq).symm⟩

/-- Two successive translations are one. -/
theorem translate_translate (M : SignedSubmanifold ε d (ℝ × V)) (a b : ℝ) :
    (M.translate a).translate b = M.translate (a + b) := by
  refine eq_of_agreeOn_univ fun q _ => ⟨?_, fun v c => ?_⟩
  · simp only [mem_translate, sub_sub, add_comm b a]
  · simp only [hasSign_translate, sub_sub, add_comm b a]

/-- Translation by zero changes nothing. -/
theorem translate_zero (M : SignedSubmanifold ε d (ℝ × V)) : M.translate 0 = M := by
  refine eq_of_agreeOn_univ fun q _ => ⟨?_, fun v c => ?_⟩
  · simp [mem_translate]
  · simp [hasSign_translate]

/-- Translation carries agreement over a set to agreement over its translate. -/
theorem AgreeOn.translate {U : Set (ℝ × V)} {M N : SignedSubmanifold ε d (ℝ × V)}
    (h : AgreeOn U M N) (a : ℝ) :
    AgreeOn {q | (q.1 - a, q.2) ∈ U} (M.translate a) (N.translate a) := by
  intro q hq
  simp only [mem_translate, hasSign_translate]
  exact ⟨(h _ hq).1, fun v c => (h _ hq).2 v c⟩

/-- A transport agrees with a translation where its inverse is one. -/
theorem agreeOn_transport_translate {e : ℝ × V ≃ₜ ℝ × V} (h : ContDiff ℝ ∞ e)
    (h' : ContDiff ℝ ∞ e.symm) (M : SignedSubmanifold ε d (ℝ × V)) (a : ℝ)
    {U : Set (ℝ × V)} (hU : IsOpen U) (heq : ∀ q ∈ U, e.symm q = (q.1 - a, q.2)) :
    AgreeOn U (M.transport e h h') (M.translate a) := by
  intro q hq
  have hd : fderiv ℝ e.symm q = fderiv ℝ (lineTranslation V a).invFun q :=
    (eventuallyEq_of_mem (hU.mem_nhds hq) heq).fderiv_eq
  simp [mem_transport, hasSign_transport, mem_translate, hasSign_translate, heq q hq, hd,
    fderiv_lineTranslation_inv]

/-- A transport agrees with the original where its inverse is the identity. -/
theorem agreeOn_transport_self {e : V ≃ₜ V} (h : ContDiff ℝ ∞ e) (h' : ContDiff ℝ ∞ e.symm)
    (M : SignedSubmanifold ε d V) {U : Set V} (hU : IsOpen U) (heq : ∀ q ∈ U, e.symm q = q) :
    AgreeOn U (M.transport e h h') M := by
  intro q hq
  have hd : fderiv ℝ e.symm q = ContinuousLinearMap.id ℝ V := by
    rw [(eventuallyEq_of_mem (hU.mem_nhds hq) heq).fderiv_eq]
    exact fderiv_id
  simp [mem_transport, hasSign_transport, heq q hq, hd]

end Canon.SignedSubmanifold
