import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.BoxPush
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.ModificationBoxAt
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Incidence

/-!
# The invariant of admissible connected triples is one number

An admissible connected triple has a value: either one of a computable presentation or one of a
modification. Any two modifications have the same value: each is compared with a modification in
a small box off its own, through a modification in both boxes, and the two small boxes are taken
disjoint.

## Main results

* `Canon.ColouredTriple.exists_isExtendedCGPInvariant`
* `Canon.ColouredTriple.IsExtendedCGPInvariant.eq`
-/

noncomputable section

open CategoryTheory Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.ColouredTriple

open UnrolledWeightModule

variable {r : ℕ} [r.AtLeastTwo] {X : ColouredTriple r}

/-- A continuous injective real function does not take its greatest value at an inner point. -/
private lemma not_max_of_injOn {g : ℝ → ℝ} {t δ : ℝ} (hδ : 0 < δ)
    (hg : ContinuousOn g (Icc (t - δ) (t + δ))) (hi : InjOn g (Icc (t - δ) (t + δ))) :
    ∃ s ∈ Icc (t - δ) (t + δ), g t < g s := by
  by_contra! h
  have ha : t - δ ∈ Icc (t - δ) (t + δ) := left_mem_Icc.2 (by linarith)
  have hb : t + δ ∈ Icc (t - δ) (t + δ) := right_mem_Icc.2 (by linarith)
  have ht : t ∈ Icc (t - δ) (t + δ) := ⟨by linarith, by linarith⟩
  rcases le_total (g (t - δ)) (g (t + δ)) with hle | hle
  · obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc (by linarith)
      (hg.mono (Icc_subset_Icc_right (by linarith))) (show g (t + δ) ∈ Icc (g (t - δ)) (g t) from
        ⟨hle, h _ hb⟩)
    linarith [hi (Icc_subset_Icc_right (by linarith) hs) hb hgs, hs.2]
  · obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc' (by linarith)
      (hg.mono (Icc_subset_Icc_left (by linarith))) (show g (t - δ) ∈ Icc (g (t + δ)) (g t) from
        ⟨hle, h _ ha⟩)
    linarith [hi (Icc_subset_Icc_left (by linarith) hs) ha hgs, hs.1]

/-- The box of a modification is closed in the manifold. -/
lemma IsModificationBox.isClosed_image {P : UnrolledWeightModule r}
    {φ : EuclideanSpace ℝ (Fin 3) → X.manifold.carrier} (h : X.IsModificationBox P φ) :
    IsClosed (φ '' modificationBox) :=
  (isCompact_modificationBox.image
    (continuous_iff_continuousAt.2 fun x =>
      (h.isLocalDiffeomorphAt x).contMDiffAt.continuousAt)).isClosed

/-- The strand through the box has inner points outside the box. -/
theorem IsModificationBox.exists_notMem {P : UnrolledWeightModule r}
    {φ : EuclideanSpace ℝ (Fin 3) → X.manifold.carrier} (h : X.IsModificationBox P φ) :
    ∃ e, Projective (X.graph.strandColour e) ∧
      ∃ t ∈ interior (X.graph.domain e), X.graph.curve e t ∉ φ '' modificationBox := by
  obtain ⟨e, t, ht, -, hq⟩ := h.strandsAlong_eq.symm.subset
    ⟨_, ⟨2, ⟨by norm_num, le_rfl⟩, rfl⟩, rfl⟩
  have hcol : X.graph.strandColour e = P := (congrArg Prod.fst hq).symm
  have hpt : X.graph.curve e t = φ !₂[1, 0, 2] := (congrArg (fun q => q.2.1.proj) hq).symm
  refine ⟨e, hcol ▸ h.projective, ?_⟩
  have hbox : (!₂[1, 0, 2] : EuclideanSpace ℝ (Fin 3)) ∈ modificationBox := by
    simp [modificationBox]
  have hint : t ∈ interior (X.graph.domain e) := by
    rcases e with i | i
    · simp [EmbeddedRibbonGraph.domain]
    · rw [show X.graph.domain (.inr i) = Icc (0 : ℝ) 1 from rfl, interior_Icc]
      change t ∈ Icc (0 : ℝ) 1 at ht
      have hend : ∀ b : Fin 2, t ≠ ((b : ℕ) : ℝ) := fun b hb => by
        obtain ⟨⟨c, p⟩, hx⟩ := X.graph.exists_endpoint_eq_inl X.isClosed (i, b)
        obtain ⟨-, -, hat, -⟩ := X.graph.attached i b c p hx
        refine disjoint_left.1 (h.disjoint_coupon c)
          ⟨_, (X.graph.label c).portPoint_mem p, hat.symm⟩ ⟨_, hbox, ?_⟩
        rw [← hpt, hb]
        rfl
      exact ⟨lt_of_le_of_ne ht.1 fun e => hend 0 (by simpa using e.symm),
        lt_of_le_of_ne ht.2 fun e => hend 1 (by simpa using e)⟩
  by_contra! hall
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 isOpen_interior t hint
  set δ' := min (δ / 2) (1 / 4)
  have hδ' : 0 < δ' := lt_min (half_pos hδ) (by norm_num)
  have hsub : Icc (t - δ') (t + δ') ⊆ interior (X.graph.domain e) := fun s hs => hball <| by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hs.1, hs.2, min_le_left (δ / 2) (1 / 4 : ℝ), hδ]
  have hemb : IsOpenEmbedding φ := IsLocalHomeomorph.isOpenEmbedding_of_injective
    (IsLocalDiffeomorph.isLocalHomeomorph h.isLocalDiffeomorphAt) h.injective
  -- the height in the box of the points of the strand
  set g : ℝ → ℝ := fun s => invFun φ (X.graph.curve e s) 2
  have hinv : ∀ x, invFun φ (φ x) = x := leftInverse_invFun h.injective
  have hz : ∀ s ∈ Icc (t - δ') (t + δ'), ∃ z ∈ Icc (0 : ℝ) 2,
      X.graph.curve e s = φ !₂[1, 0, z] := fun s hs => by
    obtain ⟨_, ⟨z, hz, rfl⟩, hq⟩ := h.strandsAlong_eq.subset
      ⟨e, s, interior_subset (hsub hs), hall s (hsub hs), rfl⟩
    exact ⟨z, hz, (congrArg (fun q => q.2.1.proj) hq).symm⟩
  have hc : ContinuousOn (invFun φ ∘ X.graph.curve e) (Icc (t - δ') (t + δ')) := by
    refine ContinuousOn.comp (t := range φ) ?_
      ((X.graph.contMDiffOn_curve e).continuousOn.mono fun s hs => interior_subset (hsub hs))
      fun s hs => ?_
    · rw [hemb.isInducing.continuousOn_iff]
      exact continuousOn_id.congr fun y ⟨x, hx⟩ => by simp [← hx, hinv]
    · obtain ⟨z, -, hs'⟩ := hz s hs
      exact ⟨_, hs'.symm⟩
  have hgc : ContinuousOn g (Icc (t - δ') (t + δ')) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp_continuousOn hc
  have hgi : InjOn g (Icc (t - δ') (t + δ')) := fun a ha b hb hab => by
    obtain ⟨z, -, ha'⟩ := hz a ha
    obtain ⟨w, -, hb'⟩ := hz b hb
    have hzw : z = w := by simpa [g, ha', hb', hinv] using hab
    obtain ⟨-, k, hk, -⟩ := X.graph.exists_shift_of_curve_eq (interior_subset (hsub ha))
      (interior_subset (hsub hb)) (ha'.trans (hzw ▸ hb'.symm))
    have hk1 : |(k : ℝ)| < 1 := by
      rw [abs_lt]
      constructor <;> linarith [ha.1, ha.2, hb.1, hb.2, min_le_right (δ / 2) (1 / 4 : ℝ)]
    obtain rfl : k = 0 := by
      rw [← Int.abs_lt_one_iff]
      exact_mod_cast hk1
    simpa using hk.symm
  obtain ⟨s, hs, hlt⟩ := not_max_of_injOn hδ' hgc hgi
  obtain ⟨z, hz', hs'⟩ := hz s hs
  have hgs : g s = z := by simp [g, hs', hinv]
  have hgt : g t = 2 := by simp [g, hpt, hinv]
  linarith [hz'.2]

/-- A strand with an inner point off a closed set has one that is also another point than a
given one. -/
private lemma exists_ne_notMem {B : Set X.manifold.carrier} (hB : IsClosed B)
    {e : X.graph.Strand} {t : ℝ} (x : X.manifold.carrier)
    (hi : t ∈ interior (X.graph.domain e)) (ht : X.graph.curve e t ∉ B) :
    ∃ s ∈ interior (X.graph.domain e), X.graph.curve e s ∉ B ∧ X.graph.curve e s ≠ x := by
  by_cases hne : X.graph.curve e t = x
  swap
  · exact ⟨t, hi, ht, hne⟩
  have hopen : IsOpen (interior (X.graph.domain e) ∩ X.graph.curve e ⁻¹' Bᶜ) :=
    ((X.graph.contMDiffOn_curve e).continuousOn.mono interior_subset).isOpen_inter_preimage
      isOpen_interior hB.isOpen_compl
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen t ⟨hi, ht⟩
  set d := min (δ / 2) (1 / 2)
  have hd : 0 < d := lt_min (half_pos hδ) (by norm_num)
  obtain ⟨hs, hs'⟩ := hball (show t + d ∈ Metric.ball t δ by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hd]
    linarith [min_le_left (δ / 2) (1 / 2 : ℝ)])
  refine ⟨t + d, hs, hs', fun h => ?_⟩
  obtain ⟨-, k, hk, -⟩ := X.graph.exists_shift_of_curve_eq (interior_subset hi)
    (interior_subset hs) (hne.trans h.symm)
  have hkd : (k : ℝ) = d := by linarith
  have h0 : (0 : ℤ) < k := by exact_mod_cast hkd ▸ hd
  have h1 : k < 1 := by
    have : (k : ℝ) < 1 := hkd ▸ (min_le_right (δ / 2) (1 / 2 : ℝ)).trans_lt (by norm_num)
    exact_mod_cast this
  omega

variable
  (hU : ∀ X : ColouredTriple r, ConnectedSpace X.manifold.carrier →
    ∀ x x' : ℂ, X.IsCGPInvariant x → X.IsCGPInvariant x' → x = x')
  (hmod : ∀ X : ColouredTriple r, ConnectedSpace X.manifold.carrier → ∀ G hG ω',
    X.IsLocalModification G ω' → ∀ x y : ℂ, X.IsCGPInvariant x →
      IsCGPInvariant ⟨X.manifold, G, hG, ω'⟩ y → x = y)
  (hval : ∀ X : ColouredTriple r, ConnectedSpace X.manifold.carrier → X.IsCompatible →
    (∃ γ : C(Circle, ↥X.graph.imageᶜ),
      ∀ m : ℤ, X.omega (loopHomologyClass γ) ≠ QuotientAddGroup.mk (m : ℂ)) →
    ∃ x, X.IsCGPInvariant x)
  (hnon : ∀ (X : ColouredTriple r) G ω', X.IsLocalModification G ω' →
    ∃ γ : C(Circle, ↥G.imageᶜ), ∀ m : ℤ, ω' (loopHomologyClass γ) ≠ QuotientAddGroup.mk (m : ℂ))
  (hin : ∀ X : ColouredTriple r, X.IsCompatible → ∀ P φ, X.IsModificationBox P φ →
    ∃ G ω', X.IsModificationIn φ G ω')
  (hdouble : ∀ X : ColouredTriple r, X.IsCompatible → ∀ φ₁ φ₂ G₁ hG₁ ω₁ G₂ hG₂ ω₂,
    X.IsModificationIn φ₁ G₁ ω₁ → X.IsModificationIn φ₂ G₂ ω₂ →
      Disjoint (φ₁ '' modificationBox) (φ₂ '' modificationBox) →
        ∃ G ω', IsLocalModification ⟨X.manifold, G₁, hG₁, ω₁⟩ G ω' ∧
          IsLocalModification ⟨X.manifold, G₂, hG₂, ω₂⟩ G ω')

include hval hnon in
/-- A modification of a connected triple has a value. -/
lemma IsLocalModification.exists_value (hc : ConnectedSpace X.manifold.carrier) {G ω'}
    (h : X.IsLocalModification G ω') :
    ∃ hG, ∃ y, IsCGPInvariant ⟨X.manifold, G, hG, ω'⟩ y := by
  obtain ⟨γ, hγ⟩ := hnon X G ω' h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨hG, hcomp⟩, -⟩ := id h
  exact ⟨hG, hval ⟨X.manifold, G, hG, ω'⟩ hc hcomp ⟨γ, hγ⟩⟩

include hval hnon hin in
/-- An admissible connected triple has a value. -/
theorem exists_isExtendedCGPInvariant (hc : ConnectedSpace X.manifold.carrier)
    (hX : X.IsAdmissible) : ∃ x, X.IsExtendedCGPInvariant x := by
  obtain ⟨x₀⟩ := hc.toNonempty
  rcases hX.2 x₀ with ⟨e, he, -⟩ | ⟨γ, -, hγ⟩
  · obtain ⟨t, ht⟩ : (interior (X.graph.domain e)).Nonempty := by
      rcases e with i | i
      · simp [EmbeddedRibbonGraph.domain]
      · simp [EmbeddedRibbonGraph.domain, interior_Icc]
    obtain ⟨φ, hφ, -⟩ := X.exists_isModificationBox he ht univ_mem
    obtain ⟨G, ω', hG⟩ := hin X hX.1 _ φ hφ
    have hl := isLocalModification_iff.2 ⟨φ, hG⟩
    obtain ⟨hG, y, hy⟩ := hl.exists_value hval hnon hc
    exact ⟨y, hc, hX, .inr ⟨G, hG, ω', hl, hy⟩⟩
  · obtain ⟨x, hx⟩ := hval X hc hX.1 ⟨γ, hγ⟩
    exact ⟨x, hc, hX, .inl hx⟩

include hmod hval hnon hdouble in
/-- Modifications in disjoint boxes have one value. -/
lemma IsModificationIn.value_eq_of_disjoint (hc : ConnectedSpace X.manifold.carrier)
    (hX : X.IsCompatible) {φ₁ φ₂ G₁ hG₁ ω₁ G₂ hG₂ ω₂} (h₁ : X.IsModificationIn φ₁ G₁ ω₁)
    (h₂ : X.IsModificationIn φ₂ G₂ ω₂)
    (hd : Disjoint (φ₁ '' modificationBox) (φ₂ '' modificationBox)) {x₁ x₂ : ℂ}
    (hx₁ : IsCGPInvariant ⟨X.manifold, G₁, hG₁, ω₁⟩ x₁)
    (hx₂ : IsCGPInvariant ⟨X.manifold, G₂, hG₂, ω₂⟩ x₂) : x₁ = x₂ := by
  obtain ⟨G, ω', hm₁, hm₂⟩ := hdouble X hX φ₁ φ₂ G₁ hG₁ ω₁ G₂ hG₂ ω₂ h₁ h₂ hd
  obtain ⟨hG, y, hy⟩ := hm₁.exists_value (X := ⟨X.manifold, G₁, hG₁, ω₁⟩) hval hnon hc
  exact (hmod ⟨X.manifold, G₁, hG₁, ω₁⟩ hc G hG ω' hm₁ x₁ y hx₁ hy).trans
    (hmod ⟨X.manifold, G₂, hG₂, ω₂⟩ hc G hG ω' hm₂ x₂ y hx₂ hy).symm

include hmod hval hnon hin hdouble in
/-- Any two modifications of a connected triple have one value. -/
theorem IsLocalModification.value_eq (hc : ConnectedSpace X.manifold.carrier)
    (hX : X.IsCompatible) {G₁ hG₁ ω₁ G₂ hG₂ ω₂} (h₁ : X.IsLocalModification G₁ ω₁)
    (h₂ : X.IsLocalModification G₂ ω₂) {x₁ x₂ : ℂ}
    (hx₁ : IsCGPInvariant ⟨X.manifold, G₁, hG₁, ω₁⟩ x₁)
    (hx₂ : IsCGPInvariant ⟨X.manifold, G₂, hG₂, ω₂⟩ x₂) : x₁ = x₂ := by
  obtain ⟨φ₁, h₁⟩ := isLocalModification_iff.1 h₁
  obtain ⟨φ₂, h₂⟩ := isLocalModification_iff.1 h₂
  obtain ⟨P₁, W₁, α₁, f₁, g₁, m₁⟩ := id h₁
  obtain ⟨P₂, W₂, α₂, f₂, g₂, m₂⟩ := id h₂
  obtain ⟨e₁, he₁, t₁, hi₁, ht₁⟩ := m₁.isModificationBox.exists_notMem
  obtain ⟨e₂, he₂, t₂, hi₂, ht₂⟩ := m₂.isModificationBox.exists_notMem
  obtain ⟨s, hsi, hs₂, hne⟩ :=
    exists_ne_notMem m₂.isModificationBox.isClosed_image (X.graph.curve e₁ t₁) hi₂ ht₂
  obtain ⟨U₁, U₂, hU₁, hU₂, hm₁, hm₂, hdU⟩ :=
    t2_separation hne.symm
  obtain ⟨ψ₁, hψ₁, hr₁, -⟩ := X.exists_isModificationBox he₁ hi₁
    (inter_mem (hU₁.mem_nhds hm₁)
      (m₁.isModificationBox.isClosed_image.isOpen_compl.mem_nhds ht₁))
  obtain ⟨ψ₂, hψ₂, hr₂, -⟩ := X.exists_isModificationBox he₂ hsi
    (inter_mem (hU₂.mem_nhds hm₂)
      (m₂.isModificationBox.isClosed_image.isOpen_compl.mem_nhds hs₂))
  obtain ⟨G₃, ω₃, h₃⟩ := hin X hX _ ψ₁ hψ₁
  obtain ⟨G₄, ω₄, h₄⟩ := hin X hX _ ψ₂ hψ₂
  obtain ⟨hG₃, y₃, hy₃⟩ := (isLocalModification_iff.2 ⟨ψ₁, h₃⟩).exists_value hval hnon hc
  obtain ⟨hG₄, y₄, hy₄⟩ := (isLocalModification_iff.2 ⟨ψ₂, h₄⟩).exists_value hval hnon hc
  have key := @IsModificationIn.value_eq_of_disjoint r _ X hmod hval hnon hdouble hc hX
  calc x₁ = y₃ := key h₁ h₃ (disjoint_left.2 fun y hy hy' =>
        (hr₁ (image_subset_range _ _ hy')).2 hy) hx₁ hy₃
    _ = y₄ := key h₃ h₄ (disjoint_left.2 fun y hy hy' => disjoint_left.1 hdU
        (hr₁ (image_subset_range _ _ hy)).1 (hr₂ (image_subset_range _ _ hy')).1) hy₃ hy₄
    _ = x₂ := key h₄ h₂ (disjoint_left.2 fun y hy hy' =>
        (hr₂ (image_subset_range _ _ hy)).2 hy') hy₄ hx₂

include hU hmod hval hnon hin hdouble in
/-- A triple has at most one value. -/
theorem IsExtendedCGPInvariant.eq {x x' : ℂ} (h : X.IsExtendedCGPInvariant x)
    (h' : X.IsExtendedCGPInvariant x') : x = x' := by
  obtain ⟨hc, hX, h | ⟨G, hG, ω', hm, hx⟩⟩ := h
  · obtain ⟨-, -, h' | ⟨G', hG', ω'', hm', hx'⟩⟩ := h'
    · exact hU X hc x x' h h'
    · exact hmod X hc G' hG' ω'' hm' x x' h hx'
  · obtain ⟨-, -, h' | ⟨G', hG', ω'', hm', hx'⟩⟩ := h'
    · exact (hmod X hc G hG ω' hm x' x h' hx).symm
    · exact IsLocalModification.value_eq hmod hval hnon hin hdouble hc hX.1 hm hm' hx hx'

end Canon.ColouredTriple

end
