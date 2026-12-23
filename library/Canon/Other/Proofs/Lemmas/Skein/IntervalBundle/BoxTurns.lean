import Canon.Other.Proofs.Lemmas.Manifold.TangentBundleTopology
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.OuterPiece
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.Adapted
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.TurnPieces
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.Window

/-!
# Half turns and vertically framed regions

Two links that agree outside a closed set, meet its frontier in finitely many points and have
framings along the fibres in it make equally many half turns. So the links of a Kauffman triple in
a window make equally many.
-/

noncomputable section

open Bundle Filter Function Module Set Topology
open scoped Manifold ContDiff

namespace Canon

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold J ∞ M] [T2Space M]

namespace FramedLink

variable (L : FramedLink J M)

omit [T2Space M] in
/-- The framed points of a link form a compact set. -/
lemma isCompact_framedPoints : IsCompact L.support :=
  isCompact_iUnion fun i => Periodic.compact_of_continuous (L.isFramedLinkBand.periodic i)
    one_ne_zero (L.isFramedLinkBand.smooth i).continuous

omit [T2Space M] in
/-- Finitely many points that meet every component cut a link into intervals of its bands with
ends at these points and no inner time over them. -/
theorem exists_cut_pieces {X : Set M} (hX : X.Finite)
    (hmeet : ∀ i, ∃ t, L.curve i t ∈ X) :
    ∃ (ι : Type) (_ : Fintype ι) (P : ι → ℝ → TangentBundle J M) (T : ι → ℝ),
      (∀ k, 0 < T k) ∧ (∀ k, ∃ j c, P k = fun τ => L.band j (c + τ)) ∧
      L.support = ⋃ k, P k '' Icc 0 (T k) ∧
      (∀ k, ∀ t ∈ Ioo 0 (T k), (P k t).proj ∉ X) ∧
      (∀ k, (P k 0).proj ∈ X ∧ (P k (T k)).proj ∈ X) ∧
      ∀ k l, ∀ s ∈ Ioo 0 (T k), ∀ t ∈ Icc 0 (T l), (P k s).proj = (P l t).proj → k = l ∧ s = t := by
  classical
  let S : Fin L.numComponents → Set ℝ := fun j => {t ∈ Ico 0 1 | L.curve j t ∈ X}
  have hfin : ∀ j, (S j).Finite := fun j => by
    refine Set.Finite.of_finite_image (f := L.curve j) (hX.subset ?_) fun s hs t ht e => ?_
    · rintro _ ⟨t, ht, rfl⟩; exact ht.2
    · obtain ⟨-, k, hk⟩ := L.isFramedLinkBand.injective j j s t e
      have h1 : (k : ℝ) < 1 := by linarith [hs.1.1, ht.1.2]
      have h2 : (-1 : ℝ) < k := by linarith [hs.1.2, ht.1.1]
      obtain rfl : k = 0 := by
        have h1' : k < 1 := by exact_mod_cast h1
        have h2' : -1 < k := by exact_mod_cast h2
        omega
      simp at hk; exact hk.symm
  have hint : ∀ j t (k : ℤ), L.curve j (t + k) = L.curve j t := fun j t k => by
    simpa using (L.periodic_curve j).int_mul k t
  have hhit : ∀ j t, L.curve j t ∈ X → ∃ k : ℤ, t - k ∈ S j := fun j t ht =>
    ⟨⌊t⌋, ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩, by
      rwa [← hint j (t - ⌊t⌋) ⌊t⌋, sub_add_cancel]⟩
  -- the next hit after a hit
  let T' : Fin L.numComponents → Finset ℝ := fun j => (hfin j).toFinset
  have hnext : ∀ x : Σ j, ↥(T' j), ∃ n, (x.2 : ℝ) < n ∧ n ≤ x.2 + 1 ∧ L.curve x.1 n ∈ X ∧
      ∀ u ∈ Ioo (x.2 : ℝ) n, L.curve x.1 u ∉ X := by
    rintro ⟨j, t, ht⟩
    obtain ⟨⟨ht0, ht1⟩, htX⟩ : t ∈ S j := (hfin j).mem_toFinset.1 ht
    set N := (T' j ∪ (T' j).image (· + 1)).filter (t < ·)
    have hne : N.Nonempty := ⟨t + 1, Finset.mem_filter.2
      ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht), lt_add_one t⟩⟩
    obtain ⟨hm, hm'⟩ := Finset.mem_filter.1 (N.min'_mem hne)
    refine ⟨N.min' hne, hm', N.min'_le _ (Finset.mem_filter.2
      ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht), lt_add_one t⟩), ?_,
      fun u hu hX' => ?_⟩
    · rcases Finset.mem_union.1 hm with h | h
      · exact ((hfin j).mem_toFinset.1 h).2
      · obtain ⟨v, hv, e⟩ := Finset.mem_image.1 h
        show L.curve j _ ∈ X
        rw [← e, L.periodic_curve j v]
        exact ((hfin j).mem_toFinset.1 hv).2
    · have hu1 : u < t + 1 := hu.2.trans_le (N.min'_le _ (Finset.mem_filter.2
        ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht), lt_add_one t⟩))
      have hmem : u ∈ N := by
        refine Finset.mem_filter.2 ⟨?_, hu.1⟩
        rcases lt_or_ge u 1 with h1 | h1
        · exact Finset.mem_union_left _ ((hfin j).mem_toFinset.2 ⟨⟨by linarith [hu.1], h1⟩, hX'⟩)
        · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨u - 1,
            (hfin j).mem_toFinset.2 ⟨⟨by linarith, by linarith⟩, ?_⟩, sub_add_cancel u 1⟩)
          rwa [← L.periodic_curve j (u - 1), sub_add_cancel]
      exact absurd (N.min'_le _ hmem) (not_le.2 hu.2)
  choose n hlt hle hnX hfree using hnext
  refine ⟨Σ j, ↥(T' j), inferInstance, fun x τ => L.band x.1 (x.2 + τ), fun x => n x - x.2,
    fun x => sub_pos.2 (hlt x), fun x => ⟨x.1, x.2, rfl⟩, ?_, ?_, ?_, ?_⟩
  · refine Subset.antisymm (fun a ha => ?_)
      (iUnion_subset fun x => image_subset_iff.2 fun τ _ => mem_iUnion.2 ⟨x.1, _, rfl⟩)
    obtain ⟨j, x, rfl⟩ := mem_iUnion.1 ha
    obtain ⟨t₀, ht₀⟩ := hmeet j
    obtain ⟨k₀, hk₀⟩ := hhit j t₀ ht₀
    have hne : (T' j).Nonempty := ⟨_, (hfin j).mem_toFinset.2 hk₀⟩
    set m := (T' j).min' hne
    set k := ⌊x - m⌋
    have hx1 : m ≤ x - k := by linarith [Int.floor_le (x - m)]
    have hx2 : x - k < m + 1 := by linarith [Int.lt_floor_add_one (x - m)]
    set B := (T' j).filter (· ≤ x - k)
    have hB : B.Nonempty := ⟨m, Finset.mem_filter.2 ⟨(T' j).min'_mem hne, hx1⟩⟩
    obtain ⟨ht, htx⟩ := Finset.mem_filter.1 (B.max'_mem hB)
    refine mem_iUnion.2 ⟨⟨j, B.max' hB, ht⟩, x - k - B.max' hB, ⟨sub_nonneg.2 htx, ?_⟩, ?_⟩
    · show x - k - B.max' hB ≤ n _ - B.max' hB
      by_contra hlt'
      replace hlt' : n ⟨j, B.max' hB, ht⟩ < x - k := by linarith
      set u := n ⟨j, B.max' hB, ht⟩
      have hu0 : B.max' hB < u := hlt ⟨j, B.max' hB, ht⟩
      have hu1 : u ≤ B.max' hB + 1 := hle ⟨j, B.max' hB, ht⟩
      have huX : L.curve j u ∈ X := hnX ⟨j, B.max' hB, ht⟩
      obtain ⟨⟨hb0, hb1⟩, -⟩ := (hfin j).mem_toFinset.1 ht
      rcases lt_or_ge u 1 with h1 | h1
      · have hmem : u ∈ B := Finset.mem_filter.2
          ⟨(hfin j).mem_toFinset.2 ⟨⟨by linarith, h1⟩, huX⟩, hlt'.le⟩
        linarith [B.le_max' _ hmem]
      · have hmem : u - 1 ∈ T' j := (hfin j).mem_toFinset.2
          ⟨⟨by linarith, by linarith⟩, by rwa [← L.periodic_curve j (u - 1), sub_add_cancel]⟩
        linarith [(T' j).min'_le _ hmem]
    · show L.band j (B.max' hB + (x - k - B.max' hB)) = L.band j x
      rw [add_sub_cancel]
      simpa using (L.isFramedLinkBand.periodic j).sub_int_mul_eq (x := x) k
  · exact fun x τ hτ => hfree x _ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  · refine fun x => ⟨?_, ?_⟩
    · show L.curve x.1 (x.2 + 0) ∈ X
      rw [add_zero]; exact ((hfin x.1).mem_toFinset.1 x.2.2).2
    · show L.curve x.1 (x.2 + (n x - x.2)) ∈ X
      rw [add_sub_cancel]; exact hnX x
  · intro x y s hs t ht e
    obtain ⟨hj, k, hk⟩ := L.isFramedLinkBand.injective x.1 y.1 (x.2 + s) (y.2 + t) e
    obtain ⟨j, a⟩ := x
    obtain ⟨j', b⟩ := y
    obtain rfl : j = j' := hj
    dsimp only at hk e hs ht hfree ⊢
    have hin : L.curve j (a + s) ∉ X :=
      hfree ⟨j, a⟩ _ ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have ht' : t ∈ Ioo 0 (n ⟨j, b⟩ - b) := by
      refine ⟨ht.1.lt_of_ne fun h0 => hin ?_, ht.2.lt_of_ne fun h0 => hin ?_⟩
      · have hc : L.curve j (a + s) = L.curve j (b + t) := e
        rw [hc, ← h0, add_zero]; exact ((hfin j).mem_toFinset.1 b.2).2
      · have hc : L.curve j (a + s) = L.curve j (b + t) := e
        rw [hc, h0, add_sub_cancel]; exact hnX ⟨j, b⟩
    have hbk : L.curve j (b - k) ∈ X := by
      rw [← hint j (b - k) k, sub_add_cancel]; exact ((hfin j).mem_toFinset.1 b.2).2
    have hak : L.curve j (a + k) ∈ X := by
      rw [hint]; exact ((hfin j).mem_toFinset.1 a.2).2
    have heq : (a : ℝ) = b - k := by
      rcases lt_trichotomy (a : ℝ) (b - k) with h | h | h
      · refine absurd hbk (hfree ⟨j, a⟩ _ ⟨h, ?_⟩)
        linarith [ht'.1, hs.2]
      · exact h
      · refine absurd hak (hfree ⟨j, b⟩ _ ⟨?_, ?_⟩)
        · show (b : ℝ) < a + k
          linarith
        · linarith [ht'.2, hs.1]
    obtain ⟨⟨ha0, ha1⟩, -⟩ := (hfin j).mem_toFinset.1 a.2
    obtain ⟨⟨hb0, hb1⟩, -⟩ := (hfin j).mem_toFinset.1 b.2
    obtain rfl : k = 0 := by
      have h1 : (k : ℝ) < 1 := by linarith
      have h2 : (-1 : ℝ) < k := by linarith
      have h1' : k < 1 := by exact_mod_cast h1
      have h2' : -1 < k := by exact_mod_cast h2
      omega
    simp only [Int.cast_zero, sub_zero, add_zero] at heq hk
    exact ⟨by rw [Subtype.ext heq], by linarith⟩

end FramedLink

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  [FiniteDimensional ℝ E'] {o : ManifoldOrientation J M} {p : M → F} {w : TurnForms o}
  {L L' : FramedLink J M}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space M] [FiniteDimensional ℝ E'] in
/-- An interval of a component with moving shadow is a shadow band. -/
lemma isShadowBandAt_band_add (hp : ContMDiff J I ∞ p) {j : Fin L.numComponents} {c τ : ℝ}
    (h : L.shadowVelocity I p j (c + τ) ≠ 0) :
    IsShadowBandAt I p (fun u => L.band j (c + u)) τ := by
  have hb := isShadowBandAt_band hp h
  refine ⟨hb.band.comp (u := fun u => c + u) (by fun_prop) (by simp), ?_⟩
  have e : (curveVelocity J (L.curve j ∘ fun u => c + u) τ : E') =
      curveVelocity J (L.curve j) (c + τ) := by
    rw [curveVelocity_comp (h := fun u => c + u)
      ((L.contMDiff_curve j _).mdifferentiableAt (by simp)) (by fun_prop)]
    simp
  show differential J I p _ (curveVelocity J (L.curve j ∘ fun u => c + u) τ) ≠ 0
  erw [e]
  exact hb.shadow

/-- Links that agree outside a closed set, meet its frontier in finitely many points and have
framings along the fibres in it make equally many half turns. -/
theorem halfTurns_eq_of_vertical (hp : IsLineFibred I J p) {C : Set M} (hC : IsClosed C)
    {X₀ : Set M} (hX₀ : X₀.Finite)
    (hfront : ∀ y ∈ L.image ∪ L'.image, y ∈ C → y ∈ interior C ∨ y ∈ X₀)
    (him : ∀ i t, L.shadowVelocity I p i t ≠ 0) (him' : ∀ i t, L'.shadowVelocity I p i t ≠ 0)
    (hvert : ∀ a ∈ L.support ∪ L'.support, a.proj ∈ C → differential J I p a.proj a.2 = 0)
    (heq : ∀ a, a.proj ∉ C → (a ∈ L.support ↔ a ∈ L'.support)) :
    halfTurns I w p L = halfTurns I w p L' := by
  classical
  have : T2Space (TangentBundle J M) := t2Space_tangentBundle
  set X := X₀ ∪ range (fun i => L.curve i 0) ∪ range (fun i => L'.curve i 0) with hXdef
  have hX : X.Finite := (hX₀.union (finite_range _)).union (finite_range _)
  obtain ⟨ι, _, P, T, hT, hPf, hsupp, hfree, hends, hinj⟩ :=
    L.exists_cut_pieces hX fun i => ⟨0, .inl (.inr ⟨i, rfl⟩)⟩
  obtain ⟨ι', _, P', T', hT', hPf', hsupp', hfree', hends', hinj'⟩ :=
    L'.exists_cut_pieces hX fun i => ⟨0, .inr ⟨i, rfl⟩⟩
  -- an inner part avoiding the cut points is inside or outside
  have hside : ∀ {L₁ : FramedLink J M}, L₁.image ⊆ L.image ∪ L'.image →
      ∀ {Q : ℝ → TangentBundle J M} {S : ℝ}, Continuous Q →
      Q '' Ioo 0 S ⊆ L₁.support → (∀ t ∈ Ioo 0 S, (Q t).proj ∉ X) →
      (∀ t ∈ Ioo 0 S, (Q t).proj ∉ C) ∨ ∀ t ∈ Ioo 0 S, (Q t).proj ∈ interior C := by
    intro L₁ hL₁ Q S hQ hsub hav
    have hc : Continuous fun t => (Q t).proj := (FiberBundle.continuous_proj E' _).comp hQ
    refine (isPreconnected_Ioo.subset_or_subset (u := (fun t => (Q t).proj) ⁻¹' Cᶜ)
      (v := (fun t => (Q t).proj) ⁻¹' interior C) (hC.isOpen_compl.preimage hc)
      (isOpen_interior.preimage hc)
      ((disjoint_compl_left_iff_subset.2 interior_subset).preimage _) fun t ht => ?_).imp
      (fun h t ht => h ht) fun h t ht => h ht
    by_cases hy : (Q t).proj ∈ C
    · exact .inr ((hfront _ (hL₁ ⟨_, hsub ⟨t, ht, rfl⟩, rfl⟩) hy).resolve_right fun h =>
        hav t ht (.inl (.inl h)))
    · exact .inl hy
  have hcontP : ∀ k, Continuous (P k) := fun k => by
    obtain ⟨j, c, e⟩ := hPf k
    rw [e]; exact (L.isFramedLinkBand.smooth j).continuous.comp (by fun_prop)
  have hcontP' : ∀ k, Continuous (P' k) := fun k => by
    obtain ⟨j, c, e⟩ := hPf' k
    rw [e]; exact (L'.isFramedLinkBand.smooth j).continuous.comp (by fun_prop)
  have hsubP : ∀ k, P k '' Icc 0 (T k) ⊆ L.support := fun k =>
    hsupp ▸ subset_iUnion (fun k => P k '' Icc 0 (T k)) k
  have hsubP' : ∀ k, P' k '' Icc 0 (T' k) ⊆ L'.support := fun k =>
    hsupp' ▸ subset_iUnion (fun k => P' k '' Icc 0 (T' k)) k
  have hclos : ∀ {Q : ℝ → TangentBundle J M} {S : ℝ} {Z : Set (TangentBundle J M)}, 0 < S →
      Continuous Q → IsClosed Z → Q '' Ioo 0 S ⊆ Z → Q '' Icc 0 S ⊆ Z :=
    fun {Q S Z} hS hQ hZ h => by
    rw [← closure_Ioo hS.ne]
    exact (image_closure_subset_closure_image hQ).trans (closure_minimal h hZ)
  have hin : ∀ k, ¬(∀ t ∈ Ioo 0 (T k), (P k t).proj ∉ C) →
      ∀ t ∈ Ioo 0 (T k), (P k t).proj ∈ interior C := fun k h =>
    (hside (L₁ := L) subset_union_left (hcontP k) ((image_mono Ioo_subset_Icc_self).trans (hsubP k))
      (hfree k)).resolve_left h
  have hin' : ∀ k, ¬(∀ t ∈ Ioo 0 (T' k), (P' k t).proj ∉ C) →
      ∀ t ∈ Ioo 0 (T' k), (P' k t).proj ∈ interior C := fun k h =>
    (hside (L₁ := L') subset_union_right (hcontP' k)
      ((image_mono Ioo_subset_Icc_self).trans (hsubP' k)) (hfree' k)).resolve_left h
  let Out := {k // ∀ t ∈ Ioo 0 (T k), (P k t).proj ∉ C}
  let In' := {k // ¬∀ t ∈ Ioo 0 (T' k), (P' k t).proj ∉ C}
  let Q : Out ⊕ In' → ℝ → TangentBundle J M := Sum.elim (fun k => P k.1) fun k => P' k.1
  let S : Out ⊕ In' → ℝ := Sum.elim (fun k => T k.1) fun k => T' k.1
  have hpcont : Continuous fun a : TangentBundle J M => a.proj := FiberBundle.continuous_proj E' _
  have houtC : ∀ k : Out, ∀ t ∈ Icc 0 (T k.1), (P k.1 t).proj ∉ interior C := fun k t ht =>
    hclos (hT k.1) (hcontP k.1) (isOpen_interior.isClosed_compl.preimage hpcont)
      (fun _ ⟨s, hs, e⟩ => e ▸ fun h => k.2 s hs (interior_subset h)) ⟨t, ht, rfl⟩
  have hS : ∀ x, 0 < S x := fun x => by
    obtain k | k := x
    exacts [hT k.1, hT' k.1]
  have hZ : IsClosed (⋃ x, Q x '' Icc 0 (S x)) := (isCompact_iUnion fun x => isCompact_Icc.image
    (by obtain k | k := x
        exacts [hcontP k.1, hcontP' k.1])).isClosed
  have hsuppQ : L'.support = ⋃ x, Q x '' Icc 0 (S x) := by
    refine Subset.antisymm ?_ (iUnion_subset ?_)
    · rw [hsupp']
      refine iUnion_subset fun k => hclos (hT' k) (hcontP' k) hZ ?_
      by_cases hk : ∀ t ∈ Ioo 0 (T' k), (P' k t).proj ∉ C
      · rintro _ ⟨t, ht, rfl⟩
        have ha : P' k t ∈ L.support :=
          (heq _ (hk t ht)).2 (hsubP' k ⟨t, Ioo_subset_Icc_self ht, rfl⟩)
        rw [hsupp] at ha
        obtain ⟨l, u, hu, e⟩ := mem_iUnion.1 ha
        have hu' : u ∈ Ioo 0 (T l) := by
          refine ⟨hu.1.lt_of_ne fun h => hfree' k t ht ?_, hu.2.lt_of_ne fun h => hfree' k t ht ?_⟩
          · rw [← e, ← h]; exact (hends l).1
          · rw [← e, h]; exact (hends l).2
        have hl : ∀ s ∈ Ioo 0 (T l), (P l s).proj ∉ C := by
          by_contra hl
          exact hk t ht (interior_subset (e ▸ hin l hl u hu'))
        exact mem_iUnion.2 ⟨.inl ⟨l, hl⟩, u, hu, e⟩
      · exact fun a ⟨t, ht, e⟩ => mem_iUnion.2 ⟨.inr ⟨k, hk⟩, t, Ioo_subset_Icc_self ht, e⟩
    · rintro (k | k)
      · refine hclos (hT k.1) (hcontP k.1) L'.isCompact_framedPoints.isClosed ?_
        rintro _ ⟨t, ht, rfl⟩
        exact (heq _ (k.2 t ht)).1 (hsubP k.1 ⟨t, Ioo_subset_Icc_self ht, rfl⟩)
      · exact hsubP' k.1
  have hband : ∀ k, ∀ t, IsShadowBandAt I p (P k) t := fun k t => by
    obtain ⟨j, c, e⟩ := hPf k
    rw [e]; exact isShadowBandAt_band_add hp.contMDiff (him j _)
  have hband' : ∀ k, ∀ t, IsShadowBandAt I p (P' k) t := fun k t => by
    obtain ⟨j, c, e⟩ := hPf' k
    rw [e]; exact isShadowBandAt_band_add hp.contMDiff (him' j _)
  have hinjQ : ∀ x y, ∀ s ∈ Ioo 0 (S x), ∀ t ∈ Icc 0 (S y),
      (Q x s).proj = (Q y t).proj → x = y ∧ s = t := by
    rintro (k | k) (l | l) s hs t ht e
    · obtain ⟨h1, h2⟩ := hinj k.1 l.1 s hs t ht e
      exact ⟨congrArg Sum.inl (Subtype.ext h1), h2⟩
    · refine absurd (hclos (hT' l.1) (hcontP' l.1) (hC.preimage hpcont)
        (fun _ ⟨u, hu, e'⟩ => by rw [← e']; exact interior_subset (s := C) (hin' l.1 l.2 u hu))
        ⟨t, ht, rfl⟩) ?_
      show (Q (.inr l) t).proj ∉ C
      rw [← e]; exact k.2 s hs
    · exact absurd ((e ▸ hin' k.1 k.2 s hs : (P l.1 t).proj ∈ interior C)) (houtC l t ht)
    · obtain ⟨h1, h2⟩ := hinj' k.1 l.1 s hs t ht e
      exact ⟨congrArg Sum.inr (Subtype.ext h1), h2⟩
  have hzero : ∀ (P₁ : ℝ → TangentBundle J M) (S₁ : ℝ), 0 < S₁ → Continuous P₁ →
      P₁ '' Icc 0 S₁ ⊆ L.support ∪ L'.support → (∀ t ∈ Ioo 0 S₁, (P₁ t).proj ∈ interior C) →
      framingTurn I w p P₁ 0 S₁ = 0 := by
    intro P₁ S₁ hS₁ hc hsub h
    have hmem := hclos hS₁ hc (hC.preimage hpcont) fun _ ⟨u, hu, e⟩ => by
      rw [← e]; exact interior_subset (s := C) (h u hu)
    refine (angleChange_eq (θ := fun _ => 0) continuousOn_const fun t ht => ?_).trans (by simp)
    rw [uIcc_of_le hS₁.le] at ht
    rw [Circle.exp_zero]
    refine (turnValue_eq_one hp (a := 0) ?_).symm
    rw [zero_smul]
    exact hvert _ (hsub ⟨t, ht, rfl⟩) (hmem ⟨t, ht, rfl⟩)
  have h1 := halfTurns_eq_sum_pieces (w := w) hp him hT (fun k t _ => hband k t) hsupp hinj
  have h2 := halfTurns_eq_sum_pieces (w := w) hp him' hS (fun x t _ => by
    obtain k | k := x
    exacts [hband k.1 t, hband' k.1 t]) hsuppQ hinjQ
  simp only [Fintype.sum_sum_type, Q, S, Sum.elim_inl, Sum.elim_inr] at h2
  rw [Finset.sum_eq_zero (fun (k : In') _ => hzero _ _ (hT' k.1) (hcontP' k.1)
    ((hsubP' _).trans subset_union_right) (hin' k.1 k.2)), add_zero] at h2
  rw [← Fintype.sum_subtype_add_sum_subtype (fun k => ∀ t ∈ Ioo 0 (T k), (P k t).proj ∉ C),
    Finset.sum_eq_zero (fun (k : {k // ¬∀ t ∈ Ioo 0 (T k), (P k t).proj ∉ C}) _ =>
      hzero _ _ (hT _) (hcontP _) ((hsubP _).trans subset_union_left) (hin k.1 k.2)),
    add_zero] at h1
  exact_mod_cast h1.trans h2.symm

end Skein

namespace FibreWindow

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  [FiniteDimensional ℝ E'] {o : ManifoldOrientation J M} {p : M → F} {w : TurnForms o}
  {L L' : FramedLink J M} {K : Set (TangentBundle J M)}
  {S S' T : Set (EuclideanSpace ℝ (Fin 3))}

omit [T2Space M] [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- The vertical vector of a window runs along the fibre. -/
lemma differential_tangentMap_vertical (W : FibreWindow I o p) (hp : ContMDiff J I ∞ p)
    (q : EuclideanSpace ℝ (Fin 3)) :
    differential J I p (W.space q) (mfderiv (𝓡 3) J W.space q vertical) = 0 := by
  have hd : DifferentiableAt ℝ planeProj q := contDiff_planeProj.differentiable (by simp) q
  have h1 := mfderiv_comp q (hp.mdifferentiableAt (by simp))
    (W.isPositiveEmbedding.2.1.mdifferentiableAt (x := q) (by simp))
  have h2 := mfderiv_comp q (g := W.base) (f := planeProj)
    (W.isSurfaceWindow.1.mdifferentiableAt (by simp)) hd.mdifferentiableAt
  rw [show p ∘ W.space = W.base ∘ planeProj from funext W.proj_space] at h1
  rw [h1] at h2
  have hz : mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) planeProj q vertical = 0 := by
    rw [mfderiv_eq_fderiv]
    show fderiv ℝ planeProj q vertical = (0 : ℝ × ℝ)
    rw [show planeProj = ⇑((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).prod
      (EuclideanSpace.proj (1 : Fin 3))) from rfl, ContinuousLinearMap.fderiv]
    simp [vertical]
  refine (DFunLike.congr_fun h2 vertical).trans ?_
  show mfderiv 𝓘(ℝ, ℝ × ℝ) I W.base (planeProj q)
    (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) planeProj q vertical) = 0
  rw [hz]
  exact map_zero _

/-- Links with the same rest and models with the same finitely many arms in a window make equally
many half turns. -/
theorem halfTurns_eq_of_agreesWith (hp : IsLineFibred I J p) (W : FibreWindow I o p)
    (hS : IsArmedModel S T) (hS' : IsArmedModel S' T)
    (hfin : {q ∈ T | planeSq q = 49 / 64}.Finite)
    (h : AgreesWith W.space K S L) (h' : AgreesWith W.space K S' L')
    (him : ∀ i t, L.shadowVelocity I p i t ≠ 0) (him' : ∀ i t, L'.shadowVelocity I p i t ≠ 0) :
    halfTurns I w p L = halfTurns I w p L' := by
  set D : Set (EuclideanSpace ℝ (Fin 3)) := {q | planeSq q ≤ 49 / 64 ∧ |q 2| ≤ 1 / 2}
  have hc : ∀ i : Fin 3, Continuous fun q : EuclideanSpace ℝ (Fin 3) => q i := fun i =>
    PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hsq : Continuous planeSq := ((hc 0).pow 2).add ((hc 1).pow 2)
  have hDbox : D ⊆ modelBox := fun q ⟨hq, hq2⟩ i => by
    unfold planeSq at hq
    fin_cases i
    · show |q 0| < 1
      exact (sq_lt_one_iff_abs_lt_one _).1 (by linarith [sq_nonneg (q 1)])
    · show |q 1| < 1
      exact (sq_lt_one_iff_abs_lt_one _).1 (by linarith [sq_nonneg (q 0)])
    · exact lt_of_le_of_lt hq2 (by norm_num)
  have hD : IsCompact D := by
    refine Metric.isCompact_of_isClosed_isBounded ((isClosed_le hsq continuous_const).inter
      (isClosed_le (hc 2).abs continuous_const)) ?_
    refine isBounded_iff_forall_norm_le.2 ⟨2, fun q hq => ?_⟩
    exact (mem_closedBall_zero_iff.1 (Metric.ball_subset_closedBall
      (show q ∈ Metric.ball 0 2 from by
        have hb : ∀ i, q i ^ 2 < 1 := fun i => (sq_lt_one_iff_abs_lt_one _).2 (hDbox hq i)
        rw [mem_ball_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_lt' two_pos, Fin.sum_univ_three]
        simp only [Real.norm_eq_abs, sq_abs]
        linarith [hb 0, hb 1, hb 2])))
  have hopen : IsOpen (W.space '' {q | planeSq q < 49 / 64 ∧ |q 2| < 1 / 2}) :=
    W.isPositiveEmbedding.1.isOpenMap _
      ((isOpen_lt hsq continuous_const).inter (isOpen_lt (hc 2).abs continuous_const))
  have hbox : ∀ {N} {L₁ : FramedLink J M}, AgreesWith W.space K N L₁ → ∀ a ∈ L₁.support,
      ∀ q ∈ D, a.proj = W.space q → q ∈ N ∧ a = tangentMap (𝓡 3) J W.space ⟨q, vertical⟩ :=
    fun {N L₁} hN a ha q hq e =>
      eq_tangentMap_of_mem_support W.isPositiveEmbedding.1 hN ha (hDbox hq) e
  have hin : ∀ a ∈ L.support ∪ L'.support, ∀ q ∈ D, a.proj = W.space q →
      (q ∈ S ∨ q ∈ S') ∧ a = tangentMap (𝓡 3) J W.space ⟨q, vertical⟩ := by
    rintro a (ha | ha) q hq e
    · exact ⟨.inl (hbox h a ha q hq e).1, (hbox h a ha q hq e).2⟩
    · exact ⟨.inr (hbox h' a ha q hq e).1, (hbox h' a ha q hq e).2⟩
  refine halfTurns_eq_of_vertical hp
    (hD.image W.isPositiveEmbedding.1.continuous).isClosed
    (hfin.image W.space) ?_ him him' ?_ ?_
  · rintro y hy ⟨q, hq, rfl⟩
    obtain ⟨a, ha, e⟩ : ∃ a ∈ L.support ∪ L'.support, a.proj = W.space q := by
      rcases hy with ⟨a, ha, e⟩ | ⟨a, ha, e⟩
      exacts [⟨a, .inl ha, e⟩, ⟨a, .inr ha, e⟩]
    obtain ⟨hqS, -⟩ := hin a ha q hq e
    have hq2 : |q 2| < 1 / 2 :=
      lt_of_le_of_lt (hqS.elim (hS.flat q) (hS'.flat q)) (by norm_num)
    rcases hq.1.lt_or_eq with hlt | heq
    · exact .inl (interior_maximal
        (image_mono (t := D) fun u hu => ⟨le_of_lt hu.1, le_of_lt hu.2⟩) hopen
        ⟨q, ⟨hlt, hq2⟩, rfl⟩)
    · refine .inr ⟨q, ⟨?_, heq⟩, rfl⟩
      exact hqS.elim (hS.outer q (by rw [heq]; norm_num)).1 (hS'.outer q (by rw [heq]; norm_num)).1
  · rintro a ha ⟨q, hq, e⟩
    rw [(hin a ha q hq e.symm).2]
    exact W.differential_tangentMap_vertical hp.contMDiff q
  · intro a haC
    have key : ∀ {N N'} {L₁ L₂ : FramedLink J M}, IsArmedModel N T → IsArmedModel N' T →
        AgreesWith W.space K N L₁ → AgreesWith W.space K N' L₂ →
        a ∈ L₁.support → a ∈ L₂.support := by
      intro N N' L₁ L₂ hN hN' h₁ h₂ ha
      rw [h₂.2]
      rw [h₁.2] at ha
      rcases ha with ha | ⟨q, hq, rfl⟩
      · exact .inl ha
      · have hbig : 49 / 64 < planeSq q := lt_of_not_ge fun hle =>
          haC (mem_image_of_mem W.space
            (show q ∈ D from ⟨hle, (hN.flat q hq.1).trans (by norm_num)⟩))
        refine .inr ⟨q, ⟨(hN'.outer q (by linarith)).2 ((hN.outer q (by linarith)).1 hq.1), hq.2⟩,
          rfl⟩
    exact ⟨key hS hS' h h', key hS' hS h' h⟩

omit [T2Space M] [FiniteDimensional ℝ E] [IsManifold I ∞ F] [FiniteDimensional ℝ E'] in
/-- The arms of the crossing meet each circle about the axis in finitely many points. -/
lemma finite_axesModel_circle (c : ℝ) : {q ∈ axesModel | planeSq q = c}.Finite := by
  refine Set.Finite.subset (Set.toFinite {!₂[Real.sqrt c, 0, 0], !₂[-Real.sqrt c, 0, 0],
    !₂[0, Real.sqrt c, 0], !₂[0, -Real.sqrt c, 0]}) fun q ⟨⟨h01, h2⟩, hq⟩ => ?_
  unfold planeSq at hq
  have key : ∀ x : ℝ, x ^ 2 = c → x = Real.sqrt c ∨ x = -Real.sqrt c := fun x hx =>
    sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [Real.sq_sqrt (hx ▸ sq_nonneg x), hx])
  have hext : ∀ a b : ℝ, q 0 = a → q 1 = b → q = !₂[a, b, 0] := fun a b ha hb => by
    ext i; fin_cases i <;> assumption
  rcases mul_eq_zero.1 h01 with h | h
  · rcases key (q 1) (by rw [h] at hq; linarith) with e | e
    · exact .inr (.inr (.inl (hext _ _ h e)))
    · exact .inr (.inr (.inr (hext _ _ h e)))
  · rcases key (q 0) (by rw [h] at hq; linarith) with e | e
    · exact .inl (hext _ _ e h)
    · exact .inr (.inl (hext _ _ e h))

/-- The three links of a Kauffman triple in a window make equally many half turns. -/
theorem halfTurns_eq_of_smoothing (hp : IsLineFibred I J p) (W : FibreWindow I o p)
    {LA LB : FramedLink J M} (h : AgreesWith W.space K crossingModel L)
    (hA : AgreesWith W.space K smoothingModelA LA) (hB : AgreesWith W.space K smoothingModelB LB)
    (hr : L.IsRegularShadow I p) (hrA : LA.IsRegularShadow I p) (hrB : LB.IsRegularShadow I p) :
    halfTurns I w p LA = halfTurns I w p L ∧ halfTurns I w p LB = halfTurns I w p L :=
  ⟨W.halfTurns_eq_of_agreesWith hp isArmedModel_smoothingModelA isArmedModel_crossingModel
      (finite_axesModel_circle _) hA h hrA.immersed hr.immersed,
    W.halfTurns_eq_of_agreesWith hp isArmedModel_smoothingModelB isArmedModel_crossingModel
      (finite_axesModel_circle _) hB h hrB.immersed hr.immersed⟩

end FibreWindow

end Canon

end
