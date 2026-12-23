import Canon.Other.Proofs.Lemmas.Manifold.EdgeCollar.BoundaryLens
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.BoundaryCurve
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.EdgeLink

/-!
# Boundary edges carry boundary curves

The lens along a boundary edge is a half disc with the arc over it, so that this arc is a boundary
curve. Collapsing the lens to its bottom side makes the arc homotopic to the edge, so it is also a
link on the edge.

## Main results

* `Canon.IdealTriangulation.isEdgeLink_isBoundaryCurve_of_lens`
* `Canon.IdealTriangulation.exists_isEdgeLink_isBoundaryCurve`
-/

noncomputable section

open Set Metric Filter Topology
open scoped Manifold ContDiff

namespace Canon

/-- Half ellipses cover the closed unit disc. -/
lemma exists_halfEllipse_eq_of_mem_closedBall {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    ∃ u ∈ Icc (0 : ℝ) 1, ∃ θ ∈ Icc (0 : ℝ) 1, halfEllipse (2 * θ - 1) u = z := by
  rw [mem_closedBall_zero_iff] at hz
  have hre := abs_le.1 ((Complex.abs_re_le_norm z).trans hz)
  set w := √((1 - z.re) / 2 * (1 - (1 - z.re) / 2))
  have hsq : w ^ 2 = (1 - z.re ^ 2) / 4 := by
    rw [Real.sq_sqrt (mul_nonneg (by linarith) (by linarith))]
    ring
  have him : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
    have h := Complex.sq_norm z
    rw [Complex.normSq_apply] at h
    nlinarith [norm_nonneg z]
  have hw : 0 ≤ w := Real.sqrt_nonneg _
  have habs : |z.im| ≤ 2 * w := abs_le_of_sq_le_sq (by nlinarith) (by linarith)
  refine ⟨(1 - z.re) / 2, ⟨by linarith, by linarith⟩, (1 + z.im / (2 * w)) / 2, ?_, ?_⟩
  · rcases hw.eq_or_lt with e | e
    · norm_num [← e]
    · have h := abs_le.1 habs
      have h1 : -1 ≤ z.im / (2 * w) := by rw [le_div_iff₀ (by linarith)]; linarith
      have h2 : z.im / (2 * w) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      constructor <;> linarith
  · refine Complex.ext ?_ ?_
    · simp only [halfEllipse]
      ring
    · simp only [halfEllipse]
      rcases hw.eq_or_lt with e | e
      · rw [← e, mul_zero] at habs
        rw [show (1 + z.im / (2 * w)) / 2 = 1 / 2 by simp [← e]]
        norm_num
        exact (abs_eq_zero.1 (le_antisymm habs (abs_nonneg _))).symm
      · show (2 * ((1 + z.im / (2 * w)) / 2) - 1) * (2 * w) = z.im
        field_simp
        ring

/-- Half ellipses with the same point away from their ends have the same height. -/
lemma eq_of_halfEllipse_eq_inner {r r' u u' : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (h : halfEllipse r u = halfEllipse r' u') : r = r' := by
  obtain rfl := eq_of_halfEllipse_eq h
  have hw : 0 < √(u * (1 - u)) := Real.sqrt_pos.2 (mul_pos hu.1 (sub_pos.2 hu.2))
  have e : r * (2 * √(u * (1 - u))) = r' * (2 * √(u * (1 - u))) := congrArg Complex.im h
  exact mul_right_cancel₀ (by positivity) e

/-- A map of the square that is constant on each of its two vertical sides factors through the
closed disc, swept out by half ellipses. -/
lemma exists_disc_of_square {X : Type*} [TopologicalSpace X] {Ψ : ℝ × ℝ → X}
    (hc : ContinuousOn Ψ (Icc 0 1 ×ˢ Icc 0 1))
    (h : ∀ u ∈ ({0, 1} : Set ℝ), ∀ θ ∈ Icc (0 : ℝ) 1, ∀ θ' ∈ Icc (0 : ℝ) 1,
      Ψ (u, θ) = Ψ (u, θ')) :
    ∃ f : ℂ → X, ContinuousOn f (closedBall 0 1) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ θ ∈ Icc (0 : ℝ) 1, f (halfEllipse (2 * θ - 1) u) = Ψ (u, θ) := by
  set Q : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1
  set q : ℝ × ℝ → ℂ := fun z => halfEllipse (2 * z.2 - 1) z.1
  have hq : Continuous q := continuous_halfEllipse.comp
    (f := fun z : ℝ × ℝ => (2 * z.2 - 1, z.1)) (by fun_prop)
  have hqQ : MapsTo q Q (closedBall 0 1) := fun z hz =>
    halfEllipse_mem_closedBall (abs_le.2 ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩) hz.1
  have hsur : ∀ z ∈ closedBall (0 : ℂ) 1, ∃ w ∈ Q, q w = z := fun z hz => by
    obtain ⟨u, hu, θ, hθ, e⟩ := exists_halfEllipse_eq_of_mem_closedBall hz
    exact ⟨(u, θ), ⟨hu, hθ⟩, e⟩
  set f : ℂ → X := fun z => Ψ (Function.invFunOn q Q z)
  have hfq : ∀ w ∈ Q, f (q w) = Ψ w := fun w hw => by
    obtain ⟨hm, e⟩ := Function.invFunOn_pos (f := q) (s := Q) ⟨w, hw, rfl⟩
    set w' := Function.invFunOn q Q (q w)
    have e₁ : w'.1 = w.1 := eq_of_halfEllipse_eq e
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hw.1 with h0 | h0 | h0
    · show Ψ (w'.1, w'.2) = Ψ (w.1, w.2)
      rw [e₁]
      exact h _ (.inl h0) _ hm.2 _ hw.2
    · show Ψ (w'.1, w'.2) = Ψ (w.1, w.2)
      rw [e₁]
      exact h _ (.inr h0) _ hm.2 _ hw.2
    · exact congrArg Ψ (Prod.ext e₁
        (by linarith [eq_of_halfEllipse_eq_inner (e₁.symm ▸ h0) e]))
  refine ⟨f, continuousOn_iff_isClosed.2 fun t ht => ?_, fun u hu θ hθ => hfq (u, θ) ⟨hu, hθ⟩⟩
  have hK : IsCompact (Q ∩ Ψ ⁻¹' t) :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
      (hc.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_Icc) ht) inter_subset_left
  refine ⟨q '' (Q ∩ Ψ ⁻¹' t), (hK.image hq).isClosed, Set.ext fun z => ⟨fun hz => ?_, ?_⟩⟩
  · obtain ⟨w, hw, rfl⟩ := hsur z hz.2
    exact ⟨⟨w, ⟨hw, (hfq w hw ▸ hz.1 : Ψ w ∈ t)⟩, rfl⟩, hz.2⟩
  · rintro ⟨⟨w, hw, rfl⟩, hz⟩
    exact ⟨show f (q w) ∈ t from (hfq w hw.1).symm ▸ hw.2, hz⟩

namespace IdealTriangulation

open MarkedSurface

variable {S : MarkedSurface} (T : IdealTriangulation S)

/-- An arc without crossing that is the top side of a square in the surface, with collapsed
vertical sides at marked points and the bottom side on a boundary edge, injective and free of
marked points between these sides, is a link on this edge and a boundary curve. -/
theorem isEdgeLink_isBoundaryCurve_of_lens (hb : S.BoundaryMarked) {L : Link S}
    (hn : L.numCurves = 1) (hcl : L.IsCrossingless)
    (harc : ∀ j, L.isArc j = true ∧ (L.curve j 0 = L.curve j 1 → L.height j 0 = L.height j 1))
    {i : Fin T.numEdges} (hi : (T.edge i).IsBoundary) {Ψ : ℝ × ℝ → S.carrier} {τ : ℝ → ℝ}
    (hτc : ContinuousOn τ (Icc 0 1)) (hτm : StrictMonoOn τ (Icc 0 1)) (hτ0 : τ 0 = 0)
    (hτ1 : τ 1 = 1) (hγΨ : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, L.curve j t = Ψ (τ t, 1))
    (hΨc : ContinuousOn Ψ (Icc 0 1 ×ˢ Icc 0 1))
    (hΨe : ∀ u ∈ ({0, 1} : Set ℝ), Ψ (u, 0) ∈ S.marked ∧
      ∀ θ ∈ Icc (0 : ℝ) 1, Ψ (u, θ) = Ψ (u, 0))
    (hΨi : InjOn Ψ (Ioo 0 1 ×ˢ Icc 0 1))
    (hΨm : ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, Ψ z ∉ S.marked)
    (hΨb : ∀ t ∈ Ioo (0 : ℝ) 1, Ψ (t, 0) ∈ (T.edge i).inner) :
    T.IsEdgeLink i L ∧ L.IsBoundaryCurve := by
  set a := T.edge i
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hτI : MapsTo τ (Icc 0 1) (Icc 0 1) ∧ MapsTo τ (Ioo 0 1) (Ioo 0 1) :=
    ⟨fun t ht => ⟨hτ0 ▸ hτm.monotoneOn h01.1 ht ht.1, hτ1 ▸ hτm.monotoneOn ht h01.2 ht.2⟩,
      fun t ht => ⟨hτ0 ▸ hτm h01.1 (Ioo_subset_Icc_self ht) ht.1,
        hτ1 ▸ hτm (Ioo_subset_Icc_self ht) h01.2 ht.2⟩⟩
  -- the arc is homotopic to the edge through the lens
  set σ : ℝ → S.carrier := fun t => Ψ (t, 0)
  have hσc : ContinuousOn σ (Icc 0 1) :=
    hΨc.comp (f := fun t : ℝ => ((t, 0) : ℝ × ℝ)) (by fun_prop) fun t ht => ⟨ht, h01.1⟩
  have hσi : InjOn σ (Ioo 0 1) := fun s hs t ht e =>
    congrArg Prod.fst (hΨi (x₁ := ((s, 0) : ℝ × ℝ)) ⟨hs, h01.1⟩ ⟨ht, h01.1⟩ e)
  have hσI : σ '' Ioo 0 1 = a.inner := a.image_Ioo_eq_inner hσc hσi
    (hΨe 0 (.inl rfl)).1
    (hΨe 1 (.inr rfl)).1
    (image_subset_iff.2 fun t ht => hΨb t ht)
  obtain ⟨b, hσa⟩ := a.exists_isArcHomotopic hσc hσi hσI
  have hγσ : ∀ j, IsArcHomotopic (L.curve j) σ := fun j => by
    have hconv : ∀ ξ ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        (1 - ξ) * τ t + ξ * t ∈ Icc (0 : ℝ) 1 := fun ξ hξ t ht =>
      (convex_Icc (0 : ℝ) 1) (hτI.1 ht) ht (sub_nonneg.2 hξ.2) hξ.1 (sub_add_cancel 1 ξ)
    refine ⟨fun q => Ψ ((1 - q.1) * τ q.2 + q.1 * q.2, 1 - q.1), ?_, fun t ht => ?_,
      fun t _ => ?_, fun ξ hξ => ?_, fun ξ hξ t ht => ?_⟩
    · refine hΨc.comp (ContinuousOn.prodMk ((ContinuousOn.mul (by fun_prop)
        (hτc.comp continuousOn_snd fun q hq => hq.2)).add (by fun_prop)) (by fun_prop))
        fun q hq => ⟨hconv _ hq.1 _ hq.2, sub_nonneg.2 hq.1.2, sub_le_self _ hq.1.1⟩
    · simp [hγΨ j t ht]
    · simp [σ]
    · have hI : 1 - ξ ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.2 hξ.2, sub_le_self _ hξ.1⟩
      rw [hγΨ j 0 h01.1, hγΨ j 1 h01.2]
      simp only [hτ0, hτ1, mul_zero, add_zero, mul_one, sub_add_cancel]
      exact ⟨((hΨe 0 (.inl rfl)).2 _ hI).trans ((hΨe 0 (.inl rfl)).2 _ h01.2).symm,
        ((hΨe 1 (.inr rfl)).2 _ hI).trans ((hΨe 1 (.inr rfl)).2 _ h01.2).symm⟩
    · exact hΨm _ ⟨(convex_Ioo (0 : ℝ) 1) (hτI.2 ht) ht (sub_nonneg.2 hξ.2) hξ.1
        (sub_add_cancel 1 ξ), sub_nonneg.2 hξ.2, sub_le_self _ hξ.1⟩
  have hL : T.IsEdgeLink i L :=
    T.isEdgeLink_of_isArcHomotopic hn hcl harc fun j => ⟨b, (hγσ j).trans hσa⟩
  -- the lens as a half disc
  obtain ⟨f, hfc, hf⟩ := exists_disc_of_square hΨc fun u hu θ hθ θ' hθ' =>
    ((hΨe u hu).2 θ hθ).trans ((hΨe u hu).2 θ' hθ').symm
  have hend : ∀ u ∈ Icc (0 : ℝ) 1, ∀ θ ∈ Icc (0 : ℝ) 1, u ∉ Ioo (0 : ℝ) 1 →
      Ψ (u, θ) ∈ S.marked ∧
        (halfEllipse (2 * θ - 1) u = 1 ∨ halfEllipse (2 * θ - 1) u = -1) := by
    intro u hu θ hθ hn
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hu with rfl | rfl | h
    exacts [⟨((hΨe 0 (.inl rfl)).2 θ hθ).symm ▸ (hΨe 0 (.inl rfl)).1, .inl (halfEllipse_zero _)⟩,
      ⟨((hΨe 1 (.inr rfl)).2 θ hθ).symm ▸ (hΨe 1 (.inr rfl)).1, .inr (halfEllipse_one _)⟩,
      absurd h hn]
  refine ⟨hL, hn, hL.1.2.1, fun j => .inl ⟨(harc j).1, f, hfc, ?_, ?_, ?_, ?_⟩⟩
  · intro z hz w hw e
    obtain ⟨u, hu, θ, hθ, rfl⟩ := exists_halfEllipse_eq_of_mem_closedBall hz
    obtain ⟨u', hu', θ', hθ', rfl⟩ := exists_halfEllipse_eq_of_mem_closedBall hw
    rw [hf u hu θ hθ, hf u' hu' θ' hθ'] at e
    by_cases h : u ∈ Ioo (0 : ℝ) 1 <;> by_cases h' : u' ∈ Ioo (0 : ℝ) 1
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (hΨi ⟨h, hθ⟩ ⟨h', hθ'⟩ e)
      exact .inl rfl
    · exact absurd (e ▸ (hend u' hu' θ' hθ' h').1) (hΨm (u, θ) ⟨h, hθ⟩)
    · exact absurd (e ▸ (hend u hu θ hθ h).1) (hΨm (u', θ') ⟨h', hθ'⟩)
    · rcases (hend u hu θ hθ h).2 with e₁ | e₁ <;> rcases (hend u' hu' θ' hθ' h').2 with e₂ | e₂ <;>
        simp [e₁, e₂]
  · refine subset_antisymm ?_ ?_
    · rintro _ ⟨z, ⟨hz, hz'⟩, rfl⟩
      obtain ⟨u, hu, rfl⟩ := exists_halfEllipse_eq hz hz'
      obtain ⟨t, ht, e⟩ := intermediate_value_Icc zero_le_one hτc
        (show u ∈ Icc (τ 0) (τ 1) by rwa [hτ0, hτ1])
      refine ⟨t, by rw [(harc j).1]; exact ht, ?_⟩
      rw [hγΨ j t ht, e, ← hf u hu 1 h01.2]
      norm_num
    · rintro _ ⟨t, ht, rfl⟩
      rw [(harc j).1] at ht
      change t ∈ Icc (0 : ℝ) 1 at ht
      refine ⟨halfEllipse 1 (τ t), ⟨norm_halfEllipse_of_sq_eq_one (one_pow 2) (hτI.1 ht), by
        simp only [halfEllipse]; positivity⟩, ?_⟩
      show f _ = L.curve j t
      rw [hγΨ j t ht, ← hf _ (hτI.1 ht) 1 h01.2]
      norm_num
  · rintro _ ⟨z, ⟨hz, hz'⟩, rfl⟩
    obtain ⟨u, hu, e⟩ := exists_halfEllipse_eq (z := (starRingEnd ℂ) z)
      (by rwa [Complex.norm_conj]) (by simpa using hz')
    have hz2 : z = halfEllipse (2 * 0 - 1) u := by
      rw [← Complex.conj_conj z, ← e]
      refine Complex.ext ?_ ?_ <;> simp [halfEllipse]
    rw [hz2, hf u hu 0 h01.1]
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hu with rfl | rfl | h
    · exact hb (hΨe 0 (.inl rfl)).1
    · exact hb (hΨe 1 (.inr rfl)).1
    · exact hi (hΨb u h)
  · rw [disjoint_left]
    rintro _ ⟨z, hz, rfl⟩
    have hzB : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 <| by
      rcases hz with h | h
      exacts [h.1.le, h.le]
    obtain ⟨u, hu, θ, hθ, rfl⟩ := exists_halfEllipse_eq_of_mem_closedBall hzB
    have h : u ∈ Ioo (0 : ℝ) 1 := by
      by_contra hn
      rcases (hend u hu θ hθ hn).2 with e | e <;> simp [e] at hz
    rw [hf u hu θ hθ]
    exact hΨm (u, θ) ⟨h, hθ⟩

/-- A boundary edge of a triangulation has a link on it that is a boundary curve. -/
theorem exists_isEdgeLink_isBoundaryCurve (hb : S.BoundaryMarked) {i : Fin T.numEdges}
    (hi : (T.edge i).IsBoundary) : ∃ L, T.IsEdgeLink i L ∧ L.IsBoundaryCurve := by
  set a := T.edge i
  obtain ⟨γ, Ψ, τ, hγs, hv, htr, hdist, hint, ⟨hτc, hτm, hτ0, hτ1⟩, hγΨ, hΨc, hΨe, hΨi, hΨm,
    hΨb⟩ := a.exists_boundary_lens hb hi
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hτI : MapsTo τ (Ioo 0 1) (Ioo 0 1) := fun t ht =>
    ⟨hτ0 ▸ hτm h01.1 (Ioo_subset_Icc_self ht) ht.1, hτ1 ▸ hτm (Ioo_subset_Icc_self ht) h01.2 ht.2⟩
  have hγe : γ 0 = a 0 ∧ γ 1 = a 1 := by
    rw [hγΨ 0 h01.1, hγΨ 1 h01.2, hτ0, hτ1]
    exact hΨe 1 h01.2
  have hmk : ∀ u, γ (endParam u) ∈ S.marked := fun u => by
    cases u
    exacts [(show γ 0 = a 0 from hγe.1) ▸ a.zero_mem, (show γ 1 = a 1 from hγe.2) ▸ a.one_mem]
  have hinj : InjOn γ (Ioo 0 1) := fun s hs t ht e => by
    rw [hγΨ s (Ioo_subset_Icc_self hs), hγΨ t (Ioo_subset_Icc_self ht)] at e
    exact hτm.injOn (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self ht)
      (congrArg Prod.fst (hΨi ⟨hτI hs, h01.2⟩ ⟨hτI ht, h01.2⟩ e))
  have key : ∀ j j' : Fin 1, ∀ s ∈ innerDomain true, ∀ t ∈ innerDomain true, γ s = γ t →
      j = j' ∧ ∃ k : ℤ, t = s + k := fun j j' s hs t ht e =>
    ⟨Subsingleton.elim _ _, 0, by simp [hinj hs ht e]⟩
  let L : Link S :=
    { numCurves := 1
      isArc := fun _ => true
      curve := fun _ => γ
      isTransverse := ⟨fun _ h => absurd h (by simp), fun _ => hγs, fun _ => hv,
        fun _ _ u => ⟨hmk u, fun _ => htr u⟩,
        fun _ t ht => ⟨hint t ht, fun hm =>
          ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hint t ht) (hb hm)⟩,
        fun j j' s hs t ht e hne => absurd (key j j' s hs t ht e) hne,
        fun j j' _ r hr s hs t _ e _ => .inl (key j j' r hr s hs e),
        fun j j' _ _ u u' e hne r hr => by
          have hne' : u ≠ u' := fun h => hne ⟨Subsingleton.elim _ _, h⟩
          cases u <;> cases u'
          · exact absurd rfl hne'
          · exact hdist e r
          · intro h
            refine hdist e.symm r⁻¹ ?_
            rw [h, inv_smul_smul₀ hr.ne']
          · exact absurd rfl hne'⟩
      height := fun _ _ => 0
      continuous_height := fun _ => continuous_const
      periodic_height := fun _ h => absurd h (by simp)
      height_ne := fun j j' s hs t ht e hne => absurd (key j j' s hs t ht e) hne }
  refine ⟨L, T.isEdgeLink_isBoundaryCurve_of_lens hb (L := L) rfl key
    (fun _ => ⟨rfl, fun _ => rfl⟩) hi
    hτc hτm hτ0 hτ1 (fun _ => hγΨ) hΨc ?_ hΨi hΨm hΨb⟩
  rintro u (rfl | rfl)
  · exact ⟨(hΨe 0 h01.1).1 ▸ a.zero_mem, fun θ hθ => (hΨe θ hθ).1.trans (hΨe 0 h01.1).1.symm⟩
  · exact ⟨(hΨe 0 h01.1).2 ▸ a.one_mem, fun θ hθ => (hΨe θ hθ).2.trans (hΨe 0 h01.1).2.symm⟩

end IdealTriangulation

end Canon
