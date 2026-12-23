import Canon.Other.Proofs.Lemmas.Skein.Finiteness.LevelPath
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# The crossings of a transversal path

A path that meets the levels finitely often, each time passing from one side to the other, has a
list of crossings, one for each time it meets them. Passing from one side to the other follows from
a non-zero derivative of the coordinate along the rectangle.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter

namespace Canon.Skein

open BandModel (Plane)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M}

namespace GraphModel

variable {Γ : GraphModel o} {c : Γ.Edge → ℝ} {e₀ : Γ.Edge} {a : ℝ} {P : ℝ → Γ.middleSurface}

/-- A connected set off the levels lies in one star. -/
lemma exists_subset_star (hc : ∀ e, |c e| ≤ 1) {S : Set Γ.middleSurface} (hS : IsPreconnected S)
    {x : Γ.middleSurface} (hx : x ∈ S) (hoff : Disjoint S (Γ.levelSet c)) :
    ∃ v, S ⊆ Γ.star c v := by
  obtain ⟨v, hv⟩ := exists_mem_star (disjoint_left.1 hoff hx)
  refine ⟨v, hS.subset_left_of_subset_union (v := ⋃ w ∈ {w | w ≠ v}, Γ.star c w) (isOpen_star v)
    (isOpen_biUnion fun w _ => isOpen_star w) ?_ (fun y hy => ?_) ⟨x, hx, hv⟩⟩
  · refine disjoint_left.2 fun y hy hy' => ?_
    obtain ⟨w, hw, hyw⟩ := mem_iUnion₂.1 hy'
    exact hw (eq_of_mem_star hc hyw hy)
  · obtain ⟨w, hw⟩ := exists_mem_star (disjoint_left.1 hoff hy)
    rcases eq_or_ne w v with rfl | hne
    exacts [.inl hw, .inr (mem_iUnion₂.2 ⟨w, hne, hw⟩)]

/-- A curve through a level with non-zero derivative of the coordinate along the rectangle passes
from one half rectangle to the other. -/
lemma exists_eventually_halfRect {e : Γ.Edge} {t : ℝ} (hP : ContinuousAt P t)
    (hmem : P t ∈ Γ.middleRect e) (ht : Γ.middleChart (.inr e) (P t) 0 = c e)
    (hd : deriv (fun s => Γ.middleChart (.inr e) (P s) 0) t ≠ 0) :
    ∃ d, (∀ᶠ s in 𝓝[<] t, P s ∈ Γ.halfRect c (e, !d)) ∧
      ∀ᶠ s in 𝓝[>] t, P s ∈ Γ.halfRect c (e, d) := by
  set f := fun s => Γ.middleChart (.inr e) (P s) 0 with hf
  have hrect : ∀ᶠ s in 𝓝 t, P s ∈ Γ.middleRect e :=
    hP.preimage_mem_nhds ((Γ.isOpen_middleRect e).mem_nhds hmem)
  have hhalf : ∀ {s d}, P s ∈ Γ.middleRect e → 0 < endSign d * (f s - c e) →
      P s ∈ Γ.halfRect c (e, d) := by
    rintro s d ⟨p, hp, he⟩ hpos
    have hcoord : Γ.middleChart (.inr e) (P s) = p := by
      rw [← he]; exact (Γ.middleChart _).right_inv (by rwa [Γ.middleChart_target])
    exact ⟨p, ⟨hp, by simpa [f, hcoord] using hpos⟩, he⟩
  have hds := (differentiableAt_of_deriv_ne_zero hd).hasDerivAt
  rw [hasDerivAt_iff_tendsto_slope] at hds
  rcases lt_or_gt_of_ne hd with hneg | hpos
  · refine ⟨false, ?_, ?_⟩
    · filter_upwards [hrect.filter_mono nhdsWithin_le_nhds,
        (hds.mono_left (nhdsWithin_mono t fun s (hs : s < t) => hs.ne)).eventually
          (Iio_mem_nhds hneg), self_mem_nhdsWithin] with s hs hsl (hst : s < t)
      rw [slope_def_field, div_lt_iff_of_neg (by linarith)] at hsl
      exact hhalf hs (by simp [endSign]; linarith [ht])
    · filter_upwards [hrect.filter_mono nhdsWithin_le_nhds,
        (hds.mono_left (nhdsWithin_mono t fun s (hs : t < s) => hs.ne')).eventually
          (Iio_mem_nhds hneg), self_mem_nhdsWithin] with s hs hsl (hst : t < s)
      rw [slope_def_field, div_lt_iff₀ (by linarith)] at hsl
      exact hhalf hs (by simp [endSign]; linarith [ht])
  · refine ⟨true, ?_, ?_⟩
    · filter_upwards [hrect.filter_mono nhdsWithin_le_nhds,
        (hds.mono_left (nhdsWithin_mono t fun s (hs : s < t) => hs.ne)).eventually
          (Ioi_mem_nhds hpos), self_mem_nhdsWithin] with s hs hsl (hst : s < t)
      rw [slope_def_field, lt_div_iff_of_neg (by linarith)] at hsl
      exact hhalf hs (by simp [endSign]; linarith [ht])
    · filter_upwards [hrect.filter_mono nhdsWithin_le_nhds,
        (hds.mono_left (nhdsWithin_mono t fun s (hs : t < s) => hs.ne')).eventually
          (Ioi_mem_nhds hpos), self_mem_nhdsWithin] with s hs hsl (hst : t < s)
      rw [slope_def_field, lt_div_iff₀ (by linarith)] at hsl
      exact hhalf hs (by simp [endSign]; linarith [ht])

/-- A path that meets the levels finitely often, crossing each time, has as many crossings. -/
theorem exists_crosses (hc : ∀ e, |c e| ≤ 1) {u b : ℝ} (hub : u ≤ b)
    (hP : ContinuousOn P (Icc u b)) (hu : P u ∉ Γ.levelSet c) (hb : P b ∉ Γ.levelSet c)
    (hfin : {t ∈ Icc u b | P t ∈ Γ.levelSet c}.Finite)
    (hhit : ∀ t ∈ Icc u b, P t ∈ Γ.levelSet c → ∃ x : Γ.Edge × Bool,
      P t ∈ Γ.cutRect c e₀ a x.1 ∧ (∀ᶠ s in 𝓝[<] t, P s ∈ Γ.halfRect c (x.1, !x.2)) ∧
        ∀ᶠ s in 𝓝[>] t, P s ∈ Γ.halfRect c x) :
    ∃ v l w, Γ.Crosses c e₀ a P u b v l w ∧
      l.length = {t ∈ Icc u b | P t ∈ Γ.levelSet c}.ncard := by
  obtain ⟨n, hn⟩ : ∃ n, {t ∈ Icc u b | P t ∈ Γ.levelSet c}.ncard = n := ⟨_, rfl⟩
  induction n generalizing u with
  | zero =>
    have hnone : ∀ t ∈ Icc u b, P t ∉ Γ.levelSet c := fun t ht h =>
      (((ncard_eq_zero hfin).1 hn).subset ⟨ht, h⟩ : t ∈ (∅ : Set ℝ))
    obtain ⟨v, hv⟩ := exists_subset_star hc (isPreconnected_Icc.image P hP)
      (mem_image_of_mem P (left_mem_Icc.2 hub))
      (disjoint_left.2 fun y (hy : y ∈ P '' Icc u b) => by
        obtain ⟨t, ht, rfl⟩ := hy; exact hnone t ht)
    exact ⟨v, [], v, .nil hub hv, hn.symm⟩
  | succ n ih =>
    set T := {t ∈ Icc u b | P t ∈ Γ.levelSet c}
    obtain ⟨t, ⟨ht, htl⟩, hmin⟩ := hfin.exists_minimal (ncard_pos hfin |>.1 (by omega))
    replace hmin : ∀ s ∈ T, t ≤ s := fun s hs =>
      le_of_not_gt fun h => h.not_ge (hmin hs h.le)
    have htu : u < t := ht.1.lt_of_ne fun h => hu (h ▸ htl)
    have htb : t < b := ht.2.lt_of_ne fun h => hb (h.symm ▸ htl)
    obtain ⟨x, hx, hleft, hright⟩ := hhit t ht htl
    obtain ⟨u₁, hu₁, hl⟩ := (nhdsLT_basis t).eventually_iff.1 hleft
    obtain ⟨u₂, hu₂, hr⟩ := (nhdsGT_basis t).eventually_iff.1 hright
    obtain ⟨v₁, h₁, h₁'⟩ := exists_between (max_lt hu₁ htu)
    obtain ⟨v₂, h₂, h₂'⟩ := exists_between (lt_min hu₂ htb)
    obtain ⟨h₁a, h₁b⟩ := max_lt_iff.1 h₁
    obtain ⟨h₂a, h₂b⟩ := lt_min_iff.1 h₂'
    have hstar : ∀ {y}, y ∈ Γ.halfRect c x → y ∉ Γ.levelSet c := fun hy =>
      disjoint_left.1 (disjoint_star_levelSet hc _) (halfRect_subset_star _ hy)
    have hset : {s ∈ Icc v₂ b | P s ∈ Γ.levelSet c} = T \ {t} := by
      ext s
      refine ⟨fun ⟨hs, hsl⟩ =>
          ⟨⟨⟨by linarith [hs.1], hs.2⟩, hsl⟩, (by linarith [hs.1] : t < s).ne'⟩,
        fun ⟨hs, hst⟩ => ⟨⟨le_of_not_gt fun hlt => ?_, hs.1.2⟩, hs.2⟩⟩
      exact hstar (hr ⟨(hmin s hs).lt_of_ne (Ne.symm hst), hlt.trans h₂a⟩) hs.2
    obtain ⟨v', l, w, hcr, hlen⟩ := ih (u := v₂) h₂b.le
        (hP.mono (Icc_subset_Icc (by linarith) le_rfl))
      (hstar (hr ⟨h₂, h₂a⟩)) (hset ▸ hfin.sdiff)
      (fun s hs => hhit s ⟨by linarith [hs.1], hs.2⟩)
      (by rw [hset, ncard_sdiff_singleton_of_mem (show t ∈ T from ⟨ht, htl⟩)]; omega)
    obtain ⟨v, hv⟩ := exists_subset_star hc
      (isPreconnected_Icc.image P (hP.mono (Icc_subset_Icc le_rfl (by linarith : v₁ ≤ b))))
      (mem_image_of_mem P (left_mem_Icc.2 h₁b.le))
      (disjoint_left.2 fun y (hy : y ∈ P '' Icc u v₁) h => by
        obtain ⟨s, hs, rfl⟩ := hy
        have := hmin s ⟨⟨hs.1, by linarith [hs.2]⟩, h⟩
        linarith [hs.2])
    have hv₂ : P v₂ ∈ Γ.halfRect c x := hr ⟨h₂, h₂a⟩
    obtain rfl : v' = Γ.endPoint x :=
      eq_of_mem_star hc hcr.mem_star_ends.1 (halfRect_subset_star _ hv₂)
    refine ⟨v, x :: l, w, .cons x h₁b.le (by linarith) hv (hl ⟨h₁a, h₁'⟩) hv₂ ?_ hcr, ?_⟩
    · rintro _ ⟨s, hs, rfl⟩
      rcases lt_trichotomy s t with h | rfl | h
      · exact halfRect_subset_cutRect (x.1, !x.2) (hl ⟨h₁a.trans_le hs.1, h⟩)
      · exact hx
      · exact halfRect_subset_cutRect x (hr ⟨h, hs.2.trans_lt h₂a⟩)
    · rw [List.length_cons, hlen, hset, ncard_sdiff_singleton_of_mem (show t ∈ T from ⟨ht, htl⟩)]
      omega

end GraphModel

end Canon.Skein

end
