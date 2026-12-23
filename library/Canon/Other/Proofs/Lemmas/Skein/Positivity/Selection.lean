import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.FrameCutExists
import Canon.Other.Proofs.Lemmas.Skein.Positivity.NullChains
import Canon.Other.Proofs.Lemmas.Skein.Positivity.SurfaceGroups

/-!
# The choice of the crossing to resolve

If a diagram without null segments has a crossing on an arc, or one at which the loops do not lie
in a cyclic subgroup, then it has a crossing at which none of the equations holds that a null
segment of a resolution would give: a self crossing of a loop with least subgroup, else a self
crossing of an arc with longest middle segment, else any crossing on an arc, else any crossing of
two loops in no cyclic subgroup.

## Main results

* `Canon.MarkedSurface.CurveDiagram.exists_crossing_good`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.MarkedSurface.CurveDiagram

variable {S : MarkedSurface} {D : CurveDiagram S}

/-- The two strands at a crossing: every parameter at the point is one of their two places. -/
lemma eq_or_eq_of_crossing {i j l : Fin D.numCurves} {s t u : ℝ}
    (hs : s ∈ innerDomain (D.isArc i)) (ht : t ∈ innerDomain (D.isArc j))
    (hu : u ∈ innerDomain (D.isArc l)) (e : D.curve i s = D.curve j t)
    (e' : D.curve l u = D.curve i s) (hne : ¬(i = j ∧ ∃ k : ℤ, t = s + k)) :
    (l = i ∧ ∃ k : ℤ, u = s + k) ∨ (l = j ∧ ∃ k : ℤ, u = t + k) := by
  rcases D.isTransverse.2.2.2.2.2.2.1 i j l s hs t ht u hu e (e.symm.trans e'.symm) with h | h | h
  · exact absurd h hne
  · obtain ⟨rfl, k, rfl⟩ := h; exact .inr ⟨rfl, k, rfl⟩
  · obtain ⟨rfl, k, rfl⟩ := h; exact .inl ⟨rfl, k, rfl⟩

/-- The parameters in a period of the self crossings of a curve are finite in number. -/
lemma finite_loopCrossing_params (i : Fin D.numCurves) :
    {p : ℝ × ℝ | p.1 ∈ Ico (0 : ℝ) 1 ∧ p.1 ∈ innerDomain (D.isArc i) ∧
      p.2 ∈ innerDomain (D.isArc i) ∧ IsLoopCrossing (D.curve i) p.1 p.2}.Finite := by
  set F := {p : ℝ × ℝ | p.1 ∈ Ico (0 : ℝ) 1 ∧ p.1 ∈ innerDomain (D.isArc i) ∧
      p.2 ∈ innerDomain (D.isArc i) ∧ IsLoopCrossing (D.curve i) p.1 p.2}
  refine Set.Finite.of_finite_fibers (fun p => D.curve i p.1)
    ((finite_crossingPoints D).subset ?_) ?_
  · rintro _ ⟨⟨s, t⟩, ⟨-, hs, ht, h⟩, rfl⟩
    exact ⟨i, i, s, hs, t, ht, rfl, h.2.2.symm, fun hh => h.not_samePlace hh.2⟩
  · rintro _ ⟨⟨s, t⟩, ⟨h0, hs, ht, h⟩, rfl⟩
    have hfl : ∀ {a b : ℝ}, a ∈ Ico (0 : ℝ) 1 → (∃ k : ℤ, a = b + k) →
        a = b + ((-⌊b⌋ : ℤ) : ℝ) := by
      rintro a b ha ⟨k, rfl⟩
      have : ⌊b + k⌋ = (0 : ℤ) := Int.floor_eq_iff.2 ⟨by simpa using ha.1, by simpa using ha.2⟩
      rw [Int.floor_add_intCast] at this
      rw [show k = -⌊b⌋ by omega]
    refine (Set.toFinite ({(s + ((-⌊s⌋ : ℤ) : ℝ), t + ((-⌊s⌋ : ℤ) : ℝ)),
      (t + ((-⌊t⌋ : ℤ) : ℝ), s + 1 + ((-⌊t⌋ : ℤ) : ℝ))} : Set (ℝ × ℝ))).subset ?_
    rintro ⟨s', t'⟩ ⟨⟨h0', hs', ht', h'⟩, e⟩
    have hne : ¬(i = i ∧ ∃ k : ℤ, t = s + k) := fun hh => h.not_samePlace hh.2
    rcases eq_or_eq_of_crossing hs ht hs' h.2.2 e hne with ⟨-, k, hk⟩ | ⟨-, k, hk⟩ <;>
      rcases eq_or_eq_of_crossing hs ht ht' h.2.2 (h'.2.2.symm.trans e) hne with
        ⟨-, l, hl⟩ | ⟨-, l, hl⟩
    · exact absurd ⟨l - k, by push_cast; linarith⟩ h'.not_samePlace
    · obtain rfl := hfl h0' ⟨k, hk⟩
      refine .inl (Prod.ext rfl ?_)
      have e₁ : l = -⌊s⌋ := by
        have h₁ : (((-1 : ℤ)) : ℝ) < ((l + ⌊s⌋ : ℤ) : ℝ) := by
          push_cast; linarith [h'.1, h.2.1, show s + ((-⌊s⌋ : ℤ) : ℝ) = s - ⌊s⌋ by push_cast; ring]
        have h₂ : ((l + ⌊s⌋ : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by
          push_cast; linarith [h'.2.1, h.1, show s + ((-⌊s⌋ : ℤ) : ℝ) = s - ⌊s⌋ by push_cast; ring]
        rw [Int.cast_lt] at h₁ h₂
        omega
      rw [hl, e₁]
    · obtain rfl := hfl h0' ⟨k, hk⟩
      refine .inr (Prod.ext rfl ?_)
      have e₁ : l = 1 - ⌊t⌋ := by
        have h₁ : (((0 : ℤ)) : ℝ) < ((l + ⌊t⌋ : ℤ) : ℝ) := by
          push_cast; linarith [h'.1, h.1, show t + ((-⌊t⌋ : ℤ) : ℝ) = t - ⌊t⌋ by push_cast; ring]
        have h₂ : ((l + ⌊t⌋ : ℤ) : ℝ) < ((2 : ℤ) : ℝ) := by
          push_cast; linarith [h'.2.1, h.2.1,
              show t + ((-⌊t⌋ : ℤ) : ℝ) = t - ⌊t⌋ by push_cast; ring]
        rw [Int.cast_lt] at h₁ h₂
        omega
      rw [hl, e₁]; push_cast; ring
    · exact absurd ⟨l - k, by push_cast; linarith⟩ h'.not_samePlace

variable (hns : D.HasNoNullSegment)
include hns

/-- **The crossing to resolve.** -/
theorem exists_crossing_good (hnc : ¬D.HasCyclicCrossings) :
    ∃ x ∈ D.crossingPoints, ∃ x₀ : S.freePoints, (∃ hx, Joined x₀ ⟨x, hx⟩) ∧
      (∀ k s t, s ∈ innerDomain (D.isArc k) → t ∈ innerDomain (D.isArc k) →
        IsLoopCrossing (D.curve k) s t → D.curve k s = x →
        (D.isArc k = false →
          segmentValue x₀ (D.curve k) s t ≠ segmentValue x₀ (D.curve k) t (s + 1) ∧
          segmentValue x₀ (D.curve k) s t ≠ (segmentValue x₀ (D.curve k) t (s + 1))⁻¹ ∧
          ∀ u v, t < u → u < v → v < s + 1 → D.curve k u = D.curve k v →
            segmentValue x₀ (D.curve k) t u * segmentValue x₀ (D.curve k) v (s + 1) ≠
                segmentValue x₀ (D.curve k) s t ∧
              segmentValue x₀ (D.curve k) t u * segmentValue x₀ (D.curve k) v (s + 1) ≠
                (segmentValue x₀ (D.curve k) s t)⁻¹) ∧
        (D.isArc k = true → ∀ u v, u ∈ innerDomain (D.isArc k) → v ∈ innerDomain (D.isArc k) →
          u < s → t < v → D.curve k u ≠ D.curve k v)) ∧
      ∀ k l, k ≠ l → ∀ a ∈ innerDomain (D.isArc k), ∀ b ∈ innerDomain (D.isArc l),
        D.curve k a = x → D.curve l b = x → D.isArc l = false →
        ∀ L, L = segmentValue x₀ (D.curve l) b (b + 1) ∨
          L = (segmentValue x₀ (D.curve l) b (b + 1))⁻¹ →
        (D.isArc k = false → segmentValue x₀ (D.curve k) a (a + 1) ≠ L) ∧
        ∀ u v, u ∈ innerDomain (D.isArc k) → v ∈ innerDomain (D.isArc k) → u < a → a < v →
          v < u + 1 → D.curve k u = D.curve k v →
          segmentValue x₀ (D.curve k) u a * L * segmentValue x₀ (D.curve k) a v ≠ 1 := by
  by_cases hi : ∃ i, D.isArc i = false ∧ ∃ s t, IsLoopCrossing (D.curve i) s t ∧
      ∃ x₀ : S.freePoints, RunsIn x₀ (D.curve i) univ ∧
        ¬InCyclic (segmentValue x₀ (D.curve i) s t) (segmentValue x₀ (D.curve i) t (s + 1))
  · -- a self crossing of a loop with least subgroup
    obtain ⟨i, hiA, s₁, t₁, h₁, x₀, hrun, hH₁⟩ := hi
    have := isMulTorsionFree_freePoints S x₀
    have hper := D.isTransverse.periodic hiA
    have hmem : ∀ r, r ∈ innerDomain (D.isArc i) := fun r => by rw [hiA]; trivial
    obtain ⟨s, t, hst, hH, hg₁, hg₂⟩ := exists_selfCrossing_good hrun hper
      (noncommutingPairsFree_freePoints S x₀)
      (((finite_loopCrossing_params i).image Prod.fst).subset fun a ⟨ha, b, hb⟩ =>
        ⟨(a, b), ⟨ha, hmem a, hmem b, hb⟩, rfl⟩)
      (fun a b h e => hns i a b h.1 h.2.1.le (hmem a) (hmem b)
        ((isNullSegment_iff (hrun.mono (subset_univ _)) h.2.2).2 e))
      ⟨s₁, t₁, h₁, hH₁⟩
    have hne : ¬(i = i ∧ ∃ k : ℤ, t = s + k) := fun hh => hst.not_samePlace hh.2
    refine ⟨D.curve i s, ⟨i, i, s, hmem s, t, hmem t, rfl, hst.2.2.symm, hne⟩, x₀,
      ⟨_, (hrun.2 s (mem_univ s)).choose_spec⟩, fun k a b ha hb hab e => ?_, ?_⟩
    · have hk : k = i := by
        rcases eq_or_eq_of_crossing (hmem s) (hmem t) ha hst.2.2 e hne with h | h <;> exact h.1
      subst hk
      refine ⟨fun _ => ?_, fun h => by simp [hiA] at h⟩
      have hin := segmentValue_inv' hrun
      have m := segmentValue_mul' hrun
      have sh : ∀ (p q : ℝ) (n : ℤ),
          segmentValue x₀ (D.curve k) (p + n) (q + n) = segmentValue x₀ (D.curve k) p q := by
        intro p q n
        induction n using Int.induction_on with
        | zero => simp
        | succ n ih =>
          rw [← ih, ← segmentValue_add_one hrun hper (p + ((n : ℤ) : ℝ)) (q + ((n : ℤ) : ℝ))]
          push_cast; ring_nf
        | pred n ih =>
          rw [← ih, ← segmentValue_add_one hrun hper (p + ((-(n : ℤ) - 1 : ℤ) : ℝ))]
          push_cast; ring_nf
      have ce : ∀ (r : ℝ) (n : ℤ), D.curve k (r + n) = D.curve k r := fun r n =>
        D.isTransverse.apply_add_int (fun h => by simp [hiA] at h) r
      -- the crossing is presented in one of two orders
      obtain ⟨σ, τ, n, rfl, rfl, hH', hg⟩ : ∃ (σ τ : ℝ) (n : ℤ), a = σ + n ∧ b = τ + n ∧
          ¬InCyclic (segmentValue x₀ (D.curve k) σ τ) (segmentValue x₀ (D.curve k) τ (σ + 1)) ∧
          ∀ u v β, IsLoopCrossing (D.curve k) u v → τ < u → v < σ + 1 →
            β = segmentValue x₀ (D.curve k) σ τ ∨ β = (segmentValue x₀ (D.curve k) σ τ)⁻¹ →
            segmentValue x₀ (D.curve k) v (σ + 1) * β * segmentValue x₀ (D.curve k) τ u ≠ 1 := by
        rcases eq_or_eq_of_crossing (hmem s) (hmem t) ha hst.2.2 e hne with
          ⟨-, n, ha'⟩ | ⟨-, n, ha'⟩ <;>
        rcases eq_or_eq_of_crossing (hmem s) (hmem t) hb hst.2.2 (hab.2.2.symm.trans e) hne with
          ⟨-, l, hl⟩ | ⟨-, l, hl⟩
        · exact absurd ⟨l - n, by push_cast; linarith⟩ hab.not_samePlace
        · refine ⟨s, t, n, ha', ?_, hH, hg₂⟩
          have h₁ : (((-1 : ℤ)) : ℝ) < ((l - n : ℤ) : ℝ) := by
            push_cast; linarith [hab.1, hst.2.1]
          have h₂ : ((l - n : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [hab.2.1, hst.1]
          rw [Int.cast_lt] at h₁ h₂
          rw [hl, show l = n by omega]
        · refine ⟨t, s + 1, n, ha', ?_, fun h => hH ?_, fun u v β hu hsu hvt hβ => ?_⟩
          · have h₁ : (((0 : ℤ)) : ℝ) < ((l - n : ℤ) : ℝ) := by push_cast; linarith [hab.1, hst.1]
            have h₂ : ((l - n : ℤ) : ℝ) < ((2 : ℤ) : ℝ) := by push_cast; linarith [hab.2.1, hst.2.1]
            rw [Int.cast_lt] at h₁ h₂
            rw [hl, show l = n + 1 by omega]; push_cast; ring
          · rw [segmentValue_add_one hrun hper] at h; exact h.symm
          · have hu' := hu.add_int hper (-1)
            have e₁ : segmentValue x₀ (D.curve k) v (t + 1) =
                segmentValue x₀ (D.curve k) (v + ((-1 : ℤ) : ℝ)) t := by
              rw [← sh v (t + 1) (-1)]; push_cast; ring_nf
            have e₂ : segmentValue x₀ (D.curve k) (s + 1) u =
                segmentValue x₀ (D.curve k) s (u + ((-1 : ℤ) : ℝ)) := by
              rw [← sh (s + 1) u (-1)]; push_cast; ring_nf
            rw [e₁, e₂]
            exact hg₁ _ _ β hu' (by push_cast; linarith) (by push_cast; linarith) hβ
        · exact absurd ⟨l - n, by push_cast; linarith⟩ hab.not_samePlace
      rw [show σ + ↑n + 1 = σ + 1 + ↑n by ring]
      simp only [sh]
      refine ⟨fun h => hH' (h ▸ ⟨_, Subgroup.mem_zpowers _, Subgroup.mem_zpowers _⟩), fun h => hH'
        (h ▸ ⟨_, inv_mem (Subgroup.mem_zpowers _), Subgroup.mem_zpowers _⟩),
          fun u v hu huv hv he => ?_⟩
      have hu' : IsLoopCrossing (D.curve k) (u + ((-n : ℤ) : ℝ)) (v + ((-n : ℤ) : ℝ)) :=
        ⟨by linarith, by push_cast; linarith [hab.1], by rw [ce, ce, he]⟩
      have key := fun β hβ => hg _ _ β hu' (by push_cast; linarith) (by push_cast; linarith) hβ
      have e₁ : segmentValue x₀ (D.curve k) (τ + n) u =
          segmentValue x₀ (D.curve k) τ (u + ((-n : ℤ) : ℝ)) := by
        rw [← sh (τ + n) u (-n)]; push_cast; ring_nf
      have e₂ : segmentValue x₀ (D.curve k) v (σ + 1 + n) =
          segmentValue x₀ (D.curve k) (v + ((-n : ℤ) : ℝ)) (σ + 1) := by
        rw [← sh v (σ + 1 + n) (-n)]; push_cast; ring_nf
      rw [e₁, e₂]
      set P := segmentValue x₀ (D.curve k) τ (u + ((-n : ℤ) : ℝ))
      set R := segmentValue x₀ (D.curve k) (v + ((-n : ℤ) : ℝ)) (σ + 1)
      exact ⟨fun h => key _ (.inr rfl) (by rw [← h]; group),
        fun h => key _ (.inl rfl) (by
          rw [show segmentValue x₀ (D.curve k) σ τ = (P * R)⁻¹ by rw [h, inv_inv]]; group)⟩
    · intro k l hkl a ha b hb hak hbl
      rcases eq_or_eq_of_crossing (hmem s) (hmem t) ha hst.2.2 hak hne with h | h <;>
        rcases eq_or_eq_of_crossing (hmem s) (hmem t) hb hst.2.2 hbl hne with h' | h' <;>
        exact absurd (h.1.trans h'.1.symm) hkl
  have hi' : ∀ i, D.isArc i = false → ∀ s t, IsLoopCrossing (D.curve i) s t →
      ∀ x₀ : S.freePoints, RunsIn x₀ (D.curve i) univ →
        InCyclic (segmentValue x₀ (D.curve i) s t) (segmentValue x₀ (D.curve i) t (s + 1)) :=
    fun i hiA s t h x₀ hr => by_contra fun hn => hi ⟨i, hiA, s, t, h, x₀, hr, hn⟩
  by_cases hii : ∃ i, D.isArc i = true ∧ ∃ s ∈ innerDomain (D.isArc i),
      ∃ t ∈ innerDomain (D.isArc i), IsLoopCrossing (D.curve i) s t
  · -- a self crossing of an arc with longest middle segment
    obtain ⟨i, hiA, s₁, hs₁, t₁, ht₁, h₁⟩ := hii
    have hI : ∀ r ∈ innerDomain (D.isArc i), r ∈ Ico (0 : ℝ) 1 := fun r hr => by
      rw [hiA] at hr; exact ⟨hr.1.le, hr.2⟩
    obtain ⟨⟨s, t⟩, ⟨-, hs, ht, hst⟩, hmax⟩ :=
      (finite_loopCrossing_params i).exists_maximalFor (fun p : ℝ × ℝ => p.2 - p.1) _
        ⟨(s₁, t₁), hI s₁ hs₁, hs₁, ht₁, h₁⟩
    have hne : ¬(i = i ∧ ∃ k : ℤ, t = s + k) := fun hh => hst.not_samePlace hh.2
    have hk : ∀ k a, a ∈ innerDomain (D.isArc k) → D.curve k a = D.curve i s → k = i := by
      intro k a ha e
      rcases eq_or_eq_of_crossing hs ht ha hst.2.2 e hne with h | h <;> exact h.1
    refine ⟨D.curve i s, ⟨i, i, s, hs, t, ht, rfl, hst.2.2.symm, hne⟩,
      ⟨_, D.isTransverse.mem_freePoints hs⟩, ⟨_, Joined.refl _⟩, fun k a b ha hb hab e => ?_,
      fun k l hkl a ha b hb hak hbl => absurd ((hk k a ha hak).trans (hk l b hb hbl).symm) hkl⟩
    obtain rfl := hk k a ha e
    refine ⟨fun h => by simp [hiA] at h, fun _ u v hu hv hua hbv he => ?_⟩
    -- the presentation of the crossing is unique
    have hab' : a = s ∧ b = t := by
      have hz : ∀ {p q : ℝ}, p ∈ innerDomain (D.isArc k) → q ∈ innerDomain (D.isArc k) →
          (∃ z : ℤ, p = q + z) → p = q := by
        rintro p q hp hq ⟨z, rfl⟩
        have h1 := hI _ hp
        have h2 := hI _ hq
        have h₁ : (((-1 : ℤ)) : ℝ) < (z : ℝ) := by push_cast; linarith [h1.1, h2.2]
        have h₂ : (z : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [h1.2, h2.1]
        rw [Int.cast_lt] at h₁ h₂
        rw [show z = 0 by omega]; simp
      rcases eq_or_eq_of_crossing hs ht ha hst.2.2 e hne with ⟨-, h⟩ | ⟨-, h⟩ <;>
        rcases eq_or_eq_of_crossing hs ht hb hst.2.2 (hab.2.2.symm.trans e) hne with
          ⟨-, h'⟩ | ⟨-, h'⟩
      · exact absurd ((hz ha hs h).trans (hz hb hs h').symm) hab.1.ne
      · exact ⟨hz ha hs h, hz hb ht h'⟩
      · exfalso; linarith [hab.1, hst.1, hz ha ht h, hz hb hs h']
      · exact absurd ((hz ha ht h).trans (hz hb ht h').symm) hab.1.ne
    obtain ⟨rfl, rfl⟩ := hab'
    have hle := hmax (j := (u, v)) ⟨hI u hu, hu, hv, by linarith [hst.1],
      by linarith [(hI u hu).1, (hI v hv).2], he⟩ (by show b - a ≤ v - u; linarith)
    simp only at hle
    linarith
  have hii' : ∀ i, D.isArc i = true → ∀ s ∈ innerDomain (D.isArc i),
      ∀ t ∈ innerDomain (D.isArc i), ¬IsLoopCrossing (D.curve i) s t :=
    fun i hiA s hs t ht h => hii ⟨i, hiA, s, hs, t, ht, h⟩
  by_cases hiii : ∃ i j, ∃ s ∈ innerDomain (D.isArc i), ∃ t ∈ innerDomain (D.isArc j),
      D.curve i s = D.curve j t ∧ ¬(i = j ∧ ∃ k : ℤ, t = s + k) ∧ D.isArc i = true
  · -- a crossing on an arc; the arcs are simple
    obtain ⟨i, j, s, hs, t, ht, e, hne, hiA⟩ := hiii
    have hij : i ≠ j := fun h => by
      subst h
      rcases lt_trichotomy s t with h | h | h
      · exact hii' i hiA s hs t ht ⟨h, by rw [hiA] at hs ht; linarith [hs.1, ht.2], e⟩
      · exact hne ⟨rfl, 0, by simp [h]⟩
      · exact hii' i hiA t ht s hs ⟨h, by rw [hiA] at hs ht; linarith [hs.2, ht.1], e.symm⟩
    have hk : ∀ k a, a ∈ innerDomain (D.isArc k) → D.curve k a = D.curve i s →
        (k = i ∧ ∃ z : ℤ, a = s + z) ∨ (k = j ∧ ∃ z : ℤ, a = t + z) :=
      fun k a ha ea => eq_or_eq_of_crossing hs ht ha e ea hne
    refine ⟨D.curve i s, ⟨i, j, s, hs, t, ht, rfl, e.symm, hne⟩,
      ⟨_, D.isTransverse.mem_freePoints hs⟩, ⟨_, Joined.refl _⟩, fun k a b ha hb hab ea => ?_,
      fun k l hkl a ha b hb hak hbl hlA L hL => ?_⟩
    · exfalso
      rcases hk k a ha ea with ⟨rfl, z, h⟩ | ⟨rfl, z, h⟩ <;>
        rcases hk k b hb (hab.2.2.symm.trans ea) with ⟨h', z', h''⟩ | ⟨h', z', h''⟩
      · exact hab.not_samePlace ⟨z' - z, by push_cast; linarith⟩
      · exact hij h'
      · exact hij h'.symm
      · exact hab.not_samePlace ⟨z' - z, by push_cast; linarith⟩
    · -- the loop is the second curve, the arc has no self crossing
      obtain rfl : k = i := by
        rcases hk l b hb hbl with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · simp [hiA] at hlA
        · rcases hk k a ha hak with ⟨h, -⟩ | ⟨rfl, -⟩
          · exact h
          · exact absurd rfl hkl
      exact ⟨fun h => by simp [hiA] at h,
        fun u v hu hv hua hav hvu he => absurd ⟨by linarith, hvu, he⟩ (hii' k hiA u hu v hv)⟩
  have hloops : ∀ i j, ∀ s ∈ innerDomain (D.isArc i), ∀ t ∈ innerDomain (D.isArc j),
      D.curve i s = D.curve j t → ¬(i = j ∧ ∃ k : ℤ, t = s + k) →
      D.isArc i = false ∧ D.isArc j = false := by
    intro i j s hs t ht e hne
    refine ⟨Bool.eq_false_iff.2 fun h => hiii ⟨i, j, s, hs, t, ht, e, hne, h⟩,
      Bool.eq_false_iff.2 fun h => hiii ⟨j, i, t, ht, s, hs, e.symm, ?_, h⟩⟩
    rintro ⟨rfl, k, rfl⟩
    exact hne ⟨rfl, -k, by push_cast; ring⟩
  -- a crossing of two loops in no cyclic subgroup
  obtain ⟨i, j, hij, hiA, hjA, s, t, e, x₀, hrun, hrun', hH⟩ :
      ∃ i j, i ≠ j ∧ D.isArc i = false ∧ D.isArc j = false ∧ ∃ s t, D.curve i s = D.curve j t ∧
        ∃ x₀ : S.freePoints, RunsIn x₀ (D.curve i) univ ∧ RunsIn x₀ (D.curve j) univ ∧
          ¬InCyclic (segmentValue x₀ (D.curve i) s (s + 1))
            (segmentValue x₀ (D.curve j) t (t + 1)) := by
    by_contra h
    exact hnc ⟨hloops, hi', fun i j hij hiA hjA s t e x₀ hr hr' => by_contra fun hn =>
      h ⟨i, j, hij, hiA, hjA, s, t, e, x₀, hr, hr', hn⟩⟩
  have hs : s ∈ innerDomain (D.isArc i) := by rw [hiA]; trivial
  have ht : t ∈ innerDomain (D.isArc j) := by rw [hjA]; trivial
  have hne : ¬(i = j ∧ ∃ k : ℤ, t = s + k) := fun h => hij h.1
  have hk : ∀ k a, a ∈ innerDomain (D.isArc k) → D.curve k a = D.curve i s →
      (k = i ∧ ∃ z : ℤ, a = s + z) ∨ (k = j ∧ ∃ z : ℤ, a = t + z) :=
    fun k a ha ea => eq_or_eq_of_crossing hs ht ha e ea hne
  refine ⟨D.curve i s, ⟨i, j, s, hs, t, ht, rfl, e.symm, hne⟩, x₀,
    ⟨_, (hrun.2 s (mem_univ s)).choose_spec⟩, fun k a b ha hb hab ea => ?_,
    fun k l hkl a ha b hb hak hbl hlA L hL => ?_⟩
  · exfalso
    rcases hk k a ha ea with ⟨rfl, z, h⟩ | ⟨rfl, z, h⟩ <;>
      rcases hk k b hb (hab.2.2.symm.trans ea) with ⟨h', z', h''⟩ | ⟨h', z', h''⟩
    · exact hab.not_samePlace ⟨z' - z, by push_cast; linarith⟩
    · exact hij h'
    · exact hij h'.symm
    · exact hab.not_samePlace ⟨z' - z, by push_cast; linarith⟩
  · obtain ⟨hkA, hrunk, hrunl, hkl'⟩ : D.isArc k = false ∧ RunsIn x₀ (D.curve k) univ ∧
        RunsIn x₀ (D.curve l) univ ∧ ¬InCyclic (segmentValue x₀ (D.curve k) a (a + 1))
          (segmentValue x₀ (D.curve l) b (b + 1)) := by
      have sh : ∀ {m : Fin D.numCurves}, D.isArc m = false → RunsIn x₀ (D.curve m) univ →
          ∀ (r : ℝ) (z : ℤ), segmentValue x₀ (D.curve m) (r + z) (r + z + 1) =
            segmentValue x₀ (D.curve m) r (r + 1) := by
        intro m hm hr r z
        induction z using Int.induction_on with
        | zero => simp
        | succ z ih =>
          rw [← ih, ← segmentValue_add_one hr (D.isTransverse.periodic hm) (r + ((z : ℤ) : ℝ))]
          push_cast; ring_nf
        | pred z ih =>
          rw [← ih, ← segmentValue_add_one hr (D.isTransverse.periodic hm)
            (r + ((-(z : ℤ) - 1 : ℤ) : ℝ))]
          push_cast; ring_nf
      rcases hk k a ha hak with ⟨rfl, z, rfl⟩ | ⟨rfl, z, rfl⟩ <;>
        rcases hk l b hb hbl with ⟨rfl, z', rfl⟩ | ⟨rfl, z', rfl⟩
      · exact absurd rfl hkl
      · exact ⟨hiA, hrun, hrun', by rwa [sh hiA hrun, sh hjA hrun']⟩
      · exact ⟨hjA, hrun', hrun, by rw [sh hjA hrun', sh hiA hrun]; exact fun h => hH h.symm⟩
      · exact absurd rfl hkl
    have hLc : ¬InCyclic (segmentValue x₀ (D.curve k) a (a + 1)) L := by
      rcases hL with rfl | rfl
      · exact hkl'
      · exact fun h => hkl' (h.imp fun _ h => ⟨h.1, inv_mem_iff.1 h.2⟩)
    refine ⟨fun _ h => hLc (h ▸ ⟨_, Subgroup.mem_zpowers _, Subgroup.mem_zpowers _⟩),
      fun u v _ _ hua hav hvu he hbad => hLc (inCyclic_of_bad_mutual hrunk
        (D.isTransverse.periodic hkA) (hi' k hkA u v ⟨by linarith, hvu, he⟩ x₀ hrunk) hbad)⟩

end Canon.MarkedSurface.CurveDiagram
