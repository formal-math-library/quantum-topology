/-
A curve of a loose system slid over another curve of its colour along a thin parallel.
-/
import Canon.Lemmas.HandleCalculus.CCC.Marking.Slide
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.BandSign
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Redundant.BandCopy
import Canon.Trisection.Proofs.Loose.Basic

/-!
# Slides along a band

Let a further curve `S` join a loose system, and let a curve `C` of the same colour follow, at its
crossings with the other two colours, either `S` or, in one block, a thin parallel of a curve `j`
of the colour.  Then the markings of the two enlarged systems differ by a slide over `j`.  The
curves of the other colours may cross one another.

## Main results

* `HandleCalculus.IsBandCopy`, `HandleCalculus.IsBandFollower`.
* `HandleCalculus.IsLooseSystem.exists_isBandCopy`.
* `HandleCalculus.IsBandFollower.exists_isSlide`.
-/

open Set Function Module Filter Canon Canon.CodeValue
open scoped Manifold ContDiff Topology

noncomputable section

namespace HandleCalculus

/-- Finitely many reals are separated by a margin. -/
theorem exists_margin {A : Set ℝ} (hA : A.Finite) :
    ∃ η > 0, ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 2 * η < |x - y| := by
  have hev : ∀ᶠ η in 𝓝 (0 : ℝ), ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 2 * η < |x - y| := by
    refine (eventually_all_finite hA).2 fun x _ => (eventually_all_finite hA).2 fun y _ => ?_
    rcases eq_or_ne x y with h | h
    · exact .of_forall fun η h' => absurd h h'
    · exact (((continuous_const.mul continuous_id).tendsto' (0 : ℝ) 0 (by simp)).eventually
        (gt_mem_nhds (abs_pos.2 (sub_ne_zero.2 h)))).mono fun η h' _ => h'
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 hev
  exact ⟨ε / 2, half_pos hε,
    hb (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; linarith)⟩

variable {I : Type*} {F : Type*} [TopologicalSpace F] [T2Space F]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

omit [T2Space F] in
/-- A curve is at finitely many times of a period in a finite set. -/
theorem finite_times (g : SimpleClosedCurve (𝓡 2) F) {P : Set F} (hP : P.Finite) (a : ℝ) :
    (Icc a (a + 1) ∩ g.toFun ⁻¹' P).Finite := by
  refine ((Finite.of_finite_image (hP.subset ?_) ((g.injOn_Ico a).mono inter_subset_left)).union
    (finite_singleton (a + 1)) : ((Ico a (a + 1) ∩ g.toFun ⁻¹' P) ∪ {a + 1}).Finite).subset ?_
  · rintro _ ⟨t, ⟨-, ht⟩, rfl⟩
    exact ht
  · rintro t ⟨⟨h₁, h₂⟩, ht⟩
    exact h₂.lt_or_eq.imp (fun h => ⟨⟨h₁, h⟩, ht⟩) id

variable [IsManifold (𝓡 2) ∞ F]

omit [T2Space F] in
/-- Exchanging two independent vectors exchanges the positive pairs with the others. -/
theorem isPositivePair_swap (o : ManifoldOrientation (𝓡 2) F) (z : F)
    {v w : EuclideanSpace ℝ (Fin 2)} (h : Submodule.span ℝ ({v, w} : Set _) = ⊤) :
    IsPositivePair o z w v ↔ ¬IsPositivePair o z v w := by
  have hind : LinearIndependent ℝ ![v, w] :=
    linearIndependent_of_top_le_span_of_card_eq_finrank
      (by rw [Matrix.range_cons_cons_empty, h]) (by simp)
  exact ⟨fun h₁ h₂ => not_isPositiveFrame_swap h₁ h₂,
    fun h₁ => (isPositiveFrame_or_swap (o.orient z) hind).resolve_left h₁⟩

omit [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] in
/-- Two colours leave a third. -/
theorem exists_ne_ne (m c : Fin 3) : ∃ d, d ≠ m ∧ d ≠ c := by
  revert m c
  decide

omit [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] in
/-- The colour left by two colours is unique. -/
theorem eq_of_ne_ne {a b m c : Fin 3} (hc : c ≠ m) (ha : a ≠ m) (ha' : a ≠ c) (hb : b ≠ m)
    (hb' : b ≠ c) : a = b := by
  revert hc ha ha' hb hb'
  revert a b m c
  decide

variable {col : I → Fin 3} {γ : I → SimpleClosedCurve (𝓡 2) F}

omit [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] in
/-- An order taken from `θ` round a circle. -/
theorem lt_of_cyclic_order {θ θ' p q a b : ℝ} (hθ : θ' = if θ ∈ Ico (0 : ℝ) 1 then θ else 0)
    (hp : p ∈ Ico θ' (θ' + 1)) (hq : q ∈ Ico θ' (θ' + 1)) (heq : a = b → Int.fract p = Int.fract q)
    (h₂ : b < a → (θ ≤ Int.fract q ↔ θ ≤ Int.fract p) → Int.fract q < Int.fract p)
    (h₄ : θ ≤ Int.fract p → Int.fract q < θ → a < b) (hlt : p < q) : a < b := by
  have hθ' : θ' ∈ Ico (0 : ℝ) 1 := by
    subst hθ; split_ifs with h
    exacts [h, ⟨le_rfl, one_pos⟩]
  have hfr : ∀ {p}, p ∈ Ico θ' (θ' + 1) → (Int.fract p = p ∧ θ' ≤ p) ∨
      (Int.fract p = p - 1 ∧ p - 1 < θ') := fun {p} hp => by
    rcases lt_or_ge p 1 with h | h
    · exact .inl ⟨Int.fract_eq_self.2 ⟨hθ'.1.trans hp.1, h⟩, hp.1⟩
    · refine .inr ⟨?_, by linarith [hp.2]⟩
      rw [← Int.fract_sub_one]
      exact Int.fract_eq_self.2 ⟨by linarith, by linarith [hp.2, hθ'.2]⟩
  have hb := Int.fract_lt_one p
  have hb' := Int.fract_lt_one q
  have hc := Int.fract_nonneg p
  have hc' := Int.fract_nonneg q
  by_contra hle
  rcases (not_lt.1 hle).eq_or_lt with h | h
  · have := heq h.symm
    rcases hfr hp with ⟨a₁, a₂⟩ | ⟨a₁, a₂⟩ <;> rcases hfr hq with ⟨b₁, b₂⟩ | ⟨b₁, b₂⟩ <;> linarith
  · by_cases hin : θ ∈ Ico (0 : ℝ) 1
    · rw [if_pos hin] at hθ
      rcases hfr hp with ⟨a₁, a₂⟩ | ⟨a₁, a₂⟩ <;> rcases hfr hq with ⟨b₁, b₂⟩ | ⟨b₁, b₂⟩
      · linarith [h₂ h (iff_of_true (by linarith) (by linarith))]
      · linarith [h₄ (by linarith) (by linarith)]
      · linarith
      · linarith [h₂ h (iff_of_false (by linarith) (by linarith))]
    · rw [if_neg hin] at hθ
      rw [hθ, zero_add] at hp hq
      rw [Int.fract_eq_self.2 hp, Int.fract_eq_self.2 hq] at h₂
      by_cases hneg : θ < 0
      · linarith [h₂ h (iff_of_true (by linarith [hq.1]) (by linarith [hp.1]))]
      · have : 1 ≤ θ := by
          by_contra h'
          exact hin ⟨not_lt.1 hneg, not_le.1 h'⟩
        linarith [h₂ h (iff_of_false (by linarith [hq.2]) (by linarith [hp.2]))]

omit [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] in
/-- The side of a copy from the sign of its crossing. -/
theorem iff_eq_decide {P : Prop} {σ : Bool} {s : ℤˣ} :
    ((s = 1 ↔ (P ↔ σ = true)) → (P ↔ σ = decide (s = 1))) ∧
      ((s = 1 ↔ ¬(P ↔ σ = true)) → (P ↔ ¬σ = decide (s = 1))) := by
  by_cases hP : P <;> by_cases hs : s = 1 <;> cases σ <;> simp [hP, hs]

/-- The curve `i` of another colour is at the core of the band `e` at the time `t` of its period
from `st i`, at the angle `v`. -/
def IsCoreTime (γ : I → SimpleClosedCurve (𝓡 2) F) (col : I → Fin 3) (j : I) (e : ℝ × ℝ → F)
    (st : I → ℝ) (i : I) (t v : ℝ) : Prop :=
  col i ≠ col j ∧ t ∈ Ico (st i) (st i + 1) ∧ v ∈ Ico (0 : ℝ) 1 ∧ γ i t = e (v, 0)

/-- The parallel at height `s` has one crossing, at the time `U i t` and angle `V i t`, beside each
crossing of the core of the band `e` with the other colours, and no others. -/
structure IsBandCopy (γ : I → SimpleClosedCurve (𝓡 2) F) (col : I → Fin 3) (j : I)
    {e : ℝ × ℝ → F} (he : IsAnnularBand (𝓡 2) e) (s : ℝ) (st : I → ℝ) (U V : I → ℝ → ℝ) : Prop where
  /-- The parallel is transverse to the other colours. -/
  transverse : ∀ i, col i ≠ col j → (he.parallel s).IsTransverse (γ i)
  /-- A copy is on both curves. -/
  apply_eq : ∀ i t v, IsCoreTime γ col j e st i t v → γ i (U i t) = e (V i t, s)
  /-- A copy is within the period. -/
  mem_period : ∀ i t v, IsCoreTime γ col j e st i t v → U i t ∈ Ioo (st i) (st i + 1)
  /-- Its angle is within the period. -/
  mem_angle : ∀ i t v, IsCoreTime γ col j e st i t v → V i t ∈ Ioo (0 : ℝ) 1
  /-- Its side is that to which the curve climbs. -/
  lt_iff : ∀ i t v, IsCoreTime γ col j e st i t v →
    (t < U i t ↔ 0 < deriv (fun u => bandHeight e (γ i u)) t)
  /-- The curve climbs at both or at neither. -/
  deriv_iff : ∀ i t v, IsCoreTime γ col j e st i t v →
    (0 < deriv (fun u => bandHeight e (γ i u)) (U i t) ↔
      0 < deriv (fun u => bandHeight e (γ i u)) t)
  /-- In between the curve is in the band. -/
  mem_band : ∀ i t v, IsCoreTime γ col j e st i t v → ∀ w ∈ uIcc t (U i t),
    γ i w ∈ e '' (univ ×ˢ Icc 0 s)
  /-- In between it has no other crossing. -/
  alone : ∀ i t v, IsCoreTime γ col j e st i t v → ∀ z ∈ Ico (st i) (st i + 1),
    z ∈ uIcc t (U i t) → γ i z ∈ crossingSet col γ → z = t
  /-- In between it has no other copy. -/
  apart : ∀ i t t' v v', IsCoreTime γ col j e st i t v → IsCoreTime γ col j e st i t' v' →
    U i t' ∈ uIcc t (U i t) → t' = t
  /-- The copies follow one another as the crossings do. -/
  mono : ∀ i i' t t' v v', IsCoreTime γ col j e st i t v → IsCoreTime γ col j e st i' t' v' →
    v < v' → V i t < V i' t'
  /-- There is no other crossing with the parallel. -/
  exists_eq : ∀ i u v, col i ≠ col j → γ i u = e (v, s) →
    ∃ t w, IsCoreTime γ col j e st i t w ∧ ∃ z : ℤ, u = U i t + z
  /-- The parallel avoids the crossings. -/
  avoid : ∀ i u v, col i ≠ col j → γ i u = e (v, s) → γ i u ∉ crossingSet col γ

/-- At the crossings with the other colours the curve `C` follows the parallel at height `s` in one
block, cut into the curve `S` at `θ`. -/
structure IsBandFollower (γ : I → SimpleClosedCurve (𝓡 2) F) (col : I → Fin 3) (j : I)
    {e : ℝ × ℝ → F} (he : IsAnnularBand (𝓡 2) e) (s : ℝ) (S C : SimpleClosedCurve (𝓡 2) F)
    (hole : ℝ → Prop) (φ ψ : ℝ → ℝ) (θ : ℝ) : Prop where
  /-- It misses the curves of the colour. -/
  disjoint : ∀ i, col i = col j → Disjoint (γ i).range C.range
  /-- The crossings of `S` are outside the band. -/
  not_mem_band : ∀ i, col i ≠ col j → ∀ x ∈ S.range ∩ (γ i).range, x ∉ e '' (univ ×ˢ Icc 0 s)
  /-- `S` starts off the other colours. -/
  base : ∀ i, col i ≠ col j → S 0 ∉ (γ i).range
  /-- `C` starts off the other colours. -/
  base' : ∀ i, col i ≠ col j → C 0 ∉ (γ i).range
  /-- At a crossing `C` runs along the parallel or along `S`. -/
  cases : ∀ i, col i ≠ col j → ∀ t ∈ Ioo (0 : ℝ) 1, C t ∈ (γ i).range →
    (hole t → φ t ∈ Ioo (0 : ℝ) 1 ∧ C t = e (φ t, s) ∧
      ∃ l > (0 : ℝ), C.velocity t = l • (he.parallel s).velocity (φ t)) ∧
    (¬hole t → ψ t ∈ Ioo (0 : ℝ) 1 ∧ C t = S (ψ t) ∧
      ∃ l > (0 : ℝ), C.velocity t = l • S.velocity (ψ t))
  /-- It meets all crossings of the parallel. -/
  onto_parallel : ∀ i, col i ≠ col j → ∀ v ∈ Ioo (0 : ℝ) 1, e (v, s) ∈ (γ i).range →
    ∃ t ∈ Ioo (0 : ℝ) 1, hole t ∧ φ t = v ∧ C t = e (v, s)
  /-- It meets all crossings of `S`. -/
  onto_curve : ∀ i, col i ≠ col j → ∀ w ∈ Ioo (0 : ℝ) 1, S w ∈ (γ i).range →
    ∃ t ∈ Ioo (0 : ℝ) 1, ¬hole t ∧ ψ t = w ∧ C t = S w
  /-- The order of the crossings. -/
  order : ∀ i i', col i ≠ col j → col i' ≠ col j → ∀ t ∈ Ioo (0 : ℝ) 1, ∀ t' ∈ Ioo (0 : ℝ) 1,
    C t ∈ (γ i).range → C t' ∈ (γ i').range →
    (hole t → hole t' → t < t' → φ t < φ t') ∧
    (¬hole t → ¬hole t' → t < t' → (θ ≤ ψ t ↔ θ ≤ ψ t') → ψ t < ψ t') ∧
    (¬hole t → hole t' → (t < t' ↔ θ ≤ ψ t)) ∧
    (¬hole t → ¬hole t' → θ ≤ ψ t → ψ t' < θ → t < t')

/-- All thin parallels on one side of a band round a curve of a loose system copy its
crossings. -/
theorem IsLooseSystem.exists_isBandCopy [Finite I] (o : ManifoldOrientation (𝓡 2) F)
    (hl : IsLooseSystem col γ) (j : I) {e : ℝ × ℝ → F} (he : IsAnnularBand (𝓡 2) e)
    (hcore : ∀ t, γ j t = e (t, 0)) (h0 : ∀ i, col i ≠ col j → e (0, 0) ∉ (γ i).range) :
    ∃ δ > 0, ∀ s ∈ Ioo (0 : ℝ) δ, ∃ st U V, IsBandCopy γ col j he s st U V := by
  classical
  let _ := Fintype.ofFinite I
  set c := col j with hc
  have hvel : ∀ t, (γ j).velocity t = (he.parallel 0).velocity t := fun t => by
    unfold SimpleClosedCurve.velocity
    rw [show (γ j).toFun = (he.parallel 0).toFun from funext hcore]
  let eB := Fintype.equivFin {i // col i ≠ c}
  let b : Fin (Fintype.card {i // col i ≠ c}) → SimpleClosedCurve (𝓡 2) F :=
    fun n => γ (eB.symm n).1
  have hp0 : ∀ n, (he.parallel 0).IsTransverse (b n) := fun n u w h => by
    rw [← hvel]
    exact hl.transverse j _ (Ne.symm (eB.symm n).2) u w ((hcore u).trans h)
  -- a start on every curve and the separation of the crossings
  have hfin := hl.finite_crossingSet o
  have hstart : ∀ i, ∃ t, γ i t ∉ crossingSet col γ := fun i => by
    obtain ⟨t, ht, htn⟩ := (Ioo_infinite (zero_lt_one (α := ℝ))).exists_notMem_finset
      ((finite_times (γ i) hfin 0).toFinset)
    exact ⟨t, fun h => htn ((Set.Finite.mem_toFinset _).2
      ⟨⟨ht.1.le, by linarith [ht.2]⟩, h⟩)⟩
  choose st hst using hstart
  obtain ⟨η, hη, hsep⟩ : ∃ η > 0, ∀ x ∈ (⋃ i, (Icc (st i) (st i + 1) ∩
      (γ i).toFun ⁻¹' crossingSet col γ) ∪ {st i, st i + 1}) ∪
        (Icc 0 (0 + 1) ∩ (γ j).toFun ⁻¹' crossingSet col γ),
      ∀ y ∈ (⋃ i, (Icc (st i) (st i + 1) ∩ (γ i).toFun ⁻¹' crossingSet col γ) ∪
          {st i, st i + 1}) ∪ (Icc 0 (0 + 1) ∩ (γ j).toFun ⁻¹' crossingSet col γ),
        x ≠ y → 2 * η < |x - y| :=
    exists_margin ((finite_iUnion fun i => (finite_times (γ i) hfin _).union (toFinite _)).union
      (finite_times _ hfin _))
  have hsepC : ∀ i t t', t ∈ Ico (st i) (st i + 1) → t' ∈ Ico (st i) (st i + 1) →
      γ i t ∈ crossingSet col γ → γ i t' ∈ crossingSet col γ → |t - t'| < 2 * η → t = t' := by
    intro i t t' ht ht' hγ hγ' hlt
    by_contra hne
    exact (hsep t (.inl (mem_iUnion.2 ⟨i, .inl ⟨Ico_subset_Icc_self ht, hγ⟩⟩)) t'
      (.inl (mem_iUnion.2 ⟨i, .inl ⟨Ico_subset_Icc_self ht', hγ'⟩⟩)) hne).not_gt hlt
  have hnear : ∀ i t u, t ∈ Ico (st i) (st i + 1) → γ i t ∈ crossingSet col γ → |u - t| < η →
      u ∈ Ioo (st i) (st i + 1) := by
    intro i t u ht hγ hu
    have h₁ := hsep t (.inl (mem_iUnion.2 ⟨i, .inl ⟨Ico_subset_Icc_self ht, hγ⟩⟩)) (st i)
      (.inl (mem_iUnion.2 ⟨i, .inr (.inl rfl)⟩)) fun h => hst i (h ▸ hγ)
    have h₂ := hsep t (.inl (mem_iUnion.2 ⟨i, .inl ⟨Ico_subset_Icc_self ht, hγ⟩⟩)) (st i + 1)
      (.inl (mem_iUnion.2 ⟨i, .inr (.inr rfl)⟩)) ht.2.ne
    rw [abs_of_nonneg (sub_nonneg.2 ht.1)] at h₁
    rw [abs_of_neg (sub_neg.2 ht.2)] at h₂
    obtain ⟨h₃, h₄⟩ := abs_lt.1 hu
    constructor <;> linarith
  obtain ⟨δ, hδ, hδc⟩ := he.exists_copy o b hp0 (fun n => h0 _ (eB.symm n).2) hη
  refine ⟨δ, hδ, fun s hs => ?_⟩
  obtain ⟨hPb', -, U₀, V₀, hUV₀, hsurj₀⟩ := hδc s hs
  have hPb : ∀ i, col i ≠ c → (he.parallel s).IsTransverse (γ i) := fun i hi => by
    simpa [b] using hPb' (eB ⟨i, hi⟩)
  -- the copies at all times
  obtain ⟨U, V, hUV, hsurj⟩ : ∃ U V : I → ℝ → ℝ,
      (∀ i, col i ≠ c → ∀ t, ∀ v ∈ Ico (0 : ℝ) 1, γ i t = e (v, 0) →
        γ i (U i t) = e (V i t, s) ∧ |U i t - t| < η ∧ |V i t - v| < η ∧ V i t ∈ Ioo (0 : ℝ) 1 ∧
        (t < U i t ↔ 0 < deriv (fun u => bandHeight e (γ i u)) t) ∧ U i t ≠ t ∧
        (0 < deriv (fun u => bandHeight e (γ i u)) (U i t) ↔
          0 < deriv (fun u => bandHeight e (γ i u)) t) ∧
        ∀ w ∈ uIcc t (U i t), γ i w ∈ e '' (univ ×ˢ Icc 0 s)) ∧
      ∀ i, col i ≠ c → ∀ u v, γ i u = e (v, s) → ∃ t ∈ Ico (st i) (st i + 1),
        ∃ w ∈ Ico (0 : ℝ) 1, ∃ z : ℤ, γ i t = e (w, 0) ∧ u = U i t + z := by
    refine ⟨fun i t => if h : col i ≠ c then U₀ (eB ⟨i, h⟩) (Int.fract t) + ⌊t⌋ else 0,
      fun i t => if h : col i ≠ c then V₀ (eB ⟨i, h⟩) (Int.fract t) else 0,
      fun i hi t v hv htv => ?_, fun i hi u v huv => ?_⟩
    · simp only [dif_pos hi]
      have hb : ∀ w, b (eB ⟨i, hi⟩) w = γ i w := fun w => by simp [b]
      have hper : ∀ w, γ i (w + ⌊t⌋) = γ i w := fun w => apply_add_int (γ i) w _
      have hbe : b (eB ⟨i, hi⟩) (Int.fract t) = e (v, 0) := by
        rw [hb, ← hper, Int.fract_add_floor, htv]
      obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ :=
        hUV₀ (eB ⟨i, hi⟩) (Int.fract t) ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩ v hv hbe
      have hd : ∀ w, deriv (fun u => bandHeight e (γ i u)) (w + ⌊t⌋) =
          deriv (fun u => bandHeight e (γ i u)) w := fun w => by
        rw [← deriv_comp_add_const (fun u => bandHeight e (γ i u)) (⌊t⌋ : ℝ)]
        simp only [apply_add_int]
      simp only [hb] at h₁ h₅ h₇ h₈
      have ht : Int.fract t + ⌊t⌋ = t := Int.fract_add_floor t
      refine ⟨by rw [hper]; exact h₁, ?_, h₃, h₄, ?_, ?_, ?_, fun w hw => ?_⟩
      · convert h₂ using 2; linarith
      · conv_rhs => rw [← ht, hd]
        rw [← h₅]
        constructor <;> intro h <;> linarith
      · intro h; exact h₆ (by linarith)
      · rw [hd]
        conv_rhs => rw [← ht, hd]
        exact h₇
      · have hw' : w - ⌊t⌋ ∈ uIcc (Int.fract t) (U₀ (eB ⟨i, hi⟩) (Int.fract t)) := by
          rcases mem_uIcc.1 hw with h | h
          · exact mem_uIcc.2 (.inl ⟨by linarith [h.1], by linarith [h.2]⟩)
          · exact mem_uIcc.2 (.inr ⟨by linarith [h.1], by linarith [h.2]⟩)
        have := h₈ _ hw'
        rwa [← hper (w - ⌊t⌋), sub_add_cancel] at this
    · obtain ⟨t₀, ht₀, ⟨w₀, hw₀⟩, z, rfl⟩ := hsurj₀ (eB ⟨i, hi⟩) u v (by simpa [b] using huv)
      obtain ⟨w, hw, hww⟩ := (he.parallel 0).periodic.exists_mem_Ico₀ one_pos w₀
      obtain ⟨t, ht, htt⟩ := (γ i).periodic.exists_mem_Ico one_pos t₀ (st i)
      obtain ⟨k, hk⟩ : ∃ k : ℤ, t = t₀ + k := (γ i).injective_mod _ _ htt
      have hfl : ⌊t⌋ = k ∧ Int.fract t = t₀ := by
        have : ⌊t⌋ = k := Int.floor_eq_iff.2 ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
        exact ⟨this, by rw [Int.fract, this, hk]; ring⟩
      refine ⟨t, ht, w, hw, z - k, ?_, ?_⟩
      · rw [← htt]
        have : γ i t₀ = b (eB ⟨i, hi⟩) t₀ := by simp [b]
        exact this.trans (hw₀.symm.trans hww)
      · simp only [dif_pos hi, hfl.2, hfl.1]
        push_cast
        ring
  have hcross : ∀ {i t v}, IsCoreTime γ col j e st i t v → γ i t ∈ crossingSet col γ :=
    fun {i t v} h => ⟨i, j, h.1, ⟨t, rfl⟩, ⟨v, (hcore v).trans h.2.2.2.symm⟩⟩
  have hall := fun {i t v} (h : IsCoreTime γ col j e st i t v) => hUV i h.1 t v h.2.2.1 h.2.2.2
  have hwin : ∀ {i t v}, IsCoreTime γ col j e st i t v → U i t ∈ Ioo (st i) (st i + 1) :=
    fun {i t v} h => hnear i t _ h.2.1 (hcross h) (hall h).2.1
  refine ⟨st, U, V, hPb, fun i t v h => (hall h).1, fun i t v h => hwin h,
    fun i t v h => (hall h).2.2.2.1, fun i t v h => (hall h).2.2.2.2.1,
    fun i t v h => (hall h).2.2.2.2.2.2.1,
    fun i t v h => (hall h).2.2.2.2.2.2.2, fun i t v h z hz hin hγ => ?_,
    fun i t t' v v' h h' hin => ?_, fun i i' t t' v v' h h' hlt => ?_, fun i u v hi huv => ?_,
    fun i u v hi huv hu => ?_⟩
  · exact hsepC i z t hz h.2.1 hγ (hcross h)
      (by linarith [(abs_sub_left_of_mem_uIcc hin).trans_lt (hall h).2.1])
  · refine hsepC i t' t h'.2.1 h.2.1 (hcross h') (hcross h) ?_
    have h₁ := abs_lt.1 ((abs_sub_left_of_mem_uIcc hin).trans_lt (hall h).2.1)
    have h₂ := abs_lt.1 (hall h').2.1
    rw [abs_lt]
    constructor <;> linarith
  · have hd : ∀ {i t v}, IsCoreTime γ col j e st i t v → γ j v ∈ crossingSet col γ :=
      fun {i t v} h => by
        rw [hcore, ← h.2.2.2]
        exact hcross h
    have hs' := hsep v (.inr ⟨Ico_subset_Icc_self (by simpa using h.2.2.1), hd h⟩) v'
      (.inr ⟨Ico_subset_Icc_self (by simpa using h'.2.2.1), hd h'⟩) hlt.ne
    rw [abs_of_neg (sub_neg.2 hlt)] at hs'
    linarith [(abs_lt.1 (hall h).2.2.1).2, (abs_lt.1 (hall h').2.2.1).1]
  · obtain ⟨t, ht, w, hw, z, htw, hz⟩ := hsurj i hi u v huv
    exact ⟨t, w, ⟨hi, ht, hw, htw⟩, z, hz⟩
  · obtain ⟨t, ht, w, hw, z, htw, rfl⟩ := hsurj i hi u v huv
    have h : IsCoreTime γ col j e st i t w := ⟨hi, ht, hw, htw⟩
    rw [apply_add_int] at hu
    exact (hall h).2.2.2.2.2.1 (hsepC i _ t (Ioo_subset_Ico_self (hwin h)) ht hu (hcross h)
      (by linarith [(hall h).2.1]))

namespace IsBandFollower

variable {j : I} {e : ℝ × ℝ → F} {he : IsAnnularBand (𝓡 2) e} {s : ℝ}
  {S C : SimpleClosedCurve (𝓡 2) F} {hole : ℝ → Prop} {φ ψ : ℝ → ℝ} {θ : ℝ} {st : I → ℝ}
  {U V : I → ℝ → ℝ}

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- A common point of the follower and another colour at a time in the period. -/
theorem exists_time (hf : IsBandFollower γ col j he s S C hole φ ψ θ) {i : I} {t u : ℝ}
    (hi : col i ≠ col j) (h : γ i u = C t) :
    ∃ t' ∈ Ioo (0 : ℝ) 1, ∃ z : ℤ, t = t' + z ∧ γ i u = C t' := by
  have hf' : C (Int.fract t) = C t := by
    rw [← apply_add_int C (Int.fract t) ⌊t⌋, Int.fract_add_floor]
  refine ⟨_, ⟨(Int.fract_nonneg t).lt_of_ne fun h' => hf.base' i hi ⟨u, ?_⟩, Int.fract_lt_one t⟩,
    ⌊t⌋, (Int.fract_add_floor t).symm, h.trans hf'.symm⟩
  exact h.trans (by rw [← hf', ← h'])

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- A common point of the follower and another colour is on `S` or on the parallel. -/
theorem mem_range_or (hf : IsBandFollower γ col j he s S C hole φ ψ θ) {i : I} {z : F}
    (hi : col i ≠ col j) (hz : z ∈ C.range) (hz' : z ∈ (γ i).range) :
    z ∈ S.range ∨ ∃ u v, γ i u = z ∧ z = e (v, s) := by
  obtain ⟨t, rfl⟩ := hz
  obtain ⟨u, hu⟩ := hz'
  obtain ⟨t', ht', -, -, h⟩ := hf.exists_time hi hu
  have hz : C t' = C t := h.symm.trans hu
  obtain ⟨h₁, h₂⟩ := hf.cases i hi t' ht' ⟨u, h⟩
  by_cases hh : hole t'
  · exact .inr ⟨u, φ t', hu, hz.symm.trans (h₁ hh).2.1⟩
  · exact .inl ⟨ψ t', (h₂ hh).2.1.symm.trans hz⟩

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- The system with the follower in place of `S` is loose. -/
theorem isLooseSystem (hf : IsBandFollower γ col j he s S C hole φ ψ θ)
    (hl : IsLooseSystem col γ) (hu : IsBandCopy γ col j he s st U V)
    (hlS : IsLooseSystem (fun i : Option I => i.elim (col j) col) (fun i => i.elim S γ)) :
    IsLooseSystem (fun i : Option I => i.elim (col j) col) (fun i => i.elim C γ) := by
  set c := col j with hc
  have hCb : ∀ i, col i ≠ c → C.IsTransverse (γ i) := fun i hi t u h => by
    obtain ⟨t', ht', z, rfl, h'⟩ := hf.exists_time hi h.symm
    obtain ⟨h₁, h₂⟩ := hf.cases i hi t' ht' ⟨u, h'⟩
    have hspan : ∀ {w : EuclideanSpace ℝ (Fin 2)} {l : ℝ}, 0 < l →
        Submodule.span ℝ {w, (γ i).velocity u} = ⊤ →
          Submodule.span ℝ {l • w, (γ i).velocity u} = ⊤ := fun {w l} hl hw => by
      rw [Submodule.span_insert, Submodule.span_singleton_smul_eq hl.ne'.isUnit,
        ← Submodule.span_insert, hw]
    rw [SimpleClosedCurve.velocity_add_int]
    by_cases hh : hole t'
    · obtain ⟨-, hC, l, hl, hv⟩ := h₁ hh
      rw [hv]
      exact hspan hl
        (hu.transverse i hi (φ t') u (show e (φ t', s) = γ i u from hC.symm.trans h'.symm))
    · obtain ⟨-, hC, l, hl, hv⟩ := h₂ hh
      rw [hv]
      exact hspan hl (hlS.transverse none (some i) (Ne.symm hi) (ψ t') u
        (hC.symm.trans h'.symm))
  have hCtriple : ∀ {i i' z}, col i ≠ c → col i' ≠ c → col i ≠ col i' → z ∈ C.range →
      z ∈ (γ i).range → z ∉ (γ i').range := by
    intro i i' z hi hi' hne hzC hz hz'
    rcases hf.mem_range_or hi hzC hz with hS | ⟨u, v, rfl, he'⟩
    · exact hlS.noTriple none (some i) (some i') (Ne.symm hi) hne hi' z hS hz hz'
    · exact hu.avoid i u v hi he' ⟨i, i', hne, hz, hz'⟩
  have hlC : IsLooseSystem (fun i : Option I => i.elim c col) (fun i => i.elim C γ) := by
    refine ⟨fun i i' h hne => ?_, fun i i' h => ?_, fun i i' i'' h₁ h₂ h₃ z hz hz' hz'' => ?_⟩
    · rcases i with _ | i <;> rcases i' with _ | i'
      · exact absurd rfl hne
      · exact (hf.disjoint i' h.symm).symm
      · exact hf.disjoint i h
      · exact hl.disjoint i i' h fun e' => hne (e' ▸ rfl)
    · rcases i with _ | i <;> rcases i' with _ | i'
      · exact absurd rfl h
      · exact hCb i' (Ne.symm h)
      · exact (hCb i h).symm
      · exact hl.transverse i i' h
    · rcases i with _ | i <;> rcases i' with _ | i' <;> rcases i'' with _ | i''
      all_goals first
        | exact h₁ rfl
        | exact h₂ rfl
        | exact h₃ rfl
        | exact hl.noTriple i i' i'' h₁ h₂ h₃ z hz hz' hz''
        | exact hCtriple (Ne.symm h₁) h₃ h₂ hz hz' hz''
        | exact hCtriple h₁ (Ne.symm h₂) (Ne.symm h₃) hz' hz hz''
        | exact hCtriple (Ne.symm h₃) h₂ h₁ hz'' hz hz'
  exact hlC

/-- The marking with the follower is the marking with `S` slid over the core. -/
theorem exists_isSlide [Finite I] (hf : IsBandFollower γ col j he s S C hole φ ψ θ)
    (o : ManifoldOrientation (𝓡 2) F) (hl : IsLooseSystem col γ)
    (hcore : ∀ t, γ j t = e (t, 0)) (hs : 0 < s) (hu : IsBandCopy γ col j he s st U V)
    (hlS : IsLooseSystem (fun i : Option I => i.elim (col j) col) (fun i => i.elim S γ)) :
    ∃ (X Y : Type) (_ : Finite X) (_ : Finite Y)
      (M : Marking (fun i : Option I => i.elim (col j) col) X)
      (N : Marking (fun i : Option I => i.elim (col j) col) Y) (pt : X → F) (pt' : Y → F)
      (left : Bool) (old mate : X → Y),
      IsMarkingOf o (fun i => i.elim S γ) M pt ∧ IsMarkingOf o (fun i => i.elim C γ) N pt' ∧
        M.IsSlide N none (some j) left old mate := by
  classical
  set c := col j with hc
  have hlC := hf.isLooseSystem hl hu hlS
  obtain ⟨σ, hσ⟩ := he.exists_sign o
  have hvel : ∀ t, (γ j).velocity t = (he.parallel 0).velocity t := fun t => by
    unfold SimpleClosedCurve.velocity
    rw [show (γ j).toFun = (he.parallel 0).toFun from funext hcore]
  -- the marking of the old system
  let θ' : ℝ := if θ ∈ Ico (0 : ℝ) 1 then θ else 0
  let start : Option I → ℝ := fun i => i.elim θ' fun i => if col i = c then 0 else st i
  obtain ⟨X, _, M, pt, hM, hI⟩ := hlS.exists_isMarkingOf o start
  have hsome : ∀ {x d}, d ≠ M.miss x → d ≠ c → ∃ i, M.curve x d = some i ∧ col i = d := by
    intro x d hd hdc
    have := M.col_curve x d hd
    rcases hi : M.curve x d with _ | i
    · rw [hi] at this; exact absurd this.symm hdc
    · rw [hi] at this; exact ⟨i, rfl, this⟩
  have hnone : ∀ {x d}, d ≠ M.miss x → M.curve x d = none → d = c ∧ M.On x none := by
    intro x d hd h
    exact ⟨by simpa [h] using (M.col_curve x d hd).symm, h ▸ Marking.on_curve hd⟩
  have hcross : ∀ x, ¬M.On x none → pt x ∈ crossingSet col γ := by
    intro x hx
    obtain ⟨ne1, ne2, ne12⟩ := add_one_ne (M.miss x)
    have hs : ∀ {d}, d ≠ M.miss x → ∃ i, M.curve x d = some i ∧ col i = d := fun {d} hd => by
      rcases hi : M.curve x d with _ | i
      · exact absurd (hnone hd hi).2 hx
      · exact ⟨i, rfl, by simpa [hi] using M.col_curve x d hd⟩
    obtain ⟨i₁, e₁, c₁⟩ := hs ne1
    obtain ⟨i₂, e₂, c₂⟩ := hs ne2
    exact ⟨i₁, i₂, by rw [c₁, c₂]; exact ne12,
      hM.on_iff.1 (e₁ ▸ Marking.on_curve ne1 : M.On x (some i₁)),
      hM.on_iff.1 (e₂ ▸ Marking.on_curve ne2 : M.On x (some i₂))⟩
  have hoth : ∀ x, ∃ i, c ≠ M.miss x → col i ≠ c ∧ M.On x (some i) := by
    intro x
    obtain ⟨d, hd, hdc⟩ := exists_ne_ne (M.miss x) c
    obtain ⟨i, hi, hid⟩ := hsome hd hdc
    exact ⟨i, fun _ => ⟨hid ▸ hdc, hi ▸ Marking.on_curve hd⟩⟩
  choose oth hoth using hoth
  have hothU : ∀ {x i}, c ≠ M.miss x → col i ≠ c → M.On x (some i) → i = oth x := by
    intro x i hx hi hxi
    obtain ⟨h₁, h₂⟩ := hoth x hx
    have he' : col i = col (oth x) := eq_of_ne_ne hx hxi.1 hi h₂.1 h₁
    exact Option.some_injective _ (hxi.2.symm.trans ((congrArg (M.curve x) he').trans h₂.2))
  have hcurve : ∀ {x d}, c ≠ M.miss x → d ≠ M.miss x → d ≠ c →
      M.curve x d = some (oth x) ∧ col (oth x) = d := by
    intro x d hx hd hdc
    obtain ⟨i, hi, hid⟩ := hsome hd hdc
    obtain rfl := hothU hx (hid ▸ hdc) (hi ▸ Marking.on_curve hd : M.On x (some i))
    exact ⟨hi, hid⟩
  have hwin : ∀ {x i}, col i ≠ c → M.On x (some i) →
      M.pos x (some i) ∈ Ico (st i) (st i + 1) := fun {x i} hi hx => by
    have := hI x (some i) hx
    simp only [start, Option.elim_some, if_neg hi] at this
    exact this
  have hwin0 : ∀ {x i}, col i = c → M.On x (some i) → M.pos x (some i) ∈ Ico (0 : ℝ) 1 :=
    fun {x i} hi hx => by
      have := hI x (some i) hx
      simp only [start, Option.elim_some, if_pos hi, zero_add] at this
      exact this
  -- the crossings of `S`
  have hTS : ∀ x, M.On x none → ∃ t ∈ Ioo (0 : ℝ) 1, ¬hole t ∧
      ψ t = Int.fract (M.pos x none) ∧ C t = pt x := by
    intro x hx
    obtain ⟨hi, hxi⟩ := hoth x hx.1
    have hS : S (Int.fract (M.pos x none)) = pt x := by
      rw [← apply_add_int S _ ⌊M.pos x none⌋, Int.fract_add_floor]
      exact hM.apply_pos x none hx
    obtain ⟨t, ht, hh, hψ, hC⟩ := hf.onto_curve (oth x) hi (Int.fract (M.pos x none))
      ⟨(Int.fract_nonneg _).lt_of_ne fun h => hf.base _ hi (h ▸ hS ▸ hM.on_iff.1 hxi),
        Int.fract_lt_one _⟩ (hS ▸ hM.on_iff.1 hxi)
    exact ⟨t, ht, hh, hψ, hC.trans hS⟩
  choose! TS hTS hTSh hTSψ hTSC using hTS
  -- the crossings of `j` and their copies
  let tB : X → ℝ := fun q => M.pos q (some (oth q))
  let Uq : X → ℝ := fun q => U (oth q) (tB q)
  let Vq : X → ℝ := fun q => V (oth q) (tB q)
  have hK : ∀ {q}, M.On q (some j) →
      IsCoreTime γ col j e st (oth q) (tB q) (M.pos q (some j)) := fun {q} hq => by
    obtain ⟨hi, hqi⟩ := hoth q hq.1
    exact ⟨hi, hwin hi hqi, hwin0 rfl hq, ((hM.apply_pos q (some (oth q)) hqi : _ = pt q)).trans
      ((hM.apply_pos q (some j) hq).symm.trans (hcore _))⟩
  have hptB : ∀ {q}, M.On q (some j) → γ (oth q) (tB q) = pt q := fun {q} hq =>
    hM.apply_pos q (some (oth q)) (hoth q hq.1).2
  have hUq : ∀ {q}, M.On q (some j) → γ (oth q) (Uq q) = e (Vq q, s) := fun {q} hq =>
    hu.apply_eq _ _ _ (hK hq)
  have hTM : ∀ q, M.On q (some j) → ∃ t ∈ Ioo (0 : ℝ) 1, hole t ∧ φ t = Vq q ∧
      C t = e (Vq q, s) := fun q hq =>
    hf.onto_parallel (oth q) (hK hq).1 _ (hu.mem_angle _ _ _ (hK hq)) ⟨_, hUq hq⟩
  choose! TM hTM hTMh hTMφ hTMC using hTM
  have hCS : ∀ {x}, M.On x none → C (TS x) ∈ (γ (oth x)).range := fun {x} hx =>
    hTSC x hx ▸ hM.on_iff.1 (hoth x hx.1).2
  have hCM : ∀ {q}, M.On q (some j) → C (TM q) ∈ (γ (oth q)).range := fun {q} hq =>
    ⟨_, (hUq hq).trans (hTMC q hq).symm⟩
  let Y := X ⊕ {q // M.On q (some j)}
  let mi : Y → Fin 3 := Sum.elim M.miss fun q => M.miss q.1
  let cu : Y → Fin 3 → Option I :=
    Sum.elim M.curve fun q d => if d = c then none else M.curve q.1 d
  let ti : Y → Fin 3 → ℝ := Sum.elim
    (fun x d => if d = c ∧ M.curve x d = none then TS x else M.time x d)
    fun q d => if d = c then TM q.1 else Uq q.1
  let pt' : Y → F := Sum.elim pt fun q => e (Vq q.1, s)
  have happ : ∀ y d, d ≠ mi y → (cu y d).elim C γ (ti y d) = pt' y := by
    rintro (x | ⟨q, hq⟩) d hd
    · change d ≠ M.miss x at hd
      have h₁ := hM.apply_time (x := x) hd
      simp only [cu, ti, pt', Sum.elim_inl]
      split_ifs with hh
      · rw [hh.2]
        exact hTSC x (hnone hd hh.2).2
      · rcases hi : M.curve x d with _ | i
        · exact absurd ⟨(hnone hd hi).1, hi⟩ hh
        · rw [hi] at h₁
          exact h₁
    · change d ≠ M.miss q at hd
      simp only [cu, ti, pt', Sum.elim_inr]
      split_ifs with hh
      · exact hTMC q hq
      · rw [(hcurve hq.1 hd hh).1]
        exact hUq hq
  have hinj : Injective pt' := by
    have hne : ∀ x q, M.On q (some j) → pt x ≠ e (Vq q, s) := fun x q hq h => by
      by_cases hx : M.On x none
      · exact hf.not_mem_band _ (hK hq).1 _
          ⟨hM.on_iff.1 hx, ⟨_, (hUq hq).trans h.symm⟩⟩
          ⟨(Vq q, s), ⟨trivial, hs.le, le_rfl⟩, h.symm⟩
      · exact hu.avoid _ _ _ (hK hq).1 (hUq hq) (by rw [hUq hq, ← h]; exact hcross x hx)
    rintro (x | ⟨p, hp⟩) (x' | ⟨q, hq⟩) h <;>
      simp only [pt', Sum.elim_inl, Sum.elim_inr] at h
    · exact congrArg _ (hM.injective h)
    · exact absurd h (hne x q hq)
    · exact absurd h.symm (hne x' p hp)
    · refine congrArg Sum.inr (Subtype.ext ?_)
      have hup := hUq hp
      have huq := hUq hq
      have hkp := hK hp
      have hkq := hK hq
      have heq := hptB hq
      have he' : oth p = oth q := by
        by_contra hne'
        by_cases hcc : col (oth p) = col (oth q)
        · exact disjoint_left.1 (hl.disjoint _ _ hcc hne') ⟨_, hup⟩ ⟨_, huq.trans h.symm⟩
        · exact hu.avoid _ _ _ hkp.1 hup
            ⟨_, _, hcc, ⟨_, rfl⟩, ⟨_, huq.trans (h.symm.trans hup.symm)⟩⟩
      have hU : U (oth p) (tB p) = U (oth p) (tB q) := by
        simp only [Uq] at huq
        rw [← he'] at huq hkq
        exact (γ (oth p)).injOn_Ico (st (oth p)) (Ioo_subset_Ico_self (hu.mem_period _ _ _ hkp))
          (Ioo_subset_Ico_self (hu.mem_period _ _ _ hkq)) (hup.trans (h.trans huq.symm))
      rw [← he'] at heq hkq
      refine hM.injective ((hptB hp).symm.trans (Eq.trans ?_ heq))
      rw [hu.apart (oth p) (tB q) (tB p) _ _ hkq hkp (by rw [hU]; exact right_mem_uIcc)]
  let N : Marking (fun i : Option I => i.elim c col) Y :=
    { miss := mi
      curve := cu
      time := ti
      sign := Sum.elim M.sign fun q => M.sign q.1
      col_curve := by
        rintro (x | ⟨q, hq⟩) d hd
        · exact M.col_curve x d hd
        · simp only [cu, Sum.elim_inr]
          split_ifs with hh
          exacts [hh.symm, M.col_curve q d hd]
      time_inj := fun x y d hx hy hxy ht => hinj (by
        rw [← happ x d hx, ← happ y d hy, hxy, ht]) }
  have hpos : ∀ {x i}, M.On x (some i) → N.pos (.inl x) (some i) = M.pos x (some i) :=
    fun {x i} hy => by
      show (if col i = c ∧ M.curve x (col i) = none then _ else _) = _
      rw [if_neg fun h => by simpa using h.2.symm.trans hy.2]
      rfl
  have hposN : ∀ {x}, M.On x none → N.pos (.inl x) none = TS x := fun {x} hx => by
    show (if c = c ∧ M.curve x c = none then _ else _) = _
    rw [if_pos ⟨rfl, hx.2⟩]
  -- the frames at a copy
  have hframe : ∀ {q}, M.On q (some j) →
      (IsPositivePair o (e (Vq q, s)) (C.velocity (TM q)) ((γ (oth q)).velocity (Uq q)) ↔
        IsPositivePair o (pt q) ((γ j).velocity (M.pos q (some j)))
          ((γ (oth q)).velocity (tB q))) ∧
      (IsPositivePair o (pt q) ((γ j).velocity (M.pos q (some j)))
          ((γ (oth q)).velocity (tB q)) ↔
        (0 < deriv (fun u => bandHeight e (γ (oth q) u)) (tB q) ↔ σ = true)) := by
    intro q hq
    have hk := hK hq
    obtain ⟨-, -, l, hl', hv⟩ :=
      (hf.cases _ hk.1 _ (hTM q hq) (hCM hq)).1 (hTMh q hq)
    have hd : ∀ {u v s'}, γ (oth q) u = e (v, s') →
        (he.parallel s').IsTransverse (γ (oth q)) →
          deriv (fun u => bandHeight e (γ (oth q) u)) u ≠ 0 := fun {u v s'} h htr =>
      (he.isTransverse_parallel_iff _ _).1 htr u ⟨_, h.symm⟩ (by rw [h, he.bandHeight_apply])
    have h₀ := hσ (γ (oth q)) 0 (M.pos q (some j)) (tB q) hk.2.2.2.symm (hd hk.2.2.2
      fun u w h => by
        rw [← hvel]
        exact hl.transverse j _ (Ne.symm hk.1) u w ((hcore u).trans h))
    have h₁ := hσ (γ (oth q)) s (Vq q) _ (hUq hq).symm (hd (hUq hq) (hu.transverse _ hk.1))
    rw [← hvel, show he.parallel 0 (M.pos q (some j)) = pt q from
      hk.2.2.2.symm.trans (hptB hq)] at h₀
    refine ⟨?_, h₀⟩
    rw [hv, hTMφ q hq, ← one_smul ℝ ((γ (oth q)).velocity (Uq q))]
    exact ((isPositiveFrame_planeFrame_smul_iff _ hl' one_pos).trans h₁).trans
      ((iff_congr (hu.deriv_iff _ _ _ hk) Iff.rfl).trans h₀.symm)
  -- the sign of a crossing of `j` read on the core
  have hsign : ∀ {q}, M.On q (some j) →
      (M.miss q + 1 = c → (M.sign q = 1 ↔ IsPositivePair o (pt q)
        ((γ j).velocity (M.pos q (some j))) ((γ (oth q)).velocity (tB q)))) ∧
      (M.miss q + 1 ≠ c → (M.sign q = 1 ↔ ¬IsPositivePair o (pt q)
        ((γ j).velocity (M.pos q (some j))) ((γ (oth q)).velocity (tB q)))) := by
    intro q hq
    obtain ⟨ne1, ne2, ne12⟩ := add_one_ne (M.miss q)
    have hsgn := hM.sign_iff q
    have hjc : M.curve q c = some j := hq.2
    have hti : ∀ {d}, col (oth q) = d → M.time q d = tB q := fun {d} hd => by
      simp only [tB, Marking.pos, Option.elim_some, hd]
    have hjt : M.time q c = M.pos q (some j) := rfl
    refine ⟨fun h1 => ?_, fun h1 => ?_⟩
    · obtain ⟨hc2, hcol2⟩ := hcurve hq.1 ne2 fun h => ne12 (h1.trans h.symm)
      rw [h1, hjc, hc2, hti hcol2, hjt] at hsgn
      exact hsgn
    · have h2 : M.miss q + 2 = c := eq_of_ne_ne ne1 ne2 ne12.symm hq.1 (Ne.symm h1)
      obtain ⟨hc1, hcol1⟩ := hcurve hq.1 ne1 h1
      rw [h2, hjc, hc1, hti hcol1, hjt] at hsgn
      exact hsgn.trans (isPositivePair_swap o (pt q) (hl.transverse j (oth q)
        (Ne.symm (hK hq).1) _ _ ((hcore _).trans (hK hq).2.2.2.symm)))
  have hNM : IsMarkingOf o (fun i => i.elim C γ) N pt' := by
    refine ⟨hinj, fun y i hy => ?_, fun y i hy => ?_, fun i i' z hne hzi hzi' => ?_,
      fun i y y' hy hy' => ?_, fun y => ?_⟩
    · have := happ y ((fun i : Option I => i.elim c col) i) hy.1
      rwa [show cu y _ = i from hy.2] at this
    · rcases y with x | ⟨q, hq⟩ <;> rcases i with _ | i
      · show M.On x none
        by_contra hx
        obtain ⟨d, hd, hdc⟩ := exists_ne_ne (M.miss x) c
        obtain ⟨i, hi, hid⟩ := hsome hd hdc
        rcases hf.mem_range_or (hid ▸ hdc) hy
          (hM.on_iff.1 (hi ▸ Marking.on_curve hd : M.On x (some i))) with hS | ⟨u, v, h, hev⟩
        · exact hx (hM.on_of_mem x none hS)
        · exact hu.avoid _ _ _ (hid ▸ hdc) (h.trans hev) (h ▸ hcross x hx)
      · exact hM.on_of_mem x (some i) hy
      · exact ⟨hq.1, by simp [N, cu]⟩
      · obtain ⟨hi', hqi⟩ := hoth q hq.1
        have hu' := hUq hq
        have hic : col i ≠ c := fun h =>
          disjoint_left.1 (hf.disjoint i h) hy ⟨TM q, hTMC q hq⟩
        have hii : i = oth q := by
          by_contra hne'
          by_cases hcc : col i = col (oth q)
          · exact disjoint_left.1 (hl.disjoint _ _ hcc hne') hy ⟨_, hu'⟩
          · exact hu.avoid _ _ _ hi' hu'
              ⟨_, _, Ne.symm hcc, ⟨_, rfl⟩, by rw [hu']; exact hy⟩
        subst hii
        refine ⟨hqi.1, ?_⟩
        show (if col (oth q) = c then none else M.curve q (col (oth q))) = some (oth q)
        rw [if_neg hi']
        exact hqi.2
    · have key : ∀ i, col i ≠ c → z ∈ C.range → z ∈ (γ i).range → ∃ y, pt' y = z := by
        intro k hk hC hz
        rcases hf.mem_range_or hk hC hz with hS | ⟨u, v, rfl, hev⟩
        · obtain ⟨x, hx⟩ := hM.exists_crossing none (some k) z (Ne.symm hk) hS hz
          exact ⟨.inl x, hx⟩
        · obtain ⟨t, w, ⟨-, ht, hw, htw⟩, n, rfl⟩ := hu.exists_eq k u v hk hev
          obtain ⟨q, hq⟩ := hM.exists_crossing (some j) (some k) (γ k t) (Ne.symm hk)
            ⟨w, (hcore w).trans htw.symm⟩ ⟨t, rfl⟩
          have hqj : M.On q (some j) := hM.on_of_mem q (some j)
            ⟨w, (hcore w).trans (htw.symm.trans hq.symm)⟩
          have hqi : M.On q (some k) := hM.on_of_mem q (some k) ⟨t, hq.symm⟩
          obtain rfl := hothU hqj.1 hk hqi
          obtain rfl : tB q = t := (γ (oth q)).injOn_Ico (st (oth q)) (hwin hk hqi) ht
            ((hptB hqj).trans hq)
          exact ⟨.inr ⟨q, hqj⟩, by rw [apply_add_int]; exact (hUq hqj).symm⟩
      rcases i with _ | i <;> rcases i' with _ | i'
      · exact absurd rfl hne
      · exact key i' (Ne.symm hne) hzi hzi'
      · exact key i hne hzi' hzi
      · obtain ⟨x, hx⟩ := hM.exists_crossing (some i) (some i') z hne hzi hzi'
        exact ⟨.inl x, hx⟩
    · suffices key : ∀ y, N.On y i → N.pos y i ∈ Ico (i.elim 0 fun i => if col i = c then 0 else
          st i) ((i.elim 0 fun i => if col i = c then 0 else st i) + 1) by
        have h₁ := key y hy
        have h₂ := key y' hy'
        exact abs_sub_lt_iff.2 ⟨by linarith [h₁.2, h₂.1], by linarith [h₂.2, h₁.1]⟩
      rintro (x | ⟨q, hq⟩) hy <;> rcases i with _ | i
      · rw [hposN hy]
        simpa using Ioo_subset_Ico_self (hTS x hy)
      · rw [hpos hy]
        exact hI x (some i) hy
      · rw [show N.pos (.inr ⟨q, hq⟩) none = TM q from if_pos rfl]
        simpa using Ioo_subset_Ico_self (hTM q hq)
      · have hic : col i ≠ c := fun h => by
          have := hy.2
          simp [N, cu, h] at this
        rw [show N.pos (.inr ⟨q, hq⟩) (some i) = Uq q from if_neg hic]
        have hqi : M.On q (some i) := ⟨hy.1, by
          have := hy.2; simpa [N, cu, hic] using this⟩
        obtain rfl := hothU hq.1 hic hqi
        simpa [hic] using Ioo_subset_Ico_self (hu.mem_period _ _ _ (hK hq))
    · obtain ⟨ne1, ne2, ne12⟩ := add_one_ne (mi y)
      rcases y with x | ⟨q, hq⟩
      · have hl' : ∀ d, d ≠ M.miss x → ∃ l : ℝ, 0 < l ∧
            ((M.curve x d).elim C γ).velocity
              (if d = c ∧ M.curve x d = none then TS x else M.time x d) =
              l • ((M.curve x d).elim S γ).velocity (M.time x d) := by
          intro d hd
          split_ifs with hh
          · have hx := (hnone hd hh.2).2
            obtain ⟨-, -, l, hl', hv⟩ :=
              (hf.cases _ (hoth x hx.1).1 _ (hTS x hx) (hCS hx)).2 (hTSh x hx)
            refine ⟨l, hl', ?_⟩
            rw [hh.2, hh.1]
            refine hv.trans (congrArg (l • ·) ?_)
            rw [hTSψ x hx, ← SimpleClosedCurve.velocity_add_int S _ ⌊M.pos x none⌋,
              Int.fract_add_floor]
            rfl
          · rcases hi : M.curve x d with _ | i
            · exact absurd ⟨(hnone hd hi).1, hi⟩ hh
            · exact ⟨1, one_pos, (one_smul ℝ _).symm⟩
        obtain ⟨l₁, h₁, v₁⟩ := hl' (M.miss x + 1) ne1
        obtain ⟨l₂, h₂, v₂⟩ := hl' (M.miss x + 2) ne2
        refine (hM.sign_iff x).trans ?_
        show _ ↔ IsPositivePair o (pt x)
          (((M.curve x (M.miss x + 1)).elim C γ).velocity (if M.miss x + 1 = c ∧
            M.curve x (M.miss x + 1) = none then TS x else M.time x (M.miss x + 1)))
          (((M.curve x (M.miss x + 2)).elim C γ).velocity (if M.miss x + 2 = c ∧
            M.curve x (M.miss x + 2) = none then TS x else M.time x (M.miss x + 2)))
        rw [v₁, v₂]
        exact (isPositiveFrame_planeFrame_smul_iff _ h₁ h₂).symm
      · show M.sign q = 1 ↔ IsPositivePair o (e (Vq q, s))
          (((cu (.inr ⟨q, hq⟩) (M.miss q + 1)).elim C γ).velocity
            (ti (.inr ⟨q, hq⟩) (M.miss q + 1)))
          (((cu (.inr ⟨q, hq⟩) (M.miss q + 2)).elim C γ).velocity
            (ti (.inr ⟨q, hq⟩) (M.miss q + 2)))
        change M.miss q + 1 ≠ M.miss q at ne1
        change M.miss q + 2 ≠ M.miss q at ne2
        change M.miss q + 1 ≠ M.miss q + 2 at ne12
        rcases eq_or_ne (M.miss q + 1) c with h1 | h1
        · have h2 : M.miss q + 2 ≠ c := fun h => ne12 (h1.trans h.symm)
          simp only [cu, ti, Sum.elim_inr, h1, h2, if_true, if_false, (hcurve hq.1 ne2 h2).1,
            Option.elim_none, Option.elim_some]
          exact ((hsign hq).1 h1).trans (hframe hq).1.symm
        · have h2 : M.miss q + 2 = c := eq_of_ne_ne ne1 ne2 ne12.symm hq.1 (Ne.symm h1)
          simp only [cu, ti, Sum.elim_inr, h1, h2, if_true, if_false, (hcurve hq.1 ne1 h1).1,
            Option.elim_none, Option.elim_some]
          exact (((hsign hq).2 h1).trans (not_congr (hframe hq).1).symm).trans
            (isPositivePair_swap o _ (hlC.transverse none (some (oth q)) (Ne.symm (hK hq).1) _ _
              ((hTMC q hq).trans (hUq hq).symm))).symm
  -- the slide
  let mate : X → Y := fun q => if h : M.On q (some j) then .inr ⟨q, h⟩ else .inl q
  have hmt : ∀ {q} (h : M.On q (some j)), mate q = .inr ⟨q, h⟩ := fun h => dif_pos h
  refine ⟨X, Y, inferInstance, inferInstance, M, N, pt, pt', σ, Sum.inl, mate, hM, hNM, ?_⟩
  refine ⟨by simp, rfl, ?_, fun _ => rfl, fun q hq => by rw [hmt hq]; rfl, fun _ => rfl,
    fun q hq => by rw [hmt hq]; rfl, fun _ _ _ => rfl,
    fun q hq => by rw [hmt hq]; exact if_pos rfl,
    fun q d hq hd hdc => by rw [hmt hq]; exact if_neg hdc, ?_, ?_, ?_, ?_, ?_⟩
  · convert Function.bijective_id (α := Y) using 1
    funext y
    rcases y with x | ⟨q, hq⟩
    exacts [rfl, hmt hq]
  · intro i x y hx hy hlt
    rcases i with _ | i
    · rw [hposN hx, hposN hy]
      have h₂ := (hf.order _ _ (hoth y hy.1).1 (hoth x hx.1).1 _ (hTS y hy) _ (hTS x hx) (hCS hy)
        (hCS hx)).2.1 (hTSh y hy) (hTSh x hx)
      have h₄ := (hf.order _ _ (hoth x hx.1).1 (hoth y hy.1).1 _ (hTS x hx) _ (hTS y hy) (hCS hx)
        (hCS hy)).2.2.2 (hTSh x hx) (hTSh y hy)
      rw [hTSψ x hx, hTSψ y hy] at h₂ h₄
      exact lt_of_cyclic_order rfl (hI x none hx) (hI y none hy)
        (fun h => by rw [← hTSψ x hx, ← hTSψ y hy, h]) h₂ h₄ hlt
    · rwa [hpos hx, hpos hy]
  · intro p q hp hq hlt
    rw [hmt hp, hmt hq, show N.pos (.inr ⟨p, hp⟩) none = TM p from if_pos rfl,
      show N.pos (.inr ⟨q, hq⟩) none = TM q from if_pos rfl]
    have hV : Vq p < Vq q := hu.mono _ _ _ _ _ _ (hK hp) (hK hq) hlt
    by_contra hle
    rcases (not_lt.1 hle).eq_or_lt with h | h
    · have := hTMφ q hq
      rw [h, hTMφ p hp] at this
      linarith
    · have := (hf.order _ _ (hK hq).1 (hK hp).1 _ (hTM q hq) _ (hTM p hp) (hCM hq)
        (hCM hp)).1 (hTMh q hq) (hTMh p hp) h
      rw [hTMφ p hp, hTMφ q hq] at this
      linarith
  · intro x p q hx hp hq
    rw [hmt hp, hmt hq, hposN hx, show N.pos (.inr ⟨p, hp⟩) none = TM p from if_pos rfl,
      show N.pos (.inr ⟨q, hq⟩) none = TM q from if_pos rfl]
    rintro ⟨h₁, h₂⟩
    have hθ := ((hf.order _ _ (hoth x hx.1).1 (hK hq).1 _ (hTS x hx) _ (hTM q hq) (hCS hx)
      (hCM hq)).2.2.1 (hTSh x hx) (hTMh q hq)).1 h₂
    have := ((hf.order _ _ (hoth x hx.1).1 (hK hp).1 _ (hTS x hx) _ (hTM p hp) (hCS hx)
      (hCM hp)).2.2.1 (hTSh x hx) (hTMh p hp)).2 hθ
    linarith
  · intro q d hq hd hdc z hz
    rw [(hcurve hq.1 hd hdc).1] at hz ⊢
    obtain ⟨hi, hqi⟩ := hoth q hq.1
    have hq' : N.pos (mate q) (some (oth q)) = Uq q := by
      rw [hmt hq]; exact if_neg hi
    rw [hq', hpos hqi]
    change ¬(tB q < _ ∧ _) ∧ ¬(_ ∧ _ < tB q)
    suffices key : N.pos z (some (oth q)) ∈ uIcc (tB q) (Uq q) →
        N.pos z (some (oth q)) = tB q ∨ N.pos z (some (oth q)) = Uq q by
      constructor <;> rintro ⟨a₁, a₂⟩
      · rcases key (mem_uIcc.2 (.inl ⟨a₁.le, a₂.le⟩)) with h | h <;> linarith
      · rcases key (mem_uIcc.2 (.inr ⟨a₁.le, a₂.le⟩)) with h | h <;> linarith
    intro hin
    rcases z with x | ⟨p, hp⟩
    · rw [hpos hz] at hin ⊢
      have hx : γ (oth q) (M.pos x (some (oth q))) = pt x := hM.apply_pos x (some (oth q)) hz
      by_cases hxS : M.On x none
      · exact absurd (hx ▸ hu.mem_band _ _ _ (hK hq) _ hin)
          (hf.not_mem_band _ hi _ ⟨hM.on_iff.1 hxS, ⟨_, hx⟩⟩)
      · exact .inl (hu.alone _ _ _ (hK hq) _ (hwin hi hz) hin (hx.symm ▸ hcross x hxS))
    · have hpi : M.On p (some (oth q)) := ⟨hz.1, by
        have := hz.2; simpa [N, cu, hi] using this⟩
      have hoe := hothU hp.1 hi hpi
      rw [show N.pos (.inr ⟨p, hp⟩) (some (oth q)) = U (oth q) (tB p) from
        (if_neg hi).trans (by show U _ _ = _; rw [← hoe])] at hin ⊢
      have hkp := hK hp
      rw [← hoe] at hkp
      exact .inr (congrArg (U (oth q)) (hu.apart _ _ _ _ _ (hK hq) hkp hin))
  · intro q d hq hd hdc
    obtain ⟨hcd, hcol⟩ := hcurve hq.1 hd hdc
    rw [hmt hq, show N.time (.inl q) d = tB q by
        show (if d = c ∧ _ then _ else _) = _
        rw [if_neg fun h => hdc h.1]
        simp only [tB, Marking.pos, Option.elim_some, hcol],
      show N.time (.inr ⟨q, hq⟩) d = Uq q from if_neg hdc, hu.lt_iff _ _ _ (hK hq)]
    show _ ↔ ((σ = decide (M.sign q = 1)) ↔ c = M.miss q + 1)
    have hf₂ := (hframe hq).2
    rcases eq_or_ne (M.miss q + 1) c with h1 | h1
    · exact (iff_eq_decide.1 (((hsign hq).1 h1).trans hf₂)).trans (iff_true_right h1.symm).symm
    · exact (iff_eq_decide.2 (((hsign hq).2 h1).trans (not_congr hf₂))).trans
        (iff_false_right (Ne.symm h1)).symm

end IsBandFollower

end HandleCalculus

end
