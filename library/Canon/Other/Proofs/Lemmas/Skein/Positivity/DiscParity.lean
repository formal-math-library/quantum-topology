import Canon.Other.Proofs.Lemmas.Skein.Positivity.DeformationValues
import Canon.Other.Proofs.Lemmas.Skein.Positivity.DiscPieces
import Mathlib.Algebra.Order.Floor.Ring

/-!
# The crossings without a null chain under a change in a disc

A segment of one curve of a diagram is changed inside a disc of a window, to whose rim both
diagrams are transverse. Crossings of the changed piece with itself have null chains. Whether one
of the others has a null chain depends only on the two pieces through it, and two pieces with given
ends meet equally often modulo two. So the parity of the number of crossings without a null chain
does not change.

## Main statements

* `Canon.MarkedSurface.CurveDiagram.neg_one_pow_crossings_add_null_eq`.
-/

noncomputable section

open Set Metric Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface.CurveDiagram

variable {S : MarkedSurface} {D : CurveDiagram S} {φ : EuclideanSpace ℝ (Fin 2) → S.carrier}
  {r : ℝ}

/-- Of three interior places with one point, the first two being different, the third is one of
them. -/
lemma place_eq_or_eq {i j k : Fin D.numCurves} {s t u : ℝ} (hs : s ∈ innerDomain (D.isArc i))
    (ht : t ∈ innerDomain (D.isArc j)) (hu : u ∈ innerDomain (D.isArc k))
    (hst : D.curve i s = D.curve j t) (hsu : D.curve i s = D.curve k u)
    (hne : ¬(i = j ∧ ∃ m : ℤ, t = s + m)) :
    (k = i ∧ ∃ m : ℤ, u = s + m) ∨ (k = j ∧ ∃ m : ℤ, u = t + m) := by
  rcases D.isTransverse.2.2.2.2.2.2.1 i j k s hs t ht u hu hst (hst.symm.trans hsu) with
    h | ⟨e, h⟩ | ⟨e, h⟩
  · exact absurd h hne
  · exact .inr ⟨e.symm, h⟩
  · exact .inl ⟨e.symm, h⟩

/-- A shift of a point of the open unit interval that stays there is zero. -/
private lemma int_eq_zero {x : ℝ} {m : ℤ} (h₁ : 0 < x) (h₂ : x < 1) (h₃ : 0 < x + m)
    (h₄ : x + m < 1) : m = 0 := by
  have h5 : (m : ℝ) < 1 := by linarith
  have h6 : (-1 : ℝ) < m := by linarith
  have h5' : m < 1 := by exact_mod_cast h5
  have h6' : -1 < m := by exact_mod_cast h6
  omega

/-- The open unit interval holds no integer. -/
private lemma not_int_of_mem {x : ℝ} {m : ℤ} (h₁ : 0 < x) (h₂ : x < 1) : x ≠ m := fun e => by
  rw [e] at h₁ h₂
  have h1' : 0 < m := by exact_mod_cast h₁
  have h2' : m < 1 := by exact_mod_cast h₂
  omega

/-- Two inner parameters of one arc differ by no period. -/
private lemma eq_zero_of_inner {isArc : Bool} {x y : ℝ} {m : ℤ} (hx : x ∈ innerDomain isArc)
    (hy : y ∈ innerDomain isArc) (e : y = x + m) (hA : isArc = true) : m = 0 := by
  subst hA
  have h1 : (m : ℝ) < 1 := by linarith [hx.1, hy.2]
  have h2 : (-1 : ℝ) < m := by linarith [hx.2, hy.1]
  have h1' : m < 1 := by exact_mod_cast h1
  have h2' : -1 < m := by exact_mod_cast h2
  omega

/-- Translating by periods keeps a segment null. -/
lemma isNullSegment_add_int {j : Fin D.numCurves} {k : ℤ} (hk : D.isArc j = true → k = 0)
    {a b : ℝ} (h : IsNullSegment S.freePoints (D.curve j) a b) :
    IsNullSegment S.freePoints (D.curve j) (a + k) (b + k) := by
  obtain ⟨x₀, hr, he, hv⟩ := h
  have e : D.curve j = D.curve j ∘ fun t => t - k := funext fun t => by
    rw [comp_apply, ← D.isTransverse.apply_add_int hk (t - k), sub_add_cancel]
  have hmaps : MapsTo (fun t : ℝ => t - k) (uIcc (a + k) (b + k)) (uIcc a b) := fun t ht => by
    rcases le_total a b with h' | h'
    · rw [uIcc_of_le (by linarith)] at ht
      rw [uIcc_of_le h']
      constructor <;> linarith [ht.1, ht.2]
    · rw [uIcc_of_ge (by linarith)] at ht
      rw [uIcc_of_ge h']
      constructor <;> linarith [ht.1, ht.2]
  rw [e]
  refine ⟨x₀, ⟨hr.1.comp (by fun_prop) hmaps, fun t ht => hr.2 _ (hmaps ht)⟩, by simpa using he, ?_⟩
  rw [segmentValue_comp min_le_max hr (by fun_prop) hmaps]
  simpa using hv

/-- A self crossing has a null chain when one of its chains, for an arc the middle, is null. -/
theorem mem_nullCrossings_iff {j : Fin D.numCurves} {s t : ℝ}
    (hs : s ∈ innerDomain (D.isArc j)) (ht : t ∈ innerDomain (D.isArc j))
    (h : IsLoopCrossing (D.curve j) s t) :
    D.curve j s ∈ D.nullCrossings ↔ IsNullSegment S.freePoints (D.curve j) s t ∨
      (D.isArc j = false ∧ IsNullSegment S.freePoints (D.curve j) t (s + 1)) := by
  have hne : ¬(j = j ∧ ∃ m : ℤ, t = s + m) := fun ⟨_, m, hm⟩ =>
    not_int_of_mem (sub_pos.2 h.1) (by linarith [h.2.1]) (m := m) (by linarith)
  constructor
  · rintro ⟨k, s', hs', t', ht', h', e, hnull⟩
    rcases place_eq_or_eq hs ht hs' h.2.2 e.symm hne with ⟨rfl, m, hm⟩ | ⟨rfl, m, hm⟩ <;>
      rcases place_eq_or_eq hs ht ht' h.2.2 (e.symm.trans h'.2.2) hne with
        ⟨-, m', hm'⟩ | ⟨-, m', hm'⟩
    · exact absurd (show t' - s' = ((m' - m : ℤ) : ℝ) by push_cast; linarith)
        (not_int_of_mem (sub_pos.2 h'.1) (by linarith [h'.2.1]))
    · obtain rfl : m' = m := sub_eq_zero.1 (int_eq_zero (x := t - s) (by linarith [h.1])
        (by linarith [h.2.1]) (by push_cast; linarith [h'.1]) (by push_cast; linarith [h'.2.1]))
      have := isNullSegment_add_int (k := -m') (fun hA => by
        simp [eq_zero_of_inner hs hs' hm hA]) hnull
      rw [hm, hm'] at this
      exact .inl (by simpa using this)
    · have h1 : m' - m - 1 = 0 := int_eq_zero (x := s - t + 1) (by linarith [h.2.1])
        (by linarith [h.1]) (by push_cast; linarith [h'.1]) (by push_cast; linarith [h'.2.1])
      have hA : D.isArc k = false := by
        by_contra hA
        rw [Bool.not_eq_false] at hA
        have := eq_zero_of_inner ht hs' hm hA
        have := eq_zero_of_inner hs ht' hm' hA
        omega
      have := isNullSegment_add_int (k := -m) (fun hA' => by simp [hA] at hA') hnull
      obtain rfl : m' = m + 1 := by omega
      rw [hm, hm'] at this
      refine .inr ⟨hA, ?_⟩
      convert this using 1 <;> push_cast <;> ring
    · exact absurd (show t' - s' = ((m' - m : ℤ) : ℝ) by push_cast; linarith)
        (not_int_of_mem (sub_pos.2 h'.1) (by linarith [h'.2.1]))
  · rintro (hn | ⟨hA, hn⟩)
    · exact ⟨j, s, hs, t, ht, h, rfl, hn⟩
    · exact ⟨j, t, ht, s + 1, by rw [hA]; trivial, h.swap (D.isTransverse.periodic hA),
        h.2.2.symm, hn⟩

/-- A crossing of two different curves has no null chain. -/
lemma notMem_nullCrossings {i j : Fin D.numCurves} {s t : ℝ} (hs : s ∈ innerDomain (D.isArc i))
    (ht : t ∈ innerDomain (D.isArc j)) (he : D.curve i s = D.curve j t) (hij : i ≠ j) :
    D.curve i s ∉ D.nullCrossings := by
  rintro ⟨k, s', hs', t', ht', h', e, -⟩
  rcases place_eq_or_eq hs ht hs' he e.symm (fun h => hij h.1) with ⟨rfl, m, hm⟩ | ⟨rfl, m, hm⟩ <;>
    rcases place_eq_or_eq hs ht ht' he (e.symm.trans h'.2.2) (fun h => hij h.1) with
      ⟨e', m', hm'⟩ | ⟨e', m', hm'⟩
  all_goals first
    | exact hij e'
    | exact hij e'.symm
    | exact not_int_of_mem (sub_pos.2 h'.1) (by linarith [h'.2.1]) (m := m' - m)
        (by push_cast; linarith)

/-- The ends of an interval no longer than a period are outside all its translates. -/
lemma offPiece_ends {isArc : Bool} {A B : ℝ} (hAB : B ≤ A + 1) :
    OffPiece isArc A B A ∧ OffPiece isArc A B B := by
  refine ⟨fun k _ hm => ?_, fun k _ hm => ?_⟩
  · have h1 : (0 : ℝ) < k := by linarith [hm.1]
    have h2 : (k : ℝ) < 1 := by linarith [hm.2]
    exact not_int_of_mem h1 h2 (m := k) rfl
  · have h1 : (0 : ℝ) < -k := by linarith [hm.2]
    have h2 : -(k : ℝ) < 1 := by linarith [hm.1]
    exact not_int_of_mem h1 h2 (m := -k) (by push_cast; ring)

/-- The value of a segment between two pieces decides whether the chain through them is null. -/
lemma isNullSegment_iff_between {f : ℝ → S.carrier} {x₀ : S.freePoints}
    {P : S.carrier → FundamentalGroup S.freePoints x₀}
    (hP : ∀ (f : ℝ → S.carrier) (a b : ℝ), RunsIn x₀ f (uIcc a b) →
      MapsTo f (uIcc a b) (range φ) → segmentValue x₀ f a b = P (f a) * (P (f b))⁻¹)
    {A₁ B₁ A₂ B₂ s t : ℝ} (hrun : RunsIn x₀ f (Icc A₁ B₂))
    (h₁ : MapsTo f (Icc A₁ B₁) (range φ)) (h₂ : MapsTo f (Icc A₂ B₂) (range φ))
    (hs : s ∈ Icc A₁ B₁) (ht : t ∈ Icc A₂ B₂) (hBA : B₁ ≤ A₂) (he : f s = f t) :
    IsNullSegment S.freePoints f s t ↔ segmentValue x₀ f B₁ A₂ = P (f B₁) * (P (f A₂))⁻¹ := by
  have hB₁ : B₁ ∈ Icc A₁ B₂ := ⟨hs.1.trans hs.2, by linarith [ht.1, ht.2]⟩
  have hA₂ : A₂ ∈ Icc A₁ B₂ := ⟨by linarith [hs.1, hs.2], ht.1.trans ht.2⟩
  have hs' : s ∈ Icc A₁ B₂ := ⟨hs.1, hs.2.trans hB₁.2⟩
  have ht' : t ∈ Icc A₁ B₂ := ⟨hA₂.1.trans ht.1, ht.2⟩
  rw [isNullSegment_iff (hrun.mono (uIcc_subset_Icc hs' ht')) he,
    ← segmentValue_mul hs' hB₁ ht' hrun, ← segmentValue_mul hB₁ hA₂ ht' hrun,
    hP f s B₁ (hrun.mono (uIcc_subset_Icc hs' hB₁))
      (h₁.mono_left (uIcc_subset_Icc hs ⟨hs.1.trans hs.2, le_rfl⟩)),
    hP f A₂ t (hrun.mono (uIcc_subset_Icc hA₂ ht'))
      (h₂.mono_left (uIcc_subset_Icc ⟨le_rfl, ht.1.trans ht.2⟩ ht)), ← he]
  set M := segmentValue x₀ f B₁ A₂
  set p := P (f s)
  set q := P (f B₁)
  set q' := P (f A₂)
  constructor <;> intro h
  · calc M = q * p⁻¹ * (p * q⁻¹ * (M * (q' * p⁻¹))) * p * q'⁻¹ := by group
      _ = q * q'⁻¹ := by rw [h]; group
  · rw [h]; group

/-- Outside the changed piece segments of the two curves have the same value. -/
lemma segmentValue_eq_offPiece {D' : CurveDiagram S} {i : Fin D.numCurves}
    {i' : Fin D'.numCurves} (hA : D'.isArc i' = D.isArc i) {A B : ℝ}
    (hAB : A < B)
    (heq : ∀ t, OffPiece (D.isArc i) A B t → D'.curve i' t = D.curve i t)
    (h₁ : MapsTo (D.curve i) (Icc A B) (range φ)) (h₂ : MapsTo (D'.curve i') (Icc A B) (range φ))
    {x₀ : S.freePoints} {P : S.carrier → FundamentalGroup S.freePoints x₀}
    (hP : ∀ (f : ℝ → S.carrier) (a b : ℝ), RunsIn x₀ f (uIcc a b) →
      MapsTo f (uIcc a b) (range φ) → segmentValue x₀ f a b = P (f a) * (P (f b))⁻¹)
    {s t : ℝ} (hst : s ≤ t) (hts : t ≤ s + 1)
    (hs : OffPiece (D.isArc i) A B s) (ht : OffPiece (D.isArc i) A B t)
    (hr : RunsIn x₀ (D.curve i) (Icc s t)) (hr' : RunsIn x₀ (D'.curve i') (Icc s t)) :
    segmentValue x₀ (D'.curve i') s t = segmentValue x₀ (D.curve i) s t := by
  by_cases hk : ∃ u ∈ Icc s t, ¬OffPiece (D.isArc i) A B u
  swap
  · push Not at hk
    refine segmentValue_congr (by rwa [uIcc_of_le hst]) fun u hu => ?_
    rw [uIcc_of_le hst] at hu
    exact (heq u (hk u hu)).symm
  obtain ⟨u, hu, hu'⟩ := hk
  obtain ⟨k, hk, hm⟩ : ∃ k, IsShift (D.isArc i) k ∧ u + (k : ℤ) ∈ Ioo A B := by
    simpa [OffPiece] using hu'
  -- the translate of the piece inside the segment
  have hsA : s ≤ A - k := by
    by_contra! h
    exact hs k hk ⟨by linarith, by linarith [hu.1, hm.2]⟩
  have hBt : B - k ≤ t := by
    by_contra! h
    exact ht k hk ⟨by linarith [hu.2, hm.1], by linarith⟩
  have hA' : A - k ∈ Icc s t := ⟨hsA, by linarith⟩
  have hB' : B - k ∈ Icc s t := ⟨by linarith, hBt⟩
  have hoff : ∀ {x y : ℝ}, s ≤ x → x ≤ y → y ≤ t → (y ≤ A - k ∨ B - k ≤ x) →
      ∀ z ∈ Icc x y, OffPiece (D.isArc i) A B z := by
    intro x y hx _ hy hside z hz l hl hlm
    rcases eq_or_ne l k with rfl | hne
    · rcases hside with h | h <;> linarith [hlm.1, hlm.2, hz.1, hz.2]
    · have hsl : s ≤ A - l := by
        by_contra! h
        exact hs l hl ⟨by linarith, by linarith [hz.1, hlm.2]⟩
      have hlt : B - l ≤ t := by
        by_contra! h
        exact ht l hl ⟨by linarith [hz.2, hlm.1], by linarith⟩
      rcases hne.lt_or_gt with h | h <;>
      · have : (1 : ℝ) ≤ |((l : ℝ) - k)| := by
          rw [← Int.cast_sub, ← Int.cast_abs]
          exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hne)
        rcases le_abs.1 this with h' | h' <;> linarith
  have hmid : ∀ z ∈ Icc (A - k) (B - k), z + k ∈ Icc A B := fun z hz => by
    constructor <;> linarith [hz.1, hz.2]
  have e : ∀ z, D.curve i (z + k) = D.curve i z :=
    D.isTransverse.apply_add_int hk
  have e' : ∀ z, D'.curve i' (z + k) = D'.curve i' z :=
    D'.isTransverse.apply_add_int fun h => hk (hA ▸ h)
  have eA : D'.curve i' (A - k) = D.curve i (A - k) :=
    heq _ (hoff le_rfl hsA hA'.2 (.inl le_rfl) _ (right_mem_Icc.2 hsA))
  have eB : D'.curve i' (B - k) = D.curve i (B - k) :=
    heq _ (hoff hB'.1 hBt le_rfl (.inr le_rfl) _ (left_mem_Icc.2 hBt))
  have hs' : s ∈ Icc s t := left_mem_Icc.2 hst
  have ht' : t ∈ Icc s t := right_mem_Icc.2 hst
  rw [← segmentValue_mul hs' hA' ht' hr, ← segmentValue_mul hA' hB' ht' hr,
    ← segmentValue_mul hs' hA' ht' hr', ← segmentValue_mul hA' hB' ht' hr']
  have hside : ∀ {x y : ℝ}, x ∈ Icc s t → y ∈ Icc s t → x ≤ y → (y ≤ A - k ∨ B - k ≤ x) →
      segmentValue x₀ (D'.curve i') x y = segmentValue x₀ (D.curve i) x y := by
    intro x y hx hy hxy h
    refine segmentValue_congr (hr.mono (uIcc_subset_Icc hx hy)) fun z hz => ?_
    rw [uIcc_of_le hxy] at hz
    exact (heq z (hoff hx.1 hxy hy.2 h z hz)).symm
  have hAB' : A - k ≤ B - k := by linarith
  congr 1
  · exact hside hs' hA' hsA (.inl le_rfl)
  congr 1
  · rw [hP _ _ _ (hr'.mono (uIcc_subset_Icc hA' hB')) fun z hz => ?_,
      hP _ _ _ (hr.mono (uIcc_subset_Icc hA' hB')) fun z hz => ?_, eA, eB]
    · rw [uIcc_of_le hAB'] at hz; rw [← e z]; exact h₁ (hmid z hz)
    · rw [uIcc_of_le hAB'] at hz; rw [← e' z]; exact h₂ (hmid z hz)
  · exact hside hB' ht' hBt (.inr le_rfl)

/-- Two sets covered alike, whose parts in each member of the cover have one parity, have one
parity. -/
private lemma ncard_mod_two_eq_of_cover {α : Type*} {X Y : Set α} (hX : X.Finite) (hY : Y.Finite)
    (𝒯 : Set (Set α)) (hXc : ∀ x ∈ X, ∃! T, T ∈ 𝒯 ∧ x ∈ T)
    (hYc : ∀ y ∈ Y, ∃! T, T ∈ 𝒯 ∧ y ∈ T)
    (hpar : ∀ T ∈ 𝒯, (X ∩ T).ncard % 2 = (Y ∩ T).ncard % 2) : X.ncard % 2 = Y.ncard % 2 := by
  classical
  choose! g hg hgu using fun x (hx : x ∈ X ∪ Y) =>
    (show ∃ T, (T ∈ 𝒯 ∧ x ∈ T) ∧ ∀ U, (U ∈ 𝒯 ∧ x ∈ U) → U = T from hx.elim (hXc x) (hYc x))
  let G : Finset (Set α) := (hX.toFinset ∪ hY.toFinset).image g
  have hfib : ∀ {Z : Set α} (hZ : Z.Finite), Z ⊆ X ∪ Y → hZ.toFinset ⊆ hX.toFinset ∪ hY.toFinset →
      Z.ncard = ∑ T ∈ G, (Z ∩ T).ncard := fun {Z} hZ hsub hsub' => by
    rw [ncard_eq_toFinset_card Z hZ, Finset.card_eq_sum_card_fiberwise (f := g) (t := G)
      fun x hx => Finset.mem_image_of_mem g (hsub' hx)]
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [← ncard_coe_finset]
    congr 1
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hT
    have hyU : y ∈ X ∪ Y := by simpa using hy
    ext x
    simp only [Finset.coe_filter, Set.Finite.mem_toFinset, mem_ofPred_eq, mem_inter_iff]
    exact ⟨fun ⟨hx, e⟩ => ⟨hx, e ▸ (hg x (hsub hx)).2⟩,
      fun ⟨hx, hxT⟩ => ⟨hx, (hgu x (hsub hx) (g y) ⟨(hg y hyU).1, hxT⟩).symm⟩⟩
  rw [hfib hX subset_union_left Finset.subset_union_left,
    hfib hY subset_union_right Finset.subset_union_right, Finset.sum_nat_mod G,
    Finset.sum_nat_mod G 2 fun T => (Y ∩ T).ncard]
  refine congrArg (· % 2) (Finset.sum_congr rfl fun T hT => hpar T ?_)
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hT
  exact (hg y (by simpa using hy)).1

section Change

variable {i : Fin D.numCurves} {A B : ℝ} {g : Fin D.numCurves → ℝ → S.carrier}
  (hg : IsTransverseMulticurve S D.isArc g)
  (hothers : ∀ j, j ≠ i → g j = D.curve j)
  (heq : ∀ t, OffPiece (D.isArc i) A B t → g i t = D.curve i t)
  (hP : D.IsDiscPiece φ r i A B)
  (hP' : IsDiscPiece ⟨D.numCurves, D.isArc, g, hg⟩ φ r i A B)

/-- The parameter `t` of the curve `j` is outside the translates of the changed piece. -/
private def Off (D : CurveDiagram S) (i : Fin D.numCurves) (A B : ℝ) (j : Fin D.numCurves)
    (t : ℝ) : Prop :=
  j = i → OffPiece (D.isArc i) A B t

include hothers heq in
private lemma apply_eq_of_off {j : Fin D.numCurves} {t : ℝ} (h : Off D i A B j t) :
    g j t = D.curve j t := by
  by_cases hj : j = i
  · subst hj; exact heq t (h rfl)
  · rw [hothers j hj]

include hP in
private lemma off_of_notMem_image {j : Fin D.numCurves} {t : ℝ}
    (h : D.curve j t ∉ D.curve i '' Icc A B) : Off D i A B j t := fun e k hk hm => by
  subst e
  refine h ⟨t + k, Ioo_subset_Icc_self hm, D.isTransverse.apply_add_int hk t⟩

include hothers heq hP hP' in
/-- A crossing away from the changed piece stays one, and keeps a null chain. -/
private lemma away_subset (hφ : IsPlanarWindow S φ) {x : S.carrier}
    (hx : x ∈ D.crossingPoints) (hxP : x ∉ D.curve i '' Icc A B) :
    x ∈ crossingPoints ⟨D.numCurves, D.isArc, g, hg⟩ ∧ x ∉ g i '' Icc A B ∧
      (x ∈ D.nullCrossings → x ∈ nullCrossings ⟨D.numCurves, D.isArc, g, hg⟩) := by
  set E : CurveDiagram S := ⟨D.numCurves, D.isArc, g, hg⟩
  obtain ⟨j, k, s, hs, t, ht, es, et, hne⟩ := hx
  have os := off_of_notMem_image hP (es ▸ hxP)
  have ot := off_of_notMem_image hP (et ▸ hxP)
  have es' : g j s = x := (apply_eq_of_off hothers heq os).trans es
  have et' : g k t = x := (apply_eq_of_off hothers heq ot).trans et
  have hxE : x ∈ E.crossingPoints := ⟨j, k, s, hs, t, ht, es', et', hne⟩
  refine ⟨hxE, ?_, ?_⟩
  · rintro ⟨σ, hσ, eσ⟩
    have hσ' := hP'.mem_Ioo_of_mem_crossingPoints hσ
      (by rw [show E.curve i σ = x from eσ]; exact hxE)
    rcases place_eq_or_eq (D := E) hs ht (hP.subset_innerDomain hσ) (es'.trans et'.symm)
      (es'.trans eσ.symm) hne with ⟨rfl, m, hm⟩ | ⟨rfl, m, hm⟩
    · exact os rfl m (eq_zero_of_inner hs (hP.subset_innerDomain hσ) hm) (hm ▸ hσ')
    · exact ot rfl m (eq_zero_of_inner ht (hP.subset_innerDomain hσ) hm) (hm ▸ hσ')
  rintro ⟨l, u, hu, v, hv, ⟨huv, hvu, ev⟩, eu, hnull⟩
  have ou := off_of_notMem_image hP (eu ▸ hxP)
  have ov := off_of_notMem_image hP ((ev.symm.trans eu) ▸ hxP)
  have eu' : g l u = x := (apply_eq_of_off hothers heq ou).trans eu
  have ev' : g l v = x := (apply_eq_of_off hothers heq ov).trans (ev.symm.trans eu)
  refine ⟨l, u, hu, v, hv, ⟨huv, hvu, eu'.trans ev'.symm⟩, eu', ?_⟩
  by_cases hl : l = i
  swap
  · show IsNullSegment _ (g l) u v
    rw [hothers l hl]; exact hnull
  subst hl
  have hin : Icc u v ⊆ innerDomain (D.isArc l) :=
    (isPreconnected_innerDomain _).ordConnected.out hu hv
  obtain ⟨x₀, hr₀, he₀, hv₀⟩ := hnull
  rw [uIcc_of_le huv.le] at hr₀
  obtain ⟨hxu, hj⟩ := hr₀.2 u (left_mem_Icc.2 huv.le)
  have hr₁ : RunsIn x₀ (g l) (Icc u v) := E.runsIn_curve (i := l) isPreconnected_Icc hin
    (left_mem_Icc.2 huv.le) (by
      show Joined x₀ ⟨g l u, _⟩
      simpa only [eu', eu] using hj)
  obtain ⟨P, hPot⟩ := hφ.exists_potential x₀
  refine ⟨x₀, by rw [uIcc_of_le huv.le]; exact hr₁, eu'.trans ev'.symm, ?_⟩
  rw [← hv₀]
  exact segmentValue_eq_offPiece (D := D) (i := l) (D' := E) (i' := l) rfl hP.lt heq
    hP.mapsTo_range hP'.mapsTo_range hPot huv.le hvu.le (ou rfl) (ov rfl) hr₀ hr₁

/-- A piece of both diagrams outside the changed one. -/
private structure IsOtherPiece (D : CurveDiagram S) (g : Fin D.numCurves → ℝ → S.carrier)
    (hg : IsTransverseMulticurve S D.isArc g) (φ : EuclideanSpace ℝ (Fin 2) → S.carrier) (r : ℝ)
    (i : Fin D.numCurves) (A B : ℝ) (j : Fin D.numCurves) (A' B' : ℝ) : Prop where
  piece : D.IsDiscPiece φ r j A' B'
  piece' : IsDiscPiece ⟨D.numCurves, D.isArc, g, hg⟩ φ r j A' B'
  apart : D.Apart i A B j A' B'
  eqOn : EqOn (g j) (D.curve j) (Icc A' B')

include hothers heq in
/-- Where a piece is apart from the changed one both diagrams agree on it. -/
private lemma off_of_apart {j : Fin D.numCurves} {A' B' : ℝ} (hlt : A' < B')
    (hap : D.Apart i A B j A' B') {t : ℝ} (ht : t ∈ Icc A' B') :
    Off D i A B j t ∧ g j t = D.curve j t := by
  have h : Off D i A B j t := fun e k _ hm => by
    obtain ⟨δ, hδ, hδ'⟩ := exists_between (lt_min (lt_min (sub_pos.2 hm.1) (sub_pos.2 hm.2))
      (half_pos (sub_pos.2 hlt)))
    have h1 := hδ'.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have h2 := hδ'.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have h3 := hδ'.trans_le (min_le_right _ _)
    rcases lt_or_ge t (B' - δ) with h4 | h4
    · exact hap (t + δ + k) ⟨by linarith, by linarith⟩ (t + δ) ⟨by linarith [ht.1], by linarith⟩
        ⟨e.symm, -k, by push_cast; ring⟩
    · exact hap (t - δ + k) ⟨by linarith, by linarith⟩ (t - δ) ⟨by linarith, by linarith [ht.2]⟩
        ⟨e.symm, -k, by push_cast; ring⟩
  exact ⟨h, apply_eq_of_off hothers heq h⟩

include hothers heq hP hP' in
/-- A parameter inside, off the changed piece, is on a piece of both diagrams. -/
private lemma exists_isOtherPiece (hφ : IsPlanarWindow S φ) (hD : D.IsRimTransverse φ r)
    (hE : IsRimTransverse ⟨D.numCurves, D.isArc, g, hg⟩ φ r) {j : Fin D.numCurves} {t : ℝ}
    (ht : t ∈ innerDomain (D.isArc j)) (hin : D.curve j t ∈ φ '' ball 0 r)
    (hnot : D.curve j t ∈ D.crossingPoints) (hoff : Off D i A B j t) :
    ∃ A' B', IsOtherPiece D g hg φ r i A B j A' B' ∧ t ∈ Icc A' B' := by
  set E : CurveDiagram S := ⟨D.numCurves, D.isArc, g, hg⟩
  have hdisj := disjoint_image_ball_sphere (r := r) hφ
  -- a whole loop inside through the changed piece has no parameters off it
  have hwhole : j = i → D.isArc i = false → B = A + 1 → False := fun e hA hB => by
    subst e
    have hk : t + ((-⌊t - A⌋ : ℤ) : ℝ) ∈ Icc A B := by
      rw [hB]; push_cast
      constructor <;> linarith [Int.floor_le (t - A), Int.lt_floor_add_one (t - A)]
    refine hoff rfl _ (isShift_of_eq_false hA _) (hP.mem_Ioo_of_mem_crossingPoints hk ?_)
    rwa [D.isTransverse.apply_add_int (fun h => by simp [hA] at h)]
  rcases exists_isDiscInterval hφ ht hin with ⟨hA, hall⟩ | ⟨A', B', hI, hm⟩
  · -- a loop inside
    have hji : j ≠ i := fun e => by
      subst e
      rcases hP.ends with ⟨h, -⟩ | ⟨-, h, -⟩
      · exact hdisj.le_bot ⟨hall A, h⟩
      · exact hwhole rfl hA h
    obtain ⟨A', hAI, hAX⟩ := exists_mem_Ioo_notMem j (t := t - 1 / 2) (by simp [hA, innerDomain])
      ((finite_crossingPoints D).union (finite_crossingPoints E))
      (show t - 1 < t - 1 / 2 by linarith) (sub_lt_self t one_half_pos)
    rw [mem_union, not_or] at hAX
    have hper := D.isTransverse.periodic hA
    have hgj := hothers j hji
    refine ⟨A', A' + 1, ⟨⟨lt_add_one A', le_rfl, by simp [hA, innerDomain], fun s _ => hall s,
        hAX.1, by rw [hper A']; exact hAX.1, .inr ⟨hA, rfl, hall A'⟩⟩,
      ⟨lt_add_one A', le_rfl, by simp [hA, innerDomain], fun s _ => ?_, ?_, ?_,
        .inr ⟨hA, rfl, ?_⟩⟩, fun s _ u _ h => hji h.1.symm, fun u _ => by rw [hgj]⟩,
      hAI.2.le, by linarith [hAI.1]⟩
    · show g j s ∈ _; rw [hgj]; exact hall s
    · show g j A' ∉ _; rw [hgj]; exact hAX.2
    · show g j (A' + 1) ∉ _; rw [hgj, hper A']; exact hAX.2
    · show g j A' ∈ _; rw [hgj]; exact hall A'
  · have hap : D.Apart i A B j A' B' := by
      rintro s hs u hu ⟨rfl, k, rfl⟩
      have hk : D.isArc i = true → -k = 0 := fun hA => neg_eq_zero.2
        (eq_zero_of_inner (hP.subset_innerDomain (Ioo_subset_Icc_self hs))
          (hI.2.1 (Ioo_subset_Icc_self hu)) rfl hA)
      rcases hP.ends with hs' | ⟨hA, hB, -⟩
      swap
      · exact hwhole rfl hA hB
      have hQ := (hI.isDiscPiece hφ hD).add_int hk
      have e := D.isTransverse.apply_add_int hk
      obtain ⟨e1, e2⟩ := IsDiscInterval.eq_of_mem hφ
        (show D.IsDiscInterval φ r i A B from ⟨hP.lt, hP.subset_innerDomain, hP.mapsTo_ball, hs'⟩)
        (show D.IsDiscInterval φ r i (A' + (-k : ℤ)) (B' + (-k : ℤ)) from
          ⟨hQ.lt, hQ.subset_innerDomain, hQ.mapsTo_ball, by rw [e]; exact hI.2.2.2.1,
            by rw [e]; exact hI.2.2.2.2⟩) hs
        ⟨by push_cast; linarith [hu.1], by push_cast; linarith [hu.2]⟩
      push_cast at e1 e2
      exact hoff rfl (-k) hk ⟨by push_cast; linarith [hm.1], by push_cast; linarith [hm.2]⟩
    have he : EqOn (g j) (D.curve j) (Icc A' B') := fun u hu =>
      (off_of_apart hothers heq hI.1 hap hu).2
    have hI' : E.IsDiscInterval φ r j A' B' := ⟨hI.1, hI.2.1,
      fun u hu => by rw [show E.curve j u = _ from he (Ioo_subset_Icc_self hu)]; exact hI.2.2.1 hu,
      by rw [show E.curve j A' = _ from he (left_mem_Icc.2 hI.1.le)]; exact hI.2.2.2.1,
      by rw [show E.curve j B' = _ from he (right_mem_Icc.2 hI.1.le)]; exact hI.2.2.2.2⟩
    exact ⟨A', B', ⟨hI.isDiscPiece hφ hD, hI'.isDiscPiece hφ hE, hap, he⟩, Ioo_subset_Icc_self hm⟩

/-- The common points of the changed piece with others are crossings of two different places. -/
private lemma exists_two_places {x : S.carrier} (hP : D.IsDiscPiece φ r i A B)
    (hx : x ∈ D.crossingPoints) (hxP : x ∈ D.curve i '' Icc A B) :
    ∃ σ ∈ Ioo A B, D.curve i σ = x ∧ ∃ j, ∃ t ∈ innerDomain (D.isArc j),
      D.curve j t = x ∧ ¬(i = j ∧ ∃ m : ℤ, t = σ + m) := by
  obtain ⟨σ, hσ, e⟩ := hxP
  have hσ' := hP.mem_Ioo_of_mem_crossingPoints hσ (e ▸ hx)
  obtain ⟨j, k, s, hs, t, ht, es, et, hne⟩ := hx
  refine ⟨σ, hσ', e, ?_⟩
  by_cases h : i = j ∧ ∃ m : ℤ, s = σ + m
  · obtain ⟨rfl, m, rfl⟩ := h
    refine ⟨k, t, ht, et, fun ⟨ek, n, hn⟩ => hne ⟨ek, n - m, ?_⟩⟩
    rw [hn]; push_cast; ring
  · exact ⟨j, s, hs, es, h⟩

/-- A crossing of the changed piece with itself has a null chain. -/
private lemma mem_null_of_mem_piece (hφ : IsPlanarWindow S φ) (hP : D.IsDiscPiece φ r i A B)
    {s t : ℝ} (hs : s ∈ Icc A B) (ht : t ∈ Icc A B) (hst : s < t) (hts : t < s + 1)
    (he : D.curve i s = D.curve i t) : D.curve i s ∈ D.nullCrossings := by
  obtain ⟨x₀, hrun⟩ := D.exists_runsIn (i := i) isPreconnected_Icc
    (nonempty_Icc.2 hP.lt.le) hP.subset_innerDomain
  obtain ⟨P, hPot⟩ := hφ.exists_potential x₀
  refine ⟨i, s, hP.subset_innerDomain hs, t, hP.subset_innerDomain ht, ⟨hst, hts, he⟩, rfl, x₀,
    hrun.mono (uIcc_subset_Icc hs ht), he, ?_⟩
  rw [hPot _ _ _ (hrun.mono (uIcc_subset_Icc hs ht))
    (hP.mapsTo_range.mono_left (uIcc_subset_Icc hs ht)), he, mul_inv_cancel]

include hothers heq hP hP' in
/-- A crossing of the changed piece without null chain lies on one other piece of both diagrams. -/
private lemma existsUnique_otherPiece (hφ : IsPlanarWindow S φ) (hD : D.IsRimTransverse φ r)
    (hE : IsRimTransverse ⟨D.numCurves, D.isArc, g, hg⟩ φ r) {x : S.carrier}
    (hx' : x ∈ (D.crossingPoints ∩ D.curve i '' Icc A B) \ D.nullCrossings) :
    ∃! T, T ∈ {T | ∃ j A' B', IsOtherPiece D g hg φ r i A B j A' B' ∧
      T = D.curve j '' Icc A' B'} ∧ x ∈ T := by
  obtain ⟨⟨hx, hxP⟩, hnn⟩ := hx'
  obtain ⟨σ, hσ, eσ, j, t, ht, et, hne⟩ := exists_two_places hP hx hxP
  have hσI := Ioo_subset_Icc_self hσ
  have hoff : Off D i A B j t := fun e k hk hm => by
    subst e
    have ek : D.curve j (t + k) = x := (D.isTransverse.apply_add_int hk t).trans et
    rcases lt_trichotomy σ (t + k) with h | h | h
    · exact hnn (eσ ▸ mem_null_of_mem_piece hφ hP hσI (Ioo_subset_Icc_self hm) h
        (by linarith [hσ.1, hm.2, hP.le_add_one]) (eσ.trans ek.symm))
    · exact hne ⟨rfl, -k, by push_cast; linarith⟩
    · exact hnn (ek ▸ mem_null_of_mem_piece hφ hP (Ioo_subset_Icc_self hm) hσI h
        (by linarith [hm.1, hσ.2, hP.le_add_one]) (ek.trans eσ.symm))
  have hball : D.curve j t ∈ φ '' ball 0 r := et.trans eσ.symm ▸ hP.mapsTo_ball hσ
  obtain ⟨A', B', hQ, htI⟩ := exists_isOtherPiece hg hothers heq hP hP' hφ hD hE ht hball
    (et ▸ hx) hoff
  refine ⟨_, ⟨⟨j, A', B', hQ, rfl⟩, et ▸ mem_image_of_mem _ htI⟩, ?_⟩
  rintro _ ⟨⟨l, C, F, hR, rfl⟩, u, hu, eu⟩
  have hu' := hR.piece.mem_Ioo_of_mem_crossingPoints hu (eu ▸ hx)
  rcases place_eq_or_eq (hP.subset_innerDomain hσI) ht
    (hR.piece.subset_innerDomain hu) (eσ.trans et.symm) (eσ.trans eu.symm) hne with
    ⟨rfl, m, hm⟩ | ⟨rfl, m, hm⟩
  · exact absurd ⟨rfl, m, hm⟩ (hR.apart σ hσ u hu')
  · refine (hQ.piece.image_eq_of_mem hφ hR.piece hball htI (k := m)
      (eq_zero_of_inner ht (hR.piece.subset_innerDomain hu) hm)
      (hm ▸ hu)).symm

include hothers heq hP hP' in
/-- The crossings without null chain on the changed piece have one parity in both diagrams. -/
private lemma ncard_piece_mod_two (hφ : IsPlanarWindow S φ) (hr : 0 < r)
    (hD : D.IsRimTransverse φ r) (hE : IsRimTransverse ⟨D.numCurves, D.isArc, g, hg⟩ φ r) :
    ((D.crossingPoints ∩ D.curve i '' Icc A B) \ D.nullCrossings).ncard % 2 =
      ((crossingPoints ⟨D.numCurves, D.isArc, g, hg⟩ ∩ g i '' Icc A B) \
        nullCrossings ⟨D.numCurves, D.isArc, g, hg⟩).ncard % 2 := by
  set E : CurveDiagram S := ⟨D.numCurves, D.isArc, g, hg⟩
  have oA := offPiece_ends (isArc := D.isArc i) hP.le_add_one
  have hgA : g i A = D.curve i A := heq A oA.1
  have hgB : g i B = D.curve i B := heq B oA.2
  set 𝒯 : Set (Set S.carrier) :=
    {T | ∃ j A' B', IsOtherPiece D g hg φ r i A B j A' B' ∧ T = D.curve j '' Icc A' B'}
  refine ncard_mod_two_eq_of_cover
    ((finite_crossingPoints D).subset (sdiff_subset.trans inter_subset_left))
    ((finite_crossingPoints E).subset (sdiff_subset.trans inter_subset_left)) 𝒯 ?_ ?_ ?_
  -- each such crossing lies on one other piece
  · exact fun x hx => existsUnique_otherPiece hg hothers heq hP hP' hφ hD hE hx
  · intro x hx
    have hsymm : ∀ {j A' B'}, IsOtherPiece E D.curve D.isTransverse φ r i A B j A' B' →
        IsOtherPiece D g hg φ r i A B j A' B' := fun h =>
      ⟨h.piece', h.piece, h.apart, fun u hu => (h.eqOn hu).symm⟩
    convert existsUnique_otherPiece (D := E) (g := D.curve) (i := i) D.isTransverse
      (fun l hl => (hothers l hl).symm) (fun u hu => (heq u hu).symm) hP' hP hφ hE hD hx using 3
    refine ⟨?_, ?_⟩ <;> rintro ⟨j, A', B', h, rfl⟩
    · exact ⟨j, A', B', ⟨h.piece', h.piece, h.apart, fun u hu => (h.eqOn hu).symm⟩,
        (image_congr h.eqOn).symm⟩
    · exact ⟨j, A', B', hsymm h, (image_congr (hsymm h).eqOn)⟩
  rintro _ ⟨j, A', B', hQ, rfl⟩
  have himg : g j '' Icc A' B' = D.curve j '' Icc A' B' := image_congr hQ.eqOn
  have hapE : E.Apart i A B j A' B' := hQ.apart
  -- whether a chain is null is a property of the two pieces
  suffices hnull : ∃ q : Prop,
      (∀ x ∈ D.crossingPoints ∩ D.curve i '' Icc A B ∩ D.curve j '' Icc A' B',
        x ∈ D.nullCrossings ↔ q) ∧
      ∀ x ∈ E.crossingPoints ∩ g i '' Icc A B ∩ g j '' Icc A' B', x ∈ E.nullCrossings ↔ q by
    obtain ⟨q, hq₁, hq₂⟩ := hnull
    have hpar := hP.ncard_inter_mod_two hφ hr hD hE hQ.piece hQ.apart hP' hQ.piece' hapE hgA.symm
      hgB.symm (hQ.eqOn (left_mem_Icc.2 hQ.piece.lt.le)).symm
      (hQ.eqOn (right_mem_Icc.2 hQ.piece.lt.le)).symm
    rw [show E.curve j '' Icc A' B' = D.curve j '' Icc A' B' from himg] at hpar
    rw [himg] at hq₂
    by_cases h : q
    · have h0 : ∀ {X N T : Set S.carrier}, (∀ x ∈ X ∩ T, x ∈ N) → (X \ N) ∩ T = ∅ :=
        fun h => eq_empty_iff_forall_notMem.2 fun x hx => hx.1.2 (h x ⟨hx.1.1, hx.2⟩)
      rw [h0 fun x hx => (hq₁ x hx).2 h, h0 fun x hx => (hq₂ x hx).2 h]
    · have h0 : ∀ {X N T : Set S.carrier}, (∀ x ∈ X ∩ T, x ∉ N) → (X \ N) ∩ T = X ∩ T :=
        fun h => subset_antisymm (fun x hx => ⟨hx.1.1, hx.2⟩) fun x hx => ⟨⟨hx.1, h x hx⟩, hx.2⟩
      rw [h0 fun x hx hn => h ((hq₁ x hx).1 hn), h0 fun x hx hn => h ((hq₂ x hx).1 hn)]
      exact hpar
  by_cases hji : j = i
  swap
  · refine ⟨False, ?_, ?_⟩ <;> rintro x ⟨⟨-, s, hs, es⟩, t, ht, et⟩ <;>
      refine iff_of_false ?_ not_false <;> subst es
    · exact notMem_nullCrossings (hP.subset_innerDomain hs) (hQ.piece.subset_innerDomain ht)
        et.symm (Ne.symm hji)
    · exact notMem_nullCrossings (D := E) (hP.subset_innerDomain hs)
        (hQ.piece.subset_innerDomain ht) et.symm (Ne.symm hji)
  subst hji
  -- a base point on the curve, off the change
  have hAin : A ∈ innerDomain (D.isArc j) := hP.subset_innerDomain (left_mem_Icc.2 hP.lt.le)
  set x₀ : S.freePoints := ⟨D.curve j A, D.isTransverse.mem_freePoints hAin⟩
  have hrun : RunsIn x₀ (D.curve j) (innerDomain (D.isArc j)) :=
    D.runsIn_curve (isPreconnected_innerDomain _) subset_rfl hAin (Joined.refl _)
  have hrun' : RunsIn x₀ (g j) (innerDomain (D.isArc j)) :=
    E.runsIn_curve (i := j) (isPreconnected_innerDomain _) subset_rfl hAin (by
      show Joined x₀ ⟨g j A, _⟩
      simp only [hgA]
      exact Joined.refl _)
  obtain ⟨P, hPot⟩ := hφ.exists_potential x₀
  have hIcc : ∀ {p q : ℝ}, p ∈ innerDomain (D.isArc j) → q ∈ innerDomain (D.isArc j) →
      Icc p q ⊆ innerDomain (D.isArc j) := fun hp hq =>
    (isPreconnected_innerDomain _).ordConnected.out hp hq
  -- the middle between two pieces decides, and it has one value in both diagrams
  have hmid : ∀ {p q : ℝ}, p ≤ q → q ≤ p + 1 → OffPiece (D.isArc j) A B p →
      OffPiece (D.isArc j) A B q → p ∈ innerDomain (D.isArc j) → q ∈ innerDomain (D.isArc j) →
      (segmentValue x₀ (g j) p q = P (g j p) * (P (g j q))⁻¹ ↔
        segmentValue x₀ (D.curve j) p q = P (D.curve j p) * (P (D.curve j q))⁻¹) := by
    intro p q hpq hqp hp hq hpi hqi
    rw [heq p hp, heq q hq, segmentValue_eq_offPiece (D := D) (i := j) (D' := E) (i' := j) rfl
      hP.lt heq hP.mapsTo_range hP'.mapsTo_range hPot hpq hqp hp hq
      (hrun.mono (hIcc hpi hqi)) (hrun'.mono (hIcc hpi hqi))]
  let q : ℝ → ℝ → Prop := fun p p' =>
    segmentValue x₀ (D.curve j) p p' = P (D.curve j p) * (P (D.curve j p'))⁻¹
  cases hA : D.isArc j
  · -- translate the other piece to follow the changed one
    have hap := hQ.apart
    set k : ℤ := -⌊A' - A⌋
    have hk : D.isArc j = true → k = 0 := fun h => by simp [hA] at h
    set A₂ := A' + (k : ℝ)
    set B₂ := B' + (k : ℝ)
    have hA₂ : A ≤ A₂ ∧ A₂ < A + 1 := by
      simp only [A₂, k]; push_cast
      constructor <;> linarith [Int.floor_le (A' - A), Int.lt_floor_add_one (A' - A)]
    have hlt₂ : A₂ < B₂ := by simp only [A₂, B₂]; linarith [hQ.piece.lt]
    have hap₂ : ∀ s ∈ Ioo A B, ∀ u ∈ Ioo A₂ B₂, ∀ m : ℤ, u ≠ s + m := fun s hs u hu m e =>
      hap s hs (u - k) ⟨by simp only [A₂] at hu; linarith [hu.1],
        by simp only [B₂] at hu; linarith [hu.2]⟩ ⟨rfl, m - k, by push_cast; linarith⟩
    have hBA : B ≤ A₂ := by
      by_contra! h
      obtain ⟨δ, hδ, hδ'⟩ := exists_between (lt_min (sub_pos.2 h) (sub_pos.2 hlt₂))
      exact hap₂ (A₂ + δ) ⟨by linarith, by linarith [hδ'.trans_le (min_le_left _ _)]⟩ (A₂ + δ)
        ⟨by linarith, by linarith [hδ'.trans_le (min_le_right _ _)]⟩ 0 (by simp)
    have hB₂ : B₂ ≤ A + 1 := by
      by_contra! h
      obtain ⟨δ, hδ, hδ'⟩ := exists_between (lt_min (sub_pos.2 h) (sub_pos.2 hP.lt))
      exact hap₂ (A + δ) ⟨by linarith, by linarith [hδ'.trans_le (min_le_right _ _)]⟩ (A + 1 + δ)
        ⟨by linarith [hA₂.2], by linarith [hδ'.trans_le (min_le_left _ _)]⟩ 1 (by push_cast; ring)
    have huniv : ∀ p, p ∈ innerDomain (D.isArc j) := fun p => by rw [hA]; trivial
    have oA₂ : OffPiece (D.isArc j) A B A₂ ∧ OffPiece (D.isArc j) A B B₂ := by
      have h : ∀ u ∈ Icc A₂ B₂, u ∈ Icc B (A + 1) := fun u hu =>
        ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hoff : ∀ u ∈ Icc B (A + 1), OffPiece (D.isArc j) A B u := fun u hu m _ hm => by
        have h1 : (-1 : ℝ) < m + 0 := by linarith [hm.1, hu.2, hP.lt]
        have h2 : (m : ℝ) < 0 := by linarith [hm.2, hu.1]
        have h1' : -1 < m := by exact_mod_cast (by linarith : (-1 : ℝ) < m)
        have h2' : m < 0 := by exact_mod_cast h2
        omega
      exact ⟨hoff _ (h _ (left_mem_Icc.2 hlt₂.le)), hoff _ (h _ (right_mem_Icc.2 hlt₂.le))⟩
    have oA1 : OffPiece (D.isArc j) A B (A + 1) := (offPiece_add_one hA).2 oA.1
    refine ⟨q B A₂ ∨ q B₂ (A + 1), ?_, ?_⟩
    · rintro x ⟨⟨hx, s, hs, rfl⟩, t, ht, et⟩
      have hs' := hP.mem_Ioo_of_mem_crossingPoints hs hx
      have ht' : t + k ∈ Icc A₂ B₂ := by
        simp only [A₂, B₂]; constructor <;> linarith [ht.1, ht.2]
      have et' : D.curve j s = D.curve j (t + k) := by
        rw [D.isTransverse.apply_add_int hk]; exact et.symm
      rw [mem_nullCrossings_iff (huniv _) (huniv _) ⟨by linarith [hs'.2, ht'.1],
        by linarith [hs'.1, ht'.2], et'⟩]
      refine or_congr (isNullSegment_iff_between hPot (hrun.mono fun p _ => huniv p)
        hP.mapsTo_range (hQ.piece.add_int hk).mapsTo_range hs ht' hBA et') ?_
      rw [and_iff_right hA]
      exact isNullSegment_iff_between hPot (A₁ := A₂) (B₂ := B + 1) (hrun.mono fun p _ => huniv p)
        (hQ.piece.add_int hk).mapsTo_range (fun p hp => by
          rw [← (D.isTransverse.periodic hA).sub_eq p]
          exact hP.mapsTo_range ⟨by linarith [hp.1], by linarith [hp.2]⟩) ht'
        ⟨by linarith [hs.1], by linarith [hs.2]⟩ hB₂
        (et'.symm.trans (D.isTransverse.periodic hA s).symm)
    · rintro x ⟨⟨hx, s, hs, rfl⟩, t, ht, et⟩
      have hs' := hP'.mem_Ioo_of_mem_crossingPoints hs hx
      have ht' : t + k ∈ Icc A₂ B₂ := by
        simp only [A₂, B₂]; constructor <;> linarith [ht.1, ht.2]
      have et' : g j s = g j (t + k) := by rw [hg.apply_add_int hk]; exact et.symm
      rw [mem_nullCrossings_iff (D := E) (huniv _) (huniv _) ⟨by linarith [hs'.2, ht'.1],
        by linarith [hs'.1, ht'.2], et'⟩]
      refine or_congr ((isNullSegment_iff_between hPot (hrun'.mono fun p _ => huniv p)
        hP'.mapsTo_range (hQ.piece'.add_int hk).mapsTo_range hs ht' hBA et').trans
        (hmid hBA (by linarith [hA₂.2, hP.lt]) oA.2 oA₂.1 (huniv _) (huniv _))) ?_
      rw [and_iff_right hA]
      refine (isNullSegment_iff_between hPot (A₁ := A₂) (B₂ := B + 1)
        (hrun'.mono fun p _ => huniv p) (hQ.piece'.add_int hk).mapsTo_range (fun p hp => by
          rw [← (hg.periodic hA).sub_eq p]
          exact hP'.mapsTo_range ⟨by linarith [hp.1], by linarith [hp.2]⟩) ht'
        ⟨by linarith [hs.1], by linarith [hs.2]⟩ hB₂
        (et'.symm.trans (hg.periodic hA s).symm)).trans
        (hmid hB₂ (by linarith [hP.lt]) oA₂.2 oA1 (huniv _) (huniv _))
  · -- an arc: the pieces follow one another
    have hrange : ∀ {p}, p ∈ innerDomain (D.isArc j) → p ∈ Ioo (0 : ℝ) 1 := fun h => by
      rwa [hA] at h
    have hBA' : B ≤ A' ∨ B' ≤ A := by
      by_contra! h
      obtain ⟨p, hp₁, hp₂⟩ := exists_between (show max A A' < min B B' from
        max_lt (lt_min hP.lt h.2) (lt_min h.1 hQ.piece.lt))
      exact hQ.apart p ⟨(le_max_left _ _).trans_lt hp₁, hp₂.trans_le (min_le_left _ _)⟩ p
        ⟨(le_max_right _ _).trans_lt hp₁, hp₂.trans_le (min_le_right _ _)⟩ ⟨rfl, 0, by simp⟩
    have hoff : ∀ p ∈ Icc A' B', OffPiece (D.isArc j) A B p := fun p hp =>
      (off_of_apart hothers heq hQ.piece.lt hQ.apart hp).1 rfl
    have hiA : ∀ {E₀ : CurveDiagram S} {l : Fin E₀.numCurves} {s t : ℝ},
        E₀.isArc l = true → s ∈ innerDomain (E₀.isArc l) → t ∈ innerDomain (E₀.isArc l) → s < t →
        E₀.curve l s = E₀.curve l t →
        (E₀.curve l s ∈ E₀.nullCrossings ↔ IsNullSegment S.freePoints (E₀.curve l) s t) := by
      intro E₀ l s t hl hs ht hst e
      have h1 := hs; have h2 := ht
      rw [hl] at h1 h2
      rw [mem_nullCrossings_iff hs ht ⟨hst, by linarith [h1.1, h2.2], e⟩]
      simp [hl]
    have hsubP := hP.subset_innerDomain
    have hsubQ := hQ.piece.subset_innerDomain
    rcases hBA' with hBA | hBA
    · refine ⟨q B A', ?_, ?_⟩
      · rintro x ⟨⟨hx, s, hs, rfl⟩, t, ht, et⟩
        have hs' := hP.mem_Ioo_of_mem_crossingPoints hs hx
        rw [hiA hA (hsubP hs) (hsubQ ht) (by linarith [hs'.2, ht.1]) et.symm]
        exact isNullSegment_iff_between hPot (hrun.mono (hIcc (hsubP (left_mem_Icc.2 hP.lt.le))
          (hsubQ (right_mem_Icc.2 hQ.piece.lt.le)))) hP.mapsTo_range hQ.piece.mapsTo_range hs ht
          hBA et.symm
      · rintro x ⟨⟨hx, s, hs, rfl⟩, t, ht, et⟩
        have hs' := hP'.mem_Ioo_of_mem_crossingPoints hs hx
        rw [hiA (E₀ := E) hA (hsubP hs) (hsubQ ht) (by linarith [hs'.2, ht.1]) et.symm]
        refine (isNullSegment_iff_between hPot (hrun'.mono (hIcc (hsubP (left_mem_Icc.2 hP.lt.le))
          (hsubQ (right_mem_Icc.2 hQ.piece.lt.le)))) hP'.mapsTo_range hQ.piece'.mapsTo_range hs ht
          hBA et.symm).trans (hmid hBA ?_ oA.2 (hoff _ (left_mem_Icc.2 hQ.piece.lt.le))
            (hsubP (right_mem_Icc.2 hP.lt.le)) (hsubQ (left_mem_Icc.2 hQ.piece.lt.le)))
        linarith [(hrange (hsubP (right_mem_Icc.2 hP.lt.le))).1,
          (hrange (hsubQ (left_mem_Icc.2 hQ.piece.lt.le))).2]
    · refine ⟨q B' A, ?_, ?_⟩
      · rintro x ⟨⟨hx, s, hs, rfl⟩, t, ht, et⟩
        have hs' := hP.mem_Ioo_of_mem_crossingPoints hs hx
        rw [← et, hiA hA (hsubQ ht) (hsubP hs) (by linarith [hs'.1, ht.2]) et]
        exact isNullSegment_iff_between hPot (hrun.mono (hIcc
          (hsubQ (left_mem_Icc.2 hQ.piece.lt.le)) (hsubP (right_mem_Icc.2 hP.lt.le))))
          hQ.piece.mapsTo_range hP.mapsTo_range ht hs
          hBA et
      · rintro x ⟨⟨hx, s, hs, rfl⟩, t, ht, et⟩
        have hs' := hP'.mem_Ioo_of_mem_crossingPoints hs hx
        rw [← et, hiA (E₀ := E) hA (hsubQ ht) (hsubP hs) (by linarith [hs'.1, ht.2]) et]
        refine (isNullSegment_iff_between hPot (hrun'.mono (hIcc
          (hsubQ (left_mem_Icc.2 hQ.piece.lt.le)) (hsubP (right_mem_Icc.2 hP.lt.le))))
          hQ.piece'.mapsTo_range hP'.mapsTo_range ht hs hBA et).trans
          (hmid hBA ?_ (hoff _ (right_mem_Icc.2 hQ.piece.lt.le)) oA.1
            (hsubQ (right_mem_Icc.2 hQ.piece.lt.le)) (hsubP (left_mem_Icc.2 hP.lt.le)))
        linarith [(hrange (hsubQ (right_mem_Icc.2 hQ.piece.lt.le))).1,
          (hrange (hsubP (left_mem_Icc.2 hP.lt.le))).2]

end Change

/-- An end of a changed segment's neighbourhood is outside the segment. -/
private lemma offPiece_of_offPiece {isArc : Bool} {A B a b t : ℝ} (ha : A ≤ a) (hb : b ≤ B)
    (h : OffPiece isArc A B t) : OffPiece isArc a b t :=
  fun k hk hm => h k hk (Ioo_subset_Ioo ha hb hm)

/-- **The parity of the crossings without a null chain.** Changing a segment inside a disc to whose
rim the diagrams are transverse keeps the parity of the numbers of crossings and of null chains
together. -/
theorem neg_one_pow_crossings_add_null_eq (D : CurveDiagram S) {i : Fin D.numCurves}
    {c : ℝ → S.carrier} (hc : IsTransverseMulticurve S D.isArc (update D.curve i c))
    (hφ : IsPlanarWindow S φ) (hr : 0 < r) {a b : ℝ} (hab : a < b) (hb : b < a + 1)
    (hsub : Icc a b ⊆ innerDomain (D.isArc i))
    (hoff : ∀ t, OffPiece (D.isArc i) a b t → c t = D.curve i t)
    (hold : MapsTo (D.curve i) (Icc a b) (φ '' ball 0 r))
    (hnew : MapsTo c (Icc a b) (φ '' ball 0 r)) (hD : D.IsRimTransverse φ r)
    (hD' : IsRimTransverse ⟨D.numCurves, D.isArc, update D.curve i c, hc⟩ φ r) :
    (-1 : ℤ) ^ (D.crossingPoints.ncard + D.nullCrossings.ncard) =
      (-1) ^ ((crossingPoints ⟨D.numCurves, D.isArc, update D.curve i c, hc⟩).ncard +
        (nullCrossings ⟨D.numCurves, D.isArc, update D.curve i c, hc⟩).ncard) := by
  set g := update D.curve i c with hgdef
  set E : CurveDiagram S := ⟨D.numCurves, D.isArc, g, hc⟩
  have hothers : ∀ j, j ≠ i → g j = D.curve j := fun j hj => update_of_ne hj _ _
  have hgi : g i = c := update_self _ _ _
  have hdisj := disjoint_image_ball_sphere (r := r) hφ
  -- the piece of both diagrams around the changed segment
  obtain ⟨A, B, hAa, hbB, hP, hP', heq⟩ : ∃ A B, A ≤ a ∧ b ≤ B ∧ D.IsDiscPiece φ r i A B ∧
      E.IsDiscPiece φ r i A B ∧ ∀ t, OffPiece (D.isArc i) A B t → g i t = D.curve i t := by
    have hia : a ∈ innerDomain (D.isArc i) := hsub (left_mem_Icc.2 hab.le)
    rcases exists_isDiscInterval hφ hia (hold (left_mem_Icc.2 hab.le)) with
      ⟨hA, hall⟩ | ⟨A, B, hI, hm⟩
    · obtain ⟨A, hAI, hAX⟩ := exists_mem_Ioo_notMem (D := D) i (t := (b - 1 + a) / 2)
        (by simp [hA, innerDomain]) ((finite_crossingPoints D).union (finite_crossingPoints E))
        (show b - 1 < (b - 1 + a) / 2 by linarith) (show (b - 1 + a) / 2 < a by linarith)
      rw [mem_union, not_or] at hAX
      have heq : ∀ t, OffPiece (D.isArc i) A (A + 1) t → g i t = D.curve i t := fun t ht => by
        rw [hgi]; exact hoff t (offPiece_of_offPiece hAI.2.le (by linarith [hAI.1]) ht)
      have oA := offPiece_ends (isArc := D.isArc i) (le_refl (A + 1))
      have hper := D.isTransverse.periodic hA
      have hallE : ∀ s, g i s ∈ φ '' ball 0 r := fun s => by
        rcases offPiece_or_exists (D.isArc i) a b s with ho | ⟨k, hk, hm⟩
        · rw [hgi, hoff s ho]; exact hall s
        · rw [← hc.apply_add_int hk s, hgi]; exact hnew (Ioo_subset_Icc_self hm)
      refine ⟨A, A + 1, hAI.2.le, by linarith [hAI.1], ⟨lt_add_one A, le_rfl,
        by simp [hA, innerDomain], fun s _ => hall s, hAX.1, by rw [hper A]; exact hAX.1,
        .inr ⟨hA, rfl, hall A⟩⟩, ⟨lt_add_one A, le_rfl, by simp [E, hA, innerDomain],
        fun s _ => hallE s, ?_, ?_, .inr ⟨hA, rfl, hallE A⟩⟩, heq⟩
      · show g i A ∉ _; rw [heq A oA.1]; exact hAX.2
      · show g i (A + 1) ∉ _; rw [heq _ oA.2, hper A]; exact hAX.2
    · have hB := hI.lt_add_one hD hφ
      have hab' : b < B := by
        by_contra! h
        exact hdisj.le_bot ⟨hold ⟨by linarith [hm.2], h⟩, hI.2.2.2.2⟩
      have heq : ∀ t, OffPiece (D.isArc i) A B t → g i t = D.curve i t := fun t ht => by
        rw [hgi]; exact hoff t (offPiece_of_offPiece hm.1.le hab'.le ht)
      have oA := offPiece_ends (isArc := D.isArc i) hB.le
      have hI' : E.IsDiscInterval φ r i A B := by
        refine ⟨hI.1, hI.2.1, fun s hs => ?_, ?_, ?_⟩
        · show g i s ∈ _
          rw [hgi]
          by_cases hsm : s ∈ Ioo a b
          · exact hnew (Ioo_subset_Icc_self hsm)
          · rw [hoff s fun k _ hk => ?_]; exact hI.2.2.1 hs
            have h1 : (k : ℝ) < 1 := by linarith [hk.2, hs.1, hm.1]
            have h2 : (-1 : ℝ) < k := by linarith [hk.1, hs.2, hm.1]
            have h1' : k < 1 := by exact_mod_cast h1
            have h2' : -1 < k := by exact_mod_cast h2
            obtain rfl : k = 0 := by omega
            exact hsm (by simpa using hk)
        · show g i A ∈ _; rw [heq A oA.1]; exact hI.2.2.2.1
        · show g i B ∈ _; rw [heq B oA.2]; exact hI.2.2.2.2
      exact ⟨A, B, hm.1.le, hab'.le, hI.isDiscPiece hφ hD, hI'.isDiscPiece hφ hD', heq⟩
  -- split at the changed piece
  have hsplit : ∀ {E₀ : CurveDiagram S} (T : Set S.carrier),
      ((E₀.crossingPoints \ E₀.nullCrossings) \ T).ncard +
        ((E₀.crossingPoints ∩ T) \ E₀.nullCrossings).ncard + 2 * E₀.nullCrossings.ncard =
      E₀.crossingPoints.ncard + E₀.nullCrossings.ncard := fun {E₀} T => by
    have hf := finite_crossingPoints E₀
    have h1 := Set.ncard_sdiff_add_ncard_of_subset E₀.nullCrossings_subset hf
    have h2 := Set.ncard_inter_add_ncard_sdiff_eq_ncard (E₀.crossingPoints \ E₀.nullCrossings) T
      (hf.subset sdiff_subset)
    have h3 : (E₀.crossingPoints \ E₀.nullCrossings) ∩ T =
        (E₀.crossingPoints ∩ T) \ E₀.nullCrossings := sdiff_inter_right_comm _ _ _
    rw [h3] at h2
    omega
  have haway : (D.crossingPoints \ D.nullCrossings) \ (D.curve i '' Icc A B) =
      (E.crossingPoints \ E.nullCrossings) \ (g i '' Icc A B) := by
    have h₂ : ∀ x, x ∈ E.crossingPoints → x ∉ g i '' Icc A B →
        x ∈ D.crossingPoints ∧ x ∉ D.curve i '' Icc A B ∧
          (x ∈ E.nullCrossings → x ∈ D.nullCrossings) := fun x hx hxP =>
      away_subset (D := E) (g := D.curve) (i := i) D.isTransverse
        (fun l hl => (hothers l hl).symm) (fun u hu => (heq u hu).symm) hP' hP hφ hx hxP
    ext x
    constructor
    · rintro ⟨⟨hx, hn⟩, hxP⟩
      obtain ⟨h1, h2, -⟩ := away_subset hc hothers heq hP hP' hφ hx hxP
      exact ⟨⟨h1, fun h => hn ((h₂ x h1 h2).2.2 h)⟩, h2⟩
    · rintro ⟨⟨hx, hn⟩, hxP⟩
      obtain ⟨h1, h2, -⟩ := h₂ x hx hxP
      exact ⟨⟨h1, fun h => hn ((away_subset hc hothers heq hP hP' hφ h1 h2).2.2 h)⟩, h2⟩
  have hpiece : ((D.crossingPoints ∩ D.curve i '' Icc A B) \ D.nullCrossings).ncard % 2 =
      ((E.crossingPoints ∩ g i '' Icc A B) \ E.nullCrossings).ncard % 2 :=
    ncard_piece_mod_two hc hothers heq hP hP' hφ hr hD hD'
  rw [← hsplit (D.curve i '' Icc A B), ← hsplit (E₀ := E) (g i '' Icc A B), haway,
    neg_one_pow_eq_pow_mod_two]
  conv_rhs => rw [neg_one_pow_eq_pow_mod_two]
  congr 1
  omega

end Canon.MarkedSurface.CurveDiagram

end
