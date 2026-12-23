/-
Tests for the braid word that is read off a closed braid diagram.
-/
import Canon.Published3.Braid.ReadOff
import Canon.Lemmas.Links3.Braid.ReadOff
import Canon.Lemmas.Checks.ClosedBraidStrands
import Canon.Lemmas.Diagram.ClosedBraid.TurningCurve
import Canon.Lemmas.Diagram.DoubleTurn
import Canon.Lemmas.Diagram.PlaneExamples

/-!
# Tests for the braid word of a closed braid diagram

* The closed braid of a word, seen from above, has this word.
* A word can be read off exactly the closed braid diagrams whose crossings lie on different rays,
  none of them on the cut, and it is unique.
* The word has one letter for each crossing, and the mirror image has the inverted letters.
* A round circle has the empty word, and a curve with one negative crossing the word `σ₁⁻¹`, not
  `σ₁`.
-/

noncomputable section

open scoped Manifold

open Diagram

namespace Published3.Braid.ReadOffTest

variable {k n : ℕ} {D : PlaneDiagram k} {O : EuclideanSpace ℝ (Fin 2)} {α : ℝ} {w w' : Word n}

/-- Value. The closed braid of a word is drawn with the crossings that the word lists: this word is
read off the picture, cut open where the braid begins. -/
theorem isReadOff_closedBraid {m : ℕ} {f : Fin m → Fin n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : _root_.Braid.IsClosedBraidFrom w f L) : IsReadOff w h.planeDiagram 0 0 :=
  have hD := h.isProjectionOf_planeDiagram
  ⟨h.isClosedBraidDiagram_planeDiagram, _root_.Braid.crossingRadius w,
    _root_.Braid.ClosedBraid.letterAngle w,
    fun _ _ => (_root_.Braid.ClosedBraid.letterAngle_lt_letterAngle w).2,
    fun l => ⟨_root_.Braid.crossingRadius_pos w l, _root_.Braid.ClosedBraid.letterAngle_pos w l,
      by rw [zero_add]; exact _root_.Braid.ClosedBraid.letterAngle_lt w l⟩,
    h.crossings_eq_range hD, fun l => ⟨h.encard_outside hD l, h.localWrithe_crossing hD l⟩⟩

/-- Two angles of one turn that lead to the same ray are equal. -/
theorem eq_of_mem_Ioo {a b : ℝ} (ha : a ∈ Set.Ioo α (α + 2 * Real.pi))
    (hb : b ∈ Set.Ioo α (α + 2 * Real.pi)) {m : ℤ} (h : a = b + m * (2 * Real.pi)) : a = b :=
  Checks.BraidClosure.eq_of_eq_add_turns (Set.Ioo_subset_Ico_self ha) (Set.Ioo_subset_Ico_self hb) h

/-- Property. At most one word is read off a diagram with a given cut. -/
theorem isReadOff_unique (h : IsReadOff w D O α) (h' : IsReadOff w' D O α) : w = w' := by
  obtain ⟨-, r, θ, hθ, hr, hcr, hl⟩ := h
  obtain ⟨-, r', θ', hθ', hr', hcr', hl'⟩ := h'
  have key : ∀ l l', polarPoint O (r l) (θ l) = polarPoint O (r' l') (θ' l') →
      r l = r' l' ∧ θ l = θ' l' := fun l l' e => by
    obtain ⟨h1, m, hm⟩ := (polarPoint_eq_iff (hr l).1 (hr' l').1).1 e
    exact ⟨h1, eq_of_mem_Ioo (hr l).2 (hr' l').2 hm⟩
  have h1 : ∀ l, ∃ l', r l = r' l' ∧ θ l = θ' l' := fun l => by
    have : polarPoint O (r l) (θ l) ∈ D.crossings := hcr ▸ Set.mem_range_self l
    rw [hcr'] at this
    obtain ⟨l', hl'⟩ := this
    exact ⟨l', key l l' hl'.symm⟩
  have h2 : ∀ l', ∃ l, r l = r' l' ∧ θ l = θ' l' := fun l' => by
    have : polarPoint O (r' l') (θ' l') ∈ D.crossings := hcr' ▸ Set.mem_range_self l'
    rw [hcr] at this
    obtain ⟨l, hl⟩ := this
    exact ⟨l, key l l' hl⟩
  have hrange : Set.range θ = Set.range θ' := by
    ext x
    constructor
    · rintro ⟨l, rfl⟩
      obtain ⟨l', -, e⟩ := h1 l
      exact ⟨l', e.symm⟩
    · rintro ⟨l', rfl⟩
      obtain ⟨l, -, e⟩ := h2 l'
      exact ⟨l, e⟩
  have hlen : w.length = w'.length := by
    have e := congrArg Set.ncard hrange
    rwa [← Set.image_univ, ← Set.image_univ, Set.ncard_image_of_injective _ hθ.injective,
      Set.ncard_image_of_injective _ hθ'.injective, Set.ncard_univ, Set.ncard_univ, Nat.card_fin,
      Nat.card_fin] at e
  have hθθ : θ = θ' ∘ Fin.cast hlen := by
    have hm : StrictMono (θ' ∘ Fin.cast hlen) := fun a b hab => hθ' hab
    exact (StrictMono.range_inj hθ hm).1
      (hrange.trans ((finCongr hlen).surjective.range_comp θ').symm)
  refine List.ext_get hlen fun l hl1 hl2 => ?_
  obtain ⟨l', e1, e2⟩ := h1 ⟨l, hl1⟩
  obtain rfl : l' = ⟨l, hl2⟩ := hθ'.injective (by
    rw [← e2, hθθ]
    rfl)
  obtain ⟨a1, a2⟩ := hl ⟨l, hl1⟩
  obtain ⟨b1, b2⟩ := hl' ⟨l, hl2⟩
  rw [e1, e2] at a1 a2
  have c1 := a1.symm.trans b1
  have c2 := a2.symm.trans b2
  refine Prod.ext (Fin.ext (by exact_mod_cast c1)) ?_
  revert c2
  cases (w.get ⟨l, hl1⟩).2 <;> cases (w'.get ⟨l, hl2⟩).2 <;> simp

open Checks.BraidClosure in
/-- At most `n - 2` points of a closed `n`-braid diagram lie farther out than a crossing, on the ray
through the crossing. -/
theorem exists_encard_outside (hD : D.IsClosedBraidDiagram O n) {ρ φ : ℝ} (hρ : 0 < ρ)
    (hp : polarPoint O ρ φ ∈ D.crossings) :
    ∃ c : Fin (n - 1), {s | ρ < s ∧ ∃ i t, D i t = polarPoint O s φ}.encard = c.val := by
  obtain ⟨β, r, σ, hc⟩ := exists_isClosure hD
  obtain ⟨s, τ, hs, hτ⟩ := hc.exists_components
  obtain ⟨z, a, ha, rfl⟩ := exists_eq_add_turns β φ
  have haI := Set.Ico_subset_Icc_self ha
  simp only [polarPoint_add_int_mul_two_pi] at hp ⊢
  -- a point of the ray lies on a strand
  have hpt : ∀ i t, ∀ x, 0 < x → D i t = polarPoint O x a →
      ∃ m : ℤ, t = τ i (a + m * (2 * Real.pi)) ∧ r ((σ ^ m) (s i)) a = x := by
    intro i t x hx ht
    obtain ⟨b, rfl⟩ := (τ i).surjective t
    obtain ⟨m, a', ha', rfl⟩ := exists_eq_add_turns β b
    have ha'I := Set.Ico_subset_Icc_self ha'
    rw [(hτ i).2 m a' ha'I] at ht
    obtain ⟨rfl, l, hl⟩ := (polarPoint_eq_iff (hc.pos _ a' ha'I) hx).1 ht
    obtain rfl := eq_of_eq_add_turns ha' ha hl
    exact ⟨m, rfl, rfl⟩
  -- the two strands through the crossing
  obtain ⟨i₁, i₂, t₁, t₂, h₁, h₂, hne⟩ := hp
  obtain ⟨m₁, rfl, e₁⟩ := hpt i₁ t₁ ρ hρ h₁
  obtain ⟨m₂, rfl, e₂⟩ := hpt i₂ t₂ ρ hρ h₂
  have hj : (σ ^ m₁) (s i₁) ≠ (σ ^ m₂) (s i₂) := by
    intro hj
    obtain rfl : i₁ = i₂ := by
      obtain ⟨i, -, hi⟩ := hs ((σ ^ m₁) (s i₁))
      exact (hi i₁ ⟨m₁, rfl⟩).trans (hi i₂ ⟨m₂, hj.symm⟩).symm
    obtain ⟨z', hz'⟩ : (Function.minimalPeriod σ (s i₁) : ℤ) ∣ m₁ - m₂ := by
      refine (MulAction.zpow_smul_eq_iff_minimalPeriod_dvd (a := σ) (b := s i₁)).1 ?_
      rw [sub_eq_neg_add, zpow_add, mul_smul, Equiv.Perm.smul_def, Equiv.Perm.smul_def, hj,
        ← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Equiv.Perm.one_apply]
    refine hne ⟨rfl, z', ?_⟩
    have h3 : (m₁ : ℝ) = m₂ + Function.minimalPeriod σ (s i₁) * z' := by
      have : (m₁ : ℝ) - m₂ = (Function.minimalPeriod σ (s i₁) * z' : ℤ) := by
        rw [← hz', Int.cast_sub]
      push_cast at this
      linarith
    have h4 := apply_add_turns (hτ i₁).1 z' (a + m₂ * (2 * Real.pi))
    rw [show a + m₁ * (2 * Real.pi) = a + m₂ * (2 * Real.pi) +
      z' * (Function.minimalPeriod σ (s i₁) * (2 * Real.pi)) by rw [h3]; ring, h4]
    ring
  set A : Finset (Fin n) := Finset.univ.filter fun j => ρ < r j a with hA
  have hset : {x | ρ < x ∧ ∃ i t, D i t = polarPoint O x a} =
      (A.image fun j => r j a : Finset ℝ) := by
    ext x
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe, hA,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hx, i, t, ht⟩
      obtain ⟨m, -, rfl⟩ := hpt i t x (hρ.trans hx) ht
      exact ⟨_, hx, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨i, ⟨m, rfl⟩, -⟩ := hs j
      exact ⟨hj, i, τ i (a + m * (2 * Real.pi)), (hτ i).2 m a haI⟩
  have hcard : (A.image fun j => r j a).card < n - 1 := by
    have h1 : A ⊆ (Finset.univ.erase ((σ ^ m₁) (s i₁))).erase ((σ ^ m₂) (s i₂)) := by
      intro j hjA
      have := (Finset.mem_filter.1 hjA).2
      refine Finset.mem_erase.2 ⟨?_, Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩⟩
      · rintro rfl
        exact this.ne' e₂
      · rintro rfl
        exact this.ne' e₁
    have h2 := Finset.card_le_card h1
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hj.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h2
    have h3 : 1 < n := by
      have := Fintype.one_lt_card_iff.2 ⟨_, _, hj⟩
      rwa [Fintype.card_fin] at this
    have h4 := Finset.card_image_le (s := A) (f := fun j => r j a)
    omega
  exact ⟨⟨_, hcard⟩, by rw [hset, Set.encard_coe_eq_coe_finsetCard]⟩

/-- Property. A word can be read off exactly the closed braid diagrams whose crossings lie on
different rays, none of them on the cut. -/
theorem exists_isReadOff_iff : (∃ w : Word n, IsReadOff w D O α) ↔
    D.IsClosedBraidDiagram O n ∧ (∀ r, 0 < r → polarPoint O r α ∉ D.crossings) ∧
      ∀ φ r r', 0 < r → 0 < r' → polarPoint O r φ ∈ D.crossings →
        polarPoint O r' φ ∈ D.crossings → r = r' := by
  constructor
  · rintro ⟨w, hD, r, θ, hθ, hr, hcr, -⟩
    have hmem : ∀ φ x, 0 < x → polarPoint O x φ ∈ D.crossings →
        ∃ l, x = r l ∧ ∃ m : ℤ, φ = θ l + m * (2 * Real.pi) := fun φ x hx hp => by
      rw [hcr] at hp
      obtain ⟨l, hl⟩ := hp
      exact ⟨l, (polarPoint_eq_iff hx (hr l).1).1 hl.symm⟩
    refine ⟨hD, fun x hx hp => ?_, fun φ x x' hx hx' hp hp' => ?_⟩
    · obtain ⟨l, -, m, hm⟩ := hmem α x hx hp
      have h1 := (hr l).2
      have h2 := Checks.BraidClosure.eq_of_eq_add_turns (α := α) ⟨le_rfl, by linarith [Real.pi_pos]⟩
        (Set.Ioo_subset_Ico_self h1) hm
      exact h1.1.ne h2
    · obtain ⟨l, rfl, m, hm⟩ := hmem φ x hx hp
      obtain ⟨l', rfl, m', hm'⟩ := hmem φ x' hx' hp'
      have h1 : θ l = θ l' := eq_of_mem_Ioo (hr l).2 (hr l').2 (m := m' - m) (by
        push_cast
        linarith)
      rw [hθ.injective h1]
  · rintro ⟨hD, hα, hdist⟩
    have hang : ∀ p ∈ D.crossings, ∃ r φ, 0 < r ∧ φ ∈ Set.Ioo α (α + 2 * Real.pi) ∧
        p = polarPoint O r φ := by
      rintro p hp
      obtain ⟨i, -, t, -, hit, -⟩ := id hp
      obtain ⟨ρ, θ, -, -, hρ⟩ := hD.1 i
      obtain ⟨m, a, ha, hm⟩ := Checks.BraidClosure.exists_eq_add_turns α (θ t)
      have e : p = polarPoint O (ρ t) a := by
        rw [← hit, (hρ t).2, hm, polarPoint_add_int_mul_two_pi]
      refine ⟨ρ t, a, (hρ t).1, ⟨lt_of_le_of_ne ha.1 ?_, ha.2⟩, e⟩
      rintro rfl
      exact hα _ (hρ t).1 (e ▸ hp)
    choose! R Φ hR hΦ hp using hang
    -- the angles of the crossings in increasing order
    set A : Finset ℝ := D.finite_crossings.toFinset.image Φ with hA
    set θ := A.orderEmbOfFin rfl with hθ
    have hq : ∀ l, ∃ q ∈ D.crossings, Φ q = θ l := fun l => by
      have := Finset.orderEmbOfFin_mem A rfl l
      obtain ⟨q, hq, hql⟩ := Finset.mem_image.1 this
      exact ⟨q, D.finite_crossings.mem_toFinset.1 hq, hql⟩
    choose q hq hqθ using hq
    have hqp : ∀ l, q l = polarPoint O (R (q l)) (θ l) := fun l => by
      rw [← hqθ]
      exact hp _ (hq l)
    choose c hc using fun l => exists_encard_outside hD (hR _ (hq l)) (hqp l ▸ hq l)
    set w : Word n := List.ofFn fun l => (c l, decide (D.localWrithe (q l) = 1)) with hw
    have hlen : w.length = A.card := List.length_ofFn
    have hget : ∀ l, w.get l = (c (l.cast hlen), decide (D.localWrithe (q (l.cast hlen)) = 1)) :=
      fun l => List.get_ofFn _ _
    refine ⟨w, hD, fun l => R (q (l.cast hlen)), fun l => θ (l.cast hlen), fun a b hab =>
      θ.strictMono hab, fun l => ⟨hR _ (hq _), ?_⟩, ?_, fun l => ⟨?_, ?_⟩⟩
    · have h := hΦ _ (hq (l.cast hlen))
      rwa [hqθ] at h
    · ext x
      constructor
      · intro hx
        obtain ⟨l, hl⟩ : Φ x ∈ Set.range θ := by
          rw [Finset.range_orderEmbOfFin]
          exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ (D.finite_crossings.mem_toFinset.2 hx))
        refine ⟨l.cast hlen.symm, ?_⟩
        have e := hp x hx
        rw [← hl] at e
        have e' := hdist (θ l) _ _ (hR _ hx) (hR _ (hq l)) (e ▸ hx) (hqp l ▸ hq l)
        rw [e, e']
        rfl
      · rintro ⟨l, rfl⟩
        have h := hq (l.cast hlen)
        rwa [hqp] at h
    · rw [hget]
      exact hc _
    · rw [hget, ← hqp]
      rcases D.localWrithe_eq_one_or_neg_one (hq (l.cast hlen)) with h | h <;> simp [h]

/-- Property. The word has one letter for each crossing. -/
theorem length_eq_crossingNumber (h : IsReadOff w D O α) : w.length = D.crossingNumber := by
  obtain ⟨-, r, θ, hθ, hr, hcr, -⟩ := h
  have hinj : Function.Injective fun l => polarPoint O (r l) (θ l) := fun l l' e =>
    have ⟨_, _, hm⟩ := (polarPoint_eq_iff (hr l).1 (hr l').1).1 e
    hθ.injective (eq_of_mem_Ioo (hr l).2 (hr l').2 hm)
  rw [PlaneDiagram.crossingNumber, hcr, ← Set.image_univ, Set.ncard_image_of_injective _ hinj,
    Set.ncard_univ, Nat.card_fin]

/-- Property. The mirror image of a diagram has the word in which every letter is inverted in its
place. -/
theorem isReadOff_mirror (h : IsReadOff w D O α) :
    IsReadOff (w.map fun a => (a.1, !a.2)) D.mirror O α := by
  obtain ⟨hD, r, θ, hθ, hr, hcr, hl⟩ := h
  have hlen : (w.map fun a => (a.1, !a.2)).length = w.length := List.length_map _
  refine ⟨hD, fun l => r (l.cast hlen), fun l => θ (l.cast hlen), fun a b hab => hθ hab,
    fun l => hr _, ?_, fun l => ?_⟩
  · refine Eq.trans (b := D.crossings) rfl (hcr.trans ?_)
    exact ((finCongr hlen).surjective.range_comp fun l => polarPoint O (r l) (θ l)).symm
  · have hget : (w.map fun a => (a.1, !a.2)).get l =
        ((w.get (l.cast hlen)).1, !(w.get (l.cast hlen)).2) := List.getElem_map _
    rw [hget, D.localWrithe_mirror, (hl _).2]
    refine ⟨(hl _).1, ?_⟩
    cases (w.get (l.cast hlen)).2 <;> rfl

/-- Example. The round circle is the closed braid diagram of the empty word on one strand, wherever
it is cut open. -/
theorem isReadOff_roundPlane : IsReadOff (n := 1) [] Example.roundPlane 0 α := by
  have e : ∀ i t, Example.roundPlane i t = polarPoint 0 1 t := fun i t => by
    simp [polarPoint, Example.roundPlane_apply, roundCurve]
  have e1 : ∀ i t, ‖Example.roundPlane i t‖ = 1 := fun i t => by
    rw [e, ← sub_zero (polarPoint 0 1 t), norm_polarPoint_sub 0 zero_le_one]
  have hD : Example.roundPlane.IsClosedBraidDiagram 0 1 := by
    simpa using Example.roundPlane.isClosedBraidDiagram_of_turning (Θ := fun _ => id)
      (d := fun _ => 1) (fun _ => continuous_id) (fun _ => strictMono_id) (by simp)
      (fun i t => by rw [e1]; exact ⟨one_pos, e i t⟩)
  have hc := Example.roundPlane_crossings
  obtain ⟨w, hw⟩ := (exists_isReadOff_iff (α := α)).2 ⟨hD, by simp [hc], by simp [hc]⟩
  have h := length_eq_crossingNumber hw
  rw [PlaneDiagram.crossingNumber, hc, Set.ncard_empty] at h
  rwa [List.eq_nil_of_length_eq_zero h] at hw

/-- Example. The curve `t ↦ (2 + cos t) (cos 2t, sin 2t)` turns twice around the origin and crosses
itself once, at the point `(-2, 0)`.  The crossing is negative, so the word is `σ₁⁻¹`. -/
theorem isReadOff_doublePlane : IsReadOff (n := 2) [(0, false)] Example.doublePlane 0 0 := by
  have e : ∀ i t, Example.doublePlane i t = polarPoint 0 (2 + Real.cos t) (2 * t) := fun i t => by
    simp [polarPoint, Example.doublePlane_apply, Example.doubleCurve, roundCurve]
  have e1 : ∀ i t, ‖Example.doublePlane i t‖ = 2 + Real.cos t := fun i t => by
    rw [e, ← sub_zero (polarPoint 0 _ _), norm_polarPoint_sub 0 (Example.two_add_cos_pos t).le]
  have hD : Example.doublePlane.IsClosedBraidDiagram 0 2 := by
    simpa using Example.doublePlane.isClosedBraidDiagram_of_turning (Θ := fun _ t => 2 * t)
      (d := fun _ => 2) (fun _ => by fun_prop) (fun _ => strictMono_id.const_mul two_pos)
      (fun _ t => by push_cast; ring)
      (fun i t => by rw [e1]; exact ⟨Example.two_add_cos_pos t, e i t⟩)
  have hp : (2 : ℝ) • roundCurve Real.pi = polarPoint 0 2 Real.pi := by
    simp [polarPoint, roundCurve]
  refine ⟨hD, fun _ => 2, fun _ => Real.pi, Subsingleton.strictMono (α := Fin 1) _, fun _ =>
    ⟨two_pos, Real.pi_pos, by linarith [Real.pi_pos]⟩, ?_, fun (l : Fin 1) => ?_⟩
  · rw [Example.crossings_doublePlane, hp]
    exact (Set.range_const (ι := Fin 1)).symm
  obtain rfl := Subsingleton.elim l 0
  constructor
  · refine Set.encard_eq_zero.2 (Set.eq_empty_iff_forall_notMem.2 ?_)
    rintro s ⟨hs, i, t, ht⟩
    rw [e] at ht
    obtain ⟨h1, m, hm⟩ := (polarPoint_eq_iff (Example.two_add_cos_pos t) (two_pos.trans hs)).1 ht
    have h2 : Real.cos t = 0 := by
      rw [show t = Real.pi / 2 + m * Real.pi by linarith, Real.cos_add_int_mul_pi,
        Real.cos_pi_div_two, mul_zero]
    rw [h2] at h1
    linarith
  · have h1 : Example.doublePlane 0 (Real.pi / 2) = polarPoint 0 2 Real.pi := by
      rw [e, Real.cos_pi_div_two]
      ring_nf
    have h2 : Example.doublePlane 0 (Real.pi / 2 + Real.pi) = polarPoint 0 2 Real.pi := by
      rw [e, Real.cos_add_pi, Real.cos_pi_div_two, ← polarPoint_add_int_mul_two_pi 0 2 Real.pi 1]
      push_cast
      ring_nf
    have h3 := Example.doublePlane.localWrithe_of_over (h1.trans h2.symm)
      (fun h => Example.not_exists_add_pi _ h.2) ⟨Real.cos_pi_div_two, Real.sin_pi_div_two⟩
    rw [h1] at h3
    refine h3.trans (if_neg ?_)
    change ¬ 0 < planeDet (deriv Example.doubleCurve _) (deriv Example.doubleCurve _)
    rw [(Example.hasDerivAt_doubleCurve _).deriv, (Example.hasDerivAt_doubleCurve _).deriv]
    have c : 2 * (Real.pi / 2) = Real.pi := by ring
    simp only [planeDet, mul_add, c, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_two,
      Real.sin_pi_div_two, Real.cos_add_two_pi, Real.sin_add_two_pi]
    norm_num

/-- Non-example. The word `σ₁` is not read off this curve. -/
theorem not_isReadOff_doublePlane : ¬ IsReadOff (n := 2) [(0, true)] Example.doublePlane 0 0 :=
  fun h => by simpa using isReadOff_unique h isReadOff_doublePlane

end Published3.Braid.ReadOffTest

end
