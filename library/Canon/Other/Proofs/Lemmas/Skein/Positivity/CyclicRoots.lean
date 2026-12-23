import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.Invariance
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.Spanning
import Canon.Other.Proofs.Lemmas.Skein.Positivity.ChainLoop
import Canon.Other.Proofs.Lemmas.Skein.Positivity.DeformationValues
import Canon.Other.Proofs.Lemmas.Skein.Positivity.LoopValues
import Canon.Other.Proofs.Lemmas.Skein.Positivity.Selection
import Canon.Other.Proofs.Lemmas.Skein.Positivity.SimpleLoopRoot
import Canon.Other.Proofs.Lemmas.Skein.Positivity.SurfaceGroups

/-!
# The roots of the loops of a diagram with cyclic crossings

In a diagram without null segments whose crossings are cyclic, the innermost chain of a loop is a
simple loop, of which the loop is a power. Loops which meet are powers of one such chain. So the
arcs and one simple loop for each cluster of meeting loops form a diagram without crossings, and
every curve is homotopic to a curve of it or to a power of one.

## Main results

* `Canon.MarkedSurface.CurveDiagram.HasNoNullSegment.exists_roots`.
-/

noncomputable section

open Set Function

namespace Canon

/-- Of a pair in one cyclic subgroup, if one is a power of an element without proper roots, the
other is one too. -/
lemma InCyclic.exists_zpow_eq {G : Type*} [Group G] [IsMulTorsionFree G] {a b g : G}
    (h : InCyclic a b) (hb : b ≠ 1) {k : ℤ} (hk : g ^ k = b)
    (hg : ∀ (r : G) (n : ℤ), r ^ n = g → n = 1 ∨ n = -1) : ∃ l : ℤ, g ^ l = a := by
  obtain ⟨c, ⟨i, hi⟩, ⟨j, hj⟩, -⟩ := exists_zpowers_of_mem_zpowers hb h
    ⟨g, Subgroup.mem_zpowers g, k, hk⟩
  simp only at hi hj
  rcases hg c j hj with rfl | rfl
  · exact ⟨i, by rw [← hj, zpow_one, hi]⟩
  · exact ⟨-i, by rw [← hj, ← zpow_mul, neg_one_mul, neg_neg, hi]⟩

namespace MarkedSurface.CurveDiagram

variable {S : MarkedSurface} {D : CurveDiagram S}

variable (D) in
/-- Two loops of the diagram have a common point. -/
def LoopsMeet (i j : Fin D.numCurves) : Prop :=
  D.isArc i = false ∧ D.isArc j = false ∧ ∃ s t, D.curve i s = D.curve j t

/-- When the crossings are cyclic, the points of a curve that lie on another one are points of
meeting loops, or common marked ends of arcs. -/
lemma HasCyclicCrossings.disjoint_component (hcyc : D.HasCyclicCrossings) {i j : Fin D.numCurves}
    (hij : i ≠ j) (h : ¬(D.isArc i = true ∧ D.isArc j = true)) (hm : ¬D.LoopsMeet i j) :
    Disjoint (D.component i) (D.component j) := by
  rw [disjoint_left]
  rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, e⟩
  rcases mem_innerDomain_or_eq_endParam hs with hs' | ⟨hi, b, rfl⟩ <;>
    rcases mem_innerDomain_or_eq_endParam ht with ht' | ⟨hj, b', rfl⟩
  · obtain ⟨hi, hj⟩ := hcyc.1 i j s hs' t ht' e.symm fun h' => hij h'.1
    exact hm ⟨hi, hj, s, t, e.symm⟩
  · exact D.isTransverse.notMem_marked hs' (e ▸ D.isTransverse.end_mem_marked hj b')
  · exact D.isTransverse.notMem_marked ht' (e.symm ▸ D.isTransverse.end_mem_marked hi b)
  · exact h ⟨hi, hj⟩

/-- A self-crossing loop has a chain which does not meet itself. -/
lemma exists_innermost_crossing {i : Fin D.numCurves} (hi : D.isArc i = false)
    (h : ∃ s t, IsLoopCrossing (D.curve i) s t) :
    ∃ s t, IsLoopCrossing (D.curve i) s t ∧ InjOn (D.curve i) (Ico s t) := by
  have hper := D.isTransverse.periodic hi
  have hmem : ∀ r, r ∈ innerDomain (D.isArc i) := fun r => by rw [hi]; trivial
  set F := {p : ℝ × ℝ | p.1 ∈ Ico (0 : ℝ) 1 ∧ p.1 ∈ innerDomain (D.isArc i) ∧
      p.2 ∈ innerDomain (D.isArc i) ∧ IsLoopCrossing (D.curve i) p.1 p.2}
  have hnorm : ∀ {s t}, IsLoopCrossing (D.curve i) s t →
      (s + ((-⌊s⌋ : ℤ) : ℝ), t + ((-⌊s⌋ : ℤ) : ℝ)) ∈ F := fun {s t} h => by
    refine ⟨?_, hmem _, hmem _, h.add_int hper _⟩
    push_cast
    exact ⟨by linarith [Int.floor_le s], by linarith [Int.lt_floor_add_one s]⟩
  obtain ⟨s₀, t₀, h₀⟩ := h
  obtain ⟨⟨s, t⟩, ⟨-, -, -, hst⟩, hmin⟩ :=
    (finite_loopCrossing_params i).exists_minimalFor (fun p : ℝ × ℝ => p.2 - p.1) F
      ⟨_, hnorm h₀⟩
  have hshort : ∀ u v, s ≤ u → u < v → v < t → D.curve i u ≠ D.curve i v := by
    intro u v hu huv hv e
    have hlt : v - u < t - s := by linarith
    have := hmin (hnorm (s := u) (t := v) ⟨huv, by linarith [hst.2.1], e⟩)
      (by simp only; linarith)
    simp only at this
    linarith
  refine ⟨s, t, hst, fun u hu v hv e => ?_⟩
  rcases lt_trichotomy u v with h | h | h
  exacts [absurd e (hshort u v hu.1 h hv.2), h, absurd e.symm (hshort v u hv.1 h hu.2)]

/-- The loop of a diagram without crossings is no proper power. -/
lemma IsCrossingless.eq_one_or_neg_one_of_zpow_eq {G : CurveDiagram S} (hG : G.IsCrossingless)
    {j : Fin G.numCurves} (hj : G.isArc j = false) {x₀ : S.freePoints}
    (hr : RunsIn x₀ (G.curve j) univ) (hne : segmentValue x₀ (G.curve j) 0 1 ≠ 1)
    {a : FundamentalGroup S.freePoints x₀} (ha : IsConj (segmentValue x₀ (G.curve j) 0 1) a)
    (r : FundamentalGroup S.freePoints x₀) (n : ℤ) (hn : r ^ n = a) : n = 1 ∨ n = -1 := by
  obtain ⟨w, hw⟩ := isConj_iff.1 ha
  refine G.eq_one_or_neg_one_of_zpow_eq j hj (fun s t e => (hG j j s (by rw [hj]; trivial) t
    (by rw [hj]; trivial) e).2) x₀ hr hne (w⁻¹ * r * w) n ?_
  have := conj_zpow (i := n) (a := w⁻¹) (b := r)
  rw [inv_inv] at this
  rw [this, hn, ← hw]
  group

/-- A loop is a power of its innermost chain. -/
lemma HasNoNullSegment.exists_simple_root (hns : D.HasNoNullSegment)
    (hcyc : D.HasCyclicCrossings)
    {i : Fin D.numCurves} (hi : D.isArc i = false) {U : Set S.carrier} (hU : IsOpen U)
    (hsub : D.component i ⊆ U) :
    ∃ (G : CurveDiagram S) (j : Fin G.numCurves), G.IsCrossingless ∧ G.isArc j = false ∧
      G.component j ⊆ U ∧ ¬IsNullSegment S.freePoints (G.curve j) 0 1 ∧
      ∀ x₀ : S.freePoints, RunsIn x₀ (G.curve j) univ → RunsIn x₀ (D.curve i) univ ∧
        ∃ k : ℤ, k ≠ 0 ∧
        IsConj (segmentValue x₀ (D.curve i) 0 1) (segmentValue x₀ (G.curve j) 0 1 ^ k) := by
  have hper := D.isTransverse.periodic hi
  have hmem : ∀ r, r ∈ innerDomain (D.isArc i) := fun r => by rw [hi]; trivial
  have hclosed : D.curve i 0 = D.curve i 1 := by simpa using (hper 0).symm
  have hloop := hns i 0 1 one_pos (by norm_num) (hmem 0) (hmem 1)
  by_cases hex : ∃ s t, IsLoopCrossing (D.curve i) s t
  swap
  · refine ⟨D.single i, (0 : Fin 1), fun a b s _ t _ e => ⟨Subsingleton.elim (α := Fin 1) a b, ?_⟩,
      hi, hsub, hloop, fun x₀ hr => ⟨hr, 1, one_ne_zero, by rw [zpow_one]; exact .refl _⟩⟩
    by_contra hne
    refine hex ⟨s, t + ((-⌊t - s⌋ : ℤ) : ℝ), ?_, ?_, ?_⟩
    · push_cast
      rcases eq_or_lt_of_le (Int.floor_le (t - s)) with h | h
      · exact absurd ⟨⌊t - s⌋, by linarith⟩ hne
      · linarith
    · push_cast; linarith [Int.lt_floor_add_one (t - s)]
    · rw [show D.curve i (t + ((-⌊t - s⌋ : ℤ) : ℝ)) = D.curve i t by
        simpa using hper.int_mul (-⌊t - s⌋) t]
      exact e
  obtain ⟨s, t, hst, hinj⟩ := exists_innermost_crossing hi hex
  obtain ⟨G, hn, hG, hGj⟩ := D.exists_chain_loop hi hst hinj hU hsub
  set j : Fin G.numCurves := ⟨0, by omega⟩
  obtain ⟨hj, hGU, hval⟩ := hGj j
  have hjclosed : G.curve j 0 = G.curve j 1 := by
    simpa using (G.isTransverse.periodic hj 0).symm
  have hne : ∀ x₀ : S.freePoints, RunsIn x₀ (D.curve i) univ →
      segmentValue x₀ (G.curve j) 0 1 ≠ 1 := by
    intro x₀ hr e
    have hc := (hval x₀ hr).2
    rw [e, isConj_one_right] at hc
    exact hns i s t hst.1 hst.2.1.le (hmem s) (hmem t)
      ((isNullSegment_iff (hr.mono (subset_univ _)) hst.2.2).2 hc)
  obtain ⟨x₁, hx₁⟩ := D.exists_runsIn (i := i) isPreconnected_univ univ_nonempty (fun r _ => hmem r)
  refine ⟨G, j, hG, hj, hGU, fun hn => hne x₁ hx₁
    (hn.segmentValue_eq_one ((hval x₁ hx₁).1.mono (subset_univ _))), fun x₀ hr => ?_⟩
  have hrD : RunsIn x₀ (D.curve i) univ := D.runsIn_curve isPreconnected_univ (fun r _ => hmem r)
    (t := 0) trivial ((hr.2 0 trivial).2.trans
      ((((hval x₁ hx₁).1.2 0 trivial).2.symm).trans (hx₁.2 0 trivial).2))
  obtain ⟨-, hconj⟩ := hval x₀ hrD
  have := isMulTorsionFree_freePoints S x₀
  set a := segmentValue x₀ (D.curve i) s t
  set b := segmentValue x₀ (D.curve i) t (s + 1)
  have ha : a ≠ 1 := fun e => hne x₀ hrD (isConj_one_left.1 (e ▸ hconj))
  obtain ⟨l, hl⟩ := (hcyc.2.1 i hi s t hst x₀ hrD).symm.exists_zpow_eq ha (zpow_one a)
    (hG.eq_one_or_neg_one_of_zpow_eq hj hr (hne x₀ hrD) hconj)
  have hab : a ^ (1 + l) = segmentValue x₀ (D.curve i) s (s + 1) := by
    rw [zpow_add, zpow_one, hl, segmentValue_mul' hrD]
  refine ⟨hrD, 1 + l, fun e => hloop ((isNullSegment_iff (hrD.mono (subset_univ _)) hclosed).2 ?_),
    ((isConj_segmentValue_period hrD hper s).trans (hab ▸ ?_))⟩
  · have h := isConj_segmentValue_period hrD hper s
    rw [← hab, e, zpow_zero, isConj_one_left] at h
    exact h
  · obtain ⟨w, hw⟩ := isConj_iff.1 hconj
    exact isConj_iff.2 ⟨w⁻¹, by rw [← conj_zpow, ← hw]; congr 1; group⟩

/-- A loop which meets a power of a simple loop is a power of it. -/
lemma HasNoNullSegment.power_of_loopsMeet (hns : D.HasNoNullSegment)
    (hcyc : D.HasCyclicCrossings) {G : CurveDiagram S} {j : Fin G.numCurves}
    (hG : G.IsCrossingless) (hj : G.isArc j = false)
    (hGn : ¬IsNullSegment S.freePoints (G.curve j) 0 1) {a b : Fin D.numCurves}
    (hab : D.LoopsMeet a b) {x₀ : S.freePoints} (hr : RunsIn x₀ (G.curve j) univ)
    (ha : RunsIn x₀ (D.curve a) univ ∧ ∃ k : ℤ, k ≠ 0 ∧
      IsConj (segmentValue x₀ (D.curve a) 0 1) (segmentValue x₀ (G.curve j) 0 1 ^ k)) :
    RunsIn x₀ (D.curve b) univ ∧ ∃ k : ℤ, k ≠ 0 ∧
      IsConj (segmentValue x₀ (D.curve b) 0 1) (segmentValue x₀ (G.curve j) 0 1 ^ k) := by
  by_cases e : a = b
  · exact e ▸ ha
  obtain ⟨hAa, hAb, s, t, hst⟩ := hab
  obtain ⟨hra, k, hk, hconj⟩ := ha
  have hrb : RunsIn x₀ (D.curve b) univ := D.runsIn_curve isPreconnected_univ
    (fun r _ => by rw [hAb]; trivial) (t := t) trivial (by
      convert (hra.2 s trivial).2 using 2
      exact hst.symm)
  have := isMulTorsionFree_freePoints S x₀
  set g := segmentValue x₀ (G.curve j) 0 1 with hgdef
  have hg : g ≠ 1 := fun h1 => hGn ((isNullSegment_iff (hr.mono (subset_univ _))
    (by simpa using (G.isTransverse.periodic hj 0).symm)).2 h1)
  obtain ⟨w, hw⟩ := isConj_iff.1 (((isConj_segmentValue_period hra
    (D.isTransverse.periodic hAa) s).symm.trans hconj).symm)
  set A := segmentValue x₀ (D.curve a) s (s + 1)
  set B := segmentValue x₀ (D.curve b) t (t + 1)
  rw [← conj_zpow] at hw
  have hA : A ≠ 1 := fun h1 => hns a s (s + 1) (lt_add_one s) le_rfl (by rw [hAa]; trivial)
    (by rw [hAa]; trivial) ((isNullSegment_iff (hra.mono (subset_univ _))
      (D.isTransverse.periodic hAa s).symm).2 h1)
  have hcg : IsConj g (w * g * w⁻¹) := isConj_iff.2 ⟨w, rfl⟩
  obtain ⟨l, hl⟩ := (hcyc.2.2 a b e hAa hAb s t hst x₀ hra hrb).symm.exists_zpow_eq hA hw
    (hG.eq_one_or_neg_one_of_zpow_eq hj hr hg hcg)
  have hperb := D.isTransverse.periodic hAb
  refine ⟨hrb, l, fun h0 => hns b t (t + 1) (lt_add_one t) le_rfl (by rw [hAb]; trivial)
      (by rw [hAb]; trivial) ((isNullSegment_iff (hrb.mono (subset_univ _)) (hperb t).symm).2
        (by rw [← hl, h0, zpow_zero])),
    (isConj_segmentValue_period hrb hperb t).trans ?_⟩
  rw [← hl, conj_zpow]
  exact (isConj_iff.2 ⟨w, rfl⟩).symm

/-- **The roots of a diagram with cyclic crossings**: a diagram without crossings with the arcs
and with loops of which the loops are powers. -/
theorem HasNoNullSegment.exists_roots (hns : D.HasNoNullSegment) (hcyc : D.HasCyclicCrossings) :
    ∃ E : CurveDiagram S, E.IsCrossingless ∧ ∀ i, ∃ j, E.isArc j = D.isArc i ∧
      (D.isArc i = true →
        ClassicalSkeinAlgebra.mk (E.single j) = ClassicalSkeinAlgebra.mk (D.single i)) ∧
      (D.isArc i = false → ¬IsNullSegment S.freePoints (E.curve j) 0 1 ∧ ∃ x₀ : S.freePoints,
        RunsIn x₀ (D.curve i) univ ∧ RunsIn x₀ (E.curve j) univ ∧ ∃ k : ℤ, k ≠ 0 ∧
          IsConj (segmentValue x₀ (D.curve i) 0 1) (segmentValue x₀ (E.curve j) 0 1 ^ k)) := by
  classical
  -- one representative of each cluster of meeting loops
  let Q : Setoid (Fin D.numCurves) :=
    ⟨Relation.EqvGen D.LoopsMeet, Relation.EqvGen.is_equivalence _⟩
  let rep : Fin D.numCurves → Fin D.numCurves := fun i => (Quotient.mk Q i).out
  have hrep : ∀ i, Relation.EqvGen D.LoopsMeet (rep i) i := fun i => Quotient.mk_out (s := Q) i
  have hrr : ∀ i, rep (rep i) = rep i := fun i =>
    congrArg Quotient.out (Quotient.sound (s := Q) (hrep i))
  have hkind : ∀ a b, Relation.EqvGen D.LoopsMeet a b →
      (D.isArc a = true → a = b) ∧ (D.isArc b = true → a = b) ∧ D.isArc a = D.isArc b := by
    intro a b h
    induction h with
    | rel a b h => simp [h.1, h.2.1]
    | refl a => simp
    | symm a b _ ih => exact ⟨fun h => (ih.2.1 h).symm, fun h => (ih.1 h).symm, ih.2.2.symm⟩
    | trans a b c _ _ ih ih' =>
      refine ⟨fun h => ?_, fun h => ?_, ih.2.2.trans ih'.2.2⟩
      · obtain rfl := ih.1 h; exact ih'.1 h
      · obtain rfl := ih'.2.1 h; exact ih.2.1 h
  -- disjoint open sets round disjoint curves
  have hsep : ∀ a b, Disjoint (D.component a) (D.component b) →
      SeparatedNhds (D.component a) (D.component b) := fun a b h =>
    SeparatedNhds.of_isCompact_isCompact (isCompact_component a) (isCompact_component b) h
  choose! V W hV hW hVs hWs hVW using hsep
  let U : Fin D.numCurves → Set S.carrier := fun a => ⋂ b,
    if Disjoint (D.component a) (D.component b) then V a b ∩ W b a else univ
  have hUo : ∀ a, IsOpen (U a) := fun a => isOpen_iInter_of_finite fun b => by
    split
    · exact (hV a b ‹_›).inter (hW b a (Disjoint.symm ‹_›))
    · exact isOpen_univ
  have hUs : ∀ a, D.component a ⊆ U a := fun a => subset_iInter fun b => by
    split
    · exact subset_inter (hVs a b ‹_›) (hWs b a (Disjoint.symm ‹_›))
    · exact subset_univ _
  have hUd : ∀ a b, Disjoint (D.component a) (D.component b) → Disjoint (U a) (U b) := by
    intro a b h
    refine (hVW a b h).mono ((iInter_subset _ b).trans ?_) ((iInter_subset _ a).trans ?_)
    · rw [if_pos h]; exact inter_subset_left
    · rw [if_pos h.symm]; exact inter_subset_right
  -- the simple loops
  have hex : ∀ a, ∃ (G : CurveDiagram S) (j : Fin G.numCurves), G.isArc j = D.isArc a ∧
      (G.single j).IsCrossingless ∧ G.component j ⊆ U a ∧
      (D.isArc a = true → G.component j = D.component a ∧ G.curve j = D.curve a) ∧
      (D.isArc a = false → G.IsCrossingless ∧ ¬IsNullSegment S.freePoints (G.curve j) 0 1 ∧
        ∀ x₀ : S.freePoints, RunsIn x₀ (G.curve j) univ → RunsIn x₀ (D.curve a) univ ∧
          ∃ k : ℤ, k ≠ 0 ∧
          IsConj (segmentValue x₀ (D.curve a) 0 1) (segmentValue x₀ (G.curve j) 0 1 ^ k)) := by
    intro a
    cases ha : D.isArc a
    · obtain ⟨G, j, hG, hj, hsub, hn, hv⟩ := hns.exists_simple_root hcyc ha (hUo a) (hUs a)
      exact ⟨G, j, hj, fun p q s hs t ht e => ⟨Subsingleton.elim (α := Fin 1) p q,
        (hG j j s hs t ht e).2⟩, hsub, fun h => by simp at h, fun _ => ⟨hG, hn, hv⟩⟩
    · refine ⟨D, a, ha, fun p q s hs t ht e => ⟨Subsingleton.elim (α := Fin 1) p q, ?_⟩, hUs a,
        fun _ => ⟨rfl, rfl⟩, fun h => by simp at h⟩
      by_contra hne
      simpa [ha] using hcyc.1 a a s hs t ht e fun h => hne h.2
  choose G J hGJ hGc hGU hGarc hGloop using hex
  let e := (Fintype.equivFin {a : Fin D.numCurves // rep a = a}).symm
  let r : _ → Fin D.numCurves := fun p => (e p).1
  have hrinj : ∀ {p q}, r p = r q → p = q := fun h => e.injective (Subtype.ext h)
  have hd : ∀ p q, p ≠ q → ¬(D.isArc (r p) = true ∧ D.isArc (r q) = true) →
      Disjoint ((G (r p)).component (J (r p))) ((G (r q)).component (J (r q))) :=
    fun p q hpq h => by
    refine (hUd _ _ (hcyc.disjoint_component (fun h' => hpq (hrinj h')) h fun hm => ?_)).mono
      (hGU _) (hGU _)
    exact hpq (hrinj ((e p).2.symm.trans ((congrArg Quotient.out
      (Quotient.sound (s := Q) (Relation.EqvGen.rel _ _ hm))).trans (e q).2)))
  -- two curves with a common inner point are one
  have hsame : ∀ p q, ∀ s ∈ innerDomain ((G (r p)).isArc (J (r p))),
      ∀ t ∈ innerDomain ((G (r q)).isArc (J (r q))),
      (G (r p)).curve (J (r p)) s = (G (r q)).curve (J (r q)) t →
      p = q ∧ ∃ k : ℤ, t = s + k := by
    intro p q s hs t ht h
    by_cases hpq : p = q
    · subst hpq
      exact ⟨rfl, (hGc (r p) (0 : Fin 1) (0 : Fin 1) s hs t ht h).2⟩
    by_cases hA : D.isArc (r p) = true ∧ D.isArc (r q) = true
    · rw [hGJ] at hs ht
      rw [(hGarc _ hA.1).2, (hGarc _ hA.2).2] at h
      have := (hcyc.1 _ _ s hs t ht h fun h' => hpq (hrinj h'.1)).1
      simp [hA.1] at this
    · exact absurd ⟨t, innerDomain_subset _ ht, h.symm⟩ (disjoint_left.1 (hd p q hpq hA)
        ⟨s, innerDomain_subset _ hs, rfl⟩)
  have hT : IsTransverseMulticurve S (fun p => (G (r p)).isArc (J (r p)))
      fun p => (G (r p)).curve (J (r p)) := by
    refine ⟨fun p => (G (r p)).isTransverse.1 _, fun p => (G (r p)).isTransverse.2.1 _,
      fun p => (G (r p)).isTransverse.2.2.1 _, fun p => (G (r p)).isTransverse.2.2.2.1 _,
      fun p => (G (r p)).isTransverse.2.2.2.2.1 _,
      fun p q s hs t ht h hne => absurd (hsame p q s hs t ht h) hne,
      fun p q k u hu s hs t ht h _ => .inl (hsame p q u hu s hs h),
      fun p q hp hq a b h hne => ?_⟩
    replace hp : D.isArc (r p) = true := (hGJ _).symm.trans hp
    replace hq : D.isArc (r q) = true := (hGJ _).symm.trans hq
    dsimp only at h ⊢
    rw [(hGarc _ hp).2, (hGarc _ hq).2] at h ⊢
    exact D.isTransverse.2.2.2.2.2.2.2 _ _ hp hq a b h fun h' => hne ⟨hrinj h'.1, h'.2⟩
  refine ⟨⟨_, _, _, hT⟩, hsame, fun i => ?_⟩
  set p := e.symm ⟨rep i, hrr i⟩
  have hp : r p = rep i := by simp [r, p]
  obtain ⟨hA, hA', hAi⟩ := hkind _ _ (hrep i)
  refine ⟨p, (hGJ _).trans (by rw [hp, hAi]), fun hi => ?_, fun hi => ?_⟩
  · have he : r p = i := hp.trans (hA' hi)
    refine ClassicalSkeinAlgebra.mk_eq_of_isIsotopic (IsIsotopic.of_image_eq ?_)
    rw [image_single, image_single]
    show (G (r p)).component (J (r p)) = _
    rw [(hGarc _ (he ▸ hi)).1, he]
  · have hri : D.isArc (r p) = false := by rw [hp, hAi, hi]
    obtain ⟨hGp, hn, hv⟩ := hGloop _ hri
    refine ⟨hn, ?_⟩
    set a := G (r p)
    set b := J (r p)
    obtain ⟨x₀, hx₀⟩ := a.exists_runsIn (i := b) isPreconnected_univ univ_nonempty
      (fun t _ => by rw [hGJ, hri]; trivial)
    have hiff : ∀ u v, Relation.EqvGen D.LoopsMeet u v →
        ((RunsIn x₀ (D.curve u) univ ∧ ∃ k : ℤ, k ≠ 0 ∧
            IsConj (segmentValue x₀ (D.curve u) 0 1) (segmentValue x₀ (a.curve b) 0 1 ^ k)) ↔
          RunsIn x₀ (D.curve v) univ ∧ ∃ k : ℤ, k ≠ 0 ∧
            IsConj (segmentValue x₀ (D.curve v) 0 1) (segmentValue x₀ (a.curve b) 0 1 ^ k)) := by
      intro u v h
      induction h with
      | rel u v h =>
        have hj : a.isArc b = false := (hGJ _).trans hri
        refine ⟨hns.power_of_loopsMeet hcyc hGp hj hn h hx₀,
          hns.power_of_loopsMeet hcyc hGp hj hn ⟨h.2.1, h.1, ?_⟩ hx₀⟩
        obtain ⟨s, t, e⟩ := h.2.2
        exact ⟨t, s, e.symm⟩
      | refl u => exact .rfl
      | symm u v _ ih => exact ih.symm
      | trans u v w _ _ ih ih' => exact ih.trans ih'
    obtain ⟨h1, h2⟩ := (hiff _ _ (hp.symm ▸ hrep i)).1 (hv x₀ hx₀)
    exact ⟨x₀, h1, hx₀, h2⟩

end MarkedSurface.CurveDiagram

end Canon

end
