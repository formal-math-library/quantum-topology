import Canon.Other.Proofs.Lemmas.Skein.LaminationNumbering
import Canon.Other.Proofs.Lemmas.Skein.MarkedEndSeparation
import Canon.Other.Proofs.Lemmas.Skein.MarkedIsotopy
import Canon.Other.Proofs.Skein.Marked.Lamination
import Mathlib.Data.Nat.Nth

/-!
# Crossings, trivial curves and the value of a crossingless diagram

The crossings of a curve diagram are finite in number. A curve of a diagram may bound an embedded
disc with a given number of marked points inside; the value of a diagram without crossings is its
class after removal of the loops that bound discs with at most one marked point, times the
factors `-2` and `2` of these loops, and zero when an arc bounds a disc without marked points.
-/

noncomputable section

open Set Metric Filter
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

variable (S) in
/-- Isotopy classes of curve diagrams. -/
abbrev DiagramClass : Type := Quot (CurveDiagram.IsIsotopic (S := S))

variable (S) in
/-- Formal sums of isotopy classes of curve diagrams. -/
abbrev ClassModule : Type := DiagramClass S →₀ ℤ

namespace CurveDiagram

variable (D : CurveDiagram S)

/-- The points of the interior parts of the curves through which two strands run. -/
def crossingPoints : Set S.carrier :=
  {x | ∃ i j, ∃ s ∈ innerDomain (D.isArc i), ∃ t ∈ innerDomain (D.isArc j),
    D.curve i s = x ∧ D.curve j t = x ∧ ¬(i = j ∧ ∃ k : ℤ, t = s + k)}

/-- A planar window in whose square the diagram is the crossing of the two axes. -/
def IsCrossingWindow (φ : EuclideanSpace ℝ (Fin 2) → S.carrier) : Prop :=
  IsPlanarWindow S φ ∧ D.image ∩ φ '' modelSquare = φ '' (crossingShape ∩ modelSquare)

variable {D}

lemma crossingPoints_eq_empty_iff : D.crossingPoints = ∅ ↔ D.IsCrossingless := by
  refine ⟨fun h i j s hs t ht e => ?_, fun h => eq_empty_iff_forall_notMem.2 ?_⟩
  · by_contra hne
    exact (eq_empty_iff_forall_notMem.1 h) _ ⟨i, j, s, hs, t, ht, rfl, e.symm, hne⟩
  · rintro x ⟨i, j, s, hs, t, ht, hi, hj, hne⟩
    exact hne (h i j s hs t ht (hi.trans hj.symm))

/-- Every parameter of a curve has a translate in the unit interval at which the curve has the
same point, and which is interior if the first one is. -/
lemma exists_unit_translate (i : Fin D.numCurves) {t : ℝ} (ht : t ∈ innerDomain (D.isArc i)) :
    ∃ k : ℤ, t + k ∈ Icc (0 : ℝ) 1 ∧ t + k ∈ innerDomain (D.isArc i) ∧
      D.curve i (t + k) = D.curve i t := by
  cases hi : D.isArc i
  · refine ⟨-⌊t⌋, ⟨?_, ?_⟩, trivial, by simpa using (D.isTransverse.periodic hi).int_mul (-⌊t⌋) t⟩
    · push_cast; linarith [Int.floor_le t]
    · push_cast; linarith [Int.lt_floor_add_one t]
  · rw [hi] at ht
    exact ⟨0, by simpa using Ioo_subset_Icc_self ht, by simpa using ht, by simp⟩

/-- A curve is injective near each parameter of its interior part. -/
lemma exists_injOn_nhds (i : Fin D.numCurves) {s : ℝ} (hs : s ∈ innerDomain (D.isArc i)) :
    ∃ U ∈ 𝓝 s, InjOn (D.curve i) U := by
  have hP : paramDomain (D.isArc i) ∈ 𝓝 s :=
    mem_of_superset ((isOpen_innerDomain _).mem_nhds hs) (innerDomain_subset _)
  have hc := (D.isTransverse.contMDiffOn i).contMDiffAt hP
  set κ := extChartAt (𝓡∂ 2) (D.curve i s)
  have hκ : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ κ (D.curve i s) :=
    contMDiffAt_extChartAt
  have hg : ContDiffAt ℝ ∞ (κ ∘ D.curve i) s := contMDiffAt_iff_contDiffAt.1 (hκ.comp s hc)
  have hd : HasDerivWithinAt (κ ∘ D.curve i) (deriv (κ ∘ D.curve i) s) (paramDomain (D.isArc i))
      s :=
    (hg.differentiableAt (by simp)).hasDerivAt.hasDerivWithinAt
  have hv : deriv (κ ∘ D.curve i) s ≠ 0 := by
    rw [← curveVelocityWithin_eq (innerDomain_subset _ hs)
      ((D.isTransverse.continuousOn i) s (innerDomain_subset _ hs)) hd]
    exact D.isTransverse.2.2.1 i s (innerDomain_subset _ hs)
  obtain ⟨m, hm⟩ : ∃ m, deriv (κ ∘ D.curve i) s m ≠ 0 :=
    not_forall.1 fun h => hv (by ext m; simpa using h m)
  have hstr := (hg.hasStrictFDerivAt (by simp)).hasStrictDerivAt
  rw [fderiv_apply_one_eq_deriv] at hstr
  have hm' : HasStrictDerivAt (fun u => (κ ∘ D.curve i) u m) (deriv (κ ∘ D.curve i) s m) s :=
    (EuclideanSpace.proj (𝕜 := ℝ) m).hasStrictFDerivAt.comp_hasStrictDerivAt s hstr
  let e := (hm'.hasStrictFDerivAt_equiv hm).toOpenPartialHomeomorph _
  refine ⟨e.source, e.open_source.mem_nhds
    (hm'.hasStrictFDerivAt_equiv hm).mem_toOpenPartialHomeomorph_source, fun a ha b hb h => ?_⟩
  exact e.injOn ha hb (show (κ ∘ D.curve i) a m = (κ ∘ D.curve i) b m by simp [h])

/-- Two parameters of different places of a diagram at which it has one point do not accumulate. -/
lemma eventually_eq_limit {i j : Fin D.numCurves} {σ τ : ℕ → ℝ}
    (h : ∀ n, σ n ∈ Icc (0 : ℝ) 1 ∧ σ n ∈ innerDomain (D.isArc i) ∧ τ n ∈ Icc (0 : ℝ) 1 ∧
      τ n ∈ innerDomain (D.isArc j) ∧ D.curve i (σ n) = D.curve j (τ n) ∧
      ¬(i = j ∧ ∃ k : ℤ, τ n = σ n + k))
    {s t : ℝ} (hσ : Tendsto σ atTop (𝓝 s)) (hτ : Tendsto τ atTop (𝓝 t)) :
    ∀ᶠ n in atTop, σ n = s ∧ τ n = t := by
  suffices key : ∀ {i j : Fin D.numCurves} {σ τ : ℕ → ℝ} {s t : ℝ},
      (∀ n, σ n ∈ Icc (0 : ℝ) 1 ∧ σ n ∈ innerDomain (D.isArc i) ∧ τ n ∈ Icc (0 : ℝ) 1 ∧
        τ n ∈ innerDomain (D.isArc j) ∧ D.curve i (σ n) = D.curve j (τ n) ∧
        ¬(i = j ∧ ∃ k : ℤ, τ n = σ n + k)) →
      Tendsto σ atTop (𝓝 s) → Tendsto τ atTop (𝓝 t) → ∀ᶠ n in atTop, σ n = s by
    refine (key h hσ hτ).and (key (i := j) (j := i) (fun n => ?_) hτ hσ)
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h n
    exact ⟨h3, h4, h1, h2, h5.symm, fun ⟨e, k, hk⟩ => h6 ⟨e.symm, -k, by push_cast; linarith⟩⟩
  intro i j σ τ s t h hσ hτ
  by_contra hcon
  obtain ⟨ψ, hψ, hne⟩ := extraction_of_frequently_atTop (not_eventually.1 hcon)
  have hσ' := hσ.comp hψ.tendsto_atTop
  have hτ' := hτ.comp hψ.tendsto_atTop
  have hsI : s ∈ Icc (0 : ℝ) 1 := isClosed_Icc.mem_of_tendsto hσ' (.of_forall fun n => (h _).1)
  have htI : t ∈ Icc (0 : ℝ) 1 := isClosed_Icc.mem_of_tendsto hτ' (.of_forall fun n => (h _).2.2.1)
  obtain ⟨hx, ρ, hρ, hv, -, -⟩ := (D.isRegularPath i).exists_smul_velocity (D.isRegularPath j)
    (fun n => (h (ψ n)).1) (fun n => (h (ψ n)).2.2.1) hne hσ' hτ' fun n => (h (ψ n)).2.2.2.2.1
  rcases mem_innerDomain_or_eq_endParam (D.Icc_subset_paramDomain i hsI) with hsi | ⟨hi, b, rfl⟩
  · have htj : t ∈ innerDomain (D.isArc j) := by
      refine (mem_innerDomain_or_eq_endParam (D.Icc_subset_paramDomain j htI)).resolve_right ?_
      rintro ⟨hj, c, rfl⟩
      exact D.isTransverse.notMem_marked hsi (hx ▸ D.isTransverse.end_mem_marked hj c)
    rw [D.curveVelocityWithin_true i hsI, D.curveVelocityWithin_true j htI] at hv
    by_cases hp : i = j ∧ ∃ k : ℤ, t = s + k
    · obtain ⟨rfl, k, hk⟩ := hp
      obtain ⟨U, hU, hinj⟩ := exists_injOn_nhds i hsi
      have hτk : Tendsto (fun n => τ (ψ n) - k) atTop (𝓝 s) := by
        simpa [hk] using hτ'.sub_const (k : ℝ)
      obtain ⟨n, hn₁, hn₂⟩ := ((hσ'.eventually_mem hU).and (hτk.eventually_mem hU)).exists
      have he : D.curve i (τ (ψ n) - k) = D.curve i (τ (ψ n)) := by
        cases hA : D.isArc i
        · simpa [sub_eq_add_neg] using (D.isTransverse.periodic hA).int_mul (-k) (τ (ψ n))
        · rw [hA] at hsi htj
          have h1 : ((k : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [hsi.1, htj.2]
          have h2 : (((-1) : ℤ) : ℝ) < k := by push_cast; linarith [hsi.2, htj.1]
          rw [Int.cast_lt] at h1 h2
          obtain rfl : k = 0 := by omega
          simp
      have := hinj hn₁ hn₂ ((h (ψ n)).2.2.2.2.1.trans he.symm)
      exact (h (ψ n)).2.2.2.2.2 ⟨rfl, k, by simp only [Function.comp_apply] at this ⊢; linarith⟩
    · have hli := D.isTransverse.2.2.2.2.2.1 i j s hsi t htj hx hp
      rw [hv] at hli
      exact one_ne_zero (LinearIndependent.pair_iff.1 hli 1 (-ρ)
        (by rw [one_smul, neg_smul, add_neg_cancel])).1
  · have := (tendsto_nhdsWithin_iff.2 ⟨hσ', .of_forall fun n =>
      (⟨(h (ψ n)).1, hne n⟩ : σ (ψ n) ∈ Icc (0 : ℝ) 1 \ {endParam b})⟩).eventually
      (D.eventually_eq_of_curve_eq hi b)
    obtain ⟨n, hn⟩ := this.exists
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h (ψ n)
    obtain ⟨e1, e2⟩ := hn j _ (D.Icc_subset_paramDomain j h3) h5
    exact h6 ⟨e1.symm, 0, by simpa using e2⟩

/-- A diagram has finitely many crossings. -/
theorem finite_crossingPoints (D : CurveDiagram S) : D.crossingPoints.Finite := by
  classical
  let Q : Set ((Fin D.numCurves × ℝ) × (Fin D.numCurves × ℝ)) :=
    {p | p.1.2 ∈ Icc (0 : ℝ) 1 ∧ p.1.2 ∈ innerDomain (D.isArc p.1.1) ∧ p.2.2 ∈ Icc (0 : ℝ) 1 ∧
      p.2.2 ∈ innerDomain (D.isArc p.2.1) ∧ D.curve p.1.1 p.1.2 = D.curve p.2.1 p.2.2 ∧
      ¬(p.1.1 = p.2.1 ∧ ∃ k : ℤ, p.2.2 = p.1.2 + k)}
  suffices hQ : Q.Finite by
    refine (hQ.image fun p => D.curve p.1.1 p.1.2).subset ?_
    rintro x ⟨i, j, s, hs, t, ht, rfl, hjt, hne⟩
    obtain ⟨k, hk, hk', ek⟩ := exists_unit_translate i hs
    obtain ⟨l, hl, hl', el⟩ := exists_unit_translate j ht
    refine ⟨((i, s + k), (j, t + l)), ⟨hk, hk', hl, hl', ?_, ?_⟩, ek⟩
    · rw [ek, el, hjt]
    · rintro ⟨(e : i = j), m, (hm : t + l = s + k + m)⟩
      subst e
      exact hne ⟨rfl, k + m - l, by push_cast; linarith⟩
  by_contra hinf
  have : Infinite Q := Set.infinite_coe_iff.2 hinf
  let f : ℕ ↪ Q := Infinite.natEmbedding Q
  obtain ⟨⟨i, j⟩, hij⟩ := Finite.exists_infinite_fiber fun n : ℕ =>
    (((f n).1.1.1, (f n).1.2.1) : Fin D.numCurves × Fin D.numCurves)
  set N := Nat.nth fun n => ((f n).1.1.1, (f n).1.2.1) = (i, j)
  have hN : ∀ n, ((f (N n)).1.1.1, (f (N n)).1.2.1) = (i, j) :=
    Nat.nth_mem_of_infinite (Set.infinite_coe_iff.1 hij)
  have hNinj : Function.Injective N := Nat.nth_injective (Set.infinite_coe_iff.1 hij)
  set σ := fun n => (f (N n)).1.1.2
  set τ := fun n => (f (N n)).1.2.2
  have hmem : ∀ n, σ n ∈ Icc (0 : ℝ) 1 ∧ σ n ∈ innerDomain (D.isArc i) ∧ τ n ∈ Icc (0 : ℝ) 1 ∧
      τ n ∈ innerDomain (D.isArc j) ∧ D.curve i (σ n) = D.curve j (τ n) ∧
      ¬(i = j ∧ ∃ k : ℤ, τ n = σ n + k) := fun n => by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := (f (N n)).2
    obtain ⟨ei, ej⟩ := Prod.mk.inj (hN n)
    rw [ei] at h2 h5 h6; rw [ej] at h4 h5 h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  have hinj : Function.Injective fun n => (σ n, τ n) := fun a b h => hNinj (f.injective
    (Subtype.ext (Prod.ext (Prod.ext ((Prod.mk.inj ((hN a).trans (hN b).symm)).1)
      (Prod.mk.inj h).1) (Prod.ext ((Prod.mk.inj ((hN a).trans (hN b).symm)).2)
      (Prod.mk.inj h).2))))
  obtain ⟨⟨s, t⟩, -, ψ, hψ, hlim⟩ :=
    (isCompact_Icc.prod isCompact_Icc).tendsto_subseq (x := fun n => (σ n, τ n))
      fun n => ⟨(hmem n).1, (hmem n).2.2.1⟩
  have hσ : Tendsto (fun n => σ (ψ n)) atTop (𝓝 s) := (continuous_fst.tendsto _).comp hlim
  have hτ : Tendsto (fun n => τ (ψ n)) atTop (𝓝 t) := (continuous_snd.tendsto _).comp hlim
  -- the strands meet only transversally at the limit, so the parameters are eventually constant
  have hev : ∀ᶠ n in atTop, (σ (ψ n) = s ∧ τ (ψ n) = t) :=
    eventually_eq_limit (fun n => hmem (ψ n)) hσ hτ
  obtain ⟨n, hn⟩ := eventually_atTop.1 hev
  have h1 := hn n le_rfl
  have h2 := hn (n + 1) (n.le_succ)
  have := hψ.injective (hinj (Prod.ext (h1.1.trans h2.1.symm) (h1.2.trans h2.2.symm)))
  omega

variable (D)

/-- The curve `i` is the boundary of an embedded disc with `k` marked points inside. -/
def BoundsDisc (i : Fin D.numCurves) (k : ℕ) : Prop :=
  ∃ f : closedBall (0 : ℂ) 1 → S.carrier, Topology.IsEmbedding f ∧
    f '' {z | ‖(z : ℂ)‖ = 1} = D.component i ∧
    (f '' {z | ‖(z : ℂ)‖ < 1} ∩ S.marked).ncard = k

/-- The curve `i` is a loop bounding a disc with at most one marked point inside. -/
def IsTrivialLoop (i : Fin D.numCurves) : Prop :=
  D.isArc i = false ∧ (D.BoundsDisc i 0 ∨ D.BoundsDisc i 1)

open Classical in
/-- The factor of a curve: zero for an arc that bounds a disc without marked points, `-2` for a
loop around an empty disc, `2` for a loop around one puncture and one otherwise. -/
def curveFactor (i : Fin D.numCurves) : ℤ :=
  if D.isArc i = true then if D.BoundsDisc i 0 then 0 else 1
  else if D.BoundsDisc i 0 then -2 else if D.BoundsDisc i 1 then 2 else 1

open Classical in
/-- The diagram without its trivial loops. -/
def withoutTrivialLoops : CurveDiagram S :=
  D.select ((Finset.univ.filter fun i => ¬D.IsTrivialLoop i).orderEmbOfFin rfl)
    (RelEmbedding.injective _)

/-- The value of a diagram without crossings. -/
def crossinglessValue : ClassModule S :=
  Finsupp.single (Quot.mk _ D.withoutTrivialLoops) (∏ i, D.curveFactor i)

end CurveDiagram

end Canon.MarkedSurface

end
