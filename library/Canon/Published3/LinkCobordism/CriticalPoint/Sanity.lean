/-
Tests for the critical points of the time on link cobordisms.
-/
import Canon.Knot.CobordismCylinder
import Canon.Lemmas.Knot.Cobordism.Isotopy
import Canon.Lemmas.Links3.Knot.CollarSlice
import Canon.Lemmas.Links3.Knot.StandardCritical
import Canon.Published3.LinkCobordism.CriticalPoint
import Canon.Published3.LinkCobordism.Slice

/-!
# Tests for the critical points of the time

* The parametrization does not matter, and the index is unique.
* The cap, the cup and the saddle have one critical point each, of index `0`, `2` and `1`.
* No critical point lies on a level that is a link; the cylinder over a link has none.
-/

namespace Published3.LinkCobordism.Sanity

open scoped Manifold ContDiff Topology
open Knot Filter

noncomputable section

variable {n₀ n₁ n : ℕ} {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
  {S : LinkCobordism L₀ L₁} {p : EuclideanSpace ℝ (Fin 3) × ℝ} {V : Set (ℝ × ℝ)}
  {φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ} {q : ℝ × ℝ}

/-- A point is critical exactly when the derivative of the time vanishes there in one, and so in
every, positive parametrization. -/
theorem isCriticalPoint_iff (h : IsPositiveChart S.carrier S.coframe V φ) (hq : q ∈ V) :
    IsCriticalPoint S (φ q) ↔ fderiv ℝ (fun r => (φ r).2) q = 0 := by
  have h1 := Manifold.isCriticalPoint_iff_fderiv (f := fun r => (φ r).2) (x := q)
  rw [and_iff_right ((h.contDiffAt_time hq).differentiableAt (by simp))] at h1
  rw [← h1]
  exact ⟨fun ⟨W, ξ, hξ, r, hr, hrq, hc⟩ => (h.isCriticalPoint_iff hξ hq hr hrq).1 hc,
    fun hc => ⟨V, φ, h, q, hq, rfl, hc⟩⟩

/-- Critical points lie on the surface. -/
theorem mem_carrier_of_isCriticalPoint (h : IsCriticalPoint S p) : p ∈ S.carrier := by
  obtain ⟨V, φ, hφ, q, hq, rfl, -⟩ := h
  exact hφ.mapsTo hq

/-- A point with an index is a critical point. -/
theorem isCriticalPoint_of_hasMorseIndex {k : ℕ} (h : HasMorseIndex S p k) :
    IsCriticalPoint S p := by
  obtain ⟨V, φ, hφ, q, hq, hp, hc, -⟩ := h
  exact ⟨V, φ, hφ, q, hq, hp, hc.2.1⟩

/-- The index of a critical point is unique. -/
theorem eq_of_hasMorseIndex {k k' : ℕ} (h : HasMorseIndex S p k) (h' : HasMorseIndex S p k') :
    k = k' := by
  obtain ⟨V, φ, hφ, q, hq, hp, hc, rfl⟩ := h
  obtain ⟨W, ξ, hξ, r, hr, hp', hc', rfl⟩ := h'
  exact hξ.morseIndex_eq hφ hr hq (hp.trans hp'.symm) hc'.2.1

/-- The index is at most two. -/
theorem le_two_of_hasMorseIndex {k : ℕ} (h : HasMorseIndex S p k) : k ≤ 2 := by
  obtain ⟨V, φ, hφ, q, hq, hp, hc, rfl⟩ := h
  exact (Manifold.morseIndex_le_finrank _ _).trans (by simp)

/-- No critical point lies on a level that is a link. -/
theorem not_isCriticalPoint_of_isSliceAt {t : ℝ}
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n} (h : IsSliceAt S t L)
    (x : EuclideanSpace ℝ (Fin 3)) : ¬ IsCriticalPoint S (x, t) := by
  intro hc
  obtain ⟨i, s, hs⟩ := Link.mem_carrier.1 ((h.1 x).1 (mem_carrier_of_isCriticalPoint hc))
  obtain ⟨V, φ, hφ, q, hq, hqp, -, hy⟩ := h.2 i s
  rw [← hs, ← hqp, isCriticalPoint_iff hφ hq] at hc
  have h1 : fderiv ℝ (fun r => (φ r).2) q (0, 1) = (fderiv ℝ φ q (0, 1)).2 := by
    rw [fderiv.snd (hφ.differentiableAt hq)]
    rfl
  rw [hc] at h1
  exact hy.ne h1

/-- The time has no critical point on the cylinder over a link. -/
theorem not_isCriticalPoint_cylinder
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    ¬ IsCriticalPoint (LinkCobordism.cylinder L) p :=
  not_isCriticalPoint_of_isSliceAt (L := L) ⟨fun _ => Iff.rfl,
    (LinkCobordism.cylinder_isCollarOn L).exists_isPositiveChart isOpen_univ (Set.mem_univ _)⟩ p.1

/-- The cap has one critical point. -/
theorem isCriticalPoint_capCobordism_iff : IsCriticalPoint capCobordism p ↔ p = (0, 1 / 2) := by
  constructor
  · intro h
    obtain ⟨V, φ, hφ, q, hq, rfl⟩ := capCobordism.exists_chart' p (mem_carrier_of_isCriticalPoint h)
    exact (cap_critical_iff hφ hq).1 ((isCriticalPoint_iff hφ hq).1 h)
  · rintro rfl
    obtain ⟨V, φ, hφ, q, hq, hp⟩ := capCobordism.exists_chart' (0, 1 / 2)
      ((mem_capCobordism_half_iff 0).2 rfl)
    rw [← hp]
    exact (isCriticalPoint_iff hφ hq).2 ((cap_critical_iff hφ hq).2 hp)

/-- The critical point of the cap is a minimum: a circle is born there. -/
theorem hasMorseIndex_capCobordism : HasMorseIndex capCobordism (0, 1 / 2) 0 := by
  obtain ⟨V, φ, hφ, q, hq, hp⟩ := capCobordism.exists_chart' (0, 1 / 2)
    ((mem_capCobordism_half_iff 0).2 rfl)
  have hc := (cap_critical_iff hφ hq).2 hp
  have h := hφ.morseIndex_of_hessian hq (fun x hx => hx.1) hc (by norm_num) (by norm_num)
    (cap_critical_hessian hφ hq hc)
  exact ⟨V, φ, hφ, q, hq, hp, h.1, h.2.trans (by norm_num)⟩

/-- The origin of `ℝ³` lies on the cup at the time `1 / 2`. -/
theorem mem_cupCobordism : ((0 : EuclideanSpace ℝ (Fin 3)), (1 / 2 : ℝ)) ∈ cupCobordism.carrier :=
  (mem_image_capFlip_iff 0 (1 / 2)).2 ⟨rfl, by rw [capProfile_of_le (by norm_num)]; norm_num⟩

/-- The cup has one critical point. -/
theorem isCriticalPoint_cupCobordism_iff : IsCriticalPoint cupCobordism p ↔ p = (0, 1 / 2) := by
  constructor
  · intro h
    obtain ⟨V, φ, hφ, q, hq, rfl⟩ := cupCobordism.exists_chart' p (mem_carrier_of_isCriticalPoint h)
    exact (cup_critical_iff hφ hq).1 ((isCriticalPoint_iff hφ hq).1 h)
  · rintro rfl
    obtain ⟨V, φ, hφ, q, hq, hp⟩ := cupCobordism.exists_chart' (0, 1 / 2) mem_cupCobordism
    rw [← hp]
    exact (isCriticalPoint_iff hφ hq).2 ((cup_critical_iff hφ hq).2 hp)

/-- The critical point of the cup is a maximum: a circle dies there. -/
theorem hasMorseIndex_cupCobordism : HasMorseIndex cupCobordism (0, 1 / 2) 2 := by
  obtain ⟨V, φ, hφ, q, hq, hp⟩ := cupCobordism.exists_chart' (0, 1 / 2) mem_cupCobordism
  have hc := (cup_critical_iff hφ hq).2 hp
  have h := hφ.morseIndex_of_hessian (u := -(1 / 2)) (w := -(1 / 2)) hq
    (fun x hx => ((mem_image_capFlip_iff x.1 x.2).1 hx).1) hc (by norm_num) (by norm_num)
    fun v v' => (cup_critical_hessian hφ hq hc v v').trans (by ring)
  exact ⟨V, φ, hφ, q, hq, hp, h.1, h.2.trans (by norm_num)⟩

/-- The origin of `ℝ³` lies on the saddle at the time `1 / 2`. -/
theorem mem_saddleCobordism :
    ((0 : EuclideanSpace ℝ (Fin 3)), (1 / 2 : ℝ)) ∈ saddleCobordism.carrier := by
  refine ⟨rfl, ?_⟩
  rw [saddleProfile_eq_zero_iff.2 (Or.inr ⟨by norm_num, by rw [saddleTime_half]; norm_num⟩)]
  norm_num

/-- The saddle has one critical point. -/
theorem isCriticalPoint_saddleCobordism_iff :
    IsCriticalPoint saddleCobordism p ↔ p = (0, 1 / 2) := by
  constructor
  · intro h
    obtain ⟨V, φ, hφ, q, hq, rfl⟩ :=
      saddleCobordism.exists_chart' p (mem_carrier_of_isCriticalPoint h)
    exact (saddle_critical_iff hφ hq).1 ((isCriticalPoint_iff hφ hq).1 h)
  · rintro rfl
    obtain ⟨V, φ, hφ, q, hq, hp⟩ := saddleCobordism.exists_chart' (0, 1 / 2) mem_saddleCobordism
    rw [← hp]
    exact (isCriticalPoint_iff hφ hq).2 ((saddle_critical_iff hφ hq).2 hp)

/-- The critical point of the saddle has index one. -/
theorem hasMorseIndex_saddleCobordism : HasMorseIndex saddleCobordism (0, 1 / 2) 1 := by
  obtain ⟨V, φ, hφ, q, hq, hp⟩ := saddleCobordism.exists_chart' (0, 1 / 2) mem_saddleCobordism
  have hc := (saddle_critical_iff hφ hq).2 hp
  have h := hφ.morseIndex_of_hessian hq (fun x hx => hx.1) hc (by norm_num) (by norm_num)
    (saddle_critical_hessian hφ hq hc)
  exact ⟨V, φ, hφ, q, hq, hp, h.1, h.2.trans (by norm_num)⟩

end

end Published3.LinkCobordism.Sanity
