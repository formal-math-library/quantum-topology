import Canon.Lemmas.Links2.LinkProjection.TransverseDoublePoint
import Canon.Published2.LinkProjection.Crossings
import Canon.Published2.LinkProjection.TransverseDoublePoint
import Canon.Skein.TangleDiagram
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Transverse double points: tests

* A transverse double point is one of the crossing points `crossings p K`, and it is not on the
  boundary of the surface.
* Two lines over the coordinate axes cross at the origin, and nowhere else.
* A line and a parabola that touch, and three lines over one point, have no transverse double point
  there.
* All double points of a tangle in diagram position are transverse double points of its cores.
-/

namespace Published2.LinkProjection.TransverseDoublePointSanity

open Set
open scoped Manifold ContDiff Topology

section General

variable {E H M E' H' F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] [TopologicalSpace F] [ChartedSpace H' F] {I : ModelWithCorners ℝ E H}
  {J : ModelWithCorners ℝ E' H'} {p : M → F} {K : Set M} {x : F}

/-- A transverse double point lies under two distinct points of the link. -/
theorem mem_crossings (h : IsTransverseDoublePoint I J p K x) : x ∈ crossings p K := by
  obtain ⟨γ, δ, hne, hK, -⟩ := h
  have h1 := hK.symm.subset (mem_insert _ _)
  have h2 := hK.symm.subset (mem_insert_of_mem _ rfl)
  exact ⟨_, h1.1, _, h2.1, hne, h1.2, h2.2⟩

/-- There are exactly two points of the link over a transverse double point. -/
theorem encard_eq_two (h : IsTransverseDoublePoint I J p K x) : (K ∩ p ⁻¹' {x}).encard = 2 := by
  obtain ⟨γ, δ, hne, hK, -⟩ := h
  rw [hK, encard_pair hne]

/-- A transverse double point is not on the boundary. -/
theorem notMem_boundary (h : IsTransverseDoublePoint I J p K x) : x ∉ J.boundary F :=
  fun hx ↦ (J.isInteriorPoint_iff_not_isBoundaryPoint x).1 h.isInteriorPoint hx

end General

section Examples

/-- A line over the first axis, at the height one, and a line over the second axis cross over the
origin. -/
theorem isTransverseDoublePoint_axes :
    IsTransverseDoublePoint 𝓘(ℝ, (ℝ × ℝ) × ℝ) 𝓘(ℝ, ℝ × ℝ) Prod.fst
      {a : (ℝ × ℝ) × ℝ | a.1.2 = 0 ∧ a.2 = 1 ∨ a.1.1 = 0 ∧ a.2 = 0} (0, 0) := by
  refine ⟨fun t ↦ ((t, 0), 1), fun t ↦ ((0, t), 0), by simp, ?_, ?_, ?_, ?_⟩
  · ext ⟨⟨x, y⟩, z⟩
    simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_singleton_iff, mem_insert_iff,
      Prod.mk.injEq]
    grind
  · exact .of_forall fun t ↦ ⟨.inl ⟨rfl, rfl⟩, ContDiffAt.contMDiffAt (by fun_prop)⟩
  · exact .of_forall fun t ↦ ⟨.inr ⟨rfl, rfl⟩, ContDiffAt.contMDiffAt (by fun_prop)⟩
  · have h1 : HasDerivAt (Prod.fst ∘ fun t : ℝ ↦ ((t, (0 : ℝ)), (1 : ℝ))) (1, 0) 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    have h2 : HasDerivAt (Prod.fst ∘ fun t : ℝ ↦ (((0 : ℝ), t), (0 : ℝ))) (0, 1) 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id (0 : ℝ))
    rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv, eq_top_iff]
    rintro ⟨a, b⟩ -
    refine (Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨![a, b], ?_⟩
    rw [Fin.sum_univ_two]
    change a • deriv (Prod.fst ∘ fun t : ℝ ↦ ((t, (0 : ℝ)), (1 : ℝ))) 0 +
      b • deriv (Prod.fst ∘ fun t : ℝ ↦ (((0 : ℝ), t), (0 : ℝ))) 0 = _
    rw [h1.deriv, h2.deriv]
    simp

/-- They cross nowhere else. -/
theorem eq_zero_of_axes {x : ℝ × ℝ}
    (h : IsTransverseDoublePoint 𝓘(ℝ, (ℝ × ℝ) × ℝ) 𝓘(ℝ, ℝ × ℝ) Prod.fst
      {a : (ℝ × ℝ) × ℝ | a.1.2 = 0 ∧ a.2 = 1 ∨ a.1.1 = 0 ∧ a.2 = 0} x) : x = (0, 0) := by
  obtain ⟨⟨a, z⟩, ha, ⟨b, w⟩, hb, hne, rfl, hp⟩ := mem_crossings h
  obtain rfl : b = a := hp
  simp only [mem_ofPred_eq] at ha hb
  simp only [ne_eq, Prod.mk.injEq] at hne
  exact Prod.ext (by grind) (by grind)

/-- A line and, below it, a parabola that touch over the origin have no transverse double point
there. -/
theorem not_isTransverseDoublePoint_parabola :
    ¬ IsTransverseDoublePoint 𝓘(ℝ, (ℝ × ℝ) × ℝ) 𝓘(ℝ, ℝ × ℝ) Prod.fst
      {a : (ℝ × ℝ) × ℝ | a.1.2 = 0 ∧ a.2 = 1 ∨ a.1.2 = a.1.1 ^ 2 ∧ a.2 = 0} (0, 0) := by
  set K := {a : (ℝ × ℝ) × ℝ | a.1.2 = 0 ∧ a.2 = 1 ∨ a.1.2 = a.1.1 ^ 2 ∧ a.2 = 0}
  rintro ⟨γ, δ, -, hK, hγ, hδ, hs⟩
  have key (c : ℝ → (ℝ × ℝ) × ℝ) (h0 : c 0 ∈ K ∩ Prod.fst ⁻¹' {(0, 0)})
      (h : ∀ᶠ t in 𝓝 0, c t ∈ K ∧ ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, (ℝ × ℝ) × ℝ) ∞ c t) :
      (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) (Prod.fst ∘ c) 0 (1 : ℝ)).2 = 0 := by
    have hd : DifferentiableAt ℝ (Prod.fst ∘ c) 0 := differentiableAt_fst.comp 0
      (h.self_of_nhds.2.contDiffAt.differentiableAt (by simp))
    have hmin : IsLocalMin (Prod.snd ∘ Prod.fst ∘ c) 0 := by
      filter_upwards [h] with t ht
      have h1 : (c 0).1.2 = 0 := congrArg Prod.snd h0.2
      change (c 0).1.2 ≤ (c t).1.2
      rw [h1]
      rcases ht.1 with h2 | h2
      · exact h2.1.ge
      · exact h2.1 ▸ sq_nonneg _
    rw [mfderiv_eq_fderiv]
    exact DFunLike.congr_fun (hmin.hasFDerivAt_eq_zero (hasFDerivAt_snd.comp 0 hd.hasFDerivAt)) 1
  have hle : (⊤ : Submodule ℝ (ℝ × ℝ)) ≤ LinearMap.ker (LinearMap.snd ℝ ℝ ℝ) := by
    refine hs.ge.trans (Submodule.span_le.2 ?_)
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact key γ (hK.symm.subset (mem_insert _ _)) hγ
    · exact key δ (hK.symm.subset (mem_insert_of_mem _ rfl)) hδ
  simpa using hle (x := (0, 1)) trivial

/-- Three lines that lie over one point at different heights have no transverse double point
there. -/
theorem not_isTransverseDoublePoint_three :
    ¬ IsTransverseDoublePoint 𝓘(ℝ, (ℝ × ℝ) × ℝ) 𝓘(ℝ, ℝ × ℝ) Prod.fst
      {a : (ℝ × ℝ) × ℝ | a.1.2 = 0 ∧ a.2 = 1 ∨ a.1.1 = 0 ∧ a.2 = 0 ∨ a.1.1 = a.1.2 ∧ a.2 = 2}
      (0, 0) := by
  rintro ⟨γ, δ, -, hK, -⟩
  have h (z : ℝ) (hz : z = 1 ∨ z = 0 ∨ z = 2) : ((0, 0), z) = γ 0 ∨ ((0, 0), z) = δ 0 :=
    hK.subset ⟨by simpa using hz, rfl⟩
  have h0 := h 0 (by simp)
  have h1 := h 1 (by simp)
  have h2 := h 2 (by simp)
  grind

end Examples

section DiagramPosition

open Skein

variable {E H S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace S] [ChartedSpace H S] {n m : ℕ}
  {X : Set S} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

variable (c a) in
/-- The curves in the middle of the bands of a tangle. -/
def core : Fin n ⊕ Fin m → ℝ → S × ℝ :=
  Sum.elim (fun i t ↦ c i (t, 0)) fun j t ↦ a j (t, 0)

variable (c a) in
/-- The tangle without its framing: the union of the cores of its bands. -/
def cores : Set (S × ℝ) := {y | ∃ κ, ∃ t ∈ coreDomain n m κ, core c a κ t = y}

omit [TopologicalSpace S] in
theorem fst_core (κ : Fin n ⊕ Fin m) (t : ℝ) : (core c a κ t).1 = coreShadow c a κ t := by
  cases κ <;> rfl

/-- The velocity of a curve does not change when the curve is read from another time on. -/
theorem mfderiv_shift {f : ℝ → S} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hf : MDifferentiableAt 𝓘(ℝ) I f t) :
    (mfderiv 𝓘(ℝ) I (fun u ↦ f (t + u)) 0 (1 : ℝ) : E) =
      mfderivWithin 𝓘(ℝ) I f (Icc 0 1) t (1 : ℝ) := by
  rw [mfderivWithin_eq_mfderiv (uniqueDiffOn_Icc_zero_one t ht).uniqueMDiffWithinAt hf]
  have h1 : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun u ↦ t + u) 0 (ContinuousLinearMap.id ℝ ℝ) :=
    ((hasFDerivAt_id (0 : ℝ)).const_add t).hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ) I f (t + 0) (mfderiv 𝓘(ℝ) I f t) := by
    rw [add_zero]
    exact hf.hasMFDerivAt
  exact DFunLike.congr_fun (HasMFDerivAt.comp 0 h2 h1).mfderiv (1 : ℝ)

/-- Through every point of the core over the interior of the surface runs a strand. -/
theorem exists_strand (h : IsDiagramPosition I X c a) {κ : Fin n ⊕ Fin m} {t : ℝ}
    (ht : t ∈ coreDomain n m κ) (hb : coreShadow c a κ t ∉ I.boundary S) :
    ∃ γ : ℝ → S × ℝ, γ 0 = core c a κ t ∧
      (∀ᶠ u in 𝓝 0, γ u ∈ cores c a ∧ ContMDiffAt 𝓘(ℝ) (I.prod 𝓘(ℝ)) ∞ γ u) ∧
      (mfderiv 𝓘(ℝ) I (Prod.fst ∘ γ) 0 (1 : ℝ) : E) = coreVelocity I c a κ t := by
  obtain ⟨⟨⟨hc, ha, -, -, hend, -⟩, -⟩, -⟩ := h
  -- a strand is a piece of the core, and it suffices to see that the core is smooth near `t`
  suffices hs : ∀ᶠ u in 𝓝 t, core c a κ u ∈ cores c a ∧
      ContMDiffAt 𝓘(ℝ) (I.prod 𝓘(ℝ)) ∞ (core c a κ) u by
    have hI : t ∈ Icc (0 : ℝ) 1 := by
      cases κ
      · exact Ico_subset_Icc_self ht
      · exact ht
    have hadd : Filter.Tendsto (fun u : ℝ ↦ t + u) (𝓝 0) (𝓝 t) := by
      simpa using (continuous_const_add t).tendsto 0
    refine ⟨fun u ↦ core c a κ (t + u), by simp, ?_, ?_⟩
    · filter_upwards [hadd.eventually hs] with u hu
      exact ⟨hu.1, hu.2.comp u (contDiff_const.add contDiff_id).contMDiff.contMDiffAt⟩
    · have hf : MDifferentiableAt 𝓘(ℝ) I (coreShadow c a κ) t := by
        have h1 := (contMDiffAt_fst.comp t hs.self_of_nhds.2).mdifferentiableAt (by simp)
        exact h1.congr_of_eventuallyEq (.of_forall fun u ↦ (fst_core κ u).symm)
      rw [coreVelocity, ← mfderiv_shift hI hf]
      congr 2
      exact funext fun u ↦ fst_core κ (t + u)
  have hline (u : ℝ) : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun v : ℝ ↦ (v, (0 : ℝ))) u :=
    ContDiffAt.contMDiffAt (by fun_prop)
  rcases κ with i | j
  · refine .of_forall fun u ↦ ⟨?_, ?_⟩
    · obtain ⟨v, hv, e⟩ := Function.Periodic.exists_mem_Ico₀ (f := fun u ↦ c i (u, 0))
        (fun u ↦ hc.2.1 i u 0) one_pos u
      exact ⟨.inl i, v, hv, e.symm⟩
    · exact ContMDiffAt.comp (g := c i) u (hc.1 i).contMDiffAt (hline u)
  · have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by simp
    have hne : ¬ (t = 0 ∨ t = 1) := fun h1 ↦ hb <| by
      have := (hend j (t, 0) ⟨ht, h0⟩).2 h1
      rw [ModelWithCorners.boundary_of_boundaryless_right] at this
      exact this.1
    have ht' : t ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne ht.1 fun e ↦ hne (.inl e.symm), lt_of_le_of_ne ht.2 fun e ↦ hne (.inr e)⟩
    filter_upwards [Ioo_mem_nhds ht'.1 ht'.2] with u hu
    refine ⟨⟨.inr j, u, Ioo_subset_Icc_self hu, rfl⟩, ?_⟩
    have hr : bandRect ∈ 𝓝 ((u, 0) : ℝ × ℝ) :=
      prod_mem_nhds (Icc_mem_nhds hu.1 hu.2) (Icc_mem_nhds (by simp) (by simp))
    exact ContMDiffAt.comp (g := a j) u ((ha j).contMDiffAt hr) (hline u)

/-- **Tangle diagrams**: when a tangle stands in diagram position over a surface, all points under
two distinct points of its cores are transverse double points. -/
theorem isTransverseDoublePoint_of_isDiagramPosition [Fact (Module.finrank ℝ E = 2)]
    (h : IsDiagramPosition I X c a) {x : S} (hx : x ∈ crossings Prod.fst (cores c a)) :
    IsTransverseDoublePoint (I.prod 𝓘(ℝ)) I Prod.fst (cores c a) x := by
  obtain ⟨_, ⟨κ, t, ht, rfl⟩, _, ⟨κ', t', ht', rfl⟩, hne, hx, hx'⟩ := hx
  rw [fst_core] at hx hx'
  subst hx
  have hne' : (κ, t) ≠ (κ', t') := by
    rintro e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact hne rfl
  obtain ⟨hb, hl, h3⟩ := h.2.2.2.2.2 κ κ' t ht t' ht' hne' hx'.symm
  obtain ⟨γ, hγ, hγ', hγv⟩ := exists_strand h ht hb
  obtain ⟨δ, hδ, hδ', hδv⟩ := exists_strand h ht' (hx' ▸ hb)
  refine ⟨γ, δ, by rwa [hγ, hδ], ?_, hγ', hδ', ?_⟩
  · rw [hγ, hδ]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨κ'', t'', ht'', rfl⟩, e⟩
      rw [mem_preimage, mem_singleton_iff, fst_core] at e
      rcases h3 κ'' t'' ht'' e with e | e <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      · exact .inl rfl
      · exact .inr rfl
    · rintro _ (rfl | rfl)
      · exact ⟨⟨κ, t, ht, rfl⟩, fst_core κ t⟩
      · exact ⟨⟨κ', t', ht', rfl⟩, (fst_core κ' t').trans hx'⟩
  · have : FiniteDimensional ℝ E := .of_fact_finrank_eq_two
    rw [hγv, hδv]
    exact hl.span_eq_top_of_card_eq_finrank' (by simp [Fact.out (p := Module.finrank ℝ E = 2)])

end DiagramPosition

end Published2.LinkProjection.TransverseDoublePointSanity
