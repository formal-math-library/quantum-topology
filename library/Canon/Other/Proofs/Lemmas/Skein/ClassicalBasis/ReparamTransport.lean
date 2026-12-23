import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.BoxFamily
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.Reparam
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.StrandDirections
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.Union

/-!
# Curves carried between two parametrisations of one image

When two diagrams without crossings have the same points, curves of the shapes of the second give
curves of the shapes of the first with the same points, smooth families give smooth families, and
the second diagram gives the first. General position depends on the points of diagrams only.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface.CurveDiagram

variable {S : MarkedSurface} {A B B' D D' : CurveDiagram S}

/-- General position with a diagram depends on the points only. -/
lemma IsInGeneralPosition.of_image_eq (h : A.IsInGeneralPosition B) (he : B.image = B'.image) :
    A.IsInGeneralPosition B' :=
  IsUnion.isInGeneralPosition (D := h.union) ⟨by rw [h.image_union, he],
    fun x => (h.disjoint_directions x).mono_right
      (directions_subset_of_inter_subset isOpen_univ (mem_univ x)
        (by rw [inter_univ, he]))⟩

/-- Curves of the shapes of `D'` read through changes of parameter. -/
def transport (e : Fin D.numCurves ≃ Fin D'.numCurves) (u : Fin D.numCurves → ℝ → ℝ)
    (c : Fin D'.numCurves → ℝ → S.carrier) : Fin D.numCurves → ℝ → S.carrier :=
  fun i t => c (e i) (u i t)

/-- Changes of parameter that carry one parametrisation of an image to another. -/
theorem IsCrossingless.exists_transport (hD : D.IsCrossingless) (h : D.image = D'.image) :
    ∃ (e : Fin D.numCurves ≃ Fin D'.numCurves) (u : Fin D.numCurves → ℝ → ℝ),
      (∀ i, EqOn (transport e u D'.curve i) (D.curve i) (paramDomain (D.isArc i))) ∧
      (∀ c, D'.IsShapedCurves c →
        ⋃ i, transport e u c i '' paramDomain (D.isArc i) =
          ⋃ j, c j '' paramDomain (D'.isArc j)) ∧
      ∀ F, D'.IsShapedFamily F → D.IsShapedFamily fun s => transport e u (F s) := by
  obtain ⟨e, u, hu⟩ := hD.exists_reparam h
  have hsurj : ∀ i, u i '' paramDomain (D.isArc i) = paramDomain (D.isArc i) := by
    intro i
    obtain ⟨-, hsm, hm, -, -, hne, hper⟩ := hu i
    refine Subset.antisymm hm.image_subset fun y hy => ?_
    cases hi : D.isArc i
    · obtain ⟨d, hd, hud⟩ := hper hi
      rw [hi] at hsm
      have hcont : Continuous (u i) := continuousOn_univ.1 hsm.continuousOn
      have hn : ∀ n : ℕ, u i n = u i 0 + n * d := fun n => by
        induction n with
        | zero => simp
        | succ n ih => push_cast; rw [hud, ih]; ring
      have hneg : ∀ n : ℕ, u i (-n) = u i 0 - n * d := fun n => by
        induction n with
        | zero => simp
        | succ n ih =>
          have := hud (-(n + 1 : ℕ))
          push_cast at this ⊢
          rw [show -((n : ℝ) + 1) + 1 = -n by ring, ih] at this
          linarith
      obtain ⟨n, hn'⟩ := exists_nat_ge |y - u i 0|
      obtain ⟨t, ht⟩ : ∃ t, u i t = y := by
        rcases hd with rfl | rfl
        · exact intermediate_value_univ (-n : ℝ) (n : ℝ) hcont
            ⟨by rw [hneg]; linarith [neg_abs_le (y - u i 0)],
              by rw [hn]; linarith [le_abs_self (y - u i 0)]⟩
        · exact intermediate_value_univ (n : ℝ) (-n : ℝ) hcont
            ⟨by rw [hn]; linarith [neg_abs_le (y - u i 0)],
              by rw [hneg]; linarith [le_abs_self (y - u i 0)]⟩
      exact ⟨t, trivial, ht⟩
    · rw [hi] at hsm hm hne hy
      have hc := hsm.continuousOn
      have hends : ∀ b, u i (endParam b) = 0 ∨ u i (endParam b) = 1 := fun b => by
        rcases mem_innerDomain_or_eq_endParam (hm (endParam_mem_paramDomain b))
          with hin | ⟨-, β, hβ⟩
        · exfalso
          obtain ⟨hea, -, -, -, hval, -, -⟩ := hu i
          rw [← hi] at hin
          have := (D'.isTransverse.notMem_marked (i := e i) (hea ▸ hin))
          rw [hval _ (hi ▸ endParam_mem_paramDomain b)] at this
          exact this (D.isTransverse.end_mem_marked hi b)
        · rw [hβ]; cases β <;> simp [endParam]
      have hne01 : u i 0 ≠ u i 1 := fun h01 => by
        obtain ⟨t, ht, ht0⟩ := exists_deriv_eq_zero zero_lt_one hc h01
        refine hne t (Ioo_subset_Icc_self ht) ?_
        rwa [derivWithin_of_mem_nhds (show paramDomain true ∈ 𝓝 t from Icc_mem_nhds ht.1 ht.2)]
      have h0 := hends false
      have h1 := hends true
      simp only [endParam, Bool.cond_false, Bool.cond_true] at h0 h1
      obtain ⟨ht0, ht1⟩ : (0 : ℝ) ≤ y ∧ y ≤ 1 := hy
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
      · exact absurd (h0.trans h1.symm) hne01
      · exact intermediate_value_Icc zero_le_one hc ⟨h0.le.trans ht0, ht1.trans h1.ge⟩
      · exact intermediate_value_Icc' zero_le_one hc ⟨h1.le.trans ht0, ht1.trans h0.ge⟩
      · exact absurd (h0.trans h1.symm) hne01
  refine ⟨e, u, fun i t ht => (hu i).2.2.2.2.1 t ht, fun c _ => ?_, fun F hF => ?_⟩
  · refine Subset.antisymm (iUnion_subset fun i => ?_) (iUnion_subset fun j => ?_)
    · rintro _ ⟨t, ht, rfl⟩
      exact mem_iUnion.2 ⟨e i, _, by rw [(hu i).1]; exact (hu i).2.2.1 ht, rfl⟩
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨i, rfl⟩ := e.surjective j
      rw [(hu i).1, ← hsurj i] at hy
      obtain ⟨t, ht, rfl⟩ := hy
      exact mem_iUnion.2 ⟨i, t, ht, rfl⟩
  · refine ⟨fun i => ?_, fun s i hi => ?_, fun s p hp => ?_⟩
    · obtain ⟨hea, hsm, hm, -⟩ := hu i
      have := hF.contMDiffOn (e i)
      rw [hea] at this
      exact this.comp (f := fun p : ℝ × ℝ => (p.1, u i p.2))
        (contMDiff_fst.contMDiffOn.prodMk
          ((hsm.contMDiffOn).comp contMDiff_snd.contMDiffOn fun _ hp => hp.2))
        fun p hp => ⟨trivial, hm hp.2⟩
    · obtain ⟨hea, -, -, -, -, -, hper⟩ := hu i
      obtain ⟨d, hd, hud⟩ := hper hi
      intro t
      show F s (e i) (u i (t + 1)) = F s (e i) (u i t)
      have hp := hF.periodic s (e i) (hea.trans hi)
      rw [hud]
      rcases hd with rfl | rfl
      · exact hp _
      · rw [← sub_eq_add_neg]; exact hp.sub_eq _
    · obtain ⟨i, b⟩ := p
      have hi : D.isArc i = true := (Finset.mem_filter.1 hp).2
      obtain ⟨hea, -, hm, hinn, hval, -, -⟩ := hu i
      have hb : endParam b ∈ paramDomain (D.isArc i) := by rw [hi]; exact endParam_mem_paramDomain b
      obtain ⟨-, β, hβ⟩ := (mem_innerDomain_or_eq_endParam (hm hb)).resolve_left fun hin => by
        have := D'.isTransverse.notMem_marked (i := e i) (hea ▸ hin)
        rw [hval _ hb] at this
        exact this (D.isTransverse.end_mem_marked hi b)
      show F s (e i) (u i (endParam b)) = D.curve i (endParam b)
      rw [← hval _ hb, hβ]
      exact hF.end_eq s (e i, β) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hea.trans hi⟩)

end Canon.MarkedSurface.CurveDiagram

end
