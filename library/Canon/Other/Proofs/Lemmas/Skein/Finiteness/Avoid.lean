import Canon.Other.Proofs.Lemmas.Skein.LocalModel.GraphModel
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.CollisionTimes
import Canon.Other.Proofs.Skein.SkeinModule.Lift
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Moving links off the spine of a graph model

The spine of a graph model is covered by finitely many smooth periodic curves, so every framed link
is isotopic, inside any neighbourhood of it, to one that avoids the spine. Hence the skein module
is spanned by links that avoid it.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M}

/-- A wave of period one that runs over the interval from `-1` to `1`. -/
lemma exists_cos_two_pi_eq {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    ∃ t, Real.cos (2 * Real.pi * t) = x :=
  ⟨Real.arccos x / (2 * Real.pi), by
    rw [mul_div_cancel₀ _ (by positivity), Real.cos_arccos hx.1 hx.2]⟩

namespace GraphModel

variable (Γ : GraphModel o)

/-- Finitely many smooth curves of period one cover the spine. -/
theorem exists_periodic_cover_spine :
    ∃ (ι : Type) (_ : Fintype ι) (k : ι → ℝ → M), (∀ j, ContMDiff 𝓘(ℝ) I ∞ (k j)) ∧
      (∀ j, Periodic (k j) 1) ∧ Γ.spine ⊆ ⋃ j, range (k j) := by
  set k : Γ.Vertex ⊕ (Γ.Edge × Bool) ⊕ Γ.Edge → ℝ → M := Sum.elim (fun v _ => Γ.ball v 0)
    (Sum.elim
      (fun a t => Γ.ball (Γ.endPoint a)
        ((3 / 2 * (1 - Real.cos (2 * Real.pi * t))) • radialVector (Γ.angle a)))
      fun e t => Γ.tube e (Real.cos (2 * Real.pi * t) •
        EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) with hk
  have hcos : Periodic (fun t : ℝ => Real.cos (2 * Real.pi * t)) 1 := fun t => by
    show Real.cos (2 * Real.pi * (t + 1)) = Real.cos (2 * Real.pi * t)
    rw [show 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi by ring, Real.cos_add_two_pi]
  refine ⟨_, inferInstance, k, ?_, ?_, ?_⟩
  · rintro (v | a | e)
    · exact contMDiff_const
    · exact (Γ.isPositiveEmbedding_ball _).2.1.comp (contMDiff_iff_contDiff.2 (by fun_prop))
    · exact (Γ.isPositiveEmbedding_tube _).2.1.comp (contMDiff_iff_contDiff.2 (by fun_prop))
  · rintro (v | a | e) t
    · rfl
    · simp only [hk, Sum.elim_inr, Sum.elim_inl, hcos t]
    · simp only [hk, Sum.elim_inr, hcos t]
  · rintro x ((hx | hx) | hx)
    · obtain ⟨v, hv⟩ := mem_iUnion.1 hx
      exact mem_iUnion.2 ⟨.inl v, 0, hv.symm⟩
    · obtain ⟨a, r, hr, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨t, ht⟩ := exists_cos_two_pi_eq (x := 1 - 2 / 3 * r)
        ⟨by linarith [hr.2], by linarith [hr.1]⟩
      refine mem_iUnion.2 ⟨.inr (.inl a), t, ?_⟩
      simp only [hk, Sum.elim_inr, Sum.elim_inl, ht]
      congr 2; ring
    · obtain ⟨e, r, hr, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨t, ht⟩ := exists_cos_two_pi_eq hr
      refine mem_iUnion.2 ⟨.inr (.inr e), t, ?_⟩
      simp only [hk, Sum.elim_inr, ht]
      congr 1
      ext i; fin_cases i <;> simp

/-- A framed link is isotopic, inside any neighbourhood of it, to one that avoids the spine. -/
theorem exists_isIsotopic_disjoint_spine [T2Space M] (hE : Module.finrank ℝ E = 3)
    (L : FramedLink I M) {V : Set M} (hV : IsOpen V) (hLV : L.image ⊆ V) :
    ∃ L' : FramedLink I M, L.IsIsotopic L' ∧ L'.image ⊆ V ∧ Disjoint L'.image Γ.spine := by
  obtain ⟨ι, _, k, hk, hper, hcov⟩ := Γ.exists_periodic_cover_spine
  obtain ⟨L', hiso, hL', hd⟩ := exists_isotopic_disjoint hE L hk hper hV hLV
  exact ⟨L', hiso, hL', (disjoint_iUnion_right.2 hd).mono_right hcov⟩

/-- The classes of the links that avoid the spine span the skein module. -/
theorem span_mk_disjoint_spine [T2Space M] (hE : Module.finrank ℝ E = 3) (R : Type*) [CommRing R]
    (A : Rˣ) :
    Submodule.span R (SkeinModule.mk o R A '' {L | Disjoint L.image Γ.spine}) = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  induction x using SkeinModule.induction_on with
  | h0 => exact zero_mem _
  | hadd x y hx hy => exact add_mem (hx trivial) (hy trivial)
  | hmk r L =>
    obtain ⟨L', hiso, -, hd⟩ := Γ.exists_isIsotopic_disjoint_spine hE L isOpen_univ
      (subset_univ _)
    rw [SkeinModule.mk_eq_mk_of_isIsotopic hiso]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨L', hd, rfl⟩)

end GraphModel

end Canon.Skein
