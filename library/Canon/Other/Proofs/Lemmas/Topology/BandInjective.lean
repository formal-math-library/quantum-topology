import Canon.Other.Proofs.Lemmas.Topology.CollaredComplement
import Canon.Other.Proofs.Lemmas.Topology.SurfaceBand

/-!
# What is left off a band of a π₁-injective set

When a set with a band is injective on fundamental groups, so is its complement, as the open band
and the complement meet in two copies of the set. So classes of paths in the core, what is left
off the band of half width one, inject into those of the space.

## Main results

* `Canon.SurfaceBand.injective_map_compl`
* `Canon.SurfaceBand.injective_map_core`
-/

noncomputable section

open Set Function Topology
open scoped unitInterval
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → cls

namespace Canon.SurfaceBand

universe u

variable {M : Type u} [TopologicalSpace M] {A₀ S : Set M} (v : SurfaceBand A₀ S)

include v in
/-- A set with a band is closed. -/
theorem isClosed_surface : IsClosed S := by
  convert v.isClosedEmbedding.isClosedMap _
    (isClosed_eq (continuous_subtype_val.comp continuous_snd) continuous_const :
      IsClosed {q : S × Icc (-2 : ℝ) 2 | (q.2 : ℝ) = 0}) using 1
  refine Subset.antisymm (fun x hx => ⟨(⟨x, hx⟩, ⟨0, by norm_num⟩), rfl, v.band_zero ⟨x, hx⟩⟩) ?_
  rintro _ ⟨q, hq, rfl⟩
  exact (v.band_mem_iff_mem q).2 hq

include v in
/-- The complement of a π₁-injective set with a band is π₁-injective. -/
theorem injective_map_compl
    (hnice : ∀ x : M, ∀ O ∈ 𝓝 x,
      ∃ N : Set M, IsOpen N ∧ x ∈ N ∧ N ⊆ O ∧ SimplyConnectedSpace N)
    (hinj : ∀ x : S, Injective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S, M)) x))
    (x : ↥Sᶜ) :
    Injective (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥Sᶜ, M)) x) := by
  let Ω : Set (S × ℝ) := {q | |q.2| < 2}
  let c : Ω → S × Icc (-2 : ℝ) 2 := fun q => (q.1.1, ⟨q.1.2, abs_le.1 (le_of_lt q.2)⟩)
  have hc : IsEmbedding c := by
    refine IsEmbedding.of_comp (g := fun q : S × Icc (-2 : ℝ) 2 => (q.1, (q.2 : ℝ)))
      (by fun_prop) (by fun_prop) ?_
    exact IsEmbedding.subtypeVal
  refine injective_map_compl_of_collar v.isClosed_surface hnice hinj
    (isOpen_lt continuous_snd.abs continuous_const) (fun s => show |(0 : ℝ)| < 2 by norm_num)
    (fun q hq r hr => ?_) (k := v.band ∘ c) ⟨v.isClosedEmbedding.isEmbedding.comp hc, ?_⟩
    (fun s => v.band_zero s) x
  · show |r * q.2| < 2
    rw [abs_mul, abs_of_nonneg hr.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) hr.2) hq
  · convert v.isOpen_inside using 1
    refine Subset.antisymm (range_subset_iff.2 fun q => ⟨c q, q.2, rfl⟩) ?_
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨⟨(q.1, (q.2 : ℝ)), hq⟩, rfl⟩

/-- Classes of paths in the core inject into those of the space when the set is π₁-injective. -/
theorem injective_map_core
    (hnice : ∀ x : M, ∀ O ∈ 𝓝 x,
      ∃ N : Set M, IsOpen N ∧ x ∈ N ∧ N ⊆ O ∧ SimplyConnectedSpace N)
    (hinj : ∀ x : S, Injective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S, M)) x))
    (x y : v.core) :
    Injective fun γ : Quotient x y =>
      γ.map (⟨Subtype.val, continuous_subtype_val⟩ : C(v.core, M)) := by
  let toC : C(v.core, ↥Sᶜ) :=
    ⟨inclusion v.core_subset_compl, continuous_inclusion _⟩
  let push : C(↥Sᶜ, v.core) := ⟨fun z => ⟨_, v.slide_pushOut_one_mem_core z⟩,
    (v.continuousOn_slide_pushOut.comp_continuous
      (f := fun z : ↥Sᶜ => ((1 : I), (z : M))) (by fun_prop)
      fun z => ⟨mem_univ _, z.2⟩).subtype_mk _⟩
  have hpush : ∀ z, push (toC z) = z := fun z =>
    Subtype.ext (v.slide_pushOut_of_mem_core z.2 1)
  intro p q hpq
  induction p using Path.Homotopic.Quotient.ind with | mk p => ?_
  induction q using Path.Homotopic.Quotient.ind with | mk q => ?_
  -- the loop dies in the complement, hence pushed out in the core
  have hl : cls ((p.trans q.symm).map toC.continuous) = Quotient.refl (toC x) := by
    refine (fundamentalGroup_map_injective_iff _ _).1 (v.injective_map_compl hnice hinj (toC x))
      _ ?_
    show cls ((p.trans q.symm).map continuous_subtype_val) = _
    rw [Path.map_trans, ← Path.map_symm, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm,
      show cls (p.map continuous_subtype_val) = cls (q.map continuous_subtype_val) from hpq,
      Path.Homotopic.Quotient.trans_symm]
    rfl
  have hx : cls (p.trans q.symm) = Quotient.refl x := by
    have h := ((Path.Homotopic.Quotient.exact
      (hl : _ = cls (Path.refl (toC x)))).map push).pathCast (hpush x).symm (hpush x).symm
    rw [← Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.eq]
    convert h using 1
    · exact Path.ext (funext fun t => (hpush _).symm)
    · exact Path.ext (funext fun t => (hpush _).symm)
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at hx
  calc cls p = ((cls p).trans (cls q).symm).trans (cls q) := by simp
    _ = cls q := by rw [hx, Path.Homotopic.Quotient.refl_trans]

end Canon.SurfaceBand
