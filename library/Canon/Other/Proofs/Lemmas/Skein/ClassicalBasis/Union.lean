import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.Components
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.GraphMove
import Canon.Other.Proofs.Lemmas.Skein.LaminationTriangular

/-!
# Unions of diagrams in general position

Diagrams are in general position exactly when they have a transverse union, and then their curves
together are such a union, whose crossings are those of the two diagrams and their common points
away from the marked ones.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface.CurveDiagram

variable {S : MarkedSurface} {A B D : CurveDiagram S}

namespace IsInGeneralPosition

variable (h : A.IsInGeneralPosition B)

include h

lemma image_union : h.union.image = A.image ∪ B.image := by
  ext x
  simp only [mem_union, mem_image]
  constructor
  · rintro ⟨i, t, ht, rfl⟩
    induction i using Fin.addCases with
    | left i => exact .inl ⟨i, t, by simpa [union] using ht, by simp [union]⟩
    | right i => exact .inr ⟨i, t, by simpa [union] using ht, by simp [union]⟩
  · rintro (⟨i, t, ht, rfl⟩ | ⟨i, t, ht, rfl⟩)
    · exact ⟨Fin.castAdd _ i, t, by simpa [union] using ht, by simp [union]⟩
    · exact ⟨Fin.natAdd _ i, t, by simpa [union] using ht, by simp [union]⟩

/-- At an interior point strands of the two diagrams are transverse. -/
lemma linearIndependent {i : Fin A.numCurves} {j : Fin B.numCurves} {s t : ℝ}
    (hs : s ∈ innerDomain (A.isArc i)) (ht : t ∈ innerDomain (B.isArc j))
    (e : A.curve i s = B.curve j t) :
    LinearIndependent ℝ ![curveVelocityWithin S (A.isArc i) (A.curve i) s,
      curveVelocityWithin S (B.isArc j) (B.curve j) t] := by
  have := h.2.2.2.2.2.1 (Fin.castAdd _ i) (Fin.natAdd _ j) s (by simpa using hs) t
    (by simpa using ht) (by simpa using e) fun hh => absurd hh.1 (by
      simp [Fin.ext_iff]; omega)
  simpa using this

/-- Diagrams in general position have no common direction. -/
lemma disjoint_directions (x : S.carrier) : Disjoint (A.directions x) (B.directions x) := by
  rw [disjoint_left]
  rintro u ⟨i, s, hs, rfl, hu⟩ ⟨j, t, ht, e, hu'⟩
  have := (IsStrandDirection.unique (D := h.union) (i := Fin.castAdd _ i) (j := Fin.natAdd _ j)
    (by simpa [IsStrandDirection, union] using hu) (by simpa [IsStrandDirection, union] using hu')
    (by simpa [union] using hs) (by simpa [union] using ht) (by simpa [union] using e.symm)).1
  have := congrArg Fin.val this
  simp at this
  omega

/-- Diagrams in general position have their curves together as union. -/
lemma isUnion : IsUnion A B h.union :=
  ⟨h.image_union, h.disjoint_directions⟩

lemma symm : B.IsInGeneralPosition A := by
  have := IsTransverseMulticurve.comp_injective h (f := fun k => Fin.addCases (fun j =>
      Fin.natAdd A.numCurves j)
    (fun i => Fin.castAdd B.numCurves i) k) fun k l hkl => by
    induction k using Fin.addCases <;> induction l using Fin.addCases <;>
      simp [Fin.ext_iff] at hkl ⊢ <;> omega
  unfold IsInGeneralPosition
  convert this using 1 <;> funext k <;> induction k using Fin.addCases <;> simp

/-- The crossings of a union. -/
lemma crossingPoints_union :
    h.union.crossingPoints =
      A.crossingPoints ∪ B.crossingPoints ∪ (A.image ∩ B.image) \ S.marked := by
  ext x
  constructor
  · rintro ⟨i, j, s, hs, t, ht, hsx, htx, hne⟩
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [union, Fin.append_left] at hs ht hsx htx
        exact .inl (.inl ⟨i, j, s, hs, t, ht, hsx, htx,
          fun ⟨e, k⟩ => hne ⟨congrArg _ e, k⟩⟩)
      | right j =>
        simp only [union, Fin.append_left, Fin.append_right] at hs ht hsx htx
        exact .inr ⟨⟨hsx ▸ apply_mem_image i (innerDomain_subset _ hs),
          htx ▸ apply_mem_image j (innerDomain_subset _ ht)⟩,
          hsx ▸ A.isTransverse.notMem_marked hs⟩
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [union, Fin.append_left, Fin.append_right] at hs ht hsx htx
        exact .inr ⟨⟨htx ▸ apply_mem_image j (innerDomain_subset _ ht),
          hsx ▸ apply_mem_image i (innerDomain_subset _ hs)⟩,
          hsx ▸ B.isTransverse.notMem_marked hs⟩
      | right j =>
        simp only [union, Fin.append_right] at hs ht hsx htx
        exact .inl (.inr ⟨i, j, s, hs, t, ht, hsx, htx,
          fun ⟨e, k⟩ => hne ⟨congrArg _ e, k⟩⟩)
  · rintro ((⟨i, j, s, hs, t, ht, hsx, htx, hne⟩ | ⟨i, j, s, hs, t, ht, hsx, htx, hne⟩) |
      ⟨⟨hA, hB⟩, hm⟩)
    · exact ⟨Fin.castAdd _ i, Fin.castAdd _ j, s, by simpa [union] using hs, t,
        by simpa [union] using ht, by simpa [union] using hsx, by simpa [union] using htx,
        fun ⟨e, k⟩ => hne ⟨Fin.castAdd_injective _ _ e, k⟩⟩
    · exact ⟨Fin.natAdd _ i, Fin.natAdd _ j, s, by simpa [union] using hs, t,
        by simpa [union] using ht, by simpa [union] using hsx, by simpa [union] using htx,
        fun ⟨e, k⟩ => hne ⟨Fin.natAdd_injective _ _ e, k⟩⟩
    · obtain ⟨i, s, hs, rfl⟩ := mem_image.1 hA
      obtain ⟨j, t, ht, e⟩ := mem_image.1 hB
      have hs' := (mem_innerDomain_or_eq_endParam hs).resolve_right fun hh =>
        hm ((A.isTransverse.mem_marked_iff hs).2 hh)
      have ht' := (mem_innerDomain_or_eq_endParam ht).resolve_right fun hh =>
        hm (e ▸ (B.isTransverse.mem_marked_iff ht).2 hh)
      refine ⟨Fin.castAdd _ i, Fin.natAdd _ j, s, by simpa [union] using hs', t,
        by simpa [union] using ht', by simp [union], by simpa [union] using e, fun hh => ?_⟩
      have := congrArg Fin.val hh.1
      simp at this
      omega

end IsInGeneralPosition

/-- The points of a transverse union are those of the curves together. -/
lemma IsUnion.isInGeneralPosition (h : IsUnion A B D) : A.IsInGeneralPosition B := by
  obtain ⟨himg, hdir⟩ := h
  have hA : A.image ⊆ D.image := himg ▸ subset_union_left
  have hB : B.image ⊆ D.image := himg ▸ subset_union_right
  set arc := Fin.append A.isArc B.isArc
  set c := Fin.append A.curve B.curve
  -- a place of one of the two diagrams is parallel to a place of their union
  have hpar : ∀ i, ∀ s ∈ innerDomain (arc i), ∃ k, ∃ u ∈ innerDomain (D.isArc k),
      D.curve k u = c i s ∧ ∃ ρ : ℝ, curveVelocityWithin S (arc i) (c i) s =
        ρ • curveVelocityWithin S (D.isArc k) (D.curve k) u := by
    intro i s hs
    induction i using Fin.addCases with
    | left i => simpa [arc, c] using exists_parallel_of_image_subset hA (by simpa [arc] using hs)
    | right i => simpa [arc, c] using exists_parallel_of_image_subset hB (by simpa [arc] using hs)
  have hmixed : ∀ {X Y : CurveDiagram S}, (∀ x, Disjoint (X.directions x) (Y.directions x)) →
      ∀ {i j} {s t : ℝ}, s ∈ innerDomain (X.isArc i) → t ∈ innerDomain (Y.isArc j) →
      X.curve i s = Y.curve j t → LinearIndependent ℝ
        ![curveVelocityWithin S (X.isArc i) (X.curve i) s,
          curveVelocityWithin S (Y.isArc j) (Y.curve j) t] := by
    intro X Y hd i j s t hs ht e
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    by_contra hne
    have ha : a ≠ 0 := fun ha => by
      refine hne ⟨ha, ?_⟩
      rw [ha, zero_smul, zero_add, smul_eq_zero] at hab
      exact hab.resolve_right (Y.isTransverse.2.2.1 j t (innerDomain_subset _ ht))
    have hb : b ≠ 0 := fun hb => by
      rw [hb, zero_smul, add_zero, smul_eq_zero] at hab
      exact X.isTransverse.2.2.1 i s (innerDomain_subset _ hs) (hab.resolve_left ha)
    have hdirX : ∀ {Z : CurveDiagram S} {k} {r z : ℝ}, z ∈ innerDomain (Z.isArc k) → r ≠ 0 →
        r • curveVelocityWithin S (Z.isArc k) (Z.curve k) z ∈ Z.directions (Z.curve k z) :=
      fun {Z k r z} hz hr => ⟨k, z, innerDomain_subset _ hz, rfl, r, hr, fun hk => by
        rw [hk] at hz
        exact ⟨fun e => absurd hz.1 (by simp [e]), fun e => absurd hz.2 (by simp [e])⟩, rfl⟩
    refine disjoint_left.1 (hd _) (hdirX hs ha) ?_
    rw [e, eq_neg_of_add_eq_zero_left hab, ← neg_smul]
    exact hdirX ht (neg_ne_zero.2 hb)
  have hli : ∀ i j, ∀ s ∈ innerDomain (arc i), ∀ t ∈ innerDomain (arc j), c i s = c j t →
      ¬(i = j ∧ ∃ k : ℤ, t = s + k) → LinearIndependent ℝ
        ![curveVelocityWithin S (arc i) (c i) s, curveVelocityWithin S (arc j) (c j) t] := by
    intro i j s hs t ht e hne
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [arc, c, Fin.append_left] at hs ht e ⊢
        exact A.isTransverse.2.2.2.2.2.1 i j s hs t ht e fun hh => hne ⟨congrArg _ hh.1, hh.2⟩
      | right j =>
        simp only [arc, c, Fin.append_left, Fin.append_right] at hs ht e ⊢
        exact hmixed hdir hs ht e
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [arc, c, Fin.append_left, Fin.append_right] at hs ht e ⊢
        exact hmixed (fun x => (hdir x).symm) hs ht e
      | right j =>
        simp only [arc, c, Fin.append_right] at hs ht e ⊢
        exact B.isTransverse.2.2.2.2.2.1 i j s hs t ht e fun hh => hne ⟨congrArg _ hh.1, hh.2⟩
  have five : ∀ i, (arc i = false → Function.Periodic (c i) 1) ∧
      ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (c i) (paramDomain (arc i)) ∧
      (∀ t ∈ paramDomain (arc i), curveVelocityWithin S (arc i) (c i) t ≠ 0) ∧
      (arc i = true → ∀ b, c i (endParam b) ∈ S.marked ∧
        ((𝓡∂ 2).IsBoundaryPoint (c i (endParam b)) → endVelocity S (c i) b 0 ≠ 0)) ∧
      ∀ t ∈ innerDomain (arc i), (𝓡∂ 2).IsInteriorPoint (c i t) ∧ c i t ∉ S.marked := by
    intro i
    induction i using Fin.addCases with
    | left i =>
      obtain ⟨h₁, h₂, h₃, h₄, h₅, -⟩ := A.isTransverse
      simpa only [arc, c, Fin.append_left] using ⟨h₁ i, h₂ i, h₃ i, h₄ i, h₅ i⟩
    | right i =>
      obtain ⟨h₁, h₂, h₃, h₄, h₅, -⟩ := B.isTransverse
      simpa only [arc, c, Fin.append_right] using ⟨h₁ i, h₂ i, h₃ i, h₄ i, h₅ i⟩
  refine ⟨fun i => (five i).1, fun i => (five i).2.1, fun i => (five i).2.2.1,
    fun i => (five i).2.2.2.1, fun i => (five i).2.2.2.2, hli, ?_, ?_⟩
  · intro i j l r hr s hs t ht hrs hst
    by_contra hcon
    simp only [not_or] at hcon
    obtain ⟨a, u₁, hu₁, e₁, p₁⟩ := hpar i r hr
    obtain ⟨b, u₂, hu₂, e₂, p₂⟩ := hpar j s hs
    obtain ⟨d, u₃, hu₃, e₃, p₃⟩ := hpar l t ht
    rcases D.isTransverse.2.2.2.2.2.2.1 a b d u₁ hu₁ u₂ hu₂ u₃ hu₃ (e₁.trans (hrs.trans e₂.symm))
      (e₂.trans (hst.trans e₃.symm)) with hh | hh | hh
    · exact not_samePlace_of_linearIndependent (hli i j r hr s hs hrs hcon.1) hu₁ hu₂ p₁ p₂ hh
    · exact not_samePlace_of_linearIndependent (hli j l s hs t ht hst hcon.2.1) hu₂ hu₃ p₂ p₃ hh
    · exact not_samePlace_of_linearIndependent (hli i l r hr t ht (hrs.trans hst) hcon.2.2)
        hu₁ hu₃ p₁ p₃ hh
  · intro i j hi hj a b e hne r hr hv
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [Fin.append_left] at hi hj e hv
        exact A.isTransverse.2.2.2.2.2.2.2 i j hi hj a b e
          (fun hh => hne ⟨congrArg _ hh.1, hh.2⟩) r hr hv
      | right j =>
        simp only [Fin.append_left, Fin.append_right] at hi hj e hv
        refine disjoint_left.1 (hdir _) (A.endVelocity_mem_directions hi a one_pos) ?_
        rw [one_smul, hv, e]
        exact B.endVelocity_mem_directions hj b hr
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [Fin.append_left, Fin.append_right] at hi hj e hv
        refine disjoint_left.1 (hdir _) (A.endVelocity_mem_directions hj b hr) ?_
        rw [← hv, ← one_smul ℝ (endVelocity S (B.curve i) a), ← e]
        exact B.endVelocity_mem_directions hi a one_pos
      | right j =>
        simp only [Fin.append_right] at hi hj e hv
        exact B.isTransverse.2.2.2.2.2.2.2 i j hi hj a b e
          (fun hh => hne ⟨congrArg _ hh.1, hh.2⟩) r hr hv

end Canon.MarkedSurface.CurveDiagram

end
