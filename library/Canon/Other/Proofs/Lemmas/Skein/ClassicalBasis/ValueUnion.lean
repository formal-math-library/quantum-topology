import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.Union
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.ValueLemmas

/-!
# The state sum of a union in general position

A crossing of a diagram in general position with a second one lies off the second, so it can be
resolved away from it: an operator that gives the state sum of the union with diagrams without
crossings gives it for all diagrams.
-/

noncomputable section

open Set Filter Metric
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

open CurveDiagram

variable {S : MarkedSurface}

namespace CrossingCalculus

variable (hS : CrossingCalculus S)

include hS

/-- **The state sum of a union with a diagram in general position**: an additive map that gives it
for diagrams without crossings gives it for all diagrams. -/
theorem value_union_eq {A : CurveDiagram S} (T : ClassModule S →+ ClassModule S)
    (hT : ∀ G : CurveDiagram S, G.IsCrossingless → ∀ h : A.IsInGeneralPosition G,
      h.union.value = T G.crossinglessValue) :
    ∀ {X : CurveDiagram S} (h : A.IsInGeneralPosition X), h.union.value = T X.value := by
  suffices key : ∀ n, ∀ X : CurveDiagram S, X.crossingPoints.ncard = n →
      ∀ h : A.IsInGeneralPosition X, h.union.value = T X.value from fun {X} => key _ X rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro X hn h
  rcases X.crossingPoints.eq_empty_or_nonempty with he | ⟨x, hx⟩
  · rw [value_of_isCrossingless (crossingPoints_eq_empty_iff.1 he)]
    exact hT X (crossingPoints_eq_empty_iff.1 he) h
  -- the third strand through a crossing is excluded
  have hxA : x ∉ A.image := by
    intro hxA
    obtain ⟨i, j, s, hs, t, ht, hsx, htx, hne⟩ := hx
    obtain ⟨a, r, hr, hrx⟩ := mem_image.1 hxA
    have hr' := (mem_innerDomain_or_eq_endParam hr).resolve_right fun hh =>
      X.isTransverse.notMem_marked hs (hsx ▸ hrx ▸ (A.isTransverse.mem_marked_iff hr).2 hh)
    have hd : ∀ j, Fin.castAdd X.numCurves a ≠ Fin.natAdd A.numCurves j := fun j e => by
      simp [Fin.ext_iff] at e; omega
    rcases h.2.2.2.2.2.2.1 (Fin.castAdd _ a) (Fin.natAdd _ i) (Fin.natAdd _ j) r
      (by simpa using hr') s (by simpa using hs) t (by simpa using ht)
      (by simpa using hrx.trans hsx.symm) (by simpa using hsx.trans htx.symm) with hh | hh | hh
    · exact hd _ hh.1
    · exact hne ⟨Fin.natAdd_injective _ _ hh.1, hh.2⟩
    · exact hd _ hh.1
  obtain ⟨φ, XA, XB, hX, rfl, hC, hsq, hoff⟩ :=
    hS.exists_resolution_off A.isClosed_image.isCompact hx hxA
  have hoff' : Disjoint (φ '' modelSquare) A.image := hoff.mono_left hsq
  have he : h.union.image ∩ φ '' modelSquare = X.image ∩ φ '' modelSquare := by
    rw [h.image_union, union_inter_distrib_right, inter_comm A.image, hoff'.inter_eq,
      empty_union]
  obtain ⟨DA, DB, hD⟩ := hS.exists_resolution (IsCrossingWindow.congr (D := X) ⟨hX.1, hX.2.1⟩ he)
  have hD0 : φ 0 ∈ h.union.crossingPoints := h.crossingPoints_union ▸ .inl (.inr hx)
  -- the resolutions are the unions with the resolutions
  have hsum : ∀ {Z W : CurveDiagram S} {sh : Set (EuclideanSpace ℝ (Fin 2))},
      Z.crossingPoints.ncard < n →
      Z.image = X.image \ φ '' modelSquare ∪ φ '' (sh ∩ modelSquare) →
      W.image = h.union.image \ φ '' modelSquare ∪ φ '' (sh ∩ modelSquare) →
      W.value = T Z.value := by
    intro Z W sh hlt hZ hW
    have hWu : W.image = A.image ∪ Z.image := by
      rw [hW, hZ, h.image_union, union_sdiff_distrib, hoff'.symm.sdiff_eq_left, union_assoc]
    have hdir : ∀ y, Disjoint (A.directions y) (Z.directions y) := fun y => by
      by_cases hy : y ∈ A.image
      · refine (h.disjoint_directions y).mono_right
          (directions_subset_of_inter_subset hC.isClosed.isOpen_compl
            (fun hyC => disjoint_left.1 hoff hyC hy) ?_)
        rintro z ⟨hz, hzC⟩
        rcases hZ.le hz with hz | hz
        · exact hz.1
        · exact absurd ((image_mono inter_subset_right).trans hsq hz) hzC
      · exact disjoint_left.2 fun u ⟨i, t, ht, e, _⟩ => absurd (e ▸ apply_mem_image i ht) hy
    have hgp : A.IsInGeneralPosition Z := IsUnion.isInGeneralPosition ⟨hWu, hdir⟩
    rw [hS.value_eq_of_image_eq (hWu.trans hgp.image_union.symm)]
    exact ih _ hlt Z rfl hgp
  obtain ⟨hnA, hnB⟩ := hS.ncard_resolution hX hx
  rw [hS.value_eq_add hX hx, hS.value_eq_add hD hD0, map_add,
    hsum (by omega) hX.image_left hD.image_left, hsum (by omega) hX.image_right hD.image_right]

end CrossingCalculus

end Canon.MarkedSurface

end
