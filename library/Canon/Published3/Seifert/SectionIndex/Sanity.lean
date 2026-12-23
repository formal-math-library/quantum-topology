/-
Tests of sections of a Seifert fibration and their indices.
-/
import Canon.Lemmas.Links3.Seifert.LocalSection
import Canon.Lemmas.Manifold3.SeifertFibred.IndexSum
import Canon.Lemmas.Manifold3.SeifertFibred.MirrorTube
import Canon.Manifold3.FibredTube.Sanity
import Canon.Published3.Seifert.EulerNumber
import Canon.Published3.Seifert.SectionIndex

/-!
# Tests of sections and their indices

The index is unique and exists for every section around a fibre.  It vanishes where the section
extends, changes its sign with the orientation and is never zero at an exceptional fibre.  Divided
by the multiplicities, the indices of a section add up to the Euler number.  The running example is
the fibration of the 3-sphere by the orbits of `θ • (u, v) = (θ u, θ² v)`.
-/

namespace Published3.Seifert.SectionIndexSanity

open Manifold3 Set
open scoped Manifold Topology

universe u

variable {M : Type u} [TopologicalSpace M] {S : SeifertFibration M} {s : Quotient S.fibres → M}

/-- A section over a set is one over each subset. -/
theorem isSection_mono {A B : Set (Quotient S.fibres)} (hs : IsSection S B s) (h : A ⊆ B) :
    IsSection S A s :=
  ⟨hs.1.mono h, fun b hb => hs.2 b (h hb)⟩

/-- The image of a section meets each fibre once. -/
theorem existsUnique_mem_image {A : Set (Quotient S.fibres)} (hs : IsSection S A s)
    {b : Quotient S.fibres} (hb : b ∈ A) : ∃! x, x ∈ s '' A ∧ Quotient.mk S.fibres x = b := by
  refine ⟨s b, ⟨mem_image_of_mem s hb, hs.2 b hb⟩, ?_⟩
  rintro _ ⟨⟨a, ha, rfl⟩, rfl⟩
  rw [hs.2 a ha]

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
  {o : Manifold.Orientation (𝓡 3) M} {b : Quotient S.fibres} {d d' : ℤ}

/-- The index is the winding number around the point of the circle coordinate of the section, in any
positive open solid torus over a disc of the base. -/
theorem hasSectionIndex_iff_hasIndex : HasSectionIndex S o s b d ↔ S.HasIndex o s b d := by
  constructor
  · rintro ⟨V, hV, rfl, hs, h⟩
    exact neg_neg d ▸ (hasBoundaryPair_iff_hasIndex hV hs.1 hs.2).1 h
  · intro h
    obtain ⟨V, hV, hb, hsc, hs, hd⟩ := exists_fibredTube_of_hasIndex h
    subst hb
    exact ⟨V, hV, rfl, ⟨hsc, hs⟩, hd⟩

/-- A section has at most one index. -/
theorem hasSectionIndex_unique (h : HasSectionIndex S o s b d) (h' : HasSectionIndex S o s b d') :
    d = d' :=
  (hasSectionIndex_iff_hasIndex.1 h).unique (hasSectionIndex_iff_hasIndex.1 h')

/-- The index as a number is the index. -/
theorem sectionIndex_eq (h : HasSectionIndex S o s b d) : sectionIndex S o s b = d := by
  have h' : ∃ d, HasSectionIndex S o s b d := ⟨d, h⟩
  rw [sectionIndex, dif_pos h']
  exact hasSectionIndex_unique h'.choose_spec h

/-- A section over the other points of a neighbourhood of `b` has an index at `b`. -/
theorem hasSectionIndex_sectionIndex {U : Set (Quotient S.fibres)} (hU : U ∈ 𝓝 b)
    (hs : IsSection S (U \ {b}) s) : HasSectionIndex S o s b (sectionIndex S o s b) := by
  obtain ⟨p, q, φ, j, h, hpos, rfl⟩ := S.exists_positive_chart o b
  obtain ⟨δ, c, -, -, -, -, hd⟩ := h.exists_hasIndex hpos (F := {j 0})
    ⟨finite_singleton _, hs.1, hs.2⟩ hU
  have h' := hasSectionIndex_iff_hasIndex.2 hd
  rwa [sectionIndex_eq h']

/-- Where a section extends its index is zero. -/
theorem sectionIndex_eq_zero {U : Set (Quotient S.fibres)} (hU : U ∈ 𝓝 b) (hs : IsSection S U s) :
    HasSectionIndex S o s b 0 := by
  obtain ⟨p, q, φ, j, h, hpos, rfl⟩ := S.exists_positive_chart o b
  exact hasSectionIndex_iff_hasIndex.2 (h.hasIndex_zero hpos (F := ∅)
    ⟨finite_empty, hs.1.mono sdiff_subset, fun b hb => hs.2 b hb.1⟩ hU (notMem_empty _))

/-- At the core of a fibred solid torus of type `(p, α)` the index `d` satisfies `-d p ≡ 1` modulo
`α`, so it is not zero at an exceptional fibre. -/
theorem hasSectionIndex_modEq (h : HasSectionIndex S o s b d) :
    ∃ V : S.FibredTube, Quotient.mk S.fibres V.centre = b ∧ d * -V.p ≡ 1 [ZMOD (V.α : ℤ)] := by
  obtain ⟨V, -, hb, -, hd⟩ := h
  exact ⟨V, hb, by
    rw [← neg_mul_comm]
    exact (FibredTubeTests.exists_hasBoundaryPair_iff V (-d)).1 ⟨_, hd⟩⟩

/-- Two sections around a fibre that agree there have the same index. -/
theorem hasSectionIndex_congr {s' : Quotient S.fibres → M} (h : HasSectionIndex S o s b d)
    (hs : s' =ᶠ[𝓝[≠] b] s) : HasSectionIndex S o s' b d :=
  hasSectionIndex_iff_hasIndex.2 ((hasSectionIndex_iff_hasIndex.1 h).congr hs)

/-- Reversing the orientation of the 3-manifold changes the sign of the index. -/
theorem hasSectionIndex_neg (h : HasSectionIndex S o s b d) : HasSectionIndex S (-o) s b (-d) := by
  obtain ⟨V, hV, hb, hs, hd⟩ := h
  have hc : V.mirror.centre = V.centre :=
    congrArg V.toFun (Prod.ext rfl inv_one)
  exact ⟨V.mirror, V.isPositive_mirror_iff.2 hV, by rwa [hc], by rwa [V.range_mirror],
    by rw [V.range_mirror]; exact hd.mirror⟩

/-- In the fibration of the 3-sphere some section has the index `1` at a regular fibre and `-1` at
the exceptional fibre, and no other singular points. -/
theorem exists_section_sphere :
    ∃ s, IsSection SphereOneTwo.fibration
        (range fun i => Quotient.mk _ (SphereOneTwo.tubes i).centre)ᶜ s ∧
      sectionIndex _ (Manifold.sphereOrientation 3) s
        (Quotient.mk _ (SphereOneTwo.tubes 0).centre) = 1 ∧
      sectionIndex _ (Manifold.sphereOrientation 3) s
        (Quotient.mk _ (SphereOneTwo.tubes 1).centre) = -1 := by
  obtain ⟨s, hs, h0, h1⟩ := exists_hasIndex_sphere
  exact ⟨s, ⟨compl_eq_univ_sdiff _ ▸ hs.continuousOn, fun b hb => hs.fibreMk_eq b ⟨trivial, hb⟩⟩,
    sectionIndex_eq (hasSectionIndex_iff_hasIndex.2 h0),
    sectionIndex_eq (hasSectionIndex_iff_hasIndex.2 h1)⟩

/-- The fibration of a closed oriented 3-manifold with the Seifert invariants `I` has a section off
the cores of finitely many fibred solid tori whose indices, divided by the multiplicities, add up to
the Euler number. -/
theorem exists_sum_eq_symbolEulerNumber [CompactSpace M] {I : SeifertSymbol}
    (hI : S.HasInvariants o I) :
    ∃ (r : ℕ) (V : Fin (r + 1) → S.FibredTube) (s : Quotient S.fibres → M),
      IsSection S (range fun i => Quotient.mk S.fibres (V i).centre)ᶜ s ∧
      ∑ i, (sectionIndex S o s (Quotient.mk S.fibres (V i).centre) : ℚ) / (V i).α =
        symbolEulerNumber I := by
  obtain ⟨-, r, V, σ, β, hV, hpos, hσ, hβ, hb, hp⟩ := hI
  obtain ⟨s, hs, hd⟩ :=
    SeifertFibration.exists_isSectionOn_of_isSectionOff hV.1 hpos hσ hβ
  refine ⟨r, V, s, ⟨compl_eq_univ_sdiff _ ▸ hs.continuousOn, fun b hb =>
    hs.fibreMk_eq b ⟨trivial, hb⟩⟩, ?_⟩
  have h i : sectionIndex S o s (Quotient.mk S.fibres (V i).centre) = -β i :=
    sectionIndex_eq (hasSectionIndex_iff_hasIndex.2 (hd i))
  have hsum : symbolEulerNumber I = -(β 0 + ∑ i : Fin r, (β i.succ : ℚ) / (V i.succ).α) := by
    rw [symbolEulerNumber, hb, hp, Multiset.map_map]
    rfl
  rw [hsum, Fin.sum_univ_succ, hV.2.1]
  simp [h, neg_div, add_comm]

end Published3.Seifert.SectionIndexSanity
