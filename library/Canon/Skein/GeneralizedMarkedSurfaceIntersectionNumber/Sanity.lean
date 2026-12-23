import Canon.Lemmas.Manifold.MobiusBand
import Canon.Lemmas.Manifold.SquareFamilies
import Canon.Lemmas.MarkedSurface.HalfPlaneParabolaArcs
import Canon.Lemmas.MarkedSurface.HalfPlaneTangentArc
import Canon.Manifold.Models.ClosedBallArcs
import Canon.Skein.GeneralizedMarkedSurfaceBoundaryArc
import Canon.Skein.GeneralizedMarkedSurfaceIntersectionNumber
import Canon.Skein.GeneralizedMarkedSurfacePLink.Sanity

/-!
# Tests for `Skein.PointedSurface.geometricIntersectionNumber`

* `P`-isotopy: `P`-isotopic maps are `P`-links; on `P`-links the relation is reflexive, symmetric
  and transitive, so the `P`-isotopy classes are the classes of an equivalence relation; the
  images of the boundary points of the source do not move.
* Properties of `µ`: it is a lower bound for the number of internal common points of every
  transverse pair in the two classes, and the greatest one; `µ(α, β) = µ(β, α)`; the value
  depends only on the `P`-isotopy classes; when it is not `⊤` it is a natural number which is
  attained by a transverse pair, a minimum as in the source; it is `0` exactly when the two
  links can be moved off each other away from `P`; it is `⊤` when one of the maps is not a
  `P`-link; it does not change when a link is composed with a diffeomorphism of sources, so it
  depends on the images of the links only, and not on the direction of an arc.
* Link with `Skein.PointedSurface.IsBoundaryArc`: a boundary arc has the same
  intersection numbers as some `P`-arc in the boundary.
* Example on a compact surface, the bigon: in the closed disc with the marked points `west` and
  `east`, the upper half of the boundary circle and the diameter have `µ = 0`.
* Examples in the closed half-plane with four marked points on the boundary line: two arcs with
  linked ends have `µ = 1`, and cannot be moved off each other; two arcs which cross, but whose
  ends are not linked, have `µ = 0`; two arcs with a common end and no other common point have
  `µ = 0`, the marked point is not counted; an arc has `µ = 0` with itself; a `P`-knot and a
  `P`-arc which do not meet have `µ = 0`.
* Non-example: a constant map has `µ = ⊤` with every map.
-/

namespace Skein.PointedSurface.IntersectionNumberSanity

open Manifold Set Topology
open scoped Manifold ContDiff

section Properties

variable {F : Type*} [TopologicalSpace F] [T2Space F] [SecondCountableTopology F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
  {S : PointedSurface F}
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {C : Type*} [TopologicalSpace C] [T2Space C] [CompactSpace C]
  [ChartedSpace H C] [IsManifold J ∞ C]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {K : ModelWithCorners ℝ E' H'} {D : Type*} [TopologicalSpace D] [T2Space D] [CompactSpace D]
  [ChartedSpace H' D] [IsManifold K ∞ D]
  {α α' α'' : C → F} {β β' : D → F}

/-- `P`-isotopic maps are `P`-links. -/
theorem isPLink_of_isPIsotopic (h : S.IsPIsotopic J α α') :
    S.IsPLink J α ∧ S.IsPLink J α' := by
  obtain ⟨g, -, hl, h0, h1⟩ := h
  have e0 : (fun c => g (0, c)) = α := funext h0
  have e1 : (fun c => g (1, c)) = α' := funext h1
  exact ⟨e0 ▸ hl 0, e1 ▸ hl 1⟩

/-- A `P`-link is `P`-isotopic to itself: the constant family. -/
theorem isPIsotopic_refl (h : S.IsPLink J α) : S.IsPIsotopic J α α :=
  ⟨fun p => α p.2, h.2.1.comp contMDiff_snd, fun _ => h, fun _ => rfl, fun _ => rfl⟩

/-- `P`-isotopy is symmetric: a family run backwards is a family. -/
theorem isPIsotopic_symm (h : S.IsPIsotopic J α α') : S.IsPIsotopic J α' α := by
  obtain ⟨g, hg, hl, h0, h1⟩ := h
  obtain ⟨G, hG, G0, G1, Gs⟩ := exists_contMDiff_reverse hg
  refine ⟨G, hG, fun s => ?_, fun c => (G0 c).trans (h1 c), fun c => (G1 c).trans (h0 c)⟩
  obtain ⟨s', hs'⟩ := Gs s
  have e : (fun c => G (s, c)) = fun c => g (s', c) := funext hs'
  exact e ▸ hl s'

/-- `P`-isotopy is transitive: two families are run one after the other. -/
theorem isPIsotopic_trans (h : S.IsPIsotopic J α α') (h' : S.IsPIsotopic J α' α'') :
    S.IsPIsotopic J α α'' := by
  obtain ⟨g, hg, hl, h0, h1⟩ := h
  obtain ⟨g', hg', hl', h0', h1'⟩ := h'
  obtain ⟨G, hG, G0, G1, Gs⟩ :=
    exists_contMDiff_concat hg hg' fun c => (h1 c).trans (h0' c).symm
  refine ⟨G, hG, fun s => ?_, fun c => (G0 c).trans (h0 c), fun c => (G1 c).trans (h1' c)⟩
  rcases Gs s with ⟨s', hs'⟩ | ⟨s', hs'⟩
  · have e : (fun c => G (s, c)) = fun c => g (s', c) := funext hs'
    exact e ▸ hl s'
  · have e : (fun c => G (s, c)) = fun c => g' (s', c) := funext hs'
    exact e ▸ hl' s'

/-- **The ends do not move.** Two `P`-isotopic maps agree at every boundary point of the source:
during a `P`-isotopy its image stays in the finite set `P`. -/
theorem apply_eq_of_isPIsotopic (h : S.IsPIsotopic J α α') {c : C} (hc : c ∈ J.boundary C) :
    α c = α' c := by
  obtain ⟨g, hg, hl, h0, h1⟩ := h
  rw [← h0 c, ← h1 c]
  exact apply_eq_of_forall_mem_marked hg.continuous c (fun s => (hl s).2.2.2.2.2 c hc) 0 1

/-- A point of a `P`-arc which is a marked point is one of the two ends of the arc. -/
theorem eq_zero_or_eq_one_of_mem_marked {γ : Icc (0 : ℝ) 1 → F} (hγ : S.IsPLink (𝓡∂ 1) γ)
    {t : Icc (0 : ℝ) 1} (ht : γ t ∈ S.marked) : t = 0 ∨ t = 1 := by
  by_contra hne
  rw [not_or] at hne
  exact hγ.2.2.2.2.1 t ((mem_interior_Icc_iff t).2
    ⟨lt_of_le_of_ne t.2.1 fun e => hne.1 (Subtype.ext e.symm),
      lt_of_le_of_ne t.2.2 fun e => hne.2 (Subtype.ext e)⟩) ht

omit [TopologicalSpace C] [T2Space C] [CompactSpace C] [TopologicalSpace D] [T2Space D]
  [CompactSpace D] in
/-- The internal common points of `α` and `β` are those of `β` and `α`. -/
theorem internalCommonPoints_comm (α : C → F) (β : D → F) :
    S.internalCommonPoints α β = S.internalCommonPoints β α := by
  rw [internalCommonPoints, internalCommonPoints, inter_comm]

omit [T2Space C] [CompactSpace C] [IsManifold J ∞ C] [T2Space D] [CompactSpace D]
  [IsManifold K ∞ D] in
/-- Two maps without internal common points form a transverse pair. -/
theorem isTransversePair_of_internalCommonPoints_eq_empty
    (h : S.internalCommonPoints α β = ∅) : S.IsTransversePair J K α β := fun c d e hc => by
  have hmem : α c ∈ S.internalCommonPoints α β :=
    ⟨⟨⟨c, rfl⟩, ⟨d, e.symm⟩⟩, fun hm => hc (Finset.mem_coe.1 hm)⟩
  rw [h] at hmem
  exact absurd hmem (notMem_empty _)

omit [T2Space C] [CompactSpace C] [IsManifold J ∞ C] [T2Space D] [CompactSpace D]
  [IsManifold K ∞ D] in
/-- Being a transverse pair does not depend on the order of the two maps. -/
theorem isTransversePair_comm : S.IsTransversePair J K α β ↔ S.IsTransversePair K J β α := by
  constructor
  · intro h d c e hd
    rw [inf_comm]
    exact h c d e.symm (e ▸ hd)
  · intro h c d e hc
    rw [inf_comm]
    exact h d c e.symm (e ▸ hc)

/-- **The greatest lower bound.** A number is at most `µ(α, β)` exactly when it is at most the
number of internal common points of every transverse pair `(α', β')` with `α'` in the class of
`α` and `β'` in the class of `β`. -/
theorem le_geometricIntersectionNumber_iff {n : ℕ∞} :
    n ≤ S.geometricIntersectionNumber J K α β ↔ ∀ (α' : C → F) (β' : D → F),
      S.IsPIsotopic J α α' → S.IsPIsotopic K β β' → S.IsTransversePair J K α' β' →
        n ≤ (S.internalCommonPoints α' β').encard := by
  simp only [geometricIntersectionNumber, le_iInf_iff]

/-- **A lower bound.** Every transverse pair `(α', β')` with `α'` in the class of `α` and `β'`
in the class of `β` has at least `µ(α, β)` internal common points. -/
theorem geometricIntersectionNumber_le (hα : S.IsPIsotopic J α α') (hβ : S.IsPIsotopic K β β')
    (ht : S.IsTransversePair J K α' β') :
    S.geometricIntersectionNumber J K α β ≤ (S.internalCommonPoints α' β').encard :=
  le_geometricIntersectionNumber_iff.1 le_rfl α' β' hα hβ ht

/-- **Symmetry.** `µ(α, β) = µ(β, α)`. -/
theorem geometricIntersectionNumber_comm (α : C → F) (β : D → F) :
    S.geometricIntersectionNumber J K α β = S.geometricIntersectionNumber K J β α := by
  refine le_antisymm ?_ ?_
  · rw [le_geometricIntersectionNumber_iff]
    intro β' α' hβ hα ht
    rw [internalCommonPoints_comm]
    exact geometricIntersectionNumber_le hα hβ (isTransversePair_comm.2 ht)
  · rw [le_geometricIntersectionNumber_iff]
    intro α' β' hα hβ ht
    rw [internalCommonPoints_comm]
    exact geometricIntersectionNumber_le hβ hα (isTransversePair_comm.1 ht)

/-- **Invariance under `P`-isotopy.** The number `µ(α, β)` depends on `α` and `β` only through
their `P`-isotopy classes. -/
theorem geometricIntersectionNumber_congr {α₁ : C → F} {β₁ : D → F}
    (hα : S.IsPIsotopic J α α₁) (hβ : S.IsPIsotopic K β β₁) :
    S.geometricIntersectionNumber J K α β = S.geometricIntersectionNumber J K α₁ β₁ := by
  refine le_antisymm ?_ ?_
  · rw [le_geometricIntersectionNumber_iff]
    intro α' β' h1 h2 ht
    exact geometricIntersectionNumber_le (isPIsotopic_trans hα h1) (isPIsotopic_trans hβ h2) ht
  · rw [le_geometricIntersectionNumber_iff]
    intro α' β' h1 h2 ht
    exact geometricIntersectionNumber_le (isPIsotopic_trans (isPIsotopic_symm hα) h1)
      (isPIsotopic_trans (isPIsotopic_symm hβ) h2) ht

/-- **The minimum is attained.** When `µ(α, β)` is not `⊤`, that is when some transverse pair
exists in the two classes, it is the number of internal common points of such a pair: the
smallest number of internal common points, as in the source. -/
theorem exists_encard_eq_geometricIntersectionNumber
    (h : S.geometricIntersectionNumber J K α β ≠ ⊤) :
    ∃ (α' : C → F) (β' : D → F), S.IsPIsotopic J α α' ∧ S.IsPIsotopic K β β' ∧
      S.IsTransversePair J K α' β' ∧
      (S.internalCommonPoints α' β').encard = S.geometricIntersectionNumber J K α β := by
  by_contra hne
  have hlt : S.geometricIntersectionNumber J K α β + 1 ≤
      S.geometricIntersectionNumber J K α β := by
    refine le_geometricIntersectionNumber_iff.2 fun α' β' h1 h2 ht => ?_
    exact Order.add_one_le_of_lt (lt_of_le_of_ne (geometricIntersectionNumber_le h1 h2 ht)
      fun e => hne ⟨α', β', h1, h2, ht, e.symm⟩)
  exact lt_irrefl _ ((ENat.add_one_le_iff h).1 hlt)

/-- **Disjoint links.** Two `P`-links without internal common points have `µ = 0`. -/
theorem geometricIntersectionNumber_eq_zero (hα : S.IsPLink J α) (hβ : S.IsPLink K β)
    (h : S.internalCommonPoints α β = ∅) : S.geometricIntersectionNumber J K α β = 0 := by
  refine le_antisymm ?_ zero_le
  have hle := geometricIntersectionNumber_le (isPIsotopic_refl hα) (isPIsotopic_refl hβ)
    (isTransversePair_of_internalCommonPoints_eq_empty (J := J) (K := K) h)
  rwa [h, encard_empty] at hle

/-- **Zero.** `µ(α, β) = 0` exactly when `α` and `β` can be moved, each inside its `P`-isotopy
class, to two `P`-links which have no common point outside `P`. -/
theorem geometricIntersectionNumber_eq_zero_iff :
    S.geometricIntersectionNumber J K α β = 0 ↔ ∃ (α' : C → F) (β' : D → F),
      S.IsPIsotopic J α α' ∧ S.IsPIsotopic K β β' ∧ S.internalCommonPoints α' β' = ∅ := by
  constructor
  · intro h
    obtain ⟨α', β', h1, h2, -, h3⟩ :=
      exists_encard_eq_geometricIntersectionNumber (S := S) (J := J) (K := K) (α := α) (β := β)
        (by rw [h]; exact ENat.zero_ne_top)
    exact ⟨α', β', h1, h2, encard_eq_zero.1 (h3.trans h)⟩
  · rintro ⟨α', β', h1, h2, h3⟩
    rw [geometricIntersectionNumber_congr h1 h2]
    exact geometricIntersectionNumber_eq_zero (isPLink_of_isPIsotopic h1).2
      (isPLink_of_isPIsotopic h2).2 h3

/-- **Outside the domain.** When `α` is not a `P`-link, `µ(α, β) = ⊤`: the class of `α` is
empty. -/
theorem geometricIntersectionNumber_eq_top_of_not_isPLink (h : ¬ S.IsPLink J α) :
    S.geometricIntersectionNumber J K α β = ⊤ := by
  rw [← top_le_iff, le_geometricIntersectionNumber_iff]
  intro α' β' h1
  exact absurd (isPLink_of_isPIsotopic h1).1 h

/-- When `µ(α, β)` is a natural number, `α` and `β` are `P`-links. -/
theorem isPLink_of_geometricIntersectionNumber_ne_top
    (h : S.geometricIntersectionNumber J K α β ≠ ⊤) : S.IsPLink J α ∧ S.IsPLink K β := by
  refine ⟨?_, ?_⟩
  · by_contra hn
    exact h (geometricIntersectionNumber_eq_top_of_not_isPLink hn)
  · by_contra hn
    rw [geometricIntersectionNumber_comm] at h
    exact h (geometricIntersectionNumber_eq_top_of_not_isPLink hn)

section Reparametrisation

variable {C₀ : Type*} [TopologicalSpace C₀] [T2Space C₀] [CompactSpace C₀] [ChartedSpace H C₀]
  [IsManifold J ∞ C₀]

/-- A `P`-link composed with a diffeomorphism of sources is a `P`-link. -/
theorem isPLink_comp_diffeomorph (φ : C₀ ≃ₘ^∞⟮J, J⟯ C) {g : C → F} (h : S.IsPLink J g) :
    S.IsPLink J (g ∘ φ) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hint : ∀ c, c ∈ J.interior C₀ ↔ φ c ∈ J.interior C := fun c => by
    rw [← φ.preimage_interior hn]
    rfl
  have hbd : ∀ c, c ∈ J.boundary C₀ ↔ φ c ∈ J.boundary C := fun c => by
    rw [← φ.preimage_boundary hn]
    rfl
  rw [PLinkSanity.isPLink_iff_injOn]
  refine ⟨h.1, h.2.1.comp φ.contMDiff, fun c => ?_, fun c hc c' hc' e => ?_,
    fun c hc => h.2.2.2.2.1 _ ((hint c).1 hc), fun c hc => h.2.2.2.2.2 _ ((hbd c).1 hc)⟩
  · have hd : mfderiv J (𝓡∂ 2) (g ∘ φ) c =
        (mfderiv J (𝓡∂ 2) g (φ c)).comp (mfderiv J J φ c) :=
      mfderiv_comp c (h.2.1.mdifferentiableAt hn) (φ.contMDiff.mdifferentiableAt hn)
    rw [hd]
    exact (h.2.2.1 (φ c)).comp (φ.mfderivToContinuousLinearEquiv hn c).injective
  · exact φ.injective
      (PLinkSanity.injOn_interior_of_isPLink h ((hint c).1 hc) ((hint c').1 hc') e)

/-- A `P`-isotopy composed with a diffeomorphism of sources is a `P`-isotopy. -/
theorem isPIsotopic_comp_diffeomorph (φ : C₀ ≃ₘ^∞⟮J, J⟯ C) (h : S.IsPIsotopic J α α') :
    S.IsPIsotopic J (α ∘ φ) (α' ∘ φ) := by
  obtain ⟨g, hg, hl, h0, h1⟩ := h
  exact ⟨fun p => g (p.1, φ p.2),
    hg.comp (contMDiff_fst.prodMk (φ.contMDiff.comp contMDiff_snd)),
    fun s => isPLink_comp_diffeomorph φ (hl s), fun c => h0 (φ c), fun c => h1 (φ c)⟩

omit [T2Space D] [CompactSpace D] [IsManifold K ∞ D] [T2Space C₀] [CompactSpace C₀]
  [IsManifold J ∞ C₀] in
/-- A transverse pair stays transverse when its first map, a `P`-link, is composed with a
diffeomorphism of sources: the tangent lines are the same. -/
theorem isTransversePair_comp_diffeomorph (φ : C₀ ≃ₘ^∞⟮J, J⟯ C) (hα : S.IsPLink J α)
    (h : S.IsTransversePair J K α β) : S.IsTransversePair J K (α ∘ φ) β := by
  intro c d e hc
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hd : mfderiv J (𝓡∂ 2) (α ∘ φ) c =
      (mfderiv J (𝓡∂ 2) α (φ c)).comp (mfderiv J J φ c) :=
    mfderiv_comp c (hα.2.1.mdifferentiableAt hn) (φ.contMDiff.mdifferentiableAt hn)
  rw [eq_bot_iff, ← h (φ c) d e hc]
  refine inf_le_inf_right _ ?_
  rw [hd]
  rintro x ⟨v, rfl⟩
  exact ⟨mfderiv J J φ c v, rfl⟩

/-- Composing the first link with a diffeomorphism of sources does not increase `µ`. -/
theorem geometricIntersectionNumber_comp_diffeomorph_le (φ : C₀ ≃ₘ^∞⟮J, J⟯ C) (α : C → F)
    (β : D → F) :
    S.geometricIntersectionNumber J K (α ∘ φ) β ≤ S.geometricIntersectionNumber J K α β := by
  rw [le_geometricIntersectionNumber_iff]
  intro α' β' h1 h2 ht
  have hs : Function.Surjective (φ : C₀ → C) := φ.toEquiv.surjective
  have hr : S.internalCommonPoints (α' ∘ φ) β' = S.internalCommonPoints α' β' := by
    rw [internalCommonPoints, internalCommonPoints, hs.range_comp]
  rw [← hr]
  exact geometricIntersectionNumber_le (isPIsotopic_comp_diffeomorph φ h1) h2
    (isTransversePair_comp_diffeomorph φ (isPLink_of_isPIsotopic h1).2 ht)

/-- **A `P`-link is its image.** The number `µ(α, β)` does not change when `α` is composed with
a diffeomorphism of sources: it depends on the image of `α` and not on the way it is
parametrised, as in the source, where a `P`-link is identified with its image. By symmetry the
same holds for `β`. -/
theorem geometricIntersectionNumber_comp_diffeomorph (φ : C₀ ≃ₘ^∞⟮J, J⟯ C) (α : C → F)
    (β : D → F) :
    S.geometricIntersectionNumber J K (α ∘ φ) β = S.geometricIntersectionNumber J K α β := by
  refine le_antisymm (geometricIntersectionNumber_comp_diffeomorph_le φ α β) ?_
  have h := geometricIntersectionNumber_comp_diffeomorph_le (S := S) (K := K) φ.symm (α ∘ φ) β
  have e : (α ∘ φ) ∘ φ.symm = α := funext fun c => congrArg α (φ.apply_symm_apply c)
  rwa [e] at h

/-- **The direction of an arc does not matter.** An arc and the same arc run backwards have the
same intersection numbers. -/
theorem geometricIntersectionNumber_comp_symm (γ : Icc (0 : ℝ) 1 → F) (β : D → F) :
    S.geometricIntersectionNumber (𝓡∂ 1) K (γ ∘ unitInterval.symm) β =
      S.geometricIntersectionNumber (𝓡∂ 1) K γ β :=
  geometricIntersectionNumber_comp_diffeomorph
    ⟨⟨unitInterval.symm, unitInterval.symm, unitInterval.symm_symm, unitInterval.symm_symm⟩,
      unitInterval.contMDiff_symm, unitInterval.contMDiff_symm⟩ γ β

end Reparametrisation

/-- **Link with `Skein.PointedSurface.IsBoundaryArc`.** A boundary arc is `P`-isotopic
to a `P`-arc in the boundary, so it has the same intersection numbers as this arc. -/
theorem exists_geometricIntersectionNumber_eq_of_isBoundaryArc {γ : Icc (0 : ℝ) 1 → F}
    (h : S.IsBoundaryArc γ) :
    ∃ γ' : Icc (0 : ℝ) 1 → F, S.IsPLink (𝓡∂ 1) γ' ∧ (∀ t, γ' t ∈ (𝓡∂ 2).boundary F) ∧
      ∀ β : D → F, S.geometricIntersectionNumber (𝓡∂ 1) K γ β =
        S.geometricIntersectionNumber (𝓡∂ 1) K γ' β := by
  obtain ⟨g, hg, hl, h0, h1⟩ := h
  have hiso : S.IsPIsotopic (𝓡∂ 1) γ fun t => g (1, t) := ⟨g, hg, hl, h0, fun _ => rfl⟩
  refine ⟨fun t => g (1, t), hl 1, h1, fun β => ?_⟩
  by_cases hβ : S.IsPLink K β
  · exact geometricIntersectionNumber_congr hiso (isPIsotopic_refl hβ)
  · rw [geometricIntersectionNumber_comm, geometricIntersectionNumber_eq_top_of_not_isPLink hβ,
      geometricIntersectionNumber_comm, geometricIntersectionNumber_eq_top_of_not_isPLink hβ]

end Properties

section Bigon

open Manifold.ClosedBall PLinkSanity

/-- **Example on a compact surface: the bigon.** In the closed unit disc with the marked points
`west` and `east` of its boundary circle, the upper half of the boundary circle and the diameter
are `P`-arcs with the same two ends, they have no other common point, and `µ = 0`. -/
theorem geometricIntersectionNumber_upperArc_diameter (S : PointedSurface (ClosedBall 2))
    (h : (S.marked : Set (ClosedBall 2)) = {west, east}) :
    S.geometricIntersectionNumber (𝓡∂ 1) (𝓡∂ 1) upperArc diameter = 0 := by
  have hm : ∀ p : ClosedBall 2, p ∈ S.marked ↔ p ∈ ({west, east} : Set (ClosedBall 2)) :=
    fun p => by rw [← h]; exact Finset.mem_coe.symm
  have hu : S.IsPLink (𝓡∂ 1) upperArc := by
    rw [isPLink_iff_injOn]
    refine ⟨by simp, contMDiff_upperArc, injective_mfderiv_upperArc, fun s _ t _ hst => ?_,
      fun t ht hmem => ?_, fun t ht => ?_⟩
    · have h2 : upperPath s 0 = upperPath t 0 := congrArg (fun p : ClosedBall 2 => p.val 0) hst
      rw [upperPath_apply_zero, upperPath_apply_zero] at h2
      have hpi := Real.pi_pos
      exact Subtype.ext (mul_left_cancel₀ hpi.ne'
        (Real.injOn_cos ⟨mul_nonneg hpi.le s.2.1, by nlinarith [s.2.2]⟩
          ⟨mul_nonneg hpi.le t.2.1, by nlinarith [t.2.2]⟩ h2))
    · obtain ⟨h0, h1⟩ := (mem_interior_Icc_iff t).1 ht
      exact upperArc_notMem_pair t h0 h1 ((hm _).1 hmem)
    · rw [hm]
      rcases (mem_boundary_Icc_iff t).1 ht with ht | ht
      · rw [show t = ⊥ from Subtype.ext ht, upperArc_bot]
        exact mem_insert_of_mem _ rfl
      · rw [show t = ⊤ from Subtype.ext ht, upperArc_top]
        exact mem_insert _ _
  have hd : S.IsPLink (𝓡∂ 1) diameter := by
    rw [isPLink_iff_injOn]
    refine ⟨by simp, contMDiff_diameter, injective_mfderiv_diameter, fun s _ t _ hst => ?_,
      fun t ht hmem => ?_, fun t ht => ?_⟩
    · have h2 : diameterPath s 0 = diameterPath t 0 :=
        congrArg (fun p : ClosedBall 2 => p.val 0) hst
      have h3 : ∀ u : ℝ, diameterPath u 0 = 2 * u - 1 := fun u => by simp [diameterPath]
      rw [h3, h3] at h2
      exact Subtype.ext (by linarith)
    · obtain ⟨h0, h1⟩ := (mem_interior_Icc_iff t).1 ht
      have hlt := norm_val_diameter_lt t h0 h1
      rcases (hm _).1 hmem with e | e
      · rw [e, norm_val_west] at hlt
        exact lt_irrefl _ hlt
      · rw [mem_singleton_iff.1 e, norm_val_east] at hlt
        exact lt_irrefl _ hlt
    · rw [hm]
      rcases (mem_boundary_Icc_iff t).1 ht with ht | ht
      · rw [show t = ⊥ from Subtype.ext ht, diameter_bot]
        exact mem_insert _ _
      · rw [show t = ⊤ from Subtype.ext ht, diameter_top]
        exact mem_insert_of_mem _ rfl
  refine geometricIntersectionNumber_eq_zero hu hd (eq_empty_of_forall_notMem ?_)
  rintro x ⟨⟨⟨s, rfl⟩, ⟨t, e⟩⟩, hx⟩
  have hs : 0 < (s : ℝ) ∧ (s : ℝ) < 1 := by
    by_contra hne
    refine hx (Finset.mem_coe.2 ((hm _).2 ?_))
    rcases lt_or_ge 0 (s : ℝ) with h0 | h0
    · have h1 : (s : ℝ) = 1 := le_antisymm s.2.2 (not_lt.1 fun h1 => hne ⟨h0, h1⟩)
      rw [show s = ⊤ from Subtype.ext h1, upperArc_top]
      exact mem_insert _ _
    · rw [show s = ⊥ from Subtype.ext (le_antisymm h0 s.2.1), upperArc_bot]
      exact mem_insert_of_mem _ rfl
  have hpos := val_upperArc_apply_one_pos s hs.1 hs.2
  rw [← e] at hpos
  have hz : (diameter t).val 1 = 0 := by
    change diameterPath t 1 = 0
    simp [diameterPath]
  rw [hz] at hpos
  exact lt_irrefl _ hpos

end Bigon

section HalfPlane

open Manifold.HalfPlane PLinkSanity

attribute [local instance] HalfPlane.t2Space HalfPlane.secondCountableTopology

variable {S : PointedSurface (EuclideanHalfSpace 2)}

/-- When the marked points are the four points of `linkedPoints`, they are on the boundary
line. -/
theorem val_zero_of_mem_marked (h : (S.marked : Set (EuclideanHalfSpace 2)) = linkedPoints) :
    ∀ m ∈ S.marked, m.val 0 = 0 := fun m hm =>
  val_zero_of_mem_linkedPoints ((mem_marked_iff h m).1 hm)

/-- When the marked points are the four points of `linkedPoints`, the points of heights `-3`,
`-1 / 2`, `1 / 3` and `2` of the boundary line are marked. -/
theorem linePoint_mem_marked (h : (S.marked : Set (EuclideanHalfSpace 2)) = linkedPoints) :
    linePoint (-3) ∈ S.marked ∧ linePoint (-1 / 2) ∈ S.marked ∧ linePoint (1 / 3) ∈ S.marked ∧
      linePoint 2 ∈ S.marked := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [mem_marked_iff h, linkedPoints] <;> simp

/-- **Example: linked ends.** In the closed half-plane with the four marked points of heights
`-3`, `-1 / 2`, `1 / 3`, `2` on the boundary line, the parabola arc from height `-1 / 2` to
height `2` and the parabola arc from height `-3` to height `1 / 3` have `µ = 1`: they cross once,
transversally, and since the ends do not move during a `P`-isotopy, two arcs in their classes
always have a common point, which is not a marked point. -/
theorem geometricIntersectionNumber_highParabola_lowParabola
    (S : PointedSurface (EuclideanHalfSpace 2))
    (h : (S.marked : Set (EuclideanHalfSpace 2)) = linkedPoints) :
    S.geometricIntersectionNumber (𝓡∂ 1) (𝓡∂ 1) highParabola lowParabola = 1 := by
  obtain ⟨m3, mh, mt, m2⟩ := linePoint_mem_marked h
  have hS := val_zero_of_mem_marked h
  have hα : S.IsPLink (𝓡∂ 1) highParabola :=
    isPLink_parabolaArc hS (by norm_num) one_pos mh m2
  have hβ : S.IsPLink (𝓡∂ 1) lowParabola :=
    isPLink_parabolaArc hS (by norm_num) one_pos m3 mt
  refine le_antisymm ?_ ?_
  · refine (geometricIntersectionNumber_le (isPIsotopic_refl hα) (isPIsotopic_refl hβ)
      fun c d e _ => ?_).trans ?_
    · exact range_mfderiv_highParabola_inf_eq_bot ((highParabola_eq_lowParabola_iff c d).1 e).1
        ((highParabola_eq_lowParabola_iff c d).1 e).2
    · rw [encard_le_one_iff]
      rintro a b ⟨⟨⟨s, rfl⟩, ⟨t, e⟩⟩, -⟩ ⟨⟨⟨s', rfl⟩, ⟨t', e'⟩⟩, -⟩
      have h1 := ((highParabola_eq_lowParabola_iff s t).1 e.symm).1
      have h2 := ((highParabola_eq_lowParabola_iff s' t').1 e'.symm).1
      rw [show s = s' from Subtype.ext (h1.trans h2.symm)]
  · rw [le_geometricIntersectionNumber_iff]
    intro α' β' hα' hβ' _
    have b0 : (0 : Icc (0 : ℝ) 1) ∈ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1) :=
      (mem_boundary_Icc_iff 0).2 (Or.inl rfl)
    have b1 : (1 : Icc (0 : ℝ) 1) ∈ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1) :=
      (mem_boundary_Icc_iff 1).2 (Or.inr rfl)
    have a0 : α' 0 = linePoint (-1 / 2) :=
      (apply_eq_of_isPIsotopic hα' b0).symm.trans (parabolaArc_zero _ _ _ _)
    have a1 : α' 1 = linePoint 2 :=
      (apply_eq_of_isPIsotopic hα' b1).symm.trans (parabolaArc_one _ _ _ _)
    have c0 : β' 0 = linePoint (-3) :=
      (apply_eq_of_isPIsotopic hβ' b0).symm.trans (parabolaArc_zero _ _ _ _)
    have c1 : β' 1 = linePoint (1 / 3) :=
      (apply_eq_of_isPIsotopic hβ' b1).symm.trans (parabolaArc_one _ _ _ _)
    have hα'l := (isPLink_of_isPIsotopic hα').2
    have hβ'l := (isPLink_of_isPIsotopic hβ').2
    obtain ⟨s, t, e⟩ := exists_eq_of_linked hα'l.2.1.continuous hβ'l.2.1.continuous a0 a1 c0 c1
    rw [one_le_encard_iff_nonempty]
    refine ⟨α' s, ⟨⟨s, rfl⟩, ⟨t, e.symm⟩⟩, fun hm => ?_⟩
    have hs := eq_zero_or_eq_one_of_mem_marked hα'l (Finset.mem_coe.1 hm)
    have ht := eq_zero_or_eq_one_of_mem_marked hβ'l (e ▸ Finset.mem_coe.1 hm)
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
    · rw [a0, c0] at e
      exact absurd (linePoint_injective e) (by norm_num)
    · rw [a0, c1] at e
      exact absurd (linePoint_injective e) (by norm_num)
    · rw [a1, c0] at e
      exact absurd (linePoint_injective e) (by norm_num)
    · rw [a1, c1] at e
      exact absurd (linePoint_injective e) (by norm_num)

/-- **Example: an arc run backwards.** The value `µ = 1` of the two arcs with linked ends does
not depend on the direction in which the first arc is run, here from height `2` to height
`-1 / 2`. -/
theorem geometricIntersectionNumber_highParabola_symm_lowParabola
    (S : PointedSurface (EuclideanHalfSpace 2))
    (h : (S.marked : Set (EuclideanHalfSpace 2)) = linkedPoints) :
    S.geometricIntersectionNumber (𝓡∂ 1) (𝓡∂ 1) (highParabola ∘ unitInterval.symm)
      lowParabola = 1 := by
  rw [geometricIntersectionNumber_comp_symm]
  exact geometricIntersectionNumber_highParabola_lowParabola S h

/-- **Example: a crossing which is removed.** With the same four marked points, the parabola arc
from height `-1 / 2` to height `1 / 3` and the flat parabola arc of coefficient `1 / 36` from
height `-3` to height `2` have an internal common point, the point `(1/6, 0)`, but `µ = 0`: a
`P`-isotopy lifts the second arc over the first one. So `µ` is not the number of common points
of the two given arcs. -/
theorem geometricIntersectionNumber_innerParabola_wideParabola
    (S : PointedSurface (EuclideanHalfSpace 2))
    (h : (S.marked : Set (EuclideanHalfSpace 2)) = linkedPoints) :
    (S.internalCommonPoints innerParabola (wideParabola (1 / 36) (by norm_num))).Nonempty ∧
      S.geometricIntersectionNumber (𝓡∂ 1) (𝓡∂ 1) innerParabola
        (wideParabola (1 / 36) (by norm_num)) = 0 := by
  obtain ⟨m3, mh, mt, m2⟩ := linePoint_mem_marked h
  have hS := val_zero_of_mem_marked h
  have hα : S.IsPLink (𝓡∂ 1) innerParabola :=
    isPLink_parabolaArc hS (by norm_num) one_pos mh mt
  refine ⟨⟨innerParabola ⟨3 / 5, by norm_num, by norm_num⟩,
    ⟨⟨_, rfl⟩, ⟨_, innerParabola_eq_wideParabola.symm⟩⟩, fun hm => ?_⟩, ?_⟩
  · have h0 := hS _ (Finset.mem_coe.1 hm)
    rw [val_innerParabola_zero] at h0
    norm_num at h0
  · refine le_antisymm ?_ zero_le
    obtain ⟨g, hg, hl, g0, g1⟩ := exists_isotopy_parabolaArc hS (by norm_num : (-3 : ℝ) ≠ 2)
      (by norm_num : (0 : ℝ) < 1 / 36) one_pos m3 m2
    have hβ : S.IsPIsotopic (𝓡∂ 1) (wideParabola (1 / 36) (by norm_num))
        (wideParabola 1 zero_le_one) := ⟨g, hg, hl, g0, g1⟩
    refine (geometricIntersectionNumber_le (isPIsotopic_refl hα) hβ
      fun c d e _ => absurd e (innerParabola_ne_wideParabola c d)).trans ?_
    rw [nonpos_iff_eq_zero, encard_eq_zero]
    refine eq_empty_of_forall_notMem ?_
    rintro x ⟨⟨⟨s, rfl⟩, ⟨t, e⟩⟩, -⟩
    exact innerParabola_ne_wideParabola s t e.symm

/-- **Example: a common end is not counted.** With the same four marked points, the parabola arc
from height `-3` to height `-1 / 2` and the parabola arc from height `-1 / 2` to height `2` have
a common point, the marked point at which the first ends and the second starts, and `µ = 0`:
this point is not internal. -/
theorem geometricIntersectionNumber_sideParabola_highParabola
    (S : PointedSurface (EuclideanHalfSpace 2))
    (h : (S.marked : Set (EuclideanHalfSpace 2)) = linkedPoints) :
    sideParabola 1 = highParabola 0 ∧
      S.geometricIntersectionNumber (𝓡∂ 1) (𝓡∂ 1) sideParabola highParabola = 0 := by
  obtain ⟨m3, mh, mt, m2⟩ := linePoint_mem_marked h
  have hS := val_zero_of_mem_marked h
  have hα : S.IsPLink (𝓡∂ 1) sideParabola :=
    isPLink_parabolaArc hS (by norm_num) one_pos m3 mh
  have hβ : S.IsPLink (𝓡∂ 1) highParabola :=
    isPLink_parabolaArc hS (by norm_num) one_pos mh m2
  refine ⟨(sideParabola_eq_highParabola_iff 1 0).2 ⟨rfl, rfl⟩,
    geometricIntersectionNumber_eq_zero hα hβ (eq_empty_of_forall_notMem ?_)⟩
  rintro x ⟨⟨⟨s, rfl⟩, ⟨t, e⟩⟩, hx⟩
  obtain ⟨rfl, -⟩ := (sideParabola_eq_highParabola_iff s t).1 e.symm
  refine hx (Finset.mem_coe.2 ?_)
  rw [sideParabola, parabolaArc_one]
  exact mh

/-- **Example: an arc and itself.** With the same four marked points, the parabola arc from
height `-1 / 2` to height `2` has `µ = 0` with itself, although all its points are common points
of the pair: a `P`-isotopy moves a second copy of the arc off the first one, to the parabola arc
of coefficient `2` with the same ends. -/
theorem geometricIntersectionNumber_highParabola_self
    (S : PointedSurface (EuclideanHalfSpace 2))
    (h : (S.marked : Set (EuclideanHalfSpace 2)) = linkedPoints) :
    S.geometricIntersectionNumber (𝓡∂ 1) (𝓡∂ 1) highParabola highParabola = 0 := by
  obtain ⟨m3, mh, mt, m2⟩ := linePoint_mem_marked h
  have hS := val_zero_of_mem_marked h
  have hα : S.IsPLink (𝓡∂ 1) highParabola :=
    isPLink_parabolaArc hS (by norm_num) one_pos mh m2
  obtain ⟨g, hg, hl, g0, g1⟩ := exists_isotopy_parabolaArc hS (by norm_num : (-1 / 2 : ℝ) ≠ 2)
    one_pos two_pos mh m2
  have hβ : S.IsPIsotopic (𝓡∂ 1) highParabola (parabolaArc (-1 / 2) 2 2 zero_le_two) :=
    ⟨g, hg, hl, g0, g1⟩
  have hempty : S.internalCommonPoints highParabola (parabolaArc (-1 / 2) 2 2 zero_le_two) =
      ∅ := by
    refine eq_empty_of_forall_notMem ?_
    rintro x ⟨⟨⟨s, rfl⟩, ⟨t, e⟩⟩, hx⟩
    refine hx (Finset.mem_coe.2 ?_)
    rcases (parabolaArc_eq_parabolaArc (by norm_num) (by norm_num) zero_le_one zero_le_two
      e.symm).2 with rfl | rfl
    · rw [highParabola, parabolaArc_zero]
      exact mh
    · rw [highParabola, parabolaArc_one]
      exact m2
  exact geometricIntersectionNumber_eq_zero_iff.2 ⟨_, _, isPIsotopic_refl hα, hβ, hempty⟩

/-- **Example: a `P`-knot and a `P`-arc.** With the same four marked points, the round circle of
radius one about `(2, 0)` is a `P`-knot, it does not meet the parabola arc from height `-1 / 2`
to height `1 / 3`, and `µ = 0`: the two links of a pair may have different sources. -/
theorem geometricIntersectionNumber_roundCircle_innerParabola
    (S : PointedSurface (EuclideanHalfSpace 2))
    (h : (S.marked : Set (EuclideanHalfSpace 2)) = linkedPoints) :
    S.geometricIntersectionNumber (𝓡 1) (𝓡∂ 1) (roundCircle 2 one_le_two) innerParabola = 0 := by
  obtain ⟨-, mh, mt, -⟩ := linePoint_mem_marked h
  have hS := val_zero_of_mem_marked h
  have hβ : S.IsPLink (𝓡∂ 1) innerParabola :=
    isPLink_parabolaArc hS (by norm_num) one_pos mh mt
  have hre : ∀ z : Circle, 1 ≤ (roundCircle 2 one_le_two z).val 0 := fun z => by
    rw [val_roundCircle_zero]
    have h1 := Complex.abs_re_le_norm (z : ℂ)
    rw [Circle.norm_coe] at h1
    linarith [(abs_le.1 h1).1]
  have hα : S.IsPLink (𝓡 1) (roundCircle 2 one_le_two) := by
    rw [isPLink_iff_injOn]
    refine ⟨by simp, contMDiff_roundCircle 2 one_le_two,
      injective_mfderiv_roundCircle 2 one_le_two, (injective_roundCircle 2 one_le_two).injOn,
      fun z _ hm => ?_, fun z hz => ?_⟩
    · linarith [hre z, hS _ hm]
    · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hz
      exact hz.elim
  refine geometricIntersectionNumber_eq_zero hα hβ (eq_empty_of_forall_notMem ?_)
  rintro x ⟨⟨⟨z, rfl⟩, ⟨t, e⟩⟩, -⟩
  have h1 := hre z
  rw [← e, innerParabola, val_parabolaArc_zero] at h1
  nlinarith [t.2.1, t.2.2, sq_nonneg ((t : ℝ) - 1 / 2)]

/-- **Non-example.** A constant map is not a `P`-link, so its `µ` with any map is `⊤`, whatever
the marked points are. -/
theorem geometricIntersectionNumber_const (S : PointedSurface (EuclideanHalfSpace 2))
    (q : EuclideanHalfSpace 2) (β : Icc (0 : ℝ) 1 → EuclideanHalfSpace 2) :
    S.geometricIntersectionNumber (𝓡∂ 1) (𝓡∂ 1) (fun _ : Icc (0 : ℝ) 1 => q) β = ⊤ :=
  geometricIntersectionNumber_eq_top_of_not_isPLink (not_isPLink_const S q)

end HalfPlane

end Skein.PointedSurface.IntersectionNumberSanity
