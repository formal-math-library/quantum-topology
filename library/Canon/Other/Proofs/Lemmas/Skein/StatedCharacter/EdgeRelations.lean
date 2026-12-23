import Canon.Other.Proofs.Lemmas.Skein.StatedCharacter.BoundaryChart
import Canon.Other.Proofs.Lemmas.Skein.StatedCharacter.EdgeWeight

/-!
# The stated relations for weights from matrices on the edges

Changing the signs of the ends turns a relation into a relation, so the relations for the values
of no loops and opposite signs pass to the weights. At a boundary edge the two ends in the column
select rows of one matrix, whose determinant is one.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

namespace StatedTangle

lemma statedEnds_withPlus (α : StatedTangle F) (T : Finset (F × ℝ)) :
    (α.withPlus T).statedEnds = (fun x => (x.1, plusSign T x.1)) '' α.statedEnds := by
  simp [statedEnds, withPlus, ← range_comp, comp_def]

lemma plusPoints_withPlus (α : StatedTangle F) (T : Finset (F × ℝ)) :
    (α.withPlus T).plusPoints = {x | x ∈ α.endFinset ∧ x ∈ T} := by
  classical
  ext x
  show _ ↔ x ∈ α.endFinset ∧ x ∈ T
  rw [← Finset.mem_coe, coe_endFinset]
  show (x, (1 : ℤˣ)) ∈ (α.withPlus T).statedEnds ↔ _
  rw [statedEnds_withPlus]
  constructor
  · rintro ⟨⟨y, s⟩, h, e⟩
    obtain ⟨rfl, hs⟩ := Prod.mk_inj.1 e
    exact ⟨⟨_, h, rfl⟩, by_contra fun hy => by simp [plusSign, hy] at hs⟩
  · rintro ⟨⟨⟨y, s⟩, h, rfl⟩, hy⟩
    exact ⟨_, h, Prod.ext rfl (if_pos hy)⟩

lemma withPlus_congr (α : StatedTangle F) {T T' : Finset (F × ℝ)}
    (h : ∀ x ∈ α.endFinset, (x ∈ T ↔ x ∈ T')) : α.withPlus T = α.withPlus T' := by
  classical
  refine congrArg (StatedTangle.mk α.toTangle) (funext fun p => ?_)
  exact if_congr (h _ (Finset.mem_image_of_mem _ (Finset.mem_univ p))) rfl rfl

lemma endFinset_congr {α β : StatedTangle F} (h : α.statedEnds = β.statedEnds) :
    α.endFinset = β.endFinset :=
  Finset.coe_injective (by rw [coe_endFinset, coe_endFinset, h])

lemma edgeCoeff_congr {A : Type*} [CommRing A] (M : EdgeMatrix F A) {α β : StatedTangle F}
    (h : α.statedEnds = β.statedEnds) (T : Finset (F × ℝ)) :
    α.edgeCoeff M T = β.edgeCoeff M T := by
  classical
  refine Finset.prod_congr (endFinset_congr h) fun x _ => ?_
  rw [show α.signAt x = β.signAt x from if_congr (by rw [plusPoints, plusPoints, h]) rfl rfl]

variable [T2Space F]

/-- The value depends only on the image and the positive ends. -/
lemma signValue_congr {α β : StatedTangle F} (hi : α.image = β.image)
    (hp : α.plusPoints = β.plusPoints) : α.signValue = β.signValue := by
  classical
  exact if_congr
    (by rw [α.hasOppositeSigns_iff_determines, β.hasOppositeSigns_iff_determines, hi, hp]) rfl rfl

end StatedTangle

namespace StatedCharacter

open StatedTangle

variable {π : EuclideanSpace ℝ (Fin 3) → F} {box : Set (EuclideanSpace ℝ (Fin 3))} {c r : ℝ}
  {K : Set (FramedPoint F)} {E : Set ((F × ℝ) × ℤˣ)} {S : Set (EuclideanSpace ℝ (Fin 3))}
  {e : Set (EuclideanSpace ℝ (Fin 3) × ℤˣ)} {α α' αA αB β : StatedTangle F}

lemma agrees_withPlus (h : AgreesInColumn π box c r K E S e α) (T : Finset (F × ℝ)) :
    AgreesInColumn π box c r K ((fun x => (x.1, plusSign T x.1)) '' E) S
      ((fun q => (q.1, plusSign T (column π c r q.1))) '' e) (α.withPlus T) := by
  refine ⟨h.1, ?_⟩
  rw [statedEnds_withPlus, h.2, image_union, columnEnds, columnEnds, image_image, image_image]

lemma statedEnds_eq_of_agrees (h : AgreesInColumn π box c r K E S ∅ α) : α.statedEnds = E := by
  rw [h.2, columnEnds, image_empty, union_empty]

variable {A : Type*} [CommRing A] [Algebra (ZMod 2) A] (M : EdgeMatrix F A)

open scoped Classical in
/-- Two further ends: the sum runs over their four signs. -/
lemma edgeValue_eq_sum_pair {H L : F × ℝ} {ε ε' : ℤˣ} (hne : H ≠ L) (hH : H ∉ β.endFinset)
    (hL : L ∉ β.endFinset) (hE : α.statedEnds = β.statedEnds ∪ {(H, ε), (L, ε')}) :
    α.edgeValue M = ∑ T ∈ β.endFinset.powerset, β.edgeCoeff M T *
      ((α.withPlus T).signValue • (M.entry H.1 ε (-1) * M.entry L.1 ε' (-1)) +
        (α.withPlus (insert L T)).signValue • (M.entry H.1 ε (-1) * M.entry L.1 ε' 1) +
        ((α.withPlus (insert H T)).signValue • (M.entry H.1 ε 1 * M.entry L.1 ε' (-1)) +
          (α.withPlus (insert H (insert L T))).signValue •
            (M.entry H.1 ε 1 * M.entry L.1 ε' 1))) := by
  have hf : α.endFinset = insert H (insert L β.endFinset) := Finset.coe_injective (by
    rw [coe_endFinset, hE, image_union, Finset.coe_insert, Finset.coe_insert, coe_endFinset,
      image_pair]
    simp only [union_insert, union_singleton])
  have hHL : H ∉ insert L β.endFinset := by simp [hne, hH]
  have hsign : ∀ x, α.signAt x = if x = H then ε else if x = L then ε' else β.signAt x := by
    intro x
    have hx : x ∈ α.plusPoints ↔ x ∈ β.plusPoints ∨ x = H ∧ ε = 1 ∨ x = L ∧ ε' = 1 := by
      simp [plusPoints, hE]
      tauto
    have hb : x = H ∨ x = L → x ∉ β.plusPoints := by
      rintro (rfl | rfl) hb
      · exact hH (by rw [← Finset.mem_coe, coe_endFinset]; exact ⟨(_, 1), hb, rfl⟩)
      · exact hL (by rw [← Finset.mem_coe, coe_endFinset]; exact ⟨(_, 1), hb, rfl⟩)
    rcases eq_or_ne x H with rfl | h₁
    · rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [signAt, hx, hb (.inl rfl), hne]
    rcases eq_or_ne x L with rfl | h₂
    · rcases Int.units_eq_one_or ε' with rfl | rfl <;> simp [signAt, hx, hb (.inr rfl), h₁]
    rw [if_neg h₁, if_neg h₂]
    exact if_congr (by simp [hx, h₁, h₂]) rfl rfl
  have hcoeff : ∀ X T, T ⊆ β.endFinset → (∀ x ∈ β.endFinset, (x ∈ X ↔ x ∈ T)) →
      α.edgeCoeff M X = β.edgeCoeff M T *
        (M.entry H.1 ε (plusSign X H) * M.entry L.1 ε' (plusSign X L)) := by
    intro X T _ hX
    have e : ∏ x ∈ β.endFinset, M.entry x.1 (α.signAt x) (plusSign X x) = β.edgeCoeff M T := by
      refine Finset.prod_congr rfl fun x hx => ?_
      rw [hsign, if_neg (ne_of_mem_of_not_mem hx hH), if_neg (ne_of_mem_of_not_mem hx hL)]
      exact congrArg _ (if_congr (hX x hx) rfl rfl)
    rw [edgeCoeff, hf, Finset.prod_insert hHL, Finset.prod_insert hL, e, hsign H, if_pos rfl,
      hsign L, if_neg hne.symm, if_pos rfl]
    ring
  rw [edgeValue_eq_sum, hf, Finset.sum_powerset_insert hHL, Finset.sum_powerset_insert hL,
    Finset.sum_powerset_insert hL, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun T hT => ?_
  rw [Finset.mem_powerset] at hT
  have hHT : H ∉ T := fun h => hH (hT h)
  have hLT : L ∉ T := fun h => hL (hT h)
  rw [hcoeff T T hT fun _ _ => Iff.rfl, hcoeff (insert L T) T hT fun x hx => by
      simp [ne_of_mem_of_not_mem hx hL],
    hcoeff (insert H T) T hT fun x hx => by simp [ne_of_mem_of_not_mem hx hH],
    hcoeff (insert H (insert L T)) T hT fun x hx => by
      simp [ne_of_mem_of_not_mem hx hH, ne_of_mem_of_not_mem hx hL]]
  simp [plusSign, hHT, hLT, hne, hne.symm, mul_add]

variable [T2Space F] {o : ManifoldOrientation (𝓡∂ 2) F}

/-- At a Kauffman triple the weights sum to zero. -/
theorem edgeValue_kauffman (h : IsStatedKauffmanTriple o α αA αB) :
    α.edgeValue M = αA.edgeValue M + αB.edgeValue M := by
  obtain ⟨ψ, c, r, K, E, hψ, hk, hX, hA, hB⟩ := h
  have eA := (statedEnds_eq_of_agrees hX).trans (statedEnds_eq_of_agrees hA).symm
  have eB := (statedEnds_eq_of_agrees hX).trans (statedEnds_eq_of_agrees hB).symm
  rw [edgeValue_eq_sum, edgeValue_eq_sum, edgeValue_eq_sum, ← endFinset_congr eA,
    ← endFinset_congr eB, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun T _ => ?_
  have he : ∀ {S : Set (EuclideanSpace ℝ (Fin 3))} {δ : StatedTangle F},
      AgreesInColumn (ψ ∘ planePoint) modelBox c r K E S ∅ δ →
        AgreesInColumn (ψ ∘ planePoint) modelBox c r K
          ((fun x => (x.1, plusSign T x.1)) '' E) S ∅ (δ.withPlus T) := fun hδ => by
    simpa using agrees_withPlus hδ T
  rw [signValue_kauffman (o := o) ⟨ψ, c, r, K, _, hψ, hk, he hX, he hA, he hB⟩, add_smul,
    ← edgeCoeff_congr M eA, ← edgeCoeff_congr M eB]

/-- A tangle with a trivial loop has the weight zero. -/
theorem edgeValue_trivialLoop (h : IsStatedTrivialLoop o β α) : α.edgeValue M = 0 := by
  obtain ⟨ψ, c, r, hψ, hk, hα⟩ := h
  rw [edgeValue_eq_sum]
  refine Finset.sum_eq_zero fun T _ => ?_
  have h' := agrees_withPlus hα T
  rw [image_empty, ← statedEnds_withPlus] at h'
  rw [signValue_trivialLoop (o := o) (β := β.withPlus T) ⟨ψ, c, r, hψ, hk, h'⟩, zero_smul]

omit [T2Space F] in
/-- The ends of a small arc are two new ends. -/
lemma ends_capExtension {ψ : EuclideanHalfSpace 2 → F} {ε ε' : ℤˣ}
    (hψ : IsPositiveHalfPlaneChart o ψ) (hk : IsColumn (ψ ∘ halfPlanePoint) halfBox c r β.support)
    (hα : AgreesInColumn (ψ ∘ halfPlanePoint) halfBox c r β.support β.statedEnds capModel
      {(capHighEnd, ε), (capLowEnd, ε')} α) :
    column (ψ ∘ halfPlanePoint) c r capHighEnd ≠ column (ψ ∘ halfPlanePoint) c r capLowEnd ∧
    column (ψ ∘ halfPlanePoint) c r capHighEnd ∉ β.endFinset ∧
    column (ψ ∘ halfPlanePoint) c r capLowEnd ∉ β.endFinset ∧
    α.statedEnds = β.statedEnds ∪ {(column (ψ ∘ halfPlanePoint) c r capHighEnd, ε),
      (column (ψ ∘ halfPlanePoint) c r capLowEnd, ε')} := by
  classical
  have hg := isGoodColumn_halfPlane (c := c) hψ.1 hk.1
  have hm : capHighEnd ∈ halfBox ∧ capLowEnd ∈ halfBox := by
    have hbox : capArc '' Icc 0 1 ⊆ halfBox := capModel_inter_halfBox ▸ inter_subset_right
    exact ⟨hbox ⟨0, left_mem_Icc.2 zero_le_one, capArc_ends.1⟩,
      hbox ⟨1, right_mem_Icc.2 zero_le_one, capArc_ends.2⟩⟩
  have hne : column (ψ ∘ halfPlanePoint) c r capHighEnd ≠
      column (ψ ∘ halfPlanePoint) c r capLowEnd := fun e => by
    have := congrArg (· 1) (hg.injOn (hg.box_subset hm.1) (hg.box_subset hm.2) e)
    norm_num [capHighEnd, capLowEnd] at this
  have hout : ∀ p ∈ halfBox, column (ψ ∘ halfPlanePoint) c r p ∉ β.endFinset := fun p hp hm' => by
    obtain ⟨q, -, hq⟩ := Finset.mem_image.1 hm'
    exact Set.disjoint_left.1 hk.2.2.2
      (hq ▸ β.component_subset_image _ (β.endPoint_mem_component q)) (mem_image_of_mem _ hp)
  refine ⟨hne, hout _ hm.1, hout _ hm.2, ?_⟩
  rw [hα.2, columnEnds, image_pair]

omit [T2Space F] in
/-- The two strands at a boundary triple end at two points where the turnback has no end. -/
lemma ends_boundaryTriple {ψ : EuclideanHalfSpace 2 → F}
    (hψ : IsPositiveHalfPlaneChart o ψ) (hk : IsColumn (ψ ∘ halfPlanePoint) halfBox c r K)
    (hβ : AgreesInColumn (ψ ∘ halfPlanePoint) halfBox c r K E turnbackModel ∅ β) :
    column (ψ ∘ halfPlanePoint) c r strandHighEnd ≠ column (ψ ∘ halfPlanePoint) c r strandLowEnd ∧
    column (ψ ∘ halfPlanePoint) c r strandHighEnd ∉ β.endFinset ∧
    column (ψ ∘ halfPlanePoint) c r strandLowEnd ∉ β.endFinset := by
  classical
  have hg := isGoodColumn_halfPlane (c := c) hψ.1 hk.1
  have hend : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → strandArc σ 0 ∈ halfBox := fun σ hσ =>
    (strandsModel_inter_halfBox.symm.subset (by
      rcases hσ with rfl | rfl
      exacts [.inr (mem_image_of_mem _ ⟨le_rfl, one_pos⟩),
        .inl (mem_image_of_mem _ ⟨le_rfl, one_pos⟩)])).2
  have hm : strandHighEnd ∈ halfBox ∧ strandLowEnd ∈ halfBox :=
    ⟨strandArc_zero.1 ▸ hend _ (.inr rfl), strandArc_zero.2 ▸ hend _ (.inl rfl)⟩
  have hne : column (ψ ∘ halfPlanePoint) c r strandHighEnd ≠
      column (ψ ∘ halfPlanePoint) c r strandLowEnd := fun e => by
    have := congrArg (· 1) (hg.injOn (hg.box_subset hm.1) (hg.box_subset hm.2) e)
    norm_num [strandHighEnd, strandLowEnd] at this
  have hout : ∀ p ∈ halfBox, column (ψ ∘ halfPlanePoint) c r p ∉ β.endFinset := fun p hp hm' => by
    obtain ⟨q, -, hq⟩ := Finset.mem_image.1 hm'
    have := β.component_subset_image _ (β.endPoint_mem_component q)
    rw [hq, image_eq_of_agrees hβ] at this
    rcases this with hK | ⟨p', ⟨hp', hpb⟩, e⟩
    · exact Set.disjoint_left.1 hk.2.2.2 hK (mem_image_of_mem _ hp)
    refine ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 ?_
      (congrArg Prod.fst hq ▸ β.isTangleBand.end_boundary q.1 q.2 :
        (𝓡∂ 2).IsBoundaryPoint (column (ψ ∘ halfPlanePoint) c r p).1)
    rw [← e]
    show (𝓡∂ 2).IsInteriorPoint (ψ (halfPlanePoint p'))
    refine isInteriorPoint_of_isPositiveFrame (hψ.2.1.mdifferentiableAt (by simp)) (hψ.2.2 _) ?_
    rw [isInteriorPoint_halfPlane, val_halfPlanePoint hpb.1]
    have := le_of_mem_turnbackModel hp'
    simp
    linarith
  exact ⟨hne, hout _ hm.1, hout _ hm.2⟩

omit [T2Space F] [Algebra (ZMod 2) A] in
lemma sameEdge_column {ψ : EuclideanHalfSpace 2 → F} (hψ : IsPositiveHalfPlaneChart o ψ)
    {p q : EuclideanSpace ℝ (Fin 3)} (hp : p 0 = 0) (hq : q 0 = 0) {c r : ℝ} :
    M.entry (column (ψ ∘ halfPlanePoint) c r p).1 = M.entry (column (ψ ∘ halfPlanePoint) c r q).1 :=
  M.constant _ _ (hψ.sameBoundaryEdge (by simp [val_halfPlanePoint hp.ge, hp])
    (by simp [val_halfPlanePoint hq.ge, hq]))

omit [T2Space F] [IsManifold (𝓡∂ 2) ∞ F] in
lemma add_self_eq_zero (a : A) : a + a = 0 := by
  rw [← one_smul (ZMod 2) a, ← add_smul, show (1 : ZMod 2) + 1 = 0 by decide, zero_smul]

/-- A small arc with opposite signs is invisible and one with equal signs gives zero. -/
theorem edgeValue_capExtension {ε ε' : ℤˣ} (h : IsCapExtension o ε ε' β α) :
    α.edgeValue M = if ε = ε' then 0 else β.edgeValue M := by
  classical
  obtain ⟨ψ, c, r, hψ, hk, hgap, hα⟩ := h
  obtain ⟨hne, houtH, houtL, hE⟩ := ends_capExtension hψ hk hα
  set H := column (ψ ∘ halfPlanePoint) c r capHighEnd with hHdef
  set L := column (ψ ∘ halfPlanePoint) c r capLowEnd with hLdef
  rw [edgeValue_eq_sum_pair M hne houtH houtL hE, edgeValue_eq_sum,
    show M.entry H.1 = M.entry L.1 from
      sameEdge_column M hψ (by simp [capHighEnd]) (by simp [capLowEnd])]
  have hv : ∀ X, (α.withPlus X).signValue =
      if plusSign X H = plusSign X L then 0 else (β.withPlus X).signValue := fun X => by
    have h' := agrees_withPlus hα X
    rw [image_pair, ← statedEnds_withPlus] at h'
    exact signValue_capExtension (o := o) ⟨ψ, c, r, hψ, hk, hgap, h'⟩
  have key : M.entry L.1 ε (-1) * M.entry L.1 ε' 1 + M.entry L.1 ε 1 * M.entry L.1 ε' (-1) =
      if ε = ε' then 0 else 1 := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.units_eq_one_or ε' with rfl | rfl
    · rw [if_pos rfl, mul_comm, add_self_eq_zero]
    · rw [if_neg (by decide), ← M.det_eq L.1]; ring
    · rw [if_neg (by decide), ← M.det_eq L.1]; ring
    · rw [if_pos rfl, mul_comm, add_self_eq_zero]
  have hsum : (if ε = ε' then 0 else
      ∑ T ∈ β.endFinset.powerset, (β.withPlus T).signValue • β.edgeCoeff M T) =
      ∑ T ∈ β.endFinset.powerset, β.edgeCoeff M T * (β.withPlus T).signValue •
        (M.entry L.1 ε (-1) * M.entry L.1 ε' 1 + M.entry L.1 ε 1 * M.entry L.1 ε' (-1)) := by
    rw [key]
    split <;> simp
  rw [hsum]
  refine Finset.sum_congr rfl fun T hT => ?_
  have hHT : H ∉ T := fun h => houtH (Finset.mem_powerset.1 hT h)
  have hLT : L ∉ T := fun h => houtL (Finset.mem_powerset.1 hT h)
  rw [hv, hv, hv, hv,
    β.withPlus_congr (T := insert L T) (T' := T) fun x hx => by
      simp [show x ≠ L from ne_of_mem_of_not_mem hx houtL],
    β.withPlus_congr (T := insert H T) (T' := T) fun x hx => by
      simp [show x ≠ H from ne_of_mem_of_not_mem hx houtH]]
  simp [plusSign, hHT, hLT, hne, hne.symm, smul_add]

/-- At a boundary triple the weights sum to zero. -/
theorem edgeValue_boundaryTriple (h : IsBoundaryTriple o α α' β) :
    α.edgeValue M = α'.edgeValue M + β.edgeValue M := by
  classical
  obtain ⟨ψ, c, r, K, E, hψ, hk, hgap, hA, hA', hβ⟩ := h
  obtain ⟨hne, houtH, houtL⟩ := ends_boundaryTriple hψ hk hβ
  set H := column (ψ ∘ halfPlanePoint) c r strandHighEnd with hHdef
  set L := column (ψ ∘ halfPlanePoint) c r strandLowEnd with hLdef
  have hEβ := statedEnds_eq_of_agrees hβ
  have hE : α.statedEnds = β.statedEnds ∪ {(H, -1), (L, 1)} := by
    rw [hA.2, columnEnds, image_pair, hEβ]
  have hE' : α'.statedEnds = β.statedEnds ∪ {(H, 1), (L, -1)} := by
    rw [hA'.2, columnEnds, image_pair, hEβ]
  have hsame : ∀ X, (α.withPlus X).signValue = (α'.withPlus X).signValue := fun X => by
    refine signValue_congr ?_ ?_
    · rw [image_eq_of_agrees (agrees_withPlus hA X), image_eq_of_agrees (agrees_withPlus hA' X)]
    · rw [plusPoints_withPlus, plusPoints_withPlus]
      suffices α.endFinset = α'.endFinset by rw [this]
      refine Finset.coe_injective ?_
      rw [coe_endFinset, coe_endFinset, hE, hE']
      simp [image_insert_eq]
  rw [edgeValue_eq_sum_pair M hne houtH houtL hE,
    edgeValue_eq_sum_pair M hne houtH houtL hE', edgeValue_eq_sum M β,
    show M.entry H.1 = M.entry L.1 from
      sameEdge_column M hψ (by simp [strandHighEnd]) (by simp [strandLowEnd]),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun T hT => ?_
  have hHT : H ∉ T := fun h => houtH (Finset.mem_powerset.1 hT h)
  have hLT : L ∉ T := fun h => houtL (Finset.mem_powerset.1 hT h)
  have htriple : (α.withPlus (insert L T)).signValue =
      (α'.withPlus (insert H T)).signValue + (β.withPlus T).signValue := by
    have hmap : ∀ X, (∀ x ∈ β.endFinset, (x ∈ X ↔ x ∈ T)) →
        (fun x : (F × ℝ) × ℤˣ => (x.1, plusSign X x.1)) '' E =
          (fun x => (x.1, plusSign T x.1)) '' E := fun X hX => image_congr fun x hx =>
      Prod.ext rfl (if_congr (hX _ (by
        rw [← Finset.mem_coe, coe_endFinset, hEβ]; exact mem_image_of_mem _ hx)) rfl rfl)
    have h₁ := agrees_withPlus hA (insert L T)
    have h₂ := agrees_withPlus hA' (insert H T)
    have h₃ := agrees_withPlus hβ T
    rw [hmap _ fun x hx => by
      simp [show x ≠ L from ne_of_mem_of_not_mem hx houtL], image_pair] at h₁
    rw [hmap _ fun x hx => by
      simp [show x ≠ H from ne_of_mem_of_not_mem hx houtH], image_pair] at h₂
    rw [image_empty] at h₃
    simp [plusSign, ← hHdef, ← hLdef, hHT, hLT, hne, hne.symm] at h₁ h₂
    exact signValue_boundaryTriple (o := o) ⟨ψ, c, r, K, _, hψ, hk, hgap, h₁, h₂, h₃⟩
  have hd := M.det_eq L.1
  simp only [← hsame] at htriple ⊢
  have h2 : (2 : A) = 0 := one_add_one_eq_two (R := A) ▸ add_self_eq_zero 1
  have ha := congrArg (algebraMap (ZMod 2) A) htriple
  simp only [map_add] at ha
  simp only [Algebra.smul_def]
  linear_combination (β.edgeCoeff M T * (M.entry L.1 1 1 * M.entry L.1 (-1) (-1) -
      M.entry L.1 1 (-1) * M.entry L.1 (-1) 1)) * ha +
    β.edgeCoeff M T * algebraMap (ZMod 2) A (β.withPlus T).signValue * hd -
    β.edgeCoeff M T * algebraMap (ZMod 2) A (β.withPlus T).signValue *
      (M.entry L.1 1 (-1) * M.entry L.1 (-1) 1) * h2

end StatedCharacter

end Canon.Skein

end
