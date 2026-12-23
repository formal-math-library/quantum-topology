import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.Layered
import Canon.Other.Proofs.Lemmas.Skein.SkeinDiagram.SlabIsotopy

/-!
# The halves of a stack as slabs

A diagram is a stack exactly when its two halves are the stacked diagrams squeezed into them. So
isotopies of the two diagrams lift to the stack, which is isotopic to a stack of the results.

## Main results

* `Canon.SkeinDiagram.IsStack.exists_isIsotopic`: stacking respects isotopy.
-/

noncomputable section

open CategoryTheory Set Filter
open scoped Manifold ContDiff Topology
open Canon.Skein

namespace Canon.SkeinDiagram

universe u v w

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type w} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S]
  {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {X Y Z : SkeinObject V I S} {T : SkeinDiagram X Y} {T' : SkeinDiagram Y Z}
  {U : SkeinDiagram X Z}

omit [FiniteDimensional ℝ E] in
/-- The height of a ribbon point of a diagram lies between the faces. -/
lemma height_mem_of_mem_ribbons (T : SkeinDiagram X Y) {d : RibbonPoint V (I.prod 𝓘(ℝ)) (S × ℝ)}
    (hd : d ∈ T.picture.ribbons) : d.framed.proj.2 ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨e, t, ht, r, hr, rfl⟩ := hd
  obtain ⟨η, hη⟩ := T.collar
  exact IsCollarWidth.height_mem (T := T) hη e ht

omit [FiniteDimensional ℝ E] in
/-- A point of a coupon of a diagram is strictly between the faces. -/
lemma height_mem_of_mem_coupons (T : SkeinDiagram X Y)
    {c : (Icc (0 : ℝ × ℝ) 1 → S × ℝ) × CouponLabel V (CouponColour V)}
    (hc : c ∈ T.picture.coupons) (p : Icc (0 : ℝ × ℝ) 1) : (c.1 p).2 ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨c, rfl⟩ := hc
  obtain ⟨η, hη⟩ := T.collar
  have := IsCollarWidth.coupon_mem (T := T) hη c p.2
  exact ⟨hη.1.trans this.1, this.2.trans (by linarith [hη.1])⟩

omit [FiniteDimensional ℝ E] in
/-- Near a face, scaled into a slab, a diagram is on the lines over the points of that face. -/
lemma exists_isOnLine (T : SkeinDiagram X Y) (a b : ℝ) :
    ∃ η > 0, ∀ d ∈ T.picture.ribbons, ∀ v : TangentBundle (I.prod 𝓘(ℝ)) (S × ℝ),
      (d.framed.proj.2 ≤ η → IsOnLine X
        (tangentMap (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (slabScale a b) d.framed, v, d.colour)) ∧
      (1 - η ≤ d.framed.proj.2 → IsOnLine Y
        (tangentMap (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (slabScale a b) d.framed, v, d.colour)) := by
  obtain ⟨η, hη, hη2, heq⟩ := T.collar
  refine ⟨η, hη, fun d hd v => ⟨fun hh => ?_, fun hh => ?_⟩⟩
  · have hm : d ∈ (T.picture.restrict {z | z.2 ∉ Ioo η (1 - η)}).ribbons :=
      ⟨hd, fun h => absurd h.1 (not_lt.2 hh)⟩
    rw [show T.picture.restrict {z | z.2 ∉ Ioo η (1 - η)} = _ from heq] at hm
    rcases hm with ⟨i, y, hy, r, hr, rfl⟩ | ⟨i, y, hy, r, hr, rfl⟩
    · refine ⟨i, ?_⟩
      exact ⟨rfl, (congrArg (fun q : TangentBundle (I.prod 𝓘(ℝ)) (S × ℝ) => (q.2 : E × ℝ))
        (tangentMap_slabScale _)).trans (Prod.ext rfl (mul_zero _))⟩
    · have hh' : y ≤ η := hh
      linarith [hy.1]
  · have hm : d ∈ (T.picture.restrict {z | z.2 ∉ Ioo η (1 - η)}).ribbons :=
      ⟨hd, fun h => absurd h.2 (not_lt.2 hh)⟩
    rw [show T.picture.restrict {z | z.2 ∉ Ioo η (1 - η)} = _ from heq] at hm
    rcases hm with ⟨i, y, hy, r, hr, rfl⟩ | ⟨i, y, hy, r, hr, rfl⟩
    · have hh' : 1 - η ≤ y := hh
      linarith [hy.2]
    · refine ⟨i, ?_⟩
      exact ⟨rfl, (congrArg (fun q : TangentBundle (I.prod 𝓘(ℝ)) (S × ℝ) => (q.2 : E × ℝ))
        (tangentMap_slabScale _)).trans (Prod.ext rfl (mul_zero _))⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] [Category.{v} V] [MonoidalCategory V]
  [RightRigidCategory V] in
/-- The two halves of a column over a point meet in one decorated point. -/
lemma map_slabScale_half (p : S) (fr : E) (w : ℝ) (k : V) :
    ((tangentMap (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (slabScale 0 (1 / 2))
        (⟨(p, (1 : ℝ)), (fr, (0 : ℝ))⟩ : TangentBundle (I.prod 𝓘(ℝ)) (S × ℝ)),
      tangentMap (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (slabScale 0 (1 / 2))
        (⟨(p, (1 : ℝ)), ((0 : E), w)⟩ : TangentBundle (I.prod 𝓘(ℝ)) (S × ℝ)), k) :
          RibbonPoint V (I.prod 𝓘(ℝ)) (S × ℝ)) =
      (tangentMap (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (slabScale (1 / 2) 1)
        (⟨(p, (0 : ℝ)), (fr, (0 : ℝ))⟩ : TangentBundle (I.prod 𝓘(ℝ)) (S × ℝ)),
      tangentMap (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (slabScale (1 / 2) 1)
        (⟨(p, (0 : ℝ)), ((0 : E), w)⟩ : TangentBundle (I.prod 𝓘(ℝ)) (S × ℝ)), k) := by
  have hp : slabScale 0 (1 / 2) (p, (1 : ℝ)) = slabScale (1 / 2) 1 (p, (0 : ℝ)) :=
    Prod.ext rfl (by norm_num [slabScale])
  simp only [tangentMap_slabScale]
  refine Prod.ext (Bundle.TotalSpace.ext hp (heq_of_eq (Prod.ext rfl ?_)))
    (Prod.ext (Bundle.TotalSpace.ext hp (heq_of_eq (Prod.ext rfl ?_))) rfl)
  · show ((1 : ℝ) / 2 - 0) * 0 = (1 - 1 / 2) * 0
    ring
  · show ((1 : ℝ) / 2 - 0) * w = (1 - 1 / 2) * w
    ring

omit [FiniteDimensional ℝ E] in
/-- The halves of a stack are the stacked diagrams squeezed into them. -/
lemma IsStack.restrict_halves (h : T.IsStack T' U) :
    U.picture.restrict {z | z.2 ∈ Icc 0 (1 / 2)} = T.picture.map (slabScale 0 (1 / 2)) ∧
      U.picture.restrict {z | z.2 ∈ Icc (1 / 2) 1} = T'.picture.map (slabScale (1 / 2) 1) := by
  have e₁ : (fun z : S × ℝ => (z.1, z.2 / 2)) = slabScale 0 (1 / 2) :=
    funext fun z => Prod.ext rfl (by simp [slabScale]; ring)
  have e₂ : (fun z : S × ℝ => (z.1, (z.2 + 1) / 2)) = slabScale (1 / 2) 1 :=
    funext fun z => Prod.ext rfl (by simp [slabScale]; ring)
  have hU : U.picture = _ := h
  rw [e₁, e₂] at hU
  have hrange : ∀ z : S × ℝ, z.2 ∈ Icc (0 : ℝ) 1 →
      (slabScale 0 (1 / 2) z).2 ∈ Icc (0 : ℝ) (1 / 2) ∧
        (slabScale (1 / 2) 1 z).2 ∈ Icc (1 / 2 : ℝ) 1 := fun z hz =>
    ⟨(slabScale_snd_mem_Icc_iff (by norm_num) z).2 hz,
      (slabScale_snd_mem_Icc_iff (by norm_num) z).2 hz⟩
  obtain ⟨η, hη, hη2, heq⟩ := T.collar
  obtain ⟨η', hη', hη2', heq'⟩ := T'.collar
  refine ⟨?_, ?_⟩ <;> rw [hU] <;>
    refine Prod.ext (Set.ext fun d => ⟨fun hd => ?_, fun hd => ?_⟩)
      (Set.ext fun c => ⟨fun hc => ?_, fun hc => ?_⟩)
  · obtain ⟨hd | ⟨d', hd', rfl⟩, hh⟩ := hd
    · exact hd
    have hy : (1 / 2 : ℝ) + (1 - 1 / 2) * d'.framed.proj.2 ≤ 1 / 2 := hh.2
    have hy0 : d'.framed.proj.2 = 0 := by
      linarith [(height_mem_of_mem_ribbons T' hd').1]
    have hm : d' ∈ (T'.picture.restrict {z | z.2 ∉ Ioo η' (1 - η')}).ribbons :=
      ⟨hd', fun hm => by linarith [hm.1]⟩
    rw [show T'.picture.restrict {z | z.2 ∉ Ioo η' (1 - η')} = _ from heq'] at hm
    rcases hm with ⟨i, y, hy', r, hr, rfl⟩ | ⟨i, y, hy', r, hr, rfl⟩
    · obtain rfl : y = 0 := hy0
      refine ⟨(⟨((Y.point i).proj, (1 : ℝ)), (((Y.point i).2 : E), (0 : ℝ))⟩,
        ⟨((Y.point i).proj, (1 : ℝ)), ((0 : E), if Y.upward i then r else -r)⟩, Y.colour i),
        ?_,
          map_slabScale_half (E := E) (I := I) (Y.point i).proj ((Y.point i).2 : E) _ (Y.colour i)⟩
      exact ((Set.ext_iff.1 (congrArg Prod.fst heq) _).2
        (.inr ⟨i, 1, ⟨by linarith, le_rfl⟩, r, hr, rfl⟩)).1
    · have hy0' : y = 0 := hy0
      linarith [hy'.1]
  · obtain ⟨d', hd', rfl⟩ := hd
    exact ⟨.inl ⟨d', hd', rfl⟩, (hrange _ (height_mem_of_mem_ribbons T hd')).1⟩
  · obtain ⟨hc | ⟨c', hc', rfl⟩, p, hp⟩ := hc
    · exact hc
    have hp' : (slabScale (1 / 2) 1 (c'.1 p)).2 ≤ (1 / 2 : ℝ) := hp.2
    have := (slabScale_snd_mem_Ioo_iff (a := (1 / 2 : ℝ)) (b := 1) (by norm_num) (c'.1 p)).2
      (height_mem_of_mem_coupons T' hc' p)
    linarith [this.1]
  · obtain ⟨c', hc', rfl⟩ := hc
    refine ⟨.inl ⟨c', hc', rfl⟩, ⟨0, le_rfl, zero_le_one⟩, ?_⟩
    exact (hrange _ (Ioo_subset_Icc_self (height_mem_of_mem_coupons T hc' _))).1
  · obtain ⟨⟨d', hd', rfl⟩ | hd, hh⟩ := hd
    swap
    · exact hd
    have hy : (1 / 2 : ℝ) ≤ 0 + (1 / 2 - 0) * d'.framed.proj.2 := hh.1
    have hy1 : d'.framed.proj.2 = 1 := by
      linarith [(height_mem_of_mem_ribbons T hd').2]
    have hm : d' ∈ (T.picture.restrict {z | z.2 ∉ Ioo η (1 - η)}).ribbons :=
      ⟨hd', fun hm => by linarith [hm.2]⟩
    rw [show T.picture.restrict {z | z.2 ∉ Ioo η (1 - η)} = _ from heq] at hm
    rcases hm with ⟨i, y, hy', r, hr, rfl⟩ | ⟨i, y, hy', r, hr, rfl⟩
    · have hy1' : y = 1 := hy1
      linarith [hy'.2]
    · obtain rfl : y = 1 := hy1
      refine ⟨(⟨((Y.point i).proj, (0 : ℝ)), (((Y.point i).2 : E), (0 : ℝ))⟩,
        ⟨((Y.point i).proj, (0 : ℝ)), ((0 : E), if Y.upward i then r else -r)⟩, Y.colour i),
        ?_,
          (map_slabScale_half (E := E) (I := I) (Y.point i).proj ((Y.point i).2 : E) _
            (Y.colour i)).symm⟩
      exact ((Set.ext_iff.1 (congrArg Prod.fst heq') _).2
        (.inl ⟨i, 0, ⟨le_rfl, hη'.le⟩, r, hr, rfl⟩)).1
  · obtain ⟨d', hd', rfl⟩ := hd
    exact ⟨.inr ⟨d', hd', rfl⟩, (hrange _ (height_mem_of_mem_ribbons T' hd')).2⟩
  · obtain ⟨⟨c', hc', rfl⟩ | hc, p, hp⟩ := hc
    swap
    · exact hc
    have hp' : (1 / 2 : ℝ) ≤ (slabScale 0 (1 / 2) (c'.1 p)).2 := hp.1
    have := (slabScale_snd_mem_Ioo_iff (a := (0 : ℝ)) (b := 1 / 2) (by norm_num) (c'.1 p)).2
      (height_mem_of_mem_coupons T hc' p)
    linarith [this.2]
  · obtain ⟨c', hc', rfl⟩ := hc
    refine ⟨.inr ⟨c', hc', rfl⟩, ⟨0, le_rfl, zero_le_one⟩, ?_⟩
    exact (hrange _ (Ioo_subset_Icc_self (height_mem_of_mem_coupons T' hc' _))).2

omit [FiniteDimensional ℝ E] in
/-- Diagrams squeezed into the two halves are copies in slabs. -/
lemma isSlabCopy_halves
    (h₁ : U.picture.restrict {z | z.2 ∈ Icc 0 (1 / 2)} = T.picture.map (slabScale 0 (1 / 2)))
    (h₂ : U.picture.restrict {z | z.2 ∈ Icc (1 / 2) 1} = T'.picture.map (slabScale (1 / 2) 1)) :
    IsSlabCopy U T 0 (1 / 2) ∧ IsSlabCopy U T' (1 / 2) 1 := by
  obtain ⟨η, hη, hT⟩ := T.exists_isOnLine 0 (1 / 2)
  obtain ⟨η', hη', hT'⟩ := T'.exists_isOnLine (1 / 2) 1
  have low : ∀ d ∈ U.picture.ribbons, d.framed.proj.2 ≤ 1 / 2 →
      (d.framed.proj.2 ≤ η / 2 → IsOnLine X d) ∧
        (1 / 2 - η / 2 ≤ d.framed.proj.2 → IsOnLine Y d) := by
    intro d hd hh
    have hm : d ∈ (U.picture.restrict {z | z.2 ∈ Icc 0 (1 / 2)}).ribbons :=
      ⟨hd, (height_mem_of_mem_ribbons U hd).1, hh⟩
    rw [h₁] at hm
    obtain ⟨d', hd', rfl⟩ := hm
    constructor <;> intro hle
    · have hle' : 0 + (1 / 2 - 0) * d'.framed.proj.2 ≤ η / 2 := hle
      exact (hT d' hd' _).1 (by linarith)
    · have hle' : 1 / 2 - η / 2 ≤ 0 + (1 / 2 - 0) * d'.framed.proj.2 := hle
      exact (hT d' hd' _).2 (by linarith)
  have high : ∀ d ∈ U.picture.ribbons, 1 / 2 ≤ d.framed.proj.2 →
      (d.framed.proj.2 ≤ 1 / 2 + η' / 2 → IsOnLine Y d) ∧
        (1 - η' / 2 ≤ d.framed.proj.2 → IsOnLine Z d) := by
    intro d hd hh
    have hm : d ∈ (U.picture.restrict {z | z.2 ∈ Icc (1 / 2) 1}).ribbons :=
      ⟨hd, hh, (height_mem_of_mem_ribbons U hd).2⟩
    rw [h₂] at hm
    obtain ⟨d', hd', rfl⟩ := hm
    constructor <;> intro hle
    · have hle' : 1 / 2 + (1 - 1 / 2) * d'.framed.proj.2 ≤ 1 / 2 + η' / 2 := hle
      exact (hT' d' hd' _).1 (by linarith)
    · have hle' : 1 - η' / 2 ≤ 1 / 2 + (1 - 1 / 2) * d'.framed.proj.2 := hle
      exact (hT' d' hd' _).2 (by linarith)
  refine ⟨⟨le_rfl, by norm_num, by norm_num, h₁,
    ⟨η / 2, half_pos hη, fun d hd hh => ?_⟩, ⟨η' / 2, half_pos hη', fun d hd hh => ?_⟩⟩,
    ⟨by norm_num, by norm_num, le_rfl, h₂,
    ⟨η / 2, half_pos hη, fun d hd hh => ?_⟩, ⟨η' / 2, half_pos hη', fun d hd hh => ?_⟩⟩⟩
  · exact (low d hd (by linarith [hh.2])).1 (hh.2.trans (half_pos hη).le)
  · exact (high d hd hh.1).1 hh.2
  · exact (low d hd hh.2).2 hh.1
  · exact (high d hd (by linarith [hh.1])).2 (by linarith [hh.1])

omit [FiniteDimensional ℝ E] in
/-- A diagram whose halves are two diagrams squeezed is their stack. -/
lemma isStack_of_halves
    (h₁ : U.picture.restrict {z | z.2 ∈ Icc 0 (1 / 2)} = T.picture.map (slabScale 0 (1 / 2)))
    (h₂ : U.picture.restrict {z | z.2 ∈ Icc (1 / 2) 1} = T'.picture.map (slabScale (1 / 2) 1)) :
    T.IsStack T' U := by
  have e₁ : (fun z : S × ℝ => (z.1, z.2 / 2)) = slabScale 0 (1 / 2) :=
    funext fun z => Prod.ext rfl (by simp [slabScale]; ring)
  have e₂ : (fun z : S × ℝ => (z.1, (z.2 + 1) / 2)) = slabScale (1 / 2) 1 :=
    funext fun z => Prod.ext rfl (by simp [slabScale]; ring)
  unfold IsStack
  rw [e₁, e₂, ← h₁, ← h₂]
  refine Prod.ext (Set.ext fun d => ⟨fun hd => ?_, fun hd => hd.elim (fun h => h.1) fun h => h.1⟩)
    (Set.ext fun c => ⟨fun hc => ?_, fun hc => hc.elim (fun h => h.1) fun h => h.1⟩)
  · have hm := height_mem_of_mem_ribbons U hd
    rcases le_total d.framed.proj.2 (1 / 2) with h' | h'
    exacts [.inl ⟨hd, hm.1, h'⟩, .inr ⟨hd, h', hm.2⟩]
  · have hm := height_mem_of_mem_coupons U hc ⟨0, le_rfl, zero_le_one⟩
    rcases le_total (c.1 ⟨0, le_rfl, zero_le_one⟩).2 (1 / 2) with h' | h'
    exacts [.inl ⟨hc, _, hm.1.le, h'⟩, .inr ⟨hc, _, h', hm.2.le⟩]

omit [FiniteDimensional ℝ E] in
/-- Stacking respects isotopy: isotopies of the two diagrams lift to every stack of them. -/
theorem IsStack.exists_isIsotopic [T2Space S] (h : T.IsStack T' U) {T₁ : SkeinDiagram X Y}
    {T₁' : SkeinDiagram Y Z} (hT : T.IsIsotopic T₁) (hT' : T'.IsIsotopic T₁') :
    ∃ U₁ : SkeinDiagram X Z, U.IsIsotopic U₁ ∧ T₁.IsStack T₁' U₁ := by
  obtain ⟨h₁, h₂⟩ := h.restrict_halves
  obtain ⟨U₂, hU₂, hc₂, hout₂⟩ := (isSlabCopy_halves h₁ h₂).1.exists_isotopic hT
  have hsub₂ : {z : S × ℝ | z.2 ∈ Icc (1 / 2) 1} ⊆ {z | z.2 ∉ Ioo (0 : ℝ) (1 / 2)} :=
    fun z hz hm => absurd hm.2 (not_lt.2 hz.1)
  have h₂' := congrArg (RibbonPicture.restrict · {z : S × ℝ | z.2 ∈ Icc (1 / 2) 1}) hout₂
  simp only [RibbonPicture.restrict_restrict _ hsub₂, h₂] at h₂'
  obtain ⟨U₁, hU₁, hc₁, hout₁⟩ := (isSlabCopy_halves hc₂.picture_eq h₂').2.exists_isotopic hT'
  have hsub₁ : {z : S × ℝ | z.2 ∈ Icc 0 (1 / 2)} ⊆ {z | z.2 ∉ Ioo (1 / 2 : ℝ) 1} :=
    fun z hz hm => absurd hm.1 (not_lt.2 hz.2)
  have h₁' := congrArg (RibbonPicture.restrict · {z : S × ℝ | z.2 ∈ Icc 0 (1 / 2)}) hout₁
  simp only [RibbonPicture.restrict_restrict _ hsub₁, hc₂.picture_eq] at h₁'
  exact ⟨U₁, hU₂.trans _ _ _ hU₁, isStack_of_halves h₁' hc₁.picture_eq⟩

end Canon.SkeinDiagram

end
