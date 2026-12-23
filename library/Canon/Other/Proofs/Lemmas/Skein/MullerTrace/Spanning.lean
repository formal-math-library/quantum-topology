import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.ValueLemmas
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.SpanningRelations
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.SpanningResolution

/-!
# Simple multicurves span the Muller algebra

When the marked points are on the boundary, the classes of the links of simple multicurves with
simultaneous ends span the Muller algebra as a module, provided that crossings can be resolved and
that diagrams without crossings can be moved into general position: crossings are resolved, a
product of crossingless links is a link, and a trivial curve is split off as a number.
-/

noncomputable section

open Set Metric
open scoped Manifold ContDiff

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

namespace CurveDiagram.IsCrossingless

variable {G : CurveDiagram S}

/-- A curve which bounds a disc is split off as a number, when the marked points are on the
boundary: zero for an arc and `-v⁴ - v⁻⁴` for a loop. -/
lemma exists_mk_single_eq_smul_one (hS : S.BoundaryMarked) (hG : G.IsCrossingless)
    {i : Fin G.numCurves} {f : closedBall (0 : ℂ) 1 → S.carrier} (hf : Topology.IsEmbedding f)
    (hcomp : f '' {z | ‖(z : ℂ)‖ = 1} = G.component i) (h₁ : (G.single i).IsCrossingless)
    (R : Type*) [CommRing R] (v : Rˣ) :
    ∃ c : R, (c = 0 ∨ c = -((v ^ (4 : ℤ) : Rˣ) : R) - ((v ^ (-4 : ℤ) : Rˣ) : R)) ∧
      MullerAlgebra.mk R v h₁.flatLink = c • 1 := by
  have hno := openDisc_inter_marked_eq_empty hS hf
  have hopen : Disjoint (f '' {z | ‖(z : ℂ)‖ < 1}) (G.component i) := by
    rw [← hcomp, disjoint_image_iff hf.injective, disjoint_left]
    exact fun z h1 h2 => (ne_of_lt (show ‖(z : ℂ)‖ < 1 from h1)) h2
  cases hi : G.isArc i with
  | true =>
    refine ⟨0, .inl rfl, ?_⟩
    rw [zero_smul]
    refine MullerAlgebra.mk_eq_zero_of_hasMonogon (L := h₁.flatLink)
      ⟨(0 : Fin 1), hi, hG.ends_eq_of_component_eq_circle hi hf hcomp,
        fun j hj => absurd (Subsingleton.elim (α := Fin 1) j 0) hj, f, hf, hcomp, ?_⟩
    show Disjoint _ ((G.single i).image ∪ S.marked)
    rw [image_single, disjoint_union_right]
    exact ⟨hopen, disjoint_iff_inter_eq_empty.2 hno⟩
  | false =>
    refine ⟨_, .inr rfl, ?_⟩
    rw [← MullerAlgebra.mk_empty_eq_one (S := S) (R := R) (v := v)]
    refine MullerAlgebra.mk_eq_smul_of_isUnknotRemoval (L := h₁.flatLink) ⟨?_, ?_⟩
    · refine ⟨f, hf, ?_, ?_, ?_, by rw [hno, ncard_empty], ?_⟩
      · show _ ⊆ (G.single i).image
        rw [image_single, hcomp]
      · rintro x hx
        obtain ⟨t, -, rfl⟩ := hcomp.le hx
        exact G.isTransverse.2.2.2.2.1 i t (by rw [hi]; trivial)
      · show Disjoint _ (G.single i).image
        rwa [image_single]
      · show (CurveDiagram.empty S).image = (G.single i).image \ _
        rw [image_single, hcomp, sdiff_self, image_empty]
    · rw [h₁.flatLink_isOver]
      funext x u w
      exact eq_false fun ⟨j, _⟩ => j.elim0

/-- One curve over others of a diagram without crossings is, up to a power of `v`, all of them
with simultaneous ends. -/
lemma exists_mk_eq_smul_mul (hS : S.BoundaryMarked) (hG : G.IsCrossingless) {n : ℕ}
    {e : Fin (n + 1) → Fin G.numCurves} (he : Function.Injective e)
    (h₁ : (G.single (e 0)).IsCrossingless)
    (h₂ : (G.select (e ∘ Fin.succ) (he.comp (Fin.succ_injective n))).IsCrossingless)
    (R : Type*) [CommRing R] (v : Rˣ) :
    ∃ z : ℤ, MullerAlgebra.mk R v (hG.select he).flatLink =
      ((v ^ z : Rˣ) : R) •
        (MullerAlgebra.mk R v h₁.flatLink * MullerAlgebra.mk R v h₂.flatLink) := by
  let c : Fin (n + 1) → ℝ := fun k => if k = 0 then 1 else 0
  let L : Link S := Link.ofHeights (G.select e he) c
    fun i j s hs t ht hij hne => absurd (hG.select he i j s hs t ht hij) hne
  have hu := isUnion_single_select he
  have hsup : Link.IsSuperposition h₁.flatLink h₂.flatLink L := by
    refine ⟨hu, fun x u w => ⟨?_, ?_⟩⟩
    · rintro ⟨i, s, hs, j, t, ht, hi, hj, hlt, hu', hw'⟩
      replace hlt : c j < c i := hlt
      have key : ∀ a b : Fin (n + 1), c b < c a → a = 0 ∧ b ≠ 0 := fun a b h => by
        simp only [c] at h
        split_ifs at h <;> first | (constructor <;> assumption) | norm_num at h
      obtain ⟨rfl, hj0⟩ := key i j hlt
      obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 hj0
      exact .inr (.inr ⟨⟨(0 : Fin 1), s, hs, hi, hu'⟩, ⟨k, t, ht, hj, hw'⟩⟩)
    · rintro (h | h | ⟨⟨a, s, hs, hi, hu'⟩, ⟨b, t, ht, hj, hw'⟩⟩)
      · rw [h₁.flatLink_isOver] at h; exact h.elim
      · rw [h₂.flatLink_isOver] at h; exact h.elim
      · refine ⟨(0 : Fin (n + 1)), s, hs, b.succ, t, ht, hi, hj, ?_, hu', hw'⟩
        show (if (b.succ : Fin (n + 1)) = 0 then (1 : ℝ) else 0) <
          if (0 : Fin (n + 1)) = 0 then 1 else 0
        rw [if_pos rfl, if_neg (Fin.succ_ne_zero b)]
        exact one_pos
  obtain ⟨k, hk⟩ := exists_mk_eq_smul_flatLink (L := L) hS (hG.select he) R v
  refine ⟨-k, ?_⟩
  rw [MullerAlgebra.mk_mul_mk_of_isSuperposition hsup, hk, smul_smul, ← Units.val_mul,
    ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, one_smul]
  rfl

/-- A link of a diagram without crossings is a combination of links of simple multicurves. -/
theorem mk_mem_span_irreducible (hS : S.BoundaryMarked) (R : Type*) [CommRing R] (v : Rˣ)
    (hG : G.IsCrossingless) :
    MullerAlgebra.mk R v hG.flatLink ∈ Submodule.span R (MullerAlgebra.mk R v ''
      {L : Link S | L.IsIrreducible ∧ ∀ i t, L.height i t = 0}) := by
  induction hn : G.numCurves generalizing G with
  | zero =>
    have hempty : IsEmpty (Fin G.numCurves) := by rw [hn]; infer_instance
    exact Submodule.subset_span
      ⟨hG.flatLink, ⟨⟨hG, fun i => isEmptyElim (α := Fin G.numCurves) i⟩, fun _ _ => rfl⟩, rfl⟩
  | succ n ih =>
    by_cases hirr : G.IsIrreducible
    · exact Submodule.subset_span ⟨hG.flatLink, ⟨hirr, fun _ _ => rfl⟩, rfl⟩
    obtain ⟨i, hi⟩ : ∃ i, ∃ f : closedBall (0 : ℂ) 1 → S.carrier, Topology.IsEmbedding f ∧
        f '' {z | ‖(z : ℂ)‖ = 1} = G.component i := by
      by_contra hcon
      exact hirr ⟨hG, fun i ⟨f, hf, hc, _⟩ => hcon ⟨i, f, hf, hc⟩⟩
    obtain ⟨f, hf, hcomp⟩ := hi
    let i' : Fin (n + 1) := Fin.cast hn i
    let e : Fin (n + 1) → Fin G.numCurves := fun k =>
      Fin.cast hn.symm (Fin.cases i' i'.succAbove k)
    have he : Function.Injective e := (Fin.cast_injective _).comp (Fin.cons_injective_iff.2
      ⟨by rintro ⟨k, hk⟩; exact Fin.succAbove_ne i' k hk, Fin.succAbove_right_injective⟩)
    have hsurj : Function.Surjective e :=
      ((Finite.injective_iff_bijective).1
        (show Function.Injective (e ∘ Fin.cast hn) from he.comp (Fin.cast_injective _))).2.of_comp
    have himg : G.image = (G.select e he).image :=
      (hsurj.iUnion_comp G.component).symm
    have h₁ : (G.single (e 0)).IsCrossingless := fun a b s hs t ht h =>
      ⟨Subsingleton.elim (α := Fin 1) a b, (hG _ _ s hs t ht h).2⟩
    have h₂ : (G.select (e ∘ Fin.succ) (he.comp (Fin.succ_injective n))).IsCrossingless :=
      hG.select _
    have h0 : e 0 = i := by simp [e, i']
    obtain ⟨c, -, hc⟩ := hG.exists_mk_single_eq_smul_one hS hf (h0 ▸ hcomp) h₁ R v
    obtain ⟨d, hd⟩ := hG.exists_mk_eq_smul_mul hS he h₁ h₂ R v
    rw [MullerAlgebra.mk_eq_of_isHomotopic
        (hG.flatLink_isHomotopic_of_image_eq (hG.select he) himg),
      hd, hc, smul_mul_assoc, one_mul]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (ih h₂ rfl))

end CurveDiagram.IsCrossingless

namespace MullerAlgebra

variable (S) (R : Type*) [CommRing R] (v : Rˣ)

/-- The classes of simple multicurves with simultaneous ends span the Muller algebra, provided that
crossings can be resolved and that diagrams without crossings can be moved into general
position. -/
theorem span_irreducible_of_crossingCalculus (hS : S.BoundaryMarked)
    (hC : CrossingCalculus S)
    (hgen : ∀ A B : CurveDiagram S, B.IsCrossingless →
      ∃ B', B.IsIsotopic B' ∧ B'.IsCrossingless ∧ A.IsInGeneralPosition B') :
    Submodule.span R (mk R v '' {L : Link S | L.IsIrreducible ∧ ∀ i t, L.height i t = 0}) = ⊤ := by
  set V := Submodule.span R (mk R v '' {L : Link S | L.IsIrreducible ∧ ∀ i t, L.height i t = 0})
  have hL : ∀ L : Link S, mk R v L ∈ V := fun L => by
    induction hn : L.crossingPoints.ncard using Nat.strong_induction_on generalizing L with
    | _ n ih =>
      rcases eq_empty_or_nonempty L.crossingPoints with h0 | ⟨x, hx⟩
      · have hc := CurveDiagram.crossingPoints_eq_empty_iff.1 h0
        obtain ⟨k, hk⟩ := hc.exists_mk_eq_smul_flatLink hS R v
        rw [hk]
        exact Submodule.smul_mem _ _ (hc.mk_mem_span_irreducible hS R v)
      obtain ⟨φ, hw, rfl, hU⟩ := hC.exists_window hx
        ((L.crossingPoints \ {x})ᶜ)
        (((L.finite_crossingPoints.sdiff).isClosed.isOpen_compl).mem_nhds fun h => h.2 rfl)
      obtain ⟨DA, DB, hr⟩ := hC.exists_resolution hw
      obtain ⟨hA, hB⟩ := hC.crossingPoints_resolution hr hx
      have hsq : L.crossingPoints ∩ φ '' modelSquare ⊆ {φ 0} := fun y ⟨hy, z, _, hz⟩ =>
        by_contra fun hne => hU ⟨z, hz⟩ ⟨hy, hne⟩
      have hdis : ∀ X : CurveDiagram S, X.crossingPoints = L.crossingPoints \ {φ 0} →
          Disjoint X.crossingPoints (windowCore φ) := fun X hX => disjoint_left.2 fun y hy hw =>
        (hX.le hy).2 (hsq ⟨(hX.le hy).1,
          windowCore_subset_smallWindow.trans smallWindow_subset hw⟩)
      obtain ⟨LA, LB, ht, hAB⟩ := Link.exists_isKauffmanTriple hr (hdis DA hA) (hdis DB hB)
      have hlt : (L.crossingPoints \ {φ 0}).ncard < n :=
        hn ▸ ncard_sdiff_singleton_lt_of_mem hx L.finite_crossingPoints
      have hsub : LA.crossingPoints = L.crossingPoints \ {φ 0} ∧
          LB.crossingPoints = L.crossingPoints \ {φ 0} := by
        rcases hAB with ⟨hA', hB'⟩ | ⟨hA', hB'⟩ <;> rw [hA', hB']
        exacts [⟨hA, hB⟩, ⟨hB, hA⟩]
      rw [mk_kauffman ht]
      exact V.add_mem (V.smul_mem _ (ih _ hlt _ (by rw [hsub.1])))
        (V.smul_mem _ (ih _ hlt _ (by rw [hsub.2])))
  have hmul : ∀ a ∈ V, ∀ b ∈ V, a * b ∈ V := fun a ha b hb => by
    induction ha, hb using Submodule.span_induction₂ with
    | mem_mem a b ha hb =>
      obtain ⟨X, ⟨hX, hX0⟩, rfl⟩ := ha
      obtain ⟨Y, ⟨hY, hY0⟩, rfl⟩ := hb
      obtain ⟨B, hYB, hB, hXB⟩ := hgen X.toCurveDiagram Y.toCurveDiagram hY.1
      have hXf : mk R v X = mk R v hX.1.flatLink := mk_eq_of_isHomotopic (.of_eq rfl
        ((funext fun _ => funext₂ fun _ _ => eq_false (Link.not_isOver_of_const hX0)).trans
          hX.1.flatLink_isOver.symm))
      have hYf : mk R v Y = mk R v hY.1.flatLink := mk_eq_of_isHomotopic (.of_eq rfl
        ((funext fun _ => funext₂ fun _ _ => eq_false (Link.not_isOver_of_const hY0)).trans
          hY.1.flatLink_isOver.symm))
      rw [hXf, hYf, mk_eq_of_isHomotopic
        (CurveDiagram.IsCrossingless.flatLink_isHomotopic_of_isIsotopic hYB hY.1 hB)]
      let L : Link S := Link.ofHeights hXB.union
        (Fin.append (fun _ : Fin X.numCurves => (1 : ℝ)) (fun _ : Fin B.numCurves => 0)) ?_
      swap
      · intro i j s hs t ht he hne
        induction i using Fin.addCases <;> induction j using Fin.addCases <;>
          simp [CurveDiagram.IsInGeneralPosition.union] at hs ht he hne ⊢
        · obtain ⟨h1, k, h2⟩ := hX.1 _ _ s hs t ht he
          exact (hne h1 k h2).elim
        · obtain ⟨h1, k, h2⟩ := hB _ _ s hs t ht he
          exact (hne h1 k h2).elim
      have hsup : Link.IsSuperposition hX.1.flatLink hB.flatLink L := by
        refine ⟨hXB.isUnion, fun x u w => ⟨?_, ?_⟩⟩
        · rintro ⟨i, s, hs, j, t, ht, hi, hj, hlt, hu, hw⟩
          induction i using Fin.addCases <;> induction j using Fin.addCases <;>
            simp [L, Link.ofHeights, CurveDiagram.IsInGeneralPosition.union,
              CurveDiagram.IsStrandDirection] at hlt hs ht hi hj hu hw
          · exact .inr (.inr ⟨⟨_, s, hs, hi, hu⟩, ⟨_, t, ht, hj, hw⟩⟩)
          · exact absurd hlt (by norm_num)
        · rintro (h | h | ⟨⟨i, s, hs, hi, hu⟩, ⟨j, t, ht, hj, hw⟩⟩)
          · rw [hX.1.flatLink_isOver] at h; exact h.elim
          · rw [hB.flatLink_isOver] at h; exact h.elim
          · change Fin X.numCurves at i
            change Fin B.numCurves at j
            refine ⟨Fin.castAdd _ i, s, ?_, Fin.natAdd _ j, t, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
              simp [L, Link.ofHeights, CurveDiagram.IsInGeneralPosition.union,
                CurveDiagram.IsStrandDirection, CurveDiagram.IsCrossingless.flatLink]
                at hs ht hi hj hu hw ⊢ <;>
              first | exact hs | exact ht | exact hi | exact hj | exact hu | exact hw
      rw [mk_mul_mk_of_isSuperposition hsup]
      exact hL L
    | zero_left y hy => rw [zero_mul]; exact zero_mem _
    | zero_right x hx => rw [mul_zero]; exact zero_mem _
    | add_left x y z _ _ _ h₁ h₂ => rw [add_mul]; exact add_mem h₁ h₂
    | add_right x y z _ _ _ h₁ h₂ => rw [mul_add]; exact add_mem h₁ h₂
    | smul_left r x y _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h
    | smul_right r x y _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h
  refine eq_top_iff.2 fun y _ => ?_
  obtain ⟨p, rfl⟩ := RingQuot.mkAlgHom_surjective R (mullerRelation S R v) y
  induction p using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, ← mk_empty_eq_one (R := R) (v := v)]
    exact V.smul_mem _ (hL _)
  | grade1 L => exact hL L
  | mul a b ha hb => rw [map_mul]; exact hmul _ (ha trivial) _ (hb trivial)
  | add a b ha hb => rw [map_add]; exact V.add_mem (ha trivial) (hb trivial)

/-- The classes of links span the Muller algebra as a module, under the same provisos. -/
theorem span_range_mk_of_crossingCalculus (hS : S.BoundaryMarked)
    (hC : CrossingCalculus S)
    (hgen : ∀ A B : CurveDiagram S, B.IsCrossingless →
      ∃ B', B.IsIsotopic B' ∧ B'.IsCrossingless ∧ A.IsInGeneralPosition B') :
    Submodule.span R (range (mk R v (S := S))) = ⊤ :=
  eq_top_iff.2 ((span_irreducible_of_crossingCalculus S R v hS hC hgen).ge.trans
    (Submodule.span_mono (image_subset_range _ _)))

end MullerAlgebra

end Canon.MarkedSurface

end
