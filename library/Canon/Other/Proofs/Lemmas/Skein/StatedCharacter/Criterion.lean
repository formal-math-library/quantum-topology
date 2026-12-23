import Canon.Other.Proofs.Lemmas.Skein.StatedCharacter.Determined
import Canon.Other.Proofs.Lemmas.Skein.Stated.Invariants
import Canon.Other.Proofs.Skein.Stated.Stack
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.Order.IntermediateValue

/-!
# Tangles without loops whose arcs have opposite signs

The property holds exactly when every function on the positive ends extends uniquely to a
continuous two-valued function on the tangle. In a tangle without loops a segment is separated by
such a function on the rest of the tangle.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

namespace StatedTangle

/-- There are no loops, and the two ends of each arc have different signs. -/
def HasOppositeSigns (α : StatedTangle F) : Prop :=
  α.numLoops = 0 ∧ ∀ i, α.state (i, false) ≠ α.state (i, true)

/-- The positions of the positive ends. -/
def plusPoints (α : StatedTangle F) : Set (F × ℝ) := {x | (x, 1) ∈ α.statedEnds}

/-- A component of a tangle. -/
def component (α : StatedTangle F) : Fin α.numLoops ⊕ Fin α.numArcs → Set (F × ℝ) :=
  Sum.elim (fun i => range fun t => (α.loop i t).proj) fun i =>
    (fun t => (α.arc i t).proj) '' Icc 0 1

lemma iUnion_component (α : StatedTangle F) : ⋃ c, α.component c = α.image := by
  simp only [Tangle.image, Tangle.support, image_union, image_iUnion, iUnion_sum, component,
    Sum.elim_inl, Sum.elim_inr, ← range_comp, image_image]
  rfl

lemma pairwise_disjoint_component (α : StatedTangle F) :
    Pairwise (Disjoint on α.component) := by
  rintro (i | i) (j | j) hne <;> rw [onFun, Set.disjoint_left]
  · rintro _ ⟨s, rfl⟩ ⟨t, e⟩
    exact hne (congrArg _ (α.isTangleBand.loops.injective i j s t e.symm).1)
  · rintro _ ⟨s, rfl⟩ ⟨t, ht, e⟩
    exact α.isTangleBand.disjoint i j s t ht e.symm
  · rintro _ ⟨s, hs, rfl⟩ ⟨t, e⟩
    exact α.isTangleBand.disjoint j i t s hs e
  · rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, e⟩
    exact hne (congrArg _ (α.isTangleBand.injective i j s hs t ht e.symm).1)

lemma continuous_loop_proj (α : StatedTangle F) (i : Fin α.numLoops) :
    Continuous fun t => (α.loop i t).proj :=
  (FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin 2) × ℝ) _).comp
    (α.isTangleBand.loops.smooth i).continuous

lemma continuousOn_arc_proj (α : StatedTangle F) (i : Fin α.numArcs) :
    ContinuousOn (fun t => (α.arc i t).proj) (Icc 0 1) :=
  (FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin 2) × ℝ) _).comp_continuousOn
    (α.isTangleBand.smooth i).continuousOn

lemma isPreconnected_component (α : StatedTangle F) :
    ∀ c, IsPreconnected (α.component c)
  | .inl i => isPreconnected_range (α.continuous_loop_proj i)
  | .inr i => isPreconnected_Icc.image _ (α.continuousOn_arc_proj i)

lemma isCompact_component (α : StatedTangle F) : ∀ c, IsCompact (α.component c)
  | .inl i => by
    have hp : Periodic (fun t => (α.loop i t).proj) 1 := fun t =>
      congrArg Bundle.TotalSpace.proj (α.isTangleBand.loops.periodic i t)
    rw [component, Sum.elim_inl, ← hp.image_Icc one_pos 0]
    exact isCompact_Icc.image (α.continuous_loop_proj i)
  | .inr i => isCompact_Icc.image_of_continuousOn (α.continuousOn_arc_proj i)

lemma isCompact_image (α : StatedTangle F) : IsCompact α.image :=
  α.iUnion_component ▸ isCompact_iUnion α.isCompact_component

lemma component_subset_image (α : StatedTangle F) (c) : α.component c ⊆ α.image :=
  α.iUnion_component ▸ subset_iUnion α.component c

lemma endPoint_mem_component (α : StatedTangle F) (p : α.End) :
    (α.endPoint p).proj ∈ α.component (.inr p.1) :=
  ⟨endTime p.2, by rcases p with ⟨i, b⟩; cases b <;> simp [endTime], rfl⟩

lemma plusPoints_subset_image (α : StatedTangle F) : α.plusPoints ⊆ α.image := by
  rintro x ⟨p, hp⟩
  obtain ⟨rfl, -⟩ := Prod.mk_inj.1 hp
  exact α.component_subset_image _ (α.endPoint_mem_component p)

lemma endPoint_proj_inj (α : StatedTangle F) {p q : α.End}
    (h : (α.endPoint p).proj = (α.endPoint q).proj) : p = q := by
  have m : ∀ b, endTime b ∈ Icc (0 : ℝ) 1 := fun b => by cases b <;> simp [endTime]
  obtain ⟨h₁, h₂⟩ := α.isTangleBand.injective _ _ _ (m p.2) _ (m q.2) h
  refine Prod.ext h₁ ?_
  rcases p with ⟨i, b⟩
  rcases q with ⟨j, c⟩
  cases b <;> cases c <;> simp_all [endTime]

lemma endPoint_mem_plusPoints_iff (α : StatedTangle F) (p : α.End) :
    (α.endPoint p).proj ∈ α.plusPoints ↔ α.state p = 1 := by
  refine ⟨fun ⟨q, hq⟩ => ?_, fun h => ⟨p, Prod.ext rfl h⟩⟩
  obtain ⟨e, hs⟩ := Prod.mk_inj.1 hq
  rw [← α.endPoint_proj_inj e]
  exact hs

variable [T2Space F]

/-- Every function on the positive ends extends uniquely to the tangle exactly when there are no
loops and the signs at the ends of each arc differ. -/
theorem hasOppositeSigns_iff_determines (α : StatedTangle F) :
    α.HasOppositeSigns ↔ StatedCharacter.Determines α.image α.plusPoints := by
  classical
  have hconst : ∀ f : F × ℝ → ZMod 2, ContinuousOn f α.image → ∀ c, ∀ x ∈ α.component c,
      ∀ y ∈ α.component c, f x = f y := fun f hf c x hx y hy =>
    (α.isPreconnected_component c).constant (hf.mono (α.component_subset_image c)) hx hy
  constructor
  · rintro ⟨hl, ha⟩
    have hex : ∀ i, ∃ b, α.state (i, b) = 1 ∧ α.state (i, !b) ≠ 1 := fun i => by
      rcases Int.units_eq_one_or (α.state (i, false)) with h | h
      · exact ⟨false, h, fun h' => ha i (h.trans h'.symm)⟩
      · refine ⟨true, (Int.units_eq_one_or _).resolve_right fun h' => ha i (h.trans h'.symm), ?_⟩
        simp [h]
    choose b hb hb' using hex
    refine ⟨fun f hf hfP x hx => ?_, fun φ => ?_⟩
    · rw [← α.iUnion_component, mem_iUnion] at hx
      obtain ⟨(i | i), hx⟩ := hx
      · exact absurd i.isLt (by omega)
      rw [hconst f hf _ x hx _ (α.endPoint_mem_component (i, b i))]
      exact hfP ((α.endPoint_mem_plusPoints_iff _).2 (hb i))
    · obtain ⟨f, hf, hfc⟩ := StatedCharacter.exists_continuousOn_eqOn_const α.component
        (fun c => (α.isCompact_component c).isClosed) α.pairwise_disjoint_component
        (Sum.elim (fun _ => 0) fun i => φ (α.endPoint (i, b i)).proj)
      refine ⟨f, α.iUnion_component ▸ hf, ?_⟩
      rintro x ⟨⟨i, c⟩, hp⟩
      obtain ⟨rfl, hs⟩ := Prod.mk_inj.1 hp
      obtain rfl : c = b i := by
        by_contra hc
        exact hb' i (by rwa [← Bool.eq_not.2 hc])
      exact hfc (.inr i) (α.endPoint_mem_component (i, b i))
  · rintro ⟨hu, he⟩
    have hempty : ∀ c, ∀ x ∈ α.component c, (α.component c ∩ α.plusPoints).Nonempty := by
      intro c x hx
      by_contra hno
      obtain ⟨f, hf, hfc⟩ := StatedCharacter.exists_continuousOn_eqOn_const α.component
        (fun c => (α.isCompact_component c).isClosed) α.pairwise_disjoint_component (Pi.single c 1)
      have h0 := hu f (α.iUnion_component ▸ hf) (fun y hy => by
        obtain ⟨d, hd⟩ := mem_iUnion.1 (α.iUnion_component.symm ▸ α.plusPoints_subset_image hy)
        have hne : d ≠ c := by rintro rfl; exact hno ⟨y, hd, hy⟩
        simp [hfc d hd, Pi.single_eq_of_ne hne]) (α.component_subset_image c hx)
      simp [hfc c hx] at h0
    refine ⟨?_, fun i he' => ?_⟩
    · by_contra hl
      let i : Fin α.numLoops := ⟨0, Nat.pos_of_ne_zero hl⟩
      obtain ⟨y, hy, p, hp⟩ := hempty (.inl i) _ (mem_range_self 0)
      obtain ⟨rfl, -⟩ := Prod.mk_inj.1 hp
      exact Set.disjoint_left.1 (α.pairwise_disjoint_component (by simp)) hy
        (α.endPoint_mem_component p)
    rcases Int.units_eq_one_or (α.state (i, false)) with hs | hs
    · obtain ⟨f, hf, hfP⟩ := he fun x => if x = (α.endPoint (i, false)).proj then 1 else 0
      have e₁ := hfP ((α.endPoint_mem_plusPoints_iff _).2 hs)
      have e₂ := hfP ((α.endPoint_mem_plusPoints_iff (i, true)).2 (he' ▸ hs))
      rw [hconst f hf _ _ (α.endPoint_mem_component (i, false)) _
        (α.endPoint_mem_component (i, true)), e₂] at e₁
      simp only [↓reduceIte] at e₁
      rw [if_neg fun h => by simpa using α.endPoint_proj_inj h] at e₁
      exact zero_ne_one e₁
    · obtain ⟨y, hy, ⟨j, c⟩, hp⟩ := hempty (.inr i) _ (α.endPoint_mem_component (i, false))
      obtain ⟨rfl, hc⟩ := Prod.mk_inj.1 hp
      obtain rfl : j = i := by
        by_contra hji
        exact Set.disjoint_left.1 (α.pairwise_disjoint_component (by simpa using Ne.symm hji)) hy
          (α.endPoint_mem_component (j, c))
      cases c
      · simp [hs] at hc
      · simp [← he', hs] at hc

/-- In a tangle without loops an injective segment is separated on the rest of the tangle by a
two-valued function. -/
theorem exists_separation {α : StatedTangle F} (hl : α.numLoops = 0) {γ : ℝ → F × ℝ}
    (hγ : ContinuousOn γ (Icc 0 1)) (hinj : InjOn γ (Icc 0 1))
    (hmaps : MapsTo γ (Icc 0 1) α.image) :
    ∃ f : F × ℝ → ZMod 2,
      ContinuousOn f (α.image \ γ '' Ioo 0 1) ∧ f (γ 0) + f (γ 1) = 1 := by
  classical
  obtain ⟨(k | i), hi⟩ := mem_iUnion.1
    (α.iUnion_component.symm ▸ hmaps (left_mem_Icc.2 zero_le_one) : γ 0 ∈ ⋃ c, α.component c)
  · exact absurd k.isLt (by omega)
  obtain ⟨f₀, hf₀, hfc₀⟩ := StatedCharacter.exists_continuousOn_eqOn_const α.component
    (fun c => (α.isCompact_component c).isClosed) α.pairwise_disjoint_component
      (Pi.single (.inr i) 1)
  rw [α.iUnion_component] at hf₀
  set g : Icc (0 : ℝ) 1 → F × ℝ := fun s => (α.arc i s).proj with hg
  have hin : ∀ t ∈ Icc (0 : ℝ) 1, ∃ s, g s = γ t := fun t ht => by
    obtain ⟨d, hd⟩ := mem_iUnion.1 (α.iUnion_component.symm ▸ hmaps ht : γ t ∈ ⋃ c, α.component c)
    have e := StatedCharacter.eq_of_segment hγ (hf₀.mono hmaps.image_subset) ht
      (left_mem_Icc.2 zero_le_one)
    rw [hfc₀ d hd, hfc₀ _ hi] at e
    obtain rfl : d = .inr i := by
      by_contra hne
      simp [Pi.single_eq_of_ne hne] at e
    obtain ⟨s, hs, hst⟩ := hd
    exact ⟨⟨s, hs⟩, hst⟩
  have hgc : Continuous g := (α.continuousOn_arc_proj i).comp_continuous continuous_subtype_val
    fun s => s.2
  have hgi : Injective g := fun s t e =>
    Subtype.ext (α.isTangleBand.injective i i s s.2 t t.2 e).2
  choose hs hhs using fun t : Icc (0 : ℝ) 1 => hin t t.2
  have hsc : Continuous hs := (hgc.isClosedEmbedding hgi).isInducing.continuous_iff.2 (by
    rw [show g ∘ hs = fun t : Icc (0 : ℝ) 1 => γ t from funext hhs]
    exact hγ.domRestrict)
  set h : ℝ → ℝ := fun t => ((IccExtend zero_le_one hs t : Icc (0 : ℝ) 1) : ℝ) with hdef
  have hh : ContinuousOn h (Icc 0 1) :=
    (continuous_subtype_val.comp hsc.Icc_extend').continuousOn
  have hmem : ∀ t, h t ∈ Icc (0 : ℝ) 1 := fun t => (IccExtend zero_le_one hs t).2
  have hval : ∀ t ∈ Icc (0 : ℝ) 1, (α.arc i (h t)).proj = γ t := fun t ht => by
    rw [hdef]
    simp only [IccExtend_of_mem _ _ ht]
    exact hhs ⟨t, ht⟩
  have hhi : InjOn h (Icc 0 1) := fun s hs' t ht e => hinj hs' ht (by
    rw [← hval s hs', ← hval t ht, e])
  obtain ⟨m, N, hm0, hmN, hN1, himg, hends⟩ : ∃ m N, 0 ≤ m ∧ m < N ∧ N ≤ 1 ∧
      Ioo m N ⊆ h '' Ioo 0 1 ∧ (h 0 = m ∧ h 1 = N ∨ h 0 = N ∧ h 1 = m) := by
    rcases lt_or_gt_of_ne (hhi.ne (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
      zero_ne_one) with hlt | hlt
    · exact ⟨_, _, (hmem 0).1, hlt, (hmem 1).2, intermediate_value_Ioo zero_le_one hh,
        .inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, _, (hmem 1).1, hlt, (hmem 0).2, intermediate_value_Ioo' zero_le_one hh,
        .inr ⟨rfl, rfl⟩⟩
  let p : ℝ → F × ℝ := fun t => (α.arc i t).proj
  let B : Option (Fin α.numArcs) → Set (F × ℝ) := fun o =>
    o.elim (p '' Icc N 1) fun j => if j = i then p '' Icc 0 m else α.component (.inr j)
  have hpc : ∀ a b, 0 ≤ a → b ≤ 1 → IsClosed (p '' Icc a b) := fun a b ha hb =>
    (isCompact_Icc.image_of_continuousOn ((α.continuousOn_arc_proj i).mono (Icc_subset_Icc ha hb)))
      |>.isClosed
  have hBc : ∀ o, IsClosed (B o) := by
    rintro (_ | j)
    · exact hpc _ _ (hm0.trans hmN.le) le_rfl
    · by_cases hji : j = i
      · simp only [B, Option.elim, if_pos hji]
        exact hpc _ _ le_rfl (hmN.le.trans hN1)
      · simp only [B, Option.elim, if_neg hji]
        exact (α.isCompact_component _).isClosed
  have hBsub : ∀ j, B (some j) ⊆ α.component (.inr j) := fun j => by
    by_cases hji : j = i
    · subst hji
      simp only [B, Option.elim, if_pos rfl]
      exact image_mono (Icc_subset_Icc le_rfl (hmN.le.trans hN1))
    · simp only [B, Option.elim, if_neg hji, subset_rfl]
  have hBnone : B none ⊆ α.component (.inr i) :=
    image_mono (Icc_subset_Icc (hm0.trans hmN.le) le_rfl)
  have hNm : Disjoint (p '' Icc N 1) (p '' Icc 0 m) := Set.disjoint_left.2 fun x ⟨s, hs', e⟩
      ⟨t, ht, e'⟩ => by
    have := (α.isTangleBand.injective i i s ⟨(hm0.trans hmN.le).trans hs'.1, hs'.2⟩ t
      ⟨ht.1, ht.2.trans (hmN.le.trans hN1)⟩ (e.trans e'.symm)).2
    linarith [hs'.1, ht.2]
  have hBd : Pairwise (Disjoint on B) := by
    rintro (_ | j) (_ | k) hne
    · exact absurd rfl hne
    · rcases eq_or_ne k i with rfl | hki
      · simp only [onFun, B, Option.elim, if_pos rfl]
        exact hNm
      · exact (α.pairwise_disjoint_component (by simpa using hki.symm)).mono hBnone (hBsub k)
    · rcases eq_or_ne j i with rfl | hji
      · simp only [onFun, B, Option.elim, if_pos rfl]
        exact hNm.symm
      · exact (α.pairwise_disjoint_component (by simpa using hji)).mono (hBsub j) hBnone
    · exact (α.pairwise_disjoint_component (by simpa using hne)).mono (hBsub j) (hBsub k)
  obtain ⟨f, hf, hfc⟩ := StatedCharacter.exists_continuousOn_eqOn_const B hBc hBd (Pi.single none 1)
  refine ⟨f, hf.mono fun x ⟨hx, hout⟩ => ?_, ?_⟩
  · rw [← α.iUnion_component, mem_iUnion] at hx
    obtain ⟨(k | j), hx⟩ := hx
    · exact absurd k.isLt (by omega)
    by_cases hji : j = i
    · subst hji
      obtain ⟨s, hs', rfl⟩ := hx
      rcases le_or_gt s m with hsm | hsm
      · exact mem_iUnion.2 ⟨some j, by
          simp only [B, Option.elim, if_pos rfl]; exact ⟨s, ⟨hs'.1, hsm⟩, rfl⟩⟩
      rcases le_or_gt N s with hsN | hsN
      · exact mem_iUnion.2 ⟨none, ⟨s, ⟨hsN, hs'.2⟩, rfl⟩⟩
      obtain ⟨t, ht, rfl⟩ := himg ⟨hsm, hsN⟩
      exact absurd ⟨t, ht, (hval t (Ioo_subset_Icc_self ht)).symm⟩ hout
    · exact mem_iUnion.2 ⟨some j, by simp only [B, Option.elim, if_neg hji]; exact hx⟩
  · have eN : f (p N) = 1 :=
      (hfc none ⟨N, ⟨le_rfl, hN1⟩, rfl⟩).trans (Pi.single_eq_same _ _)
    have em : f (p m) = 0 := by
      have hm : p m ∈ B (some i) := by
        simp only [B, Option.elim, if_pos rfl]
        exact ⟨m, ⟨hm0, le_rfl⟩, rfl⟩
      simp [hfc _ hm]
    rw [← hval 0 (left_mem_Icc.2 zero_le_one), ← hval 1 (right_mem_Icc.2 zero_le_one)]
    rcases hends with ⟨e0, e1⟩ | ⟨e0, e1⟩ <;> rw [e0, e1]
    · rw [show (α.arc i m).proj = p m from rfl, em, show (α.arc i N).proj = p N from rfl, eN,
        zero_add]
    · rw [show (α.arc i m).proj = p m from rfl, em, show (α.arc i N).proj = p N from rfl, eN,
        add_zero]

end StatedTangle

end Canon.Skein

end
