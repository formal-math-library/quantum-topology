import Canon.Other.Proofs.StableHomotopy.SphereFamily
import Canon.Other.Proofs.StableHomotopy.ThomMap
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.Separation.Hausdorff

/-!
# Maps of data that are closed embeddings on Thom spaces

Thom spaces have closed points. A map of data with an injective homomorphism induces closed
embeddings of Thom spaces when the elements of the larger subgroup that fix the new coordinates
come from the smaller one.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open OnePoint Topology Filter
open scoped unitInterval Pointwise

variable {G K : Type} [TopologicalSpace G] [TopologicalSpace K]

instance [T2Space G] : T2Space (Cone G) := by
  refine ⟨fun x y hxy => ?_⟩
  induction x using Quotient.inductionOn with
  | _ a =>
    induction y using Quotient.inductionOn with
    | _ b =>
      obtain ⟨t, g⟩ := a
      obtain ⟨s, h⟩ := b
      by_cases hts : t = s
      · subst hts
        have ht : t ≠ 0 := fun e => hxy (Cone.mk_eq_mk.2 ⟨rfl, Or.inl e⟩)
        have hgh : g ≠ h := fun e => hxy (Cone.mk_eq_mk.2 ⟨rfl, Or.inr e⟩)
        obtain ⟨U, V, hU, hV, hg, hh, hUV⟩ := t2_separation hgh
        have hsat : ∀ W : Set G, IsOpen W →
            IsOpen (Quotient.mk (coneSetoid G) '' {a | a.1 ≠ 0 ∧ a.2 ∈ W}) := fun W hW => by
          refine isQuotientMap_quotient_mk'.isOpen_preimage.1 ?_
          convert ((isOpen_ne (X := I) (x := 0)).preimage continuous_fst).inter (hW.preimage continuous_snd) using 1
          ext a
          refine ⟨fun ⟨b, hb, e⟩ => ?_, fun ha => ⟨a, ha, rfl⟩⟩
          rcases Quotient.exact (s := coneSetoid G) e with rfl | h'
          · exact hb
          · exact absurd h'.1 hb.1
        refine ⟨_, _, hsat U hU, hsat V hV, ⟨_, ⟨ht, hg⟩, rfl⟩, ⟨_, ⟨ht, hh⟩, rfl⟩,
          Set.disjoint_left.2 ?_⟩
        rintro _ ⟨a, ⟨ha, haU⟩, rfl⟩ ⟨b, ⟨hb, hbV⟩, e⟩
        rcases Quotient.exact (s := coneSetoid G) e with rfl | h'
        · exact Set.disjoint_left.1 hUV haU hbV
        · exact hb h'.1
      · obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation hts
        exact ⟨_, _, hU.preimage Cone.continuous_height, hV.preimage Cone.continuous_height,
          hxU, hyV, hUV.preimage _⟩

omit [TopologicalSpace G] [TopologicalSpace K] in
theorem Cone.map_injective {f : G → K} (hi : Function.Injective f) :
    Function.Injective (Cone.map f) := fun x y h => by
  induction x using Quotient.inductionOn with
  | _ a =>
    induction y using Quotient.inductionOn with
    | _ b =>
      obtain ⟨h1, h2⟩ := Cone.mk_eq_mk.1 h
      exact Cone.mk_eq_mk.2 ⟨h1, h2.imp id fun e => hi e⟩

/-- An injective map of compact groups gives a closed embedding of universal spaces. -/
theorem UniversalSpace.isClosedEmbedding_map [CompactSpace G] [T2Space G] [CompactSpace K]
    [T2Space K] {f : G → K} (hf : Continuous f) (hi : Function.Injective f) :
    IsClosedEmbedding (UniversalSpace.map f) := by
  have hc : IsClosedEmbedding (fun x : ℕ → Cone G => fun i => Cone.map f (x i)) :=
    IsClosedEmbedding.piMap fun _ =>
      (Cone.continuous_map hf).isClosedEmbedding (Cone.map_injective hi)
  have hs : {x : ℕ → Cone G | (∃ N, ∀ i ≥ N, Cone.height (x i) = 0) ∧
      ∑ᶠ i, (Cone.height (x i) : ℝ) = 1} = (fun x : ℕ → Cone G => fun i => Cone.map f (x i)) ⁻¹'
        {x | (∃ N, ∀ i ≥ N, Cone.height (x i) = 0) ∧ ∑ᶠ i, (Cone.height (x i) : ℝ) = 1} := by
    ext x
    simp
  exact (hc.restrictPreimage _).comp (Homeomorph.setCongr hs).isClosedEmbedding

variable {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

theorem Frame.complete_injective (e : ι ↪ ι') {q : ℕ} :
    Function.Injective (Frame.complete e : Frame ι q → Frame ι' q) := fun f f' h => by
  refine Subtype.ext (funext fun i => (isClosedEmbedding_pushVector e).injective ?_)
  simpa [Frame.complete, e.injective.extend_apply] using congrArg (fun F => F.1 (e i)) h

namespace ThomDatum

variable {D : ThomDatum ι} {D' : ThomDatum ι'} {q : ℕ}

theorem continuous_smul_point₂ (D : ThomDatum ι) :
    Continuous fun a : D.K × D.Point q => a.1 • a.2 := by
  refine Continuous.subtype_mk (Continuous.prodMk (continuous_fst.smul
      (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))
    (Continuous.prodMk ?_
      (continuous_snd.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))))) _
  refine Continuous.subtype_mk (continuous_pi fun j => continuous_pi fun k => ?_) _
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_subtype_val.comp D.continuous_ρ).matrix_elem j i |>.comp continuous_fst).mul
      ((Frame.continuous_coord i k).comp (continuous_fst.comp
        (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))))

/-- The classes of a closed set of points form a closed set. -/
theorem isClosed_image_mk (D : ThomDatum ι) {A : Set (D.Point q)} (hA : IsClosed A) :
    IsClosed (Quotient.mk (D.thomSetoid q) '' A) := by
  have : ContinuousSMul D.K (D.Point q) := ⟨D.continuous_smul_point₂⟩
  refine isQuotientMap_quotient_mk'.isClosed_preimage.1 ?_
  have hinf : IsClosed {p : D.Point q | p.1.2.2 = ∞ ∧ ∃ a ∈ A, a.1.2.2 = ∞} := by
    by_cases h : ∃ a ∈ A, a.1.2.2 = ∞
    · simp only [h, and_true]
      exact OnePoint.isClosed_infty.preimage
        (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))
    · simp [h]
  convert (hA.smul_left_of_isCompact D.isClosed_N.isCompact).union hinf using 1
  ext p
  refine ⟨fun ⟨a, ha, e⟩ => ?_, ?_⟩
  · rcases Quotient.exact (s := D.thomSetoid q) e with ⟨ha', hp⟩ | ⟨g, hg, rfl⟩
    · exact Or.inr ⟨hp, a, ha, ha'⟩
    · exact Or.inl (Set.smul_mem_smul hg ha)
  · rintro (⟨g, hg, a, ha, rfl⟩ | ⟨hp, a, ha, ha'⟩)
    · exact ⟨a, ha, Quotient.sound (Or.inr ⟨g, hg, rfl⟩)⟩
    · exact ⟨a, ha, Quotient.sound (Or.inl ⟨ha', hp⟩)⟩

instance (D : ThomDatum ι) : T1Space (D.ThomSpace q) := ⟨fun x => by
  induction x using Quotient.inductionOn with
  | _ p => exact Set.image_singleton ▸ D.isClosed_image_mk (isClosed_singleton (x := p))⟩

namespace Map

variable (F : D.Map D')

/-- The map of points is a closed embedding when the homomorphism is injective. -/
theorem isClosedEmbedding_point (hi : Function.Injective F.hom) :
    IsClosedEmbedding (F.point (q := q)) := by
  have hv : IsClosedEmbedding
      (OnePoint.map (pushVector F.coord : Ambient ι q → Ambient ι' q)) :=
    (continuous_pushPoint _).isClosedEmbedding
      (Option.map_injective (isClosedEmbedding_pushVector F.coord).injective)
  have hG : IsClosedEmbedding (fun p : UniversalSpace D.K × Frame ι q × OnePoint (Ambient ι q) =>
      (UniversalSpace.map F.hom p.1, Frame.complete F.coord p.2.1,
        OnePoint.map (pushVector F.coord) p.2.2)) :=
    (UniversalSpace.isClosedEmbedding_map F.continuous_hom hi).prodMap
      (((Frame.continuous_complete _).isClosedEmbedding (Frame.complete_injective _)).prodMap hv)
  have hs : {p : UniversalSpace D.K × Frame ι q × OnePoint (Ambient ι q) |
        ∀ w : Ambient ι q, p.2.2 = (w : OnePoint (Ambient ι q)) → ∀ i, ∑ k, p.2.1.1 i k * w k = 0} =
      (fun p : UniversalSpace D.K × Frame ι q × OnePoint (Ambient ι q) =>
        (UniversalSpace.map F.hom p.1, Frame.complete F.coord p.2.1,
          OnePoint.map (pushVector F.coord) p.2.2)) ⁻¹'
        {p | ∀ w : Ambient ι' q, p.2.2 = (w : OnePoint (Ambient ι' q)) →
          ∀ i, ∑ k, p.2.1.1 i k * w k = 0} := by
    ext p
    refine ⟨fun hp w hw => (F.point ⟨p, hp⟩).2 w hw, fun hp w hw i => ?_⟩
    have := hp (pushVector F.coord w) (by simp [hw]) (F.coord i)
    simpa only [Frame.complete, F.coord.injective.extend_apply, sum_pushVector_mul] using this
  exact (hG.restrictPreimage _).comp (Homeomorph.setCongr hs).isClosedEmbedding

/-- An element that carries one completed frame to another fixes the new coordinates. -/
theorem apply_eq_one_of_smul_complete {A : Matrix.orthogonalGroup ι' ℝ} (f f' : Frame ι q)
    (h : A • Frame.complete F.coord f = Frame.complete F.coord f') (a b : ι')
    (ha : a ∉ Set.range F.coord) : A.1 a b = if a = b then 1 else 0 := by
  let C := Frame.complete F.coord f
  have hrow : ∑ c, A.1 a c • C.1 c =
      (Sum.elim (fun d => if a = d then 1 else 0) 0 : Ambient ι' q) := by
    have e := congrArg (fun E => E.1 a) h
    simp only [Frame.smul_coe] at e
    simp only [Frame.complete] at e
    exact e.trans (Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => ha ⟨i, hi⟩)
  have hin : A.1 a b = C.1 b (Sum.inl a) := by
    have e := congrArg (fun v : Ambient ι' q => ∑ k, v k * C.1 b k) hrow
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul] at e
    rw [Finset.sum_comm] at e
    simp only [mul_assoc, ← Finset.mul_sum, C.sum_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true] at e
    rw [e, Fintype.sum_sum_type]
    simp
  rw [hin]
  by_cases hb : ∃ i, F.coord i = b
  · obtain ⟨i, rfl⟩ := hb
    rw [if_neg fun e => ha ⟨i, e.symm⟩]
    simp [C, Frame.complete, F.coord.injective.extend_apply, pushVector,
      Function.extend_apply' _ _ _ fun ⟨j, hj⟩ => ha ⟨j, hj⟩]
  · simp [C, Frame.complete, Function.extend_apply' _ _ _ hb, eq_comm]

/-- The classes are mapped by a closed embedding when the elements that fix the new coordinates
come from the smaller group. -/
theorem isClosedEmbedding_spectrumMap_app (hi : Function.Injective F.hom)
    (hN : ∀ n ∈ D'.N, (∀ a b, a ∉ Set.range F.coord → (D'.ρ n).1 a b = if a = b then 1 else 0) →
      ∃ m ∈ D.N, F.hom m = n) (q : ℕ) :
    IsClosedEmbedding (F.spectrumMap.app q) := by
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap (map_continuous _)
    (fun x y e => ?_) fun C hC => ?_
  · induction x using Quotient.inductionOn with
    | _ p =>
      induction y using Quotient.inductionOn with
      | _ p' =>
        rcases Quotient.exact (s := D'.thomSetoid q) e with ⟨h, h'⟩ | ⟨n, hn, h⟩
        · have hinf : ∀ v : OnePoint (Ambient ι q),
              OnePoint.map (pushVector F.coord) v = ∞ → v = ∞ := fun v hv => by
            induction v using OnePoint.rec with
            | infty => rfl
            | coe w => simp at hv
          exact Quotient.sound (Or.inl ⟨hinf _ h, hinf _ h'⟩)
        · obtain ⟨m, hm, rfl⟩ := hN n hn fun a b ha => F.apply_eq_one_of_smul_complete
            p.1.2.1 p'.1.2.1 (congrArg (fun z : D'.Point q => z.1.2.1) h) a b ha
          rw [← F.point_smul m] at h
          exact Quotient.sound (Or.inr ⟨m, hm, (F.isClosedEmbedding_point hi).injective h⟩)
  · have himage : F.spectrumMap.app q '' C = Quotient.mk (D'.thomSetoid q) ''
        (F.point '' (Quotient.mk (D.thomSetoid q) ⁻¹' C)) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        induction x using Quotient.inductionOn with
        | _ p => exact ⟨F.point p, ⟨p, hx, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        exact ⟨_, hp, rfl⟩
    rw [himage]
    exact D'.isClosed_image_mk
      ((F.isClosedEmbedding_point hi).isClosedMap _ (hC.preimage continuous_quotient_mk'))

end Map

end ThomDatum

end StableHomotopy

end Canon

end
