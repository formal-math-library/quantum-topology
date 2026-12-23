import Canon.Other.Proofs.Lemmas.Skein.TraceMap.Transport
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Arcs on simple closed curves

A simple closed curve, given as a map of period one, is cut by the arcs lying on it; the pieces
between them are arcs in any closed set that meets the curve in these pieces alone. Such an outer
arc determines the transport of every curve inside that set between its ends.
-/

noncomputable section

open Set Function
open scoped MatrixGroups

namespace Canon.Skein

variable {M : Type*} [TopologicalSpace M]

/-- A continuous map of period one from the line that is injective modulo the period. -/
structure IsCircuit (c : C(ℝ, M)) : Prop where
  periodic : Periodic c 1
  eq_add_int : ∀ s t, c s = c t → ∃ k : ℤ, t = s + k

namespace IsCircuit

variable {c : C(ℝ, M)}

lemma eq_of_mem_Ico (h : IsCircuit c) {a s t : ℝ} (hs : s ∈ Ico a (a + 1))
    (ht : t ∈ Ico a (a + 1)) (e : c s = c t) : s = t := by
  obtain ⟨k, hk⟩ := h.eq_add_int s t e
  have h1 : (k : ℝ) < 1 := by linarith [hs.1, ht.2]
  have h2 : (-1 : ℝ) < k := by linarith [hs.2, ht.1]
  have h1' : k < 1 := by exact_mod_cast h1
  have h2' : -1 < k := by exact_mod_cast h2
  obtain rfl : k = 0 := by omega
  simpa using hk.symm

lemma comp_affine (h : IsCircuit c) (a d : ℝ) (hd : d = 1 ∨ d = -1) :
    IsCircuit (c.comp ⟨fun u => a + d * u, by fun_prop⟩) := by
  refine ⟨fun u => ?_, fun s t e => ?_⟩
  · rcases hd with rfl | rfl
    · simpa [add_assoc] using h.periodic (a + u)
    · have := h.periodic (a - (u + 1))
      simp only [sub_add_eq_sub_sub, sub_add_cancel] at this
      simpa [sub_add_eq_sub_sub, ← sub_eq_add_neg] using this.symm
  · obtain ⟨k, hk⟩ := h.eq_add_int _ _ e
    simp only [ContinuousMap.coe_mk] at hk
    rcases hd with rfl | rfl
    · exact ⟨k, by linarith⟩
    · exact ⟨-k, by push_cast; linarith⟩

lemma range_comp_affine (c : C(ℝ, M)) (a d : ℝ) (hd : d = 1 ∨ d = -1) :
    range (c.comp ⟨fun u => a + d * u, by fun_prop⟩) = range c := by
  refine subset_antisymm (by rintro _ ⟨u, rfl⟩; exact ⟨_, rfl⟩) ?_
  rintro _ ⟨u, rfl⟩
  refine ⟨d * (u - a), congrArg c ?_⟩
  rcases hd with rfl | rfl <;> simp

variable [T2Space M]

/-- A curve in the range of a circuit lifts to the line. -/
lemma exists_lift (h : IsCircuit c) (f : C(ℝ, M)) (hf : range f ⊆ range c) {a : ℝ}
    (ha : c a = f 0) : ∃ θ : C(ℝ, ℝ), θ 0 = a ∧ ∀ u, c (θ u) = f u := by
  set G : AddCircle (1 : ℝ) → M := h.periodic.lift with hG
  have hGc : Continuous G := c.continuous.quotient_liftOn' _
  have hGi : Injective G := fun p q => by
    induction p using QuotientAddGroup.induction_on with
    | H p =>
    induction q using QuotientAddGroup.induction_on with
    | H q =>
      intro hpq
      obtain ⟨k, hk⟩ := h.eq_add_int p q hpq
      exact QuotientAddGroup.eq.2 (AddSubgroup.mem_zmultiples_iff.2
        ⟨k, by rw [hk, zsmul_one]; ring⟩)
  have hmem : ∀ u, f u ∈ range G := fun u => by
    obtain ⟨w, hw⟩ := hf ⟨u, rfl⟩
    exact ⟨(w : AddCircle (1 : ℝ)), hw⟩
  choose g hg using hmem
  have hgc : Continuous g := (hGc.isClosedEmbedding hGi).isEmbedding.continuous_iff.2 (by
    rw [show G ∘ g = f from funext hg]
    exact f.continuous)
  obtain ⟨θ, ⟨hθ0, hθ⟩, -⟩ := (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts
    ⟨g, hgc⟩ 0 a (hGi (ha.trans (hg 0).symm))
  exact ⟨θ, hθ0, fun u => (congrArg G (congrFun hθ u)).trans (hg u)⟩

/-- An arc on a circuit lifts to an interval shorter than the period. -/
lemma exists_lift_arc (h : IsCircuit c) (δ : C(ℝ, M)) (hδ : InjOn δ (Icc 0 1))
    (hsub : δ '' Icc 0 1 ⊆ range c) {a : ℝ} (ha : c a = δ 0) :
    ∃ θ : C(ℝ, ℝ), θ 0 = a ∧ (∀ u ∈ Icc (0 : ℝ) 1, c (θ u) = δ u) ∧
      θ '' Icc 0 1 = uIcc a (θ 1) ∧ θ 1 ≠ a ∧ θ 1 ∈ Ioo (a - 1) (a + 1) := by
  let cut : C(ℝ, ℝ) := ⟨fun u => (projIcc 0 1 zero_le_one u : ℝ), by fun_prop⟩
  have hcut : ∀ u ∈ Icc (0 : ℝ) 1, cut u = u := fun u hu =>
    congrArg Subtype.val (projIcc_of_mem (zero_le_one (α := ℝ)) hu)
  obtain ⟨θ, rfl, hθ⟩ := h.exists_lift (δ.comp cut)
    (by rintro _ ⟨u, rfl⟩; exact hsub ⟨_, (projIcc 0 1 zero_le_one u).2, rfl⟩)
    (a := a) (by rw [ContinuousMap.comp_apply, hcut 0 ⟨le_rfl, zero_le_one⟩, ha])
  have hval : ∀ u ∈ Icc (0 : ℝ) 1, c (θ u) = δ u := fun u hu => by
    rw [hθ u, ContinuousMap.comp_apply, hcut u hu]
  have hinj : InjOn θ (Icc 0 1) := fun u hu v hv e =>
    hδ hu hv (by rw [← hval u hu, ← hval v hv, e])
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hIcc : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have himg : θ '' Icc 0 1 = uIcc (θ 0) (θ 1) := by
    rw [← hIcc]
    rcases θ.continuous.continuousOn.strictMonoOn_of_injOn_Icc' zero_le_one hinj with hm | hm
    · exact θ.continuous.continuousOn.image_uIcc_of_monotoneOn (hIcc ▸ hm.monotoneOn)
    · exact θ.continuous.continuousOn.image_uIcc_of_antitoneOn (hIcc ▸ hm.antitoneOn)
  refine ⟨θ, rfl, hval, himg, fun e => zero_ne_one (hinj h0 h1 e.symm), ?_⟩
  by_contra hout
  obtain ⟨d, hd, hmem⟩ : ∃ d : ℤ, d ≠ 0 ∧ θ 0 + d ∈ uIcc (θ 0) (θ 1) := by
    rcases le_or_gt (θ 1) (θ 0 - 1) with hle | hlt
    · exact ⟨-1, by simp, by push_cast; exact ⟨min_le_of_right_le (by linarith),
        le_max_of_le_left (by linarith)⟩⟩
    · have : θ 0 + 1 ≤ θ 1 := not_lt.1 fun h' => hout ⟨hlt, h'⟩
      exact ⟨1, by simp, by push_cast; exact ⟨min_le_of_left_le (by linarith),
        le_max_of_le_right (by linarith)⟩⟩
  obtain ⟨u, hu, hue⟩ := himg.symm ▸ hmem
  have : u = 0 := hδ hu h0 (by
    rw [← hval u hu, hue, ← hval 0 h0]; simpa using h.periodic.int_mul d (θ 0))
  subst this
  simp [hd] at hue

end IsCircuit

/-- An arc in `P` that contains every connected subset of `P` that it meets and contains no point
of `ends` other than its own ends. -/
structure IsOuterArc (P ends : Set M) (a b : M) (X : C(ℝ, M)) : Prop where
  source : X 0 = a
  target : X 1 = b
  injOn : InjOn X (Icc 0 1)
  subset : X '' Icc 0 1 ⊆ P
  absorbing : ∀ S ⊆ P, IsPreconnected S → (S ∩ X '' Icc 0 1).Nonempty → S ⊆ X '' Icc 0 1
  inter_ends : ends ∩ X '' Icc 0 1 ⊆ {a, b}

namespace IsOuterArc

variable {P ends : Set M} {a b a' b' : M} {X Y : C(ℝ, M)}

lemma ne (h : IsOuterArc P ends a b X) : a ≠ b := fun e =>
  zero_ne_one (h.injOn ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    (h.source.trans (e.trans h.target.symm)))

/-- The arc run backwards. -/
lemma reverse (h : IsOuterArc P ends a b X) :
    IsOuterArc P ends b a (X.comp ⟨fun u => 1 - u, by fun_prop⟩) := by
  have himg : X.comp ⟨fun u => 1 - u, by fun_prop⟩ '' Icc 0 1 = X '' Icc 0 1 := by
    rw [ContinuousMap.coe_comp, image_comp]
    simp
  refine ⟨by simpa using h.target, by simpa using h.source, ?_, himg ▸ h.subset,
    himg ▸ h.absorbing, ?_⟩
  · intro u hu v hv e
    have := h.injOn ⟨by linarith [hu.2], by linarith [hu.1]⟩
      ⟨by linarith [hv.2], by linarith [hv.1]⟩
      (show X (1 - u) = X (1 - v) from e)
    linarith
  · rw [himg, Set.pair_comm]
    exact h.inter_ends

lemma target_eq_of_mem (h : IsOuterArc P ends a b X) (h' : IsOuterArc P ends a b' Y)
    (hb' : b' ∈ ends) : b' = b := by
  have hsub := h.absorbing _ h'.subset (isPreconnected_Icc.image _ Y.continuous.continuousOn)
    ⟨a, ⟨0, ⟨le_rfl, zero_le_one⟩, h'.source⟩, ⟨0, ⟨le_rfl, zero_le_one⟩, h.source⟩⟩
  rcases h.inter_ends ⟨hb', hsub ⟨1, ⟨zero_le_one, le_rfl⟩, h'.target⟩⟩ with e | e
  · exact absurd e.symm h'.ne
  · exact e

variable [T2Space M] [PathConnectedSpace M] {x₀ : M} {G : Type*} [Group G]
  {ρ : FundamentalGroup M x₀ →* G}

lemma transport_unique (h : IsOuterArc P ends a b X) (h' : IsOuterArc P ends a b Y) :
    transport ρ Y 0 1 = transport ρ X 0 1 := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hsub := h.absorbing _ h'.subset (isPreconnected_Icc.image _ Y.continuous.continuousOn)
    ⟨a, ⟨0, h0, h'.source⟩, ⟨0, h0, h.source⟩⟩
  have hemb := ((X.continuous.comp continuous_subtype_val).isClosedEmbedding
    (injOn_iff_injective.1 h.injOn)).isEmbedding
  have hmem : ∀ u : ℝ, ∃ w : Icc (0 : ℝ) 1,
      X w = Y (projIcc 0 1 zero_le_one u : Icc (0 : ℝ) 1) := fun u => by
    obtain ⟨w, hw, e⟩ := hsub ⟨_, (projIcc 0 1 zero_le_one u).2, rfl⟩
    exact ⟨⟨w, hw⟩, e⟩
  choose θ hθ using hmem
  have hθc : Continuous θ := hemb.continuous_iff.2 (by
    rw [show (X ∘ Subtype.val) ∘ θ = fun u => Y (projIcc 0 1 zero_le_one u) from funext hθ]
    fun_prop)
  rw [transport_eq_of_eqOn X Y ⟨fun u => (θ u : ℝ), continuous_subtype_val.comp hθc⟩ fun u hu => by
    simp [hθ u, projIcc_of_mem _ hu]]
  congr 1
  · exact h.injOn (θ 0).2 h0 (by simp [hθ 0, h'.source, h.source])
  · exact h.injOn (θ 1).2 h1 (by simp [hθ 1, h'.target, h.target])

omit [T2Space M] in
lemma transport_reverse (X : C(ℝ, M)) :
    transport ρ (X.comp ⟨fun u => 1 - u, by fun_prop⟩) 0 1 = (transport ρ X 0 1)⁻¹ := by
  rw [transport_comp, transport_inv]
  simp

end IsOuterArc

/-- A segment of a circuit is an outer arc of a set that otherwise lies in a closed set missing
the segment. -/
lemma IsCircuit.isOuterArc [T2Space M] {c : C(ℝ, M)} (hc : IsCircuit c) {P Z ends : Set M} {s r : ℝ}
    (hsr : s ≠ r) (hlt : max s r < min s r + 1) (hsub : c '' uIcc s r ⊆ P)
    (hcover : P ⊆ c '' uIcc s r ∪ Z) (hZ : IsClosed Z) (hdisj : Disjoint (c '' uIcc s r) Z)
    (hends : ends ∩ c '' uIcc s r ⊆ {c s, c r}) :
    IsOuterArc P ends (c s) (c r) (c.comp ⟨fun u => s + u * (r - s), by fun_prop⟩) := by
  have himg : c.comp ⟨fun u => s + u * (r - s), by fun_prop⟩ '' Icc 0 1 = c '' uIcc s r := by
    rw [ContinuousMap.coe_comp, image_comp, ← segment_eq_uIcc, segment_eq_image']
    congr 1
  refine ⟨by simp, by simp, fun u hu v hv e => ?_, himg ▸ hsub, fun S hS hconn hne => ?_,
    himg ▸ hends⟩
  · have hmem : ∀ w ∈ Icc (0 : ℝ) 1, s + w * (r - s) ∈ Ico (min s r) (min s r + 1) := fun w hw => by
      have : s + w * (r - s) ∈ uIcc s r := by
        rw [← segment_eq_uIcc, segment_eq_image']; exact ⟨w, hw, rfl⟩
      exact ⟨this.1, this.2.trans_lt hlt⟩
    exact mul_right_cancel₀ (sub_ne_zero.2 hsr.symm)
      (add_left_cancel (hc.eq_of_mem_Ico (hmem u hu) (hmem v hv) e))
  · rw [himg] at hne ⊢
    intro x hx
    refine (hcover (hS hx)).resolve_right fun hxZ => ?_
    obtain ⟨y, -, hyA, hyZ⟩ := isPreconnected_closed_iff.1 hconn _ _
      (isCompact_uIcc.image c.continuous).isClosed hZ (hS.trans hcover) hne ⟨x, hx, hxZ⟩
    exact hdisj.notMem_of_mem_left hyA hyZ

end Canon.Skein
