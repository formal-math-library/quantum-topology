import Canon.Topology.Covering.Space
import Canon.Topology.CoveringSpace
import Mathlib.Topology.Covering.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Algebra.Order.Field

/-!
# Tests for covering spaces by evenly covered open sets

The notions of `Canon.Topology.Covering.Space` are compared with Mathlib's `IsCoveringMap` and
with the bundled `CoveringSpace`, and are checked on the identity, on the exponential map of the
line onto the circle, on the empty space, and on maps that are not covering maps.
-/

namespace Topology

open Set

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]

/-- Over an evenly covered open set the map is continuous. -/
theorem IsEvenlyCoveredSet.continuousOn {p : E → X} {U : Set X} (hU : IsEvenlyCoveredSet p U) :
    ContinuousOn p (p ⁻¹' U) := by
  obtain ⟨-, 𝒱, h𝒱o, -, h𝒱u, h𝒱h⟩ := hU
  intro e he
  rw [h𝒱u] at he
  obtain ⟨V, hV, heV⟩ := he
  obtain ⟨h, hh⟩ := h𝒱h V hV
  have hc : ContinuousOn p V := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp h.continuous).congr hh
  exact (hc.continuousAt ((h𝒱o V hV).mem_nhds heV)).continuousWithinAt

/-- The preimage of an evenly covered open set is open. -/
theorem IsEvenlyCoveredSet.isOpen_preimage {p : E → X} {U : Set X}
    (hU : IsEvenlyCoveredSet p U) : IsOpen (p ⁻¹' U) := by
  obtain ⟨-, 𝒱, h𝒱o, -, h𝒱u, -⟩ := hU
  rw [h𝒱u]
  exact isOpen_sUnion h𝒱o

/-- A point of an evenly covered open set is evenly covered in the sense of Mathlib, with the
discrete set of sheets for fibre. -/
theorem IsEvenlyCoveredSet.isEvenlyCovered {p : E → X} {U : Set X}
    (hU : IsEvenlyCoveredSet p U) {x : X} (hx : x ∈ U) :
    IsEvenlyCovered p x (p ⁻¹' {x}) := by
  have hcont := hU.continuousOn
  have hpU := hU.isOpen_preimage
  obtain ⟨hUo, 𝒱, h𝒱o, h𝒱d, h𝒱u, h𝒱h⟩ := hU
  let _ : TopologicalSpace 𝒱 := ⊥
  have : DiscreteTopology 𝒱 := ⟨rfl⟩
  suffices h : IsEvenlyCovered p x 𝒱 from h.to_isEvenlyCovered_preimage
  choose h hh using h𝒱h
  have hsheet : ∀ e : p ⁻¹' U, ∃ V : 𝒱, (e : E) ∈ (V : Set E) := fun e => by
    have he : (e : E) ∈ ⋃₀ 𝒱 := h𝒱u ▸ e.2
    obtain ⟨V, hV, heV⟩ := he
    exact ⟨⟨V, hV⟩, heV⟩
  choose s hs using hsheet
  have huniq : ∀ (e : E) (V W : 𝒱), e ∈ (V : Set E) → e ∈ (W : Set E) → V = W := by
    intro e V W heV heW
    by_contra hne
    exact Set.disjoint_left.1 (h𝒱d V.2 W.2 fun h => hne (Subtype.ext h)) heV heW
  have hmem : ∀ (u : U) (V : 𝒱), ((h V.1 V.2).symm u : E) ∈ p ⁻¹' U := fun u V => by
    rw [h𝒱u]
    exact ⟨V.1, V.2, Subtype.coe_prop _⟩
  have hp : ∀ (u : U) (V : 𝒱), p ((h V.1 V.2).symm u : E) = u := fun u V => by
    rw [← hh V.1 V.2, Homeomorph.apply_symm_apply]
  refine ⟨inferInstance, U, hx, hUo, hpU,
    { toFun := fun e => (⟨p e, e.2⟩, s e)
      invFun := fun uV => ⟨((h uV.2.1 uV.2.2).symm uV.1 : E), hmem uV.1 uV.2⟩
      left_inv := fun e => by
        apply Subtype.ext
        have h1 : h (s e).1 (s e).2 ⟨e, hs e⟩ = ⟨p e, e.2⟩ := Subtype.ext (hh _ _ _)
        change ((h (s e).1 (s e).2).symm ⟨p e, e.2⟩ : E) = e
        rw [← h1, Homeomorph.symm_apply_apply]
      right_inv := fun uV => by
        obtain ⟨u, V⟩ := uV
        refine Prod.ext (Subtype.ext (hp u V)) ?_
        exact huniq _ _ _ (hs ⟨_, hmem u V⟩) (Subtype.coe_prop _)
      continuous_toFun := by
        refine Continuous.prodMk ?_ ?_
        · exact (continuousOn_iff_continuous_domRestrict.1 hcont).subtype_mk _
        · rw [continuous_discrete_rng]
          intro V
          have : s ⁻¹' {V} = Subtype.val ⁻¹' (V : Set E) := by
            ext e
            constructor
            · rintro rfl
              exact hs e
            · intro he
              exact huniq _ _ _ (hs e) he
          rw [this]
          exact (h𝒱o V.1 V.2).preimage continuous_subtype_val
      continuous_invFun := by
        rw [continuous_prod_of_discrete_right]
        intro V
        exact (continuous_subtype_val.comp (h V.1 V.2).symm.continuous).subtype_mk _ }, ?_⟩
  intro e
  rfl

/-- The fibres over two points of an evenly covered open set are in bijection: each of them
has one point in every sheet. -/
theorem IsEvenlyCoveredSet.nonempty_equiv_fiber {p : E → X} {U : Set X}
    (hU : IsEvenlyCoveredSet p U) {x y : X} (hx : x ∈ U) (hy : y ∈ U) :
    Nonempty (p ⁻¹' {x} ≃ p ⁻¹' {y}) := by
  obtain ⟨-, 𝒱, -, h𝒱d, h𝒱u, h𝒱h⟩ := hU
  choose h hh using h𝒱h
  have huniq : ∀ (e : E) (V W : 𝒱), e ∈ (V : Set E) → e ∈ (W : Set E) → V = W := by
    intro e V W heV heW
    by_contra hne
    exact Set.disjoint_left.1 (h𝒱d V.2 W.2 fun h => hne (Subtype.ext h)) heV heW
  have key : ∀ z ∈ U, Nonempty (p ⁻¹' {z} ≃ 𝒱) := by
    intro z hz
    have hsheet : ∀ e : p ⁻¹' {z}, ∃ V : 𝒱, (e : E) ∈ (V : Set E) := fun e => by
      have hz' : p e ∈ U := by
        rw [show p e = z from e.2]
        exact hz
      have he : (e : E) ∈ ⋃₀ 𝒱 := h𝒱u ▸ (show (e : E) ∈ p ⁻¹' U from hz')
      obtain ⟨V, hV, heV⟩ := he
      exact ⟨⟨V, hV⟩, heV⟩
    choose s hs using hsheet
    have hp : ∀ V : 𝒱, p ((h V.1 V.2).symm ⟨z, hz⟩ : E) = z := fun V => by
      rw [← hh V.1 V.2, Homeomorph.apply_symm_apply]
    refine ⟨{ toFun := s
              invFun := fun V => ⟨((h V.1 V.2).symm ⟨z, hz⟩ : E), hp V⟩
              left_inv := ?_
              right_inv := ?_ }⟩
    · intro e
      apply Subtype.ext
      have h1 : h (s e).1 (s e).2 ⟨e, hs e⟩ = ⟨z, hz⟩ := Subtype.ext ((hh _ _ _).trans e.2)
      change ((h (s e).1 (s e).2).symm ⟨z, hz⟩ : E) = e
      rw [← h1, Homeomorph.symm_apply_apply]
    · intro V
      exact huniq _ _ _ (hs _) (Subtype.coe_prop _)
  exact ⟨(key x hx).some.trans (key y hy).some.symm⟩

/-- A covering space in the sense of evenly covered open sets has a covering map in the sense of
Mathlib. -/
theorem IsCoveringSpace.isCoveringMap {p : E → X} (hp : IsCoveringSpace p) : IsCoveringMap p := by
  intro x
  obtain ⟨U, hxU, hU⟩ := hp x
  exact hU.isEvenlyCovered hxU

/-- A covering map in the sense of Mathlib makes its domain a covering space: the base set of a
trivialisation is an evenly covered open set, with one sheet for each point of the fibre. -/
theorem isCoveringSpace_of_isCoveringMap {p : E → X} (hp : IsCoveringMap p) :
    IsCoveringSpace p := by
  intro x
  obtain ⟨hI, U, hxU, hU, hpU, H, hH⟩ := hp x
  refine ⟨U, hxU, hU,
    Set.range fun i : p ⁻¹' {x} => {e : E | ∃ h : p e ∈ U, (H ⟨e, h⟩).2 = i}, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    have h1 : {e : E | ∃ h : p e ∈ U, (H ⟨e, h⟩).2 = i} =
        Subtype.val '' (H ⁻¹' (Set.univ ×ˢ {i})) := by
      ext e
      constructor
      · rintro ⟨h, hi⟩
        exact ⟨⟨e, h⟩, ⟨Set.mem_univ _, hi⟩, rfl⟩
      · rintro ⟨e', ⟨-, hi⟩, rfl⟩
        exact ⟨e'.2, hi⟩
    change IsOpen {e : E | ∃ h : p e ∈ U, (H ⟨e, h⟩).2 = i}
    rw [h1]
    exact hpU.isOpenMap_subtype_val _
      ((isOpen_univ.prod (isOpen_discrete _)).preimage H.continuous)
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    refine Set.disjoint_left.2 ?_
    rintro e ⟨h, hi⟩ ⟨h', hj⟩
    exact hij (by rw [← hi, ← hj])
  · ext e
    constructor
    · intro he
      exact ⟨_, ⟨(H ⟨e, he⟩).2, rfl⟩, he, rfl⟩
    · rintro ⟨_, ⟨i, rfl⟩, h, -⟩
      exact h
  · rintro _ ⟨i, rfl⟩
    have hmem : ∀ u : U, ((H.symm (u, i) : p ⁻¹' U) : E) ∈
        {e : E | ∃ h : p e ∈ U, (H ⟨e, h⟩).2 = i} := fun u => by
      refine ⟨(H.symm (u, i)).2, ?_⟩
      rw [Subtype.coe_eta, Homeomorph.apply_symm_apply]
    refine ⟨
      { toFun := fun e => ⟨p e, e.2.1⟩
        invFun := fun u => ⟨(H.symm (u, i) : p ⁻¹' U), hmem u⟩
        left_inv := fun e => by
          obtain ⟨e, h, hi⟩ := e
          apply Subtype.ext
          have h2 : H ⟨e, h⟩ = (⟨p e, h⟩, i) := Prod.ext (Subtype.ext (hH _)) hi
          change ((H.symm (⟨p e, h⟩, i) : p ⁻¹' U) : E) = e
          rw [← h2, Homeomorph.symm_apply_apply]
        right_inv := fun u => by
          apply Subtype.ext
          change p (H.symm (u, i) : p ⁻¹' U) = u
          rw [← hH, Homeomorph.apply_symm_apply]
        continuous_toFun := by
          have h3 : Continuous fun e : {e : E | ∃ h : p e ∈ U, (H ⟨e, h⟩).2 = i} =>
              (H ⟨e, e.2.1⟩).1 :=
            continuous_fst.comp (H.continuous.comp (continuous_subtype_val.subtype_mk _))
          exact h3.congr fun e => Subtype.ext (hH _)
        continuous_invFun :=
          (continuous_subtype_val.comp (H.symm.continuous.comp
            (continuous_id.prodMk continuous_const))).subtype_mk _ }, fun e => rfl⟩

/-- The covering spaces in the sense of evenly covered open sets are the covering maps of
Mathlib. -/
theorem isCoveringSpace_iff_isCoveringMap {p : E → X} : IsCoveringSpace p ↔ IsCoveringMap p :=
  ⟨IsCoveringSpace.isCoveringMap, isCoveringSpace_of_isCoveringMap⟩

/-- The projection of a bundled covering space is a covering space in the sense of evenly covered
open sets. -/
theorem _root_.CoveringSpace.isCoveringSpace (C : CoveringSpace X) : IsCoveringSpace C.proj :=
  isCoveringSpace_of_isCoveringMap C.isCoveringMap

/-- The covering map of a covering space is continuous. -/
theorem IsCoveringSpace.continuous {p : E → X} (hp : IsCoveringSpace p) : Continuous p :=
  hp.isCoveringMap.continuous

/-- The covering map of a covering space is an open map. -/
theorem IsCoveringSpace.isOpenMap {p : E → X} (hp : IsCoveringSpace p) : IsOpenMap p :=
  hp.isCoveringMap.isOpenMap

/-- The fibres of a covering space are discrete. -/
theorem IsCoveringSpace.discreteTopology_fiber {p : E → X} (hp : IsCoveringSpace p) (x : X) :
    DiscreteTopology (p ⁻¹' {x}) :=
  (hp.isCoveringMap x).discreteTopology_fiber

/-- Two distinct points of one fibre of a covering space have disjoint neighbourhoods. -/
theorem IsCoveringSpace.isSeparatedMap {p : E → X} (hp : IsCoveringSpace p) : IsSeparatedMap p :=
  hp.isCoveringMap.isSeparatedMap

/-- Uniqueness of lifts: two continuous maps from a connected space to a covering space that have
the same composite with the covering map, and agree at one point, are equal. -/
theorem IsCoveringSpace.eq_of_comp_eq {p : E → X} (hp : IsCoveringSpace p) {A : Type*}
    [TopologicalSpace A] [PreconnectedSpace A] {g₁ g₂ : A → E} (h₁ : Continuous g₁)
    (h₂ : Continuous g₂) (he : p ∘ g₁ = p ∘ g₂) (a : A) (ha : g₁ a = g₂ a) : g₁ = g₂ :=
  hp.isCoveringMap.eq_of_comp_eq h₁ h₂ he a ha

/-- For the identity map, the evenly covered open sets are the open sets, each with itself as
its only sheet. -/
theorem isEvenlyCoveredSet_id_iff {U : Set X} :
    IsEvenlyCoveredSet (id : X → X) U ↔ IsOpen U := by
  refine ⟨fun h => h.1, fun hU => ⟨hU, {U}, ?_, ?_, ?_, ?_⟩⟩
  · rintro V rfl
    exact hU
  · exact Set.pairwiseDisjoint_singleton _ _
  · rw [Set.sUnion_singleton, Set.preimage_id]
  · rintro V rfl
    exact ⟨Homeomorph.refl _, fun e => rfl⟩

/-- An evenly covered set is open. -/
theorem IsEvenlyCoveredSet.isOpen {p : E → X} {U : Set X} (hU : IsEvenlyCoveredSet p U) :
    IsOpen U :=
  hU.1

/-- Every space is a covering space of itself by the identity map. -/
theorem isCoveringSpace_id : IsCoveringSpace (id : X → X) := fun x =>
  ⟨Set.univ, Set.mem_univ x, isEvenlyCoveredSet_id_iff.2 isOpen_univ⟩

/-- The empty space is a covering space of every space: the family of sheets is empty. -/
theorem isCoveringSpace_of_isEmpty [IsEmpty E] (p : E → X) : IsCoveringSpace p := fun x =>
  ⟨Set.univ, Set.mem_univ x, isOpen_univ, ∅, by simp, by simp, by
    rw [Set.sUnion_empty]
    exact Set.eq_empty_of_isEmpty _, by simp⟩

/-- The line is a covering space of the circle by the exponential map `t ↦ exp (i t)`. -/
theorem isCoveringSpace_circleExp : IsCoveringSpace Circle.exp :=
  isCoveringSpace_of_isCoveringMap Circle.isCoveringMap_exp

/-- A homeomorphism makes its domain a covering space of its codomain. -/
theorem isCoveringSpace_homeomorph (f : E ≃ₜ X) : IsCoveringSpace f :=
  isCoveringSpace_of_isCoveringMap
    ((isCoveringSpace_id (X := E)).isCoveringMap.homeomorph_comp f)

/-- For the projection of a product with a discrete space `F`, every open set `U` of the base is
evenly covered: the sheets are the sets `U × {f}`, one for each point `f` of `F`. -/
theorem isEvenlyCoveredSet_fst {F : Type*} [TopologicalSpace F] [DiscreteTopology F] {U : Set X}
    (hU : IsOpen U) : IsEvenlyCoveredSet (Prod.fst : X × F → X) U := by
  refine ⟨hU, Set.range fun f : F => U ×ˢ ({f} : Set F), ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨f, rfl⟩
    exact hU.prod (isOpen_discrete _)
  · rintro _ ⟨f, rfl⟩ _ ⟨g, rfl⟩ hfg
    refine Set.disjoint_left.2 ?_
    rintro ⟨x, k⟩ ⟨-, hf⟩ ⟨-, hg⟩
    rw [Set.mem_singleton_iff] at hf hg
    exact hfg (by rw [← hf, ← hg])
  · ext ⟨x, f⟩
    constructor
    · intro hx
      exact ⟨_, ⟨f, rfl⟩, hx, rfl⟩
    · rintro ⟨_, ⟨g, rfl⟩, hx, -⟩
      exact hx
  · rintro _ ⟨f, rfl⟩
    exact ⟨
      { toFun := fun e => ⟨e.1.1, e.2.1⟩
        invFun := fun u => ⟨(u, f), u.2, rfl⟩
        left_inv := fun e => by
          obtain ⟨⟨x, g⟩, hx, hg⟩ := e
          rw [Set.mem_singleton_iff] at hg
          subst hg
          rfl
        right_inv := fun u => rfl
        continuous_toFun := (continuous_fst.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (continuous_subtype_val.prodMk continuous_const).subtype_mk _ },
      fun e => rfl⟩

/-- The product of a space with a discrete space is a covering space of the first factor. -/
theorem isCoveringSpace_fst {F : Type*} [TopologicalSpace F] [DiscreteTopology F] :
    IsCoveringSpace (Prod.fst : X × F → X) := fun x =>
  ⟨Set.univ, Set.mem_univ x, isEvenlyCoveredSet_fst isOpen_univ⟩

/-- For the inclusion of the open half-line of positive numbers in the real line, the half-line
itself is evenly covered, with one sheet. -/
theorem isEvenlyCoveredSet_subtype_Ioi :
    IsEvenlyCoveredSet (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) (Set.Ioi 0) := by
  refine ⟨isOpen_Ioi, {Set.univ}, ?_, Set.pairwiseDisjoint_singleton _ _, ?_, ?_⟩
  · rintro V rfl
    exact isOpen_univ
  · rw [Set.sUnion_singleton]
    exact Set.eq_univ_of_forall fun e => e.2
  · rintro V rfl
    exact ⟨Homeomorph.Set.univ _, fun e => rfl⟩

/-- For the inclusion of the open half-line of positive numbers in the real line, no set that
contains `0` is evenly covered: it would contain a positive number, and the sheet through that
number would contain a point over `0`. -/
theorem not_isEvenlyCoveredSet_subtype_Ioi {U : Set ℝ} (h0 : (0 : ℝ) ∈ U) :
    ¬ IsEvenlyCoveredSet (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) U := by
  rintro ⟨hUo, 𝒱, -, -, h𝒱u, h𝒱h⟩
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hUo 0 h0
  have hmem : ε / 2 ∈ U := hεU (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    exact half_lt_self hε)
  have h1 : (⟨ε / 2, half_pos hε⟩ : Set.Ioi (0 : ℝ)) ∈ ⋃₀ 𝒱 :=
    h𝒱u ▸ (show (⟨ε / 2, half_pos hε⟩ : Set.Ioi (0 : ℝ)) ∈ Subtype.val ⁻¹' U from hmem)
  obtain ⟨V, hV, -⟩ := h1
  obtain ⟨f, hf⟩ := h𝒱h V hV
  have h2 := hf (f.symm ⟨0, h0⟩)
  rw [Homeomorph.apply_symm_apply] at h2
  have h3 : (0 : ℝ) < ((f.symm ⟨0, h0⟩ : V) : Set.Ioi (0 : ℝ)) := (f.symm ⟨0, h0⟩ : V).1.2
  rw [← h2] at h3
  exact lt_irrefl _ h3

/-- The inclusion of the open half-line of positive numbers in the real line is not a covering
space of the line, although it is a homeomorphism onto an open subset. -/
theorem not_isCoveringSpace_subtype_Ioi :
    ¬ IsCoveringSpace (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) := by
  intro h
  obtain ⟨U, h0, hU⟩ := h 0
  exact not_isEvenlyCoveredSet_subtype_Ioi h0 hU

/-- A constant map of the real line to itself is not a covering map: a sheet would be mapped
onto an open set of the line and into a point. -/
theorem not_isCoveringSpace_const : ¬ IsCoveringSpace (fun _ : ℝ => (0 : ℝ)) := by
  intro h
  obtain ⟨U, h0, hUo, 𝒱, -, -, h𝒱u, h𝒱h⟩ := h 0
  have h1 : (1 : ℝ) ∈ ⋃₀ 𝒱 := h𝒱u ▸ (show (1 : ℝ) ∈ (fun _ : ℝ => (0 : ℝ)) ⁻¹' U from h0)
  obtain ⟨V, hV, -⟩ := h1
  obtain ⟨f, hf⟩ := h𝒱h V hV
  have hU : U = {0} := by
    ext u
    constructor
    · intro hu
      have h2 := hf (f.symm ⟨u, hu⟩)
      rw [Homeomorph.apply_symm_apply] at h2
      exact h2
    · rintro rfl
      exact h0
  rw [hU] at hUo
  exact not_isOpen_singleton (0 : ℝ) hUo

end Topology
