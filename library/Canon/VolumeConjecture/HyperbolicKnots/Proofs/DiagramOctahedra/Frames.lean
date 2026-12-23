import Canon.VolumeConjecture.HyperbolicKnots.Proofs.CornerSum.Regions
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.DiagramOctahedra.Gluing

/-!
# Frames on the arcs of a diagram

An element of a group at every corner of a connected diagram, with product `1` round every crossing
and round every region but one, comes from frames on the arcs.  No condition at the last region is
needed, since the regions and the crossings have complementary trees.

## Main results

* `KashaevVolumeConjecture.DiagramOctahedra.exists_trees`
* `KashaevVolumeConjecture.DiagramOctahedra.exists_frames`
-/

namespace KashaevVolumeConjecture.DiagramOctahedra

open Diagram Diagram.PD KashaevVolumeConjecture.CornerSum

variable {P : PD} {W : Type*} [Group W]

/-- **Complementary trees.** The regions of a connected diagram form a tree along some of its arcs,
and the crossings form a tree along the others. -/
theorem exists_trees (hc : P.IsConnected) (d₀ : P.Dart) :
    ∃ (h : Region P → ℕ) (r : Region P → P.Dart) (g : P.Crossing → ℕ) (c : P.Crossing → P.Dart),
      (∀ v, v ≠ region d₀ → region (r v) = v ∧ h (region (P.edge (r v))) < h v) ∧
      (∀ v, v ≠ d₀.1 → (c v).1 = v ∧ g (P.edge (c v)).1 < g v) ∧
      ∀ x, (∃ v, v ≠ region d₀ ∧ (x = r v ∨ x = P.edge (r v))) ∨
        ∃ v, v ≠ d₀.1 ∧ (x = c v ∨ x = P.edge (c v)) := by
  classical
  have : Nonempty P.Dart := ⟨d₀⟩
  obtain ⟨h, r, htree⟩ := exists_tree_of_reflTransGen region P.edge (region d₀) (fun _ => True)
    fun F => reflTransGen_regions hc d₀ F
  let T : P.Dart → Prop := fun x => ∃ v, v ≠ region d₀ ∧ (x = r v ∨ x = P.edge (r v))
  have he : Function.Involutive P.edge := P.edge_edge
  have hT : ∀ x, T (P.edge x) ↔ T x := fun x => exists_congr fun v => and_congr_right fun _ => by
    rw [or_comm, he.injective.eq_iff, he.eq_iff]
  -- the other arcs connect the crossings
  let R : P.Crossing → P.Crossing → Prop := fun a b =>
    ∃ x : P.Dart, ¬T x ∧ x.1 = b ∧ (P.edge x).1 = a
  have hR : ∀ c, Relation.ReflTransGen R d₀.1 c := by
    let χ : P.Crossing → ℤ := fun c => if Relation.ReflTransGen R d₀.1 c then 1 else 0
    have hχ : ∀ x : P.Dart, Multiplicative.ofAdd (χ x.1 - χ (P.edge x).1) = 1 := by
      refine eq_one_of_supported_tree region P.edge (region d₀) h r
        (fun v hv => (htree v hv).1) (fun v hv => (htree v hv).2.1) _ (fun x => ?_)
        (fun x hx => by_contra fun hx' => hx ?_) fun x hx => ?_
      · rw [P.edge_edge, ← ofAdd_neg, neg_sub]
      · have h1 : R x.1 (P.edge x).1 :=
          ⟨P.edge x, fun h => hx' ((hT x).1 h), rfl, by rw [P.edge_edge]⟩
        have h2 : R (P.edge x).1 x.1 := ⟨x, hx', rfl, rfl⟩
        have h3 : Relation.ReflTransGen R d₀.1 x.1 ↔ Relation.ReflTransGen R d₀.1 (P.edge x).1 :=
          ⟨fun h => h.tail h1, fun h => h.tail h2⟩
        simp [χ, h3]
      · have h1 : ∑ y with region y = region x, (χ y.1 - χ (P.edge y).1) = 0 := by
          rw [Finset.sum_sub_distrib, sub_eq_zero, eq_comm]
          refine Finset.sum_equiv P.nextCorner (fun y => ?_) fun y _ => rfl
          rw [Finset.mem_filter_univ, Finset.mem_filter_univ, region_nextCorner]
        rwa [Finset.sum_eq_single_of_mem x (by simp) fun y hy hne => ofAdd_eq_one.1 (hx y
          (Finset.mem_filter.1 hy).2 hne)] at h1
    intro c
    induction (hc.loops_eq_zero_and_reflTransGen d₀.1).2 c with
    | refl => exact .refl
    | @tail a b _ hab ih =>
      obtain ⟨i, rfl⟩ := hab
      by_contra hb
      have := hχ (a, i)
      simp [χ, if_pos ih, if_neg hb] at this
  obtain ⟨g, c, hc'⟩ := exists_tree_of_reflTransGen Prod.fst P.edge d₀.1 (fun x => ¬T x) hR
  refine ⟨h, r, g, c, fun v hv => ⟨(htree v hv).1, (htree v hv).2.1⟩,
    fun v hv => ⟨(hc' v hv).1, (hc' v hv).2.1⟩, fun x => ?_⟩
  -- by Euler's formula the two trees have all arcs
  have h1 := ncard_tree_darts region P.edge P.edge_edge (region d₀) h r
    (fun v hv => (htree v hv).1) fun v hv => (htree v hv).2.1
  have h2 := ncard_tree_darts Prod.fst P.edge P.edge_edge d₀.1 g c (fun v hv => (hc' v hv).1)
    fun v hv => (hc' v hv).2.1
  have h3 : Disjoint {x | T x} {x | ∃ v, v ≠ d₀.1 ∧ (x = c v ∨ x = P.edge (c v))} := by
    rw [Set.disjoint_right]
    rintro x ⟨v, hv, rfl | rfl⟩
    · exact (hc' v hv).2.2
    · exact fun h => (hc' v hv).2.2 ((hT _).1 h)
  have h5 := Set.ncard_union_eq h3
  rw [h1, h2, card_region hc d₀, Fintype.card_fin] at h5
  refine (Set.eq_univ_iff_forall
    (s := {x | T x} ∪ {x | ∃ v, v ≠ d₀.1 ∧ (x = c v ∨ x = P.edge (c v))})).1
    (Set.eq_of_subset_of_ncard_le (Set.subset_univ _) ?_) x
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, ZMod.card]
  have := d₀.1.pos
  exact le_of_le_of_eq (by omega) h5.symm

/-- A function that does not change along a cycle is constant there. -/
theorem apply_eq_of_sameCycle {α β : Type*} [Finite α] {σ : Equiv.Perm α} {C : α → β} {x y : α}
    (hC : ∀ z, σ.SameCycle x z → C (σ z) = C z) (h : σ.SameCycle x y) : C y = C x := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, hC _ ⟨n, congrArg (· x) (zpow_natCast σ n)⟩, ih]

/-- A function on a cycle that changes at most at one place is constant. -/
theorem apply_eq_of_forall_ne {α β : Type*} [Finite α] (σ : Equiv.Perm α) {C : α → β} {x : α}
    (h : ∀ y, σ.SameCycle x y → y ≠ x → C (σ y) = C y) : C (σ x) = C x := by
  have h1 : Set.MapsTo σ.symm {y | σ.SameCycle x y ∧ C y = C x} {y | σ.SameCycle x y ∧ C y = C x} :=
    fun y hy => by
      have h2 : σ.SameCycle x (σ.symm y) := Equiv.Perm.sameCycle_symm_apply_right.2 hy.1
      refine ⟨h2, ?_⟩
      by_cases hx : σ.symm y = x
      · rw [hx]
      · rw [← h _ h2 hx, σ.apply_symm_apply, hy.2]
  exact (Equiv.Perm.perm_symm_mapsTo_iff_mapsTo.1 h1 (x := x) ⟨.refl _ _, rfl⟩).2

/-- Given factors come from a function along the cycles of a permutation, but for the places of a
set that meets these cycles. -/
theorem exists_apply_eq_mul {α C : Type*} [Finite α] [Group C] (σ : Equiv.Perm α) (S : Set α)
    (r : α → C) :
    ∃ b : α → C, ∀ y, σ y ∉ S → (∃ z ∈ S, σ.SameCycle z y) → b (σ y) = b y * r (σ y) := by
  classical
  let G : ℕ → α → C := fun n => n.rec (fun _ => 1) fun _ b y =>
    if y ∈ S then 1 else b (σ.symm y) * r y
  have hG : ∀ n y, G (n + 1) y = if y ∈ S then 1 else G n (σ.symm y) * r y := fun n y => rfl
  have key : ∀ k z, z ∈ S → ∀ n, k ≤ n → G (n + 1) ((σ ^ k) z) = G n ((σ ^ k) z) := by
    intro k z hz
    induction k with
    | zero => rintro (_ | n) - <;> simp [hG, hz, G]
    | succ k ih =>
      rintro (_ | n) hn
      · omega
      · rw [hG (n + 1), hG n ((σ ^ (k + 1)) z), pow_succ', Equiv.Perm.mul_apply,
          Equiv.symm_apply_apply, ih n (by omega)]
  refine ⟨G (orderOf σ), fun y hy ⟨z, hz, h⟩ => ?_⟩
  obtain ⟨k, hk, hk'⟩ := (Equiv.Perm.sameCycle_apply_right.2 h).exists_pow_eq'
  rw [← hk', ← key k z hz _ hk.le, hk', hG, if_neg hy, Equiv.symm_apply_apply]

/-- A product along a cycle does not change if its places are moved along. -/
theorem prod_apply_sameCycle {α C : Type*} [Fintype α] [CommMonoid C] (σ : Equiv.Perm α) (x : α)
    [DecidablePred (σ.SameCycle x)] (F : α → C) :
    ∏ y with σ.SameCycle x y, F (σ y) = ∏ y with σ.SameCycle x y, F y :=
  Finset.prod_equiv σ (fun y => by simp [Equiv.Perm.sameCycle_apply_right]) fun _ _ => rfl

/-- A sum along a cycle does not change if its places are moved along. -/
theorem sum_apply_sameCycle {α C : Type*} [Fintype α] [AddCommMonoid C] (σ : Equiv.Perm α) (x : α)
    [DecidablePred (σ.SameCycle x)] (F : α → C) :
    ∑ y with σ.SameCycle x y, F (σ y) = ∑ y with σ.SameCycle x y, F y :=
  Finset.sum_equiv σ (fun y => by simp [Equiv.Perm.sameCycle_apply_right]) fun _ _ => rfl

/-- Factors with product one along a cycle come from a function. -/
theorem exists_apply_eq_mul_of_prod_eq_one {α C : Type*} [Fintype α] [CommGroup C]
    (σ : Equiv.Perm α) (r : α → C) {x : α} [DecidablePred (σ.SameCycle x)]
    (h : ∏ y with σ.SameCycle x y, r y = 1) :
    ∃ b : α → C, ∀ y, σ.SameCycle x y → b (σ y) = b y * r (σ y) := by
  classical
  obtain ⟨b, hb⟩ := exists_apply_eq_mul σ {x} r
  refine ⟨b, fun y hy => ?_⟩
  by_cases hx : σ y = x
  · have h2 : ∏ y with σ.SameCycle x y, b (σ y) / (b y * r (σ y)) = 1 := by
      rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, prod_apply_sameCycle σ x b,
        prod_apply_sameCycle σ x r, h, mul_one, div_self']
    rw [Finset.prod_eq_single_of_mem y (by simpa using hy) fun z hz hzy => ?_] at h2
    · exact div_eq_one.1 h2
    · have hz' : σ z ≠ x := fun h3 => hzy (σ.injective (h3.trans hx.symm))
      rw [hb z hz' ⟨x, rfl, (Finset.mem_filter.1 hz).2⟩, div_self']
  · exact hb y hx ⟨x, rfl, hy⟩

/-- **Frames on the arcs of a connected diagram.** Let `K` give an element of a group to every
corner, with product `1` round every crossing and round every region but one.  Then the arcs have
frames that `K` transforms into each other. -/
theorem exists_frames (hc : P.IsConnected) (d₀ : P.Dart) (K : P.Dart → W)
    (hcross : ∀ c : P.Crossing, K (c, 1) * K (c, 2) * K (c, 3) * K (c, 0) = 1)
    (hregion : ∀ x, ¬P.nextCorner.SameCycle d₀ x → ∃ B : P.Dart → W,
      ∀ y, P.nextCorner.SameCycle x y → K (P.nextCorner y) = (B y)⁻¹ * B (P.nextCorner y)) :
    ∃ F : P.Dart → W, (∀ d, F (P.edge d) = F d) ∧ ∀ d, F (P.rot d) = F d * K (P.rot d) := by
  classical
  obtain ⟨h, r, g, c, hr, hc', hall⟩ := exists_trees hc d₀
  -- frames at every crossing
  let E : P.Dart → W := fun d => ![1, K (d.1, 1), K (d.1, 1) * K (d.1, 2),
    K (d.1, 1) * K (d.1, 2) * K (d.1, 3)] d.2
  have hE : ∀ d, E (P.rot d) = E d * K (P.rot d) := by
    rintro ⟨v, i⟩
    fin_cases i
    · exact (one_mul _).symm
    · rfl
    · rfl
    · exact (hcross v).symm
  -- along the tree of the crossings
  let U : P.Crossing → W := (measure g).wf.fix fun v IH =>
    if hv : v = d₀.1 then 1 else IH (P.edge (c v)).1 (hc' v hv).2 * E (P.edge (c v)) * (E (c v))⁻¹
  have hU : ∀ v, v ≠ d₀.1 → U v = U (P.edge (c v)).1 * E (P.edge (c v)) * (E (c v))⁻¹ :=
    fun v hv => by
      simp only [U]
      rw [WellFounded.fix_eq, dif_neg hv]
  let F : P.Dart → W := fun d => U d.1 * E d
  have hF : ∀ d, F (P.rot d) = F d * K (P.rot d) := fun d =>
    (congrArg (U d.1 * ·) (hE d)).trans (mul_assoc _ _ _).symm
  have hFc : ∀ v, v ≠ d₀.1 → F (P.edge (c v)) = F (c v) := fun v hv => by
    simp only [F]
    rw [(hc' v hv).1, hU v hv, inv_mul_cancel_right]
  refine ⟨F, ?_, hF⟩
  -- down the tree of the regions
  have key : ∀ v, v ≠ region d₀ → F (P.edge (r v)) = F (r v) := by
    by_contra! hcon
    obtain ⟨v, hv, hmax⟩ := Set.exists_max_image
      {v | v ≠ region d₀ ∧ F (P.edge (r v)) ≠ F (r v)} h (Set.toFinite _) hcon
    have h1 : ∀ y, region y = v → y ≠ r v → F (P.edge y) = F y := fun y hy hne => by
      rcases hall y with ⟨w, hw, rfl | rfl⟩ | ⟨w, hw, rfl | rfl⟩
      · exact (hne (by rw [← hy, (hr w hw).1])).elim
      · rw [P.edge_edge]
        by_contra hF'
        have h2 := hmax w ⟨hw, fun h3 => hF' h3.symm⟩
        have h3 := (hr w hw).2
        rw [hy] at h3
        omega
      · exact hFc w hw
      · rw [P.edge_edge, hFc w hw]
    obtain ⟨B, hB⟩ := hregion (r v) fun h2 =>
      hv.1 ((hr v hv.1).1.symm.trans (region_eq_iff.2 h2).symm)
    have h2 : ∀ y, F (P.nextCorner y) = F (P.edge y) * K (P.nextCorner y) := fun y => hF (P.edge y)
    have h3 := apply_eq_of_forall_ne P.nextCorner (C := fun y => F y * (B y)⁻¹) (x := r v)
      fun y hy hne => by
        rw [h2, h1 y ((region_eq_iff.2 hy).symm.trans (hr v hv.1).1) hne, hB y hy, mul_assoc,
          mul_inv_cancel_right]
    rw [h2, hB _ (.refl _ _), mul_assoc, mul_inv_cancel_right] at h3
    exact hv.2 (mul_right_cancel h3)
  intro d
  rcases hall d with ⟨w, hw, rfl | rfl⟩ | ⟨w, hw, rfl | rfl⟩
  · exact key w hw
  · rw [P.edge_edge, key w hw]
  · exact hFc w hw
  · rw [P.edge_edge, hFc w hw]

end KashaevVolumeConjecture.DiagramOctahedra
