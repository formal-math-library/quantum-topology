/-
Pushing an edge across a triangle.
-/
import Canon.Lemmas.Topology.SpaceShear
import Canon.Topology.ThreeManifold.Moise.Proofs.Smoothing.Weights

/-!
# Pushing an edge across a triangle

In weights with vertex maps on a closed 3-manifold there is a homeomorphism which carries an edge
`a b` of a triangle `a b m` onto the two other sides and fixes every other vertex and edge away
from `m`. It is the composite of two shears along the median, in the maps of `a` and of `m`: each
moves a graph over the edge to a higher one, near the swept part of the triangle, by less and less
towards the ends of the edge.

## Main results

* `Manifold3.VertexMaps.exists_triangleMove`
-/

noncomputable section

open Set Function Filter Topology Metric

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {V : Type*} [DecidableEq V] {W : Weights M V}

/-- An edge of a triangle is carried onto the two other sides by a homeomorphism which fixes the
other vertices and edges away from the opposite vertex. -/
theorem VertexMaps.exists_triangleMove (P : VertexMaps W) {a b m : V} (hab : a ≠ b) (ham : a ≠ m)
    (hbm : b ≠ m) (ht : ({a, b, m} : Finset V) ∈ W.faces) :
    ∃ Φ : M ≃ₜ M, Φ '' W.closedFace {a, b} = W.closedFace {a, m} ∪ W.closedFace {m, b} ∧
      ∀ e ∈ W.faces, e.card ≤ 2 → m ∉ e → e ≠ {a, b} → ∀ p ∈ W.closedFace e, Φ p = p := by
  classical
  set T : Finset V := {a, b, m}
  have haT : a ∈ T := by simp [T]
  have hmT : m ∈ T := by simp [T]
  set others : M → ℝ := fun p => 1 - (W.weight a p + W.weight b p + W.weight m p)
  have hothers : Continuous others :=
    continuous_const.sub (((W.continuous_weight a).add (W.continuous_weight b)).add
      (W.continuous_weight m))
  have hsum : ∀ w : V → ℝ, ∑ x ∈ T, w x = w a + w b + w m := fun w => by
    simp [T, Finset.sum_insert, hab, ham, hbm, add_assoc]
  have hsubT : ∀ p, ∑ x ∈ T ∪ W.carrier p, W.weight x p = 1 := fun p => by
    rw [← Weights.sum_eq_one (W := W) (s := T ∪ W.carrier p) Finset.subset_union_right]
  have hothers0 : ∀ p, 0 ≤ others p := fun p => by
    have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x => W.weight x p) (s := T)
      (t := T ∪ W.carrier p) Finset.subset_union_left fun x _ _ => W.weight_nonneg x p
    rw [hsubT, hsum] at this
    simp only [others]
    linarith
  have hothers_zero : ∀ p, others p = 0 → W.carrier p ⊆ T := fun p hp x hx => by
    by_contra hxT
    have h := Finset.sum_le_sum_of_subset_of_nonneg (s := insert x T) (t := T ∪ W.carrier p)
      (Finset.insert_subset (Finset.mem_union_right _ hx) Finset.subset_union_left)
      fun y _ _ => W.weight_nonneg y p
    rw [Finset.sum_insert hxT, hsubT, hsum] at h
    have := W.mem_carrier.1 hx
    simp only [others] at hp
    linarith
  have hzero_others : ∀ p, W.carrier p ⊆ T → others p = 0 := fun p hp => by
    have := Weights.sum_eq_one hp
    rw [hsum] at this
    simp [others, this]
  -- coordinates along the edge and the median in the map of a vertex of the triangle
  have hcoord : ∀ x ∈ T, ∃ φ : M → Fin 3 → ℝ, Continuous φ ∧ InjOn φ (W.openStar {x}) ∧
      (∀ U ⊆ W.openStar {x}, IsOpen U → IsOpen (φ '' U)) ∧
      ∀ p, others p = 0 → φ p = ![W.weight b p - W.weight a p, W.weight m p, 0] := by
    intro x hx
    set A := P.pos x a
    set B := P.pos x b
    set C := P.pos x m
    set c : EuclideanSpace ℝ (Fin 3) := (2 : ℝ)⁻¹ • (A + B)
    have hli : LinearIndependent ℝ ![(2 : ℝ)⁻¹ • (B - A), C - c] := by
      refine LinearIndependent.pair_iff.2 fun l l' h => ?_
      let d : V → ℝ := fun y => if y = a then -(l + l') / 2 else if y = b then (l - l') / 2 else l'
      have hd : d a = -(l + l') / 2 ∧ d b = (l - l') / 2 ∧ d m = l' := by
        simp [d, hab.symm, ham.symm, hbm.symm]
      have := P.eq_zero_of_sum (d := d) ht hx (by rw [hsum, hd.1, hd.2.1, hd.2.2]; ring) (by
        simp [T, Finset.sum_insert, hab, ham, hbm, hd.1, hd.2.1, hd.2.2]
        linear_combination (norm := module) h)
      have ha := this a haT
      have hm := this m hmT
      rw [hd.1] at ha
      rw [hd.2.2] at hm
      constructor <;> linarith
    obtain ⟨d₃, hd₃⟩ := exists_linearIndependent_snoc_of_lt_finrank hli (by simp)
    let β : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
      basisOfLinearIndependentOfCardEqFinrank hd₃ (by simp)
    let L : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] (Fin 3 → ℝ) := β.equivFun.toContinuousLinearEquiv
    have hL0 : L ((2 : ℝ)⁻¹ • (B - A)) = ![1, 0, 0] ∧ L (C - c) = ![0, 1, 0] := by
      have h0 : β 0 = (2 : ℝ)⁻¹ • (B - A) := by simp [β]
      have h1 : β 1 = C - c := by simp [β]
      constructor
      · rw [← h0]; funext i; fin_cases i <;> simp [L]
      · rw [← h1]; funext i; fin_cases i <;> simp [L]
    refine ⟨fun p => L (W.linearMapAt (P.pos x) x p - c),
      L.continuous.comp ((Weights.continuous_linearMapAt _ _).sub continuous_const),
      fun p hp q hq h => P.injOn x hp hq (sub_left_injective (L.injective h)),
      fun U hU hUo => ?_, fun p hp => ?_⟩
    · rw [show (fun p => L (W.linearMapAt (P.pos x) x p - c)) =
        (fun y => L (y - c)) ∘ W.linearMapAt (P.pos x) x from rfl, image_comp]
      exact ((Homeomorph.subRight c).trans L.toHomeomorph).isOpenMap _ (P.isOpen_image x hUo hU)
    · show L (W.linearMapAt (P.pos x) x p - c) = _
      have hlin : W.linearMapAt (P.pos x) x p - c =
          (W.weight b p - W.weight a p) • ((2 : ℝ)⁻¹ • (B - A)) + W.weight m p • (C - c) := by
        rw [Weights.linearMapAt_eq _ ht hx (hothers_zero p hp)]
        have h1 : W.weight a p = 1 - W.weight b p - W.weight m p := by
          simp only [others] at hp
          linarith
        simp only [T, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, hab, ham, hbm,
          or_self, not_false_eq_true, Finset.sum_singleton, h1, c, A, B, C]
        module
      rw [hlin, map_add, L.map_smul (W.weight b p - W.weight a p), L.map_smul (W.weight m p),
        hL0.1, hL0.2]
      funext i
      fin_cases i <;> simp
  have hpoint : ∀ s t : ℝ, 0 ≤ t → t ≤ 1 - |s| → ∃ q, others q = 0 ∧
      W.weight a q = (1 - s - t) / 2 ∧ W.weight b q = (1 + s - t) / 2 ∧ W.weight m q = t := by
    intro s t h0 h1
    obtain ⟨q, hq⟩ := W.exists_point T ht
      (fun y => if y = a then (1 - s - t) / 2 else if y = b then (1 + s - t) / 2 else t)
      (fun y _ => by
        have := le_abs_self s
        have := neg_le_abs s
        split_ifs <;> linarith)
      (by rw [hsum]; simp [hab.symm, ham.symm, hbm.symm]; ring)
    refine ⟨q, hzero_others q fun y hy => ?_, ?_, ?_, ?_⟩
    · by_contra hyT
      rw [W.mem_carrier, hq y, indicator_of_notMem (Finset.mem_coe.not.2 hyT)] at hy
      exact lt_irrefl _ hy
    · simp [hq a, T]
    · simp [hq b, T, hab.symm]
    · simp [hq m, T, ham.symm, hbm.symm]
  have hunique : ∀ p q, others p = 0 → others q = 0 →
      W.weight b p - W.weight a p = W.weight b q - W.weight a q →
      W.weight m p = W.weight m q → p = q := fun p q hp hq h1 h2 => by
    refine W.eq_of_weight p q fun y => ?_
    simp only [others] at hp hq
    by_cases hy : y ∈ T
    · simp only [T, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> linarith
    · rw [Weights.weight_eq_zero fun h => hy (hothers_zero p (by simp [others]; linarith) h),
        Weights.weight_eq_zero fun h => hy (hothers_zero q (by simp [others]; linarith) h)]
  obtain ⟨φ₁, hφ₁c, hφ₁i, hφ₁o, hφ₁⟩ := hcoord a haT
  obtain ⟨φ₂, hφ₂c, hφ₂i, hφ₂o, hφ₂⟩ := hcoord m hmT
  have hend : ∀ φ : M → Fin 3 → ℝ,
      (∀ p, others p = 0 → φ p = ![W.weight b p - W.weight a p, W.weight m p, 0]) →
      ∀ p p', others p = 0 → others p' = 0 → |φ p 0| = 1 → φ p 1 = 0 → φ p 2 = 0 →
        φ p' = φ p → p' = p := fun φ hφ p p' hp hp' _ _ _ h => by
    rw [hφ p hp, hφ p' hp'] at h
    exact hunique p' p hp' hp (by simpa using congrFun h 0) (by simpa using congrFun h 1)
  have hsub₁ : W.openStar {a, b} ⊆ W.openStar {a} := fun p hp =>
    (Finset.singleton_subset_iff.2 (Finset.mem_insert_self a _)).trans hp
  obtain ⟨Φ₁, hΦ₁, hΦ₁'⟩ := exists_shear hφ₁c (Weights.isOpen_openStar {a, b}) (hφ₁i.mono hsub₁)
    (fun U hU => hφ₁o U (hU.trans hsub₁)) hothers hothers0 continuous_const
    (v := fun s => (1 - |s|) / 2) (by fun_prop)
    (fun s hs => ⟨le_rfl, by linarith, by linarith⟩)
    (fun s hs t ⟨ht0, ht1⟩ => by
      obtain ⟨q, hq, hqa, hqb, hqm⟩ := hpoint s t ht0 (by linarith)
      refine ⟨q, Weights.mem_openStar.2 fun y hy => ?_, hq,
        by rw [hφ₁ q hq, hqa, hqb, hqm]; congr 1; ring⟩
      have := le_abs_self s
      have := neg_le_abs s
      rcases Finset.mem_insert.1 hy with rfl | hy
      · rw [hqa]; linarith
      · rw [Finset.mem_singleton.1 hy, hqb]; linarith)
    (hend φ₁ hφ₁)
  obtain ⟨Φ₂, hΦ₂, hΦ₂'⟩ := exists_shear hφ₂c (Weights.isOpen_openStar {m}) hφ₂i hφ₂o hothers
    hothers0 (u := fun s => (1 - |s|) / 2) (by fun_prop) (v := fun s => 1 - |s|) (by fun_prop)
    (fun s hs => ⟨by linarith, by linarith, le_rfl⟩)
    (fun s hs t ⟨ht0, ht1⟩ => by
      obtain ⟨q, hq, hqa, hqb, hqm⟩ := hpoint s t (by linarith) ht1
      exact ⟨q, Weights.mem_openStar_singleton.2 (by rw [hqm]; linarith), hq,
        by rw [hφ₂ q hq, hqa, hqb, hqm]; congr 1; ring⟩)
    (hend φ₂ hφ₂)
  have hfix : ∀ e : Finset V, e.card ≤ 2 → m ∉ e → e ≠ {a, b} → ∀ p ∈ W.closedFace e,
      Φ₂ (Φ₁ p) = p := fun e hec hme hne p hp => by
    rw [hΦ₁ p fun h => hne (Finset.eq_of_subset_of_card_le (h.trans hp)
        (by rw [Finset.card_pair hab]; exact hec)).symm,
      hΦ₂ p fun h => hme (hp (Finset.singleton_subset_iff.1 h))]
  refine ⟨Φ₁.trans Φ₂, ?_, fun e _ => hfix e⟩
  -- the edge over `[-1, 1]`
  have hedge : ∀ p, p ∈ W.closedFace {a, b} → others p = 0 ∧ W.weight m p = 0 := fun p hp =>
    ⟨hzero_others p (hp.trans (by simp [T, Finset.insert_subset_iff])),
      Weights.weight_eq_zero fun h => by simpa [ham.symm, hbm.symm] using hp h⟩
  have hends : ∀ x, x = a ∨ x = b → ∀ p, W.carrier p ⊆ {x} → Φ₂ (Φ₁ p) = p := fun x hx p hp =>
    hfix {x} (by simp) (by simp; rcases hx with rfl | rfl <;> [exact ham.symm; exact hbm.symm])
      (fun h => by have := congrArg Finset.card h; simp [Finset.card_pair hab] at this) p hp
  have himage : ∀ p ∈ W.closedFace {a, b}, others (Φ₂ (Φ₁ p)) = 0 ∧
      W.weight b (Φ₂ (Φ₁ p)) - W.weight a (Φ₂ (Φ₁ p)) = W.weight b p - W.weight a p ∧
      W.weight m (Φ₂ (Φ₁ p)) = 1 - |W.weight b p - W.weight a p| := by
    intro p hp
    obtain ⟨h0, hm0⟩ := hedge p hp
    have h0' := h0
    simp only [others, hm0, add_zero] at h0'
    by_cases hmem : a ∈ W.carrier p ∧ b ∈ W.carrier p
    · set s := W.weight b p - W.weight a p
      have hs : |s| < 1 := abs_lt.2
        ⟨by linarith [W.mem_carrier.1 hmem.2], by linarith [W.mem_carrier.1 hmem.1]⟩
      obtain ⟨-, hf1, hφ1⟩ := hΦ₁' p (fun y hy => by
        rcases Finset.mem_insert.1 hy with rfl | hy
        exacts [hmem.1, Finset.mem_singleton.1 hy ▸ hmem.2]) h0 s hs (by rw [hφ₁ p h0, hm0])
      rw [hφ₁ _ hf1] at hφ1
      have e0 := congrFun hφ1 0
      have e1 := congrFun hφ1 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at e0 e1
      obtain ⟨-, hf2, hφ2⟩ := hΦ₂' (Φ₁ p)
        (Weights.mem_openStar_singleton.2 (by rw [e1]; linarith)) hf1 s hs
        (by rw [hφ₂ _ hf1, e0, e1])
      rw [hφ₂ _ hf2] at hφ2
      exact ⟨hf2, by simpa using congrFun hφ2 0, by simpa using congrFun hφ2 1⟩
    · obtain ⟨x, hx, hxp⟩ : ∃ x, (x = a ∨ x = b) ∧ W.carrier p ⊆ {x} := by
        rcases not_and_or.1 hmem with h | h
        · refine ⟨b, Or.inr rfl, fun y hy => ?_⟩
          rcases Finset.mem_insert.1 (hp hy) with rfl | hy'
          exacts [absurd hy h, hy']
        · refine ⟨a, Or.inl rfl, fun y hy => ?_⟩
          rcases Finset.mem_insert.1 (hp hy) with rfl | hy'
          exacts [Finset.mem_singleton_self _, absurd (Finset.mem_singleton.1 hy' ▸ hy) h]
      rw [hends x hx p hxp]
      refine ⟨h0, rfl, ?_⟩
      rw [hm0]
      rcases not_and_or.1 hmem with h | h
      · rw [Weights.weight_eq_zero h, sub_zero, abs_of_nonneg (W.weight_nonneg _ _)]
        linarith [Weights.weight_eq_zero (W := W) h]
      · rw [Weights.weight_eq_zero h, zero_sub, abs_neg, abs_of_nonneg (W.weight_nonneg _ _)]
        linarith [Weights.weight_eq_zero (W := W) h]
  apply subset_antisymm
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨h0, hs, hm⟩ := himage p hp
    show Φ₂ (Φ₁ p) ∈ _
    set q := Φ₂ (Φ₁ p)
    have hqT := hothers_zero q h0
    simp only [others] at h0
    rcases le_total 0 (W.weight b p - W.weight a p) with hpos | hpos
    · rw [abs_of_nonneg hpos] at hm
      refine Or.inr fun y hy => ?_
      have hy' := hqT hy
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hy' ⊢
      rcases hy' with rfl | rfl | rfl
      · exact absurd (W.mem_carrier.1 hy) (by linarith)
      · exact Or.inr rfl
      · exact Or.inl rfl
    · rw [abs_of_nonpos hpos] at hm
      refine Or.inl fun y hy => ?_
      have hy' := hqT hy
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hy' ⊢
      rcases hy' with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd (W.mem_carrier.1 hy) (by linarith)
      · exact Or.inr rfl
  · intro q hq
    have hqT : others q = 0 := hzero_others q (by
      rcases hq with h | h <;> exact h.trans (by simp [T, Finset.insert_subset_iff]))
    have hq' := hqT
    simp only [others] at hq'
    have hna := W.weight_nonneg a q
    have hnb := W.weight_nonneg b q
    set s := W.weight b q - W.weight a q
    have hs : W.weight m q = 1 - |s| := by
      rcases hq with h | h
      · have hb0 : W.weight b q = 0 :=
          Weights.weight_eq_zero fun h' => by simpa [hab.symm, hbm] using h h'
        rw [abs_of_nonpos (show s ≤ 0 by simp [s, hb0, hna])]
        simp only [s, hb0] at *
        linarith
      · have ha0 : W.weight a q = 0 :=
          Weights.weight_eq_zero fun h' => by simpa [hab, ham] using h h'
        rw [abs_of_nonneg (show 0 ≤ s by simp [s, ha0, hnb])]
        simp only [s, ha0] at *
        linarith
    obtain ⟨p, hp0, hpa, hpb, hpm⟩ := hpoint s 0 le_rfl (by linarith [W.weight_nonneg m q])
    have hpe : p ∈ W.closedFace {a, b} := fun y hy => by
      have hy' := hothers_zero p hp0 hy
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hy' ⊢
      rcases hy' with h | h | rfl
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd (W.mem_carrier.1 hy) (by rw [hpm]; exact lt_irrefl _)
    refine ⟨p, hpe, ?_⟩
    obtain ⟨h0, hs', hm⟩ := himage p hpe
    have hps : W.weight b p - W.weight a p = s := by rw [hpa, hpb]; ring
    rw [hps] at hs' hm
    exact hunique _ _ h0 hqT hs' (hm.trans hs.symm)

end Manifold3

end
