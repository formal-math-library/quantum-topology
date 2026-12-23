import Canon.Other.Proofs.Lemmas.Topology.CircleEuler

/-!
# Euler characteristic of regions between graphs and of their unions

A region between two graphs over an interval has characteristic one. The characteristic is
additive for two closed pieces that meet in finitely many disjoint contractible closed sets, and
it exists for the union exactly when it exists for both pieces.

## Main results

* `Canon.CircleMaps.hasCircleEuler_betweenGraphs`
* `Canon.CircleMaps.HasCircleEuler.union_of_contractible`
* `Canon.CircleMaps.HasCircleEuler.exists_of_union_of_contractible`
* `Canon.CircleMaps.HasCircleEuler.union_of_surjective`
-/

noncomputable section

open Set Function

namespace Canon.CircleMaps

variable {M : Type} [MetricSpace M]

/-- The points over an interval between two graphs. -/
def betweenGraphs (a b : ℝ) (g h : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc a b ∧ p.2 ∈ Icc (g p.1) (h p.1)}

/-- The region between two continuous graphs over an interval is closed. -/
theorem isClosed_betweenGraphs {a b : ℝ} {g h : ℝ → ℝ} (hg : ContinuousOn g (Icc a b))
    (hh : ContinuousOn h (Icc a b)) : IsClosed (betweenGraphs a b g h) := by
  have hs : IsClosed (Icc a b ×ˢ (univ : Set ℝ)) := isClosed_Icc.prod isClosed_univ
  have hfst : MapsTo Prod.fst (Icc a b ×ˢ (univ : Set ℝ)) (Icc a b) := fun p hp => hp.1
  convert (hs.isClosed_le (hg.comp continuous_fst.continuousOn hfst)
    continuous_snd.continuousOn).inter
    (hs.isClosed_le continuous_snd.continuousOn
      (hh.comp continuous_fst.continuousOn hfst)) using 1
  ext p
  simp only [betweenGraphs, mem_ofPred_eq, mem_inter_iff, mem_prod, mem_univ, and_true, mem_Icc,
    comp_apply]
  tauto

/-- The region between two continuous graphs over an interval is contractible. -/
theorem contractibleSpace_betweenGraphs {a b : ℝ} {g h : ℝ → ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) (hle : ∀ x ∈ Icc a b, g x ≤ h x) :
    ContractibleSpace (betweenGraphs a b g h) := by
  have : ContractibleSpace (Icc a b) :=
    (convex_Icc a b).contractibleSpace (nonempty_Icc.2 hab)
  have hg' : Continuous fun x : Icc a b => g x := hg.domRestrict
  let proj : C(betweenGraphs a b g h, Icc a b) := ⟨fun p => ⟨p.1.1, p.2.1⟩, by fun_prop⟩
  let sec : C(Icc a b, betweenGraphs a b g h) :=
    ⟨fun x => ⟨(x.1, g x), x.2, le_rfl, hle x x.2⟩,
      (continuous_subtype_val.prodMk hg').subtype_mk _⟩
  have hF : Continuous fun q : unitInterval × betweenGraphs a b g h =>
      ((q.2.1.1, g q.2.1.1 + (q.1 : ℝ) * (q.2.1.2 - g q.2.1.1)) : ℝ × ℝ) := by
    have : Continuous fun q : unitInterval × betweenGraphs a b g h => g q.2.1.1 :=
      hg'.comp (proj.continuous.comp continuous_snd)
    exact (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk
      (this.add ((continuous_subtype_val.comp continuous_fst).mul
        ((continuous_snd.comp (continuous_subtype_val.comp continuous_snd)).sub this)))
  let H : (sec.comp proj).Homotopy (ContinuousMap.id _) :=
    { toFun := fun q => ⟨(q.2.1.1, g q.2.1.1 + (q.1 : ℝ) * (q.2.1.2 - g q.2.1.1)), q.2.2.1,
        by nlinarith [q.1.2.1, q.2.2.2.1], by nlinarith [q.1.2.2, q.2.2.2.1, q.2.2.2.2]⟩
      continuous_toFun := hF.subtype_mk _
      map_zero_left := fun p => Subtype.ext (Prod.ext rfl (by simp [sec, proj]))
      map_one_left := fun p => Subtype.ext (Prod.ext rfl (by simp)) }
  exact ContinuousMap.HomotopyEquiv.contractibleSpace
    ⟨proj, sec, ⟨H⟩, ContinuousMap.Homotopic.refl _⟩

/-- The region between two continuous graphs over an interval has characteristic one. -/
theorem hasCircleEuler_betweenGraphs {a b : ℝ} {g h : ℝ → ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) (hle : ∀ x ∈ Icc a b, g x ≤ h x) :
    HasCircleEuler (betweenGraphs a b g h) 1 :=
  have := contractibleSpace_betweenGraphs hab hg hle
  hasCircleEuler_of_contractibleSpace

/-- The region with the two coordinates exchanged has characteristic one as well. -/
theorem hasCircleEuler_swap_betweenGraphs {a b : ℝ} {g h : ℝ → ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) (hle : ∀ x ∈ Icc a b, g x ≤ h x) :
    HasCircleEuler (Prod.swap '' betweenGraphs a b g h : Set (ℝ × ℝ)) 1 :=
  (hasCircleEuler_betweenGraphs hab hg hle).of_homeomorph
    ((Homeomorph.prodComm ℝ ℝ).image (betweenGraphs a b g h))

/-- Finitely many disjoint contractible closed sets have as characteristic their number, and
their maps to the circle lift. -/
theorem hasCircleEuler_biUnion_contractible {ι : Type} (S : Finset ι) (P : ι → Set M)
    (hP : ∀ i ∈ S, IsClosed (P i)) (hd : (S : Set ι).PairwiseDisjoint P)
    (hc : ∀ i ∈ S, ContractibleSpace (P i)) :
    HasCircleEuler (⋃ i ∈ S, P i : Set M) S.card ∧
      Module.rank ℤ (CircleClasses (⋃ i ∈ S, P i : Set M)) = 0 := by
  classical
  have hχ := HasCircleEuler.iUnion S P hP hd (fun _ => 1) fun i hi =>
    have := hc i hi
    hasCircleEuler_of_contractibleSpace
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hχ
  refine ⟨hχ, ?_⟩
  obtain ⟨h₀, h₁, e₀, e₁, e⟩ := hχ
  suffices h : h₀ ≤ S.card by
    obtain rfl : h₁ = 0 := by omega
    simpa using e₁
  have hne : ∀ i : S, Nonempty (P i) := fun i => have := hc i i.2; inferInstance
  let pt := fun i : S => (hne i).some
  let ev : C((⋃ i ∈ S, P i : Set M), ℤ) →+ (S → ℤ) :=
    { toFun := fun f i => f ⟨(pt i).1, mem_biUnion i.2 (pt i).2⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hev : Injective ev := (injective_iff_map_eq_zero _).2 fun f hf =>
    ContinuousMap.ext fun ⟨x, hx⟩ => by
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hx
      have := hc i hi
      let ι' : C(P i, (⋃ i ∈ S, P i : Set M)) :=
        ⟨inclusion (subset_biUnion_of_mem (u := P) hi), continuous_inclusion _⟩
      have h := PreconnectedSpace.constant inferInstance (f.comp ι').continuous
        (x := ⟨x, hxi⟩) (y := pt ⟨i, hi⟩)
      exact h.trans (congrFun hf ⟨i, hi⟩)
  have hle := LinearMap.rank_le_of_injective ev.toIntLinearMap hev
  rw [e₀, rank_fun', Fintype.card_coe] at hle
  exact_mod_cast hle

/-- The sequence of two closed subsets that meet in finitely many disjoint contractible sets. -/
lemma exists_union_of_contractible {s t : Set M} (hs : IsClosed s) (ht : IsClosed t)
    {ι : Type} (S : Finset ι) (P : ι → Set M) (hP : ∀ i ∈ S, IsClosed (P i))
    (hd : (S : Set ι).PairwiseDisjoint P) (hc : ∀ i ∈ S, ContractibleSpace (P i))
    (hst : s ∩ t = ⋃ i ∈ S, P i)
    (h : (∃ u, HasCircleEuler (s ∪ t : Set M) u) ∨
      ((∃ a, HasCircleEuler s a) ∧ ∃ b, HasCircleEuler t b)) :
    ∃ a b : ℤ, HasCircleEuler s a ∧ HasCircleEuler t b ∧
      HasCircleEuler (s ∪ t : Set M) (a + b - S.card) := by
  let A : Set (s ∪ t : Set M) := Subtype.val ⁻¹' s
  let B : Set (s ∪ t : Set M) := Subtype.val ⁻¹' t
  have eA := pieceHomeomorph (subset_union_left : s ⊆ s ∪ t)
  have eB := pieceHomeomorph (subset_union_right : t ⊆ s ∪ t)
  have eC : (A ∩ B : Set (s ∪ t : Set M)) ≃ₜ (⋃ i ∈ S, P i : Set M) :=
    (pieceHomeomorph (inter_subset_left.trans subset_union_left)).trans (Homeomorph.setCongr hst)
  obtain ⟨hC, hC'⟩ := hasCircleEuler_biUnion_contractible S P hP hd hc
  obtain ⟨a, b, u, d, ha, hb, hu, he, hd, -⟩ := exists_nat_ranks_of_cover
    (hs.preimage continuous_subtype_val : IsClosed A) (ht.preimage continuous_subtype_val)
    (eq_univ_of_forall fun x => x.2) (hC.of_homeomorph eC.symm)
    (h.imp_right fun ⟨⟨a, ha⟩, b, hb⟩ =>
      ⟨⟨a, ha.of_homeomorph eA.symm⟩, b, hb.of_homeomorph eB.symm⟩)
  refine ⟨a, b, ha.of_homeomorph eA, hb.of_homeomorph eB, ?_⟩
  obtain rfl : d = 0 := by
    obtain ⟨h₀, h₁, e₀, e₁, e⟩ := hC.of_homeomorph eC.symm
    obtain ⟨k₀, k₁, f₀, f₁, f⟩ := hC
    obtain rfl : h₀ = k₀ := Nat.cast_injective
      ((e₀.symm.trans (intPullbackEquiv eC).symm.toIntLinearEquiv.rank_eq).trans f₀)
    obtain rfl : k₁ = 0 := by exact_mod_cast f₁.symm.trans hC'
    obtain rfl : h₁ = 0 := by omega
    exact hd (by simpa using e₁)
  exact (show u = a + b - S.card by omega) ▸ hu

/-- Additivity for two closed pieces that meet in finitely many disjoint contractible sets. -/
theorem HasCircleEuler.union_of_contractible {s t : Set M} (hs : IsClosed s) (ht : IsClosed t)
    {a b : ℤ} (ha : HasCircleEuler s a) (hb : HasCircleEuler t b)
    {ι : Type} (S : Finset ι) (P : ι → Set M) (hP : ∀ i ∈ S, IsClosed (P i))
    (hd : (S : Set ι).PairwiseDisjoint P) (hc : ∀ i ∈ S, ContractibleSpace (P i))
    (hst : s ∩ t = ⋃ i ∈ S, P i) :
    HasCircleEuler (s ∪ t : Set M) (a + b - S.card) := by
  obtain ⟨a', b', ha', hb', hu⟩ :=
    exists_union_of_contractible hs ht S P hP hd hc hst (.inr ⟨⟨a, ha⟩, b, hb⟩)
  rwa [← ha.eq ha', ← hb.eq hb'] at hu

/-- If a union of two closed pieces that meet in finitely many disjoint contractible sets has a
characteristic, so have the pieces, with the same equation. -/
theorem HasCircleEuler.exists_of_union_of_contractible {s t : Set M} (hs : IsClosed s)
    (ht : IsClosed t) {u : ℤ} (hu : HasCircleEuler (s ∪ t : Set M) u)
    {ι : Type} (S : Finset ι) (P : ι → Set M) (hP : ∀ i ∈ S, IsClosed (P i))
    (hd : (S : Set ι).PairwiseDisjoint P) (hc : ∀ i ∈ S, ContractibleSpace (P i))
    (hst : s ∩ t = ⋃ i ∈ S, P i) :
    ∃ a b : ℤ, HasCircleEuler s a ∧ HasCircleEuler t b ∧ a + b = u + S.card := by
  obtain ⟨a, b, ha, hb, hu'⟩ :=
    exists_union_of_contractible hs ht S P hP hd hc hst (.inl ⟨u, hu⟩)
  exact ⟨a, b, ha, hb, by linarith [hu.eq hu']⟩

/-- Additivity for two closed pieces when every class of circle maps on their overlap extends to
the first, as it does if the overlap has no classes or is a retract of the piece. -/
theorem HasCircleEuler.union_of_surjective {s t : Set M} (hs : IsClosed s) (ht : IsClosed t)
    {a b c : ℤ} (hc : HasCircleEuler (s ∩ t : Set M) c)
    (hr : Surjective (classesPullback
      (⟨inclusion inter_subset_left, continuous_inclusion _⟩ : C((s ∩ t : Set M), s))))
    (ha : HasCircleEuler s a) (hb : HasCircleEuler t b) :
    HasCircleEuler (s ∪ t : Set M) (a + b - c) := by
  let A : Set (s ∪ t : Set M) := Subtype.val ⁻¹' s
  let B : Set (s ∪ t : Set M) := Subtype.val ⁻¹' t
  have eA := pieceHomeomorph (subset_union_left : s ⊆ s ∪ t)
  have eB := pieceHomeomorph (subset_union_right : t ⊆ s ∪ t)
  let eC : (A ∩ B : Set (s ∪ t : Set M)) ≃ₜ (s ∩ t : Set M) :=
    pieceHomeomorph (inter_subset_left.trans subset_union_left)
  obtain ⟨a', b', u, d, ha', hb', hu, he, -, hd⟩ := exists_nat_ranks_of_cover
    (hs.preimage continuous_subtype_val : IsClosed A) (ht.preimage continuous_subtype_val)
    (eq_univ_of_forall fun x => x.2) (hc.of_homeomorph eC.symm)
    (.inr ⟨⟨a, ha.of_homeomorph eA.symm⟩, b, hb.of_homeomorph eB.symm⟩)
  obtain rfl : d = 0 := hd fun w => by
    obtain ⟨f, rfl⟩ := circleClass_surjective w
    obtain ⟨v, hv⟩ := hr (circleClass (f.comp (eC.symm : C((s ∩ t : Set M), _))))
    obtain ⟨g, rfl⟩ := circleClass_surjective v
    refine ⟨circleClass (g.comp ⟨fun x => ⟨x.1.1, x.2⟩, by fun_prop⟩), ?_⟩
    obtain ⟨θ, hθ⟩ := (circleClass_eq_iff _ _).1 hv
    exact (circleClass_eq_iff _ _).2 ⟨θ.comp (eC : C(_, (s ∩ t : Set M))), fun x => hθ (eC x)⟩
  rw [← (ha'.of_homeomorph eA).eq ha, ← (hb'.of_homeomorph eB).eq hb]
  exact (show u = a' + b' - c by omega) ▸ hu

end Canon.CircleMaps
