import Canon.Knot.GoussarovMove.Sanity
import Canon.Lemmas.Clasper.PureBraidInsertion
import Canon.Published2.Braid.Insertion

/-!
# Tests for the insertion of a braid into a knot

The moves of Goussarov and Habiro are the insertions of the Brunnian braids; every pure braid on
three strands can be inserted into the unknot, and the result may be a non-trivial knot; only pure
braids can be inserted; the insertion of a deep commutator does not change the invariants of low
order, so that it does not lead from the unknot to the trefoil; and an insertion is an insertion in
the sense of `Clasper.Link.IsRelatedByBraid`.
-/

namespace Published2.Braid.InsertionSanity

open scoped Manifold ContDiff
open Knot (Link)
open _root_.Braid

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)}
  {K K' L L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}

/-- The move `M_n` of Goussarov and Habiro is the insertion of the Brunnian braid on `n + 2`
strands. -/
theorem isInsertion_brunnianWord_iff (n : ℕ) :
    IsInsertion (Knot.IsGoussarovMove.brunnianWord n) K K' ↔ Knot.IsGoussarovMove n K K' :=
  Iff.rfl

/-- An insertion depends on the isotopy classes of the two knots only. -/
theorem isInsertion_of_isotopic (h : IsInsertion w K K') (e : K.IsotopicB L)
    (e' : K'.IsotopicB L') : IsInsertion w L L' := by
  obtain ⟨k, k', h₁, h₂, h₃⟩ := h
  exact ⟨k, k', h₁.trans e, h₂.trans e', h₃⟩

/-- Example. Every pure braid on three strands can be inserted into the unknot; the result is the
serpentine closure of the braid. -/
theorem isInsertion_serpentine_unknot (w : List (Fin (3 - 1) × Bool)) (hw : strandPerm w = 1) :
    IsInsertion w (Serpentine.serpentine w hw) Knot.unknot :=
  ⟨_, _, Link.IsotopicB.refl _, Serpentine.serpentine_nil_isotopic_unknot,
    Serpentine.serpentine_carrier_inter_braidBox w hw,
    Serpentine.serpentine_carrier_inter_braidBox [] strandPerm_nil,
    fun _ ht => Serpentine.curve_eq_of_notMem hw ht⟩

/-- Example. An insertion can change the knot. -/
theorem exists_isInsertion_unknot_not_isotopic :
    ∃ (w : List (Fin (3 - 1) × Bool))
      (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1),
      IsInsertion w K Knot.unknot ∧ ¬ K.IsotopicB Knot.unknot :=
  ⟨_, _, Knot.GoussarovMoveSanity.isGoussarovMove_one_and_not_isotopic⟩

/-! ### Only pure braids can be inserted -/

/-- A point of a strand, at height `1 - s`. -/
private noncomputable def point (w : List (Fin (n - 1) × Bool)) (k : Fin n) (s : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[(strand w k (w.length * s)).re, (strand w k (w.length * s)).im, 1 - s]

private theorem continuous_point (w : List (Fin (n - 1) × Bool)) (k : Fin n) :
    Continuous (point w k) := by
  have h := (contDiff_strand w k).continuous
  unfold point
  fun_prop

private theorem point_inj {k k' : Fin n} {s s' : ℝ} (h : point w k s = point w k' s') :
    k = k' ∧ s = s' := by
  have h2 := congrFun (congrArg WithLp.ofLp h) 2
  simp only [point, Matrix.cons_val] at h2
  obtain rfl : s = s' := by linarith
  have h0 := congrFun (congrArg WithLp.ofLp h) 0
  have h1 := congrFun (congrArg WithLp.ofLp h) 1
  simp only [point, Matrix.cons_val] at h0 h1
  exact ⟨strand_injective w _ (Complex.ext h0 h1), rfl⟩

/-- A connected part of a geometric braid lies in one strand. -/
private theorem subset_strand {A : Set (EuclideanSpace ℝ (Fin 3))} (hA : IsPreconnected A)
    (hw : A ⊆ geometricBraid w) {k : Fin n} {p q : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ A)
    (hq : q ∈ A) (hpk : p ∈ point w k '' Set.Icc 0 1) : q ∈ point w k '' Set.Icc 0 1 := by
  have hcl : ∀ j, IsClosed (point w j '' Set.Icc 0 1) := fun j =>
    (isCompact_Icc.image (continuous_point w j)).isClosed
  by_contra hqk
  have hcov : ∀ x ∈ A, ∃ j, x ∈ point w j '' Set.Icc 0 1 := fun x hx => by
    obtain ⟨j, s, h0, h1, rfl⟩ := hw hx
    exact ⟨j, s, ⟨h0, h1⟩, rfl⟩
  obtain ⟨x, -, hx, hx'⟩ := isPreconnected_closed_iff.1 hA _ (⋃ j : {j // j ≠ k},
      point w j '' Set.Icc 0 1) (hcl k) (isClosed_iUnion_of_finite fun j => hcl j)
    (fun x hx => by
      obtain ⟨j, hj⟩ := hcov x hx
      by_cases h : j = k
      · exact Or.inl (h ▸ hj)
      · exact Or.inr (Set.mem_iUnion.2 ⟨⟨j, h⟩, hj⟩)) ⟨p, hp, hpk⟩
    (by
      obtain ⟨j, hj⟩ := hcov q hq
      exact ⟨q, hq, Set.mem_iUnion.2 ⟨⟨j, fun h => hqk (h ▸ hj)⟩, hj⟩⟩)
  obtain ⟨⟨j, hj⟩, s, -, hs⟩ := Set.mem_iUnion.1 hx'
  obtain ⟨t, -, ht⟩ := hx
  exact hj (point_inj (hs.trans ht.symm)).1

/-- A knot that meets the box in parallel strands only leaves the box at the ends of the strands. -/
private theorem frequently_notMem (hK : K.carrier ∩ braidBox n = geometricBraid
    ([] : List (Fin (n - 1) × Bool))) {t : ℝ} (ht : K 0 t 2 = 0 ∨ K 0 t 2 = 1) :
    ∃ᶠ u in nhds t, K 0 u ∉ braidBox n := by
  intro h
  simp only [not_not] at h
  have hs : ∀ᶠ u in nhds t, ∃ j : Fin n, ∃ z ∈ Set.Icc (0 : ℝ) 1, K 0 u = !₂[(j : ℝ), 0, z] := by
    filter_upwards [h] with u hu
    have hu' := hK.le ⟨Link.mem_carrier.2 ⟨0, u, rfl⟩, hu⟩
    rw [geometricBraid_nil] at hu'
    obtain ⟨j, s, h0, h1, hj⟩ := hu'
    exact ⟨j, 1 - s, ⟨by linarith, by linarith⟩, hj⟩
  have hd : Differentiable ℝ (K 0) := (K.contMDiff 0).contDiff.differentiable (by simp)
  have hc : ∀ i : Fin 3, HasDerivAt (fun u => K 0 u i) (deriv (K 0) t i) t := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t (hd t).hasDerivAt
  refine K.deriv_ne_zero 0 t (PiLp.ext fun i => ?_)
  have h0 : ∀ᶠ u in nhds t, K 0 u 0 = K 0 t 0 := by
    obtain ⟨j, z, -, hj⟩ := hs.self_of_nhds
    have h1 := (hc 0).continuousAt.eventually_mem (Metric.ball_mem_nhds _ one_pos)
    filter_upwards [hs, h1] with u hu' hu
    obtain ⟨j', z', -, hj'⟩ := hu'
    have e : K 0 t 0 = (j : ℝ) := by rw [hj]; rfl
    have e' : K 0 u 0 = (j' : ℝ) := by rw [hj']; rfl
    rw [Metric.mem_ball, Real.dist_eq, e, e', abs_lt] at hu
    have a : (j' : ℕ) < (j : ℕ) + 1 := by exact_mod_cast (by linarith [hu.2] : (j' : ℝ) < j + 1)
    have b : (j : ℕ) < (j' : ℕ) + 1 := by exact_mod_cast (by linarith [hu.1] : (j : ℝ) < j' + 1)
    rw [e, e', show (j' : ℕ) = j by omega]
  fin_cases i
  · exact (hc 0).unique ((hasDerivAt_const t (K 0 t 0)).congr_of_eventuallyEq h0)
  · refine (hc 1).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [hs] with u hu
    obtain ⟨j, z, -, hj⟩ := hu
    rw [hj]
    rfl
  · have hz : ∀ᶠ u in nhds t, K 0 u 2 ∈ Set.Icc (0 : ℝ) 1 := by
      filter_upwards [hs] with u hu
      obtain ⟨j, z, hz, hj⟩ := hu
      rw [hj]
      exact hz
    rcases ht with ht | ht
    · exact IsLocalMin.hasDerivAt_eq_zero (hz.mono fun u hu => ht.trans_le hu.1) (hc 2)
    · exact IsLocalMax.hasDerivAt_eq_zero (hz.mono fun u hu => hu.2.trans_eq ht.symm) (hc 2)

/-- **Only pure braids can be inserted**, as the strands on the two sides of the replacement have
the same ends. -/
theorem strandPerm_eq_one (h : IsInsertion w K K') : strandPerm w = 1 := by
  obtain ⟨k, k', -, -, hk, hk', hout⟩ := h
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let F : AddCircle (2 * Real.pi) → EuclideanSpace ℝ (Fin 3) := (k.periodic 0).lift
  let G : AddCircle (2 * Real.pi) → EuclideanSpace ℝ (Fin 3) := (k'.periodic 0).lift
  have hF : Continuous F := isQuotientMap_quotient_mk'.continuous_iff.2 (k.contMDiff 0).continuous
  have hG : Continuous G := isQuotientMap_quotient_mk'.continuous_iff.2 (k'.contMDiff 0).continuous
  have hGi : Function.Injective G := fun a b e => by
    induction a using QuotientAddGroup.induction_on with | _ a =>
    induction b using QuotientAddGroup.induction_on with | _ b =>
    obtain ⟨-, m, hm⟩ := k'.injective e
    refine QuotientAddGroup.eq.2 ⟨-m, ?_⟩
    simp only [zsmul_eq_mul, Int.cast_neg]
    linarith
  have hGe : Topology.IsInducing G := (hG.isClosedEmbedding hGi).isInducing
  -- the ends of the strands are at the same places on both knots
  have hend : ∀ t : ℝ, k' 0 t 2 = 0 ∨ k' 0 t 2 = 1 → k 0 t = k' 0 t := fun t ht => by
    by_contra hne
    have hev : ∀ᶠ u in nhds t, k 0 u ≠ k' 0 u :=
      (isOpen_ne_fun (k.contMDiff 0).continuous (k'.contMDiff 0).continuous).mem_nhds hne
    obtain ⟨u, hu, hu'⟩ := ((frequently_notMem hk' ht).and_eventually hev).exists
    exact hu' (hout u (Or.inr hu))
  refine Equiv.ext fun i => ?_
  -- the parameters of the vertical strand over `i`
  set V : Set (EuclideanSpace ℝ (Fin 3)) := point ([] : List (Fin (n - 1) × Bool)) i '' Set.Icc 0 1
    with hV
  have hVb : V ⊆ geometricBraid ([] : List (Fin (n - 1) × Bool)) := by
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨i, s, hs.1, hs.2, rfl⟩
  have hVr : V ⊆ Set.range G := fun p hp => by
    obtain ⟨j, t, ht⟩ := Link.mem_carrier.1 (hk'.ge (hVb hp)).1
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact ⟨(t : AddCircle (2 * Real.pi)), ht⟩
  have hpre : IsPreconnected (G ⁻¹' V) := by
    rw [← hGe.isPreconnected_image, Set.image_preimage_eq_of_subset hVr]
    exact isPreconnected_Icc.image _ (continuous_point _ _).continuousOn
  have hsub : F '' (G ⁻¹' V) ⊆ geometricBraid w := by
    rintro _ ⟨a, ha, rfl⟩
    induction a using QuotientAddGroup.induction_on with | _ t =>
    rw [← hk]
    refine ⟨Link.mem_carrier.2 ⟨0, t, rfl⟩, ?_⟩
    by_contra hnot
    have h1 : k' 0 t ∈ braidBox n := (hk'.ge (hVb ha)).2
    rw [← hout t (Or.inl hnot)] at h1
    exact hnot h1
  have hmem : ∀ s : ℝ, s = 0 ∨ s = 1 →
      point ([] : List (Fin (n - 1) × Bool)) i s ∈ F '' (G ⁻¹' V) := fun s hs => by
    have hsV : point ([] : List (Fin (n - 1) × Bool)) i s ∈ V :=
      ⟨s, by rcases hs with rfl | rfl <;> simp, rfl⟩
    obtain ⟨a, ha⟩ := hVr hsV
    refine ⟨a, by rw [Set.mem_preimage, ha]; exact hsV, ?_⟩
    induction a using QuotientAddGroup.induction_on with | _ t =>
    refine (hend t ?_).trans ha
    have h2 : k' 0 t 2 = 1 - s := congrFun (congrArg WithLp.ofLp ha) 2
    rcases hs with rfl | rfl
    · exact Or.inr (by rw [h2]; norm_num)
    · exact Or.inl (by rw [h2]; norm_num)
  have h0 : point ([] : List (Fin (n - 1) × Bool)) i 0 = point w i 0 := by
    simp [point]
  obtain ⟨s, hs, hs'⟩ := subset_strand (hpre.image F hF.continuousOn) hsub (k := i)
    (hmem 0 (Or.inl rfl)) (hmem 1 (Or.inr rfl)) (h0 ▸ ⟨0, by simp, rfl⟩)
  have h2 := congrFun (congrArg WithLp.ofLp hs') 2
  have h1 := congrFun (congrArg WithLp.ofLp hs') 0
  simp only [point, Matrix.cons_val] at h1 h2
  obtain rfl : s = 1 := by linarith
  rw [mul_one, strand_length, strand_nil] at h1
  refine Fin.ext ?_
  simpa using h1

/-- Non-example. A single crossing of two strands cannot be inserted into a knot. -/
theorem not_isInsertion_crossing :
    ¬ IsInsertion [((0 : Fin (2 - 1)), true)] K K' := fun h =>
  absurd (strandPerm_eq_one h) (by decide)

/-! ### Vassiliev invariants, and insertions in a manifold -/

/-- **Stanford's theorem.** The insertion of an element of the term `γ_{d + 1}` of the lower central
series of the pure braid group does not change the Vassiliev invariants of order at most `d`. -/
theorem eq_of_isInsertion {A : Type*} [AddCommGroup A] {d : ℕ}
    {v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → A}
    (hv : Link.IsVassilievOfOrderLE d v) (h : IsInsertion w K K')
    (hw : BraidGroup.mk n (FreeGroup.mk w) ∈ (PureBraidGroup n).lowerCentralSeries d) :
    v K = v K' := by
  obtain ⟨k, k', e, e', hk, hk', hout⟩ := h
  rw [← hv.1 _ _ e, ← hv.1 _ _ e']
  have h1 : BraidGroup.mk n (FreeGroup.mk ([] : List (Fin (n - 1) × Bool))) = 1 := map_one _
  refine BoxFamily.eq_of_mem_lowerCentralSeries hv hk hk' hout ?_ ?_
  · rw [h1]
    exact one_mem _
  · rwa [h1, inv_one, mul_one]

/-- Non-example. The trefoil does not arise from the unknot by the insertion of a triple
commutator. -/
theorem not_isInsertion_leftTrefoil_unknot
    (hw : BraidGroup.mk n (FreeGroup.mk w) ∈ (PureBraidGroup n).lowerCentralSeries 2) :
    ¬ IsInsertion w Knot.leftTrefoil Knot.unknot := fun h => by
  obtain ⟨v, hv, -, h0, h3, -⟩ := Link.Sanity.exists_isVassilievOfOrderLE_two_jones
  have e := eq_of_isInsertion hv h hw
  rw [h0, h3] at e
  norm_num at e

/-- A knot with a pure braid inserted is related to the knot by this braid in the sense of
`Clasper.Link.IsRelatedByBraid`, the relation of links in a manifold. -/
theorem isRelatedByBraid {P : Fin 0 × Bool → EuclideanSpace ℝ (Fin 3)} {b : PureBraidGroup n}
    (h : IsInsertion w K K') (hw : BraidGroup.mk n (FreeGroup.mk w) = b) :
    (Clasper.Link.ofLink K' : Clasper.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) P 1).IsRelatedByBraid
      (Manifold.Orientation.euclidean 3) (Clasper.Link.ofLink K) b := by
  obtain ⟨k, k', e, e', hk, hk', hout⟩ := h
  refine ⟨Clasper.Link.ofLink k', Clasper.Link.ofLink k,
    Clasper.Link.equivalent_of_isotopic_toLink e'.symm,
    Clasper.Link.equivalent_of_isotopic_toLink e.symm,
    Clasper.Link.isBraidInsertion_of_word w (fun x => x) hw contMDiff_id ?_
      Function.injective_id.injOn ?_ ?_ (fun j => j.elim0) fun j s hs => ?_⟩
  · simpa using Clasper.Link.preserves_euclidean_add_const 0
  · rw [Clasper.Link.carrier_eq_toLink_carrier, Set.image_id', Set.image_id']
    exact hk'
  · rw [Clasper.Link.carrier_eq_toLink_carrier, Set.image_id', Set.image_id']
    exact hk
  · obtain rfl : j = 0 := Subsingleton.elim _ _
    rw [Set.image_id'] at hs
    exact (hout s hs.symm).symm

end Published2.Braid.InsertionSanity
