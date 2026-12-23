/-
A compact surface with its collared boundary circles collapsed to points.
-/
import Canon.Lemmas.Topology.ClosedQuotient
import Canon.Lemmas.Surface.ClosedTypes.Gluing
import Mathlib.Analysis.Complex.Circle
import Mathlib.Geometry.Manifold.ChartedSpace

/-!
# Coning off boundary circles

A compact space with collars of finitely many disjoint circles, planar off the circles, becomes a
closed surface when each circle is collapsed to a point: the collars become discs round the new
points.

## Main results

* `Surface.exists_coned`
-/

noncomputable section

open Set Function Metric Topology
open scoped unitInterval

namespace Surface

/-- The disc as the cone over the circle. -/
theorem exists_real_mul_circle_eq (z : closedBall (0 : ℂ) 1) :
    ∃ (u : Circle) (t : I), ((t : ℝ) : ℂ) * u = z := by
  have hz := mem_closedBall_zero_iff.1 z.2
  by_cases h : (z : ℂ) = 0
  · exact ⟨1, 0, by simp [h]⟩
  · refine ⟨⟨(z : ℂ) / ‖(z : ℂ)‖, ?_⟩, ⟨‖(z : ℂ)‖, norm_nonneg _, hz⟩, ?_⟩
    · simp [Submonoid.unitSphere, h]
    · show ((‖(z : ℂ)‖ : ℝ) : ℂ) * ((z : ℂ) / ‖(z : ℂ)‖) = z
      rw [mul_div_cancel₀ _ (by simp [h])]

/-- Collapsing the collared circles of a compact surface gives a closed surface. -/
theorem exists_coned {B : Type} [TopologicalSpace B] [T2Space B] [CompactSpace B] {r : ℕ}
    {κ : (Fin r × Circle) × I → B} (hκ : IsClosedEmbedding κ)
    (hκo : IsOpen (κ '' {a | (a.2 : ℝ) < 1}))
    (hplane : ∀ b, b ∉ range (fun a => κ (a, 0)) →
      ∃ (O : Set B) (χ : O → ℂ), b ∈ O ∧ IsOpen O ∧ IsOpenEmbedding χ) :
    ∃ (X : Type) (_ : TopologicalSpace X), T2Space X ∧ CompactSpace X ∧
      Nonempty (ChartedSpace ℂ X) ∧
      ∃ (π : B → X) (φ : Fin r → closedBall (0 : ℂ) 1 → X),
        Continuous π ∧ Surjective π ∧
        (∀ a b, π a = π b ↔ a = b ∨ ∃ i u u', a = κ ((i, u), 0) ∧ b = κ ((i, u'), 0)) ∧
        (∀ i, IsClosedEmbedding (φ i)) ∧ (∀ i, IsOpen (φ i '' {z | ‖(z : ℂ)‖ < 1})) ∧
        ∀ (i : Fin r) (u : Circle) (t : I) (z : closedBall (0 : ℂ) 1), ((t : ℝ) : ℂ) * u = z →
          π (κ ((i, u), t)) = φ i z := by
  classical
  let rel : B → B → Prop := fun a b => a = b ∨ ∃ i u u', a = κ ((i, u), 0) ∧ b = κ ((i, u'), 0)
  have hrel : Equivalence rel := by
    refine ⟨fun a => Or.inl rfl, fun h => ?_, fun h h' => ?_⟩
    · rcases h with rfl | ⟨i, u, u', h1, h2⟩
      exacts [Or.inl rfl, Or.inr ⟨i, u', u, h2, h1⟩]
    · rcases h with rfl | ⟨i, u, u', h1, h2⟩
      · exact h'
      rcases h' with rfl | ⟨j, v, v', h3, h4⟩
      · exact Or.inr ⟨i, u, u', h1, h2⟩
      · have := congrArg (fun a => a.1.1) (hκ.injective (h2.symm.trans h3))
        obtain rfl : i = j := this
        exact Or.inr ⟨i, u, v', h1, h4⟩
  let st : Setoid B := ⟨rel, hrel⟩
  have hclosed : IsClosed {a : B × B | st a.1 a.2} := by
    have h2 : IsClosed (range fun a : Fin r × Circle × Circle =>
        (κ ((a.1, a.2.1), 0), κ ((a.1, a.2.2), 0))) :=
      (isCompact_range ((hκ.continuous.comp (by fun_prop)).prodMk
        (hκ.continuous.comp (by fun_prop)))).isClosed
    convert (isClosed_diagonal (X := B)).union h2 using 1
    ext ⟨a, b⟩
    constructor
    · rintro (h | ⟨i, u, u', h1, h2⟩)
      · exact Or.inl h
      · exact Or.inr ⟨(i, u, u'), Prod.ext h1.symm h2.symm⟩
    · rintro (h | ⟨⟨i, u, u'⟩, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨i, u, u', (Prod.ext_iff.1 h).1.symm, (Prod.ext_iff.1 h).2.symm⟩
  have hT2 : T2Space (Quotient st) := t2Space_quotient_of_isClosed_setOf st hclosed
  let π : B → Quotient st := Quotient.mk st
  have hπ : Continuous π := continuous_quotient_mk'
  have hπe : ∀ a b, π a = π b ↔ rel a b := fun a b => Quotient.eq
  have : CompactSpace (Quotient st) := Quotient.compactSpace
  -- the discs round the new points
  have hpolar : IsQuotientMap fun a : Circle × I =>
      (⟨((a.2 : ℝ) : ℂ) * a.1, by
        simp [Circle.norm_coe, abs_of_nonneg a.2.2.1, a.2.2.2]⟩ : closedBall (0 : ℂ) 1) := by
    refine IsClosedMap.isQuotientMap (Continuous.isClosedMap ?_) ?_ fun z => ?_
    · fun_prop
    · fun_prop
    · obtain ⟨u, t, h⟩ := exists_real_mul_circle_eq z
      exact ⟨(u, t), Subtype.ext h⟩
  have hpol : ∀ (u u' : Circle) (t t' : I), ((t : ℝ) : ℂ) * u = ((t' : ℝ) : ℂ) * u' ↔
      t = t' ∧ ((t : ℝ) = 0 ∨ u = u') := by
    intro u u' t t'
    constructor
    · intro h
      have h1 := congrArg norm h
      simp only [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_eq_abs,
        abs_of_nonneg t.2.1, abs_of_nonneg t'.2.1] at h1
      obtain rfl : t = t' := Subtype.ext h1
      refine ⟨rfl, (eq_or_ne (t : ℝ) 0).imp_right fun h0 => Circle.ext ?_⟩
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 h0) h
    · rintro ⟨rfl, h | rfl⟩ <;> simp_all
  have hdisc : ∀ i : Fin r, ∃ φ : closedBall (0 : ℂ) 1 → Quotient st, IsClosedEmbedding φ ∧
      ∀ (a : Circle × I) (z : closedBall (0 : ℂ) 1), ((a.2 : ℝ) : ℂ) * a.1 = z →
        φ z = π (κ ((i, a.1), a.2)) := by
    intro i
    have hF : Continuous fun a : Circle × I => π (κ ((i, a.1), a.2)) :=
      hπ.comp (hκ.continuous.comp (by fun_prop))
    obtain ⟨φ, hφ, hφπ⟩ := Manifold3.exists_isClosedEmbedding_of_isQuotientMap hpolar hF
      hF.isClosedMap fun a b => by
        rw [Subtype.mk.injEq, hpol, hπe]
        constructor
        · rintro ⟨h, h0 | h0⟩
          · refine Or.inr ⟨i, a.1, b.1, ?_, ?_⟩
            · rw [show a.2 = 0 from Subtype.ext h0]
            · rw [← h, show a.2 = 0 from Subtype.ext h0]
          · exact Or.inl (by rw [h, h0])
        · rintro (h | ⟨j, u, u', h1, h2⟩)
          · have := hκ.injective h
            exact ⟨(congrArg Prod.snd this :), Or.inr (congrArg (fun c => c.1.2) this :)⟩
          · have e1 := congrArg Prod.snd (hκ.injective h1)
            have e2 := congrArg Prod.snd (hκ.injective h2)
            simp only at e1 e2
            exact ⟨e1.trans e2.symm, Or.inl (congrArg Subtype.val e1)⟩
    exact ⟨φ, hφ, fun a z h => (congrArg φ (Subtype.ext h.symm)).trans (hφπ a)⟩
  choose φ hφ hφπ using hdisc
  have hopen : ∀ i, IsOpen (φ i '' {z | ‖(z : ℂ)‖ < 1}) := fun i => by
    have hpre : π ⁻¹' (φ i '' {z | ‖(z : ℂ)‖ < 1}) =
        κ '' {a | a.1.1 = i ∧ (a.2 : ℝ) < 1} := by
      ext b
      constructor
      · rintro ⟨z, hz, hb⟩
        obtain ⟨u, t, h⟩ := exists_real_mul_circle_eq z
        rw [hφπ i (u, t) z h, hπe] at hb
        have ht : (t : ℝ) < 1 := by
          rw [mem_ofPred_eq, ← h] at hz
          simpa [Circle.norm_coe, abs_of_nonneg t.2.1] using hz
        rcases hb with rfl | ⟨j, v, v', h1, h2⟩
        · exact ⟨_, ⟨rfl, ht⟩, rfl⟩
        · obtain rfl : i = j := congrArg (fun c => c.1.1) (hκ.injective h1)
          exact ⟨_, ⟨rfl, by norm_num⟩, h2.symm⟩
      · rintro ⟨⟨⟨j, u⟩, t⟩, ⟨rfl, ht⟩, rfl⟩
        refine ⟨⟨((t : ℝ) : ℂ) * u, by simp [Circle.norm_coe, abs_of_nonneg t.2.1, t.2.2]⟩, ?_,
          hφπ j (u, t) _ rfl⟩
        simpa [Circle.norm_coe, abs_of_nonneg t.2.1] using ht
    refine isOpen_coinduced.2 ?_
    show IsOpen (π ⁻¹' _)
    rw [hpre]
    have hi : IsOpen (κ ⁻¹' (κ '' {a | a.1.1 = i ∧ (a.2 : ℝ) < 1})) := by
      rw [hκ.injective.preimage_image]
      exact ((isOpen_discrete {i}).preimage (continuous_fst.comp continuous_fst)).inter
        (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)
    obtain ⟨W, hW, hWeq⟩ := hκ.isEmbedding.isInducing.isOpen_iff.1 hi
    rw [hκ.injective.preimage_image] at hWeq
    convert hW.inter hκo using 1
    ext b
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨(Set.ext_iff.1 hWeq a).2 ha, a, ha.2, rfl⟩
    · rintro ⟨hb, a, -, rfl⟩
      exact ⟨a, (Set.ext_iff.1 hWeq a).1 hb, rfl⟩
  -- the charts
  set E : Set B := range fun a => κ (a, 0)
  have hE : IsClosed E :=
    (isCompact_range (hκ.continuous.comp (continuous_id.prodMk continuous_const))).isClosed
  have hchart : ∀ x : Quotient st,
      ∃ Φ : OpenPartialHomeomorph (Quotient st) ℂ, x ∈ Φ.source := by
    intro x
    induction x using Quotient.inductionOn with
    | h b =>
      by_cases hb : b ∈ E
      · obtain ⟨⟨i, u⟩, rfl⟩ := hb
        have hj : IsOpenEmbedding fun z : ball (0 : ℂ) 1 =>
            φ i ⟨z, ball_subset_closedBall z.2⟩ := by
          refine ⟨(hφ i).isEmbedding.comp (IsEmbedding.inclusion ball_subset_closedBall), ?_⟩
          convert hopen i using 1
          ext y
          exact ⟨fun ⟨z, hz⟩ => ⟨_, mem_ball_zero_iff.1 z.2, hz⟩,
            fun ⟨z, hz, hy⟩ => ⟨⟨z, mem_ball_zero_iff.2 hz⟩, hy⟩⟩
        have : Nonempty (ball (0 : ℂ) 1) := ⟨⟨0, mem_ball_self one_pos⟩⟩
        refine ⟨(hj.toOpenPartialHomeomorph _).symm.trans
          (isOpen_ball.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _), ?_⟩
        rw [OpenPartialHomeomorph.trans_source]
        refine ⟨?_, by simp⟩
        simp only [OpenPartialHomeomorph.symm_source,
          IsOpenEmbedding.toOpenPartialHomeomorph_target]
        exact ⟨⟨0, mem_ball_self one_pos⟩,
          hφπ i (u, 0) ⟨0, mem_closedBall_self zero_le_one⟩ (by simp)⟩
      · obtain ⟨O, χ, hbO, hO, hχ⟩ := hplane b hb
        have hinj : InjOn π (O ∩ Eᶜ) := fun a ha c _ h => by
          rcases (hπe a c).1 h with rfl | ⟨i, v, v', h1, -⟩
          · rfl
          · exact absurd ⟨(i, v), h1.symm⟩ ha.2
        have : Nonempty ↥(O ∩ Eᶜ) := ⟨⟨b, hbO, hb⟩⟩
        have hι : IsOpenEmbedding fun a : ↥(O ∩ Eᶜ) => π a := by
          refine .of_continuous_injective_isOpenMap (hπ.comp continuous_subtype_val)
            (fun a c h => Subtype.ext (hinj a.2 c.2 h)) fun V hV => isOpen_coinduced.2 ?_
          have hVo := (hO.inter hE.isOpen_compl).isOpenMap_subtype_val V hV
          show IsOpen (π ⁻¹' ((fun a : ↥(O ∩ Eᶜ) => π a) '' V))
          convert hVo using 1
          ext a
          constructor
          · rintro ⟨c, hc, h⟩
            rcases (hπe c.1 a).1 h with rfl | ⟨i, v, v', h1, -⟩
            · exact ⟨c, hc, rfl⟩
            · exact absurd ⟨(i, v), h1.symm⟩ c.2.2
          · rintro ⟨c, hc, rfl⟩
            exact ⟨c, hc, rfl⟩
        have hχ' : IsOpenEmbedding fun a : ↥(O ∩ Eᶜ) => χ ⟨a, a.2.1⟩ :=
          hχ.comp ⟨IsEmbedding.inclusion (inter_subset_left : O ∩ Eᶜ ⊆ O), by
            rw [show range (fun a : ↥(O ∩ Eᶜ) => (⟨a, a.2.1⟩ : O)) = _ from
              range_inclusion (inter_subset_left : O ∩ Eᶜ ⊆ O)]
            exact (hO.inter hE.isOpen_compl).preimage continuous_subtype_val⟩
        refine ⟨(hι.toOpenPartialHomeomorph _).symm.trans (hχ'.toOpenPartialHomeomorph _), ?_⟩
        rw [OpenPartialHomeomorph.trans_source]
        refine ⟨?_, by simp⟩
        simp only [OpenPartialHomeomorph.symm_source,
          IsOpenEmbedding.toOpenPartialHomeomorph_target]
        exact ⟨⟨b, hbO, hb⟩, rfl⟩
  choose Φ hΦ using hchart
  refine ⟨Quotient st, inferInstance, hT2, inferInstance,
    ⟨{ atlas := range Φ
       chartAt := Φ
       mem_chart_source := hΦ
       chart_mem_atlas := fun x => mem_range_self x }⟩,
    π, φ, hπ, Quotient.mk_surjective, hπe, hφ, hopen,
    fun i u t z h => (hφπ i (u, t) z h).symm⟩

end Surface

end
