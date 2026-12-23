/-
Tests of the regular subdivisions of point configurations.
-/
import Canon.Lemmas.Geometry.RegularSubdivision
import Canon.Published3.PointConfiguration.RegularSubdivision

/-!
# Tests of the regular subdivisions of point configurations

* The cells are the faces of the lifted configuration in the directions of the linear functionals
  that are negative on the last coordinate.
* For a finite set of points the facets are those of the library, they cover the convex hull, and
  the heights produce a triangulation as soon as all facets are simplices; so the regular
  triangulations are those of the library.
* Three points on a line: if the middle one is high it is in no cell, if it is low there are two
  segments, and if the heights lie on a line the subdivision is no triangulation.
-/

namespace Published3.PointConfigurationSanity

open PointConfiguration

section General

variable {J E : Type*} [AddCommGroup E] [Module ℝ E] {p : J → E} {ω : J → ℝ}

/-- The cells are the faces of the lifted configuration that are visible from below: the points of a
face are those at which a linear functional, negative on the last coordinate, is greatest. -/
theorem mem_regularSubdivision_iff (C : Set J) : C ∈ regularSubdivision p ω ↔ C.Nonempty ∧
    ∃ ψ : E × ℝ →ₗ[ℝ] ℝ, ψ (0, 1) < 0 ∧ C = {j | ∀ i, ψ (p i, ω i) ≤ ψ (p j, ω j)} := by
  refine and_congr_right fun hC => ⟨?_, ?_⟩
  · rintro ⟨f, hf, rfl⟩
    refine ⟨f.linear.coprod (-LinearMap.id), by simp, Set.ext fun j => ?_⟩
    have h0 (i : J) : (f.linear.coprod (-LinearMap.id)) (p i, ω i) = f (p i) - ω i - f 0 := by
      have := congrFun f.decomp (p i)
      simp only [Pi.add_apply] at this
      simp [this]
      ring
    obtain ⟨c, hc⟩ := hC
    simp only [contactSet, Set.mem_ofPred_eq, h0] at hc ⊢
    refine ⟨fun h i => by linarith [hf i], fun h => ?_⟩
    linarith [hf j, h c]
  · rintro ⟨ψ, hψ, rfl⟩
    obtain ⟨c, hc⟩ := hC
    have h0 (x : E) (t : ℝ) : ψ (x, t) = ψ (x, 0) + t * ψ (0, 1) := by
      rw [← smul_eq_mul, ← map_smul, ← map_add]
      simp
    obtain ⟨f, hf⟩ : ∃ f : E →ᵃ[ℝ] ℝ, ∀ i, f (p i) =
        ω i - (ψ (p c, ω c) - ψ (p i, ω i)) / -ψ (0, 1) := by
      refine ⟨(-ψ (0, 1))⁻¹ • ((ψ ∘ₗ LinearMap.inl ℝ E ℝ).toAffineMap -
        AffineMap.const ℝ E (ψ (p c, ω c))), fun i => ?_⟩
      have := hψ.ne
      rw [h0 (p i) (ω i)]
      simp
      field_simp
      ring
    refine ⟨f, fun i => ?_, Set.ext fun j => ?_⟩
    · rw [hf]
      have := div_nonneg (sub_nonneg.2 (hc i)) (neg_nonneg.2 hψ.le)
      linarith
    · rw [contactSet, Set.mem_ofPred_eq, Set.mem_ofPred_eq, hf, sub_eq_self,
        div_eq_zero_iff, or_iff_left (neg_ne_zero.2 hψ.ne), sub_eq_zero]
      exact ⟨fun h => le_antisymm (h c) (hc j), fun h i => h ▸ hc i⟩

end General

section Sets

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {A : Set E}

/-- The contact set in a set of points. -/
private theorem image_contactSet (h : E → ℝ) (f : E →ᵃ[ℝ] ℝ) :
    ((↑) '' contactSet ((↑) : A → E) (fun a => h a) f : Set E) = {x ∈ A | f x = h x} := by
  ext x
  simp [contactSet, and_comm]

/-- For a set of points the facets are the lower facets of the library. -/
theorem isFacet_val_iff (hA : A.Nonempty) (h : E → ℝ) (C : Set A) :
    IsFacet ((↑) : A → E) (fun a => h a) C ↔ Geometry.IsLowerFacet A h ((↑) '' C) := by
  constructor
  · rintro ⟨⟨-, f, hf, rfl⟩, hs⟩
    rw [Subtype.range_coe] at hs
    exact ⟨f, fun x hx => hf ⟨x, hx⟩, image_contactSet h f, hs⟩
  · rintro ⟨f, hf, hC, hs⟩
    refine ⟨⟨?_, f, fun a => hf a a.2, ?_⟩, by rwa [Subtype.range_coe]⟩
    · by_contra hne
      rw [Set.not_nonempty_iff_eq_empty.1 hne, Set.image_empty, AffineSubspace.span_empty] at hs
      exact hA.ne_empty ((affineSpan_eq_bot ℝ).1 hs.symm)
    · exact Subtype.val_injective.image_injective (hC.trans (image_contactSet h f).symm)

/-- The facets of a finite configuration cover its convex hull. -/
theorem exists_isFacet_mem_convexHull (hA : A.Finite) (h : E → ℝ) {x : E}
    (hx : x ∈ convexHull ℝ A) :
    ∃ C : Set A, IsFacet ((↑) : A → E) (fun a => h a) C ∧ x ∈ convexHull ℝ ((↑) '' C : Set E) := by
  obtain ⟨F, hF, hxF⟩ := Geometry.exists_isLowerFacet_mem_convexHull hA h hx
  have hFA : (↑) '' ((↑) ⁻¹' F : Set A) = F := by
    obtain ⟨f, -, rfl, -⟩ := hF
    rw [Subtype.image_preimage_coe]
    exact Set.inter_eq_right.2 fun x hx => hx.1
  exact ⟨(↑) ⁻¹' F, (isFacet_val_iff (convexHull_nonempty_iff.1 ⟨x, hx⟩) h _).2 (hFA.symm ▸ hF),
    hFA.symm ▸ hxF⟩

/-- Every cell of a finite configuration lies in a facet. -/
theorem exists_isFacet_ge (hA : A.Finite) (h : E → ℝ) {C : Set A}
    (hC : C ∈ regularSubdivision ((↑) : A → E) fun a => h a) :
    ∃ D : Set A, IsFacet ((↑) : A → E) (fun a => h a) D ∧ C ⊆ D := by
  classical
  obtain ⟨hne, f, hf, rfl⟩ := hC
  set S : Set E := {x ∈ A | f x = h x} with hS
  have hSA : S ⊆ A := fun x hx => hx.1
  have hSne : S.Nonempty := by
    rw [hS, ← image_contactSet]
    exact hne.image _
  set s : Finset E := (hA.subset hSA).toFinset with hs
  have hsne : s.Nonempty := by simpa [hs] using hSne
  have hx : s.centroid ℝ id ∈ convexHull ℝ A :=
    convexHull_mono (by simpa [hs] using hSA) (s.centroid_mem_convexHull hsne)
  obtain ⟨g, hg, hgs, hfg⟩ := Geometry.exists_isLowerFacet_ge hA hx f fun x hx => hf ⟨x, hx⟩
  have hval (k : E →ᵃ[ℝ] ℝ) : k (s.centroid ℝ id) = ∑ x ∈ s, s.centroidWeights ℝ x * k x := by
    rw [Finset.centroid_def, Finset.map_affineCombination _ _ _
      (s.sum_centroidWeights_eq_one_of_nonempty ℝ hsne),
      Finset.affineCombination_eq_linear_combination _ _ _
      (s.sum_centroidWeights_eq_one_of_nonempty ℝ hsne)]
    rfl
  have hpos : (0 : ℝ) < (s.card : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 hsne.card_pos)
  have hle (x : E) (hx : x ∈ s) : s.centroidWeights ℝ x * g x ≤ s.centroidWeights ℝ x * f x := by
    have hxS : x ∈ S := by simpa [hs] using hx
    exact mul_le_mul_of_nonneg_left (hxS.2 ▸ hg x hxS.1) hpos.le
  have heq : ∀ x ∈ s, s.centroidWeights ℝ x * g x = s.centroidWeights ℝ x * f x := by
    refine (Finset.sum_eq_sum_iff_of_le hle).1 (le_antisymm (Finset.sum_le_sum hle) ?_)
    rwa [← hval, ← hval]
  refine ⟨contactSet _ _ g, (isFacet_val_iff (hSne.mono hSA) h _).2
    ⟨g, hg, image_contactSet h g, by rwa [image_contactSet]⟩, fun a ha => ?_⟩
  have ha' : (a : E) ∈ S := ⟨a.2, ha⟩
  have := mul_left_cancel₀ hpos.ne' (heq a (by simpa [hs] using ha'))
  exact this.trans ha

/-- The heights of a finite configuration produce a triangulation as soon as all facets are
simplices. -/
theorem isSimplicial_iff_forall_isFacet (hA : A.Finite) (h : E → ℝ) :
    IsSimplicial ((↑) : A → E) (fun a => h a) ↔ ∀ C : Set A,
      IsFacet ((↑) : A → E) (fun a => h a) C → AffineIndependent ℝ fun a : C => (a : E) := by
  refine ⟨fun H C hC => H C hC.1, fun H C hC => ?_⟩
  obtain ⟨D, hD, hCD⟩ := exists_isFacet_ge hA h hC
  exact (H D hD).comp_embedding (Set.embeddingOfSubset C D hCD)

/-- The regular triangulations of the library are the sets of the facets for heights that produce a
triangulation. -/
theorem isRegularTriangulation_iff (hA : A.Nonempty) (R : Set (Set E)) :
    Geometry.IsRegularTriangulation A R ↔ A.Finite ∧ ∃ h : E → ℝ,
      IsSimplicial ((↑) : A → E) (fun a => h a) ∧
        R = {F | ∃ C : Set A, IsFacet ((↑) : A → E) (fun a => h a) C ∧ (↑) '' C = F} := by
  refine and_congr_right fun hfin => exists_congr fun h => ?_
  have hF (F : Set E) : Geometry.IsLowerFacet A h F ↔
      ∃ C : Set A, IsFacet ((↑) : A → E) (fun a => h a) C ∧ (↑) '' C = F := by
    refine ⟨fun hF => ?_, ?_⟩
    · have hFA : (↑) '' ((↑) ⁻¹' F : Set A) = F := by
        obtain ⟨f, -, rfl, -⟩ := hF
        rw [Subtype.image_preimage_coe]
        exact Set.inter_eq_right.2 fun x hx => hx.1
      exact ⟨_, (isFacet_val_iff hA h _).2 (hFA.symm ▸ hF), hFA⟩
    · rintro ⟨C, hC, rfl⟩
      exact (isFacet_val_iff hA h C).1 hC
  have hC (C : Set A) : AffineIndependent ℝ (fun a : C => (a : E)) ↔
      AffineIndependent ℝ ((↑) : ((↑) '' C : Set E) → E) :=
    affineIndependent_equiv (p := ((↑) : ((↑) '' C : Set E) → E))
      (Equiv.Set.image _ C Subtype.val_injective)
  refine and_congr ?_ (by simp only [hF])
  rw [isSimplicial_iff_forall_isFacet hfin]
  refine ⟨fun H C hC' => (hC C).2 (H _ ((hF _).2 ⟨C, hC', rfl⟩)), fun H F hF' => ?_⟩
  obtain ⟨C, hC', rfl⟩ := (hF F).1 hF'
  exact (hC C).1 (H C hC')

end Sets

section Segment

/-- If the middle one of three points on a line is high, it lies in no cell. -/
theorem notMem_of_mem_regularSubdivision {C : Set (Fin 3)}
    (hC : C ∈ regularSubdivision (![0, 1, 2] : Fin 3 → ℝ) ![0, 1, 0]) : 1 ∉ C := by
  obtain ⟨-, f, hf, rfl⟩ := hC
  intro h
  have h0 : f 0 ≤ 0 := hf 0
  have h1 : f 1 = 1 := h
  have h2 : f 2 ≤ 0 := hf 2
  have hm := f.map_midpoint 0 2
  rw [midpoint_eq_smul_add, midpoint_eq_smul_add, smul_eq_mul, smul_eq_mul] at hm
  norm_num [h1] at hm
  linarith

/-- If the middle one of three points on a line is low, the two halves of the segment are cells. -/
theorem mem_regularSubdivision_low :
    {0, 1} ∈ regularSubdivision (![0, 1, 2] : Fin 3 → ℝ) ![0, -1, 0] ∧
      {1, 2} ∈ regularSubdivision (![0, 1, 2] : Fin 3 → ℝ) ![0, -1, 0] := by
  refine ⟨⟨by simp, -(AffineMap.id ℝ ℝ), ?_, ?_⟩,
    ⟨by simp, AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ 2, ?_, ?_⟩⟩
  · intro j
    fin_cases j <;> simp
  · ext j
    fin_cases j <;> simp [contactSet]
  · intro j
    fin_cases j <;> norm_num
  · ext j
    fin_cases j <;> norm_num [contactSet] <;> decide

/-- The end point of an interval is a cell for the heights zero, but no facet. -/
theorem not_isFacet_singleton : ¬IsFacet (![0, 1, 2] : Fin 3 → ℝ) 0 {0} := by
  rintro ⟨-, h⟩
  have h1 : (1 : ℝ) ∈ affineSpan ℝ (Set.range (![0, 1, 2] : Fin 3 → ℝ)) :=
    subset_affineSpan ℝ _ ⟨1, rfl⟩
  rw [← h] at h1
  simp at h1

/-- If the heights of three points on a line lie on a line, they produce no triangulation. -/
theorem not_isSimplicial_zero : ¬IsSimplicial (![0, 1, 2] : Fin 3 → ℝ) 0 := by
  intro h
  have hu : Set.univ ∈ regularSubdivision (![0, 1, 2] : Fin 3 → ℝ) 0 :=
    ⟨Set.univ_nonempty, 0, fun _ => le_rfl, by simp [contactSet]⟩
  have h1 := (h _ hu).card_le_finrank_succ
  have h2 := Submodule.finrank_le (vectorSpan ℝ (Set.range fun j : (Set.univ : Set (Fin 3)) =>
    (![0, 1, 2] : Fin 3 → ℝ) j))
  rw [Module.finrank_self] at h2
  simp at h1
  omega

end Segment

end Published3.PointConfigurationSanity
