/-
Tests for circuits of point configurations and flips of their triangulations.
-/
import Canon.Published3.PointConfiguration.Flip
import Canon.Geometry.RegularTriangulation
import Canon.Lemmas.Links2.VectorConfiguration.Points
import Canon.Lemmas.Links3.Convex.AffineDependence

/-!
# Circuits and flips: tests

* `IsCircuit.exists_dependence`, `isCircuit_iff`: the parts of a circuit are the labels with
  positive and with negative coefficient in an affine dependence, unique up to a factor.
* `isCircuit_iff_vectors`: the circuits of the points are those of the vectors `(1, p j)`.
* `IsCircuit.symm`, `IsCircuit.eq_of_subset`, `IsCircuit.not_affineIndependent`: the parts may be
  interchanged, a circuit contains no other one, and sets that contain it are dependent.
* `isRegularTriangulation_iff`: a configuration that consists of a circuit has two regular
  triangulations, and `isFlip_circuit` is the flip between them.
* `isFlip_join`, `IsFlip.unique`: flips inside a larger triangulation; the result is determined.
* `not_isFlip_self`: a flip changes the triangulation.
* `isTwoTwoFlip_square`, `isTwoThreeFlip_bipyramid`: the two triangulations of a square and of a
  double pyramid over a triangle.
* `isTwoTwoFlip_pyramid`, `isTwoTwoFlip_octahedron`: an external and an internal 2–2 flip in space.
* `not_isFlip_of_missing`, `not_isFlip_octahedron`: no flip when a simplex of the circuit is missing
  or when its simplices have different links.
-/

namespace Published3.PointConfiguration

namespace FlipSanity

open AffineDependence

variable {J E : Type*} [AddCommGroup E] [Module ℝ E] {p : J → E} {P N : Set J}

/-- **Vectors.**  The circuits of the points `p j` are those of the vectors `(1, p j)`. -/
theorem isCircuit_iff_vectors [DecidableEq J] {P N : Finset J} :
    IsCircuit p (P : Set J) N ↔
      Published2.VectorConfiguration.IsCircuit ℝ (fun j => ((1 : ℝ), p j)) P N :=
  Published2.VectorConfiguration.isCircuit_points_iff.symm

/-- The two parts of a circuit may be interchanged. -/
theorem IsCircuit.symm (h : IsCircuit p P N) : IsCircuit p N P :=
  ⟨h.disjoint.symm, by rw [Set.inter_comm]; exact h.nonempty_inter, by
    rw [Set.union_comm]
    exact h.affineIndependent⟩

/-- **The affine dependence of a circuit**: the coefficients are positive on one part, negative on
the other one and zero on all other labels. -/
theorem IsCircuit.exists_dependence [Fintype J] (h : IsCircuit p P N) :
    ∃ w : J → ℝ, (∀ j, 0 < w j ↔ j ∈ P) ∧ (∀ j, w j < 0 ↔ j ∈ N) ∧ ∑ j, w j = 0 ∧
      ∑ j, w j • p j = 0 := by
  classical
  obtain ⟨x, hxP, hxN⟩ := h.nonempty_inter
  obtain ⟨a, ha, ha', ha1, hax⟩ := exists_weights hxP
  obtain ⟨b, hb, hb', hb1, hbx⟩ := exists_weights hxN
  have hs : ∑ j, (a j - b j) = 0 := by rw [Finset.sum_sub_distrib, ha1, hb1, sub_self]
  have hv : ∑ j, (a j - b j) • p j = 0 := by
    simp only [sub_smul]
    rw [Finset.sum_sub_distrib, hax, hbx, sub_self]
  have hne (j : J) (hj : j ∈ P ∪ N) : a j - b j ≠ 0 := by
    intro h0
    have hout (i : J) (hi : i ∉ Set.range ((↑) : ↥((P ∪ N) \ {j}) → J)) : a i - b i = 0 := by
      by_cases hij : i = j
      · rw [hij, h0]
      · have hi' : i ∉ P ∪ N := fun h' => hi ⟨⟨i, h', hij⟩, rfl⟩
        rw [ha' i fun h' => hi' (Or.inl h'), hb' i fun h' => hi' (Or.inr h'), sub_zero]
    have hz := affineIndependent_iff.mp (h.affineIndependent j hj) Finset.univ
      (fun i => a i - b i)
      ((Fintype.sum_of_injective _ Subtype.val_injective _ (fun i => a i - b i) hout
        fun _ => rfl).trans hs)
      ((Fintype.sum_of_injective _ Subtype.val_injective _ (fun i => (a i - b i) • p i)
        (fun i hi => by rw [hout i hi, zero_smul]) fun _ => rfl).trans hv)
    have ha0 (i : J) : a i = 0 := by
      by_cases hi : i ∈ P
      · have h1 : a i - b i = 0 := by
          by_cases hij : i = j
          · rw [hij, h0]
          · exact hz ⟨i, Or.inl hi, hij⟩ (Finset.mem_univ _)
        rwa [hb' i fun hi' => h.disjoint.ne_of_mem hi hi' rfl, sub_zero] at h1
      · exact ha' i hi
    simp [ha0] at ha1
  refine ⟨fun j => a j - b j, fun j => ⟨fun hj => ?_, fun hj => ?_⟩,
    fun j => ⟨fun hj => ?_, fun hj => ?_⟩, hs, hv⟩ <;> beta_reduce at *
  · by_contra hjP
    rw [ha' j hjP] at hj
    exact absurd (hb j) (by linarith)
  · have h1 := hne j (Or.inl hj)
    rw [hb' j fun hj' => h.disjoint.ne_of_mem hj hj' rfl, sub_zero] at h1 ⊢
    exact (ha j).lt_of_ne' h1
  · by_contra hjN
    rw [hb' j hjN] at hj
    exact absurd (ha j) (by linarith)
  · have h1 := hne j (Or.inr hj)
    rw [ha' j fun hj' => h.disjoint.ne_of_mem hj' hj rfl, zero_sub] at h1 ⊢
    exact neg_neg_of_pos ((hb j).lt_of_ne' (neg_ne_zero.mp h1))

/-- **Circuits and affine dependences**: `P` and `N` are the parts of a circuit exactly when they
are the sets of labels with positive and with negative coefficient of an affine dependence that is,
up to a factor, the only one with coefficients at these labels alone. -/
theorem isCircuit_iff [Fintype J] :
    IsCircuit p P N ↔ ∃ w : J → ℝ, (∀ j, 0 < w j ↔ j ∈ P) ∧ (∀ j, w j < 0 ↔ j ∈ N) ∧ w ≠ 0 ∧
      ∑ j, w j = 0 ∧ ∑ j, w j • p j = 0 ∧ ∀ v : J → ℝ, (∀ j ∉ P ∪ N, v j = 0) → ∑ j, v j = 0 →
        ∑ j, v j • p j = 0 → ∃ c : ℝ, v = c • w := by
  classical
  constructor
  · intro h
    obtain ⟨w, hP, hN, hs, hv⟩ := IsCircuit.exists_dependence h
    obtain ⟨x, hx⟩ : P.Nonempty :=
      (convexHull_nonempty_iff.mp (h.nonempty_inter.mono Set.inter_subset_left)).of_image
    have hx0 := ((hP x).mpr hx).ne'
    refine ⟨w, hP, hN, fun h0 => hx0 (congrFun h0 x), hs, hv, fun v hv0 hvs hvv =>
      ⟨v x / w x, ?_⟩⟩
    have hw0 (j : J) (hj : j ∉ P ∪ N) : w j = 0 :=
      le_antisymm (not_lt.mp fun h' => hj (Or.inl ((hP j).mp h')))
        (not_lt.mp fun h' => hj (Or.inr ((hN j).mp h')))
    have hout (i : J) (hi : i ∉ Set.range ((↑) : ↥((P ∪ N) \ {x}) → J)) :
        v i - v x / w x * w i = 0 := by
      by_cases hix : i = x
      · rw [hix, div_mul_cancel₀ _ hx0, sub_self]
      · have hi' : i ∉ P ∪ N := fun h' => hi ⟨⟨i, h', hix⟩, rfl⟩
        rw [hv0 i hi', hw0 i hi', mul_zero, sub_zero]
    have hz := affineIndependent_iff.mp (h.affineIndependent x (Or.inl hx)) Finset.univ
      (fun i => v i - v x / w x * w i)
      ((Fintype.sum_of_injective _ Subtype.val_injective _ (fun i => v i - v x / w x * w i) hout
        fun _ => rfl).trans (by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hvs, hs]; simp))
      ((Fintype.sum_of_injective _ Subtype.val_injective _
        (fun i => (v i - v x / w x * w i) • p i)
        (fun i hi => by rw [hout i hi, zero_smul]) fun _ => rfl).trans (by
          simp only [sub_smul, mul_smul]
          rw [Finset.sum_sub_distrib, ← Finset.smul_sum, hvv, hv, smul_zero, sub_zero]))
    funext i
    by_cases hi : i ∈ Set.range ((↑) : ↥((P ∪ N) \ {x}) → J)
    · obtain ⟨y, rfl⟩ := hi
      exact sub_eq_zero.mp (hz y (Finset.mem_univ y))
    · exact sub_eq_zero.mp (hout i hi)
  · rintro ⟨w, hP, hN, hw, hs, hv, huniq⟩
    have hw0 (j : J) (hj : j ∉ P ∪ N) : w j = 0 :=
      le_antisymm (not_lt.mp fun h' => hj (Or.inl ((hP j).mp h')))
        (not_lt.mp fun h' => hj (Or.inr ((hN j).mp h')))
    have hdisj : Disjoint P N := Set.disjoint_left.mpr fun j hj hj' =>
      lt_asymm ((hP j).mpr hj) ((hN j).mpr hj')
    have hmax (j : J) : max (w j) 0 - max (-w j) 0 = w j := by
      rcases le_total 0 (w j) with h | h
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), sub_neg_eq_add, zero_add]
    have h1 : ∑ j, max (w j) 0 = ∑ j, max (-w j) 0 := by
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
      simpa only [hmax] using hs
    have h2 : ∑ j, max (w j) 0 • p j = ∑ j, max (-w j) 0 • p j := by
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
      simpa only [← sub_smul, hmax] using hv
    have h3 : 0 < ∑ j, max (w j) 0 := by
      refine (Finset.sum_nonneg fun j _ => le_max_right _ _).lt_of_ne' fun h0 => hw ?_
      have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => le_max_right (w j) 0).mp h0
      have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => le_max_right (-w j) 0).mp
        (h1.symm.trans h0)
      funext j
      rw [← hmax j, h4 j (Finset.mem_univ j), h5 j (Finset.mem_univ j), sub_zero, Pi.zero_apply]
    refine ⟨hdisj, ⟨(∑ j, max (w j) 0)⁻¹ • ∑ j, max (w j) 0 • p j, ?_, ?_⟩, fun x hx => ?_⟩
    · rw [Finset.smul_sum]
      simp only [← mul_smul]
      refine sum_smul_mem_convexHull (fun j => mul_nonneg (inv_nonneg.mpr h3.le) (le_max_right _ _))
        (fun j hj => ?_) ?_
      · rw [max_eq_right (not_lt.mp fun h' => hj ((hP j).mp h')), mul_zero]
      · rw [← Finset.mul_sum, inv_mul_cancel₀ h3.ne']
    · rw [h2, h1, Finset.smul_sum]
      simp only [← mul_smul]
      rw [h1] at h3
      refine sum_smul_mem_convexHull (fun j => mul_nonneg (inv_nonneg.mpr h3.le) (le_max_right _ _))
        (fun j hj => ?_) ?_
      · rw [max_eq_right (neg_nonpos.mpr (not_lt.mp fun h' => hj ((hN j).mp h'))), mul_zero]
      · rw [← Finset.mul_sum, inv_mul_cancel₀ h3.ne']
    · refine affineIndependent_diff huniq ?_
      rcases hx with hx | hx
      exacts [((hP x).mpr hx).ne', ((hN x).mpr hx).ne]

section Regular

variable [Fintype J]

/-- When every label belongs to a circuit and the heights `h` have a positive sum with the
coefficients of its dependence, the lower facets are the sets of all points but one of the positive
part. -/
theorem isLowerFacet_iff (hc : IsCircuit p P N) (hJ : P ∪ N = Set.univ) {w : J → ℝ}
    (hP : ∀ j, 0 < w j ↔ j ∈ P) (hs : ∑ j, w j = 0) (hv : ∑ j, w j • p j = 0) (h : E → ℝ)
    (hh : 0 < ∑ j, w j * h (p j)) (F : Set E) :
    Geometry.IsLowerFacet (Set.range p) h F ↔ ∃ x ∈ P, F = p '' ((P ∪ N) \ {x}) := by
  have hind (x : J) : AffineIndependent ℝ fun y : {y // y ≠ x} => p y := by
    have hmem (y : J) : y ∈ P ∪ N := by rw [hJ]; exact Set.mem_univ y
    exact (hc.affineIndependent x (hmem x)).comp_embedding
      (⟨fun y => ⟨y.1, hmem y.1, y.2⟩, fun a b hab => Subtype.ext (congrArg
        (fun z : ↥((P ∪ N) \ {x}) => z.1) hab)⟩ : {y // y ≠ x} ↪ ↥((P ∪ N) \ {x}))
  have hset (x : J) : (P ∪ N) \ {x} = {y | y ≠ x} := by
    rw [hJ]
    ext y
    simp
  have hsum (f : E →ᵃ[ℝ] ℝ) : ∑ j, w j * (h (p j) - f (p j)) = ∑ j, w j * h (p j) := by
    simp only [mul_sub]
    rw [Finset.sum_sub_distrib, sum_mul_eq_zero hs hv f, sub_zero]
  constructor
  · rintro ⟨f, hle, rfl, hspan⟩
    rw [← hsum f] at hh
    obtain ⟨x, -, hx⟩ := Finset.exists_lt_of_sum_lt (by simpa using hh :
      ∑ _j : J, (0 : ℝ) < ∑ j, w j * (h (p j) - f (p j)))
    have hg : 0 ≤ h (p x) - f (p x) := sub_nonneg.mpr (hle _ (Set.mem_range_self x))
    have hg' : 0 < h (p x) - f (p x) := hg.lt_of_ne' fun h0 => by
      rw [h0, mul_zero] at hx
      exact hx.false
    refine ⟨x, (hP x).mp (pos_of_mul_pos_left hx hg), ?_⟩
    rw [hset]
    ext y
    constructor
    · rintro ⟨⟨j, rfl⟩, hj⟩
      refine ⟨j, fun hjx => ?_, rfl⟩
      rw [hjx] at hj
      exact hg'.ne' (sub_eq_zero.mpr hj.symm)
    · rintro ⟨j, hj, rfl⟩
      refine ⟨Set.mem_range_self j, ?_⟩
      by_contra hne
      have h1 := (hind x).notMem_affineSpan_sdiff ⟨j, hj⟩ Set.univ
      refine h1 (affineSpan_mono ℝ ?_ (hspan.symm ▸ subset_affineSpan ℝ _ (Set.mem_range_self j)))
      rintro _ ⟨⟨i, rfl⟩, hi⟩
      refine ⟨⟨i, fun hix => ?_⟩, ⟨Set.mem_univ _, fun hij => ?_⟩, rfl⟩
      · rw [hix] at hi
        exact hg'.ne' (sub_eq_zero.mpr hi.symm)
      · obtain rfl : i = j := congrArg Subtype.val hij
        exact hne hi
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨f, hf⟩ := exists_affineMap_eq (hind x) fun y => h (p y)
    rw [← hsum f, Finset.sum_eq_single x (fun j _ hj => by rw [hf ⟨j, hj⟩, sub_self, mul_zero])
      fun hx => absurd (Finset.mem_univ x) hx] at hh
    have hg : 0 < h (p x) - f (p x) := pos_of_mul_pos_right hh ((hP x).mpr hx).le
    rw [hset]
    refine ⟨f, ?_, ?_, ?_⟩
    · rintro _ ⟨j, rfl⟩
      by_cases hj : j = x
      · rw [hj]
        exact (sub_pos.mp hg).le
      · exact (hf ⟨j, hj⟩).le
    · ext y
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact ⟨Set.mem_range_self j, hf ⟨j, hj⟩⟩
      · rintro ⟨⟨j, rfl⟩, hj⟩
        refine ⟨j, fun hjx => ?_, rfl⟩
        rw [hjx] at hj
        exact hg.ne' (sub_eq_zero.mpr hj.symm)
    · refine le_antisymm (affineSpan_mono ℝ (Set.image_subset_range p _)) (affineSpan_le.mpr ?_)
      rintro _ ⟨j, rfl⟩
      by_cases hj : j = x
      · rw [hj]
        exact mem_affineSpan_of_dependence hs hv ((hP x).mpr hx).ne' (hind x)
      · exact subset_affineSpan ℝ _ ⟨j, hj, rfl⟩

/-- **The regular triangulations of a circuit**: a configuration that consists of a circuit with the
parts `P` and `N` has exactly two, one with the simplices of all points but one of `P` and one with
the simplices of all points but one of `N`. -/
theorem isRegularTriangulation_iff (hc : IsCircuit p P N) (hJ : P ∪ N = Set.univ)
    (hinj : Function.Injective p) (R : Set (Set E)) :
    Geometry.IsRegularTriangulation (Set.range p) R ↔
      R = {F | ∃ x ∈ P, F = p '' ((P ∪ N) \ {x})} ∨
        R = {F | ∃ x ∈ N, F = p '' ((P ∪ N) \ {x})} := by
  classical
  obtain ⟨w, hP, hN, hs, hv⟩ := IsCircuit.exists_dependence hc
  have hs' : ∑ j, -w j = 0 := by rw [Finset.sum_neg_distrib, hs, neg_zero]
  have hv' : ∑ j, -w j • p j = 0 := by
    simp only [neg_smul]
    rw [Finset.sum_neg_distrib, hv, neg_zero]
  have key (h : E → ℝ) (hh : 0 < ∑ j, w j * h (p j)) :
      {F | Geometry.IsLowerFacet (Set.range p) h F} = {F | ∃ x ∈ P, F = p '' ((P ∪ N) \ {x})} :=
    Set.ext fun F => isLowerFacet_iff hc hJ hP hs hv h hh F
  have key' (h : E → ℝ) (hh : ∑ j, w j * h (p j) < 0) :
      {F | Geometry.IsLowerFacet (Set.range p) h F} = {F | ∃ x ∈ N, F = p '' ((P ∪ N) \ {x})} := by
    have h1 := isLowerFacet_iff (IsCircuit.symm hc) (by rw [Set.union_comm, hJ])
      (w := fun j => -w j) (fun j => neg_pos.trans (hN j)) hs' hv' h
      (by simpa [neg_mul, Finset.sum_neg_distrib] using hh)
    rw [Set.union_comm]
    exact Set.ext h1
  have hind (x : J) : AffineIndependent ℝ ((↑) : ↥(p '' ((P ∪ N) \ {x})) → E) := by
    have h1 := (hc.affineIndependent x (by rw [hJ]; exact Set.mem_univ x)).range
    rwa [← Set.image_eq_range] at h1
  have hmem (Q : Set J) (j : J) : p j ∈ p '' Q ↔ j ∈ Q := hinj.mem_set_image
  have hne : ∃ x, x ∈ P :=
    (convexHull_nonempty_iff.mp (hc.nonempty_inter.mono Set.inter_subset_left)).of_image
  have hne' : ∃ x, x ∈ N :=
    (convexHull_nonempty_iff.mp (hc.nonempty_inter.mono Set.inter_subset_right)).of_image
  constructor
  · rintro ⟨-, h, hF, rfl⟩
    rcases lt_trichotomy (∑ j, w j * h (p j)) 0 with h0 | h0 | h0
    · exact Or.inr (key' h h0)
    · obtain ⟨x, hx⟩ := hne
      have hx0 := (hP x).mpr hx
      obtain ⟨f, hf⟩ := exists_affineMap_eq (hc.affineIndependent x (Or.inl hx)) fun y => h (p y)
      have hf' (j : J) (hj : j ≠ x) : f (p j) = h (p j) :=
        hf ⟨j, by rw [hJ]; exact Set.mem_univ j, hj⟩
      have h1 : ∑ j, w j * (h (p j) - f (p j)) = 0 := by
        simp only [mul_sub]
        rw [Finset.sum_sub_distrib, sum_mul_eq_zero hs hv f, h0, sub_zero]
      rw [Finset.sum_eq_single x (fun j _ hj => by rw [hf' j hj, sub_self, mul_zero])
        fun hx => absurd (Finset.mem_univ x) hx] at h1
      have hfx : f (p x) = h (p x) :=
        (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hx0.ne')).symm
      have hall (j : J) : f (p j) = h (p j) := by
        by_cases hj : j = x
        · rw [hj, hfx]
        · exact hf' j hj
      have h2 : Geometry.IsLowerFacet (Set.range p) h (Set.range p) := by
        refine ⟨f, ?_, ?_, rfl⟩
        · rintro _ ⟨j, rfl⟩
          exact (hall j).le
        · refine Set.Subset.antisymm ?_ fun y hy => hy.1
          rintro _ ⟨j, rfl⟩
          exact ⟨Set.mem_range_self j, hall j⟩
      exact absurd (affineIndependent_iff.mp ((hF _ h2).of_set_of_injective hinj) Finset.univ w hs
        hv x (Finset.mem_univ x)) hx0.ne'
    · exact Or.inl (key h h0)
  · have hpos (j : J) : 0 ≤ w j * if j ∈ P then 1 else 0 := by
      split_ifs with hj
      · exact mul_nonneg ((hP j).mpr hj).le zero_le_one
      · exact (mul_zero _).ge
    have hneg (j : J) : (w j * if j ∈ N then 1 else 0) ≤ 0 := by
      split_ifs with hj
      · exact mul_nonpos_of_nonpos_of_nonneg ((hN j).mpr hj).le zero_le_one
      · exact (mul_zero _).le
    rintro (rfl | rfl)
    · have h1 := key (fun e => if e ∈ p '' P then 1 else 0) (by
        simp only [hmem]
        obtain ⟨x, hx⟩ := hne
        exact Finset.sum_pos' (fun j _ => hpos j) ⟨x, Finset.mem_univ x, by
          rw [if_pos hx, mul_one]
          exact (hP x).mpr hx⟩)
      refine ⟨Set.finite_range p, fun e => if e ∈ p '' P then 1 else 0, fun F hF => ?_, h1.symm⟩
      obtain ⟨x, -, rfl⟩ := (Set.ext_iff.mp h1 F).mp hF
      exact hind x
    · have h1 := key' (fun e => if e ∈ p '' N then 1 else 0) (by
        simp only [hmem]
        obtain ⟨x, hx⟩ := hne'
        refine neg_pos.mp ?_
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_pos' (fun j _ => neg_nonneg.mpr (hneg j)) ⟨x, Finset.mem_univ x, by
          rw [if_pos hx, mul_one]
          exact neg_pos.mpr ((hN x).mpr hx)⟩)
      refine ⟨Set.finite_range p, fun e => if e ∈ p '' N then 1 else 0, fun F hF => ?_, h1.symm⟩
      obtain ⟨x, -, rfl⟩ := (Set.ext_iff.mp h1 F).mp hF
      exact hind x

end Regular

/-- **A flip inside a triangulation**: the simplices `(Z \ {x}) ∪ τ` with `x ∈ P` are exchanged for
those with `x ∈ N`, where `τ` runs through a collection `L`, and further simplices `S` stay. -/
theorem isFlip_join (hc : IsCircuit p P N) {L S : Set (Set J)} (hL : L.Nonempty)
    (hd : ∀ τ ∈ L, Disjoint τ (P ∪ N)) (hS : ∀ σ ∈ S, ∀ x ∈ P, ¬(P ∪ N) \ {x} ⊆ σ) :
    IsFlip p P N ({σ | ∃ x ∈ P, ∃ τ ∈ L, σ = (P ∪ N) \ {x} ∪ τ} ∪ S)
      ({σ | ∃ x ∈ N, ∃ τ ∈ L, σ = (P ∪ N) \ {x} ∪ τ} ∪ S) := by
  refine ⟨hc, L, hL, hd, fun x hx => ?_, ?_⟩
  · ext σ
    constructor
    · rintro ⟨⟨y, hy, τ, hτ, rfl⟩ | hσ, hsub⟩
      · by_cases hxy : y = x
        · exact ⟨τ, hτ, by rw [hxy]⟩
        · rcases hsub ⟨Or.inl hy, hxy⟩ with h | h
          · exact (h.2 rfl).elim
          · exact ((hd τ hτ).ne_of_mem h (Or.inl hy) rfl).elim
      · exact (hS σ hσ x hx hsub).elim
    · rintro ⟨τ, hτ, rfl⟩
      exact ⟨Or.inl ⟨x, hx, τ, hτ, rfl⟩, Set.subset_union_left⟩
  · ext σ
    constructor
    · rintro (h | hσ)
      · exact Or.inr h
      · exact Or.inl ⟨Or.inr hσ, hS σ hσ⟩
    · rintro (⟨⟨x, hx, τ, -, rfl⟩ | hσ, h⟩ | h)
      · exact (h x hx Set.subset_union_left).elim
      · exact Or.inr hσ
      · exact Or.inl h

/-- The two triangulations of a circuit are exchanged by the flip. -/
theorem isFlip_circuit (hc : IsCircuit p P N) :
    IsFlip p P N {σ | ∃ x ∈ P, σ = (P ∪ N) \ {x}} {σ | ∃ x ∈ N, σ = (P ∪ N) \ {x}} := by
  simpa using isFlip_join hc (L := {∅}) (S := ∅) (Set.singleton_nonempty _) (by simp) (by simp)

/-- The flip on a given circuit has at most one result. -/
theorem IsFlip.unique {T T' T'' : Set (Set J)} (h : IsFlip p P N T T') (h' : IsFlip p P N T T'') :
    T' = T'' := by
  obtain ⟨hc, L, -, hd, hL, rfl⟩ := h
  obtain ⟨-, L', -, hd', hL', rfl⟩ := h'
  obtain ⟨x, hx⟩ : P.Nonempty :=
    (convexHull_nonempty_iff.mp (hc.nonempty_inter.mono Set.inter_subset_left)).of_image
  have key {L₁ L₂ : Set (Set J)} (h₁ : ∀ τ ∈ L₁, Disjoint τ (P ∪ N))
      (h₂ : ∀ τ ∈ L₂, Disjoint τ (P ∪ N)) (h : {σ | ∃ τ ∈ L₁, σ = (P ∪ N) \ {x} ∪ τ} ⊆
        {σ | ∃ τ ∈ L₂, σ = (P ∪ N) \ {x} ∪ τ}) : L₁ ⊆ L₂ := fun τ hτ => by
    obtain ⟨τ', hτ', he⟩ := h ⟨τ, hτ, rfl⟩
    have hcancel {τ₁ : Set J} (h : Disjoint τ₁ (P ∪ N)) : ((P ∪ N) \ {x} ∪ τ₁) \ (P ∪ N) = τ₁ := by
      rw [Set.union_sdiff_distrib, Set.sdiff_eq_empty.mpr Set.sdiff_subset, Set.empty_union,
        h.sdiff_eq_left]
    rwa [← hcancel (h₁ τ hτ), he, hcancel (h₂ τ' hτ')]
  have hLL : L = L' := Set.Subset.antisymm
    (key hd hd' ((hL x hx).symm.trans (hL' x hx)).le)
    (key hd' hd ((hL' x hx).symm.trans (hL x hx)).le)
  rw [hLL]

/-- A flip changes the triangulation. -/
theorem not_isFlip_self {T : Set (Set J)} : ¬IsFlip p P N T T := by
  rintro ⟨hc, L, ⟨σ, hσ⟩, hL, hT, e⟩
  obtain ⟨x, hx⟩ : P.Nonempty :=
    (convexHull_nonempty_iff.1 (hc.nonempty_inter.mono Set.inter_subset_left)).of_image
  have h1 : (P ∪ N) \ {x} ∪ σ ∈ T := ((hT x hx).symm.subset ⟨σ, hσ, rfl⟩).1
  rcases e.subset h1 with h | ⟨y, hy, σ', hσ', h⟩
  · exact h.2 x hx Set.subset_union_left
  · rcases h.symm.subset (Or.inl ⟨Or.inl hx, hc.disjoint.ne_of_mem hx hy⟩) with h | h
    · exact h.2 rfl
    · exact (hL σ hσ).ne_of_mem h (Or.inl hx) rfl

/-- There is no flip when one of the simplices to be removed is missing. -/
theorem not_isFlip_of_missing {T T' : Set (Set J)} {x : J} (hx : x ∈ P)
    (hT : ∀ σ ∈ T, ¬(P ∪ N) \ {x} ⊆ σ) : ¬ IsFlip p P N T T' := by
  rintro ⟨-, L, ⟨τ, hτ⟩, -, hL, -⟩
  have h : (P ∪ N) \ {x} ∪ τ ∈ {σ ∈ T | (P ∪ N) \ {x} ⊆ σ} := by
    rw [hL x hx]
    exact ⟨τ, hτ, rfl⟩
  exact hT _ h.1 h.2

/-- The points of a circuit are affinely dependent. -/
theorem IsCircuit.not_affineIndependent {Z : Set J} (h : IsCircuit p P N) (hZ : P ∪ N ⊆ Z) :
    ¬ AffineIndependent ℝ fun y : Z => p y := fun hi => by
  have himage {Q : Set J} (hQ : Q ⊆ Z) :
      (fun y : Z => p y) '' ((↑) ⁻¹' Q : Set Z) = p '' Q := by
    rw [← Function.comp_def, Set.image_comp, Subtype.image_preimage_coe, Set.inter_eq_right.mpr hQ]
  have h1 := hi.affineSpan_disjoint_of_disjoint (h.disjoint.preimage ((↑) : Z → J))
  rw [himage (Set.subset_union_left.trans hZ), himage (Set.subset_union_right.trans hZ)] at h1
  obtain ⟨x, hx, hx'⟩ := h.nonempty_inter
  exact h1.ne_of_mem (convexHull_subset_affineSpan _ hx) (convexHull_subset_affineSpan _ hx') rfl

/-- **Minimality**: a circuit contains no smaller one. -/
theorem IsCircuit.eq_of_subset {P' N' : Set J} (h : IsCircuit p P N) (h' : IsCircuit p P' N')
    (hP : P ⊆ P') (hN : N ⊆ N') : P = P' ∧ N = N' := by
  have key (x : J) (hx : x ∈ P' ∪ N') : x ∈ P ∪ N := by
    by_contra hx'
    exact IsCircuit.not_affineIndependent (Z := (P' ∪ N') \ {x}) h
      (fun y hy => ⟨Set.union_subset_union hP hN hy, fun hyx => hx' (hyx ▸ hy)⟩)
      (h'.affineIndependent x hx)
  refine ⟨hP.antisymm fun x hx => ?_, hN.antisymm fun x hx => ?_⟩
  · exact (key x (Or.inl hx)).resolve_right fun h1 => h'.disjoint.ne_of_mem hx (hN h1) rfl
  · exact (key x (Or.inr hx)).resolve_left fun h1 => h'.disjoint.ne_of_mem (hP h1) hx rfl

section Square

/-- The corners of the unit square, in cyclic order. -/
def square : Fin 4 → ℝ × ℝ := ![(0, 0), (1, 0), (1, 1), (0, 1)]

/-- The two diagonals of the square are the parts of a circuit. -/
theorem isCircuit_square : IsCircuit square {0, 2} {1, 3} := by
  refine isCircuit_iff.mpr ⟨![1, -1, 1, -1], fun j => ?_, fun j => ?_, ?_, ?_, ?_,
    fun v _ h1 h2 => ⟨v 0, ?_⟩⟩
  · fin_cases j <;> simp
  · fin_cases j <;> simp
  · exact fun h => one_ne_zero (congrFun h 0)
  · simp [Fin.sum_univ_four]
  · simp [Fin.sum_univ_four, square]
  · simp [Fin.sum_univ_four, square] at h1 h2
    funext j
    fin_cases j <;> simp <;> linarith

/-- **The exchange of the diagonal** of the square is a 2–2 flip. -/
theorem isTwoTwoFlip_square :
    IsTwoTwoFlip square {{1, 2, 3}, {0, 1, 3}} {{0, 2, 3}, {0, 1, 2}} := by
  refine ⟨{0, 2}, {1, 3}, Set.ncard_pair (by decide), Set.ncard_pair (by decide), ?_⟩
  convert! isFlip_circuit isCircuit_square using 1
  · have h1 : ({0, 2} ∪ {1, 3} : Set (Fin 4)) \ {0} = {1, 2, 3} := by
      ext j
      fin_cases j <;> simp
    have h2 : ({0, 2} ∪ {1, 3} : Set (Fin 4)) \ {2} = {0, 1, 3} := by
      ext j
      fin_cases j <;> simp
    ext σ
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq, exists_eq_or_imp,
      exists_eq_left, h1, h2]
  · have h1 : ({0, 2} ∪ {1, 3} : Set (Fin 4)) \ {1} = {0, 2, 3} := by
      ext j
      fin_cases j <;> simp
    have h2 : ({0, 2} ∪ {1, 3} : Set (Fin 4)) \ {3} = {0, 1, 2} := by
      ext j
      fin_cases j <;> simp
    ext σ
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq, exists_eq_or_imp,
      exists_eq_left, h1, h2]

end Square

section Bipyramid

/-- The apexes `0`, `1` and the other vertices of a triangular bipyramid. -/
def bipyramid : Fin 5 → ℝ × ℝ × ℝ :=
  ![(0, 0, 1), (0, 0, -1), (1, 0, 0), (0, 1, 0), (-1, -1, 0)]

/-- The apexes and the other vertices of the bipyramid are the parts of a circuit. -/
theorem isCircuit_bipyramid : IsCircuit bipyramid {0, 1} {2, 3, 4} := by
  refine isCircuit_iff.mpr ⟨![3, 3, -2, -2, -2], fun j => ?_, fun j => ?_, ?_, ?_, ?_,
    fun v _ h1 h2 => ⟨v 0 / 3, ?_⟩⟩
  · fin_cases j <;> simp
  · fin_cases j <;> simp
  · exact fun h => three_ne_zero (α := ℝ) (congrFun h 0)
  · simp [Fin.sum_univ_five]
    norm_num
  · simp [Fin.sum_univ_five, bipyramid]
  · simp [Fin.sum_univ_five, bipyramid] at h1 h2
    funext j
    fin_cases j <;> simp <;> linarith

/-- **The 2–3 flip of a bipyramid** with the apexes `0` and `1`: the two tetrahedra over the common
triangle are replaced by the three tetrahedra around the segment that joins the apexes. -/
theorem isTwoThreeFlip_bipyramid :
    IsTwoThreeFlip bipyramid {{1, 2, 3, 4}, {0, 2, 3, 4}}
      {{0, 1, 3, 4}, {0, 1, 2, 4}, {0, 1, 2, 3}} := by
  refine ⟨{0, 1}, {2, 3, 4}, Set.ncard_pair (by decide), ?_, ?_⟩
  · rw [Set.ncard_eq_three]
    exact ⟨2, 3, 4, by decide, by decide, by decide, rfl⟩
  convert! isFlip_circuit isCircuit_bipyramid using 1
  · have h1 : ({0, 1} ∪ {2, 3, 4} : Set (Fin 5)) \ {0} = {1, 2, 3, 4} := by
      ext j
      fin_cases j <;> simp
    have h2 : ({0, 1} ∪ {2, 3, 4} : Set (Fin 5)) \ {1} = {0, 2, 3, 4} := by
      ext j
      fin_cases j <;> simp
    ext σ
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq, exists_eq_or_imp,
      exists_eq_left, h1, h2]
  · have h1 : ({0, 1} ∪ {2, 3, 4} : Set (Fin 5)) \ {2} = {0, 1, 3, 4} := by
      ext j
      fin_cases j <;> simp
    have h2 : ({0, 1} ∪ {2, 3, 4} : Set (Fin 5)) \ {3} = {0, 1, 2, 4} := by
      ext j
      fin_cases j <;> simp
    have h3 : ({0, 1} ∪ {2, 3, 4} : Set (Fin 5)) \ {4} = {0, 1, 2, 3} := by
      ext j
      fin_cases j <;> simp
    ext σ
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq, exists_eq_or_imp,
      exists_eq_left, h1, h2, h3]

end Bipyramid

section Octahedron

/-- The corners `0, …, 3` of a square, in cyclic order, and the apexes `4`, `5` of two pyramids over
it. -/
def octahedron : Fin 6 → ℝ × ℝ × ℝ :=
  ![(0, 0, 0), (1, 0, 0), (1, 1, 0), (0, 1, 0), (0, 0, 1), (0, 0, -1)]

/-- The diagonals of the square are the parts of a circuit. -/
theorem isCircuit_octahedron : IsCircuit octahedron {0, 2} {1, 3} := by
  refine isCircuit_iff.mpr ⟨![1, -1, 1, -1, 0, 0], fun j => ?_, fun j => ?_, ?_, ?_, ?_,
    fun v h0 h1 h2 => ⟨v 0, ?_⟩⟩
  · fin_cases j <;> simp
  · fin_cases j <;> simp
  · exact fun h => one_ne_zero (congrFun h 0)
  · simp [Fin.sum_univ_six]
  · simp [Fin.sum_univ_six, octahedron]
  · have h4 := h0 4 (by simp)
    have h5 := h0 5 (by simp)
    simp [Fin.sum_univ_six, octahedron, h4, h5] at h1 h2
    funext j
    fin_cases j <;> simp [h4, h5] <;> linarith

/-- The triangles of the square, joined with a further vertex `a`. -/
theorem triangle_union (a : Fin 6) :
    ({0, 2} ∪ {1, 3}) \ {0} ∪ {a} = ({1, 2, 3, a} : Set (Fin 6)) ∧
      ({0, 2} ∪ {1, 3}) \ {2} ∪ {a} = ({0, 1, 3, a} : Set (Fin 6)) ∧
      ({0, 2} ∪ {1, 3}) \ {1} ∪ {a} = ({0, 2, 3, a} : Set (Fin 6)) ∧
      ({0, 2} ∪ {1, 3}) \ {3} ∪ {a} = ({0, 1, 2, a} : Set (Fin 6)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · ext j
    fin_cases j <;> simp

/-- **The external 2–2 flip** of a pyramid over a square with the apex `4`. -/
theorem isTwoTwoFlip_pyramid :
    IsTwoTwoFlip octahedron {{1, 2, 3, 4}, {0, 1, 3, 4}} {{0, 2, 3, 4}, {0, 1, 2, 4}} := by
  refine ⟨{0, 2}, {1, 3}, Set.ncard_pair (by decide), Set.ncard_pair (by decide), ?_⟩
  obtain ⟨h0, h2, h1, h3⟩ := triangle_union 4
  convert! isFlip_join isCircuit_octahedron (L := {{4}}) (S := ∅) (Set.singleton_nonempty _)
    (by simp) (by simp) using 1
  · ext σ
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq, exists_eq_or_imp,
      exists_eq_left, Set.union_empty, h0, h2]
  · ext σ
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq, exists_eq_or_imp,
      exists_eq_left, Set.union_empty, h1, h3]

/-- **The internal 2–2 flip** of a double pyramid over a square with the apexes `4` and `5`. -/
theorem isTwoTwoFlip_octahedron :
    IsTwoTwoFlip octahedron {{1, 2, 3, 4}, {1, 2, 3, 5}, {0, 1, 3, 4}, {0, 1, 3, 5}}
      {{0, 2, 3, 4}, {0, 2, 3, 5}, {0, 1, 2, 4}, {0, 1, 2, 5}} := by
  refine ⟨{0, 2}, {1, 3}, Set.ncard_pair (by decide), Set.ncard_pair (by decide), ?_⟩
  obtain ⟨h0, h2, h1, h3⟩ := triangle_union 4
  obtain ⟨h0', h2', h1', h3'⟩ := triangle_union 5
  convert! isFlip_join isCircuit_octahedron (L := {{4}, {5}}) (S := ∅) (Set.insert_nonempty _ _)
    (by simp) (by simp) using 1
  · ext σ
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq, exists_eq_or_imp,
      exists_eq_left, Set.union_empty, h0, h2, h0', h2', or_assoc]
  · ext σ
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq, exists_eq_or_imp,
      exists_eq_left, Set.union_empty, h1, h3, h1', h3', or_assoc]

/-- **No flip without a common link**: a collection with two tetrahedra above the square and only
one below it has no flip on the circuit of the diagonals. -/
theorem not_isFlip_octahedron (T' : Set (Set (Fin 6))) :
    ¬ IsFlip octahedron {0, 2} {1, 3} {{1, 2, 3, 4}, {0, 1, 3, 4}, {1, 2, 3, 5}} T' := by
  rintro ⟨-, L, -, -, hL, -⟩
  obtain ⟨τ, hτ, he⟩ : ({1, 2, 3, 5} : Set (Fin 6)) ∈
      {σ | ∃ τ ∈ L, σ = ({0, 2} ∪ {1, 3}) \ {0} ∪ τ} := by
    rw [← hL 0 (by simp)]
    exact ⟨by simp, fun j => by fin_cases j <;> simp⟩
  have h5 : 5 ∈ τ := by
    have h : (5 : Fin 6) ∈ ({1, 2, 3, 5} : Set (Fin 6)) := by simp
    rw [he] at h
    exact h.resolve_left (by simp)
  have h6 : ({0, 2} ∪ {1, 3}) \ {2} ∪ τ ∈ {σ ∈ ({{1, 2, 3, 4}, {0, 1, 3, 4}, {1, 2, 3, 5}} :
      Set (Set (Fin 6))) | ({0, 2} ∪ {1, 3}) \ {2} ⊆ σ} := by
    rw [hL 2 (by simp)]
    exact ⟨τ, hτ, rfl⟩
  have h7 : (0 : Fin 6) ∈ ({0, 2} ∪ {1, 3}) \ {2} ∪ τ := by simp
  have h8 : (5 : Fin 6) ∈ ({0, 2} ∪ {1, 3}) \ {2} ∪ τ := Or.inr h5
  rcases h6.1 with h | h | h <;> rw [h] at h7 h8 <;> simp at h7 h8

end Octahedron

end FlipSanity

end Published3.PointConfiguration
