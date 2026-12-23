import Canon.Topology.ThreeManifold.HeegaardFloer.HeegaardMove
import Canon.Skein.Surface.SimpleDiagram

open Set unitInterval Topology

namespace HeegaardMove.Sanity

/-- Membership in the model pair of pants by norms (used to place the handleslide's curves).
See more: L. Charles and J. Marché, Multicurves and regular functions on the
representation variety of a surface in SU(2), §2 (the standard pair of pants).
Catalogue: qt-def-pair-of-pants. -/
theorem mem_standardPants_iff (z : ℂ) :
    z ∈ standardPants ↔ ‖z‖ ≤ 1 ∧ 1 / 4 ≤ ‖z + 1 / 2‖ ∧ 1 / 4 ≤ ‖z - 1 / 2‖ := by
  simp only [standardPants, mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, mem_union, not_or,
    not_lt, dist_eq_norm, sub_zero, sub_neg_eq_add]

/-- The three boundary circles of the model pair of pants lie in it: the holes are open.
See more: L. Charles and J. Marché, Multicurves and regular functions on the
representation variety of a surface in SU(2), §2 (the standard pair of pants).
Catalogue: qt-def-pair-of-pants. -/
theorem standardPantsBoundary_mem (k : Fin 3) (θ : Circle) :
    standardPantsBoundary k θ ∈ standardPants := by
  have hθ : ‖(θ : ℂ)‖ = 1 := Circle.norm_coe θ
  have h4 : ‖(θ : ℂ) / 4‖ = 1 / 4 := by rw [norm_div, hθ]; norm_num
  have hI : ‖Complex.I * θ‖ = 1 := by rw [norm_mul, Complex.norm_I, hθ, one_mul]
  have hh : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have h1 : ‖(1 : ℂ)‖ = 1 := norm_one
  fin_cases k
  · change 1 / 2 - (θ : ℂ) / 4 ∈ standardPants
    rw [mem_standardPants_iff]
    refine ⟨(norm_sub_le _ _).trans (by rw [hh, h4]; norm_num), ?_, ?_⟩
    · rw [show 1 / 2 - (θ : ℂ) / 4 + 1 / 2 = 1 - (θ : ℂ) / 4 by ring]
      have := norm_sub_norm_le (1 : ℂ) ((θ : ℂ) / 4); rw [h1, h4] at this; linarith
    · rw [show 1 / 2 - (θ : ℂ) / 4 - 1 / 2 = -((θ : ℂ) / 4) by ring, norm_neg, h4]
  · change -(1 / 2) + (θ : ℂ) / 4 ∈ standardPants
    rw [mem_standardPants_iff]
    refine ⟨(norm_add_le _ _).trans (by rw [norm_neg, hh, h4]; norm_num), ?_, ?_⟩
    · rw [show -(1 / 2) + (θ : ℂ) / 4 + 1 / 2 = (θ : ℂ) / 4 by ring, h4]
    · rw [show -(1 / 2) + (θ : ℂ) / 4 - 1 / 2 = -(1 - (θ : ℂ) / 4) by ring, norm_neg]
      have := norm_sub_norm_le (1 : ℂ) ((θ : ℂ) / 4); rw [h1, h4] at this; linarith
  · change Complex.I * θ ∈ standardPants
    rw [mem_standardPants_iff]
    refine ⟨hI.le, ?_, ?_⟩
    · have := norm_sub_norm_le (Complex.I * θ) (-(1 / 2))
      rw [hI, norm_neg, hh, sub_neg_eq_add] at this; linarith
    · have := norm_sub_norm_le (Complex.I * θ) (1 / 2); rw [hI, hh] at this; linarith

/-- The radii `1` and `3` of the two circles at time `0`.
See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
homologies, §2.1, pdf p. 3.
Catalogue: qt-def-isotopy-and-handleslide-of-a-pointed-heegaard-diagram. -/
def radius : Fin 2 → ℝ := ![1, 3]

/-- The circle of radius `r` about `0`, traced by `θ ↦ r θ`.
See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
homologies, §2.1, pdf p. 3.
Catalogue: qt-def-isotopy-and-handleslide-of-a-pointed-heegaard-diagram. -/
def roundCircle (r : ℝ) : Set ℂ := range fun θ : Circle => (r : ℂ) * θ

/-- The family `H i (θ, t) = (radius i + t) θ`: the circles of radii `1` and `3` grow to radii
`2` and `4`.
See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
homologies, §2.1, pdf p. 3.
Catalogue: qt-def-isotopy-and-handleslide-of-a-pointed-heegaard-diagram. -/
def growing (i : Fin 2) : C(Circle × I, ℂ) :=
  ⟨fun p => ((radius i + (p.2 : ℝ) : ℝ) : ℂ) * (p.1 : ℂ), by fun_prop⟩

/-- At time `t` the point `H i (θ, t)` lies at distance `radius i + t` from `0`.
See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
homologies, §2.1, pdf p. 3.
Catalogue: qt-def-isotopy-and-handleslide-of-a-pointed-heegaard-diagram. -/
theorem norm_growing (i : Fin 2) (p : Circle × I) :
    ‖growing i p‖ = radius i + (p.2 : ℝ) := by
  have h0 : 0 ≤ radius i + (p.2 : ℝ) := by
    have := p.2.2.1
    fin_cases i <;> simp [radius] <;> linarith
  simp only [growing, ContinuousMap.coe_mk, norm_mul, Complex.norm_real, Circle.norm_coe,
    mul_one, Real.norm_eq_abs, abs_of_nonneg h0]

/-- Both radii are positive.
See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
homologies, §2.1, pdf p. 3.
Catalogue: qt-def-isotopy-and-handleslide-of-a-pointed-heegaard-diagram. -/
theorem radius_pos (i : Fin 2) : 0 < radius i := by
  fin_cases i <;> simp [radius]

/-- The isotopy of the printed passage, at a concrete family: in `ℂ` with the basepoint `0`, the
circles `|z| = 1` and `|z| = 3` move to `|z| = 2` and `|z| = 4`, staying disjoint and off `0`.
See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
homologies, §2.1, pdf p. 3.
Catalogue: qt-def-isotopy-and-handleslide-of-a-pointed-heegaard-diagram. -/
theorem isCurveIsotopy_growing :
    IsCurveIsotopy ![(0 : ℂ)] (fun i => roundCircle (radius i))
      (fun i => roundCircle (radius i + 1)) := by
  refine ⟨growing, fun i t => ?_, fun i p => ?_, fun t i j hij => ?_, fun i => ?_, fun i => ?_⟩
  · refine (Continuous.isClosedEmbedding (by fun_prop) ?_).isEmbedding
    intro θ θ' h
    have hr : ((radius i + (t : ℝ) : ℝ) : ℂ) ≠ 0 := by
      have := radius_pos i
      have := t.2.1
      exact_mod_cast (by linarith : radius i + (t : ℝ) ≠ 0)
    exact Circle.coe_injective (mul_left_cancel₀ hr h)
  · rintro ⟨m, hm⟩
    have h1 := norm_growing i p
    rw [← hm] at h1
    fin_cases m
    have := radius_pos i
    have := p.2.2.1
    simp at h1
    linarith
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨θ, rfl⟩ ⟨θ', h⟩
    have h1 := norm_growing i (θ, t)
    have h2 := norm_growing j (θ', t)
    change growing j (θ', t) = growing i (θ, t) at h
    rw [h] at h2
    apply hij
    fin_cases i <;> fin_cases j <;> simp_all [radius]
  · simp [roundCircle, growing]
  · simp [roundCircle, growing]

/-- The isotopy avoids the basepoints: no curve through a basepoint moves by an isotopy in
`Σ ∖ w`. A reading of the definition that drops the condition that the isotopy avoid the
basepoints fails this.
See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
homologies, §2.1, pdf p. 3.
Catalogue: qt-def-isotopy-and-handleslide-of-a-pointed-heegaard-diagram. -/
theorem not_isCurveIsotopy_of_mem {S : Type*} [TopologicalSpace S] {n k : ℕ} {w : Fin k → S}
    {γ γ' : Fin n → Set S} {i : Fin n} {m : Fin k} (hm : w m ∈ γ i) :
    ¬ IsCurveIsotopy w γ γ' := by
  rintro ⟨H, -, hw, -, h0, -⟩
  rw [← h0 i] at hm
  obtain ⟨θ, hθ⟩ := hm
  exact hw i (θ, 0) ⟨m, hθ.symm⟩

/-- The curves of one family stay disjoint: two meeting curves do not move by an isotopy (a
reading that lets the α curves cross fails this).
See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
homologies, §2.1, pdf p. 3.
Catalogue: qt-def-isotopy-and-handleslide-of-a-pointed-heegaard-diagram. -/
theorem not_isCurveIsotopy_of_not_disjoint {S : Type*} [TopologicalSpace S] {n k : ℕ}
    {w : Fin k → S} {γ γ' : Fin n → Set S} {i j : Fin n} (hij : i ≠ j)
    (h : ¬ Disjoint (γ i) (γ j)) : ¬ IsCurveIsotopy w γ γ' := by
  rintro ⟨H, -, -, hd, h0, -⟩
  rw [← h0 i, ← h0 j] at h
  exact h (hd 0 hij)

/-- The curves at both ends of an isotopy are simple closed curves (`Surface.IsSimpleClosedCurve`).
See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
homologies, §2.1, pdf p. 3.
Catalogue: qt-def-isotopy-and-handleslide-of-a-pointed-heegaard-diagram. -/
theorem IsCurveIsotopy.isSimpleClosedCurve {S : Type*} [TopologicalSpace S] {n k : ℕ}
    {w : Fin k → S} {γ γ' : Fin n → Set S} (h : IsCurveIsotopy w γ γ') (i : Fin n) :
    Surface.IsSimpleClosedCurve (γ i) ∧ Surface.IsSimpleClosedCurve (γ' i) := by
  obtain ⟨H, he, -, -, h0, h1⟩ := h
  exact ⟨⟨fun θ => H i (θ, 0), he i 0, h0 i⟩,
    ⟨fun θ => H i (θ, 1), he i 1, h1 i⟩⟩

/-- An isotopy run backwards is an isotopy.
See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
homologies, §2.1, pdf p. 3.
Catalogue: qt-def-isotopy-and-handleslide-of-a-pointed-heegaard-diagram. -/
theorem IsCurveIsotopy.symm {S : Type*} [TopologicalSpace S] {n k : ℕ} {w : Fin k → S}
    {γ γ' : Fin n → Set S} (h : IsCurveIsotopy w γ γ') : IsCurveIsotopy w γ' γ := by
  obtain ⟨H, he, hw, hd, h0, h1⟩ := h
  refine ⟨fun i => (H i).comp ⟨fun p => (p.1, σ p.2), by fun_prop⟩, fun i t => ?_,
    fun i p => hw i _, fun t => hd (σ t), fun i => ?_, fun i => ?_⟩
  · exact he i (σ t)
  · simpa using h1 i
  · simpa using h0 i

/-- See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
homologies, §2.1, pdf p. 3.
Catalogue: qt-def-isotopy-and-handleslide-of-a-pointed-heegaard-diagram. -/
theorem IsCurveIsotopy.rfl_right {S : Type*} [TopologicalSpace S] {n k : ℕ} {w : Fin k → S}
    {γ γ' : Fin n → Set S} (h : IsCurveIsotopy w γ γ') : IsCurveIsotopy w γ' γ' := by
  obtain ⟨H, he, hw, hd, -, h1⟩ := h
  exact ⟨fun i => (H i).comp ⟨fun p => (p.1, 1), by fun_prop⟩, fun i _ => he i 1,
    fun i _ => hw i _, fun _ => hd 1, h1, h1⟩

/-- An isotopy in `Σ ∖ w` is an isotopy in `Σ`: forgetting the basepoints keeps it.
See more: Peter Ozsváth and Zoltán Szabó, Holomorphic disks and topological invariants for closed
three-manifolds, §2.1, Definition 2.1, pdf pp. 5–6.
Catalogue: qt-def-heegaard-moves. -/
theorem IsCurveIsotopy.forget {S : Type*} [TopologicalSpace S] {n k : ℕ} {w : Fin k → S}
    {γ γ' : Fin n → Set S} (h : IsCurveIsotopy w γ γ') :
    IsCurveIsotopy (![] : Fin 0 → S) γ γ' := by
  obtain ⟨H, he, -, hd, h0, h1⟩ := h
  exact ⟨H, he, by simp, hd, h0, h1⟩

/-- Isotopic diagrams without basepoints, at a concrete family: in `ℂ`, the α circles `|z| = 1`,
`|z| = 3` and the β circles of the same radii grow to radii `2` and `4`. Each α curve here lies
on a β curve: the print asks disjointness within each family only (a reading that asks the α
curves to miss the β curves fails this).
See more: Peter Ozsváth and Zoltán Szabó, Holomorphic disks and topological invariants for closed
three-manifolds, §2.1, Definition 2.1, pdf pp. 5–6.
Catalogue: qt-def-heegaard-moves. -/
theorem isDiagramIsotopy_growing_unpointed :
    IsDiagramIsotopy (![] : Fin 0 → ℂ) (fun i => roundCircle (radius i))
      (fun i => roundCircle (radius i)) (fun i => roundCircle (radius i + 1))
      (fun i => roundCircle (radius i + 1)) :=
  ⟨IsCurveIsotopy.forget isCurveIsotopy_growing, IsCurveIsotopy.forget isCurveIsotopy_growing⟩

/-- The α curves of isotopic diagrams are pairwise disjoint: where two α curves meet, no β
family makes the data isotopic to anything (a reading that drops the disjointness of the α
curves fails this).
See more: Peter Ozsváth and Zoltán Szabó, Holomorphic disks and topological invariants for closed
three-manifolds, §2.1, Definition 2.1, pdf pp. 5–6.
Catalogue: qt-def-heegaard-moves. -/
theorem not_isDiagramIsotopy_of_not_disjoint {S : Type*} [TopologicalSpace S] {n k : ℕ}
    {w : Fin k → S} {α β α' β' : Fin n → Set S} {i j : Fin n} (hij : i ≠ j)
    (h : ¬ Disjoint (α i) (α j)) : ¬ IsDiagramIsotopy w α β α' β' :=
  fun hd => not_isCurveIsotopy_of_not_disjoint hij h hd.1

/-- The boundary circle `k` of the model pair of pants, as a subset of `ℂ`.
See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
homologies, §2.1, pdf p. 3.
Catalogue: qt-def-isotopy-and-handleslide-of-a-pointed-heegaard-diagram. -/
def pantsCircle (k : Fin 3) : Set ℂ := range (standardPantsBoundary k)

/-- A curve far from the model pair of pants: the circle `|z - 5| = 1`.
See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
homologies, §2.1, pdf p. 3.
Catalogue: qt-def-isotopy-and-handleslide-of-a-pointed-heegaard-diagram. -/
def farCircle : Set ℂ := range fun θ : Circle => 5 + (θ : ℂ)

/-- Before the slide: the circles `|z - 1/2| = 1/4`, `|z + 1/2| = 1/4` and `|z - 5| = 1`.
See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
homologies, §2.1, pdf p. 3.
Catalogue: qt-def-isotopy-and-handleslide-of-a-pointed-heegaard-diagram. -/
def beforeSlide : Fin 3 → Set ℂ := ![pantsCircle 0, pantsCircle 1, farCircle]

/-- After the slide: the second curve is replaced by the circle `|z| = 1`.
See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
homologies, §2.1, pdf p. 3.
Catalogue: qt-def-isotopy-and-handleslide-of-a-pointed-heegaard-diagram. -/
def afterSlide : Fin 3 → Set ℂ := ![pantsCircle 0, pantsCircle 2, farCircle]

/-- The inclusion of the model pair of pants carries its boundary circle `k` onto
`pantsCircle k`.
See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
homologies, §2.1, pdf p. 3.
Catalogue: qt-def-isotopy-and-handleslide-of-a-pointed-heegaard-diagram. -/
theorem image_val_pantsCircle (k : Fin 3) :
    Subtype.val '' (Subtype.val ⁻¹' range (standardPantsBoundary k) : Set standardPants) =
      pantsCircle k := by
  rw [Subtype.image_preimage_coe, pantsCircle, Set.inter_eq_right]
  rintro _ ⟨θ, rfl⟩
  exact standardPantsBoundary_mem k θ

/-- The handleslide of the printed passage, at a concrete family in `ℂ` with the basepoint `2`:
the curve `|z + 1/2| = 1/4` slides over `|z - 1/2| = 1/4` to `|z| = 1`; the three bound the
model pair of pants, which misses `2` and the kept curve `|z - 5| = 1`.
See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
homologies, §2.1, pdf p. 3.
Catalogue: qt-def-isotopy-and-handleslide-of-a-pointed-heegaard-diagram. -/
theorem isHandleslide_plane : IsHandleslide ![(2 : ℂ)] beforeSlide afterSlide := by
  refine ⟨0, 1, by decide, fun l hl => ?_, Subtype.val, IsEmbedding.subtypeVal, ?_, ?_,
    1, fun m => ?_⟩
  · fin_cases l
    · rfl
    · exact absurd rfl hl
    · rfl
  · rintro _ ⟨z, rfl⟩ ⟨m, hm⟩
    fin_cases m
    have h := ((mem_standardPants_iff z).1 z.2).1
    simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_fin_one] at hm
    rw [← hm] at h
    norm_num at h
  · intro l h0 h1
    fin_cases l
    · exact absurd rfl h0
    · exact absurd rfl h1
    · rw [Set.disjoint_left]
      rintro _ ⟨z, rfl⟩ ⟨θ, hθ⟩
      have hz := ((mem_standardPants_iff z).1 z.2).1
      have h5 := norm_sub_norm_le (5 : ℂ) (-(θ : ℂ))
      simp only [sub_neg_eq_add, norm_neg, Circle.norm_coe] at h5
      change 5 + (θ : ℂ) = (z : ℂ) at hθ
      rw [hθ] at h5
      norm_num at h5
      linarith
  · rw [Equiv.Perm.coe_one, id, image_val_pantsCircle]
    fin_cases m <;> rfl

/-- The new curve of a handleslide misses the basepoints and every curve not in the slide (a
reading that lets the pants hold a basepoint or meet another curve fails this).
See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
homologies, §2.1, pdf p. 3.
Catalogue: qt-def-isotopy-and-handleslide-of-a-pointed-heegaard-diagram. -/
theorem IsHandleslide.new_curve_avoids {S : Type*} [TopologicalSpace S] {n k : ℕ}
    {w : Fin k → S} {γ γ' : Fin n → Set S} (h : IsHandleslide w γ γ') :
    ∃ i j, i ≠ j ∧ (∀ l, l ≠ j → γ' l = γ l) ∧ (∀ m, w m ∉ γ' j) ∧
      ∀ l, l ≠ i → l ≠ j → Disjoint (γ' j) (γ l) := by
  obtain ⟨i, j, hij, hk, e, -, hw, hd, τ, hτ⟩ := h
  have hsub : γ' j ⊆ range e := by
    rw [show γ' j = ![γ i, γ j, γ' j] 2 from rfl, hτ 2]
    exact image_subset_range _ _
  exact ⟨i, j, hij, hk, fun m hm => hw (hsub hm) ⟨m, rfl⟩,
    fun l hi hj => (hd l hi hj).mono_left hsub⟩

/-- A handleslide needs two curves: a family of one curve has none.
See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
homologies, §2.1, pdf p. 3.
Catalogue: qt-def-isotopy-and-handleslide-of-a-pointed-heegaard-diagram. -/
theorem not_isHandleslide_of_one {S : Type*} [TopologicalSpace S] {k : ℕ} {w : Fin k → S}
    (γ γ' : Fin 1 → Set S) : ¬ IsHandleslide w γ γ' := by
  rintro ⟨i, j, hij, -⟩
  exact hij (Subsingleton.elim i j)

/-- The pair of pants lies in `Σ ∖ w`, at a concrete pair: the circle `|z + 1/2| = 1/4` slides
over `|z - 1/2| = 1/4` to `|z| = 1` with no basepoint, but not with the basepoint `1/4`, which
lies on the circle `|z - 1/2| = 1/4` and so on every pair of pants that this circle bounds. A
reading of the handleslide that drops the condition that the pair of pants avoid the basepoints
fails this.
See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
homologies, §2.1, pdf p. 3.
Catalogue: qt-def-isotopy-and-handleslide-of-a-pointed-heegaard-diagram. -/
theorem isHandleslide_pair_not_through_basepoint :
    IsHandleslide (![] : Fin 0 → ℂ) ![pantsCircle 0, pantsCircle 1]
        ![pantsCircle 0, pantsCircle 2] ∧
      ¬ IsHandleslide ![(1 / 4 : ℂ)] ![pantsCircle 0, pantsCircle 1]
        ![pantsCircle 0, pantsCircle 2] := by
  refine ⟨⟨0, 1, by decide, fun l hl => ?_, Subtype.val, IsEmbedding.subtypeVal, by simp,
    fun l h0 h1 => ?_, 1, fun m => ?_⟩, ?_⟩
  · fin_cases l
    · rfl
    · exact absurd rfl hl
  · fin_cases l
    · exact absurd rfl h0
    · exact absurd rfl h1
  · rw [Equiv.Perm.coe_one, id, image_val_pantsCircle]
    fin_cases m <;> rfl
  · rintro ⟨i, j, hij, -, e, -, hw, -, τ, hτ⟩
    have hq : (1 / 4 : ℂ) ∈ pantsCircle 0 := ⟨1, by norm_num [standardPantsBoundary]⟩
    have hsub : pantsCircle 0 ⊆ range e := by
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact (Eq.subset (hτ 0)).trans (image_subset_range _ _)
      · exact (Eq.subset (hτ 1)).trans (image_subset_range _ _)
      · exact absurd rfl hij
    exact hw (hsub hq) ⟨0, rfl⟩

/-- The concrete handleslide of α, with any β kept, is one move of the pair.
See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
homologies, §2.1, pdf p. 3.
Catalogue: qt-def-isotopy-and-handleslide-of-a-pointed-heegaard-diagram. -/
theorem isIsotopyOrHandleslide_slide (β : Fin 3 → Set ℂ) :
    IsIsotopyOrHandleslide ![(2 : ℂ)] beforeSlide β afterSlide β :=
  Or.inr (Or.inl ⟨isHandleslide_plane, rfl⟩)

/-- The concrete isotopy, run on the α and on the β curves, is one move of the pair.
See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
homologies, §2.1, pdf p. 3.
Catalogue: qt-def-isotopy-and-handleslide-of-a-pointed-heegaard-diagram. -/
theorem isIsotopyOrHandleslide_growing :
    IsIsotopyOrHandleslide ![(0 : ℂ)] (fun i => roundCircle (radius i))
      (fun i => roundCircle (radius i)) (fun i => roundCircle (radius i + 1))
      (fun i => roundCircle (radius i + 1)) :=
  Or.inl ⟨isCurveIsotopy_growing, isCurveIsotopy_growing⟩

/-- A handleslide of α, β kept, is one move.
See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
homologies, §2.1, pdf p. 3.
Catalogue: qt-def-isotopy-and-handleslide-of-a-pointed-heegaard-diagram. -/
theorem IsIsotopyOrHandleslide.of_slide_alpha {S : Type*} [TopologicalSpace S] {n k : ℕ}
    {w : Fin k → S} {α β α' : Fin n → Set S} (h : IsHandleslide w α α') :
    IsIsotopyOrHandleslide w α β α' β :=
  Or.inr (Or.inl ⟨h, rfl⟩)

/-- The concrete handleslide in the plane is a sequence of handleslides (of length one).
See more: Peter Ozsváth and Zoltán Szabó, Holomorphic disks and topological invariants for closed
three-manifolds, §2.1, Definition 2.1, pdf pp. 5–6.
Catalogue: qt-def-heegaard-moves. -/
theorem isHandleslides_plane : IsHandleslides ![(2 : ℂ)] beforeSlide afterSlide :=
  Relation.ReflTransGen.single isHandleslide_plane

/-- A family of one curve admits no handleslide, yet it is obtained from itself by handleslides,
and from nothing else: ⸤obtained by handleslides⸥ counts the empty sequence (a reading that asks
for at least one handleslide fails the first half) and nothing more (a reading that lets a lone
curve move fails the second).
See more: Peter Ozsváth and Zoltán Szabó, Holomorphic disks and topological invariants for closed
three-manifolds, §2.1, Definition 2.1, pdf pp. 5–6.
Catalogue: qt-def-heegaard-moves. -/
theorem isHandleslides_one_iff {S : Type*} [TopologicalSpace S] {k : ℕ} (w : Fin k → S)
    (γ γ' : Fin 1 → Set S) : IsHandleslides w γ γ' ↔ γ' = γ := by
  constructor
  · intro h
    cases h with
    | refl => rfl
    | tail _ hs => exact absurd hs (not_isHandleslide_of_one _ _)
  · rintro rfl
    exact Relation.ReflTransGen.refl

/-- A pointed handleslide is a handleslide: forgetting the basepoints (`k = 0`) keeps the move,
as a pointed Heegaard move is a Heegaard move.
See more: Peter Ozsváth and Zoltán Szabó, Holomorphic disks and topological invariants for closed
three-manifolds, §2.1, Definition 2.1, pdf pp. 5–6.
Catalogue: qt-def-heegaard-moves. -/
theorem IsHandleslides.forget {S : Type*} [TopologicalSpace S] {n k : ℕ} {w : Fin k → S}
    {γ γ' : Fin n → Set S} (h : IsHandleslides w γ γ') :
    IsHandleslides (![] : Fin 0 → S) γ γ' := by
  refine Relation.ReflTransGen.mono (fun a b hab => ?_) _ _ h
  obtain ⟨i, j, hij, hk, e, he, -, hd, τ, hτ⟩ := hab
  exact ⟨i, j, hij, hk, e, he, by simp, hd, τ, hτ⟩

/-- The concrete slide in the plane, with the basepoint forgotten: an unpointed handleslide.
See more: Peter Ozsváth and Zoltán Szabó, Holomorphic disks and topological invariants for closed
three-manifolds, §2.1, Definition 2.1, pdf pp. 5–6.
Catalogue: qt-def-heegaard-moves. -/
theorem isHandleslides_plane_unpointed :
    IsHandleslides (![] : Fin 0 → ℂ) beforeSlide afterSlide :=
  IsHandleslides.forget isHandleslides_plane

/-- Handleslides of a diagram in the plane: the α curves slide (`beforeSlide` to `afterSlide`)
while the β curves stay, and both families slide, where a handleslide move
`IsIsotopyOrHandleslide` of the pair slides one family only.
See more: Peter Ozsváth and Zoltán Szabó, Holomorphic disks and topological invariants for closed
three-manifolds, §2.1, Definition 2.1, pdf pp. 5–6.
Catalogue: qt-def-heegaard-moves. -/
theorem isDiagramHandleslides_plane :
    IsDiagramHandleslides ![(2 : ℂ)] beforeSlide beforeSlide afterSlide beforeSlide ∧
      IsDiagramHandleslides ![(2 : ℂ)] beforeSlide beforeSlide afterSlide afterSlide :=
  ⟨⟨isHandleslides_plane, Relation.ReflTransGen.refl⟩,
    ⟨isHandleslides_plane, isHandleslides_plane⟩⟩

/-- Handleslides of a diagram are reached by isotopies and handleslides: the α slides run
first, the β family kept, then the β slides, the new α family kept.
See more: Peter Ozsváth and Zoltán Szabó, Holomorphic disks and topological invariants for closed
three-manifolds, §2.1, Definition 2.1, pdf pp. 5–6.
Catalogue: qt-def-heegaard-moves. -/
theorem IsDiagramHandleslides.isIsotopiesAndHandleslides {S : Type*} [TopologicalSpace S]
    {n k : ℕ} {w : Fin k → S} {α β α' β' : Fin n → Set S}
    (h : IsDiagramHandleslides w α β α' β') : IsIsotopiesAndHandleslides w α β α' β' := by
  have hα := Relation.ReflTransGen.lift (fun a => (a, β))
    (p := fun p q : (Fin n → Set S) × (Fin n → Set S) =>
      IsIsotopyOrHandleslide w p.1 p.2 q.1 q.2)
    (fun a b hab => Or.inr (Or.inl ⟨hab, rfl⟩)) _ _ h.1
  have hβ := Relation.ReflTransGen.lift (fun b => (α', b))
    (p := fun p q : (Fin n → Set S) × (Fin n → Set S) =>
      IsIsotopyOrHandleslide w p.1 p.2 q.1 q.2)
    (fun a b hab => Or.inr (Or.inr ⟨rfl, hab⟩)) _ _ h.2
  exact hα.trans hβ

/-- In the plane with the basepoint `2`, both families of `beforeSlide` reach `afterSlide` by
isotopies and handleslides: two moves, a handleslide of α and then one of β.
See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
homologies, §2.1, pdf p. 3.
Catalogue: qt-def-isotopy-and-handleslide-of-a-pointed-heegaard-diagram. -/
theorem isIsotopiesAndHandleslides_plane :
    IsIsotopiesAndHandleslides ![(2 : ℂ)] beforeSlide beforeSlide afterSlide afterSlide :=
  IsDiagramHandleslides.isIsotopiesAndHandleslides isDiagramHandleslides_plane.2

/-- See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
homologies, §2.1, pdf p. 3.
Catalogue: qt-def-isotopy-and-handleslide-of-a-pointed-heegaard-diagram. -/
theorem isIsotopiesAndHandleslides_growing_back :
    IsIsotopiesAndHandleslides ![(0 : ℂ)] (fun i => roundCircle (radius i))
      (fun i => roundCircle (radius i)) (fun i => roundCircle (radius i))
      (fun i => roundCircle (radius i + 1)) ∧
    (fun i => roundCircle (radius i + 1)) ≠ fun i => roundCircle (radius i) := by
  have hb : IsCurveIsotopy ![(0 : ℂ)] (fun i => roundCircle (radius i + 1))
      (fun i => roundCircle (radius i)) := IsCurveIsotopy.symm isCurveIsotopy_growing
  refine ⟨Relation.ReflTransGen.tail (b := (fun i => roundCircle (radius i + 1),
    fun i => roundCircle (radius i + 1))) (Relation.ReflTransGen.single ?_)
    (Or.inl ⟨hb, IsCurveIsotopy.rfl_right isCurveIsotopy_growing⟩), fun h => ?_⟩
  · exact isIsotopyOrHandleslide_growing
  have hm : ((radius 0 + 1 : ℝ) : ℂ) * ((1 : Circle) : ℂ) ∈ roundCircle (radius 0 + 1) :=
    ⟨1, rfl⟩
  rw [congrFun h 0] at hm
  obtain ⟨θ, hθ⟩ := hm
  have hn := congrArg norm hθ
  simp only [norm_mul, Complex.norm_real, Circle.norm_coe, Circle.coe_one, mul_one,
    Real.norm_eq_abs] at hn
  norm_num [radius] at hn

/-- A chain of isotopies and handleslides in `Σ ∖ w` never puts a basepoint on a curve that
began off the basepoints, provided every curve begins off them: each move keeps the curves off
`w` (a reading that lets the moves cross a basepoint fails this).
See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
homologies, §2.1, pdf p. 3.
Catalogue: qt-def-isotopy-and-handleslide-of-a-pointed-heegaard-diagram. -/
theorem IsIsotopiesAndHandleslides.avoids {S : Type*} [TopologicalSpace S] {n k : ℕ}
    {w : Fin k → S} {α β α' β' : Fin n → Set S} (h : IsIsotopiesAndHandleslides w α β α' β')
    (hα : ∀ i m, w m ∉ α i) (hβ : ∀ i m, w m ∉ β i) :
    (∀ i m, w m ∉ α' i) ∧ ∀ i m, w m ∉ β' i := by
  have key : ∀ {γ γ' : Fin n → Set S}, (∀ i m, w m ∉ γ i) →
      (IsCurveIsotopy w γ γ' ∨ IsHandleslide w γ γ' ∨ γ' = γ) → ∀ i m, w m ∉ γ' i := by
    intro γ γ' hγ hm i m
    rcases hm with hi | hs | rfl
    · obtain ⟨H, -, hw, -, -, h1⟩ := hi
      rw [← h1 i]
      rintro ⟨θ, hθ⟩
      exact hw i (θ, 1) ⟨m, hθ.symm⟩
    · obtain ⟨-, j, -, hk, hnew, -⟩ := IsHandleslide.new_curve_avoids hs
      by_cases hij : i = j
      · subst hij; exact hnew m
      · rw [hk i hij]; exact hγ i m
    · exact hγ i m
  have H : ∀ q : (Fin n → Set S) × (Fin n → Set S), Relation.ReflTransGen
      (fun p q : (Fin n → Set S) × (Fin n → Set S) => IsIsotopyOrHandleslide w p.1 p.2 q.1 q.2)
      (α, β) q → (∀ i m, w m ∉ q.1 i) ∧ ∀ i m, w m ∉ q.2 i := by
    intro q hq
    induction hq with
    | refl => exact ⟨hα, hβ⟩
    | tail _ hm ih =>
      rcases hm with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact ⟨key ih.1 (Or.inl ha), key ih.2 (Or.inl hb)⟩
      · exact ⟨key ih.1 (Or.inr (Or.inl ha)), key ih.2 (Or.inr (Or.inr hb))⟩
      · exact ⟨key ih.1 (Or.inr (Or.inr ha)), key ih.2 (Or.inr (Or.inl hb))⟩
  exact H _ h

end HeegaardMove.Sanity
