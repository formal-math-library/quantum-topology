import Canon.WRT.SO3Components
import Canon.WRT.SO3.Sanity
import Canon.Lemmas.WRT.SurgeryTransport
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Tests for the SO(3) invariant of manifolds with several components

For `WRT.IsSO3ValueOfComponents`:

* the pieces of a decomposition that gives a value are the connected components of the manifold,
  each of them once, and their connectedness follows from the other conditions;
* on a connected manifold the values are those of `WRT.IsSO3Value`, computed from surgery
  diagrams at the root of unity `exp(π i / r)`: the 3-sphere has the value
  `η_r = 2 sin(2π/r) / √r` and `S¹ × S²` the value `1`;
* the values are multiplicative under disjoint union: two 3-spheres, a manifold that no surgery
  on a link presents, have the value `η_r²`; the 3-sphere and `S¹ × S²` together have the value
  `η_r`; the lens space `L(4, 1)` together with its mirror image has the value `|w|²`, with `w`
  the value of the lens space;
* the orientation matters: at the level `5` the lens space `L(4, 1)` and its mirror image have
  values with imaginary parts of opposite signs;
* the empty manifold has the value `1` and no other;
* there is no value unless `r ≥ 3` is odd, and none on a manifold that is not compact.
-/

namespace WRT.SO3ComponentsSanity

open scoped Manifold ContDiff
open Set

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {oM : Manifold.Orientation I M} {r : ℕ} {z : ℂ}

/-- Open subsets that cover a space, no two of them meeting, are closed as well. -/
theorem isClopen_of_existsUnique_mem {k : ℕ} {U : Fin k → TopologicalSpace.Opens M}
    (hU : ∀ x : M, ∃! i, x ∈ U i) (i : Fin k) : IsClopen (U i : Set M) := by
  have hcompl : (U i : Set M)ᶜ = ⋃ j ∈ {j | j ≠ i}, (U j : Set M) := by
    ext y
    simp only [mem_compl_iff, SetLike.mem_coe, mem_iUnion, exists_prop]
    constructor
    · intro hy
      obtain ⟨j, hj, -⟩ := hU y
      exact ⟨j, fun hji => hy (hji ▸ hj), hj⟩
    · rintro ⟨j, hne, hj⟩ hy
      exact hne ((hU y).unique hj hy)
  exact ⟨⟨hcompl ▸ isOpen_biUnion fun j _ => (U j).2⟩, (U i).2⟩

/-- Non-example. There is a value only for odd `r ≥ 3`. -/
theorem odd_and_three_le_of_isSO3ValueOfComponents (h : IsSO3ValueOfComponents r M oM z) :
    Odd r ∧ 3 ≤ r :=
  ⟨h.1, h.2.1⟩

/-- Property. Open subsets that cover the manifold, no two of them meeting, each with a value
of the invariant computed from a surgery diagram, give the product of these values as a value of
the manifold: such subsets are connected, so this condition of the definition follows from the
others. -/
theorem isSO3ValueOfComponents_of_partition (hr : Odd r) (h3 : 3 ≤ r) {k : ℕ}
    {U : Fin k → TopologicalSpace.Opens M} {w : Fin k → ℂ} (hU : ∀ x : M, ∃! i, x ∈ U i)
    (hw : ∀ i, IsSO3Value r (U i) (oM.restrictOpens (U i)) (w i)) :
    IsSO3ValueOfComponents r M oM (∏ i, w i) :=
  ⟨hr, h3, k, U, w, fun i => isConnected_iff_connectedSpace.2 (hw i).connectedSpace, hU, hw, rfl⟩

/-- Property. The pieces of a decomposition that gives a value are the connected components of
the manifold: every connected component is one of the pieces, and no piece occurs twice.  So the
value is a product over the connected components. -/
theorem exists_eq_connectedComponent_of_isSO3ValueOfComponents
    (h : IsSO3ValueOfComponents r M oM z) :
    ∃ (k : ℕ) (U : Fin k → TopologicalSpace.Opens M) (w : Fin k → ℂ),
      (∀ x : M, ∃ i, (U i : Set M) = connectedComponent x) ∧ Function.Injective U ∧
        (∀ i, IsSO3Value r (U i) (oM.restrictOpens (U i)) (w i)) ∧ z = ∏ i, w i := by
  obtain ⟨-, -, k, U, w, hc, hU, hw, rfl⟩ := h
  refine ⟨k, U, w, fun x => ?_, fun i j hij => ?_, hw, rfl⟩
  · obtain ⟨i, hi, -⟩ := hU x
    exact ⟨i, Subset.antisymm ((hc i).isPreconnected.subset_connectedComponent hi)
      ((isClopen_of_existsUnique_mem hU i).connectedComponent_subset hi)⟩
  · obtain ⟨x, hx⟩ := (hc i).nonempty
    exact (hU x).unique hx (hij ▸ hx)

/-- Property. A manifold with a value has finitely many connected components. -/
theorem finite_connectedComponents_of_isSO3ValueOfComponents
    (h : IsSO3ValueOfComponents r M oM z) : Finite (ConnectedComponents M) := by
  obtain ⟨-, -, k, U, w, hc, hU, -, -⟩ := h
  refine Finite.of_surjective
    (fun i : Fin k => (((hc i).nonempty.some : M) : ConnectedComponents M)) fun c => ?_
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨i, hi, -⟩ := hU x
  exact ⟨i, ConnectedComponents.coe_eq_coe'.2
    ((hc i).isPreconnected.subset_connectedComponent hi (hc i).nonempty.some_mem)⟩

/-- Value. The empty manifold has the value `1`, and no other value, at every odd level
`r ≥ 3`. -/
theorem isSO3ValueOfComponents_iff_of_isEmpty [IsEmpty M] :
    IsSO3ValueOfComponents r M oM z ↔ Odd r ∧ 3 ≤ r ∧ z = 1 := by
  constructor
  · rintro ⟨hr, h3, k, U, w, hc, -, -, rfl⟩
    have hk : IsEmpty (Fin k) := ⟨fun i => by
      obtain ⟨x, -⟩ := (hc i).nonempty
      exact isEmptyElim x⟩
    exact ⟨hr, h3, Finset.prod_of_isEmpty _⟩
  · rintro ⟨hr, h3, rfl⟩
    exact ⟨hr, h3, 0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun x => isEmptyElim x,
      fun i => i.elim0, by simp⟩

/-- Property. A value of the invariant of a manifold presented by surgery is a value in the
sense of components: the manifold is its only component. -/
theorem isSO3ValueOfComponents_of_isSO3Value (h : IsSO3Value r M oM z) :
    IsSO3ValueOfComponents r M oM z := by
  have key := isSO3ValueOfComponents_of_partition (oM := oM) h.1 h.2.1
    (U := fun _ : Fin 1 => ⊤) (w := fun _ => z)
    (fun x => ⟨0, trivial, fun i _ => Subsingleton.elim _ _⟩) fun _ => h.restrictOpens ⊤ rfl
  simpa using key

/-- Property. On a connected manifold every value in the sense of components is a value computed
from a surgery diagram of the manifold. -/
theorem isSO3Value_of_isSO3ValueOfComponents [ConnectedSpace M] [IsManifold I ∞ M]
    (h : IsSO3ValueOfComponents r M oM z) : IsSO3Value r M oM z := by
  obtain ⟨-, -, k, U, w, hc, hU, hw, rfl⟩ := h
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  obtain ⟨i₀, hi₀, -⟩ := hU x₀
  have huniv : (U i₀ : Set M) = univ :=
    (isClopen_of_existsUnique_mem hU i₀).eq_univ ⟨x₀, hi₀⟩
  have hone : ∀ i, i = i₀ := fun i => by
    obtain ⟨x, hx⟩ := (hc i).nonempty
    have hx' : x ∈ U i₀ := by
      rw [← SetLike.mem_coe, huniv]
      exact mem_univ _
    exact (hU x).unique hx hx'
  rw [Fintype.prod_eq_single i₀ fun i hi => absurd (hone i) hi]
  exact (hw i₀).of_restrictOpens huniv

/-- Property. On a connected manifold the values in the sense of components are the values
computed from surgery diagrams of the manifold: there the notion is the one of the surgery
formula. -/
theorem isSO3ValueOfComponents_iff_isSO3Value [ConnectedSpace M] [IsManifold I ∞ M] :
    IsSO3ValueOfComponents r M oM z ↔ IsSO3Value r M oM z :=
  ⟨isSO3Value_of_isSO3ValueOfComponents, isSO3ValueOfComponents_of_isSO3Value⟩

/-- Example. A connected manifold presented by a surgery diagram `(D, f)` has the value computed
from the diagram at the root of unity `A = exp(π i / r)`. -/
theorem isSO3ValueOfComponents_of_isSurgeryDiagram (hr : Odd r) (h3 : 3 ≤ r) {D : Diagram.PD}
    {o : D.Orientation} {f : D.Component → ℤ} (h : IsSurgeryDiagram D o f M oM) :
    IsSO3ValueOfComponents r M oM (IsSO3Value.diagramValue r D o f) :=
  isSO3ValueOfComponents_of_isSO3Value ⟨hr, h3, D, o, f, h, rfl⟩

/-- Property. The values are multiplicative under disjoint union: the product of a value of `M`
and a value of `M'` is a value of `M ⊕ M'` with the sum orientation. -/
theorem isSO3ValueOfComponents_sum {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M']
    [IsManifold I 1 M'] [IsManifold I ∞ M] [IsManifold I ∞ M'] {oM' : Manifold.Orientation I M'}
    {z' : ℂ}
    (h : IsSO3ValueOfComponents r M oM z) (h' : IsSO3ValueOfComponents r M' oM' z') :
    IsSO3ValueOfComponents r (M ⊕ M') (oM.sum oM') (z * z') := by
  obtain ⟨hr, h3, k, U, w, -, hU, hw, rfl⟩ := h
  obtain ⟨-, -, k', U', w', -, hU', hw', rfl⟩ := h'
  let V : Fin (k + k') → TopologicalSpace.Opens (M ⊕ M') := Fin.addCases
    (fun i => ⟨Sum.inl '' (U i : Set M), isOpenMap_inl _ (U i).2⟩)
    (fun j => ⟨Sum.inr '' (U' j : Set M'), isOpenMap_inr _ (U' j).2⟩)
  have hVl : ∀ i, (V (Fin.castAdd k' i) : Set (M ⊕ M')) = Sum.inl '' (U i : Set M) := fun i => by
    simp only [V, Fin.addCases_left]
    rfl
  have hVr : ∀ j, (V (Fin.natAdd k j) : Set (M ⊕ M')) = Sum.inr '' (U' j : Set M') := fun j => by
    simp only [V, Fin.addCases_right]
    rfl
  have hmeml : ∀ (a : M) (i : Fin k), Sum.inl a ∈ V (Fin.castAdd k' i) ↔ a ∈ U i := fun a i => by
    rw [← SetLike.mem_coe, hVl]
    simp
  have hmemr : ∀ (a : M') (j : Fin k'), Sum.inr a ∈ V (Fin.natAdd k j) ↔ a ∈ U' j := fun a j => by
    rw [← SetLike.mem_coe, hVr]
    simp
  have hnotl : ∀ (a : M) (j : Fin k'), Sum.inl a ∉ V (Fin.natAdd k j) := fun a j => by
    rw [← SetLike.mem_coe, hVr]
    simp
  have hnotr : ∀ (a : M') (i : Fin k), Sum.inr a ∉ V (Fin.castAdd k' i) := fun a i => by
    rw [← SetLike.mem_coe, hVl]
    simp
  have hprod : (∏ i, w i) * ∏ j, w' j = ∏ i, (Fin.addCases w w' : Fin (k + k') → ℂ) i := by
    rw [Fin.prod_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right]
  rw [hprod]
  refine isSO3ValueOfComponents_of_partition (U := V) hr h3 ?_ ?_
  · rintro (a | a)
    · obtain ⟨i, hi, huniq⟩ := hU a
      refine ⟨Fin.castAdd k' i, (hmeml a i).2 hi, fun j => ?_⟩
      refine Fin.addCases (fun i' hi' => ?_) (fun j' hj' => ?_) j
      · rw [huniq i' ((hmeml a i').1 hi')]
      · exact absurd hj' (hnotl a j')
    · obtain ⟨j, hj, huniq⟩ := hU' a
      refine ⟨Fin.natAdd k j, (hmemr a j).2 hj, fun i => ?_⟩
      refine Fin.addCases (fun i' hi' => ?_) (fun j' hj' => ?_) i
      · exact absurd hi' (hnotr a i')
      · rw [huniq j' ((hmemr a j').1 hj')]
  · intro i
    refine Fin.addCases (fun i' => ?_) (fun j' => ?_) i
    · have hwl : Fin.addCases w w' (Fin.castAdd k' i') = w i' := Fin.addCases_left i'
      have key := (hw i').sum_inl oM' (hVl i')
      rw [← hwl] at key
      exact key
    · have hwr : Fin.addCases w w' (Fin.natAdd k j') = w' j' := Fin.addCases_right j'
      have key := (hw' j').sum_inr oM (hVr j')
      rw [← hwr] at key
      exact key

/-- Non-example. A manifold with a value is compact: it is a finite union of closed
manifolds. -/
theorem compactSpace_of_isSO3ValueOfComponents (h : IsSO3ValueOfComponents r M oM z) :
    CompactSpace M := by
  obtain ⟨-, -, k, U, w, -, hU, hw, -⟩ := h
  have hcover : (⋃ i, (U i : Set M)) = univ :=
    eq_univ_of_forall fun x => mem_iUnion.2 ⟨(hU x).exists.choose, (hU x).exists.choose_spec⟩
  refine ⟨hcover ▸ isCompact_iUnion fun i => ?_⟩
  have := (hw i).compactSpace
  exact isCompact_iff_compactSpace.2 this

/-- Value. The empty manifold has the value `1` at every odd level `r ≥ 3`. -/
theorem isSO3ValueOfComponents_one_of_isEmpty [IsEmpty M] (hr : Odd r) (h3 : 3 ≤ r) :
    IsSO3ValueOfComponents r M oM 1 :=
  isSO3ValueOfComponents_iff_of_isEmpty.2 ⟨hr, h3, rfl⟩

/-- Non-example. The empty manifold does not have the value `0`. -/
theorem not_isSO3ValueOfComponents_zero_of_isEmpty [IsEmpty M] :
    ¬ IsSO3ValueOfComponents r M oM 0 := fun h =>
  zero_ne_one (isSO3ValueOfComponents_iff_of_isEmpty.1 h).2.2

/-- Non-example. There is no value at the even level `4`. -/
theorem not_isSO3ValueOfComponents_four : ¬ IsSO3ValueOfComponents 4 M oM z := fun h =>
  absurd h.1 (by decide)

/-- Non-example. There is no value at the level `1`. -/
theorem not_isSO3ValueOfComponents_one : ¬ IsSO3ValueOfComponents 1 M oM z := fun h =>
  absurd h.2.1 (by decide)

end General

/-- Non-example. Euclidean 3-space has no value: it is not compact. -/
theorem not_isSO3ValueOfComponents_euclideanSpace (r : ℕ)
    (o : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (z : ℂ) :
    ¬ IsSO3ValueOfComponents r (EuclideanSpace ℝ (Fin 3)) o z := fun h =>
  have := compactSpace_of_isSO3ValueOfComponents h
  not_compactSpace_iff.2 (inferInstance : NoncompactSpace (EuclideanSpace ℝ (Fin 3))) this

/-- Value. The 3-sphere, with its orientation as the boundary of the 4-ball, has the value
`η_r = 2 sin(2π/r) / √r` at every odd level `r ≥ 3`. -/
theorem isSO3ValueOfComponents_sphere (r : ℕ) (hr : Odd r) (h3 : 3 ≤ r) :
    IsSO3ValueOfComponents r (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (Manifold.sphereOrientation 3)
      ((2 * Real.sin (2 * Real.pi / r) / Real.sqrt r : ℝ) : ℂ) :=
  isSO3ValueOfComponents_of_isSO3Value (SO3Sanity.isSO3Value_sphere r hr h3)

/-- Value. `S¹ × S²`, with any orientation, has the value `1` at every odd level `r ≥ 3`. -/
theorem isSO3ValueOfComponents_circle_prod_sphere (r : ℕ) (hr : Odd r) (h3 : 3 ≤ r)
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 2))
      (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    IsSO3ValueOfComponents r (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) o 1 :=
  isSO3ValueOfComponents_of_isSO3Value (SO3Sanity.isSO3Value_circle_prod_sphere r hr h3 o)

/-- Value. The disjoint union of two 3-spheres has the value `η_r²`, with
`η_r = 2 sin(2π/r) / √r`, at every odd level `r ≥ 3`. -/
theorem isSO3ValueOfComponents_two_spheres (r : ℕ) (hr : Odd r) (h3 : 3 ≤ r) :
    IsSO3ValueOfComponents r
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊕
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      ((Manifold.sphereOrientation 3).sum (Manifold.sphereOrientation 3))
      (((2 * Real.sin (2 * Real.pi / r) / Real.sqrt r : ℝ) : ℂ) ^ 2) := by
  rw [pow_two]
  exact isSO3ValueOfComponents_sum (isSO3ValueOfComponents_sphere r hr h3)
    (isSO3ValueOfComponents_sphere r hr h3)

/-- Non-example. The disjoint union of two 3-spheres is not presented by surgery on a link in
the 3-sphere, so it has no value in the sense of `WRT.IsSO3Value`: the extension to several
components is needed for it. -/
theorem not_isSO3Value_two_spheres (r : ℕ) (z : ℂ) :
    ¬ IsSO3Value r
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊕
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      ((Manifold.sphereOrientation 3).sum (Manifold.sphereOrientation 3)) z := by
  intro h
  have hconn := h.connectedSpace
  have hx : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 4)) ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by simp
  obtain ⟨p, -, ⟨a, rfl⟩, b, hb⟩ := hconn.toPreconnectedSpace.isPreconnected_univ
    (range Sum.inl) (range Sum.inr) isOpen_range_inl isOpen_range_inr
    (by intro p _; cases p <;> simp) ⟨Sum.inl ⟨_, hx⟩, by simp⟩ ⟨Sum.inr ⟨_, hx⟩, by simp⟩
  exact Sum.inr_ne_inl hb

/-- Value. The empty open subset of Euclidean 3-space, a closed 3-manifold without points, has
the value `1` at the level `5`. -/
theorem isSO3ValueOfComponents_bot_five
    (o : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
    IsSO3ValueOfComponents 5 (⊥ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)))
      (o.restrictOpens ⊥) 1 :=
  have : IsEmpty (⊥ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))) := ⟨fun x => x.2⟩
  isSO3ValueOfComponents_one_of_isEmpty ⟨2, rfl⟩ (by norm_num)

/-- Non-example. The empty open subset of Euclidean 3-space does not have the value `0` at the
level `3`. -/
theorem not_isSO3ValueOfComponents_bot_three_zero
    (o : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
    ¬ IsSO3ValueOfComponents 3 (⊥ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)))
      (o.restrictOpens ⊥) 0 :=
  have : IsEmpty (⊥ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))) := ⟨fun x => x.2⟩
  not_isSO3ValueOfComponents_zero_of_isEmpty

/-- Non-example. The empty open subset of Euclidean 3-space has no value at the even level
`4`. -/
theorem not_isSO3ValueOfComponents_bot_four
    (o : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (z : ℂ) :
    ¬ IsSO3ValueOfComponents 4 (⊥ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)))
      (o.restrictOpens ⊥) z :=
  not_isSO3ValueOfComponents_four

/-! ### A closed manifold together with its mirror image -/

section Lens

open Manifold3 Complex

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.fact_finrank_euclideanSpace_four Quaternion.connectedSpace_sphere

/-- The number that the surgery formula gives for the unknot with framing `-p` is the complex
conjugate of the one for the unknot with framing `p`. -/
theorem conj_unknotValue (r : ℕ) (p : ℤ) :
    starRingEnd ℂ
        (2 / r * cexp (-(Int.sign p : ℂ) * (-3 / r - (r + 1) / 4) * Real.pi * I) *
          ∑ n ∈ Finset.range (r - 1), (Real.sin (2 * (n + 1) * Real.pi / r) : ℂ) ^ 2 *
            (-cexp (Real.pi * I / r)) ^ (p * ((n : ℤ) ^ 2 + 2 * n))) =
      2 / r * cexp (-(Int.sign (-p) : ℂ) * (-3 / r - (r + 1) / 4) * Real.pi * I) *
        ∑ n ∈ Finset.range (r - 1), (Real.sin (2 * (n + 1) * Real.pi / r) : ℂ) ^ 2 *
          (-cexp (Real.pi * I / r)) ^ (-p * ((n : ℤ) ^ 2 + 2 * n)) := by
  have hexp : starRingEnd ℂ (cexp (Real.pi * I / r)) = (cexp (Real.pi * I / r))⁻¹ := by
    rw [← Complex.exp_conj, ← Complex.exp_neg]
    congr 1
    simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.conj_natCast]
    ring
  simp only [map_mul, map_div₀, map_sum, map_pow, map_zpow₀, map_neg, Complex.conj_ofReal,
    Complex.conj_natCast, map_ofNat, hexp]
  congr 1
  · congr 1
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, map_neg, map_sub, map_div₀, map_add, map_one, map_ofNat,
      Complex.conj_ofReal, Complex.conj_I, Complex.conj_natCast, map_intCast,
      Int.sign_neg, Int.cast_neg]
    ring
  · refine Finset.sum_congr rfl fun n _ => ?_
    congr 1
    rw [← inv_neg, inv_zpow', neg_mul]

/-- Value. The lens space `L(4, 1)` together with its mirror image, the disjoint union of the
lens space with the orientation that comes from the 3-sphere and the lens space with the
opposite orientation, has the value `|w|²` at every odd level `r ≥ 3`, where `w` is the value of
the surgery formula for the unknot with framing `-4`: the value of the first component. -/
theorem isSO3ValueOfComponents_lens_sum_neg (r : ℕ) (hr : Odd r) (h3 : 3 ≤ r) :
    IsSO3ValueOfComponents r
      (SphereQuotient Quaternion.quarterSubgroup ⊕ SphereQuotient Quaternion.quarterSubgroup)
      ((SphereQuotient.orientation Quaternion.quarterSubgroup).sum
        (-SphereQuotient.orientation Quaternion.quarterSubgroup))
      ((Complex.normSq
        (2 / r * cexp (-(Int.sign (-4) : ℂ) * (-3 / r - (r + 1) / 4) * Real.pi * I) *
          ∑ n ∈ Finset.range (r - 1), (Real.sin (2 * (n + 1) * Real.pi / r) : ℂ) ^ 2 *
            (-cexp (Real.pi * I / r)) ^ (-4 * ((n : ℤ) ^ 2 + 2 * n))) : ℝ) : ℂ) := by
  rw [← Complex.mul_conj, conj_unknotValue r (-4)]
  exact isSO3ValueOfComponents_sum
    (isSO3ValueOfComponents_of_isSO3Value (SO3Sanity.isSO3Value_lens r hr h3))
    (isSO3ValueOfComponents_of_isSO3Value (SO3Sanity.isSO3Value_lens_neg r hr h3))

/-- Values on a chiral manifold. At the level `5` the lens space `L(4, 1)` has, with the
orientation that comes from the 3-sphere, a value with negative imaginary part, and with the
opposite orientation a value with positive imaginary part: the components carry the orientation
of the manifold, not the opposite one. -/
theorem isSO3ValueOfComponents_five_lens_and_neg :
    ∃ z z' : ℂ,
      IsSO3ValueOfComponents 5 (SphereQuotient Quaternion.quarterSubgroup)
        (SphereQuotient.orientation Quaternion.quarterSubgroup) z ∧
      IsSO3ValueOfComponents 5 (SphereQuotient Quaternion.quarterSubgroup)
        (-SphereQuotient.orientation Quaternion.quarterSubgroup) z' ∧
      z.im < 0 ∧ 0 < z'.im := by
  obtain ⟨z, z', hz, hz', h⟩ := SO3Sanity.isSO3Value_five_lens_and_neg
  exact ⟨z, z', isSO3ValueOfComponents_of_isSO3Value hz, isSO3ValueOfComponents_of_isSO3Value hz',
    h⟩

end Lens

end WRT.SO3ComponentsSanity
