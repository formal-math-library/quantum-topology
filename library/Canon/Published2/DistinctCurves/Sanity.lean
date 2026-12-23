/-
Tests for `Canon.Published2.DistinctCurves`.
-/
import Canon.Lemmas.Links2.Surface.StraightCurves
import Canon.Published2.CurveHomotopy.Sanity
import Canon.Published2.DistinctCurves
import Canon.Surface.CurveGraph.Sanity

/-!
# Tests for distinct curves in minimal position

* Straight curves of two different slopes on the torus are distinct, and so are two curves on a
  sphere with punctures that enclose different pairs of them.
* Two parallel curves on the torus are not distinct, nor is a family with a small circle, nor are
  three straight curves any two of which cross.  In the plane and in the plane without a point there
  is no family except the empty one.
* Disjoint essential curves no two of which are homotopic are distinct, and distinct curves are
  disjoint as soon as their geometric intersection numbers vanish.
* Subfamilies and images under homeomorphisms are distinct again.
-/

namespace Published2.CurvePosition.DistinctSanity

open CurveHomotopy Set Surface Topology

variable {X Y ι κ : Type*} [TopologicalSpace X] [TopologicalSpace Y] {c : ι → Set X}

/-! ### Examples -/

/-- A straight curve on the torus is not contractible. -/
theorem not_isContractibleCurve_torus_slope {p q : ℤ} (hpq : IsCoprime p q) :
    ¬ IsContractibleCurve (range fun z : Circle => (z ^ p, z ^ q)) := fun h =>
  Torus.not_nullhomotopic_slopeMap (by
      by_contra! h0
      exact not_isCoprime_zero_zero (h0.1 ▸ h0.2 ▸ hpq))
    (((isContractibleCurve_iff_forall_parametrisation _).1 h).2
      ⟨_, Torus.continuous_slopeMap p q⟩ (Torus.isEmbedding_slopeMap hpq) rfl)

/-- On a closed surface a curve is essential unless it is contractible. -/
theorem isEssentialCurve_of_compactSpace [CompactSpace X] {C : Set X} (hC : IsSimpleClosedCurve C)
    (h : ¬ IsContractibleCurve C) : IsEssentialCurve C :=
  ⟨hC, fun h' => h h'.isContractibleCurve, not_isPeripheralLoop_of_compactSpace C⟩

/-- **Example.**  Straight curves of two different slopes on the torus are distinct. -/
theorem areDistinct_torus_slopes {p q r s : ℤ} (hpq : IsCoprime p q) (hrs : IsCoprime r s)
    (hd : p * s - q * r ≠ 0) :
    AreDistinct ![range fun z : Circle => (z ^ p, z ^ q),
      range fun z : Circle => (z ^ r, z ^ s)] where
  toArePairwiseMinimal := arePairwiseMinimal_torus_slopes hpq hrs hd
  isEssentialCurve i := by
    refine isEssentialCurve_of_compactSpace
      ((arePairwiseMinimal_torus_slopes hpq hrs hd).isSimpleClosedCurve i) ?_
    fin_cases i
    exacts [not_isContractibleCurve_torus_slope hpq, not_isContractibleCurve_torus_slope hrs]
  exists_disjoint i j k hij hjk hik := by omega
  not_isHomotopic i j hij := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact not_isHomotopic_torus_slopes hpq hrs hd
    · exact mt .symm (not_isHomotopic_torus_slopes hpq hrs hd)
    · exact absurd rfl hij

/-- **Non-example.**  Two parallel circles of the torus are disjoint, in minimal position and not
contractible, but they are homotopic. -/
theorem not_areDistinct_parallel (s t : Circle) :
    ¬ AreDistinct ![{x : Circle × Circle | x.2 = s}, {x | x.2 = t}] := fun h =>
  h.not_isHomotopic 0 1 (by decide) (CurveHomotopySanity.isHomotopic_parallel s t)

/-- **Non-example.**  There is no nonempty family of distinct curves in the plane. -/
theorem isEmpty_of_areDistinct_plane {c : ι → Set ℂ} (h : AreDistinct c) : IsEmpty ι :=
  ⟨fun i => (h.isEssentialCurve i).2.1 (boundsDisk_complex_iff.2 (h.isSimpleClosedCurve i))⟩

/-- **Non-example.**  There is no nonempty family of distinct curves in the plane without a point:
the curves around the puncture are not essential. -/
theorem isEmpty_of_areDistinct_puncturedPlane {c : ι → Set {z : ℂ // z ≠ 0}} (h : AreDistinct c) :
    IsEmpty ι :=
  ⟨fun i => CurveGraphSanity.isEmpty_essentialCurveClass_puncturedPlane.false
    (EssentialCurveClass.mk _ (h.isEssentialCurve i))⟩

/-- **Non-example.**  A small circle on the torus is no member of a family of distinct curves. -/
theorem not_areDistinct_small_circle :
    ¬ AreDistinct fun _ : Unit =>
      (fun z : ℂ => (Circle.exp z.re, Circle.exp z.im)) '' Metric.sphere (0 : ℂ) 1 :=
  fun h => (h.isEssentialCurve ()).2.1 (boundsDisk_torus_iff.2 isContractibleCurve_torus_small_circle)

/-- **Non-example.**  The straight curves `y = 1`, `x = 1` and `y = -x` of the torus are pairwise in
minimal position (`arePairwiseMinimal_three_slopes`), but they cross in pairs. -/
theorem not_areDistinct_three_slopes :
    ¬ AreDistinct ![range fun z : Circle => (z, (1 : Circle)),
      range fun z : Circle => ((1 : Circle), z), range fun z : Circle => (z, -z)] := by
  intro h
  rcases h.exists_disjoint 0 1 2 (by decide) (by decide) (by decide) with h | h | h
  · exact disjoint_left.1 h ⟨1, rfl⟩ ⟨1, rfl⟩
  · exact disjoint_left.1 h ⟨-1, rfl⟩ ⟨1, rfl⟩
  · exact disjoint_left.1 h ⟨-1, rfl⟩ ⟨-1, by simp⟩

/-! ### Multicurves -/

/-- Disjoint essential simple closed curves that are pairwise not homotopic are distinct. -/
theorem areDistinct_of_disjoint (hc : ∀ i, IsEssentialCurve (c i))
    (hd : Pairwise fun i j => Disjoint (c i) (c j))
    (hh : Pairwise fun i j => ¬ IsHomotopic (c i) (c j)) : AreDistinct c where
  isSimpleClosedCurve i := (hc i).1
  crossAt i j hij x hx := absurd hx (disjoint_left.1 (hd hij) hx.1 ∘ And.right)
  inter_eq_empty i j k hij _ _ := by rw [(hd hij).inter_eq, empty_inter]
  inMinimalPosition i j hij := .of_disjoint (hc i).1 (hc j).1 (hd hij)
  isEssentialCurve := hc
  not_isHomotopic _ _ hij := hh hij
  exists_disjoint _ _ _ hij _ _ := .inl (hd hij)

/-- Distinct curves whose geometric intersection number is zero are disjoint. -/
theorem disjoint_of_geometricIntersection_eq_zero (h : AreDistinct c) {i j : ι} (hij : i ≠ j)
    (h0 : geometricIntersection (c i) (c j) = 0) : Disjoint (c i) (c j) := by
  rw [← (h.inMinimalPosition i j hij).encard_inter, encard_eq_zero] at h0
  exact disjoint_iff_inter_eq_empty.2 h0

/-- Different members of a family of distinct curves are different subsets of the surface. -/
theorem injective (h : AreDistinct c) : Function.Injective c := by
  intro i j hij
  by_contra hne
  exact h.not_isHomotopic i j hne
    (hij ▸ CurveHomotopySanity.isHomotopic_self_iff.2 (h.isSimpleClosedCurve i))

open CurveGraphSanity in
/-- The circles around two pairs of punctures of a sphere are not homotopic. -/
theorem not_isHomotopic_right_left :
    ¬ IsHomotopic (roundCurve 2 (3 / 2)) (roundCurve (-2) (3 / 2)) := by
  intro h
  have hi : Function.Injective rightLoop := fun z w h => by
    have h' := congrArg Subtype.val h
    exact Circle.ext (by simpa [rightLoop] using h')
  have hr : range rightLoop = roundCurve 2 (3 / 2) := by
    refine Subset.antisymm (range_subset_iff.2 fun z => mem_sphere_iff_norm.2
      (by simp [rightLoop, Circle.norm_coe])) fun x hx => ?_
    have hx : ‖(x : ℂ) - 2‖ = 3 / 2 := mem_sphere_iff_norm.1 hx
    refine ⟨⟨((x : ℂ) - 2) * (2 / 3), mem_sphere_zero_iff_norm.2 ?_⟩, Subtype.ext ?_⟩
    · rw [norm_mul, hx]
      norm_num
    · show 2 + 3 / 2 * (((x : ℂ) - 2) * (2 / 3)) = x
      ring
  obtain ⟨δ, -, hδ, hh⟩ := h.exists_homotopic
    (rightLoop.continuous.isClosedEmbedding hi).isEmbedding hr
  have hd := Circle.degree_eq_of_homotopic ((ContinuousMap.Homotopic.refl fromThree).comp hh)
  rw [degree_fromThree_rightLoop, degree_fromThree_left δ fun z => hδ ▸ mem_range_self z] at hd
  exact one_ne_zero hd

open CurveGraphSanity in
/-- **Example.**  On the sphere with five punctures the circles around two disjoint pairs of
punctures are distinct. -/
theorem areDistinct_right_left :
    AreDistinct ![roundCurve 2 (3 / 2), roundCurve (-2) (3 / 2)] := by
  refine areDistinct_of_disjoint (fun i => ?_) (fun i j hij => ?_) fun i j hij => ?_
  · fin_cases i
    exacts [isEssentialCurve_right_pair, isEssentialCurve_left (by norm_num) (by norm_num)]
  · fin_cases i <;> fin_cases j
    exacts [absurd rfl hij, disjoint_right_left, disjoint_right_left.symm, absurd rfl hij]
  · fin_cases i <;> fin_cases j
    exacts [absurd rfl hij, not_isHomotopic_right_left,
      mt .symm not_isHomotopic_right_left, absurd rfl hij]

/-! ### Operations -/

/-- A subfamily of a family of distinct curves. -/
theorem areDistinct_comp (h : AreDistinct c) {f : κ → ι} (hf : Function.Injective f) :
    AreDistinct (c ∘ f) where
  isSimpleClosedCurve _ := h.isSimpleClosedCurve _
  crossAt _ _ hij := h.crossAt _ _ (hf.ne hij)
  inter_eq_empty _ _ _ hij hjk hik := h.inter_eq_empty _ _ _ (hf.ne hij) (hf.ne hjk) (hf.ne hik)
  inMinimalPosition _ _ hij := h.inMinimalPosition _ _ (hf.ne hij)
  isEssentialCurve _ := h.isEssentialCurve _
  not_isHomotopic _ _ hij := h.not_isHomotopic _ _ (hf.ne hij)
  exists_disjoint _ _ _ hij hjk hik := h.exists_disjoint _ _ _ (hf.ne hij) (hf.ne hjk) (hf.ne hik)

/-- A homeomorphism carries distinct curves to distinct curves. -/
theorem areDistinct_image (e : X ≃ₜ Y) (h : AreDistinct c) : AreDistinct fun i => e '' c i where
  toArePairwiseMinimal := h.toArePairwiseMinimal.image e
  isEssentialCurve i := (h.isEssentialCurve i).image e
  not_isHomotopic i j hij hh := h.not_isHomotopic i j hij (by
    simpa only [← image_comp, e.symm_comp_self, image_id] using hh.image e.symm)
  exists_disjoint i j k hij hjk hik := by
    simpa only [disjoint_image_iff e.injective] using h.exists_disjoint i j k hij hjk hik

end Published2.CurvePosition.DistinctSanity
