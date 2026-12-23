import Canon.Lemmas.Links3.Polytope.DoubleDescription
import Canon.Published3.Convex.Flag
import Canon.Published3.Polytope.DoubleDescription

/-!
# Tests for double descriptions of polytopes

The points of a double description are the vertices of the polytope, and a polytope with its
vertices is a double description.  The incidences tell the vertices of every face.  The standard
simplex and the interval have double descriptions, a half-line has none.
-/

namespace Published3

namespace DoubleDescriptionSanity

open Set

variable {E ι J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : AffineSubspace ℝ E}
  {ℓ : ι → E →ᵃ[ℝ] ℝ} {v : J → E} {T : J → Set ι}

/-- Value. The unit interval is the set of the solutions of `0 ≤ x` and `0 ≤ 1 - x`. -/
theorem solutionSet_Icc :
    solutionSet (⊤ : AffineSubspace ℝ ℝ)
      ![AffineMap.id ℝ ℝ, AffineMap.const ℝ ℝ 1 - AffineMap.id ℝ ℝ] = Icc 0 1 := by
  ext x
  simp [solutionSet, Fin.forall_fin_two]

/-- Property. The points of a double description are the vertices of the polytope. -/
theorem extremePoints_eq [Finite ι] [Finite J] (h : IsDoubleDescription A ℓ v T) :
    (solutionSet A ℓ).extremePoints ℝ = range v :=
  extremePoints_solutionSet h

/-- Characterization. In a space of finite dimension a double description is the same as a bounded
set of solutions of finitely many inequalities with a list of its vertices and of their
incidences. -/
theorem isDoubleDescription_iff [FiniteDimensional ℝ E] [Finite ι] [Finite J] :
    IsDoubleDescription A ℓ v T ↔
      Bornology.IsBounded (solutionSet A ℓ) ∧ Function.Injective v ∧
        range v = (solutionSet A ℓ).extremePoints ℝ ∧ ∀ i j, i ∈ T j ↔ ℓ i (v j) = 0 := by
  refine ⟨fun h => ⟨?_, h.convexIndependent.injective, (extremePoints_eq h).symm, h.mem_iff⟩,
    fun ⟨hb, hi, hv, hT⟩ => ⟨?_, ?_, hT⟩⟩
  · rw [← h.convexHull_range]
    exact isBounded_convexHull.2 (finite_range v).isBounded
  · have : ProperSpace E := FiniteDimensional.proper ℝ E
    have hcl : IsClosed (solutionSet A ℓ) := by
      rw [solutionSet_eq_inter]
      exact A.closed_of_finiteDimensional.inter (isClosed_iInter fun i =>
        isClosed_Ici.preimage (AffineMap.continuous_of_finiteDimensional (ℓ i)))
    rw [hv]
    exact convexHull_extremePoints_of_finite (Metric.isCompact_of_isClosed_isBounded hcl hb)
      convex_solutionSet (hv ▸ finite_range v)
  · rw [← hi.convexIndependent_iff_set, hv]
    exact convex_solutionSet.convexIndependent_extremePoints

/-- Property. The vertices of the face on which the forms in `S` vanish are the vertices whose
incidences contain `S`. -/
theorem faceVertices_eq [Finite ι] [Finite J] (h : IsDoubleDescription A ℓ v T) (S : Set ι) :
    faceVertices A ℓ S = v '' {j | S ⊆ T j} :=
  faceVertices_eq_image h S

/-- Property. Every non-empty face of the polytope is the convex hull of the vertices whose
incidences contain some set. -/
theorem exists_eq_convexHull_faceVertices [FiniteDimensional ℝ E] [Finite ι] [Finite J]
    (h : IsDoubleDescription A ℓ v T) {F : Set E} {k : ℕ} (hF : IsFace (solutionSet A ℓ) k F) :
    ∃ S, F = convexHull ℝ (faceVertices A ℓ S) := by
  obtain ⟨hne, hexp, -⟩ := hF
  have hcP : IsCompact (solutionSet A ℓ) := by
    rw [← h.convexHull_range]
    exact (finite_range v).isCompact_convexHull ℝ
  have hV : (F.extremePoints ℝ).Finite := by
    refine (finite_range v).subset ?_
    rw [← extremePoints_eq h]
    exact hexp.isExtreme.extremePoints_subset_extremePoints
  have hc := hexp.isCompact hcP
  have hco := hexp.convex convex_solutionSet
  have hFS : F = {x | x ∈ solutionSet A ℓ ∧ ∀ i ∈ {i | ∀ x ∈ F, ℓ i x = 0}, ℓ i x = 0} := by
    refine Subset.antisymm (fun x hx => ⟨hexp.subset hx, fun i hi => hi x hx⟩) fun y hy => ?_
    exact tight_subset_of_isExtreme hexp.isExtreme (polytopeCentre_mem hc hco hne hV) hy.1.1
      hy.1.2 fun i hi => hy.2 i fun x hx =>
        eq_zero_of_polytopeCentre hc hco hne hV (fun x hx => (hexp.subset hx).2 i) hi hx
  refine ⟨{i | ∀ x ∈ F, ℓ i x = 0}, ?_⟩
  rw [faceVertices, ← hFS, convexHull_extremePoints_of_finite hc hco hV]

/-- The hyperplane of the vectors with coordinate sum `1`. -/
def sumOne (n : ℕ) : AffineSubspace ℝ (Fin n → ℝ) where
  carrier := {x | ∑ i, x i = 1}
  smul_vsub_vadd_mem' c x y z hx hy hz := by
    simp only [mem_ofPred_eq, vsub_eq_sub, vadd_eq_add, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib] at *
    rw [hx, hy, hz, sub_self, mul_zero, zero_add]

/-- The coordinates as affine forms. -/
def coordinate (n : ℕ) (i : Fin n) : (Fin n → ℝ) →ᵃ[ℝ] ℝ :=
  (LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).toAffineMap

/-- Example. The standard simplex in its hyperplane, with the coordinates as forms and the unit
vectors as vertices: at each vertex all other coordinates vanish. -/
theorem isDoubleDescription_stdSimplex (n : ℕ) :
    IsDoubleDescription (sumOne n) (coordinate n) (fun i => Pi.single i 1) fun i => {i}ᶜ := by
  refine ⟨?_, fun s j hj => ?_, fun i j => by simp [coordinate, Pi.single_apply]⟩
  · rw [convexHull_rangle_single_eq_stdSimplex]
    ext x
    exact and_comm
  · by_contra hjs
    have h : convexHull ℝ ((fun i => Pi.single i (1 : ℝ)) '' s) ⊆ {x : Fin n → ℝ | x j = 0} := by
      refine convexHull_min ?_ ((convex_singleton (0 : ℝ)).linear_preimage
        (LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j))
      rintro _ ⟨i, hi, rfl⟩
      exact Pi.single_eq_of_ne (fun e : j = i => hjs (e ▸ hi)) 1
    exact one_ne_zero ((Pi.single_eq_same j (1 : ℝ)).symm.trans (h hj))

/-- Value. In the simplex the vertices of the face on which the coordinates in `S` vanish are the
unit vectors outside `S`; in particular there are none if `S` contains all coordinates. -/
theorem faceVertices_stdSimplex (n : ℕ) (S : Set (Fin n)) :
    faceVertices (sumOne n) (coordinate n) S = (fun i => Pi.single i 1) '' Sᶜ := by
  rw [faceVertices_eq (isDoubleDescription_stdSimplex n)]
  congr 1
  ext j
  exact subset_compl_singleton_iff

/-- Example. The unit interval with its two end points. -/
theorem isDoubleDescription_Icc :
    IsDoubleDescription (⊤ : AffineSubspace ℝ ℝ)
      ![AffineMap.id ℝ ℝ, AffineMap.const ℝ ℝ 1 - AffineMap.id ℝ ℝ] ![0, 1] ![{0}, {1}] := by
  refine ⟨?_, fun s j hj => ?_, fun i j => by fin_cases i <;> fin_cases j <;> simp⟩
  · rw [solutionSet_Icc, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, union_empty,
      singleton_union, convexHull_pair, segment_eq_Icc zero_le_one]
  · by_contra hjs
    have h : convexHull ℝ (![(0 : ℝ), 1] '' s) ⊆ {![(0 : ℝ), 1] (1 - j)} := by
      refine convexHull_min ?_ (convex_singleton _)
      rintro _ ⟨i, hi, rfl⟩
      have hij : i ≠ j := fun e => hjs (e ▸ hi)
      fin_cases i <;> fin_cases j <;> simp_all
    have h1 := h hj
    fin_cases j <;> simp at h1

/-- Non-example. A half-line is not the convex hull of finitely many points. -/
theorem not_isDoubleDescription_Ici {J : Type*} [Finite J] (v : J → ℝ) (T : J → Set Unit) :
    ¬ IsDoubleDescription (⊤ : AffineSubspace ℝ ℝ) (fun _ => AffineMap.id ℝ ℝ) v T := by
  intro h
  have h1 := isBounded_convexHull.2 (finite_range v).isBounded
  rw [h.convexHull_range] at h1
  obtain ⟨C, hC⟩ := h1.exists_norm_le
  have h2 := hC (|C| + 1) ⟨AffineSubspace.mem_top ℝ ℝ _, fun _ => by simp; positivity⟩
  rw [Real.norm_of_nonneg (by positivity)] at h2
  linarith [le_abs_self C]

end DoubleDescriptionSanity

end Published3
