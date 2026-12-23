/-
Tests for transversal sections of a vector field.
-/
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold.SpinHalfPlane
import Canon.Manifold.OrientedBoundary
import Canon.Published2.VectorField.TransversalSection

/-!
# Transversal sections of a vector field: tests

A transversal section has codimension one, and the field followed by a frame of the section is a
frame of the manifold. So the orientation of a positive section is determined; it changes with the
direction of the field. The unit sphere, with its standard orientation, is a positive transversal
section of the radial field; with the reversed orientation it is not, and no constant field is
transversal to it. The oriented boundary of a manifold is a positive section of every outward field
that is transversal to it.
-/

namespace Published2.VectorField.TransversalSectionSanity

open Manifold Module Metric
open scoped Manifold ContDiff

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  {κ : S → M} {v : ∀ x : M, TangentSpace J x}

/-- A transversal section has codimension one. -/
theorem finrank_add_one [Nonempty S] [FiniteDimensional ℝ E'] (h : IsTransversalSection I J κ v) :
    finrank ℝ E + 1 = finrank ℝ E' := by
  obtain ⟨x⟩ := ‹Nonempty S›
  have : FiniteDimensional ℝ (TangentSpace J (κ x)) := ‹FiniteDimensional ℝ E'›
  have h1 := Submodule.finrank_add_eq_of_isCompl (h.isCompl x)
  rwa [LinearMap.finrank_range_of_inj (h.injective_mfderiv x),
    finrank_span_singleton (h.ne_zero x)] at h1

/-- The field followed by a frame of the section is a frame of the manifold. -/
theorem exists_basis (h : IsTransversalSection I J κ v) (hd : finrank ℝ E + 1 = finrank ℝ E')
    (x : S) (b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x)) :
    ∃ c : Basis (Fin (finrank ℝ E')) ℝ (TangentSpace J (κ x)), c (Fin.cast hd 0) = v (κ x) ∧
      ∀ i : Fin (finrank ℝ E), c (Fin.cast hd i.succ) = mfderiv I J κ x (b i) := by
  have hli : LinearIndependent ℝ (Fin.cons (v (κ x)) fun i => mfderiv I J κ x (b i) :
      Fin (finrank ℝ E + 1) → TangentSpace J (κ x)) := by
    refine linearIndependent_finCons.2 ⟨?_, fun hv => h.ne_zero x ?_⟩
    · exact b.linearIndependent.map' (mfderiv I J κ x).toLinearMap
        (LinearMap.ker_eq_bot.2 (h.injective_mfderiv x))
    · have h1 : v (κ x) ∈ LinearMap.range (mfderiv I J κ x).toLinearMap :=
        Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact ⟨b i, rfl⟩) hv
      exact (Submodule.disjoint_def.1 (h.isCompl x).disjoint) _ h1
        (Submodule.mem_span_singleton_self _)
  have hcard : Fintype.card (Fin (finrank ℝ E + 1)) = finrank ℝ (TangentSpace J (κ x)) := by
    rw [Fintype.card_fin]
    exact hd
  let c := (basisOfLinearIndependentOfCardEqFinrank hli hcard).reindex (finCongr hd)
  have hc : ∀ i, c (Fin.cast hd i) = (Fin.cons (v (κ x)) fun i => mfderiv I J κ x (b i) :
      Fin (finrank ℝ E + 1) → TangentSpace J (κ x)) i := fun i => by
    simp [c]
  exact ⟨c, hc 0, fun i => hc i.succ⟩

variable [IsManifold I 1 S] [IsManifold J 1 M] {oS oS' : Manifold.Orientation I S}
  {oM : Manifold.Orientation J M}

/-- The orientation of the section is determined by the field and the manifold. -/
theorem eq_of_isPositiveSection [FiniteDimensional ℝ E] (h : IsPositiveSection oS κ v oM)
    (h' : IsPositiveSection oS' κ v oM) : oS = oS' := by
  refine Manifold.Orientation.ext fun x => ?_
  obtain ⟨hd, h1⟩ := h.orientation_eq_iff
  obtain ⟨_, h2⟩ := h'.orientation_eq_iff
  let b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x) := Module.finBasis ℝ E
  obtain ⟨c, hc0, hci⟩ := exists_basis h.toIsTransversalSection hd x b
  have h3 := (h1 x b c hc0 hci).trans (h2 x b c hc0 hci).symm
  by_cases hb : b.orientation = oS.toFun x
  · rw [← hb, h3.1 hb]
  · rw [(b.orientation_ne_iff_eq_neg _).1 (Ne.symm hb),
      (b.orientation_ne_iff_eq_neg _).1 (Ne.symm fun hb' => hb (h3.2 hb'))]

/-- The reversed field crosses the section with the reversed orientation in the positive
direction. -/
theorem isPositiveSection_neg (h : IsPositiveSection oS κ v oM) :
    IsPositiveSection (-oS) κ (fun x => -v x) oM := by
  obtain ⟨hd, h1⟩ := h.orientation_eq_iff
  refine ⟨⟨h.contMDiff, h.injective_mfderiv, fun x => neg_ne_zero.2 (h.ne_zero x), fun x => ?_⟩,
    hd, fun x b c hc0 hci => ?_⟩
  · rw [← Set.neg_singleton, Submodule.span_neg]
    exact h.isCompl x
  · have hne : ∀ i : Fin (finrank ℝ E), Fin.cast hd i.succ ≠ Fin.cast hd 0 := fun i hi =>
      Fin.succ_ne_zero i (Fin.cast_injective hd hi)
    have h2 := h1 x b (c.unitsSMul (Function.update 1 (Fin.cast hd 0) (-1)))
      (by simp [Basis.unitsSMul_apply, hc0])
      (fun i => by simp [Basis.unitsSMul_apply, hne i, hci])
    rw [Basis.orientation_neg_single] at h2
    have hb : b.orientation = -oS.toFun x ↔ ¬ b.orientation = oS.toFun x := by
      rw [← ne_eq, ne_comm, b.orientation_ne_iff_eq_neg]
      exact ⟨fun h => h ▸ (Orientation.neg_neg_eq _).symm, fun h => h ▸ (Orientation.neg_neg_eq _).symm⟩
    have hc : ¬ -c.orientation = oM.toFun (κ x) ↔ c.orientation = oM.toFun (κ x) := by
      rcases c.orientation_eq_or_eq_neg (oM.toFun (κ x)) with hc | hc <;> rw [hc] <;>
        simp [Module.Ray.ne_neg_self, (Module.Ray.ne_neg_self _).symm]
    exact hb.trans ((not_congr h2).trans hc)

/-- The oriented boundary of a manifold is a positive section of every outward field that is
transversal to it. -/
theorem isPositiveSection_of_isBoundary (h : oS.IsBoundary κ oM)
    (ht : IsTransversalSection I J κ v) (hv : ∀ x, IsOutwardPointing J (κ x) (v (κ x))) :
    IsPositiveSection oS κ v oM := by
  obtain ⟨-, -, -, -, hd, hor⟩ := h
  exact ⟨ht, hd, fun x b c hc0 hci => hor x b c (hc0 ▸ hv x) hci⟩

end General

/-- Example: the unit sphere, with its standard orientation, is a positive transversal section of
the radial field of `ℝⁿ⁺¹`. -/
theorem isPositiveSection_sphere (n : ℕ) :
    IsPositiveSection (J := 𝓡 (n + 1)) (sphereOrientation n)
      (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1)))
      (fun x => (x : EuclideanSpace ℝ (Fin (n + 1)))) (Manifold.Orientation.euclidean (n + 1)) := by
  have := Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n + 1))
  refine ⟨⟨contMDiff_coe_sphere, fun x => injective_mvfderiv_subtypeVal_sphere x,
    fun x h => ?_, fun x => ?_⟩, by simp, fun x b c h0 hi => ?_⟩
  · have h1 := norm_eq_of_mem_sphere x
    rw [show (x : EuclideanSpace ℝ (Fin (n + 1))) = 0 from h, norm_zero] at h1
    exact zero_ne_one h1
  · have h1 := (Submodule.isCompl_orthogonal
      (K := Submodule.span ℝ {(x : EuclideanSpace ℝ (Fin (n + 1)))})).symm
    rw [← range_mvfderiv_subtypeVal (n := n) x] at h1
    exact h1
  · rw [basis_orientation_eq_sphereOrientation_iff]
    refine Iff.trans ?_ (orientation_eq_euclidean_iff c x.1).symm
    rw [Basis.det_apply]
    refine iff_of_eq (congrArg (fun A : Matrix _ _ ℝ => 0 < A.det) ?_)
    ext i j
    rw [Basis.toMatrix_apply, Matrix.of_apply]
    refine Fin.cases ?_ (fun j => ?_) j
    · exact congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) => v i) h0.symm
    · exact congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) => v i)
        (hi (finCongr finrank_euclideanSpace_fin.symm j)).symm

/-- Non-example: with the reversed orientation the unit sphere is not a positive section of the
radial field. -/
theorem not_isPositiveSection_neg_sphere (n : ℕ) :
    ¬ IsPositiveSection (J := 𝓡 (n + 1)) (-sphereOrientation n)
      (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1)))
      (fun x => (x : EuclideanSpace ℝ (Fin (n + 1)))) (Manifold.Orientation.euclidean (n + 1)) :=
  fun h => by
    have h1 := congrArg (fun o => o.toFun ⟨EuclideanSpace.single 0 1, by simp⟩)
      (eq_of_isPositiveSection (isPositiveSection_sphere n) h)
    exact Module.Ray.ne_neg_self _ h1

/-- Non-example: no constant field is transversal to the unit sphere of dimension at least one. -/
theorem not_isTransversalSection_sphere {n : ℕ} (hn : n ≠ 0) (w : EuclideanSpace ℝ (Fin (n + 1))) :
    ¬ IsTransversalSection (𝓡 n) (𝓡 (n + 1))
      (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1)))
      (fun _ => w) := fun h => by
  have := Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n + 1))
  obtain ⟨x, hx⟩ : ∃ x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      inner ℝ (x : EuclideanSpace ℝ (Fin (n + 1))) w = 0 := by
    have h1 : (Submodule.span ℝ {w})ᗮ ≠ ⊥ := fun h0 => by
      have h1 := (Submodule.span ℝ {w}).finrank_add_finrank_orthogonal
      have h2 := finrank_span_le_card (R := ℝ) ({w} : Set (EuclideanSpace ℝ (Fin (n + 1))))
      rw [h0, finrank_bot, finrank_euclideanSpace_fin] at h1
      rw [Set.toFinset_singleton, Finset.card_singleton] at h2
      omega
    obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h1
    refine ⟨⟨‖y‖⁻¹ • y, by simp [norm_smul, hy0]⟩, ?_⟩
    rw [inner_smul_left, Submodule.mem_orthogonal_singleton_iff_inner_left.1 hy, mul_zero]
  have h1 : w ∈ (Submodule.span ℝ {(x : EuclideanSpace ℝ (Fin (n + 1)))})ᗮ :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.2 hx
  rw [← range_mvfderiv_subtypeVal (n := n) x] at h1
  exact h.ne_zero x ((Submodule.disjoint_def.1 (h.isCompl x).disjoint) _ h1
    (Submodule.mem_span_singleton_self _))

end Published2.VectorField.TransversalSectionSanity
