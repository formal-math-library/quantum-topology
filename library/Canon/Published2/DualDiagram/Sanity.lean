/-
Tests for the dual of a pointed Heegaard diagram.
-/
import Canon.FloerAnalysis.Moves
import Canon.Lemmas.FloerAnalysis.Diagram.TorusCircles
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold3.HeegaardCode
import Canon.Lemmas.Surface.TorusType
import Canon.Published2.DualDiagram

/-!
# Tests for the dual of a pointed Heegaard diagram

The dual of a diagram of an oriented three-manifold is a diagram of the manifold with the opposite
orientation.  The dual of the dual is the given diagram, no diagram is its own dual, and a diagram
and its dual have the same generators.  Example: a meridian and a longitude of the torus.
-/

namespace Published2.DualDiagram.Sanity

open Set
open scoped Manifold ContDiff

variable (D : FloerAnalysis.PointedDiagram)

/-- The dual of the dual is the diagram itself. -/
theorem dualDiagram_dualDiagram : dualDiagram (dualDiagram D) = D :=
  rfl

/-- No diagram is its own dual: a lower circle is never an upper circle. -/
theorem dualDiagram_ne : dualDiagram D ≠ D := by
  intro h
  have h₁ : D.upper = D.lower := eq_of_heq (congr_arg_heq FloerAnalysis.PointedDiagram.lower h)
  have h₂ := D.transverse ⟨0, D.d_pos⟩ ⟨0, D.d_pos⟩ 1 1 (by rw [h₁])
  rw [h₁, Complex.mul_im, Complex.conj_re, Complex.conj_im] at h₂
  exact h₂ (by ring)

/-- A diagram and its dual have the same generators. -/
theorem generators :
    HeegaardFloer.torus (range ∘ (dualDiagram D).lower) ∩
        HeegaardFloer.torus (range ∘ (dualDiagram D).upper) =
      HeegaardFloer.torus (range ∘ D.lower) ∩ HeegaardFloer.torus (range ∘ D.upper) :=
  inter_comm _ _

/-! ### An example -/

section Example

open FloerAnalysis HeegaardFloer TorusCircles

/-- The numbers `-1` and `1` of the circle differ. -/
theorem neg_one_ne_one : (-1 : Circle) ≠ 1 := fun e => by
  have := congrArg Subtype.val e
  norm_num at this

/-- Example. The diagram of genus one of the three-sphere: a meridian and a longitude of the torus,
and a basepoint off them. -/
@[reducible] noncomputable def sphereDiagram : FloerAnalysis.PointedDiagram where
  genus := 1
  k := 1
  d := 1
  d_add_one := rfl
  d_pos := one_pos
  Surface := AngleTorus
  riemannSurface := { toIsManifold := inferInstance, toT2Space := inferInstance }
  nonemptySurface := ⟨AngleTorus.mk 1 1⟩
  isOfType := Surface.isOfType_torus
  lower := meridianCurve 1
  upper := longitudeCurve 1
  w := fun _ => AngleTorus.mk (-1) (-1)
  lower_isSmoothEmbedding := isSmoothEmbedding_meridianCurve 1
  upper_isSmoothEmbedding := isSmoothEmbedding_longitudeCurve 1
  lower_disjoint := fun i j e => absurd (Subsingleton.elim i j) e
  upper_disjoint := fun i j e => absurd (Subsingleton.elim i j) e
  transverse := fun i j s t _ => velocity_cross 1 1 i j s t
  w_injective := fun m n _ => Subsingleton.elim m n
  w_notMem := fun _ e => neg_one_ne_one (e.elim mem_meridian.1 mem_longitude.1)
  lower_component := fun _ hp => ⟨0, mem_compl_meridian neg_one_ne_one
    (fun e => hp (mem_meridian.2 e)), fun _ _ => Subsingleton.elim _ _⟩
  upper_component := fun _ hp => ⟨0, mem_compl_longitude neg_one_ne_one
    (fun e => hp (mem_longitude.2 e)), fun _ _ => Subsingleton.elim _ _⟩

/-- In the dual of this diagram the longitude is the lower circle and the meridian the upper one. -/
theorem dualDiagram_sphereDiagram :
    (dualDiagram sphereDiagram).lower = longitudeCurve 1 ∧
      (dualDiagram sphereDiagram).upper = meridianCurve 1 :=
  ⟨rfl, rfl⟩

end Example

/-! ### The manifold of the dual diagram -/

section Manifold

variable {M : Type*} [TopologicalSpace M]

/-- A chart in which two curves cross, turned by a quarter. -/
theorem exists_isCrossingChart_swap {S A B : Set M} {p : M}
    (h : ∃ c, Manifold3.IsCrossingChart S A B p c) : ∃ c, Manifold3.IsCrossingChart S B A p c := by
  obtain ⟨c, h₁, h₂, h₃⟩ := h
  let e : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ Complex.I Complex.I_ne_zero
  have he (z : ℂ) : e.symm z = -Complex.I * z := by
    rw [Homeomorph.symm_apply_eq]
    change z = Complex.I * (-Complex.I * z)
    rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
  refine ⟨c.transHomeomorph e, ?_, ?_, fun z hz => ?_⟩
  · ext z
    simp [h₁, he]
  · simpa [he] using h₂
  · have h₄ := h₃ (-Complex.I * z) (by simpa using hz)
    have h₅ : (c.transHomeomorph e).symm z = c.symm (-Complex.I * z) := by
      simp [he]
    rw [h₅]
    constructor
    · rw [h₄.2]
      simp
    · rw [h₄.1]
      simp

variable [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- If `D` is a diagram of the oriented three-manifold `M`, then its dual is a diagram of `M` with
the opposite orientation. -/
theorem isDiagramOf_dualDiagram {o : Manifold.Orientation (𝓡 3) M} (h : D.IsDiagramOf o) :
    (dualDiagram D).IsDiagramOf (-o) := by
  obtain ⟨H₁, H₂, ι, hp, hc, hl, hu, hx⟩ := h
  have hs : Manifold3.IsHeegaardSplitting D.genus H₂ H₁ :=
    ⟨by rw [union_comm, hp.isHeegaardSplitting.union_eq_univ],
      hp.isHeegaardSplitting.exists_homeomorph_snd, hp.isHeegaardSplitting.exists_homeomorph_fst⟩
  refine ⟨H₂, H₁, ι, ?_, ?_, hu, hl, fun i j s t h => ?_⟩
  · exact
      { isHeegaardSplitting := hs
        lower_isEmbedding := hp.upper_isEmbedding
        upper_isEmbedding := hp.lower_isEmbedding
        lower_subset := fun i => (hp.upper_subset i).trans (inter_comm _ _).subset
        upper_subset := fun i => (hp.lower_subset i).trans (inter_comm _ _).subset
        lower_disjoint := hp.upper_disjoint
        upper_disjoint := hp.lower_disjoint
        lower_bounds := hp.upper_bounds
        upper_bounds := hp.lower_bounds
        transverse := fun p h => by
          rw [inter_comm H₂]
          exact exists_isCrossingChart_swap (hp.transverse p h.symm)
        basepoint_pos := hp.basepoint_pos
        basepoint_injective := hp.basepoint_injective
        basepoint_mem := fun i => by
          rw [inter_comm H₂, union_comm]
          exact hp.basepoint_mem i
        lower_component := fun x h => by
          rw [inter_comm H₂] at h ⊢
          exact hp.upper_component x h
        upper_component := fun x h => by
          rw [inter_comm H₂] at h ⊢
          exact hp.lower_component x h }
  · refine ⟨hs, hc.isEmbedding, hc.contMDiff, hc.injective_mfderiv, ?_, ?_⟩
    · exact hc.range_eq.trans (inter_comm _ _)
    · intro c c' s t ε h₁ h₂ h₃
      have h₄ := h₃.neg_orientation.symm
      rw [Manifold.Orientation.neg_neg] at h₄
      have h₅ (a b : ℂ) : (((-ε : ℤˣ) : ℤ) : ℝ) * (starRingEnd ℂ a * b).im =
          ((ε : ℤ) : ℝ) * (starRingEnd ℂ b * a).im := by
        simp only [Units.val_neg, Int.cast_neg, Complex.mul_im, Complex.conj_re, Complex.conj_im]
        ring
      exact (hc.frame c' c t s (-ε) h₂ h₁ h₄).trans_eq (h₅ _ _)
  · obtain ⟨ε, h₁⟩ := hx j i t s h.symm
    exact ⟨-ε, h₁.neg_orientation.symm⟩

end Manifold

end Published2.DualDiagram.Sanity
