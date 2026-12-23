/-
Tests of the bordism that a free involution gives.
-/
import Canon.Bordism.PositivePoint
import Canon.Bordism.Unoriented.Ends
import Canon.Bordism.Unoriented.Forget
import Canon.Lemmas.Bordism.SphereLagrangian
import Canon.Published2.FreeInvolution.NullBordism

/-!
# Tests of `Canon.Published2.FreeInvolution.NullBordism`

The boundary is `X`, the point `x` being the image of `(1, x)`.  The bordism is the mapping cylinder
of the quotient map of `X`: the cylinder `[0, 1] × X` in which the points `(0, x)` and `(0, ν x)`
are identified.  Every sphere is the boundary of such a bordism.
-/

namespace Published2.FreeInvolutionNullBordismSanity

open scoped Manifold ContDiff
open Set Unoriented.BordismB FreeInvolution

variable {m : ℕ} {X : ClosedManifold m} (ν : FreeInvolution X)

/-- The point `x` of `X` is the point of the boundary under `(1, x)`. -/
theorem outEnd_nullBordism (x : X.carrier) :
    ν.nullBordism.outEnd x = IntervalBundle.mk ν (⟨1, by simp⟩, x) := by
  refine congrArg (IntervalBundle.mk ν) (Prod.ext (Subtype.ext ?_) rfl)
  exact (BordismB.cylinderOutCollar_fst_eq_one_iff _).2 (by
    simp [Manifold.halfLineCoord, Manifold.halfLineMk])

/-- The point `ν x` of `X` is the point of the boundary under `(0, x)`. -/
theorem outEnd_toFun (x : X.carrier) :
    ν.nullBordism.outEnd (ν.toFun x) = IntervalBundle.mk ν (⟨0, by simp⟩, x) := by
  rw [outEnd_nullBordism]
  exact Eq.symm ((IntervalBundle.mk_eq_mk_iff ν).2 (Or.inr (Prod.ext (Subtype.ext (by simp)) rfl)))

/-- The bordism is the mapping cylinder of the quotient map of `X`: there is a continuous map from
`[0, 1] × X` onto it which identifies the points `(0, x)` and `(0, ν x)` and no others, and which is
the inclusion of the boundary on `{1} × X`. -/
theorem exists_mappingCylinder :
    ∃ c : Icc (0 : ℝ) 1 × X.carrier → ν.nullBordism.carrier, Continuous c ∧
      Function.Surjective c ∧ (∀ x, c (⟨1, by simp⟩, x) = ν.nullBordism.outEnd x) ∧
      ∀ p q, c p = c q ↔ q = p ∨ (p.1 : ℝ) = 0 ∧ (q.1 : ℝ) = 0 ∧ q.2 = ν.toFun p.2 := by
  let u (s : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 :=
    ⟨(1 + s) / 2, by linarith [s.2.1], by linarith [s.2.2]⟩
  have hu : Continuous u := by fun_prop
  refine ⟨fun p => IntervalBundle.mk ν (u p.1, p.2),
    continuous_quot_mk.comp (hu.prodMap continuous_id), fun z => ?_, fun x => ?_, fun p q => ?_⟩
  · obtain ⟨⟨t, x⟩, rfl⟩ := Quot.mk_surjective z
    rcases le_total (1 / 2 : ℝ) t with h | h
    · refine ⟨(⟨2 * t - 1, by linarith, by linarith [t.2.2]⟩, x), ?_⟩
      exact congrArg (IntervalBundle.mk ν) (Prod.ext (Subtype.ext (by simp [u])) rfl)
    · refine ⟨(⟨1 - 2 * t, by linarith, by linarith [t.2.1]⟩, ν.toFun x), ?_⟩
      refine ((IntervalBundle.mk_eq_mk_iff ν (p := (t, x))).2 (Or.inr ?_)).symm
      exact Prod.ext (Subtype.ext (by simp [u]; ring)) rfl
  · rw [outEnd_nullBordism]
    exact congrArg (IntervalBundle.mk ν) (Prod.ext (Subtype.ext (by simp [u])) rfl)
  · have h1 := p.1.2.1
    have h2 := q.1.2.1
    refine (IntervalBundle.mk_eq_mk_iff ν).trans ?_
    simp only [Prod.ext_iff, Subtype.ext_iff, u, unitInterval.coe_symm_eq]
    constructor
    · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
      · exact Or.inl ⟨by linarith, h'⟩
      · exact Or.inr ⟨by linarith, by linarith, h'⟩
    · rintro (⟨h, h'⟩ | ⟨h, h', h''⟩)
      · exact Or.inl ⟨by rw [h], h'⟩
      · exact Or.inr ⟨by rw [h, h']; norm_num, h''⟩

/-- A sphere is the boundary of the bordism which its antipodal map gives. -/
theorem exists_nullBordism_sphere (n : ℕ) :
    ∃ ν : FreeInvolution (BordismB.ClosedOrientedManifold.sphere n).forget,
      ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        ν.nullBordism.outEnd (-x) = IntervalBundle.mk ν (⟨0, by simp⟩, x) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨by simp⟩
  let ν : FreeInvolution (BordismB.ClosedOrientedManifold.sphere n).forget :=
    ⟨fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 => -x, contMDiff_neg_sphere,
      fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 => neg_neg x,
      fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 => fun h =>
        ne_neg_of_mem_unit_sphere ℝ x h.symm⟩
  exact ⟨ν, outEnd_toFun ν⟩

end Published2.FreeInvolutionNullBordismSanity
