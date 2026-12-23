/-
Tests for positive Dehn twists.
-/
import Canon.Surface.PositiveDehnTwist
import Canon.Surface.DehnTwist.Sanity

/-!
# Tests for `Surface.IsPositiveDehnTwist`

* The torus `Circle × Circle` with its product orientation: the mapping class of
  `(z, w) ↦ (z * w⁻¹, w)`, with matrix rows `(1, -1)` and `(0, 1)`, is the positive Dehn twist
  about every circle `Circle × {w₀}` (`isPositiveDehnTwist_torus`,
  `slDiffeo_twistMatrix_inv_apply`), and the class of `(z, w) ↦ (z, z * w)`, with matrix rows
  `(1, 0)` and `(1, 1)`, is the positive Dehn twist about every circle `{z₀} × Circle`
  (`isPositiveDehnTwist_torus_snd`).
* The action on homology, which fixes the handedness: if the class of a matrix `A` is a positive
  Dehn twist about `Circle × {1}`, of class `(1, 0)`, or about `{1} × Circle`, of class `(0, 1)`,
  then `A γ = γ + #(γ, c) • c` for every `γ = (p, q)`, where `#((p, q), (r, s)) = p s - q r` is
  the algebraic intersection number of the torus
  (`mulVec_eq_add_intersection_smul_of_isPositiveDehnTwist_torus`,
  `mulVec_eq_add_intersection_smul_of_isPositiveDehnTwist_torus_snd`); and among the classes of
  matrices the positive twists about these two circles are those of the two matrices above and
  no others (`isPositiveDehnTwist_torus_modHom_iff`, `isPositiveDehnTwist_torus_snd_modHom_iff`).
* Non-examples: the right-handed twist, the trivial class and the square of the positive twist
  are not positive Dehn twists about `Circle × {1}`, and the positive twist about `Circle × {1}`
  is not one about `{1} × Circle` (`not_isPositiveDehnTwist_torus_twistMatrix`,
  `not_isPositiveDehnTwist_torus_one`, `not_isPositiveDehnTwist_torus_sq`,
  `not_isPositiveDehnTwist_torus_snd_twistMatrix_inv`); the empty set, a point and a set through
  a marked point are not curves of positive Dehn twists.
* The two twists: a class is a positive Dehn twist exactly when its inverse is a right-handed
  one, and the inverse of a positive Dehn twist, a negative Dehn twist, is a right-handed one
  (`isPositiveDehnTwist_iff_isDehnTwist_inv`, `isDehnTwist_iff_isPositiveDehnTwist_inv`).
* The annulus with the orientation of the plane: if an embedded band reverses the product
  orientation of `Circle × [0, 1]`, the class of the diffeomorphism which is
  `(z, t) ↦ (z * exp (2 π i ρ(t)), t)` on the band and the identity elsewhere is a positive Dehn
  twist about the core circle (`isPositiveDehnTwist_of_reversed_band`); every
  orientation-preserving band carries one too (`exists_isPositiveDehnTwist_of_annulus`).
* First properties: the curve is a simple closed curve off the marked points; conjugation by a
  diffeomorphism `g` gives the positive twist about `g(c)`; the positive twists about two circles
  of the torus that cross once satisfy the braid relation and do not commute; the positive twist
  of the torus has infinite order.
-/

namespace Surface.PositiveDehnTwistSanity

open scoped Manifold ContDiff
open Set Topology Surface.TorusShear Surface.DehnTwistSanity

/-! ### The two twists -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {o : Manifold.Orientation I S} {P : Set S} {c : Set S} {φ : Mod o P}

/-- A mapping class is a positive Dehn twist about `c` exactly when its inverse is a
right-handed Dehn twist about `c`. -/
theorem isPositiveDehnTwist_iff_isDehnTwist_inv :
    IsPositiveDehnTwist o P c φ ↔ IsDehnTwist o P c φ⁻¹ :=
  Iff.rfl

/-- The negative Dehn twists, the inverses of the positive ones, are the right-handed Dehn
twists. -/
theorem isDehnTwist_iff_isPositiveDehnTwist_inv :
    IsDehnTwist o P c φ ↔ IsPositiveDehnTwist o P c φ⁻¹ := by
  rw [isPositiveDehnTwist_iff_isDehnTwist_inv, inv_inv]

/-- The curve of a positive Dehn twist is a simple closed curve. -/
theorem isSimpleClosedCurve_of_isPositiveDehnTwist (h : IsPositiveDehnTwist o P c φ) :
    IsSimpleClosedCurve c :=
  isSimpleClosedCurve_of_isDehnTwist h

/-- The curve of a positive Dehn twist misses the marked points. -/
theorem disjoint_of_isPositiveDehnTwist (h : IsPositiveDehnTwist o P c φ) : Disjoint c P :=
  disjoint_of_isDehnTwist h

/-- Non-example: the empty set is not the curve of a positive Dehn twist. -/
theorem not_isPositiveDehnTwist_empty (φ : Mod o P) : ¬ IsPositiveDehnTwist o P ∅ φ :=
  not_isDehnTwist_empty φ⁻¹

/-- Non-example: a single point is not the curve of a positive Dehn twist. -/
theorem not_isPositiveDehnTwist_singleton (x : S) (φ : Mod o P) :
    ¬ IsPositiveDehnTwist o P {x} φ :=
  not_isDehnTwist_singleton x φ⁻¹

/-- Non-example: a set through a marked point is not the curve of a positive Dehn twist. -/
theorem not_isPositiveDehnTwist_of_mem {x : S} (hx : x ∈ c) (hxP : x ∈ P) (φ : Mod o P) :
    ¬ IsPositiveDehnTwist o P c φ :=
  not_isDehnTwist_of_mem hx hxP φ⁻¹

/-- Naturality: a diffeomorphism `g` of the marked surface carries the positive Dehn twist about
`c` to the positive Dehn twist about `g '' c`, by conjugation, `D_{g(c)} = g D_c g⁻¹`. -/
theorem isPositiveDehnTwist_conj (h : IsPositiveDehnTwist o P c φ) (g : diffeoGroup o P) :
    IsPositiveDehnTwist o P ((g : S ≃ₜ S) '' c)
      ((QuotientGroup.mk g : Mod o P) * φ * (QuotientGroup.mk g : Mod o P)⁻¹) := by
  have h1 := isDehnTwist_conj h g
  rw [isPositiveDehnTwist_iff_isDehnTwist_inv]
  convert h1 using 1
  group

/-- Existence: every orientation-preserving smoothly embedded closed annulus which misses the
marked points carries a positive Dehn twist about its core circle. -/
theorem exists_isPositiveDehnTwist_of_annulus {e : Circle × Icc (0 : ℝ) 1 → S}
    (he : IsEmbedding e) (hsm : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) I ∞ e)
    (hor : (circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o e)
    (hP : Disjoint (range e) P) :
    ∃ φ : Mod o P, IsPositiveDehnTwist o P (e '' {p | (p.2 : ℝ) = 1 / 2}) φ := by
  obtain ⟨ψ, hψ⟩ := exists_isDehnTwist_of_annulus he hsm hor hP
  exact ⟨ψ⁻¹, isDehnTwist_iff_isPositiveDehnTwist_inv.1 hψ⟩

/-- The annulus with the orientation of the plane.  Let `e` be a smooth embedding of the band
`Circle × [0, 1]` off the marked points which reverses the product orientation of the band, the
angle first; in the plane the band `(z, s) ↦ (1 + s) z` is of this kind.  Then the class of a
diffeomorphism `f` which is `(z, t) ↦ (z * exp (2 π i ρ(t)), t)` on the band and the identity
elsewhere is a positive Dehn twist about the core circle. -/
theorem isPositiveDehnTwist_of_reversed_band {e : Circle × Icc (0 : ℝ) 1 → S} {f : S ≃ₜ S}
    (hf : f ∈ diffeoGroup o P) (hf' : f ∈ diffeoGroup (-o) P) (he : IsEmbedding e)
    (hsm : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) I ∞ e)
    (hor : (circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves (-o) e)
    (hP : Disjoint (range e) P) (hfe : ∀ p, f (e p) = e (AnnulusTwist.twist 1 p))
    (hfo : ∀ x, x ∉ range e → f x = x) :
    IsPositiveDehnTwist o P (e '' {p | (p.2 : ℝ) = 1 / 2})
      (QuotientGroup.mk ⟨f, hf⟩ : Mod o P) :=
  isDehnTwist_inv_of_isDehnTwist_neg hf hf'
    ⟨e, ⟨f, hf'⟩, he, hsm, hor, hP, rfl, hfe, hfo, rfl⟩

end General

/-! ### The torus -/

/-- The inverse of the linear shear in coordinates: `(z, w) ↦ (z * w⁻¹, w)`. -/
theorem slDiffeo_twistMatrix_inv_apply (x : Circle × Circle) :
    (Torus.slDiffeo torusOrientation Torus.twistMatrix⁻¹ :
      Circle × Circle ≃ₜ Circle × Circle) x = (x.1 * x.2⁻¹, x.2) := by
  have h : Torus.twistMatrix⁻¹ = shearMatrix (-1) := by decide
  rw [h, slDiffeo_shearMatrix_apply]
  simp

/-- The torus value.  On the torus `Circle × Circle` with its product orientation, the mapping
class of `(z, w) ↦ (z * w⁻¹, w)`, with matrix rows `(1, -1)` and `(0, 1)`, is the positive Dehn
twist about each circle `Circle × {w₀}`. -/
theorem isPositiveDehnTwist_torus (w₀ : Circle) :
    IsPositiveDehnTwist torusOrientation (∅ : Set (Circle × Circle))
      (range fun z : Circle => (z, w₀)) (Torus.modHom torusOrientation Torus.twistMatrix⁻¹) := by
  rw [isPositiveDehnTwist_iff_isDehnTwist_inv, ← map_inv, inv_inv]
  exact isDehnTwist_torus w₀

/-- The positive Dehn twist about a circle `{z₀} × Circle` of the torus is the mapping class of
`(z, w) ↦ (z, z * w)`, with matrix rows `(1, 0)` and `(1, 1)`. -/
theorem isPositiveDehnTwist_torus_snd (z₀ : Circle) :
    IsPositiveDehnTwist torusOrientation (∅ : Set (Circle × Circle))
      (range fun w : Circle => (z₀, w)) (Torus.modHom torusOrientation (shearMatrixSnd 1)) := by
  have h : (shearMatrixSnd 1)⁻¹ = shearMatrixSnd (-1) := by decide
  rw [isPositiveDehnTwist_iff_isDehnTwist_inv, ← map_inv, h]
  exact isDehnTwist_torus_snd z₀

/-- Among the mapping classes of matrices, the positive Dehn twist about `Circle × {1}` is the
class of the matrix with rows `(1, -1)` and `(0, 1)` and no other. -/
theorem isPositiveDehnTwist_torus_modHom_iff (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    IsPositiveDehnTwist torusOrientation (∅ : Set (Circle × Circle))
        (range fun z : Circle => (z, (1 : Circle))) (Torus.modHom torusOrientation A) ↔
      A = Torus.twistMatrix⁻¹ := by
  rw [isPositiveDehnTwist_iff_isDehnTwist_inv, ← map_inv, isDehnTwist_torus_modHom_iff,
    inv_eq_iff_eq_inv]

/-- Among the mapping classes of matrices, the positive Dehn twist about `{1} × Circle` is the
class of the matrix with rows `(1, 0)` and `(1, 1)` and no other. -/
theorem isPositiveDehnTwist_torus_snd_modHom_iff (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    IsPositiveDehnTwist torusOrientation (∅ : Set (Circle × Circle))
        (range fun w : Circle => ((1 : Circle), w)) (Torus.modHom torusOrientation A) ↔
      A = shearMatrixSnd 1 := by
  have h : (shearMatrixSnd (-1))⁻¹ = shearMatrixSnd 1 := by decide
  rw [isPositiveDehnTwist_iff_isDehnTwist_inv, ← map_inv, isDehnTwist_torus_snd_modHom_iff,
    inv_eq_iff_eq_inv, h]

/-- The action on homology of the positive Dehn twist about `c = Circle × {1}`, whose class is
`(1, 0)`: a matrix whose mapping class is this twist sends every class `γ = (p, q)` to
`γ + #(γ, c) • c`, where `#((p, q), (r, s)) = p s - q r`, the determinant with rows `γ` and `c`,
is the algebraic intersection number of the torus. -/
theorem mulVec_eq_add_intersection_smul_of_isPositiveDehnTwist_torus
    (A : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (h : IsPositiveDehnTwist torusOrientation (∅ : Set (Circle × Circle))
      (range fun z : Circle => (z, (1 : Circle))) (Torus.modHom torusOrientation A)) (p q : ℤ) :
    A.1.mulVec ![p, q] = ![p, q] + Matrix.det !![p, q; 1, 0] • ![1, 0] := by
  rw [(isPositiveDehnTwist_torus_modHom_iff A).1 h]
  have h1 : (Torus.twistMatrix⁻¹).1 = !![1, -1; 0, 1] := by decide
  rw [h1]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]

/-- The action on homology of the positive Dehn twist about `c = {1} × Circle`, whose class is
`(0, 1)`: a matrix whose mapping class is this twist sends every class `γ = (p, q)` to
`γ + #(γ, c) • c`, with the same algebraic intersection number. -/
theorem mulVec_eq_add_intersection_smul_of_isPositiveDehnTwist_torus_snd
    (A : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (h : IsPositiveDehnTwist torusOrientation (∅ : Set (Circle × Circle))
      (range fun w : Circle => ((1 : Circle), w)) (Torus.modHom torusOrientation A)) (p q : ℤ) :
    A.1.mulVec ![p, q] = ![p, q] + Matrix.det !![p, q; 0, 1] • ![0, 1] := by
  rw [(isPositiveDehnTwist_torus_snd_modHom_iff A).1 h]
  have h1 : (shearMatrixSnd 1).1 = !![1, 0; 1, 1] := rfl
  rw [h1]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]
  ring

/-- Non-example (handedness): the right-handed twist about `Circle × {1}`, the class of
`(z, w) ↦ (z * w, w)`, is not a positive Dehn twist about this circle. -/
theorem not_isPositiveDehnTwist_torus_twistMatrix :
    ¬ IsPositiveDehnTwist torusOrientation (∅ : Set (Circle × Circle))
      (range fun z : Circle => (z, (1 : Circle)))
      (Torus.modHom torusOrientation Torus.twistMatrix) :=
  not_isDehnTwist_torus_inv

/-- Non-example: the trivial mapping class of the torus is not a positive Dehn twist about
`Circle × {1}`. -/
theorem not_isPositiveDehnTwist_torus_one :
    ¬ IsPositiveDehnTwist torusOrientation (∅ : Set (Circle × Circle))
      (range fun z : Circle => (z, (1 : Circle))) 1 := by
  rw [isPositiveDehnTwist_iff_isDehnTwist_inv, inv_one]
  exact not_isDehnTwist_torus_one

/-- Non-example (number of turns): the square of the positive Dehn twist about `Circle × {1}`
is not a positive Dehn twist about this circle. -/
theorem not_isPositiveDehnTwist_torus_sq :
    ¬ IsPositiveDehnTwist torusOrientation (∅ : Set (Circle × Circle))
      (range fun z : Circle => (z, (1 : Circle)))
      (Torus.modHom torusOrientation Torus.twistMatrix⁻¹ ^ 2) := by
  rw [← map_pow, isPositiveDehnTwist_torus_modHom_iff]
  decide

/-- Non-example (the curve matters): the positive Dehn twist about `Circle × {1}` is not a
positive Dehn twist about `{1} × Circle`. -/
theorem not_isPositiveDehnTwist_torus_snd_twistMatrix_inv :
    ¬ IsPositiveDehnTwist torusOrientation (∅ : Set (Circle × Circle))
      (range fun w : Circle => ((1 : Circle), w))
      (Torus.modHom torusOrientation Torus.twistMatrix⁻¹) := by
  rw [isPositiveDehnTwist_torus_snd_modHom_iff]
  decide

/-- The positive Dehn twist of the torus has infinite order. -/
theorem exists_isPositiveDehnTwist_torus_not_isOfFinOrder (w₀ : Circle) :
    ∃ φ : Mod torusOrientation (∅ : Set (Circle × Circle)),
      IsPositiveDehnTwist torusOrientation ∅ (range fun z : Circle => (z, w₀)) φ ∧
        ¬ IsOfFinOrder φ := by
  obtain ⟨ψ, hψ, hord⟩ := exists_isDehnTwist_torus_not_isOfFinOrder w₀
  exact ⟨ψ⁻¹, isDehnTwist_iff_isPositiveDehnTwist_inv.1 hψ, fun h => hord (by simpa using h.inv)⟩

/-- The braid relation: the positive Dehn twists `α` about `Circle × {1}` and `β` about
`{1} × Circle`, two curves of the torus which cross once, satisfy `α β α = β α β`, and they do
not commute. -/
theorem exists_isPositiveDehnTwist_torus_braid :
    ∃ α β : Mod torusOrientation (∅ : Set (Circle × Circle)),
      IsPositiveDehnTwist torusOrientation ∅ (range fun z : Circle => (z, (1 : Circle))) α ∧
      IsPositiveDehnTwist torusOrientation ∅ (range fun w : Circle => ((1 : Circle), w)) β ∧
      α * β * α = β * α * β ∧ α * β ≠ β * α := by
  refine ⟨_, _, isPositiveDehnTwist_torus 1, isPositiveDehnTwist_torus_snd 1, ?_, ?_⟩
  · rw [← map_mul, ← map_mul, ← map_mul, ← map_mul]
    exact congrArg _ (by decide)
  · rw [← map_mul, ← map_mul]
    intro h
    exact absurd (Torus.modHom_injective torusOrientation h) (by decide)

end Surface.PositiveDehnTwistSanity
