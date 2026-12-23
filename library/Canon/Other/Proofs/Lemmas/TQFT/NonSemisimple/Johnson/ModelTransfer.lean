import Canon.Other.Proofs.Lemmas.Manifold.Surface.PairPoints
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.Coordinates
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.Model.Surface
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.SurfaceType
import Canon.Other.Proofs.TQFT.NonSemisimple.DecoratedSurface

/-!
# A decorated surface with a bounding pair in the place of the model

A connected decorated surface with a bounding pair is carried to the model surface so that the
bands go to given bands round the two discs of the model, each point with its vector, turned round
at a negative point, to a given crossing point with its vector, and the base point to one of two
given spots, one on either side. Followed by the inclusion of the model this is a parametrisation
of the level in the sphere as the outgoing boundary of the sublevel.

## Main results

* `Canon.JohnsonModel.exists_transfer`: the diffeomorphism.
* `Canon.JohnsonModel.contMDiff_param_comp`, `Canon.JohnsonModel.range_param_comp`,
  `Canon.JohnsonModel.outward_comp` and the other properties of the composed parametrisation.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon.JohnsonModel

open HandlebodyProfile (Surface)

variable {r : ℕ} [r.AtLeastTwo] {S : DecoratedSurface r} {g h : ℕ}

/-- A connected decorated surface with a bounding pair is carried to the model surface: bands to
bands on the middle strips, points with their vectors, up to the signs, to given points with
vectors on the corresponding side, the base point to a spot. -/
theorem exists_transfer (hS : IsSurfaceOfType g 0 S.surface.carrier)
    {a b : ℝ × ℝ → S.surface.carrier}
    (hab : IsBoundingPair S.surface.orientation S.points h a b)
    (ha : Disjoint (range a) (range S.basePoint)) (hb : Disjoint (range b) (range S.basePoint))
    {W : Set S.surface.carrier} (hW : IsPairSide h a b W) {P : Set (Surface g)}
    {am bm : ℝ × ℝ → Surface g} (hm : IsBoundingPair (surface g).orientation P h am bm)
    {Wm : Set (Surface g)} (hWm : IsPairSide h am bm Wm)
    (xm : Fin S.numPoints → TangentBundle (𝓡 2) (Surface g))
    (hx : ∀ i, ((xm i).2 : EuclideanSpace ℝ (Fin 2)) ≠ 0)
    (hinj : Injective fun i => (xm i).proj) (hoff : ∀ i, (xm i).proj ∉ range am ∪ range bm)
    (hside : ∀ i, (S.point i).proj ∈ W ↔ (xm i).proj ∈ Wm)
    (spot : Bool → Surface g) (hspot : ∀ β, spot β ∈ Wm ↔ β = true)
    (hspotoff : ∀ β, spot β ∉ range am ∪ range bm) (hspotne : ∀ β i, spot β ≠ (xm i).proj) :
    ∃ φ : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Surface g,
      IsOrientationPreserving S.surface.orientation (surface g).orientation φ ∧ φ '' W = Wm ∧
      (∀ x, ∀ s ∈ Icc (-(1 / 2) : ℝ) (1 / 2),
        φ (a (x, s)) = am (x, s) ∧ φ (b (x, s)) = bm (x, s)) ∧
      (∀ i, φ (S.point i).proj = (xm i).proj ∧
        differential (𝓡 2) (𝓡 2) φ (S.point i).proj
          ((if S.sign i then (1 : ℝ) else -1) • (S.point i).2) = (xm i).2) ∧
      ∀ j, ∃ β, φ (S.basePoint j) = spot β := by
  classical
  have := hS.connectedSpace
  have hsub : Subsingleton (Fin S.numComponents) :=
    ⟨fun j j' => S.bijective_component.1 (Subsingleton.elim _ _)⟩
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀ : e₀ ≠ 0 := by simp [e₀]
  let side : S.surface.carrier → Bool := fun y => decide (y ∈ W)
  let v : Fin S.numPoints ⊕ Fin S.numComponents → TangentBundle (𝓡 2) S.surface.carrier :=
    Sum.elim (fun i => ⟨(S.point i).proj, (if S.sign i then (1 : ℝ) else -1) • (S.point i).2⟩)
      fun j => ⟨S.basePoint j, e₀⟩
  let v' : Fin S.numPoints ⊕ Fin S.numComponents → TangentBundle (𝓡 2) (Surface g) :=
    Sum.elim xm fun j => ⟨spot (side (S.basePoint j)), e₀⟩
  have hv : ∀ k, ((v k).2 : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
    rintro (i | j)
    · show (if S.sign i then (1 : ℝ) else -1) • ((S.point i).2 : EuclideanSpace ℝ (Fin 2)) ≠ 0
      exact smul_ne_zero (by split_ifs <;> norm_num) (S.vector_ne_zero i)
    · exact he₀
  have hv' : ∀ k, ((v' k).2 : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
    rintro (i | j)
    exacts [hx i, he₀]
  have hinjv : Injective fun k => (v k).proj := by
    rintro (i | j) (i' | j') e
    · exact congrArg _ (S.injective_point e)
    · exact absurd e (S.point_ne_basePoint i j')
    · exact absurd e.symm (S.point_ne_basePoint i' j)
    · exact congrArg _ (Subsingleton.elim j j')
  have hinjv' : Injective fun k => (v' k).proj := by
    rintro (i | j) (i' | j') e
    · exact congrArg _ (hinj e)
    · exact absurd (Eq.symm e) (hspotne _ i)
    · exact absurd e (hspotne _ i')
    · exact congrArg _ (Subsingleton.elim j j')
  have hoffv : ∀ k, (v k).proj ∉ range a ∪ range b := by
    rintro (i | j) (h' | h')
    exacts [disjoint_left.1 hab.disjoint_left_marked h' ⟨i, rfl⟩,
      disjoint_left.1 hab.disjoint_right_marked h' ⟨i, rfl⟩,
      disjoint_left.1 ha h' ⟨j, rfl⟩, disjoint_left.1 hb h' ⟨j, rfl⟩]
  have hoffv' : ∀ k, (v' k).proj ∉ range am ∪ range bm := by
    rintro (i | j)
    exacts [hoff i, hspotoff _]
  have hsidev : ∀ k, (v k).proj ∈ W ↔ (v' k).proj ∈ Wm := by
    rintro (i | j)
    · exact hside i
    · exact Iff.trans (by simp [v, side]) (hspot _).symm
  obtain ⟨φ, hφ, hφW, hφa, hφb, hφv⟩ := hab.exists_diffeomorph hS (S' := surface g)
    (StandardSurface.isSurfaceOfType g) hm hW hWm
    v v' hv hv' hinjv hinjv' hoffv hoffv' hsidev (1 / 2)
  refine ⟨φ, hφ, hφW, fun x s hs => ⟨hφa _ (abs_le.2 hs), hφb _ (abs_le.2 hs)⟩, fun i => ?_,
    fun j => ⟨side (S.basePoint j), congrArg Bundle.TotalSpace.proj (hφv (.inr j))⟩⟩
  have e := hφv (.inl i)
  refine ⟨congrArg Bundle.TotalSpace.proj e, ?_⟩
  exact (congrArg (fun p : TangentBundle (𝓡 2) (Surface g) =>
    (p.2 : EuclideanSpace ℝ (Fin 2))) e :)

variable (φ : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Surface g)

/-- The transferred parametrisation is smooth. -/
theorem contMDiff_param_comp : ContMDiff (𝓡 2) (𝓡 3) ∞ (param g ∘ φ) :=
  (contMDiff_param g).comp φ.contMDiff

/-- The transferred parametrisation is injective. -/
theorem injective_param_comp : Injective (param g ∘ φ) := (injective_param g).comp φ.injective

/-- The differential of the transferred parametrisation. -/
theorem differential_param_comp (y : S.surface.carrier) (v : EuclideanSpace ℝ (Fin 2)) :
    differential (𝓡 2) (𝓡 3) (param g ∘ φ) y v =
      differential (𝓡 2) (𝓡 3) (param g) (φ y) (differential (𝓡 2) (𝓡 2) φ y v) := by
  rw [differential_comp ((contMDiff_param g).mdifferentiableAt (by simp))
    (φ.mdifferentiable (by simp) y)]
  rfl

/-- The transferred parametrisation is an immersion. -/
theorem injective_differential_param_comp (y : S.surface.carrier) :
    Injective (differential (𝓡 2) (𝓡 3) (param g ∘ φ) y) := fun v w e => by
  rw [differential_param_comp, differential_param_comp] at e
  exact (φ.mfderivToContinuousLinearEquiv (by simp) y).injective
    (injective_differential_param g _ e)

/-- The transferred parametrisation covers the level. -/
theorem range_param_comp : range (param g ∘ φ) = level g ⁻¹' {0} := by
  exact (φ.surjective.range_comp (param g)).trans (range_param g)

variable {φ}

/-- The transferred parametrisation is the outgoing boundary of the sublevel. -/
theorem outward_comp (hφ : IsOrientationPreserving S.surface.orientation (surface g).orientation φ)
    (y : S.surface.carrier) (v : EuclideanSpace ℝ (Fin 3))
    (hv : 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) (level g) ((param g ∘ φ) y) v) :
    PreservesOrientation
      ((differential (𝓡 2) (𝓡 3) (param g ∘ φ) y).coprod
        (ContinuousLinearMap.toSpanSingleton ℝ v)).toLinearMap
      (prodOrientation (S.surface.orientation.orient y) realOrientation)
      ((ManifoldOrientation.sphere 3).orient ((param g ∘ φ) y)) := by
  convert ((hφ y).prodMap (preservesOrientation_id realOrientation)).comp
    (outward g (φ y) v hv) using 1
  · exact LinearMap.ext fun p => congrArg (· + p.2 • v) (differential_param_comp φ y p.1)
  · rfl

end Canon.JohnsonModel

end
