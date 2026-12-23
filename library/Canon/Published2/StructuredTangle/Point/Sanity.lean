import Canon.Lemmas.Tangle.Higher.PointBoundary
import Canon.Published2.StructuredTangle.Framed
import Canon.Published2.StructuredTangle.Map
import Canon.Published2.StructuredTangle.Point

/-!
# Tests for the point with a tangential structure

The point is not empty and remembers its structure.  For framed tangles the constant path at the
base plane gives the framed point of the library, and a change of the structure changes the
structure of the point.  There is no point with a structure that lies over another plane than the
base plane.
-/

namespace Published2.StructuredTangle.PointSanity

open CategoryTheory HigherBord HigherTangle Opposite Simplicial

variable {r e n : ℕ} {P P' : Type} [TopologicalSpace P] [TopologicalSpace P']
  {θ : C(P, RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))))}
  {θ' : C(P', RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))))}

/-- Over the paths in the Grassmannian that end at the base plane, the point with the constant path
is the framed point. -/
theorem point_framedIso (r e n : ℕ) :
    ((framedIso r e n).hom.app _).app (op ⦋0⦌) (Tang.point r e n) =
      point (θ := pathStart r e n)
        ⟨ContinuousMap.const _ (basePoint r e n), Submodule.range_starProjection _⟩ rfl :=
  rfl

/-- A change of the structure changes the structure of the point. -/
theorem map_point (g : C(P, P')) (hg : θ'.comp g = θ) (p : P) (hp : θ p = basePoint r e n) :
    ((map g hg).app _).app (op ⦋0⦌) (point p hp) =
      point (g p) ((DFunLike.congr_fun hg p).trans hp) :=
  rfl

/-- Points with different structures are different. -/
theorem point_injective {p q : P} {hp : θ p = basePoint r e n} {hq : θ q = basePoint r e n} :
    point p hp = point q hq ↔ p = q := by
  refine ⟨fun h => ?_, by rintro rfl; rfl⟩
  obtain ⟨x, hx⟩ := Tang.point_M_nonempty r e n
  have key := congrArg (fun σ : Simplex θ (fun i => (HigherCat.cellIndex (e + n) e i).len) 0 =>
    ∀ v (hv : v ∈ fibre σ.M x.2.2), (σ.struct x.2.2).lift ⟨v, hv⟩ = p) h
  exact (key.mp (fun _ _ => rfl) (WithLp.toLp 2 (Sum.elim x.1 x.2.1)) hx).symm

/-- The family of points is constant. -/
theorem spatial_point (p : P) (hp : θ p = basePoint r e n) (k : Fin (e + n) → ℕ) {l m : ℕ}
    (f : Fin (m + 1) → Fin (l + 1)) :
    (Simplex.point p hp k l).spatial f = Simplex.point p hp k m :=
  Simplex.ext_lift (PBordSimplex.ext rfl rfl) fun _ _ _ _ => rfl

/-- The manifold of the point is the plane `0 × 0 × ℝ^n` in the box of the standard intervals. -/
theorem mem_point_M_iff (p : P) (hp : θ p = basePoint r e n) (k : Fin (e + n) → ℕ) (l : ℕ)
    (x : Total r (e + n) l) : x ∈ (Simplex.point p hp k l).M ↔
      x.1 = 0 ∧ (∀ b : Fin e, x.2.1 (Fin.castAdd n b) = 0) ∧
        ∀ i : Fin (e + n), -3 < x.2.1 i ∧ x.2.1 i < 4 * (k i : ℝ) - 1 :=
  TangSimplex.mem_point_M_iff x

/-- A point needs a structure over the base plane: in every tangle with the manifold of the point,
the lifts lie over this plane. -/
theorem eq_basePoint (σ : Simplex θ (fun i => (HigherCat.cellIndex (e + n) e i).len) 0)
    (hσ : σ.M = (Tang.point r e n).M) (s : ExtSimplex 0) (x : fibre σ.M s) :
    θ ((σ.struct s).lift x) = basePoint r e n := by
  have h : (θ ((σ.struct s).lift x)).toSubmodule = (basePoint r e n).toSubmodule := by
    have h := ((Tang.point r e n).framing s).map_zero ⟨x.1, hσ ▸ x.2⟩
    exact ((σ.struct s).lift_gauss x).trans
      ((congrArg (fun M => (StableFraming.self _).gaussPlane (fibre M s) x.1) hσ).trans h.symm)
  exact Subtype.ext ((ContinuousLinearMap.IsStarProjection.ext_iff (θ _).2.1
    (basePoint r e n).2.1).2 h)

end Published2.StructuredTangle.PointSanity
