import Canon.TangleGeneral.Generation.Proofs.Pair.DataDeform
import Canon.TangleGeneral.Higher.Proofs.Birth.Normalise

/-!
# Normalising numbers of data

Numbers of the straight members of data, the centre, the velocity, the inflection, the value and
the radius there, are ramped from those of the standard member by values at the vertices.  Zooms
by the shifts and radii they give lead from data to the normalised ones.

## Main definitions

* `TangleGeneral.Higher.NormalNumbers S`: the numbers of data.
* `TangleGeneral.Higher.NormalNumbers.shift`, `rampRadius`: the numbers at given times.
-/

open CategoryTheory Opposite Set HigherBord HigherTangle
open TangleGeneral.Generation (vertexRamp contDiff_vertexRamp vertexRamp_mem)
open TangleGeneral.Labels (LabelledSimplex pathStart Labelled)
open TangleGeneral.Continuous (Plane markProj)
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} {V X : Type} [TopologicalSpace V] [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((Labelled (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V))).obj d).Subcomplex}

/-- The numbers of the straight members of data. -/
structure NormalNumbers (S : SimplexData (Z : SSet)) where
  /-- The centres. -/
  centre : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → Fin (k + n) → ℝ
  /-- The velocities along the axis. -/
  speed : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → Fin (k + n) → ℝ
  /-- The inflections. -/
  inflection : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → ℝ
  /-- The values there. -/
  value : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → ℝ
  /-- The radii. -/
  radius : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → ℝ
  /-- They are smooth. -/
  smooth : ∀ {L} (D : S.Data L), ContDiff ℝ ∞ (centre D) ∧ ContDiff ℝ ∞ (speed D) ∧
    ContDiff ℝ ∞ (inflection D) ∧ ContDiff ℝ ∞ (value D) ∧ ContDiff ℝ ∞ (radius D)
  /-- The radii are positive. -/
  radius_pos : ∀ {L} (D : S.Data L) u, 0 < radius D u
  /-- They depend over the simplex on the simplices alone. -/
  congr : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' →
    ∀ s : ExtSimplex L.unop.len, centre D s.1 = centre D' s.1 ∧ speed D s.1 = speed D' s.1 ∧
      inflection D s.1 = inflection D' s.1 ∧ value D s.1 = value D' s.1 ∧
      radius D s.1 = radius D' s.1
  /-- They commute with maps of vertices. -/
  natural : ∀ {L L'} (f : L ⟶ L') (D : S.Data L) (s : ExtSimplex L'.unop.len),
    let u := (ExtSimplex.map f.unop.toOrderHom s).1
    centre (S.comap f D) s.1 = centre D u ∧ speed (S.comap f D) s.1 = speed D u ∧
      inflection (S.comap f D) s.1 = inflection D u ∧ value (S.comap f D) s.1 = value D u ∧
      radius (S.comap f D) s.1 = radius D u

namespace NormalNumbers

variable {S : SimplexData (Z : SSet)} (N : NormalNumbers S) {L : SimplexCategoryᵒᵖ}
  (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L)

/-- The shifts at given times. -/
def shift : (Fin (L.unop.len + 1) → ℝ) → Fin (k + (n + 1)) → ℝ :=
  normalShift (fun u ↦ vertexRamp w u • N.centre D u) (N.speed D)
    (fun u ↦ vertexRamp w u * N.inflection D u) (fun u ↦ vertexRamp w u * N.value D u)

/-- The radii at given times. -/
def rampRadius (u : Fin (L.unop.len + 1) → ℝ) : ℝ :=
  1 + vertexRamp w u * (N.radius D u - 1)

/-- They are positive. -/
theorem rampRadius_pos (u : Fin (L.unop.len + 1) → ℝ) : 0 < N.rampRadius w D u := by
  obtain ⟨h₀, h₁⟩ := vertexRamp_mem w u
  simp only [rampRadius]
  nlinarith [mul_nonneg h₀ (N.radius_pos D u).le, N.radius_pos D u]

/-- They are smooth. -/
theorem contDiff_rampRadius : ContDiff ℝ ∞ (N.rampRadius w D) :=
  contDiff_const.add ((contDiff_vertexRamp w).mul ((N.smooth D).2.2.2.2.sub contDiff_const))

/-- The shifts are smooth. -/
theorem contDiff_shift : ContDiff ℝ ∞ (N.shift w D) :=
  contDiff_normalShift ((contDiff_vertexRamp w).smul (N.smooth D).1) (N.smooth D).2.1
    ((contDiff_vertexRamp w).mul (N.smooth D).2.2.1)
    ((contDiff_vertexRamp w).mul (N.smooth D).2.2.2.1)

end NormalNumbers

end TangleGeneral.Higher
