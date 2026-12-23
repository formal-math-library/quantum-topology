import Canon.Skein.Surface.IdealTriangulation
import Canon.Skein.Surface.SimpleDiagram
import Canon.TopManifold.Basic
import Canon.TopManifold.Boundary
import Canon.Topology.Surface.MarkedSurface.Triangulation


noncomputable section

open Set unitInterval Topology CombinatorialTriangulation Real Filter

universe u
local notation "D²" => Metric.closedBall (0 : ℂ) 1

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓜 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

namespace FiniteTypeSurface

variable {g : ℕ} (V : Finset (ClosedSurface g))

def idealPaths : Set C(I, ClosedSurface g) := {γ | ∀ t, γ t ∈ V ↔ t = 0 ∨ t = 1}

def IsIdealHomotopic (γ δ : C(I, ClosedSurface g)) : Prop :=
  ∃ H : C(I × I, ClosedSurface g), (∀ t, H (0, t) = γ t) ∧
    ((∀ t, H (1, t) = δ t) ∨ ∀ t, H (1, t) = δ (σ t)) ∧
    ∀ s, H (s, 0) = γ 0 ∧ H (s, 1) = γ 1 ∧ ∀ t, H (s, t) ∈ V ↔ t = 0 ∨ t = 1

def IdealArc : Type := Quot fun γ δ : idealPaths V => IsIdealHomotopic V γ.1 δ.1
end FiniteTypeSurface

def simpleClosedCurves (S : Type*) [TopologicalSpace S] : Set (Set S) := {C | Surface.IsSimpleClosedCurve C}

namespace CombinatorialTriangulation.IdealRealization
variable {Δ : CombinatorialTriangulation} {X : Type*} [TopologicalSpace X]
  (T : Δ.IdealRealization X)
def IsSimpleCurve (α : Set X) : Prop :=
  Surface.IsSimpleClosedCurve α ∧ ∀ e, (T.edge e ∩ α).Subsingleton



def triangleSide (f : Δ.Face) (i : Fin 3) :
    Set (Σ _ : Δ.Face, {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1}) :=
  {p | p.1 = f ∧ p.2.1 ∈ idealTriangleSide i}

def sideImage (f : Δ.Face) (i : Fin 3) : Set X :=
  (fun p => T.toFun ⟨f, p⟩) '' {p | p.1 ∈ idealTriangleSide i}
end CombinatorialTriangulation.IdealRealization

def PuncturedSurface.IsSimpleTriangulation (Sp : PuncturedSurface 𝓜 F)
    (α : simpleClosedCurves Sp.carrier) (τ : Sp.IdealTriangulation) : Prop :=
  τ.2.IsSimpleCurve α.1

def torusWithWideHole (p : ℕ) [NeZero p] : Set (ClosedSurface 1) :=
  (Quotient.mk _ '' {z : D² | ‖(z : ℂ)‖ < 1 / 2 ∨ (2 * (z : ℂ)) ^ p = 1})ᶜ

def sphereWithFourHoles (n : Fin 4 → ℕ) : Set (ClosedSurface 0) :=
  (Quotient.mk _ '' {z : Metric.closedBall (0 : ℂ) 1 | ∃ j : Fin 4,
    if n j = 0 then (z : ℂ) = (j : ℕ) / 2 - 3 / 4 else
    ‖(z : ℂ) - ((j : ℕ) / 2 - 3 / 4)‖ < 1 / 8 ∨ (8 * ((z : ℂ) - ((j : ℕ) / 2 - 3 / 4))) ^ n j = 1})ᶜ

def IsBigonBetween {Y : Type*} [TopologicalSpace Y] (α β D : Set Y) : Prop :=
  ∃ e : D² → Y, IsEmbedding e ∧ range e = D ∧ ∃ a b : C(I, Y), IsEmbedding a ∧ IsEmbedding b ∧
    range a ⊆ α ∧ range b ⊆ β ∧ a 0 = b 0 ∧ a 1 = b 1 ∧ range a ∩ range b = {a 0, a 1} ∧
    e '' {z | ‖(z : ℂ)‖ = 1} = range a ∪ range b

def IsComplementaryIdealPolygon {Y : Type*} [TopologicalSpace Y] (C U : Set Y) (m : ℕ) : Prop :=
  (∃ x ∈ Cᶜ, U = connectedComponentIn Cᶜ x) ∧ ∃ φ : ℂ → Y, ContinuousOn φ (D² \ {z | z ^ m = 1}) ∧
    IsProperMap ((D² \ {z | z ^ m = 1}).domRestrict φ) ∧
    IsEmbedding ((Metric.ball (0 : ℂ) 1).domRestrict φ) ∧ φ '' Metric.ball 0 1 = U ∧
    ∀ z ∈ Metric.sphere (0 : ℂ) 1 \ {z | z ^ m = 1},
      IsEmbedding ((connectedComponentIn (Metric.sphere 0 1 \ {z | z ^ m = 1}) z).domRestrict φ) ∧
      φ '' connectedComponentIn (Metric.sphere 0 1 \ {z | z ^ m = 1}) z =
        connectedComponentIn C (φ z)

def IsComplementaryBigon {Y : Type*} [TopologicalSpace Y] (C U : Set Y) : Prop :=
  IsComplementaryIdealPolygon C U 2

def IsComplementaryMonogon {Y : Type*} [TopologicalSpace Y] (C U : Set Y) : Prop :=
  IsComplementaryIdealPolygon C U 1

def IsOutermostTriangle (A₁ A₂ : Set (Set ℂ)) (P Δ : Set ℂ) : Prop :=
  ∃ e : stdSimplex ℝ (Fin 3) → ℂ, IsEmbedding e ∧ range e = Δ ∧ Δ ⊆ D² ∧ Disjoint Δ P ∧
    (∀ x, x.1 2 = 0 → ‖e x‖ = 1) ∧
    (∃ a ∈ A₁, ∀ x, x.1 0 = 0 → e x ∈ a ∧ (e x ∈ ⋃₀ A₂ → x.1 2 = 1)) ∧
    (∃ b ∈ A₂, ∀ x, x.1 1 = 0 → e x ∈ b ∧ (e x ∈ ⋃₀ A₁ → x.1 2 = 1)) ∧
    ∀ x, (∀ i, 0 < x.1 i) → e x ∉ ⋃₀ (A₁ ∪ A₂)

def FiniteTypeSurface.IsDirectCrossing {g : ℕ} {V : Finset (ClosedSurface g)} {Γ : Type*}
    [TopologicalSpace Γ] (h : Γ → FiniteTypeSurface g V) (α : Circle → FiniteTypeSurface g V)
    (x₁ x₂ : Γ) (s : Circle) : Prop :=
  ∃ (b₁ b₂ : ℝ → Γ) (a : ℝ → Metric.ball (0 : ℂ) 1) (v w : ℂ),
    Tendsto b₁ (𝓝[<] 0) (𝓝 x₁) ∧ Tendsto b₂ (𝓝[>] 0) (𝓝 x₂) ∧
    (∀ᶠ u in 𝓝[<] 0, (h (b₁ u)).1 = Quotient.mk _ ⟨a u, Metric.ball_subset_closedBall (a u).2⟩) ∧
    (∀ᶠ u in 𝓝[>] 0, (h (b₂ u)).1 = Quotient.mk _ ⟨a u, Metric.ball_subset_closedBall (a u).2⟩) ∧
    HasDerivAt (fun u => (a u : ℂ)) v 0 ∧ HasCellVelocity α s w ∧ crossingSign v w = 1

/-- A map of closed curves to the surface, crossing a simple closed curve `C` transversally in `k`
points, and cut open at these points.  `Cut` is the 1-manifold `Γ₀` that the cutting leaves: it is
compact, and its boundary consists of the `2k` ends `j₁ m`, `j₂ m`, two over each crossing point
`m`; joining `j₁ m` to `j₂ m` for every `m` gives the closed curves back.  `C` is parametrised so
that the crossing points are the `k`-th roots of unity, and going from `j₁ m` to `j₂ m` crosses `C`
so that this direction and that of `C` form a direct basis.  The crossing points lie in the open
cell of the polygon that is glued up to the surface, where the directions are measured.
See more: charles-marche-multicurves, sections 4.2 and 4.3, pp. 14-16. -/
structure TransverseCut {g : ℕ} (V : Finset (ClosedSurface g)) (k : ℕ) where
  /-- The 1-manifold `Γ₀`. -/
  Cut : Type u
  [topologicalSpace : TopologicalSpace Cut]
  [compactSpace : CompactSpace Cut]
  isTopologicalManifold : TopManifold.IsTopologicalManifold 1 Cut
  /-- The map of `Γ₀` to the surface. -/
  map : C(Cut, FiniteTypeSurface g V)
  /-- The curve `C`. -/
  curve : C(Circle, FiniteTypeSurface g V)
  isEmbedding_curve : IsEmbedding curve
  /-- The end of `Γ₀` before each crossing point. -/
  j₁ : Fin k → Cut
  /-- The end of `Γ₀` behind each crossing point. -/
  j₂ : Fin k → Cut
  injective_j : Function.Injective (Sum.elim j₁ j₂)
  boundary_eq : TopManifold.boundary 1 Cut = range j₁ ∪ range j₂
  map_j₁ : ∀ m, map (j₁ m) = curve (Circle.exp (2 * π * (m : ℕ) / k))
  map_j₂ : ∀ m, map (j₂ m) = curve (Circle.exp (2 * π * (m : ℕ) / k))
  preimage_curve : map ⁻¹' range curve = range j₁ ∪ range j₂
  isDirectCrossing : ∀ m, FiniteTypeSurface.IsDirectCrossing map curve (j₁ m) (j₂ m)
    (Circle.exp (2 * π * (m : ℕ) / k))

attribute [instance] TransverseCut.topologicalSpace TransverseCut.compactSpace

namespace TransverseCut
variable {g : ℕ} {V : Finset (ClosedSurface g)} {k : ℕ} (c : TransverseCut.{u} V k) (ℓ : ℤ)

/-- The gluing of a fractional Dehn twist of order `ℓ / k`: for every crossing point `m` there is an
interval, which begins at the end `j₁ m` of the cut curves and leads to the end `j₂ (m + ℓ)`, the
crossing points being numbered modulo `k`. -/
def TwistRel : c.Cut ⊕ Fin k × I → c.Cut ⊕ Fin k × I → Prop := fun x y => ∃ m,
  (x = .inr (m, 0) ∧ y = .inl (c.j₁ m)) ∨
    ∃ n : Fin k, (k : ℤ) ∣ ((m : ℕ) : ℤ) + ℓ - (n : ℕ) ∧ x = .inr (m, 1) ∧ y = .inl (c.j₂ n)

/-- The curves that the fractional Dehn twist of order `ℓ / k` makes of the cut ones: the cut curves
and the intervals between their ends, glued together. -/
def TwistDomain : Type u := Quot (c.TwistRel ℓ)

instance : TopologicalSpace (c.TwistDomain ℓ) := inferInstanceAs (TopologicalSpace (Quot _))

/-- The fractional Dehn twist of order `ℓ / k` along `C`: the cut curves stay where they are, and the
interval of the crossing point `m` runs along `C` from this point to the point `m + ℓ`, through the
angle `2πℓ / k`.
See more: charles-marche-multicurves, section 4.3, pp. 15-16. -/
def twistMap : C(c.TwistDomain ℓ, FiniteTypeSurface g V) where
  toFun := Quot.lift (Sum.elim c.map fun q => c.curve
    (Circle.exp (2 * π * ℓ * q.2 / k) * Circle.exp (2 * π * (q.1 : ℕ) / k))) fun x y h => by
    obtain ⟨m, ⟨rfl, rfl⟩ | ⟨n, ⟨q, hq⟩, rfl, rfl⟩⟩ := h
    · simp only [Sum.elim_inr, Sum.elim_inl, c.map_j₁, Set.Icc.coe_zero, mul_zero, zero_div,
        Circle.exp_zero, one_mul]
    · have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.zero_lt_of_lt m.2).ne'
      have hq' : ((m : ℕ) : ℝ) + ℓ - ((n : ℕ) : ℝ) = k * q := by exact_mod_cast hq
      simp only [Sum.elim_inr, Sum.elim_inl, c.map_j₂, ← Circle.exp_add]
      refine congrArg c.curve (Circle.exp_eq_exp.2 ⟨q, ?_⟩)
      rw [show (q : ℝ) = (((m : ℕ) : ℝ) + ℓ - ((n : ℕ) : ℝ)) / k by rw [hq']; field_simp]
      simp only [Set.Icc.coe_one]; ring
  continuous_toFun := continuous_quot_lift _ (c.map.continuous.sumElim
    (continuous_prod_of_discrete_left.2 fun _ => by fun_prop))
end TransverseCut
