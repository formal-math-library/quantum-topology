import Canon.Skein.QuantumTrace.ChekhovFock
import Canon.Skein.Stated.MarkedSurface


noncomputable section

open Set unitInterval

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {𝓝' : ModelWithCorners ℝ E' H'} {F' : Type*} [TopologicalSpace F'] [ChartedSpace H' F']
  {X : Type*} [TopologicalSpace X] (R : Type*) [CommRing R] {n : ℕ}

namespace CombinatorialTriangulation

variable (Δ : CombinatorialTriangulation)

structure IdealRealization (X : Type*) [TopologicalSpace X] where
  toFun : C((Σ _ : Δ.Face, {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1}), X)
  isQuotientMap : Topology.IsQuotientMap toFun
  apply_eq_iff : ∀ x y, toFun x = toFun y ↔ Relation.EqvGen (fun x y => ∃ f g i j t,
    (f, i) ≠ (g, j) ∧ Δ.side f i = Δ.side g j ∧ x.1 = f ∧ x.2.1 = triangleEdge i t ∧
      y.1 = g ∧ y.2.1 = triangleEdge j (σ t)) x y

variable {Δ}

def IdealRealization.edge (T : Δ.IdealRealization X) (e : Δ.Edge) : Set X :=
  {z | ∃ x, T.toFun x = z ∧ ∃ i t, Δ.side x.1 i = e ∧ x.2.1 = triangleEdge i t}

variable (Δ)

def admissibleColorings : Set (Δ.Edge → ℕ) :=
  {f | ∀ T, Even (f (Δ.side T 0) + f (Δ.side T 1) + f (Δ.side T 2)) ∧
    ∀ i : Fin 3, f (Δ.side T i) ≤ f (Δ.side T (i + 1)) + f (Δ.side T (i + 2))}

def edgeQuantity (f : Δ.Edge → ℤ) (e : Δ.Edge) : ℤ :=
  (∑ p ∈ Finset.univ.filter (fun p : Δ.Face × Fin 3 => Δ.side p.1 p.2 = e),
    (f (Δ.side p.1 (p.2 + 1)) - f (Δ.side p.1 (p.2 + 2)))) / 2

end CombinatorialTriangulation
