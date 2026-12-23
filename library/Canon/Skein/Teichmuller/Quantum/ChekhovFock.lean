import Canon.Skein.QuantumTorus.ChekhovFockTriangulated


noncomputable section

open Set

namespace CombinatorialTriangulation
variable (Δ : CombinatorialTriangulation) (R : Type*) [CommRing R]

def CornerGlued (a b : Δ.Face × Fin 3) : Prop :=
  ∃ f g i j, (f, i) ≠ (g, j) ∧ Δ.side f i = Δ.side g j ∧ a = (f, i) ∧ b = (g, j + 1)

abbrev Vertex : Type := Quot Δ.CornerGlued

def vertex (p : Δ.Face × Fin 3) : Δ.Vertex := Quot.mk _ p

open Classical in
def endpointCount (v : Δ.Vertex) (e : Δ.Edge) : ℕ :=
  (∑ p ∈ Finset.univ.filter (fun p : Δ.Face × Fin 3 => Δ.side p.1 p.2 = e),
    ((if Δ.vertex p = v then 1 else 0) + if Δ.vertex (p.1, p.2 + 1) = v then 1 else 0)) /
  (Finset.univ.filter fun p : Δ.Face × Fin 3 => Δ.side p.1 p.2 = e).card

def centralElement (ω : Rˣ) (v : Δ.Vertex) : Δ.SquareRootTorus R ω :=
  LinearMap.BilinForm.QuantumTorus.monomial R ω _ fun e => (Δ.endpointCount v e : ℤ)

end CombinatorialTriangulation
