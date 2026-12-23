import Canon.Skein.Surface.Pants


noncomputable section

open Set Real

namespace DehnThurston

def markingAngle (m : ℕ) (j : ℤ) : ℝ :=
  π / 8 * (2 * ((j % m : ℤ) : ℝ) + 1 - m) / m + 2 * π * ((j / m : ℤ) : ℝ)

def markingArc : Set Circle := Circle.exp '' Icc (-(π / 8)) (π / 8)

def markingSet (m : ℕ) : Set Circle := range fun k : Fin m ↦ Circle.exp (markingAngle m k)

def elementaryAnnulusMulticurve (m : ℕ) (t : ℤ) : Set (Circle × unitInterval) :=
  if m = 0 then
    ⋃ k : Fin t.toNat, univ ×ˢ {s : unitInterval | (s : ℝ) = ((k : ℕ) + 1) / (t.toNat + 1)}
  else ⋃ k : Fin m, range fun s : unitInterval ↦
    (Circle.exp ((1 - s) * markingAngle m k + s * markingAngle m (k + t)), s)

def collarAngle (n : ℕ) (α : ℝ) : ℝ :=
  if n = 0 then α else
    let j := ⌊n * α / (2 * π) - 1 / 2⌋
    markingAngle n j +
      (α - 2 * π * (j + 1 / 2) / n) * n / (2 * π) * (markingAngle n (j + 1) - markingAngle n j)

def standardPantsCollarPush (n : ℕ) (k : Fin 3) (z : ℂ) : ℂ :=
  let c : ℂ := ![1 / 2, -(1 / 2), 0] k
  let s : ℝ := ![4, 4, -16] k * (‖z - c‖ / ![1 / 4, 1 / 4, 1] k - 1)
  let α : ℝ := Complex.arg (z - c) - ![π, 0, π / 2] k
  if s ∈ Icc 0 1 then c + (z - c) * Circle.exp ((1 - s) * (collarAngle n α - α)) else z

def elementaryPantsMulticurve (m : Fin 3 → ℕ) : Set ℂ :=
  (standardPantsCollarPush (m 0) 0 ∘ standardPantsCollarPush (m 1) 1 ∘
    standardPantsCollarPush (m 2) 2) '' ((· / 4) '' pantsDiagram ![m 2, m 1, m 0])

end DehnThurston

namespace PantsGluing

variable (G : PantsGluing)

def dehnParameters : Set ((G.Annuli → ℕ) × (G.Annuli → ℤ)) :=
  {v | (∀ i, Even (v.1 (G.glue (i, 0)).1 + v.1 (G.glue (i, 1)).1 + v.1 (G.glue (i, 2)).1)) ∧
    (∀ j, v.1 j = 0 → 0 ≤ v.2 j) ∧ ∀ j, ¬G.IsInternalEdge j → v.1 j = 0}

def dehnMulticurve (v : (G.Annuli → ℕ) × (G.Annuli → ℤ)) : Set G.Surface :=
  Quot.mk G.Rel '' {x | Sum.elim
    (fun p ↦ (p.2 : ℂ) ∈ DehnThurston.elementaryPantsMulticurve fun k ↦ v.1 (G.glue (p.1, k)).1)
    (fun a ↦ a.2 ∈ DehnThurston.elementaryAnnulusMulticurve (v.1 a.1) (v.2 a.1)) x}

end PantsGluing

def GluedPantsDecomposition.dehnMulticurve {X : Type*} [TopologicalSpace X]
    (D : GluedPantsDecomposition X) (v : (D.gluing.Annuli → ℕ) × (D.gluing.Annuli → ℤ)) : Set X :=
  D.homeomorph ⁻¹' D.gluing.dehnMulticurve v

def ContinuousMap.IsPantsDegenerateOn {S N : Type*} [TopologicalSpace S] [TopologicalSpace N]
    (f : C(S, N)) (e : C(standardPants, S)) : Prop :=
  Topology.IsEmbedding e ∧
    (∀ (k : Fin 3) (γ : C(Circle, S)), (∀ θ, ∃ x : standardPants,
      (x : ℂ) = standardPantsBoundary k θ ∧ e x = γ θ) → ¬γ.Nullhomotopic) ∧
    ∃ (q : C(standardPants, Circle)) (h : C(Circle, N)), (f.comp e).Homotopic (h.comp q)

def ContinuousMap.IsPantsDegenerate {S N : Type*} [TopologicalSpace S] [TopologicalSpace N]
    (f : C(S, N)) : Prop :=
  ∃ e : C(standardPants, S), Topology.IsEmbedding e ∧
    (∀ (k : Fin 3) (γ : C(Circle, S)), (∀ θ, ∃ x : standardPants,
      (x : ℂ) = standardPantsBoundary k θ ∧ e x = γ θ) → ¬γ.Nullhomotopic) ∧
    ∃ (q : C(standardPants, Circle)) (h : C(Circle, N)), (f.comp e).Homotopic (h.comp q)

namespace ParametrizedPantsDecomposition

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {B : Finset F} (P : ParametrizedPantsDecomposition 𝓝 F B)

def IsInCanonicalPosition {B' : Finset F} (D : SimpleCurveSystem 𝓝 F B') : Prop :=
  ∃ n t, P.InStandardPosition (⋃ c, D.path c '' CurveDiagram.dom c) n t

end ParametrizedPantsDecomposition
