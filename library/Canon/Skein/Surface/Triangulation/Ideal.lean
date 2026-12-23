import Canon.Skein.Surface.IdealTriangulation
import Canon.Skein.Stated.MarkedSurface
import Canon.Skein.Surface.Triangulation.Ideal.Bordered
import Canon.Surface.IdealBigon

noncomputable section

open Set unitInterval CombinatorialTriangulation

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

variable (𝓝) in
def associatedPuncturedSurface (P : Finset F) : Set F :=
  {x | x ∉ P ∧ (x ∈ 𝓝.boundary F → ∃ p ∈ P, p ∈ connectedComponentIn (𝓝.boundary F) x)}

/-- An ideal triangulation of a punctured surface: finitely many triangles without their vertices,
some sides glued in pairs, together with a homeomorphism of the glued space with the surface minus
its punctures.

See more: bonahon-wong-quantum-traces p.4
See more: le-quantum-teichmuller-trace-map p.8
Convention: stated for every punctured surface, not only for the compact connected oriented ones of the page. Two sides are always glued with one of them reversed, `t ↦ 1 - t`, as the triangles of an oriented surface are; sides glued in the same direction are left out, so by default a surface that is not orientable has no ideal triangulation. A non-empty surface without punctures has none either (tested, giving p ≥ 1 back), and the empty surface has the empty one. -/
abbrev PuncturedSurface.IdealTriangulation (S : PuncturedSurface 𝓝 F) :=
  Σ Δ : CombinatorialTriangulation, Δ.IdealRealization S.carrier

namespace CombinatorialTriangulation

variable (Δ : CombinatorialTriangulation)

def IsInteriorEdge (e : Δ.Edge) : Prop :=
  Nat.card {p : Δ.Face × Fin 3 // Δ.side p.1 p.2 = e} = 2

def IdealRealization.interiorEdges {Δ : CombinatorialTriangulation} {X : Type*} [TopologicalSpace X]
    (T : Δ.IdealRealization X) : Set X :=
  ⋃ (e) (_ : Δ.IsInteriorEdge e), T.edge e

abbrev CutSurface : Type := Σ _ : Δ.Face, {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1}

def gluedSidePairs : Set (Sym2 (Δ.Face × Fin 3)) :=
  {s | ∃ p q, s = s(p, q) ∧ p ≠ q ∧ Δ.side p.1 p.2 = Δ.side q.1 q.2}

end CombinatorialTriangulation

def CombinatorialTriangulation.bigonSideArc (k : Fin 2) (t : I) : ℂ :=
  Complex.exp (↑(Real.pi * ((t : ℝ) + (k : ℕ))) * Complex.I)

structure CombinatorialTriangulation.SplitRealization (Δ : CombinatorialTriangulation)
    (X : Type*) [TopologicalSpace X] where
  slot : Δ.Face → Fin 3 → Fin 2
  slot_injective : ∀ f i g j, Δ.side f i = Δ.side g j → slot f i = slot g j → f = g ∧ i = j
  toFun : C(Δ.CutSurface ⊕ (Σ _ : Δ.Edge, Surface.idealBigon 1 (-1)), X)
  isQuotientMap : Topology.IsQuotientMap toFun
  apply_eq_iff : ∀ x y, toFun x = toFun y ↔ Relation.EqvGen (fun x y =>
    ∃ f i t p, ∃ q : Surface.idealBigon 1 (-1), x = .inl ⟨f, p⟩ ∧ p.1 = triangleEdge i t ∧
      y = .inr ⟨Δ.side f i, q⟩ ∧ (q : ℂ) = bigonSideArc (slot f i) (σ t)) x y

def CombinatorialTriangulation.SplitRealization.IsSplitOf {Δ : CombinatorialTriangulation}
    {X : Type*} [TopologicalSpace X] (R : Δ.SplitRealization X) (T : Δ.IdealRealization X) :
    Prop :=
  (∀ f, range (fun p => R.toFun (.inl ⟨f, p⟩)) ⊆ range (fun p => T.toFun ⟨f, p⟩)) ∧
    ∀ e, T.edge e ⊆ range (fun q => R.toFun (.inr ⟨e, q⟩))

def idealTriangleRotation : C(stdSimplex ℝ (Fin 3), stdSimplex ℝ (Fin 3)) :=
  ⟨fun x => ⟨fun j => x.1 (j - 1), fun j => x.2.1 _, by
      rw [← x.2.2]; exact Fintype.sum_equiv (Equiv.subRight 1) _ _ fun _ => rfl⟩,
    by refine Continuous.subtype_mk ?_ _
       exact continuous_pi fun j => (continuous_apply (j - 1)).comp continuous_subtype_val⟩

def idealTriangleCornerArc (i : Fin 3) : Set (stdSimplex ℝ (Fin 3)) := {x | x.1 (i + 2) = 1 / 2}

namespace PuncturedSurface

def IsProperArc (S : PuncturedSurface 𝓝 F) (α : Set F) : Prop :=
  ∃ a : C(I, F), Topology.IsEmbedding a ∧ range a = α ∧ (∀ t, a t ∉ S.punctures) ∧
    ∀ t, a t ∈ 𝓝.boundary F ↔ t = 0 ∨ t = 1

def IsReturningArc (S : PuncturedSurface 𝓝 F) (α : Set F) : Prop :=
  S.IsProperArc α ∧
    ∃ x, α ∩ 𝓝.boundary F ⊆ connectedComponentIn (𝓝.boundary F \ ↑S.punctures) x

open scoped Manifold ContDiff in
def IsSmoothProperArc [IsManifold 𝓝 ∞ F] (S : PuncturedSurface 𝓝 F) (α : Set F) : Prop :=
  ∃ a : C(I, F), ContMDiff (𝓡∂ 1) 𝓝 ∞ a ∧ (∀ t, Function.Injective (mfderiv (𝓡∂ 1) 𝓝 a t)) ∧
    Topology.IsEmbedding a ∧ range a = α ∧ (∀ t, a t ∉ S.punctures) ∧
    ∀ t, a t ∈ 𝓝.boundary F ↔ t = 0 ∨ t = 1

open scoped ContDiff in
def IsSmoothReturningArc [IsManifold 𝓝 ∞ F] (S : PuncturedSurface 𝓝 F) (α : Set F) : Prop :=
  S.IsSmoothProperArc α ∧
    ∃ x, α ∩ 𝓝.boundary F ⊆ connectedComponentIn (𝓝.boundary F \ ↑S.punctures) x

end PuncturedSurface
