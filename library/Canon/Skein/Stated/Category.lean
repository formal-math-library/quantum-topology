import Canon.Skein.Stated.Basic
import Canon.Skein.Stated.Splitting
import Canon.Skein.Stated.Reduced

noncomputable section

open Set unitInterval
open CategoryTheory
open scoped Manifold

local notation "½" =>
  (⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩ : I)

variable {V A : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace A] {J : ModelWithCorners ℝ V A}
  {M : Type*} [TopologicalSpace M] [ChartedSpace A M]

variable {W B : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace B] {K : ModelWithCorners ℝ W B}
  {N : Type*} [TopologicalSpace N] [ChartedSpace B N]
  {Y : Type*}

abbrev SignState (Z : Type*) [Finite Z] :
    Type _ :=
  Z → ℤˣ

namespace ArcMarkedSurface

def EmbeddingIsotopic
    (P : ArcMarkedSurface J M) (Q : ArcMarkedSurface K N)
    [FiniteDimensional ℝ V]
    [IsManifold J ((⊤ : ℕ∞) : WithTop ℕ∞) M] [SecondCountableTopology M]
    [Fact (Module.finrank ℝ V = 2)] [FiniteDimensional ℝ W]
    [IsManifold K ((⊤ : ℕ∞) : WithTop ℕ∞) N] [SecondCountableTopology N]
    [Fact (Module.finrank ℝ W = 2)]
    (u₁ : ManifoldOrientation (J.prod (𝓡∂ 1)) (M × Icc (-1 : ℝ) 1))
    (u₂ : ManifoldOrientation (K.prod (𝓡∂ 1)) (N × Icc (-1 : ℝ) 1))
    (g₀ g₁ : C(M, N)) : Prop :=
  g₀.HomotopicWith g₁ fun h =>
    ∃ i : P.Embedding Q u₁ u₂, i.toFun = h

structure IndexedBoundary
    (P : ArcMarkedSurface J M) where
  (nLeft nRight : ℕ)
  (edges : (Fin nLeft ⊕ Fin nRight) ≃ P.Edge)

def IsEdgeGluing
    (P : ArcMarkedSurface J M) (d₁ d₂ : P.Edge) (Q : ArcMarkedSurface K N)
    [FiniteDimensional ℝ V]
    [IsManifold J ((⊤ : ℕ∞) : WithTop ℕ∞) M] [SecondCountableTopology M]
    [Fact (Module.finrank ℝ V = 2)] [FiniteDimensional ℝ W]
    [IsManifold K ((⊤ : ℕ∞) : WithTop ℕ∞) N] [SecondCountableTopology N]
    [Fact (Module.finrank ℝ W = 2)]
    (u₁ : ManifoldOrientation (J.prod (𝓡∂ 1)) (M × Icc (-1 : ℝ) 1))
    (u₂ : ManifoldOrientation (K.prod (𝓡∂ 1)) (N × Icc (-1 : ℝ) 1))
    (g : C(M, N)) : Prop :=
  P.IsGluing (fun _ : Unit => (d₁, d₂)) Q u₁ u₂ g

def IsSplittingAlong
    (P : ArcMarkedSurface J M) (Q : ArcMarkedSurface K N)
    [FiniteDimensional ℝ V]
    [IsManifold J ((⊤ : ℕ∞) : WithTop ℕ∞) M] [SecondCountableTopology M]
    [Fact (Module.finrank ℝ V = 2)] [FiniteDimensional ℝ W]
    [IsManifold K ((⊤ : ℕ∞) : WithTop ℕ∞) N] [SecondCountableTopology N]
    [Fact (Module.finrank ℝ W = 2)]
    (u₁ : ManifoldOrientation (J.prod (𝓡∂ 1)) (M × Icc (-1 : ℝ) 1))
    (u₂ : ManifoldOrientation (K.prod (𝓡∂ 1)) (N × Icc (-1 : ℝ) 1))
    (γ : C(I, N)) : Prop :=
  ∃ d₁ d₂ g,
    P.IsEdgeGluing d₁ d₂ Q u₁ u₂ g ∧ g.comp (P.edge d₁) = γ

abbrev IsIdealPolygon
    (P : ArcMarkedSurface J M) (m : ℕ) : Prop :=
  P.IsPuncturedPolygon m 0

variable {P : ArcMarkedSurface J M}
  {Q : ArcMarkedSurface K N}

def Tangle.IsPositivelyOrdered
    [FiniteDimensional ℝ V]
    [IsManifold J ((⊤ : ℕ∞) : WithTop ℕ∞) M]
    [SecondCountableTopology M] [Fact (Module.finrank ℝ V = 2)]
    (u : ManifoldOrientation (J.prod (𝓡∂ 1)) (M × Icc (-1 : ℝ) 1))
    (T : P.Tangle) : Prop :=
  ∀ d : P.Edge, ∀ x ∈ T.ends, ∀ y ∈ T.ends,
    x.1 ∈ range (P.edge d) → y.1 ∈ range (P.edge d) → (x.2 : ℝ) < y.2 →
      ∃ φ, P.IsEdgeChart u d φ ∧ ∃ a b : SkeinCube,
        a.1.2.1 = -1 ∧ b.1.2.1 = -1 ∧ a.1.1 < b.1.1 ∧
          x.1 = (φ a).1 ∧ y.1 = (φ b).1

def StatedTangle.IsPushforward
    [FiniteDimensional ℝ V]
    [IsManifold J ((⊤ : ℕ∞) : WithTop ℕ∞) M]
    [SecondCountableTopology M] [Fact (Module.finrank ℝ V = 2)]
    [FiniteDimensional ℝ W]
    [IsManifold K ((⊤ : ℕ∞) : WithTop ℕ∞) N]
    [SecondCountableTopology N] [Fact (Module.finrank ℝ W = 2)]
    {u₁ : ManifoldOrientation (J.prod (𝓡∂ 1)) (M × Icc (-1 : ℝ) 1)}
    {u₂ : ManifoldOrientation (K.prod (𝓡∂ 1)) (N × Icc (-1 : ℝ) 1)}
    (i : P.Embedding Q u₁ u₂)
    (T : P.StatedTangle) (T' : Q.StatedTangle) : Prop :=
  T'.IsPositivelyOrdered u₂ ∧ ∃ h : N × Icc (-1 : ℝ) 1 ≃ₜ N × Icc (-1 : ℝ) 1,
    (∀ x, (h x).1 = x.1) ∧
    (∀ x y, x.1 = y.1 → (x.2 : ℝ) < y.2 → ((h x).2 : ℝ) < (h y).2) ∧
    T'.ribbon = (fun x => h (i.toFun x.1, x.2)) '' T.ribbon ∧
    ∀ y s, T'.HasState y s ↔ ∃ x, T.HasState x s ∧ h (i.toFun x.1, x.2) = y

open Classical in
def StatedTangle.edgeDegree
    (T : P.StatedTangle) (d : P.Edge) : ℤ :=
  ∑ x ∈ Finset.univ.filter (fun x : T.κ × Bool =>
    (T.arc x.1 (½, cond x.2 1 0, ½)).1 ∈ range (P.edge d)),
      (T.state x.1 x.2 : ℤ)

def StatedTangle.IsVerticallyTransverse
    (P₀ : ArcMarkedSurface J M) (g : C(M, N))
    (T₀ : Q.StatedTangle) : Prop :=
  ∃ T : P₀.Tangle,
    T.ribbon = g.prodMap (.id _) ⁻¹' T₀.ribbon

def StatedTangle.IsLift
    (T : P.StatedTangle) (r : Y → P.Edge × P.Edge)
    (g : C(M, N)) (T₀ : Q.StatedTangle) : Prop :=
  T.ribbon = g.prodMap (.id _) ⁻¹' T₀.ribbon ∧
    T.toTangle.IsMatchedCut r g ∧ T.toTangle.IsCutState r g T₀ T.state

def StatedTangle.arcIntersection
    (T : P.StatedTangle) (γ : C(I, M)) : ℕ∞ :=
  (({x | ∃ j t, T.arc j (½, t, ½) = x} ∪
      {x | ∃ j t, T.link.toFun j (t, ½, ½) = x}) ∩
    Prod.fst ⁻¹' range γ).encard

def StatedTangle.IsTaut
    (T : P.StatedTangle) (γ : C(I, M)) : Prop :=
  ∀ T' : P.StatedTangle,
    T.Isotopic T' → T.arcIntersection γ ≤ T'.arcIntersection γ

end ArcMarkedSurface

structure PuncturedBorderedSurfaceCat : Type 1 where
  (E H : Type)
  [normedAddCommGroup : NormedAddCommGroup E] [normedSpace : NormedSpace ℝ E]
  [finiteDimensional : FiniteDimensional ℝ E] [topologicalSpaceH : TopologicalSpace H]
  (model : ModelWithCorners ℝ E H) (carrier : Type)
  [topologicalSpace : TopologicalSpace carrier] [chartedSpace : ChartedSpace H carrier]
  [isManifold :
    IsManifold model ((⊤ : ℕ∞) : WithTop ℕ∞) carrier]
  [secondCountableTopology :
    SecondCountableTopology carrier]
  [finrank_eq_two :
    Fact (Module.finrank ℝ E = 2)]
  (surface : ArcMarkedSurface model carrier)
  (orientation :
    ManifoldOrientation (model.prod (𝓡∂ 1)) (carrier × Icc (-1 : ℝ) 1))
  (isPositive : surface.IsPositive orientation)

namespace PuncturedBorderedSurfaceCat

attribute [instance] normedAddCommGroup normedSpace
  finiteDimensional topologicalSpaceH topologicalSpace
  chartedSpace isManifold
  secondCountableTopology finrank_eq_two

instance :
    Category PuncturedBorderedSurfaceCat where
  Hom X₁ X₂ := Quot fun f g : {f : C(X₁.carrier, X₂.carrier) //
    ∃ i : X₁.surface.Embedding X₂.surface X₁.orientation X₂.orientation, i.toFun = f} =>
      X₁.surface.EmbeddingIsotopic X₂.surface X₁.orientation X₂.orientation f.1 g.1
  id X₁ := Quot.mk _
    ⟨ContinuousMap.id X₁.carrier, ArcMarkedSurface.Embedding.id _ _, rfl⟩
  comp := Quot.map₂
    (fun f g => ⟨g.1.comp f.1, by
      obtain ⟨b, hb⟩ := g.2
      obtain ⟨a, ha⟩ := f.2
      have hab : b.toFun.comp a.toFun = g.1.comp f.1 := by rw [ha, hb]
      exact ⟨b.comp a, hab⟩⟩)
    (fun f _ _ ⟨G⟩ => ⟨⟨G.toHomotopy.compContinuousMap f.1, fun t => by
      obtain ⟨a, ha⟩ := f.2
      obtain ⟨b, hb⟩ := G.prop t
      refine ⟨b.comp a, ?_⟩
      change b.toFun.comp a.toFun = _
      rw [ha, hb]
      rfl⟩⟩)
    (fun _ _ g ⟨G⟩ => ⟨⟨(ContinuousMap.Homotopy.refl g.1).comp G.toHomotopy, fun t => by
      obtain ⟨b, hb⟩ := g.2
      obtain ⟨a, ha⟩ := G.prop t
      refine ⟨b.comp a, ?_⟩
      change b.toFun.comp a.toFun = _
      rw [hb, ha]
      rfl⟩⟩)
  id_comp f := by
    obtain ⟨f₀⟩ := f
    rfl
  comp_id f := by
    obtain ⟨f₀⟩ := f
    rfl
  assoc f g h := by
    obtain ⟨f₀⟩ := f
    obtain ⟨g₀⟩ := g
    obtain ⟨h₀⟩ := h
    rfl

def homMk
    {X₁ X₂ : PuncturedBorderedSurfaceCat}
    (i : X₁.surface.Embedding X₂.surface X₁.orientation X₂.orientation) :
    X₁ ⟶ X₂ :=
  Quot.mk _ ⟨i.toFun, i, rfl⟩

end PuncturedBorderedSurfaceCat

namespace Kauffman

open ArcMarkedSurface SkeinCube

variable (P : ArcMarkedSurface J M)
  [FiniteDimensional ℝ V] [IsManifold J ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [SecondCountableTopology M] [Fact (Module.finrank ℝ V = 2)]
  (u₁ : ManifoldOrientation (J.prod (𝓡∂ 1)) (M × Icc (-1 : ℝ) 1))

variable (k : Type*) [CommRing k] (q : kˣ)

variable (Q : ArcMarkedSurface K N)
  [FiniteDimensional ℝ W] [IsManifold K ((⊤ : ℕ∞) : WithTop ℕ∞) N]
  [SecondCountableTopology N] [Fact (Module.finrank ℝ W = 2)]
  (u₂ : ManifoldOrientation (K.prod (𝓡∂ 1)) (N × Icc (-1 : ℝ) 1))

abbrev BonahonWongSkeinAlgebra : Type _ := RingQuot fun x y : FreeAlgebra k P.StatedTangleClass =>
  (∃ T₁ T₂ T : P.StatedTangle,
    T.ribbon = thickeningHalf M true '' T₁.ribbon ∪ thickeningHalf M false '' T₂.ribbon ∧
    (∀ z s, T.HasState z s ↔
      (∃ w, thickeningHalf M true w = z ∧ T₁.HasState w s) ∨
      ∃ w, thickeningHalf M false w = z ∧ T₂.HasState w s) ∧
    x = FreeAlgebra.ι k (Quot.mk _ T₁ : P.StatedTangleClass) *
      FreeAlgebra.ι k (Quot.mk _ T₂ : P.StatedTangleClass) ∧
    y = FreeAlgebra.ι k (Quot.mk _ T : P.StatedTangleClass)) ∨
  (∃ T : P.StatedTangle, T.ribbon = ∅ ∧
    x = FreeAlgebra.ι k (Quot.mk _ T : P.StatedTangleClass) ∧ y = 1) ∨
  ∃ c ∈ Submodule.span k
    ({v | ∃ (φ : C(SkeinCube, M × Icc (-1 : ℝ) 1)) (T T₀ T₁ : P.StatedTangle),
      IsStatedSkeinTripleAt P u₁ φ T T₀ T₁ ∧
      v = .single (Quot.mk _ T) 1 - .single (Quot.mk _ T₀) ↑(q ^ 2) -
        .single (Quot.mk _ T₁) ↑(q⁻¹ ^ 2)} ∪
    {v | ∃ φ ∈ SkeinCube.orientedCharts u₁, ∃ T T' : P.StatedTangle,
      T'.AgreeOff T (range φ) ∧ φ ⁻¹' T.ribbon = ∅ ∧ φ ⁻¹' T'.ribbon = unknotRibbon ∧
      v = .single (Quot.mk _ T') 1 + .single (Quot.mk _ T) (↑(q ^ 4) + ↑(q⁻¹ ^ 4))}),
    x = Finsupp.linearCombination k (FreeAlgebra.ι k) c ∧ y = 0

def StatedSkeinAlgebra.edgeGradedPiece
    (d : P.Edge) (m : ℤ) : Submodule k (StatedSkeinAlgebra P u₁ k q) :=
  Submodule.span k {x | ∃ T : P.StatedTangle,
    T.edgeDegree d = m ∧ x = StatedSkeinAlgebra.of P u₁ k q T}

structure InducedMap
    (i : P.Embedding Q u₁ u₂) where
  (toLinearMap :
    StatedSkeinAlgebra P u₁ k q →ₗ[k] StatedSkeinAlgebra Q u₂ k q)
  (map_of : ∀ (T : P.StatedTangle) (T' : Q.StatedTangle),
    T.IsPositivelyOrdered u₁ → T.IsPushforward i T' →
      toLinearMap (StatedSkeinAlgebra.of P u₁ k q T) =
        StatedSkeinAlgebra.of Q u₂ k q T')

end Kauffman
