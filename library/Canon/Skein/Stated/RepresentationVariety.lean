import Canon.Skein.Stated.QuantumModuli
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

noncomputable section

open Set unitInterval CategoryTheory Bundle
open scoped Manifold MatrixGroups

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

def ModelWithCorners.IsInwardAt (𝓝 : ModelWithCorners ℝ E H) (x : F) (u : E) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ s ∈ Ioo (0 : ℝ) ε, extChartAt 𝓝 x x + s • u ∈ interior (range 𝓝)

variable (𝓝 F) in
def TangentBundle.nonzero : Set (TangentBundle 𝓝 F) := {v | v.snd ≠ 0}

namespace ArcMarkedSurface

variable (S : ArcMarkedSurface 𝓝 F)

structure PresentingGraph where
  Arrow : Type
  [finite : Finite Arrow]
  src : Arrow → S.Edge
  tgt : Arrow → S.Edge
  path : ∀ e, Path (S.basepoint (src e)) (S.basepoint (tgt e))
  embedded : ∀ e e' s t, path e s = path e' t → (e = e' ∧ s = t) ∨ (s ∈ ({0, 1} : Set I) ∧
    t ∈ ({0, 1} : Set I))
  avoids : ∀ e s a, path e s = S.basepoint a → s = 0 ∨ s = 1
  retract : ∃ r : C(F, F), (∀ x, r x ∈ range S.basepoint ∪ ⋃ e, range (path e)) ∧
    (ContinuousMap.id F).HomotopicRel r (range S.basepoint ∪ ⋃ e, range (path e))

def PresentingGraph.edgeHom {S : ArcMarkedSurface 𝓝 F} (Γ : S.PresentingGraph) (e : Γ.Arrow) :
    @Quiver.Hom S.FundamentalGroupoid _ (Γ.src e) (Γ.tgt e) := pathClass (Γ.path e)

def edgeVelocity (a : S.Edge) : E :=
  derivWithin (fun s : ℝ => extChartAt 𝓝 (S.basepoint a) (S.edge a (projIcc 0 1 zero_le_one s)))
    (Icc 0 1) (1 / 2)

variable [IsManifold 𝓝 1 F] {S} (hv : ∀ a, S.edgeVelocity a ≠ 0) {ι : Type}
  (w : ι → TangentBundle.nonzero 𝓝 F)

def tangentBasepoint (v : S.Edge × Bool) : TangentBundle.nonzero 𝓝 F :=
  ⟨⟨S.basepoint v.1, cond v.2 (S.edgeVelocity v.1) (-S.edgeVelocity v.1)⟩,
    v.2.rec (neg_ne_zero.mpr (hv v.1)) (hv v.1)⟩

abbrev TwistedGroupoid : Type _ :=
  InducedCategory (_root_.FundamentalGroupoid (TangentBundle.nonzero 𝓝 F))
    fun x : (S.Edge × Bool) ⊕ ι => ⟨Sum.elim (tangentBasepoint hv) w x⟩

def twistedClass (x y : TwistedGroupoid hv w)
    (p : Path (Sum.elim (tangentBasepoint hv) w x) (Sum.elim (tangentBasepoint hv) w y)) : x ⟶ y :=
  InducedCategory.homMk (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk p))

def IsPositiveHalfTurn (a : S.Edge) (b : Bool)
    (γ : @Quiver.Hom (TwistedGroupoid hv w) _ (Sum.inl (a, b)) (Sum.inl (a, !b))) : Prop :=
  ∃ (u : E) (c : Path (tangentBasepoint hv (a, b)) (tangentBasepoint hv (a, !b))),
    𝓝.IsInwardAt (S.basepoint a) (cond b u (-u)) ∧
    (∀ t : I, (c t : TangentBundle 𝓝 F) = ⟨S.basepoint a, Real.cos (Real.pi * t) •
      cond b (S.edgeVelocity a) (-S.edgeVelocity a) + Real.sin (Real.pi * t) • u⟩) ∧
    twistedClass hv w (Sum.inl (a, b)) (Sum.inl (a, !b)) c = γ

def IsPositiveFullTurn (a : S.Edge) (b : Bool)
    (γ : @Quiver.Hom (TwistedGroupoid hv w) _ (Sum.inl (a, b)) (Sum.inl (a, b))) : Prop :=
  ∃ γ₁ γ₂, IsPositiveHalfTurn hv w a b γ₁ ∧ IsPositiveHalfTurn hv w a (!b) γ₂ ∧
    γ = γ₁ ≫ γ₂ ≫ eqToHom (by simp only [Bool.not_not])

def IsArcLift {a b : S.Edge} (β : @Quiver.Hom S.FundamentalGroupoid _ a b)
    (γ : @Quiver.Hom (TwistedGroupoid hv w) _ (Sum.inl (a, false)) (Sum.inl (b, true))) : Prop :=
  ∃ (c : Path (S.basepoint a) (S.basepoint b))
    (ĉ : Path (tangentBasepoint hv (a, false)) (tangentBasepoint hv (b, true))),
    InjOn c (Ico 0 1) ∧ InjOn c (Ioc 0 1) ∧ pathClass c = β ∧
    (∀ t : I, (ĉ t : TangentBundle 𝓝 F).proj = c t ∧ HasDerivWithinAt
      (fun s : ℝ => extChartAt 𝓝 (c t) (c (projIcc 0 1 zero_le_one s)))
      (ĉ t : TangentBundle 𝓝 F).snd (Icc 0 1) t) ∧
    twistedClass hv w (Sum.inl (a, false)) (Sum.inl (b, true)) ĉ = γ

def twistedRepresentationVarietyWith (k : Type*) [Field k] :
    Set (TwistedGroupoid hv w ⥤ SingleObj SL(2, k)) :=
  {ρ | ∀ a b γ, IsPositiveHalfTurn hv w a b γ →
    ρ.map γ = Matrix.SpecialLinearGroup.map (Int.castRingHom k) ModularGroup.S}

abbrev twistedRepresentationVariety (k : Type*) [Field k] :
    Set (TwistedGroupoid hv (Empty.elim : Empty → _) ⥤ SingleObj SL(2, k)) :=
  twistedRepresentationVarietyWith hv Empty.elim k

def reducedTwistedRepresentationVariety [FiniteDimensional ℝ E]
    [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F] [SecondCountableTopology F]
    [Fact (Module.finrank ℝ E = 2)] (o : ManifoldOrientation (𝓝.prod (𝓡∂ 1)) (F × Icc (-1 : ℝ) 1))
    (k : Type*) [Field k] :
    Set (TwistedGroupoid hv (Empty.elim : Empty → _) ⥤ SingleObj SL(2, k)) :=
  {ρ ∈ twistedRepresentationVariety hv k | ∀ (a b : S.Edge)
    (β : @Quiver.Hom S.FundamentalGroupoid _ a b) γ, S.IsCornerHolonomy o a b β →
      IsArcLift hv Empty.elim β γ →
      ((ρ.map γ : SL(2, k)) : Matrix (Fin 2) (Fin 2) k) 1 0 = 0}

variable (S) in
def StatedTangle.IsPeripheralLoop (L : S.StatedTangle) (p : Set F) : Prop :=
  L.IsLoopDiagram ∧ ∃ h : C(Circle × I, F), Topology.IsEmbedding h ∧ h '' (univ ×ˢ {0}) = p ∧
    Prod.fst '' range L.core = h '' (univ ×ˢ {1})

end ArcMarkedSurface

namespace Kauffman

open ArcMarkedSurface

variable (S : ArcMarkedSurface 𝓝 F) [FiniteDimensional ℝ E]
  [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F] [SecondCountableTopology F]
  [Fact (Module.finrank ℝ E = 2)]
  (o : ManifoldOrientation (𝓝.prod (𝓡∂ 1)) (F × Icc (-1 : ℝ) 1))

def relativeCharacterVariety : Set (StatedSkeinAlgebra S o ℂ 1 →ₗ[ℂ] ℂ) :=
  {χ | χ 1 = 1 ∧ ∀ x y, χ (x * y) = χ x * χ y}

omit [FiniteDimensional ℝ E] [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F]
  [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)] in
open scoped Classical in
def endWeight (z : S.Edge → ℂˣ) (L : S.StatedTangle) : ℂˣ :=
  ∏ p : L.κ × Bool, ∏ a : S.Edge,
    if (L.arc p.1 ((⟨1 / 2, by norm_num, by norm_num⟩ : I), cond p.2 1 0,
        (⟨1 / 2, by norm_num, by norm_num⟩ : I))).1 ∈ range (S.edge a) then z a ^ (L.state p.1 p.2 : ℤ) else 1

def innerPunctureElements : Set (StatedSkeinAlgebra S o ℂ 1) :=
  {x | ∃ p ∈ S.innerPunctures, ∃ L : S.StatedTangle, L.IsPeripheralLoop S p ∧
    x = StatedSkeinAlgebra.of S o ℂ 1 L}

def casimirSubalgebra : Subalgebra ℂ (StatedSkeinAlgebra S o ℂ 1) :=
  Algebra.adjoin ℂ (innerPunctureElements S o)

end Kauffman
