import Canon.Skein.Stated.MarkedSurface
import Canon.Skein.Algebra.Kauffman
import Canon.Skein.Link.VerticalPicture

noncomputable section

open Set unitInterval
open scoped Manifold

local notation "½" =>
  (⟨1 / 2, by norm_num, by norm_num⟩ : I)

variable {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace W] {J : ModelWithCorners ℝ V W}
variable {X : Type*}
  [TopologicalSpace X] [ChartedSpace W X]

namespace ArcMarkedSurface

structure Tangle
    (S : ArcMarkedSurface J X) where
  link :
    FramedLink (X × Icc (-1 : ℝ) 1)
  κ : Type
  [fintype : Fintype κ]
  arc :
    κ → C(I × I × I, X × Icc (-1 : ℝ) 1)
  injective :
    Function.Injective fun p : κ × (I × I × I) => arc p.1 p.2
  disjoint :
    ∀ j x a y, link.toFun j x ≠ arc a y
  link_mem :
    ∀ j x, link.toFun j x ∈ (J.prod (𝓡∂ 1)).interior (X × Icc (-1 : ℝ) 1)
  arc_mem :
    ∀ a (y : I × I × I), 0 < y.2.1 → y.2.1 < 1 →
      arc a y ∈ (J.prod (𝓡∂ 1)).interior (X × Icc (-1 : ℝ) 1)
  end_mem :
    ∀ a (e : Bool) s,
      (∃ j, (arc a (s, cond e 1 0, ½)).1 ∈ range (S.edge j)) ∧
        |(arc a (s, cond e 1 0, ½)).2.val| < 1
  end_vertical :
    ∀ a (e : Bool) s,
      (arc a (s, cond e 1 0, ½)).1 = (arc a (½, cond e 1 0, ½)).1
  end_up :
    ∀ a (e : Bool), StrictMono fun s => ((arc a (s, cond e 1 0, ½)).2 : ℝ)
  heights_ne :
    ∀ a (e : Bool) a' (e' : Bool) j, (a, e) ≠ (a', e') →
      (arc a (½, cond e 1 0, ½)).1 ∈ range (S.edge j) →
      (arc a' (½, cond e' 1 0, ½)).1 ∈ range (S.edge j) →
      ∀ s s', (arc a (FramedLink.band s, cond e 1 0, ½)).snd ≠
        (arc a' (FramedLink.band s', cond e' 1 0, ½)).snd

attribute [instance]
  Tangle.fintype

variable {S : ArcMarkedSurface J X} (K : S.Tangle)

def Tangle.ends :
    Set (X × Icc (-1 : ℝ) 1) :=
  {x | ∃ a e, K.arc a (½, cond e 1 0, ½) = x}

def Tangle.ribbon :
    Set (X × Icc (-1 : ℝ) 1) :=
  K.link.ribbon ∪
    {x | ∃ a s t, K.arc a (FramedLink.band s, t, ½) = x}

def Tangle.core :
    (K.κ × I) ⊕ (K.link.ι × Circle) → X × Icc (-1 : ℝ) 1 :=
  Sum.elim
    (fun p => K.arc p.1 (½, p.2, ½))
    (fun p => K.link.toFun p.1 (p.2, ½, ½))

def Tangle.ribbonMap :
    K.link.ι × Circle × I ⊕ K.κ × I × I → X × Icc (-1 : ℝ) 1 :=
  Sum.elim K.link.ribbonMap
    (fun p => K.arc p.1 (FramedLink.band p.2.2, p.2.1, ½))

def Tangle.bands :
    Set (Set (K.link.ι × Circle × I ⊕ K.κ × I × I) ×
      Set (K.link.ι × Circle × I ⊕ K.κ × I × I) ×
        Set (K.link.ι × Circle × I ⊕ K.κ × I × I)) :=
  {x | ∃ y ∈ K.link.bands,
    x = (Sum.inl '' y.1, Sum.inl '' y.2.1, Sum.inl '' y.2.2)} ∪
  {x | ∃ (a : K.κ) (s t : I), s < t ∧
    x = (Sum.inr '' {p : K.κ × I × I | p.1 = a ∧ s ≤ p.2.1 ∧ p.2.1 ≤ t},
      Sum.inr '' {p : K.κ × I × I | p.1 = a ∧ p.2.1 = s},
      Sum.inr '' {p : K.κ × I × I | p.1 = a ∧ p.2.1 = t})}

def Tangle.coreSet :
    Set (X × Icc (-1 : ℝ) 1) :=
  {x | (∃ a t, K.arc a (½, t, ½) = x) ∨
    ∃ j z, K.link.toFun j (z, ½, ½) = x}

theorem Tangle.coreSet_eq_range_core :
    K.coreSet = range K.core := by
  refine Set.ext fun x => ?_
  simp only [mem_range, Tangle.coreSet, mem_setOf_eq]
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨a, t, ht⟩ | ⟨j, z, hz⟩ := h
    exacts [⟨Sum.inl (a, t), ht⟩, ⟨Sum.inr (j, z), hz⟩]
  · rintro ⟨p | p, hp⟩
    exacts [Or.inl ⟨p.1, p.2, hp⟩, Or.inr ⟨p.1, p.2, hp⟩]

def Tangle.IsIsotopy (K' : S.Tangle)
    (f : C(X × Icc (-1 : ℝ) 1, X × Icc (-1 : ℝ) 1)) : Prop :=
  (ContinuousMap.id _).HomotopicWith f (fun k =>
    (∃ e : X × Icc (-1 : ℝ) 1 ≃ₜ X × Icc (-1 : ℝ) 1, ⇑e = ⇑k) ∧
    (∀ j x, x.1 ∈ range (S.edge j) → (k x).1 ∈ range (S.edge j)) ∧
    (∀ x ∈ K.ends, ∀ y ∈ K.ends,
      (∃ j, x.1 ∈ range (S.edge j) ∧ y.1 ∈ range (S.edge j)) →
      (x.2 : ℝ) < y.2 → ((k x).2 : ℝ) < (k y).2) ∧
    ∃ N : S.Tangle, k '' K.ribbon = N.ribbon) ∧
  f '' K.ribbon = K'.ribbon ∧
  f '' range K.core = range K'.core

def Tangle.Isotopic (K' : S.Tangle) : Prop :=
  ∃ f, K.IsIsotopy K' f

variable (S) in
abbrev TangleClass : Type _ :=
  Quot <| Tangle.Isotopic (S := S)

structure StatedTangle
    (S : ArcMarkedSurface J X)
    extends Tangle S where
  state : κ → Bool → ℤˣ

variable (Q : S.StatedTangle)

def StatedTangle.HasState
    (x : X × Icc (-1 : ℝ) 1) (s : ℤˣ) : Prop :=
  ∃ a e t, Q.arc a (FramedLink.band t, cond e 1 0, ½) = x ∧ Q.state a e = s

def StatedTangle.AgreeOff
    (Q₀ : S.StatedTangle) (D : Set (X × Icc (-1 : ℝ) 1)) : Prop :=
  Q.ribbon \ D = Q₀.ribbon \ D ∧
    ∀ x ∉ D, ∀ s, Q.HasState x s ↔ Q₀.HasState x s

def StatedTangle.Isotopic (Q₀ : S.StatedTangle) : Prop :=
  ∃ f, Q.IsIsotopy Q₀.toTangle f ∧
    ∀ x s, Q.HasState x s ↔ Q₀.HasState (f x) s

variable (S) in
abbrev StatedTangleClass : Type _ :=
  Quot <| StatedTangle.Isotopic (S := S)

variable (S) [FiniteDimensional ℝ V]
  [IsManifold J ((⊤ : ℕ∞) : WithTop ℕ∞) X]
  [SecondCountableTopology X]
  [Fact (Module.finrank ℝ V = 2)]
  (θ : ManifoldOrientation (J.prod (𝓡∂ 1)) (X × Icc (-1 : ℝ) 1)) in
def IsEdgeChart
    (m : S.Edge) (B : C(SkeinCube, X × Icc (-1 : ℝ) 1)) : Prop :=
  Topology.IsEmbedding B ∧
    B.comp SkeinCube.halfBall ∈ SkeinCube.orientedCharts θ ∧
    ∀ p p' : SkeinCube,
      ((B p).2 : ℝ) = p.1.2.2 ∧
      (p.1.1 = p'.1.1 → p.1.2.1 = p'.1.2.1 → (B p).1 = (B p').1) ∧
      ((B p).1 ∈ J.boundary X ↔ p.1.2.1 = -1) ∧
      (p.1.2.1 = -1 → (B p).1 ∈ range (S.edge m))

variable (S) [FiniteDimensional ℝ V]
  [IsManifold J ((⊤ : ℕ∞) : WithTop ℕ∞) X]
  [SecondCountableTopology X]
  [Fact (Module.finrank ℝ V = 2)]
  (θ : ManifoldOrientation (J.prod (𝓡∂ 1)) (X × Icc (-1 : ℝ) 1)) in
def IsConsecutiveEndpoints
    {A : Type*} (α : A → C(I, X)) (m : S.Edge)
    (a : A) (d : Bool) (a' : A) (d' : Bool) : Prop :=
  (∃ D, S.IsEdgeChart θ m D ∧ ∃ p p' : SkeinCube,
    p.1.2.1 = -1 ∧ p'.1.2.1 = -1 ∧ p.1.1 < p'.1.1 ∧
    α a (cond d 1 0) = (D p).1 ∧ α a' (cond d' 1 0) = (D p').1) ∧
  ∃ s s' : I, α a (cond d 1 0) = S.edge m s ∧ α a' (cond d' 1 0) = S.edge m s' ∧
    ∀ (l : A) (e : Bool) (t : I), α l (cond e 1 0) = S.edge m t → t ∉ uIoo s s'

def Tangle.cycleValue
    (h : ∀ x y : X, Path x y → ZMod 2) : ZMod 2 :=
  (∑ a, h _ _ ⟨⟨fun t => (K.arc a (½, t, ½)).1, by fun_prop⟩, rfl, rfl⟩) +
    ∑ j, h _ _
      ⟨⟨fun t => (K.link.toFun j (Circle.exp (2 * Real.pi * (t : ℝ)), ½, ½)).1,
        by fun_prop⟩, rfl, rfl⟩

def Tangle.HomologousModTwo (K' : S.Tangle) : Prop :=
  ∀ h : ∀ x y : X, Path x y → ZMod 2,
    (∀ x y (p p' : Path x y), p.Homotopic p' → h x y p = h x y p') →
    (∀ x y z (p : Path x y) (p' : Path y z), h x z (p.trans p') = h x y p + h y z p') →
    (∀ x y (p : Path x y), (∀ t, p t ∈ ⋃ j, range (S.edge j)) → h x y p = 0) →
    K.cycleValue h = K'.cycleValue h

end ArcMarkedSurface

def SkeinCube.edgeEnd (t : Bool) :
    SkeinCube :=
  ⟨(cond t (1 / 2) (-1 / 2), -1, cond t (1 / 4) (-1 / 4)),
    by cases t <;> refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> norm_num⟩

def SkeinCube.edgeRibbon
    (f : ℝ × ℝ → ℝ) (A : Set (ℝ × ℝ)) : Set SkeinCube :=
  {p | (p.1.1, p.1.2.1) ∈ A ∧
    |p.1.2.2 - f (p.1.1, p.1.2.1)| ≤ 1 / 8}

def SkeinCube.capPath :
    Set (ℝ × ℝ) :=
  {p | (|p.1| = 1 / 2 ∧ p.2 ≤ 0) ∨
    (p.2 = 0 ∧ |p.1| ≤ 1 / 2)}

def SkeinCube.cutPath :
    Set (ℝ × ℝ) :=
  {p | (|p.1| = 1 / 2 ∧ p.2 ≤ 0) ∨
    (p.2 = 0 ∧ 1 / 2 ≤ |p.1|)}

namespace Kauffman

open ArcMarkedSurface SkeinCube

variable (S : ArcMarkedSurface J X)
variable [FiniteDimensional ℝ V]
  [IsManifold J ((⊤ : ℕ∞) : WithTop ℕ∞) X]
variable [SecondCountableTopology X]
  [Fact (Module.finrank ℝ V = 2)]
variable (θ : ManifoldOrientation (J.prod (𝓡∂ 1)) (X × Icc (-1 : ℝ) 1))
variable (k : Type*) [CommRing k] (q : kˣ)

def cMatrix :
    Matrix ℤˣ ℤˣ k :=
  Matrix.of fun s t =>
    if s = 1 ∧ t = -1 then ↑q⁻¹
    else if s = -1 ∧ t = 1 then -↑(q⁻¹ ^ 5)
    else 0

def rMatrix :
    Matrix (ℤˣ × ℤˣ) (ℤˣ × ℤˣ) k :=
  Matrix.of fun s t =>
    if s = t ∧ s.1 = s.2 then ↑q
    else if s.1 ≠ s.2 ∧ s = t.swap then ↑q⁻¹
    else if s = (-1, 1) ∧ t = (-1, 1) then ↑q - ↑(q⁻¹ ^ 3)
    else 0

variable (b : C(SkeinCube, X × Icc (-1 : ℝ) 1))

def IsTangleSkeinTripleAt
    (P P₀ P₁ : S.Tangle) : Prop :=
  (∃ c ∈ SkeinCube.orientedCharts θ, b ∈ isotopicBalls (X × Icc (-1 : ℝ) 1) c) ∧
    P₀.ribbon \ range b = P.ribbon \ range b ∧ P₁.ribbon \ range b = P.ribbon \ range b ∧
    b ⁻¹' P.ribbon = verticalPicture 0 ∧ b ⁻¹' P₀.ribbon = verticalPicture 1 ∧
    b ⁻¹' P₁.ribbon = verticalPicture 2 ∧ b ⁻¹' range P.core = crossingCore ∧
    b ⁻¹' range P₀.core = aSmoothingCore ∧ b ⁻¹' range P₁.core = bSmoothingCore ∧
    range P₀.core \ range b = range P.core \ range b ∧
      range P₁.core \ range b = range P.core \ range b

def IsStatedSkeinTripleAt
    (P P₀ P₁ : S.StatedTangle) : Prop :=
  (∃ c ∈ SkeinCube.orientedCharts θ, b ∈ isotopicBalls (X × Icc (-1 : ℝ) 1) c) ∧
    P₀.AgreeOff P (range b) ∧ P₁.AgreeOff P (range b) ∧
    b ⁻¹' P.ribbon = verticalPicture 0 ∧ b ⁻¹' P₀.ribbon = verticalPicture 1 ∧
    b ⁻¹' P₁.ribbon = verticalPicture 2 ∧ b ⁻¹' range P.core = crossingCore ∧
    b ⁻¹' range P₀.core = aSmoothingCore ∧ b ⁻¹' range P₁.core = bSmoothingCore ∧
    range P₀.core \ range b = range P.core \ range b ∧
      range P₁.core \ range b = range P.core \ range b

def statedSkeinRelations :
    Set (S.StatedTangleClass →₀ k) :=
  {w | ∃ (c : C(SkeinCube, X × Icc (-1 : ℝ) 1)) (P P₀ P₁ : S.StatedTangle),
    IsStatedSkeinTripleAt S θ c P P₀ P₁ ∧
    w = .single (Quot.mk _ P) 1 - .single (Quot.mk _ P₀) ↑(q ^ 2) -
      .single (Quot.mk _ P₁) ↑(q⁻¹ ^ 2)} ∪
  {w | ∃ c ∈ SkeinCube.orientedCharts θ, ∃ P P' : S.StatedTangle,
    P'.AgreeOff P (range c) ∧
    c ⁻¹' P.ribbon = ∅ ∧ c ⁻¹' P'.ribbon = unknotRibbon ∧
    w = .single (Quot.mk _ P') 1 + .single (Quot.mk _ P) (↑(q ^ 4) + ↑(q⁻¹ ^ 4))} ∪
  {w | ∃ e D, S.IsEdgeChart θ e D ∧ ∃ (P P' : S.StatedTangle) (s t : ℤˣ),
    P'.AgreeOff P (range D) ∧
    (∀ x ∈ P.ends, x ∉ range D → x.1 ∈ range (S.edge e) → 1 / 4 < |(x.2 : ℝ)|) ∧
    D ⁻¹' P.ribbon = edgeRibbon (fun p => p.1 / 2) capPath ∧ D ⁻¹' P'.ribbon = ∅ ∧
    P.HasState (D (edgeEnd true)) s ∧ P.HasState (D (edgeEnd false)) t ∧
    w = .single (Quot.mk _ P) 1 - .single (Quot.mk _ P') (cMatrix k q s t)} ∪
  {w | ∃ e D, S.IsEdgeChart θ e D ∧ ∃ (P : S.StatedTangle) (Z : ℤˣ → ℤˣ → S.StatedTangle),
    (∀ x ∈ P.ends, x ∉ range D → x.1 ∈ range (S.edge e) → 1 / 4 < |(x.2 : ℝ)|) ∧
    D ⁻¹' P.ribbon = edgeRibbon (fun p => p.1 / 2) {p | p.2 = 0} ∧
    (∀ s t, (Z s t).AgreeOff P (range D) ∧
      D ⁻¹' (Z s t).ribbon = edgeRibbon (fun p => p.1 / 2) cutPath ∧
      (Z s t).HasState (D (edgeEnd true)) s ∧ (Z s t).HasState (D (edgeEnd false)) t) ∧
    w = .single (Quot.mk _ P) 1 -
      ∑ s, ∑ t, .single (Quot.mk _ (Z s t)) (-↑(q ^ 6) * cMatrix k q s t)}

def statedStackRel
    (u v : FreeAlgebra k S.StatedTangleClass) : Prop :=
  (∃ P₁ P₂ P : S.StatedTangle,
    P.ribbon = thickeningHalf X true '' P₁.ribbon ∪ thickeningHalf X false '' P₂.ribbon ∧
    (∀ x s, P.HasState x s ↔
      (∃ y, thickeningHalf X true y = x ∧ P₁.HasState y s) ∨
      ∃ y, thickeningHalf X false y = x ∧ P₂.HasState y s) ∧
    u = FreeAlgebra.ι k (Quot.mk _ P₁ : S.StatedTangleClass) *
      FreeAlgebra.ι k (Quot.mk _ P₂ : S.StatedTangleClass) ∧
    v = FreeAlgebra.ι k (Quot.mk _ P : S.StatedTangleClass)) ∨
  (∃ P : S.StatedTangle, P.ribbon = ∅ ∧
    u = FreeAlgebra.ι k (Quot.mk _ P : S.StatedTangleClass) ∧ v = 1) ∨
  ∃ w ∈ Submodule.span k (statedSkeinRelations S θ k q),
    u = Finsupp.linearCombination k (FreeAlgebra.ι k) w ∧ v = 0

abbrev StatedSkeinAlgebra : Type _ :=
  RingQuot (statedStackRel S θ k q)

def StatedSkeinAlgebra.of
    (P : S.StatedTangle) : StatedSkeinAlgebra S θ k q :=
  RingQuot.mkAlgHom k _
    (FreeAlgebra.ι k (Quot.mk _ P : S.StatedTangleClass))

def StatedSkeinAlgebra.gradedPiece
    (P₀ : S.Tangle) : Submodule k (StatedSkeinAlgebra S θ k q) :=
  Submodule.span k
    {z | ∃ P : S.StatedTangle,
      P.HomologousModTwo P₀ ∧ z = StatedSkeinAlgebra.of S θ k q P}

def mullerStackRel
    (u v : FreeAlgebra k S.TangleClass) : Prop :=
  (∃ P₁ P₂ P : S.Tangle,
    P.ribbon = thickeningHalf X true '' P₁.ribbon ∪ thickeningHalf X false '' P₂.ribbon ∧
    u = FreeAlgebra.ι k (Quot.mk _ P₁ : S.TangleClass) *
      FreeAlgebra.ι k (Quot.mk _ P₂ : S.TangleClass) ∧
    v = FreeAlgebra.ι k (Quot.mk _ P : S.TangleClass)) ∨
  (∃ P : S.Tangle, P.ribbon = ∅ ∧
    u = FreeAlgebra.ι k (Quot.mk _ P : S.TangleClass) ∧ v = 1) ∨
  ∃ w ∈ Submodule.span k
    ({z | ∃ (c : C(SkeinCube, X × Icc (-1 : ℝ) 1)) (P P₀ P₁ : S.Tangle),
      IsTangleSkeinTripleAt S θ c P P₀ P₁ ∧
      z = .single (Quot.mk _ P) 1 - .single (Quot.mk _ P₀) ↑q - .single (Quot.mk _ P₁) ↑q⁻¹} ∪
    {z | ∃ c ∈ SkeinCube.orientedCharts θ, ∃ P P' : S.Tangle,
      P'.ribbon \ range c = P.ribbon \ range c ∧
      c ⁻¹' P.ribbon = ∅ ∧ c ⁻¹' P'.ribbon = unknotRibbon ∧
      z = .single (Quot.mk _ P') 1 + .single (Quot.mk _ P) (↑(q ^ 2) + ↑(q⁻¹ ^ 2))} ∪
    {z | ∃ e D, S.IsEdgeChart θ e D ∧ ∃ P : S.Tangle,
      (∀ x ∈ P.ends, x ∉ range D → x.1 ∈ range (S.edge e) → 1 / 4 < |(x.2 : ℝ)|) ∧
      D ⁻¹' P.ribbon = edgeRibbon (fun p => p.1 / 2) capPath ∧
      z = .single (Quot.mk _ P) 1} ∪
    {z | ∃ e D, S.IsEdgeChart θ e D ∧ ∃ P P' : S.Tangle,
      P'.ribbon \ range D = P.ribbon \ range D ∧
      (∀ x ∈ P.ends, x ∉ range D → x.1 ∈ range (S.edge e) → 1 / 4 < |(x.2 : ℝ)|) ∧
      D ⁻¹' P.ribbon = edgeRibbon (fun p => p.1 / 2) cutPath ∧
      D ⁻¹' P'.ribbon = edgeRibbon (fun p => p.1 * (1 + 2 * p.2) / 2) cutPath ∧
      z = .single (Quot.mk _ P) 1 - .single (Quot.mk _ P') ↑q}),
    u = Finsupp.linearCombination k (FreeAlgebra.ι k) w ∧ v = 0

abbrev MullerSkeinAlgebra : Type _ :=
  RingQuot (mullerStackRel S θ k q)

def MullerSkeinAlgebra.of
    (P : S.Tangle) : MullerSkeinAlgebra S θ k q :=
  RingQuot.mkAlgHom k _
    (FreeAlgebra.ι k (Quot.mk _ P : S.TangleClass))

end Kauffman
