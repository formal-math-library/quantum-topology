import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

open Set Topology
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (S : Type*) [TopologicalSpace S]
  [ChartedSpace H S] (P : Finset S)

def CurveDiagram.dom {α β : Type*} : α ⊕ β → Set ℝ := Sum.elim (fun _ ↦ Icc 0 1) fun _ ↦ univ

def CurveDiagram.openDom {α β : Type*} : α ⊕ β → Set ℝ := Sum.elim (fun _ ↦ Ioo 0 1) fun _ ↦ Ico 0 1

open CurveDiagram in
structure CurveDiagram [Fact (Module.finrank ℝ E = 2)] where
  nA : ℕ
  nL : ℕ
  path : Fin nA ⊕ Fin nL → ℝ → S
  contMDiffOn : ∀ c, ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (path c) (dom c)
  mfderivWithin_ne_zero : ∀ c, ∀ s ∈ dom c, mfderivWithin 𝓘(ℝ, ℝ) I (path c) (dom c) s ≠ 0
  periodic : ∀ j, Function.Periodic (path (.inr j)) 1
  end_mem : ∀ i, path (.inl i) 0 ∈ P ∧ path (.inl i) 1 ∈ P
  notMem : ∀ c, ∀ s ∈ openDom c, path c s ∉ I.boundary S ∪ ↑P
  simple : ∀ a b d : (Fin nA ⊕ Fin nL) × ℝ, a.2 ∈ openDom a.1 → b.2 ∈ openDom b.1 →
    d.2 ∈ openDom d.1 → path a.1 a.2 = path b.1 b.2 → path a.1 a.2 = path d.1 d.2 →
    a = b ∨ a = d ∨ b = d
  transverse : ∀ a b : (Fin nA ⊕ Fin nL) × ℝ, a.2 ∈ openDom a.1 → b.2 ∈ openDom b.1 → a ≠ b →
    path a.1 a.2 = path b.1 b.2 → LinearIndependent ℝ
      ![(mfderiv 𝓘(ℝ, ℝ) I (path a.1) a.2 (1 : ℝ) : E), mfderiv 𝓘(ℝ, ℝ) I (path b.1) b.2 (1 : ℝ)]
  doublePoints_finite : {x : S | ∃ a b : (Fin nA ⊕ Fin nL) × ℝ, a ≠ b ∧ a.2 ∈ openDom a.1 ∧
    b.2 ∈ openDom b.1 ∧ path a.1 a.2 = x ∧ path b.1 b.2 = x}.Finite

namespace CurveDiagram

variable [Fact (Module.finrank ℝ E = 2)] {I S P} (D : CurveDiagram I S P)

variable (I S P) in
def empty : CurveDiagram I S P where
  nA := 0
  nL := 0
  path c := c.elim Fin.elim0 Fin.elim0
  contMDiffOn c := c.elim Fin.elim0 Fin.elim0
  mfderivWithin_ne_zero c := c.elim Fin.elim0 Fin.elim0
  periodic j := j.elim0
  end_mem i := i.elim0
  notMem c := c.elim Fin.elim0 Fin.elim0
  simple a := a.1.elim Fin.elim0 Fin.elim0
  transverse a := a.1.elim Fin.elim0 Fin.elim0
  doublePoints_finite := finite_empty.subset fun _ ⟨a, _⟩ ↦ a.1.elim Fin.elim0 Fin.elim0

def support : Set S := ⋃ c, D.path c '' dom c

def Connected : Prop := D.nA + D.nL = 1

@[inherit_doc Connected] def IsArc : Prop := D.nA = 1 ∧ D.nL = 0

@[inherit_doc Connected] def IsLoop : Prop := D.nA = 0 ∧ D.nL = 1

def cross : Set S := {x | ∃ a b : (Fin D.nA ⊕ Fin D.nL) × ℝ, a ≠ b ∧ a.2 ∈ openDom a.1 ∧
  b.2 ∈ openDom b.1 ∧ D.path a.1 a.2 = x ∧ D.path b.1 b.2 = x}

def IsReparam (γ : Fin D.nA ⊕ Fin D.nL → ℝ → S) (D' : CurveDiagram I S P) : Prop :=
  ∃ (σA : Fin D.nA ≃ Fin D'.nA) (σL : Fin D.nL ≃ Fin D'.nL), ∀ c, ∃ ρ : ℝ ≃ₜ ℝ,
    ρ '' dom c = dom (Equiv.sumCongr σA σL c) ∧
      (c.isRight → (∀ s, ρ (s + 1) = ρ s + 1) ∨ ∀ s, ρ (s + 1) = ρ s - 1) ∧
      ∀ s ∈ dom c, γ c s = D'.path (Equiv.sumCongr σA σL c) (ρ s)

def AmbientIsotopic (D' : CurveDiagram I S P) : Prop :=
  ∃ h : unitInterval → S ≃ₜ S, Continuous (fun p : unitInterval × S ↦ h p.1 p.2) ∧
    h 0 = Homeomorph.refl S ∧ (∀ t, ∀ x ∈ P, h t x = x) ∧
      D.IsReparam (fun c s ↦ h 1 (D.path c s)) D'

variable (I S P) in
def AmbientClass : Type _ := Quot (AmbientIsotopic (I := I) (S := S) (P := P))

structure Deformation (D' : CurveDiagram I S P) where
  F : Fin D.nA ⊕ Fin D.nL → ℝ × ℝ → S
  continuousOn : ∀ c, ContinuousOn (F c) (Icc 0 1 ×ˢ dom c)
  zero : ∀ c, ∀ s ∈ dom c, F c (0, s) = D.path c s
  one : D.IsReparam (fun c s ↦ F c (1, s)) D'
  periodic : ∀ j t, Function.Periodic (fun s ↦ F (.inr j) (t, s)) 1
  end_mem : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, F (.inl i) (t, 0) ∈ P ∧ F (.inl i) (t, 1) ∈ P
  notMem : ∀ c, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ openDom c, F c (t, s) ∉ P

def Homotopic (D' : CurveDiagram I S P) : Prop := Nonempty (D.Deformation D')

def RegularlyIsotopic (D' : CurveDiagram I S P) : Prop :=
  ∃ d : D.Deformation D', ∀ c, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (d.F c) (Icc 0 1 ×ˢ dom c) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ dom c,
      mfderivWithin 𝓘(ℝ, ℝ) I (fun s ↦ d.F c (t, s)) (dom c) s ≠ 0 ∧
        (s ∈ openDom c → d.F c (t, s) ∉ I.boundary S)

variable (I S P) in
def RegularIsotopyClass : Type _ :=
  Quot fun D D' : CurveDiagram I S P ↦ D.AmbientIsotopic D' ∨ D.RegularlyIsotopic D'

def IsTrivialComponent (c : Fin D.nA ⊕ Fin D.nL) : Prop :=
  ∃ (F : ℝ × ℝ → S) (x : S), ContinuousOn F (Icc 0 1 ×ˢ dom c) ∧
    (∀ s ∈ dom c, F (0, s) = D.path c s ∧ F (1, s) = x) ∧
    ((∀ t ∈ Ico (0 : ℝ) 1, ∀ s ∈ openDom c, F (t, s) ∉ P) ∧ (c.isRight → x ∉ P)) ∧
    Sum.elim (fun _ ↦ ∀ t ∈ Icc (0 : ℝ) 1, F (t, 0) = D.path c 0 ∧ F (t, 1) = D.path c 1)
      (fun _ ↦ ∀ t, Function.Periodic (fun s ↦ F (t, s)) 1) c

variable (S) in
def IsClosedDisc (K : Set S) : Prop :=
  ∃ e : Metric.closedBall (0 : ℂ) 1 → S, IsEmbedding e ∧ range e = K

noncomputable def ncomp (A : Set S) : ℕ := Nat.card (ConnectedComponents A)

def OnStrand (K : Set S) (y z x : S) : Prop :=
  ∃ c, ∃ s ∈ dom c, ∃ s' ∈ dom c, ∃ t ∈ Icc s s', D.path c '' Icc s s' ⊆ K ∧ D.path c t = x ∧
    (D.path c s = y ∧ D.path c s' = z ∨ D.path c s = z ∧ D.path c s' = y)

inductive ReidemeisterKind
  | r0
  | r1
  | r1b
  | r2
  | r2b
  | r3
  deriving DecidableEq

def IsMove (k : ReidemeisterKind) (D' : CurveDiagram I S P) : Prop :=
  ∃ K, IsClosedDisc S K ∧ D.support \ interior K = D'.support \ interior K ∧
    let R := D.support ∩ frontier K; let X := D.cross ∩ K; let X' := D'.cross ∩ K
    let A := D.support ∩ K; let A' := D'.support ∩ K
    let T := ∀ y ∈ R, y ∈ closure (D.support \ K) ∧ y ∈ closure (D.support ∩ interior K) ∧
      y ∈ closure (D'.support ∩ interior K)
    let J := ∀ y ∈ R, ∀ z ∈ R, D.OnStrand K y z y ↔ D'.OnStrand K y z y
    let Q := (P : Set S) ∩ K
    T ∧ match k with
    | .r0 => Q = ∅ ∧ R = ∅ ∧ X = ∅ ∧ ncomp A = 1 ∧ A' = ∅
    | .r1 => Q = ∅ ∧ R.ncard = 2 ∧ X.ncard = 1 ∧ X' = ∅ ∧ ncomp A = 1 ∧ ncomp A' = 1
    | .r1b => ∃ p ∈ P, Q = {p} ∧ X = ∅ ∧ A' ⊆ A ∧ IsConnected (A \ (D'.support ∪ {p})) ∧
        p ∈ closure (A \ D'.support) ∧ (∀ x ∈ A, ∃ y ∈ R ∪ {p}, D.OnStrand K p y x) ∧
        p ∈ interior K
    | .r2 => Q = ∅ ∧ R.ncard = 4 ∧ X.ncard = 2 ∧ X' = ∅ ∧ ncomp A = 1 ∧ ncomp A' = 2 ∧ J
    | .r2b => ∃ p ∈ P, Q = {p} ∧ X.ncard = 1 ∧ X' = ∅ ∧ J ∧ p ∈ interior K ∧
        (∀ x ∈ A, ∃ y ∈ R ∪ {p}, D.OnStrand K p y x) ∧
        (∀ x ∈ A', ∃ y ∈ R ∪ {p}, D'.OnStrand K p y x) ∧
        (∀ x, D.OnStrand K p p x ↔ D'.OnStrand K p p x) ∧
        ∀ x ∈ X, ∃ y ∈ R, ∃ z ∈ R, y ≠ z ∧ D.OnStrand K p y x ∧ D.OnStrand K p z x
    | .r3 => Q = ∅ ∧ R.ncard = 6 ∧ X.ncard = 3 ∧ X'.ncard = 3 ∧ ncomp A = 1 ∧ ncomp A' = 1 ∧ J ∧
        (∃ y ∈ R, ∃ y₁ ∈ R, ∃ z₁ ∈ R, ∃ x x',
          {w ∈ X | {v ∈ X | D.OnStrand K y w v} = {w}} = {x} ∧
          {w ∈ X' | {v ∈ X' | D'.OnStrand K y w v} = {w}} = {x'} ∧
          ¬ (D.OnStrand K y₁ z₁ x ↔ D'.OnStrand K y₁ z₁ x')) ∧
        (∀ y ∈ R, ∀ z ∈ R, y ≠ z → D.OnStrand K y z y → {x ∈ X | D.OnStrand K y z x}.ncard = 2) ∧
        ∀ y ∈ R, ∀ z ∈ R, y ≠ z → D'.OnStrand K y z y → {x ∈ X' | D'.OnStrand K y z x}.ncard = 2

def ReidemeisterMove (D' : CurveDiagram I S P) : Prop := ∃ k, D.IsMove k D' ∨ D'.IsMove k D

def IsReduction (D' : CurveDiagram I S P) : Prop := ∃ k, D.IsMove k D'

def IsStrictReduction (D' : CurveDiagram I S P) : Prop := ∃ k ≠ .r3, D.IsMove k D'

def ReducesTo (D' : CurveDiagram I S P) : Prop :=
  Relation.ReflTransGen
    (fun D₁ D₂ ↦ D₁.IsReduction D₂ ∨ D₁.AmbientIsotopic D₂ ∨ D₂.AmbientIsotopic D₁) D D'

def IsResolution (x : S) (D' : CurveDiagram I S P) : Prop :=
  ∃ K, IsClosedDisc S K ∧ x ∈ interior K ∧ D.support \ interior K = D'.support \ interior K ∧
    (P : Set S) ∩ K = ∅ ∧ D.cross ∩ K = {x} ∧ (D.support ∩ frontier K).ncard = 4 ∧
    ncomp (D.support ∩ K) = 1 ∧ ncomp ((D.support ∩ K) \ {x}) = 4 ∧ D'.cross ∩ K = ∅ ∧
    ncomp (D'.support ∩ K) = 2

def IsConnectedResolution (x : S) (D' : CurveDiagram I S P) : Prop :=
  D.IsResolution x D' ∧ D'.nA + D'.nL ≤ D.nA + D.nL

def IsDisconnectedResolution (x : S) (D' : CurveDiagram I S P) : Prop :=
  D.IsResolution x D' ∧ D.nA + D.nL < D'.nA + D'.nL

def IsUnion (D₁ D₂ : CurveDiagram I S P) : Prop :=
  ∃ (eA : Fin D.nA ≃ Fin D₁.nA ⊕ Fin D₂.nA) (eL : Fin D.nL ≃ Fin D₁.nL ⊕ Fin D₂.nL),
    (∀ i, D.path (.inl i) = Sum.elim (D₁.path ∘ .inl) (D₂.path ∘ .inl) (eA i)) ∧
      ∀ j, D.path (.inr j) = Sum.elim (D₁.path ∘ .inr) (D₂.path ∘ .inr) (eL j)

namespace RegularIsotopyClass

def IsProduct (C₁ C₂ C : RegularIsotopyClass I S P) : Prop :=
  ∃ D₁ D₂ D : CurveDiagram I S P, Quot.mk _ D₁ = C₁ ∧ Quot.mk _ D₂ = C₂ ∧ Quot.mk _ D = C ∧
    D.IsUnion D₁ D₂

open Classical in
noncomputable instance : Mul (RegularIsotopyClass I S P) :=
  ⟨fun C₁ C₂ ↦ if h : ∃ C, IsProduct C₁ C₂ C then h.choose else C₁⟩

instance : One (RegularIsotopyClass I S P) := ⟨Quot.mk _ (empty I S P)⟩

end RegularIsotopyClass

end CurveDiagram
