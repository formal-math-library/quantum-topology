import Canon.Skein.AmbientIsotopy
import Canon.Skein.Surfaces
import Mathlib.Data.Set.Card
import Mathlib.Topology.Homotopy.Contractible

namespace Canon.Skein

open Set Topology unitInterval

abbrev TrackInterval : Set ℝ := Icc (-1) 1

variable (M : Type*) [TopologicalSpace M] (bdry : Set M)

structure FramedLink where
  n : ℕ
  toFun : C(Fin n × Circle × I, M)
  isEmbedding : IsEmbedding toFun
  notMem : ∀ x, toFun x ∉ bdry
  tame : ∃ T : C(Fin n × Circle × I × TrackInterval, M), IsEmbedding T ∧
    ∀ x (u : TrackInterval), (u : ℝ) = 0 → T (x.1, x.2.1, x.2.2, u) = toFun x

variable {M bdry}

def FramedLink.ribbon (L : FramedLink M bdry) : Set M := range L.toFun

def FramedLink.Isotopic (L L' : FramedLink M bdry) : Prop :=
  AmbientIsotopic M bdry L.ribbon L'.ribbon

def unknotAnnulus : Set (TrackInterval × TrackInterval × TrackInterval) :=
  {x | (x.2.2 : ℝ) = 0 ∧ max |(x.1 : ℝ)| |(x.2.1 : ℝ)| ∈ Icc (1 / 4) (1 / 2)}

def FramedLink.IsUnionUnknot (L L' : FramedLink M bdry) : Prop :=
  ∃ β : C(TrackInterval × TrackInterval × TrackInterval, M), IsEmbedding β ∧
    Disjoint (range β) (L.ribbon ∪ bdry) ∧ L'.ribbon = L.ribbon ∪ β '' unknotAnnulus

variable (M bdry)

def FramedLinkClass : Type _ := Quot (FramedLink.Isotopic (M := M) (bdry := bdry))

structure SpecialFramedArc (γ₀ γ₁ : I → M) where
  toFun : C(I × I, M)
  isEmbedding : IsEmbedding toFun
  start_mem : ∀ s, γ₀ s ∈ bdry
  finish_mem : ∀ s, γ₁ s ∈ bdry
  start : ∀ s, toFun (s, 0) = γ₀ s
  finish : ∀ s, toFun (s, 1) = γ₁ s
  interior : ∀ s t, t ≠ 0 → t ≠ 1 → toFun (s, t) ∉ bdry
  tame : ∃ T : C(I × I × TrackInterval, M), IsEmbedding T ∧
    ∀ s t (u : TrackInterval), (u : ℝ) = 0 → T (s, t, u) = toFun (s, t)

structure RelativeFramedLink (γ₀ γ₁ : I → M) where
  arc : SpecialFramedArc M bdry γ₀ γ₁
  link : FramedLink M bdry
  disjoint : Disjoint (range arc.toFun) link.ribbon

variable {M bdry}

def RelativeFramedLink.Isotopic {γ₀ γ₁ : I → M} (R R' : RelativeFramedLink M bdry γ₀ γ₁) :
    Prop :=
  AmbientIsotopic M bdry (range R.arc.toFun ∪ R.link.ribbon) (range R'.arc.toFun ∪ R'.link.ribbon)

variable (M bdry)

def RelativeFramedLinkClass (γ₀ γ₁ : I → M) : Type _ :=
  Quot (RelativeFramedLink.Isotopic (M := M) (bdry := bdry) (γ₀ := γ₀) (γ₁ := γ₁))

variable (F : Type*) [TopologicalSpace F] (bF : Set F)

def thickenedBoundary : Set (F × TrackInterval) :=
  {p | p.1 ∈ bF ∨ (p.2 : ℝ) = -1 ∨ (p.2 : ℝ) = 1}

abbrev FiniteTypeSurface.FramedLinkClass (S : FiniteTypeSurface) : Type :=
  Canon.Skein.FramedLinkClass (S × TrackInterval) (thickenedBoundary S ∅)

noncomputable def Curve.verticalFraming {S : FiniteTypeSurface}
    (A : C(Circle × TrackInterval, S)) (hA : IsEmbedding A) : S.FramedLinkClass :=
  have hh : IsEmbedding fun t : I => (⟨(t : ℝ) - 1 / 2, by
      constructor <;> linarith [unitInterval.nonneg t, unitInterval.le_one t]⟩ : TrackInterval) :=
    Function.LeftInverse.isEmbedding (f := fun u : TrackInterval =>
      projIcc 0 1 zero_le_one ((u : ℝ) + 1 / 2))
      (fun t => by simp only [one_div, sub_add_cancel, projIcc_of_mem _ t.2, Subtype.coe_eta])
      (by fun_prop) (by fun_prop)
  have hT : IsEmbedding fun x : Fin 1 × Circle × I × TrackInterval =>
      (A (x.2.1, x.2.2.2), (⟨(x.2.2.1 : ℝ) - 1 / 2, by
        constructor <;> linarith [unitInterval.nonneg x.2.2.1, unitInterval.le_one x.2.2.1]⟩ :
          TrackInterval)) :=
    (hA.prodMap hh).comp (Function.LeftInverse.isEmbedding
      (f := fun y : (Circle × TrackInterval) × I => ((0 : Fin 1), y.1.1, y.2, y.1.2))
      (g := fun x : Fin 1 × Circle × I × TrackInterval => ((x.2.1, x.2.2.2), x.2.2.1))
      (fun x => by ext <;> simp only [Fin.isValue, Fin.val_eq_zero, Subsingleton.elim x.1 0])
      (by fun_prop) (by fun_prop))
  Quot.mk _
    { n := 1
      toFun := ⟨fun x => (A (x.2.1, ⟨0, by norm_num⟩), ⟨(x.2.2 : ℝ) - 1 / 2, by
        constructor <;> linarith [unitInterval.nonneg x.2.2, unitInterval.le_one x.2.2]⟩),
        by fun_prop⟩
      isEmbedding := hT.comp (Function.LeftInverse.isEmbedding
        (g := fun x : Fin 1 × Circle × I => (x.1, x.2.1, x.2.2, (⟨0, by norm_num⟩ : TrackInterval)))
        (f := fun y => (y.1, y.2.1, y.2.2.1)) (fun _ => rfl) (by fun_prop) (by fun_prop))
      notMem := fun x h => by
        rcases h with h | h | h
        · exact h
        all_goals
          have h' : (x.2.2 : ℝ) - 1 / 2 = _ := h
          linarith [unitInterval.nonneg x.2.2, unitInterval.le_one x.2.2]
      tame := ⟨⟨_, hT.continuous⟩, hT, fun x u hu => by
        have : u = ⟨0, by norm_num⟩ := Subtype.ext hu
        subst this
        rfl⟩ }

abbrev BorderedSurface.FramedLinkClass (S : BorderedSurface) : Type :=
  Canon.Skein.FramedLinkClass (S.Carrier × TrackInterval) (thickenedBoundary _ S.boundary)

structure SimpleDiagram where
  n : ℕ
  curves : C(Fin n × Circle, F)
  isEmbedding : IsEmbedding curves
  notMem : ∀ x, curves x ∉ bF
  nontrivial : ∀ i, ¬ (curves.comp ⟨fun z => (i, z), by fun_prop⟩).Nullhomotopic

variable {F bF}

def SimpleDiagram.Isotopic (D D' : SimpleDiagram F bF) : Prop :=
  AmbientIsotopic F bF (range D.curves) (range D'.curves)

def SimpleDiagram.IsVerticalLift (D : SimpleDiagram F bF)
    (L : FramedLink (F × TrackInterval) (thickenedBoundary F bF)) : Prop :=
  L.ribbon = {p | p.1 ∈ range D.curves ∧ |(p.2 : ℝ)| ≤ 1 / 2}

def SimpleDiagram.IsBoundaryParallel (D : SimpleDiagram F bF) (i : Fin D.n) : Prop :=
  ∃ A : C(Circle × I, F), IsEmbedding A ∧
    A '' {x | x.2 = 0} = D.curves '' {x | x.1 = i} ∧ A '' {x | x.2 = 1} ⊆ bF

def SimpleDiagram.IsPeripheral {S : FiniteTypeSurface} (D : SimpleDiagram S (∅ : Set S)) :
    Prop :=
  ∀ i, FiniteTypeSurface.IsPeripheral (D.curves.comp ⟨fun z => (i, z), by fun_prop⟩)

variable (F bF)

def SimpleDiagramClass : Type _ := Quot (SimpleDiagram.Isotopic (F := F) (bF := bF))

def simpleDiagramClassNoBoundaryParallel : Set (SimpleDiagramClass F bF) :=
  {c | ∃ D : SimpleDiagram F bF, Quot.mk _ D = c ∧ ∀ i, ¬ D.IsBoundaryParallel i}

def peripheralSimpleDiagramClasses (S : FiniteTypeSurface) :
    Set (SimpleDiagramClass S (∅ : Set S)) :=
  {c | ∃ D : SimpleDiagram S (∅ : Set S), Quot.mk _ D = c ∧ D.IsPeripheral}

structure RelativeLinkInSurface (γ₀ γ₁ : I → F) where
  loops : SimpleDiagram F bF
  arc : C(I, F)
  isEmbedding : IsEmbedding arc
  isEmbedding_start : IsEmbedding γ₀
  isEmbedding_finish : IsEmbedding γ₁
  start_mem : ∀ s, γ₀ s ∈ bF
  finish_mem : ∀ s, γ₁ s ∈ bF
  disjoint_ends : Disjoint (range γ₀) (range γ₁)
  same_component :
    range γ₀ ∪ range γ₁ ⊆ connectedComponentIn bF (γ₀ ⟨1 / 2, by norm_num, by norm_num⟩)
  start : arc 0 = γ₀ ⟨1 / 2, by norm_num, by norm_num⟩
  finish : arc 1 = γ₁ ⟨1 / 2, by norm_num, by norm_num⟩
  interior : ∀ t, t ≠ 0 → t ≠ 1 → arc t ∉ bF
  disjoint : Disjoint (range arc) (range loops.curves)

variable {F bF}

def RelativeLinkInSurface.Isotopic {γ₀ γ₁ : I → F} (K K' : RelativeLinkInSurface F bF γ₀ γ₁) :
    Prop :=
  AmbientIsotopic F bF (range K.arc ∪ range K.loops.curves) (range K'.arc ∪ range K'.loops.curves)

def RelativeLinkInSurface.IsThickening {γ₀ γ₁ : I → F} (K : RelativeLinkInSurface F bF γ₀ γ₁)
    (R : RelativeFramedLink (F × TrackInterval) (thickenedBoundary F bF)
      (fun s => (γ₀ s, ⟨0, by norm_num⟩)) (fun s => (γ₁ s, ⟨0, by norm_num⟩))) : Prop :=
  range R.arc.toFun ∪ R.link.ribbon ⊆ {p | (p.2 : ℝ) = 0} ∧
    (∀ t, R.arc.toFun (⟨1 / 2, by norm_num, by norm_num⟩, t) = (K.arc t, ⟨0, by norm_num⟩)) ∧
    range (fun x : Fin R.link.n × Circle =>
      R.link.toFun (x.1, x.2, ⟨1 / 2, by norm_num, by norm_num⟩)) =
      range K.loops.curves ×ˢ {⟨0, by norm_num⟩}

variable (F bF)

def RelativeLinkInSurfaceClass (γ₀ γ₁ : I → F) : Type _ :=
  Quot (RelativeLinkInSurface.Isotopic (F := F) (bF := bF) (γ₀ := γ₀) (γ₁ := γ₁))

variable {F bF}

def IsTrivialSpecialArc (γ : I → F) {γ₀ γ₁ : I → F × TrackInterval}
    (K : SpecialFramedArc (F × TrackInterval) (thickenedBoundary F bF) γ₀ γ₁) : Prop :=
  ∀ s t, (K.toFun (s, t)).1 = γ s ∧ ((K.toFun (s, t)).2 : ℝ) = 1 - 2 * t

def IsUnionTrivialArc (D : Set F) (γ : I → F)
    (L : FramedLink (F × TrackInterval) (thickenedBoundary F bF)) {γ₀ γ₁ : I → F × TrackInterval}
    (R : RelativeFramedLink (F × TrackInterval) (thickenedBoundary F bF) γ₀ γ₁) : Prop :=
  (∃ δ : C(I × I, F), IsEmbedding δ ∧ range δ = D ∧ (∀ s, δ (s, 0) ∈ bF) ∧
    ∀ s u, u ≠ 0 → δ (s, u) ∉ bF) ∧
  (∀ s, γ s ∈ D) ∧ IsTrivialSpecialArc γ R.arc ∧ L.Isotopic R.link ∧
    Disjoint R.link.ribbon (D ×ˢ univ)

def handleBoundary (g k : ℕ) : Set (HandleSurface g k) :=
  {x | ∃ z : Disc, ‖(z : ℂ)‖ = 1 ∧ Quot.mk _ (.inl z) = x ∧
    ∀ j < 2 * (2 * g + k), ∀ s : I, s ≠ 0 → s ≠ 1 → footPoint (2 * g + k) j s ≠ z} ∪
  {x | ∃ h t s, (s = 0 ∨ s = 1) ∧ Quot.mk _ (.inr (h, t, s)) = x}

def handleCocore (g k : ℕ) (h : Fin (2 * g + k)) : Set (HandleSurface g k) :=
  {x | ∃ t s : I, (t : ℝ) = 1 / 2 ∧ Quot.mk _ (.inr (h, t, s)) = x}

structure StandardKnot (g k : ℕ) where
  type : Finset (Fin (2 * g + k))
  knot : SimpleDiagram (HandleSurface g k) (handleBoundary g k)
  one_component : knot.n = 1
  meets : ∀ h, (h ∈ type → (range knot.curves ∩ handleCocore g k h).encard = 1) ∧
    (h ∉ type → Disjoint (range knot.curves) {x | ∃ p : I × I, Quot.mk _ (.inr (h, p)) = x})
  passes : ∀ h ∈ type, ∃ β : C(I, I × I), (β 0).1 = 0 ∧ (β 1).1 = 1 ∧
    range knot.curves ∩ {x | ∃ p : I × I, Quot.mk _ (.inr (h, p)) = x} =
      range fun τ => (Quot.mk _ (.inr (h, β τ)) : HandleSurface g k)
  overlap : ∀ (i : ℕ) (a b : Fin (2 * g + k)), i < g → (a : ℕ) = 2 * i → (b : ℕ) = 2 * i + 1 →
    a ∈ type → b ∈ type →
    ∃ δ : C(I, Disc), (∃ s : I, δ 0 = footPoint (2 * g + k) (4 * i + 1) s) ∧
      (∃ s : I, δ 1 = footPoint (2 * g + k) (4 * i + 2) s) ∧
      ∀ τ, (Quot.mk _ (.inl (δ τ)) : HandleSurface g k) ∈ range knot.curves

end Canon.Skein
