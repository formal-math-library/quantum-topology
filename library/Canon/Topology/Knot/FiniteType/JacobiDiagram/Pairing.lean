import Canon.Topology.Knot.FiniteType.JacobiDiagram.Mixed


noncomputable section
open JacobiDiagram (HalfEdge)

def TangleSkeleton.tensor (X₁ X₂ : TangleSkeleton) : TangleSkeleton where
  circles := X₁.circles + X₂.circles
  arcs := X₁.arcs + X₂.arcs
  top := X₁.top + X₂.top
  bottom := X₁.bottom + X₂.bottom
  ends := (Equiv.prodCongr finSumFinEquiv.symm (Equiv.refl Bool)).trans <|
    (Equiv.sumProdDistrib _ _ _).trans <| (Equiv.sumCongr X₁.ends X₂.ends).trans <|
    (Equiv.sumSumSumComm _ _ _ _).trans (Equiv.sumCongr finSumFinEquiv finSumFinEquiv)

namespace JacobiDiagram
variable (R : Type*) [CommRing R] {X X₁ X₂ : TangleSkeleton} {Y Y₁ Y₂ : Type*}

def indexBound (D : JacobiDiagram X Y) : ℕ :=
  D.ends.sup fun | .inner v _ => v + 1 | .leg _ n => n + 1 | .foot _ t => t + 1

def HalfEdge.place (c : Fin X₁.circles ⊕ Fin X₁.arcs → (Fin X.circles ⊕ Fin X.arcs) × ℕ)
    (g : Y₁ → Y) (N o : ℕ) : HalfEdge X₁ Y₁ → HalfEdge X Y
  | .inner v k => .inner (o + v) k
  | .leg y n => .leg (g y) (o + n)
  | .foot j t => .foot (c j).1 ((c j).2 * N + t)

open Classical in
def juxtapose (c₁ : Fin X₁.circles ⊕ Fin X₁.arcs → (Fin X.circles ⊕ Fin X.arcs) × ℕ)
    (g₁ : Y₁ → Y) (c₂ : Fin X₂.circles ⊕ Fin X₂.arcs → (Fin X.circles ⊕ Fin X.arcs) × ℕ)
    (g₂ : Y₂ → Y) :
    (JacobiDiagram X₁ Y₁ →₀ R) →ₗ[R] (JacobiDiagram X₂ Y₂ →₀ R) →ₗ[R] (JacobiDiagram X Y →₀ R) :=
  Finsupp.linearCombination R fun D₁ => Finsupp.linearCombination R fun D₂ =>
    haveI : Nonempty (HalfEdge X₁ Y₁) := ⟨.inner 0 0⟩
    haveI : Nonempty (HalfEdge X₂ Y₂) := ⟨.inner 0 0⟩
    let f₁ := HalfEdge.place c₁ g₁ (D₁.indexBound + D₂.indexBound) (D₁.indexBound + D₂.indexBound)
    let f₂ := HalfEdge.place c₂ g₂ (D₁.indexBound + D₂.indexBound) 0
    ofPairing R (D₁.ends.image f₁ ∪ D₂.ends.image f₂) fun e =>
      if e ∈ D₁.ends.image f₁ then f₁ (D₁.pair (Function.invFunOn f₁ D₁.ends e))
      else f₂ (D₂.pair (Function.invFunOn f₂ D₂.ends e))

def tensorPairing : (JacobiDiagram X₁ Y →₀ R) →ₗ[R] (JacobiDiagram X₂ Y →₀ R) →ₗ[R]
    (JacobiDiagram (X₁.tensor X₂) Y →₀ R) :=
  juxtapose R (fun j => (Sum.map (Fin.castAdd _) (Fin.castAdd _) j, 0)) id
    (fun j => (Sum.map (Fin.natAdd _) (Fin.natAdd _) j, 0)) id

def stackProduct {n : ℕ} (ι : Fin n ↪ Fin X.arcs) :
    (JacobiDiagram (.linesCircles n 0) Empty →₀ R) →ₗ[R] (JacobiDiagram X Y →₀ R) →ₗ[R]
      (JacobiDiagram X Y →₀ R) :=
  juxtapose R (fun j => j.elim Fin.elim0 fun i => (.inr (ι i), 1)) Empty.elim (fun j => (j, 0)) id

open Classical in
def yEdges (D : JacobiDiagram X Y) (y : Y) : Finset (Sym2 (HalfEdge X Y)) :=
  (D.ends.filter fun e => ∃ n, e = .leg y n).image fun e => s(e, D.pair e)

open Classical in
def vacuumPart :
    (JacobiDiagram (.twist 0) Unit →₀ R) →ₗ[R] (JacobiDiagram (.twist 0) Empty →₀ R) :=
  Finsupp.linearCombination R fun D => if D.legIndices () = ∅ then
    transport R (fun | .inner v k => .inner v k | _ => .inner 0 0) D else 0

def IsHorizontal {n : ℕ} (D : JacobiDiagram (.linesCircles n 0) Empty) : Prop :=
  D.IsChordDiagram ∧ ∀ j t, .foot j t ∈ D.ends → ∃ j', j' ≠ j ∧ D.pair (.foot j t) = .foot j' t
end JacobiDiagram

namespace JacobiSpace
variable (R : Type*) [CommRing R]

def framingRelations (X : TangleSkeleton) (Y : Type*) : Submodule R (JacobiSpace R X Y) :=
  Submodule.span R ((fun D => Submodule.Quotient.mk (.single D 1)) '' {D | D.HasIsolatedChord})
end JacobiSpace

abbrev FramingFreeJacobiSpace (R : Type*) [CommRing R] (X : TangleSkeleton) (Y : Type*) :=
  JacobiSpace R X Y ⧸ JacobiSpace.framingRelations R X Y

structure SkeletonCover (X' X : TangleSkeleton) where
  base : Fin X'.circles ⊕ Fin X'.arcs → Fin X.circles ⊕ Fin X.arcs
  sheets : Fin X'.circles ⊕ Fin X'.arcs → ℕ
  sheets_pos : ∀ j, 0 < sheets j
  isLeft_base : ∀ j, (base j).isLeft = j.isLeft
  sheets_arc : ∀ a, sheets (.inr a) = 1
  base_surjective : Function.Surjective base

namespace SkeletonCover
variable (R : Type*) [CommRing R] {X' X : TangleSkeleton} {Y : Type*}

open Classical in
def pullback (φ : SkeletonCover X' X) : (JacobiDiagram X Y →₀ R) →ₗ[R] (JacobiDiagram X' Y →₀ R) :=
  Finsupp.linearCombination R fun D =>
    let F := D.ends.filter fun e => ∃ j t, e = .foot j t
    ∑ l ∈ F.pi (β := fun _ => (Fin X'.circles ⊕ Fin X'.arcs) × ℕ) (fun e => match e with
        | .foot j _ => (Finset.univ ×ˢ Finset.range (Finset.univ.sup φ.sheets)).filter
          fun p : (Fin X'.circles ⊕ Fin X'.arcs) × ℕ => φ.base p.1 = j ∧ p.2 < φ.sheets p.1
        | _ => ∅),
      JacobiDiagram.transport R (fun
        | .inner v k => .inner v k
        | .leg y n => .leg y n
        | .foot j t => if h : .foot j t ∈ F then
            .foot (l _ h).1 ((l _ h).2 * D.indexBound + t) else .inner 0 0) D

def IsDisconnected (φ : SkeletonCover X' X) (x : Fin X.circles ⊕ Fin X.arcs) (n : ℕ) : Prop :=
  (∀ j, φ.sheets j = 1) ∧ ∀ j, (Finset.univ.filter (φ.base · = j)).card = if j = x then n else 1

def connected (X : TangleSkeleton) (x : Fin X.circles) (n : ℕ) (hn : 0 < n) :
    SkeletonCover X X where
  base := id
  sheets j := if j = .inl x then n else 1
  sheets_pos j := by split_ifs <;> omega
  isLeft_base _ := rfl
  sheets_arc _ := if_neg Sum.inr_ne_inl
  base_surjective := Function.surjective_id
end SkeletonCover

def ClosedJacobiSpace.ofChords (R : Type*) [CommRing R] (n : ℕ) :
    (((TangleSkeleton.twist 0).withCircles 1).ChordGenerator n →₀ R) →ₗ[R] ClosedJacobiSpace R :=
  Submodule.mkQ _ ∘ₗ Finsupp.lmapDomain R R fun D =>
    ⟨D.1, fun e he => ⟨e, by obtain ⟨j, t, rfl⟩ := D.2.1 e he; rfl, .refl⟩⟩

def ClosedJacobiSpace.ofChordModule (R : Type*) [CommRing R] (n : ℕ)
    (h : TangleSkeleton.chordRelations R _ n ≤ LinearMap.ker (ofChords R n)) :
    ((TangleSkeleton.twist 0).withCircles 1).ChordModule R n →ₗ[R] ClosedJacobiSpace R :=
  Submodule.liftQ _ _ h
