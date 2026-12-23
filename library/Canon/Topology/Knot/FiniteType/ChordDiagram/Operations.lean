import Canon.Topology.Knot.FiniteType.ChordDiagram.Skeleton
import Mathlib.LinearAlgebra.TensorAlgebra.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.Order.ToIntervalMod

noncomputable section

open Set unitInterval Real
open scoped TensorProduct

namespace TangleSkeleton

variable (X Y : TangleSkeleton)

abbrev Component : Type := Fin X.circles ⊕ Fin X.arcs

def component : X.Point → X.Component := Sum.map Prod.fst Prod.fst

def reverse (C : X.Component) : TangleSkeleton :=
  { X with ends := (Function.Involutive.toPerm
      (fun p : Fin X.arcs × Bool => (p.1, if (.inr p.1 : X.Component) = C then !p.2 else p.2))
      fun p => by
        by_cases h : (.inr p.1 : X.Component) = C <;>
          simp only [h, ↓reduceIte, Bool.not_not, Prod.mk.eta]).trans X.ends }

def reversePoint (C : X.Component) : X.Point → (X.reverse C).Point :=
  Sum.map (fun p => (p.1, if (.inl p.1 : X.Component) = C then p.2⁻¹ else p.2))
    fun p => (p.1, if (.inr p.1 : X.Component) = C then σ p.2 else p.2)

def disjUnion : TangleSkeleton where
  circles := X.circles + Y.circles
  arcs := X.arcs + Y.arcs
  top := X.top + Y.top
  bottom := X.bottom + Y.bottom
  ends :=
    ((Equiv.prodCongr finSumFinEquiv.symm (.refl _)).trans (Equiv.sumProdDistrib _ _ _)).trans <|
    (Equiv.sumCongr X.ends Y.ends).trans <| (Equiv.sumSumSumComm _ _ _ _).trans <|
      Equiv.sumCongr finSumFinEquiv finSumFinEquiv

def disjUnionEquiv : (X.disjUnion Y).Point ≃ X.Point ⊕ Y.Point :=
  (Equiv.sumCongr
    ((Equiv.prodCongr finSumFinEquiv.symm (.refl _)).trans (Equiv.sumProdDistrib _ _ _))
    ((Equiv.prodCongr finSumFinEquiv.symm (.refl _)).trans (Equiv.sumProdDistrib _ _ _))).trans
    (Equiv.sumSumSumComm _ _ _ _)

/-- The skeleton `X` with `m C` parallel copies in place of each component `C`, all oriented as `C`
is; the components `C` with `m C = 0` are left out. The components keep their order, the copies of
one component being numbered in a row, and so do the boundary points: where an arc of `X` ends, its
copies end side by side, the first copy on the left. Only at the right end of an arc that has both
ends on one line is the first copy on the right, so that the copies lie inside one another. -/
def _root_.ComplementaryLemmas.cabledSkeleton (m : X.Component → ℕ) : TangleSkeleton where
  circles := ∑ i : Fin X.circles, m (.inl i)
  arcs := ∑ j, m (.inr j)
  top := ∑ a, m (.inr (X.ends.symm (.inl a)).1)
  bottom := ∑ a, m (.inr (X.ends.symm (.inr a)).1)
  ends := Equiv.symm <|
    (Equiv.sumCongr finSigmaFinEquiv.symm finSigmaFinEquiv.symm).trans <|
    (Equiv.sumSigmaDistrib fun s => Fin (m (.inr (X.ends.symm s).1))).symm.trans <|
    (Equiv.sigmaCongrLeft X.ends.symm (β := fun p => Fin (m (.inr p.1)))).trans <|
    (Equiv.sigmaCongrRight fun p =>
      if Sum.LiftRel (· < ·) (· < ·) (X.ends (p.1, !p.2)) (X.ends p) then Fin.revPerm
      else .refl _).trans <|
    (⟨fun e => (⟨e.1.1, e.2⟩, e.1.2), fun q => ⟨(q.1.1, q.2), q.1.2⟩, fun _ => rfl, fun _ => rfl⟩ :
      (Σ p : Fin X.arcs × Bool, Fin (m (.inr p.1))) ≃ (Σ j, Fin (m (.inr j))) × Bool).trans <|
    Equiv.prodCongr finSigmaFinEquiv (.refl _)

/-- The point over `p` on the copy with the number `k` of the component of `p`. -/
def _root_.ComplementaryLemmas.cabledPoint (m : X.Component → ℕ) :
    (p : X.Point) → Fin (m (X.component p)) → (ComplementaryLemmas.cabledSkeleton X m).Point
  | .inl (i, z), k => .inl (finSigmaFinEquiv ⟨i, k⟩, z)
  | .inr (j, t), k => .inr (finSigmaFinEquiv ⟨j, k⟩, t)

/-- The component `C` of `X` as a skeleton of its own: a circle, or an arc with the orientation that
it has in `X`, whose ends lie on the same lines as there and, when they lie on one line, in the same
order. -/
def componentSkeleton (C : X.Component) : TangleSkeleton :=
  ComplementaryLemmas.cabledSkeleton X (Pi.single C 1)

/-- A point of the component `C` as a point of the skeleton of `C` alone. -/
def componentPoint (C : X.Component) (p : {p : X.Point // X.component p = C}) :
    (X.componentSkeleton C).Point :=
  ComplementaryLemmas.cabledPoint X _ p ⟨0, by rw [p.2, Pi.single_eq_same]; exact Nat.one_pos⟩

/-- The skeleton `X` with two parallel copies of the component `C` in place of `C`. At each end of
`C` the two copies end next to each other; the other boundary points keep their order. -/
def double (C : X.Component) : TangleSkeleton :=
  ComplementaryLemmas.cabledSkeleton X (1 + Pi.single C 1)

/-- The inclusion of `X` in the skeleton with `C` doubled that runs through the first copy of `C`
for `b = false` and through the second for `b = true`. -/
def doubleSection (C : X.Component) (b : Bool) (p : X.Point) : (X.double C).Point :=
  ComplementaryLemmas.cabledPoint X _ p ⟨if b ∧ X.component p = C then 1 else 0, by
    rw [Pi.add_apply, Pi.one_apply]
    by_cases h : X.component p = C
    · rw [h, Pi.single_eq_same]
      split_ifs <;> omega
    · rw [if_neg fun h' => h h'.2]
      omega⟩

def eraseCircle (_C : Fin X.circles) : TangleSkeleton := { X with circles := X.circles - 1 }

def connectedSumPoint (C : Fin X.circles) (C' : Fin Y.circles) (z₀ z₀' : Circle) :
    X.Point ⊕ Y.Point → ((X.eraseCircle C).disjUnion Y).Point := fun q =>
  let θ : Circle → ℝ := fun u => toIcoMod two_pi_pos 0 (Complex.arg u)
  ((X.eraseCircle C).disjUnionEquiv Y).symm <| match q with
  | .inl (.inl (i, z)) => if h : i = C then .inr (.inl (C', z₀' * Circle.exp (θ (z / z₀) / 2)))
      else .inl (.inl (⟨if i.1 < C.1 then i.1 else i.1 - 1, by
        have := i.2; have := C.2; have : i.1 ≠ C.1 := fun e => h (Fin.ext e)
        change _ < X.circles - 1; split_ifs <;> omega⟩, z))
  | .inl (.inr q) => .inl (.inr q)
  | .inr (.inl (i, w)) =>
      .inr (.inl (i, if i = C' then z₀' * Circle.exp (π + θ (w / z₀') / 2) else w))
  | .inr (.inr q) => .inr (.inr q)

def connectedSumArcPoint (C : Fin X.circles) (C' : Fin Y.arcs) (z₀ : Circle) (t₀ : I) :
    X.Point ⊕ Y.Point → ((X.eraseCircle C).disjUnion Y).Point := fun q =>
  ((X.eraseCircle C).disjUnionEquiv Y).symm <| match q with
  | .inl (.inl (i, z)) => if h : i = C then
      .inr (.inr (C', ⟨(t₀ : ℝ) / 2 +
        toIcoMod two_pi_pos 0 (Complex.arg ((z / z₀ : Circle) : ℂ)) / (4 * π), by
          obtain ⟨h0, h1⟩ := toIcoMod_mem_Ico two_pi_pos 0 (Complex.arg ((z / z₀ : Circle) : ℂ))
          have hπ := pi_pos
          have hle : toIcoMod two_pi_pos 0 (Complex.arg ((z / z₀ : Circle) : ℂ)) / (4 * π) ≤
              1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
          exact ⟨add_nonneg (div_nonneg t₀.2.1 two_pos.le) (div_nonneg h0 (by positivity)),
            by linarith [t₀.2.2]⟩⟩))
      else .inl (.inl (⟨if i.1 < C.1 then i.1 else i.1 - 1, by
        have := i.2; have := C.2; have : i.1 ≠ C.1 := fun e => h (Fin.ext e)
        change _ < X.circles - 1; split_ifs <;> omega⟩, z))
  | .inl (.inr q) => .inl (.inr q)
  | .inr (.inl q) => .inr (.inl q)
  | .inr (.inr (j, t)) => .inr (.inr (j, if j = C' then
      (if t ≤ t₀ then ⟨(t : ℝ) / 2, by constructor <;> linarith [t.2.1, t.2.2]⟩
        else ⟨((t : ℝ) + 1) / 2, by constructor <;> linarith [t.2.1, t.2.2]⟩) else t))

def connectedSumPointAlong (C : Fin X.circles) (z₀ : Circle) :
    Y.Point → X.Point ⊕ Y.Point → ((X.eraseCircle C).disjUnion Y).Point
  | .inl (C', z₀') => X.connectedSumPoint Y C C' z₀ z₀'
  | .inr (C', t₀) => X.connectedSumArcPoint Y C C' z₀ t₀

/-- The skeleton of `n` vertical lines, numbered from left to right and oriented downwards: the line
`j` runs from the point `j` on the top line to the point `j` on the bottom line.

The algebra `P_n` of the chord diagrams on these lines is `StrandChord.StringChordAlgebra`.

See more: le-murakami-ohtsuki p.7
Convention: these are the lines alone. The passage goes on to the algebra P_n of chord diagrams on them, which is the notion StrandChord.StringChordAlgebra of this library. -/
abbrev strands (n : ℕ) : TangleSkeleton where
  circles := 0
  arcs := n
  top := n
  bottom := n
  ends := { toFun := fun p => if p.2 then .inr p.1 else .inl p.1
            invFun := Sum.elim (fun j => (j, false)) fun j => (j, true)
            left_inv := fun ⟨_, b⟩ => by cases b <;> rfl
            right_inv := fun s => by cases s <;> rfl }

def stackPoint {n : ℕ} (b : Bool) : (strands n).Point → (strands n).Point :=
  Sum.map id fun p => (p.1, ⟨((if b then 1 else 0) + (p.2 : ℝ)) / 2, Set.mem_Icc.2
    ⟨by split_ifs <;> linarith [p.2.2.1], by split_ifs <;> linarith [p.2.2.2]⟩⟩)

end TangleSkeleton
