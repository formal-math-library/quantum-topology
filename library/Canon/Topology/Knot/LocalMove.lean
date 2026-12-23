import Canon.Topology.Knot.Braid
import Canon.Topology.Knot.Invariant.Symmetry
import Canon.Topology.Knot.Isotopy
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.GroupTheory.PresentedGroup


open Set Filter Topology Real
open scoped ContDiff

namespace LocalMove

def box : Set ((ℝ × ℝ) × ℝ) := (Icc 0 1 ×ˢ Icc 0 1) ×ˢ Icc (-1) 1

noncomputable def twistTangle (k : ℤ) : Set ((ℝ × ℝ) × ℝ) :=
  ⋃ ε ∈ ({1, -1} : Set ℝ),
    (fun s : ℝ => ((1 / 2 + ε * (1 / 2 - s * (1 - s)) * cos (π * k * s), s),
      ε * (1 / 2 - s * (1 - s)) * sin (π * k * s))) '' Icc 0 1

def quarterTurn (p : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ := ((1 - p.1.2, p.1.1), p.2)

variable {X : Type*} [TopologicalSpace X]

def IsReplacement (T T' : Set ((ℝ × ℝ) × ℝ)) (L L' : Set X) : Prop :=
  ∃ e : (ℝ × ℝ) × ℝ → X, IsOpenEmbedding e ∧ L ∩ e '' box = e '' T ∧
    L' ∩ e '' box = e '' T' ∧ L \ e '' box = L' \ e '' box

def IsNMove (n : ℕ) (L L' : Set X) : Prop :=
  ∃ k : ℤ, (k = n ∨ k = -n) ∧ (IsReplacement (twistTangle 0) (twistTangle k) L L' ∨
    IsReplacement (twistTangle k) (twistTangle 0) L L')

def IsTwoTwoMove (L L' : Set X) : Prop :=
  ∃ k : ℤ, (k = 2 ∨ k = -2) ∧
    (IsReplacement (twistTangle k) (quarterTurn '' twistTangle k) L L' ∨
      IsReplacement (quarterTurn '' twistTangle k) (twistTangle k) L L')

end LocalMove

def UnorientedKnotType : Type := Quot UnorientedKnot.Isotopic

def UnorientedKnotType.mk (f : ParametrizedKnot) : UnorientedKnotType :=
  Quot.mk _ (Quot.mk _ f)

def UnorientedKnotType.crossingChangeGraph : SimpleGraph UnorientedKnotType :=
  SimpleGraph.fromRel fun K K' => ∃ f g : ParametrizedKnot, mk f = K ∧ mk g = K' ∧
    KnotType.IsCrossingChange (KnotType.mk f) (KnotType.mk g)

structure LongRope where
  toFun : ℝ → ℝ × ℝ × ℝ
  contDiff : ContDiff ℝ ∞ toFun
  injective : Function.Injective toFun
  deriv_ne_zero : ∀ t, deriv toFun t ≠ 0
  eq_diagonal : ∀ t, 1 ≤ |t| → toFun t = (t, t, t)

noncomputable instance LongRope.instTopologicalSpace : TopologicalSpace LongRope :=
  .induced (fun f (k : ℕ) => (⟨iteratedDeriv k f.toFun,
    f.contDiff.continuous_iteratedDeriv k (mod_cast le_top)⟩ : C(ℝ, ℝ × ℝ × ℝ))) inferInstance

def LongRope.IsClosure (K : LongRope) (f : ParametrizedKnot) : Prop :=
  ∃ R : ℝ, 1 ≤ R ∧
    (∀ t ∈ Icc (-1 : ℝ) 1, |(K.toFun t).1| < R ∧ |(K.toFun t).2.1| < R ∧ |(K.toFun t).2.2| < R) ∧
    (∀ t ∈ Icc (-R) R,
      f (Circle.exp (t / R)) = !₂[(K.toFun t).1, (K.toFun t).2.1, (K.toFun t).2.2]) ∧
    ∀ θ ∈ Icc (1 : ℝ) (2 * π - 1), f (Circle.exp θ) 0 = f (Circle.exp θ) 1 ∧
      (R ≤ |f (Circle.exp θ) 0| ∨ R ≤ |f (Circle.exp θ) 2|)

def LongRope.spaceOfType (κ : KnotType) : Set LongRope :=
  {K | ∃ f, K.IsClosure f ∧ KnotType.mk f = κ}

def LongRope.typeSpace (K : LongRope) : Set LongRope := pathComponent K

structure StringLink (n : ℕ) where
  toFun : Fin n → ℝ → (ℝ × ℝ) × ℝ
  contDiff : ∀ j, ContDiff ℝ ∞ (toFun j)
  deriv_ne_zero : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, deriv (toFun j) t ≠ 0
  injOn : InjOn (fun q : Fin n × ℝ => toFun q.1 q.2) (univ ×ˢ Icc 0 1)
  source : ∀ j, toFun j 0 = (GeometricBraid.basePoint j, 0)
  target : ∀ j, toFun j 1 = (GeometricBraid.basePoint j, 1)
  height_mem : ∀ j, ∀ t ∈ Ioo (0 : ℝ) 1, (toFun j t).2 ∈ Ioo (0 : ℝ) 1

namespace StringLink

variable {n : ℕ}

def Concordant (σ τ : StringLink n) : Prop :=
  ∃ F : Fin n → ℝ × ℝ → ((ℝ × ℝ) × ℝ) × ℝ, (∀ j, ContDiff ℝ ∞ (F j)) ∧
    (∀ j, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, Function.Injective (fderiv ℝ (F j) p)) ∧
    InjOn (fun q : Fin n × (ℝ × ℝ) => F q.1 q.2) (univ ×ˢ (Icc 0 1 ×ˢ Icc 0 1)) ∧
    (∀ j, ∀ t ∈ Icc (0 : ℝ) 1, F j (t, 0) = (σ.toFun j t, 0) ∧ F j (t, 1) = (τ.toFun j t, 1)) ∧
    (∀ j, ∀ u ∈ Icc (0 : ℝ) 1, F j (0, u) = ((GeometricBraid.basePoint j, 0), u) ∧
      F j (1, u) = ((GeometricBraid.basePoint j, 1), u)) ∧
    ∀ j, ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
      (F j p).1.2 ∈ Ioo (0 : ℝ) 1 ∧ (F j p).2 ∈ Ioo (0 : ℝ) 1

def IsStack (σ τ ρ : StringLink n) : Prop :=
  ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ρ.toFun j (t / 2) = ((σ.toFun j t).1, (σ.toFun j t).2 / 2) ∧
    ρ.toFun j ((t + 1) / 2) = ((τ.toFun j t).1, ((τ.toFun j t).2 + 1) / 2)

def concordanceRels : Set (FreeGroup (StringLink n)) :=
  {r | (∃ σ τ, Concordant σ τ ∧ r = (FreeGroup.of σ)⁻¹ * FreeGroup.of τ) ∨
    (∃ σ τ ρ, IsStack σ τ ρ ∧ r = (FreeGroup.of σ * FreeGroup.of τ)⁻¹ * FreeGroup.of ρ) ∨
    ∃ σ : StringLink n, (∀ j t, σ.toFun j t = (GeometricBraid.basePoint j, t)) ∧
      r = FreeGroup.of σ}

abbrev ConcordanceGroup (n : ℕ) : Type := PresentedGroup (concordanceRels (n := n))

def toConcordanceGroup (σ : StringLink n) : ConcordanceGroup n := PresentedGroup.of σ

end StringLink
