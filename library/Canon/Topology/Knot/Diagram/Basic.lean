import Canon.Topology.Knot.ConnectedSum
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Data.Sign.Defs


open Set Filter Topology ContDiff

structure KnotDiagram where
  toFun : Circle → ℝ × ℝ
  contDiff' : ContDiff ℝ ∞ fun t => toFun (Circle.exp t)
  deriv_ne_zero' : ∀ t, deriv (fun t => toFun (Circle.exp t)) t ≠ 0
  double' : ∀ z w v, toFun z = toFun w → toFun z = toFun v → z = w ∨ z = v ∨ w = v
  transversal' : ∀ t s, Circle.exp t ≠ Circle.exp s →
    toFun (Circle.exp t) = toFun (Circle.exp s) →
    (deriv (fun t => toFun (Circle.exp t)) t).1 * (deriv (fun t => toFun (Circle.exp t)) s).2 -
      (deriv (fun t => toFun (Circle.exp t)) t).2 * (deriv (fun t => toFun (Circle.exp t)) s).1 ≠ 0
  over : Set Circle
  over_iff' : ∀ z w, z ≠ w → toFun z = toFun w → (z ∈ over ↔ w ∉ over)
  over_subset' : ∀ z ∈ over, ∃ w, w ≠ z ∧ toFun w = toFun z

namespace KnotDiagram
variable (D : KnotDiagram)

noncomputable def velocity (t : ℝ) : ℝ × ℝ := deriv (fun t => D.toFun (Circle.exp t)) t

def IsDoublePoint (z : Circle) : Prop := ∃ w, w ≠ z ∧ D.toFun w = D.toFun z

noncomputable def reverse : KnotDiagram where
  toFun z := D.toFun z⁻¹
  contDiff' := by
    simp only [← Circle.exp_neg]
    exact D.contDiff'.comp contDiff_neg
  deriv_ne_zero' t := by
    simp only [← Circle.exp_neg, deriv_comp_neg (f := fun t => D.toFun (Circle.exp t))]
    exact neg_ne_zero.2 (D.deriv_ne_zero' _)
  double' z w v h₁ h₂ :=
    (D.double' _ _ _ h₁ h₂).imp (inv_injective ·) (.imp (inv_injective ·) (inv_injective ·))
  transversal' t s hts h := by
    simp only [← Circle.exp_neg] at h ⊢
    simp only [deriv_comp_neg (f := fun t => D.toFun (Circle.exp t)), Prod.fst_neg, Prod.snd_neg,
      neg_mul_neg]
    exact D.transversal' (-t) (-s)
      (fun e => hts (inv_injective (by simpa only [Circle.exp_neg] using e))) h
  over := {z | z⁻¹ ∈ D.over}
  over_iff' z w hzw h := D.over_iff' z⁻¹ w⁻¹ (inv_injective.ne hzw) h
  over_subset' z hz := let ⟨w, hw, e⟩ := D.over_subset' _ hz
    ⟨w⁻¹, fun h => hw (by rw [← h, inv_inv]), by simpa only [inv_inv] using e⟩

def HasCrossingSign (z : Circle) (ε : SignType) : Prop :=
  z ∈ D.over ∧ ∃ t s, Circle.exp t = z ∧ Circle.exp s ≠ z ∧ D.toFun (Circle.exp s) = D.toFun z ∧
    SignType.sign ((D.velocity t).1 * (D.velocity s).2 - (D.velocity t).2 * (D.velocity s).1) = ε

open scoped Classical in
noncomputable def localWrithe (z : Circle) : ℤ :=
  if D.HasCrossingSign z 1 then 1 else if D.HasCrossingSign z (-1) then -1 else 0

def Edge : Type := ConnectedComponents ↥{z : Circle | ¬ D.IsDoublePoint z}

def edgeSet (e : D.Edge) : Set Circle := Subtype.val '' (ConnectedComponents.mk ⁻¹' {e})

def IsEdgeAt (z : Circle) (out : Bool) (e : D.Edge) : Prop :=
  ∃ t, Circle.exp t = z ∧ ∀ᶠ s in 𝓝[if out then Ioi t else Iio t] t, Circle.exp s ∈ D.edgeSet e

def IsCrossingEdge (c : Circle) (n : Fin 4) (e : D.Edge) : Prop :=
  ![D.IsEdgeAt c false e, ∃ u ≠ c, D.toFun u = D.toFun c ∧ D.IsEdgeAt u false e,
    ∃ u ≠ c, D.toFun u = D.toFun c ∧ D.IsEdgeAt u true e, D.IsEdgeAt c true e] n

end KnotDiagram

structure LinkDiagram (n : ℕ) where
  toFun : Fin n × Circle → ℝ × ℝ
  contDiff' : ∀ i, ContDiff ℝ ∞ fun t => toFun (i, Circle.exp t)
  deriv_ne_zero' : ∀ i t, deriv (fun t => toFun (i, Circle.exp t)) t ≠ 0
  double' : ∀ p q r, toFun p = toFun q → toFun p = toFun r → p = q ∨ p = r ∨ q = r
  transversal' : ∀ i j t s, (i, Circle.exp t) ≠ (j, Circle.exp s) →
    toFun (i, Circle.exp t) = toFun (j, Circle.exp s) →
    (deriv (fun t => toFun (i, Circle.exp t)) t).1 *
        (deriv (fun t => toFun (j, Circle.exp t)) s).2 -
      (deriv (fun t => toFun (i, Circle.exp t)) t).2 *
        (deriv (fun t => toFun (j, Circle.exp t)) s).1 ≠ 0
  over : Set (Fin n × Circle)
  over_iff' : ∀ p q, p ≠ q → toFun p = toFun q → (p ∈ over ↔ q ∉ over)
  over_subset' : ∀ p ∈ over, ∃ q, q ≠ p ∧ toFun q = toFun p

namespace LinkDiagram
variable {n : ℕ} (L : LinkDiagram n)

noncomputable def velocity (i : Fin n) (t : ℝ) : ℝ × ℝ :=
  deriv (fun t => L.toFun (i, Circle.exp t)) t

def HasCrossingSign (p : Fin n × Circle) (ε : SignType) : Prop :=
  p ∈ L.over ∧ ∃ j t s, Circle.exp t = p.2 ∧ (j, Circle.exp s) ≠ p ∧
    L.toFun (j, Circle.exp s) = L.toFun p ∧
    SignType.sign ((L.velocity p.1 t).1 * (L.velocity j s).2 -
      (L.velocity p.1 t).2 * (L.velocity j s).1) = ε

end LinkDiagram

def KnotDiagram.toLinkDiagram (D : KnotDiagram) : LinkDiagram 1 where
  toFun p := D.toFun p.2
  contDiff' _ := D.contDiff'
  deriv_ne_zero' _ := D.deriv_ne_zero'
  double' _ _ _ h₁ h₂ := (D.double' _ _ _ h₁ h₂).imp (Prod.ext (Subsingleton.elim _ _))
    (.imp (Prod.ext (Subsingleton.elim _ _)) (Prod.ext (Subsingleton.elim _ _)))
  transversal' _ _ t s h := D.transversal' t s fun e => h (Prod.ext (Subsingleton.elim _ _) e)
  over := Prod.snd ⁻¹' D.over
  over_iff' _ _ h := D.over_iff' _ _ fun e => h (Prod.ext (Subsingleton.elim _ _) e)
  over_subset' p hp := let ⟨w, hw, e⟩ := D.over_subset' _ hp
    ⟨(p.1, w), fun h => hw (congrArg Prod.snd h), e⟩

def KnotDiagram.IsDiagramOf (D : KnotDiagram) (K : KnotType) : Prop :=
  ∃ k : ParametrizedKnot, KnotType.mk k = K ∧ (∀ z, (k z 0, k z 1) = D.toFun z) ∧
    ∀ z ∈ D.over, ∀ w, w ≠ z → D.toFun w = D.toFun z → k w 2 < k z 2
