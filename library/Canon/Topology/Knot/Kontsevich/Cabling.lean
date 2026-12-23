import Canon.Topology.Knot.Kontsevich.FramedTangle
import Canon.Topology.Knot.FiniteType.ChordDiagram.Operations

noncomputable section

open Set Filter Topology Real ContDiff

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "𝕆" => TangleSkeleton.linesCircles 0 1

def cableFrame (ν w : Circle → ℝ³) (p q : ℤ) (k : ℕ) (s : ℝ) : ℝ³ :=
  let z := Circle.exp (((p / (p.gcd q : ℤ) : ℤ) : ℝ) * s)
  let α := ((q / (p.gcd q : ℤ) : ℤ) : ℝ) * s + 2 * π * k / p
  cos α • ν z + sin α • w z

def cableCurve (γ ν w : Circle → ℝ³) (ε : ℝ) (p q : ℤ) (k : ℕ) (s : ℝ) : ℝ³ :=
  γ (Circle.exp (((p / (p.gcd q : ℤ) : ℤ) : ℝ) * s)) + ε • cableFrame ν w p q k s

def TangleSkeleton.cableCircles (X : TangleSkeleton) (p q : ℤ) : ℕ := X.circles + (p.gcd q - 1)

namespace FramedTangle

variable {X : TangleSkeleton}

def IsCable (L : FramedTangle X) (y : Fin X.circles) (p q : ℤ)
    (L' : FramedTangle (X.withCircles (X.cableCircles p q))) : Prop :=
  p ≠ 0 ∧ L'.width = L.width ∧ L'.height = L.height ∧ L'.topX = L.topX ∧
    L'.bottomX = L.bottomX ∧ L'.arc = L.arc ∧ L'.arcFrame = L.arcFrame ∧
    ∃ ε : ℝ, 0 < ε ∧ ∃ w : Circle → ℝ³,
      ContDiff ℝ ∞ (fun t => w (Circle.exp t)) ∧ (∀ t, 0 < Matrix.det (Matrix.of
        ![WithLp.ofLp (deriv (fun t => L.circ y (Circle.exp t)) t),
          WithLp.ofLp (L.circFrame y (Circle.exp t)), WithLp.ofLp (w (Circle.exp t))])) ∧
      let τ := fun v : Circle × ℂ => L.circ y v.1 + v.2.re • L.circFrame y v.1 + v.2.im • w v.1
      InjOn τ {v | ‖v.2‖ ≤ ε} ∧ Disjoint (τ '' {v | ‖v.2‖ ≤ ε})
        ((⋃ (j) (_ : j ≠ y), range (L.circ j)) ∪ ⋃ j, L.arc j '' Icc 0 1) ∧
      ∀ i : Fin (X.withCircles (X.cableCircles p q)).circles,
        (∀ h : i.val < X.circles, i.val ≠ y.val →
          L'.circ i = L.circ ⟨i, h⟩ ∧ L'.circFrame i = L.circFrame ⟨i, h⟩) ∧
        (i.val = y.val ∨ X.circles ≤ i.val → ∀ s,
          L'.circ i (Circle.exp s) =
            cableCurve (L.circ y) (L.circFrame y) w ε p q (i + 1 - X.circles) s ∧
          L'.circFrame i (Circle.exp s) = cableFrame (L.circFrame y) w p q (i + 1 - X.circles) s)

def IsKnotCable (K : FramedTangle 𝕆) (p q : ℤ)
    (K' : FramedTangle (TangleSkeleton.withCircles 𝕆 (TangleSkeleton.cableCircles 𝕆 p q))) : Prop :=
  K.IsCable ⟨0, Nat.zero_lt_one⟩ p q K'

end FramedTangle

def SkeletonCover.cable (X : TangleSkeleton) (y : Fin X.circles) (p q : ℤ) (hp : 0 < p) :
    SkeletonCover (X.withCircles (X.cableCircles p q)) X where
  base := Sum.elim (fun i => .inl (if h : i.val < X.circles then ⟨i, h⟩ else y)) fun a => .inr a
  sheets := Sum.elim (fun i => if i.val = y.val ∨ X.circles ≤ i.val then p.natAbs / p.gcd q else 1)
    fun _ => 1
  sheets_pos := by
    have h0 : 0 < p.natAbs := Int.natAbs_pos.2 hp.ne'
    have : 0 < p.natAbs / p.gcd q :=
      Nat.div_pos (Nat.gcd_le_left _ h0) (Nat.gcd_pos_of_pos_left _ h0)
    rintro (i | i) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> (try split_ifs) <;> omega
  isLeft_base := by rintro (i | i) <;> rfl
  sheets_arc _ := rfl
  base_surjective := by
    rintro (j | j)
    · exact ⟨.inl ⟨j, Nat.lt_of_lt_of_le j.2 (Nat.le_add_right _ _)⟩, by
      simp only [Sum.elim_inl, dif_pos j.2]⟩
    · exact ⟨.inr j, rfl⟩

namespace JacobiDiagram

variable (R : Type*) [CommRing R]

def closedLift (p : ℕ) (hp : 0 < p) :
    (JacobiDiagram 𝕆 Empty →₀ R) →ₗ[R] (JacobiDiagram 𝕆 Empty →₀ R) :=
  (SkeletonCover.connected 𝕆 ⟨0, Nat.zero_lt_one⟩ p hp).pullback R

def chordLift (p : ℕ) (hp : 0 < p) (n : ℕ) :
    (TangleSkeleton.ChordGenerator 𝕆 n →₀ R) →ₗ[R] (TangleSkeleton.ChordGenerator 𝕆 n →₀ R) :=
  Finsupp.lsubtypeDomain {D : JacobiDiagram 𝕆 Empty | D.IsChordDiagram ∧ D.degree = n} ∘ₗ
    (SkeletonCover.connected 𝕆 ⟨0, Nat.zero_lt_one⟩ p hp).pullback R ∘ₗ
      Finsupp.lmapDomain R R Subtype.val

def chordModuleLift (p : ℕ) (hp : 0 < p) (n : ℕ)
    (h : TangleSkeleton.chordRelations R 𝕆 n ≤
      (TangleSkeleton.chordRelations R 𝕆 n).comap (chordLift R p hp n)) :
    TangleSkeleton.ChordModule R 𝕆 n →ₗ[R] TangleSkeleton.ChordModule R 𝕆 n :=
  Submodule.mapQ _ _ (chordLift R p hp n) h

def cableLift {X : TangleSkeleton} (y : Fin X.circles) (p q : ℤ) (hp : 0 < p) :
    (JacobiDiagram X Empty →₀ R) →ₗ[R]
      (JacobiDiagram (X.withCircles (X.cableCircles p q)) Empty →₀ R) :=
  (SkeletonCover.cable X y p q hp).pullback R

end JacobiDiagram

def JacobiSpace.closedLift (R : Type*) [CommRing R] (p : ℕ) (hp : 0 < p)
    (h : Submodule.span R {r | JacobiDiagram.Relator R true r} ≤
      (Submodule.span R {r | JacobiDiagram.Relator R true r}).comap
        (JacobiDiagram.closedLift R p hp)) :
    JacobiSpace R 𝕆 Empty →ₗ[R] JacobiSpace R 𝕆 Empty :=
  Submodule.mapQ _ _ _ h
