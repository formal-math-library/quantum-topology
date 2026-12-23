import Canon.Topology.Knot.FiniteType.ChordDiagram.Circular
import Mathlib.Tactic.Tauto

/-!
# Isolated chords

Two chords of a chord diagram on the oriented circle cross when their endpoints alternate around
the circle, and a chord is isolated when it crosses no other chord. A diagram with one of its
chords singled out is given as a pairing of the points `0, …, 2 n - 1` with one of the points, up
to rotation of the numbering and up to passing to the other end of the chord. Being isolated does
not depend on these choices.

## Main definitions

* `CircularChordDiagram.Marked`: chord diagrams with a chosen chord.
* `CircularChordDiagram.Marked.IsIsolated`: the chosen chord is isolated.
-/

namespace CircularChordDiagram

namespace Pairing

variable {n : ℕ}

/-- The points `a` and `b` cut the circle in two arcs; `InArc a b y` says that `y` lies on the one
that avoids the base point. -/
def InArc (a b y : Fin (2 * n)) : Prop :=
  min a b < y ∧ y < max a b

/-- The chord through `x` crosses no other chord: any other chord has its two ends on the same
side of it. -/
def CrossesNone (σ : Pairing n) (x : Fin (2 * n)) : Prop :=
  ∀ y, y ≠ x → y ≠ σ.toPerm x →
    (InArc x (σ.toPerm x) y ↔ InArc x (σ.toPerm x) (σ.toPerm y))

theorem toPerm_toPerm (σ : Pairing n) (x : Fin (2 * n)) : σ.toPerm (σ.toPerm x) = x :=
  (congrArg (fun p : Equiv.Perm (Fin (2 * n)) => p x) σ.2.1 :)

/-- Either end of a chord may be used to name it. -/
theorem crossesNone_toPerm (σ : Pairing n) (x : Fin (2 * n)) :
    σ.CrossesNone (σ.toPerm x) ↔ σ.CrossesNone x := by
  unfold CrossesNone InArc
  rw [toPerm_toPerm, min_comm, max_comm]
  exact ⟨fun h y h₁ h₂ => h y h₂ h₁, fun h y h₁ h₂ => h y h₂ h₁⟩

/-- Renumbering by one step either keeps or exchanges the two arcs cut out by `a` and `b`. -/
theorem inArc_iff_inArc_finRotate {a b y z : Fin (2 * n)} (hy : y ≠ a) (hy' : y ≠ b)
    (hz : z ≠ a) (hz' : z ≠ b) :
    (InArc (finRotate _ a) (finRotate _ b) (finRotate _ y) ↔
        InArc (finRotate _ a) (finRotate _ b) (finRotate _ z)) ↔
      (InArc a b y ↔ InArc a b z) := by
  have e : ∀ x : Fin (2 * n),
      (finRotate (2 * n) x).val = if x.val + 1 = 2 * n then 0 else x.val + 1 := fun x => by
    have hx := x.isLt
    obtain ⟨m, hm⟩ : ∃ m, 2 * n = m + 1 := ⟨2 * n - 1, by omega⟩
    generalize hN : 2 * n = N at x hx hm
    subst hm
    rw [coe_finRotate]
    simp only [Fin.ext_iff, Fin.val_last]
    split_ifs <;> omega
  simp only [InArc, Fin.lt_def, Fin.coe_min, Fin.coe_max, e, ne_eq, Fin.ext_iff] at *
  have := a.isLt; have := b.isLt; have := y.isLt; have := z.isLt
  split_ifs <;> omega

/-- Moving the base point does not affect whether a chord crosses another. -/
theorem crossesNone_rotate (σ : Pairing n) (x : Fin (2 * n)) :
    σ.rotate.CrossesNone (finRotate _ x) ↔ σ.CrossesNone x := by
  have h : ∀ y, σ.rotate.toPerm (finRotate _ y) = finRotate _ (σ.toPerm y) := fun y => by
    change (finRotate (2 * n) * σ.1 * (finRotate (2 * n))⁻¹) (finRotate _ y) = _
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    rfl
  unfold CrossesNone
  refine (Equiv.forall_congr (finRotate _) fun {y} => ?_).symm
  simp only [h, ne_eq, (finRotate (2 * n)).injective.eq_iff]
  refine imp_congr_right fun h₁ => imp_congr_right fun h₂ => ?_
  refine (inArc_iff_inArc_finRotate h₁ h₂ (fun e => h₂ ?_) fun e => h₁ ?_).symm
  · rw [← e, toPerm_toPerm]
  · exact σ.toPerm.injective e

end Pairing

/-- Chord diagrams of order `n` on the oriented circle with one chord singled out: a pairing with
an endpoint, up to rotation of the numbering and exchange of the two ends of the chord. -/
def Marked (n : ℕ) : Type :=
  Quot fun p q : Pairing n × Fin (2 * n) =>
    q = (p.1.rotate, finRotate _ p.2) ∨ q = (p.1, p.1.toPerm p.2)

/-- The chosen chord of a chord diagram is isolated: it intersects none of the other chords, that
is, every other chord has both ends in one of the two arcs into which it cuts the circle.

See more: cdm-vassiliev-book p.99 -/
def Marked.IsIsolated {n : ℕ} : Marked n → Prop :=
  Quot.lift (fun p => p.1.CrossesNone p.2) fun p q h => propext <| by
    rcases h with rfl | rfl
    · exact (Pairing.crossesNone_rotate p.1 p.2).symm
    · exact (Pairing.crossesNone_toPerm p.1 p.2).symm

end CircularChordDiagram
