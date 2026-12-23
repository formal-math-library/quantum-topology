/-
Tests for the liftings of Jacobi diagrams.
-/
import Canon.Lemmas.Jacobi.LegCount
import Canon.Lemmas.Jacobi.StrandChordDiagrams
import Canon.Lemmas.Links2.JacobiCabling.Relations
import Canon.Published2.JacobiCabling.LiftSum

/-!
# Tests for the liftings of a Jacobi diagram

* A lifting has the graph of the diagram; the leg `l` is on the component `g l`, and the legs on a
  component are in the order in which they were.
* The sum of the liftings of a chord is the sum of the chords between the components over those of
  its ends. For two parallel copies of one component it has four terms.
* Along the identity there is one lifting, the diagram itself. When no component is over that of a
  leg, the sum is zero.
-/

noncomputable section

namespace Published2.JacobiCabling.LiftSumSanity

open Jacobi TangleSpace TangleDiagram
open Jacobi.SmallDiagram (strandChord)

variable {S T : Type} [DecidableEq T]

section

variable {D : TangleDiagram S} {f : T → Option S} {g : D.L → T}
  {hg : ∀ l, l ∈ legsUnder D f (g l)}

/-- Property. The leg `l` is on the component `g l` and on no other. -/
theorem mem_lifting_legs (l : D.L) (t : T) : l ∈ (lifting D f g hg).legs t ↔ g l = t := by
  refine List.mem_filter.trans (and_iff_right_iff_imp.2 fun h => ?_) |>.trans (by simp)
  exact (of_decide_eq_true h : g l = t) ▸ hg l

/-- Property. The legs on a component are in the order in which they were on the component under
it. -/
theorem lifting_legs_sublist {t : T} {s : S} (h : f t = some s) :
    ((lifting D f g hg).legs t).Sublist (D.legs s) := by
  have h' : legsUnder D f t = D.legs s := by rw [legsUnder, h, Option.elim_some]
  exact h' ▸ List.filter_sublist

/-- Property. The graph is that of the diagram. -/
theorem lifting_graph : (lifting D f g hg).graph = D.graph := rfl

end

variable (R : Type*) [CommRing R]

/-- Property. Along the identity map the only lifting is the diagram itself. -/
theorem liftSum_some [Fintype T] (κ : T → SiteKind) (D : TangleDiagram T) :
    liftSum R κ some D = of R κ D := by
  choose g hg using D.legs_cover
  refine (Fintype.sum_eq_single ⟨g, hg⟩ fun g' hne =>
    absurd (Subtype.ext (funext fun l => ?_)) hne).trans
      (congrArg (of R κ) (mk_legs_congr _ (funext fun t => ?_) ..))
  · exact by_contra fun h => D.legs_disjoint _ _ h (g'.2 l) (hg l)
  · refine List.filter_eq_self.2 fun l hl => decide_eq_true ?_
    exact by_contra fun h => D.legs_disjoint _ _ h (hg l) hl

variable [Fintype T] (ν : T → SiteKind)

/-- Property. When no component is over the component of some leg, the sum of the liftings is
zero. -/
theorem liftSum_eq_zero {f : T → Option S} {D : TangleDiagram S} {s : S} {l : D.L}
    (hl : l ∈ D.legs s) (hs : ∀ t, f t ≠ some s) : liftSum R ν f D = 0 :=
  Finset.sum_eq_zero fun g _ => absurd (eq_some_of_mem (g.2 l) hl) (hs _)

omit [DecidableEq T] [Fintype T] in
/-- A choice of components lifts a chord exactly when they are over those of its ends. -/
theorem lifts_strandChord_iff [DecidableEq S] (f : T → Option S) (a b : S) (g : Fin 2 → T) :
    (∀ l, l ∈ legsUnder (strandChord a b) f (g l)) ↔ f (g 0) = some a ∧ f (g 1) = some b := by
  have h : ∀ (l : Fin 2) (s : S), l ∈ (if s = a then [(0 : Fin 2)] else []) ++
      (if s = b then [1] else []) ↔ s = if l = 0 then a else b := by
    intro l s
    fin_cases l <;> by_cases h₁ : s = a <;> by_cases h₂ : s = b <;> simp [h₁, h₂]
  have h' : ∀ (l : Fin 2) (t : T), l ∈ legsUnder (strandChord a b) f t ↔
      f t = some (if l = 0 then a else b) := fun l t => by
    refine mem_legsUnder.trans ((exists_congr fun s => and_congr_right fun _ => h l s).trans ?_)
    simp
  exact (forall_congr' fun l => h' l _).trans (Fin.forall_fin_two.trans (by simp))

/-- Value. The sum of the liftings of a chord is the sum of the chords between the components over
those of its ends. -/
theorem liftSum_strandChord [DecidableEq S] (f : T → Option S) (a b : S) :
    liftSum R ν f (strandChord a b) =
      ∑ t with f t = some a, ∑ u with f u = some b, of R ν (strandChord t u) := by
  rw [liftSum_eq_sum_term, Finset.sum_filter]
  simp_rw [Finset.sum_filter]
  refine (Fintype.sum_equiv (finTwoArrowEquiv T) _ (fun p => if f p.1 = some a then
    if f p.2 = some b then of R ν (strandChord p.1 p.2) else 0 else 0) fun g => ?_).trans
    ((Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun t _ => ?_))
  · rw [← ite_and]
    by_cases h : f (g 0) = some a ∧ f (g 1) = some b
    · refine ((term_of (D := strandChord a b) R ν ((lifts_strandChord_iff f a b g).2 h)).trans
        (congrArg (of R ν) (mk_legs_congr _ (funext fun t => ?_) ..))).trans (if_pos h).symm
      change ((f t).elim [] fun s => (if s = a then [(0 : Fin 2)] else []) ++
        (if s = b then [1] else [])).filter (fun l => g l = t) =
          (if t = g 0 then [0] else []) ++ (if t = g 1 then [1] else [])
      by_cases h₀ : g 0 = t <;> by_cases h₁ : g 1 = t
      · have hab : a = b := by
          have := h.1.symm.trans ((congrArg f (h₀.trans h₁.symm)).trans h.2)
          simpa using this
        simp [h₀, h₁, hab, h₀ ▸ h.1]
      · have := h₀ ▸ h.1
        by_cases hab : a = b <;> simp [h₀, Ne.symm h₁, h₁, hab, this]
      · have := h₁ ▸ h.2
        by_cases hab : b = a <;> simp [h₁, Ne.symm h₀, h₀, hab, this]
      · have : ∀ l : Fin 2, g l ≠ t := Fin.forall_fin_two.2 ⟨h₀, h₁⟩
        simp [this, Ne.symm h₀, Ne.symm h₁]
    · exact (term_of_not (D := strandChord a b) R ν
        (mt (lifts_strandChord_iff f a b g).1 h)).trans (if_neg h).symm
  · split_ifs <;> simp

/-- Value. The sum of the liftings of a chord on one component to two parallel copies. -/
theorem liftSum_strandChord_double (ν : Fin 2 → SiteKind) :
    liftSum R ν (fun _ => some ()) (strandChord () ()) =
      of R ν (strandChord 0 0) + of R ν (strandChord 0 1) +
        (of R ν (strandChord 1 0) + of R ν (strandChord 1 1)) := by
  rw [liftSum_strandChord]
  simp [Fin.sum_univ_two]

/-- Non-example. It is not the sum of the chord on one copy and the chord on the other. -/
theorem liftSum_strandChord_double_ne (ν : Fin 2 → SiteKind) :
    liftSum ℚ ν (fun _ => some ()) (strandChord () ()) ≠
      of ℚ ν (strandChord 0 0) + of ℚ ν (strandChord 1 1) := by
  intro h
  rw [liftSum_strandChord_double] at h
  have h' := congrArg (legCount ℚ ν fun m => if m 0 = 1 then (1 : ℚ) else 0) h
  simp only [map_add, legCount_of] at h'
  have hV : ∀ a b : Fin 2, Fintype.card (strandChord a b).V = 0 := fun _ _ => rfl
  have hn : ∀ a b : Fin 2, (strandChord a b).numLegs 0 = 1 ↔ a ≠ b := by decide
  simp [hV, hn] at h'

end Published2.JacobiCabling.LiftSumSanity

end
