/-
Tests for the cobordism behind the exchange of two parallels of opposite directions.
-/
import Canon.Lemmas.StatementNotions.CapCup.Colours
import Canon.Lemmas.StatementNotions.CapCup.Map
import Canon.Models.StatementNotions.CapCup
import Canon.StatementNotions.StrandExchange

/-!
# Tests for the exchange of two parallels of opposite directions

* The two annuli end in the new parallels, one at the inner ball and one at the unit sphere, and do
  not meet.
* The cobordism `⌣ ∘ ⌢` exists in every cable with a further pair of parallels, it keeps bidegrees,
  and any two drawings of it act in the same way in every lasagna algebra.
* It is no braid cobordism: on the spheres between the two annuli the pair is missing.
* In the theory of colourings it sums over the common colours of the pair and gives a function that
  vanishes unless the pair has one colour.  So for `n` colours `(⌣ ∘ ⌢)² = n ⌣ ∘ ⌢`.
* For two colours the exchange `id - ⌣ ∘ ⌢` is an involution, is `-1` on a pair born together, and
  exchanges the colours of the pair up to signs.
-/

noncomputable section

namespace StatementNotions

open scoped Manifold ContDiff DirectSum
open Lasagna Metric Set
open FloerLinks.ColouringTheory

universe v w

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {k : (Fin m → ℕ) × (Fin m → ℕ)} {i : Fin m}
  {E E' : Diagram (fun _ : Unit => cable T (addPair k i)) (cable T (addPair k i))}

/-- The annulus that caps the pair off starts and ends at the radius `1/2` of the inner ball and
stays below the radii `3/4` to `1` of the other one.  So the spheres between the two annuli meet the
cobordism `⌣ ∘ ⌢` in the other parallels only. -/
theorem cappedRadius_values : (cappedRadius 0 = 1 / 2 ∧ cappedRadius 1 = 1 / 2 ∧
      ∀ s t, cappedRadius s < bornRadius t) ∧
    ∀ {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {T : Knot.Tube L}
      {k : (Fin m → ℕ) × (Fin m → ℕ)} {i : Fin m}
      {E : Diagram (fun _ : Unit => cable T (addPair k i)) (cable T (addPair k i))},
      IsCapCup T i E → ∀ x ∈ E.surface.carrier, 5 / 8 < ‖x‖ → ‖x‖ < 3 / 4 →
        x ∈ strandCylinders T fun (a : Strand k) _ => a.point := by
  refine ⟨⟨by simp [cappedRadius], by simp [cappedRadius], fun s t => ?_⟩, ?_⟩
  · have h1 := Real.sin_le_one (Real.pi * s)
    have h2 := Real.sin_le_one (Real.pi * t)
    rw [cappedRadius, bornRadius]
    linarith
  · intro m L T k i E h x hx h1 h2
    have hn : ∀ {r : ℝ} (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), 0 < r →
        ‖r • (p : EuclideanSpace ℝ (Fin 4))‖ = r := fun p hr => by simp [norm_smul, abs_of_pos hr]
    rcases h.2.1.subset hx with h' | ⟨t, u, hu, rfl⟩ | ⟨t, u, hu, rfl⟩
    · exact h'
    · have hr := (radius_bounds hu).1
      rw [hn _ (by linarith [hr.1])] at h1
      linarith [hr.2]
    · have hr := (radius_bounds hu).2
      rw [hn _ (by linarith [hr.1])] at h2
      linarith [hr.1]

/-- An annulus over the arc ends in the two new parallels.  So the cobordism `⌣ ∘ ⌢` contains them
on the inner sphere and on the outer one. -/
theorem end_mem_pairAnnulus (T : Knot.Tube L) (k : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m) :
    (∀ (r : ℝ → ℝ) (t : ℝ),
      r 0 • (T i (t, (Strand.born k i true).point) : EuclideanSpace ℝ (Fin 4)) ∈
        pairAnnulus T k i r ∧
      r 1 • (T i (t, (Strand.born k i false).point) : EuclideanSpace ℝ (Fin 4)) ∈
        pairAnnulus T k i r) ∧
    ∀ E : Diagram (fun _ : Unit => cable T (addPair k i)) (cable T (addPair k i)),
      IsCapCup T i E → ∀ (b : Bool) (t : ℝ),
        (1 / 2 : ℝ) • (T i (t, (Strand.born k i b).point) : EuclideanSpace ℝ (Fin 4)) ∈
          E.surface.carrier ∧
        (T i (t, (Strand.born k i b).point) : EuclideanSpace ℝ (Fin 4)) ∈ E.surface.carrier := by
  have key : ∀ (r : ℝ → ℝ) (t : ℝ),
      r 0 • (T i (t, (Strand.born k i true).point) : EuclideanSpace ℝ (Fin 4)) ∈
        pairAnnulus T k i r ∧
      r 1 • (T i (t, (Strand.born k i false).point) : EuclideanSpace ℝ (Fin 4)) ∈
        pairAnnulus T k i r := fun r t => by
    refine ⟨⟨t, 0, left_mem_Icc.2 zero_le_one, ?_⟩, t, 1, right_mem_Icc.2 zero_le_one, ?_⟩
    · rw [(pairArc_ends k i).1]
    · rw [(pairArc_ends k i).2]
  refine ⟨key, fun E h b t => ?_⟩
  have h1 := key cappedRadius t
  have h2 := key bornRadius t
  have hb : bornRadius 0 = 1 ∧ bornRadius 1 = 1 := by simp [bornRadius]
  rw [cappedRadius_values.1.1, cappedRadius_values.1.2.1] at h1
  rw [hb.1, hb.2, one_smul, one_smul] at h2
  rw [h.2.1]
  cases b
  exacts [⟨.inr (.inl h1.2), .inr (.inr h2.2)⟩, ⟨.inr (.inl h1.1), .inr (.inr h2.1)⟩]

/-- The field of an annulus lies over its points, one vector over each parameter.  So the framing of
the cobordism `⌣ ∘ ⌢` lies over all its points. -/
theorem proj_mem_pairAnnulus (T : Knot.Tube L) (k : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m) :
    (∀ r : ℝ → ℝ, Bundle.TotalSpace.proj '' pairAnnulusField T k i r = pairAnnulus T k i r) ∧
    ∀ E : Diagram (fun _ : Unit => cable T (addPair k i)) (cable T (addPair k i)),
      IsCapCup T i E → Bundle.TotalSpace.proj '' E.surface.normal = E.surface.carrier := by
  have key : ∀ r : ℝ → ℝ,
      Bundle.TotalSpace.proj '' pairAnnulusField T k i r = pairAnnulus T k i r := fun r => by
    ext x
    constructor
    · rintro ⟨_, ⟨t, s, hs, rfl⟩, rfl⟩
      exact ⟨t, s, hs, rfl⟩
    · rintro ⟨t, s, hs, rfl⟩
      exact ⟨_, ⟨t, s, hs, rfl⟩, rfl⟩
  refine ⟨key, fun E h => ?_⟩
  rw [h.2.1, h.2.2, image_union, image_union, key, key]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨a, t, r, hr, rfl⟩, rfl⟩
    exact ⟨a, t, r, hr, rfl⟩
  · rintro ⟨a, t, r, hr, rfl⟩
    exact ⟨_, ⟨a, t, r, hr, rfl⟩, rfl⟩

/-- **Example.**  Every cable with a further pair has the cobordism `⌣ ∘ ⌢` of this pair. -/
theorem exists_isCapCup (T : Knot.Tube L) (k : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m) :
    ∃ E : Diagram (fun _ : Unit => cable T (addPair k i)) (cable T (addPair k i)),
      IsCapCup T i E :=
  exists_capCupDiagram T k i

/-- The cobordism consists of annuli, so it keeps the bidegree of every class, for all `N`. -/
theorem isCapCup_degree (h : IsCapCup T i E) (N : ℕ) (d : ℤ × ℤ) :
    (E.surface.degree N fun _ : Unit => d) = d :=
  h.degree_eq N d

/-- Any two drawings of the cobordism act in the same way in every lasagna algebra. -/
theorem isCapCup_evaluate {R : Type w} [CommRing R] {N : ℕ} (A : Theory.{v} R N)
    (h : IsCapCup T i E) (h' : IsCapCup T i E') (d : ℤ × ℤ)
    (x : A.space (cable T (addPair k i)) d) :
    DirectSum.of (fun p => A.space (cable T (addPair k i)) p) (E.surface.degree N fun _ => d)
        (A.evaluate E (fun _ => d) fun _ => x) =
      DirectSum.of (fun p => A.space (cable T (addPair k i)) p) (E'.surface.degree N fun _ => d)
        (A.evaluate E' (fun _ => d) fun _ => x) :=
  h.of_evaluate_eq A h' d x

/-- **Non-example.**  The cobordism of a braid of the parallels, such as the identity, is not
`⌣ ∘ ⌢`: it has all parallels on every sphere. -/
theorem not_isCapCup_of_isBraid {b : CableBraid (addPair k i)} (h : E.IsBraid T b) :
    ¬ IsCapCup T i E := by
  rintro ⟨-, hc, -⟩
  have hn : ∀ {r : ℝ} (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), 0 < r →
      ‖r • (p : EuclideanSpace ℝ (Fin 4))‖ = r := fun p hr => by simp [norm_smul, abs_of_pos hr]
  have key : ∀ s : Strand (addPair k i), ∃ a : Strand k,
      s.1 = a.1 ∧ b.path s (11 / 16) = a.point := by
    intro s
    rcases hc.subset (h.2.1.superset ⟨s, 0, 11 / 16, ⟨by norm_num, by norm_num⟩, rfl⟩) with
      ⟨a, t, ρ, hρ, e⟩ | ⟨t, u, hu, e⟩ | ⟨t, u, hu, e⟩ <;> have e' := congrArg norm e
    · rw [hn _ (by norm_num), hn _ (by linarith [hρ.1])] at e'
      rw [← e'] at e
      obtain ⟨h1, h2, -⟩ := T.injective (Subtype.ext (smul_right_injective _
        (by norm_num : (11 / 16 : ℝ) ≠ 0) e))
      exact ⟨a, h1, h2⟩
    · have hr := (radius_bounds hu).1
      rw [hn _ (by norm_num), hn _ (by linarith [hr.1])] at e'
      linarith [hr.2]
    · have hr := (radius_bounds hu).2
      rw [hn _ (by norm_num), hn _ (by linarith [hr.1])] at e'
      linarith [hr.1]
  choose f hf using key
  have hinj : Function.Injective fun s => Strand.old i (f s) := fun s s' e => by
    have e' := Strand.old_injective e
    exact b.isBraidPath.2.2.2 s s' (11 / 16) ⟨by norm_num, by norm_num⟩
      ((hf s).1.trans ((congrArg _ e').trans (hf s').1.symm))
      ((hf s).2.trans ((congrArg _ e').trans (hf s').2.symm))
  obtain ⟨s, hs⟩ := Finite.surjective_of_injective hinj (Strand.born k i true)
  exact Strand.old_ne_born _ _ hs

/-- **The values on colourings.**  In the theory of colourings the cobordism takes a function of the
colours of the parallels to its sum over the common colours of the last pair, and to zero where the
colours of the pair differ. -/
theorem isCapCup_values {C : Type} [Fintype C] [DecidableEq C] {R : Type} [CommRing R]
    (h : IsCapCup T i E) (d : ℤ × ℤ)
    (v : (colouringTheory C R).space (cable T (addPair k i)) d)
    (c : LocallyConstant (cable T (addPair k i)).carrier C) :
    values C R (cable T (addPair k i)) (E.surface.degree 1 fun _ => d)
        ((colouringTheory C R).evaluate E (fun _ => d) fun _ => v) c =
      if colours T c (Strand.born k i true) = colours T c (Strand.born k i false) then
        ∑ x, values C R (cable T (addPair k i)) d v ((colours T).symm
          (Function.update (Function.update (colours T c) (Strand.born k i true) x)
            (Strand.born k i false) x)) else 0 :=
  (congrFun (values_evaluation E (fun _ => d) fun _ => v) c).trans (stateSum_capCup h _ c)

/-- **The torus.**  In the theory of `n` colours the torus between two copies of the cobordism has
the value `n`: `(⌣ ∘ ⌢)² = n ⌣ ∘ ⌢`.  For two colours this is the value `2` of the torus in `gl₂`
Khovanov–Rozansky homology. -/
theorem isCapCup_twice {C : Type} [Fintype C] {R : Type} [CommRing R] (h : IsCapCup T i E)
    (d : ℤ × ℤ) (v : (colouringTheory C R).space (cable T (addPair k i)) d) :
    DirectSum.of (fun p => (colouringTheory C R).space (cable T (addPair k i)) p)
        (E.surface.degree 1 fun _ => E.surface.degree 1 fun _ => d)
        ((colouringTheory C R).evaluate E (fun _ => E.surface.degree 1 fun _ => d) fun _ =>
          (colouringTheory C R).evaluate E (fun _ => d) fun _ => v) =
      DirectSum.of (fun p => (colouringTheory C R).space (cable T (addPair k i)) p)
        (E.surface.degree 1 fun _ => d)
        ((Fintype.card C : R) • (colouringTheory C R).evaluate E (fun _ => d) fun _ => v) := by
  classical
  exact of_evaluation_capCup h d v

/-- **The exchange is an involution.**  In the theory of two colours, if `w = v - ⌣ ⌢ v`, then
`v = w - ⌣ ⌢ w`. -/
theorem isCapCup_exchange {C : Type} [Fintype C] (hC : Fintype.card C = 2) {R : Type} [CommRing R]
    (h : IsCapCup T i E) (d : ℤ × ℤ) (v w : (colouringTheory C R).space (cable T (addPair k i)) d)
    (hw : values C R (cable T (addPair k i)) d w = values C R (cable T (addPair k i)) d v -
      values C R (cable T (addPair k i)) (E.surface.degree 1 fun _ => d)
        ((colouringTheory C R).evaluate E (fun _ => d) fun _ => v)) :
    values C R (cable T (addPair k i)) d v = values C R (cable T (addPair k i)) d w -
      values C R (cable T (addPair k i)) (E.surface.degree 1 fun _ => d)
        ((colouringTheory C R).evaluate E (fun _ => d) fun _ => w) := by
  classical
  have hE : ∀ u : (colouringTheory C R).space (cable T (addPair k i)) d,
      values C R (cable T (addPair k i)) (E.surface.degree 1 fun _ => d)
        ((colouringTheory C R).evaluate E (fun _ => d) fun _ => u) =
      stateSum E fun _ => values C R (cable T (addPair k i)) d u := fun u =>
    values_evaluation E (fun _ => d) fun _ => u
  have hsub : ∀ u u' : LocallyConstant (cable T (addPair k i)).carrier C → R,
      (stateSum E fun _ => u - u') = (stateSum E fun _ => u) - stateSum E fun _ => u' := by
    intro u u'
    funext c
    rw [Pi.sub_apply, stateSum_capCup h, stateSum_capCup h, stateSum_capCup h]
    split_ifs <;> simp
  rw [hE, hw, hE, hsub, stateSum_stateSum_capCup h, hC]
  module

/-- **The exchange is `-1` on a pair born together.**  In the theory of two colours the exchange
`id - ⌣ ∘ ⌢` takes every class `⌣ ⌢ v` to its negative. -/
theorem isCapCup_sign {C : Type} [Fintype C] (hC : Fintype.card C = 2) {R : Type} [CommRing R]
    (h : IsCapCup T i E) (d : ℤ × ℤ) (v : (colouringTheory C R).space (cable T (addPair k i)) d) :
    DirectSum.of (fun p => (colouringTheory C R).space (cable T (addPair k i)) p)
          (E.surface.degree 1 fun _ => d)
          ((colouringTheory C R).evaluate E (fun _ => d) fun _ => v) -
        DirectSum.of (fun p => (colouringTheory C R).space (cable T (addPair k i)) p)
          (E.surface.degree 1 fun _ => E.surface.degree 1 fun _ => d)
          ((colouringTheory C R).evaluate E (fun _ => E.surface.degree 1 fun _ => d) fun _ =>
            (colouringTheory C R).evaluate E (fun _ => d) fun _ => v) =
      -DirectSum.of (fun p => (colouringTheory C R).space (cable T (addPair k i)) p)
          (E.surface.degree 1 fun _ => d)
          ((colouringTheory C R).evaluate E (fun _ => d) fun _ => v) := by
  rw [isCapCup_twice h d v, hC, Nat.cast_two, two_smul, map_add]
  abel

/-- **The exchange of the colours.**  In the theory of the two colours `true` and `false` let
`w = v - ⌣ ⌢ v`.  Where the colours of the pair differ, `w` has the value of `v`; where they agree,
it has minus the value of `v` at the other colour.  So if the colour of the parallel of opposite
direction is read as the other one, the colours of the pair are exchanged, up to a sign. -/
theorem isCapCup_swap {R : Type} [CommRing R] (h : IsCapCup T i E) (d : ℤ × ℤ)
    (v : (colouringTheory Bool R).space (cable T (addPair k i)) d)
    (c : LocallyConstant (cable T (addPair k i)).carrier Bool) :
    values Bool R (cable T (addPair k i)) d v c -
        values Bool R (cable T (addPair k i)) (E.surface.degree 1 fun _ => d)
          ((colouringTheory Bool R).evaluate E (fun _ => d) fun _ => v) c =
      if colours T c (Strand.born k i true) = colours T c (Strand.born k i false) then
        -values Bool R (cable T (addPair k i)) d v ((colours T).symm
          (Function.update (Function.update (colours T c) (Strand.born k i true)
            !colours T c (Strand.born k i true))
            (Strand.born k i false) !colours T c (Strand.born k i true)))
      else values Bool R (cable T (addPair k i)) d v c := by
  rw [isCapCup_values h d v c]
  by_cases hc : colours T c (Strand.born k i true) = colours T c (Strand.born k i false)
  · rw [if_pos hc, if_pos hc]
    have hu : Function.update (Function.update (colours T c) (Strand.born k i true)
        (colours T c (Strand.born k i true))) (Strand.born k i false)
        (colours T c (Strand.born k i true)) = colours T c := by
      rw [Function.update_eq_self, hc, Function.update_eq_self]
    have hs : ∀ f : Bool → R, ∀ b, ∑ x, f x = f b + f !b := fun f b => by
      cases b <;> simp [add_comm]
    rw [hs _ (colours T c (Strand.born k i true)), hu, Equiv.symm_apply_apply]
    ring
  · rw [if_neg hc, if_neg hc, sub_zero]

end StatementNotions

end
