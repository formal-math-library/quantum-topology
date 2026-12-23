/-
The sides of the discs along the circles of a straight surface.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.ArcSpines
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.TurnOrder

/-!
# The side of the disc along a loop

Along a loop the disc lies on one side: either all steps forward or all steps backward have it on
their left.  If a third edge at the marked point lies between the two edges of the loop, read
counterclockwise from the forward one, it is on the left of the backward steps.

## Main definitions

* `TuraevViro.Surfaces.DiscOnLeft`: the disc is on the left of the forward steps.

## Main results

* `TuraevViro.Surfaces.IsCutThrough.not_discOnLeft`: otherwise of the backward ones.
* `TuraevViro.Surfaces.IsCutThrough.not_discOnLeft_of_turn`,
  `TuraevViro.Surfaces.IsCutThrough.discOnLeft_of_turn`: the side read from angles.
-/

open Function Set BordismB PreAbstractSimplicialComplex ShortProofs.TuraevViroExtended
open scoped Manifold

noncomputable section

namespace TuraevViro.Surfaces

variable {n k N : ℕ} {M : BordismB.ClosedOrientedManifold 1}
  {S : BordismB (BordismB.ClosedOrientedManifold.empty 1) M}
  {ℓ : Fin n → ℝ → M.carrier} {γ : Fin k → ℝ → S.carrier} {κ : Type} {q : κ → M.carrier}
  {U : SurfaceTriangulation false S q} {φ : Fin (n * N) → Fin U.triangulation.numVertices}
  {v : Fin k → ℕ → Fin U.triangulation.numVertices}

variable (U φ) in
/-- The disc is on the left of every forward step of the loop `j`. -/
def DiscOnLeft (j : Fin n) : Prop :=
  ∀ a, ∀ d : U.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
    d.1 = (φ (finProdFinEquiv (j, a)), φ (finProdFinEquiv (j, stepSucc a))) →
      ∃ i, U.closure.face d = Sum.inr i

/-- Some steps after `b`. -/
theorem coe_stepSucc_iterate (b : Fin N) (m : ℕ) :
    ((stepSucc^[m] b : Fin N) : ℕ) = ((b : ℕ) + m) % N := by
  induction m with
  | zero => simp [Nat.mod_eq_of_lt b.2]
  | succ m ih =>
    rw [Function.iterate_succ_apply', stepSucc]
    show ((stepSucc^[m] b : Fin N) + 1 : ℕ) % N = _
    rw [ih, Nat.mod_add_mod, Nat.add_assoc]

/-- A property kept by steps holds everywhere if somewhere. -/
theorem forall_of_stepSucc {Q : Fin N → Prop} (h : ∀ a, Q a → Q (stepSucc a)) {b : Fin N}
    (hb : Q b) (a : Fin N) : Q a := by
  have hiter : ∀ m c, Q c → Q (stepSucc^[m] c) := fun m c hc => by
    induction m with
    | zero => exact hc
    | succ m ih => rw [Function.iterate_succ_apply']; exact h _ ih
  have e : stepSucc^[N - b + a] b = a := Fin.ext (by
    rw [coe_stepSucc_iterate, show (b : ℕ) + (N - b + a) = N + a by have := b.2; omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt a.2])
  exact e ▸ hiter _ b hb

/-- In more than two steps no two steps return. -/
theorem stepSucc_stepSucc_ne (hN : 2 < N) (a : Fin N) : stepSucc (stepSucc a) ≠ a := fun e => by
  have e' : ((((a : ℕ) + 1) % N) + 1) % N = a := congrArg Fin.val e
  rw [Nat.mod_add_mod] at e'
  have := a.2
  rcases lt_or_ge ((a : ℕ) + 2) N with h | h
  · rw [Nat.mod_eq_of_lt h] at e'
    omega
  · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)] at e'
    omega

namespace IsCutThrough

variable (hcut : IsCutThrough U ℓ γ N φ v) (hℓ : IsCircleLoops ℓ) (hN : 2 < N) {j : Fin n}
include hcut

/-- A step of a loop is on the circles. -/
theorem onCircles_step (j : Fin n) (a : Fin N) :
    U.OnCircles {φ (finProdFinEquiv (j, a)), φ (finProdFinEquiv (j, stepSucc a))} := by
  obtain ⟨hne, hf, hedge⟩ := hcut.circle j a a.2
  set b := φ (finProdFinEquiv (j, a))
  set b' := φ (finProdFinEquiv (j, stepSucc a))
  have hne' : b ≠ b' := hne
  have hx0 : (Pi.single b (1 - 1 / 2) + Pi.single b' (1 / 2) :
      Fin U.triangulation.numVertices → ℝ) ∈ stdSimplex ℝ (Fin U.triangulation.numVertices) :=
    ⟨fun u => by
      simp only [Pi.add_apply, Pi.single_apply]
      split_ifs <;> norm_num, by simp [Finset.sum_add_distrib]⟩
  let x : stdSimplex ℝ (Fin U.triangulation.numVertices) := ⟨_, hx0⟩
  have hx : (x : Fin U.triangulation.numVertices → ℝ) ∈
      U.triangulation.complex.stdRealization :=
    AbstractSimplicialComplex.closedFace_subset_realization _ hf ⟨x.2, fun u hu => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
      show (Pi.single b (1 - 1 / 2) + Pi.single b' (1 / 2) : _ → ℝ) u = 0
      simp [show u ≠ b from hu.1, show u ≠ b' from hu.2]⟩
  refine ⟨x, _, ⟨hx, hedge (1 / 2) ⟨by norm_num, by norm_num⟩ hx⟩, fun u hu => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  show (0 : ℝ) < (Pi.single b (1 - 1 / 2) + Pi.single b' (1 / 2) : _ → ℝ) u
  rcases hu with rfl | rfl <;> norm_num [hne', hne'.symm]

include hℓ hN

omit hℓ hN in
/-- The points of the loops determine their parameters. -/
theorem eq_of_circle_eq {j' : Fin n} {a a' : Fin N}
    (h : φ (finProdFinEquiv (j, a)) = φ (finProdFinEquiv (j', a'))) : j = j' ∧ a = a' :=
  Prod.ext_iff.1 (finProdFinEquiv.injective (hcut.strictMono.injective h))

/-- A side of a disc at a point of a loop runs along it, and the rotation leads to the other step
there, which has the disc on its right. -/
theorem rot_side_of_inr {g : U.triangulation.complex.toPreAbstractSimplicialComplex.Dart}
    {i : κ} (hg : U.closure.face g = Sum.inr i) {a : Fin N}
    (ha : g.1.1 = φ (finProdFinEquiv (j, stepSucc a))) :
    (g.1.2 = φ (finProdFinEquiv (j, stepSucc (stepSucc a))) ∧
        (U.closure.rot g).1.2 = φ (finProdFinEquiv (j, a)) ∨
      g.1.2 = φ (finProdFinEquiv (j, a)) ∧
        (U.closure.rot g).1.2 = φ (finProdFinEquiv (j, stepSucc (stepSucc a)))) ∧
      U.closure.face (U.closure.rot g).swap = Sum.inr i := by
  have hface : U.closure.face (U.closure.rot g).swap = Sum.inr i :=
    (face_flip_rot U.closure.toMap g).trans hg
  have hfst : (U.closure.rot g).1.1 = g.1.1 := fst_rot U.closure g
  have hdir : ∀ e, e.1.1 = g.1.1 →
      ((∃ i', U.closure.face e = Sum.inr i') ∨ ∃ i', U.closure.face e.swap = Sum.inr i') →
      e.1.2 = φ (finProdFinEquiv (j, stepSucc (stepSucc a))) ∨
        e.1.2 = φ (finProdFinEquiv (j, a)) := fun e he hi => by
    obtain ⟨j', b, h | h⟩ :=
      hcut.exists_step_of_onCircles hℓ (by omega) ((onCircles_pair_iff e).2 hi)
    · obtain ⟨rfl, rfl⟩ := eq_of_circle_eq hcut
        ((ha.symm.trans he.symm).trans (congrArg Prod.fst h))
      exact Or.inl (congrArg Prod.snd h)
    · obtain ⟨rfl, e'⟩ := eq_of_circle_eq hcut
        ((ha.symm.trans he.symm).trans (congrArg Prod.fst h))
      exact Or.inr (stepSucc_bijective.1 e' ▸ congrArg Prod.snd h)
  -- the rotation moves the dart, as there are two steps at the point
  have hne : U.closure.rot g ≠ g := fun hfix => by
    obtain ⟨d₁, h₁⟩ := hcut.exists_circle_dart j (stepSucc a)
    obtain ⟨d₂, h₂⟩ := hcut.exists_circle_dart j a
    have hall : ∀ e, e.1.1 = g.1.1 → e = g := fun e he => by
      obtain ⟨m, hm⟩ := ((U.closure.vert_eq_iff _ _).1 he.symm).exists_nat_pow_eq
      rw [← hm, Equiv.Perm.coe_pow]
      exact iterate_fixed hfix m
    have e := (congrArg (fun x => x.1.2) ((hall d₁ ((congrArg Prod.fst h₁).trans ha.symm)).trans
      (hall d₂.swap ((congrArg Prod.snd h₂).trans ha.symm)).symm) :)
    exact stepSucc_stepSucc_ne hN a (eq_of_circle_eq hcut
      ((congrArg Prod.snd h₁).symm.trans (e.trans (congrArg Prod.fst h₂)))).2
  refine ⟨?_, hface⟩
  rcases hdir g rfl (Or.inl ⟨i, hg⟩) with h | h <;>
    rcases hdir _ hfst (Or.inr ⟨i, hface⟩) with h' | h'
  · exact absurd (Subtype.ext (Prod.ext hfst (h'.trans h.symm))) hne
  · exact Or.inl ⟨h, h'⟩
  · exact Or.inr ⟨h, h'⟩
  · exact absurd (Subtype.ext (Prod.ext hfst (h'.trans h.symm))) hne

/-- The step before a forward step with the disc on the left has it on the left. -/
theorem forward_pred {a : Fin N}
    (h : ∃ d i, d.1 = (φ (finProdFinEquiv (j, stepSucc a)),
      φ (finProdFinEquiv (j, stepSucc (stepSucc a)))) ∧ U.closure.face d = Sum.inr i) :
    ∃ d i, d.1 = (φ (finProdFinEquiv (j, a)), φ (finProdFinEquiv (j, stepSucc a))) ∧
      U.closure.face d = Sum.inr i := by
  obtain ⟨g, i, hg, hi⟩ := h
  obtain ⟨⟨-, h2⟩ | ⟨h1, -⟩, hface⟩ := rot_side_of_inr hcut hℓ hN hi (congrArg Prod.fst hg)
  · exact ⟨_, i, Prod.ext h2 ((fst_rot U.closure g).trans (congrArg Prod.fst hg)), hface⟩
  · exact absurd (eq_of_circle_eq hcut ((congrArg Prod.snd hg).symm.trans h1)).2
      (stepSucc_stepSucc_ne hN a)

/-- The step after a backward step with the disc on the left has it on the left. -/
theorem backward_succ {a : Fin N}
    (h : ∃ d i, d.1 = (φ (finProdFinEquiv (j, stepSucc a)), φ (finProdFinEquiv (j, a))) ∧
      U.closure.face d = Sum.inr i) :
    ∃ d i, d.1 = (φ (finProdFinEquiv (j, stepSucc (stepSucc a))),
      φ (finProdFinEquiv (j, stepSucc a))) ∧ U.closure.face d = Sum.inr i := by
  obtain ⟨g, i, hg, hi⟩ := h
  obtain ⟨⟨h1, -⟩ | ⟨-, h2⟩, hface⟩ := rot_side_of_inr hcut hℓ hN hi (congrArg Prod.fst hg)
  · exact absurd (eq_of_circle_eq hcut (h1.symm.trans (congrArg Prod.snd hg))).2
      (stepSucc_stepSucc_ne hN a)
  · exact ⟨_, i, Prod.ext h2 ((fst_rot U.closure g).trans (congrArg Prod.fst hg)), hface⟩

omit hℓ in
/-- The disc is not on both sides of a loop. -/
theorem not_backward_of_discOnLeft (hj : DiscOnLeft U φ j) {a : Fin N}
    {d : U.triangulation.complex.toPreAbstractSimplicialComplex.Dart}
    (hd : d.1 = (φ (finProdFinEquiv (j, stepSucc a)), φ (finProdFinEquiv (j, a)))) :
    ¬ ∃ i, U.closure.face d = Sum.inr i := by
  rintro ⟨i, hi⟩
  obtain ⟨e, he⟩ := hcut.exists_circle_dart j (stepSucc a)
  obtain ⟨i', hi'⟩ := hj _ e he
  have := congrArg (fun x => x.1.2) (U.closure.disc_vertex_inj e d i' i hi' hi
    ((congrArg Prod.fst he).trans (congrArg Prod.fst hd).symm))
  exact stepSucc_stepSucc_ne hN a (Prod.ext_iff.1 (finProdFinEquiv.injective
    (hcut.strictMono.injective ((congrArg Prod.snd he).symm.trans
      (this.trans (congrArg Prod.snd hd)))))).2

/-- **One side.**  When the disc is not on the left of the forward steps it is on the left of all
backward steps and of no forward one. -/
theorem not_discOnLeft (hj : ¬ DiscOnLeft U φ j) (a : Fin N) :
    (∀ d, d.1 = (φ (finProdFinEquiv (j, stepSucc a)), φ (finProdFinEquiv (j, a))) →
        ∃ i, U.closure.face d = Sum.inr i) ∧
      ∀ d, d.1 = (φ (finProdFinEquiv (j, a)), φ (finProdFinEquiv (j, stepSucc a))) →
        ¬ ∃ i, U.closure.face d = Sum.inr i := by
  have hfwd : ∀ b, ¬ ∃ d i, d.1 = (φ (finProdFinEquiv (j, b)),
      φ (finProdFinEquiv (j, stepSucc b))) ∧ U.closure.face d = Sum.inr i := fun b hb => by
    refine hj fun c e he => ?_
    have hne : ¬ ∀ c, ¬ ∃ d i, d.1 = (φ (finProdFinEquiv (j, c)),
        φ (finProdFinEquiv (j, stepSucc c))) ∧ U.closure.face d = Sum.inr i := fun h => h b hb
    obtain ⟨d, i, hd, hi⟩ := not_not.1 fun hc => hne
      (forall_of_stepSucc (fun c hc h => hc (forward_pred hcut hℓ hN h)) hc)
    obtain rfl : d = e := Subtype.ext (hd.trans he.symm)
    exact ⟨i, hi⟩
  refine ⟨fun d hd => ?_, fun d hd hi => hfwd a (hi.elim fun i hi => ⟨d, i, hd, hi⟩)⟩
  -- some backward step has the disc
  obtain ⟨e, he⟩ := hcut.exists_circle_dart j a
  have hback : ∃ b, ∃ d i, d.1 = (φ (finProdFinEquiv (j, stepSucc b)), φ (finProdFinEquiv (j, b)))
      ∧ U.closure.face d = Sum.inr i := by
    rcases (onCircles_pair_iff e).1 (by rw [he]; exact onCircles_step hcut j a) with
      ⟨i, hi⟩ | ⟨i, hi⟩
    · exact absurd ⟨e, i, he, hi⟩ (hfwd a)
    · exact ⟨a, e.swap, i, congrArg Prod.swap he, hi⟩
  obtain ⟨b, hb⟩ := hback
  obtain ⟨d', i, hd', hi⟩ := forall_of_stepSucc
    (Q := fun b => ∃ d i, d.1 = (φ (finProdFinEquiv (j, stepSucc b)), φ (finProdFinEquiv (j, b)))
      ∧ U.closure.face d = Sum.inr i) (fun c => backward_succ hcut hℓ hN) hb a
  obtain rfl : d' = d := Subtype.ext (hd'.trans hd.symm)
  exact ⟨i, hi⟩

section Turn

variable {p : Fin U.triangulation.numVertices → ℂ} (hst : IsStraight U.triangulation p)
  (hP : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → {a, b, c} ∈ U.triangulation.faces →
    (U.triangulation.IsPositiveOrdering S.orientation ![a, b, c] ↔ 0 < area p a b c))
  {a : Fin N} {x : Fin U.triangulation.numVertices}
  (hx : ∃ d : U.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
    d.1 = (φ (finProdFinEquiv (j, stepSucc a)), x))
include hst hP hx

/-- **The side from angles.**  An edge between the forward and the backward one, read
counterclockwise from the forward one, is on the left of the backward steps. -/
theorem not_discOnLeft_of_turn (hne : x ≠ φ (finProdFinEquiv (j, stepSucc (stepSucc a))))
    (hlt : turnFrom (p (φ (finProdFinEquiv (j, stepSucc a))))
        (p (φ (finProdFinEquiv (j, stepSucc (stepSucc a))))) (p x) <
      turnFrom (p (φ (finProdFinEquiv (j, stepSucc a))))
        (p (φ (finProdFinEquiv (j, stepSucc (stepSucc a))))) (p (φ (finProdFinEquiv (j, a))))) :
    ¬ DiscOnLeft U φ j := fun hj => by
  obtain ⟨g, hg⟩ := hcut.exists_circle_dart j (stepSucc a)
  obtain ⟨i, hi⟩ := hj _ g hg
  obtain ⟨d, hd⟩ := hx
  obtain ⟨h | h, -⟩ := rot_side_of_inr hcut hℓ hN hi (congrArg Prod.fst hg)
  · have hgr : g ≠ U.closure.rot g := fun e =>
      stepSucc_stepSucc_ne hN a (eq_of_circle_eq hcut
        (h.1.symm.trans ((congrArg (fun y => y.1.2) e).trans h.2))).2
    refine hgr (hst.rot_eq_of_turn_lt U.closure hP (u := g) (v := U.closure.rot g) (a := d) hi
      (Or.inl rfl) (Or.inr rfl) hgr ((congrArg Prod.fst hd).trans (congrArg Prod.fst hg).symm)
      (fun e => hne ((congrArg Prod.snd hd).symm.trans
        ((congrArg (fun y => y.1.2) e).trans (congrArg Prod.snd hg)))) ?_).2
    simpa [chord, turnFrom, hd, hg, h.2, fst_rot U.closure g] using hlt
  · exact stepSucc_stepSucc_ne hN a
      (eq_of_circle_eq hcut ((congrArg Prod.snd hg).symm.trans h.1)).2

/-- **The side from angles, reversed.**  An edge between the backward and the forward one, read
counterclockwise from the backward one, is on the left of the forward steps. -/
theorem discOnLeft_of_turn (hne : x ≠ φ (finProdFinEquiv (j, a)))
    (hlt : turnFrom (p (φ (finProdFinEquiv (j, stepSucc a)))) (p (φ (finProdFinEquiv (j, a))))
        (p x) <
      turnFrom (p (φ (finProdFinEquiv (j, stepSucc a)))) (p (φ (finProdFinEquiv (j, a))))
        (p (φ (finProdFinEquiv (j, stepSucc (stepSucc a)))))) :
    DiscOnLeft U φ j := by
  by_contra hj
  obtain ⟨e, he⟩ := hcut.exists_circle_dart j a
  obtain ⟨i, hi⟩ := (not_discOnLeft hcut hℓ hN hj a).1 e.swap (congrArg Prod.swap he)
  have hg : e.swap.1 = (φ (finProdFinEquiv (j, stepSucc a)), φ (finProdFinEquiv (j, a))) :=
    congrArg Prod.swap he
  obtain ⟨d, hd⟩ := hx
  obtain ⟨h | h, -⟩ := rot_side_of_inr hcut hℓ hN hi (congrArg Prod.fst hg)
  · exact stepSucc_stepSucc_ne hN a
      (eq_of_circle_eq hcut (h.1.symm.trans (congrArg Prod.snd hg))).2
  · have hgr : e.swap ≠ U.closure.rot e.swap := fun e' =>
      stepSucc_stepSucc_ne hN a (eq_of_circle_eq hcut
        (h.1.symm.trans ((congrArg (fun y => y.1.2) e').trans h.2))).2.symm
    refine hgr (hst.rot_eq_of_turn_lt U.closure hP (u := e.swap) (v := U.closure.rot e.swap)
      (a := d) hi (Or.inl rfl) (Or.inr rfl) hgr
      ((congrArg Prod.fst hd).trans (congrArg Prod.fst hg).symm)
      (fun e' => hne ((congrArg Prod.snd hd).symm.trans
        ((congrArg (fun y => y.1.2) e').trans (congrArg Prod.snd hg)))) ?_).2
    simpa [chord, turnFrom, hd, hg, h.2, fst_rot U.closure e.swap] using hlt

end Turn

end IsCutThrough

end TuraevViro.Surfaces
