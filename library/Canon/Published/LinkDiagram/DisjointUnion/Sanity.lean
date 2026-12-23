/-
Tests for disjoint unions of link diagrams.
-/
import Canon.Published.LinkDiagram.DisjointUnion
import Canon.Lemmas.Diagram.Pieces
import Canon.Lemmas.Diagram.Raw.Flows
import Canon.Lemmas.Diagram.SwitchCount
import Canon.LinkPoly.UnnormalizedJones

/-!
# Tests for disjoint unions of link diagrams

* Every finite family of diagrams has a disjoint union, and only one up to relabelling.
* The disjoint union of one diagram is that diagram, and that of no diagram is the empty diagram.
* Numbers of crossings and of components add up, and the brackets are multiplied.
* No arc joins crossings of two different members, so that a connected diagram is not the disjoint
  union of two diagrams with crossings.
* Two curls beside a circle.
-/

namespace Published.LinkDiagram

namespace DisjointUnionSanity

open Diagram Equiv

variable {ι : Type*} {E : ι → PD} {D D' : PD}

/-- The bijection between the ends at the crossings of all members of a family and the ends at the
crossings of one diagram that is given by a matching of the crossings and rotations of the
labels. -/
def dartEquiv (e : (Σ i, (E i).Crossing) ≃ D.Crossing) (r : (Σ i, (E i).Crossing) → ZMod 4) :
    (Σ i, (E i).Dart) ≃ D.Dart :=
  (sigmaProdDistrib (fun i => (E i).Crossing) (ZMod 4)).symm.trans
    (prodShear e fun x => Equiv.addRight (r x))

theorem dartEquiv_apply (e : (Σ i, (E i).Crossing) ≃ D.Crossing)
    (r : (Σ i, (E i).Crossing) → ZMod 4) (i : ι) (d : (E i).Dart) :
    dartEquiv e r ⟨i, d⟩ = (e ⟨i, d.1⟩, d.2 + r ⟨i, d.1⟩) := rfl

variable [Fintype ι]

/-- A permutation of a disjoint union that permutes each of its parts has the cycles of the
permutations of the parts. -/
theorem numCycles_eq_sum {α : Type*} [Fintype α] [DecidableEq α] {β : ι → Type*}
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)] (φ : (Σ i, β i) ≃ α) (σ : Perm α)
    (τ : ∀ i, Perm (β i)) (h : ∀ i b, σ (φ ⟨i, b⟩) = φ ⟨i, τ i b⟩) :
    numCycles σ = ∑ i, numCycles (τ i) := by
  classical
  have hσ : σ = φ.permCongrHom (Perm.sigmaCongrRightHom β τ) := by
    ext a
    obtain ⟨⟨i, b⟩, rfl⟩ := φ.surjective a
    rw [h]
    simp [permCongrHom]
  have hpow : ∀ (k : ℤ) (i : ι) (b : β i), (σ ^ k) (φ ⟨i, b⟩) = φ ⟨i, (τ i ^ k) b⟩ := by
    intro k i b
    rw [hσ, ← map_zpow, ← map_zpow]
    simp [permCongrHom]
  let g : (Σ i, β i) → Σ i, Quotient (Perm.SameCycle.setoid (τ i)) := fun x =>
    ⟨x.1, Quotient.mk _ x.2⟩
  have hsame : ∀ x y, σ.SameCycle (φ x) (φ y) ↔ g x = g y := by
    rintro ⟨i, b⟩ ⟨j, b'⟩
    constructor
    · rintro ⟨k, hk⟩
      rw [hpow, φ.apply_eq_iff_eq] at hk
      cases hk
      exact congrArg (Sigma.mk i) (Quotient.sound ⟨k, rfl⟩)
    · intro h'
      obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 h'
      obtain ⟨k, hk⟩ : (τ i).SameCycle b b' := Quotient.exact (eq_of_heq h')
      exact ⟨k, by rw [hpow, hk]⟩
  have hsame' : ∀ a a', σ.SameCycle a a' ↔ g (φ.symm a) = g (φ.symm a') := fun a a' => by
    rw [← hsame, φ.apply_symm_apply, φ.apply_symm_apply]
  have hcard : Nat.card (Quotient (Perm.SameCycle.setoid σ)) =
      Nat.card (Σ i, Quotient (Perm.SameCycle.setoid (τ i))) := by
    refine Nat.card_congr (Equiv.ofBijective
      (Quotient.lift (fun a => g (φ.symm a)) fun a a' h' => (hsame' a a').1 h') ⟨?_, ?_⟩)
    · intro x x' hxx'
      induction x using Quotient.inductionOn with | _ a
      induction x' using Quotient.inductionOn with | _ a'
      exact Quotient.sound ((hsame' a a').2 hxx')
    · rintro ⟨i, x⟩
      induction x using Quotient.inductionOn with | _ b
      exact ⟨Quotient.mk _ (φ ⟨i, b⟩), congrArg g (φ.symm_apply_apply ⟨i, b⟩)⟩
  rw [numCycles_eq_card_quotient, hcard, Nat.card_sigma]
  exact Finset.sum_congr rfl fun i _ => (numCycles_eq_card_quotient _).symm

/-- Property. The disjoint union of a single diagram is this diagram. -/
theorem isDisjointUnion_unique_iff [Unique ι] : IsDisjointUnion E D ↔ (E default).Iso D := by
  constructor
  · rintro ⟨hl, e, r, he, ho⟩
    refine ⟨by simpa using hl.symm, (uniqueSigma fun i => (E i).Crossing).symm.trans e,
      fun c => r ⟨default, c⟩, fun c j => he default c j, fun c j => ho default c j⟩
  · rintro ⟨hl, e, r, he, ho⟩
    refine ⟨by simpa using hl.symm, (uniqueSigma fun i => (E i).Crossing).trans e,
      fun x => r (uniqueSigma (fun i => (E i).Crossing) x), fun i c j => ?_, fun i c j => ?_⟩
    · obtain rfl := Unique.eq_default i
      exact he c j
    · obtain rfl := Unique.eq_default i
      exact ho c j

/-- Property. The disjoint union of no diagram is the empty diagram. -/
theorem isDisjointUnion_isEmpty_iff [IsEmpty ι] :
    IsDisjointUnion E D ↔ D.numCrossings = 0 ∧ D.loops = 0 := by
  constructor
  · rintro ⟨hl, e, -⟩
    exact ⟨by simpa using (Fintype.card_congr e).symm, by simpa using hl⟩
  · rintro ⟨hc, hl⟩
    have : IsEmpty D.Crossing := Fintype.card_eq_zero_iff.1 (by simpa using hc)
    exact ⟨by simpa using hl, Equiv.equivOfIsEmpty _ _, fun _ => 0, fun i => isEmptyElim i,
      fun i => isEmptyElim i⟩

/-- Property. The disjoint union of given diagrams is unique up to relabelling. -/
theorem iso_of_isDisjointUnion (h : IsDisjointUnion E D) (h' : IsDisjointUnion E D') :
    D.Iso D' := by
  obtain ⟨hl, e, r, he, ho⟩ := h
  obtain ⟨hl', e', r', he', ho'⟩ := h'
  refine ⟨hl.trans hl'.symm, e.symm.trans e', fun c => r' (e.symm c) - r (e.symm c), ?_, ?_⟩
  · intro c j
    obtain ⟨⟨i, c⟩, rfl⟩ := e.surjective c
    obtain ⟨j, rfl⟩ : ∃ k, k + r ⟨i, c⟩ = j := ⟨j - r ⟨i, c⟩, by ring⟩
    have h1 : j + r ⟨i, c⟩ + (r' ⟨i, c⟩ - r ⟨i, c⟩) = j + r' ⟨i, c⟩ := by ring
    rw [he]
    simp only [coe_trans, Function.comp_apply, symm_apply_apply, h1, he']
    exact Prod.ext rfl (by ring)
  · intro c j
    obtain ⟨⟨i, c⟩, rfl⟩ := e.surjective c
    obtain ⟨j, rfl⟩ : ∃ k, k + r ⟨i, c⟩ = j := ⟨j - r ⟨i, c⟩, by ring⟩
    have h1 : j + r ⟨i, c⟩ + (r' ⟨i, c⟩ - r ⟨i, c⟩) = j + r' ⟨i, c⟩ := by ring
    simp only [coe_trans, Function.comp_apply, symm_apply_apply, h1, ho', ho]

/-- Property. The crossings of the members are the crossings of the disjoint union. -/
theorem numCrossings_eq (h : IsDisjointUnion E D) : D.numCrossings = ∑ i, (E i).numCrossings := by
  obtain ⟨-, e, -⟩ := h
  simpa using (Fintype.card_congr e).symm

/-- Property. The components of the members are the components of the disjoint union. -/
theorem numComponentsB_eq (h : IsDisjointUnion E D) :
    D.numComponentsB = ∑ i, (E i).numComponentsB := by
  obtain ⟨hl, e, r, he, -⟩ := h
  have h1 : numCycles (D.oppPerm * D.edgePerm) =
      ∑ i, numCycles ((E i).oppPerm * (E i).edgePerm) := by
    refine numCycles_eq_sum (dartEquiv e r) _ _ fun i d => ?_
    change D.opp (D.edge (e ⟨i, d.1⟩, d.2 + r ⟨i, d.1⟩)) = _
    rw [he]
    exact Prod.ext rfl (add_right_comm _ _ _)
  have h2 : ∀ F : PD, 2 * F.numComponentsB = numCycles (F.oppPerm * F.edgePerm) + 2 * F.loops := by
    intro F
    obtain ⟨k, hk⟩ := F.even_numCycles_strand
    simp only [PD.numComponentsB, hk]
    omega
  have h3 : 2 * D.numComponentsB = 2 * ∑ i, (E i).numComponentsB := by
    rw [h2, h1, hl, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (h2 (E i)).symm
  omega

/-- Property. Every finite family of diagrams has a disjoint union. -/
theorem exists_isDisjointUnion (E : ι → PD) : ∃ D, IsDisjointUnion E D := by
  classical
  -- functions on the ends at the numbered crossings, and the ends themselves, from the members
  obtain ⟨n, ⟨e⟩⟩ : ∃ n, Nonempty ((Σ i, (E i).Crossing) ≃ Fin n) := ⟨_, ⟨Fintype.equivFin _⟩⟩
  have lift : ∀ {β : Type} (f : ∀ i, (E i).Dart → β),
      ∃ F : Fin n × ZMod 4 → β, ∀ i c j, F (e ⟨i, c⟩, j) = f i (c, j) := fun f =>
    ⟨fun d => f (e.symm d.1).1 ((e.symm d.1).2, d.2), fun i c j => by
      simp only
      rw [e.symm_apply_apply]⟩
  have ends : ∀ {P : Fin n × ZMod 4 → Prop}, (∀ i c j, P (e ⟨i, c⟩, j)) → ∀ d, P d := by
    rintro P hP ⟨c, j⟩
    obtain ⟨⟨i, c⟩, rfl⟩ := e.surjective c
    exact hP i c j
  -- the arcs and the strands over
  obtain ⟨edge, he⟩ := lift fun i d => (e ⟨i, ((E i).edge d).1⟩, ((E i).edge d).2)
  obtain ⟨over, ho⟩ := lift fun i => (E i).isOver
  have h1 : ∀ d, edge (edge d) = d := ends fun i c j => by
    rw [he, he, Prod.mk.eta, (E i).edge_edge]
  have h2 : ∀ d, edge d ≠ d := ends fun i c j h => by
    rw [he, Prod.mk.injEq, e.apply_eq_iff_eq] at h
    exact (E i).edge_ne (c, j) (Prod.ext (by simpa using h.1) h.2)
  have hp : Fact (IsPlanarPairing edge) := by
    refine ⟨h1, faceCount_eq_of_flows edge h1 h2 fun z hz hc => ?_⟩
    have h3 := fun i => exists_flow_potential (E i).edge (E i).edge_edge (E i).edge_ne
      ((isPlanarPairing_iff (E i).edge_edge).1 (E i).planar.out) (fun d => z (e ⟨i, d.1⟩, d.2))
      (fun d => by rw [← hz, he]) fun c => hc _
    choose g hg hgz using h3
    obtain ⟨G, hG⟩ := lift g
    exact ⟨G, ends fun i c j => by rw [he, hG, hG, hg], ends fun i c j => by
      rw [he, hG, hG, hgz i (c, j)]⟩
  refine ⟨⟨n, edge, h1, h2, over, fun c j => ?_, ∑ i, (E i).loops⟩, rfl, e, fun _ => 0,
    fun i c j => by simpa using he i c j, fun i c j => by simpa using ho i c j⟩
  obtain ⟨⟨i, c⟩, rfl⟩ := e.surjective c
  rw [ho, ho, (E i).isOver_rot]

/-- Property. The brackets of the members multiply to the bracket of the disjoint union. -/
theorem qBracketAt_eq_prod {R : Type*} [CommRing R] (q : Rˣ) (h : IsDisjointUnion E D) :
    LinkPoly.qBracketAt q D = ∏ i, LinkPoly.qBracketAt q (E i) := by
  classical
  obtain ⟨hl, e, r, he, ho⟩ := h
  -- a state of the union smooths each member on its own
  have h1 : ∀ s : D.State, numCycles (D.smoothPerm s * D.edgePerm) =
      ∑ i, numCycles ((E i).smoothPerm (fun c => s (e ⟨i, c⟩)) * (E i).edgePerm) := fun s => by
    refine numCycles_eq_sum (dartEquiv e r) _ _ fun i d => ?_
    change D.smooth s (D.edge (e ⟨i, d.1⟩, d.2 + r ⟨i, d.1⟩)) =
      dartEquiv e r ⟨i, (E i).smooth (fun c => s (e ⟨i, c⟩)) ((E i).edge d)⟩
    rw [he]
    simp only [PD.smooth, ho, dartEquiv_apply]
    split_ifs
    · exact Prod.ext rfl (add_right_comm _ _ _)
    · exact Prod.ext rfl (sub_add_eq_add_sub _ _ _).symm
  have h2 : ∀ s : D.State, D.numCircles s = ∑ i, (E i).numCircles fun c => s (e ⟨i, c⟩) := by
    intro s
    have h3 : 2 * D.numCircles s = 2 * ∑ i, (E i).numCircles fun c => s (e ⟨i, c⟩) := by
      rw [← D.numCycles_smoothPerm_mul, h1, hl, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => (E i).numCycles_smoothPerm_mul _
    omega
  have h3 : ∀ s : D.State, (Finset.univ.filter fun c => s c = true).card =
      ∑ i, (Finset.univ.filter fun c => s (e ⟨i, c⟩) = true).card := fun s => by
    simp only [Finset.card_filter]
    rw [← e.sum_comp, Fintype.sum_sigma]
  let S : D.State ≃ ∀ i, (E i).State :=
    (e.symm.arrowCongr (Equiv.refl Bool)).trans (piCurry fun _ _ => Bool)
  simp only [LinkPoly.qBracketAt]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ, ← S.sum_comp]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [h2, h3, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
  rfl

/-- Property. An arc of a disjoint union joins two crossings of the same member. So a diagram whose
crossings are connected by arcs is not the disjoint union of two diagrams with crossings. -/
theorem numCrossings_eq_zero_of_connected (h : IsDisjointUnion E D) (hD : D.numPieces = 1)
    {i j : ι} (hij : i ≠ j) : (E i).numCrossings = 0 ∨ (E j).numCrossings = 0 := by
  obtain ⟨-, e, r, he, -⟩ := h
  by_contra! hne
  let a : D.Crossing := e ⟨i, 0, Nat.pos_of_ne_zero hne.1⟩
  let b : D.Crossing := e ⟨j, 0, Nat.pos_of_ne_zero hne.2⟩
  have h1 : ∀ c, Relation.ReflTransGen D.Adj a c → (e.symm c).1 = i := fun c hc => by
    induction hc with
    | refl => simp [a]
    | @tail c _ _ h2 ih =>
      obtain ⟨k, rfl⟩ := h2
      obtain ⟨⟨i', c⟩, rfl⟩ := e.surjective c
      have h3 := he i' c (k - r ⟨i', c⟩)
      rw [sub_add_cancel] at h3
      rw [h3, symm_apply_apply]
      simpa using ih
  exact hij (by simpa [b] using (h1 b (D.reachable_of_numPieces_eq_one hD a b)).symm)

/-! ### Two curls beside a circle -/

/-- A closed curve with one crossing; the flag tells which of the two strands is over. -/
def curl (b : Bool) : PD where
  numCrossings := 1
  edge d := (d.1, 1 - d.2)
  isOver := PD.overOfOdd fun _ => b
  isOver_rot := PD.overOfOdd_rot _
  edge_ne := by decide +revert
  edge_edge := by decide +revert
  loops := 0
  planar := ⟨by decide⟩

/-- A circle without crossings. -/
def circle : PD where
  numCrossings := 0
  edge := id
  isOver _ := false
  loops := 1

/-- Two closed curves with one crossing each, and a circle. -/
def curls : PD where
  numCrossings := 2
  edge d := (d.1, 1 - d.2)
  isOver := PD.overOfOdd ![true, false]
  loops := 1
  planar := ⟨by decide⟩

instance {n : ℕ} (E : Fin n → PD) (D : PD) : Decidable (IsDisjointUnion E D) := by
  unfold IsDisjointUnion
  infer_instance

/-- Example. The two curls and the circle are drawn apart from one another, in any order. -/
theorem isDisjointUnion_curls :
    IsDisjointUnion ![curl true, curl false, circle] curls ∧
      IsDisjointUnion ![circle, curl false, curl true] curls := by
  decide

/-- Counterexamples. The circle must not be left out, nor counted twice, and the two curls have
different strands over. -/
theorem not_isDisjointUnion_curls :
    ¬ IsDisjointUnion ![curl true, curl false] curls ∧
      ¬ IsDisjointUnion ![curl true, curl false, circle, circle] curls ∧
      ¬ IsDisjointUnion ![curl true, curl true, circle] curls := by
  decide

end DisjointUnionSanity

end Published.LinkDiagram
