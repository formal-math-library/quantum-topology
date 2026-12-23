import Mathlib.Data.Fintype.EquivFin
import Mathlib.GroupTheory.GroupAction.Period
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Canon.Other.Proofs.Lemmas.Skein.Torus.Lattice.Mosaic

/-!
# Following the strands of a mosaic

An entry is a cell with a side at which a strand enters it. Going on along the strand permutes the
entries; reversing the strand turns this permutation into its inverse, and no strand comes back
to an entry of itself reversed. So the components of a mosaic are the orbits up to reversal, and
each is a periodic walk on the lattice.
-/

noncomputable section

open Equiv

namespace Canon.Skein.Torus

section Entries

variable {G : Type*} (f : G → Tile)

/-- The strands match along the sides of the cells. -/
def IsMatching [AddCommGroup G] (g : ℤ × ℤ →+ G) : Prop :=
  ∀ v (a : Side), ((f v).partner a).isSome = ((f (v + g a.vec)).partner a.opp).isSome

/-- A cell with a side at which it has a strand. -/
abbrev Entry : Type _ := {p : G × Side // ((f p.1).partner p.2).isSome}

namespace Entry

variable {f}

/-- The side at which the strand of an entry leaves the cell. -/
def exit (p : Entry f) : Side := ((f p.1.1).partner p.1.2).get p.2

/-- The strand of an entry runs from its side to its exit. -/
lemma partner_eq (p : Entry f) : (f p.1.1).partner p.1.2 = some p.exit := (Option.some_get p.2).symm

/-- The exit is the only side joined to an entry. -/
lemma exit_eq {p : Entry f} {b : Side} (h : (f p.1.1).partner p.1.2 = some b) : p.exit = b :=
  Option.some_injective _ (p.partner_eq.symm.trans h)

/-- The same strand in the opposite direction. -/
def rev (p : Entry f) : Entry f :=
  ⟨(p.1.1, p.exit), by rw [Tile.partner_symm p.partner_eq]; rfl⟩

/-- The exit of the reversed strand is the old entry. -/
lemma exit_rev (p : Entry f) : p.rev.exit = p.1.2 :=
  exit_eq (Tile.partner_symm p.partner_eq)

/-- Reversing twice does nothing. -/
lemma rev_rev (p : Entry f) : p.rev.rev = p :=
  Subtype.ext (Prod.ext rfl p.exit_rev)

/-- A strand differs from its reverse. -/
lemma rev_ne (p : Entry f) : p.rev ≠ p := fun h =>
  Tile.partner_ne p.partner_eq (congrArg (fun q : Entry f => q.1.2) h)

variable [AddCommGroup G] {g : ℤ × ℤ →+ G} (hm : IsMatching f g)

/-- The entry that follows along the strand. -/
def advance (p : Entry f) : Entry f :=
  ⟨(p.1.1 + g p.exit.vec, p.exit.opp), by
    rw [← hm p.1.1 p.exit, Tile.partner_symm p.partner_eq]; rfl⟩

/-- Reversing, advancing and reversing undoes advancing. -/
lemma rev_advance_rev_advance (p : Entry f) : (advance hm (advance hm p).rev).rev = p := by
  have h1 : (advance hm p).rev.exit = p.exit.opp := exit_rev _
  have h2 : advance hm (advance hm p).rev = p.rev := by
    refine Subtype.ext (Prod.ext ?_ ?_)
    · show p.1.1 + g p.exit.vec + g (advance hm p).rev.exit.vec = p.1.1
      rw [h1, Side.vec_opp, map_neg, add_neg_cancel_right]
    · show (advance hm p).rev.exit.opp = p.exit
      rw [h1, Side.opp_opp]
  rw [h2, rev_rev]

/-- Following the strands is a permutation of the entries. -/
def step : Perm (Entry f) where
  toFun := advance hm
  invFun p := (advance hm p.rev).rev
  left_inv := rev_advance_rev_advance hm
  right_inv p := by
    have h := rev_advance_rev_advance hm p.rev
    rw [← rev_rev (advance hm (advance hm p.rev).rev), h, rev_rev]

/-- Reversal as a permutation. -/
def revPerm : Perm (Entry f) := Function.Involutive.toPerm rev rev_rev

/-- Reversal inverts following the strands. -/
lemma rev_zpow (k : ℤ) (p : Entry f) : ((step hm ^ k) p).rev = (step hm ^ (-k)) p.rev := by
  have h : revPerm * step hm * (revPerm (f := f))⁻¹ = (step hm)⁻¹ := by
    ext p : 1
    rfl
  have hk : (step hm) ^ (-k) = revPerm * step hm ^ k * (revPerm (f := f))⁻¹ := by
    rw [← conj_zpow, h, zpow_neg, inv_zpow]
  rw [hk]
  show _ = ((step hm ^ k) p.rev.rev).rev
  rw [rev_rev]

/-- No strand comes back to one of its entries reversed. -/
lemma rev_ne_zpow (p : Entry f) (k : ℤ) : p.rev ≠ (step hm ^ k) p := by
  intro h
  obtain ⟨j, hj | hj⟩ := Int.even_or_odd' k
  · refine rev_ne ((step hm ^ j) p) ?_
    rw [rev_zpow, h, ← Perm.mul_apply, ← zpow_add, show -j + k = j by omega]
  · set q := (step hm ^ j) p
    have hq : q.rev = step hm q := by
      rw [rev_zpow, h, ← Perm.mul_apply, ← zpow_add, show -j + k = 1 + j by omega, zpow_one_add,
        Perm.mul_apply]
    exact Side.opp_ne q.exit (congrArg (fun x : Entry f => x.1.2) hq).symm

end Entry

end Entries

namespace Mosaic

variable {N : ℕ} (D : Mosaic N)

/-- The projection of lattice points to cells. -/
def cellHom (N : ℕ) : ℤ × ℤ →+ ZMod N × ZMod N :=
  AddMonoidHom.mk' (cell N) cell_add

/-- Matching holds on the torus. -/
lemma isMatching : IsMatching D.tile (cellHom N) := D.matching

/-- Matching holds on the plane. -/
lemma isMatching_lift : IsMatching (fun v => D.tile (cell N v)) (AddMonoidHom.id (ℤ × ℤ)) :=
  fun v a => by
    show _ = ((D.tile (cell N (v + a.vec))).partner a.opp).isSome
    rw [cell_add]
    exact D.matching _ _

/-- The entries on the torus. -/
abbrev Port : Type := Entry D.tile

/-- The entries on the plane. -/
abbrev Lift : Type := Entry fun v : ℤ × ℤ => D.tile (cell N v)

/-- Following the strands on the torus. -/
def step : Perm D.Port := Entry.step D.isMatching

/-- Following the strands on the plane. -/
def stepLift : Perm D.Lift := Entry.step D.isMatching_lift

variable {D}

/-- The projection of entries to the torus. -/
def project (p : D.Lift) : D.Port := ⟨(cell N p.1.1, p.1.2), p.2⟩

/-- Projection keeps the exit. -/
lemma exit_project (p : D.Lift) : (project p).exit = p.exit := rfl

/-- Projection commutes with reversal. -/
lemma project_rev (p : D.Lift) : project p.rev = (project p).rev := rfl

/-- Projection commutes with following the strands. -/
lemma project_step (p : D.Lift) : project (D.stepLift p) = D.step (project p) :=
  Subtype.ext (Prod.ext (cell_add _ _) rfl)

/-- Projection commutes with following the strands by any number of steps. -/
lemma project_zpow (k : ℤ) (p : D.Lift) :
    project ((D.stepLift ^ k) p) = (D.step ^ k) (project p) := by
  induction k using Int.induction_on with
  | zero => rfl
  | succ k ih =>
    rw [zpow_add_one, zpow_add_one, ← (Commute.self_zpow D.stepLift k).eq,
      ← (Commute.self_zpow D.step k).eq, Perm.mul_apply, Perm.mul_apply, project_step, ih]
  | pred k ih =>
    have h : ∀ q : D.Lift, project (D.stepLift⁻¹ q) = D.step⁻¹ (project q) := fun q =>
      (Perm.eq_inv_iff_eq).2 (by rw [← project_step, ← Perm.mul_apply, mul_inv_cancel]; rfl)
    rw [zpow_sub_one, zpow_sub_one, ← (Commute.inv_left (Commute.self_zpow D.stepLift _)).eq,
      ← (Commute.inv_left (Commute.self_zpow D.step _)).eq, Perm.mul_apply, Perm.mul_apply, h, ih]

/-- Translation by a multiple of `N` of the entries on the plane. -/
def shift (w : ℤ × ℤ) : Perm D.Lift :=
  Equiv.subtypeEquiv ((Equiv.addRight ((N : ℤ) • w)).prodCongr (Equiv.refl Side)) fun p => by
    have h : cell N (p.1 + (N : ℤ) • w) = cell N p.1 := by simp [cell]
    show _ ↔ ((D.tile (cell N (p.1 + (N : ℤ) • w))).partner p.2).isSome
    rw [h]

/-- Translation keeps the projection. -/
lemma project_shift (w : ℤ × ℤ) (p : D.Lift) : project (shift w p) = project p :=
  Subtype.ext (Prod.ext (show cell N (p.1.1 + (N : ℤ) • w) = cell N p.1.1 by simp [cell]) rfl)

/-- Entries with the same projection differ by a translation. -/
lemma exists_shift_eq {p q : D.Lift} (h : project p = project q) : ∃ w, shift w q = p := by
  have h1 := congrArg (fun x : D.Port => x.1.1) h
  have h2 := congrArg (fun x : D.Port => x.1.2) h
  simp only [project, cell, Prod.mk.injEq, ZMod.intCast_eq_intCast_iff_dvd_sub] at h1
  obtain ⟨⟨m, hm⟩, n, hn⟩ := h1
  refine ⟨(-m, -n), Subtype.ext (Prod.ext ?_ h2.symm)⟩
  refine Prod.ext ?_ ?_ <;> simp [shift] <;> linarith

/-- Translation commutes with following the strands. -/
lemma commute_shift (w : ℤ × ℤ) : Commute (shift w) D.stepLift := by
  ext p : 1
  have he : (shift w p).exit = p.exit :=
    (exit_project _).symm.trans ((congrArg Entry.exit (project_shift w p)).trans (exit_project p))
  refine Subtype.ext (Prod.ext ?_ ?_)
  · show p.1.1 + p.exit.vec + (N : ℤ) • w = p.1.1 + (N : ℤ) • w + (shift w p).exit.vec
    rw [he]; abel
  · show p.exit.opp = (shift w p).exit.opp
    rw [he]

variable [NeZero N] (D)

/-- Entries are equivalent when they lie on one strand, in either direction. -/
def componentSetoid : Setoid D.Port where
  r x y := D.step.SameCycle x y ∨ D.step.SameCycle x.rev y
  iseqv := by
    have hr : ∀ {x y : D.Port}, D.step.SameCycle x y → D.step.SameCycle x.rev y.rev := by
      rintro x y ⟨k, rfl⟩
      exact ⟨-k, (Entry.rev_zpow D.isMatching k x).symm⟩
    refine ⟨fun x => .inl (.refl _ _), fun {x y} h => ?_, fun {x y z} h h' => ?_⟩
    · rcases h with h | h
      · exact .inl h.symm
      · exact .inr (by simpa [Entry.rev_rev] using hr h.symm)
    · rcases h with h | h <;> rcases h' with h' | h'
      · exact .inl (h.trans h')
      · exact .inr ((hr h).trans h')
      · exact .inr (h.trans h')
      · exact .inl ((by simpa [Entry.rev_rev] using hr h : D.step.SameCycle x y.rev).trans h')

/-- The components of a mosaic. -/
abbrev Component : Type := Quotient D.componentSetoid

/-- The number of components. -/
def numComponents : ℕ := Nat.card D.Component

/-- The components are numbered. -/
def componentEquiv : Fin D.numComponents ≃ D.Component := (Finite.equivFin D.Component).symm

/-- An entry of each component. -/
def base (i : Fin D.numComponents) : D.Port := (D.componentEquiv i).out

/-- An entry on the plane over that of each component. -/
def baseLift (i : Fin D.numComponents) : D.Lift :=
  ⟨((cell_surjective (D.base i).1.1).choose, (D.base i).1.2), by
    show ((D.tile (cell N (cell_surjective (D.base i).1.1).choose)).partner (D.base i).1.2).isSome
    rw [(cell_surjective (D.base i).1.1).choose_spec]
    exact (D.base i).2⟩

/-- The base on the plane lies over the base. -/
lemma project_baseLift (i : Fin D.numComponents) : project (D.baseLift i) = D.base i :=
  Subtype.ext (Prod.ext (cell_surjective (D.base i).1.1).choose_spec rfl)

/-- The walk along a component on the plane. -/
def walk (i : Fin D.numComponents) (k : ℤ) : D.Lift := (D.stepLift ^ k) (D.baseLift i)

/-- The number of steps of a component. -/
def length (i : Fin D.numComponents) : ℕ := MulAction.period D.step (D.base i)

/-- A component has at least one step. -/
lemma length_pos (i : Fin D.numComponents) : 0 < D.length i :=
  MulAction.period_pos_of_orderOf_pos (orderOf_pos D.step) _

/-- The projection of the walk. -/
lemma project_walk (i : Fin D.numComponents) (k : ℤ) :
    project (D.walk i k) = (D.step ^ k) (D.base i) := by
  rw [walk, project_zpow, project_baseLift]

/-- Successive entries of the walk. -/
lemma walk_succ (i : Fin D.numComponents) (k : ℤ) :
    D.walk i (k + 1) = D.stepLift (D.walk i k) := by
  rw [walk, walk, add_comm, zpow_one_add]; rfl

/-- After its length a walk is back over its base, translated. -/
lemma exists_winding (i : Fin D.numComponents) :
    ∃ w, ∀ k, D.walk i (k + D.length i) = shift w (D.walk i k) := by
  obtain ⟨w, hw⟩ := exists_shift_eq (p := D.walk i (D.length i)) (q := D.baseLift i) (by
    rw [project_walk, project_baseLift]
    exact (MulAction.zpow_smul_eq_iff_period_dvd (g := D.step) (a := D.base i)).2 dvd_rfl)
  refine ⟨w, fun k => ?_⟩
  rw [walk, zpow_add, Perm.mul_apply, show (D.stepLift ^ (D.length i : ℤ)) (D.baseLift i) =
    shift w (D.baseLift i) from hw.symm, ← Perm.mul_apply,
    ← ((commute_shift w).zpow_right k).eq, Perm.mul_apply, walk]

/-- Every entry lies on a walk, in one of the directions. -/
lemma exists_walk (x : D.Port) :
    ∃ i k, project (D.walk i k) = x ∨ project (D.walk i k) = x.rev := by
  refine ⟨D.componentEquiv.symm (Quotient.mk _ x), ?_⟩
  set i := D.componentEquiv.symm (Quotient.mk _ x)
  have h : D.componentSetoid.r (D.base i) x := by
    refine Quotient.exact ?_
    rw [base, Quotient.out_eq, Equiv.apply_symm_apply]
  rcases h with h | ⟨k, hk⟩
  · obtain ⟨k, hk⟩ := h
    exact ⟨k, .inl ((project_walk D i k).trans hk)⟩
  · refine ⟨-k, .inr ?_⟩
    rw [project_walk, ← hk, step, Entry.rev_zpow, Entry.rev_rev]

/-- Walks only meet along themselves, in their own direction. -/
lemma walk_eq_iff {i j : Fin D.numComponents} {k l : ℤ} :
    (D.step ^ k) (D.base i) = (D.step ^ l) (D.base j) ↔
      i = j ∧ ∃ m : ℤ, l = k + m * D.length i := by
  constructor
  · intro h
    have hij : i = j := D.componentEquiv.injective <| by
      rw [← Quotient.out_eq (D.componentEquiv i), ← Quotient.out_eq (D.componentEquiv j)]
      refine Quotient.sound (.inl ⟨-l + k, ?_⟩)
      rw [zpow_add, Perm.mul_apply, show ((D.step ^ k) (D.componentEquiv i).out) =
        (D.step ^ l) (D.base j) from h, ← Perm.mul_apply, ← zpow_add, neg_add_cancel]
      rfl
    subst hij
    refine ⟨rfl, ?_⟩
    have hd : (D.step ^ (-k + l)) (D.base i) = D.base i := by
      rw [zpow_add, Perm.mul_apply, ← h, ← Perm.mul_apply, ← zpow_add, neg_add_cancel]; rfl
    obtain ⟨m, hm⟩ := (MulAction.zpow_smul_eq_iff_period_dvd (g := D.step) (a := D.base i)).1 hd
    exact ⟨m, by rw [length]; linarith⟩
  · rintro ⟨rfl, m, rfl⟩
    rw [zpow_add, Perm.mul_apply]
    congr 1
    exact ((MulAction.zpow_smul_eq_iff_period_dvd (g := D.step) (a := D.base i)).2
      ⟨m, mul_comm _ _⟩).symm

/-- A walk meets no walk in the reverse direction. -/
lemma walk_ne_rev (i j : Fin D.numComponents) (k l : ℤ) :
    (D.step ^ k) (D.base i) ≠ ((D.step ^ l) (D.base j)).rev := by
  intro h
  have key : (D.base j).rev = (D.step ^ (l + k)) (D.base i) := by
    rw [zpow_add, Perm.mul_apply, h, step, Entry.rev_zpow, ← Perm.mul_apply, ← zpow_add,
      add_neg_cancel]
    rfl
  have hij : i = j := D.componentEquiv.injective <| by
    rw [← Quotient.out_eq (D.componentEquiv i), ← Quotient.out_eq (D.componentEquiv j)]
    refine Quotient.sound (Or.inr ⟨-(l + k), ?_⟩ : D.componentSetoid.r _ _)
    have hr := congrArg Entry.rev key
    rw [Entry.rev_rev, step, Entry.rev_zpow] at hr
    exact hr.symm
  subst hij
  exact Entry.rev_ne_zpow D.isMatching (D.base i) (l + k) key

end Mosaic

end Canon.Skein.Torus

end
