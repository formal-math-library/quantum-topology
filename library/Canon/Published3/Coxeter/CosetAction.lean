/-
The action of an Artin group on the cosets of a parabolic subgroup of its Coxeter group.
-/
import Canon.Lemmas.Links3.Coxeter.CosetLabels
import Canon.Published3.Coxeter.MinimalCosetReps

/-!
# The action of an Artin group on `W^T × A_T`

Let `W` be a Coxeter group with Artin group `A`, let `T` be a set of indices, let `W^T` be the set
of the minimal representatives of the left cosets of `W_T`, and let `A_T` be the Artin group of the
subsystem on `T`.  A simple reflection `s` carries the coset of `w ∈ W^T` to another coset, whose
minimal representative is `s w`, or it fixes the coset, and then `s w = w t` for one `t ∈ T`.  This
rule lifts to an action of `A` on the pairs `(w, a)` with `w ∈ W^T` and `a ∈ A_T`.  The elements of
`A_T` act on the pairs `(1, a)` by left multiplication, and so `A_T` embeds in `A`.

## Main definitions

* `Published3.Coxeter.cosetPerm cs T s`: the permutation of the pairs given by a generator.
* `Published3.Coxeter.cosetAction cs T`: the action of the Artin group on the pairs.
-/

namespace Published3.Coxeter

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {T : Set B}

/-- A simple reflection that does not fix the coset of a minimal representative carries it to a
minimal representative. -/
theorem simple_mul_mem_minLeftCosetReps {s : B} {w : W} (hw : w ∈ minLeftCosetReps cs T)
    (h : ¬∃ t : T, cs.simple s * w = w * cs.simple t) : cs.simple s * w ∈ minLeftCosetReps cs T :=
  fun t ht hd => h ⟨⟨t, ht⟩, simple_mul_eq_mul_simple_of_isRightDescent cs hw ht hd⟩

/-- A simple reflection that does not fix a coset does not fix the coset that it carries it to. -/
theorem not_exists_simple_mul {s : B} {w : W} (h : ¬∃ t : T, cs.simple s * w = w * cs.simple t) :
    ¬∃ t : T, cs.simple s * (cs.simple s * w) = cs.simple s * w * cs.simple t := fun ⟨t, ht⟩ =>
  h ⟨t, by rwa [mul_assoc, mul_right_inj] at ht⟩

variable (T)

open Classical in
/-- The permutation of `W^T × A_T` given by the generator `σ s` of the Artin group.  It sends the
pair `(w, a)` to `(w, σ t * a)` when `s w = w t` with `t ∈ T`, and to `(s w, a)` when there is no
such `t`. -/
noncomputable def cosetPerm (s : B) :
    Equiv.Perm (minLeftCosetReps cs T × (M.restrict T).BraidGroup) where
  toFun p :=
    if h : ∃ t : T, cs.simple s * p.1 = p.1 * cs.simple t then
      (p.1, (M.restrict T).braidGenerator h.choose * p.2)
    else (⟨cs.simple s * p.1, simple_mul_mem_minLeftCosetReps cs p.1.2 h⟩, p.2)
  invFun p :=
    if h : ∃ t : T, cs.simple s * p.1 = p.1 * cs.simple t then
      (p.1, ((M.restrict T).braidGenerator h.choose)⁻¹ * p.2)
    else (⟨cs.simple s * p.1, simple_mul_mem_minLeftCosetReps cs p.1.2 h⟩, p.2)
  left_inv p := by
    by_cases h : ∃ t : T, cs.simple s * p.1 = p.1 * cs.simple t
    · simp only [dif_pos h, inv_mul_cancel_left]
    · simp only [dif_neg h, dif_neg (not_exists_simple_mul cs h)]
      exact Prod.ext (Subtype.ext (cs.simple_mul_simple_cancel_left s)) rfl
  right_inv p := by
    by_cases h : ∃ t : T, cs.simple s * p.1 = p.1 * cs.simple t
    · simp only [dif_pos h, mul_inv_cancel_left]
    · simp only [dif_neg h, dif_neg (not_exists_simple_mul cs h)]
      exact Prod.ext (Subtype.ext (cs.simple_mul_simple_cancel_left s)) rfl

variable {T}

/-- The permutation of a generator, where the simple reflection moves the coset. -/
theorem cosetPerm_of_mem {s : B} {w w' : minLeftCosetReps cs T} (a : (M.restrict T).BraidGroup)
    (h : cs.simple s * w.1 = w'.1) : cosetPerm cs T s (w, a) = (w', a) := by
  have h' : ¬∃ t : T, cs.simple s * w = w * cs.simple t := fun ⟨t, ht⟩ =>
    w'.2 t t.2 <| by
      have := cs.not_isRightDescent_iff.1 (w.2 t t.2)
      rw [CoxeterSystem.IsRightDescent, ← h, ht, mul_assoc, cs.simple_mul_simple_self, mul_one]
      omega
  exact (dif_neg h').trans (Prod.ext (Subtype.ext h) rfl)

/-- The permutation of a generator, where the simple reflection fixes the coset. -/
theorem cosetPerm_of_eq {s : B} {w : minLeftCosetReps cs T} {t : T} (a : (M.restrict T).BraidGroup)
    (h : cs.simple s * w.1 = w.1 * cs.simple t) :
    cosetPerm cs T s (w, a) = (w, (M.restrict T).braidGenerator t * a) := by
  have h' : ∃ t : T, cs.simple s * w = w * cs.simple t := ⟨t, h⟩
  have ht : h'.choose = t := Subtype.ext <| simple_injective cs <|
    mul_left_cancel (h'.choose_spec.symm.trans h)
  exact (dif_pos h').trans (by rw [ht])

variable (T)

/-- The permutations given by the generators satisfy the braid relations. -/
theorem prod_map_cosetPerm (i j : B) :
    ((CoxeterSystem.braidWord M i j).map (cosetPerm cs T)).prod =
      ((CoxeterSystem.braidWord M j i).map (cosetPerm cs T)).prod :=
  prod_map_braidWord_eq cs (M.restrict T).braidGenerator_braidWord
    (fun _ _ _ a h => cosetPerm_of_mem cs a h) (fun _ _ _ a h => cosetPerm_of_eq cs a h) i j

/-- The **action of the Artin group on `W^T × A_T`**, for a set `T` of indices of a Coxeter system:
the pairs of a minimal representative `w` of a left coset of `W_T` and an element `a` of the Artin
group `A_T` of the subsystem on `T`.  The generator `σ s` sends `(w, a)` to `(w, σ t * a)` when
`s w = w t` with `t ∈ T`, and to `(s w, a)` otherwise.

See more: standard notion (Paris, Parabolic subgroups of Artin groups, J. Algebra 196, 1997) -/
noncomputable def cosetAction :
    M.BraidGroup →* Equiv.Perm (minLeftCosetReps cs T × (M.restrict T).BraidGroup) :=
  CoxeterMatrix.BraidGroup.lift (cosetPerm cs T) (prod_map_cosetPerm cs T)

end Published3.Coxeter
