import Canon.Lemmas.Links3.Garside.IntervalGerm
import Canon.Published3.Coxeter.DualArtin
import Canon.Published3.Coxeter.DualArtinLift
import Canon.Published3.Coxeter.DualGerm
import Canon.Published3.Garside.GermGroup

/-!
# The group of the dual germ

The dual Artin group of a Coxeter group and an element `w` has the reflections of the interval
`[1, w]` as generators. The group of the dual germ has all the elements of the interval. They are
isomorphic.

## Main definitions

* `Published3.Coxeter.dualGermGroupEquiv cs w`: the isomorphism.
-/

namespace Published3.Coxeter

open GarsideBaxter Germ

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {w : W}

/-- The simple element over `u` is the product of the generators for each shortest factorisation of
`u` into reflections of the interval. -/
theorem simple_eq_prod {u : reflectionInterval cs w} {l : List (IntervalReflection cs w)}
    (h : intervalWordProd cs l = u) (hl : l.length = reflectionLength cs (u : W)) :
    DualArtin.simple u = (l.map (DualArtinGroup.of cs w)).prod := by
  obtain ⟨h1, h2⟩ := (DualArtin.exists_factorization u.2).choose_spec
  exact DualArtinGroup.prod_of_eq cs (h1.trans h.symm) (by rw [h1]; exact u.2)
    (by rw [h1, h2]) (hl.trans h2.symm)

/-- Simple elements are multiplied as in the dual germ. -/
theorem simple_mul_simple (u v x : reflectionInterval cs w)
    (h : (dualGerm cs w).mul u v = some x) :
    DualArtin.simple u * DualArtin.simple v = DualArtin.simple x := by
  obtain ⟨h1, h2⟩ := (Links.IntervalGerm.mul_eq_some_iff _ _ _ _ _ _).1 h
  obtain ⟨l, hl, hl'⟩ := DualArtin.exists_factorization u.2
  obtain ⟨m, hm, hm'⟩ := DualArtin.exists_factorization v.2
  rw [simple_eq_prod hl hl', simple_eq_prod hm hm', ← List.prod_append, ← List.map_append]
  refine (simple_eq_prod ?_ ?_).symm
  · rw [← h2, ← hl, ← hm]
    simp [intervalWordProd]
  · rw [List.length_append, hl', hm', ← h2, h1]

/-- The map from the interval to the group of the dual germ is multiplicative on the interval. -/
theorem isIntervalMul_of : IsIntervalMul cs (EnvelopingGroup.of (dualGerm cs w)) := by
  intro u v x h h'
  have h1 : (dualGerm cs w).mul u v = some x :=
    (Links.IntervalGerm.mul_eq_some_iff _ _ _ _ _ _).2 ⟨h ▸ h', h.symm⟩
  exact (mul_inv_eq_one.1 (PresentedGroup.one_of_mem (rels := (dualGerm cs w).relators)
    ⟨u, v, x, h1, rfl⟩)).symm

/-- The simple element over a reflection is its generator. -/
theorem simple_reflection (r : IntervalReflection cs w) :
    DualArtin.simple (cs := cs) ⟨(r : W), r.2.2⟩ = DualArtinGroup.of cs w r := by
  refine (simple_eq_prod (l := [r]) (by simp [intervalWordProd]) ?_).trans (by simp)
  refine le_antisymm (Nat.one_le_iff_ne_zero.2 fun h => ?_) ?_
  · have h1 := r.2.1.odd_length
    rw [eq_one_of_reflectionLength_eq_zero cs h] at h1
    simp at h1
  · simpa using reflectionLength_prod_le cs (l := [(r : W)]) (by simpa using r.2.1)

/-- The extension of the map from the interval to the group of the dual germ sends the simple
element over `u` to `u`. -/
theorem dualArtinLift_simple (u : reflectionInterval cs w) :
    dualArtinLift _ isIntervalMul_of (DualArtin.simple u) =
      EnvelopingGroup.of (dualGerm cs w) u := by
  obtain ⟨l, hl, hl'⟩ := DualArtin.exists_factorization u.2
  rw [simple_eq_prod hl hl', map_list_prod, List.map_map,
    ← isIntervalMul_of.prod_eq l u hl.symm hl'.symm]
  exact congrArg List.prod (List.map_congr_left fun r _ => PresentedGroup.toGroup.of _)

variable (cs w) in
/-- The **isomorphism** from the group of the dual germ to the dual Artin group. It sends an element
`u` of the interval `[1, w]` to the simple element over `u`, and its inverse sends the generator of
a reflection of the interval to this reflection.

See more: standard notion (D. Bessis, The dual braid monoid)
Convention: any element `w` is allowed in place of a Coxeter element. -/
noncomputable def dualGermGroupEquiv : (dualGerm cs w).EnvelopingGroup ≃* DualArtinGroup cs w :=
  MonoidHom.toMulEquiv
    (EnvelopingGroup.lift (dualGerm cs w) DualArtin.simple simple_mul_simple)
    (dualArtinLift (EnvelopingGroup.of (dualGerm cs w)) isIntervalMul_of)
    (PresentedGroup.ext fun u =>
      (congrArg _ (PresentedGroup.toGroup.of _)).trans (dualArtinLift_simple u))
    (PresentedGroup.ext fun r => by
      have h : dualArtinLift _ isIntervalMul_of (DualArtinGroup.of cs w r) =
          EnvelopingGroup.of (dualGerm cs w) ⟨r, r.2.2⟩ := PresentedGroup.toGroup.of _
      change EnvelopingGroup.lift _ DualArtin.simple simple_mul_simple
        (dualArtinLift _ isIntervalMul_of (DualArtinGroup.of cs w r)) = DualArtinGroup.of cs w r
      rw [h]
      exact (PresentedGroup.toGroup.of _).trans (simple_reflection r))

end Published3.Coxeter
