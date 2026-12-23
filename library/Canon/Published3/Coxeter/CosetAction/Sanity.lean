import Canon.Published3.Coxeter.ArtinParabolic
import Canon.Published3.Coxeter.CosetAction

/-!
# Tests for the action of an Artin group on `W^T × A_T`

* The action of a generator, in the two cases.
* The action lies over the action on the cosets of `W_T`, it commutes with right multiplication by
  `A_T`, and it is transitive.
* The elements of `A_T` act over the coset `W_T` by left multiplication.
* For the empty set the squares of the generators act trivially; for all indices the action is
  faithful.
-/

namespace Published3.Coxeter.CosetActionSanity

open CoxeterMatrix CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {T : Set B}

/-- Value. Where the simple reflection `s` carries the minimal representative `w` to another minimal
representative `w'`, the generator carries `(w, a)` to `(w', a)`. -/
theorem cosetAction_of_simple_mul {s : B} {w w' : minLeftCosetReps cs T}
    (a : (M.restrict T).BraidGroup) (h : cs.simple s * w.1 = w'.1) :
    cosetAction cs T (M.braidGenerator s) (w, a) = (w', a) := by
  rw [cosetAction, BraidGroup.lift_braidGenerator, cosetPerm_of_mem cs a h]

/-- Value. Where `s w = w t` with `t ∈ T`, the generator multiplies the second component by the
generator of `t`. -/
theorem cosetAction_of_simple_mul_eq {s : B} {w : minLeftCosetReps cs T} {t : T}
    (a : (M.restrict T).BraidGroup) (h : cs.simple s * w.1 = w.1 * cs.simple t) :
    cosetAction cs T (M.braidGenerator s) (w, a) = (w, (M.restrict T).braidGenerator t * a) := by
  rw [cosetAction, BraidGroup.lift_braidGenerator, cosetPerm_of_eq cs a h]

/-- Every element of the Artin group is reached from the identity by left multiplications with
generators and their inverses. -/
theorem braidGroup_induction {P : M.BraidGroup → Prop} (one : P 1)
    (mul : ∀ s g, P g → P (M.braidGenerator s * g))
    (inv : ∀ s g, P g → P ((M.braidGenerator s)⁻¹ * g)) (g : M.BraidGroup) : P g := by
  have hg : g ∈ Subgroup.closure (Set.range M.braidGenerator) := by
    rw [M.closure_range_braidGenerator]
    trivial
  induction hg using Subgroup.closure_induction_left with
  | one => exact one
  | mul_left x hx y _ hy =>
    obtain ⟨s, rfl⟩ := hx
    exact mul s y hy
  | inv_mul_cancel x hx y _ hy =>
    obtain ⟨s, rfl⟩ := hx
    exact inv s y hy

/-- A generator acts on the pairs over a coset in one of two ways. -/
theorem simple_mul_cases (s : B) (w : minLeftCosetReps cs T) :
    (∃ t : T, cs.simple s * w.1 = w.1 * cs.simple t) ∨
      ∃ w' : minLeftCosetReps cs T, cs.simple s * w.1 = w'.1 :=
  or_iff_not_imp_left.2 fun h => ⟨⟨_, simple_mul_mem_minLeftCosetReps cs w.2 h⟩, rfl⟩

/-- Property. The action commutes with the right multiplication by the elements of `A_T`. -/
theorem cosetAction_mul_right (g : M.BraidGroup) (w : minLeftCosetReps cs T)
    (a b : (M.restrict T).BraidGroup) :
    cosetAction cs T g (w, a * b) =
      ((cosetAction cs T g (w, a)).1, (cosetAction cs T g (w, a)).2 * b) := by
  have key : ∀ (s : B) (p : minLeftCosetReps cs T × (M.restrict T).BraidGroup),
      cosetAction cs T (M.braidGenerator s) (p.1, p.2 * b) =
        ((cosetAction cs T (M.braidGenerator s) p).1,
          (cosetAction cs T (M.braidGenerator s) p).2 * b) := fun s ⟨v, c⟩ => by
    rcases simple_mul_cases cs s v with ⟨t, ht⟩ | ⟨v', hv⟩
    · rw [cosetAction_of_simple_mul_eq cs _ ht, cosetAction_of_simple_mul_eq cs _ ht, mul_assoc]
    · rw [cosetAction_of_simple_mul cs _ hv, cosetAction_of_simple_mul cs _ hv]
  induction g using braidGroup_induction with
  | one => simp
  | mul s g ih =>
    rw [map_mul, Equiv.Perm.mul_apply, ih, Equiv.Perm.mul_apply, key]
  | inv s g ih =>
    rw [map_mul, Equiv.Perm.mul_apply, ih, Equiv.Perm.mul_apply, map_inv, Equiv.Perm.inv_eq_iff_eq,
      key, ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]

/-- Property. The action lies over the action of the Coxeter group on the cosets of `W_T`: the first
component of the image of `(w, a)` under `g` is the minimal representative of the coset of `g w`. -/
theorem cosetAction_fst (g : M.BraidGroup) (p : minLeftCosetReps M.toCoxeterSystem T ×
    (M.restrict T).BraidGroup) :
    (BraidGroup.toCoxeterGroup M g * p.1)⁻¹ * (cosetAction M.toCoxeterSystem T g p).1 ∈
      M.toCoxeterSystem.parabolicSubgroup T := by
  have key : ∀ (s : B) (p : minLeftCosetReps M.toCoxeterSystem T × (M.restrict T).BraidGroup),
      (M.toCoxeterSystem.simple s * p.1)⁻¹ *
        (cosetAction M.toCoxeterSystem T (M.braidGenerator s) p).1 ∈
          M.toCoxeterSystem.parabolicSubgroup T := fun s ⟨v, c⟩ => by
    rcases simple_mul_cases M.toCoxeterSystem s v with ⟨t, ht⟩ | ⟨v', hv⟩
    · rw [cosetAction_of_simple_mul_eq _ _ ht, ht, mul_inv_rev, inv_simple, inv_mul_cancel_right]
      exact Subgroup.subset_closure ⟨t, t.2, rfl⟩
    · rw [cosetAction_of_simple_mul _ _ hv, hv, inv_mul_cancel]
      exact one_mem _
  induction g using braidGroup_induction with
  | one => simp
  | mul s g ih =>
    have h1 := mul_mem ih (key s (cosetAction M.toCoxeterSystem T g p))
    rw [map_mul, map_mul, Equiv.Perm.mul_apply, BraidGroup.toCoxeterGroup_braidGenerator,
      ← toCoxeterSystem_simple]
    convert h1 using 1
    group
  | inv s g ih =>
    have h1 := mul_mem ih (inv_mem (key s (cosetAction M.toCoxeterSystem T
      ((M.braidGenerator s)⁻¹ * g) p)))
    rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel_left] at h1
    rw [map_mul, map_inv, BraidGroup.toCoxeterGroup_braidGenerator, ← toCoxeterSystem_simple]
    convert h1 using 1
    group

/-- Property. The elements of `A_T` act on the pairs over the coset `W_T` by left multiplication. -/
theorem cosetAction_artinParabolicHom (g a : (M.restrict T).BraidGroup) :
    cosetAction cs T (artinParabolicHom M T g) (⟨1, fun t _ => cs.not_isRightDescent_one t⟩, a) =
      (⟨1, fun t _ => cs.not_isRightDescent_one t⟩, g * a) := by
  have key : ∀ (t : T) (a : (M.restrict T).BraidGroup),
      cosetAction cs T (artinParabolicHom M T ((M.restrict T).braidGenerator t))
          (⟨1, fun t _ => cs.not_isRightDescent_one t⟩, a) =
        (⟨1, fun t _ => cs.not_isRightDescent_one t⟩, (M.restrict T).braidGenerator t * a) :=
    fun t a => by
      rw [artinParabolicHom, BraidGroup.lift_braidGenerator]
      exact cosetAction_of_simple_mul_eq cs a (by rw [mul_one, one_mul])
  induction g using braidGroup_induction with
  | one => rw [map_one, map_one, Equiv.Perm.one_apply, one_mul]
  | mul s g ih => rw [map_mul, map_mul, Equiv.Perm.mul_apply, ih, key, mul_assoc]
  | inv s g ih =>
    rw [map_mul, map_mul, Equiv.Perm.mul_apply, ih, map_inv, map_inv, Equiv.Perm.inv_eq_iff_eq, key,
      mul_assoc, mul_inv_cancel_left]

/-- Property. The action is transitive. -/
theorem exists_cosetAction_eq (p : minLeftCosetReps cs T × (M.restrict T).BraidGroup) :
    ∃ g, cosetAction cs T g (⟨1, fun t _ => cs.not_isRightDescent_one t⟩, 1) = p := by
  obtain ⟨⟨w, hw⟩, a⟩ := p
  induction hn : cs.length w using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    rcases eq_or_ne w 1 with rfl | hne
    · exact ⟨artinParabolicHom M T a, by rw [cosetAction_artinParabolicHom, mul_one]⟩
    obtain ⟨s, hs⟩ := cs.exists_leftDescent_of_ne_one hne
    have hv : cs.simple s * w ∈ minLeftCosetReps cs T :=
      simple_mul_mem_minLeftCosetReps cs hw fun ⟨t, ht⟩ => by
        have h1 := cs.not_isRightDescent_iff.1 (hw t t.2)
        have h2 := cs.isLeftDescent_iff.1 hs
        rw [ht] at h2
        omega
    obtain ⟨g, hg⟩ := ih _ (hn ▸ hs) _ hv rfl
    exact ⟨M.braidGenerator s * g, by
      rw [map_mul, Equiv.Perm.mul_apply, hg]
      exact cosetAction_of_simple_mul cs a (cs.simple_mul_simple_cancel_left s)⟩

/-- Value. For the empty set of indices the action factors through the Coxeter group: the square of
a generator acts trivially. -/
theorem cosetAction_empty (s : B) :
    cosetAction cs ∅ (M.braidGenerator s * M.braidGenerator s) = 1 := by
  refine Equiv.ext fun ⟨w, a⟩ => ?_
  rw [map_mul, Equiv.Perm.mul_apply, Equiv.Perm.one_apply,
    cosetAction_of_simple_mul (w' := ⟨cs.simple s * w, fun _ h => h.elim⟩) cs a rfl,
    cosetAction_of_simple_mul cs a (cs.simple_mul_simple_cancel_left s)]

/-- Example. For all indices the action is faithful. -/
theorem injective_cosetAction_univ : Function.Injective (cosetAction cs (Set.univ : Set B)) := by
  refine (injective_iff_map_eq_one _).2 fun g hg => ?_
  have hr : (artinParabolicHom M Set.univ).range = ⊤ := by
    rw [eq_top_iff, ← M.closure_range_braidGenerator, Subgroup.closure_le]
    rintro _ ⟨s, rfl⟩
    exact ⟨(M.restrict Set.univ).braidGenerator ⟨s, trivial⟩, BraidGroup.lift_braidGenerator _ _ _⟩
  obtain ⟨h, rfl⟩ := MonoidHom.range_eq_top.1 hr g
  have h1 := cosetAction_artinParabolicHom cs h 1
  rw [hg, Equiv.Perm.one_apply, mul_one] at h1
  have h2 : 1 = h := congrArg Prod.snd h1
  rw [← h2, map_one]

end Published3.Coxeter.CosetActionSanity
