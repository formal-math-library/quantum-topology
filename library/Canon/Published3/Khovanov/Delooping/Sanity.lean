/-
Tests of the delooping isomorphism.
-/
import Canon.Khovanov.Mutation.Sanity
import Canon.Published3.Khovanov.Delooping
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Tests of delooping

* The delooped form has no circles, and each circle contributes a factor `q + q⁻¹` to the graded
  count of the summands.
* A circle becomes `∅{1} ⊕ ∅{-1}`, by the two matrices of disks of the source.
* The functor conjugates by these isomorphisms, and a morphism can be recovered from its value.
* The delooped saddles between one and two circles are the multiplication and the comultiplication
  of `𝔽₂[X]/(X² - t)`, with the sphere with three dots for `t`, and a dot on a circle is the
  multiplication by `X` on the factor of that circle.
* The delooped bracket of a link diagram has one summand for each state and each set of circles,
  with the quantum degree of this Khovanov generator.
-/

namespace Published3.DeloopingSanity

open CategoryTheory BarNatan Finset KhovanovB.Wehrli

variable {k : ℕ}

/-- The delooped form has no circles. -/
theorem isEmpty_loop_delooped (M : Mat_ (ShiftedEll k)) (p : (delooped M).ι) :
    IsEmpty ((delooped M).X p).smoothing.Loop :=
  inferInstanceAs (IsEmpty (Fin 0))

/-- **The graded count**: every circle contributes a factor `q + q⁻¹`. -/
theorem sum_shift_delooped (M : Mat_ (ShiftedEll k)) :
    ∑ p, (LaurentPolynomial.T ((delooped M).X p).shift : LaurentPolynomial ℤ) =
      ∑ i, LaurentPolynomial.T (M.X i).shift *
        (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) ^
          Fintype.card (M.X i).smoothing.Loop := by
  refine (Fintype.sum_sigma _).trans (sum_congr rfl fun i _ => ?_)
  rw [add_comm, ← card_univ, ← sum_pow_mul_eq_add_pow, powerset_univ, mul_sum]
  refine sum_congr rfl fun S _ => ?_
  have h := card_le_card (subset_univ S)
  change LaurentPolynomial.T ((M.X i).shift + _) = _
  rw [LaurentPolynomial.T_pow, LaurentPolynomial.T_pow, ← LaurentPolynomial.T_add,
    ← LaurentPolynomial.T_add, Nat.cast_sub h]
  congr 1
  change _ + ((Fintype.card (M.X i).smoothing.Loop : ℤ) - 2 * (S.card : ℤ)) = _
  rw [← card_univ]
  ring

/-- The components of the delooping isomorphism between a summand and a copy of its arcs. -/
theorem delooping_apply_self (M : Mat_ (ShiftedEll k)) (i : M.ι)
    (S : Finset (M.X i).smoothing.Loop) :
    (delooping M).hom i ⟨i, S⟩ = Delooping.projection (M.X i) S ∧
      (delooping M).inv ⟨i, S⟩ i = Delooping.inclusion (M.X i) S := by
  constructor
  · exact (dif_pos rfl).trans (Category.id_comp _)
  · exact (dif_pos rfl).trans (Category.comp_id _)

/-- **The delooping functor conjugates the morphisms** by the delooping isomorphisms, here for a
morphism of degree zero. -/
theorem deloopingFunctor_map_eq {M N : Mat_ (ShiftedEll k)} (f : M ⟶ N) (p : (delooped M).ι)
    (q : (delooped N).ι) :
    ((deloopingFunctor k).map (X := ⟨M.ι, M.X⟩) (Y := ⟨N.ι, N.X⟩)
      (fun i j => InducedCategory.homMk (f i j).1) p q).hom.hom =
      (((delooping M).inv ≫ f ≫ (delooping N).hom) p q).1 := by
  obtain ⟨i, S⟩ := p
  obtain ⟨j, T⟩ := q
  refine congrArg Subtype.val (a₁ := Delooping.inclusion (M.X i) S ≫ f i j ≫
    Delooping.projection (N.X j) T) ?_
  change _ = ∑ i', (delooping M).inv ⟨i, S⟩ i' ≫ ∑ j', f i' j' ≫ (delooping N).hom j' ⟨j, T⟩
  refine Eq.trans ?_ (Fintype.sum_eq_single i fun i' hi =>
    (congrArg (· ≫ _) (dif_neg (Ne.symm hi))).trans Limits.zero_comp).symm
  refine congrArg₂ (· ≫ ·) (delooping_apply_self M i S).2.symm ?_
  refine Eq.trans ?_ (Fintype.sum_eq_single j fun j' hj =>
    (congrArg (_ ≫ ·) (dif_neg hj)).trans Limits.comp_zero).symm
  exact congrArg (f i j ≫ ·) (delooping_apply_self N j T).1.symm

/-- A morphism can be recovered from its delooped form. -/
theorem eq_sum_deloopingFunctor_map {M N : Mat_ (GradedEll k)} (f : M ⟶ N) (i : M.ι) (j : N.ι) :
    (f i j).hom = ∑ S, ∑ T, (Delooping.projection (M.X i) S).1 ≫
      ((deloopingFunctor k).map f ⟨i, S⟩ ⟨j, T⟩).hom.hom ≫ (Delooping.inclusion (N.X j) T).1 := by
  have h (X : ShiftedEll.Obj k) : ∑ S : Finset X.smoothing.Loop, (Delooping.projection X S).1 ≫
      (Delooping.inclusion X S).1 = 𝟙 (CobEll.of X.smoothing) :=
    ((ShiftedEll.forget k).map_sum _ _).symm.trans
      (congrArg (ShiftedEll.forget k).map (Delooping.sum_projection_comp_inclusion X))
  have e : (f i j).hom = 𝟙 (CobEll.of (ShiftedEll.Obj.smoothing (M.X i))) ≫ (f i j).hom ≫
      𝟙 (CobEll.of (ShiftedEll.Obj.smoothing (N.X j))) := by
    rw [Category.id_comp, Category.comp_id]
  rw [← h (M.X i), ← h (N.X j)] at e
  refine e.trans ?_
  rw [Preadditive.sum_comp]
  simp only [Preadditive.comp_sum]
  refine sum_congr rfl fun S _ => ?_
  refine sum_congr rfl fun T _ => ?_
  change _ = _ ≫ ((Delooping.inclusion (M.X i) S).1 ≫ (f i j).hom ≫
    (Delooping.projection (N.X j) T).1) ≫ _
  simp only [Category.assoc]

/-- The delooping functor is faithful. -/
theorem faithful_deloopingFunctor : (deloopingFunctor k).Faithful where
  map_injective {M N f g} h := Mat_.hom_ext _ _ fun i j => InducedCategory.hom_ext <| by
    rw [eq_sum_deloopingFunctor_map, eq_sum_deloopingFunctor_map, h]

/-- The shifted smoothing `O{m}` as a formal direct sum with one summand. -/
abbrev single (O : Smoothing k) (m : ℤ) : Mat_ (ShiftedEll k) :=
  ⟨Unit, fun _ => (O, m)⟩

/-- **The circle**: `○{m}` becomes `∅{m + 1} ⊕ ∅{m - 1}`. -/
theorem delooped_circle (m : ℤ) :
    (delooped (single (Smoothing.circles 1) m)).X ⟨(), ∅⟩ = (Smoothing.circles 0, m + 1) ∧
      (delooped (single (Smoothing.circles 1) m)).X ⟨(), univ⟩ = (Smoothing.circles 0, m - 1) :=
  ⟨rfl, rfl⟩

/-- The empty smoothing has no circles. -/
local instance : IsEmpty (Smoothing.circles 0).Loop := inferInstanceAs (IsEmpty (Fin 0))

/-- **The two matrices of the circle**: a disk with one dot goes to `∅{1}` and a disk without dots
to `∅{-1}`; a disk without dots comes from `∅{1}` and a disk with one dot from `∅{-1}`. -/
theorem delooping_circle (m : ℤ) :
    ((delooping (single (Smoothing.circles 1) m)).hom () ⟨(), ∅⟩).1 =
        CobEll.homMk (DottedCobordism.cap 1) ∧
      ((delooping (single (Smoothing.circles 1) m)).hom () ⟨(), univ⟩).1 =
        CobEll.homMk (DottedCobordism.cap 0) ∧
      ((delooping (single (Smoothing.circles 1) m)).inv ⟨(), ∅⟩ ()).1 =
        CobEll.homMk (DottedCobordism.cup 0) ∧
      ((delooping (single (Smoothing.circles 1) m)).inv ⟨(), univ⟩ ()).1 =
        CobEll.homMk (DottedCobordism.cup 1) := by
  have h : ∀ S, Delooping.loopCaps (Smoothing.circles 1) (Smoothing.circles 0) S =
      DottedCobordism.cap (1 - S.card) ∧ Delooping.loopCups (Smoothing.circles 1)
        (Smoothing.circles 0) S = DottedCobordism.cup S.card := by decide
  have key := fun S => delooping_apply_self (single (Smoothing.circles 1) m) () S
  exact ⟨(congrArg Subtype.val (key ∅).1).trans (congrArg CobEll.homMk (h ∅).1),
    (congrArg Subtype.val (key univ).1).trans (congrArg CobEll.homMk (h univ).1),
    (congrArg Subtype.val (key ∅).2).trans (congrArg CobEll.homMk (h ∅).2),
    (congrArg Subtype.val (key univ).2).trans (congrArg CobEll.homMk (h univ).2)⟩

/-- The sphere with `d` dots. -/
noncomputable def sphere (d : ℕ) :
    CobEll.of (Smoothing.circles 0) ⟶ CobEll.of (Smoothing.circles 0) :=
  CobEll.homMk ((DottedCobordism.id (Smoothing.circles 0)).addClosed 0 d)

/-- The value of a sphere with at most three dots. -/
theorem sphere_eq (d : ℕ) (hd : d ≤ 3) :
    sphere d = if d = 1 then 𝟙 _ else if d = 3 then sphere 3 else 0 := by
  interval_cases d
  · exact BracketTests.sphere _ (by decide)
  · exact (BracketTests.dottedSphere _).trans (CobEll.homMk_id _)
  · refine Eq.trans ?_ BracketTests.twoDottedSphere
    rw [CobEll.homMk_comp]
    exact congrArg CobEll.homMk (by decide)
  · rfl

/-- The entry of the value of the delooping functor at a dotted cobordism between circles, from the
copy for the set `S` of circles to the copy for the set `S'`. -/
noncomputable def entry {a b : ℕ} (C : DottedCobordism (Smoothing.circles a) (Smoothing.circles b))
    (S : Finset (Fin a)) (S' : Finset (Fin b)) :
    CobEll.of (Smoothing.circles 0) ⟶ CobEll.of (Smoothing.circles 0) :=
  ((deloopingFunctor 0).map (X := ⟨Unit, fun _ => (Smoothing.circles a, 0)⟩)
    (Y := ⟨Unit, fun _ => (Smoothing.circles b, 0)⟩)
    (fun _ _ => InducedCategory.homMk (CobEll.homMk C)) ⟨(), S⟩ ⟨(), S'⟩).hom.hom

/-- An entry is the dotted cobordism between the disks of the two sets of circles. -/
theorem entry_eq {a b : ℕ} (C : DottedCobordism (Smoothing.circles a) (Smoothing.circles b))
    (S : Finset (Fin a)) (S' : Finset (Fin b)) :
    entry C S S' = CobEll.homMk ((Delooping.loopCups (Smoothing.circles a) (Smoothing.circles 0)
      S).comp (C.comp (Delooping.loopCaps (Smoothing.circles b) (Smoothing.circles 0) S'))) := by
  rw [← CobEll.homMk_comp, ← CobEll.homMk_comp]
  rfl

/-- **The delooped merging saddle is the multiplication** of `𝔽₂[X]/(X² - t)`, where a set of
circles stands for the tensor with `X` on these circles and `1` on the others. -/
theorem delooping_merge (S : Finset (Fin 2)) (S' : Finset (Fin 1)) :
    entry (DottedCobordism.ofCobordism (Cobordism.elementary 1 2)) S S' =
      if S.card = S'.card then 𝟙 (CobEll.of (Smoothing.circles 0))
      else if S.card = S'.card + 2 then sphere 3 else 0 := by
  have h : ∀ (S : Finset (Fin 2)) (S' : Finset (Fin 1)),
      (Delooping.loopCups (Smoothing.circles 2) (Smoothing.circles 0) S).comp
        ((DottedCobordism.ofCobordism (Cobordism.elementary 1 2)).comp
          (Delooping.loopCaps (Smoothing.circles 1) (Smoothing.circles 0) S')) =
      (DottedCobordism.id (Smoothing.circles 0)).addClosed 0 (S.card + (1 - S'.card)) := by
    decide
  have hS := card_finset_fin_le S
  have hS' := card_finset_fin_le S'
  refine (entry_eq _ S S').trans ((congrArg CobEll.homMk (h S S')).trans
    ((sphere_eq _ (by omega)).trans ?_))
  simp only [show S.card + (1 - S'.card) = 1 ↔ S.card = S'.card by omega,
    show S.card + (1 - S'.card) = 3 ↔ S.card = S'.card + 2 by omega]

/-- **The delooped splitting saddle is the comultiplication** of `𝔽₂[X]/(X² - t)`. -/
theorem delooping_split (S : Finset (Fin 1)) (S' : Finset (Fin 2)) :
    entry (DottedCobordism.ofCobordism (Cobordism.elementary 2 1)) S S' =
      if S'.card = S.card + 1 then 𝟙 (CobEll.of (Smoothing.circles 0))
      else if S'.card + 1 = S.card then sphere 3 else 0 := by
  have h : ∀ (S : Finset (Fin 1)) (S' : Finset (Fin 2)),
      (Delooping.loopCups (Smoothing.circles 1) (Smoothing.circles 0) S).comp
        ((DottedCobordism.ofCobordism (Cobordism.elementary 2 1)).comp
          (Delooping.loopCaps (Smoothing.circles 2) (Smoothing.circles 0) S')) =
      (DottedCobordism.id (Smoothing.circles 0)).addClosed 0 (S.card + (2 - S'.card)) := by
    decide
  have hS := card_finset_fin_le S
  have hS' := card_finset_fin_le S'
  refine (entry_eq _ S S').trans ((congrArg CobEll.homMk (h S S')).trans
    ((sphere_eq _ (by omega)).trans ?_))
  simp only [show S.card + (2 - S'.card) = 1 ↔ S'.card = S.card + 1 by omega,
    show S.card + (2 - S'.card) = 3 ↔ S'.card + 1 = S.card by omega]

/-- The two cylinders over two circles, with one dot on the first. -/
def dotOnFirst : DottedCobordism (Smoothing.circles 2) (Smoothing.circles 2) :=
  { DottedCobordism.id (Smoothing.circles 2) with
    dots := Sum.elim (fun _ => 0) (Sum.elim ![1, 0] ![1, 0])
    dots_congr := by decide }

/-- **A dot acts on the factor of its circle** as the multiplication by `X`. -/
theorem delooping_dot (S S' : Finset (Fin 2)) :
    entry dotOnFirst S S' =
      if 0 ∉ S ∧ S' = insert 0 S then 𝟙 (CobEll.of (Smoothing.circles 0))
      else if 0 ∈ S ∧ S' = S.erase 0 then sphere 3 else 0 := by
  have h : ∀ S S' : Finset (Fin 2),
      (Delooping.loopCups (Smoothing.circles 2) (Smoothing.circles 0) S).comp
        (dotOnFirst.comp (Delooping.loopCaps (Smoothing.circles 2) (Smoothing.circles 0) S')) =
      ((DottedCobordism.id (Smoothing.circles 0)).addClosed 0
        ((if 0 ∈ S then 2 else 1) + if 0 ∈ S' then 0 else 1)).comp
      ((DottedCobordism.id (Smoothing.circles 0)).addClosed 0
        ((if 1 ∈ S then 1 else 0) + if 1 ∈ S' then 0 else 1)) := by
    decide
  refine (entry_eq _ S S').trans ((congrArg CobEll.homMk (h S S')).trans
    ((CobEll.homMk_comp _ _).symm.trans ((congrArg₂ (· ≫ ·) (sphere_eq _ (by split_ifs <;> omega))
      (sphere_eq _ (by split_ifs <;> omega))).trans ?_)))
  have hc : ∀ S S' : Finset (Fin 2),
      (0 ∉ S ∧ S' = insert 0 S ↔ ((if 0 ∈ S then 2 else 1) + if 0 ∈ S' then 0 else 1) = 1 ∧
        ((if 1 ∈ S then 1 else 0) + if 1 ∈ S' then 0 else 1) = 1) ∧
      (0 ∈ S ∧ S' = S.erase 0 ↔ ((if 0 ∈ S then 2 else 1) + if 0 ∈ S' then 0 else 1) = 3 ∧
        ((if 1 ∈ S then 1 else 0) + if 1 ∈ S' then 0 else 1) = 1) ∧
      ((if 1 ∈ S then 1 else 0) + if 1 ∈ S' then 0 else 1) ≠ 3 := by decide
  simp only [(hc S S').1, (hc S S').2.1, if_neg (hc S S').2.2]
  generalize ((if 0 ∈ S then 2 else 1) + if 0 ∈ S' then 0 else 1) = a
  generalize ((if 1 ∈ S then 1 else 0) + if 1 ∈ S' then 0 else 1) = b
  by_cases hb : b = 1
  · by_cases ha : a = 1
    · simp [ha, hb]
    · by_cases ha' : a = 3 <;> simp [ha, ha', hb]
  · simp [hb]

/-- **The delooped bracket** has the Khovanov generators for its summands: for a state with `r + n₋`
one-smoothings and a set of its circles the shift is the quantum degree of the generator, the number
of the other circles minus the number of the circles in the set, plus `r + n₊ - n₋`. -/
theorem shift_delooped_formalBracket {s : List Bool} (T : OrientedTangleDiagram s) (r : ℤ)
    (e : ((formalBracket T).X r).ι) (S : Finset (T.smoothing e.1).Loop) :
    ((delooped ((formalBracket T).X r)).X ⟨e, S⟩).shift =
      (Sᶜ.card - S.card : ℤ) + r + T.numPositive - T.numNegative := by
  have h := card_compl_add_card S
  change r + T.numPositive - T.numNegative + ((Fintype.card (T.smoothing e.1).Loop : ℤ) -
    2 * (S.card : ℤ)) = _
  rw [← h]
  push_cast
  ring

end Published3.DeloopingSanity
