import Canon.RingTheory.WeylAlgebra.Quantum.Presentation
import Canon.QHolonomic.QWeylAlgebra
import Mathlib.Algebra.Module.LinearMap.End

/-!
# Tests for the presentation of the `q`-Weyl algebra

The presentation has the universal property of `(Rel_q)`, it gives the algebra of
`QHolonomic.QWeylAlgebra` with the same generators, at `q = 1` all generators commute, it acts on
the functions on `ℤ^ι` by multiplication operators and shifts, and for `q ≠ 1` it does not commute.
-/

noncomputable section

namespace QWeylPresentationSanity

variable {R : Type} [CommRing R] {q : Rˣ} {ι : Type}

/-- The generator of the `q`-Weyl algebra named by `g`: `Q i` for `.inl i`, `E i` for `.inr i`. -/
abbrev gen (g : ι ⊕ ι) : QWeylAlgebra R q ι := RingQuot.mkAlgHom R _ (FreeAlgebra.ι R g)

/-- Elements of an algebra subject to `(Rel_q)` are the images of the generators under exactly one
algebra map. -/
theorem existsUnique_algHom {B : Type} [Ring B] [Algebra R B] (a b : ι → B)
    (haa : ∀ i j, a i * a j = a j * a i) (hbb : ∀ i j, b i * b j = b j * b i)
    (hab : ∀ i j, i ≠ j → a i * b j = b j * a i)
    (hba : ∀ i, b i * a i = algebraMap R B q * (a i * b i)) :
    ∃! φ : QWeylAlgebra R q ι →ₐ[R] B,
      (∀ i, φ (gen (.inl i)) = a i) ∧ ∀ i, φ (gen (.inr i)) = b i := by
  have key : ∀ ⦃x y⦄, QWeylAlgebra.Rel R q ι x y →
      FreeAlgebra.lift R (Sum.elim a b) x = FreeAlgebra.lift R (Sum.elim a b) y := by
    intro x y h
    induction h with
    | QQ i j => simpa using haa i j
    | EE i j => simpa using hbb i j
    | QE i j h => simpa using hab i j h
    | EQ i => simpa using hba i
  have h1 : ∀ g, RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R (Sum.elim a b), key⟩ (gen g) =
      Sum.elim a b g :=
    fun g => (RingQuot.liftAlgHom_mkAlgHom_apply ..).trans (FreeAlgebra.lift_ι_apply ..)
  refine ⟨_, ⟨fun i => h1 _, fun i => h1 _⟩, fun ψ hψ =>
    RingQuot.ringQuot_ext' _ _ _ (FreeAlgebra.hom_ext (funext fun g => ?_))⟩
  rcases g with i | i
  · exact (hψ.1 i).trans (h1 (.inl i)).symm
  · exact (hψ.2 i).trans (h1 (.inr i)).symm

/-- The algebra is the `q`-Weyl algebra of `QHolonomic.QWeylAlgebra`, generator by generator. -/
theorem nonempty_algEquiv_qHolonomic :
    ∃ φ : QWeylAlgebra R q ι ≃ₐ[R] QHolonomic.QWeylAlgebra R (q : R) ι,
      (∀ i, φ (gen (.inl i)) = QHolonomic.QWeylAlgebra.Q (q : R) i) ∧
        ∀ i, φ (gen (.inr i)) = QHolonomic.QWeylAlgebra.E (q : R) i := by
  have hA : ∀ ⦃x y : FreeAlgebra R (ι ⊕ ι)⦄, QHolonomic.QWeylAlgebra.Rel (q : R) ι x y →
      RingQuot.mkAlgHom R (QHolonomic.QWeylAlgebra.Rel (q : R) ι) x =
        RingQuot.mkAlgHom R (QHolonomic.QWeylAlgebra.Rel (q : R) ι) y :=
    fun _ _ h => RingQuot.mkAlgHom_rel R h
  obtain ⟨f, ⟨hQ, hE⟩, -⟩ := existsUnique_algHom (R := R) (q := q) (ι := ι)
    (B := QHolonomic.QWeylAlgebra R (q : R) ι)
    (QHolonomic.QWeylAlgebra.Q (q : R)) (QHolonomic.QWeylAlgebra.E (q : R))
    (fun i j => ((map_mul _ _ _).symm.trans
      (hA (.inr (.inr (.inl ⟨i, j, rfl, rfl⟩))))).trans (map_mul _ _ _))
    (fun i j => ((map_mul _ _ _).symm.trans
      (hA (.inr (.inr (.inr ⟨i, j, rfl, rfl⟩))))).trans (map_mul _ _ _))
    (fun i j h => ((map_mul _ _ _).symm.trans
      (hA (.inr (.inl ⟨i, j, h, rfl, rfl⟩)))).trans (map_mul _ _ _))
    (fun i => by
      refine ((map_mul _ _ _).symm.trans (hA (.inl ⟨i, rfl, rfl⟩))).trans ?_
      rw [map_smul, map_mul, Algebra.smul_def]
      rfl)
  let g : QHolonomic.QWeylAlgebra R (q : R) ι →ₐ[R] QWeylAlgebra R q ι :=
    QHolonomic.QWeylAlgebra.lift gen (by
      rintro x y (⟨i, rfl, rfl⟩ | ⟨i, j, h, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩) <;>
        simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, gen] <;>
        simp only [← map_mul, ← map_smul]
      · exact (RingQuot.mkAlgHom_rel R (QWeylAlgebra.Rel.EQ i)).trans
          (congrArg _ (Algebra.smul_def _ _).symm)
      · exact RingQuot.mkAlgHom_rel R (QWeylAlgebra.Rel.QE i j h)
      · exact RingQuot.mkAlgHom_rel R (QWeylAlgebra.Rel.QQ i j)
      · exact RingQuot.mkAlgHom_rel R (QWeylAlgebra.Rel.EE i j))
  refine ⟨AlgEquiv.ofAlgHom f g ?_ ?_, hQ, hE⟩
  · refine QHolonomic.QWeylAlgebra.algHom_ext (fun i => ?_) fun i => ?_
    · simp [g, QHolonomic.QWeylAlgebra.lift_Q, hQ]
    · simp [g, QHolonomic.QWeylAlgebra.lift_E, hE]
  · refine RingQuot.ringQuot_ext' _ _ _ (FreeAlgebra.hom_ext (funext fun x => ?_))
    rcases x with i | i
    · change g (f (gen (.inl i))) = gen (.inl i)
      rw [hQ]
      exact QHolonomic.QWeylAlgebra.lift_Q ..
    · change g (f (gen (.inr i))) = gen (.inr i)
      rw [hE]
      exact QHolonomic.QWeylAlgebra.lift_E ..

/-- At `q = 1` any two generators commute. -/
theorem gen_comm_one (g h : ι ⊕ ι) :
    (gen g * gen h : QWeylAlgebra R 1 ι) = gen h * gen g := by
  classical
  simp only [gen, ← map_mul]
  rcases g with i | i <;> rcases h with j | j
  · exact RingQuot.mkAlgHom_rel R (QWeylAlgebra.Rel.QQ i j)
  · rcases eq_or_ne i j with rfl | hij
    · simpa using (RingQuot.mkAlgHom_rel R (QWeylAlgebra.Rel.EQ (R := R) (q := 1) i)).symm
    · exact RingQuot.mkAlgHom_rel R (QWeylAlgebra.Rel.QE i j hij)
  · rcases eq_or_ne j i with rfl | hij
    · simpa using RingQuot.mkAlgHom_rel R (QWeylAlgebra.Rel.EQ (R := R) (q := 1) j)
    · exact (RingQuot.mkAlgHom_rel R (QWeylAlgebra.Rel.QE j i hij)).symm
  · exact RingQuot.mkAlgHom_rel R (QWeylAlgebra.Rel.EE i j)

section Operators

variable [DecidableEq ι]

/-- The operators of the source on the functions on `ℤ^ι`: `Q i` multiplies by `q^{n i}` and `E i`
shifts the `i`-th argument by one. -/
def op : ι ⊕ ι → Module.End R ((ι → ℤ) → R)
  | .inl i =>
    { toFun := fun f n => ((q ^ n i : Rˣ) : R) * f n
      map_add' := fun _ _ => funext fun _ => mul_add _ _ _
      map_smul' := fun _ _ => funext fun _ => mul_left_comm _ _ _ }
  | .inr i =>
    { toFun := fun f n => f (n + Pi.single i 1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- **The operator representation.** The presented algebra acts on the functions on `ℤ^ι`, `Q i`
as multiplication by `q^{n i}` and `E i` as the shift of the `i`-th argument. -/
theorem exists_shiftAction :
    ∃ φ : QWeylAlgebra R q ι →ₐ[R] Module.End R ((ι → ℤ) → R),
      (∀ i f n, φ (gen (.inl i)) f n = ((q ^ n i : Rˣ) : R) * f n) ∧
        ∀ i f n, φ (gen (.inr i)) f n = f (n + Pi.single i 1) := by
  obtain ⟨φ, ⟨hQ, hE⟩, -⟩ := existsUnique_algHom (q := q) (fun i : ι => op (q := q) (.inl i))
    (fun i => op (R := R) (q := q) (.inr i))
    (fun i j => by ext f n; exact mul_left_comm _ _ _)
    (fun i j => by ext f n; exact congrArg f (add_right_comm n _ _))
    (fun i j hij => by
      ext f n
      simp [op, Pi.single_eq_of_ne hij])
    (fun i => by
      ext f n
      simp [op, Module.algebraMap_end_apply, zpow_add_one, mul_comm, mul_assoc])
  exact ⟨φ, fun i f n => by rw [hQ i]; rfl, fun i f n => by rw [hE i]; rfl⟩

/-- **A value that does not commute.** For `q ≠ 1`, for instance an indeterminate, `E i` and
`Q i` do not commute: on the constant function `1`, at `n = 0`, the two products give `q` and
`1`. So the pair `(E i Q i, Q i E i)` is not a consequence of `Rel`. -/
theorem gen_mul_gen_ne (hq : q ≠ 1) (i : ι) :
    (gen (.inr i) * gen (.inl i) : QWeylAlgebra R q ι) ≠ gen (.inl i) * gen (.inr i) := by
  obtain ⟨φ, hQ, hE⟩ := exists_shiftAction (R := R) (q := q) (ι := ι)
  intro h
  refine hq (Units.ext ?_)
  simpa [hQ, hE] using congrFun (LinearMap.congr_fun (congrArg φ h) fun _ => (1 : R)) 0

/-- The shift and multiplication operators satisfy every pair of `Rel`, so no defining pair
identifies `E i Q i` with `Q i E i` when `q ≠ 1`. -/
theorem not_rel_comm (hq : q ≠ 1) (i : ι) :
    ¬ QWeylAlgebra.Rel R q ι (FreeAlgebra.ι R (.inr i) * FreeAlgebra.ι R (.inl i))
      (FreeAlgebra.ι R (.inl i) * FreeAlgebra.ι R (.inr i)) := fun h =>
  gen_mul_gen_ne hq i (by simpa only [gen, map_mul] using RingQuot.mkAlgHom_rel R h)

/-- Every defining pair becomes an equality of the operators of the source. -/
theorem lift_op_eq_of_rel {x y : FreeAlgebra R (ι ⊕ ι)} (h : QWeylAlgebra.Rel R q ι x y) :
    FreeAlgebra.lift R (op (q := q)) x = FreeAlgebra.lift R (op (q := q)) y := by
  obtain ⟨φ, hQ, hE⟩ := exists_shiftAction (R := R) (q := q) (ι := ι)
  have key : φ.comp (RingQuot.mkAlgHom R _) = FreeAlgebra.lift R (op (q := q)) := by
    refine FreeAlgebra.hom_ext (funext fun g => ?_)
    ext f n
    rcases g with j | j
    · simpa [op] using hQ j f n
    · simpa [op] using hE j f n
  rw [← key]
  exact congrArg φ (RingQuot.mkAlgHom_rel R h)

end Operators

end QWeylPresentationSanity

end
