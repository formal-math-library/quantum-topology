import Canon.Skein.CharacterVariety.Representation
import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Group.ConjFinite
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Tests for `Hom(π, G)/G` and the functions `χ_t`

Tests of `Skein.homConjSetoid`, `Skein.HomConjQuotient` and `Skein.negTraceCharacter`: the relation
is conjugacy, the quotient of `Hom(ℤ, G)` is the set of conjugacy classes of `G`, and the values
of `χ_t` on diagonal representations in `SL₂(ℂ)` and in `SU(2)`.
-/

noncomputable section

open Matrix
open scoped MatrixGroups

namespace Skein

namespace RepresentationSanity

section Conjugation

variable {π : Type} [Group π] {G : Type} [Group G]

/-- Two homomorphisms are related exactly when one is the other followed by an inner automorphism
of `G`. -/
theorem homConjSetoid_rel_iff_conj (ρ ρ' : π →* G) :
    (homConjSetoid π G).r ρ ρ' ↔ ∃ g : G, ρ' = (MulAut.conj g).toMonoidHom.comp ρ := by
  constructor
  · rintro ⟨g, h⟩
    exact ⟨g, MonoidHom.ext fun t => by simp [h t]⟩
  · rintro ⟨g, rfl⟩
    exact ⟨g, fun t => by simp⟩

/-- In `Hom(π, G)/G` the class of a homomorphism is the class of each of its conjugates. -/
theorem mk_conj_eq (ρ : π →* G) (g : G) :
    (Quotient.mk (homConjSetoid π G) ((MulAut.conj g).toMonoidHom.comp ρ) :
      HomConjQuotient π G) = Quotient.mk _ ρ :=
  Quotient.sound ((homConjSetoid π G).symm ((homConjSetoid_rel_iff_conj ρ _).2 ⟨g, rfl⟩))

/-- Into a commutative group, conjugate homomorphisms are equal: `Hom(π, G)/G = Hom(π, G)`. -/
theorem mk_injective_of_comm {A : Type} [CommGroup A] :
    Function.Injective (Quotient.mk (homConjSetoid π A)) := by
  intro ρ ρ' h
  obtain ⟨g, hg⟩ := Quotient.exact h
  exact MonoidHom.ext fun t => by rw [hg t, mul_comm, inv_mul_cancel_left]

/-- For the infinite cyclic group, `Hom(ℤ, G)/G` is the set of conjugacy classes of `G`: the class
of `ρ` corresponds to the conjugacy class of the image of the generator. -/
theorem exists_equiv_conjClasses (G : Type) [Group G] :
    ∃ e : HomConjQuotient (Multiplicative ℤ) G ≃ ConjClasses G,
      ∀ ρ : Multiplicative ℤ →* G,
        e (Quotient.mk _ ρ) = ConjClasses.mk (ρ (Multiplicative.ofAdd 1)) := by
  refine ⟨Equiv.ofBijective (Quotient.lift (fun ρ : Multiplicative ℤ →* G =>
    ConjClasses.mk (ρ (Multiplicative.ofAdd 1))) ?_) ⟨?_, ?_⟩, fun ρ => rfl⟩
  · rintro ρ ρ' ⟨g, h⟩
    exact ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_iff.2 ⟨g, (h _).symm⟩)
  · intro x y
    refine Quotient.inductionOn₂ x y fun ρ ρ' h => ?_
    obtain ⟨c, hc⟩ := isConj_iff.1 (ConjClasses.mk_eq_mk_iff_isConj.1 h)
    have e : ρ' = (MulAut.conj c).toMonoidHom.comp ρ :=
      MonoidHom.ext_mint (by simp [hc])
    exact Quotient.sound ⟨c, fun t => by rw [e]; simp⟩
  · intro x
    obtain ⟨a, rfl⟩ := ConjClasses.mk_surjective x
    exact ⟨Quotient.mk _ (zpowersHom G a), by simp [zpowersHom]⟩

/-- `Hom(ℤ, S₃)/S₃` has three points, one for each conjugacy class of the symmetric group on three
letters (the identity, the transpositions and the `3`-cycles), while `Hom(ℤ, S₃)` has six. -/
theorem card_homConjQuotient_perm_three :
    Nat.card (HomConjQuotient (Multiplicative ℤ) (Equiv.Perm (Fin 3))) = 3 := by
  obtain ⟨e, -⟩ := exists_equiv_conjClasses (Equiv.Perm (Fin 3))
  have h : Nat.card (ConjClasses (Equiv.Perm (Fin 3))) = 3 := by
    rw [Nat.card_eq_fintype_card]
    decide
  rw [Nat.card_congr e, h]

end Conjugation

section Characters

variable {π : Type} [Group π] (G : Subgroup SL(2, ℂ))

/-- `χ_e` is the constant `-tr(1) = -2`. -/
theorem negTraceCharacter_one (x : HomConjQuotient π G) : negTraceCharacter π G 1 x = -2 := by
  refine Quotient.inductionOn x fun ρ => ?_
  simp [negTraceCharacter]

/-- At the class of the trivial homomorphism every `χ_t` takes the value `-2`. -/
theorem negTraceCharacter_trivial (t : π) :
    negTraceCharacter π G t (Quotient.mk _ 1) = -2 := by
  simp [negTraceCharacter]

/-- `χ_{t⁻¹} = χ_t`: in `SL₂` a matrix and its inverse have the same trace. -/
theorem negTraceCharacter_inv (t : π) : negTraceCharacter π G t⁻¹ = negTraceCharacter π G t := by
  funext x
  refine Quotient.inductionOn x fun ρ => ?_
  simp [negTraceCharacter, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two,
    Matrix.trace_fin_two, add_comm]

/-- `χ_{s t s⁻¹} = χ_t`: the function `χ_t` depends only on the conjugacy class of `t`. -/
theorem negTraceCharacter_conj (s t : π) :
    negTraceCharacter π G (s * t * s⁻¹) = negTraceCharacter π G t := by
  funext x
  refine Quotient.inductionOn x fun ρ => ?_
  show -(((ρ (s * t * s⁻¹) : G) : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ).trace =
    -(((ρ t : G) : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ).trace
  rw [map_mul, map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv,
    Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm,
    ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel_left]

/-- The value of `χ_n` at the class of the homomorphism `ℤ → G` sending `1` to `g` is
`-tr(gⁿ)`. -/
theorem negTraceCharacter_zpowersHom (g : G) (n : ℤ) :
    negTraceCharacter (Multiplicative ℤ) G (Multiplicative.ofAdd n)
        (Quotient.mk _ (zpowersHom G g)) =
      -Matrix.trace (((g ^ n : G) : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) :=
  rfl

/-- The identity `tr(a) tr(b) = tr(ab) + tr(a⁻¹b)` of `SL₂(ℂ)` in terms of the functions `χ_t`:
`χ_a χ_b = -χ_{ab} - χ_{a⁻¹b}`. -/
theorem negTraceCharacter_mul (a b : π) :
    negTraceCharacter π G a * negTraceCharacter π G b =
      -negTraceCharacter π G (a * b) - negTraceCharacter π G (a⁻¹ * b) :=
  funext fun x => Quotient.inductionOn x fun ρ => by
    simp only [negTraceCharacter, Pi.mul_apply, Matrix.trace_fin_two, Fin.isValue,
      neg_add_rev, Quotient.lift_mk, Pi.sub_apply, Pi.neg_apply, map_mul, Subgroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, neg_neg,
      map_inv, InvMemClass.coe_inv, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two, Matrix.cons_mul, Nat.succ_eq_add_one, Nat.reduceAdd,
      Matrix.empty_mul, Equiv.symm_apply_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.vecMul, dotProduct, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, neg_mul]
    ring

/-- For `G = SL₂(ℂ)` the function `χ_t` is, on representatives, minus the function
`Skein.repTrace t` on `Hom(π, SL₂(ℂ))`. -/
theorem negTraceCharacter_top_mk (t : π) (ρ : π →* (⊤ : Subgroup SL(2, ℂ))) :
    negTraceCharacter π ⊤ t (Quotient.mk _ ρ) =
      -repTrace t ((Subgroup.subtype ⊤).comp ρ) :=
  rfl

/-- The case `G = SL₂(ℂ)` of the source: composing with the inclusion of the full subgroup
identifies `Hom(π, ⊤)/⊤` with `Hom(π, SL₂(ℂ))/SL₂(ℂ)`. -/
theorem exists_equiv_homConjQuotient_top :
    ∃ e : HomConjQuotient π (⊤ : Subgroup SL(2, ℂ)) ≃ HomConjQuotient π SL(2, ℂ),
      ∀ ρ : π →* (⊤ : Subgroup SL(2, ℂ)),
        e (Quotient.mk _ ρ) = Quotient.mk _ ((Subgroup.subtype ⊤).comp ρ) := by
  refine ⟨Equiv.ofBijective (Quotient.map (fun ρ => (Subgroup.subtype ⊤).comp ρ) ?_) ⟨?_, ?_⟩,
    fun ρ => rfl⟩
  · rintro ρ ρ' ⟨g, h⟩
    exact ⟨g, fun t => by simp [h t]⟩
  · intro x y
    refine Quotient.inductionOn₂ x y fun ρ ρ' h => ?_
    obtain ⟨g, hg⟩ := Quotient.exact h
    exact Quotient.sound ⟨⟨g, Subgroup.mem_top g⟩, fun t => Subtype.ext (hg t)⟩
  · intro x
    refine Quotient.inductionOn x fun ρ => ?_
    exact ⟨Quotient.mk _ (MonoidHom.codRestrict ρ ⊤ fun _ => Subgroup.mem_top _), rfl⟩

/-- The diagonal matrices `diag(z, z⁻¹)`, as a homomorphism from `ℂˣ` to `SL₂(ℂ)`. -/
def diagSL : ℂˣ →* SL(2, ℂ) where
  toFun z := ⟨!![(z : ℂ), 0; 0, ((z⁻¹ : ℂˣ) : ℂ)], by simp [Matrix.det_fin_two]⟩
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' a b := by
    refine Subtype.ext ?_
    show !![((a * b : ℂˣ) : ℂ), 0; 0, (((a * b)⁻¹ : ℂˣ) : ℂ)] =
      !![(a : ℂ), 0; 0, ((a⁻¹ : ℂˣ) : ℂ)] * !![(b : ℂ), 0; 0, ((b⁻¹ : ℂˣ) : ℂ)]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, mul_comm]

theorem coe_diagSL (z : ℂˣ) :
    (diagSL z : Matrix (Fin 2) (Fin 2) ℂ) = !![(z : ℂ), 0; 0, ((z⁻¹ : ℂˣ) : ℂ)] := rfl

/-- The representation `n ↦ diag(zⁿ, z⁻ⁿ)` of the infinite cyclic group in `SL₂(ℂ)`. -/
def diagRep (z : ℂˣ) : Multiplicative ℤ →* (⊤ : Subgroup SL(2, ℂ)) :=
  (MonoidHom.codRestrict diagSL ⊤ fun _ => Subgroup.mem_top _).comp (zpowersHom ℂˣ z)

theorem coe_diagRep (z : ℂˣ) (t : Multiplicative ℤ) :
    ((diagRep z t : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) =
      !![(z : ℂ) ^ t.toAdd, 0; 0, (z : ℂ) ^ (-t.toAdd)] := by
  show (diagSL (z ^ t.toAdd) : Matrix (Fin 2) (Fin 2) ℂ) = _
  rw [coe_diagSL]
  simp

/-- The values of the functions `χ_n` at the classes of the diagonal representations of `ℤ`:
`χ_n([ρ_z]) = -(zⁿ + z⁻ⁿ)`. -/
theorem negTraceCharacter_diagRep (z : ℂˣ) (n : ℤ) :
    negTraceCharacter (Multiplicative ℤ) ⊤ (Multiplicative.ofAdd n) (Quotient.mk _ (diagRep z)) =
      -((z : ℂ) ^ n + (z : ℂ) ^ (-n)) := by
  show -Matrix.trace ((diagRep z (Multiplicative.ofAdd n) : SL(2, ℂ)) :
    Matrix (Fin 2) (Fin 2) ℂ) = _
  rw [coe_diagRep, Matrix.trace_fin_two_of, toAdd_ofAdd]

/-- The functions `χ_t` are not constant and do depend on `t`: at the class of the representation
`n ↦ diag(2ⁿ, 2⁻ⁿ)` of `ℤ`, `χ_1 = -5/2` and `χ_2 = -17/4`. -/
theorem negTraceCharacter_diagRep_two :
    negTraceCharacter (Multiplicative ℤ) ⊤ (Multiplicative.ofAdd 1)
        (Quotient.mk _ (diagRep (Units.mk0 2 two_ne_zero))) = -(5 / 2) ∧
      negTraceCharacter (Multiplicative ℤ) ⊤ (Multiplicative.ofAdd 2)
        (Quotient.mk _ (diagRep (Units.mk0 2 two_ne_zero))) = -(17 / 4) := by
  rw [negTraceCharacter_diagRep, negTraceCharacter_diagRep]
  constructor <;> norm_num [zpow_neg]

/-- A homomorphism to `SL₂(ℂ)` and its conjugate by any element have the same value of every
`χ_t`, and two classes with different values of some `χ_t` are different: the diagonal
representations with `z = 2` and `z = 3` are not conjugate. -/
theorem diagRep_two_ne_diagRep_three :
    (Quotient.mk _ (diagRep (Units.mk0 2 two_ne_zero)) :
      HomConjQuotient (Multiplicative ℤ) (⊤ : Subgroup SL(2, ℂ))) ≠
        Quotient.mk _ (diagRep (Units.mk0 3 three_ne_zero)) := by
  intro h
  have h1 := congrArg (negTraceCharacter (Multiplicative ℤ) ⊤ (Multiplicative.ofAdd 1)) h
  rw [negTraceCharacter_diagRep, negTraceCharacter_diagRep] at h1
  norm_num [zpow_neg] at h1

/-- Conjugate but different homomorphisms: the representations `n ↦ diag(2ⁿ, 2⁻ⁿ)` and
`n ↦ diag(2⁻ⁿ, 2ⁿ)` of `ℤ` differ, and they have the same class in `Hom(ℤ, SL₂(ℂ))/SL₂(ℂ)`: the
rotation matrix `[[0, -1], [1, 0]]` conjugates one to the other. -/
theorem diagRep_inv_class :
    diagRep (Units.mk0 2 two_ne_zero) ≠ diagRep (Units.mk0 2 two_ne_zero)⁻¹ ∧
      (Quotient.mk _ (diagRep (Units.mk0 2 two_ne_zero)) :
        HomConjQuotient (Multiplicative ℤ) (⊤ : Subgroup SL(2, ℂ))) =
          Quotient.mk _ (diagRep (Units.mk0 2 two_ne_zero)⁻¹) := by
  constructor
  · intro h
    have h1 := congrArg (fun ρ : Multiplicative ℤ →* (⊤ : Subgroup SL(2, ℂ)) =>
      ((ρ (Multiplicative.ofAdd 1) : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 0 0) h
    simp only [coe_diagRep, toAdd_ofAdd] at h1
    norm_num at h1
  · refine Quotient.sound ⟨⟨⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩,
      Subgroup.mem_top _⟩, fun t => Subtype.ext (Subtype.ext ?_)⟩
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv, coe_diagRep,
      coe_diagRep]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.adjugate_fin_two, zpow_neg]

end Characters

section SpecialUnitary

variable {π : Type} [Group π]

/-- The group `SU(2)` as a subgroup of `SL₂(ℂ)`: the matrices of determinant one that are
unitary. -/
def su2 : Subgroup SL(2, ℂ) where
  carrier := {A | (A : Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.unitaryGroup (Fin 2) ℂ}
  mul_mem' {a b} ha hb := by
    show ((a * b : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.unitaryGroup (Fin 2) ℂ
    rw [Matrix.SpecialLinearGroup.coe_mul]
    exact mul_mem ha hb
  one_mem' := by
    show ((1 : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.unitaryGroup (Fin 2) ℂ
    rw [Matrix.SpecialLinearGroup.coe_one]
    exact one_mem _
  inv_mem' {a} ha := by
    show ((a⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.unitaryGroup (Fin 2) ℂ
    have h1 : (a : Matrix (Fin 2) (Fin 2) ℂ) * star (a : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff.1 ha
    have h2 : ((a⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) * (a : Matrix (Fin 2) (Fin 2) ℂ) =
        1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    have h : ((a⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) =
        star (a : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [← mul_one ((a⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ), ← h1, ← mul_assoc, h2, one_mul]
    rw [h]
    exact Unitary.star_mem ha

/-- The subgroup `su2` consists of the matrices of Mathlib's special unitary group. -/
theorem coe_mem_specialUnitaryGroup_iff (A : SL(2, ℂ)) :
    (A : Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ↔ A ∈ su2 :=
  ⟨fun h => (Matrix.mem_specialUnitaryGroup_iff.1 h).1,
    fun h => Matrix.mem_specialUnitaryGroup_iff.2 ⟨h, A.2⟩⟩

/-- Every matrix of Mathlib's special unitary group is an element of `su2`. -/
theorem exists_mem_su2_of_mem_specialUnitaryGroup (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : A ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    ∃ B : SL(2, ℂ), B ∈ su2 ∧ (B : Matrix (Fin 2) (Fin 2) ℂ) = A :=
  ⟨⟨A, (Matrix.mem_specialUnitaryGroup_iff.1 hA).2⟩, (Matrix.mem_specialUnitaryGroup_iff.1 hA).1,
    rfl⟩

/-- The diagonal matrix with entries `i` and `-i`, an element of `SU(2)`. -/
def diagI : su2 :=
  ⟨⟨!![Complex.I, 0; 0, -Complex.I], by simp [Matrix.det_fin_two]⟩,
    Matrix.mem_unitaryGroup_iff.2 (by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.star_apply])⟩

theorem coe_diagI : ((diagI : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) =
    !![Complex.I, 0; 0, -Complex.I] := rfl

/-- The case `G = SU(2)` of the source: at the class of the unitary representation
`n ↦ diag(i, -i)ⁿ` of `ℤ`, the function `χ_1` vanishes and `χ_2` takes the value `-tr(-1) = 2`. -/
theorem negTraceCharacter_su2_diagI :
    negTraceCharacter (Multiplicative ℤ) su2 (Multiplicative.ofAdd 1)
        (Quotient.mk _ (zpowersHom su2 diagI)) = 0 ∧
      negTraceCharacter (Multiplicative ℤ) su2 (Multiplicative.ofAdd 2)
        (Quotient.mk _ (zpowersHom su2 diagI)) = 2 := by
  have h1 : zpowersHom su2 diagI (Multiplicative.ofAdd 1) = diagI := by simp [zpowersHom]
  have h2 : zpowersHom su2 diagI (Multiplicative.ofAdd 2) = diagI * diagI := by
    simp [zpowersHom, zpow_ofNat, pow_two]
  constructor
  · show -Matrix.trace ((zpowersHom su2 diagI (Multiplicative.ofAdd 1) : SL(2, ℂ)) :
      Matrix (Fin 2) (Fin 2) ℂ) = 0
    rw [h1, coe_diagI]
    simp [Matrix.trace_fin_two]
  · show -Matrix.trace ((zpowersHom su2 diagI (Multiplicative.ofAdd 2) : SL(2, ℂ)) :
      Matrix (Fin 2) (Fin 2) ℂ) = 2
    rw [h2, Subgroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, coe_diagI]
    simp [Matrix.trace_fin_two]
    norm_num

/-- A matrix of `SU(2)` has the form `[[a, b], [-b̄, ā]]`: its lower right entry is the conjugate
of its upper left entry, and `|a| ≤ 1`. -/
theorem su2_apply_one_one (A : su2) :
    ((A : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 1 1 =
        star (((A : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 0 0) ∧
      Complex.normSq (((A : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 0 0) ≤ 1 := by
  obtain ⟨⟨A, hdet⟩, hA⟩ := A
  have hU : A * star A = 1 := Matrix.mem_unitaryGroup_iff.1 hA
  have h1 : A 0 0 * star (A 0 0) + A 0 1 * star (A 0 1) = 1 := by
    have := congrFun (congrFun hU 0) 0
    simpa [Matrix.mul_apply, Matrix.star_apply] using this
  have h2 : A 1 0 * star (A 0 0) + A 1 1 * star (A 0 1) = 0 := by
    have := congrFun (congrFun hU 1) 0
    simpa [Matrix.mul_apply, Matrix.star_apply] using this
  have hd : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    rw [← Matrix.det_fin_two]
    exact hdet
  refine ⟨?_, ?_⟩
  · show A 1 1 = star (A 0 0)
    calc A 1 1 = A 1 1 * (A 0 0 * star (A 0 0) + A 0 1 * star (A 0 1)) := by rw [h1, mul_one]
      _ = star (A 0 0) * (A 0 0 * A 1 1 - A 0 1 * A 1 0) +
          A 0 1 * (A 1 0 * star (A 0 0) + A 1 1 * star (A 0 1)) := by ring
      _ = star (A 0 0) := by rw [hd, h2]; ring
  · show Complex.normSq (A 0 0) ≤ 1
    have h3 := congrArg Complex.re h1
    simp only [Complex.star_def, Complex.mul_conj, Complex.add_re, Complex.ofReal_re,
      Complex.one_re] at h3
    linarith [Complex.normSq_nonneg (A 0 1)]

/-- For `G = SU(2)` the functions `χ_t` are real valued with values in `[-2, 2]`; for
`G = SL₂(ℂ)` they are not (`negTraceCharacter_diagRep_two`: the value `-5/2` occurs). -/
theorem negTraceCharacter_su2_mem_Icc (t : π) (x : HomConjQuotient π su2) :
    (negTraceCharacter π su2 t x).im = 0 ∧
      (negTraceCharacter π su2 t x).re ∈ Set.Icc (-2 : ℝ) 2 := by
  refine Quotient.inductionOn x fun ρ => ?_
  obtain ⟨h1, h2⟩ := su2_apply_one_one (ρ t)
  have h : negTraceCharacter π su2 t (Quotient.mk _ ρ) =
      -((((ρ t : su2) : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 +
        star ((((ρ t : su2) : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 0 0)) := by
    rw [← h1]
    exact congrArg Neg.neg (Matrix.trace_fin_two _)
  rw [h]
  set a := (((ρ t : su2) : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 0 0
  have h3 : a.re * a.re ≤ 1 := by
    have := Complex.normSq_apply a
    nlinarith [mul_self_nonneg a.im]
  have h4 : -1 ≤ a.re ∧ a.re ≤ 1 := by
    constructor <;> nlinarith
  simp only [Complex.star_def, Complex.neg_im, Complex.add_im, Complex.conj_im, add_neg_cancel,
    neg_zero, Complex.neg_re, Complex.add_re, Complex.conj_re, Set.mem_Icc, true_and]
  constructor <;> linarith [h4.1, h4.2]

end SpecialUnitary

section TraceCoordinates

end TraceCoordinates

end RepresentationSanity

end Skein

end
