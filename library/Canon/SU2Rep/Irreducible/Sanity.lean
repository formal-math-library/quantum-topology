import Canon.SU2Rep.Irreducible
import Canon.SU2Rep.Witnesses.Representations
import Canon.Lemmas.SU2Rep.Character
import Canon.RepresentationTheory.MatrixRep
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.RepresentationTheory.Irreducible

/-!
# Tests for irreducible representations in `SU(2)`

The commutator criterion (a representation in `SU(2)` is irreducible iff its image is not
abelian, so that irreducibility is a property of the image subgroup), the description by common
eigenvectors, the centraliser of an irreducible representation, complete reducibility (a
representation which is not irreducible is conjugate to a diagonal one), invariance under
conjugation and under pull-back along surjections, the links with Mathlib's irreducible linear
representations and with irreducible matrix representations of the group algebra; the identity
representation of `SU(2)`, the quaternion representations of the quaternion group and of a free
group and the subgroup of the matrices `A` with `A Aᵀ = ± 1` as examples, and representations of
commutative groups as non-examples.
-/

namespace SU2Rep

open Matrix

section Properties

variable {Γ Γ' : Type*} [Group Γ] [Group Γ']

/-- Property. A representation in `SU(2)` is irreducible iff two of its values do not commute,
that is, iff its image is not abelian. -/
theorem isIrreducible_iff_exists_not_commute (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    IsIrreducible ρ ↔ ∃ γ δ : Γ, ρ γ * ρ δ ≠ ρ δ * ρ γ :=
  forall_invariant_iff_exists_not_commute ρ

/-- Property. A representation in `SU(2)` is irreducible iff no non-zero vector of `ℂ²` is an
eigenvector of all its values. -/
theorem isIrreducible_iff_no_common_eigenvector (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    IsIrreducible ρ ↔
      ¬ ∃ v : Fin 2 → ℂ, v ≠ 0 ∧
        ∀ γ : Γ, ∃ c : ℂ, (ρ γ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v = c • v := by
  constructor
  · rintro h ⟨v, hv, hc⟩
    have hinv : ∀ (γ : Γ), ∀ w ∈ Submodule.span ℂ {v},
        (ρ γ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ w ∈ Submodule.span ℂ {v} := by
      intro γ w hw
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hw
      obtain ⟨c, hc'⟩ := hc γ
      rw [Matrix.mulVec_smul, hc']
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v))
    rcases h _ hinv with h' | h'
    · exact hv ((Submodule.span_singleton_eq_bot).1 h')
    · have hfin : Module.finrank ℂ (Submodule.span ℂ {v}) = 1 := finrank_span_singleton hv
      rw [h', finrank_top, Module.finrank_fin_fun] at hfin
      omega
  · intro h
    rw [isIrreducible_iff_exists_not_commute]
    by_contra hcon
    push Not at hcon
    obtain ⟨W, hW, hbot, htop⟩ := exists_invariant_of_commute ρ hcon
    apply h
    have hfin : Module.finrank ℂ W = 1 := by
      have h1 : Module.finrank ℂ W < 2 := by
        have := Submodule.finrank_lt htop
        rwa [Module.finrank_fin_fun] at this
      have h2 : 0 < Module.finrank ℂ W := Module.finrank_pos_iff.2 <| by
        rw [Submodule.nontrivial_iff_ne_bot]; exact hbot
      omega
    obtain ⟨v, hv0, hv⟩ := finrank_eq_one_iff'.1 hfin
    refine ⟨v, fun h0 => hv0 (Subtype.ext h0), fun γ => ?_⟩
    obtain ⟨c, hc⟩ := hv ⟨_, hW γ v v.2⟩
    exact ⟨c, (congrArg Subtype.val hc).symm⟩

/-- Property. Irreducibility is invariant under conjugation of the representation by an element
of `SU(2)`. -/
theorem isIrreducible_conj_iff (g : specialUnitaryGroup (Fin 2) ℂ)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    IsIrreducible ((MulAut.conj g).toMonoidHom.comp ρ) ↔ IsIrreducible ρ := by
  rw [isIrreducible_iff_exists_not_commute, isIrreducible_iff_exists_not_commute]
  refine exists_congr fun γ => exists_congr fun δ => not_congr ?_
  simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply, MulAut.conj_apply]
  constructor
  · intro h
    have := congrArg (fun x => g⁻¹ * x * g) h
    simpa [mul_assoc] using this
  · intro h
    have : g * (ρ γ * ρ δ) * g⁻¹ = g * (ρ δ * ρ γ) * g⁻¹ := by rw [h]
    simpa [mul_assoc] using this

/-- Property. Pulling a representation back along a surjective homomorphism neither creates nor
destroys irreducibility. -/
theorem isIrreducible_comp_iff_of_surjective (f : Γ' →* Γ) (hf : Function.Surjective f)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) : IsIrreducible (ρ.comp f) ↔ IsIrreducible ρ := by
  rw [isIrreducible_iff_exists_not_commute, isIrreducible_iff_exists_not_commute]
  constructor
  · rintro ⟨γ, δ, h⟩
    exact ⟨f γ, f δ, h⟩
  · rintro ⟨γ, δ, h⟩
    obtain ⟨γ', rfl⟩ := hf γ
    obtain ⟨δ', rfl⟩ := hf δ
    exact ⟨γ', δ', h⟩

/-- Property. If the restriction of a representation along a homomorphism is irreducible, then
so is the representation. -/
theorem IsIrreducible.of_comp (f : Γ' →* Γ) (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ)
    (h : IsIrreducible (ρ.comp f)) : IsIrreducible ρ := by
  rw [isIrreducible_iff_exists_not_commute] at h ⊢
  obtain ⟨γ, δ, h⟩ := h
  exact ⟨f γ, f δ, h⟩

/-- Property. Irreducibility is a property of the image: a representation is irreducible iff
the inclusion of its image subgroup in `SU(2)` is. -/
theorem isIrreducible_iff_range_subtype (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    IsIrreducible ρ ↔ IsIrreducible ρ.range.subtype := by
  rw [isIrreducible_iff_exists_not_commute, isIrreducible_iff_exists_not_commute]
  constructor
  · rintro ⟨γ, δ, h⟩
    exact ⟨⟨ρ γ, γ, rfl⟩, ⟨ρ δ, δ, rfl⟩, h⟩
  · rintro ⟨⟨a, γ, rfl⟩, ⟨b, δ, rfl⟩, h⟩
    exact ⟨γ, δ, h⟩

/-- Property. The inclusion of a subgroup of `SU(2)` is irreducible iff the subgroup is not
abelian. -/
theorem isIrreducible_subtype_iff (H : Subgroup (specialUnitaryGroup (Fin 2) ℂ)) :
    IsIrreducible H.subtype ↔ ∃ a ∈ H, ∃ b ∈ H, a * b ≠ b * a := by
  rw [isIrreducible_iff_exists_not_commute]
  constructor
  · rintro ⟨a, b, h⟩
    exact ⟨a.1, a.2, b.1, b.2, h⟩
  · rintro ⟨a, ha, b, hb, h⟩
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, h⟩

/-- Property. A representation in `SU(2)` is irreducible iff its centraliser in `SU(2)` is the
centre: the only elements of `SU(2)` commuting with all its values are `1` and `-1`. -/
theorem isIrreducible_iff_forall_commute (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    IsIrreducible ρ ↔ ∀ g : specialUnitaryGroup (Fin 2) ℂ, (∀ γ : Γ, g * ρ γ = ρ γ * g) →
      (g : Matrix (Fin 2) (Fin 2) ℂ) = 1 ∨ (g : Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
  rw [isIrreducible_iff_exists_not_commute, ← forall_conj_eq_iff_exists_not_commute]
  refine forall_congr' fun g => ?_
  constructor
  · intro h hg
    exact h fun γ => by rw [hg γ, mul_inv_cancel_right]
  · intro h hg
    exact h fun γ => mul_inv_eq_iff_eq_mul.1 (hg γ)

/-- Property. Complete reducibility: a representation in `SU(2)` fails to be irreducible exactly
when it is conjugate to a representation by diagonal matrices, that is, when `ℂ²` is the sum of
two invariant lines. -/
theorem not_isIrreducible_iff_exists_conj_diagonal (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    ¬ IsIrreducible ρ ↔ ∃ g : specialUnitaryGroup (Fin 2) ℂ, ∀ γ : Γ,
      (g * ρ γ * g⁻¹ : specialUnitaryGroup (Fin 2) ℂ).1 0 1 = 0 ∧
        (g * ρ γ * g⁻¹ : specialUnitaryGroup (Fin 2) ℂ).1 1 0 = 0 := by
  rw [isIrreducible_iff_exists_not_commute]
  constructor
  · intro h
    have hall : ∀ γ δ : Γ, ρ γ * ρ δ = ρ δ * ρ γ := fun γ δ => by
      by_contra hc
      exact h ⟨γ, δ, hc⟩
    obtain ⟨g, hg⟩ := exists_conj_diagonal_of_commute ρ hall
    refine ⟨g, fun γ => ⟨hg γ, ?_⟩⟩
    obtain ⟨-, h10, -⟩ := (mem_specialUnitaryGroup_fin_two_iff (g * ρ γ * g⁻¹).1).1
      (g * ρ γ * g⁻¹).2
    rw [h10, hg γ]
    simp
  · rintro ⟨g, hg⟩ ⟨γ, δ, hne⟩
    apply hne
    have h1 := su2_commute_of_apply_one_zero (hg γ).2 (hg δ).2
    have h2 : g * (ρ γ * ρ δ) * g⁻¹ = g * (ρ δ * ρ γ) * g⁻¹ := by
      have e1 : g * (ρ γ * ρ δ) * g⁻¹ = g * ρ γ * g⁻¹ * (g * ρ δ * g⁻¹) := by group
      have e2 : g * (ρ δ * ρ γ) * g⁻¹ = g * ρ δ * g⁻¹ * (g * ρ γ * g⁻¹) := by group
      rw [e1, e2, h1]
    exact mul_left_cancel (mul_right_cancel h2)

/-- The linear representation of `Γ` on `ℂ²` given by a representation `ρ` of `Γ` in `SU(2)`:
the element `γ` acts on column vectors through the matrix `ρ γ`. -/
noncomputable def stdRep (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    Representation ℂ Γ (Fin 2 → ℂ) :=
  (toLinAlgEquiv' (R := ℂ) (n := Fin 2)).toAlgHom.toMonoidHom.comp
    ((specialUnitaryGroup (Fin 2) ℂ).subtype.comp ρ)

/-- Property. A representation in `SU(2)` is irreducible iff the linear representation on `ℂ²`
that it defines is irreducible in Mathlib's sense: its lattice of subrepresentations is simple. -/
theorem isIrreducible_iff_stdRep (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    IsIrreducible ρ ↔ (stdRep ρ).IsIrreducible := by
  have hstd : ∀ (γ : Γ) (v : Fin 2 → ℂ),
      stdRep ρ γ v = (ρ γ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v := fun _ _ => rfl
  constructor
  · intro h
    refine { exists_pair_ne := ⟨⊥, ⊤, ?_⟩, eq_bot_or_eq_top := ?_ }
    · intro hbt
      have : (⊥ : Submodule ℂ (Fin 2 → ℂ)) = ⊤ :=
        congrArg Subrepresentation.toSubmodule hbt
      exact bot_ne_top this
    · intro S
      rcases h S.toSubmodule (fun γ v hv => by
        rw [← hstd]; exact S.apply_mem_toSubmodule γ hv) with h' | h'
      · exact Or.inl (Subrepresentation.toSubmodule_injective h')
      · exact Or.inr (Subrepresentation.toSubmodule_injective h')
  · intro h W hW
    rcases h.eq_bot_or_eq_top ⟨W, fun γ v hv => by rw [hstd]; exact hW γ v hv⟩ with h' | h'
    · exact Or.inl (congrArg Subrepresentation.toSubmodule h')
    · exact Or.inr (congrArg Subrepresentation.toSubmodule h')

/-- The linear extension of a representation `ρ` of `Γ` in `SU(2)` to the group algebra of `Γ`
over `ℂ`, as an algebra homomorphism to the `2 × 2` complex matrices. -/
noncomputable def groupAlgebraRep (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    MonoidAlgebra ℂ Γ →ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  MonoidAlgebra.lift ℂ (Matrix (Fin 2) (Fin 2) ℂ) Γ
    ((Submonoid.subtype (specialUnitaryGroup (Fin 2) ℂ)).comp ρ)

/-- Property. A representation in `SU(2)` is irreducible iff its linear extension to the group
algebra over `ℂ` is an irreducible matrix representation of that algebra. -/
theorem isIrreducible_iff_matrixRep (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    IsIrreducible ρ ↔ MatrixRep.IsIrreducible (groupAlgebraRep ρ) := by
  have hof : ∀ γ : Γ, groupAlgebraRep ρ (MonoidAlgebra.of ℂ Γ γ) =
      (ρ γ : Matrix (Fin 2) (Fin 2) ℂ) := fun γ => by simp [groupAlgebraRep]
  constructor
  · intro h
    refine ⟨by norm_num, fun W hW => h W fun γ v hv => ?_⟩
    have := hW (MonoidAlgebra.of ℂ Γ γ) v hv
    rwa [hof] at this
  · rintro ⟨-, h⟩ W hW
    refine h W fun a v hv => ?_
    induction a using MonoidAlgebra.induction_on with
    | of γ => rw [hof]; exact hW γ v hv
    | add a b ha hb => rw [map_add, Matrix.add_mulVec]; exact W.add_mem ha hb
    | smul c a ha => rw [map_smul, Matrix.smul_mulVec]; exact W.smul_mem c ha

end Properties

section Examples

variable {Γ : Type*} [Group Γ]

/-- Example. The identity representation of `SU(2)` is irreducible. -/
theorem isIrreducible_id : IsIrreducible (MonoidHom.id (specialUnitaryGroup (Fin 2) ℂ)) := by
  rw [isIrreducible_iff_exists_not_commute]
  refine ⟨su2Mk Complex.I 0 (by simp), su2Mk 0 1 (by simp), ?_⟩
  intro h
  have := congrArg (fun A : specialUnitaryGroup (Fin 2) ℂ => A.1 0 1) h
  simp [su2Mk] at this
  have h2 := congrArg Complex.im this
  simp at h2
  norm_num at h2

/-- Example. The free group on two generators has a representation sending the generators to
`diag(i, -i)` and to the matrix with rows `(0, 1)` and `(-1, 0)` (the quaternion units `i` and
`j`), and this representation is irreducible. -/
theorem exists_isIrreducible_quaternion :
    ∃ ρ : FreeGroup (Fin 2) →* specialUnitaryGroup (Fin 2) ℂ,
      (ρ (FreeGroup.of 0)).1 = !![Complex.I, 0; 0, -Complex.I] ∧
      (ρ (FreeGroup.of 1)).1 = !![0, 1; -1, 0] ∧ IsIrreducible ρ := by
  refine ⟨FreeGroup.lift fun k : Fin 2 =>
    if k = 0 then su2Mk Complex.I 0 (by simp) else su2Mk 0 1 (by simp), ?_, ?_, ?_⟩
  · simp [su2Mk]
  · simp [su2Mk]
  rw [isIrreducible_iff_exists_not_commute]
  refine ⟨FreeGroup.of 0, FreeGroup.of 1, ?_⟩
  simp only [FreeGroup.lift_apply_of]
  intro h
  have := congrArg (fun A : specialUnitaryGroup (Fin 2) ℂ => A.1 0 1) h
  simp [su2Mk] at this
  have h2 := congrArg Complex.im this
  simp at h2
  norm_num at h2

/-- Example. The quaternion group of order eight has a representation sending `i` to `diag(i, -i)`
and `j` to the matrix with rows `(0, 1)` and `(-1, 0)`, and this representation is irreducible. -/
theorem exists_isIrreducible_quaternionGroup :
    ∃ ρ : QuaternionGroup 2 →* specialUnitaryGroup (Fin 2) ℂ,
      (ρ (QuaternionGroup.a 1)).1 = !![Complex.I, 0; 0, -Complex.I] ∧
      (ρ (QuaternionGroup.xa 0)).1 = !![0, 1; -1, 0] ∧ IsIrreducible ρ := by
  refine ⟨quatRep, by rw [quatRep_a_one, coe_diagI], by rw [quatRep_xa_zero, coe_rotJ],
    (isIrreducible_iff_exists_not_commute quatRep).2
      ⟨QuaternionGroup.a 1, QuaternionGroup.xa 0, fun h => diagI_mul_rotJ_ne ?_⟩⟩
  rw [quatRep_a_one, quatRep_xa_zero] at h
  exact congrArg Subtype.val h

/-- Example. The matrices `A` of `SU(2)` with `A Aᵀ = 1` or `A Aᵀ = -1` form a subgroup, which
contains the real rotations and `diag(i, -i)`; the inclusion of this subgroup in `SU(2)` is an
irreducible representation. -/
theorem exists_subgroup_isIrreducible_subtype :
    ∃ H : Subgroup (specialUnitaryGroup (Fin 2) ℂ),
      (∀ A : specialUnitaryGroup (Fin 2) ℂ, A ∈ H ↔
        A.1 * A.1.transpose = 1 ∨ A.1 * A.1.transpose = -1) ∧ IsIrreducible H.subtype := by
  have hmul : ∀ A B : specialUnitaryGroup (Fin 2) ℂ,
      (A * B).1 * (A * B).1.transpose = A.1 * (B.1 * B.1.transpose) * A.1.transpose := by
    intro A B
    show A.1 * B.1 * (A.1 * B.1).transpose = _
    rw [Matrix.transpose_mul]
    simp only [mul_assoc]
  have hinv : ∀ A : specialUnitaryGroup (Fin 2) ℂ,
      A.1.transpose = (A⁻¹).1 * (A.1 * A.1.transpose) := by
    intro A
    rw [← mul_assoc, coe_inv_mul_self, one_mul]
  refine ⟨{ carrier := {A | A.1 * A.1.transpose = 1 ∨ A.1 * A.1.transpose = -1}
            mul_mem' := ?_
            one_mem' := ?_
            inv_mem' := ?_ }, fun A => Iff.rfl, ?_⟩
  · intro A B hA hB
    show (A * B).1 * (A * B).1.transpose = 1 ∨ (A * B).1 * (A * B).1.transpose = -1
    rw [hmul]
    rcases hB with hB | hB <;> rcases hA with hA | hA
    · left
      rw [hB, mul_one, hA]
    · right
      rw [hB, mul_one, hA]
    · right
      rw [hB, mul_neg, mul_one, neg_mul, hA]
    · left
      rw [hB, mul_neg, mul_one, neg_mul, hA, neg_neg]
  · left
    show (1 : Matrix (Fin 2) (Fin 2) ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ).transpose = 1
    simp
  · intro A hA
    show (A⁻¹).1 * (A⁻¹).1.transpose = 1 ∨ (A⁻¹).1 * (A⁻¹).1.transpose = -1
    have h1 := hinv A
    rcases hA with hA | hA
    · left
      rw [hA, mul_one] at h1
      have h2 : A.1 = (A⁻¹).1.transpose := by
        rw [← h1, Matrix.transpose_transpose]
      rw [← h2, coe_inv_mul_self]
    · right
      rw [hA, mul_neg, mul_one] at h1
      have h2 : (A⁻¹).1.transpose = -A.1 := by
        rw [← Matrix.transpose_transpose A.1, h1, Matrix.transpose_neg, neg_neg]
      rw [h2, mul_neg, coe_inv_mul_self]
  · rw [isIrreducible_iff_exists_not_commute]
    have hD : (su2Mk Complex.I 0 (by simp)).1 * (su2Mk Complex.I 0 (by simp)).1.transpose =
        (-1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [su2Mk, Matrix.mul_apply, Fin.sum_univ_two]
    have hJ : (su2Mk 0 1 (by simp)).1 * (su2Mk 0 1 (by simp)).1.transpose =
        (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [su2Mk, Matrix.mul_apply, Fin.sum_univ_two]
    refine ⟨⟨su2Mk Complex.I 0 (by simp), Or.inr hD⟩, ⟨su2Mk 0 1 (by simp), Or.inl hJ⟩, ?_⟩
    intro h
    have := congrArg (fun A : specialUnitaryGroup (Fin 2) ℂ => A.1 0 1) h
    simp [su2Mk] at this
    have h2 := congrArg Complex.im this
    simp at h2
    norm_num at h2

/-- Non-example. The trivial representation is not irreducible. -/
theorem not_isIrreducible_one : ¬ IsIrreducible (1 : Γ →* specialUnitaryGroup (Fin 2) ℂ) := by
  rw [isIrreducible_iff_exists_not_commute]
  simp

/-- Non-example. A representation all of whose values are diagonal matrices is not
irreducible. -/
theorem not_isIrreducible_of_diagonal (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ)
    (h : ∀ γ : Γ, (ρ γ : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0) : ¬ IsIrreducible ρ := by
  rw [isIrreducible_iff_exists_not_commute]
  rintro ⟨γ, δ, hne⟩
  exact hne (su2_commute_of_apply_one_zero (h γ) (h δ))

/-- Non-example. No representation of a commutative group in `SU(2)` is irreducible. -/
theorem not_isIrreducible_of_commGroup {A : Type*} [CommGroup A]
    (ρ : A →* specialUnitaryGroup (Fin 2) ℂ) : ¬ IsIrreducible ρ := by
  rw [isIrreducible_iff_exists_not_commute]
  rintro ⟨γ, δ, hne⟩
  apply hne
  rw [← map_mul, ← map_mul, mul_comm]

/-- Non-example. No representation of the infinite cyclic group in `SU(2)` is irreducible,
although many are non-trivial. -/
theorem not_isIrreducible_int (ρ : Multiplicative ℤ →* specialUnitaryGroup (Fin 2) ℂ) :
    ¬ IsIrreducible ρ :=
  not_isIrreducible_of_commGroup ρ

end Examples

end SU2Rep
