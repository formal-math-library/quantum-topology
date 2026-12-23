import Canon.Lemmas.RepresentationTheory.Categorification.MatRow
import Canon.Lemmas.RepresentationTheory.Categorification.SubsetModel
import Canon.Lemmas.RepresentationTheory.Categorification.WeightSupport
import Canon.RepresentationTheory.Categorification.TwoKacMoody.Representation.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FinCases

/-!
# Tests for the explicit data of a 2-representation

Two families of data for `sl₂`, with examples and counterexamples in each.

On the module categories supported on a set `S` of weights take every `E_s` and `F_s` to be the
zero functor (`zeroData`).  These data form a 2-representation exactly when every weight of `S`
is orthogonal to all simple coroots (`isTwoRepresentation_zeroData_iff`): the relations of `x`
and `τ` hold because their sources are zero objects, and `ρ_{s,λ}` is then a map between
`|⟨α_s^∨, λ⟩|` copies of the identity functor of the category in weight `λ` and a zero object.
For `sl₂` the support `{0}` gives the trivial 2-representation, and the support `{0, 1}` fails.

The data `subsetData` have non-zero `E`, `F`, `x` and `τ`: they are modelled on the torus-fixed
points of the Grassmannians of a plane, with one, two and one simple objects in the weights
`-2`, `0` and `2`, the dimensions of the weight spaces of the tensor square of the natural
representation.  They form a 2-representation (`isTwoRepresentation_subsetData`): `τ` squares
to zero, the two dot relations hold with the identity and its negative, `ρ` is a row with a
dual family in weight `2`, a column with a dual family in weight `-2`, and the invertible `σ`
in weight `0`.  The same data with `τ` replaced by zero fail
(`not_isTwoRepresentation_subsetDataZeroTau`).

The data `naturalData c` of `sl₃` have two colours: the natural representation, with the dots
`x₁ = c 0` and `x₂ = c 1` and the parameters `Q₁₂ = u - 2 v`, `Q₂₁ = v - 2 u`.  They form a
2-representation exactly when `c 0 = 2 * c 1` (`isTwoRepresentation_naturalData_iff`): the
quadratic relation on `E₂` followed by `E₁` reads `0 = Q₂₁(x₂, x₁)`, so it sees which of `Q₁₂`,
`Q₂₁` is used and the order of its two variables.  On scalars `evalTwo` is the evaluation of
the polynomial (`evalTwo_smul_id`).

The right side of the cubic relation for `E_s E_t E_s` is the divided difference in the first
variable, `(Q(y₁, y₂) - Q(y₃, y₂)) / (y₁ - y₃)`: this is proved for commuting endomorphisms
(`sub_mul_evalDividedDifference`), with its symmetry in `y₁` and `y₃` and its value `a` on
`a u + b v`.  So in any 2-representation with `Q_st = a u + b v` the two sides of that relation
differ by `a` times the identity.

The data `mixedData` of `sl₃` have a non-zero crossing of two different colours.  There the two
sides of the cubic relation for `s = u ≠ t` are computed, with their sign
(`braidDiff_mixedData`): they are the crossings of the equal colours on the first and on the last
pair of factors.

Consequences of the relations in any 2-representation: the crossing of a colour with itself
squares to zero, it commutes with the sum of the two dots, it vanishes only where `E_s E_s` has
zero identity, and `σ_ss` is invertible at the weights orthogonal to `α_s^∨`.
-/

namespace TwoKacMoody

namespace RepresentationSanity

open CategoryTheory Bicategory Limits WeightSupport

section ZeroData

variable {I X Y : Type} [AddCommGroup X] [AddCommGroup Y] {C : Matrix I I ℤ}
  (D : C.RootDatum X Y) (k : Type) [CommRing k] (S : Set X)

/-- The objects and 1-arrows of the zero data: the module categories supported on `S`, with
every `E_s` and `F_s` the zero functor. -/
noncomputable def zeroAction : ActionData D (ModB k S) where
  obj l := l
  e _ {μ ν} _ := zeroHom μ ν
  f _ {μ ν} _ := zeroHom ν μ

/-- The zero data: `zeroAction` with zero 2-arrows `x`, `τ`, and the adjunctions between zero
functors. -/
noncomputable def zeroData : GeneratingData D (ModB k S) where
  toActionData := zeroAction D k S
  x _ {_ _} _ := 0
  tau _ _ {_ _ _ _} _ _ _ _ := 0
  adj _ {_ _} _ :=
    { unit := 0
      counit := 0
      left_triangle := (isZero_comp_zeroHom _).eq_of_src _ _
      right_triangle := (isZero_of_forall _ fun _ => isZero_pt _).eq_of_src _ _ }

variable {D k S}

/-- The zero data form a 2-representation when every weight of `S` is orthogonal to all simple
coroots. -/
theorem isTwoRepresentation_zeroData (Q : ParameterMatrix C k)
    (hS : ∀ l ∈ S, ∀ s, D.pairing (D.simpleCoroot s) l = 0) :
    (zeroData D k S).IsTwoRepresentation Q where
  quadratic _ _ {_ _ _ _} _ _ _ _ := (isZero_comp_zeroHom _).eq_of_src _ _
  braid _ _ _ _ _ := (isZero_of_forall _ fun _ => isZero_pt _).eq_of_src _ _
  braid_self _ _ _ := (isZero_of_forall _ fun _ => isZero_pt _).eq_of_src _ _
  dot_left _ _ {_ _ _ _} _ _ _ _ := (isZero_comp_zeroHom _).eq_of_src _ _
  dot_right _ _ {_ _ _ _} _ _ _ _ := (isZero_comp_zeroHom _).eq_of_src _ _
  isIso_rho s l := by
    refine isIso_of_isZero _ (isZero_mat _ ?_) (isZero_mat _ ?_)
    · rintro (_ | i)
      · exact isZero_comp_zeroHom _
      · exact isZero_id_of_notMem fun hmem => by
          have := i.2; have h0 := hS l hmem s; omega
    · rintro (_ | i)
      · exact isZero_comp_zeroHom _
      · exact isZero_id_of_notMem fun hmem => by
          have := i.2; have h0 := hS l hmem s; omega
  isIso_sigma _ _ _ {_ _ _ _} _ _ _ _ :=
    isIso_of_isZero _ (isZero_comp_zeroHom _) (isZero_comp_zeroHom _)

/-- Conversely, over a nonzero ring, a weight of `S` on which some simple coroot does not vanish
obstructs `ρ_{s,λ}`: it would make the identity 1-arrow of a nonzero category a zero object. -/
theorem pairing_eq_zero_of_isTwoRepresentation_zeroData [Nontrivial k] {Q : ParameterMatrix C k}
    (h : (zeroData D k S).IsTwoRepresentation Q) {l : X} (hl : l ∈ S) (s : I) :
    D.pairing (D.simpleCoroot s) l = 0 := by
  by_contra hn
  have := h.isIso_rho s l
  rcases lt_or_gt_of_ne hn with hneg | hpos
  · have hi : 0 < (-(D.pairing (D.simpleCoroot s) l)).toNat := by omega
    refine not_isZero_id_of_mem hl (isZero_of_isIso_mat ((zeroData D k S).rho s l) ?_
      (some ⟨0, hi⟩))
    rintro (_ | j)
    · exact isZero_comp_zeroHom _
    · exact absurd j.2 (by omega)
  · have hi : 0 < (D.pairing (D.simpleCoroot s) l).toNat := by omega
    refine not_isZero_id_of_mem hl (isZero_of_isIso_mat (inv ((zeroData D k S).rho s l)) ?_
      (some ⟨0, hi⟩))
    rintro (_ | j)
    · exact isZero_comp_zeroHom _
    · exact absurd j.2 (by omega)

/-- The zero data on the module categories supported on `S` form a 2-representation exactly when
every weight of `S` is orthogonal to all simple coroots. -/
theorem isTwoRepresentation_zeroData_iff [Nontrivial k] (Q : ParameterMatrix C k) :
    (zeroData D k S).IsTwoRepresentation Q ↔ ∀ l ∈ S, ∀ s, D.pairing (D.simpleCoroot s) l = 0 :=
  ⟨fun h _ hl s => pairing_eq_zero_of_isTwoRepresentation_zeroData h hl s,
    isTwoRepresentation_zeroData Q⟩

end ZeroData

section SlTwo

/-- The Cartan matrix of `sl₂`. -/
def cartanSl2 : Matrix Unit Unit ℤ := fun _ _ => 2

/-- The root datum of `SL₂`: weights and coweights `ℤ`, paired by multiplication, with simple
root `2` and simple coroot `1`. -/
noncomputable def rootDatumSl2 : cartanSl2.RootDatum ℤ ℤ where
  isGeneralizedCartan := ⟨fun _ => rfl, fun i j h => absurd (Subsingleton.elim i j) h,
    fun _ _ => Iff.rfl⟩
  free_X := inferInstance
  finite_X := inferInstance
  free_Y := inferInstance
  finite_Y := inferInstance
  pairing := LinearMap.mul ℤ ℤ
  isPerfPair :=
    { bijective_left := ⟨fun a b h => by simpa using LinearMap.congr_fun h 1,
        fun f => ⟨f 1, by ext; simp⟩⟩
      bijective_right := ⟨fun a b h => by simpa using LinearMap.congr_fun h 1,
        fun f => ⟨f 1, by ext; simp⟩⟩ }
  simpleRoot _ := 2
  simpleCoroot _ := 1
  injective_simpleRoot := Function.injective_of_subsingleton _
  injective_simpleCoroot := Function.injective_of_subsingleton _
  pairing_simpleCoroot_simpleRoot _ _ := by simp [cartanSl2]

/-- The matrix of parameters of `sl₂` over `ℚ`: `Q_ss = 0`. -/
noncomputable def qMatrixSl2 : ParameterMatrix cartanSl2 ℚ where
  toMatrix := 0
  self_eq_zero _ := rfl
  swap_eq _ _ := by simp
  leading_isUnit i j h := absurd (Subsingleton.elim i j) h
  support_degree i j h := absurd (Subsingleton.elim i j) h

/-- The trivial 2-representation of `sl₂`: all rational vector spaces in weight `0`, nothing in
the other weights, and `E = F = 0`. -/
theorem isTwoRepresentation_zeroData_sl2 :
    (zeroData rootDatumSl2 ℚ {0}).IsTwoRepresentation qMatrixSl2 :=
  isTwoRepresentation_zeroData _ fun l hl _ => by
    rw [Set.mem_singleton_iff.mp hl]; exact mul_zero _

/-- With `E = F = 0` there can be no nonzero vector space in weight `1` of `sl₂`: there
`ρ_{s,1}` would be an isomorphism from `0` to the identity functor. -/
theorem not_isTwoRepresentation_zeroData_sl2 :
    ¬ (zeroData rootDatumSl2 ℚ {0, 1}).IsTwoRepresentation qMatrixSl2 := fun h =>
  one_ne_zero (α := ℤ) ((mul_one (1 : ℤ)).symm.trans
    (pairing_eq_zero_of_isTwoRepresentation_zeroData h (Set.mem_insert_of_mem _ rfl) ()))

end SlTwo

section Consequences

variable {I X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {C : Matrix I I ℤ}
  {D : C.RootDatum X Y} {k : Type*} [CommRing k] {Q : ParameterMatrix C k}
  {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)]
  {V : GeneratingData D B}

/-- In a 2-representation the crossing of a colour with itself squares to zero, as `Q_ss = 0`. -/
theorem tau_comp_tau_self (h : V.IsTwoRepresentation Q) (s : I) {μ ν₁ ν₂ ρ : X}
    (h₁ : μ + D.simpleRoot s = ν₁) (h₂ : ν₁ + D.simpleRoot s = ρ)
    (h₃ : μ + D.simpleRoot s = ν₂) (h₄ : ν₂ + D.simpleRoot s = ρ) :
    V.tau s s h₃ h₄ h₁ h₂ ≫ V.tau s s h₁ h₂ h₃ h₄ = 0 := by
  rw [h.quadratic s s h₁ h₂ h₃ h₄, Q.self_eq_zero, evalTwo, MvPolynomial.support_zero,
    Finset.sum_empty]

/-- In a 2-representation the sum of the two dots commutes with the crossing of a colour with
itself: the two dot relations have opposite right-hand sides. -/
theorem dots_comp_tau_self (h : V.IsTwoRepresentation Q) (s : I) {μ ν₁ ν₂ ρ : X}
    (h₁ : μ + D.simpleRoot s = ν₁) (h₂ : ν₁ + D.simpleRoot s = ρ)
    (h₃ : μ + D.simpleRoot s = ν₂) (h₄ : ν₂ + D.simpleRoot s = ρ) :
    (V.x s h₁ ▷ V.e s h₂ + V.e s h₁ ◁ V.x s h₂) ≫ V.tau s s h₁ h₂ h₃ h₄ =
      V.tau s s h₁ h₂ h₃ h₄ ≫ (V.x s h₃ ▷ V.e s h₄ + V.e s h₃ ◁ V.x s h₄) := by
  have hl := h.dot_left s s h₁ h₂ h₃ h₄
  have hr := h.dot_right s s h₁ h₂ h₃ h₄
  rw [Preadditive.add_comp, Preadditive.comp_add, ← sub_eq_zero]
  rw [show ∀ a b c d : V.e s h₁ ≫ V.e s h₂ ⟶ V.e s h₃ ≫ V.e s h₄,
    a + b - (c + d) = (b - c) + (a - d) from fun a b c d => by abel, hl, hr, add_neg_cancel]

/-- In a 2-representation the crossing of a colour with itself can vanish only where the
identity of `E_s E_s` is zero: the dot relation would read `0 = 1`. -/
theorem id_eq_zero_of_tau_self_eq_zero (h : V.IsTwoRepresentation Q) (s : I) {μ ν ρ : X}
    (h₁ : μ + D.simpleRoot s = ν) (h₂ : ν + D.simpleRoot s = ρ)
    (hτ : V.tau s s h₁ h₂ h₁ h₂ = 0) : 𝟙 (V.e s h₁ ≫ V.e s h₂) = 0 := by
  have hl := h.dot_left s s h₁ h₂ h₁ h₂
  rw [hτ, comp_zero, zero_comp, sub_zero, dif_pos rfl, eqToHom_refl] at hl
  exact hl.symm

/-- In a 2-representation `σ_ss : F_s E_s → E_s F_s` is invertible at a weight orthogonal to
`α_s^∨`: there `ρ_{s,λ}` has no other entry. -/
theorem isIso_sigma_self (h : V.IsTwoRepresentation Q) (s : I) (l : X)
    (h0 : D.pairing (D.simpleCoroot s) l = 0) :
    IsIso (V.sigma s s (sub_add_cancel l (D.simpleRoot s)) (sub_add_cancel l _) rfl rfl) := by
  have := h.isIso_rho s l
  have e1 : IsEmpty (Fin (-D.pairing (D.simpleCoroot s) l).toNat) :=
    ⟨fun i => absurd i.2 (by omega)⟩
  have e2 : IsEmpty (Fin (D.pairing (D.simpleCoroot s) l).toNat) :=
    ⟨fun i => absurd i.2 (by omega)⟩
  refine ⟨inv (V.rho s l) none none, ?_, ?_⟩
  · have h1 := congrFun (congrFun (IsIso.hom_inv_id (V.rho s l)) none) none
    rw [Mat_.comp_apply, Mat_.id_apply_self, Fintype.sum_option, Fintype.sum_empty, add_zero]
      at h1
    exact h1
  · have h1 := congrFun (congrFun (IsIso.inv_hom_id (V.rho s l)) none) none
    rw [Mat_.comp_apply, Mat_.id_apply_self, Fintype.sum_option, Fintype.sum_empty, add_zero]
      at h1
    exact h1

end Consequences

section Subsets

open SubsetModel

/-- Data for `sl₂` modelled on the torus-fixed points of the Grassmannians of a plane.  A subset
of a two-element set with `i` elements has weight `2 i - 2`; the category in weight `l` is that
of the families of rational vector spaces indexed by the subsets of weight `l` (one subset in
the weights `-2` and `2`, two in weight `0`, none elsewhere).  `E` and `F` send a family to the
constant family on the subsets of the next weight whose value is the sum of all its members.
`x` multiplies the member at `p` over `q` by `1` when the first element is added from `p` to `q`
and by `0` when the second is.  On the two chains `∅ ⊂ s ⊂ {1, 2}` the crossing `τ` is the
divided difference `v ↦ v {2} - v {1}`, repeated on both chains.  The unit of `E ⊣ F` is the
diagonal and the counit is the sum. -/
noncomputable def subsetData : GeneratingData rootDatumSl2 (FamB ℚ) where
  obj l := ob ℚ l
  e _ {μ ν} _ := spreadHom μ ν
  f _ {μ ν} _ := spreadHom ν μ
  x _ {μ ν} _ := dotK μ ν
  tau _ _ {μ ν₁ ν₂ ρ} _ _ _ _ := crossK μ ν₁ ν₂ ρ
  adj _ {μ ν} _ := adjK μ ν

/-- At a weight with no subset both sides of `ρ` are zero objects. -/
theorem isIso_rho_subsetData_of_isEmpty (l : ℤ) [IsEmpty (Idx l)] :
    IsIso (subsetData.rho () l) := by
  refine isIso_of_isZero _ (isZero_mat _ ?_) (isZero_mat _ ?_)
  · rintro (_ | i) <;> exact SubsetModel.isZero_of_isEmpty (b := l) _
  · rintro (_ | i) <;> exact SubsetModel.isZero_of_isEmpty (b := l) _

/-- In weight `2` the 2-arrow `ρ` is the row `(ε, ε ∘ F x) : F E → 1 ⊕ 1`, the target `E F`
being zero; it is invertible, with an explicit dual family. -/
theorem isIso_rho_subsetData_two : IsIso (subsetData.rho () 2) := by
  have hn : (rootDatumSl2.pairing (rootDatumSl2.simpleCoroot ()) 2).toNat = 2 := rfl
  have : IsEmpty (Idx (2 + rootDatumSl2.simpleRoot ())) :=
    isEmpty_idx (l := 2 + 2) (by decide) (by decide) (by decide)
  refine Mat_.isIso_of_row (subsetData.rho () 2) rfl (isZero_spreadHom_comp _ _ _)
    (fun j => unitK 2 (2 - rootDatumSl2.simpleRoot ()) fun s q => dualK j (chi s q))
    (fun i j => ?_) ?_
  · have hi : (i : ℕ) < 2 := hn ▸ i.2
    have hj : (j : ℕ) < 2 := hn ▸ j.2
    refine (congrArg (_ ≫ ·) (counit_iterate _ _ chi j)).trans ?_
    refine (unitK_comp_counitK_row rfl rfl hi hj).trans ?_
    simp only [Fin.ext_iff]
    rfl
  · have h := sum_counitK_comp_unitK_row (k := ℚ) (a := 2 - rootDatumSl2.simpleRoot ()) (b := 2)
      rfl rfl
    rw [← Fin.sum_univ_eq_sum_range (fun j : ℕ => counitK (k := ℚ)
      (2 - rootDatumSl2.simpleRoot ()) 2 (fun p q => chi p q ^ j) ≫
        unitK 2 (2 - rootDatumSl2.simpleRoot ()) fun s q => dualK j (chi s q)) 2] at h
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h
    exact congrArg (· ≫ _) (counit_iterate _ _ chi j)

/-- In weight `-2` the 2-arrow `ρ` is the column `(η, x F ∘ η) : 1 ⊕ 1 → E F`, the source `F E`
being zero; it is invertible, with an explicit dual family. -/
theorem isIso_rho_subsetData_neg_two : IsIso (subsetData.rho () (-2)) := by
  have hn : (-(rootDatumSl2.pairing (rootDatumSl2.simpleCoroot ())) (-2)).toNat = 2 := rfl
  have : IsEmpty (Idx (-2 - rootDatumSl2.simpleRoot ())) :=
    isEmpty_idx (l := -2 - 2) (by decide) (by decide) (by decide)
  refine Mat_.isIso_of_column (subsetData.rho () (-2)) rfl (isZero_spreadHom_comp _ _ _)
    (fun j => counitK (-2 + rootDatumSl2.simpleRoot ()) (-2) fun p q => dualK j (chi q p))
    (fun i j => ?_) ?_
  · have hi : (i : ℕ) < 2 := hn ▸ i.2
    have hj : (j : ℕ) < 2 := hn ▸ j.2
    refine (congrArg (· ≫ _) (unit_iterate _ _ chi i)).trans ?_
    refine (unitK_comp_counitK_col rfl rfl hi hj).trans ?_
    simp only [Fin.ext_iff]
    rfl
  · have h := sum_counitK_comp_unitK_col (k := ℚ) (a := -2) (b := -2 + rootDatumSl2.simpleRoot ())
      rfl rfl
    rw [← Fin.sum_univ_eq_sum_range (fun j : ℕ => counitK (k := ℚ)
      (-2 + rootDatumSl2.simpleRoot ()) (-2) (fun p q => dualK j (chi q p)) ≫
        unitK (-2) (-2 + rootDatumSl2.simpleRoot ()) fun s q => chi q s ^ j) 2] at h
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h
    exact congrArg (_ ≫ ·) (unit_iterate _ _ chi j)

/-- In weight `0` the 2-arrow `ρ` is `σ : F E → E F` alone, the mate of the crossing; it is
invertible. -/
theorem isIso_rho_subsetData_zero : IsIso (subsetData.rho () 0) := by
  have : IsIso ((subsetData.rho () 0) none none) := by
    rw [show (subsetData.rho () 0) none none = _ from sigma_eq _ _ _ _ _]
    exact isIso_kern_sigma rfl rfl rfl
  exact Mat_.isIso_of_entry (subsetData.rho () 0) rfl rfl

/-- The data `subsetData` form a 2-representation of `sl₂` with `Q_ss = 0`. -/
theorem isTwoRepresentation_subsetData : subsetData.IsTwoRepresentation qMatrixSl2 where
  quadratic s t {μ ν₁ ν₂ ρ} h₁ h₂ h₃ h₄ := by
    obtain rfl : s = t := Subsingleton.elim s t
    rw [qMatrixSl2.self_eq_zero, evalTwo, MvPolynomial.support_zero, Finset.sum_empty]
    exact crossK_comp_crossK h₁ h₂
  braid s t u μ _ := (isZero_spreadHom_comp_comp _ _ _ _ (isEmpty_idx_or
    (show (4 : ℤ) < μ + 2 + 2 + 2 - μ by omega))).eq_of_src _ _
  braid_self s t μ := (isZero_spreadHom_comp_comp _ _ _ _ (isEmpty_idx_or
    (show (4 : ℤ) < μ + 2 + 2 + 2 - μ by omega))).eq_of_src _ _
  dot_left s t {μ ν₁ ν₂ ρ} h₁ h₂ h₃ h₄ := by
    obtain rfl : ν₁ = ν₂ := h₁.symm.trans h₃
    rw [dif_pos (Subsingleton.elim s t), eqToHom_refl]
    exact dotK_crossK_left h₁ h₂
  dot_right s t {μ ν₁ ν₂ ρ} h₁ h₂ h₃ h₄ := by
    obtain rfl : ν₁ = ν₂ := h₁.symm.trans h₃
    rw [dif_pos (Subsingleton.elim s t), eqToHom_refl]
    exact dotK_crossK_right h₁ h₂
  isIso_rho s l := by
    by_cases h2 : l = 2
    · subst h2; exact isIso_rho_subsetData_two
    by_cases h0 : l = 0
    · subst h0; exact isIso_rho_subsetData_zero
    by_cases hm : l = -2
    · subst hm; exact isIso_rho_subsetData_neg_two
    · have := isEmpty_idx hm h0 h2
      exact isIso_rho_subsetData_of_isEmpty l
  isIso_sigma s t hst {_ _ _ _} _ _ _ _ := absurd (Subsingleton.elim s t) hst

/-- The dot of `subsetData` on `E` from weight `0` to weight `2` is not zero. -/
theorem x_subsetData_ne_zero :
    subsetData.x () (rfl : (0 : ℤ) + rootDatumSl2.simpleRoot () = 2) ≠ 0 :=
  scale_ne_zero (a := 0) (b := 2) ⟨(false, true), by decide⟩ ⟨(true, true), by decide⟩
    (by simp [chi])

/-- The dot of `subsetData` is idempotent: its eigenvalues are the two parameters `0` and `1`. -/
theorem x_comp_x_subsetData {μ ν : ℤ} (h : μ + rootDatumSl2.simpleRoot () = ν) :
    subsetData.x () h ≫ subsetData.x () h = subsetData.x () h :=
  dotK_comp_dotK μ ν

/-- The crossing of `subsetData` on `E E` from weight `-2` to weight `2` is not zero. -/
theorem tau_subsetData_ne_zero :
    subsetData.tau () () (μ := -2) (ν₁ := 0) (ν₂ := 0) (ρ := 2) rfl rfl rfl rfl ≠ 0 :=
  show crossK (k := ℚ) (-2) 0 0 2 ≠ 0 from
    kern_ne_zero (a := -2) (b := 0) (b' := 0) (c := 2) ⟨(true, true), by decide⟩
      ⟨(true, false), by decide⟩ ⟨(false, true), by decide⟩ ⟨(false, false), by decide⟩
      (by simp [chi])

/-- The data `subsetData` with the crossing replaced by zero. -/
noncomputable def subsetDataZeroTau : GeneratingData rootDatumSl2 (FamB ℚ) :=
  { subsetData with tau := fun _ _ {_ _ _ _} _ _ _ _ => 0 }

/-- Without its crossing `subsetData` is not a 2-representation: `E E` from weight `-2` to
weight `2` has non-zero identity, so the dot relation fails. -/
theorem not_isTwoRepresentation_subsetDataZeroTau :
    ¬ subsetDataZeroTau.IsTwoRepresentation qMatrixSl2 := fun h =>
  id_spreadHom_comp_ne_zero (k := ℚ) (a := -2) (b := 0) (c := 2) ⟨(true, true), by decide⟩
    ⟨(true, false), by decide⟩ ⟨(false, false), by decide⟩
    (id_eq_zero_of_tau_self_eq_zero h () (μ := -2) (ν := 0) (ρ := 2) rfl rfl rfl)

end Subsets

section SlThree

open SubsetModel

/-- The Cartan matrix of `sl₃`. -/
def cartanSl3 : Matrix (Fin 2) (Fin 2) ℤ := !![2, -1; -1, 2]

/-- The root datum of `SL₃`: weights `ℤ²` in the basis of fundamental weights, coweights their
dual, simple roots the columns of the Cartan matrix, simple coroots the two coordinates. -/
noncomputable def rootDatumSl3 : cartanSl3.RootDatum (Fin 2 → ℤ) (Module.Dual ℤ (Fin 2 → ℤ)) where
  isGeneralizedCartan := ⟨by simp [cartanSl3, Fin.forall_fin_two],
    by simp [cartanSl3, Fin.forall_fin_two], by simp [cartanSl3, Fin.forall_fin_two]⟩
  free_X := inferInstance
  finite_X := inferInstance
  free_Y := inferInstance
  finite_Y := inferInstance
  pairing := LinearMap.id
  isPerfPair := inferInstance
  simpleRoot := fun j i => cartanSl3 i j
  simpleCoroot := fun i => LinearMap.proj i
  injective_simpleRoot := fun a b h => by
    have h0 := congrFun h 0
    fin_cases a <;> fin_cases b <;> simp_all [cartanSl3]
  injective_simpleCoroot := fun a b h => by
    have h0 := LinearMap.congr_fun h (Pi.single a 1)
    fin_cases a <;> fin_cases b <;> simp at h0 ⊢
  pairing_simpleCoroot_simpleRoot := fun _ _ => rfl

/-- Parameters of `sl₃` over `ℚ`: `Q₁₂ = u - 2 v` and `Q₂₁ = v - 2 u`. -/
noncomputable def qMatrixSl3 : ParameterMatrix cartanSl3 ℚ where
  toMatrix := !![0, MvPolynomial.X 0 - MvPolynomial.C 2 * MvPolynomial.X 1;
    MvPolynomial.X 1 - MvPolynomial.C 2 * MvPolynomial.X 0, 0]
  self_eq_zero i := by fin_cases i <;> rfl
  swap_eq i j := by fin_cases i <;> fin_cases j <;> simp
  leading_isUnit i j h := by
    fin_cases i <;> fin_cases j <;>
      simp [cartanSl3, MvPolynomial.coeff_X, MvPolynomial.coeff_C_mul,
        Finsupp.single_left_inj (one_ne_zero (α := ℕ))] at h ⊢
  support_degree i j h e he := by
    fin_cases i <;> fin_cases j <;>
      simp [cartanSl3, MvPolynomial.coeff_X, MvPolynomial.coeff_C_mul] at h he ⊢
    all_goals
      by_cases h0 : Finsupp.single 0 1 = e
      · exact Or.inl h0.symm
      · by_cases h1 : Finsupp.single 1 1 = e
        · exact Or.inr (Or.inl h1.symm)
        · simp [h0, h1] at he

/-- On scalar endomorphisms `evalTwo` is the evaluation of the polynomial. -/
theorem evalTwo_smul_id {k 𝒞 : Type*} [CommRing k] [Category 𝒞] [Preadditive 𝒞] [Linear k 𝒞]
    {g : 𝒞} (p : MvPolynomial (Fin 2) k) (a b : k) :
    evalTwo p (a • (𝟙 g : End g)) (b • (𝟙 g : End g)) = MvPolynomial.eval ![a, b] p • 𝟙 g := by
  rw [evalTwo, MvPolynomial.eval_eq', Finset.sum_smul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← End.one_def, smul_pow, smul_pow, one_pow, one_pow, smul_mul_smul_comm, mul_one,
    smul_smul, Fin.prod_univ_two]
  rfl

/-- The slot of a weight of `sl₃`: the weights `ω₁`, `ω₁ - α₁` of the natural representation
are sent to `2`, its lowest weight `ω₁ - α₁ - α₂` to `-2`, and every other weight to `1`, where
`SubsetModel.FamB` has the zero category. -/
def slotSl3 (l : Fin 2 → ℤ) : ℤ :=
  if (l 0 = 1 ∧ l 1 = 0) ∨ (l 0 = -1 ∧ l 1 = 1) then 2 else if l 0 = 0 ∧ l 1 = -1 then -2 else 1

/-- Data for `sl₃` on its natural representation, with a scalar `c s` for the dot of colour
`s`: rational vector spaces in each of the three weights `ω₁`, `ω₁ - α₁`, `ω₁ - α₁ - α₂` and the
zero category elsewhere; `E₁`, `E₂`, `F₁`, `F₂` identify the categories of neighbouring
weights; `x_s` is multiplication by `c s`; `τ = 0`, as no two of the `E` compose in both
orders. -/
noncomputable def naturalData (c : Fin 2 → ℤ) : GeneratingData rootDatumSl3 (FamB ℚ) where
  obj l := ob ℚ (slotSl3 l)
  e _ {μ ν} _ := spreadHom (slotSl3 μ) (slotSl3 ν)
  f _ {μ ν} _ := spreadHom (slotSl3 ν) (slotSl3 μ)
  x s {μ ν} _ := scale (slotSl3 μ) (slotSl3 ν) fun _ _ => c s
  tau _ _ {_ _ _ _} _ _ _ _ := 0
  adj _ {μ ν} _ := adjK (slotSl3 μ) (slotSl3 ν)

/-- A weight of `sl₃` has the zero category unless it is `ω₁`, `ω₁ - α₁` or `ω₁ - α₁ - α₂`. -/
theorem slotSl3_cases (l : Fin 2 → ℤ) : IsEmpty (Idx (slotSl3 l)) ∨
    ((l 0 = 1 ∧ l 1 = 0) ∨ (l 0 = -1 ∧ l 1 = 1) ∨ (l 0 = 0 ∧ l 1 = -1)) := by
  by_cases h : (l 0 = 1 ∧ l 1 = 0) ∨ (l 0 = -1 ∧ l 1 = 1) ∨ (l 0 = 0 ∧ l 1 = -1)
  · exact Or.inr h
  · refine Or.inl ?_
    have h1 : slotSl3 l = 1 := by
      unfold slotSl3
      split_ifs <;> first | rfl | tauto
    rw [h1]
    exact isEmpty_idx (by decide) (by decide) (by decide)

/-- Both simple roots of `sl₃` have coordinate sum `1`. -/
theorem simpleRoot_sl3_sum (s : Fin 2) :
    rootDatumSl3.simpleRoot s 0 + rootDatumSl3.simpleRoot s 1 = 1 := by
  fin_cases s <;> rfl

/-- The simple roots of `sl₃` are `α₁ = (2, -1)` and `α₂ = (-1, 2)`. -/
theorem simpleRoot_sl3_apply (s : Fin 2) :
    rootDatumSl3.simpleRoot s 0 = (if s = 0 then 2 else -1) ∧
      rootDatumSl3.simpleRoot s 1 = (if s = 0 then -1 else 2) := by
  fin_cases s <;> exact ⟨rfl, rfl⟩

/-- No three simple roots lead from a weight of the natural representation to another one. -/
theorem isEmpty_slotSl3_chain (μ : Fin 2 → ℤ) (s t u : Fin 2) :
    IsEmpty (Idx (slotSl3 μ)) ∨ IsEmpty (Idx (slotSl3 (μ + rootDatumSl3.simpleRoot u +
      rootDatumSl3.simpleRoot t + rootDatumSl3.simpleRoot s))) := by
  rcases slotSl3_cases μ with h | hμ
  · exact Or.inl h
  rcases slotSl3_cases (μ + rootDatumSl3.simpleRoot u + rootDatumSl3.simpleRoot t +
    rootDatumSl3.simpleRoot s) with h | hρ
  · exact Or.inr h
  exfalso
  have e0 : (μ + rootDatumSl3.simpleRoot u + rootDatumSl3.simpleRoot t +
      rootDatumSl3.simpleRoot s) 0 = μ 0 + rootDatumSl3.simpleRoot u 0 +
        rootDatumSl3.simpleRoot t 0 + rootDatumSl3.simpleRoot s 0 := rfl
  have e1 : (μ + rootDatumSl3.simpleRoot u + rootDatumSl3.simpleRoot t +
      rootDatumSl3.simpleRoot s) 1 = μ 1 + rootDatumSl3.simpleRoot u 1 +
        rootDatumSl3.simpleRoot t 1 + rootDatumSl3.simpleRoot s 1 := rfl
  rw [e0, e1] at hρ
  have hs := simpleRoot_sl3_sum s
  have ht := simpleRoot_sl3_sum t
  have hu := simpleRoot_sl3_sum u
  omega

/-- In `naturalData` the square of `E_s` is zero. -/
theorem isZero_e_comp_e_self (s : Fin 2) {μ ν ρ : Fin 2 → ℤ}
    (h₁ : μ + rootDatumSl3.simpleRoot s = ν) (h₂ : ν + rootDatumSl3.simpleRoot s = ρ) :
    IsZero (spreadHom (k := ℚ) (slotSl3 μ) (slotSl3 ν) ≫ spreadHom (slotSl3 ν) (slotSl3 ρ)) := by
  refine isZero_spreadHom_comp_of_or _ _ _ ?_
  rcases slotSl3_cases μ with h | hμ
  · exact Or.inl h
  rcases slotSl3_cases ν with h | hν
  · exact Or.inr (Or.inl h)
  rcases slotSl3_cases ρ with h | hρ
  · exact Or.inr (Or.inr h)
  exfalso
  have a0 : μ 0 + rootDatumSl3.simpleRoot s 0 = ν 0 := congrFun h₁ 0
  have a1 : μ 1 + rootDatumSl3.simpleRoot s 1 = ν 1 := congrFun h₁ 1
  have b0 : ν 0 + rootDatumSl3.simpleRoot s 0 = ρ 0 := congrFun h₂ 0
  have b1 : ν 1 + rootDatumSl3.simpleRoot s 1 = ρ 1 := congrFun h₂ 1
  have hs := simpleRoot_sl3_sum s
  omega

/-- In `naturalData` the composite `F_t` then `E_s` is zero for `s ≠ t`. -/
theorem isZero_f_comp_e {s t : Fin 2} (hst : s ≠ t) {μ l ρ : Fin 2 → ℤ}
    (h₁ : μ + rootDatumSl3.simpleRoot t = l) (h₂ : μ + rootDatumSl3.simpleRoot s = ρ) :
    IsZero (spreadHom (k := ℚ) (slotSl3 l) (slotSl3 μ) ≫ spreadHom (slotSl3 μ) (slotSl3 ρ)) := by
  refine isZero_spreadHom_comp_of_or _ _ _ ?_
  rcases slotSl3_cases l with h | hl
  · exact Or.inl h
  rcases slotSl3_cases μ with h | hμ
  · exact Or.inr (Or.inl h)
  rcases slotSl3_cases ρ with h | hρ
  · exact Or.inr (Or.inr h)
  exfalso
  have a0 : μ 0 + rootDatumSl3.simpleRoot t 0 = l 0 := congrFun h₁ 0
  have a1 : μ 1 + rootDatumSl3.simpleRoot t 1 = l 1 := congrFun h₁ 1
  have b0 : μ 0 + rootDatumSl3.simpleRoot s 0 = ρ 0 := congrFun h₂ 0
  have b1 : μ 1 + rootDatumSl3.simpleRoot s 1 = ρ 1 := congrFun h₂ 1
  obtain ⟨r0, r1⟩ := simpleRoot_sl3_apply s
  obtain ⟨r0', r1'⟩ := simpleRoot_sl3_apply t
  rw [r0] at b0
  rw [r1] at b1
  rw [r0'] at a0
  rw [r1'] at a1
  fin_cases s <;> fin_cases t <;> simp at hst a0 a1 b0 b1 <;> omega

/-- In `naturalData` the composite `E_s` then `F_t` is zero for `s ≠ t`. -/
theorem isZero_e_comp_f {s t : Fin 2} (hst : s ≠ t) {l ρ ρ' : Fin 2 → ℤ}
    (h : l + rootDatumSl3.simpleRoot s = ρ') (h₃ : ρ + rootDatumSl3.simpleRoot t = ρ') :
    IsZero (spreadHom (k := ℚ) (slotSl3 l) (slotSl3 ρ') ≫ spreadHom (slotSl3 ρ') (slotSl3 ρ)) := by
  refine isZero_spreadHom_comp_of_or _ _ _ ?_
  rcases slotSl3_cases l with h' | hl
  · exact Or.inl h'
  rcases slotSl3_cases ρ' with h' | hμ
  · exact Or.inr (Or.inl h')
  rcases slotSl3_cases ρ with h' | hρ
  · exact Or.inr (Or.inr h')
  exfalso
  have a0 : l 0 + rootDatumSl3.simpleRoot s 0 = ρ' 0 := congrFun h 0
  have a1 : l 1 + rootDatumSl3.simpleRoot s 1 = ρ' 1 := congrFun h 1
  have b0 : ρ 0 + rootDatumSl3.simpleRoot t 0 = ρ' 0 := congrFun h₃ 0
  have b1 : ρ 1 + rootDatumSl3.simpleRoot t 1 = ρ' 1 := congrFun h₃ 1
  obtain ⟨r0, r1⟩ := simpleRoot_sl3_apply s
  obtain ⟨r0', r1'⟩ := simpleRoot_sl3_apply t
  rw [r0] at a0
  rw [r1] at a1
  rw [r0'] at b0
  rw [r1'] at b1
  fin_cases s <;> fin_cases t <;> simp at hst a0 a1 b0 b1 <;> omega

/-- At a weight with the zero category both sides of `ρ` are zero objects. -/
theorem isIso_rho_naturalData_of_isEmpty (c : Fin 2 → ℤ) (s : Fin 2) (l : Fin 2 → ℤ)
    [IsEmpty (Idx (slotSl3 l))] : IsIso ((naturalData c).rho s l) := by
  refine isIso_of_isZero _ (isZero_mat _ ?_) (isZero_mat _ ?_)
  · rintro (_ | i) <;> exact SubsetModel.isZero_of_isEmpty (b := slotSl3 l) _
  · rintro (_ | i) <;> exact SubsetModel.isZero_of_isEmpty (b := slotSl3 l) _

/-- Where `⟨α_s^∨, λ⟩ = 0` and both neighbours of `λ` are zero, `ρ` is a map of zero objects. -/
theorem isIso_rho_naturalData_zero (c : Fin 2 → ℤ) (s : Fin 2) (l : Fin 2 → ℤ)
    (hn : rootDatumSl3.pairing (rootDatumSl3.simpleCoroot s) l = 0)
    (hA : IsEmpty (Idx (slotSl3 (l - rootDatumSl3.simpleRoot s))))
    (hB : IsEmpty (Idx (slotSl3 (l + rootDatumSl3.simpleRoot s)))) :
    IsIso ((naturalData c).rho s l) := by
  refine isIso_of_isZero _ (isZero_mat _ ?_) (isZero_mat _ ?_)
  · rintro (_ | i)
    · exact isZero_spreadHom_comp_of_or _ _ _ (Or.inr (Or.inl hA))
    · exact absurd i.2 (by omega)
  · rintro (_ | i)
    · exact isZero_spreadHom_comp_of_or _ _ _ (Or.inr (Or.inl hB))
    · exact absurd i.2 (by omega)

/-- Where `⟨α_s^∨, λ⟩ = 1`, `ρ` is the counit `F_s E_s → 1`, an isomorphism. -/
theorem isIso_rho_naturalData_row (c : Fin 2 → ℤ) (s : Fin 2) (l : Fin 2 → ℤ)
    (hn : rootDatumSl3.pairing (rootDatumSl3.simpleCoroot s) l = 1)
    [Unique (Idx (slotSl3 l))] [Unique (Idx (slotSl3 (l - rootDatumSl3.simpleRoot s)))]
    (hB : IsEmpty (Idx (slotSl3 (l + rootDatumSl3.simpleRoot s)))) :
    IsIso ((naturalData c).rho s l) := by
  have hi : ∀ i : Fin (rootDatumSl3.pairing (rootDatumSl3.simpleCoroot s) l).toNat,
      (i : ℕ) = 0 := fun i => by have := i.2; omega
  have : Unique (Fin (rootDatumSl3.pairing (rootDatumSl3.simpleCoroot s) l).toNat) :=
    ⟨⟨⟨0, by omega⟩⟩, fun i => Fin.ext (hi i)⟩
  refine Mat_.isIso_of_row ((naturalData c).rho s l) (by omega)
    (isZero_spreadHom_comp_of_or _ _ _ (Or.inr (Or.inl hB)))
    (fun _ => unitK (slotSl3 l) (slotSl3 (l - rootDatumSl3.simpleRoot s)) fun _ _ => 1)
    (fun i j => ?_) ?_
  · rw [if_pos (Subsingleton.elim i j)]
    refine (congrArg (_ ≫ ·) (counit_iterate _ _ _ j)).trans ?_
    simp only [hi j, pow_zero]
    exact unitK_comp_counitK_one (a := slotSl3 (l - rootDatumSl3.simpleRoot s)) (b := slotSl3 l)
  · rw [Fintype.sum_unique]
    refine (congrArg (· ≫ _) (counit_iterate _ _ _ _)).trans ?_
    simp only [hi, pow_zero]
    exact counitK_comp_unitK_one (a := slotSl3 (l - rootDatumSl3.simpleRoot s)) (b := slotSl3 l)

/-- Where `⟨α_s^∨, λ⟩ = -1`, `ρ` is the unit `1 → E_s F_s`, an isomorphism. -/
theorem isIso_rho_naturalData_column (c : Fin 2 → ℤ) (s : Fin 2) (l : Fin 2 → ℤ)
    (hn : rootDatumSl3.pairing (rootDatumSl3.simpleCoroot s) l = -1)
    [Unique (Idx (slotSl3 l))] [Unique (Idx (slotSl3 (l + rootDatumSl3.simpleRoot s)))]
    (hA : IsEmpty (Idx (slotSl3 (l - rootDatumSl3.simpleRoot s)))) :
    IsIso ((naturalData c).rho s l) := by
  have hi : ∀ i : Fin (-rootDatumSl3.pairing (rootDatumSl3.simpleCoroot s) l).toNat,
      (i : ℕ) = 0 := fun i => by have := i.2; omega
  have : Unique (Fin (-rootDatumSl3.pairing (rootDatumSl3.simpleCoroot s) l).toNat) :=
    ⟨⟨⟨0, by omega⟩⟩, fun i => Fin.ext (hi i)⟩
  refine Mat_.isIso_of_column ((naturalData c).rho s l) (by omega)
    (isZero_spreadHom_comp_of_or _ _ _ (Or.inr (Or.inl hA)))
    (fun _ => counitK (slotSl3 (l + rootDatumSl3.simpleRoot s)) (slotSl3 l) fun _ _ => 1)
    (fun i j => ?_) ?_
  · rw [if_pos (Subsingleton.elim i j)]
    refine (congrArg (· ≫ _) (unit_iterate _ _ _ i)).trans ?_
    simp only [hi i, pow_zero]
    exact unitK_comp_counitK_one (a := slotSl3 (l + rootDatumSl3.simpleRoot s)) (b := slotSl3 l)
  · rw [Fintype.sum_unique]
    refine (congrArg (_ ≫ ·) (unit_iterate _ _ _ _)).trans ?_
    simp only [hi, pow_zero]
    exact counitK_comp_unitK_one (a := slotSl3 (l + rootDatumSl3.simpleRoot s)) (b := slotSl3 l)

/-- The data `naturalData c` form a 2-representation of `sl₃` when `c 0 = 2 * c 1`, that is
when `Q₁₂` vanishes on the two dots. -/
theorem isTwoRepresentation_naturalData {c : Fin 2 → ℤ} (hc : c 0 = 2 * c 1) :
    (naturalData c).IsTwoRepresentation qMatrixSl3 where
  quadratic s t {μ ν₁ ν₂ ρ} h₁ h₂ h₃ h₄ := by
    refine zero_comp.trans ?_
    change (0 : _ ⟶ _) = evalTwo (qMatrixSl3 s t)
      (scale (slotSl3 μ) (slotSl3 ν₂) (fun _ _ => c s) ▷ spreadHom (slotSl3 ν₂) (slotSl3 ρ))
      (spreadHom (slotSl3 μ) (slotSl3 ν₂) ◁ scale (slotSl3 ν₂) (slotSl3 ρ) fun _ _ => c t)
    rw [scale_const_whiskerRight, whiskerLeft_scale_const]
    refine ((evalTwo_smul_id _ _ _).trans ?_).symm
    have h0 : MvPolynomial.eval ![(c s : ℚ), (c t : ℚ)] (qMatrixSl3 s t) = 0 := by
      have hc' : (c 0 : ℚ) = 2 * c 1 := by exact_mod_cast hc
      fin_cases s <;> fin_cases t <;> simp [qMatrixSl3, hc']
    rw [h0]
    exact zero_smul ℚ _
  braid s t u μ _ := (isZero_spreadHom_comp_comp _ _ _ _
    (isEmpty_slotSl3_chain μ s t u)).eq_of_src _ _
  braid_self s t μ := (isZero_spreadHom_comp_comp _ _ _ _
    (isEmpty_slotSl3_chain μ s t s)).eq_of_src _ _
  dot_left s t {μ ν₁ ν₂ ρ} h₁ h₂ h₃ h₄ := by
    by_cases hst : s = t
    · subst hst
      exact (isZero_e_comp_e_self s h₁ h₂).eq_of_src _ _
    · rw [dif_neg hst]
      exact sub_eq_zero.mpr (comp_zero.trans zero_comp.symm)
  dot_right s t {μ ν₁ ν₂ ρ} h₁ h₂ h₃ h₄ := by
    by_cases hst : s = t
    · subst hst
      exact (isZero_e_comp_e_self s h₁ h₂).eq_of_src _ _
    · rw [dif_neg hst]
      exact (sub_eq_zero.mpr (comp_zero.trans zero_comp.symm)).trans neg_zero.symm
  isIso_rho s l := by
    rcases slotSl3_cases l with h | h | h | h
    · exact isIso_rho_naturalData_of_isEmpty c s l
    · obtain rfl : l = ![1, 0] := funext fun i => by fin_cases i <;> simp [h.1, h.2]
      fin_cases s
      · have : Unique (Idx (slotSl3 ![1, 0])) := uniqueIdxTwo
        have : Unique (Idx (slotSl3 (![1, 0] - rootDatumSl3.simpleRoot 0))) := uniqueIdxTwo
        exact isIso_rho_naturalData_row c 0 _ rfl isEmpty_idx_one
      · exact isIso_rho_naturalData_zero c 1 _ rfl isEmpty_idx_one isEmpty_idx_one
    · obtain rfl : l = ![-1, 1] := funext fun i => by fin_cases i <;> simp [h.1, h.2]
      fin_cases s
      · have : Unique (Idx (slotSl3 ![-1, 1])) := uniqueIdxTwo
        have : Unique (Idx (slotSl3 (![-1, 1] + rootDatumSl3.simpleRoot 0))) := uniqueIdxTwo
        exact isIso_rho_naturalData_column c 0 _ rfl isEmpty_idx_one
      · have : Unique (Idx (slotSl3 ![-1, 1])) := uniqueIdxTwo
        have : Unique (Idx (slotSl3 (![-1, 1] - rootDatumSl3.simpleRoot 1))) := uniqueIdxNegTwo
        exact isIso_rho_naturalData_row c 1 _ rfl isEmpty_idx_one
    · obtain rfl : l = ![0, -1] := funext fun i => by fin_cases i <;> simp [h.1, h.2]
      fin_cases s
      · exact isIso_rho_naturalData_zero c 0 _ rfl isEmpty_idx_one isEmpty_idx_one
      · have : Unique (Idx (slotSl3 ![0, -1])) := uniqueIdxNegTwo
        have : Unique (Idx (slotSl3 (![0, -1] + rootDatumSl3.simpleRoot 1))) := uniqueIdxTwo
        exact isIso_rho_naturalData_column c 1 _ rfl isEmpty_idx_one
  isIso_sigma s t hst {μ l ρ ρ'} h₁ h₂ h₃ h :=
    isIso_of_isZero _ (isZero_f_comp_e hst h₁ h₂) (isZero_e_comp_f hst h h₃)

/-- Conversely the quadratic relation on `E₂` followed by `E₁`, from the lowest weight to the
highest, forces `Q₂₁` to vanish on the two dots. -/
theorem eq_of_isTwoRepresentation_naturalData {c : Fin 2 → ℤ}
    (h : (naturalData c).IsTwoRepresentation qMatrixSl3) : c 0 = 2 * c 1 := by
  have hq := h.quadratic 1 0 (μ := ![0, -1]) rfl rfl rfl (add_right_comm _ _ _)
  have h1 : evalTwo (qMatrixSl3 1 0)
      (scale (k := ℚ) (slotSl3 ![0, -1]) (slotSl3 (![0, -1] + rootDatumSl3.simpleRoot 1))
        (fun _ _ => c 1) ▷ spreadHom (slotSl3 (![0, -1] + rootDatumSl3.simpleRoot 1))
          (slotSl3 (![0, -1] + rootDatumSl3.simpleRoot 0 + rootDatumSl3.simpleRoot 1)))
      (spreadHom (slotSl3 ![0, -1]) (slotSl3 (![0, -1] + rootDatumSl3.simpleRoot 1)) ◁
        scale (slotSl3 (![0, -1] + rootDatumSl3.simpleRoot 1))
          (slotSl3 (![0, -1] + rootDatumSl3.simpleRoot 0 + rootDatumSl3.simpleRoot 1))
          fun _ _ => c 0) = 0 :=
    hq.symm.trans zero_comp
  rw [scale_const_whiskerRight, whiskerLeft_scale_const] at h1
  have h2 := (evalTwo_smul_id _ _ _).symm.trans h1
  have h3 : MvPolynomial.eval ![(c 1 : ℚ), (c 0 : ℚ)] (qMatrixSl3 1 0) = (c 0 : ℚ) - 2 * c 1 := by
    simp [qMatrixSl3]
  rw [h3] at h2
  have h4 : (c 0 : ℚ) - 2 * c 1 = 0 :=
    (smul_eq_zero.mp h2).resolve_right (id_spreadHom_comp_ne_zero (k := ℚ)
      ⟨(true, true), by decide⟩ ⟨(true, true), by decide⟩ ⟨(false, false), by decide⟩)
  have h5 : (c 0 : ℚ) = 2 * c 1 := by linarith
  exact_mod_cast h5

/-- The data `naturalData c` form a 2-representation of `sl₃` exactly when `c 0 = 2 * c 1`:
the dots `x₁ = c 0` and `x₂ = c 1` have to be a zero of `Q₁₂ = u - 2 v`, in this order. -/
theorem isTwoRepresentation_naturalData_iff (c : Fin 2 → ℤ) :
    (naturalData c).IsTwoRepresentation qMatrixSl3 ↔ c 0 = 2 * c 1 :=
  ⟨eq_of_isTwoRepresentation_naturalData, isTwoRepresentation_naturalData⟩

end SlThree

section DividedDifference

variable {k 𝒞 : Type*} [CommRing k] [Category 𝒞] [Preadditive 𝒞] [Linear k 𝒞] {g : 𝒞}
  (p : MvPolynomial (Fin 2) k) {y₁ y₂ y₃ : End g}

/-- The divided difference in the first variable: multiplied by `y₁ - y₃` it is
`p(y₁, y₂) - p(y₃, y₂)`, for commuting endomorphisms. -/
theorem sub_mul_evalDividedDifference (h₁₃ : Commute y₁ y₃) (h₂₃ : Commute y₂ y₃) :
    (y₁ - y₃) * evalDividedDifference p y₁ y₂ y₃ = evalTwo p y₁ y₂ - evalTwo p y₃ y₂ := by
  simp only [evalDividedDifference, evalTwo, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← smul_sub, ← sub_mul, ← h₁₃.mul_geom_sum₂, ← Finset.sum_range_reflect, Finset.mul_sum,
    Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun c hc => ?_
  have : m 0 - 1 - (m 0 - 1 - c) = c := by have := Finset.mem_range.1 hc; omega
  rw [this, mul_smul_comm, mul_assoc, mul_assoc, mul_assoc, (h₂₃.pow_pow (m 1) _).eq]

/-- The divided difference is symmetric in `y₁` and `y₃`. -/
theorem evalDividedDifference_comm (h₁₂ : Commute y₁ y₂) (h₁₃ : Commute y₁ y₃)
    (h₂₃ : Commute y₂ y₃) :
    evalDividedDifference p y₁ y₂ y₃ = evalDividedDifference p y₃ y₂ y₁ := by
  simp only [evalDividedDifference]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun c hc => ?_
  have : m 0 - 1 - (m 0 - 1 - c) = c := by have := Finset.mem_range.1 hc; omega
  rw [this, (h₁₂.pow_pow c (m 1)).eq, mul_assoc, (h₁₃.pow_pow c _).eq, ← mul_assoc,
    (h₂₃.pow_pow (m 1) _).eq]

/-- The divided difference of `a u + b v` is `a`, whatever the three endomorphisms are. -/
theorem evalDividedDifference_linear (a b : k) :
    evalDividedDifference (MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b * MvPolynomial.X 1)
      y₁ y₂ y₃ = a • (1 : End g) := by
  classical
  rw [evalDividedDifference, Finset.sum_subset
    (s₂ := {Finsupp.single 0 1, Finsupp.single 1 1})]
  · rw [Finset.sum_pair (by simp [Finsupp.single_left_inj (one_ne_zero (α := ℕ))])]
    simp [MvPolynomial.coeff_X, MvPolynomial.coeff_C_mul,
      Finsupp.single_left_inj (one_ne_zero (α := ℕ))]
  · intro e he
    simp [MvPolynomial.coeff_X, MvPolynomial.coeff_C_mul] at he
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra hne
    push Not at hne
    simp [Ne.symm hne.1, Ne.symm hne.2] at he
  · intro m _ hm
    simp only [MvPolynomial.notMem_support_iff] at hm
    simp [hm]

end DividedDifference

section Braid

variable {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)]

variable {I X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {C : Matrix I I ℤ}
  {D : C.RootDatum X Y} {k : Type*} [CommRing k] {Q : ParameterMatrix C k}
  [∀ a b : B, Linear k (a ⟶ b)] {V : GeneratingData D B}

omit [∀ a b : B, Preadditive (a ⟶ b)] in
/-- Dots on different factors of a composite commute, by the interchange law. -/
theorem commute_whiskerLeft_whiskerRight {a b c : B} {f : a ⟶ b} {g : b ⟶ c} (η : End f)
    (θ : End g) :
    Commute (S := End (f ≫ g)) (f ◁ θ) (η ▷ g) :=
  (whisker_exchange η θ).symm

/-- In a 2-representation with `Q_st = a u + b v` the two sides of the cubic relation for
`E_s E_t E_s` differ by `a` times the identity, with this sign. -/
theorem braidDiff_self_eq_smul_id (h : V.IsTwoRepresentation Q) (s t : I) (μ : X) (a b : k)
    (hQ : Q s t = MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b * MvPolynomial.X 1) :
    V.braidDiff s t s μ = a • 𝟙 _ := by
  rw [h.braid_self, hQ]
  exact evalDividedDifference_linear a b

/-- The cubic relation does not depend on which of the outer dots is taken first. -/
theorem braid_self_comm (h : V.IsTwoRepresentation Q) (s t : I) (μ : X) :
    V.braidDiff s t s μ = evalDividedDifference (Q s t)
      (V.x s (rfl : μ + D.simpleRoot s = _) ▷ _)
      (V.e s (rfl : μ + D.simpleRoot s = _) ◁ (V.x t rfl ▷ V.e s rfl))
      (V.e s (rfl : μ + D.simpleRoot s = _) ◁ V.e t rfl ◁ V.x s rfl) := by
  rw [h.braid_self]
  refine evalDividedDifference_comm _ ?_ ?_ ?_
  · exact ((congrArg (_ ◁ ·) (whisker_exchange (V.x t rfl) (V.x s rfl))).symm.trans
      (whiskerLeft_comp _ _ _)).symm.trans (whiskerLeft_comp _ _ _) |>.symm
  · exact commute_whiskerLeft_whiskerRight _ _
  · exact commute_whiskerLeft_whiskerRight _ _

end Braid

section MixedCrossingsModel

open SubsetModel


/-- The projection of a double spread over the weight `0` on the paths through the subset `{1}`. -/
noncomputable def throughFirst :
    spreadHom (k := ℚ) 0 0 ≫ spreadHom 0 0 ⟶ spreadHom 0 0 ≫ spreadHom 0 0 :=
  kern 0 0 0 0 fun _ t s _ => if t = s ∧ s.1 then 1 else 0

/-- Data of `sl₃` with the same two-dimensional category in every weight: the crossing of two
different colours is the identity and not zero, that of a colour with itself is `throughFirst`. -/
noncomputable def mixedData : GeneratingData rootDatumSl3 (FamB ℚ) where
  obj _ := ob ℚ 0
  e _ {_ _} _ := spreadHom 0 0
  f _ {_ _} _ := spreadHom 0 0
  x _ {_ _} _ := 𝟙 _
  tau s t {_ _ _ _} _ _ _ _ := if s = t then throughFirst else 𝟙 _
  adj _ {_ _} _ := adjK 0 0

/-- The crossing of two different colours in `mixedData` is not zero. -/
theorem tau_mixedData_ne_zero {s t : Fin 2} (hst : s ≠ t) (μ : Fin 2 → ℤ) :
    mixedData.tau s t (μ := μ) rfl rfl rfl (add_right_comm _ _ _) ≠ 0 := by
  change (if s = t then throughFirst else 𝟙 _) ≠ 0
  rw [if_neg hst]
  exact id_spreadHom_comp_ne_zero (k := ℚ) (l := (⟨(true, false), rfl⟩ : Idx 0))
    (s := ⟨(true, false), rfl⟩) (i := ⟨(true, false), rfl⟩)

/-- The two sides of the cubic relation for `s = u ≠ t`, with their sign, in `mixedData`: the side
that starts with `E_u ◁ τ_{st}` crosses the equal colours on the first pair of factors, the other
one on the last pair. -/
theorem braidDiff_mixedData (μ : Fin 2 → ℤ) :
    mixedData.braidDiff 0 1 0 μ =
      (α_ (spreadHom (k := ℚ) 0 0) (spreadHom 0 0) (spreadHom 0 0)).inv ≫
          (throughFirst ▷ spreadHom 0 0) ≫ (α_ _ _ _).hom -
        spreadHom 0 0 ◁ throughFirst := by
  refine hom_ext fun M l => ?_
  simp [GeneratingData.braidDiff, mixedData, bicategoricalComp]
  rfl

end MixedCrossingsModel

end RepresentationSanity

end TwoKacMoody
