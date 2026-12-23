import Canon.RepresentationTheory.Hecke.KazhdanLusztig.Parabolic
import Canon.Lemmas.ComplementaryLemmas.Hecke.ParabolicBar

noncomputable section

open LaurentPolynomial

namespace CoxeterSystem.ParabolicSanity

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

theorem length_le_of_bruhatLE {u w : W} (h : cs.BruhatLE u w) : cs.length u ≤ cs.length w := by
  induction h with
  | refl => exact le_rfl
  | tail _ hbc ih => obtain ⟨_, _, _, hlt⟩ := hbc; exact ih.trans hlt.le

theorem length_lt_of_bruhatLE {u w : W} (h : cs.BruhatLE u w) (hne : u ≠ w) :
    cs.length u < cs.length w := by
  induction h with
  | refl => exact absurd rfl hne
  | tail hab hbc _ =>
    obtain ⟨_, _, _, hlt⟩ := hbc; exact (length_le_of_bruhatLE cs hab).trans_lt hlt

theorem simple_ne_one (i : B) : cs.simple i ≠ 1 := fun h ↦ by
  simpa [h] using cs.length_simple i

theorem bruhatLE_one_iff {y : W} : cs.BruhatLE y 1 ↔ y = 1 :=
  ⟨fun h ↦ by_contra fun hne ↦ by simpa using length_lt_of_bruhatLE cs h hne,
    fun h ↦ h ▸ Relation.ReflTransGen.refl⟩

theorem bruhatLE_one_simple (i : B) : cs.BruhatLE 1 (cs.simple i) :=
  Relation.ReflTransGen.single ⟨cs.simple i, cs.isReflection_simple i, (one_mul _).symm, by simp⟩

theorem interval_one_simple (i : B) :
    {y | cs.BruhatLE 1 y ∧ 1 ≠ y ∧ cs.BruhatLE y (cs.simple i)} = {cs.simple i} := by
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨-, hy, hys⟩
    by_contra hne
    have := length_lt_of_bruhatLE cs hys hne
    rw [length_simple, Nat.lt_one_iff, length_eq_zero_iff] at this
    exact hy this.symm
  · rintro rfl
    exact ⟨bruhatLE_one_simple cs i, (simple_ne_one cs i).symm, Relation.ReflTransGen.refl⟩

theorem coeff_T (m n : ℤ) : (T m : ℤ[T;T⁻¹]).coeff n = if m = n then 1 else 0 := by
  rw [T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

theorem heckeBarStandard_one (L : B → ℤ) (hL : ∀ i j, Odd (M i j) → L i = L j) :
    cs.heckeBarStandard L hL 1 = Finsupp.single 1 1 := by
  obtain ⟨hred, hprod⟩ := Classical.choose_spec (cs.exists_isReduced (1 : W))
  unfold heckeBarStandard
  generalize Classical.choose (cs.exists_isReduced (1 : W)) = ω at hred hprod ⊢
  rw [IsReduced, ← hprod, length_one] at hred
  rw [List.eq_nil_of_length_eq_zero hred.symm]
  simp

theorem iwahoriHeckeStandard_one {R : Type*} [CommRing R] (p : M.HeckeParameters R) :
    cs.iwahoriHeckeStandard p 1 = 1 := by
  obtain ⟨hred, hprod⟩ := Classical.choose_spec (cs.exists_isReduced (1 : W))
  unfold iwahoriHeckeStandard iwahoriHeckeWord
  generalize Classical.choose (cs.exists_isReduced (1 : W)) = ω at hred hprod ⊢
  rw [IsReduced, ← hprod, length_one] at hred
  rw [List.eq_nil_of_length_eq_zero hred.symm]
  simp

variable (c : ℤ)

theorem heckeBarStandard_simple (i : B) :
    cs.heckeBarStandard (fun _ ↦ c) (fun _ _ _ ↦ rfl) (cs.simple i) =
      Finsupp.single (cs.simple i) (1 : ℤ[T;T⁻¹]) -
        (T c - T (-c) : ℤ[T;T⁻¹]) • Finsupp.single 1 (1 : ℤ[T;T⁻¹]) := by
  obtain ⟨hred, hprod⟩ := Classical.choose_spec (cs.exists_isReduced (cs.simple i))
  unfold heckeBarStandard
  generalize Classical.choose (cs.exists_isReduced (cs.simple i)) = ω at hred hprod ⊢
  have hlen : ω.length = 1 := by rw [IsReduced, ← hprod, length_simple] at hred; exact hred.symm
  obtain ⟨j, rfl⟩ := List.length_eq_one_iff.mp hlen
  rw [wordProd_singleton] at hprod
  simp [hprod, iwahoriHeckeOperator, cs.not_isLeftDescent_one]

theorem heckeBarCoeff_one_simple (i : B) :
    cs.heckeBarCoeff (fun _ ↦ c) (fun _ _ _ ↦ rfl) 1 (cs.simple i) = T (-c) - T c := by
  rw [heckeBarCoeff, heckeBarStandard_simple]
  simp [simple_ne_one]

theorem klPolynomial_self (L : B → ℤ) (hL : ∀ i j, Odd (M i j) → L i = L j) (w : W) :
    cs.klPolynomial L hL w w = 1 := by
  simp [klPolynomial, klPolynomialAux]

theorem klPolynomial_one_simple (hc : 0 < c) (i : B) :
    cs.klPolynomial (fun _ ↦ c) (fun _ _ _ ↦ rfl) 1 (cs.simple i) = T (-c) := by
  rw [klPolynomial, length_simple, length_one, Nat.sub_zero, klPolynomialAux,
    if_neg (simple_ne_one cs i).symm, interval_one_simple, finsum_mem_singleton,
    heckeBarCoeff_one_simple]
  ext n
  simp only [klPolynomialAux, if_pos, mul_one, AddMonoidAlgebra.coeff_neg, Finsupp.coe_neg,
    Pi.neg_apply, Finsupp.filter_apply, AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply,
    coeff_T, invert_T, neg_neg, map_sub]
  split_ifs <;> omega

theorem length_simple_mul_simple {i j : B} (hij : cs.simple i ≠ cs.simple j) :
    cs.length (cs.simple i * cs.simple j) = 2 := by
  rcases cs.length_simple_mul (cs.simple j) i with h | h
  · rw [h, length_simple]
  · rw [length_simple, Nat.add_eq_right, length_eq_zero_iff, mul_eq_one_iff_eq_inv,
      inv_simple] at h
    exact absurd h hij

theorem parabolicSubgroup_empty_kl : cs.parabolicSubgroup ∅ = ⊥ := by
  rw [parabolicSubgroup, Set.image_empty, Subgroup.closure_empty]

theorem minRightCosetReps_empty_kl : cs.minRightCosetReps ∅ = Set.univ :=
  Set.eq_univ_of_forall fun _ u hu ↦ by
    rw [parabolicSubgroup_empty_kl, Subgroup.mem_bot] at hu
    rw [hu, one_mul]

theorem mem_parabolicSubgroup_singleton_kl (i : B) {x : W} :
    x ∈ cs.parabolicSubgroup {i} ↔ x = 1 ∨ x = cs.simple i := by
  constructor
  · intro hx
    unfold parabolicSubgroup at hx
    induction hx using Subgroup.closure_induction with
    | mem y hy => obtain ⟨j, rfl, rfl⟩ := hy; exact Or.inr rfl
    | one => exact Or.inl rfl
    | mul y z _ _ hy hz =>
      rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;> simp [cs.simple_mul_simple_self]
    | inv y _ hy => rcases hy with rfl | rfl <;> simp [cs.inv_simple]
  · rintro (rfl | rfl)
    · exact (cs.parabolicSubgroup {i}).one_mem
    · exact Subgroup.subset_closure ⟨i, rfl, rfl⟩

theorem coe_parabolicSubgroup_singleton (i : B) :
    (cs.parabolicSubgroup {i} : Set W) = {1, cs.simple i} := by
  ext x
  simp only [SetLike.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact mem_parabolicSubgroup_singleton_kl cs i

instance finite_parabolicSubgroup_empty : Finite (cs.parabolicSubgroup ∅) :=
  Set.Finite.to_subtype (s := (cs.parabolicSubgroup ∅ : Set W))
    (by rw [parabolicSubgroup_empty_kl, Subgroup.coe_bot]; exact Set.finite_singleton 1)

instance finite_parabolicSubgroup_singleton (i : B) : Finite (cs.parabolicSubgroup {i}) :=
  Set.Finite.to_subtype (s := (cs.parabolicSubgroup {i} : Set W))
    (by rw [coe_parabolicSubgroup_singleton]; exact Set.toFinite _)

/-- The Coxeter matrix on the empty index set. -/
def emptyMatrix : CoxeterMatrix (∅ : Set B) where
  M := 0
  isSymm := Matrix.isSymm_zero
  diagonal i := absurd i.2 (Set.notMem_empty _)
  off_diagonal i := absurd i.2 (Set.notMem_empty _)

/-- The Coxeter system `(W_∅, ∅)`, both groups being trivial. -/
def emptyParabolic : cs.ParabolicCoxeterSystem ∅ :=
  haveI : IsEmpty (∅ : Set B) := ⟨fun i ↦ Set.notMem_empty _ i.2⟩
  haveI : Unique (cs.parabolicSubgroup ∅) :=
    { default := 1
      uniq := fun x ↦ by
        have key : ∀ y : W, y ∈ cs.parabolicSubgroup ∅ → y = 1 := fun y hy ↦ by
          rwa [parabolicSubgroup_empty_kl, Subgroup.mem_bot] at hy
        exact Subtype.ext (key _ x.2) }
  haveI : Unique (emptyMatrix (B := B)).Group :=
    { default := 1
      uniq := fun x ↦ by
        obtain ⟨z, rfl⟩ := PresentedGroup.mk_surjective _ x
        rw [Subsingleton.elim z 1, map_one]
        rfl }
  { matrix := emptyMatrix
    matrix_apply := fun i ↦ absurd i.2 (Set.notMem_empty _)
    system := ⟨MulEquiv.ofUnique⟩
    simple_apply := fun i ↦ absurd i.2 (Set.notMem_empty _) }

/-- The restriction `M|_I` of a Coxeter matrix to `I ⊆ B`. -/
def restrictMatrix (I : Set B) : CoxeterMatrix I where
  M := Matrix.of fun i j ↦ M i j
  isSymm := Matrix.IsSymm.ext fun i j ↦ M.symmetric j i
  diagonal i := M.diagonal i
  off_diagonal i j h := M.off_diagonal i j fun h' ↦ h (Subtype.ext h')

/-- The ambient simple reflections `s_j`, `j ∈ I`, as elements of `W_I`. -/
def parabolicSimple (I : Set B) (j : I) : cs.parabolicSubgroup I :=
  ⟨cs.simple j, Subgroup.subset_closure ⟨j, j.2, rfl⟩⟩

theorem isLiftable_parabolicSimple (I : Set B) :
    (restrictMatrix (M := M) I).IsLiftable (parabolicSimple cs I) := fun i j ↦
  Subtype.ext (by simp [parabolicSimple, restrictMatrix, cs.simple_mul_simple_pow])

/-- The presentation map from the Coxeter group of `M|_I` to `W_I`, `s_j ↦ s_j`. -/
def parabolicLift (I : Set B) : (restrictMatrix (M := M) I).Group →* cs.parabolicSubgroup I :=
  (restrictMatrix I).toCoxeterSystem.lift ⟨_, isLiftable_parabolicSimple cs I⟩

theorem parabolicLift_simple (I : Set B) (j : I) :
    parabolicLift cs I ((restrictMatrix I).simple j) = parabolicSimple cs I j :=
  (restrictMatrix I).toCoxeterSystem.lift_apply_simple (isLiftable_parabolicSimple cs I) j

/-- For `I = {i}` the presentation map is bijective: its source is `{1, s}` (generated by an
involution), it is onto `W_{i} = {1, s_i}`, and `s_i ≠ 1`. -/
theorem parabolicLift_bijective_singleton (i : B) : Function.Bijective (parabolicLift cs {i}) := by
  set M' := restrictMatrix (M := M) {i}
  let a : ({i} : Set B) := ⟨i, rfl⟩
  have hsub : ∀ j : ({i} : Set B), j = a := fun j ↦ Subtype.ext j.2
  refine ⟨(injective_iff_map_eq_one _).mpr fun g hg ↦ ?_, fun x ↦ ?_⟩
  · have key : g = 1 ∨ g = M'.simple a := by
      refine M'.toCoxeterSystem.simple_induction (p := fun g ↦ g = 1 ∨ g = M'.simple a) g
        (fun j ↦ Or.inr (by rw [hsub j]; rfl)) (Or.inl rfl) fun w w' hw hw' ↦ ?_
      rcases hw with rfl | rfl <;> rcases hw' with rfl | rfl <;>
        simp [← CoxeterMatrix.toCoxeterSystem_simple, CoxeterSystem.simple_mul_simple_self]
    rcases key with rfl | rfl
    · rfl
    · rw [parabolicLift_simple] at hg
      exact absurd (congrArg Subtype.val hg) (simple_ne_one cs i)
  · rcases (mem_parabolicSubgroup_singleton_kl cs i).mp x.2 with h | h
    · exact ⟨1, Subtype.ext (by simp [h])⟩
    · exact ⟨M'.simple a, by rw [parabolicLift_simple]; exact Subtype.ext h.symm⟩

/-- The rank-one parabolic `(W_{s_i}, {s_i})` of any Coxeter system (type `A₁`,
`W_{s_i} = {1, s_i}`), its Coxeter group presented and identified with `W_{s_i}`. -/
def singletonParabolic (i : B) : cs.ParabolicCoxeterSystem {i} where
  matrix := restrictMatrix {i}
  matrix_apply _ _ := rfl
  system := ⟨(MulEquiv.ofBijective _ (parabolicLift_bijective_singleton cs i)).symm⟩
  simple_apply j := by
    change ((MulEquiv.ofBijective _ (parabolicLift_bijective_singleton cs i))
      ((restrictMatrix {i}).simple j) : W) = _
    rw [MulEquiv.ofBijective_apply, parabolicLift_simple]
    rfl

/-- The parabolic Coxeter system `(W_I, I)` of `W = S₃` (type `A₂`, simple reflections `s₀, s₁`,
`m(s₀, s₁) = 3`) at `I = {s₁} ⊊ S`: `W_I = {1, s₁} ≅ S₂`, of type `A₁` (Lusztig, *Hecke algebras
with unequal parameters*, §9.9, p. 41).
Catalogue: rt-def-restriction-hecke-algebra-invariants-parabolic-subgroup. -/
def typeA2Parabolic :
    (CoxeterMatrix.A 2).toCoxeterSystem.ParabolicCoxeterSystem ({1} : Set (Fin 2)) :=
  singletonParabolic _ 1

/-- The model is not the degenerate one: its simple reflection is `s₁ ≠ 1` in `S₃`. -/
theorem typeA2Parabolic_simple_ne_one :
    ((typeA2Parabolic.system.simple ⟨1, rfl⟩ : _) : (CoxeterMatrix.A 2).Group) ≠ 1 := by
  rw [typeA2Parabolic.simple_apply]
  exact simple_ne_one _ 1

/-- `1 ∈ W^I`: the identity is the minimal representative of `W_I`.
Catalogue: rt-not-notation-sets-minimal-coset-representatives-iw-w-i. -/
theorem one_mem_minLeftCosetReps (I : Set B) : (1 : W) ∈ cs.minLeftCosetReps I :=
  fun u _ ↦ by rw [length_one]; exact Nat.zero_le _

/-- For `i ∈ I`, `s_i ∉ W^I` (`s_i · s_i = 1` is shorter).
Catalogue: rt-not-notation-sets-minimal-coset-representatives-iw-w-i. -/
theorem simple_not_mem_minLeftCosetReps {I : Set B} {i : B} (hi : i ∈ I) :
    cs.simple i ∉ cs.minLeftCosetReps I := fun h ↦ by
  have := h (cs.simple i) (Subgroup.subset_closure ⟨i, hi, rfl⟩)
  rw [cs.simple_mul_simple_self, length_one, length_simple] at this
  omega

/-- `W^I = (ᴵW)⁻¹`: `w` is minimal in `w W_I` iff `w⁻¹` is minimal in `W_I w⁻¹`.
Catalogue: rt-not-notation-sets-minimal-coset-representatives-iw-w-i. -/
theorem mem_minLeftCosetReps_iff_inv (I : Set B) (w : W) :
    w ∈ cs.minLeftCosetReps I ↔ w⁻¹ ∈ cs.minRightCosetReps I := by
  constructor
  · intro h u hu
    have := h u⁻¹ (inv_mem hu)
    rw [← cs.length_inv w, ← cs.length_inv (w * u⁻¹), mul_inv_rev, inv_inv] at this
    exact this
  · intro h u hu
    have := h u⁻¹ (inv_mem hu)
    rw [cs.length_inv, ← mul_inv_rev, cs.length_inv] at this
    exact this

/-- `ᴵW_J ⊆ W_J`.
Catalogue: rt-not-notation-sets-minimal-coset-representatives-iw-w-i. -/
theorem relMinRightCosetReps_subset (I J : Set B) :
    cs.relMinRightCosetReps I J ⊆ (cs.parabolicSubgroup J : Set W) := fun _ h ↦ h.1

/-- `^∅W_J = W_J`.
Catalogue: rt-not-notation-sets-minimal-coset-representatives-iw-w-i. -/
theorem relMinRightCosetReps_empty (J : Set B) :
    cs.relMinRightCosetReps ∅ J = (cs.parabolicSubgroup J : Set W) := by
  rw [relMinRightCosetReps, minRightCosetReps_empty_kl, Set.inter_univ]

/-- `W_J^I = (ᴵW_J)⁻¹`.
Catalogue: rt-not-notation-sets-minimal-coset-representatives-iw-w-i. -/
theorem mem_relMinLeftCosetReps_iff_inv (I J : Set B) (w : W) :
    w ∈ cs.relMinLeftCosetReps I J ↔ w⁻¹ ∈ cs.relMinRightCosetReps I J := by
  rw [relMinLeftCosetReps, relMinRightCosetReps, Set.mem_inter_iff, Set.mem_inter_iff,
    mem_minLeftCosetReps_iff_inv, SetLike.mem_coe, SetLike.mem_coe, inv_mem_iff]

section Invariants

variable {k R : Type*} [CommSemiring k] [Semiring R] [Algebra k R]

/-- `E(∅) = E`: nothing is imposed by the trivial parabolic subgroup.
Catalogue: rt-def-subalgebras-e-s-e-fixed-parabolic-subgroup-w-i. -/
theorem parabolicInvariants_empty (E : Subalgebra k (W → R)) :
    cs.parabolicInvariants E ∅ = E := by
  refine le_antisymm inf_le_left (le_inf le_rfl fun ξ _ ↦ ?_)
  show ∀ w, ∀ u ∈ cs.parabolicSubgroup ∅, ξ (w * u) = ξ w
  intro w u hu
  rw [parabolicSubgroup_empty_kl, Subgroup.mem_bot] at hu
  rw [hu, mul_one]

/-- A function on `W/W_I` (cosets `w W_I`) pulls back to an element of `(W → R)(I)`.
Catalogue: rt-def-subalgebras-e-s-e-fixed-parabolic-subgroup-w-i. -/
theorem comp_mk_mem_parabolicInvariants (I : Set B) (f : W ⧸ cs.parabolicSubgroup I → R) :
    f ∘ QuotientGroup.mk ∈ cs.parabolicInvariants (⊤ : Subalgebra k (W → R)) I :=
  Algebra.mem_inf.mpr ⟨Algebra.mem_top, fun w _ hu ↦ by
    simp only [Function.comp_apply, QuotientGroup.mk_mul_of_mem w hu]⟩

/-- For `i ∈ I`, the indicator `δ_1` of `1 ∈ W` is not `W_I`-invariant.
Catalogue: rt-def-subalgebras-e-s-e-fixed-parabolic-subgroup-w-i. -/
theorem single_one_not_mem_parabolicInvariants [DecidableEq W] {I : Set B} {i : B} (hi : i ∈ I) :
    Pi.single (1 : W) (1 : ℤ) ∉ cs.parabolicInvariants (⊤ : Subalgebra ℤ (W → ℤ)) I := fun h ↦ by
  have := (Algebra.mem_inf.mp h).2 1 (cs.simple i) (Subgroup.subset_closure ⟨i, hi, rfl⟩)
  rw [one_mul, Pi.single_eq_same, Pi.single_eq_of_ne (simple_ne_one cs i)] at this
  exact zero_ne_one this

end Invariants

/-- `H_∅ = A` (the subalgebra `⊥ = A · 1`).
Catalogue: rt-def-restriction-hecke-algebra-invariants-parabolic-subgroup. -/
theorem iwahoriHeckeParabolic_empty {R : Type*} [CommRing R] (p : M.HeckeParameters R) :
    cs.iwahoriHeckeParabolic p ∅ = ⊥ := by
  rw [iwahoriHeckeParabolic, Set.image_empty, Algebra.adjoin_empty]

/-- `T_s ∈ H_I` for `s ∈ I`.
Catalogue: rt-def-restriction-hecke-algebra-invariants-parabolic-subgroup. -/
theorem iwahoriHeckeGenerator_mem {R : Type*} [CommRing R] (p : M.HeckeParameters R) {I : Set B}
    {i : B} (hi : i ∈ I) : cs.iwahoriHeckeGenerator p i ∈ cs.iwahoriHeckeParabolic p I :=
  Algebra.subset_adjoin ⟨i, hi, rfl⟩

/-- `(W_∅, ∅)` is a Coxeter system compatible with `(W, S)`: the carrier is inhabited.
Catalogue: rt-def-restriction-hecke-algebra-invariants-parabolic-subgroup. -/
theorem nonempty_parabolicCoxeterSystem_empty : Nonempty (cs.ParabolicCoxeterSystem ∅) :=
  ⟨emptyParabolic cs⟩

/-- The simple reflections of `(W_I, I)` have length `1` in `W`.
Catalogue: rt-def-restriction-hecke-algebra-invariants-parabolic-subgroup. -/
theorem length_coe_simple {I : Set B} (P : cs.ParabolicCoxeterSystem I) (i : I) :
    cs.length (P.system.simple i : W) = 1 := by
  rw [P.simple_apply, length_simple]

/-- `r̄^I_{1,1} = 1`.
Catalogue: rt-def-restriction-hecke-algebra-invariants-parabolic-subgroup. -/
theorem parabolic_heckeBarCoeff_one_one {I : Set B} (P : cs.ParabolicCoxeterSystem I)
    (L : B → ℤ) (hL : ∀ i j, Odd (M i j) → L i = L j) : P.heckeBarCoeff L hL 1 1 = 1 := by
  rw [ParabolicCoxeterSystem.heckeBarCoeff, CoxeterSystem.heckeBarCoeff, heckeBarStandard_one]
  simp

/-- `r̄^I_{1,s} = v^{-c} − v^c` for `s ∈ I` and the constant weight `c`.
Catalogue: rt-def-restriction-hecke-algebra-invariants-parabolic-subgroup. -/
theorem parabolic_heckeBarCoeff_one_simple {I : Set B} (P : cs.ParabolicCoxeterSystem I) (i : I) :
    P.heckeBarCoeff (fun _ ↦ c) (fun _ _ _ ↦ rfl) 1 (P.system.simple i) = T (-c) - T c :=
  heckeBarCoeff_one_simple P.system c i

/-- `r^I_{1,s} = v^c − v^{-c}` for `s ∈ I` and the constant weight `c`.
Catalogue: rt-def-restriction-hecke-algebra-invariants-parabolic-subgroup. -/
theorem parabolic_heckeRCoeff_one_simple {I : Set B} (P : cs.ParabolicCoxeterSystem I) (i : I) :
    ComplementaryLemmas.ParabolicCoxeterSystem.heckeRCoeff P (fun _ ↦ c) (fun _ _ _ ↦ rfl) 1
      (P.system.simple i) = T c - T (-c) := by
  rw [ComplementaryLemmas.ParabolicCoxeterSystem.heckeRCoeff, heckeRCoeff, heckeBarCoeff_one_simple,
    map_sub, invert_T, invert_T, neg_neg]

/-- Lemma 9.10 (b) for `z = 1`: `r^I_{x,y} = r_{x,y}` for `x, y ∈ W_I`.
See more: Lusztig, *Hecke algebras with unequal parameters*, Lemma 9.10, p. 41.
Catalogue: rt-def-restriction-hecke-algebra-invariants-parabolic-subgroup. -/
theorem parabolic_heckeRCoeff_eq {I : Set B} (P : cs.ParabolicCoxeterSystem I)
    (L : B → ℤ) (hL : ∀ i j, Odd (M i j) → L i = L j) (x y : cs.parabolicSubgroup I) :
    ComplementaryLemmas.ParabolicCoxeterSystem.heckeRCoeff P L hL x y = cs.heckeRCoeff L hL x y :=
  congrArg invert (ComplementaryLemmas.Hecke.heckeBarCoeff_coe L hL P x y)

/-- `p^I_{1,1} = 1`.
Catalogue: rt-def-restriction-hecke-algebra-invariants-parabolic-subgroup. -/
theorem parabolic_klPolynomial_one_one {I : Set B} (P : cs.ParabolicCoxeterSystem I)
    (L : B → ℤ) (hL : ∀ i j, Odd (M i j) → L i = L j) : P.klPolynomial L hL 1 1 = 1 :=
  klPolynomial_self P.system _ _ 1

/-- `p^I_{1,s} = v^{-c}` for `s ∈ I` and a positive constant weight `c`.
Catalogue: rt-def-restriction-hecke-algebra-invariants-parabolic-subgroup. -/
theorem parabolic_klPolynomial_one_simple {I : Set B} (P : cs.ParabolicCoxeterSystem I)
    (hc : 0 < c) (i : I) :
    P.klPolynomial (fun _ ↦ c) (fun _ _ _ ↦ rfl) 1 (P.system.simple i) = T (-c) :=
  klPolynomial_one_simple P.system c hc i

/-- `c^I_1 = 1`.
Catalogue: rt-def-restriction-hecke-algebra-invariants-parabolic-subgroup. -/
theorem parabolic_klBasis_one {I : Set B} (P : cs.ParabolicCoxeterSystem I) (L : B → ℤ)
    (hL : ∀ i j, Odd (M i j) → L i = L j) : P.klBasis L hL 1 = 1 := by
  have h1 : {x | P.system.BruhatLE x 1} = {1} := Set.ext fun _ ↦ bruhatLE_one_iff P.system
  rw [ParabolicCoxeterSystem.klBasis, h1, finsum_mem_singleton, parabolic_klPolynomial_one_one,
    one_smul, OneMemClass.coe_one, iwahoriHeckeStandard_one]

theorem mk_longestCosetRep (Θ : Set B)
    (C : Quotient (QuotientGroup.rightRel (cs.parabolicSubgroup Θ))) :
    Quotient.mk _ (cs.longestCosetRep Θ C) = C := by
  unfold longestCosetRep
  split_ifs with h
  · exact h.choose_spec.1
  · exact C.out_eq

theorem longestCosetRep_empty (w : W) :
    cs.longestCosetRep ∅ (Quotient.mk _ w) = w := by
  have key : ∀ v : W,
      Quotient.mk (QuotientGroup.rightRel (cs.parabolicSubgroup ∅)) v = Quotient.mk _ w →
        v = w := by
    intro v hv
    have := QuotientGroup.rightRel_apply.mp (Quotient.exact hv)
    rw [parabolicSubgroup_empty_kl, Subgroup.mem_bot, mul_inv_eq_one] at this
    exact this.symm
  unfold longestCosetRep
  split_ifs with h
  · exact key _ h.choose_spec.1
  · exact key _ (Quotient.out_eq _)

theorem longestCosetRep_singleton_one (i : B) :
    cs.longestCosetRep {i} (Quotient.mk _ 1) = cs.simple i := by
  have hmem : ∀ v : W, Quotient.mk (QuotientGroup.rightRel (cs.parabolicSubgroup {i})) v =
      Quotient.mk _ 1 ↔ v = 1 ∨ v = cs.simple i := by
    intro v
    rw [← mem_parabolicSubgroup_singleton_kl]
    constructor
    · intro hv
      have := QuotientGroup.rightRel_apply.mp (Quotient.exact hv)
      rw [one_mul] at this
      exact inv_mem_iff.mp this
    · intro hv
      exact Quotient.sound (QuotientGroup.rightRel_apply.mpr (by rw [one_mul]; exact inv_mem hv))
  have hlen : ∀ v : W, v = 1 ∨ v = cs.simple i → cs.length v ≤ 1 := by
    rintro v (rfl | rfl) <;> simp [length_simple]
  unfold longestCosetRep
  split_ifs with h
  · obtain ⟨hc, hmax⟩ := h.choose_spec
    rcases (hmem _).mp hc with h1 | h1
    · have := hmax (cs.simple i) ((hmem _).mpr (Or.inr rfl))
      rw [h1, length_one, length_simple] at this
      omega
    · exact h1
  · exact absurd ⟨cs.simple i, (hmem _).mpr (Or.inr rfl), fun v hv ↦ by
      rw [length_simple]; exact hlen v ((hmem v).mp hv)⟩ h

/-- For `Θ = ∅` the cosets are points and `δ_{W_∅ w} = δ_w`.
Catalogue: rt-not-element-c-hecke-module-h-attached-right-w-coset. -/
theorem cosetStandardSum_empty (w : W) :
    cs.cosetStandardSum ∅ (Quotient.mk _ w) = Finsupp.single w 1 := by
  have hs : (cs.parabolicSubgroup ∅ : Set W) = {1} := by
    rw [parabolicSubgroup_empty_kl, Subgroup.coe_bot]
  rw [cosetStandardSum, longestCosetRep_empty, hs, finsum_mem_singleton]
  simp

/-- For `Θ = {s}` and `C = W_Θ = {1, s}` (`w_C = s`): `δ_C = δ_s + q δ_1`.
Catalogue: rt-not-element-c-hecke-module-h-attached-right-w-coset. -/
theorem cosetStandardSum_simple (i : B) :
    cs.cosetStandardSum {i} (Quotient.mk _ 1) =
      Finsupp.single (cs.simple i) 1 + (T 1 : ℤ[T;T⁻¹]) • Finsupp.single 1 1 := by
  rw [cosetStandardSum, longestCosetRep_singleton_one, coe_parabolicSubgroup_singleton,
    finsum_mem_pair (simple_ne_one cs i).symm]
  simp [length_simple, cs.simple_mul_simple_self]

/-- `H_∅ = H`: for `Θ = ∅` the `δ_C` are all the `δ_w`.
Catalogue: rt-con-submodule-h-h-spanned-c. -/
theorem cosetSubmodule_empty : cs.cosetSubmodule ∅ = ⊤ := by
  rw [eq_top_iff, ← (Finsupp.basisSingleOne (R := ℤ[T;T⁻¹]) (ι := W)).span_eq, cosetSubmodule]
  refine Submodule.span_mono ?_
  rintro _ ⟨w, rfl⟩
  exact ⟨Quotient.mk _ w, by rw [cosetStandardSum_empty, Finsupp.coe_basisSingleOne]⟩

/-- `δ_s + q δ_1 ∈ H_{s}`.
Catalogue: rt-con-submodule-h-h-spanned-c. -/
theorem simple_add_mem_cosetSubmodule (i : B) :
    Finsupp.single (cs.simple i) 1 + (T 1 : ℤ[T;T⁻¹]) • Finsupp.single 1 1 ∈
      cs.cosetSubmodule {i} :=
  Submodule.subset_span ⟨Quotient.mk _ 1, cosetStandardSum_simple cs i⟩

/-- `δ_1 ∉ H_{s}`: the functional `x ↦ x(1) − q x(s)` vanishes on every `δ_C` (on `C = W_{s}` it
gives `q − q`; the other cosets miss `1` and `s`) but is `1` on `δ_1`.
Catalogue: rt-con-submodule-h-h-spanned-c. -/
theorem single_one_not_mem_cosetSubmodule (i : B) :
    Finsupp.single (1 : W) (1 : ℤ[T;T⁻¹]) ∉ cs.cosetSubmodule {i} := by
  classical
  let φ : (W →₀ ℤ[T;T⁻¹]) →ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹] :=
    Finsupp.lapply 1 - (T 1 : ℤ[T;T⁻¹]) • Finsupp.lapply (cs.simple i)
  have hφ : ∀ x, φ x = x 1 - T 1 * x (cs.simple i) := fun _ ↦ rfl
  have hs1 : cs.simple i ≠ 1 := simple_ne_one cs i
  have hker : cs.cosetSubmodule {i} ≤ LinearMap.ker φ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨C, rfl⟩
    have hw : cs.longestCosetRep {i} C ≠ 1 := fun h ↦ by
      have hC := mk_longestCosetRep cs {i} C
      rw [h] at hC
      subst hC
      exact hs1 (h ▸ (longestCosetRep_singleton_one cs i).symm)
    rw [SetLike.mem_coe, LinearMap.mem_ker, hφ, cosetStandardSum, coe_parabolicSubgroup_singleton,
      finsum_mem_pair hs1.symm]
    generalize cs.longestCosetRep {i} C = w at hw ⊢
    simp only [one_mul, length_one, length_simple, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.single_apply, smul_eq_mul]
    by_cases hws : w = cs.simple i
    · rw [hws, cs.simple_mul_simple_self]
      simp [hs1, hs1.symm]
    · have h1 : cs.simple i * w ≠ 1 := fun h ↦
        hws (by rw [eq_inv_of_mul_eq_one_right h, inv_simple])
      have h2 : cs.simple i * w ≠ cs.simple i := fun h ↦ hw (mul_eq_left.mp h)
      simp [hw, hws, h1, h2]
  intro h
  have := hker h
  rw [LinearMap.mem_ker, hφ, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hs1,
    mul_zero, sub_zero] at this
  exact one_ne_zero this

theorem isLeftDescent_simple (i : B) : cs.IsLeftDescent (cs.simple i) i := by
  simp [IsLeftDescent, cs.simple_mul_simple_self, length_simple]

theorem isRightDescent_simple (i : B) : cs.IsRightDescent (cs.simple i) i := by
  simp [IsRightDescent, cs.simple_mul_simple_self, length_simple]

variable (hc : 0 < c)

/-- `c_s ∈ H_s` (`s · s = 1 < s`).
Catalogue: rt-def-eigenspace-submodules-h-s-sh. -/
theorem klBasis_simple_mem_left (i : B) :
    cs.klBasis (fun _ ↦ c) (fun _ _ _ ↦ rfl) (cs.simple i) ∈
      cs.klLeftDescentSubmodule (fun _ ↦ c) (fun _ _ _ ↦ rfl) i hc :=
  Submodule.subset_span ⟨_, isLeftDescent_simple cs i, rfl⟩

/-- `c_s ∈ ^sH`.
Catalogue: rt-def-eigenspace-submodules-h-s-sh. -/
theorem klBasis_simple_mem_right (i : B) :
    cs.klBasis (fun _ ↦ c) (fun _ _ _ ↦ rfl) (cs.simple i) ∈
      cs.klRightDescentSubmodule (fun _ ↦ c) (fun _ _ _ ↦ rfl) i hc :=
  Submodule.subset_span ⟨_, isRightDescent_simple cs i, rfl⟩

/-- `c_{s_i s_j} ∈ H_{s_i}` (`s_i` is a left, not a right, descent of `s_i s_j`).
Catalogue: rt-def-eigenspace-submodules-h-s-sh. -/
theorem klBasis_simple_mul_simple_mem_left {i j : B} (hij : cs.simple i ≠ cs.simple j) :
    cs.klBasis (fun _ ↦ c) (fun _ _ _ ↦ rfl) (cs.simple i * cs.simple j) ∈
      cs.klLeftDescentSubmodule (fun _ ↦ c) (fun _ _ _ ↦ rfl) i hc := by
  refine Submodule.subset_span ⟨_, ?_, rfl⟩
  show cs.length (cs.simple i * (cs.simple i * cs.simple j)) < _
  rw [length_simple_mul_simple cs hij, ← mul_assoc, cs.simple_mul_simple_self, one_mul,
    length_simple]
  omega

/-- `c_{s_j s_i} ∈ ^{s_i}H` (`s_i` is a right, not a left, descent of `s_j s_i`).
Catalogue: rt-def-eigenspace-submodules-h-s-sh. -/
theorem klBasis_simple_mul_simple_mem_right {i j : B} (hij : cs.simple i ≠ cs.simple j) :
    cs.klBasis (fun _ ↦ c) (fun _ _ _ ↦ rfl) (cs.simple j * cs.simple i) ∈
      cs.klRightDescentSubmodule (fun _ ↦ c) (fun _ _ _ ↦ rfl) i hc := by
  refine Submodule.subset_span ⟨_, ?_, rfl⟩
  show cs.length (cs.simple j * cs.simple i * cs.simple i) < _
  rw [length_simple_mul_simple cs hij.symm, mul_assoc, cs.simple_mul_simple_self, mul_one,
    length_simple]
  omega

/-- `1` is rationally smooth.
Catalogue: rt-def-rationally-smooth-element. -/
theorem isRationallySmooth_one : cs.IsRationallySmooth 1 := by
  intro y hy
  rw [(bruhatLE_one_iff cs).mp hy, klPolynomial_self]
  simp

/-- Every simple reflection is rationally smooth: `h_{1,s} = v`, `h_{s,s} = 1`.
Catalogue: rt-def-rationally-smooth-element. -/
theorem isRationallySmooth_simple (i : B) : cs.IsRationallySmooth (cs.simple i) := by
  intro y hy
  by_cases h : y = cs.simple i
  · subst h
    rw [klPolynomial_self]
    simp
  · have := length_lt_of_bruhatLE cs hy h
    rw [length_simple, Nat.lt_one_iff, length_eq_zero_iff] at this
    subst this
    rw [klPolynomial_one_simple cs 1 one_pos, invert_T, neg_neg, length_simple, length_one]
    simp

end CoxeterSystem.ParabolicSanity

namespace Representation.ParabolicSanity

variable {k G V : Type*} [CommSemiring k] [Monoid G] [AddCommMonoid V] [Module k V]

/-- Twisting by the trivial character does nothing.
Catalogue: rt-con-sign-twisted-module-structure-clean-formula-w-q-l-2-t-w. -/
theorem twistByCharacter_one (ρ : Representation k G V) : ρ.twistByCharacter 1 = ρ := by
  ext g v
  simp [Representation.twistByCharacter]

/-- The twist of the trivial representation on `k` by `ε` is `ε`: `ι₀(g) 1 = ε(g)`.
Catalogue: rt-con-sign-twisted-module-structure-clean-formula-w-q-l-2-t-w. -/
theorem twistByCharacter_trivial_apply (ε : G →* kˣ) (g : G) :
    (Representation.trivial k G k).twistByCharacter ε g 1 = ε g := by
  simp [Representation.twistByCharacter]

end Representation.ParabolicSanity

namespace ParabolicSanity

variable {W X : Type*} [Monoid W] [AddCommGroup X] [DistribMulAction W X]

/-- `μ(1) = μ`.
Catalogue: rt-not-notation. -/
theorem rhoShift_one (p : ℤ) (ρ μ : X) : rhoShift p ρ μ (1 : W) = μ := by
  simp [rhoShift]

/-- Test (AJS §4.8): if `w₀ ρ = −ρ` then `ρ(w₀) = ρ − 2(p − 1)ρ`.
Catalogue: rt-not-notation. -/
theorem rhoShift_of_smul_eq_neg (p : ℤ) (ρ : X) (w : W) (hw : w • ρ = -ρ) :
    rhoShift p ρ ρ w = ρ - (2 * (p - 1)) • ρ := by
  rw [rhoShift, hw]
  module

end ParabolicSanity
