/-
Tests of the highest roots, the Weyl vector, the Coxeter numbers and the lacing number.
-/
import Canon.GroupTheory.Coxeter.Bruhat
import Canon.RootSystem.Highest
import Canon.Lemmas.ComplementaryLemmas.CartanDatum.DualCoxeterTable
import Canon.Lemmas.FurtherNotions.MathlibLinks.CartanRootSystem
import Canon.Lemmas.RootSystem.Highest
import Canon.Lemmas.RootSystem.HighestExists
import Canon.Lemmas.RootSystem.HighestLong
import Canon.Lemmas.RootSystem.HighestRootUnique
import Canon.Lemmas.RootSystem.PositiveRoots
import Canon.RootSystem.Witnesses.SmallRank
import Mathlib.Algebra.BigOperators.Finprod

/-!
# Tests of `Canon.RootSystem.Highest`

The examples are the Cartan data `typeA 1`, `typeA 2`, `typeB2` and `typeG2` of
`Canon.Lemmas.QuantumGroup.CartanExamples`; in the last two the first simple root is short.
Their roots are listed in `Canon.Lemmas.RootSystem.SmallRank`.  The decomposable datum
`Witness.typeA1A1` shows the values for a datum without a highest root, `Witness.typeB2`, in
which the first simple root is long, shows that the values do not depend on the numbering of
the simple roots, and the data `Witness.typeB3` and `Witness.typeC3` of rank three, which are
dual to each other and not self-dual, tell the dual Coxeter number from that of the dual type.

The values are those of the table of Cartan types: the Coxeter numbers `2, 3, 4, 6`, the dual
Coxeter numbers `2, 3, 3, 4` and the lacing numbers `1, 1, 2, 3` for `A₁`, `A₂`, `B₂`, `G₂`; the
Coxeter number `6`, the dual Coxeter numbers `5` and `4` and the lacing number `2` for `B₃` and
`C₃`.

The lacing number is tested further against the Cartan matrices of Mathlib: every Cartan datum
on `CartanMatrix.A n`, `D n`, `E₆`, `E₇`, `E₈` has lacing number `1`, on `B n`, `C n`, `F₄` it
is `2` and on `G₂` it is `3`, whatever the symmetrizers.  In general the lacing number of an
indecomposable datum is the quotient of its greatest by its least symmetrizer, it is the same
for two data with the same Cartan matrix, and it is the greatest `m` with
`m (γ, γ) ≤ (β, β)` for two roots `β`, `γ`.  A decomposable datum has the value `0`: the data
`Witness.typeA1A1` and `Witness.typeA1A1Unequal` have the same Cartan matrix, and the quotients
of their extreme square lengths are `1` and `2`.  Outside finite type the value is that of the
real roots: `1` for the affine type `A₁⁽¹⁾`, `4` for the twisted affine type `A₂⁽²⁾`, and `1`,
the quotient `3 / 2` rounded down, for a hyperbolic datum of rank two.

An indecomposable datum of finite type has a highest root and a highest short root, the
greatest elements of its roots and of its short roots, so the value `0` of a datum without such
a root is taken only by data that are decomposable or not of finite type.  It is not taken by
all of them: in the decomposable datum `Witness.typeA1A1Unequal` the short roots are `α₁` and
`-α₁`, and the highest short root is `α₁`.  In an indecomposable datum of finite type the
highest root is the only root of greatest square length with dominant weight, and the highest
short root is the only root of least square length with dominant weight.

A datum has a highest root, and a dual Coxeter number other than `1`, exactly when it is
indecomposable and of finite type.  The dual Coxeter numbers of all types are those of the table of
the source, whatever the symmetrizers; for `G₂`, `B₃` and `C₃` they are recovered from the sum of the
squares of the roots.  In the root system of Mathlib the highest root is the highest root for the
base of the simple roots.
-/

namespace QuantumGroup

namespace CartanDatum

section Rho

variable {I : Type*} [Fintype I] (C : CartanDatum I)

omit [Fintype I] in
/-- Each simple reflection moves the Weyl vector to itself minus the simple root. -/
theorem simpleReflection_rho_eq (i : I) :
    C.simpleReflection i C.rho = C.rho - C.simpleRoot i := by
  simp [simpleReflection, rho]

omit [Fintype I] in
/-- The Weyl vector is the only weight that each simple reflection moves to itself minus the
simple root. -/
theorem eq_rho_of_simpleReflection (x : I → ℤ)
    (h : ∀ i, C.simpleReflection i x = x - C.simpleRoot i) : x = C.rho := by
  funext i
  have h1 := congrFun (h i) i
  simp only [simpleReflection, simpleRoot, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    C.cartan_diag] at h1
  change x i = 1
  linarith

/-- The pairing of the Weyl vector with every simple coroot is `1`. -/
theorem corootPairing_single_rho [DecidableEq I] (i : I) :
    C.corootPairing (Pi.single i 1) C.rho = 1 := by
  have hd : (C.d i : ℤ) ≠ 0 := by exact_mod_cast (C.d_pos i).ne'
  rw [corootPairing, C.rootNorm_single i, C.form_single_left i]
  simp only [rho, mul_one]
  exact Int.ediv_self (mul_ne_zero two_ne_zero hd)

/-- The product of a simple root with the Weyl vector is half the square length of the root. -/
theorem two_mul_form_single_rho [DecidableEq I] (i : I) :
    2 * C.form (Pi.single i 1) C.rho = C.rootNorm (Pi.single i 1) := by
  rw [C.rootNorm_single i, C.form_single_left i]
  simp [rho]

omit [Fintype I] in
/-- The Weyl vector of a datum with nonempty index set is not zero. -/
theorem rho_ne_zero [Nonempty I] : C.rho ≠ 0 := by
  intro h
  have := congrFun h (Classical.arbitrary I)
  simp [rho] at this

/-- Type `A₁`: twice the Weyl vector is the sum of the positive roots. -/
theorem finsum_positiveRoots_typeA1 :
    ∑ᶠ β ∈ (typeA 1).positiveRoots, (typeA 1).toWeight β = 2 • (typeA 1).rho := by
  rw [positiveRoots_typeA1, finsum_mem_coe_finset]
  decide

/-- Type `A₂`: twice the Weyl vector is the sum of the positive roots. -/
theorem finsum_positiveRoots_typeA2 :
    ∑ᶠ β ∈ (typeA 2).positiveRoots, (typeA 2).toWeight β = 2 • (typeA 2).rho := by
  rw [positiveRoots_typeA2, finsum_mem_coe_finset]
  decide

/-- Type `B₂`: twice the Weyl vector is the sum of the positive roots. -/
theorem finsum_positiveRoots_typeB2 :
    ∑ᶠ β ∈ typeB2.positiveRoots, typeB2.toWeight β = 2 • typeB2.rho := by
  rw [positiveRoots_typeB2, finsum_mem_coe_finset]
  decide

/-- Type `G₂`: twice the Weyl vector is the sum of the positive roots. -/
theorem finsum_positiveRoots_typeG2 :
    ∑ᶠ β ∈ typeG2.positiveRoots, typeG2.toWeight β = 2 • typeG2.rho := by
  rw [positiveRoots_typeG2, finsum_mem_coe_finset]
  decide

/-- For every datum of finite type, twice the Weyl vector is the sum of the positive roots. -/
theorem finsum_positiveRoots_of_isFiniteType (hC : C.IsFiniteType) :
    ∑ᶠ β ∈ C.positiveRoots, C.toWeight β = 2 • C.rho := by
  classical exact hC.finsum_toWeight_positiveRoots

end Rho

section HighestRoot

variable {I : Type*} [Fintype I] (C : CartanDatum I)

/-- The highest root of type `A₁` is the simple root. -/
theorem highestRoot_typeA1 : (typeA 1).highestRoot = ![1] :=
  typeA1_highestRoot

/-- The highest root of type `A₂` is `α₁ + α₂`. -/
theorem highestRoot_typeA2 : (typeA 2).highestRoot = ![1, 1] :=
  typeA2_highestRoot

/-- The highest root of type `B₂` is `2 α₁ + α₂`, where `α₁` is the short simple root. -/
theorem highestRoot_typeB2 : typeB2.highestRoot = ![2, 1] :=
  typeB2_highestRoot

/-- The highest root of type `G₂` is `3 α₁ + 2 α₂`, where `α₁` is the short simple root. -/
theorem highestRoot_typeG2 : typeG2.highestRoot = ![3, 2] :=
  typeG2_highestRoot

/-- The highest root does not depend on a choice: it is the greatest root, whenever there is
one. -/
theorem highestRoot_eq_of_isGreatest_roots {θ : I → ℤ} (h : IsGreatest C.roots θ) :
    C.highestRoot = θ :=
  C.highestRoot_eq_of_isGreatest h

/-- If there is a greatest root, the highest root is a root above all roots. -/
theorem isGreatest_highestRoot (h : ∃ θ, IsGreatest C.roots θ) :
    IsGreatest C.roots C.highestRoot :=
  isGreatest_greatestRoot h

/-- The roots of the decomposable type `A₁ × A₁`. -/
theorem mem_roots_typeA1A1 (β : Fin 2 → ℤ) :
    β ∈ Witness.typeA1A1.roots ↔ β ∈ [![1, 0], ![0, 1], ![-1, 0], ![0, -1]] := by
  rw [mem_roots_iff_of_words Witness.typeA1A1
    [([], 0), ([], 1), ([0], 0), ([1], 1)] (by decide) (by decide)]
  have : List.map Witness.typeA1A1.rootOfWord [([], 0), ([], 1), ([0], 0), ([1], 1)]
      = [![1, 0], ![0, 1], ![-1, 0], ![0, -1]] := by decide
  rw [this]

/-- The decomposable type `A₁ × A₁` has no greatest root, and its highest root takes the value
`0`. -/
theorem highestRoot_typeA1A1 : Witness.typeA1A1.highestRoot = 0 := by
  apply greatestRoot_eq_zero
  rintro ⟨θ, hθ, h⟩
  have key : ∀ θ ∈ [![1, 0], ![0, 1], ![-1, 0], ![0, -1]],
      ¬ ((![1, 0] : Fin 2 → ℤ) 0 ≤ θ 0 ∧ (![0, 1] : Fin 2 → ℤ) 1 ≤ θ 1) := by decide
  exact key θ ((mem_roots_typeA1A1 θ).1 hθ)
    ⟨h ((mem_roots_typeA1A1 _).2 (by decide)) 0, h ((mem_roots_typeA1A1 _).2 (by decide)) 1⟩

/-- Type `B₂`: the highest root is the only long root whose weight is dominant. -/
theorem eq_highestRoot_typeB2 {β : Fin 2 → ℤ} (hβ : β ∈ typeB2.roots)
    (hlong : ∀ γ ∈ typeB2.roots, typeB2.rootNorm γ ≤ typeB2.rootNorm β)
    (hdom : ∀ i, 0 ≤ typeB2.toWeight β i) : β = typeB2.highestRoot := by
  rw [typeB2_highestRoot]
  have key : ∀ β ∈ [![2, 1], ![1, 1], ![0, 1], ![1, 0], ![-1, 0], ![0, -1], ![-1, -1],
      ![-2, -1]], typeB2.rootNorm ![0, 1] ≤ typeB2.rootNorm β →
      (∀ i, 0 ≤ typeB2.toWeight β i) → β = ![2, 1] := by decide
  exact key β ((mem_roots_typeB2 β).1 hβ) (hlong _ ((mem_roots_typeB2 _).2 (by decide))) hdom

/-- Type `B₂`: the highest root is long, of square length `4`, and its weight is dominant. -/
theorem highestRoot_typeB2_long :
    typeB2.rootNorm typeB2.highestRoot = 4 ∧ ∀ i, 0 ≤ typeB2.toWeight typeB2.highestRoot i := by
  rw [typeB2_highestRoot]
  decide

/-- Type `G₂`: the highest root is the only long root whose weight is dominant. -/
theorem eq_highestRoot_typeG2 {β : Fin 2 → ℤ} (hβ : β ∈ typeG2.roots)
    (hlong : ∀ γ ∈ typeG2.roots, typeG2.rootNorm γ ≤ typeG2.rootNorm β)
    (hdom : ∀ i, 0 ≤ typeG2.toWeight β i) : β = typeG2.highestRoot := by
  rw [typeG2_highestRoot]
  have key : ∀ β ∈ [![3, 2], ![3, 1], ![2, 1], ![1, 1], ![0, 1], ![1, 0], ![-1, 0],
      ![0, -1], ![-1, -1], ![-2, -1], ![-3, -1], ![-3, -2]],
      typeG2.rootNorm ![0, 1] ≤ typeG2.rootNorm β →
      (∀ i, 0 ≤ typeG2.toWeight β i) → β = ![3, 2] := by decide
  exact key β ((mem_roots_typeG2 β).1 hβ) (hlong _ ((mem_roots_typeG2 _).2 (by decide))) hdom

end HighestRoot

section HighestShortRoot

variable {I : Type*} [Fintype I] (C : CartanDatum I)

/-- The highest short root of type `A₁` is the simple root. -/
theorem highestShortRoot_typeA1 : (typeA 1).highestShortRoot = ![1] :=
  typeA1_highestShortRoot

/-- The highest short root of type `A₂` is the highest root `α₁ + α₂`. -/
theorem highestShortRoot_typeA2 : (typeA 2).highestShortRoot = ![1, 1] :=
  typeA2_highestShortRoot

/-- The highest short root of type `B₂` is `α₁ + α₂`; it is not the highest root. -/
theorem highestShortRoot_typeB2 : typeB2.highestShortRoot = ![1, 1] :=
  typeB2_highestShortRoot

/-- The highest short root of type `G₂` is `2 α₁ + α₂`; it is not the highest root. -/
theorem highestShortRoot_typeG2 : typeG2.highestShortRoot = ![2, 1] :=
  typeG2_highestShortRoot

/-- The highest short root does not depend on a choice: it is the greatest of the roots of least
square length, whenever there is one. -/
theorem highestShortRoot_eq_of_isGreatest_shortRoots {φ : I → ℤ}
    (hφ : φ ∈ C.roots) (hshort : ∀ γ ∈ C.roots, C.rootNorm φ ≤ C.rootNorm γ)
    (h : ∀ β ∈ C.roots, (∀ γ ∈ C.roots, C.rootNorm β ≤ C.rootNorm γ) → β ≤ φ) :
    C.highestShortRoot = φ :=
  C.highestShortRoot_eq_of_isGreatest ⟨⟨hφ, hshort⟩, fun β hβ => h β hβ.1 hβ.2⟩

/-- If all roots have the same square length, the highest short root is the highest root. -/
theorem highestShortRoot_eq_highestRoot_of_forall
    (h : ∀ β ∈ C.roots, ∀ γ ∈ C.roots, C.rootNorm β = C.rootNorm γ) :
    C.highestShortRoot = C.highestRoot :=
  C.highestShortRoot_eq_highestRoot h

/-- Type `B₂`: the highest short root is the only short root whose weight is dominant. -/
theorem eq_highestShortRoot_typeB2 {β : Fin 2 → ℤ} (hβ : β ∈ typeB2.roots)
    (hshort : ∀ γ ∈ typeB2.roots, typeB2.rootNorm β ≤ typeB2.rootNorm γ)
    (hdom : ∀ i, 0 ≤ typeB2.toWeight β i) : β = typeB2.highestShortRoot := by
  rw [typeB2_highestShortRoot]
  have key : ∀ β ∈ [![2, 1], ![1, 1], ![0, 1], ![1, 0], ![-1, 0], ![0, -1], ![-1, -1],
      ![-2, -1]], typeB2.rootNorm β ≤ typeB2.rootNorm ![1, 0] →
      (∀ i, 0 ≤ typeB2.toWeight β i) → β = ![1, 1] := by decide
  exact key β ((mem_roots_typeB2 β).1 hβ) (hshort _ ((mem_roots_typeB2 _).2 (by decide))) hdom

/-- Type `G₂`: the highest short root is the only short root whose weight is dominant. -/
theorem eq_highestShortRoot_typeG2 {β : Fin 2 → ℤ} (hβ : β ∈ typeG2.roots)
    (hshort : ∀ γ ∈ typeG2.roots, typeG2.rootNorm β ≤ typeG2.rootNorm γ)
    (hdom : ∀ i, 0 ≤ typeG2.toWeight β i) : β = typeG2.highestShortRoot := by
  rw [typeG2_highestShortRoot]
  have key : ∀ β ∈ [![3, 2], ![3, 1], ![2, 1], ![1, 1], ![0, 1], ![1, 0], ![-1, 0],
      ![0, -1], ![-1, -1], ![-2, -1], ![-3, -1], ![-3, -2]],
      typeG2.rootNorm β ≤ typeG2.rootNorm ![1, 0] →
      (∀ i, 0 ≤ typeG2.toWeight β i) → β = ![2, 1] := by decide
  exact key β ((mem_roots_typeG2 β).1 hβ) (hshort _ ((mem_roots_typeG2 _).2 (by decide))) hdom

/-- The decomposable type `A₁ × A₁` has no greatest short root, and its highest short root
takes the value `0`. -/
theorem highestShortRoot_typeA1A1 : Witness.typeA1A1.highestShortRoot = 0 := by
  apply greatestRoot_eq_zero
  rintro ⟨φ, hφ, h⟩
  have hs : ∀ β ∈ [![1, 0], ![0, 1], ![-1, 0], ![0, -1]], ∀ γ ∈ [![1, 0], ![0, 1], ![-1, 0],
      ![0, -1]], Witness.typeA1A1.rootNorm β ≤ Witness.typeA1A1.rootNorm γ := by decide
  have hmem : ∀ β ∈ [![1, 0], ![0, 1], ![-1, 0], ![0, -1]], β ∈ Witness.typeA1A1.shortRoots :=
    fun β hβ => ⟨(mem_roots_typeA1A1 β).2 hβ,
      fun γ hγ => hs β hβ γ ((mem_roots_typeA1A1 γ).1 hγ)⟩
  have key : ∀ φ ∈ [![1, 0], ![0, 1], ![-1, 0], ![0, -1]],
      ¬ ((![1, 0] : Fin 2 → ℤ) 0 ≤ φ 0 ∧ (![0, 1] : Fin 2 → ℤ) 1 ≤ φ 1) := by decide
  exact key φ ((mem_roots_typeA1A1 φ).1 hφ.1)
    ⟨h (hmem _ (by decide)) 0, h (hmem _ (by decide)) 1⟩

end HighestShortRoot

/-! #### Data of finite type that are indecomposable -/

section FiniteType

variable {I : Type*} [Fintype I] {C : CartanDatum I}

/-- An indecomposable datum of finite type, the datum of a simple Lie algebra, has a highest
root and a highest short root: the highest root is the greatest root, and the highest short root
is the greatest short root.  So a datum without a greatest root, or without a greatest short
root, is decomposable or not of finite type. -/
theorem isGreatest_highestRoot_of_isFiniteType (hC : C.IsFiniteType)
    (hind : C.IsIndecomposable) :
    IsGreatest C.roots C.highestRoot ∧ IsGreatest C.shortRoots C.highestShortRoot :=
  ⟨hC.isGreatest_highestRoot hind, hC.isGreatest_highestShortRoot hind⟩

/-- The highest root of an indecomposable datum of finite type is the long root with dominant
weight, as in the source: it is a root of greatest square length, its weight is dominant, and
it is the only root with these two properties. -/
theorem highestRoot_eq_iff_of_isFiniteType (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    {β : I → ℤ} (hβ : β ∈ C.roots) :
    β = C.highestRoot ↔
      (∀ γ ∈ C.roots, C.rootNorm γ ≤ C.rootNorm β) ∧ ∀ i, 0 ≤ C.toWeight β i := by
  classical
  have hθ := hC.isGreatest_highestRoot hind
  have hθdom : 0 ≤ C.toWeight C.highestRoot := fun i =>
    IsFiniteType.toWeight_nonneg_of_maximal (S := C.roots)
      (fun i _ hγ => C.rootReflection_mem_roots i hγ) ⟨hθ.1, fun _ hγ _ => hθ.2 hγ⟩ i
  constructor
  · rintro rfl
    exact ⟨fun γ hγ => IsFiniteType.rootNorm_le_rootNorm_highestRoot C hC hind hγ, hθdom⟩
  · rintro ⟨hlong, hdom⟩
    have hnorm : C.rootNorm β = C.rootNorm C.highestRoot :=
      le_antisymm (IsFiniteType.rootNorm_le_rootNorm_highestRoot C hC hind hβ) (hlong _ hθ.1)
    have h0 : 0 ≤ C.highestRoot - β := sub_nonneg.2 (hθ.2 hβ)
    have h1 := C.form_nonneg h0 hθdom
    have h2 := C.form_nonneg h0 (show 0 ≤ C.toWeight β from hdom)
    rw [form_sub_left] at h1 h2
    rw [C.form_toWeight_comm β C.highestRoot] at h1
    have h3 : C.rootNorm (C.highestRoot - β) = 0 := by
      rw [rootNorm_sub, hnorm]
      unfold rootNorm at hnorm ⊢
      linarith
    exact (sub_eq_zero.1 (hC.eq_zero_of_rootNorm_eq_zero h3)).symm

/-- The highest short root of an indecomposable datum of finite type is the short root with
dominant weight, as in the source: it is a root of least square length, its weight is dominant,
and it is the only root with these two properties. -/
theorem highestShortRoot_eq_iff_of_isFiniteType (hC : C.IsFiniteType)
    (hind : C.IsIndecomposable) {β : I → ℤ} (hβ : β ∈ C.roots) :
    β = C.highestShortRoot ↔
      (∀ γ ∈ C.roots, C.rootNorm β ≤ C.rootNorm γ) ∧ ∀ i, 0 ≤ C.toWeight β i := by
  classical
  have hφ := hC.isGreatest_highestShortRoot hind
  have hstable : ∀ i, ∀ γ ∈ C.shortRoots, C.rootReflection i γ ∈ C.shortRoots :=
    fun i γ hγ => ⟨C.rootReflection_mem_roots i hγ.1, fun δ hδ => by
      rw [rootNorm_rootReflection]
      exact hγ.2 δ hδ⟩
  have hφdom : 0 ≤ C.toWeight C.highestShortRoot := fun i =>
    IsFiniteType.toWeight_nonneg_of_maximal hstable ⟨hφ.1, fun _ hγ _ => hφ.2 hγ⟩ i
  constructor
  · rintro rfl
    exact ⟨hφ.1.2, hφdom⟩
  · rintro ⟨hshort, hdom⟩
    have hmem : β ∈ C.shortRoots := ⟨hβ, hshort⟩
    have hnorm : C.rootNorm β = C.rootNorm C.highestShortRoot :=
      le_antisymm (hshort _ hφ.1.1) (hφ.1.2 _ hβ)
    have h0 : 0 ≤ C.highestShortRoot - β := sub_nonneg.2 (hφ.2 hmem)
    have h1 := C.form_nonneg h0 hφdom
    have h2 := C.form_nonneg h0 (show 0 ≤ C.toWeight β from hdom)
    rw [form_sub_left] at h1 h2
    rw [C.form_toWeight_comm β C.highestShortRoot] at h1
    have h3 : C.rootNorm (C.highestShortRoot - β) = 0 := by
      rw [rootNorm_sub, hnorm]
      unfold rootNorm at hnorm ⊢
      linarith
    exact (sub_eq_zero.1 (hC.eq_zero_of_rootNorm_eq_zero h3)).symm

end FiniteType

section Coxeter

/-- The Coxeter number of type `A₁` is `2`. -/
theorem coxeterNumber_typeA1 : (typeA 1).coxeterNumber = 2 :=
  typeA1_coxeterNumber

/-- The Coxeter number of type `A₂` is `3`. -/
theorem coxeterNumber_typeA2 : (typeA 2).coxeterNumber = 3 :=
  typeA2_coxeterNumber

/-- The Coxeter number of type `B₂` is `4`. -/
theorem coxeterNumber_typeB2 : typeB2.coxeterNumber = 4 :=
  typeB2_coxeterNumber

/-- The Coxeter number of type `G₂` is `6`. -/
theorem coxeterNumber_typeG2 : typeG2.coxeterNumber = 6 :=
  typeG2_coxeterNumber

/-- Type `B₂`: the Coxeter number is one more than the greatest height of a root. -/
theorem isGreatest_height_typeB2 :
    IsGreatest {n : ℤ | ∃ β ∈ typeB2.roots, n = ∑ i, β i} (typeB2.coxeterNumber - 1) := by
  rw [typeB2_coxeterNumber]
  refine ⟨⟨![2, 1], (mem_roots_typeB2 _).2 (by decide), by decide⟩, ?_⟩
  rintro n ⟨β, hβ, rfl⟩
  have key : ∀ β ∈ [![2, 1], ![1, 1], ![0, 1], ![1, 0], ![-1, 0], ![0, -1], ![-1, -1],
      ![-2, -1]], ∑ i, β i ≤ ((4 : ℕ) : ℤ) - 1 := by decide
  exact key β ((mem_roots_typeB2 β).1 hβ)

/-- Type `G₂`: the Coxeter number is one more than the greatest height of a root. -/
theorem isGreatest_height_typeG2 :
    IsGreatest {n : ℤ | ∃ β ∈ typeG2.roots, n = ∑ i, β i} (typeG2.coxeterNumber - 1) := by
  rw [typeG2_coxeterNumber]
  refine ⟨⟨![3, 2], (mem_roots_typeG2 _).2 (by decide), by decide⟩, ?_⟩
  rintro n ⟨β, hβ, rfl⟩
  have key : ∀ β ∈ [![3, 2], ![3, 1], ![2, 1], ![1, 1], ![0, 1], ![1, 0], ![-1, 0],
      ![0, -1], ![-1, -1], ![-2, -1], ![-3, -1], ![-3, -2]],
      ∑ i, β i ≤ ((6 : ℕ) : ℤ) - 1 := by decide
  exact key β ((mem_roots_typeG2 β).1 hβ)

/-- For the decomposable type `A₁ × A₁`, without a highest short root, the Coxeter number takes
the value `1`. -/
theorem coxeterNumber_typeA1A1 : Witness.typeA1A1.coxeterNumber = 1 := by
  rw [coxeterNumber, highestShortRoot_typeA1A1]
  decide

/-- The dual Coxeter number of type `A₁` is `2`. -/
theorem dualCoxeterNumber_typeA1 : (typeA 1).dualCoxeterNumber = 2 :=
  typeA1_dualCoxeterNumber

/-- The dual Coxeter number of type `A₂` is `3`. -/
theorem dualCoxeterNumber_typeA2 : (typeA 2).dualCoxeterNumber = 3 :=
  typeA2_dualCoxeterNumber

/-- The dual Coxeter number of type `B₂` is `3`, one less than the Coxeter number. -/
theorem dualCoxeterNumber_typeB2 : typeB2.dualCoxeterNumber = 3 :=
  typeB2_dualCoxeterNumber

/-- The dual Coxeter number of type `G₂` is `4`. -/
theorem dualCoxeterNumber_typeG2 : typeG2.dualCoxeterNumber = 4 :=
  typeG2_dualCoxeterNumber

/-- For the decomposable type `A₁ × A₁`, without a highest root, the dual Coxeter number takes
the value `1`. -/
theorem dualCoxeterNumber_typeA1A1 : Witness.typeA1A1.dualCoxeterNumber = 1 := by
  rw [dualCoxeterNumber, highestRoot_typeA1A1]
  decide

/-- The eighteen roots of type `B₃`; the last simple root is short. -/
theorem mem_roots_typeB3 (β : Fin 3 → ℤ) :
    β ∈ Witness.typeB3.roots ↔ β ∈ [![1, 2, 2], ![1, 1, 2], ![1, 1, 1], ![0, 1, 2], ![1, 1, 0],
      ![0, 1, 1], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![0, 0, -1], ![0, -1, 0], ![-1, 0, 0],
      ![0, -1, -1], ![-1, -1, 0], ![0, -1, -2], ![-1, -1, -1], ![-1, -1, -2], ![-1, -2, -2]] := by
  rw [mem_roots_iff_of_words Witness.typeB3
    [([1, 2, 1], 0), ([2, 1], 0), ([0, 1], 2), ([2], 1), ([1], 0), ([1], 2), ([], 0), ([], 1),
      ([], 2), ([2], 2), ([1], 1), ([0], 0), ([1, 2], 2), ([1, 0], 0), ([2, 1], 1),
      ([0, 1, 2], 2), ([2, 1, 0], 0), ([1, 2, 1, 0], 0)] (by decide) (by decide)]
  have : List.map Witness.typeB3.rootOfWord
      [([1, 2, 1], 0), ([2, 1], 0), ([0, 1], 2), ([2], 1), ([1], 0), ([1], 2), ([], 0), ([], 1),
        ([], 2), ([2], 2), ([1], 1), ([0], 0), ([1, 2], 2), ([1, 0], 0), ([2, 1], 1),
        ([0, 1, 2], 2), ([2, 1, 0], 0), ([1, 2, 1, 0], 0)]
      = [![1, 2, 2], ![1, 1, 2], ![1, 1, 1], ![0, 1, 2], ![1, 1, 0], ![0, 1, 1], ![1, 0, 0],
        ![0, 1, 0], ![0, 0, 1], ![0, 0, -1], ![0, -1, 0], ![-1, 0, 0], ![0, -1, -1],
        ![-1, -1, 0], ![0, -1, -2], ![-1, -1, -1], ![-1, -1, -2], ![-1, -2, -2]] := by
    decide
  rw [this]

/-- The eighteen roots of type `C₃`; the last simple root is long. -/
theorem mem_roots_typeC3 (β : Fin 3 → ℤ) :
    β ∈ Witness.typeC3.roots ↔ β ∈ [![2, 2, 1], ![1, 2, 1], ![1, 1, 1], ![0, 2, 1], ![1, 1, 0],
      ![0, 1, 1], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![0, 0, -1], ![0, -1, 0], ![-1, 0, 0],
      ![0, -1, -1], ![-1, -1, 0], ![0, -2, -1], ![-1, -1, -1], ![-1, -2, -1], ![-2, -2, -1]] := by
  rw [mem_roots_iff_of_words Witness.typeC3
    [([0, 1], 2), ([1, 2, 1], 0), ([2, 1], 0), ([1], 2), ([1], 0), ([2], 1), ([], 0), ([], 1),
      ([], 2), ([2], 2), ([1], 1), ([0], 0), ([2, 1], 1), ([1, 0], 0), ([1, 2], 2),
      ([2, 1, 0], 0), ([1, 2, 1, 0], 0), ([0, 1, 2], 2)] (by decide) (by decide)]
  have : List.map Witness.typeC3.rootOfWord
      [([0, 1], 2), ([1, 2, 1], 0), ([2, 1], 0), ([1], 2), ([1], 0), ([2], 1), ([], 0), ([], 1),
        ([], 2), ([2], 2), ([1], 1), ([0], 0), ([2, 1], 1), ([1, 0], 0), ([1, 2], 2),
        ([2, 1, 0], 0), ([1, 2, 1, 0], 0), ([0, 1, 2], 2)]
      = [![2, 2, 1], ![1, 2, 1], ![1, 1, 1], ![0, 2, 1], ![1, 1, 0], ![0, 1, 1], ![1, 0, 0],
        ![0, 1, 0], ![0, 0, 1], ![0, 0, -1], ![0, -1, 0], ![-1, 0, 0], ![0, -1, -1],
        ![-1, -1, 0], ![0, -2, -1], ![-1, -1, -1], ![-1, -2, -1], ![-2, -2, -1]] := by
    decide
  rw [this]

/-- The highest roots of the types `B₃` and `C₃`, which are long, and their highest short
roots. -/
theorem highestRoot_typeB3_typeC3 :
    Witness.typeB3.highestRoot = ![1, 2, 2] ∧ Witness.typeB3.highestShortRoot = ![1, 1, 1] ∧
      Witness.typeC3.highestRoot = ![2, 2, 1] ∧ Witness.typeC3.highestShortRoot = ![1, 2, 1] :=
  ⟨highestRoot_eq_of_forall_mem mem_roots_typeB3 (by decide) (by decide),
    highestShortRoot_eq_of_forall_mem mem_roots_typeB3 (by decide) (by decide) (by decide),
    highestRoot_eq_of_forall_mem mem_roots_typeC3 (by decide) (by decide),
    highestShortRoot_eq_of_forall_mem mem_roots_typeC3 (by decide) (by decide) (by decide)⟩

end Coxeter

section Lacing

/-- The lacing number of type `A₁` is `1`. -/
theorem lacingNumber_typeA1 : (typeA 1).lacingNumber = 1 :=
  typeA1_lacingNumber

/-- The lacing number of type `A₂` is `1`. -/
theorem lacingNumber_typeA2 : (typeA 2).lacingNumber = 1 :=
  typeA2_lacingNumber

/-- The lacing number of type `B₂` is `2`. -/
theorem lacingNumber_typeB2 : typeB2.lacingNumber = 2 :=
  typeB2_lacingNumber

/-- The lacing number of type `G₂` is `3`. -/
theorem lacingNumber_typeG2 : typeG2.lacingNumber = 3 :=
  typeG2_lacingNumber

/-- Type `B₂`: the square length of the highest root is the lacing number times that of the
highest short root, and the symmetrizers are `1` and the lacing number. -/
theorem rootNorm_highestRoot_typeB2 :
    typeB2.rootNorm typeB2.highestRoot =
        typeB2.lacingNumber * typeB2.rootNorm typeB2.highestShortRoot ∧
      typeB2.d 0 = 1 ∧ typeB2.d 1 = typeB2.lacingNumber := by
  rw [typeB2_highestRoot, typeB2_highestShortRoot, typeB2_lacingNumber]
  decide

/-- Type `G₂`: the square length of the highest root is the lacing number times that of the
highest short root, and the symmetrizers are `1` and the lacing number. -/
theorem rootNorm_highestRoot_typeG2 :
    typeG2.rootNorm typeG2.highestRoot =
        typeG2.lacingNumber * typeG2.rootNorm typeG2.highestShortRoot ∧
      typeG2.d 0 = 1 ∧ typeG2.d 1 = typeG2.lacingNumber := by
  rw [typeG2_highestRoot, typeG2_highestShortRoot, typeG2_lacingNumber]
  decide

/-- The lacing number of the types `B₃` and `C₃` is `2`: their highest roots are long, of
square length `4`, and their highest short roots have square length `2`. -/
theorem lacingNumber_typeB3_typeC3 :
    Witness.typeB3.lacingNumber = 2 ∧ Witness.typeC3.lacingNumber = 2 ∧
      Witness.typeB3.rootNorm Witness.typeB3.highestRoot = 4 ∧
      Witness.typeC3.rootNorm Witness.typeC3.highestRoot = 4 ∧
      Witness.typeB3.rootNorm Witness.typeB3.highestShortRoot = 2 ∧
      Witness.typeC3.rootNorm Witness.typeC3.highestShortRoot = 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := highestRoot_typeB3_typeC3
  rw [h1, h2, h3, h4,
    lacingNumber_eq_of_forall_mem mem_roots_typeB3
      (isIndecomposable_of_cartan_eq_C (n := 1) (by decide)) (β := ![1, 2, 2]) (γ := ![0, 0, 1])
      (by decide) (by decide) (by decide) (by decide),
    lacingNumber_eq_of_forall_mem mem_roots_typeC3
      (isIndecomposable_of_cartan_eq_B (n := 1) (by decide)) (β := ![0, 0, 1]) (γ := ![1, 0, 0])
      (by decide) (by decide) (by decide) (by decide)]
  decide

/-! #### The lacing number in general -/

section General

variable {I : Type*} [Fintype I] {C : CartanDatum I}

/-- The lacing number of an indecomposable Cartan datum is the quotient, rounded down, of its
greatest symmetrizer by its least one: the square lengths of the roots are the numbers
`2 * d i`. -/
theorem lacingNumber_eq_div_of_isIndecomposable (hC : C.IsIndecomposable) {i₀ j₀ : I}
    (hmax : ∀ i, C.d i ≤ C.d i₀) (hmin : ∀ i, C.d j₀ ≤ C.d i) :
    C.lacingNumber = C.d i₀ / C.d j₀ :=
  hC.lacingNumber_eq_div hmax hmin

/-- A Cartan datum that is not indecomposable has lacing number `0`. -/
theorem lacingNumber_eq_zero_of_not_isIndecomposable (hC : ¬ C.IsIndecomposable) :
    C.lacingNumber = 0 :=
  lacingNumber_of_not_isIndecomposable hC

/-- The lacing number of an indecomposable datum is at least `1`. -/
theorem one_le_lacingNumber_of_isIndecomposable (hC : C.IsIndecomposable) :
    1 ≤ C.lacingNumber :=
  hC.lacingNumber_pos

/-- The lacing number depends on the Cartan matrix alone: two Cartan data with the same Cartan
matrix have the same lacing number, whatever their symmetrizers. -/
theorem lacingNumber_eq_of_cartan_eq_cartan {C' : CartanDatum I} (h : C'.cartan = C.cartan) :
    C'.lacingNumber = C.lacingNumber :=
  lacingNumber_eq_of_cartan_eq h

/-- The lacing number of an indecomposable datum is the greatest natural number `m` such that
`m (γ, γ) ≤ (β, β)` for some roots `β` and `γ`. -/
theorem isGreatest_lacingNumber (hC : C.IsIndecomposable) :
    IsGreatest {m : ℕ | ∃ β ∈ C.roots, ∃ γ ∈ C.roots, m * C.rootNorm γ ≤ C.rootNorm β}
      C.lacingNumber := by
  refine ⟨hC.exists_lacingNumber_mul_rootNorm_le, ?_⟩
  rintro m ⟨β, hβ, γ, hγ, hm⟩
  have h1 := hC.rootNorm_lt_succ_lacingNumber_mul hβ hγ
  obtain ⟨j, hj⟩ := C.exists_rootNorm_eq_of_mem_roots hγ
  have hpos : (0 : ℤ) < C.rootNorm γ := by
    rw [hj]
    have := C.d_pos j
    omega
  have h2 : (m : ℤ) * C.rootNorm γ < (C.lacingNumber + 1) * C.rootNorm γ := lt_of_le_of_lt hm h1
  have h3 : (m : ℤ) < C.lacingNumber + 1 := lt_of_mul_lt_mul_right h2 hpos.le
  omega

/-- If all symmetrizers of an indecomposable datum are `1`, its lacing number is `1`. -/
theorem lacingNumber_of_isSymmetric [Nonempty I] (hC : C.IsIndecomposable)
    (h : C.IsSymmetric) : C.lacingNumber = 1 := by
  obtain ⟨i⟩ := ‹Nonempty I›
  rw [hC.lacingNumber_eq_div (i₀ := i) (j₀ := i) (fun j => by rw [h j, h i])
    (fun j => by rw [h j, h i]), h i]

end General

/-! #### The table of the lacing numbers

Mathlib's Cartan matrices follow Bourbaki, `A i j = ⟨α_i, α_j^∨⟩`, while a Cartan datum has
`a i j = ⟨α_j, α_i^∨⟩`; a datum on `CartanMatrix.B n` is of type `C_n` and one on
`CartanMatrix.C n` of type `B_n`.  Both have lacing number `2`. -/

/-- Type `A_n`, `n ≥ 1`: the lacing number is `1`. -/
theorem lacingNumber_cartanMatrix_A {n : ℕ} (C : CartanDatum (Fin (n + 1)))
    (h : C.cartan = CartanMatrix.A (n + 1)) : C.lacingNumber = 1 :=
  lacingNumber_of_cartan_eq_A h

/-- The lacing number of a datum on `CartanMatrix.B n`, `n ≥ 2`, is `2`. -/
theorem lacingNumber_cartanMatrix_B {n : ℕ} (C : CartanDatum (Fin (n + 2)))
    (h : C.cartan = CartanMatrix.B (n + 2)) : C.lacingNumber = 2 :=
  lacingNumber_of_cartan_eq_B h

/-- The lacing number of a datum on `CartanMatrix.C n`, `n ≥ 2`, is `2`. -/
theorem lacingNumber_cartanMatrix_C {n : ℕ} (C : CartanDatum (Fin (n + 2)))
    (h : C.cartan = CartanMatrix.C (n + 2)) : C.lacingNumber = 2 :=
  lacingNumber_of_cartan_eq_C h

/-- Type `D_n`, `n ≥ 3`: the lacing number is `1`. -/
theorem lacingNumber_cartanMatrix_D {n : ℕ} (C : CartanDatum (Fin (n + 3)))
    (h : C.cartan = CartanMatrix.D (n + 3)) : C.lacingNumber = 1 :=
  lacingNumber_of_cartan_eq_D h

/-- Type `E₆`: the lacing number is `1`. -/
theorem lacingNumber_cartanMatrix_E₆ (C : CartanDatum (Fin 6)) (h : C.cartan = CartanMatrix.E₆) :
    C.lacingNumber = 1 :=
  lacingNumber_of_cartan_eq_E₆ h

/-- Type `E₇`: the lacing number is `1`. -/
theorem lacingNumber_cartanMatrix_E₇ (C : CartanDatum (Fin 7)) (h : C.cartan = CartanMatrix.E₇) :
    C.lacingNumber = 1 :=
  lacingNumber_of_cartan_eq_E₇ h

/-- Type `E₈`: the lacing number is `1`. -/
theorem lacingNumber_cartanMatrix_E₈ (C : CartanDatum (Fin 8)) (h : C.cartan = CartanMatrix.E₈) :
    C.lacingNumber = 1 :=
  lacingNumber_of_cartan_eq_E₈ h

/-- Type `F₄`: the lacing number is `2`. -/
theorem lacingNumber_cartanMatrix_F₄ (C : CartanDatum (Fin 4)) (h : C.cartan = CartanMatrix.F₄) :
    C.lacingNumber = 2 :=
  lacingNumber_of_cartan_eq_F₄ h

/-- Type `G₂`: the lacing number is `3`. -/
theorem lacingNumber_cartanMatrix_G₂ (C : CartanDatum (Fin 2)) (h : C.cartan = CartanMatrix.G₂) :
    C.lacingNumber = 3 :=
  lacingNumber_of_cartan_eq_G₂ h

/-- Type `F₄` with the least symmetrizers `(1, 1, 2, 2)`: the first two simple roots are short,
of square length `2`, the last two are long, of square length `4`, which is the lacing number
times `2`. -/
theorem rootNorm_single_cartanMatrix_F₄ (C : CartanDatum (Fin 4)) (h : C.cartan = CartanMatrix.F₄)
    (hd : C.d 0 = 1) :
    C.rootNorm (Pi.single 0 1) = 2 ∧ C.rootNorm (Pi.single 1 1) = 2 ∧
      C.rootNorm (Pi.single 2 1) = 2 * C.lacingNumber ∧
      C.rootNorm (Pi.single 3 1) = 2 * C.lacingNumber := by
  have hind := isIndecomposable_of_cartan_eq_F₄ h
  have key : ∀ i j, C.d i * ![1, 1, 2, 2] j = C.d j * ![1, 1, 2, 2] i :=
    hind.d_mul_eq ![1, 1, 2, 2] (by rw [h]; decide)
  have h1 := key 1 0
  have h2 := key 2 0
  have h3 := key 3 0
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, hd] at h1 h2 h3
  rw [lacingNumber_of_cartan_eq_F₄ h, rootNorm_single, rootNorm_single, rootNorm_single,
    rootNorm_single, hd]
  refine ⟨by norm_num, ?_, ?_, ?_⟩ <;> push_cast <;> omega

/-! #### Data that are not indecomposable, or not of finite type -/

/-- The decomposable Cartan datum of type `A₁ × A₁` whose second simple root has twice the
square length of the first: the symmetrizers are `1` and `2`. -/
def Witness.typeA1A1Unequal : CartanDatum (Fin 2) where
  cartan := !![2, 0; 0, 2]
  d := ![1, 2]
  cartan_diag := by decide
  cartan_nonpos := by intro i j; fin_cases i <;> fin_cases j <;> decide
  d_pos := by decide
  symm := by decide

/-- The Cartan datum of the twisted affine type `A₂⁽²⁾`, with symmetrizers `1` and `4`. -/
def Witness.typeTwistedA2 : CartanDatum (Fin 2) where
  cartan := !![2, -4; -1, 2]
  d := ![1, 4]
  cartan_diag := by decide
  cartan_nonpos := by intro i j; fin_cases i <;> fin_cases j <;> decide
  d_pos := by decide
  symm := by decide

/-- A hyperbolic Cartan datum of rank two, with symmetrizers `2` and `3`. -/
def Witness.typeHyperbolic : CartanDatum (Fin 2) where
  cartan := !![2, -3; -2, 2]
  d := ![2, 3]
  cartan_diag := by decide
  cartan_nonpos := by intro i j; fin_cases i <;> fin_cases j <;> decide
  d_pos := by decide
  symm := by decide

/-- The decomposable type `A₁ × A₁` is not indecomposable: the first index alone is closed. -/
theorem not_isIndecomposable_typeA1A1 : ¬ Witness.typeA1A1.IsIndecomposable := by
  rintro ⟨-, h⟩
  have h1 := h {0} ⟨0, Finset.mem_singleton_self 0⟩ (fun i hi j hj => by
    rw [Finset.mem_singleton] at hi hj
    subst hi
    fin_cases j
    · exact absurd rfl hj
    · rfl)
  exact absurd h1 (by decide)

/-- The two data of type `A₁ × A₁` have the same Cartan matrix, and neither is indecomposable;
the quotient of the greatest by the least square length of a root is `1` for the first and `2`
for the second, as the two components have no common scale.  Both have lacing number `0`. -/
theorem lacingNumber_typeA1A1Unequal :
    Witness.typeA1A1Unequal.cartan = Witness.typeA1A1.cartan ∧
      (sSup (Witness.typeA1A1.rootNorm '' Witness.typeA1A1.roots) /
        sInf (Witness.typeA1A1.rootNorm '' Witness.typeA1A1.roots)).toNat = 1 ∧
      (sSup (Witness.typeA1A1Unequal.rootNorm '' Witness.typeA1A1Unequal.roots) /
        sInf (Witness.typeA1A1Unequal.rootNorm '' Witness.typeA1A1Unequal.roots)).toNat = 2 ∧
      Witness.typeA1A1.lacingNumber = 0 ∧ Witness.typeA1A1Unequal.lacingNumber = 0 := by
  have hnot := not_isIndecomposable_typeA1A1
  refine ⟨rfl, ?_, ?_, lacingNumber_of_not_isIndecomposable hnot, ?_⟩
  · rw [Witness.typeA1A1.sSup_div_sInf_rootNorm_roots (i₀ := 0) (j₀ := 0) (by decide)
      (by decide)]
    rfl
  · rw [Witness.typeA1A1Unequal.sSup_div_sInf_rootNorm_roots (i₀ := 1) (j₀ := 0) (by decide)
      (by decide)]
    rfl
  · rw [lacingNumber_eq_of_cartan_eq (C := Witness.typeA1A1) (C' := Witness.typeA1A1Unequal) rfl]
    exact lacingNumber_of_not_isIndecomposable hnot

/-- The roots of the datum of type `A₁ × A₁` with symmetrizers `1` and `2`. -/
theorem mem_roots_typeA1A1Unequal (β : Fin 2 → ℤ) :
    β ∈ Witness.typeA1A1Unequal.roots ↔ β ∈ [![1, 0], ![0, 1], ![-1, 0], ![0, -1]] := by
  rw [mem_roots_iff_of_words Witness.typeA1A1Unequal
    [([], 0), ([], 1), ([0], 0), ([1], 1)] (by decide) (by decide)]
  have : List.map Witness.typeA1A1Unequal.rootOfWord [([], 0), ([], 1), ([0], 0), ([1], 1)]
      = [![1, 0], ![0, 1], ![-1, 0], ![0, -1]] := by decide
  rw [this]

/-- Not every decomposable datum is without a greatest short root.  In type `A₁ × A₁` with
symmetrizers `1` and `2` the short roots are `α₁` and `-α₁`, of square length `2`, and the
highest short root is `α₁`, while there is no greatest root and the highest root takes the
value `0`. -/
theorem highestShortRoot_typeA1A1Unequal :
    Witness.typeA1A1Unequal.shortRoots = {![1, 0], ![-1, 0]} ∧
      Witness.typeA1A1Unequal.highestShortRoot = ![1, 0] ∧
      Witness.typeA1A1Unequal.highestRoot = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · ext β
    have key : ∀ β ∈ [![1, 0], ![0, 1], ![-1, 0], ![0, -1]],
        ((∀ γ ∈ [![1, 0], ![0, 1], ![-1, 0], ![0, -1]],
          Witness.typeA1A1Unequal.rootNorm β ≤ Witness.typeA1A1Unequal.rootNorm γ) ↔
          β = ![1, 0] ∨ β = ![-1, 0]) := by decide
    constructor
    · rintro ⟨hβ, h⟩
      exact (key β ((mem_roots_typeA1A1Unequal β).1 hβ)).1
        fun γ hγ => h γ ((mem_roots_typeA1A1Unequal γ).2 hγ)
    · intro hβ
      have hmem : β ∈ [![1, 0], ![0, 1], ![-1, 0], ![0, -1]] := by
        rcases hβ with rfl | rfl <;> decide
      exact ⟨(mem_roots_typeA1A1Unequal β).2 hmem,
        fun γ hγ => (key β hmem).2 hβ γ ((mem_roots_typeA1A1Unequal γ).1 hγ)⟩
  · exact highestShortRoot_eq_of_forall_mem mem_roots_typeA1A1Unequal (φ := ![1, 0]) (by decide)
      (by decide) (by decide)
  · apply greatestRoot_eq_zero
    rintro ⟨θ, hθ, h⟩
    have key : ∀ θ ∈ [![1, 0], ![0, 1], ![-1, 0], ![0, -1]],
        ¬ ((![1, 0] : Fin 2 → ℤ) 0 ≤ θ 0 ∧ (![0, 1] : Fin 2 → ℤ) 1 ≤ θ 1) := by decide
    exact key θ ((mem_roots_typeA1A1Unequal θ).1 hθ)
      ⟨h ((mem_roots_typeA1A1Unequal _).2 (by decide)) 0,
        h ((mem_roots_typeA1A1Unequal _).2 (by decide)) 1⟩

/-- The affine type `A₁⁽¹⁾`, which is indecomposable and not of finite type: all real roots have
the same square length, and the lacing number is `1`. -/
theorem lacingNumber_typeAffineA1 : Witness.typeAffineA1.lacingNumber = 1 :=
  (isIndecomposable_of_exists_lt (n := 1) fun i hi => by
    fin_cases i <;> first | exact absurd rfl hi | decide).lacingNumber_eq_div
      (i₀ := 0) (j₀ := 0) (by decide) (by decide)

/-- The twisted affine type `A₂⁽²⁾`: the real roots have the square lengths `2` and `8`, and
the lacing number is `4`. -/
theorem lacingNumber_typeTwistedA2 : Witness.typeTwistedA2.lacingNumber = 4 :=
  (isIndecomposable_of_exists_lt (n := 1) fun i hi => by
    fin_cases i <;> first | exact absurd rfl hi | decide).lacingNumber_eq_div
      (i₀ := 1) (j₀ := 0) (by decide) (by decide)

/-- Rounding down: in the hyperbolic datum with symmetrizers `2` and `3` the real roots have
the square lengths `4` and `6`, and the lacing number is `1`. -/
theorem lacingNumber_typeHyperbolic : Witness.typeHyperbolic.lacingNumber = 1 :=
  (isIndecomposable_of_exists_lt (n := 1) fun i hi => by
    fin_cases i <;> first | exact absurd rfl hi | decide).lacingNumber_eq_div
      (i₀ := 1) (j₀ := 0) (by decide) (by decide)

end Lacing

section OtherNumbering

/-- The eight roots of type `B₂` in the numbering in which the first simple root is long. -/
theorem mem_roots_witness_typeB2 (β : Fin 2 → ℤ) :
    β ∈ Witness.typeB2.roots ↔ β ∈ [![1, 2], ![1, 1], ![1, 0], ![0, 1], ![0, -1], ![-1, 0],
      ![-1, -1], ![-1, -2]] := by
  have hW : List.map Witness.typeB2.rootOfWord
      [([1], 0), ([0], 1), ([], 0), ([], 1), ([1], 1), ([0], 0), ([0, 1], 1), ([1, 0], 0)]
      = [![1, 2], ![1, 1], ![1, 0], ![0, 1], ![0, -1], ![-1, 0], ![-1, -1], ![-1, -2]] := by
    decide
  rw [← hW]
  exact mem_roots_iff_of_words Witness.typeB2
    [([1], 0), ([0], 1), ([], 0), ([], 1), ([1], 1), ([0], 0), ([0, 1], 1), ([1, 0], 0)]
    (by decide) (by decide) β

/-- Type `B₂` with the first simple root long: the highest root is `α₁ + 2 α₂`, a long root. -/
theorem highestRoot_witness_typeB2 : Witness.typeB2.highestRoot = ![1, 2] :=
  highestRoot_eq_of_forall_mem mem_roots_witness_typeB2 (by decide) (by decide)

/-- Type `B₂` with the first simple root long: the highest short root is `α₁ + α₂`. -/
theorem highestShortRoot_witness_typeB2 : Witness.typeB2.highestShortRoot = ![1, 1] :=
  highestShortRoot_eq_of_forall_mem mem_roots_witness_typeB2 (by decide) (by decide) (by decide)

/-- The Coxeter number of type `B₂` is `4` also in the numbering in which the first simple root
is long. -/
theorem coxeterNumber_witness_typeB2 : Witness.typeB2.coxeterNumber = 4 := by
  rw [coxeterNumber, highestShortRoot_witness_typeB2]
  decide

/-- The dual Coxeter number of type `B₂` is `3` also in the numbering in which the first simple
root is long. -/
theorem dualCoxeterNumber_witness_typeB2 : Witness.typeB2.dualCoxeterNumber = 3 := by
  rw [dualCoxeterNumber, highestRoot_witness_typeB2]
  decide

/-- The lacing number of type `B₂` is `2` also in the numbering in which the first simple root
is long. -/
theorem lacingNumber_witness_typeB2 : Witness.typeB2.lacingNumber = 2 := by
  rw [lacingNumber_eq_of_forall_mem mem_roots_witness_typeB2
    (isIndecomposable_of_cartan_eq_C (n := 0) (by decide)) (β := ![1, 0]) (γ := ![0, 1])
    (by decide) (by decide) (by decide) (by decide)]
  decide

/-- Type `B₂` with the first simple root long: the square length of the highest root is the
lacing number times that of the highest short root, and the symmetrizers are the lacing number
and `1`. -/
theorem rootNorm_highestRoot_witness_typeB2 :
    Witness.typeB2.rootNorm Witness.typeB2.highestRoot =
        Witness.typeB2.lacingNumber * Witness.typeB2.rootNorm Witness.typeB2.highestShortRoot ∧
      Witness.typeB2.d 0 = Witness.typeB2.lacingNumber ∧ Witness.typeB2.d 1 = 1 := by
  rw [highestRoot_witness_typeB2, highestShortRoot_witness_typeB2, lacingNumber_witness_typeB2]
  decide

end OtherNumbering

section Comparison

variable {I : Type*} [Fintype I] (C : CartanDatum I)

/-- If all roots have the same square length, the Coxeter number is the dual Coxeter number. -/
theorem coxeterNumber_eq_dualCoxeterNumber_of_forall
    (h : ∀ β ∈ C.roots, ∀ γ ∈ C.roots, C.rootNorm β = C.rootNorm γ) :
    C.coxeterNumber = C.dualCoxeterNumber := by
  rw [coxeterNumber, dualCoxeterNumber, C.highestShortRoot_eq_highestRoot h]

/-- Type `B₂`, with roots of two lengths: the dual Coxeter number is smaller than the Coxeter
number. -/
theorem dualCoxeterNumber_lt_coxeterNumber_typeB2 :
    typeB2.dualCoxeterNumber < typeB2.coxeterNumber := by
  rw [typeB2_dualCoxeterNumber, typeB2_coxeterNumber]
  decide

/-- Type `G₂`, with roots of two lengths: the dual Coxeter number is smaller than the Coxeter
number. -/
theorem dualCoxeterNumber_lt_coxeterNumber_typeG2 :
    typeG2.dualCoxeterNumber < typeG2.coxeterNumber := by
  rw [typeG2_dualCoxeterNumber, typeG2_coxeterNumber]
  decide

/-- The lacing number of the decomposable type `A₁ × A₁` is `0`, the value of a datum that is
not indecomposable. -/
theorem lacingNumber_typeA1A1 : Witness.typeA1A1.lacingNumber = 0 :=
  lacingNumber_of_not_isIndecomposable not_isIndecomposable_typeA1A1

end Comparison

/-! #### The highest root and the dual Coxeter number of all types -/

section Types

open ComplementaryLemmas.CartanDatum FiniteTypes

section General

variable {I : Type*} [Fintype I] {C : CartanDatum I}

/-- The highest root takes the value `0` exactly for the data that are decomposable or not of finite
type. -/
theorem highestRoot_eq_zero_iff :
    C.highestRoot = 0 ↔ ¬ (C.IsIndecomposable ∧ C.IsFiniteType) := by
  rw [← exists_isGreatest_roots_iff]
  exact ⟨fun h hex => ne_zero_of_mem_roots (isGreatest_greatestRoot hex).1 h, greatestRoot_eq_zero⟩

/-- The dual Coxeter number takes the value `1` exactly for the data that are decomposable or not of
finite type; for the data of the simple Lie algebras it is at least `2`. -/
theorem dualCoxeterNumber_eq_one_iff :
    C.dualCoxeterNumber = 1 ↔ ¬ (C.IsIndecomposable ∧ C.IsFiniteType) := by
  refine ⟨fun h hC => ?_, fun h => ?_⟩
  · have hθ := hC.2.isGreatest_highestRoot hC.1
    obtain ⟨i, hi⟩ := C.exists_rootNorm_eq_of_mem_roots hθ.1
    classical
    have h0 : ∀ j, 1 ≤ C.highestRoot j := fun j => by
      have h1 : (Pi.single j 1 : I → ℤ) j ≤ C.highestRoot j := hθ.2 (C.single_mem_roots j) j
      rwa [Pi.single_eq_same] at h1
    have h1 : (C.d i : ℤ) ≤ C.form C.highestRoot C.rho := by
      refine le_trans ?_ (Finset.single_le_sum (f := fun j => C.highestRoot j * (C.d j * C.rho j))
        (fun j _ => mul_nonneg (zero_le_one.trans (h0 j)) (by simp [rho])) (Finset.mem_univ i))
      simpa [rho] using le_mul_of_one_le_left (Int.natCast_nonneg (C.d i)) (h0 i)
    have h2 : 1 ≤ C.corootPairing C.highestRoot C.rho := by
      rw [corootPairing, hi, Int.le_ediv_iff_mul_le (by have := C.d_pos i; omega)]
      omega
    rw [dualCoxeterNumber] at h
    omega
  · rw [dualCoxeterNumber, highestRoot_eq_zero_iff.2 h, corootPairing, form_zero_left, mul_zero,
      Int.zero_ediv]
    rfl

/-- The dual Coxeter number depends on the Cartan matrix alone: two Cartan data with the same Cartan
matrix have the same dual Coxeter number, whatever their symmetrizers. -/
theorem dualCoxeterNumber_eq_of_cartan_eq_cartan {C' : CartanDatum I} (h : C'.cartan = C.cartan) :
    C'.dualCoxeterNumber = C.dualCoxeterNumber :=
  dualCoxeterNumber_eq_of_cartan_eq h

open FurtherNotions FurtherNotions.QuantumGroup.CartanDatum in
/-- Link to the highest roots of root systems: in the root pairing of Mathlib formed by the roots of
an indecomposable datum of finite type, the highest root is the only one for the base of the simple
roots. -/
theorem exists_base_isHighestRoot_iff [DecidableEq I] (hC : C.IsFiniteType)
    (hind : C.IsIndecomposable) : ∃ (P : RootPairing C.roots ℤ (I → ℤ) (I → ℤ)) (b : P.Base),
      (∀ β : C.roots, P.root β = C.toWeight β) ∧
      (∀ β : C.roots, β ∈ b.support ↔ ∃ i, (β : I → ℤ) = Pi.single i 1) ∧
      ∀ β : C.roots, b.IsHighestRoot β ↔ (β : I → ℤ) = C.highestRoot := by
  have hb := dotProductEquiv_simpleRoot_single (C := C) ℤ
  have hroot : ∀ β : C.roots, (hC.rootPairing ℤ).root β = C.toWeight β := fun β =>
    funext fun i => by simpa using hC.rootPairing_root_apply (R := ℤ) β i
  have hs : ∀ β : C.roots, β ∈ (hC.baseOf _ hb).support ↔ ∃ i, (β : I → ℤ) = Pi.single i 1 := by
    intro β
    rw [show (hC.baseOf _ _).support = Finset.univ.map C.simpleIndex from rfl, Finset.mem_map]
    exact ⟨fun ⟨i, _, hi⟩ => ⟨i, hi ▸ C.coe_simpleIndex i⟩,
      fun ⟨i, hi⟩ => ⟨i, Finset.mem_univ i, Subtype.ext ((C.coe_simpleIndex i).trans hi.symm)⟩⟩
  refine ⟨hC.rootPairing ℤ, hC.baseOf _ hb, hroot, hs, fun β => ⟨fun h => ?_, fun h j => ?_⟩⟩
  · refine (C.highestRoot_eq_of_isGreatest ⟨β.2, fun γ hγ => ?_⟩).symm
    obtain ⟨d, hd⟩ := (hC.baseOf _ hb).exists_nat_of_mem_closure_root (h ⟨γ, hγ⟩)
    let W : (I → ℤ) →+ (I → ℤ) := ⟨⟨C.toWeight, C.toWeight_zero⟩, C.toWeight_add⟩
    have h1 : (β : I → ℤ) - γ = ∑ δ ∈ (hC.baseOf _ hb).support, d δ • (δ : I → ℤ) := by
      refine hC.toWeight_injective ?_
      rw [toWeight_sub, ← hroot β, ← hroot ⟨γ, hγ⟩, hd]
      exact ((map_sum W _ _).trans (Finset.sum_congr rfl fun δ _ => by
        rw [map_nsmul, hroot]
        rfl)).symm
    refine sub_nonneg.1 (h1 ▸ Finset.sum_nonneg fun δ hδ => nsmul_nonneg ?_ _)
    obtain ⟨i, hi⟩ := (hs δ).1 hδ
    exact hi ▸ Pi.single_nonneg.2 zero_le_one
  · rw [hroot, hroot, ← toWeight_sub, toWeight]
    refine sum_zsmul_mem_closure (S := (hC.rootPairing ℤ).root '' (hC.baseOf _ hb).support)
      (fun i => ⟨C.simpleIndex i, (hs _).2 ⟨i, C.coe_simpleIndex i⟩, ?_⟩)
      (sub_nonneg.2 (h ▸ (hC.isGreatest_highestRoot hind).2 j.2))
    rw [hroot, coe_simpleIndex, toWeight_single]

end General

/-! #### The table of the dual Coxeter numbers

A Cartan datum has `a i j = ⟨α_j, α_i^∨⟩`, Mathlib's Cartan matrices have `A i j = ⟨α_i, α_j^∨⟩`; so
the types `B_n` and `C_n` are given by the transposes of the matrices of Mathlib. -/

/-- Type `A_n`: the dual Coxeter number is `n + 1`. -/
theorem dualCoxeterNumber_cartanMatrix_A {n : ℕ} (C : CartanDatum (Fin n))
    (h : C.cartan = CartanMatrix.A n) : C.dualCoxeterNumber = n + 1 :=
  (dualCoxeterNumber_eq_of_cartan_eq (C := typeA n) h).trans (typeA_dualCoxeterNumber n)

/-- Type `B_n`, `n ≥ 2`: the dual Coxeter number is `2 n - 1`. -/
theorem dualCoxeterNumber_cartanMatrix_B {n : ℕ} (C : CartanDatum (Fin (n + 2)))
    (h : C.cartan = (CartanMatrix.B (n + 2)).transpose) :
    C.dualCoxeterNumber = 2 * (n + 2) - 1 :=
  (dualCoxeterNumber_eq_of_cartan_eq (C := typeB (n + 2)) h).trans dualCoxeterNumber_typeB

/-- Type `C_n`, `n ≥ 2`: the dual Coxeter number is `n + 1`. -/
theorem dualCoxeterNumber_cartanMatrix_C {n : ℕ} (C : CartanDatum (Fin (n + 2)))
    (h : C.cartan = (CartanMatrix.C (n + 2)).transpose) : C.dualCoxeterNumber = n + 2 + 1 :=
  (dualCoxeterNumber_eq_of_cartan_eq (C := typeC (n + 2)) h).trans (dualCoxeterNumber_typeC n)

/-- Type `D_n`, `n ≥ 4`: the dual Coxeter number is `2 n - 2`. -/
theorem dualCoxeterNumber_cartanMatrix_D {n : ℕ} (C : CartanDatum (Fin (n + 4)))
    (h : C.cartan = CartanMatrix.D (n + 4)) : C.dualCoxeterNumber = 2 * (n + 4) - 2 :=
  (dualCoxeterNumber_eq_of_cartan_eq (C := typeD (n + 4)) h).trans (dualCoxeterNumber_typeD n)

/-- Type `E₆`: the dual Coxeter number is `12`. -/
theorem dualCoxeterNumber_cartanMatrix_E₆ (C : CartanDatum (Fin 6))
    (h : C.cartan = CartanMatrix.E₆) : C.dualCoxeterNumber = 12 :=
  (dualCoxeterNumber_eq_of_cartan_eq (C := typeE6) h).trans dualCoxeterNumber_typeE6.2

/-- Type `E₇`: the dual Coxeter number is `18`. -/
theorem dualCoxeterNumber_cartanMatrix_E₇ (C : CartanDatum (Fin 7))
    (h : C.cartan = CartanMatrix.E₇) : C.dualCoxeterNumber = 18 :=
  (dualCoxeterNumber_eq_of_cartan_eq (C := typeE7) h).trans dualCoxeterNumber_typeE7.2

/-- Type `E₈`: the dual Coxeter number is `30`. -/
theorem dualCoxeterNumber_cartanMatrix_E₈ (C : CartanDatum (Fin 8))
    (h : C.cartan = CartanMatrix.E₈) : C.dualCoxeterNumber = 30 :=
  C.dualCoxeterNumber_eq_of_cartan_eq_E₈ (Equiv.refl _) fun i j => congrFun₂ h i j

/-- Type `F₄`: the dual Coxeter number is `9`. -/
theorem dualCoxeterNumber_cartanMatrix_F₄ (C : CartanDatum (Fin 4))
    (h : C.cartan = CartanMatrix.F₄) : C.dualCoxeterNumber = 9 :=
  (dualCoxeterNumber_eq_of_cartan_eq (C := typeF4) h).trans dualCoxeterNumber_typeF4.2

/-- Type `G₂`: the dual Coxeter number is `4`. -/
theorem dualCoxeterNumber_cartanMatrix_G₂ (C : CartanDatum (Fin 2))
    (h : C.cartan = CartanMatrix.G₂) : C.dualCoxeterNumber = 4 :=
  (dualCoxeterNumber_eq_of_cartan_eq (C := typeG2) h).trans typeG2_dualCoxeterNumber

/-! #### The dual Coxeter number and the Killing form -/

/-- In type `G₂` the sum of the squares `(β, γ)²` over all roots `β` is `h^∨ (θ, θ) (γ, γ)`, for
every `γ` in the root lattice. -/
theorem finsum_form_sq_typeG2 (γ : Fin 2 → ℤ) :
    ∑ᶠ β ∈ typeG2.roots, typeG2.form β (typeG2.toWeight γ) ^ 2 =
      typeG2.dualCoxeterNumber * typeG2.rootNorm typeG2.highestRoot * typeG2.rootNorm γ := by
  have h : typeG2.roots = ↑([![3, 2], ![3, 1], ![2, 1], ![1, 1], ![0, 1], ![1, 0], ![-1, 0],
      ![0, -1], ![-1, -1], ![-2, -1], ![-3, -1], ![-3, -2]] : List (Fin 2 → ℤ)).toFinset := by
    ext β
    rw [mem_roots_typeG2, List.coe_toFinset]
    rfl
  rw [h, finsum_mem_coe_finset, List.sum_toFinset _ (by decide), typeG2_dualCoxeterNumber,
    typeG2_highestRoot, show typeG2.rootNorm ![3, 2] = 6 by decide]
  simp [rootNorm, form, toWeight, simpleRoot, typeG2, CartanMatrix.G₂, Fin.sum_univ_two]
  ring

end Types

end CartanDatum

end QuantumGroup
