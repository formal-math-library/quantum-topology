import Canon.RingTheory.ZPlusRing.Module
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Defs
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.FinCases

noncomputable section

namespace ZPlusModuleSanity

open ZPlusModule

universe u v w

section Helpers

variable {ι : Type u} {A : Type*} [Ring A]

/-- The regular Z₊-module: `A` over itself with the Z₊-basis of `A`. -/
def regular (R : ZPlusRing ι A) : ZPlusModule R ι A where
  basis := R.basis
  smul_nonneg i l k := R.isZPlusBasis i l k

/-- The zero module with the empty basis. -/
def zero (R : ZPlusRing ι A) : ZPlusModule R Empty Unit where
  basis := Module.Basis.empty Unit
  smul_nonneg _ l := l.elim

variable {R : ZPlusRing ι A} {L : Type v} {M : Type w} [AddCommGroup M] [Module A M]

/-- A Z₊-module with a basis vector `m_{l₀}` from which every basis vector is reached by the
action of `A` is indecomposable. -/
theorem isIndecomposable_of_cyclic (P : ZPlusModule R L M) (l₀ : L)
    (h : ∀ k, ∃ a : A, a • P.basis l₀ = P.basis k) : P.IsIndecomposable := by
  refine ⟨⟨l₀⟩, ?_⟩
  intro L₁ L₂ M₁ M₂ _ _ _ _ P₁ P₂ e
  by_contra hne
  rw [not_or, not_isEmpty_iff, not_isEmpty_iff] at hne
  obtain ⟨⟨x₁⟩, ⟨x₂⟩⟩ := hne
  have key : ∀ k, e.toLinearEquiv (P.basis k) =
      (h k).choose • e.toLinearEquiv (P.basis l₀) := by
    intro k
    rw [← map_smul, (h k).choose_spec]
  rcases hl : e.indexEquiv l₀ with y | y
  · have hk := key (e.indexEquiv.symm (Sum.inr x₂))
    rw [e.map_basis, e.map_basis, hl, Equiv.apply_symm_apply] at hk
    exact P₂.basis.ne_zero x₂ (by simpa [ZPlusModule.prod] using congrArg Prod.snd hk)
  · have hk := key (e.indexEquiv.symm (Sum.inl x₁))
    rw [e.map_basis, e.map_basis, hl, Equiv.apply_symm_apply] at hk
    exact P₁.basis.ne_zero x₁ (by simpa [ZPlusModule.prod] using congrArg Prod.fst hk)

/-- A Z₊-module in which every basis vector reaches every other under the action of `A` is
irreducible. -/
theorem isIrreducible_of_transitive (P : ZPlusModule R L M) [Nonempty L]
    (h : ∀ l k, ∃ a : A, a • P.basis l = P.basis k) : P.IsIrreducible := by
  refine ⟨‹_›, fun S hS => ?_⟩
  rcases S.eq_empty_or_nonempty with h0 | ⟨l, hl⟩
  · exact Or.inl h0
  · refine Or.inr (Set.eq_univ_of_forall fun k => ?_)
    obtain ⟨a, ha⟩ := h l k
    have hmem := hS a _ (Submodule.subset_span (Set.mem_image_of_mem P.basis hl))
    rwa [ha, P.basis.self_mem_span_image] at hmem

end Helpers

/-- The Z₊-ring `ℤ × ℤ = ℤ^{Fin 2}` with the basis of idempotents `e₀, e₁`. -/
def pairRing : ZPlusRing (Fin 2) (Fin 2 → ℤ) where
  basis := Pi.basisFun ℤ (Fin 2)
  isZPlusBasis i j k := by
    rw [Pi.basisFun_repr, Pi.basisFun_apply, Pi.basisFun_apply, Pi.mul_apply]
    simp only [Pi.single_apply]
    split_ifs <;> norm_num
  repr_one_nonneg k := by rw [Pi.basisFun_repr]; simp

/-- The shear `(v₀, v₁) ↦ (v₀ + v₁, v₁)` of `ℤ²`. -/
def shear : (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ) where
  toFun v := ![v 0 + v 1, v 1]
  invFun w := ![w 0 - w 1, w 1]
  map_add' v w := by ext i; fin_cases i <;> simp; ring
  map_smul' c v := by ext i; fin_cases i <;> simp; ring
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv w := by ext i; fin_cases i <;> simp

theorem shear_apply (v : Fin 2 → ℤ) : shear v = ![v 0 + v 1, v 1] := rfl

theorem shear_symm_apply (w : Fin 2 → ℤ) : shear.symm w = ![w 0 - w 1, w 1] := rfl

/-- The `ℤ`-basis `{e₀, e₀ + e₁}` of `ℤ²`. -/
def skewBasis : Module.Basis (Fin 2) ℤ (Fin 2 → ℤ) := (Pi.basisFun ℤ (Fin 2)).map shear

/-- The monoid ring `ℤM` with the basis of monoid elements. -/
def monoidRing (G : Type*) [Monoid G] : ZPlusRing G (MonoidAlgebra ℤ G) where
  basis := MonoidAlgebra.basis G ℤ
  isZPlusBasis g h k := by
    classical
    rw [MonoidAlgebra.basis_apply, MonoidAlgebra.basis_apply, MonoidAlgebra.single_mul_single,
      mul_one, ← MonoidAlgebra.basis_apply, Module.Basis.repr_self, Finsupp.single_apply]
    split_ifs <;> norm_num
  repr_one_nonneg g := by
    classical
    rw [MonoidAlgebra.one_def, ← MonoidAlgebra.basis_apply, Module.Basis.repr_self,
      Finsupp.single_apply]
    split_ifs <;> norm_num

theorem monoidRing_basis_mul (G : Type*) [Monoid G] (g h : G) :
    (monoidRing G).basis g * (monoidRing G).basis h = (monoidRing G).basis (g * h) := by
  show MonoidAlgebra.basis G ℤ g * MonoidAlgebra.basis G ℤ h = MonoidAlgebra.basis G ℤ (g * h)
  simp [MonoidAlgebra.single_mul_single]

/-- The standard basis of `ℤ²` makes it a Z₊-module over `ℤ × ℤ`, although most of its structure
constants (`e₀ e₁ = 0`) vanish. -/
theorem exists_zPlusModule_pairRing_basisFun :
    ∃ P : ZPlusModule pairRing (Fin 2) (Fin 2 → ℤ), P.basis = Pi.basisFun ℤ (Fin 2) :=
  ⟨regular pairRing, rfl⟩

/-- The basis `{e₀, e₀ + e₁}` of `ℤ²` is not a Z₊-module basis over `ℤ × ℤ`:
`e₁ (e₀ + e₁) = e₁ = (e₀ + e₁) - e₀` has a negative structure constant. -/
theorem not_zPlusModule_skewBasis :
    ¬ ∃ P : ZPlusModule pairRing (Fin 2) (Fin 2 → ℤ), P.basis = skewBasis := by
  rintro ⟨P, hP⟩
  have h := P.smul_nonneg 1 1 0
  have hc : skewBasis.repr (pairRing.basis 1 • skewBasis 1) 0 = -1 := by
    simp [skewBasis, shear_apply, shear_symm_apply, pairRing, Pi.basisFun_apply]
  rw [hP, hc] at h
  omega

/-- The zero module with the empty basis is a Z₊-module over every Z₊-ring. -/
theorem nonempty_zPlusModule_zero {ι A : Type*} [Ring A] (R : ZPlusRing ι A) :
    Nonempty (ZPlusModule R Empty Unit) :=
  ⟨zero R⟩

variable {ι : Type u} {A : Type*} [Ring A] {R : ZPlusRing ι A}

/-- The basis of `P ⊕ Q` is `{(m_l, 0)} ∪ {(0, n_k)}`. -/
theorem prod_basis_inl_inr {L L' M N : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N]
    [Module A N] (P : ZPlusModule R L M) (Q : ZPlusModule R L' N) (l : L) (k : L') :
    (P.prod Q).basis (Sum.inl l) = (P.basis l, 0) ∧
      (P.prod Q).basis (Sum.inr k) = (0, Q.basis k) := by
  simp [ZPlusModule.prod]

/-- The structure constants of `P ⊕ Q` are block diagonal: `bᵢ (m_l, 0)` has the coordinates of
`bᵢ m_l` on the first summand and none on the second. -/
theorem prod_structureConstants {L L' M N : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N]
    [Module A N] (P : ZPlusModule R L M) (Q : ZPlusModule R L' N) (i : ι) (l k : L) (k' : L') :
    (P.prod Q).basis.repr (R.basis i • (P.prod Q).basis (Sum.inl l)) (Sum.inl k) =
        P.basis.repr (R.basis i • P.basis l) k ∧
      (P.prod Q).basis.repr (R.basis i • (P.prod Q).basis (Sum.inl l)) (Sum.inr k') = 0 := by
  simp [ZPlusModule.prod]

/-- The zero Z₊-module is not indecomposable. -/
theorem not_isIndecomposable_zero (R : ZPlusRing ι A) : ¬ (zero R).IsIndecomposable :=
  fun ⟨⟨l⟩, _⟩ => l.elim

/-- A direct sum of two nonzero Z₊-modules is not indecomposable. -/
theorem not_isIndecomposable_prod {L L' : Type v} {M N : Type w} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] (P : ZPlusModule R L M) (Q : ZPlusModule R L' N)
    [Nonempty L] [Nonempty L'] : ¬ (P.prod Q).IsIndecomposable := by
  rintro ⟨-, h⟩
  rcases h L L' M N P Q ⟨LinearEquiv.refl A _, _root_.Equiv.refl _, fun _ => rfl⟩ with h | h
  · exact not_isEmpty_of_nonempty L h
  · exact not_isEmpty_of_nonempty L' h

/-- The regular Z₊-module of the monoid ring `ℤM` is indecomposable, for every monoid `M`. -/
theorem isIndecomposable_regular_monoidRing (G : Type*) [Monoid G] :
    (regular (monoidRing G)).IsIndecomposable :=
  isIndecomposable_of_cyclic _ 1 fun k => ⟨(monoidRing G).basis k, by
    show (monoidRing G).basis k * (monoidRing G).basis 1 = (monoidRing G).basis k
    rw [monoidRing_basis_mul, mul_one]⟩

/-- The regular Z₊-module of `ℤ[{0, 1}, ·]` is indecomposable, although as an `A`-module it splits
as `A b₀ ⊕ A (1 - b₀)` (`b₀` is an idempotent); the splitting does not respect the basis. -/
theorem isIndecomposable_regular_zmodTwo : (regular (monoidRing (ZMod 2))).IsIndecomposable :=
  isIndecomposable_regular_monoidRing (ZMod 2)

/-- The zero Z₊-module is not irreducible. -/
theorem not_isIrreducible_zero (R : ZPlusRing ι A) : ¬ (zero R).IsIrreducible :=
  fun ⟨⟨l⟩, _⟩ => l.elim

/-- The regular Z₊-module of the group ring `ℤG` is irreducible, for every group `G`. -/
theorem isIrreducible_regular_groupRing (G : Type*) [Group G] :
    (regular (monoidRing G)).IsIrreducible :=
  haveI : Nonempty G := ⟨1⟩
  isIrreducible_of_transitive _ fun l k => ⟨(monoidRing G).basis (k * l⁻¹), by
    show (monoidRing G).basis (k * l⁻¹) * (monoidRing G).basis l = (monoidRing G).basis k
    rw [monoidRing_basis_mul, inv_mul_cancel_right]⟩

/-- The regular Z₊-module of `ℤ[{0, 1}, ·]` is not irreducible: `ℤ b₀` is a Z₊-submodule, since
`b_g b₀ = b₀`. (It is indecomposable, `isIndecomposable_regular_zmodTwo`.) -/
theorem not_isIrreducible_regular_zmodTwo : ¬ (regular (monoidRing (ZMod 2))).IsIrreducible := by
  rintro ⟨-, h⟩
  set B := (monoidRing (ZMod 2)).basis with hB
  have hS : (regular (monoidRing (ZMod 2))).IsZPlusSubmodule {0} := by
    intro a x hx
    change x ∈ Submodule.span ℤ (B '' {0}) at hx
    change a * x ∈ Submodule.span ℤ (B '' {0})
    rw [Set.image_singleton, Submodule.mem_span_singleton] at hx ⊢
    obtain ⟨c, rfl⟩ := hx
    have key : LinearMap.mulRight ℤ (B 0) = (B.constr ℤ fun _ => (1 : ℤ)).smulRight (B 0) :=
      B.ext fun g => by simp [hB, monoidRing_basis_mul]
    refine ⟨c * B.constr ℤ (fun _ => (1 : ℤ)) a, ?_⟩
    have ha := LinearMap.congr_fun key a
    simp only [LinearMap.mulRight_apply, LinearMap.smulRight_apply] at ha
    rw [mul_smul_comm, ha, smul_smul]
  rcases h {0} hS with h0 | h0
  · exact Set.singleton_ne_empty _ h0
  · have h1 : (1 : ZMod 2) ∈ ({0} : Set (ZMod 2)) := h0 ▸ Set.mem_univ _
    exact absurd (Set.mem_singleton_iff.1 h1) (by decide)

section Inhabitants

/-- The cyclic group of order two, written multiplicatively. -/
abbrev CyclicTwo : Type := Multiplicative (ZMod 2)

/-- The group ring `ℤ[ℤ/2]` as a carrier type. -/
abbrev CyclicTwoRing : Type := MonoidAlgebra ℤ CyclicTwo

/-- The generator `g` of `ℤ/2`. -/
def cyclicTwoGen : CyclicTwo := Multiplicative.ofAdd 1

theorem cyclicTwoGen_mul_self : cyclicTwoGen * cyclicTwoGen = 1 := by decide

theorem cyclicTwoGen_ne_one : cyclicTwoGen ≠ 1 := by decide

/-- The basis element `b₁` of the monoid ring `ℤM` is the unit `1`. -/
theorem monoidRing_basis_one (G : Type*) [Monoid G] : (monoidRing G).basis 1 = 1 := by
  show MonoidAlgebra.basis G ℤ 1 = 1
  rw [MonoidAlgebra.basis_apply, MonoidAlgebra.one_def]

/-- The regular Z₊-module of the group ring `ℤ[ℤ/2]`: the ring acting on itself, with the
Z₊-basis `{1, g}` of group elements (rank 2); `g` swaps the two basis vectors.
See more: egno-tensor-categories, Definition 3.4.1 and Exercise 3.4.7(a) (Z₊-modules over `ℤG`). -/
def cyclicTwoRegular : ZPlusModule (monoidRing CyclicTwo) CyclicTwo CyclicTwoRing :=
  regular (monoidRing CyclicTwo)

/-- `g · 1 = g` in the regular module, i.e. the matrix of `g` swaps the basis. -/
theorem cyclicTwoRegular_gen_smul_one :
    (monoidRing CyclicTwo).basis cyclicTwoGen • cyclicTwoRegular.basis 1 =
      cyclicTwoRegular.basis cyclicTwoGen := by
  show (monoidRing CyclicTwo).basis cyclicTwoGen * (monoidRing CyclicTwo).basis 1 =
    (monoidRing CyclicTwo).basis cyclicTwoGen
  rw [monoidRing_basis_mul, mul_one]

/-- `g · g = 1` in the regular module. -/
theorem cyclicTwoRegular_gen_smul_gen :
    (monoidRing CyclicTwo).basis cyclicTwoGen • cyclicTwoRegular.basis cyclicTwoGen =
      cyclicTwoRegular.basis 1 := by
  show (monoidRing CyclicTwo).basis cyclicTwoGen * (monoidRing CyclicTwo).basis cyclicTwoGen =
    (monoidRing CyclicTwo).basis 1
  rw [monoidRing_basis_mul, cyclicTwoGen_mul_self]

/-- The regular `ℤ[ℤ/2]`-module is irreducible (EGNO Exercise 3.4.7(a): the trivial subgroup). -/
theorem cyclicTwoRegular_isIrreducible : cyclicTwoRegular.IsIrreducible :=
  isIrreducible_regular_groupRing CyclicTwo

/-- The regular `ℤ[ℤ/2]`-module is indecomposable (EGNO Exercise 3.4.3(i), one direction). -/
theorem cyclicTwoRegular_isIndecomposable : cyclicTwoRegular.IsIndecomposable :=
  isIndecomposable_regular_monoidRing CyclicTwo

/-- The regular Z₊-module of `ℤ × ℤ` with the idempotent basis `{e₀, e₁}` (rank 2).
See more: egno-tensor-categories, Definition 3.4.1. -/
def pairRegular : ZPlusModule pairRing (Fin 2) (Fin 2 → ℤ) := regular pairRing

/-- Multiplication by `g` on `ℤ[ℤ/2]`, as an `ℤ[ℤ/2]`-linear map (the ring is commutative). -/
def cyclicTwoGenMul : CyclicTwoRing →ₗ[CyclicTwoRing] CyclicTwoRing where
  toFun x := (monoidRing CyclicTwo).basis cyclicTwoGen * x
  map_add' x y := mul_add _ x y
  map_smul' a x := by
    simp only [smul_eq_mul, RingHom.id_apply]
    exact mul_left_comm _ a x

theorem cyclicTwoGenMul_apply (x : CyclicTwoRing) :
    cyclicTwoGenMul x = (monoidRing CyclicTwo).basis cyclicTwoGen * x := rfl

theorem cyclicTwoGenMul_involutive : Function.Involutive cyclicTwoGenMul := by
  intro x
  rw [cyclicTwoGenMul_apply, cyclicTwoGenMul_apply, ← mul_assoc, monoidRing_basis_mul,
    cyclicTwoGen_mul_self, monoidRing_basis_one, one_mul]

/-- The swap `1 ↔ g` of the Z₊-basis of the regular `ℤ[ℤ/2]`-module: multiplication by `g`, an
`ℤ[ℤ/2]`-linear automorphism carrying the basis vector `h` to `g h`. A non-identity
self-equivalence of Z₊-modules (`cyclicTwoSwap_indexEquiv_one_ne`).
See more: egno-tensor-categories, §3.4, unnumbered (following Definition 3.4.1). -/
def cyclicTwoSwap : cyclicTwoRegular.Equiv cyclicTwoRegular where
  toLinearEquiv := LinearEquiv.ofInvolutive cyclicTwoGenMul cyclicTwoGenMul_involutive
  indexEquiv := _root_.Equiv.mulLeft cyclicTwoGen
  map_basis l := by
    show (monoidRing CyclicTwo).basis cyclicTwoGen * (monoidRing CyclicTwo).basis l =
      (monoidRing CyclicTwo).basis (cyclicTwoGen * l)
    exact monoidRing_basis_mul CyclicTwo _ _

/-- The swap sends the basis index `1` to `g`. -/
theorem cyclicTwoSwap_indexEquiv_one : cyclicTwoSwap.indexEquiv 1 = cyclicTwoGen := by
  show cyclicTwoGen * 1 = cyclicTwoGen
  exact mul_one _

/-- The swap is not the identity equivalence. -/
theorem cyclicTwoSwap_indexEquiv_one_ne : cyclicTwoSwap.indexEquiv 1 ≠ 1 := by
  rw [cyclicTwoSwap_indexEquiv_one]
  exact cyclicTwoGen_ne_one

/-- The swap is an involution on the index set. -/
theorem cyclicTwoSwap_indexEquiv_indexEquiv (l : CyclicTwo) :
    cyclicTwoSwap.indexEquiv (cyclicTwoSwap.indexEquiv l) = l := by
  show cyclicTwoGen * (cyclicTwoGen * l) = l
  rw [← mul_assoc, cyclicTwoGen_mul_self, one_mul]

end Inhabitants

/-- In the regular Z₊-module of `ℤ[{0, 1}, ·]` the index set `{0}` spans a Z₊-submodule, since
`b_g b₀ = b₀` for both `g` (the structure constants `a^1_{g0}` vanish).
Catalogue: qt-def-irreducible-z-module. -/
theorem isZPlusSubmodule_regular_zmodTwo_zero :
    (regular (monoidRing (ZMod 2))).IsZPlusSubmodule {0} := by
  set B := (monoidRing (ZMod 2)).basis with hB
  intro a x hx
  change x ∈ Submodule.span ℤ (B '' {0}) at hx
  change a * x ∈ Submodule.span ℤ (B '' {0})
  rw [Set.image_singleton, Submodule.mem_span_singleton] at hx ⊢
  obtain ⟨c, rfl⟩ := hx
  have key : LinearMap.mulRight ℤ (B 0) = (B.constr ℤ fun _ => (1 : ℤ)).smulRight (B 0) :=
    B.ext fun g => by simp [hB, monoidRing_basis_mul]
  refine ⟨c * B.constr ℤ (fun _ => (1 : ℤ)) a, ?_⟩
  have ha := LinearMap.congr_fun key a
  simp only [LinearMap.mulRight_apply, LinearMap.smulRight_apply] at ha
  rw [mul_smul_comm, ha, smul_smul]

/-- In the regular Z₊-module of `ℤ[{0, 1}, ·]` the index set `{1}` does not span a Z₊-submodule:
`b₀ b₁ = b₀` leaves the span of `b₁` (the structure constant `a^0_{01} = 1` is nonzero).
Catalogue: qt-def-irreducible-z-module. -/
theorem not_isZPlusSubmodule_regular_zmodTwo_one :
    ¬ (regular (monoidRing (ZMod 2))).IsZPlusSubmodule {1} := by
  intro h
  have hmem := h ((monoidRing (ZMod 2)).basis 0) _
    (Submodule.subset_span (Set.mem_image_of_mem _ (Set.mem_singleton (1 : ZMod 2))))
  change (monoidRing (ZMod 2)).basis 0 * (monoidRing (ZMod 2)).basis 1 ∈
    Submodule.span ℤ ((monoidRing (ZMod 2)).basis '' {1}) at hmem
  rw [monoidRing_basis_mul, mul_one, Module.Basis.self_mem_span_image] at hmem
  exact absurd (Set.mem_singleton_iff.1 hmem) (by decide)

/-- Value of `IsZPlusSubmodule` on the regular Z₊-module of `ℤ[{0, 1}, ·]`: true at `{0}` (rules
out the value ⸤always False⸥) and false at `{1}` (rules out ⸤always True⸥).
Catalogue: qt-def-irreducible-z-module. -/
theorem isZPlusSubmodule_regular_zmodTwo :
    (regular (monoidRing (ZMod 2))).IsZPlusSubmodule {0} ∧
      ¬ (regular (monoidRing (ZMod 2))).IsZPlusSubmodule {1} :=
  ⟨isZPlusSubmodule_regular_zmodTwo_zero, not_isZPlusSubmodule_regular_zmodTwo_one⟩

end ZPlusModuleSanity

end
