/-
Tests for cp-rigid tensor categories.
-/
import Canon.PrTensor.CpRigidTensorCategory
import Canon.PrTensor.Basic.Sanity
import Canon.PrTensor.TensorCategory.Sanity
import Canon.CategoryTheory.Monoidal.Braided.Dualizability

namespace PrTensor

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe u

section Link

variable (k : Type u) [Field k] (A : Type (u + 1)) [Category.{u} A] [Preadditive A]
  [Linear k A] [MonoidalCategory A]

/-- The named notion is the cp-rigidity on which the Morita theories of this folder are
built, `PrTensor.IsCpRigid`, a class that extends `PrTensor.IsPrTensor`. -/
theorem isCpRigidTensorCategory_iff_isCpRigid : IsCpRigidTensorCategory k A ↔ IsCpRigid k A :=
  ⟨fun ⟨h1, h2, h3⟩ =>
      { toIsPrTensor := (isTensorCategory_iff_isPrTensor k A).1 h1
        hasEnoughCompactProjectives := h2
        hasRightDual_of_isCompactProjective := fun c hc => (h3 c hc).2
        hasLeftDual_of_isCompactProjective := fun c hc => (h3 c hc).1 },
    fun h => ⟨(isTensorCategory_iff_isPrTensor k A).2 h.toIsPrTensor,
      h.hasEnoughCompactProjectives, fun c hc =>
        ⟨h.hasLeftDual_of_isCompactProjective c hc,
          h.hasRightDual_of_isCompactProjective c hc⟩⟩⟩

end Link

section Vect

variable (k : Type u) [Field k]

/-- Vector spaces with the usual tensor product form a cp-rigid tensor category. -/
theorem moduleCat_isCpRigidTensorCategory : IsCpRigidTensorCategory k (ModuleCat.{u} k) :=
  (isCpRigidTensorCategory_iff_isCpRigid k _).2 (moduleCat_isCpRigid k)

/-- The cp-rigid tensor category of vector spaces is not rigid: it contains the space of
finitely supported sequences, which has neither a right dual nor a left dual. This is the
reason for asking duals of the compact projective objects only. -/
theorem moduleCat_isCpRigidTensorCategory_and_isEmpty_hasDual_finsupp :
    IsCpRigidTensorCategory k (ModuleCat.{u} k) ∧
      IsEmpty (HasRightDual (ModuleCat.of k (ℕ →₀ k))) ∧
      IsEmpty (HasLeftDual (ModuleCat.of k (ℕ →₀ k))) :=
  ⟨moduleCat_isCpRigidTensorCategory k, isEmpty_hasRightDual_moduleCat_finsupp k,
    isEmpty_hasLeftDual_moduleCat_finsupp k⟩

/-- Finite-dimensional vector spaces, in which every object has both duals, do not form a
cp-rigid tensor category: they are not a tensor category in the presentable setting. -/
theorem not_isCpRigidTensorCategory_fgModuleCat :
    ¬ IsCpRigidTensorCategory k (FGModuleCat.{u} k) :=
  fun h => not_isCpRigid_fgModuleCat k ((isCpRigidTensorCategory_iff_isCpRigid k _).1 h)

/-- Vector spaces with an idempotent endomorphism form a tensor category in the presentable
setting with enough compact projectives that is not cp-rigid: the line on which the
idempotent is zero is compact projective and has no dual. -/
theorem not_isCpRigidTensorCategory_action_withZero_unit :
    ¬ IsCpRigidTensorCategory k (Action (ModuleCat.{u} k) (WithZero Unit)) :=
  fun h => not_isCpRigid_action_withZero_unit k
    ((isCpRigidTensorCategory_iff_isCpRigid k _).1 h)

/-- Right duals of the compact projective objects are not enough: the functors from the
unbounded monotone maps `ℕ → ℕ` to vector spaces, with Day convolution, have them and are
not a cp-rigid tensor category. -/
theorem not_isCpRigidTensorCategory_monotoneDay :
    ¬ IsCpRigidTensorCategory k (PrTensorLemmas.MonotoneDay k) :=
  fun h => not_isCpRigid_monotoneDay k ((isCpRigidTensorCategory_iff_isCpRigid k _).1 h)

/-- Left duals of the compact projective objects are not enough either. -/
theorem not_isCpRigidTensorCategory_monotoneDayMop :
    ¬ IsCpRigidTensorCategory k (PrTensorLemmas.MonotoneDayMop k) :=
  fun h => not_isCpRigid_monotoneDayMop k ((isCpRigidTensorCategory_iff_isCpRigid k _).1 h)

end Vect

section CommAlgebra

variable (k : Type u) [Field k] (R : Type u) [CommRing R] [Algebra k R]

/-- Modules over a commutative `k`-algebra, with the tensor product over the algebra, form a
cp-rigid tensor category over `k`. -/
theorem moduleCat_isCpRigidTensorCategory_of_algebra :
    IsCpRigidTensorCategory k (ModuleCat.{u} R) :=
  (isCpRigidTensorCategory_iff_isCpRigid k _).2 (moduleCat_isCpRigid_of_algebra k R)

/-- Duals are asked of the compact projective objects, not of all compact objects: modules
over the polynomial ring form a cp-rigid tensor category in which the compact object
`k[X] ⧸ (X)` has neither dual. -/
theorem polynomial_isCpRigidTensorCategory_and_isEmpty_hasDual_quotient :
    IsCpRigidTensorCategory k (ModuleCat.{u} (Polynomial k)) ∧
      IsFinitelyPresentable.{u} (ModuleCat.of (Polynomial k)
        (Polynomial k ⧸ Ideal.span {(Polynomial.X : Polynomial k)})) ∧
      IsEmpty (HasRightDual (ModuleCat.of (Polynomial k)
        (Polynomial k ⧸ Ideal.span {(Polynomial.X : Polynomial k)}))) ∧
      IsEmpty (HasLeftDual (ModuleCat.of (Polynomial k)
        (Polynomial k ⧸ Ideal.span {(Polynomial.X : Polynomial k)}))) :=
  ⟨moduleCat_isCpRigidTensorCategory_of_algebra k (Polynomial k),
    isFinitelyPresentable_and_isEmpty_hasDual_polynomial_quotient k⟩

end CommAlgebra

section General

variable (k : Type u) [Field k] (A : Type (u + 1)) [Category.{u} A] [Preadditive A]
  [Linear k A] [MonoidalCategory A]

/-- The second condition of the source gives the same notion: a tensor category is cp-rigid
exactly when it is cocomplete and some small family of compact projective objects, each with
a right dual and a left dual, generates it under small colimits. -/
theorem isCpRigidTensorCategory_iff_exists_generators (hA : IsTensorCategory k A) :
    IsCpRigidTensorCategory k A ↔ HasColimitsOfSize.{u, u} A ∧ ∃ (ι : Type u) (G : ι → A),
      (∀ i, IsCompactProjective k (G i)) ∧
        (ObjectProperty.ofObj G).colimitsClosure (fun J : Cat.{u, u} => (J : Type u)) = ⊤ ∧
        ∀ i, Nonempty (HasRightDual (G i)) ∧ Nonempty (HasLeftDual (G i)) :=
  have : IsPrTensor k A := (isTensorCategory_iff_isPrTensor k A).1 hA
  (isCpRigidTensorCategory_iff_isCpRigid k A).trans (isCpRigid_iff_exists_generators k A)

/-- A cp-rigid tensor category is locally finitely presentable. -/
theorem isLocallyFinitelyPresentable_of_isCpRigidTensorCategory
    (h : IsCpRigidTensorCategory k A) : IsLocallyFinitelyPresentable.{u} A :=
  have : IsCpRigid k A := (isCpRigidTensorCategory_iff_isCpRigid k A).1 h
  isLocallyFinitelyPresentable_of_isCpRigid k A

/-- In a cp-rigid tensor category the compact projective objects are closed under the
tensor product as far as duals go: a product of two of them has both duals. -/
theorem nonempty_hasDual_tensor_of_isCpRigidTensorCategory (h : IsCpRigidTensorCategory k A)
    {x y : A} (hx : IsCompactProjective k x) (hy : IsCompactProjective k y) :
    Nonempty (HasRightDual (x ⊗ y)) ∧ Nonempty (HasLeftDual (x ⊗ y)) :=
  have : IsCpRigid k A := (isCpRigidTensorCategory_iff_isCpRigid k A).1 h
  nonempty_hasDual_tensor_of_isCpRigid k A hx hy

/-- In a cp-rigid tensor category the tensor product with a compact projective object has
adjoints on both sides, the tensor products with its two duals. -/
theorem isLeftAdjoint_and_isRightAdjoint_tensorLeft_of_isCpRigidTensorCategory
    (h : IsCpRigidTensorCategory k A) (x : A) (hx : IsCompactProjective k x) :
    (tensorLeft x).IsLeftAdjoint ∧ (tensorLeft x).IsRightAdjoint :=
  have : IsCpRigid k A := (isCpRigidTensorCategory_iff_isCpRigid k A).1 h
  isLeftAdjoint_and_isRightAdjoint_tensorLeft_of_isCpRigid k A x hx

end General

section OlderForm

variable (k : Type u) [Field k] (A : CategoryTheory.Pr.{u, u, u + 1} k) [MonoidalCategory A]

/-- For a monoidal object of the bicategory `CategoryTheory.Pr k` whose tensor product is
cocontinuous and linear in each variable, the condition `CategoryTheory.Pr.IsCPRigid` of that
development is the notion of this file. -/
theorem pr_isCPRigid_iff_isCpRigidTensorCategory [CategoryTheory.Pr.IsTensorCategory k A] :
    CategoryTheory.Pr.IsCPRigid A ↔ IsCpRigidTensorCategory k A := by
  rw [isCpRigidTensorCategory_iff_isCpRigid]
  have h := CategoryTheory.Pr.IsTensorCategory.isBilinearCocontinuous_tensor (k := k) (A := A)
  have hl : ∀ x : A, ∃ _ : (tensorLeft x).Additive,
      (tensorLeft x).Linear k ∧ PreservesColimitsOfSize.{u, u} (tensorLeft x) := h.1
  have hr : ∀ y : A, ∃ _ : (tensorRight y).Additive,
      (tensorRight y).Linear k ∧ PreservesColimitsOfSize.{u, u} (tensorRight y) := h.2
  have hmp : MonoidalPreadditive A :=
    { whiskerLeft_zero := fun {x y z} => by
        obtain ⟨_, -⟩ := hl x
        exact (tensorLeft x).map_zero y z
      zero_whiskerRight := fun {x y z} => by
        obtain ⟨_, -⟩ := hr x
        exact (tensorRight x).map_zero y z
      whiskerLeft_add := fun {x y z} f g => by
        obtain ⟨_, -⟩ := hl x
        exact (tensorLeft x).map_add
      add_whiskerRight := fun {x y z} f g => by
        obtain ⟨_, -⟩ := hr x
        exact (tensorRight x).map_add }
  have hT : IsPrTensor k A :=
    { locallyPresentable := inferInstance
      monoidalPreadditiveB := hmp
      monoidalLinear :=
        { whiskerLeft_smul := fun x {y z} a f => by
            obtain ⟨_, _, -⟩ := hl x
            exact (tensorLeft x).map_smul a f
          smul_whiskerRight := fun a {x y} f z => by
            obtain ⟨_, _, -⟩ := hr z
            exact (tensorRight z).map_smul a f }
      preservesColimits_tensorLeft := fun x => (hl x).2.2
      preservesColimits_tensorRight := fun y => (hr y).2.2 }
  have hcolim : HasColimitsOfSize.{u, u} A := by
    obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{u} A
    infer_instance
  constructor
  · rintro ⟨⟨P, hP, hcp, hclosure⟩, hdual⟩
    have : Small.{u} (Subtype P) := hP
    refine
      { toIsPrTensor := hT
        hasEnoughCompactProjectives :=
          ⟨hcolim, Shrink.{u} (Subtype P), fun i => ((equivShrink (Subtype P)).symm i).1,
            fun i => hcp _ ((equivShrink (Subtype P)).symm i).2, ?_⟩
        hasRightDual_of_isCompactProjective := fun c hc => (hdual c hc).2
        hasLeftDual_of_isCompactProjective := fun c hc => (hdual c hc).1 }
    have hPG : ObjectProperty.ofObj (fun i : Shrink.{u} (Subtype P) =>
        ((equivShrink (Subtype P)).symm i).1) = P := by
      ext X
      rw [ObjectProperty.ofObj_iff]
      exact ⟨fun ⟨i, hi⟩ => hi ▸ ((equivShrink (Subtype P)).symm i).2,
        fun hX => ⟨equivShrink (Subtype P) ⟨X, hX⟩, by simp⟩⟩
    rw [hPG]
    exact hclosure
  · intro h
    obtain ⟨-, ι, G, hG, hclosure⟩ := h.hasEnoughCompactProjectives
    exact ⟨⟨ObjectProperty.ofObj G, inferInstance, fun X hX => by
        obtain ⟨i⟩ := hX
        exact hG i, hclosure⟩,
      fun c hc => ⟨h.hasLeftDual_of_isCompactProjective c hc,
        h.hasRightDual_of_isCompactProjective c hc⟩⟩

end OlderForm

end PrTensor
