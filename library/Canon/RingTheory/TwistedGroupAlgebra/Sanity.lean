import Canon.RingTheory.TwistedGroupAlgebra
import Canon.Lemmas.RingTheory.PauliCocycle
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.LinearCombination

/-!
# Tests of the twisted group algebra
-/

namespace TwistedGroupAlgebraSanity

universe u v w

open TwistedGroupAlgebra

variable {K : Type u} [Field K] {G : Type v} [Group G]

/-- The defining product rule: `e_f * e_g = τ f g • e_(f * g)`. -/
theorem of_mul_of (τ : G → G → Kˣ) (f g : G) :
    of τ f * of τ g = (τ f g : K) • of τ (f * g) := by
  have h := RingQuot.mkAlgHom_rel K (show Rel K τ (FreeAlgebra.ι K f * FreeAlgebra.ι K g)
    ((τ f g : K) • FreeAlgebra.ι K (f * g)) from Or.inl ⟨f, g, rfl, rfl⟩)
  rw [map_mul, map_smul] at h
  exact h

/-- The generator of the identity of the group is the scalar `τ 1 1`. -/
theorem of_one (τ : G → G → Kˣ) :
    of τ 1 = (τ 1 1 : K) • (1 : TwistedGroupAlgebra K τ) := by
  have h := RingQuot.mkAlgHom_rel K (show Rel K τ (FreeAlgebra.ι K 1)
    (algebraMap K (FreeAlgebra K G) (τ 1 1)) from Or.inr ⟨rfl, rfl⟩)
  rw [AlgHom.commutes] at h
  exact h.trans (Algebra.algebraMap_eq_smul_one _)

/-- The identity of the twisted group algebra is `(τ 1 1)⁻¹ • e_1`. -/
theorem one_eq_smul_of (τ : G → G → Kˣ) :
    (1 : TwistedGroupAlgebra K τ) = (((τ 1 1)⁻¹ : Kˣ) : K) • of τ 1 := by
  rw [of_one, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]

/-- Two algebra homomorphisms out of the twisted group algebra that agree on the generators
are equal. -/
theorem algHom_ext (τ : G → G → Kˣ) {A : Type w} [Ring A] [Algebra K A]
    {φ ψ : TwistedGroupAlgebra K τ →ₐ[K] A} (h : ∀ g, φ (of τ g) = ψ (of τ g)) : φ = ψ := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  funext g
  exact h g

/-- The universal property: a family `ρ` of elements of a `K`-algebra with
`ρ f * ρ g = τ f g • ρ (f * g)` and `ρ 1 = τ 1 1 • 1` is the image of the generators under exactly
one algebra homomorphism from the twisted group algebra. -/
theorem existsUnique_algHom (τ : G → G → Kˣ) {A : Type w} [Ring A] [Algebra K A] (ρ : G → A)
    (hmul : ∀ f g, ρ f * ρ g = (τ f g : K) • ρ (f * g)) (hone : ρ 1 = (τ 1 1 : K) • (1 : A)) :
    ∃! φ : TwistedGroupAlgebra K τ →ₐ[K] A, ∀ g, φ (of τ g) = ρ g := by
  have H : ∀ ⦃a b : FreeAlgebra K G⦄, Rel K τ a b →
      FreeAlgebra.lift K ρ a = FreeAlgebra.lift K ρ b := by
    rintro a b (⟨f, g, rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · simp [hmul]
    · simp [hone, Algebra.algebraMap_eq_smul_one]
  refine ⟨RingQuot.liftAlgHom K ⟨FreeAlgebra.lift K ρ, H⟩, fun g => ?_, fun ψ hψ => ?_⟩
  · exact (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)
  · refine algHom_ext τ fun g => ?_
    rw [hψ g]
    exact ((RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)).symm

/-- For a 2-cocycle, `τ 1 g = τ 1 1`. -/
private theorem cocycle_one_left {τ : G → G → Kˣ}
    (hτ : ∀ f g h, τ f g * τ (f * g) h = τ g h * τ f (g * h)) (g : G) : τ 1 g = τ 1 1 := by
  have h := hτ 1 1 g
  rw [mul_one, one_mul] at h
  exact (mul_right_cancel h).symm

/-- For a 2-cocycle, `τ g 1 = τ 1 1`. -/
private theorem cocycle_one_right {τ : G → G → Kˣ}
    (hτ : ∀ f g h, τ f g * τ (f * g) h = τ g h * τ f (g * h)) (g : G) : τ g 1 = τ 1 1 := by
  have h := hτ g 1 1
  rw [mul_one, mul_one] at h
  exact mul_right_cancel h

/-- The twisted left translation by `f` on the finitely supported functions on `G`:
`e_γ ↦ τ f γ • e_(f * γ)`. -/
private noncomputable def leftOp (τ : G → G → Kˣ) (f : G) : Module.End K (G →₀ K) :=
  Finsupp.lsum K fun γ => (τ f γ : K) • Finsupp.lsingle (f * γ)

private theorem leftOp_single (τ : G → G → Kˣ) (f γ : G) (k : K) :
    leftOp τ f (Finsupp.single γ k) = Finsupp.single (f * γ) ((τ f γ : K) * k) := by
  simp [leftOp]

private theorem leftOp_mul {τ : G → G → Kˣ}
    (hτ : ∀ f g h, τ f g * τ (f * g) h = τ g h * τ f (g * h)) (f g : G) :
    leftOp τ f * leftOp τ g = (τ f g : K) • leftOp τ (f * g) := by
  refine Finsupp.lhom_ext fun γ k => ?_
  have h := congrArg (fun u : Kˣ => (u : K)) (hτ f g γ)
  simp only [Units.val_mul] at h
  rw [Module.End.mul_apply, leftOp_single, leftOp_single, LinearMap.smul_apply, leftOp_single,
    Finsupp.smul_single, smul_eq_mul, mul_assoc f g γ]
  congr 1
  linear_combination (-k) * h

private theorem leftOp_one {τ : G → G → Kˣ}
    (hτ : ∀ f g h, τ f g * τ (f * g) h = τ g h * τ f (g * h)) :
    leftOp τ 1 = (τ 1 1 : K) • (1 : Module.End K (G →₀ K)) := by
  refine Finsupp.lhom_ext fun γ k => ?_
  rw [leftOp_single, cocycle_one_left hτ, one_mul, LinearMap.smul_apply, Module.End.one_apply,
    Finsupp.smul_single, smul_eq_mul]

private theorem mul_mem_span (τ : G → G → Kˣ) {a b : TwistedGroupAlgebra K τ}
    (ha : a ∈ Submodule.span K (Set.range (of τ))) (hb : b ∈ Submodule.span K (Set.range (of τ))) :
    a * b ∈ Submodule.span K (Set.range (of τ)) := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, rfl⟩ := hx
    induction hb using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨g, rfl⟩ := hy
      rw [of_mul_of]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add y z _ _ hy hz => rw [mul_add]; exact Submodule.add_mem _ hy hz
    | smul c y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hy
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx

/-- The generators span the twisted group algebra, for any `τ`. -/
theorem span_range_of (τ : G → G → Kˣ) :
    Submodule.span K (Set.range (of τ)) = (⊤ : Submodule K (TwistedGroupAlgebra K τ)) := by
  refine eq_top_iff.2 ?_
  rintro x -
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective K (Rel K τ) x
  induction y using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    refine Submodule.smul_mem _ _ ?_
    have h1 : (1 : RingQuot (Rel K τ)) = (((τ 1 1)⁻¹ : Kˣ) : K) • of τ 1 := one_eq_smul_of τ
    rw [h1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  | grade1 g => exact Submodule.subset_span ⟨g, rfl⟩
  | mul a b ha hb =>
    rw [map_mul]
    exact mul_mem_span τ ha hb
  | add a b ha hb =>
    rw [map_add]
    exact Submodule.add_mem _ ha hb

/-- For a 2-cocycle `τ` the generators `e_g` are a basis of the twisted group algebra: it is
the space of finite sums of the `e_g`, as in the sources. -/
theorem exists_basis_of (τ : G → G → Kˣ)
    (hτ : ∀ f g h, τ f g * τ (f * g) h = τ g h * τ f (g * h)) :
    ∃ b : Module.Basis G K (TwistedGroupAlgebra K τ), ∀ g, b g = of τ g := by
  obtain ⟨φ, hφ, -⟩ := existsUnique_algHom τ (leftOp τ) (leftOp_mul hτ) (leftOp_one hτ)
  let ev : TwistedGroupAlgebra K τ →ₗ[K] (G →₀ K) :=
    (LinearMap.applyₗ (Finsupp.single (1 : G) (1 : K))).comp φ.toLinearMap
  have hli : LinearIndependent K (of τ) := by
    refine LinearIndependent.of_comp ev ?_
    have hev : ⇑ev ∘ of τ =
        (fun g : G => τ g 1) • ⇑(Finsupp.basisSingleOne (R := K) (ι := G)) := by
      funext g
      change φ (of τ g) (Finsupp.single 1 1) = τ g 1 • Finsupp.single g (1 : K)
      rw [hφ, leftOp_single, mul_one, mul_one, Units.smul_def, Finsupp.smul_single, smul_eq_mul,
        mul_one]
    rw [hev]
    exact (Finsupp.basisSingleOne (R := K) (ι := G)).linearIndependent.units_smul _
  exact ⟨Module.Basis.mk hli (span_range_of τ).ge, fun g => Module.Basis.mk_apply _ _ g⟩

/-- For a finite group and a 2-cocycle, the dimension of the twisted group algebra is the order
of the group. -/
theorem finrank_eq_card (τ : G → G → Kˣ)
    (hτ : ∀ f g h, τ f g * τ (f * g) h = τ g h * τ f (g * h)) :
    Module.finrank K (TwistedGroupAlgebra K τ) = Nat.card G := by
  obtain ⟨b, -⟩ := exists_basis_of τ hτ
  exact Module.finrank_eq_nat_card_basis b

/-- Every generator is invertible, for any `τ`. -/
theorem isUnit_of (τ : G → G → Kˣ) (g : G) : IsUnit (of τ g) := by
  have h1 : of τ g * of τ g⁻¹ = ((τ g g⁻¹ * τ 1 1 : Kˣ) : K) • (1 : TwistedGroupAlgebra K τ) := by
    rw [of_mul_of, mul_inv_cancel, of_one, smul_smul, Units.val_mul]
  have h2 : of τ g⁻¹ * of τ g = ((τ g⁻¹ g * τ 1 1 : Kˣ) : K) • (1 : TwistedGroupAlgebra K τ) := by
    rw [of_mul_of, inv_mul_cancel, of_one, smul_smul, Units.val_mul]
  refine isUnit_iff_exists_and_exists.2 ⟨⟨(((τ g g⁻¹ * τ 1 1)⁻¹ : Kˣ) : K) • of τ g⁻¹, ?_⟩,
    ⟨(((τ g⁻¹ g * τ 1 1)⁻¹ : Kˣ) : K) • of τ g⁻¹, ?_⟩⟩
  · rw [mul_smul_comm, h1, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  · rw [smul_mul_assoc, h2, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]

/-- The twisted group algebra is not zero exactly when `τ` is a 2-cocycle: for a `τ` that
violates the cocycle condition the relations collapse the algebra. -/
theorem nontrivial_iff (τ : G → G → Kˣ) :
    Nontrivial (TwistedGroupAlgebra K τ) ↔
      ∀ f g h, τ f g * τ (f * g) h = τ g h * τ f (g * h) := by
  constructor
  · intro hN f g h
    by_contra hne
    have key : ((τ f g * τ (f * g) h : Kˣ) : K) • of τ (f * g * h) =
        ((τ g h * τ f (g * h) : Kˣ) : K) • of τ (f * g * h) := by
      have h1 : of τ f * of τ g * of τ h =
          ((τ f g * τ (f * g) h : Kˣ) : K) • of τ (f * g * h) := by
        rw [of_mul_of, smul_mul_assoc, of_mul_of, smul_smul, Units.val_mul]
      have h2 : of τ f * (of τ g * of τ h) =
          ((τ g h * τ f (g * h) : Kˣ) : K) • of τ (f * g * h) := by
        rw [of_mul_of, mul_smul_comm, of_mul_of, smul_smul, Units.val_mul, mul_assoc f g h]
      rw [← h1, ← h2, mul_assoc]
    have hzero : of τ (f * g * h) = 0 := by
      rw [← sub_eq_zero, ← sub_smul] at key
      rcases smul_eq_zero.1 key with hc | hc
      · exact absurd (Units.ext (sub_eq_zero.1 hc)) hne
      · exact hc
    exact (isUnit_of τ (f * g * h)).ne_zero hzero
  · intro hτ
    obtain ⟨b, hb⟩ := exists_basis_of τ hτ
    exact nontrivial_of_ne (b 1) 0 (b.ne_zero 1)

/-- Modules are projective representations, one direction: an algebra homomorphism from the
twisted group algebra to a `K`-algebra, for instance the endomorphisms of a vector space, sends
the generators to invertible elements `ρ g` with `ρ f * ρ g = τ f g • ρ (f * g)`. -/
theorem isUnit_algHom_of_and_mul (τ : G → G → Kˣ) {A : Type w} [Ring A] [Algebra K A]
    (φ : TwistedGroupAlgebra K τ →ₐ[K] A) :
    (∀ g, IsUnit (φ (of τ g))) ∧
      ∀ f g, φ (of τ f) * φ (of τ g) = (τ f g : K) • φ (of τ (f * g)) :=
  ⟨fun g => (isUnit_of τ g).map φ, fun f g => by rw [← map_mul, of_mul_of, map_smul]⟩

/-- Modules are projective representations, the other direction: invertible operators `ρ g` on
a vector space with `ρ f * ρ g = τ f g • ρ (f * g)` are the action of the generators for exactly
one algebra homomorphism from the twisted group algebra to the endomorphisms. -/
theorem existsUnique_algHom_end (τ : G → G → Kˣ) {V : Type w} [AddCommGroup V] [Module K V]
    (ρ : G → Module.End K V) (hunit : ∀ g, IsUnit (ρ g))
    (hmul : ∀ f g, ρ f * ρ g = (τ f g : K) • ρ (f * g)) :
    ∃! φ : TwistedGroupAlgebra K τ →ₐ[K] Module.End K V, ∀ g, φ (of τ g) = ρ g := by
  refine existsUnique_algHom τ ρ hmul ?_
  have h := hmul 1 1
  rw [mul_one, ← smul_one_mul] at h
  exact (hunit 1).mul_left_injective h

/-- The twisted group algebra is recovered from the description in the sources: a `K`-algebra
with a basis `l` indexed by the group in which `l f * l g = τ f g • l (f * g)` is isomorphic to
it, by an isomorphism that sends the generators to the basis. -/
theorem exists_algEquiv_of_basis (τ : G → G → Kˣ) {B : Type w} [Ring B] [Algebra K B]
    (l : Module.Basis G K B) (hl : ∀ f g, l f * l g = (τ f g : K) • l (f * g)) :
    ∃ φ : TwistedGroupAlgebra K τ ≃ₐ[K] B, ∀ g, φ (of τ g) = l g := by
  have hτ : ∀ f g h, τ f g * τ (f * g) h = τ g h * τ f (g * h) := by
    intro f g h
    have h1 : l f * l g * l h = ((τ f g * τ (f * g) h : Kˣ) : K) • l (f * g * h) := by
      rw [hl, smul_mul_assoc, hl, smul_smul, Units.val_mul]
    have h2 : l f * (l g * l h) = ((τ g h * τ f (g * h) : Kˣ) : K) • l (f * g * h) := by
      rw [hl, mul_smul_comm, hl, smul_smul, Units.val_mul, mul_assoc f g h]
    rw [mul_assoc, h2, ← sub_eq_zero, ← sub_smul] at h1
    rcases smul_eq_zero.1 h1 with hc | hc
    · exact (Units.ext (sub_eq_zero.1 hc)).symm
    · exact absurd hc (l.ne_zero _)
  have hone : l 1 = (τ 1 1 : K) • (1 : B) := by
    have hu : LinearMap.mulLeft K ((((τ 1 1)⁻¹ : Kˣ) : K) • l 1) = LinearMap.id := by
      refine l.ext fun g => ?_
      rw [LinearMap.mulLeft_apply, smul_mul_assoc, hl, one_mul, smul_smul, cocycle_one_left hτ g,
        ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul, LinearMap.id_apply]
    have h1 := LinearMap.congr_fun hu 1
    rw [LinearMap.mulLeft_apply, mul_one, LinearMap.id_apply] at h1
    rw [← h1, smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]
  obtain ⟨φ, hφ, -⟩ := existsUnique_algHom τ l hl hone
  obtain ⟨b, hb⟩ := exists_basis_of τ hτ
  have hφe : φ.toLinearMap = (b.equiv l (Equiv.refl G)).toLinearMap := by
    refine b.ext fun g => ?_
    rw [AlgHom.toLinearMap_apply, LinearEquiv.coe_coe, Module.Basis.equiv_apply,
      Equiv.refl_apply, hb, hφ]
  have hbij : Function.Bijective φ := by
    have h : (φ : TwistedGroupAlgebra K τ → B) = b.equiv l (Equiv.refl G) :=
      funext fun x => LinearMap.congr_fun hφe x
    rw [h]
    exact (b.equiv l (Equiv.refl G)).bijective
  exact ⟨AlgEquiv.ofBijective φ hbij, fun g => hφ g⟩

/-- For the trivial cocycle the twisted group algebra is the group algebra. -/
theorem exists_algEquiv_monoidAlgebra (K : Type u) [Field K] (G : Type v) [Group G] :
    ∃ φ : TwistedGroupAlgebra K (fun _ _ : G => (1 : Kˣ)) ≃ₐ[K] MonoidAlgebra K G,
      ∀ g, φ (of (fun _ _ : G => (1 : Kˣ)) g) = MonoidAlgebra.of K G g := by
  obtain ⟨φ, hφ⟩ := exists_algEquiv_of_basis (fun _ _ : G => (1 : Kˣ)) (MonoidAlgebra.basis G K)
    (fun f g => by
      rw [MonoidAlgebra.basis_apply, MonoidAlgebra.basis_apply, MonoidAlgebra.basis_apply,
        MonoidAlgebra.single_mul_single, mul_one, Units.val_one, one_smul])
  exact ⟨φ, fun g => by rw [hφ, MonoidAlgebra.basis_apply, MonoidAlgebra.of_apply]⟩

/-- The twisted group algebra of the four-group `(ℤ/2)²` for the sign `(-1) ^ (a₂ * b₁)` is the
algebra of `2 × 2` complex matrices: the generator of `(a₁, a₂)` goes to the product
`X ^ a₁ * Z ^ a₂` of Pauli matrices. -/
theorem exists_algEquiv_pauli :
    ∃ φ : TwistedGroupAlgebra ℂ PauliRep.cocycle ≃ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ,
      ∀ a, φ (of PauliRep.cocycle a) = PauliRep.matrix a := by
  obtain ⟨φ, hφ, -⟩ := existsUnique_algHom PauliRep.cocycle PauliRep.matrix PauliRep.matrix_mul
    (by rw [PauliRep.matrix_one, PauliRep.cocycle_one_one, Units.val_one, one_smul])
  have hsurj : Function.Surjective φ := fun M =>
    ⟨((M 0 0 + M 1 1) / 2) • of PauliRep.cocycle (Multiplicative.ofAdd (0, 0)) +
      ((M 0 1 + M 1 0) / 2) • of PauliRep.cocycle (Multiplicative.ofAdd (1, 0)) +
      ((M 0 0 - M 1 1) / 2) • of PauliRep.cocycle (Multiplicative.ofAdd (0, 1)) +
      ((M 1 0 - M 0 1) / 2) • of PauliRep.cocycle (Multiplicative.ofAdd (1, 1)), by
      rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, hφ, hφ, hφ, hφ]
      exact (PauliRep.eq_smul_add M).symm⟩
  obtain ⟨b, -⟩ := exists_basis_of PauliRep.cocycle PauliRep.cocycle_cocycle
  have : FiniteDimensional ℂ (TwistedGroupAlgebra ℂ PauliRep.cocycle) := Module.Finite.of_basis b
  have hfin : Module.finrank ℂ (TwistedGroupAlgebra ℂ PauliRep.cocycle) =
      Module.finrank ℂ (Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [finrank_eq_card PauliRep.cocycle PauliRep.cocycle_cocycle, Module.finrank_matrix,
      Module.finrank_self, Nat.card_eq_fintype_card]
    rfl
  have hinj : Function.Injective φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := φ.toLinearMap) hfin).2 hsurj
  exact ⟨AlgEquiv.ofBijective φ ⟨hinj, hsurj⟩, fun a => hφ a⟩

/-- In the twisted group algebra of the four-group for the sign `(-1) ^ (a₂ * b₁)` the
generators of `(1, 0)` and `(0, 1)` anticommute, and do not commute, although the group is
commutative. -/
theorem of_pauli_anticommute :
    of PauliRep.cocycle (Multiplicative.ofAdd (1, 0)) *
        of PauliRep.cocycle (Multiplicative.ofAdd (0, 1)) =
      -(of PauliRep.cocycle (Multiplicative.ofAdd (0, 1)) *
        of PauliRep.cocycle (Multiplicative.ofAdd (1, 0))) ∧
    of PauliRep.cocycle (Multiplicative.ofAdd (1, 0)) *
        of PauliRep.cocycle (Multiplicative.ofAdd (0, 1)) ≠
      of PauliRep.cocycle (Multiplicative.ofAdd (0, 1)) *
        of PauliRep.cocycle (Multiplicative.ofAdd (1, 0)) := by
  obtain ⟨φ, hφ⟩ := exists_algEquiv_pauli
  have hxz : PauliRep.matrix (Multiplicative.ofAdd (1, 0)) *
      PauliRep.matrix (Multiplicative.ofAdd (0, 1)) = !![0, -1; 1, 0] := by
    rw [PauliRep.matrix_one_zero, PauliRep.matrix_zero_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hzx : PauliRep.matrix (Multiplicative.ofAdd (0, 1)) *
      PauliRep.matrix (Multiplicative.ofAdd (1, 0)) = !![0, 1; -1, 0] := by
    rw [PauliRep.matrix_one_zero, PauliRep.matrix_zero_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  constructor
  · apply φ.injective
    rw [map_neg, map_mul, map_mul, hφ, hφ, hxz, hzx]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · intro h
    have h' := congrArg φ h
    rw [map_mul, map_mul, hφ, hφ, hxz, hzx] at h'
    have h01 := congrFun (congrFun h' 0) 1
    norm_num at h01

/-- The twisted group algebra depends only on the cohomology class of the cocycle: if `τ` is
multiplied by the coboundary of `c : G → Kˣ`, the twisted group algebra is isomorphic to that of
`τ`, the generator of `g` going to `c g` times the generator of `g`. -/
theorem exists_algEquiv_coboundary (τ : G → G → Kˣ) (c : G → Kˣ) :
    ∃ φ : TwistedGroupAlgebra K (fun f g => τ f g * (c f * c g * (c (f * g))⁻¹)) ≃ₐ[K]
        TwistedGroupAlgebra K τ,
      ∀ g, φ (of (fun f g => τ f g * (c f * c g * (c (f * g))⁻¹)) g) = (c g : K) • of τ g := by
  set τ' : G → G → Kˣ := fun f g => τ f g * (c f * c g * (c (f * g))⁻¹) with hτ'
  have hc : ∀ f g, τ' f g * c (f * g) = c f * c g * τ f g := fun f g => by
    simp only [hτ']
    rw [mul_assoc, inv_mul_cancel_right, mul_comm]
  have hc1 : τ' 1 1 = c 1 * τ 1 1 := by
    simp only [hτ']
    rw [mul_one, mul_inv_cancel_right, mul_comm]
  obtain ⟨φ, hφ, -⟩ := existsUnique_algHom τ' (fun g => (c g : K) • of τ g)
    (fun f g => by
      rw [smul_mul_smul_comm, of_mul_of, smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul,
        ← Units.val_mul, hc])
    (by rw [of_one, smul_smul, ← Units.val_mul, hc1])
  obtain ⟨ψ, hψ, -⟩ := existsUnique_algHom τ (fun g => (((c g)⁻¹ : Kˣ) : K) • of τ' g)
    (fun f g => by
      have hu : (c f)⁻¹ * (c g)⁻¹ * τ' f g = τ f g * (c (f * g))⁻¹ := by
        rw [eq_mul_inv_iff_mul_eq, mul_assoc, hc, ← mul_assoc, ← mul_inv_rev, mul_comm (c g),
          inv_mul_cancel, one_mul]
      rw [smul_mul_smul_comm, of_mul_of, smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul,
        ← Units.val_mul, hu])
    (by
      rw [of_one, smul_smul, ← Units.val_mul, hc1, inv_mul_cancel_left])
  refine ⟨AlgEquiv.ofAlgHom φ ψ (algHom_ext τ fun g => ?_) (algHom_ext τ' fun g => ?_),
    fun g => hφ g⟩
  · rw [AlgHom.comp_apply, hψ, map_smul, hφ, smul_smul, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, one_smul, AlgHom.id_apply]
  · rw [AlgHom.comp_apply, hφ, map_smul, hψ, smul_smul, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, one_smul, AlgHom.id_apply]

omit [Group G] in
/-- A linear map that sends a basis to a linearly independent family is injective. -/
private theorem injective_of_linearIndependent_comp {M N : Type*} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (b : Module.Basis G K M) (f : M →ₗ[K] N)
    (h : LinearIndependent K (f ∘ b)) : Function.Injective f := by
  refine (injective_iff_map_eq_zero f).2 fun x hx => ?_
  have h0 : Finsupp.linearCombination K (f ∘ b) (b.repr x) = 0 := by
    rw [← Finsupp.apply_linearCombination, b.linearCombination_repr, hx]
  have h1 := linearIndependent_iff.1 h _ h0
  exact b.repr.map_eq_zero_iff.1 h1

end TwistedGroupAlgebraSanity
