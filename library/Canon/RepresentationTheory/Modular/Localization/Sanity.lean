import Canon.RepresentationTheory.Modular.Localization
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.RingTheory.Spectrum.Prime.RingHom

universe u

open CategoryTheory Opposite Limits Polynomial TrivSqZeroExt

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Algebra

variable {k : Type u} [Field k]

/-- The square of the augmentation ideal `(ε)` of the dual numbers is zero. -/
theorem dualNumber_eq_zero_of_mem_ker_sq {z : DualNumber k}
    (hz : z ∈ RingHom.ker (fstHom k k k) ^ 2) : z = 0 := by
  have hle : RingHom.ker (fstHom k k k) ^ 2 ≤ ⊥ := by
    rw [sq, Ideal.mul_le]
    intro r hr s hs
    rw [RingHom.mem_ker, fstHom_apply] at hr hs
    rw [Ideal.mem_bot, ← inl_fst_add_inr_snd_eq r, ← inl_fst_add_inr_snd_eq s, hr, hs, inl_zero,
      zero_add, zero_add, inr_mul_inr]
  simpa using hle hz

/-- `k[ε]/𝔪² → k[ε]`, induced by the identity. -/
noncomputable def dualNumberTruncTwo :
    CentralTruncation (AlgHom.id k (DualNumber k)) (fstHom k k k) 2 →ₐ[k] DualNumber k :=
  RingQuot.liftAlgHom k ⟨AlgHom.id k (DualNumber k), by
    rintro _ _ ⟨z, hz, rfl, rfl⟩
    simpa using dualNumber_eq_zero_of_mem_ker_sq hz⟩

/-- Sanity (truncation): `ε ≠ 0` in `k[ε]/𝔪²`, since `𝔪² = 0`; the truncation uses `𝔪ⁿ`, not `𝔪`.
Catalogue: rt-def-categories-generalized-character-frobenius-center. -/
theorem dualNumber_truncTwo_eps_ne_zero :
    (RingQuot.mkAlgHom k _ (DualNumber.eps : DualNumber k) :
      CentralTruncation (AlgHom.id k (DualNumber k)) (fstHom k k k) 2) ≠ 0 := by
  intro h
  have h1 := congrArg dualNumberTruncTwo h
  simp only [dualNumberTruncTwo, RingQuot.liftAlgHom_mkAlgHom_apply, map_zero] at h1
  simpa using congrArg TrivSqZeroExt.snd h1

/-- Sanity (truncation): `ε = 0` in `k[ε]/𝔪 = k`.
Catalogue: rt-def-categories-generalized-character-frobenius-center. -/
theorem dualNumber_truncOne_eps :
    (RingQuot.mkAlgHom k _ (DualNumber.eps : DualNumber k) :
      CentralTruncation (AlgHom.id k (DualNumber k)) (fstHom k k k) 1) = 0 := by
  have h : (RingQuot.mkAlgHom k _ (DualNumber.eps : DualNumber k) :
      CentralTruncation (AlgHom.id k (DualNumber k)) (fstHom k k k) 1) = RingQuot.mkAlgHom k _ 0 :=
    RingQuot.mkAlgHom_rel k ⟨DualNumber.eps, by simp, rfl, rfl⟩
  rwa [map_zero] at h

/-- Sanity (completion, non-instance): the family `(0, 0, ε, 0, 0, …)` is not compatible
(`0 ↦ 0 ≠ ε` under `k[ε]/𝔪³ → k[ε]/𝔪²`), so it is not in the completion.
Catalogue: rt-def-categories-generalized-character-frobenius-center. -/
theorem dualNumber_not_mem_centralCompletion :
    (fun n => if n = 2 then RingQuot.mkAlgHom k _ (DualNumber.eps : DualNumber k) else 0 :
      ∀ n : ℕ, CentralTruncation (AlgHom.id k (DualNumber k)) (fstHom k k k) n) ∉
      centralCompletion (AlgHom.id k (DualNumber k)) (fstHom k k k) := by
  intro h
  have h2 : CentralTruncation.map _ _ (Nat.le_succ 2)
      (if 3 = 2 then RingQuot.mkAlgHom k _ (DualNumber.eps : DualNumber k) else 0) =
      if 2 = 2 then RingQuot.mkAlgHom k _ (DualNumber.eps : DualNumber k) else 0 := h 2
  simp only [show (3 : ℕ) ≠ 2 by decide, if_false, if_true, map_zero] at h2
  exact dualNumber_truncTwo_eps_ne_zero h2.symm

/-- Sanity (completion, agreement): the image `(a mod 𝔪ⁿ)ₙ` of every `a ∈ A` is compatible.
Catalogue: rt-def-categories-generalized-character-frobenius-center. -/
theorem mk_mem_centralCompletion {Z A : Type*} [CommRing Z] [Ring A] [Algebra k Z] [Algebra k A]
    (ι : Z →ₐ[k] A) (ζ : Z →ₐ[k] k) (a : A) :
    (fun n => (RingQuot.mkAlgHom k _ a : CentralTruncation ι ζ n)) ∈ centralCompletion ι ζ := by
  show ∀ n : ℕ, _
  intro n
  simp [CentralTruncation.map]

/-- Specialization: in `k[X]` specialised at the character `X ↦ a`, `X = a`.
Catalogue: rt-def-categories-generalized-character-frobenius-center. -/
theorem specialization_polynomial_X (a : k) :
    (RingQuot.mkAlgHom k _ (X : k[X]) : Specialization (AlgHom.id k k[X]) (aeval a)) =
      algebraMap k _ a := by
  have h : (RingQuot.mkAlgHom k _ (X - C a : k[X]) :
      Specialization (AlgHom.id k k[X]) (aeval a)) = RingQuot.mkAlgHom k _ 0 :=
    RingQuot.mkAlgHom_rel k ⟨X - C a, by rw [pow_one, RingHom.mem_ker]; simp, rfl, rfl⟩
  rw [map_zero, map_sub, sub_eq_zero, C_eq_algebraMap, AlgHom.commutes] at h
  exact h

/-- Sanity (specialization, degenerate): `Z ⊗_Z k_ζ ≅ k` is not the zero ring.
Catalogue: rt-def-categories-generalized-character-frobenius-center. -/
theorem specialization_self_nontrivial {Z : Type*} [CommRing Z] [Algebra k Z] (ζ : Z →ₐ[k] k) :
    Nontrivial (Specialization (AlgHom.id k Z) ζ) := by
  let φ : Specialization (AlgHom.id k Z) ζ →ₐ[k] k := RingQuot.liftAlgHom k ⟨ζ, by
    rintro _ _ ⟨z, hz, rfl, rfl⟩
    rw [pow_one, RingHom.mem_ker] at hz
    simpa using hz⟩
  exact nontrivial_of_ne 0 1 fun h => by simpa using congrArg φ h

end Algebra

namespace ModuleCat

variable {k : Type u} [Field k]

/-- Sanity (generalized character): `k[ε]` is killed by `𝔪²` (though not by `𝔪`), so it has
generalized character `fst`; the condition allows powers of `𝔪`.
Catalogue: rt-def-categories-d-u-modules-generalized-harish-chandra-character. -/
theorem dualNumber_mem_genChar :
    genChar (AlgHom.id k (DualNumber k)) (fstHom k k k)
      (ModuleCat.of (DualNumber k) (DualNumber k)) := by
  refine ⟨Module.Finite.self _, 2, fun z hz m => ?_⟩
  rw [Algebra.dualNumber_eq_zero_of_mem_ker_sq hz]
  simp

/-- Sanity (generalized character, non-instance): the free module `k[X]` is killed by no power of
`(X) = ker (X ↦ 0)`.
Catalogue: rt-def-categories-d-u-modules-generalized-harish-chandra-character. -/
theorem polynomial_not_mem_genChar :
    ¬ genChar (AlgHom.id k k[X]) (aeval (0 : k)) (ModuleCat.of k[X] k[X]) := by
  rintro ⟨-, n, hn⟩
  have h : (X ^ n : k[X]) * 1 = 0 := hn (X ^ n) (Ideal.pow_mem_pow (by simp) n) 1
  rw [mul_one] at h
  exact pow_ne_zero n X_ne_zero h

end ModuleCat

namespace UniversalEnvelopingAlgebra

variable (k : Type u) [Field k] (L : Type u) [LieRing L] [LieAlgebra k L]

/-- The counit `U(𝔤) → k` (the trivial module). -/
noncomputable def counit : UniversalEnvelopingAlgebra k L →ₐ[k] k :=
  lift k (0 : L →ₗ⁅k⁆ k)

/-- The central character of the trivial module. -/
noncomputable def counitChar : Subalgebra.center k (UniversalEnvelopingAlgebra k L) →ₐ[k] k :=
  (counit k L).comp (Subalgebra.center k _).val

/-- The counit factors through `U^ε`. -/
noncomputable def reducedCounit : Reduced (counitChar k L) →ₐ[k] k :=
  RingQuot.liftAlgHom k ⟨counit k L, by
    rintro _ _ ⟨z, hz, rfl, rfl⟩
    rw [pow_one, RingHom.mem_ker] at hz
    simpa [counitChar] using hz⟩

/-- Sanity (reduced algebra, characterisation): a central `z` acts on `U^ζ` by the scalar `ζ(z)`.
Catalogue: rt-def-reduced-enveloping-algebra. -/
theorem reduced_mk_center (ζ : Subalgebra.center k (UniversalEnvelopingAlgebra k L) →ₐ[k] k)
    (z : Subalgebra.center k (UniversalEnvelopingAlgebra k L)) :
    (RingQuot.mkAlgHom k _ (z : UniversalEnvelopingAlgebra k L) : Reduced ζ) =
      algebraMap k _ (ζ z) := by
  have h : (RingQuot.mkAlgHom k _
      ((Subalgebra.center k _).val (z - algebraMap k _ (ζ z))) : Reduced ζ) =
      RingQuot.mkAlgHom k _ 0 :=
    RingQuot.mkAlgHom_rel k ⟨_, by rw [pow_one, RingHom.mem_ker]; simp, rfl, rfl⟩
  rw [map_zero, map_sub, map_sub, AlgHom.commutes, AlgHom.commutes, sub_eq_zero] at h
  exact h

/-- Sanity (reduced algebra): the trivial module has central character `ε`, so `U^ε ≠ 0`.
Catalogue: rt-def-reduced-enveloping-algebra. -/
theorem reduced_counit_nontrivial : Nontrivial (Reduced (counitChar k L)) :=
  nontrivial_of_ne 0 1 fun h => by simpa using congrArg (reducedCounit k L) h

/-- Sanity (completion): `U^∧_ε ≠ 0`; its level-one component maps onto `k` by the counit.
Catalogue: rt-def-reduced-enveloping-algebra. -/
theorem reducedCompletion_counit_one_ne_zero : (1 : reducedCompletion (counitChar k L)) ≠ 0 := by
  intro h
  have h1 := congrArg (fun x : reducedCompletion (counitChar k L) =>
    reducedCounit k L ((x : ∀ n : ℕ, _) 1)) h
  simp at h1

/-- Sanity (completion, characterisation): the image of a central `z` in `U^∧_ζ` has level-one
component `ζ(z)`, so the completion is taken at `ζ`.
Catalogue: rt-def-reduced-enveloping-algebra. -/
theorem reducedCompletion_center (ζ : Subalgebra.center k (UniversalEnvelopingAlgebra k L) →ₐ[k] k)
    (z : Subalgebra.center k (UniversalEnvelopingAlgebra k L)) :
    ∃ x ∈ reducedCompletion ζ, x 1 = algebraMap k _ (ζ z) ∧
      ∀ n, x n = RingQuot.mkAlgHom k _ (z : UniversalEnvelopingAlgebra k L) :=
  ⟨fun _ => RingQuot.mkAlgHom k _ (z : UniversalEnvelopingAlgebra k L),
    Algebra.mk_mem_centralCompletion _ ζ _, reduced_mk_center k L ζ z, fun _ => rfl⟩

end UniversalEnvelopingAlgebra

namespace AlgebraicGeometry.Scheme

variable {k : Type u} [Field k]

/-- Sanity (formal neighbourhood, degenerate): along `𝟙 X` every point is in.
Catalogue: rt-con-formal-neighborhood-2. -/
theorem formalNeighbourhood_id (X : Scheme.{u}) (S : AffineScheme.{u}ᵒᵖ)
    (f : AffineScheme.forgetToScheme.obj S.unop ⟶ X) :
    f ∈ (formalNeighbourhood (𝟙 X)).obj S := by
  rintro _ ⟨x, rfl⟩
  exact ⟨f x, rfl⟩

/-- Sanity (formal neighbourhood, degenerate): along the empty scheme a nonempty `S` has no points.
Catalogue: rt-con-formal-neighborhood-2. -/
theorem formalNeighbourhood_empty (X : Scheme.{u}) (S : AffineScheme.{u}ᵒᵖ)
    [Nonempty (AffineScheme.forgetToScheme.obj S.unop)]
    (f : AffineScheme.forgetToScheme.obj S.unop ⟶ X) :
    f ∉ (formalNeighbourhood (Scheme.emptyTo X)).obj S := by
  intro hf
  obtain ⟨x⟩ := ‹Nonempty (AffineScheme.forgetToScheme.obj S.unop)›
  obtain ⟨y, -⟩ := hf ⟨x, rfl⟩
  exact isEmptyElim y

/-- In the formal neighbourhood: the first-order thickening `Spec k[ε]` of the point
`Spec k` lies in its formal neighbourhood (its identity is a point), though it does not factor
through `Spec k`.
Catalogue: rt-con-formal-neighborhood-2. -/
theorem formalNeighbourhood_dualNumber :
    (𝟙 _ : Spec (CommRingCat.of (DualNumber k)) ⟶ _) ∈
      (formalNeighbourhood (Spec.map (CommRingCat.ofHom (fstHom k k k).toRingHom))).obj
        (op (AffineScheme.of (Spec (CommRingCat.of (DualNumber k))))) := by
  have hsurj : Function.Surjective (fstHom k k k).toRingHom := fun r =>
    ⟨(inl r : DualNumber k), fst_inl k r⟩
  have hnil : (RingHom.ker (fstHom k k k).toRingHom : Set (DualNumber k)) ⊆
      _root_.nilradical (DualNumber k) := fun z hz =>
    (mem_nilradical).2 ⟨2, Algebra.dualNumber_eq_zero_of_mem_ker_sq (Ideal.pow_mem_pow hz 2)⟩
  rintro x -
  show x ∈ Set.range (PrimeSpectrum.comap (fstHom k k k).toRingHom)
  rw [_root_.range_comap_of_surjective _ _ hsurj,
    (PrimeSpectrum.zeroLocus_eq_univ_iff _).2 hnil]
  trivial

/-- Sanity (formal neighbourhood, characterisation): for a closed immersion `i` the set-theoretic
neighbourhood is the library's prestack formal completion `AffineScheme.formalCompletion` of the
restricted Yoneda image of `i`.
Catalogue: rt-con-formal-neighborhood-2. -/
theorem formalNeighbourhood_eq_formalCompletion {X Y : Scheme.{u}} (i : Y ⟶ X)
    [IsClosedImmersion i] :
    formalNeighbourhood i =
      AffineScheme.formalCompletion
        (Functor.whiskerLeft AffineScheme.forgetToScheme.op (yoneda.map i)) := by
  ext S y
  constructor
  · intro hy T g hT
    let h : AffineScheme.forgetToScheme.obj T ⟶ X := AffineScheme.forgetToScheme.map g ≫ y
    have : IsReduced (AffineScheme.forgetToScheme.obj T) := hT
    have : Surjective (pullback.fst h i) := ⟨by
      rw [← Set.range_eq_univ, Pullback.range_fst, Set.eq_univ_iff_forall]
      intro t
      exact hy ⟨_, rfl⟩⟩
    have := isIso_of_isClosedImmersion_of_surjective (pullback.fst h i)
    refine ⟨inv (pullback.fst h i) ≫ pullback.snd h i, ?_⟩
    change (inv (pullback.fst h i) ≫ pullback.snd h i) ≫ i = h
    rw [Category.assoc, ← pullback.condition, IsIso.inv_hom_id_assoc]
  · intro hy
    rintro _ ⟨x, rfl⟩
    let T : AffineScheme.{u} :=
      AffineScheme.of (Spec ((AffineScheme.forgetToScheme.obj S.unop).residueField x))
    let g : T ⟶ S.unop :=
      InducedCategory.homMk ((AffineScheme.forgetToScheme.obj S.unop).fromSpecResidueField x)
    obtain ⟨z, hz⟩ := hy g (show IsReduced (Spec _) from inferInstance)
    change AffineScheme.forgetToScheme.obj T ⟶ Y at z
    change z ≫ i = AffineScheme.forgetToScheme.map g ≫ y at hz
    let p : AffineScheme.forgetToScheme.obj T := IsLocalRing.closedPoint _
    have hp := congrArg (fun φ : AffineScheme.forgetToScheme.obj T ⟶ X => φ p) hz
    simp only [Scheme.Hom.comp_apply] at hp
    have hx : AffineScheme.forgetToScheme.map g p = x :=
      Scheme.fromSpecResidueField_apply (X := AffineScheme.forgetToScheme.obj S.unop) x p
    rw [hx] at hp
    exact ⟨z p, hp⟩

/-- Sanity (fibre neighbourhood, characterisation): `B̂ = μ⁻¹(χ̂)`, a point lies in the
neighbourhood of the fibre iff its image lies in the neighbourhood of `χ`.
Catalogue: rt-def-formal-neighborhoods-generalized-springer-fiber. -/
theorem mem_fibreFormalNeighbourhood_iff {T S P : Scheme.{u}} (μ : T ⟶ S) (χ : P ⟶ S)
    (R : AffineScheme.{u}ᵒᵖ) (f : AffineScheme.forgetToScheme.obj R.unop ⟶ T) :
    f ∈ (fibreFormalNeighbourhood μ χ).obj R ↔ f ≫ μ ∈ (formalNeighbourhood χ).obj R := by
  show Set.range f ⊆ Set.range (pullback.fst μ χ) ↔ Set.range (f ≫ μ) ⊆ Set.range χ
  rw [Pullback.range_fst]
  simp only [Set.range_subset_iff, Set.mem_preimage, Scheme.Hom.comp_apply]

/-- Sanity (fibre neighbourhood, degenerate): over `χ = 𝟙 S` the fibre is `T`, so every point is in.
Catalogue: rt-def-formal-neighborhoods-generalized-springer-fiber. -/
theorem fibreFormalNeighbourhood_id {T S : Scheme.{u}} (μ : T ⟶ S) (R : AffineScheme.{u}ᵒᵖ)
    (f : AffineScheme.forgetToScheme.obj R.unop ⟶ T) :
    f ∈ (fibreFormalNeighbourhood μ (𝟙 S)).obj R :=
  (mem_fibreFormalNeighbourhood_iff μ (𝟙 S) R f).2 (formalNeighbourhood_id S R (f ≫ μ))

end AlgebraicGeometry.Scheme

