import Canon.RingTheory.AdicCompletion.CompletelySmooth
import Canon.RingTheory.AdicCompletion.CompletelyFlat.Sanity
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.MvPolynomial.Supported
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.TensorProduct.MvPolynomial

noncomputable section

open CategoryTheory

universe w u

namespace Algebra

/-- The polynomial ring in the variables `ℕ` over a nonzero ring `k` is not of finite type over
`k`: finitely many generators only involve the variables `< N`, and `X N` does not. -/
theorem not_finiteType_mvPolynomial_nat (k : Type*) [CommRing k] [Nontrivial k] :
    ¬ Algebra.FiniteType k (MvPolynomial ℕ k) := by
  rintro ⟨s, hs⟩
  obtain ⟨N, hN⟩ := Finset.exists_nat_subset_range (s.biUnion MvPolynomial.vars)
  have hle : Algebra.adjoin k (s : Set (MvPolynomial ℕ k)) ≤
      MvPolynomial.supported k (Set.Iio N) :=
    Algebra.adjoin_le fun p hp => MvPolynomial.mem_supported.2 fun i hi =>
      Finset.mem_range.1 (hN (Finset.mem_biUnion.2 ⟨p, hp, hi⟩))
  have hX : (MvPolynomial.X N : MvPolynomial ℕ k) ∈ Algebra.adjoin k (s : Set _) := by
    rw [hs]; exact Algebra.mem_top
  have := hle hX
  rw [MvPolynomial.X_mem_supported] at this
  exact lt_irrefl N this

/-- A smooth `k`-algebra is ind-smooth (the one-object diagram).
Catalogue: nt-def-i-completely-ind-smooth. -/
theorem indSmooth_of_smooth (k S : Type u) [CommRing k] [CommRing S] [Algebra k S]
    [Algebra.Smooth k S] : Algebra.IndSmooth k S :=
  MorphismProperty.le_ind _ (CommRingCat.ofHom (algebraMap k S))
    (RingHom.smooth_algebraMap.2 ‹_›)

open scoped nonZeroDivisors in
/-- If `S` is ind-smooth over `k` and a nonzerodivisor `r` of `k` maps to `0` in `S`, then `S`
is the zero ring: `r` kills `1` in some smooth, hence flat, `k`-algebra `D_j` of the diagram. -/
theorem IndSmooth.subsingleton_of_algebraMap_eq_zero {k S : Type u} [CommRing k] [CommRing S]
    [Algebra k S] (h : Algebra.IndSmooth k S) {r : k} (hr : r ∈ k⁰)
    (h0 : algebraMap k S r = 0) : Subsingleton S := by
  obtain ⟨J, _, _, D, t, s, hs, hst⟩ := h
  obtain ⟨j⟩ := IsFiltered.nonempty (C := J)
  obtain ⟨i, f, g, hfg⟩ := Limits.Concrete.isColimit_exists_of_rep_eq D hs (i := j) (j := j)
    ((t.app j).hom r) (0 : D.obj j) (by
      change (t.app j ≫ s.app j).hom r = (s.app j).hom 0
      rw [(hst j).2, map_zero]
      exact h0)
  have hi : (t.app i).hom r = 0 := by
    change (D.map f).hom ((t.app j).hom r) = (D.map g).hom 0 at hfg
    rw [map_zero, ← CommRingCat.comp_apply, ← t.naturality f] at hfg
    exact hfg
  let φ : k →+* D.obj i := (t.app i).hom
  have hflat : φ.Flat := RingHom.Smooth.flat (hst i).1
  let _ : Algebra k (D.obj i) := φ.toAlgebra
  have : Module.Flat k (D.obj i) := hflat
  have h1 : (1 : D.obj i) = 0 := Module.Flat.isSMulRegular_of_nonZeroDivisors hr
    (show r • (1 : D.obj i) = r • 0 by rw [Algebra.smul_def, smul_zero, mul_one]; exact hi)
  have := congrArg (s.app i).hom h1
  rw [map_one, map_zero] at this
  exact subsingleton_of_zero_eq_one this.symm

open scoped nonZeroDivisors in
/-- Non-instance: `ℤ/2` is not ind-smooth over `ℤ`: ind-smooth `ℤ`-algebras are filtered
colimits of smooth, hence flat, hence torsion-free rings, so `2 = 0` forces `1 = 0`.
Catalogue: nt-def-i-completely-ind-smooth. -/
theorem not_indSmooth_int_zmod_two : ¬ Algebra.IndSmooth ℤ (ZMod 2) := fun h =>
  not_subsingleton (ZMod 2) (h.subsingleton_of_algebraMap_eq_zero (r := 2)
    (mem_nonZeroDivisors_of_ne_zero two_ne_zero) rfl)

variable {A : Type u} [CommRing A] [HasDerivedCategory.{w} (ModuleCat.{u} A)]

/-- A nonzero `A`-algebra is not derived `A`-complete: `A_1 = A` maps nontrivially to it. -/
theorem not_isDerivedComplete_top (R : Type u) [CommRing R] [Algebra A R] [Nontrivial R] :
    ¬ DerivedCategory.IsDerivedComplete (⊤ : Ideal A)
      ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A R)) := by
  intro h
  have hu : ∀ y : Submonoid.powers (1 : A), IsUnit ((Algebra.ofId A R) y) := by
    rintro ⟨y, n, rfl⟩; simp only [one_pow, map_one, isUnit_one]
  let g : Localization.Away (1 : A) →ₐ[A] R := IsLocalization.liftAlgHom hu
  have hg : (ModuleCat.ofHom g.toLinearMap :
      ModuleCat.of A (Localization.Away (1 : A)) ⟶ ModuleCat.of A R) ≠ 0 := by
    intro h0
    have := congrArg (fun f => f.hom 1) h0
    simp only [ConcreteCategory.hom_ofHom, AlgHom.toLinearMap_apply, map_one, ModuleCat.hom_zero,
      LinearMap.zero_apply, one_ne_zero] at this
  apply hg
  apply (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).map_injective
  rw [Functor.map_zero]
  let e' := ((shiftFunctorZero (DerivedCategory (ModuleCat.{u} A)) ℤ).app
    ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A R))).symm
  exact eq_zero_of_iso_comp_iso (Iso.refl _) e' _ (h 1 Submodule.mem_top 0
    (𝟙 _ ≫ (DerivedCategory.singleFunctor _ 0).map (ModuleCat.ofHom g.toLinearMap) ≫ e'.hom))

/-- Every `A`-algebra is derived `I`-complete when `I` consists of nilpotents (`A_f = 0`). -/
theorem isDerivedComplete_of_isNilpotent (I : Ideal A) (hI : ∀ f ∈ I, IsNilpotent f)
    (R : Type u) [CommRing R] [Algebra A R] : DerivedCategory.IsDerivedComplete I
      ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A R)) :=
  fun f hf _ _ => by
    have : Subsingleton (Localization.Away f) :=
      IsLocalization.subsingleton (M := Submonoid.powers f) (hI f hf)
    exact (Functor.map_isZero _ (ModuleCat.isZero_of_subsingleton
      (ModuleCat.of A (Localization.Away f)))).eq_of_src _ _

/-- A projective smooth `A`-algebra `R` is `I`-completely smooth for an ideal `I` of nilpotents:
`R` is derived complete, `R ⊗^L_A A/I = R/IR` as `R` is projective, and
`R/IR = A/I ⊗_A R` is smooth over `A/I` by base change.
Catalogue: nt-def-i-completely-smooth. -/
theorem isCompletelySmooth_of_isNilpotent (I : Ideal A) (hI : ∀ f ∈ I, IsNilpotent f)
    (R : Type u) [CommRing R] [Algebra A R] [Module.Projective A R] [Algebra.Smooth A R] :
    IsCompletelySmooth I R where
  isDerivedComplete := isDerivedComplete_of_isNilpotent I hI R
  tensor_quotient i hi _ _ φ :=
    DerivedCategory.single_hom_shift_eq_zero_of_projective _ _ (-i) (neg_ne_zero.2 hi) φ
  smooth := Algebra.Smooth.of_equiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor R I).symm

/-- An `I`-completely étale algebra is `I`-completely smooth. -/
theorem isCompletelySmooth_of_isCompletelyEtale {I : Ideal A} {R : Type u} [CommRing R]
    [Algebra A R] (h : IsCompletelyEtale I R) : IsCompletelySmooth I R :=
  ⟨h.isDerivedComplete, h.tensor_quotient, have := h.etale; inferInstance⟩

/-- Degenerate case `I = A`: derived `A`-complete objects are zero, so a nonzero `A`-algebra is
never `A`-completely smooth.
Catalogue: nt-def-i-completely-smooth. -/
theorem not_isCompletelySmooth_top (R : Type u) [CommRing R] [Algebra A R] [Nontrivial R] :
    ¬ IsCompletelySmooth (⊤ : Ideal A) R := fun h =>
  not_isDerivedComplete_top R h.isDerivedComplete

/-- Non-instance: for a proper ideal `I`, the polynomial ring `A[x_0, x_1, …]` in countably many
variables is not `I`-completely smooth, since `R/IR = (A/I)[x_0, x_1, …]` is not of finite
presentation over `A/I`. (For `I` nil it is formally smooth, flat and derived `I`-complete.)
Catalogue: nt-def-i-completely-smooth. -/
theorem not_isCompletelySmooth_mvPolynomial_nat (I : Ideal A) (hI : I ≠ ⊤) :
    ¬ IsCompletelySmooth I (MvPolynomial ℕ A) := by
  intro h
  have := Ideal.Quotient.nontrivial_iff.mpr hI
  have h1 : Algebra.FiniteType (A ⧸ I)
      (MvPolynomial ℕ A ⧸ I.map (algebraMap A (MvPolynomial ℕ A))) := by
    have := h.smooth; infer_instance
  exact not_finiteType_mvPolynomial_nat (A ⧸ I)
    ((h1.equiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor _ I)).equiv
      (MvPolynomial.algebraTensorAlgEquiv A (A ⧸ I)))

/-- Agreement: an `I`-completely smooth algebra is `I`-completely ind-smooth.
Catalogue: nt-def-i-completely-ind-smooth. -/
theorem isCompletelyIndSmooth_of_isCompletelySmooth {I : Ideal A} {R : Type u} [CommRing R]
    [Algebra A R] (h : IsCompletelySmooth I R) : IsCompletelyIndSmooth I R :=
  ⟨h.isDerivedComplete, h.tensor_quotient, have := h.smooth; indSmooth_of_smooth _ _⟩

/-- Degenerate case `I = A`: a nonzero `A`-algebra is never `A`-completely ind-smooth.
Catalogue: nt-def-i-completely-ind-smooth. -/
theorem not_isCompletelyIndSmooth_top (R : Type u) [CommRing R] [Algebra A R] [Nontrivial R] :
    ¬ IsCompletelyIndSmooth (⊤ : Ideal A) R := fun h =>
  not_isDerivedComplete_top R h.isDerivedComplete

end Algebra

namespace Algebra.IsCompletelySmooth

attribute [local instance] HasDerivedCategory.standard

/-- The ideal `(2)` of `ℤ/4` consists of nilpotents. -/
theorem zmod4_span_two_isNilpotent : ∀ f ∈ Ideal.span {(2 : ZMod 4)}, IsNilpotent f :=
  fun f hf => by
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hf
    have key : ∀ a : ZMod 4, (a * 2) ^ 2 = 0 := by decide
    exact ⟨2, key a⟩

/-- `(ℤ/4)[X]` is `(2)`-completely smooth over `ℤ/4`: `(2)` is nil, `(ℤ/4)[X]` is free, and
`𝔽₂[X]` is smooth (but not étale) over `𝔽₂`.
Catalogue: nt-def-i-completely-smooth. -/
theorem polynomial_zmod4 :
    IsCompletelySmooth (Ideal.span {(2 : ZMod 4)}) (Polynomial (ZMod 4)) :=
  have : Algebra.Smooth (ZMod 4) (Polynomial (ZMod 4)) := {}
  isCompletelySmooth_of_isNilpotent _ zmod4_span_two_isNilpotent _

end Algebra.IsCompletelySmooth

namespace Algebra.IsCompletelyIndSmooth

attribute [local instance] HasDerivedCategory.standard

/-- `(ℤ/4)[X]` is `(2)`-completely ind-smooth over `ℤ/4` (`𝔽₂[X]` is not ind-étale over
`𝔽₂`).
Catalogue: nt-def-i-completely-ind-smooth. -/
theorem polynomial_zmod4 :
    IsCompletelyIndSmooth (Ideal.span {(2 : ZMod 4)}) (Polynomial (ZMod 4)) :=
  isCompletelyIndSmooth_of_isCompletelySmooth IsCompletelySmooth.polynomial_zmod4

open scoped nonZeroDivisors in
/-- Non-instance: `ℤ/2` is not `0`-completely ind-smooth over `ℤ`, as `(ℤ/2)/0` is not
ind-smooth over `ℤ/0` (`2` is a nonzerodivisor of `ℤ/0` and vanishes in `(ℤ/2)/0`). The other
two fields hold (`0` is nil, and `ℤ/2 ⊗^L_ℤ ℤ = ℤ/2`), so only the ind-smooth field excludes it.
Catalogue: nt-def-i-completely-ind-smooth. -/
theorem not_bot_int_zmod_two : ¬ IsCompletelyIndSmooth (⊥ : Ideal ℤ) (ZMod 2) := fun h => by
  have h2 : (2 : ℤ ⧸ (⊥ : Ideal ℤ)) ∈ (ℤ ⧸ (⊥ : Ideal ℤ))⁰ :=
    mem_nonZeroDivisors_of_ne_zero fun h0 => by
      rw [← map_ofNat (Ideal.Quotient.mk _) 2, Ideal.Quotient.eq_zero_iff_mem] at h0
      exact two_ne_zero ((Submodule.mem_bot ℤ).1 h0)
  have := h.indSmooth.subsingleton_of_algebraMap_eq_zero h2 (by
    rw [map_ofNat, ← map_ofNat (Ideal.Quotient.mk _) 2, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.map_bot, Submodule.mem_bot]
    rfl)
  have : Nontrivial (ZMod 2 ⧸ (⊥ : Ideal ℤ).map (algebraMap ℤ (ZMod 2))) :=
    Ideal.Quotient.nontrivial_iff.2 (by rw [Ideal.map_bot]; exact bot_ne_top)
  exact not_subsingleton _ ‹_›

end Algebra.IsCompletelyIndSmooth

namespace Algebra

/-- The polynomial ring in the variables `ℕ` is ind-smooth over `k`: it is the filtered union of
the polynomial rings in the variables `< n`, each smooth over `k`.
Catalogue: nt-def-i-completely-ind-smooth. -/
theorem indSmooth_mvPolynomial_nat (k : Type) [CommRing k] :
    Algebra.IndSmooth k (MvPolynomial ℕ k) := by
  let D : ℕ ⥤ CommRingCat.{0} :=
    { obj n := CommRingCat.of (MvPolynomial (Set.Iio n) k)
      map f := CommRingCat.ofHom
        (MvPolynomial.rename (Set.inclusion (Set.Iio_subset_Iio f.le))).toRingHom
      map_id n := CommRingCat.hom_ext (MvPolynomial.ringHom_ext (fun _ => by simp)
        (fun _ => by simp))
      map_comp f g := CommRingCat.hom_ext (MvPolynomial.ringHom_ext (fun _ => by simp)
        (fun _ => by simp)) }
  let t : (Functor.const ℕ).obj (CommRingCat.of k) ⟶ D :=
    { app n := CommRingCat.ofHom (algebraMap k (MvPolynomial (Set.Iio n) k))
      naturality m n f := by
        ext r
        simp [D] }
  let s : D ⟶ (Functor.const ℕ).obj (CommRingCat.of (MvPolynomial ℕ k)) :=
    { app n := CommRingCat.ofHom (MvPolynomial.rename Subtype.val).toRingHom
      naturality m n f := CommRingCat.hom_ext (MvPolynomial.ringHom_ext (fun _ => by simp [D])
        (fun _ => by simp [D])) }
  refine ⟨ℕ, inferInstance, inferInstance, D, t, s, ?_, fun n => ⟨?_, ?_⟩⟩
  · have : Limits.ReflectsColimit D (forget CommRingCat) :=
      Limits.reflectsColimit_of_reflectsIsomorphisms D _
    refine Limits.isColimitOfReflects (forget CommRingCat)
      (Limits.Types.FilteredColimit.isColimitOf _ _ (fun p => ?_) (fun i j p q h => ?_))
    · obtain ⟨N, hN⟩ := Finset.exists_nat_subset_range p.vars
      have hp : p ∈ MvPolynomial.supported k (Set.Iio N) :=
        MvPolynomial.mem_supported.2 fun x hx => Finset.mem_range.1 (hN hx)
      rw [MvPolynomial.supported_eq_range_rename] at hp
      obtain ⟨q, rfl⟩ := hp
      exact ⟨N, q, rfl⟩
    · refine ⟨max i j, homOfLE (le_max_left i j), homOfLE (le_max_right i j), ?_⟩
      apply MvPolynomial.rename_injective _ Subtype.val_injective
      change MvPolynomial.rename Subtype.val p = MvPolynomial.rename Subtype.val q at h
      change MvPolynomial.rename Subtype.val (MvPolynomial.rename (Set.inclusion _) p) =
        MvPolynomial.rename Subtype.val (MvPolynomial.rename (Set.inclusion _) q)
      rw [MvPolynomial.rename_rename, MvPolynomial.rename_rename]
      exact h
  · have : Finite (Set.Iio n) := (Set.finite_Iio n).to_subtype
    have : Algebra.Smooth k (MvPolynomial (Set.Iio n) k) := {}
    exact RingHom.smooth_algebraMap.2 ‹_›
  · ext r
    exact MvPolynomial.rename_C _ _

/-- Ind-smoothness is invariant under isomorphism of the algebra. -/
theorem IndSmooth.of_algEquiv {k S S' : Type u} [CommRing k] [CommRing S] [CommRing S']
    [Algebra k S] [Algebra k S'] (h : Algebra.IndSmooth k S) (e : S ≃ₐ[k] S') :
    Algebra.IndSmooth k S' := by
  have : (RingHom.toMorphismProperty RingHom.Smooth).RespectsIso :=
    RingHom.toMorphismProperty_respectsIso_iff.1 RingHom.Smooth.respectsIso
  have := MorphismProperty.RespectsIso.postcomp _ e.toRingEquiv.toCommRingCatIso.hom _ h
  have he : CommRingCat.ofHom (algebraMap k S) ≫ e.toRingEquiv.toCommRingCatIso.hom =
      CommRingCat.ofHom (algebraMap k S') := by
    ext r
    exact e.commutes r
  rw [he] at this
  exact this

end Algebra

namespace Algebra.IsCompletelyIndSmooth

attribute [local instance] HasDerivedCategory.standard

/-- `(ℤ/4)[x_0, x_1, …]` is `(2)`-completely ind-smooth over `ℤ/4`: `(2)` is nil, the ring is
free, and `𝔽₂[x_0, x_1, …]` is the filtered union of the smooth `𝔽₂[x_0, …, x_{n-1}]`. It is
not `(2)`-completely smooth (`not_isCompletelySmooth_mvPolynomial_nat`).
Catalogue: nt-def-i-completely-ind-smooth. -/
theorem mvPolynomial_nat_zmod4 :
    IsCompletelyIndSmooth (Ideal.span {(2 : ZMod 4)}) (MvPolynomial ℕ (ZMod 4)) :=
  { isDerivedComplete :=
      isDerivedComplete_of_isNilpotent _ IsCompletelySmooth.zmod4_span_two_isNilpotent _,
    tensor_quotient i hi _ _ φ :=
      DerivedCategory.single_hom_shift_eq_zero_of_projective _ _ (-i) (neg_ne_zero.2 hi) φ,
    indSmooth := (indSmooth_mvPolynomial_nat _).of_algEquiv
      ((Algebra.TensorProduct.quotIdealMapEquivQuotTensor (MvPolynomial ℕ (ZMod 4))
        (Ideal.span {(2 : ZMod 4)})).trans
        (MvPolynomial.algebraTensorAlgEquiv (ZMod 4) (ZMod 4 ⧸ Ideal.span {(2 : ZMod 4)}))).symm }

end Algebra.IsCompletelyIndSmooth

namespace Algebra

/-- `Type`-level copy of `not_isCompletelyIndSmooth_top` (`u = 0`, `w = 1`).
Catalogue: nt-def-i-completely-ind-smooth. -/
theorem not_isCompletelyIndSmooth_top_type :
    ∀ {A : Type} [CommRing A] [HasDerivedCategory.{1} (ModuleCat.{0} A)] (R : Type) [CommRing R]
      [Algebra A R] [Nontrivial R], ¬ IsCompletelyIndSmooth (⊤ : Ideal A) R :=
  fun R _ _ _ => not_isCompletelyIndSmooth_top R

end Algebra
