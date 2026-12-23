/-
Derivations with lifts and the Azumaya locus.
-/
import Canon.Lemmas.RingTheory.RegularLocal.Smooth
import Canon.Lemmas.Skein.OrderlyGeneration.ChebyshevNatural
import Canon.Lemmas.Unicity.AzumayaLocus
import Canon.Other.Proofs.Lemmas.Skein.ClosedSurfaceBase.RegularPoints

/-!
# Derivations with lifts and the Azumaya locus

The criterion of derivations for the Azumaya locus, transferred along a ring isomorphism and read
in the Azumaya locus of the centre with fibres of the size of the PI-degree.

## Main results

* `Unicity.exists_lifts_center`: derivations of `B` with lifts to `A'` give derivations of the
  centre of `A` with lifts to `A`, for `A ≃+* A'` and `B` mapped onto the centre.
* `Unicity.mem_azumayaLocus_of_lifts`: the criterion.
* `Unicity.isAffineAlmostAzumaya_of_algEquiv`, `Unicity.range_arrowCongr_eq_center`: affine almost
  Azumaya algebras and homomorphisms onto the centre are preserved by isomorphisms.
* `Unicity.exists_mem_azumayaLocus_of_smoothLocus`: smooth points lie in the Azumaya locus when
  derivations lift and span at the regular points of a second parametrisation of the centre.
-/

open scoped TensorProduct

namespace Unicity

/-- Derivations of `B` that lift to a ring `A'`, and that span at `m`, are carried along a ring
isomorphism `Φ : A ≃+* A'` and an isomorphism of `B` with the centre of `A` to derivations of the
centre that lift to `A` and span at the image of `m`. -/
theorem exists_lifts_center {k B A A' : Type*} [CommSemiring k] [CommRing B] [Ring A] [Ring A']
    [Algebra k A] (Φ : A ≃+* A') (e : B ≃+* Subalgebra.center k A) (m : Ideal B) {n : ℕ}
    (δ : Fin n → Derivation ℤ B B) (D : Fin n → A' →+ A')
    (hsmul : ∀ i b a, D i (Φ (e b) * a) = Φ (e (δ i b)) * a + Φ (e b) * D i a)
    (hmul : ∀ i a a', D i (a * a') = D i a * a' + a * D i a') (x : Fin n → B)
    (hxm : ∀ i, x i ∈ m) (hx : ∀ a ∈ m, ∑ i, x i * δ i a - a ∈ m ^ 2) :
    ∃ (δ' : Fin n → Derivation ℤ (Subalgebra.center k A) (Subalgebra.center k A))
      (D' : Fin n → A →+ A) (x' : Fin n → Subalgebra.center k A),
      (∀ i (z : Subalgebra.center k A) a, D' i (z * a) = δ' i z * a + z * D' i a) ∧
      (∀ i a a', D' i (a * a') = D' i a * a' + a * D' i a') ∧
      (∀ i, x' i ∈ m.map e) ∧
      ∀ z ∈ m.map e, ∑ i, x' i * δ' i z - z ∈ m.map e ^ 2 := by
  refine ⟨fun i => Derivation.mk' ((e.toAddMonoidHom.comp
      ((δ i).toLinearMap.toAddMonoidHom.comp e.symm.toAddMonoidHom)).toIntLinearMap) ?_,
    fun i => Φ.symm.toAddMonoidHom.comp ((D i).comp Φ.toAddMonoidHom), fun i => e (x i),
    ?_, ?_, fun i => Ideal.mem_map_of_mem _ (hxm i), ?_⟩
  · intro a b
    simp
  · intro i z a
    apply Φ.injective
    have h := hsmul i (e.symm z) (Φ a)
    simp only [RingEquiv.apply_symm_apply] at h
    simp [h]
  · intro i a a'
    apply Φ.injective
    simp [hmul]
  · intro z hz
    obtain ⟨b, hb, rfl⟩ := (Ideal.mem_map_iff_of_surjective e e.surjective).1 hz
    have h := Ideal.mem_map_of_mem e (hx b hb)
    rw [Ideal.map_pow] at h
    simpa using h

/-- Let `A` be an affine almost Azumaya algebra over an algebraically closed field of
characteristic zero, and let `f : B →ₐ[k] A` be injective with image the centre. If derivations
of `B` lift along `Φ : A ≃+* A'` to derivations of `A'` and span at the maximal ideal `m`, then
the image of `m` in the centre lies in the Azumaya locus of `A`. -/
theorem mem_azumayaLocus_of_lifts {k B A A' : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    [CommRing B] [Algebra k B] [Ring A] [Algebra k A] [Ring A'] (hA : IsAffineAlmostAzumaya k A)
    (f : B →ₐ[k] A) (hf : Function.Injective f) (hrange : f.range = Subalgebra.center k A)
    (Φ : A ≃+* A') (m : MaximalSpectrum B) {n : ℕ}
    (δ : Fin n → Derivation ℤ B B) (D : Fin n → A' →+ A')
    (hsmul : ∀ i b a, D i (Φ (f b) * a) = Φ (f (δ i b)) * a + Φ (f b) * D i a)
    (hmul : ∀ i a a', D i (a * a') = D i a * a' + a * D i a') (x : Fin n → B)
    (hxm : ∀ i, x i ∈ m.asIdeal)
    (hx : ∀ a ∈ m.asIdeal, ∑ i, x i * δ i a - a ∈ m.asIdeal ^ 2) :
    ∃ h : ∀ b, f b ∈ Subalgebra.center k A, ∃ M ∈ Algebra.azumayaLocus k A,
      M.asIdeal = Ideal.map (f.codRestrict _ h) m.asIdeal := by
  have hmem : ∀ b, f b ∈ Subalgebra.center k A := fun b => hrange ▸ f.mem_range_self b
  refine ⟨hmem, ?_⟩
  let e : B ≃ₐ[k] Subalgebra.center k A := AlgEquiv.ofBijective (f.codRestrict _ hmem)
    ⟨fun a b h => hf (congrArg Subtype.val h), fun z => by
      have hz : (z : A) ∈ f.range := by rw [hrange]; exact z.2
      obtain ⟨b, hb⟩ := hz
      exact ⟨b, Subtype.ext hb⟩⟩
  obtain ⟨δ', D', x', hs', hm', hxm', hx'⟩ :=
    exists_lifts_center Φ e.toRingEquiv m.asIdeal δ D hsmul hmul x hxm hx
  have := m.isMaximal
  let M : MaximalSpectrum (Subalgebra.center k A) :=
    ⟨Ideal.map e.toRingEquiv m.asIdeal, Ideal.map_isMaximal_of_equiv e.toRingEquiv⟩
  refine ⟨M, ?_, rfl⟩
  obtain ⟨hfg, ⟨hnt, hp⟩, hfin⟩ := hA
  have : Canon.IsPrimeRing A := { eq_zero_or_eq_zero_of_forall_mul_eq_zero := fun {a b} => hp a b }
  obtain ⟨hc, hM⟩ := Canon.mem_azumayaLocus_of_lifts (Subalgebra.center k A).val
    Subtype.val_injective (Subalgebra.range_val _) M δ' D' hs' hm' x' hxm' hx'
  have hdom : IsDomain (Subring.center A) := isDomain_subringCenter_of_prime hp
  have : Module.Finite (Subring.center A) A :=
    Module.Finite.subringCenter_of_subalgebraCenter k A
  have : Algebra.FiniteType k (Subalgebra.center k A) := by
    obtain ⟨s, hs⟩ := hfin
    exact finiteType_center_of_span_eq_top k A s hs
  have hres : IsAlgClosed M.asIdeal.ResidueField :=
    isAlgClosed_residueField_of_finiteType k M.asIdeal
  refine (@mem_azumayaLocus_iff_isAzumaya_atPrime A _ hdom ‹_› M hres).2 ?_
  convert hM using 2
  rfl

/-- An isomorphism of algebras maps the centre onto the centre. -/
theorem map_center {k A A' : Type*} [CommSemiring k] [Semiring A] [Algebra k A] [Semiring A']
    [Algebra k A'] (Φ : A ≃ₐ[k] A') :
    (Subalgebra.center k A).map Φ.toAlgHom = Subalgebra.center k A' := by
  ext y
  simp only [Subalgebra.mem_map, Subalgebra.mem_center_iff]
  exact ⟨fun ⟨a, ha, hy⟩ b => hy ▸ by simpa using congrArg Φ (ha (Φ.symm b)),
    fun hy => ⟨Φ.symm y, fun b => Φ.injective (by simpa using hy (Φ b)), by simp⟩⟩

/-- Isomorphisms of algebras carry a homomorphism onto the centre to one onto the centre. -/
theorem range_arrowCongr_eq_center {k A A' B B' : Type*} [CommSemiring k] [Semiring A]
    [Algebra k A] [Semiring A'] [Algebra k A'] [Semiring B] [Algebra k B] [Semiring B']
    [Algebra k B'] (e : B ≃ₐ[k] B') (Φ : A ≃ₐ[k] A') {f : B →ₐ[k] A}
    (hf : f.range = Subalgebra.center k A) :
    (e.arrowCongr Φ f).range = Subalgebra.center k A' :=
  (SetLike.coe_injective (e.symm.surjective.range_comp (Φ.toAlgHom.comp f))).trans
    ((AlgHom.range_comp f Φ.toAlgHom).trans (hf ▸ map_center Φ))

/-- An algebra isomorphic to an affine almost Azumaya algebra is affine almost Azumaya. -/
theorem isAffineAlmostAzumaya_of_algEquiv {k A A' : Type*} [Field k] [Ring A] [Algebra k A]
    [Ring A'] [Algebra k A'] (h : IsAffineAlmostAzumaya k A) (Φ : A ≃ₐ[k] A') :
    IsAffineAlmostAzumaya k A' := by
  obtain ⟨h1, ⟨_, h2⟩, _⟩ := h
  refine ⟨h1.equiv Φ, ⟨Φ.symm.toEquiv.nontrivial, fun a b hab => ?_⟩,
    Subalgebra.finite_of_surjective_of_map_le Φ.toAlgHom Φ.surjective (Subalgebra.center k A) _
      fun z hz => map_center Φ ▸ ⟨z, hz, rfl⟩⟩
  refine (h2 (Φ.symm a) (Φ.symm b) fun r => Φ.injective ?_).imp ?_ ?_
  · simpa using hab (Φ r)
  all_goals exact fun h => Φ.symm.injective (h.trans (map_zero _).symm)

/-- Two injective homomorphisms onto the centres of isomorphic algebras identify their sources. -/
theorem exists_algEquiv_of_range_eq_center {k B A B' A' : Type*} [CommRing k] [CommRing B]
    [Algebra k B] [Ring A] [Algebra k A] [CommRing B'] [Algebra k B'] [Ring A'] [Algebra k A']
    (f : B →ₐ[k] A) (hf : Function.Injective f) (hrange : f.range = Subalgebra.center k A)
    (f' : B' →ₐ[k] A') (hf' : Function.Injective f')
    (hrange' : f'.range = Subalgebra.center k A') (Φ : A ≃ₐ[k] A') :
    ∃ θ : B ≃ₐ[k] B', ∀ b, f' (θ b) = Φ (f b) := by
  have hmap : f.range.map Φ.toAlgHom = f'.range := by rw [hrange, hrange', map_center]
  let e' : B' ≃ₐ[k] f'.range := AlgEquiv.ofInjective f' hf'
  let g : B ≃ₐ[k] f'.range := ((AlgEquiv.ofInjective f hf).trans
    (f.range.equivMapOfInjective Φ.toAlgHom Φ.injective)).trans (Subalgebra.equivOfEq _ _ hmap)
  exact ⟨g.trans e'.symm, fun b => congrArg Subtype.val (e'.apply_symm_apply (g b))⟩

/-- A ring isomorphism carries a regular maximal point to a regular one. -/
theorem isRegularLocalRing_atPrime_map {B B' : Type*} [CommRing B] [CommRing B'] (θ : B ≃+* B')
    (p : Ideal B) [p.IsPrime] [(p.map θ).IsPrime]
    [IsRegularLocalRing (Localization.AtPrime p)] :
    IsRegularLocalRing (Localization.AtPrime (p.map θ)) := by
  have hs : p.primeCompl.map θ.toMonoidHom = (p.map θ).primeCompl := by
    ext b
    obtain ⟨a, rfl⟩ := θ.surjective b
    constructor
    · rintro ⟨c, hc, hca⟩
      obtain rfl := θ.injective hca
      intro h
      obtain ⟨d, hd, hdc⟩ := (Ideal.mem_map_iff_of_surjective θ θ.surjective).1 h
      exact hc (θ.injective hdc ▸ hd)
    · exact fun h => ⟨a, fun ha => h (Ideal.mem_map_of_mem _ ha), rfl⟩
  exact IsRegularLocalRing.of_ringEquiv (IsLocalization.ringEquivOfRingEquiv
    (Localization.AtPrime p) (Localization.AtPrime (p.map θ)) θ hs)

/-- The source of an injective homomorphism onto the centre of an affine almost Azumaya algebra is
an algebra of finite type. -/
theorem finiteType_of_range_eq_center {k B A : Type*} [Field k] [CommRing B] [Algebra k B] [Ring A]
    [Algebra k A] (hA : IsAffineAlmostAzumaya k A) (f : B →ₐ[k] A) (hf : Function.Injective f)
    (hrange : f.range = Subalgebra.center k A) : Algebra.FiniteType k B := by
  obtain ⟨s, hs⟩ := hA.2.2
  have := hA.1
  exact Algebra.FiniteType.equiv (finiteType_center_of_span_eq_top k A s hs)
    ((AlgEquiv.ofInjective f hf).trans (Subalgebra.equivOfEq _ _ hrange)).symm

/-- Let `f : B →ₐ[k] A` and `f' : B' →ₐ[k] A'` be injective with images the centres, `Φ` an
isomorphism of `A` with `A'`, and suppose that at every regular maximal ideal of `B'` derivations
of `B'` lift to `A'` and span.  Then every smooth point of `B` is carried by `f` into the Azumaya
locus of `A`: the isomorphism of `B` with `B'` through the centres preserves regularity. -/
theorem exists_mem_azumayaLocus_of_smoothLocus {k B A B' A' : Type*} [Field k] [IsAlgClosed k]
    [CharZero k] [CommRing B] [Algebra k B] [Ring A] [Algebra k A] [CommRing B'] [Algebra k B']
    [Ring A'] [Algebra k A'] (hA : IsAffineAlmostAzumaya k A)
    (f : B →ₐ[k] A) (hf : Function.Injective f) (hrange : f.range = Subalgebra.center k A)
    (f' : B' →ₐ[k] A') (hf' : Function.Injective f')
    (hrange' : f'.range = Subalgebra.center k A') (Φ : A ≃ₐ[k] A')
    (hlift : ∀ m : MaximalSpectrum B', IsRegularLocalRing (Localization.AtPrime m.asIdeal) →
      ∃ (n : ℕ) (δ : Fin n → Derivation ℤ B' B') (D : Fin n → A' →+ A') (y : Fin n → B'),
        (∀ i b a, D i (f' b * a) = f' (δ i b) * a + f' b * D i a) ∧
        (∀ i a a', D i (a * a') = D i a * a' + a * D i a') ∧
        (∀ i, y i ∈ m.asIdeal) ∧
        ∀ a ∈ m.asIdeal, ∑ i, y i * δ i a - a ∈ m.asIdeal ^ 2) :
    ∃ h : ∀ b, f b ∈ Subalgebra.center k A, ∀ n : MaximalSpectrum B,
      n.toPrimeSpectrum ∈ Algebra.smoothLocus k B →
        ∃ M ∈ Algebra.azumayaLocus k A, M.asIdeal = Ideal.map (f.codRestrict _ h) n.asIdeal := by
  have hmem : ∀ b, f b ∈ Subalgebra.center k A := fun b => hrange ▸ f.mem_range_self b
  refine ⟨hmem, fun n hn => ?_⟩
  obtain ⟨θ, hθ⟩ := exists_algEquiv_of_range_eq_center f hf hrange f' hf' hrange' Φ
  have := finiteType_of_range_eq_center hA f hf hrange
  have := n.isMaximal
  have : (Ideal.map θ.toRingEquiv n.asIdeal).IsMaximal :=
    Ideal.map_isMaximal_of_equiv θ.toRingEquiv
  have := Algebra.isRegularLocalRing_of_mem_smoothLocus k n.toPrimeSpectrum hn
  obtain ⟨r, δ, D, y, hs, hm, hym, hy⟩ := hlift ⟨Ideal.map θ.toRingEquiv n.asIdeal, ‹_›⟩
    (@isRegularLocalRing_atPrime_map _ _ _ _ θ.toRingEquiv n.asIdeal _ _ this)
  let g : B' →ₐ[k] A := f.comp θ.symm.toAlgHom
  have hg : ∀ b, Φ.toRingEquiv (g b) = f' b := fun b =>
    (hθ (θ.symm b)).symm.trans (congrArg f' (θ.apply_symm_apply b))
  have hsur : g.range = Subalgebra.center k A :=
    hrange ▸ SetLike.coe_injective (Function.Surjective.range_comp θ.symm.surjective f)
  obtain ⟨h', M, hM, hMI⟩ := mem_azumayaLocus_of_lifts hA g (hf.comp θ.symm.injective) hsur
    Φ.toRingEquiv ⟨Ideal.map θ.toRingEquiv n.asIdeal, ‹_›⟩ δ D
    (fun i b a => by rw [hg, hg]; exact hs i b a) hm y hym hy
  refine ⟨M, hM, ?_⟩
  have hc : (g.codRestrict _ h').comp θ.toAlgHom = f.codRestrict _ hmem :=
    AlgHom.ext fun b => Subtype.ext (congrArg f (θ.symm_apply_apply b))
  rw [hMI, ← hc]
  exact Ideal.map_mapₐ θ.toAlgHom (g.codRestrict _ h')

end Unicity
