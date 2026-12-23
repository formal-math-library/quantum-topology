import Canon.Other.Proofs.Algebra.AzumayaLocus
import Canon.Other.Proofs.Lemmas.Algebra.Azumaya.Derivation
import Canon.Other.Proofs.Lemmas.Skein.ClosedSurfaceBase.AzumayaClause
import Mathlib.RingTheory.Spectrum.Maximal.Topology

/-!
# Azumaya points from liftable derivations

Over a copy of the centre inside an affine prime algebra finite over it, a point is in the Azumaya
locus as soon as derivations spanning its cotangent space lift to the algebra.
-/

noncomputable section

namespace Canon

/-- Over a field of characteristic zero let `f` map `B` isomorphically onto the centre of an
affine prime algebra finite over its centre. A maximal ideal `m` of `B` is in the Azumaya locus if
there are derivations `δ i` of `B`, each extended by `f` to a derivation `D i` of the algebra, and
`x i ∈ m` with `∑ i, x i * δ i a ≡ a` modulo `m ^ 2` on `m`. -/
theorem mem_azumayaLocus_of_lifts {k B A : Type*} [Field k] [CharZero k] [CommRing B]
    [Algebra k B] [Ring A] [Algebra k A] [IsPrimeRing A] [Algebra.FiniteType k A]
    [Module.Finite (Subalgebra.center k A) A] (f : B →ₐ[k] A) (hinj : Function.Injective f)
    (hrange : f.range = Subalgebra.center k A) (m : MaximalSpectrum B) {n : ℕ}
    (δ : Fin n → Derivation ℤ B B) (D : Fin n → A →+ A)
    (hsmul : ∀ i b a, D i (f b * a) = f (δ i b) * a + f b * D i a)
    (hmul : ∀ i a a', D i (a * a') = D i a * a' + a * D i a') (x : Fin n → B)
    (hxm : ∀ i, x i ∈ m.asIdeal)
    (hx : ∀ a ∈ m.asIdeal, ∑ i, x i * δ i a - a ∈ m.asIdeal ^ 2) :
    ∃ hc : ∀ (b : B) (a : A), f b * a = a * f b,
      letI : Algebra B A := f.toRingHom.toAlgebra' hc
      m ∈ azumayaLocus B A := by
  obtain ⟨hc, -, -, hne⟩ := exists_central_isOpen_dense_azumayaLocus f hinj hrange
  refine ⟨hc, ?_⟩
  let : Algebra B A := f.toRingHom.toAlgebra' hc
  have hA : IsAffineAlmostAzumaya k A := ⟨inferInstance, inferInstance, inferInstance⟩
  have hmem : ∀ b, f b ∈ Subalgebra.center k A := fun b => hrange ▸ f.mem_range_self b
  let e : B ≃ₐ[k] Subalgebra.center k A := AlgEquiv.ofBijective (f.codRestrict _ hmem)
    ⟨fun x y h => hinj (congrArg Subtype.val h), fun z => by
      have hz : (z : A) ∈ f.range := by rw [hrange]; exact z.2
      obtain ⟨b, hb⟩ := hz
      exact ⟨b, Subtype.ext hb⟩⟩
  have : IsDomain B := by
    have := hA.isDomain_center
    exact e.toMulEquiv.isDomain _
  have : Algebra.FiniteType k B := by
    have := finiteType_center k A
    exact Algebra.FiniteType.equiv this e.symm
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  have : Module.Finite B A := by
    obtain ⟨G, hG⟩ := Module.Finite.fg_top (R := Subalgebra.center k A) (M := A)
    refine ⟨⟨G, Submodule.eq_top_iff'.2 fun a => ?_⟩⟩
    have ha : a ∈ Submodule.span (Subalgebra.center k A) (G : Set A) := hG ▸ Submodule.mem_top
    induction ha using Submodule.span_induction with
    | mem g hg => exact Submodule.subset_span hg
    | zero => simp
    | add _ _ _ _ h h' => exact Submodule.add_mem _ h h'
    | smul z y _ h =>
      obtain ⟨b, rfl⟩ := e.surjective z
      exact (show (e b) • y = b • y from rfl) ▸ Submodule.smul_mem _ _ h
  have : FaithfulSMul B A := (faithfulSMul_iff_algebraMap_injective B A).2 hinj
  exact mem_azumayaLocus_of_derivation k hne m δ D
    (fun i b a => hsmul i b a) hmul x hxm hx

end Canon
