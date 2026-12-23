import Canon.Other.Proofs.Lemmas.Algebra.Center.DomainUnicity

/-!
# The Azumaya locus over a copy of the centre

For an affine prime algebra finite over its centre and a homomorphism mapping a commutative algebra
isomorphically onto the centre, the Azumaya locus over that algebra is open, dense and nonempty.
-/

noncomputable section

namespace Canon

/-- For an affine prime algebra `A` finite over its centre and `f : B → A` injective with image
the centre, the values of `f` are central and the Azumaya locus of `A` over `B` is open, dense and
nonempty. -/
theorem exists_central_isOpen_dense_azumayaLocus {k B A : Type*} [Field k] [CommRing B]
    [Algebra k B] [Ring A] [Algebra k A] [IsPrimeRing A] [Algebra.FiniteType k A]
    [Module.Finite (Subalgebra.center k A) A] (f : B →ₐ[k] A) (hinj : Function.Injective f)
    (hrange : f.range = Subalgebra.center k A) :
    ∃ hc : ∀ (b : B) (a : A), f b * a = a * f b,
      letI : Algebra B A := f.toRingHom.toAlgebra' hc
      IsOpen (azumayaLocus B A) ∧ Dense (azumayaLocus B A) ∧ (azumayaLocus B A).Nonempty := by
  have hmem : ∀ b, f b ∈ Subalgebra.center k A := fun b => hrange ▸ f.mem_range_self b
  refine ⟨fun b a => ((Subalgebra.mem_center_iff.1 (hmem b)) a).symm, ?_⟩
  let : Algebra B A := f.toRingHom.toAlgebra'
    fun b a => ((Subalgebra.mem_center_iff.1 (hmem b)) a).symm
  have hfs : ∀ z : Subalgebra.center k A, ∃ b, f b = z := fun z => by
    have hz : (z : A) ∈ f.range := by rw [hrange]; exact z.2
    exact hz
  have : Algebra.FiniteType k B := by
    have := finiteType_center k A
    exact Algebra.FiniteType.equiv this
      (AlgEquiv.ofBijective (f.codRestrict _ hmem)
        ⟨fun x y h => hinj (congrArg Subtype.val h),
          fun z => (hfs z).imp fun b hb => Subtype.ext hb⟩).symm
  have : IsJacobsonRing B := isJacobsonRing_of_finiteType (A := k)
  have : Module.Finite B A := by
    obtain ⟨G, hG⟩ := Module.Finite.fg_top (R := Subalgebra.center k A) (M := A)
    refine ⟨⟨G, Submodule.eq_top_iff'.2 fun a => ?_⟩⟩
    have ha : a ∈ Submodule.span (Subalgebra.center k A) (G : Set A) := hG ▸ Submodule.mem_top
    induction ha using Submodule.span_induction with
    | mem g hg => exact Submodule.subset_span hg
    | zero => simp
    | add _ _ _ _ h h' => exact Submodule.add_mem _ h h'
    | smul z x _ h =>
      obtain ⟨b, hb⟩ := hfs z
      rw [show z • x = b • x from congrArg (· * x) hb.symm]
      exact Submodule.smul_mem _ _ h
  refine isOpen_dense_nonempty_azumayaLocus (B := B) (A := A) hinj (Set.ext fun a => ?_)
  refine ⟨fun ⟨b, hb⟩ => hb ▸ hmem b, fun ha => ?_⟩
  exact hfs ⟨a, ha⟩

end Canon
