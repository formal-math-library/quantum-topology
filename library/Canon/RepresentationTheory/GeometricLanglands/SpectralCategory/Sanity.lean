import Canon.DerivedGeometry.DG.SingularityLocus.Sanity
import Canon.Lemmas.ComplementaryLemmas.HopfQuotient.Coinvariants
import Canon.Lemmas.ComplementaryLemmas.LeviQuotient.Borel
import Canon.Lemmas.ComplementaryLemmas.LocSys.NilpotentCone
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.Stackification
import Canon.Lemmas.LanglandsStatement.LocalSystems.NilpTorusSupport
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.Equivalence
import Canon.RingTheory.HopfAlgebra.Radical.Sanity

/-!
# Tests for Levi quotients and nilpotent singular support

* The Borel subgroup of `GL₂` has the torus of the diagonal entries as its Levi quotient; the
  multiplicative group is its own Levi quotient, and the trivial group is not one.
* The Levi quotient is determined by the group, and its derivative is onto.
* Every affine group has a stack of local systems on each space and on each scheme.
* The zero section is nilpotent; for the trivial group and for tori all nilpotent codirections are zero.
-/

namespace GeometricLanglands.SpectralCategorySanity

universe u

open CategoryTheory Simplicial AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack HopfAlgebra

open scoped LaurentPolynomial

noncomputable section

section Levi

variable (k : Type u) [Field k] [PerfectField k]

/-- The Borel subgroup of the upper triangular matrices in `GL₂`, with the diagonal entries. -/
def borelTwo : LeviQuotient k (BorelTwo.CoordRing k) (AddMonoidAlgebra k (ℤ × ℤ)) where
  q := ComplementaryLemmas.LeviQuotient.diagonal k
  injective := ComplementaryLemmas.LeviQuotient.diagonal_injective k
  isUnipotentRadical := by
    rw [ComplementaryLemmas.LeviQuotient.map_ker_counit_diagonal]
    exact RadicalSanity.isUnipotentRadical_borel k

/-- The multiplicative group is reductive: it is its own Levi quotient. -/
def multiplicativeGroup : LeviQuotient k k[T;T⁻¹] k[T;T⁻¹] where
  q := BialgHom.id k _
  injective := Function.injective_id
  isUnipotentRadical := by
    have h (I : Ideal k[T;T⁻¹]) : I.map (BialgHom.id k k[T;T⁻¹]) = I :=
      (congrArg Ideal.span (Set.image_id _)).trans (Ideal.span_eq I)
    rw [h]
    exact RadicalSanity.isUnipotentRadical_gm k

/-- The trivial group is a quotient of the multiplicative group, but not its Levi quotient. -/
theorem isEmpty_leviQuotient_trivial : IsEmpty (LeviQuotient k k[T;T⁻¹] k) := by
  refine ⟨fun L => ?_⟩
  have h := L.isUnipotentRadical
  rw [(RingHom.injective_iff_ker_eq_bot (Bialgebra.counitAlgHom k k)).1 fun _ _ h => h,
    Ideal.map_bot] at h
  have h₁ : (LaurentPolynomial.T 1 - 1 : k[T;T⁻¹]) ∈ (⊥ : Ideal k[T;T⁻¹]) := by
    rw [RadicalSanity.isUnipotentRadical_unique k h (RadicalSanity.isUnipotentRadical_gm k)]
    simp [RingHom.mem_ker]
  exact one_ne_zero (AddMonoidAlgebra.single_left_injective (one_ne_zero (α := k))
    (sub_eq_zero.1 ((Submodule.mem_bot _).1 h₁)))

variable {k} {HP HM : Type u} [CommRing HP] [HopfAlgebra k HP] [Algebra.Smooth k HP] [CommRing HM]
  [HopfAlgebra k HM]

/-- The Levi quotient is determined by the group: any two are isomorphic over it, in one way. -/
theorem existsUnique_bialgEquiv {HM' : Type u} [CommRing HM'] [HopfAlgebra k HM']
    (L : LeviQuotient k HP HM) (L' : LeviQuotient k HP HM') :
    ∃! e : HM ≃ₐc[k] HM', ∀ a, L'.q (e a) = L.q a :=
  have : IsReduced HP := Algebra.Smooth.isReduced_of_field k
  ComplementaryLemmas.exists_bialgEquiv_of_kernelIdeal_eq L.injective L'.injective
    (RadicalSanity.isUnipotentRadical_unique k L.isUnipotentRadical L'.isUnipotentRadical)

/-- The derivative of a Levi quotient is onto. -/
theorem surjective_derivative (L : LeviQuotient k HP HM) :
    Function.Surjective (PointDerivation.map L.q) :=
  ComplementaryLemmas.surjective_map_of_isUnipotentRadical L.injective L.isUnipotentRadical

end Levi

section LocSys

variable {k : Type u} [Field k]

/-- Every affine group has a stack of local systems on each space and on each scheme. -/
theorem nonempty_locSysSingularSupport (T : LocSysDomain k) (H : Type u) [CommRing H]
    [HopfAlgebra k H] : Nonempty (LocSysSingularSupport T H) :=
  have ⟨W, η, h⟩ := exists_isUniversalMapTo_isDerivedStack (classifyingPoints k H)
  ⟨⟨⟨W, h.1⟩, η, h⟩⟩

variable {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- The stack does not depend on the choice of the classifying stack. -/
theorem exists_inverse {T : LocSysDomain k} (D D' : LocSysSingularSupport T H) :
    ∃ (f : D.BG ⟶ D'.BG) (g : D'.BG ⟶ D.BG),
      IsInducedClassifyingMap (BialgHom.id k H) D.η D'.η f ∧
        InfinityCat.AreNaturallyEquivalentOver D.BG.proj (f ≫ g).hom.left (𝟙 D.BG : D.BG ⟶ _).hom.left ∧
          InfinityCat.AreNaturallyEquivalentOver D'.BG.proj (g ≫ f).hom.left
            (𝟙 D'.BG : D'.BG ⟶ _).hom.left := by
  obtain ⟨f, hf⟩ := SSet.IsLocalAlong.exists_comp_areNaturallyEquivalentOver
    (D.isClassifyingStack.2.2 D'.BG.obj D'.BG.property D'.isClassifyingStack.2.1) D'.BG.property
    (classifyingPointsMap (BialgHom.id k H) ≫ D'.η)
  have hf' : IsInducedClassifyingMap (BialgHom.id k H) D.η D'.η (ObjectProperty.homMk f) := hf
  obtain ⟨g, h⟩ := exists_inverse_of_isInducedClassifyingMap D'.isClassifyingStack
    D.isClassifyingStack Function.bijective_id hf'
  exact ⟨_, g, hf', h⟩

/-- For a reductive group, which is its own Levi quotient, every codirection comes from the Levi
quotient. -/
theorem singularLocus_eq_top {k H : Type} [Field k] [PerfectField k] [CommRing H] [HopfAlgebra k H]
    [Algebra.Smooth k H] {T : LocSysDomain k} (L : LeviQuotient k H H) (hL : L.q = BialgHom.id k H)
    (D : LocSysSingularSupport T H) : L.singularLocus D = ⊤ := by
  refine SupportCondition.ext (Set.eq_univ_of_forall fun x => ?_)
  obtain ⟨y, p, rfl⟩ : ∃ y p, chartPoint (Y := D.loc) y p = x := by
    induction x using Quot.ind with | _ a => exact ⟨a.1, a.2, rfl⟩
  obtain ⟨e, he⟩ := D.exists_edge_id y
  have h₁ : IsInducedClassifyingMap L.q D.η D.η (𝟙 D.BG) := by
    rw [hL]
    exact isInducedClassifyingMap_id D.η
  have h₂ : p ∈ ((⊤ : SupportCondition D.loc).pullback (T.localSystemsMap (𝟙 D.BG))) y :=
    SupportCondition.subset_ofCharts _ ⟨y, e, 𝟙 _, he, p, trivial,
      (DG.SingularityLocusSanity.liesOver_id_iff p p).2 rfl⟩
  exact ⟨D, 𝟙 D.BG, h₁, h₂⟩

variable [IsAlgClosed k]

/-- On a scheme the cone is the global nilpotent cone of the stack of local systems. -/
theorem nilp_deRham {X : Over (Spec (CommRingCat.of k))} (D : LocSysSingularSupport (.deRham X) H) :
    D.nilp = LanglandsStatement.nilpotentSupport X H D.η := by
  refine congrArg SupportCondition.ofCharts (funext fun y => Set.ext fun p => ⟨?_, ?_⟩)
  · rintro ⟨H', _, _, π, P, f, h₁, h₂, h⟩
    exact ⟨H', _, _, π, P.BG, P.η, f, h₁, P.isClassifyingStack, h₂, h⟩
  · rintro ⟨H', _, _, π, Z', η', f, h₁, h₂, h₃, h⟩
    exact ⟨H', _, _, π, ⟨Z', η', h₂⟩, f, h₁, h₃, h⟩

variable [CharZero k]

/-- For a torus every nilpotent codirection is zero, if the stack of local systems is quasi-smooth. -/
theorem nilp_torus {X : Over (Spec (CommRingCat.of k))} (D : LocSysSingularSupport (.deRham X) H)
    (hD : IsQuasiSmoothStack D.loc) {r : ℕ} (e : H ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ)) :
    D.nilp = zeroSectionCondition D.loc :=
  (nilp_deRham D).trans (LanglandsStatement.nilpotentSupport_eq_zeroSectionCondition X
    (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k) D.isClassifyingStack hD e)

/-- For the trivial group, on each space and on each scheme, there are codirections at some smooth point,
and all of them are nilpotent and zero. -/
theorem exists_nilp_eq_univ (T : LocSysDomain k) :
    ∃ (D : LocSysSingularSupport T k) (y : (smoothPoints D.loc : SSet.{u + 1}) _⦋0⦌),
      D.nilp y = Set.univ ∧
        DG.zeroSectionLocus (algebraOf ((smoothPoints.algebra D.loc).app _ y)).1 = Set.univ ∧
          (D.nilp y).Nonempty :=
  LocSysSingularSupport.exists_trivialGroup T

end LocSys

end

end GeometricLanglands.SpectralCategorySanity
