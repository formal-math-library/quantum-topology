/-
Tests for the quantum representation of the mapping class group at an odd level.
-/
import Canon.QuantumRep.SO3Rep
import Canon.QuantumRep.BHMVRep
import Canon.QuantumRep.OperatorSpace.Sanity
import Canon.Lemmas.LinearAlgebra.SkolemNoether
import Canon.Lemmas.FurtherNotions.OperatorAgreement
import Canon.Lemmas.QuantumRep.LevelTwo
import Canon.Lemmas.QuantumRep.SixthRootRadical
import Canon.Lemmas.QuantumRep.TorusMatrixModel
import Canon.Lemmas.QuantumRep.TorusTwelfthRoot
import Canon.Lemmas.QuantumRep.TwistFunctional
import Canon.Lemmas.Skein.EuclideanLinkingFunctional
import Canon.Lemmas.QuantumRep.InfiniteImage.Range
import Canon.Lemmas.QuantumRep.InfiniteImage.Standard
import Canon.Lemmas.QuantumRep.InfiniteImage.Transport
import Canon.Lemmas.Surface.SmoothClassification
import Canon.Lemmas.Surface.StandardHalfTurnClass
import Canon.Lemmas.WRT.SO3Torus

/-!
# Tests for `QuantumRep.so3Rep`

* The representation of the theory.  The framed links of a thickened closed surface act on its
  vector space `V_r`, and a mapping class acts on their operators by the conjugation with its
  operator on `V_r` (`exists_apply_so3Rep_eq_conj`).
* The torus at every odd level `r`, the setting of the source: the space has dimension
  `(r - 1) / 2`, the operators of framed links are all its endomorphisms, and the two generators of
  the mapping class group act by the conjugations with the matrices of the theory
  (`exists_so3Rep_torus_eq_conj`).
* The projective representation on the torus at `r = 6`: the operator space is
  `End(ℂ²)`, with composites for stacks, and the Dehn twist acts by the diagonal matrix of the
  twist coefficients `1` and `-A³` (`existsUnique_projective_so3Rep_torus_of_six`).
* The level `3`, where the parameter is a primitive sixth root of unity and the vector spaces
  of the theory are lines: every mapping class of every surface goes to the identity
  (`so3Rep_eq_one_of_three`).
* The stated default for even `r`, on the torus: at `r = 6` the parameter is a primitive twelfth
  root of unity and the image of the Dehn twist has order `4`
  (`orderOf_so3Rep_torus_twist_of_six`, `so3Rep_torus_twist_ne_one_of_six`).  With the level `3`
  this shows the order `2 r` of the parameter in the values: the twist acts at the twelfth
  roots of unity and not at the sixth.
* The torus: the elliptic involution goes to the identity at every level
  (`so3Rep_torus_ellipticInvolution`), as in the source.
* The link with `QuantumRep.rep`, which gives the same automorphism class by class
  (`so3Rep_apply`), and with `QuantumRep.bhmvRep`: at an even `r = 2 k` the stated default is
  the SU(2) representation of the level `k` (`so3Rep_two_mul_eq_bhmvRep`).
* The value on the operators of framed links (`so3Rep_apply_mk`,
  `so3Rep_apply_mk_empty`), which no other map from the mapping class group to the automorphisms
  of the operator space takes (`eq_so3Rep_of_forall_apply_mk`).
* The projective form of the source.  Whenever the operators are identified with all
  endomorphisms of a vector space `V`, stacks of links being composites, there is exactly one
  homomorphism from the mapping class group to the group of linear automorphisms of `V` modulo
  scalars whose classes implement the representation by conjugation, whatever lift is taken
  (`existsUnique_projective_so3Rep`); the images of conjugate classes are conjugate
  (`so3Rep_conj`).
* The stated default for even `r`, at `r = 4`: every mapping class goes to the identity
  (`so3Rep_eq_one_of_four`).
* The image is infinite at every odd level `r ≥ 5` on a closed oriented surface of genus at least
  two (`infinite_range_so3Rep`, `infinite_range_so3Rep_standard`), so some mapping class of the
  standard surface of genus two does not go to the identity at the level `5`
  (`exists_so3Rep_standard_ne_one`).
* The stated default for a surface with boundary, on the closed disc at `r = 6`: with the
  colour `0` on its boundary circle the disc has a line for its space, and the image of every
  mapping class has a value that is not zero (`exists_so3Rep_disc_apply_ne_zero`).  With the
  colour `1` the space of the disc is zero (`apply_eq_zero_of_disc_colour_one`) and no
  automorphism of it has such a value.
-/

namespace QuantumRep.SO3RepSanity

open scoped Manifold ContDiff

section Theory

open Skein WRT

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  [IsEmpty (I.boundary S)] [Nonempty S] {o : Manifold.Orientation I S} {g : ℕ}

/-- The operators of framed links on the space of a Heegaard splitting: the empty link has the
identity for its operator, stacks of links have composites, and every skein has the operator of a
combination of links. -/
private theorem exists_operators (s : HeegaardSplitting o g) (A : ℂˣ) :
    ∃ Φ : OperatorSpace o (∅ : Set S) A 0 0 →ₗ[ℂ] Module.End ℂ (BHMVSpace s ℂ A),
      (∀ (L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured (∅ : Set S) × ℝ))
        (K : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)), (K : Set (S × ℝ)) = shadow L →
          Φ (OperatorSpace.mk o ∅ A 0 0 L) = skeinOperator s ℂ A (SkeinModule.mk _ ℂ A K)) ∧
      Φ (OperatorSpace.mk o ∅ A 0 0 ∅) = 1 ∧
      (∀ L₁ L₂, Φ (OperatorSpace.mk o ∅ A 0 0 (L₁.stack L₂)) =
        Φ (OperatorSpace.mk o ∅ A 0 0 L₁) * Φ (OperatorSpace.mk o ∅ A 0 0 L₂)) ∧
      ∀ x, ∃ y, Φ y = skeinOperator s ℂ A x := by
  obtain ⟨Ψ, hΨ⟩ := s.exists_algHom_radicalQuotient A
  have hΦ : ∀ (L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured (∅ : Set S) × ℝ))
      (K : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)), (K : Set (S × ℝ)) = shadow L →
        (Ψ.toLinearMap ∘ₗ (OperatorSpace.toRadicalQuotient o A 0 0).toLinearMap)
            (OperatorSpace.mk o ∅ A 0 0 L) = skeinOperator s ℂ A (SkeinModule.mk _ ℂ A K) := by
    intro L K h
    change Ψ (OperatorSpace.toRadicalQuotient o A 0 0 (OperatorSpace.mk o ∅ A 0 0 L)) = _
    rw [OperatorSpace.toRadicalQuotient_mk, hΨ]
    congr 1
    exact SkeinModule.map_mk_of_coe_eq (contMDiff_subtype_val.prodMap contMDiff_id)
      (Subtype.val_injective.prodMap Function.injective_id)
      (preserves_prodMap_id_of_contMDiff contMDiff_subtype_val
        HeegaardSplitting.preserves_val_punctured_empty) h
  refine ⟨_, hΦ, ?_, fun L₁ L₂ => ?_, fun x => ?_⟩
  · exact (congrArg Ψ (map_one (radicalQuotientMk _ A))).trans (map_one Ψ)
  · change Ψ (OperatorSpace.toRadicalQuotient o A 0 0 _) =
      Ψ (OperatorSpace.toRadicalQuotient o A 0 0 _) * Ψ (OperatorSpace.toRadicalQuotient o A 0 0 _)
    rw [OperatorSpace.toRadicalQuotient_mk, OperatorSpace.toRadicalQuotient_mk,
      OperatorSpace.toRadicalQuotient_mk, ← SkeinAlgebra.mk_mul_mk, map_mul, map_mul]
  · obtain ⟨κ, hκ⟩ := s.exists_algHom_skeinOperator ℂ A
    rw [← hκ]
    induction x using SkeinModule.induction_on with
    | hmk K =>
      obtain ⟨L, hL, -⟩ := HeegaardSplitting.exists_lift (oF := o) (A := A) K
      exact ⟨_, (hΦ L K hL.symm).trans (hκ _).symm⟩
    | hadd x y hx hy =>
      obtain ⟨⟨x', hx⟩, y', hy⟩ := And.intro hx hy
      exact ⟨x' + y', by rw [map_add, hx, hy, map_add]⟩
    | hsmul c x hx =>
      obtain ⟨x', hx⟩ := hx
      exact ⟨c • x', by rw [map_smul, hx, map_smul]⟩

/-- **Agreement with the theory.**  Let `s` be a Heegaard splitting of the 3-sphere along the closed
surface `S`, and `V_r(S)` the vector space of the theory in the form which `s` gives it.  The framed
links of `S × ℝ` act on `V_r(S)`, stacks of links by composites, and the image of a mapping class
`φ` is the conjugation by every automorphism `T` of `V_r(S)` that represents the value at `φ` of the
projective representation of the theory. -/
theorem exists_apply_so3Rep_eq_conj (s : HeegaardSplitting o g) (r : ℕ)
    (A : {A : ℂˣ // IsPrimitiveRoot A (2 * r)}) :
    ∃ Φ : OperatorSpace o (∅ : Set S) (A : ℂˣ) 0 0 →ₗ[ℂ] Module.End ℂ (BHMVSpace s ℂ A),
      Φ (OperatorSpace.mk o ∅ A 0 0 ∅) = 1 ∧
      (∀ L₁ L₂, Φ (OperatorSpace.mk o ∅ A 0 0 (L₁.stack L₂)) =
        Φ (OperatorSpace.mk o ∅ A 0 0 L₁) * Φ (OperatorSpace.mk o ∅ A 0 0 L₂)) ∧
      ∀ ρ, IsQuantumRepresentation s r A ρ → ∀ φ T, QuotientGroup.mk T = ρ φ →
        ∀ x, Φ (so3Rep o r A φ x) = T.toLinearMap ∘ₗ Φ x ∘ₗ T.symm.toLinearMap := by
  obtain ⟨Φ, hΦ, h1, hmul, -⟩ := exists_operators s (A : ℂˣ)
  refine ⟨Φ, h1, hmul, fun ρ hρ φ T hT x => ?_⟩
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
  exact FurtherNotions.apply_rep_eq_conj s hΦ ((hρ.2.2 ρ).2 rfl f T hT) (preservesColours_empty 0 _) x

end Theory

section OddTorus

open Skein WRT Export.CliffordTorus

/-- An automorphism that carries curves as `f` does carries the operators of all framed links. -/
private theorem apply_so3Rep_eq_conj_of_carriesCurves {r : ℕ} (h3 : 3 ≤ r)
    (A : {A : ℂˣ // IsPrimitiveRoot A (2 * r)}) (hA : IsPrimitiveRoot (((A : ℂˣ) : ℂ) ^ 2) r)
    {s : HeegaardSplitting Surface.torusOrientation 1}
    {Φ : OperatorSpace Surface.torusOrientation (∅ : Set (Circle × Circle)) (A : ℂˣ) 0 0 →ₗ[ℂ]
      Module.End ℂ (BHMVSpace s ℂ A)}
    (hΦ : ∀ (L : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
        (punctured (∅ : Set (Circle × Circle)) × ℝ))
      (K : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ)),
      (K : Set ((Circle × Circle) × ℝ)) = shadow L →
        Φ (OperatorSpace.mk Surface.torusOrientation ∅ A 0 0 L) =
          skeinOperator s ℂ A (SkeinModule.mk _ ℂ A K))
    {f : Surface.diffeoGroup Surface.torusOrientation (∅ : Set (Circle × Circle))}
    {T : BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A} (hT : SO3Torus.CarriesCurves s A f T)
    (x : OperatorSpace Surface.torusOrientation (∅ : Set (Circle × Circle)) (A : ℂˣ) 0 0) :
    Φ (so3Rep Surface.torusOrientation r A (QuotientGroup.mk f) x) = T.conj (Φ x) := by
  obtain ⟨κ, hκ⟩ := s.exists_algHom_skeinOperator ℂ (A : ℂˣ)
  have hf := Surface.contMDiff_of_mem_diffeoGroup f.2
  let φ := SkeinAlgebra.mapAlgHom (R := ℂ) (A := (A : ℂˣ)) hf
    (f : Circle × Circle ≃ₜ Circle × Circle).injective f.2.1.1.2.2
  have hφ : (T.conjAlgEquiv ℂ).toAlgHom.comp κ = κ.comp φ := by
    refine AlgHom.ext_of_adjoin_eq_top
      (adjoin_meridian_longitude_eq_top (Checks.TorusSpace.pow_four_ne_one h3 hA)) ?_
    have h (p q : ℤ) : ((T.conjAlgEquiv ℂ).toAlgHom.comp κ)
          (curveClass Surface.torusOrientation ℂ (A : ℂˣ) (torusCurve p q)) =
        (κ.comp φ) (curveClass Surface.torusOrientation ℂ (A : ℂˣ) (torusCurve p q)) := by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, hκ, hκ]
      exact (hT (torusCurve p q)).trans (congrArg _ (SO3Torus.map_curveClass f A _).symm)
    rintro _ (rfl | rfl)
    · exact h _ _
    · exact h _ _
  refine (FurtherNotions.apply_rep_eq_conj s hΦ (fun L L' hL => ?_)
    (preservesColours_empty 0 _) x).trans rfl
  have h1 : φ (SkeinModule.mk _ ℂ (A : ℂˣ) L) = SkeinModule.mk _ ℂ (A : ℂˣ) L' :=
    SkeinModule.map_mk_of_coe_eq (hf.prodMap contMDiff_id)
      ((f : Circle × Circle ≃ₜ Circle × Circle).injective.prodMap Function.injective_id)
      (preserves_prodMap_id_of_contMDiff hf f.2.1.1.2.2) hL
  refine LinearMap.ext fun v => ?_
  have h2 : T.conj (κ (SkeinModule.mk _ ℂ (A : ℂˣ) L)) (T v) =
      κ (φ (SkeinModule.mk _ ℂ (A : ℂˣ) L)) (T v) :=
    LinearMap.congr_fun (DFunLike.congr_fun hφ _) (T v)
  rw [h1, hκ, hκ, LinearEquiv.conj_apply_apply, T.symm_apply_apply] at h2
  exact h2

/-- The matrix of an automorphism is invertible, and conjugations go to conjugations. -/
private theorem exists_unit_toMatrix {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (e : Module.Basis (Fin n) ℂ V) (T : V ≃ₗ[ℂ] V) :
    ∃ U : (Matrix (Fin n) (Fin n) ℂ)ˣ, U.1 = LinearMap.toMatrixAlgEquiv e T.toLinearMap ∧
      ∀ X : Module.End ℂ V, LinearMap.toMatrixAlgEquiv e (T.conj X) =
        U.1 * LinearMap.toMatrixAlgEquiv e X * U⁻¹.1 := by
  refine ⟨Units.map (LinearMap.toMatrixAlgEquiv e : Module.End ℂ V →* Matrix (Fin n) (Fin n) ℂ)
    (LinearMap.GeneralLinearGroup.ofLinearEquiv T), rfl, fun X => ?_⟩
  exact (congrArg (LinearMap.toMatrixAlgEquiv e) (show T.conj X =
    T.toLinearMap * X * T.symm.toLinearMap from rfl)).trans (by rw [map_mul, map_mul]; rfl)

/-- **The torus at every odd level.**  Let `r ≥ 3` be odd and `A` a primitive `2 r`-th root of
unity.  The operators of the framed links of the thickened torus are matrices of size `(r - 1) / 2`,
the dimension of the vector space `V_r` of the torus in the source, with a row for each of the
colours `0, 2, …, r - 3`.  Stacks of links are products, and every matrix is a combination of
operators.  The class of the Dehn twist `(z, w) ↦ (z, z w)` acts by the conjugation with the
diagonal matrix of the `A^(-j (j + 2))`, and the class of `(z, w) ↦ (w⁻¹, z)` by the conjugation
with the matrix of the quantum integers `[(i + 1) (j + 1)]`, for the colours `i` and `j`. -/
theorem exists_so3Rep_torus_eq_conj {r : ℕ} (hodd : Odd r) (h3 : 3 ≤ r)
    (A : {A : ℂˣ // IsPrimitiveRoot A (2 * r)}) :
    ∃ Φ : OperatorSpace Surface.torusOrientation (∅ : Set (Circle × Circle)) (A : ℂˣ) 0 0 →ₗ[ℂ]
        Matrix (Fin ((r - 1) / 2)) (Fin ((r - 1) / 2)) ℂ,
      Function.Surjective Φ ∧ Φ (OperatorSpace.mk Surface.torusOrientation ∅ A 0 0 ∅) = 1 ∧
      (∀ L₁ L₂, Φ (OperatorSpace.mk Surface.torusOrientation ∅ A 0 0 (L₁.stack L₂)) =
        Φ (OperatorSpace.mk Surface.torusOrientation ∅ A 0 0 L₁) *
          Φ (OperatorSpace.mk Surface.torusOrientation ∅ A 0 0 L₂)) ∧
      ∃ T S : (Matrix (Fin ((r - 1) / 2)) (Fin ((r - 1) / 2)) ℂ)ˣ,
        T.1 = Matrix.diagonal (fun i : Fin ((r - 1) / 2) =>
          ((A : ℂˣ) : ℂ) ^ (-(2 * (i : ℕ) * (2 * (i : ℕ) + 2)) : ℤ)) ∧
        (∀ i j, S.1 i j =
          (((A : ℂˣ) : ℂ) ^ (2 * ((2 * (i : ℕ) + 1) * (2 * (j : ℕ) + 1))) -
            (((A : ℂˣ) : ℂ) ^ (2 * ((2 * (i : ℕ) + 1) * (2 * (j : ℕ) + 1))))⁻¹) /
              (((A : ℂˣ) : ℂ) ^ 2 - (((A : ℂˣ) : ℂ) ^ 2)⁻¹)) ∧
        (∀ f : Surface.diffeoGroup Surface.torusOrientation (∅ : Set (Circle × Circle)),
          (∀ x, (f : Circle × Circle ≃ₜ Circle × Circle) x = (x.1, x.1 * x.2)) →
            ∀ x, Φ (so3Rep Surface.torusOrientation r A (QuotientGroup.mk f) x) =
              T.1 * Φ x * T⁻¹.1) ∧
        ∀ f : Surface.diffeoGroup Surface.torusOrientation (∅ : Set (Circle × Circle)),
          (∀ x, (f : Circle × Circle ≃ₜ Circle × Circle) x = (x.2⁻¹, x.1)) →
            ∀ x, Φ (so3Rep Surface.torusOrientation r A (QuotientGroup.mk f) x) =
              S.1 * Φ x * S⁻¹.1 := by
  have h2 : IsPrimitiveRoot ((A : ℂˣ) : ℂ) (2 * r) := IsPrimitiveRoot.coe_units_iff.2 A.2
  have hA : IsPrimitiveRoot (((A : ℂˣ) : ℂ) ^ 2) r := h2.pow (by omega) rfl
  have hAN : ((A : ℂˣ) : ℂ) ^ r = -1 := by
    have h1 : ((A : ℂˣ) : ℂ) ^ r * ((A : ℂˣ) : ℂ) ^ r = 1 := by
      rw [← pow_add, ← two_mul]
      exact h2.pow_eq_one
    exact (mul_self_eq_one_iff.1 h1).resolve_left
      (h2.pow_ne_one_of_pos_of_lt (by omega) (by omega))
  by_contra hcon
  obtain ⟨s, hl, hb⟩ := Clifford.exists_splitting
  obtain ⟨Φ, hΦ, h1, hmul, hsk⟩ := exists_operators s (A : ℂˣ)
  have hs : Function.Surjective Φ := by
    obtain ⟨κ, hκ⟩ := s.exists_algHom_skeinOperator ℂ (A : ℂˣ)
    have htop : κ.range = ⊤ := by
      refine top_le_iff.1 ((SO3Torus.adjoin_eq_top s hl hb hodd h3 hA).ge.trans
        (Algebra.adjoin_le ?_))
      rintro _ (rfl | rfl)
      · exact ⟨_, (Polynomial.aeval_algHom_apply κ _ _).symm.trans (by rw [hκ]; rfl)⟩
      · exact ⟨_, (Polynomial.aeval_algHom_apply κ _ _).symm.trans (by rw [hκ]; rfl)⟩
    intro y
    obtain ⟨x, rfl⟩ := (AlgHom.range_eq_top κ).1 htop y
    obtain ⟨z, hz⟩ := hsk x
    exact ⟨z, hz.trans (hκ x).symm⟩
  obtain ⟨e, he⟩ := SO3Torus.exists_evenBasis s hl hb hodd h3 hA
  obtain ⟨T, hT, hTe⟩ := SO3Torus.exists_twist s hl hb hodd h3 hA hAN
  obtain ⟨S, hS, hSe⟩ := SO3Torus.exists_swap s hl hb hodd h3 hA
  obtain ⟨T', hT', hTc⟩ := exists_unit_toMatrix e T
  obtain ⟨S', hS', hSc⟩ := exists_unit_toMatrix e S
  refine hcon ⟨(LinearMap.toMatrixAlgEquiv e).toLinearMap ∘ₗ Φ,
    (LinearMap.toMatrixAlgEquiv e).surjective.comp hs, ?_, fun L₁ L₂ => ?_, T', S', ?_, ?_, ?_, ?_⟩
  · exact (congrArg (LinearMap.toMatrixAlgEquiv e) h1).trans (map_one _)
  · exact (congrArg (LinearMap.toMatrixAlgEquiv e) (hmul L₁ L₂)).trans (map_mul _ _ _)
  · refine hT'.trans (Matrix.ext fun i j => ?_)
    rw [LinearMap.toMatrixAlgEquiv_apply, LinearEquiv.coe_coe, he, hTe, ← he, map_smul,
      e.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_apply,
      Matrix.diagonal_apply]
    split_ifs with h h' h'
    · rw [h]
    · exact absurd h.symm h'
    · exact absurd h'.symm h
    · rfl
  · intro i j
    have h (k : Fin ((r - 1) / 2)) : colour s (A : ℂˣ) (2 * (k : ℕ)) = e k := (he k).symm
    rw [hS', LinearMap.toMatrixAlgEquiv_apply, LinearEquiv.coe_coe, he, hSe, Finset.sum_range]
    simp only [h, map_sum, map_smul, e.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
      Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    have hk : 2 * ((2 * ((j : ℕ) : ℤ) + 1) * (2 * ((i : ℕ) : ℤ) + 1)) =
        ((2 * ((2 * (i : ℕ) + 1) * (2 * (j : ℕ) + 1)) : ℕ) : ℤ) := by
      push_cast
      ring
    rw [SO3Torus.sEntry, ((even_two_mul _).add (even_two_mul _)).neg_one_zpow, one_mul, hk,
      zpow_neg, zpow_natCast]
  · intro f hf x
    obtain rfl : f = Torus.slDiffeo Surface.torusOrientation SO3Torus.meridianTwist :=
      Subtype.ext (Homeomorph.ext fun x => (hf x).trans (by
        rw [Torus.slDiffeo_apply]
        simp [SO3Torus.meridianTwist]))
    exact (congrArg (LinearMap.toMatrixAlgEquiv e)
      (apply_so3Rep_eq_conj_of_carriesCurves h3 A hA hΦ hT x)).trans (hTc _)
  · intro f hf x
    obtain rfl : f = Torus.slDiffeo Surface.torusOrientation ModularGroup.S :=
      Subtype.ext (Homeomorph.ext fun x => (hf x).trans (by
        rw [Torus.slDiffeo_apply]
        simp [ModularGroup.S]))
    exact (congrArg (LinearMap.toMatrixAlgEquiv e)
      (apply_so3Rep_eq_conj_of_carriesCurves h3 A hA hΦ hS x)).trans (hSc _)

end OddTorus

section LevelThree

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- **The level `3`.**  The parameter of the level `3` is a primitive sixth root of unity.
There the Kauffman bracket of every framed link is `1`, the vector spaces of the theory are
lines, and every mapping class of every surface goes to the identity.  The parameter is not
a primitive twelfth root of unity, at which the Dehn twist of the torus has an image of order
`4` (`orderOf_so3Rep_torus_twist_of_six`). -/
theorem so3Rep_eq_one_of_three [T2Space S] (o : Manifold.Orientation I S)
    (A : {A : ℂˣ // IsPrimitiveRoot A (2 * 3)}) (φ : Surface.Mod o (∅ : Set S)) :
    so3Rep o 3 A φ = 1 := by
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
  have h6 : IsPrimitiveRoot ((A : ℂˣ) : ℂ) 6 := IsPrimitiveRoot.coe_units_iff.2 A.2
  have h3 : (((A : ℂˣ) : ℂ) ^ 3 - 1) * (((A : ℂˣ) : ℂ) ^ 3 + 1) = 0 := by
    linear_combination h6.pow_eq_one
  have h3' : ((A : ℂˣ) : ℂ) ^ 3 - 1 ≠ 0 :=
    sub_ne_zero.2 (h6.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num))
  have h2 : ((A : ℂˣ) : ℂ) ^ 2 ≠ 1 := h6.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
  have h1 : ((A : ℂˣ) : ℂ) + 1 ≠ 0 := fun h =>
    h2 (by linear_combination (((A : ℂˣ) : ℂ) - 1) * h)
  have hA : ((A : ℂˣ) : ℂ) ^ 2 = ((A : ℂˣ) : ℂ) - 1 := by
    have h := (mul_eq_zero.1 h3).resolve_left h3'
    refine sub_eq_zero.1 (mul_left_cancel₀ h1 ?_)
    linear_combination h
  have h0 : so3Rep o 3 A (QuotientGroup.mk f) (OperatorSpace.mk o ∅ A 0 0 ∅) =
      OperatorSpace.mk o ∅ A 0 0 ∅ :=
    rep_mk_of_shadow (preservesColours_empty 0 _) f rfl
      (by simp [shadow, Skein.FramedLink.coe_empty])
  refine LinearEquiv.ext fun x => ?_
  obtain ⟨a, rfl⟩ := OperatorSpace.exists_eq_smul_mk_empty_of_sq_eq_sub_one o ∅ 0 0 hA x
  rw [map_smul, h0]
  rfl

end LevelThree

section Torus

/-- **The default for even `r`, on the torus.**  At `r = 6` the parameter is a primitive twelfth
root of unity, the parameter of the SU(2) theory of level `3`, whose vector space for the torus
has dimension `2`.  The same formula sends the class of the Dehn twist `(z, w) ↦ (z * w, w)`, a
class of infinite order, to an automorphism of order exactly `4`. -/
theorem orderOf_so3Rep_torus_twist_of_six (A : {A : ℂˣ // IsPrimitiveRoot A (2 * 6)})
    (f : Surface.diffeoGroup Surface.torusOrientation (∅ : Set (Circle × Circle)))
    (hf : ∀ x : Circle × Circle, (f : Circle × Circle ≃ₜ Circle × Circle) x = (x.1 * x.2, x.2)) :
    orderOf (so3Rep Surface.torusOrientation 6 A (QuotientGroup.mk f)) = 4 := by
  have e : f = Torus.slDiffeo Surface.torusOrientation Torus.twistMatrix :=
    Subtype.ext (Homeomorph.ext fun x => (hf x).trans
      (Torus.slDiffeo_twistMatrix_apply Surface.torusOrientation x).symm)
  rw [e]
  exact orderOf_rep_torus_twist (A : ℂˣ)
    ((isPrimitiveRoot_twelve_iff_sq_add_sq (A : ℂˣ)).1 A.2) 0 0

/-- At `r = 6` the class of the Dehn twist of the torus does not go to the identity. -/
theorem so3Rep_torus_twist_ne_one_of_six (A : {A : ℂˣ // IsPrimitiveRoot A (2 * 6)})
    (f : Surface.diffeoGroup Surface.torusOrientation (∅ : Set (Circle × Circle)))
    (hf : ∀ x : Circle × Circle, (f : Circle × Circle ≃ₜ Circle × Circle) x = (x.1 * x.2, x.2)) :
    so3Rep Surface.torusOrientation 6 A (QuotientGroup.mk f) ≠ 1 := by
  intro h
  have h4 := orderOf_so3Rep_torus_twist_of_six A f hf
  rw [h, orderOf_one] at h4
  norm_num at h4

/-- **The elliptic involution** (the source's Lemma 3.5).  At every level `r` and every
primitive `2 r`-th root of unity, the quantum representation of the torus sends the class of
the elliptic involution `(z, w) ↦ (z⁻¹, w⁻¹)` to the identity. -/
theorem so3Rep_torus_ellipticInvolution (r : ℕ) (A : {A : ℂˣ // IsPrimitiveRoot A (2 * r)})
    (f : Surface.diffeoGroup Surface.torusOrientation (∅ : Set (Circle × Circle)))
    (hf : ∀ x : Circle × Circle, (f : Circle × Circle ≃ₜ Circle × Circle) x = (x.1⁻¹, x.2⁻¹)) :
    so3Rep Surface.torusOrientation r A (QuotientGroup.mk f) = 1 := by
  have e : f = Torus.slDiffeo Surface.torusOrientation (-1) :=
    Subtype.ext (Homeomorph.ext fun x => (hf x).trans (by
      rw [Torus.slDiffeo_apply]
      simp))
  rw [e]
  exact rep_torus_slDiffeo_neg_one (A : ℂˣ) 0 0

end Torus

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (r : ℕ) (A : {A : ℂˣ // IsPrimitiveRoot A (2 * r)})

/-- **The link with `QuantumRep.rep`.**  The homomorphism sends every mapping class to the
automorphism of the operator space that `QuantumRep.rep` gives, for the surface without marked
points and the colour `0` on its boundary. -/
theorem so3Rep_apply [T2Space S] (φ : Surface.Mod o (∅ : Set S)) :
    so3Rep o r A φ = rep o ∅ A 0 0 φ :=
  rfl

/-- **The link with the SU(2) representation.**  At an even `r = 2 k` the parameter is a
primitive `4 k`-th root of unity, and the stated default is the SU(2)-BHMV representation
`QuantumRep.bhmvRep` of the level `k`: the two homomorphisms take the same value on every
mapping class. -/
theorem so3Rep_two_mul_eq_bhmvRep [T2Space S] (k : ℕ) (B : ℂˣ) (hB : IsPrimitiveRoot B (4 * k))
    (φ : Surface.Mod o (∅ : Set S)) :
    so3Rep o (2 * k) ⟨B, (show IsPrimitiveRoot B (2 * (2 * k)) by rw [← mul_assoc]; exact hB)⟩ φ =
      bhmvRep o k ⟨B, hB⟩ φ :=
  rfl

/-- **Value on the operators of framed links.**  The image of the class of a diffeomorphism `f`
sends the operator of a framed link `L` to the operator of any framed link whose shadow is the
image of the shadow of `L` under `f × id`: it is the conjugation by `ρ_r(f)`, which carries the
curve operator of a curve to that of its image. -/
theorem so3Rep_apply_mk [T2Space S] (f : Surface.diffeoGroup o (∅ : Set S))
    (L L' : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured (∅ : Set S) × ℝ))
    (h : shadow L' = Prod.map (f : S ≃ₜ S) id '' shadow L) :
    so3Rep o r A (QuotientGroup.mk f) (OperatorSpace.mk o ∅ A 0 0 L) =
      OperatorSpace.mk o ∅ A 0 0 L' :=
  rep_mk_of_shadow (preservesColours_empty 0 _) f rfl h

/-- Every mapping class fixes the operator of the empty link, the identity of `V_r(S)`. -/
theorem so3Rep_apply_mk_empty [T2Space S] (φ : Surface.Mod o (∅ : Set S)) :
    so3Rep o r A φ (OperatorSpace.mk o ∅ A 0 0 ∅) = OperatorSpace.mk o ∅ A 0 0 ∅ := by
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
  refine so3Rep_apply_mk o r A f ∅ ∅ ?_
  simp [shadow, Skein.FramedLink.coe_empty]

/-- **Uniqueness.**  A map from the mapping class group to the automorphisms of the operator
space that sends the operator of every framed link to the operator of its image is the
representation: the operators of framed links span the operator space. -/
theorem eq_so3Rep_of_forall_apply_mk [T2Space S]
    (ρ : Surface.Mod o (∅ : Set S) → OperatorSpace o ∅ A 0 0 ≃ₗ[ℂ] OperatorSpace o ∅ A 0 0)
    (hρ : ∀ (f : Surface.diffeoGroup o (∅ : Set S))
      (L L' : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured (∅ : Set S) × ℝ)),
      shadow L' = Prod.map (f : S ≃ₜ S) id '' shadow L →
        ρ (QuotientGroup.mk f) (OperatorSpace.mk o ∅ A 0 0 L) = OperatorSpace.mk o ∅ A 0 0 L') :
    ρ = so3Rep o r A := by
  funext φ
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
  refine linearEquiv_operatorSpace_ext fun L => ?_
  obtain ⟨L', hL'⟩ := exists_shadow_eq_image f.2 L
  rw [hρ f L L' hL', so3Rep_apply_mk o r A f L L' hL']

/-- **The projective form** `Mod(Σ) → PEnd(V_r(Σ))` of the source.  Let the surface have no
boundary, and let the operator space be identified with the algebra of all endomorphisms of a
complex vector space `V` by a linear bijection `e` that sends the empty link to the identity and
stacks of links to composites, as the operators of the theory do.  Then there is exactly one
homomorphism `ρ` from the mapping class group to the group of linear automorphisms of `V` modulo
scalars such that, for every mapping class `φ` and every lift `T` of `ρ φ`, the image of `φ` in
the operator space is the conjugation `x ↦ T x T⁻¹`. -/
theorem existsUnique_projective_so3Rep [T2Space S] [IsEmpty (I.boundary S)] {V : Type*}
    [AddCommGroup V]
    [Module ℂ V] (e : OperatorSpace o ∅ A 0 0 ≃ₗ[ℂ] Module.End ℂ V)
    (h1 : e (OperatorSpace.mk o ∅ A 0 0 ∅) = 1)
    (hmul : ∀ L₁ L₂ : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured (∅ : Set S) × ℝ),
      e (OperatorSpace.mk o ∅ A 0 0 (L₁.stack L₂)) =
        e (OperatorSpace.mk o ∅ A 0 0 L₁) * e (OperatorSpace.mk o ∅ A 0 0 L₂)) :
    ∃! ρ : Surface.Mod o (∅ : Set S) →* (V ≃ₗ[ℂ] V) ⧸ Subgroup.center (V ≃ₗ[ℂ] V),
      ∀ (φ : Surface.Mod o (∅ : Set S)) (T : V ≃ₗ[ℂ] V), QuotientGroup.mk T = ρ φ →
        ∀ x, e (so3Rep o r A φ x) = T.toLinearMap ∘ₗ e x ∘ₗ T.symm.toLinearMap := by
  have hspan := span_range_operatorSpace_mk o (∅ : Set S) (A : ℂˣ) 0 0
  -- the representation respects the product carried over from `End(V)`
  have hprod : ∀ (φ : Surface.Mod o (∅ : Set S)) (x y : OperatorSpace o ∅ A 0 0),
      e (so3Rep o r A φ (e.symm (e x * e y))) =
        e (so3Rep o r A φ x) * e (so3Rep o r A φ y) := by
    intro φ
    obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
    set T := so3Rep o r A (QuotientGroup.mk f) with hT
    have hB : ((LinearMap.mul ℂ (Module.End ℂ V)).compl₁₂ e.toLinearMap e.toLinearMap).compr₂
          (e.toLinearMap ∘ₗ T.toLinearMap ∘ₗ e.symm.toLinearMap) =
        (LinearMap.mul ℂ (Module.End ℂ V)).compl₁₂ (e.toLinearMap ∘ₗ T.toLinearMap)
          (e.toLinearMap ∘ₗ T.toLinearMap) := by
      refine LinearMap.ext_on_range hspan fun L₁ => LinearMap.ext_on_range hspan fun L₂ => ?_
      obtain ⟨L₁', hL₁'⟩ := exists_shadow_eq_image f.2 L₁
      obtain ⟨L₂', hL₂'⟩ := exists_shadow_eq_image f.2 L₂
      simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
        LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
      rw [← hmul, LinearEquiv.symm_apply_apply, hT, so3Rep_apply_mk o r A f _ _ hL₁',
        so3Rep_apply_mk o r A f _ _ hL₂', ← hmul]
      exact congrArg e (rep_mk_stack o A 0 0 f hL₁' hL₂')
    intro x y
    exact congrArg (fun B => B x y) hB
  -- the automorphism of the algebra `End(V)` given by a mapping class
  let α : Surface.Mod o (∅ : Set S) →* (Module.End ℂ V ≃ₐ[ℂ] Module.End ℂ V) :=
    MonoidHom.mk'
      (fun φ => AlgEquiv.ofLinearEquiv (e.symm.trans ((so3Rep o r A φ).trans e))
        (by
          change e (so3Rep o r A φ (e.symm 1)) = 1
          rw [← h1, LinearEquiv.symm_apply_apply, so3Rep_apply_mk_empty])
        (fun x y => by
          change e (so3Rep o r A φ (e.symm (x * y))) =
            e (so3Rep o r A φ (e.symm x)) * e (so3Rep o r A φ (e.symm y))
          rw [← hprod, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]))
      (fun φ ψ => AlgEquiv.ext fun x => by
        change e (so3Rep o r A (φ * ψ) (e.symm x)) =
          e (so3Rep o r A φ (e.symm (e (so3Rep o r A ψ (e.symm x)))))
        rw [map_mul, LinearEquiv.symm_apply_apply]
        rfl)
  have hα : ∀ φ x, α φ (e x) = e (so3Rep o r A φ x) := fun φ x =>
    congrArg (fun y => e (so3Rep o r A φ y)) (e.symm_apply_apply x)
  refine ⟨(LinearEquiv.quotientCenterEquivAlgAut ℂ V).symm.toMonoidHom.comp α, ?_, ?_⟩
  · intro φ T hT x
    have h2 : LinearEquiv.conjAlgAut ℂ V T = α φ := by
      rw [← LinearEquiv.quotientCenterEquivAlgAut_mk, hT]
      exact (LinearEquiv.quotientCenterEquivAlgAut ℂ V).apply_symm_apply (α φ)
    rw [← hα, ← h2, LinearEquiv.conjAlgAut_apply]
  · intro ρ hρ
    refine MonoidHom.ext fun φ => ?_
    obtain ⟨T, hT⟩ := QuotientGroup.mk_surjective (ρ φ)
    have h2 : LinearEquiv.conjAlgAut ℂ V T = α φ := AlgEquiv.ext fun y => by
      rw [LinearEquiv.conjAlgAut_apply, ← e.apply_symm_apply y, ← hρ φ T hT, hα]
    change ρ φ = (LinearEquiv.quotientCenterEquivAlgAut ℂ V).symm (α φ)
    rw [← h2, ← LinearEquiv.quotientCenterEquivAlgAut_mk, MulEquiv.symm_apply_apply, hT]

/-- **A projective representation.**  The image of a conjugate `ψ φ ψ⁻¹` is the conjugate of
the image of `φ` by the image of `ψ`; so conjugate mapping classes go to the identity
together. -/
theorem so3Rep_conj [T2Space S] (φ ψ : Surface.Mod o (∅ : Set S)) :
    so3Rep o r A (ψ * φ * ψ⁻¹) = so3Rep o r A ψ * so3Rep o r A φ * (so3Rep o r A ψ)⁻¹ := by
  rw [map_mul, map_mul, map_inv]

end General

section TorusProjective

/-- **A projective representation on the torus, with its value.**  At `r = 6` the operator space
of the torus is the algebra of all endomorphisms of `ℂ²`, the vector space with one basis vector
for each of the colours `0` and `1`: some linear bijection `e` sends the empty link to the
identity and stacks of links to composites.  For it there is exactly one homomorphism from the
mapping class group to `PGL(2, ℂ)` that implements the representation, and the Dehn twist
`(z, w) ↦ (z * w, w)` is the conjugation by the diagonal matrix of the twist coefficients `1`
and `-A³`. -/
theorem existsUnique_projective_so3Rep_torus_of_six (A : {A : ℂˣ // IsPrimitiveRoot A (2 * 6)})
    (f : Surface.diffeoGroup Surface.torusOrientation (∅ : Set (Circle × Circle)))
    (hf : ∀ x : Circle × Circle, (f : Circle × Circle ≃ₜ Circle × Circle) x = (x.1 * x.2, x.2)) :
    ∃ e : OperatorSpace Surface.torusOrientation (∅ : Set (Circle × Circle)) (A : ℂˣ) 0 0 ≃ₗ[ℂ]
        Module.End ℂ (Fin 2 → ℂ),
      e (OperatorSpace.mk Surface.torusOrientation ∅ A 0 0 ∅) = 1 ∧
      (∀ L₁ L₂ : Skein.FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
          (punctured (∅ : Set (Circle × Circle)) × ℝ),
        e (OperatorSpace.mk Surface.torusOrientation ∅ A 0 0 (L₁.stack L₂)) =
          e (OperatorSpace.mk Surface.torusOrientation ∅ A 0 0 L₁) *
            e (OperatorSpace.mk Surface.torusOrientation ∅ A 0 0 L₂)) ∧
      (∀ x, e (so3Rep Surface.torusOrientation 6 A (QuotientGroup.mk f) x) =
        Matrix.toLinAlgEquiv' !![1, 0; 0, -((A : ℂˣ) : ℂ) ^ 3] * e x *
          Matrix.toLinAlgEquiv' !![1, 0; 0, -((A : ℂˣ) : ℂ) ^ 3]⁻¹) ∧
      ∃! ρ : Surface.Mod Surface.torusOrientation (∅ : Set (Circle × Circle)) →*
          ((Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)) ⧸ Subgroup.center ((Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)),
        ∀ φ (T : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)), QuotientGroup.mk T = ρ φ →
          ∀ x, e (so3Rep Surface.torusOrientation 6 A φ x) =
            T.toLinearMap ∘ₗ e x ∘ₗ T.symm.toLinearMap := by
  have hA := (isPrimitiveRoot_twelve_iff_sq_add_sq (A : ℂˣ)).1 A.2
  obtain ⟨Θ, h1, hmul, -, -, hT, -⟩ :=
    OperatorSpace.exists_linearEquiv_matrix_torus (A : ℂˣ) hA 0 0
  have hf' : f = Torus.slDiffeo Surface.torusOrientation Torus.twistMatrix :=
    Subtype.ext (Homeomorph.ext fun x => (hf x).trans
      (Torus.slDiffeo_twistMatrix_apply Surface.torusOrientation x).symm)
  have h1' : (Θ.trans Matrix.toLinAlgEquiv'.toLinearEquiv)
      (OperatorSpace.mk Surface.torusOrientation ∅ A 0 0 ∅) = 1 := by
    simp [h1]
  have hmul' := fun L₁ L₂ =>
    (congrArg Matrix.toLinAlgEquiv' (hmul L₁ L₂)).trans (map_mul Matrix.toLinAlgEquiv' _ _)
  refine ⟨_, h1', hmul', fun x => ?_,
    existsUnique_projective_so3Rep Surface.torusOrientation 6 A _ h1' hmul'⟩
  subst hf'
  exact (congrArg Matrix.toLinAlgEquiv' (hT x)).trans (by rw [map_mul, map_mul]; rfl)

end TorusProjective

section Level

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- **The default for even `r`, at `r = 4`.**  The parameter is then a primitive eighth root of
unity, `A⁴ = -1`: the vector spaces of the theory are lines and every mapping class goes to the
identity. -/
theorem so3Rep_eq_one_of_four [T2Space S] (o : Manifold.Orientation I S)
    (A : {A : ℂˣ // IsPrimitiveRoot A (2 * 4)}) (φ : Surface.Mod o (∅ : Set S)) :
    so3Rep o 4 A φ = 1 := by
  have hA : ((A : ℂˣ) : ℂ) ^ 4 = -1 := by
    have h8 : IsPrimitiveRoot ((A : ℂˣ) : ℂ) 8 := IsPrimitiveRoot.coe_units_iff.2 A.2
    have h1 : ((A : ℂˣ) : ℂ) ^ 4 * ((A : ℂˣ) : ℂ) ^ 4 = 1 := by
      rw [← pow_add]
      exact h8.pow_eq_one
    have h2 : ((A : ℂˣ) : ℂ) ^ 4 ≠ 1 := h8.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
    rcases mul_self_eq_one_iff.1 h1 with h | h
    · exact absurd h h2
    · exact h
  exact LinearEquiv.toLinearMap_injective
    (OperatorSpace.eq_id_of_apply_mk_empty_of_pow_four o ∅ 0 0 hA _
      (so3Rep_apply_mk_empty o 4 A φ))

end Level

section Infinite

/-- **The image is infinite** (Funar, Masbaum).  On a closed oriented surface of genus at least
two, at every odd level `r ≥ 5` and every primitive `2 r`-th root of unity, the image of the
quantum representation of the mapping class group is infinite, although the vector space
`V_r(S)` has finite dimension. -/
theorem infinite_range_so3Rep {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [T2Space S] [IsManifold (𝓡 2) ∞ S] {g : ℕ}
    (Sg : Surface.ClosedOriented S g) (hg : 2 ≤ g) {r : ℕ} (hr : 5 ≤ r) (hodd : Odd r)
    (A : {A : ℂˣ // IsPrimitiveRoot A (2 * r)}) :
    (Set.range (so3Rep Sg.orientation r A)).Infinite := by
  obtain ⟨e, he⟩ := Surface.exists_diffeomorph_standard_of_isOfType Sg.isOfType Sg.orientation
  have hA' : IsPrimitiveRoot ((A : ℂˣ) : ℂ) (2 * r) := IsPrimitiveRoot.coe_units_iff.2 A.2
  have h2 : IsPrimitiveRoot (((A : ℂˣ) : ℂ) ^ 2) r := hA'.pow (by omega) rfl
  have h4 := h2.pow_of_coprime 2 (Nat.coprime_two_left.2 hodd)
  rw [← pow_mul] at h4
  have hr6 : r ≠ 6 := by
    rintro rfl
    exact absurd hodd (by decide)
  obtain ⟨f, hf⟩ := exists_actsWithInfiniteOrder_of_diffeomorph e he
    (exists_actsWithInfiniteOrder_standard hg hr hr6 h4)
  exact infinite_range_rep_of_actsWithInfiniteOrder hf

/-- The image is infinite on the standard surface of genus `g ≥ 2`, at every odd level
`r ≥ 5`. -/
theorem infinite_range_so3Rep_standard {g : ℕ} (hg : 2 ≤ g) {r : ℕ} (hr : 5 ≤ r) (hodd : Odd r)
    (A : {A : ℂˣ // IsPrimitiveRoot A (2 * r)}) :
    (Set.range (so3Rep (Surface.standardOrientation g) r A)).Infinite :=
  infinite_range_so3Rep (Surface.Hyperelliptic.standardClosedOriented g) hg hr hodd A

/-- **A mapping class that does not act by a scalar.**  At the level `5` there is a primitive
tenth root of unity, and for each one some mapping class of the standard surface of genus two
does not go to the identity. -/
theorem exists_so3Rep_standard_ne_one :
    Nonempty {A : ℂˣ // IsPrimitiveRoot A (2 * 5)} ∧
      ∀ A : {A : ℂˣ // IsPrimitiveRoot A (2 * 5)},
        ∃ φ : Surface.Mod (Surface.standardOrientation 2) (∅ : Set (Surface.standard 2)),
          so3Rep (Surface.standardOrientation 2) 5 A φ ≠ 1 := by
  refine ⟨?_, fun A => ?_⟩
  · have h := Complex.isPrimitiveRoot_exp 10 (by norm_num)
    exact ⟨⟨h.isUnit (by norm_num) |>.unit, IsPrimitiveRoot.coe_units_iff.1 (by simpa using h)⟩⟩
  · by_contra hcon
    push Not at hcon
    have hsub : Set.range (so3Rep (Surface.standardOrientation 2) 5 A) ⊆ {1} := by
      rintro _ ⟨φ, rfl⟩
      exact hcon φ
    exact infinite_range_so3Rep_standard (le_refl 2) (le_refl 5) (by decide) A
      ((Set.finite_singleton _).subset hsub)

end Infinite

section Boundary

/-- With the colour `1` on its boundary circle and no marked point, the closed unit disc has
the zero space at a primitive twelfth root of unity, whatever its orientation
(`OperatorSpace.subsingleton_disc_of_colour_one`): an automorphism of that space has no value
other than zero. -/
@[simp]
theorem apply_eq_zero_of_disc_colour_one
    (o : Manifold.Orientation (𝓡∂ 2) (Manifold.ClosedBall 2))
    (A : {A : ℂˣ // IsPrimitiveRoot A (2 * 6)})
    (T : OperatorSpace o (∅ : Set (Manifold.ClosedBall 2)) (A : ℂˣ) 1 0 ≃ₗ[ℂ]
      OperatorSpace o (∅ : Set (Manifold.ClosedBall 2)) (A : ℂˣ) 1 0)
    (x : OperatorSpace o (∅ : Set (Manifold.ClosedBall 2)) (A : ℂˣ) 1 0) : T x = 0 := by
  obtain ⟨b⟩ : Nonempty (ConnectedComponents ((𝓡∂ 2).boundary (Manifold.ClosedBall 2))) :=
    ⟨ConnectedComponents.mk ⟨discCollar (1, 0), by
      rw [← image_discCollar_zero]
      exact ⟨(1, 0), by simp, rfl⟩⟩⟩
  have := OperatorSpace.subsingleton_disc_of_colour_one o A 1 0 A.2 b rfl
  exact Subsingleton.elim _ _

/-- **The stated default on the closed disc at `r = 6`.**  There is a primitive twelfth root of
unity, and for each one and each mapping class of the closed unit disc with its standard
orientation, the image of the mapping class has a value that is not zero.  The boundary circle
carries the colour `0`, for which the space of the theory is a line, with the operator of the
empty link for its identity; with the colour `1` on the boundary circle the space of the disc
is zero and there is no such value. -/
theorem exists_so3Rep_disc_apply_ne_zero :
    Nonempty {A : ℂˣ // IsPrimitiveRoot A (2 * 6)} ∧
      ∀ (A : {A : ℂˣ // IsPrimitiveRoot A (2 * 6)})
        (φ : Surface.Mod (Manifold.ClosedBall.orientation 2) (∅ : Set (Manifold.ClosedBall 2))),
        ∃ x, so3Rep (Manifold.ClosedBall.orientation 2) 6 A φ x ≠ 0 := by
  refine ⟨?_, fun A φ => ⟨OperatorSpace.mk _ ∅ A 0 0 ∅, ?_⟩⟩
  · have h := Complex.isPrimitiveRoot_exp 12 (by norm_num)
    exact ⟨⟨h.isUnit (by norm_num) |>.unit, IsPrimitiveRoot.coe_units_iff.1 (by simpa using h)⟩⟩
  · rw [so3Rep_apply_mk_empty]
    exact OperatorSpace.mk_empty_disc_ne_zero_of_pow_twelve _ A 0 0 A.2.pow_eq_one fun _ => rfl

end Boundary

end QuantumRep.SO3RepSanity
