/-
Tests for the action of mapping classes by their mapping cylinders.
-/
import Canon.WRT.QuantumRepresentation.MappingCylinder
import Canon.Lemmas.Bordism.CircleChart
import Canon.Lemmas.Checks.BordismB.SeamFunction
import Canon.Lemmas.Checks.WRT.TorusSpace
import Canon.Lemmas.LinearAlgebra.SkolemNoether
import Canon.Lemmas.FurtherNotions.MappingCylinder.FlatTorus
import Canon.Lemmas.FurtherNotions.MappingCylinder.IndexThree
import Canon.Lemmas.FurtherNotions.MappingCylinder.TorusInversion
import Canon.Lemmas.Surface.TorusMappingClass
import Canon.Lemmas.WRT.CliffordVectors
import Canon.WRT.QuantumRepresentation.Sanity
import Canon.WRT.TQFT.Sanity

/-!
# Tests for `FurtherNotions.IsBHMVRepresentation`

The closed first handlebody exists and is unique, and at most one homomorphism is the quantum
representation.  Its lifts carry links to their images: as operators of links of `F × ℝ` and, if the
mapping class extends over the first handlebody, as vectors.  The space of the Clifford torus has
the dimension `(r - 1) / 2`, its Dehn twist has the eigenvalues `1` and `-A⁻³` of the theory, and
its elliptic involution acts trivially.  The operator of a mapping cylinder is that of
`WRT.PointStateSpace.IsMappingClassOperator`.

At the index three the trivial homomorphism is the representation, given the surgery presentations
of closed 3-manifolds; on the torus it is none from the index five on.  The existence of the
representation, for every splitting and every odd `r ≥ 3`, is
`FurtherNotions.QuantumAction.existsUnique_isBHMVRepresentation`.

In the theory of flat connections all operators are known.  There the action on connections is the
action by mapping cylinders, the trivial action is not, and the vectors of links matter.
-/

namespace FurtherNotions.MappingCylinderSanity

open scoped Manifold ContDiff
open AlgebraicTopology BordismB WRT Skein Set FurtherNotions.QuantumAction IsBHMVRepresentation

noncomputable section

section General

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ} {s : HeegaardSplitting oF g} {p : ℕ} {A : ℂˣ}
  {ρ ρ' : Surface.Mod oF (∅ : Set F) →* (BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A) ⧸
    Subgroup.center (BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A)}

/-- Every framed link of the first handlebody is one of the closed handlebody. -/
theorem exists_framedLink {S : ExtendedSurface} {e : F ≃ₘ^∞⟮J, 𝓡 2⟯ S.surface.carrier}
    {H : ExtendedBordismB ExtendedSurface.empty S}
    {j : H.toBordismB.carrier → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hj : IsFirstHandlebody s e H.toBordismB j) (L : FramedLink (𝓡 3) s.lower) :
    ∃ K : FramedLink (𝓡∂ (2 + 1)) H.toBordismB.carrier,
      j '' (K : Set H.toBordismB.carrier) = Subtype.val '' (L : Set s.lower) := by
  obtain ⟨-, hjs, hji, hjo, hjr, hjb⟩ := hj
  obtain ⟨ι, hjι, hι⟩ := exists_isInside s hjs hji hjo hjr hjb
  refine ⟨L.map ι, ?_⟩
  rw [FramedLink.coe_map hι.isLocalDiffeomorph.contMDiff hι.injective hι.preserves, image_image]
  exact image_congr fun y _ => hjι y

/-- **The closed first handlebody is unique**, with its orientation: between any two of them for the
same splitting, whatever surfaces are their boundaries, the embeddings in the sphere give an
orientation-preserving diffeomorphism. -/
theorem exists_diffeomorph_of_isFirstHandlebody {S S' : BordismB.ClosedOrientedManifold 2}
    {e : F ≃ₘ^∞⟮J, 𝓡 2⟯ S.carrier} {e' : F ≃ₘ^∞⟮J, 𝓡 2⟯ S'.carrier}
    {H : BordismB (.empty 2) S} {H' : BordismB (.empty 2) S'}
    {j : H.carrier → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {j' : H'.carrier → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h : IsFirstHandlebody s e H j) (h' : IsFirstHandlebody s e' H' j') :
    ∃ θ : H.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ H'.carrier,
      H.orientation.Preserves H'.orientation θ ∧ (∀ w, j' (θ w) = j w) ∧
        ∀ x, θ (H.outEnd (e x)) = H'.outEnd (e' x) := by
  obtain ⟨-, hj, hji, hjo, hjr, hjb⟩ := h
  obtain ⟨-, hj', hji', hjo', hjr', hjb'⟩ := h'
  obtain ⟨θ, hθ⟩ := Checks.EmbeddedPiece.exists_diffeomorph_of_range_eq hj hji
    (fun w => (hjo w).bijective_mfderiv) hj' hji' (fun w => (hjo' w).bijective_mfderiv)
    (hjr.trans hjr'.symm)
  refine ⟨θ, fun w => ?_, hθ, fun x => hji' ((hθ _).trans ((hjb x).trans (hjb' x).symm))⟩
  exact Manifold.Orientation.PreservesAt.of_comp_left (g := j') (hjo' _)
    ((funext hθ : j' ∘ θ = j) ▸ hjo w) (hj'.mdifferentiable (by simp) _)
    (θ.mdifferentiable (by simp) _)

/-- **The space of the splitting is that of its surface**: every surface `S` diffeomorphic to the
splitting surface bounds the first handlebody, and links stand for its vectors. -/
theorem exists_linearEquiv_stateSpace (h : IsBHMVRepresentation s p A ρ) {S : ExtendedSurface}
    {e : F ≃ₘ^∞⟮J, 𝓡 2⟯ S.surface.carrier} (he : oF.Preserves S.surface.orientation e) :
    ∃ (H : ExtendedBordismB ExtendedSurface.empty S) (j : H.toBordismB.carrier → _)
      (Θ : BHMVSpace s ℂ A ≃ₗ[ℂ] StateSpace p A S), IsFirstHandlebody s e H.toBordismB j ∧
      ∀ (L : FramedLink (𝓡 3) s.lower) (K : FramedLink (𝓡∂ (2 + 1)) H.toBordismB.carrier),
        j '' (K : Set H.toBordismB.carrier) = Subtype.val '' (L : Set s.lower) →
          Θ (BHMVSpace.ofLink s ℂ A L) = StateSpace.mk p A H K := by
  obtain ⟨H, j, hj, hji, hjo, hjr, hjb, -⟩ := exists_handlebody s S.surface he
  obtain ⟨Θ, hΘ, -⟩ := h.2.2 S e ⟨H, 0⟩ j ⟨he, hj, hji, hjo, hjr, hjb⟩
  exact ⟨⟨H, 0⟩, j, Θ, ⟨he, hj, hji, hjo, hjr, hjb⟩, hΘ⟩

/-- **At most one representation**, for every splitting and every index. -/
theorem eq_of_isBHMVRepresentation (h : IsBHMVRepresentation s p A ρ)
    (h' : IsBHMVRepresentation s p A ρ') : ρ = ρ' := by
  obtain ⟨S, e, H, j, hj, -⟩ := MappingCylinder.exists_isFirstHandlebody s
  obtain ⟨Θ, hΘ, h⟩ := h.2.2 S e ⟨H, 0⟩ j hj
  obtain ⟨Θ', hΘ', h'⟩ := h'.2.2 S e ⟨H, 0⟩ j hj
  have hΘΘ' : Θ = Θ' := by
    refine LinearEquiv.toLinearMap_injective (Submodule.linearMap_qext _
      (SkeinModule.hom_ext _ ℂ A fun L => ?_))
    obtain ⟨K, hjK⟩ := exists_framedLink (H := ⟨H, 0⟩) hj L
    exact (hΘ L K hjK).trans (hΘ' L K hjK).symm
  refine MonoidHom.ext fun φ => ?_
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
  obtain ⟨f', hf', hff'⟩ := exists_diffeomorph_apply_eq hj.1 f
  obtain ⟨T, hT, hop⟩ := h f f' hf' hff'
  obtain ⟨T', hT', hop'⟩ := h' f f' hf' hff'
  have hTT' := Θ.conj.injective (MappingCylinder.operator_unique hop (hΘΘ' ▸ hop'))
  rw [hT, hT', LinearEquiv.toLinearMap_injective hTT']

/-- The index `r` is at least three, and `A` and `-A` have the orders `2r` and `r`. -/
theorem three_le_and_orderOf (h : IsBHMVRepresentation s p A ρ) :
    3 ≤ p ∧ orderOf A = 2 * p ∧ orderOf (-A) = p := by
  have h1 : ((A ^ p : ℂˣ) : ℂ) = -1 := (IsPrimitiveRoot.coe_units_iff.2
    (h.2.1.pow (mul_pos two_pos h.1.pos) (mul_comm 2 p))).eq_neg_one_of_two_right
  refine ⟨MappingCylinder.three_le h, h.2.1.eq_orderOf.symm,
    (IsPrimitiveRoot.eq_orderOf ⟨Units.ext ?_, fun l hl => ?_⟩).symm⟩
  · rw [h.1.neg_pow, Units.val_neg, h1, neg_neg, Units.val_one]
  · refine Nat.dvd_of_mul_dvd_mul_left two_pos (h.2.1.dvd_of_pow_eq_one _ ?_)
    rw [pow_mul, ← neg_sq, ← pow_mul, mul_comm, pow_mul, hl, one_pow]

/-- **Mapping cylinders move links**: the lifts carry the operator of a framed link of `F × ℝ` to
the operator of its image. -/
theorem comp_skeinOperator (h : IsBHMVRepresentation s p A ρ)
    {f : Surface.diffeoGroup oF (∅ : Set F)} {T : BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A}
    (hT : QuotientGroup.mk T = ρ (QuotientGroup.mk f))
    {L L' : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hL : (L' : Set (F × ℝ)) = Prod.map (f : F ≃ₜ F) id '' (L : Set (F × ℝ))) :
    T.toLinearMap ∘ₗ skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation oF) ℂ A L) =
      skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation oF) ℂ A L') ∘ₗ T.toLinearMap :=
  IsBHMVRepresentation.comp_skeinOperator h hT hL

/-- **The description by operators of links**: where these span all endomorphisms, the
representation is the only homomorphism which carries them to each other. -/
theorem isQuantumRepresentation [T2Space F]
    (hspan : Submodule.span ℂ (range fun L : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ) =>
      skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation oF) ℂ A L)) = ⊤)
    (h : IsBHMVRepresentation s p A ρ) : IsQuantumRepresentation s p A ρ :=
  (QuantumRepresentationSanity.iff_of_span s hspan (MappingCylinder.three_le h) h.2.1).2
    fun _ _ hT _ _ => IsBHMVRepresentation.comp_skeinOperator h hT

/-- **Mapping classes which extend over the first handlebody** move the vectors of links as the
extension moves the links. -/
theorem exists_forall_apply_eq (h : IsBHMVRepresentation s p A ρ)
    {f : Surface.diffeoGroup oF (∅ : Set F)}
    {Φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hΦ : ∀ x ∉ s.upper, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ Φ x ∧
      s.orientation.PreservesAt s.orientation Φ x)
    (hb : BijOn Φ (s.upper : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ (s.upper)ᶜ)
    (hf : ∃ ε : ℝ, 0 < ε ∧ ∀ x t, -ε < t → t ≤ 0 →
      Φ (s.bicollar (x, t)) = s.bicollar ((f : F ≃ₜ F) x, t)) :
    ∃ T : BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A, ρ (QuotientGroup.mk f) = QuotientGroup.mk T ∧
      ∀ L L' : FramedLink (𝓡 3) s.lower,
        Subtype.val '' (L' : Set s.lower) = Φ '' (Subtype.val '' (L : Set s.lower)) →
          T (BHMVSpace.ofLink s ℂ A L) = BHMVSpace.ofLink s ℂ A L' :=
  MappingCylinder.exists_forall_apply_eq h.2.2 hΦ hb hf

/-- **The operator of a mapping cylinder** is that of the mapping class on the space of the surface
without banded points. -/
theorem exists_forall_isBordismOperator_iff (p : ℕ) (A : ℂˣ) (S : ExtendedSurface) :
    ∃ Ψ : StateSpace p A S ≃ₗ[ℂ] PointStateSpace p A (BandedPoints.empty S),
      ∀ (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
        (hf : S.surface.orientation.Preserves S.surface.orientation f)
        (U : StateSpace p A S →ₗ[ℂ] StateSpace p A S),
        IsBordismOperator (StateSpace.mk p A) (ExtendedBordismB.mappingCylinder f hf) U ↔
          PointStateSpace.IsMappingClassOperator p A (BandedPoints.empty S) f hf 0 (Ψ.conj U) := by
  obtain ⟨Ψ, hΨ⟩ := PointStateSpace.exists_linearEquiv_stateSpace S p A
  refine ⟨Ψ, fun f hf U => ⟨isMappingClassOperator_conj hΨ, fun h => ?_⟩⟩
  intro E hE M X L K j₁ (j₂ : (BordismB.cylinder S.surface).carrier → _) hg hK
  have hs : (K : Set X.toBordismB.carrier) =
      j₁ '' L ∪ j₂ '' (BandedPoints.empty S).slidStrands f := by
    rw [BandedPoints.slidStrands_empty, image_empty, union_empty, hK]
  have h1 := h.2 ⟨⟨E, hE⟩, M, L, (PointStateSpace.isTangle_empty_outCollar_iff M L).2 ⟨L, rfl⟩⟩ X K
    ((PointStateSpace.isTangle_empty_outCollar_iff X K).2 ⟨K, rfl⟩) j₁ j₂ hg hs
  rw [← hΨ, ← hΨ, LinearEquiv.conj_apply_apply, Ψ.symm_apply_apply] at h1
  exact Ψ.injective h1

/-- **The representation by operators of mapping classes** on the space of a surface without banded
points. -/
theorem exists_isMappingClassOperator (h : IsBHMVRepresentation s p A ρ) {S : ExtendedSurface}
    {e : F ≃ₘ^∞⟮J, 𝓡 2⟯ S.surface.carrier} (he : oF.Preserves S.surface.orientation e) :
    ∃ Ψ : BHMVSpace s ℂ A ≃ₗ[ℂ] PointStateSpace p A (BandedPoints.empty S),
      ∀ (f : Surface.diffeoGroup oF (∅ : Set F))
        (f' : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
        (hf' : S.surface.orientation.Preserves S.surface.orientation f'),
        (∀ x, f' (e x) = e ((f : F ≃ₜ F) x)) →
          ∃ T : BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A,
            ρ (QuotientGroup.mk f) = QuotientGroup.mk T ∧
              PointStateSpace.IsMappingClassOperator p A (BandedPoints.empty S) f' hf' 0
                (Ψ.conj T.toLinearMap) := by
  obtain ⟨H, j, hj, hji, hjo, hjr, hjb, -⟩ := exists_handlebody s S.surface he
  obtain ⟨Θ, -, hop⟩ := h.2.2 S e ⟨H, 0⟩ j ⟨he, hj, hji, hjo, hjr, hjb⟩
  obtain ⟨Ψ, hΨ⟩ := exists_forall_isBordismOperator_iff p A S
  refine ⟨Θ.trans Ψ, fun f f' hf' hff' => ?_⟩
  obtain ⟨T, hT, hU⟩ := hop f f' hf' hff'
  exact ⟨T, hT, (hΨ f' hf' _).1 hU⟩

/-- **The index three.**  If every closed 3-manifold with a framed link has a value, as it has by
surgery, then the trivial homomorphism is the representation at `A = exp (π i / 3)`. -/
theorem isBHMVRepresentation_three_one (s : HeegaardSplitting oF g)
    (hA : (A : ℂ) = Complex.exp (Real.pi * Complex.I / 3))
    (hval : ∀ {E E' : ExtendedSurface} [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier]
      (X : ExtendedBordismB E E') (L : FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier),
      ∃ z, IsExtendedValue 3 A X L z) : IsBHMVRepresentation s 3 A 1 := by
  have hone : ∀ {E E' : ExtendedSurface} {X : ExtendedBordismB E E'}
      {L : FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier} {z : ℂ}, IsExtendedValue 3 A X L z →
        z = 1 := TQFTSanity.eq_one_of_isExtendedValue_three_link A hA
  refine ⟨by decide, IsPrimitiveRoot.coe_units_iff.1 ?_,
    MappingCylinder.isSplittingRepresentation_one s (fun X L z => ⟨hone, ?_⟩)
      (TQFTSanity.constants_three A hA).2.2.2.2⟩
  · rw [hA, show (Real.pi : ℂ) * Complex.I / 3 = 2 * Real.pi * Complex.I / (2 * 3 : ℕ) by
      push_cast; ring]
    exact Complex.isPrimitiveRoot_exp _ (by norm_num)
  · rintro rfl
    obtain ⟨z, hz⟩ := hval X L
    exact hone hz ▸ hz

end General

section Torus

variable {s : HeegaardSplitting Surface.torusOrientation 1} {p : ℕ} {A : ℂˣ}
  {ρ : Surface.Mod Surface.torusOrientation (∅ : Set (Circle × Circle)) →*
    (BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A) ⧸
      Subgroup.center (BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A)}

/-- **The dimension on the torus**: the space has the dimension `(r - 1) / 2` of the theory. -/
theorem finrank_eq (hl : s.lower = Clifford.lower) (hb : s.bicollar = Clifford.bicollar)
    (h : IsBHMVRepresentation s p A ρ) :
    Module.finrank ℂ (BHMVSpace s ℂ A) = (p - 1) / 2 :=
  Checks.TorusSpace.finrank_eq s h.1 (three_le_and_orderOf h).1
    ((IsPrimitiveRoot.coe_units_iff.2 h.2.1).pow (mul_pos two_pos h.1.pos) rfl) hl hb

/-- **The Dehn twist of the Clifford torus** along the meridian of the first solid torus fixes the
vector of the empty link and multiplies that of the core by `-A⁻³`. -/
theorem exists_twist_eigenvalue (hl : s.lower = Clifford.lower)
    (hb : s.bicollar = Clifford.bicollar) (h : IsBHMVRepresentation s p A ρ)
    {f : Surface.diffeoGroup Surface.torusOrientation (∅ : Set (Circle × Circle))}
    (hf : ∀ a b, (f : Circle × Circle ≃ₜ Circle × Circle) (a, b) = (a, b * a)) :
    ∃ T : BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A, ρ (QuotientGroup.mk f) = QuotientGroup.mk T ∧
      T (BHMVSpace.ofLink s ℂ A ∅) = BHMVSpace.ofLink s ℂ A ∅ ∧
      T (skeinOperator s ℂ A (curveClass Surface.torusOrientation ℂ A (torusCurve 1 0))
          (BHMVSpace.ofLink s ℂ A ∅)) =
        (((-(A ^ 3)) ^ (-1 : ℤ) : ℂˣ) : ℂ) •
          skeinOperator s ℂ A (curveClass Surface.torusOrientation ℂ A (torusCurve 1 0))
            (BHMVSpace.ofLink s ℂ A ∅) :=
  MappingCylinder.exists_twist_eigenvalue hl hb h hf

/-- From the index five on the Dehn twist of the Clifford torus does not act as a scalar. -/
theorem apply_twist_ne_one (hl : s.lower = Clifford.lower) (hb : s.bicollar = Clifford.bicollar)
    (hp : 5 ≤ p) (h : IsBHMVRepresentation s p A ρ)
    {f : Surface.diffeoGroup Surface.torusOrientation (∅ : Set (Circle × Circle))}
    (hf : ∀ a b, (f : Circle × Circle ≃ₜ Circle × Circle) (a, b) = (a, b * a)) :
    ρ (QuotientGroup.mk f) ≠ 1 := by
  intro h1
  obtain ⟨T, hT, h0, hc⟩ := exists_twist_eigenvalue hl hb h hf
  obtain ⟨c, hT⟩ := LinearEquiv.mem_center_iff.1 ((QuotientGroup.eq_one_iff T).1 (hT.symm.trans h1))
  have hne : BHMVSpace.ofLink s ℂ A ∅ ≠ 0 := s.mk_mk_empty_ne_zero ℂ A
  have hc1 : c = 1 := smul_left_injective ℂ hne ((hT _).symm.trans (h0.trans (one_smul ℂ _).symm))
  have hdvd : ∀ n : ℕ, (A : ℂ) ^ n = 1 → 2 * p ∣ n := fun n hn =>
    h.2.1.dvd_of_pow_eq_one n (Units.ext (by simpa using hn))
  have hA0 : (A : ℂ) ≠ 0 := A.ne_zero
  have hcore := Clifford.skeinOperator_longitude_mk_empty_ne_zero s hb A (fun hδ => by
    have h8 : (A : ℂ) ^ 8 = 1 := by
      rw [Units.val_inv_eq_inv_val] at hδ
      field_simp at hδ
      linear_combination ((A : ℂ) ^ 4 - 1) * hδ
    have := Nat.le_of_dvd (by norm_num) (hdvd 8 h8)
    omega)
  have h3 := smul_left_injective ℂ hcore (hc.symm.trans (hT _))
  have h3' : -(A : ℂ) ^ 3 = 1 := by
    have h4 := Units.val_eq_one.1 (h3.trans hc1)
    rw [zpow_neg_one, inv_eq_one] at h4
    simpa using congrArg Units.val h4
  have := Nat.le_of_dvd (by norm_num) (hdvd 6 (by linear_combination (1 - (A : ℂ) ^ 3) * h3'))
  omega

/-- **The elliptic involution of the torus** acts as the identity. -/
theorem apply_inversion_eq_one (hl : s.lower = Clifford.lower) (hb : s.bicollar = Clifford.bicollar)
    (h : IsBHMVRepresentation s p A ρ)
    {f : Surface.diffeoGroup Surface.torusOrientation (∅ : Set (Circle × Circle))}
    (hf : ∀ a b, (f : Circle × Circle ≃ₜ Circle × Circle) (a, b) = (a⁻¹, b⁻¹)) :
    ρ (QuotientGroup.mk f) = 1 :=
  MappingCylinder.apply_inversion_eq_one hl hb h hf

/-- **The trivial homomorphism** is not the quantum representation of the torus from the index five
on. -/
theorem not_isBHMVRepresentation_one (hl : s.lower = Clifford.lower)
    (hb : s.bicollar = Clifford.bicollar) (hp : 5 ≤ p) : ¬ IsBHMVRepresentation s p A 1 := by
  intro h
  let M : (Matrix (Fin 2) (Fin 2) ℤ)ˣ :=
    ⟨!![1, 0; 1, 1], !![1, 0; -1, 1], by decide, by decide⟩
  refine apply_twist_ne_one hl hb hp h (f := ⟨Torus.monomialHomeo M,
    Torus.monomialHomeo_mem_diffeoGroup _ M (by decide)⟩) (fun a b => ?_) rfl
  exact (Torus.monomialMap_apply M.1 (a, b)).trans (by simp [M, mul_comm])

/-- The Clifford torus gives such a splitting. -/
theorem exists_forall_not_isBHMVRepresentation_one :
    ∃ s : HeegaardSplitting Surface.torusOrientation 1,
      s.lower = Clifford.lower ∧ s.bicollar = Clifford.bicollar ∧
        ∀ (p : ℕ) (A : ℂˣ), 5 ≤ p → ¬ IsBHMVRepresentation s p A 1 := by
  obtain ⟨s, hl, hb⟩ := Clifford.exists_splitting
  exact ⟨s, hl, hb, fun _ _ hp => not_isBHMVRepresentation_one hl hb hp⟩

end Torus

section Flat

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ}

/-- **The theory of flat connections**: the vector of a 3-manifold is `1` on the connections of its
boundary which extend and `0` on the others; with a link that is not empty it is zero. -/
theorem filling_eq {E S : ExtendedSurface} (M : ExtendedBordismB E S)
    (L : FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier) :
    FlatTheory.filling M L = indicator {a | (L : Set M.toBordismB.carrier) = ∅ ∧
      a ∈ LinearMap.range (singularCohomologyB.map ℝ ℝ 1 M.toBordismB.outEnd)} 1 := rfl

/-- The vectors of the first handlebody are those of the closed handlebody in this theory. -/
theorem exists_handlebody_eq (s : HeegaardSplitting oF g) :
    ∃ i : C(F, ((s.upper : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ : Set _)),
      (∀ x, (i x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = s.bicollar (x, 0)) ∧
      ∀ L : FramedLink (𝓡 3) s.lower, FlatTheory.handlebody s L =
        indicator {a | (L : Set s.lower) = ∅ ∧
          a ∈ LinearMap.range (singularCohomologyB.map ℝ ℝ 1 i)} 1 :=
  ⟨FlatTheory.side s, fun _ => rfl, fun _ => rfl⟩

/-- **The closed first handlebody exists**: every surface diffeomorphic to the splitting surface
bounds it, and in this theory links stand for its vectors. -/
theorem exists_isFirstHandlebody (s : HeegaardSplitting oF g) {S : ExtendedSurface}
    {e : F ≃ₘ^∞⟮J, 𝓡 2⟯ S.surface.carrier} (he : oF.Preserves S.surface.orientation e) :
    ∃ (H : ExtendedBordismB ExtendedSurface.empty S) (j : H.toBordismB.carrier → _),
      IsFirstHandlebody s e H.toBordismB j ∧
      ∀ (L : FramedLink (𝓡 3) s.lower) (K : FramedLink (𝓡∂ (2 + 1)) H.toBordismB.carrier),
        j '' (K : Set H.toBordismB.carrier) = Subtype.val '' (L : Set s.lower) →
          FlatTheory.transport e.toHomeomorph (FlatTheory.handlebody s L) =
            FlatTheory.filling H K := by
  obtain ⟨H, j, hj, hji, hjo, hjr, hjb, -⟩ := exists_handlebody s S.surface he
  exact ⟨⟨H, 0⟩, j, ⟨he, hj, hji, hjo, hjr, hjb⟩, fun L K hK =>
    FlatTheory.transport_vector_side s hj.continuous hji hjr hjb hK⟩

omit [FiniteDimensional ℝ E₀] in
/-- Mapping classes move connections by pull-back. -/
theorem exists_action_eq (f : Surface.diffeoGroup oF (∅ : Set F)) :
    ∃ T : FlatTheory.Space F ≃ₗ[ℂ] FlatTheory.Space F,
      FlatTheory.action oF (QuotientGroup.mk f) = QuotientGroup.mk T ∧
      ∀ φ a, T φ a = φ (singularCohomologyB.map ℝ ℝ 1 ((f : F ≃ₜ F) : C(F, F)) a) :=
  ⟨FlatTheory.transport (f : F ≃ₜ F), rfl, fun _ _ => rfl⟩

/-- In the theory of flat connections a diffeomorphism acts by moving the connections. -/
theorem isBordismOperator_flat {S : ExtendedSurface}
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
    (hf : S.surface.orientation.Preserves S.surface.orientation f) :
    IsBordismOperator FlatTheory.filling (ExtendedBordismB.mappingCylinder f hf)
      (FlatTheory.transport f.toHomeomorph).toLinearMap :=
  fun _ _ _ _ _ _ hg hK => FlatTheory.transport_vector_of_isGluing (hf := hf) hg.1 hK

/-- In the theory of flat connections the mapping class group acts by moving the connections. -/
theorem isSplittingRepresentation_flat (s : HeegaardSplitting oF g) :
    IsSplittingRepresentation s (FlatTheory.handlebody s) FlatTheory.filling
      (FlatTheory.action oF) :=
  fun S e H j hj => ⟨FlatTheory.transport e.toHomeomorph,
    fun L K hK => FlatTheory.transport_vector_side s hj.2.1.continuous hj.2.2.1 hj.2.2.2.2.1
      hj.2.2.2.2.2 hK,
    fun f f' hf' hff' => ⟨FlatTheory.transport (f : F ≃ₜ F), rfl, by
      rw [FlatTheory.conj_transport (f' := f'.toHomeomorph) (e := e.toHomeomorph) hff']
      exact isBordismOperator_flat hf'⟩⟩

/-- On the torus this action is not trivial. -/
theorem not_isSplittingRepresentation_flat_one
    (s : HeegaardSplitting Surface.flatTorusClosedOriented.orientation 1) :
    ¬ IsSplittingRepresentation s (FlatTheory.handlebody s) FlatTheory.filling 1 := by
  intro h
  obtain ⟨⟨H, n⟩, j, hj, -⟩ := exists_isFirstHandlebody s (S := flatTorusExtended)
    (Manifold.Orientation.preserves_diffeomorph_refl _ : flatTorus.orientation.Preserves
      flatTorus.orientation (Diffeomorph.refl (𝓡 2) (Manifold.FlatTorus 2) ∞))
  obtain ⟨Θ, -, h⟩ := h flatTorusExtended _ ⟨H, n⟩ j hj
  let M := ModularGroup.S * ModularGroup.T
  have hf := Manifold.FlatTorus.preserves_matrixDiffeo M
  obtain ⟨T, hT, hop⟩ := h (Surface.flatSL M) _ hf (FlatTheory.matrixDiffeo_eq_flatSL M)
  obtain ⟨c, hc⟩ := LinearEquiv.mem_center_iff.1 ((QuotientGroup.eq_one_iff T).1 hT.symm)
  obtain ⟨X, K, j₁, j₂, hg, hK⟩ := MappingCylinder.exists_isGluing_mappingCylinder
    (S := flatTorusExtended) (E := ExtendedSurface.empty) ⟨H, 0⟩ ∅ _ hf
  have hc' : ∀ u, Θ.conj T.toLinearMap u = c • u := fun u => by
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.coe_coe, hc, map_smul, Θ.apply_symm_apply]
  have h0 : FlatTheory.transport (Manifold.FlatTorus.matrixDiffeo M).toHomeomorph
      (FlatTheory.vector H.outEnd ((∅ : FramedLink (𝓡∂ (2 + 1)) H.carrier) : Set H.carrier)) =
      c • FlatTheory.vector H.outEnd ((∅ : FramedLink (𝓡∂ (2 + 1)) H.carrier) : Set H.carrier) :=
    (isBordismOperator_flat hf ⟨H, 0⟩ X ∅ K j₁ j₂ hg hK).trans
      ((hop ⟨H, 0⟩ X ∅ K j₁ j₂ hg hK).symm.trans (hc' _))
  rw [FramedLink.coe_empty] at h0
  exact FlatTheory.transport_ne_smul (M := M) (by decide) H c h0

/-- The vectors of links matter: the same action with all vectors zero is none of this theory. -/
theorem not_isSplittingRepresentation_flat_zero (s : HeegaardSplitting oF g) :
    ¬ IsSplittingRepresentation s (fun _ => (0 : FlatTheory.Space F)) FlatTheory.filling
      (FlatTheory.action oF) := by
  intro h
  obtain ⟨S, e, H, j, hj, -⟩ := MappingCylinder.exists_isFirstHandlebody s
  obtain ⟨Θ, hΘ, -⟩ := h S e ⟨H, 0⟩ j hj
  have h0 := congrFun ((hΘ ∅ ∅ (by simp)).symm.trans (map_zero Θ)) 0
  exact one_ne_zero ((FlatTheory.vector_empty_zero H.outEnd (M := H.carrier)).symm.trans
    (by simpa [FlatTheory.filling] using h0))

end Flat

end

end FurtherNotions.MappingCylinderSanity
