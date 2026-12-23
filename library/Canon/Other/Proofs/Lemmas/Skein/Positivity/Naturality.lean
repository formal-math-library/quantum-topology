import Canon.Other.Proofs.Lemmas.Skein.Positivity.Pushforward
import Canon.Other.Proofs.Manifold.Surface.MappingClassGroup
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Naturality of the classical skein algebra and of its bracelets

An isomorphism of marked surfaces induces an isomorphism of classical skein algebras which sends
a diagram to its image, and bracelets to bracelets. A diffeomorphism isotopic to the identity
relative to the marked points induces the identity, so the mapping class group acts.
-/

noncomputable section

open Set Polynomial
open scoped Manifold ContDiff

namespace Canon.MarkedSurface

variable {S T U : MarkedSurface}

namespace ClassicalSkeinAlgebra

/-- Diagrams with the same points have the same class. -/
lemma mk_eq_of_image_eq {D D' : CurveDiagram S} (h : D.image = D'.image) : mk D = mk D' :=
  (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).2
    (Ideal.subset_span (.inl ⟨D, D', CurveDiagram.IsIsotopic.of_image_eq h, rfl⟩))

/-- The homomorphism of polynomials in diagrams induced by an isomorphism of marked surfaces. -/
def mapPoly (e : S.Iso T) : MvPolynomial (CurveDiagram S) ℤ →ₐ[ℤ] ClassicalSkeinAlgebra T :=
  (Ideal.Quotient.mkₐ ℤ (Ideal.span (classicalSkeinRelations T))).comp
    (MvPolynomial.rename fun D => CurveDiagram.map e D)

/-- The induced homomorphism on a single diagram. -/
lemma mapPoly_X (e : S.Iso T) (D : CurveDiagram S) :
    mapPoly e (MvPolynomial.X D) = mk (CurveDiagram.map e D) := by
  simp [mapPoly, mk]

/-- An isomorphism carries the relations to relations. -/
lemma mapPoly_eq_zero (e : S.Iso T) (x : MvPolynomial (CurveDiagram S) ℤ)
    (hx : x ∈ Ideal.span (classicalSkeinRelations S)) : mapPoly e x = 0 := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
  | smul c a _ ha => rw [smul_eq_mul, map_mul, ha, mul_zero]
  | mem p hp =>
    have hrel : ∀ q ∈ classicalSkeinRelations T,
        Ideal.Quotient.mk (Ideal.span (classicalSkeinRelations T)) q = 0 :=
      fun q hq => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span hq)
    rcases hp with ⟨D, D', h, rfl⟩ | rfl | ⟨D₁, D₂, D, h, rfl⟩ | ⟨φ, D, DA, DB, h, rfl⟩ |
      ⟨D, D', h, rfl⟩ | ⟨D, D', h, rfl⟩ | ⟨D, h, rfl⟩
    · rw [map_sub, mapPoly_X, mapPoly_X]
      simpa [mk] using hrel _ (.inl ⟨_, _, h.map, rfl⟩)
    · rw [map_sub, map_one, mapPoly_X, mk_eq_of_image_eq CurveDiagram.image_map_empty]
      simpa [mk] using hrel _ (.inr (.inl rfl))
    · rw [map_sub, map_mul, mapPoly_X, mapPoly_X, mapPoly_X]
      simpa [mk] using hrel _ (.inr (.inr (.inl ⟨_, _, _, h.map, rfl⟩)))
    · rw [map_sub, map_sub, mapPoly_X, mapPoly_X, mapPoly_X]
      simpa [mk] using hrel _ (.inr (.inr (.inr (.inl ⟨_, _, _, _, h.map, rfl⟩))))
    · rw [map_add, map_mul, map_ofNat, mapPoly_X, mapPoly_X]
      simpa [mk, map_ofNat] using hrel _ (.inr (.inr (.inr (.inr (.inl ⟨_, _, h.map, rfl⟩)))))
    · rw [map_sub, map_mul, map_ofNat, mapPoly_X, mapPoly_X]
      simpa [mk, map_ofNat] using hrel _
        (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, h.map, rfl⟩))))))
    · rw [mapPoly_X]
      simpa [mk] using hrel _ (.inr (.inr (.inr (.inr (.inr (.inr ⟨_, h.map, rfl⟩))))))

/-- The homomorphism of classical skein algebras induced by an isomorphism of marked surfaces. -/
def map (e : S.Iso T) : ClassicalSkeinAlgebra S →ₐ[ℤ] ClassicalSkeinAlgebra T :=
  Ideal.Quotient.liftₐ _ (mapPoly e) (mapPoly_eq_zero e)

/-- The induced homomorphism sends a diagram to its image. -/
@[simp] lemma map_mk (e : S.Iso T) (D : CurveDiagram S) :
    map e (mk D) = mk (CurveDiagram.map e D) :=
  mapPoly_X e D

/-- Homomorphisms that agree on diagrams are equal. -/
lemma algHom_ext {A : Type*} [Semiring A] [Algebra ℤ A]
    {φ ψ : ClassicalSkeinAlgebra S →ₐ[ℤ] A} (h : ∀ D, φ (mk D) = ψ (mk D)) : φ = ψ :=
  Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext h)

/-- The induced homomorphisms compose. -/
lemma map_map (e : S.Iso T) (e' : T.Iso U) (x : ClassicalSkeinAlgebra S) :
    map e' (map e x) = map (e.trans e') x := by
  refine DFunLike.congr_fun (algHom_ext (φ := (map e').comp (map e)) fun D => ?_) x
  simp only [AlgHom.comp_apply, map_mk]
  refine mk_eq_of_image_eq ?_
  rw [CurveDiagram.image_map, CurveDiagram.image_map, CurveDiagram.image_map, image_image]
  rfl

/-- An isomorphism that is the identity map induces the identity. -/
lemma map_eq_self (e : S.Iso S) (he : ∀ x, e.toDiffeomorph x = x) (x : ClassicalSkeinAlgebra S) :
    map e x = x := by
  refine DFunLike.congr_fun (algHom_ext (φ := map e) (ψ := AlgHom.id ℤ _) fun D => ?_) x
  rw [map_mk, AlgHom.id_apply]
  refine mk_eq_of_image_eq ?_
  simp [CurveDiagram.image_map, he]

/-- The isomorphism of classical skein algebras induced by an isomorphism of marked surfaces. -/
def mapEquiv (e : S.Iso T) : ClassicalSkeinAlgebra S ≃ₐ[ℤ] ClassicalSkeinAlgebra T :=
  AlgEquiv.ofAlgHom (map e) (map e.symm)
    (AlgHom.ext fun x => by
      rw [AlgHom.comp_apply, map_map, AlgHom.id_apply]
      exact map_eq_self _ (fun y => e.toDiffeomorph.apply_symm_apply y) x)
    (AlgHom.ext fun x => by
      rw [AlgHom.comp_apply, map_map, AlgHom.id_apply]
      exact map_eq_self _ (fun y => e.toDiffeomorph.symm_apply_apply y) x)

/-- The induced isomorphism is the induced homomorphism. -/
@[simp] lemma mapEquiv_apply (e : S.Iso T) (x : ClassicalSkeinAlgebra S) :
    mapEquiv e x = map e x :=
  rfl

end ClassicalSkeinAlgebra

/-- The image of an integer lamination under an isomorphism of marked surfaces. -/
def IntegerLamination.map (μ : IntegerLamination S) (e : S.Iso T) : IntegerLamination T where
  toCurveDiagram := CurveDiagram.map e μ.toCurveDiagram
  isIrreducible := μ.isIrreducible.map
  weight := μ.weight
  weight_pos := μ.weight_pos
  not_isotopic i j hij h := by
    refine μ.not_isotopic i j hij ?_
    have hback : ∀ D : CurveDiagram S,
        (CurveDiagram.map e.symm (CurveDiagram.map e D)).image = D.image := fun D => by
      rw [CurveDiagram.image_map, CurveDiagram.image_map, image_image]
      simp [Iso.symm]
    have h' : (CurveDiagram.map e.symm (CurveDiagram.map e (μ.single i))).IsIsotopic
        (CurveDiagram.map e.symm (CurveDiagram.map e (μ.single j))) := h.map (e := e.symm)
    exact .trans _ _ _ (.symm _ _ (CurveDiagram.IsIsotopic.of_image_eq (hback (μ.single i))))
      (.trans _ _ _ h' (CurveDiagram.IsIsotopic.of_image_eq (hback (μ.single j))))

/-- An isomorphism of marked surfaces sends the bracelet of a lamination to that of its image. -/
lemma IntegerLamination.map_bracelet (μ : IntegerLamination S) (e : S.Iso T) :
    ClassicalSkeinAlgebra.map e μ.bracelet = (μ.map e).bracelet := by
  rw [bracelet, bracelet, classicalProduct, classicalProduct, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← aeval_algHom_apply, ClassicalSkeinAlgebra.map_mk]
  rfl

/-- The isomorphism of marked surfaces given by a diffeomorphism of the mapping class group. -/
def isoOfMarked (f : markedDiffeomorphismGroup S.orientation (S.marked : Set S.carrier)) :
    S.Iso S where
  toDiffeomorph := ⟨(f : S.carrier ≃ₜ S.carrier).toEquiv, f.2.1.1, f.2.1.2⟩
  isOrientationPreserving := f.2.2.1
  image_marked := f.2.2.2

/-- A diffeomorphism isotopic to the identity relative to the marked points moves every diagram
to an isotopic one. -/
lemma isIsotopic_map_of_isSmoothlyIsotopicToId (e : S.Iso S)
    (h : IsSmoothlyIsotopicToId (𝓡∂ 2) (S.marked : Set S.carrier) e.toDiffeomorph)
    (D : CurveDiagram S) : D.IsIsotopic (CurveDiagram.map e D) := by
  obtain ⟨F, G, hF, hG, hGF, hFG, hP, h0, h1⟩ := h
  let ψ : ℝ → S.carrier ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ S.carrier := fun s =>
    ⟨⟨fun x => F (s, x), fun x => G (s, x), fun x => hGF s x, fun x => hFG s x⟩,
      hF.comp (contMDiff_const.prodMk contMDiff_id), hG.comp (contMDiff_const.prodMk contMDiff_id)⟩
  have hψ : ∀ s, ψ s '' S.marked = S.marked := fun s => by
    show (fun x => F (s, x)) '' S.marked = S.marked
    rw [image_congr (fun p hp => hP s p hp), image_id']
  refine .rel _ _ ⟨fun i s t => F (s, D.curve i t), ⟨fun i => ?_, fun s => ?_, fun i t _ => h0 _⟩,
    ?_⟩
  · exact hF.comp_contMDiffOn (contMDiffOn_fst.prodMk
      ((D.isTransverse.contMDiffOn i).comp contMDiffOn_snd fun p hp => hp.2))
  · exact Transport.isTransverseMulticurve_comp (ψ s) (hψ s) D.isTransverse
  · refine iUnion_congr fun i => ?_
    show _ = e.toDiffeomorph ∘ D.curve i '' paramDomain (D.isArc i)
    exact image_congr fun t _ => h1 _

/-- Mapping classes act on the classical skein algebra by automorphisms which send diagrams to
their images and permute the bracelets. -/
theorem exists_mappingClassGroup_action (S : MarkedSurface) :
    ∃ ρ : MappingClassGroup S.orientation (S.marked : Set S.carrier) →*
        (ClassicalSkeinAlgebra S ≃ₐ[ℤ] ClassicalSkeinAlgebra S),
      (∀ (f : markedDiffeomorphismGroup S.orientation (S.marked : Set S.carrier))
        (D D' : CurveDiagram S), D'.image = (f : S.carrier ≃ₜ S.carrier) '' D.image →
        ρ (MappingClassGroup.mk _ _ f) (ClassicalSkeinAlgebra.mk D) = ClassicalSkeinAlgebra.mk D') ∧
      ∀ g, ρ g '' Set.range (IntegerLamination.bracelet (S := S)) =
        Set.range (IntegerLamination.bracelet (S := S)) := by
  let act : markedDiffeomorphismGroup S.orientation (S.marked : Set S.carrier) →*
      (ClassicalSkeinAlgebra S ≃ₐ[ℤ] ClassicalSkeinAlgebra S) :=
    { toFun := fun f => ClassicalSkeinAlgebra.mapEquiv (isoOfMarked f)
      map_one' := AlgEquiv.ext fun x => ClassicalSkeinAlgebra.map_eq_self _ (fun _ => rfl) x
      map_mul' := fun f g => AlgEquiv.ext fun x => by
        rw [AlgEquiv.mul_apply, ClassicalSkeinAlgebra.mapEquiv_apply,
          ClassicalSkeinAlgebra.mapEquiv_apply, ClassicalSkeinAlgebra.mapEquiv_apply,
          ClassicalSkeinAlgebra.map_map]
        rfl }
  have hker : ∀ f ∈ isotopicToIdSubgroup S.orientation (S.marked : Set S.carrier), act f = 1 :=
    fun f hf => AlgEquiv.ext fun x => by
      refine DFunLike.congr_fun (ClassicalSkeinAlgebra.algHom_ext
        (φ := ClassicalSkeinAlgebra.map (isoOfMarked f)) (ψ := AlgHom.id ℤ _) fun D => ?_) x
      rw [ClassicalSkeinAlgebra.map_mk, AlgHom.id_apply]
      exact ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).2 (Ideal.subset_span
        (.inl ⟨D, CurveDiagram.map (isoOfMarked f) D,
          isIsotopic_map_of_isSmoothlyIsotopicToId (isoOfMarked f) hf D, rfl⟩))).symm
  refine ⟨QuotientGroup.lift _ act hker, fun f D D' hD' => ?_, fun g => ?_⟩
  · show act f (ClassicalSkeinAlgebra.mk D) = _
    refine (ClassicalSkeinAlgebra.map_mk (isoOfMarked f) D).trans
      (ClassicalSkeinAlgebra.mk_eq_of_image_eq ?_)
    rw [CurveDiagram.image_map, hD']
    rfl
  · obtain ⟨f, rfl⟩ := MappingClassGroup.mk_surjective _ _ g
    show act f '' _ = _
    have sub : ∀ f, act f '' range (IntegerLamination.bracelet (S := S)) ⊆
        range (IntegerLamination.bracelet (S := S)) := fun f => by
      rintro _ ⟨_, ⟨μ, rfl⟩, rfl⟩
      exact ⟨μ.map (isoOfMarked f), (μ.map_bracelet _).symm⟩
    refine (sub f).antisymm fun y hy => ⟨act f⁻¹ y, sub f⁻¹ ⟨y, hy, rfl⟩, ?_⟩
    rw [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply]

end Canon.MarkedSurface
