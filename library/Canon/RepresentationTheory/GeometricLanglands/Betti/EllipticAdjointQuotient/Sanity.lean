import Canon.ClassicalLanglands.BunSemistable.Sanity
import Canon.ClassicalLanglands.Picard.Degree.Sanity
import Canon.Lemmas.ComplementaryLemmas.BorelDegrees
import Canon.Lemmas.ComplementaryLemmas.EllipticCurve
import Canon.Lemmas.ClassicalLanglands.BunBorel.MultiplicativeGroup
import Canon.Lemmas.ClassicalLanglands.GLTwoBorelTorus
import Canon.Lemmas.LanglandsStatement.RhoTorsor.TrivialTorsor
import Canon.Lemmas.LanglandsStatement.Whittaker.TorusGroup
import Canon.Lemmas.MainEquivalence.Reducible.CharacterDegree
import Canon.Lemmas.FurtherNotions.EllipticCurve.Weierstrass
import Canon.RepresentationTheory.GeometricLanglands.Betti.EllipticAdjointQuotient
import Mathlib.AlgebraicGeometry.EllipticCurve.ModelsWithJ

/-!
# Tests for the elliptic adjoint quotient

The trivial bundle of every connected reductive group lies in the elliptic adjoint quotient. A
bundle of the multiplicative group does exactly if the line bundles of its characters have degree
zero, and on every elliptic curve some bundles do and some do not. A bundle of `GL₂` with a
reduction to the torus whose degree is the coroot has degree zero, but it is not semistable and does
not lie in the quotient. Over every field there are elliptic curves.
-/

namespace ComplementaryLemmas.EllipticAdjointQuotientSanity

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
  ClassicalLanglands HopfAlgebra MainEquivalence
open scoped MonObj

universe u

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver

/-- A homomorphism of groups gives a map of their trivial torsors. -/
theorem act_whiskerLeft_trivial {B : Scheme.{u}} {G G' : Over B} [GrpObj G] [GrpObj G']
    [Flat G.hom] [LocallyOfFinitePresentation G.hom] [Flat G'.hom]
    [LocallyOfFinitePresentation G'.hom] (Y : Over B) (φ : G' ⟶ G) [IsMonHom φ] :
    (SchemeTorsor.trivial G' Y).act ≫ Y ◁ φ = lift (fst _ _ ≫ Y ◁ φ) (snd _ _ ≫ φ) ≫
      (SchemeTorsor.trivial G Y).act := by
  change lift (fst _ _ ≫ fst _ _) ((fst _ _ ≫ snd _ _) * snd _ _) ≫ Y ◁ φ =
    lift (fst _ _ ≫ Y ◁ φ) (snd _ _ ≫ φ) ≫
      lift (fst _ _ ≫ fst _ _) ((fst _ _ ≫ snd _ _) * snd _ _)
  ext1 <;> simp [MonObj.comp_mul, MonObj.mul_comp]

/-- The inverse image of a torsor has an equivariant cartesian map to the torsor. -/
theorem exists_map_pullback {S : Scheme.{u}} {G X Y : Over S} [GrpObj G] (P : SchemeTorsor G X)
    (f : Y ⟶ X) : ∃ r : (P.pullback f).tot ⟶ P.tot, IsPullback r (P.pullback f).proj P.proj f ∧
      (P.pullback f).act ≫ r = lift (fst _ _ ≫ r) (snd _ _) ≫ P.act := by
  have h {Z : Over S} (r : Z ⟶ P.tot) : r ▷ G = lift (fst _ _ ≫ r) (snd _ _) :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  first
  | refine ⟨Limits.pullback.fst P.proj f, IsPullback.of_hasPullback _ _, ?_⟩
    first
    | exact Limits.pullback.lift_fst _ _ _
    | exact (Limits.pullback.lift_fst _ _ _).trans (congrArg (· ≫ P.act) (h _))
  | refine ⟨Limits.pullback.snd f P.proj, (IsPullback.of_hasPullback _ _).flip, ?_⟩
    first
    | exact Limits.pullback.lift_snd _ _ _
    | exact (Limits.pullback.lift_snd _ _ _).trans (congrArg (· ≫ P.act) (h _))

/-- A reduction of a torsor is one of its inverse image under the identity. -/
theorem exists_reduction_pullback {S : Scheme.{u}} {G G' X : Over S} [GrpObj G] [GrpObj G']
    {P : SchemeTorsor G X} {F : SchemeTorsor G' X} {φ : G' ⟶ G} {q : F.tot ⟶ P.tot}
    (hq : q ≫ P.proj = F.proj)
    (hqa : F.act ≫ q = lift (fst _ _ ≫ q) (snd _ _ ≫ φ) ≫ P.act) {f : X ⟶ X} (hf : f = 𝟙 X) :
    ∃ q' : F.tot ⟶ (P.pullback f).tot, q' ≫ (P.pullback f).proj = F.proj ∧
      F.act ≫ q' = lift (fst _ _ ≫ q') (snd _ _ ≫ φ) ≫ (P.pullback f).act := by
  subst hf
  obtain ⟨r, hr, hra⟩ := exists_map_pullback P (𝟙 X)
  have hw : r ≫ P.proj = (P.pullback (𝟙 X)).proj := hr.w.trans (Category.comp_id _)
  obtain ⟨q', h₁, h₂⟩ : ∃ q' : F.tot ⟶ (P.pullback (𝟙 X)).tot,
      q' ≫ r = q ∧ q' ≫ (P.pullback (𝟙 X)).proj = F.proj :=
    ⟨hr.lift q F.proj (hq.trans (Category.comp_id _).symm), hr.lift_fst _ _ _,
      hr.lift_snd _ _ _⟩
  have hl : lift (fst F.tot G' ≫ q') (snd F.tot G' ≫ φ) ≫ lift (fst _ _ ≫ r) (snd _ _) =
      lift (fst F.tot G' ≫ q) (snd F.tot G' ≫ φ) :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp [h₁]) (by simp)
  have h : (F.act ≫ q') ≫ r =
      (lift (fst _ _ ≫ q') (snd _ _ ≫ φ) ≫ (P.pullback (𝟙 X)).act) ≫ r := by
    rw [Category.assoc, h₁, hqa, Category.assoc, hra, ← Category.assoc, hl]
  exact ⟨q', h₂, hr.hom_ext h
    (by simpa only [Category.assoc, hw] using congrArg (· ≫ P.proj) h)⟩

/-- Over a field there are elliptic curves. -/
theorem nonempty_ellipticCurve (k : Type) [Field k] : Nonempty (EllipticCurve (.of k)) := by
  classical
  exact ⟨⟨_, FurtherNotions.WeierstrassScheme.isEllipticCurve (WeierstrassCurve.ofJ (0 : k))⟩⟩

section General

variable {k H Λ : Type} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (hH : IsReductive k H) {P : BorelTorus k H Λ}
  {X : Over (Spec (CommRingCat.of k))}

include hH in
/-- A bundle with a reduction to the Borel subgroup whose degree is a sum of coroots has degree
zero. -/
theorem isOfDegreeZero_of_hasBorelDegree
    {E : SchemeTorsor P.ambientGroup (X ⊗ (algSpec (.of k)).obj (op (.of k k)))} {d : Λ →+ ℤ}
    (hd : d ∈ AddSubgroup.closure P.positiveCoroots) (h : HasBorelDegree P ⟨.of k k, E⟩ d) :
    IsOfDegreeZero P (⟨(algSpec (.of k)).obj (op (.of k k)), E⟩ : Bun X P.ambientGroup) :=
  fun _ _ _ _ _ _ ⟨m⟩ => ⟨d, hd, hasBorelDegree_restrict hH m h⟩

variable (P X) [IsSmoothProjectiveCurve X.hom]

include hH in
/-- The trivial bundle has a reduction to the Borel subgroup of degree zero. -/
theorem hasBorelDegree_trivial : HasBorelDegree P
    (⟨.of k k, SchemeTorsor.trivial P.ambientGroup _⟩ : BunPoint X P.ambientGroup) 0 := by
  let S := (algSpec (.of k)).obj (op (.of k k))
  refine ⟨SchemeTorsor.trivial P.borelGroup _, SchemeTorsor.trivial P.torusGroup _,
    (X ⊗ S) ◁ P.borelInclusion, (X ⊗ S) ◁ FurtherNotions.BorelBundle.torusProjection P hH,
    ⟨(whiskerLeft_fst _ _).trans (Category.comp_id _).symm, act_whiskerLeft_trivial _ _⟩,
    (FurtherNotions.BorelBundle.inducesTorusTorsor_iff hH).2
      ⟨(whiskerLeft_fst _ _).trans (Category.comp_id _).symm, act_whiskerLeft_trivial _ _⟩,
    fun χ => ?_⟩
  let f : (X ⊗ S).left ⟶ Spec (.of k) := (snd X S).left
  have : IsSmoothProjectiveCurve f :=
    (inferInstance :
      IsSmoothProjectiveCurve (snd X ((Spec (.of k)).asOver (Spec (.of k)))).left)
  have := CurveBridge.isIntegral f
  have := LocallyOfFiniteType.isLocallyNoetherian f
  exact hasFibreDegree_of_hasLineDegree ((CurveBridge.hasDegree_unit f).of_iso
    (SplitTorus.nonempty_trivial_line_iso _ χ).some.symm)

include hH in
/-- **The trivial bundle** of a reductive group lies in the elliptic adjoint quotient. -/
theorem ellipticAdjointQuotient_trivial (E : EllipticCurve (.of k)) :
    ellipticAdjointQuotient P E ⟨(algSpec (.of k)).obj (op (.of k k)),
      SchemeTorsor.trivial P.ambientGroup _⟩ := by
  refine ⟨(Bun.isSemistable_iff_hasSemistableAdjoint hH ..).2 fun K _ _ b s _ => ?_,
    isOfDegreeZero_of_hasBorelDegree hH (zero_mem _) (hasBorelDegree_trivial hH P _)⟩
  let T := SchemeTorsor.trivial P.ambientGroup
    (E.obj.right ⊗ (algSpec (.of k)).obj (op (.of k k)))
  obtain ⟨r, hr, -⟩ := exists_map_pullback T (E.obj.right ◁ s)
  exact SchemeTorsor.hasSemistableAdjoint_of_section (P := T.pullback (E.obj.right ◁ s)) hH
    (σ := hr.lift (lift (E.obj.right ◁ s) (toUnit _ ≫ η)) (𝟙 _)
      ((lift_fst _ _).trans (Category.id_comp _).symm))
      (hr.lift_snd _ _ _) _

end General

section MultiplicativeGroup

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] (E : EllipticCurve (.of k))

/-- **The multiplicative group**: a bundle lies in the elliptic adjoint quotient exactly if the line
bundles of its characters have degree zero. -/
theorem ellipticAdjointQuotient_gm_iff (F : SchemeTorsor (SplitTorus.scheme k ℤ)
      (E.obj.right ⊗ (algSpec (.of k)).obj (op (.of k k)))) :
    ellipticAdjointQuotient (MultiplicativeGroup.borelTorus k) E
        ⟨(algSpec (.of k)).obj (op (.of k k)), F⟩ ↔
      ∀ χ, HasFibreDegree (F.associatedBundle (FDComod.character k χ)) 0 := by
  have hinj : Function.Injective (MultiplicativeGroup.borelTorus k).torus :=
    Function.injective_id
  have hP := BorelTorus.positiveCoroots_eq_empty_of_injective hinj
  refine (and_iff_right (BunSemistableSanity.isSemistable_gm_family _)).trans
    ⟨fun h χ => ?_, fun h => ?_⟩
  · obtain ⟨d, hd, hF⟩ := h k (𝟙 _) F ⟨.idMap F (MonoidalCategory.whiskerLeft_id _ _)⟩
    rw [hP, AddSubgroup.closure_empty, AddSubgroup.mem_bot] at hd
    subst hd
    exact hF.hasFibreDegree (RadicalSanity.isReductive_gm k) (Module.finrank_self k)
      (W := FDComod.character k χ) (fun _ => rfl) rfl
  · refine isOfDegreeZero_of_hasBorelDegree (RadicalSanity.isReductive_gm k) (zero_mem _) ?_
    let P := MultiplicativeGroup.borelTorus k
    have h₁ : P.torusInclusion ≫ P.borelInclusion = 𝟙 (SplitTorus.scheme k ℤ) :=
      Over.OverMorphism.ext ((Spec.map_comp _ _).symm.trans (Spec.map_id _))
    have h₂ := FurtherNotions.BorelBundle.torusInclusion_torusProjection
      (RadicalSanity.isReductive_gm k) P
    obtain ⟨j, ⟨-, hj⟩, -⟩ := FurtherNotions.BorelBundle.existsUnique_extension
      (π₁ := P.torusInclusion) (π₂ := P.borelInclusion) (E := F) (F := F) (q := 𝟙 _) (𝟙 _)
      (by simp) (by simp [h₁])
    obtain ⟨t, ⟨-, ht⟩, -⟩ := FurtherNotions.BorelBundle.existsUnique_extension
      (π₁ := P.torusInclusion) (π₂ := FurtherNotions.BorelBundle.torusProjection P
        (RadicalSanity.isReductive_gm k)) (E := F) (F := F) (q := 𝟙 _) (𝟙 _)
      (by simp) (by simp [h₂])
    exact ⟨_, F, j, t, ⟨hj.1, hj.2⟩, (FurtherNotions.BorelBundle.inducesTorusTorsor_iff
      (RadicalSanity.isReductive_gm k)).2 ht, h⟩

/-- Among the bundles of the multiplicative group on an elliptic curve some are of degree zero and
some are not. -/
theorem exists_gm : (∃ a, ellipticAdjointQuotient (MultiplicativeGroup.borelTorus k) E a) ∧
    ∃ a, ¬ ellipticAdjointQuotient (MultiplicativeGroup.borelTorus k) E a := by
  refine ⟨⟨_, ellipticAdjointQuotient_trivial (RadicalSanity.isReductive_gm k) _ E⟩, ?_⟩
  obtain ⟨-, F, -, -, -, -, hF⟩ := exists_bundle_of_borelDegree (RadicalSanity.isReductive_gm k)
    (MultiplicativeGroup.borelTorus k) E.obj.right (AddMonoidHom.id ℤ)
  refine ⟨⟨_, F⟩, fun h => ?_⟩
  have h₁ := (ellipticAdjointQuotient_gm_iff E F).1 h 1
  have h₂ := hF.hasFibreDegree (RadicalSanity.isReductive_gm k) (Module.finrank_self k)
      (W := FDComod.character k 1) (fun _ => rfl) (χ := 1) rfl
  exact zero_ne_one (CurveBridge.hasDegree_unique (h₁ k _ (𝟙 _)) (h₂ k _ (𝟙 _)))

end MultiplicativeGroup

section GeneralLinear

open GLTwoBorelTorus

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] (E : EllipticCurve (.of k))

/-- **Semistability is a condition of its own**: on every elliptic curve there is a bundle of `GL₂`
of degree zero that does not lie in the elliptic adjoint quotient. -/
theorem exists_glTwo : ∃ a : Bun E.obj.right (glTwo k).ambientGroup, IsOfDegreeZero (glTwo k) a ∧
    ¬ ellipticAdjointQuotient (glTwo k) E a := by
  have hG := LanglandsSatake.isReductive_glTwo k
  obtain ⟨F, B, q, hq, hqa, hF, hB⟩ := exists_bundle_of_borelDegree hG (glTwo k) E.obj.right
    (AddMonoidHom.fst ℤ ℤ - AddMonoidHom.snd ℤ ℤ)
  have hroot : ((1, -1) : ℤ × ℤ) ∈ (glTwo k).positiveRoots := by simp [positiveRoots_eq]
  refine ⟨⟨_, B⟩, isOfDegreeZero_of_hasBorelDegree hG
    (AddSubgroup.subset_closure ⟨(1, -1), hroot, isCoroot_upper⟩) hB, fun ⟨h, _⟩ => ?_⟩
  have hP : (glTwo k).torusInclusion ≫ (glTwo k).borelInclusion =
      algHomEquivSpec (diagTorus k : G k →ₐ[k] _) :=
    Over.OverMorphism.ext (Spec.map_comp _ _).symm
  rw [hP] at hqa
  have hX : IsSmoothProjectiveCurve
    (snd E.obj.right ((Spec (.of k)).asOver (Spec (.of k)))).left := inferInstance
  have h' := (Bun.isSemistable_iff_hasSemistableAdjoint hG ..).1 h
  obtain ⟨q', hq', hqa'⟩ := exists_reduction_pullback hq hqa
    (MonoidalCategory.whiskerLeft_id _ _)
  exact BunSemistableSanity.not_isSemistable_of_reduction ⟨q', hq', hqa'⟩ (hF (1, -1)).1
    (hF (1, -1)).2 two_pos
    (@h' k _ _ (Spec (.of k) ↘ Spec (.of k)) (𝟙 _) hX).isSemistable

end GeneralLinear

end ComplementaryLemmas.EllipticAdjointQuotientSanity
