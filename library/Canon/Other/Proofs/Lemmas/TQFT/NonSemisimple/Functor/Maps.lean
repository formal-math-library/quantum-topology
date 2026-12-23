import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.Existence
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.EmptyParts
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.Maps
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.MappingCylinderUnique
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.UnionGluing
import Canon.Other.Proofs.TQFT.NonSemisimple.MonoidalFunctor

/-!
# The maps induced by decorated cobordisms

For a pairing by the invariant of closed composites, composing with a cobordism is adjoint to
composing tests with it, as composites are associative. So every cobordism induces one map of
state spaces and one of graded spaces, the same for diffeomorphic cobordisms; identities induce
identities and composites composites. Decorated cobordisms have identities, composites, disjoint
unions and the mapping cylinders of the coherence diffeomorphisms.

Uniqueness and associativity of composites and existence and uniqueness of the values are
hypotheses here.

## Main results

* `Canon.IsStatePairing.exists_isGradedStateSpaceMap`;
* `Canon.IsStatePairing.isGradedStateSpaceMap_unique`,
  `Canon.IsStatePairing.isGradedStateSpaceMap_id`,
  `Canon.IsStatePairing.isGradedStateSpaceMap_comp`;
* `Canon.exists_coherenceCylinders`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

open DecoratedCobordism DecoratedSurface

variable {r : ℕ} [r.AtLeastTwo]

variable (r) in
/-- Decorated cobordisms have mapping cylinders of the associativity and unit diffeomorphisms. -/
theorem exists_coherenceCylinders (S T U : DecoratedSurface r) :
    (∃ M : DecoratedCobordism ((S.disjointUnion T).disjointUnion U)
        (S.disjointUnion (T.disjointUnion U)),
      M.IsMappingCylinder (Diffeomorph.sumAssoc (𝓡 2) _ ∞ _ _)
        (isOrientationPreserving_sumAssoc _ _ _ (by simp))) ∧
    (∃ (f : ((empty r).disjointUnion S).surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
          S.surface.carrier)
        (hf : IsOrientationPreserving ((empty r).disjointUnion S).surface.orientation
          S.surface.orientation f)
        (M : DecoratedCobordism ((empty r).disjointUnion S) S),
      (∀ x, f (Sum.inr x) = x) ∧ M.IsMappingCylinder f hf) ∧
    ∃ (f : (S.disjointUnion (empty r)).surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
          S.surface.carrier)
        (hf : IsOrientationPreserving (S.disjointUnion (empty r)).surface.orientation
          S.surface.orientation f)
        (M : DecoratedCobordism (S.disjointUnion (empty r)) S),
      (∀ x, f (Sum.inl x) = x) ∧ M.IsMappingCylinder f hf :=
  ⟨⟨_, (isIdentity_identityCylinder _).relabel (Relabelling.sumAssoc S T U)⟩,
    ⟨_, _, _, fun _ ↦ rfl,
      (isIdentity_identityCylinder _).relabel (Relabelling.ofEmptyLeft (empty r) S).symm⟩,
    _, _, _, fun _ ↦ rfl,
      (isIdentity_identityCylinder _).relabel (Relabelling.sumEmpty S (empty r))⟩

namespace IsStatePairing

variable {P : StatePairing r} (hP : IsStatePairing P)
  (hZ : ∀ C : DecoratedCobordism (empty r) (empty r), ∃! z, C.IsZValue z)
  (hU : ∀ {S T U : DecoratedSurface r} (M : DecoratedCobordism S T) (N : DecoratedCobordism T U)
    K K', IsComposite M N K → IsComposite M N K' → K.IsDiffeomorphic K')
  (hA : ∀ {R S T U : DecoratedSurface r} (M : DecoratedCobordism R S) (N : DecoratedCobordism S T)
    (L : DecoratedCobordism T U) MN NL K K', IsComposite M N MN → IsComposite MN L K →
      IsComposite N L NL → IsComposite M NL K' → K.IsDiffeomorphic K')

variable {R S T : DecoratedSurface r}

include hP hZ in
/-- States that are diffeomorphic have one vector. -/
theorem vector_eq_of_isDiffeomorphic {W W' : DecoratedCobordism (empty r) S}
    (h : W.IsDiffeomorphic W') : universalSpace.vector (P S) W = universalSpace.vector (P S) W' :=
  universalSpace.ext_evaluate fun N ↦ by
    simp only [universalSpace.evaluate_vector]
    exact hP.eq_of_isDiffeomorphic hZ h (isDiffeomorphic_refl N)

include hP hZ hA in
/-- A test sees a composite as its composite with the cobordism sees the state. -/
theorem apply_composite {W : DecoratedCobordism (empty r) S} {K : DecoratedCobordism S T}
    {N : DecoratedCobordism T (empty r)} {U : DecoratedCobordism (empty r) T}
    {L : DecoratedCobordism S (empty r)} (hW : IsComposite W K U) (hN : IsComposite K N L) :
    P T N U = P S L W := by
  obtain ⟨⟨C, hC⟩, h⟩ := hP T N U
  obtain ⟨⟨C', hC'⟩, h'⟩ := hP S L W
  exact (hZ C).unique (h C hC) (h' C (hC'.of_isDiffeomorphic (isDiffeomorphic_refl _)
    (isDiffeomorphic_refl _) (hA W K N U L C C' hW hC hN hC').symm))

include hP hZ hU hA in
/-- Every cobordism induces a map of state spaces. -/
theorem exists_isStateSpaceMap (K : DecoratedCobordism S T) : ∃ f, IsStateSpaceMap P K f := by
  choose U hUc using fun W : DecoratedCobordism (empty r) S ↦ exists_isComposite W K
  choose L hL using fun N : DecoratedCobordism T (empty r) ↦ exists_isComposite K N
  refine ⟨universalSpace.map U fun N ↦
      ⟨L N, fun W ↦ apply_composite hP hZ hA (hUc W) (hL N)⟩,
    fun W ↦ ⟨⟨U W, hUc W⟩, fun V hV ↦ ?_⟩⟩
  rw [universalSpace.map_vector]
  exact hP.vector_eq_of_isDiffeomorphic hZ (hU W K _ _ (hUc W) hV)

omit hP hZ hU hA in
/-- Diffeomorphic cobordisms induce one map of state spaces. -/
theorem isStateSpaceMap_unique {K K' : DecoratedCobordism S T} {f f'}
    (h : K.IsDiffeomorphic K') (hf : IsStateSpaceMap P K f) (hf' : IsStateSpaceMap P K' f') :
    f = f' :=
  LinearMap.ext_on_range universalSpace.span_vector fun W ↦ by
    obtain ⟨U, hW⟩ := (hf W).1
    rw [(hf W).2 U hW, (hf' W).2 U
      (hW.of_isDiffeomorphic (isDiffeomorphic_refl W) h (isDiffeomorphic_refl U))]

include hP hZ hU in
/-- The identity cylinder induces the identity. -/
theorem isStateSpaceMap_identityCylinder (S : DecoratedSurface r) :
    IsStateSpaceMap P S.identityCylinder LinearMap.id := fun W ↦
  ⟨⟨W, isComposite_identityCylinder W⟩, fun _ h ↦
    hP.vector_eq_of_isDiffeomorphic hZ (hU W _ _ _ (isComposite_identityCylinder W) h)⟩

include hP hZ hA in
/-- Composites induce composites. -/
theorem isStateSpaceMap_comp {K : DecoratedCobordism R S} {K' : DecoratedCobordism S T}
    {K'' : DecoratedCobordism R T} {f g h} (hc : IsComposite K K' K'')
    (hf : IsStateSpaceMap P K f) (hg : IsStateSpaceMap P K' g) (hh : IsStateSpaceMap P K'' h) :
    h = g ∘ₗ f :=
  LinearMap.ext_on_range universalSpace.span_vector fun W ↦ by
    obtain ⟨U, hW⟩ := (hf W).1
    obtain ⟨V, hV⟩ := (hg U).1
    obtain ⟨X, hX⟩ := (hh W).1
    rw [LinearMap.comp_apply, (hh W).2 X hX, (hf W).2 U hW, (hg U).2 V hV]
    exact hP.vector_eq_of_isDiffeomorphic hZ (hA W K K' U K'' V X hW hV hc hX).symm

include hP hZ hU hA in
/-- Every cobordism induces a map of graded spaces. -/
theorem exists_isGradedStateSpaceMap (M : DecoratedCobordism S T) :
    ∃ F, IsGradedStateSpaceMap P M F := by
  classical
  choose f hf using fun m : ℤ ↦
    exists_isStateSpaceMap hP hZ hU hA (M.disjointSum (gradingSphere r (-m)).identityCylinder)
  refine ⟨DirectSum.toModule ℂ ℤ _ fun m ↦ (DirectSum.lof ℂ ℤ _ m).comp (f m), fun m ↦
    ⟨_, _, f m, isIdentity_identityCylinder _, isDisjointUnion_disjointSum _ _, hf m,
      fun x ↦ ?_⟩⟩
  simp only [DirectSum.toModule_lof, LinearMap.comp_apply]

omit hP hZ hU hA in
/-- Diffeomorphic cobordisms induce one map of graded spaces. -/
theorem isGradedStateSpaceMap_unique {M M' : DecoratedCobordism S T} {F F'}
    (h : M.IsDiffeomorphic M') (hF : IsGradedStateSpaceMap P M F)
    (hF' : IsGradedStateSpaceMap P M' F') : F = F' :=
  DirectSum.linearMap_ext ℂ fun m ↦ LinearMap.ext fun x ↦ by
    obtain ⟨I, K, f, hI, hK, hf, hFf⟩ := hF m
    obtain ⟨I', K', f', hI', hK', hf', hFf'⟩ := hF' m
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hFf, hFf',
      isStateSpaceMap_unique (hK.isDiffeomorphic hK' h (IsMappingCylinder.isDiffeomorphic hI hI'))
        hf hf']

include hP hZ hU in
/-- Identities induce identities of graded spaces. -/
theorem isGradedStateSpaceMap_id {I : DecoratedCobordism S S} {F} (hI : I.IsIdentity)
    (hF : IsGradedStateSpaceMap P I F) : F = LinearMap.id :=
  DirectSum.linearMap_ext ℂ fun m ↦ LinearMap.ext fun x ↦ by
    obtain ⟨J, K, f, hJ, hK, hf, hFf⟩ := hF m
    have e := isStateSpaceMap_unique (hK.isDiffeomorphic
        (isDisjointUnion_identityCylinder S (gradingSphere r (-m)))
        (IsMappingCylinder.isDiffeomorphic hI (isIdentity_identityCylinder S))
        (IsMappingCylinder.isDiffeomorphic hJ (isIdentity_identityCylinder _)))
      hf (isStateSpaceMap_identityCylinder hP hZ hU _)
    rw [LinearMap.comp_apply, hFf, e]
    rfl

include hP hZ hA in
/-- Composites induce composites of graded spaces. -/
theorem isGradedStateSpaceMap_comp {M : DecoratedCobordism R S} {N : DecoratedCobordism S T}
    {K : DecoratedCobordism R T} {F G H} (hc : IsComposite M N K)
    (hF : IsGradedStateSpaceMap P M F) (hG : IsGradedStateSpaceMap P N G)
    (hH : IsGradedStateSpaceMap P K H) : H = G ∘ₗ F :=
  DirectSum.linearMap_ext ℂ fun m ↦ LinearMap.ext fun x ↦ by
    obtain ⟨I, A, f, hI, hA', hf, hFf⟩ := hF m
    obtain ⟨J, B, g, hJ, hB, hg, hGg⟩ := hG m
    obtain ⟨L, C, h, hL, hC, hh, hHh⟩ := hH m
    let Z := (gradingSphere r (-m)).identityCylinder
    have hcI : IsComposite I J L := (isComposite_identityCylinder Z).of_isDiffeomorphic
      (IsMappingCylinder.isDiffeomorphic (isIdentity_identityCylinder _) hI)
      (IsMappingCylinder.isDiffeomorphic (isIdentity_identityCylinder _) hJ)
      (IsMappingCylinder.isDiffeomorphic (isIdentity_identityCylinder _) hL)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, hHh, hFf, hGg,
      isStateSpaceMap_comp hP hZ hA (hc.disjointUnion hcI hA' hB hC) hf hg hh]
    rfl

end IsStatePairing

end Canon

end
