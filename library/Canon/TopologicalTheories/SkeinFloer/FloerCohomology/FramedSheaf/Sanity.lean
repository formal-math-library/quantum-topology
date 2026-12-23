/-
Tests of the framed perverse sheaf and the ranks of its hypercohomology.
-/
import Canon.ClassicalLanglands.Hypercohomology.Sanity
import Canon.TopologicalTheories.SkeinFloer.FloerCohomology.FramedSheaf
import Canon.Lemmas.Covering.FiniteGeneration
import Canon.Lemmas.TopologicalTheories.SkeinFloer.FigureEightSurgery
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Regularity
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Splitting.FramedPair
import Canon.Lemmas.FurtherTheory.LagrangianFloer.LargerManifold.SpinIsomorphism
import Canon.Lemmas.FurtherTheory.LagrangianFloer.PointPerverseSheaf
import Canon.Lemmas.FurtherTheory.SkeinFloer.AbelianizedDegrees
import Canon.Lemmas.FurtherTheory.SkeinFloer.FramedTransport
import Canon.Lemmas.FurtherTheory.SkeinFloer.FramedTrivialGroup
import Canon.Lemmas.FurtherTheory.SkeinFloer.SphereCircle
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.Manifold3.HeegaardSphere
import Canon.Lemmas.Manifold3.LensSpace.Oriented
import Canon.Lemmas.Manifold3.LensSpace.ProjectionSplitting
import Canon.Lemmas.Manifold3.LensSpace.SmoothModel
import Canon.Lemmas.Manifold3.SurgeryHomology
import Canon.Lemmas.FurtherNotions.PerverseDescent.PerverseSheaf
import Canon.Lemmas.FurtherNotions.SkeinFloer.FramedSheaf

/-!
# Tests of the framed perverse sheaf

The framed perverse sheaf lives on the representation variety.  Every splitting has exactly one, and
no choice of spin structures, of a model of the twisted character variety or, over a field, of a
marking changes it.

Over `ℤ` and every other integral domain the rank is unique and invariant under homeomorphisms, and
spaces without a Heegaard splitting, such as Euclidean space or the empty space, have none; as the
groups do not depend on the splitting, one splitting decides it; and the three-sphere has rank one
in degree zero.  Further values of the source, over fields: the product of the two-sphere and the
circle has rank one in the degrees zero and minus three; the lens space `L(p, q)` has rank
`⌊p/2⌋ + 1` in degree zero and `⌊(p - 1)/2⌋` in degree minus two; all other ranks of these spaces
are zero.  A homology sphere with a splitting, and finitely many characters that are reduced, has
their number as its rank in degree zero, and one less in degree minus three; surgeries on the
figure-eight knot, among them the Brieskorn sphere `Σ(2, 3, 7)`, have the ranks of Neithalath.
-/

noncomputable section

namespace FarTopology.SkeinFloer

open FurtherTheory.LagrangianFloer (FramedLagrangians)
open scoped Manifold ContDiff

universe u

section Splitting

open FurtherTheory.LagrangianFloer (CanonicalRoot IsIntersection SpinLagrangian
  TwistedCharacterVariety TwistedRep)
open scoped MatrixGroups

variable {Y : Type u} [TopologicalSpace Y] [T2Space Y] {g : ℕ} {U₀ U₁ : Set Y}
  {h : Manifold3.IsHeegaardSplitting g U₀ U₁} (T : SurfaceGenerators h)

/-- **The framed Lagrangians of the handlebodies are complex Lagrangians with spin structures**, and
each has only one spin structure. -/
theorem exists_spinLagrangian :
    (∃ L : SpinLagrangian (FurtherNotions.isHolomorphicSymplecticForm_form g),
      L.carrier = T.lagrangian U₀ Set.inter_subset_left) ∧
    (∃ L : SpinLagrangian (FurtherNotions.isHolomorphicSymplecticForm_form g),
      L.carrier = T.lagrangian U₁ Set.inter_subset_right) ∧
    ∀ L : SpinLagrangian (FurtherNotions.isHolomorphicSymplecticForm_form g),
      L.carrier = T.lagrangian U₀ Set.inter_subset_left ∨
        L.carrier = T.lagrangian U₁ Set.inter_subset_right →
      ∀ S : CanonicalRoot (g * 3) L.carrier, ∃ φ : ∀ x, L.spin.fibre x →L[ℂ] S.fibre x,
        (Continuous fun x => Bundle.TotalSpace.mk' (ℂ →L[ℂ] ℂ)
          (E := fun x => L.spin.fibre x →L[ℂ] S.fibre x) x (φ x)) ∧
        ∀ x s, S.square x (φ x s) = L.spin.square x s := by
  obtain ⟨h₀, h₁⟩ := FurtherNotions.exists_spinLagrangian h T.basePoint T.generators
  obtain ⟨hs₀, hs₁⟩ :=
    FurtherNotions.simplyConnectedSpace_framedLagrangian h T.basePoint T.generators
  refine ⟨h₀, h₁, fun L hL S => ?_⟩
  have : SimplyConnectedSpace L.carrier := by
    rcases hL with hL | hL <;> rw [hL]
    exacts [hs₀, hs₁]
  exact L.spin.exists_hom_square_eq S

/-- **The spin structures do not matter**: all complex Lagrangians with spin structures that consist
of the points of the framed Lagrangians meet in the representation variety, and the framed perverse
sheaf is their perverse sheaf. -/
theorem isFramedSheaf_iff_of_carrier_eq
    {L₀ L₁ : SpinLagrangian (FurtherNotions.isHolomorphicSymplecticForm_form g)}
    (h₀ : L₀.carrier = T.lagrangian U₀ Set.inter_subset_left)
    (h₁ : L₁.carrier = T.lagrangian U₁ Set.inter_subset_right) (k : Type) [CommRing k] :
    ∃ (j : T.intersection → TwistedCharacterVariety (g + 1)) (hj : IsIntersection ⟨L₀, L₁⟩ j),
      (∀ x, ∃ ρ, IsExtension ρ x.1 ∧ j x = TwistedCharacterVariety.mk ρ) ∧
      ∀ K : CochainComplex.Plus (T.intersection.Sheaf (ModuleCat.{0} k)),
        IsFramedSheaf k T K ↔ FurtherTheory.LagrangianFloer.IsPerverseSheafOfPair k hj K := by
  obtain ⟨j, hj, hjρ⟩ := T.exists_isIntersection h₀ h₁
  exact ⟨j, hj, hjρ, fun K => (T.isFramedSheaf_iff k K).trans
    (SurfaceGenerators.isPerverseSheafOfPair_iff (.ofGenerators h T.basePoint T.generators)
      h₀ h₁ hj hjρ k K).symm⟩

/-- **The representation variety of `Y` has exactly one framed perverse sheaf**: a representation
stands for its matrices at the standard generators, and a complex on this variety is a framed
perverse sheaf if and only if it is isomorphic to a certain one, in the derived category. -/
theorem exists_forall_isFramedSheaf_iff (k : Type) [CommRing k] :
    letI := CharacterVariety.repTopology (FundamentalGroup Y T.basePoint.1)
    letI := T.intersection.str
    letI := HasDerivedCategory.standard (T.intersection.Sheaf (ModuleCat.{0} k))
    (∃ e : (FundamentalGroup Y T.basePoint.1 →* SL(2, ℂ)) ≃ₜ T.intersection, ∀ η s,
      matrixAt (e η).1 s =
        (η (Splitting.surfaceToSpace U₀ U₁ T.basePoint (T.generators (.of s)))).1) ∧
    ∃ P : CochainComplex.Plus (T.intersection.Sheaf (ModuleCat.{0} k)), ∀ K,
      IsFramedSheaf k T K ↔ Nonempty (DerivedCategory.Q.obj K.obj ≅
        DerivedCategory.Q.obj P.obj) := by
  obtain ⟨⟨L₀, h₀⟩, L₁, h₁⟩ := FurtherNotions.exists_spinLagrangian h T.basePoint T.generators
  obtain ⟨j, hj, -, hK⟩ := isFramedSheaf_iff_of_carrier_eq T h₀ h₁ k
  obtain ⟨P, hP⟩ := FurtherNotions.PerverseDescent.exists_forall_isPerverseSheafOfPair_iff k hj
  exact ⟨(exists_homeomorph_intersection T.marking h).2, P, fun K => (hK K).trans (hP K)⟩

end Splitting

section Domain

variable {k : Type} [CommRing k] [IsDomain k] {Y : Type u} [TopologicalSpace Y] [T2Space Y]

/-- **Framed Lagrangians give the same ranks**: the Lagrangians may be taken in any model of the
twisted character variety, with any spin structures, and as the classes of the representations that
extend over the compression bodies. -/
theorem hasFramedFloerRank_iff_framedLagrangians (i : ℤ) (N : ℕ) : HasFramedFloerRank k Y i N ↔
    (∃ (g : ℕ) (U₀ U₁ : Set Y) (h : Manifold3.IsHeegaardSplitting g U₀ U₁) (L : FramedLagrangians h)
      (K : CochainComplex.Plus (L.intersection.Sheaf (ModuleCat.{0} k))),
      FurtherTheory.LagrangianFloer.IsPerverseSheafOfPair k L.isIntersection K) ∧
    ∀ (g : ℕ) (U₀ U₁ : Set Y) (h : Manifold3.IsHeegaardSplitting g U₀ U₁) (L : FramedLagrangians h)
      (K : CochainComplex.Plus (L.intersection.Sheaf (ModuleCat.{0} k))),
      FurtherTheory.LagrangianFloer.IsPerverseSheafOfPair k L.isIntersection K →
        Module.rank k ((ClassicalLanglands.hypercohomology k L.intersection i).obj K) =
          (N : Cardinal) := by
  refine and_congr ⟨fun ⟨g, U₀, U₁, h, T, K, hK⟩ => ?_, fun ⟨g, U₀, U₁, h, L, K, hK⟩ => ?_⟩
    ⟨fun H g U₀ U₁ h L K hK => ?_, fun H g U₀ U₁ h T K hK => ?_⟩
  · exact ⟨g, U₀, U₁, h, .ofGenerators h T.basePoint T.generators, K,
      (T.isFramedSheaf_iff k K).1 hK⟩
  · exact ⟨g, U₀, U₁, h, .ofFramedLagrangians L, K,
      (SurfaceGenerators.isFramedSheaf_ofFramedLagrangians_iff L k K).2 hK⟩
  · exact H g U₀ U₁ h (.ofFramedLagrangians L) K
      ((SurfaceGenerators.isFramedSheaf_ofFramedLagrangians_iff L k K).2 hK)
  · exact H g U₀ U₁ h (.ofGenerators h T.basePoint T.generators) K
      ((T.isFramedSheaf_iff k K).1 hK)

/-- A manifold has at most one rank in each degree. -/
theorem hasFramedFloerRank_unique {i : ℤ} {N N' : ℕ} (h : HasFramedFloerRank k Y i N)
    (h' : HasFramedFloerRank k Y i N') : N = N' := by
  obtain ⟨⟨g, U₀, U₁, hU, T, K, hK⟩, hN⟩ := h
  exact_mod_cast (hN g U₀ U₁ hU T K hK).symm.trans (h'.2 g U₀ U₁ hU T K hK)

/-- Only compact spaces have a rank. -/
theorem not_hasFramedFloerRank_of_not_compactSpace (hY : ¬ CompactSpace Y) (i : ℤ) (N : ℕ) :
    ¬ HasFramedFloerRank k Y i N :=
  fun h => hY (by obtain ⟨g, U₀, U₁, hU, -⟩ := h.1; exact hU.compactSpace)

/-- The empty space has no rank: a splitting has a base point on its surface. -/
theorem not_hasFramedFloerRank_of_isEmpty [IsEmpty Y] (i : ℤ) (N : ℕ) :
    ¬ HasFramedFloerRank k Y i N :=
  fun h => by
    obtain ⟨g, U₀, U₁, _, T, -⟩ := h.1
    exact isEmptyElim (T.basePoint : Y)

/-- **The rank is invariant under homeomorphisms.** -/
theorem hasFramedFloerRank_of_homeomorph {Y' : Type u} [TopologicalSpace Y'] [T2Space Y']
    (e : Y ≃ₜ Y') (i : ℤ) (N : ℕ) (h : HasFramedFloerRank k Y i N) :
    HasFramedFloerRank k Y' i N := by
  rw [hasFramedFloerRank_iff_framedLagrangians] at h ⊢
  obtain ⟨⟨g, U₀, U₁, hU, L, K, hK⟩, hN⟩ := h
  refine ⟨?_, fun g U₀ U₁ hU L K hK => ?_⟩
  · obtain ⟨K', hK', -⟩ := L.exists_isPerverseSheafOfPair_transport e k hK
    exact ⟨g, _, _, hU.image e, L.transport e, K', hK'⟩
  · obtain ⟨K', hK', f⟩ := L.exists_isPerverseSheafOfPair_transport e.symm k hK
    exact (f i).some.rank_eq.trans (hN g _ _ (hU.image e.symm) (L.transport e.symm) K' hK')

/-- **One splitting is enough**: when its groups are isomorphic to those of all other splittings,
as Abouzaid and Manolescu prove, their rank is the rank of the manifold. -/
theorem hasFramedFloerRank_iff_of_invariant {g : ℕ} {U₀ U₁ : Set Y}
    {h : Manifold3.IsHeegaardSplitting g U₀ U₁} (T : SurfaceGenerators h)
    {K : CochainComplex.Plus (T.intersection.Sheaf (ModuleCat.{0} k))}
    (hK : IsFramedSheaf k T K) (i : ℤ)
    (H : ∀ (g' : ℕ) (V₀ V₁ : Set Y) (h' : Manifold3.IsHeegaardSplitting g' V₀ V₁)
      (T' : SurfaceGenerators h')
      (K' : CochainComplex.Plus (T'.intersection.Sheaf (ModuleCat.{0} k))), IsFramedSheaf k T' K' →
        Nonempty ((ClassicalLanglands.hypercohomology k T'.intersection i).obj K' ≃ₗ[k]
          (ClassicalLanglands.hypercohomology k T.intersection i).obj K)) (N : ℕ) :
    HasFramedFloerRank k Y i N ↔
      Module.rank k ((ClassicalLanglands.hypercohomology k T.intersection i).obj K) =
        (N : Cardinal) :=
  ⟨fun h' => h'.2 g U₀ U₁ h T K hK, fun hN => ⟨⟨g, U₀, U₁, h, T, K, hK⟩,
    fun g' V₀ V₁ h' T' K' hK' => (H g' V₀ V₁ h' T' K' hK').some.rank_eq.trans hN⟩⟩

/-- The three-sphere. -/
abbrev sphereThree : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- **The three-sphere has rank one in degree zero and rank zero in the others**, over `ℤ` and every
other domain: its only representation is trivial. -/
theorem hasFramedFloerRank_sphereThree (i : ℤ) :
    HasFramedFloerRank k sphereThree i (if i = 0 then 1 else 0) := by
  have : SimplyConnectedSpace sphereThree :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  rw [hasFramedFloerRank_iff_framedLagrangians]
  refine ⟨?_, fun g U₀ U₁ h L K hK => ?_⟩
  · obtain ⟨U₀, U₁, h⟩ := Manifold3.exists_isHeegaardSplitting_sphere 0
    obtain ⟨μ⟩ := nonempty_splittingMarking h
    let L := FramedLagrangians.ofMarking h μ
    obtain ⟨A, m, hm, hm', hf, h₀, h₁⟩ :=
      FurtherTheory.LagrangianFloer.exists_explicitPair h _ L.generators
    obtain ⟨j, hj, -, hK⟩ := L.exists_isPerverseSheafOfPair_explicit_iff hm hm' hf h₀ h₁
    have : Subsingleton A.ambient := hm.isEmbedding.injective.subsingleton
    have := L.nonempty_intersection
    obtain ⟨K, hK'⟩ :=
      FurtherTheory.LagrangianFloer.exists_isPerverseSheafOfPair_of_subsingleton k hj
    exact ⟨0, U₀, U₁, h, L, K, (hK k K).2 hK'⟩
  · obtain ⟨⟨e⟩, he⟩ := L.hypercohomology_of_subsingleton hK
    split_ifs with hi
    · rw [hi, e.rank_eq, CommSemiring.rank_self, Nat.cast_one]
    · have := he i hi
      rw [rank_subsingleton', Nat.cast_zero]

/-- The three-sphere has no other ranks. -/
theorem hasFramedFloerRank_sphereThree_iff (i : ℤ) (N : ℕ) :
    HasFramedFloerRank k sphereThree i N ↔ N = if i = 0 then 1 else 0 :=
  ⟨fun h => hasFramedFloerRank_unique h (hasFramedFloerRank_sphereThree i),
    fun h => h ▸ hasFramedFloerRank_sphereThree i⟩

end Domain

variable {k : Type} [Field k] {Y : Type u} [TopologicalSpace Y] [T2Space Y]

/-- Over a field the rank is that of the perverse sheaves of marked splittings: in these the
Lagrangians lie in the vector space of tuples of matrices, and volume forms given by words take the
place of the spin structures. -/
theorem hasFramedFloerRank_iff_splittingMarking (i : ℤ) (N : ℕ) :
    HasFramedFloerRank k Y i N ↔
      (∃ (g : ℕ) (U₀ U₁ : Set Y), Manifold3.IsHeegaardSplitting g U₀ U₁ ∧
        ∃ (μ : SplittingMarking g U₀ U₁)
          (K : CochainComplex.Plus (μ.framedPair.intersection.Sheaf (ModuleCat.{0} k))),
          IsPerverseSheafOfPair μ.framedPair k K) ∧
      ∀ (g : ℕ) (U₀ U₁ : Set Y), Manifold3.IsHeegaardSplitting g U₀ U₁ →
        ∀ (μ : SplittingMarking g U₀ U₁)
          (K : CochainComplex.Plus (μ.framedPair.intersection.Sheaf (ModuleCat.{0} k))),
          IsPerverseSheafOfPair μ.framedPair k K → Module.rank k
            ((ClassicalLanglands.hypercohomology k μ.framedPair.intersection i).obj K) =
              (N : Cardinal) :=
  (hasFramedFloerRank_iff_framedLagrangians i N).trans <| and_congr
    (exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
      ⟨fun ⟨h, H⟩ => ⟨h, (FramedLagrangians.exists_isPerverseSheafOfPair_iff h k).1 H⟩,
        fun ⟨h, H⟩ => ⟨h, (FramedLagrangians.exists_isPerverseSheafOfPair_iff h k).2 H⟩⟩)
    (forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun h =>
      FramedLagrangians.forall_rank_hypercohomology_eq_iff h k i N)

/-- The product of the two-sphere and the circle. -/
abbrev sphereCircle : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle

/-- **The product of the two-sphere and the circle has rank one in the degrees zero and minus three
and rank zero in all others**: the framed Lagrangians meet in a copy of `SL₂(ℂ)`, whose cohomology
is shifted by three.  So the rank is no count of characters, of which there are infinitely many. -/
theorem hasFramedFloerRank_sphereCircle (i : ℤ) :
    HasFramedFloerRank k sphereCircle i (if i = 0 ∨ i = -3 then 1 else 0) :=
  FurtherTheory.SkeinFloer.hasFramedFloerRank_sphereCircle k i

/-- **No complex in the degrees above minus three is a framed perverse sheaf** of the product of the
two-sphere and the circle, so the constant sheaf on its representation variety is none. -/
theorem not_isFramedSheaf_sphereCircle {g : ℕ} {U₀ U₁ : Set sphereCircle}
    {h : Manifold3.IsHeegaardSplitting g U₀ U₁} (T : SurfaceGenerators h)
    (K : CochainComplex.Plus (T.intersection.Sheaf (ModuleCat.{0} k))) [K.obj.IsStrictlyGE (-2)] :
    ¬ IsFramedSheaf k T K := fun hK => by
  have h1 := (hasFramedFloerRank_sphereCircle (k := k) (-3)).2 g U₀ U₁ h T K hK
  have := ModuleCat.subsingleton_of_isZero
    (ClassicalLanglands.isZero_hypercohomology k T.intersection K (-2) (-3) (by norm_num))
  rw [rank_subsingleton'] at h1
  simp at h1

section LensSpace

open scoped LaurentPolynomial
open Metric Manifold3

variable (k : Type) [Field k] [CharZero k] {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {p : ℕ} {q : ℤ}
  {π : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → M}

omit [T2Space M] in
/-- The fundamental groups of a lens space are finite and cyclic. -/
theorem isCyclic_fundamentalGroup_lensSpace (hπ : IsLensSpaceProjection (𝓡 3) p q π) (hp : 0 < p)
    (y : M) : IsCyclic (FundamentalGroup M y) ∧ Finite (FundamentalGroup M y) :=
  have : NeZero p := ⟨hp.ne'⟩
  (hπ.nonempty_fundamentalGroup_mulEquiv hp y).elim fun e =>
    ⟨isCyclic_of_surjective e.symm e.symm.surjective, Finite.of_equiv _ e.symm.toEquiv⟩

/-- **The lens space `L(p, q)` has rank `⌊p/2⌋ + 1` in degree zero, rank `⌊(p - 1)/2⌋` in degree
minus two and rank zero in all others**: every character gives a class in degree zero, and those of
the representations with values other than `±1` have a two-dimensional orbit. -/
theorem hasFramedFloerRank_lensSpace (hπ : IsLensSpaceProjection (𝓡 3) p q π) (hp : 0 < p)
    (i : ℤ) : HasFramedFloerRank k M i
      (if i = 0 then p / 2 + 1 else if i = -2 then (p - 1) / 2 else 0) := by
  have := ComplexSphere.simplyConnectedSpace
  have := hπ.2.1.pathConnectedSpace hπ.continuous
  obtain ⟨y⟩ := (inferInstance : Nonempty M)
  obtain ⟨_, _⟩ := isCyclic_fundamentalGroup_lensSpace hπ hp y
  rw [← hπ.card_fundamentalGroup hp y,
    ← FurtherTheory.SkeinFloer.ncard_degreeCharacters_of_isCyclic]
  refine FurtherTheory.SkeinFloer.hasFramedFloerRank_of_rigid k
    ⟨1, _, _, hπ.isHeegaardSplitting hp, nonempty_splittingMarking (hπ.isHeegaardSplitting hp)⟩
    (fun z => ?_) y i
  obtain ⟨_, _⟩ := isCyclic_fundamentalGroup_lensSpace hπ hp z
  exact FurtherTheory.SkeinFloer.rigid_of_isCyclic _

/-- `L(p, -q)` is `L(p, q)` with the opposite orientation: both have the same ranks, so the
orientation is not seen. -/
theorem hasFramedFloerRank_lensSpace_neg_iff {M' : Type u} [TopologicalSpace M'] [T2Space M']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
    {π' : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → M'} (hπ : IsLensSpaceProjection (𝓡 3) p q π)
    (hπ' : IsLensSpaceProjection (𝓡 3) p (-q) π') (hp : 0 < p) (i : ℤ) (N : ℕ) :
    HasFramedFloerRank k M i N ↔ HasFramedFloerRank k M' i N :=
  ⟨fun hN => hasFramedFloerRank_unique (hasFramedFloerRank_lensSpace k hπ hp i) hN ▸
      hasFramedFloerRank_lensSpace k hπ' hp i,
    fun hN => hasFramedFloerRank_unique (hasFramedFloerRank_lensSpace k hπ' hp i) hN ▸
      hasFramedFloerRank_lensSpace k hπ hp i⟩

/-- With its sides exchanged a splitting of `L(p, q)` again has standard generators, and its framed
perverse sheaves give the same rank in degree zero. -/
theorem rank_hypercohomology_lensSpace_swap (hπ : IsLensSpaceProjection (𝓡 3) p q π) (hp : 0 < p)
    {g : ℕ} {U₀ U₁ : Set M} (h : IsHeegaardSplitting g U₀ U₁) :
    Nonempty (SurfaceGenerators h.symm) ∧ ∀ (T : SurfaceGenerators h.symm)
      (K : CochainComplex.Plus (T.intersection.Sheaf (ModuleCat.{0} k))), IsFramedSheaf k T K →
        Module.rank k ((ClassicalLanglands.hypercohomology k T.intersection 0).obj K) =
          ((p / 2 + 1 : ℕ) : Cardinal) :=
  ⟨(nonempty_splittingMarking h.symm).map (SurfaceGenerators.ofMarking h.symm),
    (hasFramedFloerRank_lensSpace k hπ hp 0).2 g U₁ U₀ h.symm⟩

/-- `L(4, q)` has rank three in degree zero, so neither one nor two. -/
theorem not_hasFramedFloerRank_lensSpace_four (hπ : IsLensSpaceProjection (𝓡 3) 4 q π) :
    ¬ HasFramedFloerRank k M 0 1 ∧ ¬ HasFramedFloerRank k M 0 2 := by
  constructor <;> intro h' <;>
    · have := hasFramedFloerRank_unique h' (hasFramedFloerRank_lensSpace k hπ (by norm_num) 0)
      norm_num at this

end LensSpace

section Characters

open CharacterVariety Manifold3

variable (k : Type) [Field k] [CharZero k] {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {g : ℕ} {U₀ U₁ : Set M}

omit [IsManifold (𝓡 3) ∞ M] in
/-- **An integral homology sphere with finite and reduced character scheme** has the number of
characters as its rank in degree zero, one less in degree minus three and rank zero in all others.
For the Brieskorn sphere `Σ(p, q, r)` these are the values of the source, as it has
`(p - 1)(q - 1)(r - 1)/4` irreducible characters. -/
theorem hasFramedFloerRank_homologySphere [CompactSpace M] (h : IsHeegaardSplitting g U₀ U₁)
    (hM : AlgebraicTopology.HasHomologyOfSphere ℤ 3 M) (x : M)
    [Finite (CharRing ℂ (FundamentalGroup M x) →ₐ[ℂ] ℂ)]
    [IsReduced (CharRing ℂ (FundamentalGroup M x))] (i : ℤ) :
    HasFramedFloerRank k M i
      (if i = 0 then (characterSet (FundamentalGroup M x)).ncard
        else if i = -3 then (characterSet (FundamentalGroup M x)).ncard - 1 else 0) := by
  obtain ⟨_, hperf⟩ := isPerfect_fundamentalGroup_of_hasHomologyOfSphere (by norm_num) hM
  have := hperf x
  have := ChartedSpace.fundamentalGroup_fg (EuclideanSpace ℝ (Fin 3)) M x
  have hreg := regular_of_isPerfect (H := FundamentalGroup M x)
  have : Group.IsPerfect (Abelianization (FundamentalGroup M x)) :=
    Group.IsPerfect.ofSurjective (QuotientGroup.mk'_surjective (commutator (FundamentalGroup M x)))
  have hrank := FurtherTheory.SkeinFloer.hasFramedFloerRank_of_rigid k
    ⟨g, U₀, U₁, h, nonempty_splittingMarking h⟩ (fun y => by
      obtain ⟨hd, hrig, hf, -⟩ := regular_comp_mulEquiv
        (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected y x) hreg.1 hreg.2
      exact ⟨hd, hrig, hf⟩) x i
  rw [FurtherTheory.SkeinFloer.ncard_degreeCharacters_of_abelianization hreg.1,
    Nat.card_of_subsingleton 1] at hrank
  generalize (characterSet (FundamentalGroup M x)).ncard = N at hrank ⊢
  convert hrank using 1
  split_ifs <;> omega

/-- **The surgery `p / q` on the figure-eight knot**, with `p ≠ 0` and `|p| ≠ 4 |q|`, has rank
`d + 1 + ⌊|p|/2⌋` in degree zero, as Neithalath computes for the number `d` of its irreducible
characters; in degree minus two the rank is `⌊(|p| - 1)/2⌋`, in degree minus three it is `d`. -/
theorem hasFramedFloerRank_figureEight {p q : ℤ} (hpq : IsCoprime p q) (hp : p ≠ 0)
    (h4 : |p| ≠ 4 * |q|) {T : Knot.Tube Knot.figureEight.toSphere} (hT : T.IsZeroFramed)
    {oM : Manifold.Orientation (𝓡 3) M}
    (hM : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![p] ![q] oM)
    (h : IsHeegaardSplitting g U₀ U₁) {d : ℕ} (hd : Skein.figureEightFillingCount p q = d) (i : ℤ) :
    HasFramedFloerRank k M i
      (if i = 0 then d + 1 + p.natAbs / 2 else if i = -2 then (p.natAbs - 1) / 2
        else if i = -3 then d else 0) := by
  have := hM.pathConnectedSpace_of_sphere
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  have hfr := T.isZeroFramed_iff_forall_hasFraming_zero.1 hT 0
  obtain ⟨e⟩ := hM.nonempty_abelianization_mulEquiv_zmod hfr x
  have hcard : Nat.card (Abelianization (FundamentalGroup M x)) = p.natAbs := by
    rw [hM.card_abelianization hfr x, mul_zero, add_zero]
    rfl
  have : Finite (Abelianization (FundamentalGroup M x)) :=
    Nat.finite_of_card_ne_zero (hcard ▸ Int.natAbs_ne_zero.2 hp)
  have : IsCyclic (Abelianization (FundamentalGroup M x)) :=
    isCyclic_of_surjective e.symm e.symm.surjective
  have hreg := fun y => FigureEight.regular_surgery hpq hp h4 T hT oM hM y
  obtain ⟨-, hN, -⟩ := Skein.figureEightFilling_characters_of_abs_ne hpq hp h4 T hT oM hM x
  have hrank := FurtherTheory.SkeinFloer.hasFramedFloerRank_of_rigid k
    ⟨g, U₀, U₁, h, nonempty_splittingMarking h⟩
    (fun y => ⟨(hreg y).2.2.1, (hreg y).2.2.2.2, (hreg y).2.1⟩) x i
  have hN' : (characterSet (FundamentalGroup M x)).ncard = d + 1 + p.natAbs / 2 := by
    have hfloor : ⌊(|p| : ℚ) / 2⌋ = (p.natAbs / 2 : ℕ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]
      exact_mod_cast Rat.floor_intCast_div_natCast p.natAbs 2
    rw [hd, hfloor] at hN
    exact_mod_cast hN
  rw [FurtherTheory.SkeinFloer.ncard_degreeCharacters_of_abelianization (hreg x).2.2.1, hcard,
    hN'] at hrank
  convert hrank using 1
  split_ifs <;> omega

/-- The surgeries `1` and `-1` on the figure-eight knot give the Brieskorn sphere `Σ(2, 3, 7)`, with
both orientations.  It has `(2 - 1)(3 - 1)(7 - 1)/4 = 3` irreducible characters and the ranks of the
source: four in degree zero and three in degree minus three. -/
theorem hasFramedFloerRank_figureEight_one {q : ℤ} (hq : q = 1 ∨ q = -1)
    {T : Knot.Tube Knot.figureEight.toSphere} (hT : T.IsZeroFramed)
    {oM : Manifold.Orientation (𝓡 3) M}
    (hM : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![1] ![q] oM)
    (h : IsHeegaardSplitting g U₀ U₁) (i : ℤ) :
    HasFramedFloerRank k M i (if i = 0 then 4 else if i = -3 then 3 else 0) := by
  have hd : Skein.figureEightFillingCount 1 q = (3 : ℕ) := by
    rcases hq with rfl | rfl <;> norm_num [Skein.figureEightFillingCount]
  convert hasFramedFloerRank_figureEight k isCoprime_one_left one_ne_zero
    (by rcases hq with rfl | rfl <;> norm_num) hT hM h hd i using 1
  split_ifs <;> simp_all

end Characters

end FarTopology.SkeinFloer

end
