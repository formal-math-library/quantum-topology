import Canon.Topology.Knot.FiniteType.Discriminant.ChordDiagram
import Canon.Algebra.Homology.SpectralSequence.Basic
import Canon.Algebra.Homology.Kunneth
import Canon.AlgebraicTopology.Homology.BorelMoore
import Canon.CategoryTheory.Abelian.ResolutionDeformation
import Canon.CategoryTheory.Triangulated.SpectralObject.SpectralSequence
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.HomotopyCategory.HomologicalFunctor
import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
import Mathlib.Algebra.Homology.HomotopyCategory.SpectralObject
import Mathlib.CategoryTheory.Limits.MonoCoprod
import Mathlib.MeasureTheory.Measure.FiniteMeasure

noncomputable section
open CategoryTheory Limits AlgebraicTopology MeasureTheory Filter
open scoped NNReal

namespace ComplexShape

/-- The affine embedding `(p, q) ↦ (-p, N - q - 1)` of the shape `up' a` into `up' b`, `a + b = 0`
(the translate of `embeddingUp'Neg` by `(0, N - 1)`): the renaming `E_r^{p,q} = E^r_{-p, N-q-1}`
between the homological and cohomological indexings (an involution, so it also renames back).
See more: cdm-vassiliev-book, §15.3.3, unnumbered.
Catalogue: qt-con-vassiliev-spectral-sequence. -/
def embeddingUp'Affine (N : ℤ) (a b : ℤ × ℤ) (h : a + b = 0) : (up' a).Embedding (up' b) where
  f x := (0, N - 1) - x
  injective_f := sub_right_injective
  rel {i j} hij := by
    change (0, N - 1) - i + b = (0, N - 1) - j
    rw [← (show i + a = j from hij), eq_neg_of_add_eq_zero_right h]
    abel

/-- The renaming embedding reflects the relation of the shapes.
See more: cdm-vassiliev-book, §15.3.3, unnumbered.
Catalogue: qt-con-vassiliev-spectral-sequence. -/
instance (N : ℤ) (a b : ℤ × ℤ) (h : a + b = 0) : (embeddingUp'Affine N a b h).IsRelIff where
  rel' i j hij := by
    change i + a = j
    have hij' : (0, N - 1) - i + b = (0, N - 1) - j := hij
    rw [eq_neg_of_add_eq_zero_right h] at hij'
    rw [← sub_eq_zero] at hij' ⊢
    rw [← neg_eq_zero, ← hij']
    abel

/-- `(up' b).prev ((0, N - 1) - j) = (0, N - 1) - (up' a).prev j` for `a + b = 0`, and likewise
for `next`.
See more: cdm-vassiliev-book, §15.3.3, unnumbered.
Catalogue: qt-con-vassiliev-spectral-sequence. -/
theorem embeddingUp'Affine_prev_next (N : ℤ) (a b : ℤ × ℤ) (h : a + b = 0) (j : ℤ × ℤ) :
    (up' b).prev ((0, N - 1) - j) = (0, N - 1) - (up' a).prev j ∧
      (up' b).next ((0, N - 1) - j) = (0, N - 1) - (up' a).next j := by
  rw [prev_eq' (up' a) (show (up' a).Rel (j - a) j from sub_add_cancel j a),
    next_eq' (up' a) (show (up' a).Rel j (j + a) from rfl),
    prev_eq' (up' b)
      (show (up' b).Rel ((0, N - 1) - j - b) ((0, N - 1) - j) from sub_add_cancel _ b),
    next_eq' (up' b) (show (up' b).Rel ((0, N - 1) - j) ((0, N - 1) - j + b) from rfl),
    eq_neg_of_add_eq_zero_right h]
  constructor <;> abel

end ComplexShape

namespace FilteredDiscriminant
variable {V : Type} [TopologicalSpace V] (D : FilteredDiscriminant V) (R : Type) [CommRing R]

/-- The stratum `Σ_p ∖ Σ_{p-1}`, `Σ_{-1} = ∅`: the points of `Σ_p` in no earlier `Σ_i`; its
one-point compactification is `Σ_p^• / Σ_{p-1}^•`.
See more: cdm-vassiliev-book, §15.3.3, unnumbered.
Catalogue: qt-con-vassiliev-spectral-sequence. -/
def stratum (p : ℕ) : Set V := {x | x ∈ D.filt p ∧ ∀ i < p, x ∉ D.filt i}

/-- The inclusion `Σ_p^• → Σ^•`, continuous since `Σ_p` is closed (the inclusion is proper).
See more: cdm-vassiliev-book, §15.3.3, unnumbered.
Catalogue: qt-con-vassiliev-spectral-sequence. -/
def inclusionHom (p : ℕ) : TopCat.of (OnePoint (D.filt p)) ⟶ TopCat.of (OnePoint D.carrier) :=
  have hP : IsProperMap (Set.inclusion (D.filt_subset p)) :=
    isProperMap_of_comp_of_inj (continuous_inclusion _) continuous_subtype_val
      (D.isClosed_filt p).isProperMap_subtypeVal Subtype.val_injective
  TopCat.ofHom ⟨OnePoint.map (Set.inclusion (D.filt_subset p)),
    OnePoint.continuous_map hP.continuous
      ((hasBasis_coclosedCompact.tendsto_iff hasBasis_coclosedCompact).2 fun _ hK =>
        ⟨_, ⟨hK.1.preimage hP.continuous, hP.isCompact_preimage hK.2⟩, fun _ hx => hx⟩)⟩

/-- `Σ_{p-1}^• ⊆ Σ^•`: the basepoint with the points of the `Σ_i`, `i < p` (so `Σ_{-1}^• = {∞}`).
Since `Σ_{p-1}` is closed in `Σ`, this subspace is the one-point compactification of `Σ_{p-1}`.
See more: cdm-vassiliev-book, §15.3.3, unnumbered.
Catalogue: qt-con-vassiliev-spectral-sequence. -/
def compactBelow (p : ℕ) : Set (OnePoint D.carrier) :=
  insert OnePoint.infty ((↑) '' {x : D.carrier | ∃ i, i < p ∧ x.1 ∈ D.filt i})

/-- The relative homology `H_n(Σ_p^•, Σ_{p-1}^•; R)` of the pair in `Σ^•`.
See more: cdm-vassiliev-book, §15.3.3, unnumbered.
Catalogue: qt-con-vassiliev-spectral-sequence. -/
def relHomology (p n : ℕ) : ModuleCat R :=
  TopCat.relativeHomology R (TopCat.of (D.compactBelow (p + 1)))
    (Subtype.val ⁻¹' D.compactBelow p) n

/-- The short exact sequence `0 → C_•(Σ_{p-1}^•) → C_•(Σ_p^•) → C_•(Σ_p^•, Σ_{p-1}^•) → 0` of
singular chains of the pair.
See more: cdm-vassiliev-book, §15.3.3, unnumbered.
Catalogue: qt-con-vassiliev-spectral-sequence. -/
def pairShortComplex (p : ℕ) : ShortComplex (ChainComplex (ModuleCat.{0} R) ℕ) :=
  ShortComplex.mk _ _ (cokernel.condition
    (((singularChainComplexFunctor (ModuleCat.{0} R)).obj (.of R R)).map
      (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
        TopCat.of ↥(Subtype.val ⁻¹' D.compactBelow p : Set (D.compactBelow (p + 1))) ⟶
          TopCat.of (D.compactBelow (p + 1)))))

open Simplicial in
/-- The connecting map `∂ : H_{m+1}(Σ_{p+1}^•, Σ_p^•) → H_m(Σ_p^•, Σ_{p-1}^•)` of the triple
`(Σ_{p+1}^•, Σ_p^•, Σ_{p-1}^•)`: the connecting map of the pair `(Σ_{p+1}^•, Σ_p^•)`, then the map
`H_m(Σ_p^•) → H_m(Σ_p^•, Σ_{p-1}^•)`. The sequence of chains of a pair is short exact: singular
chains of an injective map are a monomorphism (a coproduct inclusion), and the relative chains are
its cokernel.
See more: cdm-vassiliev-book, §15.3.3, unnumbered.
Catalogue: qt-con-vassiliev-spectral-sequence. -/
def tripleδ (p m : ℕ) : D.relHomology R (p + 1) (m + 1) ⟶ D.relHomology R p m :=
  have hS : ∀ q : ℕ, (D.pairShortComplex R q).ShortExact := fun q => by
    have hmono : Mono (D.pairShortComplex R q).f := by
      refine HomologicalComplex.mono_of_mono_f _ fun n => ?_
      let X := TopCat.of ↥(Subtype.val ⁻¹' D.compactBelow q : Set (D.compactBelow (q + 1)))
      let Y := TopCat.of (D.compactBelow (q + 1))
      let f : X ⟶ Y := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
      have hι : Function.Injective ((TopCat.toSSet.map f).app (Opposite.op ⦋n⦌)) := by
        have hf : Function.Injective f := fun _ _ h => Subtype.ext h
        intro a b h
        apply (X.toSSetObjEquiv _).injective
        refine ContinuousMap.ext fun t => hf ?_
        exact congrArg (fun s => (Y.toSSetObjEquiv _ s) t) h
      have hm := MonoCoprod.mono_of_injective
        (fun _ : (TopCat.toSSet.obj Y) _⦋n⦌ => ModuleCat.of R R) _ hι
        ((TopCat.toSSet.obj Y).chainComplexXCofan _ n)
        ((TopCat.toSSet.obj X).chainComplexXCofan _ n)
        ((TopCat.toSSet.obj Y).isColimitChainComplexXCofan _ n)
        ((TopCat.toSSet.obj X).isColimitChainComplexXCofan _ n)
      have e : (((singularChainComplexFunctor (ModuleCat.{0} R)).obj (.of R R)).map f).f n =
          Cofan.IsColimit.desc ((TopCat.toSSet.obj X).isColimitChainComplexXCofan _ n)
            (fun i => ((TopCat.toSSet.obj Y).chainComplexXCofan (ModuleCat.of R R) n).inj
              ((TopCat.toSSet.map f).app (Opposite.op ⦋n⦌) i)) :=
        SSet.chainComplex_hom_ext (X := TopCat.toSSet.obj X) (R := ModuleCat.of R R) (n := n)
          fun x => by erw [SSet.ι_chainComplexMap_f]
      exact e ▸ hm
    have : Epi (D.pairShortComplex R q).g := coequalizer.π_epi
    exact ⟨ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)⟩
  (hS (p + 1)).δ (m + 1) m rfl ≫
    HomologicalComplex.homologyMap
      (((singularChainComplexFunctor (ModuleCat.{0} R)).obj (.of R R)).map
        (TopCat.ofHom ⟨fun x => ⟨x.1.1, x.2⟩, by fun_prop⟩ :
          TopCat.of ↥(Subtype.val ⁻¹' D.compactBelow (p + 1) :
            Set (D.compactBelow (p + 1 + 1))) ⟶
            TopCat.of (D.compactBelow (p + 1))) ≫ (D.pairShortComplex R p).g) m

/-- The filtration `F_p H̃_n(Σ^•)`: the image of `H_n(Σ_p^•) → H_n(Σ^•) → H_n(Σ^•, ∞)`.
See more: cdm-vassiliev-book, §15.3.3, unnumbered.
Catalogue: qt-con-vassiliev-spectral-sequence. -/
def homologyFiltration (n p : ℕ) :
    Submodule R (TopCat.borelMooreHomology R (TopCat.of D.carrier) n) :=
  LinearMap.range (HomologicalComplex.homologyMap
    (((singularChainComplexFunctor (ModuleCat.{0} R)).obj (.of R R)).map (D.inclusionHom p) ≫
      cokernel.π (((singularChainComplexFunctor (ModuleCat.{0} R)).obj (.of R R)).map
        (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
          TopCat.of ({OnePoint.infty} : Set (OnePoint D.carrier)) ⟶
            TopCat.of (OnePoint D.carrier)))) n).hom

/-- The subspaces `Σ_{k-1}^• = compactBelow k` of `Σ^•` (`Σ_{-1}^• = {∞}`), `k : ℕ`, with their
inclusions.
See more: cdm-vassiliev-book, §15.3.3, unnumbered.
Catalogue: qt-con-vassiliev-spectral-sequence. -/
def compactBelowFunctor : ℕ ⥤ TopCat.{0} where
  obj k := TopCat.of (D.compactBelow k)
  map {_ _} f := TopCat.ofHom ⟨Set.inclusion (by
    have := leOfHom f; unfold compactBelow; gcongr), continuous_inclusion _⟩

/-- The filtered chain complex of `Σ^•`: `p ↦ C_•(Σ_p^•, ∞; R)` (singular chains of
`compactBelow (p + 1)` modulo those of `∞`), reindexed cohomologically (`C^{-n} = C_n`, along
`ComplexShape.embeddingDownNat`), with the maps induced by the inclusions. For `p < 0` the term is
`C_•({∞}, ∞) = 0` (a zero object).
See more: cdm-vassiliev-book, §15.3.3, unnumbered.
Catalogue: qt-con-vassiliev-spectral-sequence. -/
def filteredChains : ℤ ⥤ CochainComplex (ModuleCat.{0} R) ℤ :=
  Monotone.functor (f := fun p : ℤ => (p + 1).toNat) (fun _ _ h => by dsimp; omega) ⋙
    cokernel (Functor.whiskerRight
      ({ app := fun k => D.compactBelowFunctor.map (homOfLE (Nat.zero_le k))
         naturality := fun _ _ f => (Category.id_comp _).trans
          (D.compactBelowFunctor.map_comp _ f) } :
        (Functor.const ℕ).obj (D.compactBelowFunctor.obj 0) ⟶ D.compactBelowFunctor)
      ((singularChainComplexFunctor (ModuleCat.{0} R)).obj (.of R R))) ⋙
    ComplexShape.embeddingDownNat.extendFunctor _

/-- Vassiliev's spectral sequence of the filtration `Σ_0 ⊆ Σ_1 ⊆ ⋯ ⊆ Σ` (homological form): the
spectral sequence of the filtered complex `filteredChains`, pages `E^r_{p,q}`, `r ≥ 1`, with every
`d^r` of bidegree `(-r, r - 1)`; `E¹_{p,q} = H_{p+q}(cone(C(Σ_{p-1}^•, ∞) → C(Σ_p^•, ∞)))`, which is
`H_{p+q}(Σ_p^•, Σ_{p-1}^•)`, and `d¹` is the connecting map of the triple. For `Σ_k = Σ` it
converges to `H̃_*(Σ^•)` with `E^∞_{p,q} ≅ F_p H̃_{p+q}(Σ^•) / F_{p-1} H̃_{p+q}(Σ^•)`. The
cohomological form is the renaming `E_r^{p,q} = E^r_{-p, N-q-1}`, `N` the ambient dimension
(`vassilievSpectralSequence`).
See more: cdm-vassiliev-book, §15.3.3, unnumbered.
Catalogue: qt-con-vassiliev-spectral-sequence. -/
def spectralSequence : HomologicalSpectralSequence (ModuleCat.{0} R) 1 :=
  ((HomotopyCategory.spectralObjectMappingCone (ModuleCat.{0} R)).precomp
    (D.filteredChains R)).spectralSequence
    (HomotopyCategory.homologyFunctor (ModuleCat.{0} R) (ComplexShape.up ℤ) 0)

/-- The cohomological Vassiliev spectral sequence of the filtration, for an ambient dimension `N`:
`E_r^{p,q} = E^r_{-p, N-q-1}` of `spectralSequence`, each page restricted along
`ComplexShape.embeddingUp'Affine`, with the same differentials (now of bidegree `(r, 1 - r)`) and
the same `H(E_r) ≅ E_{r+1}`; so `E_1^{p,q} = H_{N-(p+q+1)}(Σ_{-p}^•, Σ_{-p-1}^•)`.
See more: cdm-vassiliev-book, §15.3.3, unnumbered.
Catalogue: qt-con-vassiliev-spectral-sequence. -/
def vassilievSpectralSequence (N : ℤ) : CohomologicalSpectralSequence (ModuleCat.{0} R) 1 where
  page r hr := ((D.spectralSequence R).page r hr).restriction
    (ComplexShape.embeddingUp'Affine N _ _
      (Prod.ext (add_neg_cancel r) ((sub_add_sub_cancel 1 r 1).trans (sub_self 1))))
  iso r r' pq hrr' hr :=
    ((D.spectralSequence R).page r hr).restrictionHomologyIso
      (ComplexShape.embeddingUp'Affine N _ _
        (Prod.ext (add_neg_cancel r) ((sub_add_sub_cancel 1 r 1).trans (sub_self 1))))
      _ pq _ rfl rfl rfl rfl rfl
      (ComplexShape.embeddingUp'Affine_prev_next N _ _
        (Prod.ext (add_neg_cancel r) ((sub_add_sub_cancel 1 r 1).trans (sub_self 1))) pq).1
      (ComplexShape.embeddingUp'Affine_prev_next N _ _
        (Prod.ext (add_neg_cancel r) ((sub_add_sub_cancel 1 r 1).trans (sub_self 1))) pq).2 ≪≫
    (D.spectralSequence R).iso r r' _ hrr' hr

/-- The decreasing filtration `F^p H̃^n(Σ^•)`: the classes of `Hⁿ(Σ^•, ∞)` represented by a cocycle
vanishing on `Σ_{p-1}^•` (equivalently, restricting to zero on `Σ_{p-1}^•`).
See more: cdm-vassiliev-book, §15.5, unnumbered (opening paragraph).
Catalogue: qt-con-the-homological-spectral-sequence-for-the-space-of-knots. -/
def cohomologyFiltration (n p : ℕ) :
    AddSubgroup ((TopCat.of D.carrier).compactlySupportedCohomology R n) :=
  (((TopCat.of (OnePoint D.carrier)).relativeCochains R (D.compactBelow p) n ⊓
    ((TopCat.of (OnePoint D.carrier)).singularCoboundary R n).ker).addSubgroupOf
      ((TopCat.of (OnePoint D.carrier)).relativeCochains R {OnePoint.infty} n ⊓
        ((TopCat.of (OnePoint D.carrier)).singularCoboundary R n).ker)).map
    (QuotientAddGroup.mk' _)

/-- The filtered cochain complex of `Σ^•`, reindexed by `p ↦ -p` so that it increases:
`p ↦ F^{-p}`, where `F^p = Hom(C_•(Σ^•, Σ_{p-1}^•), R)` (`ChainComplex.homCochainComplex`) is the
complex of cochains of `Σ^•` vanishing on `Σ_{p-1}^•` (`F^p` for `p ≤ 0` is `Hom(C_•(Σ^•, ∞), R)`);
chains are indexed by `ℤ` along `ComplexShape.embeddingDownIntGE 0`.
See more: cdm-vassiliev-book, §15.5, unnumbered (opening paragraph).
Catalogue: qt-con-the-homological-spectral-sequence-for-the-space-of-knots. -/
def filteredCochains : ℤ ⥤ CochainComplex (ModuleCat.{0} R) ℤ :=
  ({ obj := fun p => Opposite.op (-p).toNat
     map := fun f => (homOfLE (by have := leOfHom f; omega)).op } : ℤ ⥤ ℕᵒᵖ) ⋙
    (cokernel (Functor.whiskerRight
      ({ app := fun _ => TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ } :
        D.compactBelowFunctor ⟶ (Functor.const ℕ).obj (TopCat.of (OnePoint D.carrier)))
      ((singularChainComplexFunctor (ModuleCat.{0} R)).obj (.of R R) ⋙
        (ComplexShape.embeddingDownIntGE 0).extendFunctor _))).op ⋙
    { obj := fun X => ChainComplex.homCochainComplex X.unop (ModuleCat.of R R)
      map := fun f => ChainComplex.homCochainComplexPrecomp f.unop _
      map_id := fun _ => by ext; rfl
      map_comp := fun _ _ => by ext; rfl }

/-- The spectral sequence of the filtration in cohomology (the homological spectral sequence of
the space of knots, by Alexander duality): the spectral sequence of `filteredCochains`, regraded
cohomologically (`E_r^{p,q} = E^r_{-p,-q}`), with every `d_r` of bidegree `(r, 1 - r)`;
`E₁^{p,q} = H^{p+q}(F^p / F^{p+1}) ≅ H^{p+q}(Σ_p^•, Σ_{p-1}^•; R)` as `R`-modules, `d_1` the
coboundary of the triple, and for `Σ_k = Σ`,
`E_∞^{p,q} ≅ F^p H̃^{p+q}(Σ^•) / F^{p+1} H̃^{p+q}(Σ^•)`.
See more: cdm-vassiliev-book, §15.5, unnumbered (opening paragraph).
Catalogue: qt-con-the-homological-spectral-sequence-for-the-space-of-knots. -/
def cohomologySpectralSequence : CohomologicalSpectralSequence (ModuleCat.{0} R) 1 :=
  HomologicalSpectralSequence.toCohomological
    (((HomotopyCategory.spectralObjectMappingCone (ModuleCat.{0} R)).precomp
      (D.filteredCochains R)).spectralSequence
      (HomotopyCategory.homologyFunctor (ModuleCat.{0} R) (ComplexShape.up ℤ) 0))

/-- The homological spectral sequence of the space of knots in its Alexander-duality grading, for
an ambient dimension `N`: `E^r_{p,q} = E_r^{-p, N-q-1}` of `cohomologySpectralSequence`, each page
restricted along `ComplexShape.embeddingUp'Affine`, with every `d^r` of bidegree `(-r, r - 1)`; so
`E¹_{p,q} = H^{N-(p+q+1)}(Σ_{-p}^•, Σ_{-p-1}^•)`, the grading of `H_*(V ∖ Σ)`.
See more: cdm-vassiliev-book, §15.5, unnumbered (opening paragraph).
Catalogue: qt-con-the-homological-spectral-sequence-for-the-space-of-knots. -/
def homologicalSpectralSequence (N : ℤ) : HomologicalSpectralSequence (ModuleCat.{0} R) 1 where
  page r hr := ((D.cohomologySpectralSequence R).page r hr).restriction
    (ComplexShape.embeddingUp'Affine N _ _
      (Prod.ext (neg_add_cancel r) ((sub_add_sub_cancel r 1 r).trans (sub_self r))))
  iso r r' pq hrr' hr :=
    ((D.cohomologySpectralSequence R).page r hr).restrictionHomologyIso
      (ComplexShape.embeddingUp'Affine N _ _
        (Prod.ext (neg_add_cancel r) ((sub_add_sub_cancel r 1 r).trans (sub_self r))))
      _ pq _ rfl rfl rfl rfl rfl
      (ComplexShape.embeddingUp'Affine_prev_next N _ _
        (Prod.ext (neg_add_cancel r) ((sub_add_sub_cancel r 1 r).trans (sub_self r))) pq).1
      (ComplexShape.embeddingUp'Affine_prev_next N _ _
        (Prod.ext (neg_add_cancel r) ((sub_add_sub_cancel r 1 r).trans (sub_self r))) pq).2 ≪≫
    (D.cohomologySpectralSequence R).iso r r' _ hrr' hr

end FilteredDiscriminant

namespace DegenerateChordDiagram
variable (D : DegenerateChordDiagram)

/-- The open simplex `Δ_D` on the chords of `D`: the measures `∑_c τ_c δ_c` with `τ_c > 0`,
`∑ τ_c = 1`; each point remembers `D` as its support.
See more: cdm-vassiliev-book, §15.3.3, unnumbered (last sentence).
Catalogue: qt-def-diagram-complex. -/
def openSimplex : Set (FiniteMeasure (ℝ × ℝ)) :=
  {μ | ∃ τ : ℝ × ℝ → ℝ≥0, (∀ c ∈ D.chords, 0 < τ c) ∧ ∑ c ∈ D.chords, τ c = 1 ∧
    μ = ∑ c ∈ D.chords, τ c • (show FiniteMeasure (ℝ × ℝ) from ⟨Measure.dirac c, inferInstance⟩)}

/-- The diagram complex `W_p`: the points of the open simplices of the diagrams of complexity `p`,
with the weak topology; `W_p^•` is `OnePoint (diagramComplex p)`.
See more: cdm-vassiliev-book, §15.3.3, unnumbered (last sentence).
Catalogue: qt-def-diagram-complex. -/
def diagramComplex (p : ℕ) : Set (FiniteMeasure (ℝ × ℝ)) :=
  ⋃ (D : DegenerateChordDiagram) (_ : D.complexity = p), D.openSimplex

/-- The cell `[D] = Δ_D × E_D`: the open simplices of all diagrams combinatorially equivalent
to `D`.
See more: cdm-vassiliev-book, §15.4.1.
Catalogue: qt-con-cell-decomposition-of-the-diagram-complex-w-p-and-its-cellul. -/
def cell : Set (FiniteMeasure (ℝ × ℝ)) :=
  ⋃ (D' : DegenerateChordDiagram) (_ : D'.CombinatoriallyEquivalent D), D'.openSimplex

/-- The geometrically distinct vertices of `D`: the endpoints of its chords.
See more: cdm-vassiliev-book, §15.4.1.
Catalogue: qt-con-cell-decomposition-of-the-diagram-complex-w-p-and-its-cellul. -/
def vertices : Finset ℝ := D.chords.biUnion fun c => {c.1, c.2}

/-- `dim [D]`: distinct vertices plus chords minus one.
See more: cdm-vassiliev-book, §15.4.1.
Catalogue: qt-con-cell-decomposition-of-the-diagram-complex-w-p-and-its-cellul. -/
def cellDim : ℕ := D.vertices.card + D.chords.card - 1

/-- `[D'']` is a face of `[D]`: some `E` combinatorially equivalent to `D''` arises from `D` by
removing one or more chords (`∂Δ_D × E_D`) or by collapsing two adjacent distinct vertices `a < b`
to `a` (`Δ_D × ∂E_D`). A relation on cells: invariant under combinatorial equivalence.
See more: cdm-vassiliev-book, §15.4.1.
Catalogue: qt-con-cell-decomposition-of-the-diagram-complex-w-p-and-its-cellul. -/
def IsFace (D'' : DegenerateChordDiagram) : Prop :=
  ∃ E : DegenerateChordDiagram, E.CombinatoriallyEquivalent D'' ∧
    (E.chords ⊂ D.chords ∨ ∃ a ∈ D.vertices, ∃ b ∈ D.vertices, a < b ∧
      (∀ v ∈ D.vertices, ¬(a < v ∧ v < b)) ∧
      E.chords = D.chords.image fun c => (if c.1 = b then a else c.1, if c.2 = b then a else c.2))

/-- The `i`-th vertex of the closed simplex `Ē_D` of configurations `t_1 ≤ ⋯ ≤ t_k` of
`k = #vertices D` points in `[0, 1]`: `k - i` points at the left end and `i` at the right end.
See more: cdm-vassiliev-book, §15.4.1.
Catalogue: qt-con-cell-decomposition-of-the-diagram-complex-w-p-and-its-cellul. -/
def configurationVertex (k i : ℕ) : Fin k → ℝ := fun j => if (j : ℕ) < k - i then 0 else 1

open scoped Classical in
/-- The leftmost vertex of the group of the chord `c = (x, y)`: the least self-intersection vertex
in the group of `x`, or `x` itself when `x` lies in no group (a singularity vertex forming its own
one-chord group).
See more: cdm-vassiliev-book, §15.4.1.
Catalogue: qt-con-cell-decomposition-of-the-diagram-complex-w-p-and-its-cellul. -/
def groupLeftEnd (c : ℝ × ℝ) : ℝ :=
  (D.selfIntersectionVertices.filter (D.SameGroup c.1)).min.untopD c.1

/-- The source's order of the chords of `D` (the vertices of `Δ_D`): groups by their leftmost
vertex, and within a group by left endpoint, then right endpoint.
See more: cdm-vassiliev-book, §15.4.1.
Catalogue: qt-con-cell-decomposition-of-the-diagram-complex-w-p-and-its-cellul. -/
def orderedChords : List (ℝ × ℝ) :=
  ((D.chords.image fun c => toLex (D.groupLeftEnd c, toLex c)).sort (· ≤ ·)).map
    fun k => ofLex (ofLex k).2

/-- The auxiliary filtration `W_p^•(k)`: the basepoint and the cells `[D] ⊆ W_p` of diagrams with
at most `k` distinct vertices.
See more: cdm-vassiliev-book, §15.4.2, unnumbered.
Catalogue: qt-con-the-auxiliary-filtration-of-the-diagram-complex-w-p-by-numbe. -/
def auxiliaryFiltration (p k : ℕ) : Set (OnePoint (diagramComplex p)) :=
  insert OnePoint.infty (((↑) : diagramComplex p → OnePoint (diagramComplex p)) ''
    {μ | ∃ D : DegenerateChordDiagram, D.vertices.card ≤ k ∧ μ.1 ∈ D.openSimplex})

end DegenerateChordDiagram
