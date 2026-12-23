import Canon.Other.Proofs.Lemmas.Manifold.Surgery.AdaptedCores
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.EqualDegreeChains
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FieldComposition
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FlagSweepInvariant
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.NonemptyPresentation
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ShiftedSetup
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ShiftedTubeSetup
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SweepLinkingValues
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.BasePoint
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CutSpaceArcs
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CutCanonical
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CutMonomial
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.FlagSegments
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.SignRoute.AuxiliaryKnot
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.SignRoute.CutBasisSign
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.ExteriorValues
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.RTwoTorsionCut
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.RTwoTorsionMonomial

/-!
# The torsion of a surgery at the Euler structure of a charge

On a surgery presentation with a charge of the field of an Euler structure, and no even lift of
the class on a meridian, the torsion is the signed monomial of the charge times the
Alexander–Conway function over the product of the `exp (π i aⱼ) - 1`.

## Main results

* `Canon.SpatialFramedLink.IsMeridianLift.isTuraevTorsion_of_hasCharge`
-/

noncomputable section

open Set Function Filter Topology Complex
open scoped Manifold ContDiff Real
open Canon.BasedChainComplex (IsSquareZero twist ofFaces monomialEquiv mapHomologyBasis faceEquiv)
open Canon.CellularChainComplex (realAugmentation)
open Canon.FieldDegree Canon.SolidTorusCore
open Canon.Link (collarField collarRadial turnWeight)

namespace Canon

namespace SpatialFramedLink

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [CompactSpace M]
  [ConnectedSpace M] [CWComplex (univ : Set M)] [RelCWComplex.Finite (univ : Set M)]
  {T T' : SmoothTriangulation 3 M} {o : ManifoldOrientation (𝓡 3) M} {L : SpatialFramedLink}
  {U : Link} {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  {ψ : SphereThree → M} {σ : Fin L.numComponents → ℝ × ℂ → M} {δ : Fin L.numComponents → ℝ}
  {τU : Fin U.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  {Q : Fin L.numComponents ⊕ Fin U.numComponents → Finset (Fin T.numVertices)}
  {f : Fin L.numComponents ⊕ Fin U.numComponents → C(ℝ, ℂ)}
  {d : Fin L.numComponents ⊕ Fin U.numComponents → ℝ × ℝ → ℂ} {h g : M ≃ₜ M}
  {F : Fin T'.numVertices → Finset (Fin T.numVertices)}
  {cl : singularHomology 1 M →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
  {a : Fin L.numComponents → ℂ} {fA : (Fin L.numComponents → ℂ) → ℂ}

omit [CWComplex (univ : Set M)] [RelCWComplex.Finite (univ : Set M)] [CompactSpace M]
  [ConnectedSpace M] in
/-- Finitely many paths off the link are outside all narrow tubes, in space and in the surgery. -/
private theorem exists_scale_forall_ne
    (gl : L.toLink.IsSurgeryGluing o τ ψ σ) {c : ℝ} (hc : 0 < c) {ι : Type*} [Finite ι]
    (r : ι → C(unitInterval, ↥L.toLink.complement)) :
    ∃ d ∈ Ioc 0 c, (∀ b l i (q : ℝ × ℂ), ‖q.2‖ < 1 →
        σ i (tubeScale d q) ≠ ψ (toSphereThree (r b l : (EuclideanSpace ℝ (Fin 3))))) ∧
      ∀ b l R, R ≤ 1 → (r b l : (EuclideanSpace ℝ (Fin 3))) ∉ Link.thinCollar
          (fun i => τ i ∘ tubeScale d) R := by
  have hP : IsClosed (⋃ b, range fun l => ψ (toSphereThree (r b l : (EuclideanSpace ℝ (Fin 3))))) :=
    isClosed_iUnion_of_finite fun b =>
      (isCompact_range (gl.spatial.continuous.comp (r b).continuous)).isClosed
  choose ρ hρ hρP using fun i => exists_radius_notMem (f := σ i)
    (continuous_iff_continuousAt.2 fun p =>
      (gl.solid_localDiffeomorph i p).contMDiffAt.continuousAt)
    (gl.solid_periodic i) hP fun t ht => by
      obtain ⟨b, l, hl⟩ := mem_iUnion.1 ht
      exact gl.core_notMem i t ⟨_, (L.toLink.complementMap (r b l)).2, hl⟩
  obtain ⟨d, ⟨h2, h3⟩, h4⟩ :=
    ((((eventually_le_nhds hc).and
      (eventually_all.2 fun i => eventually_le_nhds (hρ i)))).filter_mono
        nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have hoff : ∀ b l i (q : ℝ × ℂ), ‖q.2‖ < 1 →
      σ i (tubeScale d q) ≠ ψ (toSphereThree (r b l : (EuclideanSpace ℝ (Fin 3)))) := fun b l i q
          hq hqe =>
    hρP i q.1 (d • q.2) (by
      rw [norm_smul, Real.norm_of_nonneg h4.le]
      nlinarith [norm_nonneg q.2, h3 i]) (mem_iUnion.2 ⟨b, l, hqe.symm⟩)
  refine ⟨d, ⟨h4, h2⟩, hoff, fun b l R hR h' => ?_⟩
  obtain ⟨i, q, hq, hqe⟩ := (gl.scale h4).exists_solid_eq_of_mem_thinCollar h'
  exact hoff b l i q (hq.trans_le hR) hqe

omit [CWComplex (univ : Set M)] [RelCWComplex.Finite (univ : Set M)] [CompactSpace M]
  [T2Space M] in
open Classical in
/-- Read off the cores, the barycentres of the simplices off them are marks in space. -/
private theorem exists_marks (hF : T.IsFlagSubdivision T' F) {C : Finset (Fin T.numVertices)}
    {A B : Finset (Fin T.numVertices) → Set M} {θ : ℝ} {χ : C(M, ℝ)} {ε : ℝ}
    (hR : T.IsShiftRegions T' C F A B θ χ ε)
    (e : ↥(L.toLink.sphereImage)ᶜ ≃ₜ ↥(T.simplex C)ᶜ) {q₀ : M}
    (hq₀ : ∀ s ∈ T.complex.faces, ¬s ⊆ C → q₀ ∉ A s ∪ B s)
    (himage : {q | 0 < T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) q} \ {q₀} ⊆
      range fun z => (e (L.toLink.complementMap z) : M)) :
    ∃ pt : {s // s ∈ T.complex.faces} → ↥(T.simplex C)ᶜ,
      (∀ s, ¬s.1 ⊆ C → (pt s : M) = T.extend (simplexBarycentre s.1)) ∧
      ∀ s, ¬s.1 ⊆ C → ∃ z, e (L.toLink.complementMap z) = pt s := by
  have : IsManifold (𝓡 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hmark : ∀ s : {s // s ∈ T.complex.faces}, ¬s.1 ⊆ C →
      T.extend (simplexBarycentre s.1) ∉ T.simplex C := fun s hs h0 =>
    hs ((T.simplexBarycentre_mem_simplex_iff s.2).1 h0)
  have : Nonempty ↥(T.simplex C)ᶜ := ⟨e (L.toLink.complementMap
    ⟨_, L.toLink.isPathConnected_complement.nonempty.some_mem⟩)⟩
  let pt : {s // s ∈ T.complex.faces} → ↥(T.simplex C)ᶜ := fun s =>
    if hs : ¬s.1 ⊆ C then ⟨_, hmark s hs⟩ else Classical.arbitrary _
  have hptv : ∀ s, ¬s.1 ⊆ C → (pt s : M) = T.extend (simplexBarycentre s.1) := fun s hs => by
    simp only [pt, dif_pos hs]
  refine ⟨pt, hptv, fun s hs => ?_⟩
  have hw0 : 0 < T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C)
      (T.extend (simplexBarycentre s.1)) := by
    rw [(SmoothTriangulation.offWeight_nonneg _ _).lt_iff_ne', ne_eq, hF.offWeight_eq_zero_iff]
    exact hmark s hs
  have h0 : T.stiefelField (T.extend (simplexBarycentre s.1)) = 0 :=
    T.stiefelField_eq_zero_of_mem_barycentres
      ⟨⟨_, T.simplexBarycentre_mem_realization s.2⟩, ⟨s.1, s.2, rfl⟩, (T.extend_apply _).symm⟩
  obtain ⟨t, ht, htC, -, htA⟩ := hR.zero_mem _ hw0 0 (left_mem_Icc.2 zero_le_one) (by
    rw [(T.mixField_spec T' _ hF.exists_linear 1).2.1, h0, smul_zero])
  have hne0 : T.extend (simplexBarycentre s.1) ≠ q₀ := fun h' =>
    hq₀ t ht htC (Or.inl (h' ▸ htA))
  obtain ⟨z, hz⟩ := himage ⟨hw0, hne0⟩
  exact ⟨z, Subtype.ext (hz.trans (hptv s hs).symm)⟩

omit [CWComplex (univ : Set M)] [RelCWComplex.Finite (univ : Set M)] [CompactSpace M]
  [ConnectedSpace M] [T2Space M] in
open Classical in
/-- On a segment between flags into the cores the value is the sweep, if the chains avoid the
barycentres and the tubes lie at weight less than a quarter. -/
private theorem neg_linkingValues_eq_sweepDegree [Nonempty M] [IsManifold (𝓡 3) 1 M]
    (hF : T.IsFlagSubdivision T' F)
    {C : Finset (Fin T.numVertices)} {e : ↥(L.toLink.sphereImage)ᶜ ≃ₜ ↥(T.simplex C)ᶜ}
    {θ : ↥(T.simplex C)ᶜ → Fin L.numComponents → ℤ}
    {W : ↥(T.simplex C)ᶜ → ↥(T.simplex C)ᶜ → Fin L.numComponents → ℤ}
    (hW : ∀ s ∈ T.complex.faces, ∀ (z w : ↥(T.simplex C)ᶜ) (γ : Path z w),
      (∀ l, (γ l : M) ∈ T.simplex s) → ∀ i, W z w i =
        -L.toLink.linkingCocycle i (Hurewicz.pathSimplex (γ.map e.symm.continuous)) +
          θ w i - θ z i)
    {Sp : Fin L.numComponents → singularChains (EuclideanSpace ℝ (Fin 3)) 2}
        {AS : Fin L.numComponents → Set (EuclideanSpace ℝ (Fin 3))}
    {Bt : Set (EuclideanSpace ℝ (Fin 3))}
    (hWs : ∀ s ∈ T.complex.faces, ∀ {z w : ↥L.toLink.complement} (p : Path z w),
      (∀ l, (e (L.toLink.complementMap (p l)) : M) ∈ T.simplex s) → ∀ i,
      (z : (EuclideanSpace ℝ (Fin 3))) ∉ AS i → (w : (EuclideanSpace ℝ (Fin 3))) ∉ AS i →
          (∀ l, (p l : (EuclideanSpace ℝ (Fin 3))) ∉ Bt) →
        sweepDegree (Sp i) (pushChain (subtypeInclusion L.toLink.complement) 1
          (SingularSimplex.toChain (Hurewicz.pathSimplex p))) =
          W (e (L.toLink.complementMap z)) (e (L.toLink.complementMap w)) i)
    (hA : ∀ z : ↥L.toLink.complement, (e (L.toLink.complementMap z) : M) ∈ T'.barycentres →
      ∀ i, (z : (EuclideanSpace ℝ (Fin 3))) ∉ AS i)
    (hB : ∀ z : ↥L.toLink.complement, 1 / 4 ≤ T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C)
      (e (L.toLink.complementMap z) : M) → (z : (EuclideanSpace ℝ (Fin 3))) ∉ Bt)
    {bf : EndingFlag (fun r s : {s // s ∈ T.complex.faces} => r.1 ⊂ s.1)
      (fun s => ¬s.1 ⊆ C) 3 → ↥(T.simplex C)ᶜ}
    (hbf : ∀ f, (bf f : M) = T'.extend (simplexBarycentre (EndingFlag.simplexOf F f)))
    {r s : EndingFlag (fun r s : {s // s ∈ T.complex.faces} => r.1 ⊂ s.1) (fun s => ¬s.1 ⊆ C) 3}
    (hrs : EndingFlag.incidence r s ≠ 0) {γ : SingularSimplex ↥L.toLink.complement 1}
    (hγ : ∀ x, (e (L.toLink.complementMap (γ x)) : M) =
      T'.extend (x.1 0 • simplexBarycentre (EndingFlag.simplexOf F r) +
        x.1 1 • simplexBarycentre (EndingFlag.simplexOf F s))) (i : Fin L.numComponents) :
    -W (bf s) (bf r) i = FieldDegree.sweepDegree (Sp i)
      (SingularSimplex.toChain ((subtypeInclusion L.toLink.complement).comp γ)) := by
  obtain ⟨p, hp, hpl⟩ := Hurewicz.exists_path_pathSimplex_eq γ
  have hbary : ∀ f : EndingFlag (fun r s : {s // s ∈ T.complex.faces} => r.1 ⊂ s.1)
      (fun s => ¬s.1 ⊆ C) 3,
      T'.extend (simplexBarycentre (EndingFlag.simplexOf F f)) ∈ T'.barycentres := fun f => by
    have hσ : EndingFlag.simplexOf F f ∈ T'.complex.faces :=
      hF.mem_faces_iff.2 ⟨EndingFlag.simplexOf_nonempty fun r => hF.exists_vertex r.2,
        fun _ hv _ hw => EndingFlag.subset_or_subset_of_mem hv hw⟩
    exact ⟨⟨_, T'.simplexBarycentre_mem_realization hσ⟩, ⟨_, hσ, rfl⟩, (T'.extend_apply _).symm⟩
  have hends : ∀ (l : unitInterval) f, T'.extend ((stdSimplexHomeomorphUnitInterval.symm l).1 0 •
        simplexBarycentre (EndingFlag.simplexOf F r) +
      (stdSimplexHomeomorphUnitInterval.symm l).1 1 •
        simplexBarycentre (EndingFlag.simplexOf F s)) =
        T'.extend (simplexBarycentre (EndingFlag.simplexOf F f)) →
      e (L.toLink.complementMap (γ (stdSimplexHomeomorphUnitInterval.symm l))) = bf f ∧
        (γ (stdSimplexHomeomorphUnitInterval.symm l) : (EuclideanSpace ℝ (Fin 3))) ∉ AS i := fun l
            f hl => by
    have h := (hγ _).trans hl
    exact ⟨Subtype.ext (h.trans (hbf f).symm), hA _ (h ▸ hbary f) i⟩
  obtain ⟨h0, h0A⟩ := hends 0 r (by simp [stdSimplexHomeomorphUnitInterval, stdSimplexEquivIcc])
  obtain ⟨h1, h1A⟩ := hends 1 s (by simp [stdSimplexHomeomorphUnitInterval, stdSimplexEquivIcc])
  have hseg : ∀ l, (e (L.toLink.complementMap (p l)) : M) ∈ T.simplex s.last.1 ∧
      1 / 4 ≤ T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C)
        (e (L.toLink.complementMap (p l)) : M) := fun l => by
    rw [hpl, hγ]
    exact hF.segment_simplexOf_mem hrs _
  have key := hWs _ s.last.2 p (fun l => (hseg l).1) i h0A h1A fun l => hB _ (hseg l).2
  rw [pushChain_toChain, hp] at key
  rw [key, h0, h1]
  have hmem : (bf r : M) ∈ T.simplex s.last.1 ∧ (bf s : M) ∈ T.simplex s.last.1 :=
    ⟨h0 ▸ p.source ▸ (hseg 0).1, h1 ▸ p.target ▸ (hseg 1).1⟩
  exact congrFun (SmoothTriangulation.linkingValues_neg hW s.last.2 hmem.1 hmem.2) i

omit [RelCWComplex.Finite (univ : Set M)] in
open Classical in
/-- At a scale of the tubes the spanning chains give potentials and linking values at which the
torsion off the cores has for exponent the difference of the two invariants, less the sweep of the
arcs. -/
private theorem exists_exponent_of_chains [Nonempty M] [IsManifold (𝓡 3) 1 M]
    (hF : T.IsFlagSubdivision T' F) (S : Link.IsShiftedSetup δ ψ σ τU T Q f d h g)
    (gl : L.toLink.IsSurgeryGluing o (fun i q => τ i (q.1, squeeze (δ i) q.2)) ψ
      (fun i q => σ i (q.1, squeeze (δ i) q.2)))
    (hfA : L.toLink.IsUnsignedAlexanderConwayFunction fA)
    (cell : (Σ n, Cell M n) ≃ {s // s ∈ T.complex.faces})
    (hcell : ∀ b, (cell b).1.card = b.1 + 1)
    {C : Finset (Fin T.numVertices)} (hCQ : C = Finset.univ.biUnion fun i => Q (Sum.inl i))
    (St : Fin L.numComponents → ShiftedTube M)
    (hSt : ∀ i, (St i).tube = fun q => σ i (q.1, squeeze (δ i) q.2))
    (hh : ∀ i x, g ((St i).tube x) = (St i).tube ((St i).shift x))
    (hcore : g '' tubeCores (fun i q => σ i (q.1, squeeze (δ i) q.2)) = T.simplex C)
    {φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} (hφ' : IsIsotopicToIdIn (𝓡 3) (T.simplex C)ᶜ φ)
    {e : ↥(L.toLink.sphereImage)ᶜ ≃ₜ ↥(T.simplex C)ᶜ} (he : ∀ q, (e q : M) = φ (g (ψ q)))
    {pt : {s // s ∈ T.complex.faces} → ↥(T.simplex C)ᶜ}
    (hptv : ∀ s, ¬s.1 ⊆ C → (pt s : M) = T.extend (simplexBarycentre s.1))
    {A B : Finset (Fin T.numVertices) → Set M} {θc : ℝ} {χ : C(M, ℝ)} {εc e' : ℝ}
    {b R : ∀ q : M, TangentSpace (𝓡 3) q}
    (hR : T.IsShiftRegions T' C F A B θc χ εc) (he0 : 0 < e') (he4 : 4 * e' < εc)
    (he4' : e' < 1 / 4)
    (hq₀ : ∀ s ∈ T.complex.faces, ¬s ⊆ C → φ (g (ψ SphereThree.northPole)) ∉ A s ∪ B s)
    (hq4 : T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C)
      (φ (g (ψ SphereThree.northPole))) < 1 / 4)
    (hfloc : ∀ x ∈ L.toLink.complement,
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (φ ∘ g ∘ ψ ∘ toSphereThree) x)
    (hfinj : InjOn (φ ∘ g ∘ ψ ∘ toSphereThree) L.toLink.complement)
    (hfimage : (φ ∘ g ∘ ψ ∘ toSphereThree) '' L.toLink.complement =
      {q | 0 < T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) q} \
        {φ (g (ψ SphereThree.northPole))})
    (hbc : ContinuousOn (fun q => (⟨q, b q⟩ : TangentBundle (𝓡 3) M))
      {q | 0 < T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) q})
    (hRc : ContinuousOn (fun q => (⟨q, R q⟩ : TangentBundle (𝓡 3) M))
      {q | 0 < T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) q})
    (hbR : ∀ q, 0 < T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) q →
      T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) q < 4 * e' → ∀ s ∈ Icc (0 : ℝ) 1,
        (1 - s) • b q + s • R q ≠ 0 ∧ (1 - s) • R q +
          s • T'.pushField (scaleOff (Finset.univ.filter fun v => ¬F v ⊆ C)) q ≠ 0)
    {τd : Fin L.numComponents → ℝ × ℂ → (EuclideanSpace ℝ (Fin 3))}
        (htubes : L.toLink.IsOpenTubeFamily τd)
    (hcol1 : ∀ x ∈ Link.thinCollar τd (3 / 4), T'.offWeight
      (Finset.univ.filter fun v => ¬F v ⊆ C) (φ (g (ψ (toSphereThree x)))) ≤ e')
    (hcol2 : EqOn (pullVector (φ ∘ g ∘ ψ ∘ toSphereThree) b) (collarField τd)
      (Link.thinCollar τd (3 / 4)))
    {cf : Fin L.numComponents → Fin L.numComponents → ℤ}
    {Sp cb : Fin L.numComponents → singularChains (EuclideanSpace ℝ (Fin 3)) 2}
    (hSb : ∀ i, singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 (Sp i) = tubeBoundary htubes i (cf i)
        (1 / 8))
    (hSw : ∀ i, Sp i ∈ chainsWithin (L.toLink.complement \
      {x | (φ ∘ g ∘ ψ ∘ toSphereThree) x ∈ T'.barycentres}) 2)
    (hcb : ∀ i, cb i ∈ chainsWithin ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) 2)
    (hcbS : ∀ i, singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 (cb i) =
      fieldPush (collarField τd) 1 (singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 (Sp i)))
    (hspan : T.IsRibbonSpanned T' F C St (φ ∘ g ∘ ψ ∘ toSphereThree) L.toLink.complement Sp)
    (hdeg : ∀ i, sphereDegree (fieldPush (pullVector (φ ∘ g ∘ ψ ∘ toSphereThree)
        (T'.coreShift (Finset.univ.filter fun v => ¬F v ⊆ C) e' b R T'.stiefelField)) 2 (Sp i) -
          cb i) =
      sphereDegree (fieldPush (FieldDegree.turnedField (pullVector (φ ∘ g ∘ ψ ∘ toSphereThree)
        (T'.coreShift (Finset.univ.filter fun v => ¬F v ⊆ C) e' b R fun q =>
          -T.mixField T' (fun v => simplexBarycentre (F v)) (-1) (χ q) q))
        (collarRadial τd) (turnWeight τd)) 2 (Sp i) - cb i))
    [Fintype {b : Σ n, Cell M n // ¬(cell b).1 ⊆ C}]
    (hsum : (∑ b : {b : Σ n, Cell M n // ¬(cell b).1 ⊆ C}, (-1 : ℤ) ^ b.1.1) = 0)
    {y₀ : ↥L.toLink.complement}
    (e₀ : {b : Σ n, Cell M n // ¬(cell b).1 ⊆ C} → ↥L.toLink.complement)
    (hend : ∀ b, e (L.toLink.complementMap (e₀ b)) = pt (cell b.1))
    (r : ∀ b, Path y₀ (e₀ b)) (hrc : ∀ b l, (r b l : (EuclideanSpace ℝ (Fin 3))) ∉ Link.thinCollar
        τd (1 / 4)) :
    ∃ (θ : ↥(T.simplex C)ᶜ → Fin L.numComponents → ℤ)
      (W : ↥(T.simplex C)ᶜ → ↥(T.simplex C)ᶜ → Fin L.numComponents → ℤ)
      (kTop : Fin L.numComponents → ℤ),
      (∀ s ∈ T.complex.faces, ∀ (z w : ↥(T.simplex C)ᶜ) (γ : Path z w),
        (∀ l, (γ l : M) ∈ T.simplex s) → ∀ i, W z w i =
          -L.toLink.linkingCocycle i (Hurewicz.pathSimplex (γ.map e.symm.continuous)) +
            θ w i - θ z i) ∧
      (∀ {z w : ↥L.toLink.complement} (p : Path z w) (i),
        (z : (EuclideanSpace ℝ (Fin 3))) ∉ L.toLink.complement \
            {x | φ (g (ψ (toSphereThree x))) ∈ T'.barycentres} →
        (w : (EuclideanSpace ℝ (Fin 3))) ∉ L.toLink.complement \
            {x | φ (g (ψ (toSphereThree x))) ∈ T'.barycentres} →
        (∀ l, (p l : (EuclideanSpace ℝ (Fin 3))) ∉ ⋃ j, τd j '' {q : ℝ × ℂ | ‖q.2‖ ≤ 1 / 8}) →
          sweepDegree (Sp i) (pushChain (subtypeInclusion L.toLink.complement) 1
            (SingularSimplex.toChain (Hurewicz.pathSimplex p))) =
            -L.toLink.linkingCocycle i
                (Hurewicz.pathSimplex (p.map L.toLink.complementMap.continuous)) +
              (θ (e (L.toLink.complementMap w)) i - θ (e (L.toLink.complementMap z)) i)) ∧
      (∃ ε : ℤˣ, ∀ v : Fin L.numComponents → ℂ, (∀ i, exp (2 * v i) ≠ 1) →
        ∀ hq : IsSquareZero
          (fun t : {t : {t // t ∈ T.complex.faces} // ¬t.1 ⊆ C} => t.1.1.card - 1)
          fun r t => (twist (fun r t : {t // t ∈ T.complex.faces} => simplexIncidence r.1 t.1)
            (fun r t => exponentChar v (-W (pt t) (pt r))) r.1 t.1 : ℂ),
        ((ofFaces _ _ hq).IsAcyclic ↔ fA v ≠ 0) ∧ ∀ hF : (ofFaces _ _ hq).IsAcyclic,
          hF.torsion = ((ε : ℤ) : ℂ) * exp (∑ i, (kTop i : ℂ) * v i) * fA v) ∧
      ∀ i,
        let ξ : singularChains (EuclideanSpace ℝ (Fin 3)) 1 := ∑ b :
            {b : Σ n, Cell M n // ¬(cell b).1 ⊆ C},
          (-1 : ℤ) ^ b.1.1 • pushChain (subtypeInclusion L.toLink.complement) 1
            (SingularSimplex.toChain (Hurewicz.pathSimplex (r b)))
        let Y : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3)) := pullVector
            (φ ∘ g ∘ ψ ∘ toSphereThree)
          (T'.coreShift (Finset.univ.filter fun v => ¬F v ⊆ C) e' b R T.stiefelField)
        fieldInvariant Y (Sp i) (cb i) ξ -
          fieldInvariant (FieldDegree.turnedField Y (collarRadial τd) (turnWeight τd))
            (Sp i) (cb i) (-ξ) = kTop i - 2 * sweepDegree (Sp i) ξ := by
  have hef : ∀ z : ↥L.toLink.complement, (e (L.toLink.complementMap z) : M) =
      φ (g (ψ (toSphereThree (z : (EuclideanSpace ℝ (Fin 3)))))) := fun z => he _
  let Φ := fun z : (EuclideanSpace ℝ (Fin 3)) => φ (g (ψ (toSphereThree z)))
  let AS : Fin L.numComponents → Set (EuclideanSpace ℝ (Fin 3)) := fun _ =>
    L.toLink.complement \ {x | Φ x ∈ T'.barycentres}
  obtain ⟨θ, W, hW, hθ, hWs⟩ := htubes.exists_linkingValues_sweep (r := 1 / 8) (by norm_num)
    (A := AS) hSw hSb e
  -- the ends are barycentres of the subdivision, so off the chains
  have hbary : ∀ σ' ∈ T'.complex.faces, T'.extend (simplexBarycentre σ') ∈ T'.barycentres :=
    fun σ' hσ => ⟨⟨_, T'.simplexBarycentre_mem_realization hσ⟩, ⟨σ', hσ, rfl⟩,
      (T'.extend_apply _).symm⟩
  have hmarkA : ∀ (z : ↥L.toLink.complement), (e (L.toLink.complementMap z) : M) ∈ T'.barycentres →
      ∀ i, (z : (EuclideanSpace ℝ (Fin 3))) ∉ AS i := fun z hz i h' => h'.2 (by
        show φ (g (ψ (toSphereThree (z : (EuclideanSpace ℝ (Fin 3)))))) ∈ T'.barycentres
        rw [← hef]
        exact hz)
  have hface : ∀ φ' : EndingFlag (fun r s : {s // s ∈ T.complex.faces} => r.1 ⊂ s.1)
      (fun s => ¬s.1 ⊆ C) 3, EndingFlag.simplexOf F φ' ∈ T'.complex.faces := fun φ' =>
    hF.mem_faces_iff.2 ⟨EndingFlag.simplexOf_nonempty fun r => hF.exists_vertex r.2,
      fun _ hv _ hw => EndingFlag.subset_or_subset_of_mem hv hw⟩
  have hbfC : ∀ φ' : EndingFlag (fun r s : {s // s ∈ T.complex.faces} => r.1 ⊂ s.1)
      (fun s => ¬s.1 ⊆ C) 3,
      T'.extend (simplexBarycentre (EndingFlag.simplexOf F φ')) ∉ T.simplex C := fun φ' => by
    rw [hF.simplex_eq, T'.simplexBarycentre_mem_simplex_iff (hface φ')]
    intro h'
    obtain ⟨v, hv⟩ := hF.exists_vertex φ'.last.2
    have hvm : v ∈ EndingFlag.simplexOf F φ' :=
      EndingFlag.mem_simplexOf.2 ⟨Fin.last _, by rw [φ'.seq_last]; exact hv⟩
    exact φ'.mem_last (hv ▸ (Finset.mem_filter.1 (h' hvm)).2)
  let bf : EndingFlag (fun r s : {s // s ∈ T.complex.faces} => r.1 ⊂ s.1)
      (fun s => ¬s.1 ⊆ C) 3 → ↥(T.simplex C)ᶜ := fun φ' => ⟨_, hbfC φ'⟩
  -- between the flags into the cores the values are the sweeps
  have hlow : ∀ z : ↥L.toLink.complement,
      (z : (EuclideanSpace ℝ (Fin 3))) ∈ (⋃ j, τd j '' {q : ℝ × ℂ | ‖q.2‖ ≤ 1 / 8}) →
        (z : (EuclideanSpace ℝ (Fin 3))) ∈ Link.thinCollar τd (1 / 4) := fun z hz => by
    obtain ⟨j, q, hq, hqe⟩ := mem_iUnion.1 hz
    refine ⟨j, q, fun h0 => z.2 (mem_iUnion.2 ⟨j, q.1, ?_⟩), hq.trans_lt (by norm_num), hqe⟩
    rw [← hqe, ← htubes.core j q.1, ← h0]
  have hsweep : ∀ r s, r.first.1 ⊆ C → EndingFlag.incidence r s ≠ 0 →
      ∀ γ : SingularSimplex ↥L.toLink.complement 1,
      (∀ x, φ (g (ψ (toSphereThree (γ x : (EuclideanSpace ℝ (Fin 3)))))) =
        T'.extend (x.1 0 • simplexBarycentre (EndingFlag.simplexOf F r) +
          x.1 1 • simplexBarycentre (EndingFlag.simplexOf F s))) →
      ∀ i, -W (bf s) (bf r) i = FieldDegree.sweepDegree (Sp i)
        (SingularSimplex.toChain ((subtypeInclusion L.toLink.complement).comp γ)) :=
    fun r s _ hrs γ hγ => neg_linkingValues_eq_sweepDegree hF hW hWs hmarkA
      (fun z hz hl => by
        have := hcol1 _ (Link.thinCollar_mono (by norm_num) (hlow _ hl))
        rw [hef] at hz
        linarith)
      (fun _ => rfl) hrs fun x => (hef _).trans (hγ x)
  obtain ⟨εA, hA⟩ := exists_sign_torsion_cores_eq_exp_mul hF S gl hfA hCQ hφ' e he hW hptv
    (bf := bf) (fun _ => rfl) St hSt hh hcore hq4 hspan hsweep
  -- the flag formula
  let WM : M → M → Fin L.numComponents → ℤ := fun z w =>
    if hzw : z ∉ T.simplex C ∧ w ∉ T.simplex C then W ⟨z, hzw.1⟩ ⟨w, hzw.2⟩ else 0
  have hWM : ∀ p p' : ↥(T.simplex C)ᶜ, WM p p' = W p p' := fun p p' => dif_pos ⟨p.2, p'.2⟩
  let cs : {b : Σ n, Cell M n // ¬(cell b).1 ⊆ C} ≃
      {s : {s // s ∈ T.complex.faces} // ¬s.1 ⊆ C} :=
    Equiv.subtypeEquiv cell fun b => Iff.rfl
  have hcard : ∀ b : {b : Σ n, Cell M n // ¬(cell b).1 ⊆ C}, (cs b).1.1.card - 1 = b.1.1 :=
    fun b => by simp [cs, hcell b.1]
  have hWp : ∀ s ∈ T.complex.faces, ∀ {z w : ↥L.toLink.complement} (p : Path z w),
      (∀ l, Φ (p l) ∈ T.simplex s) → ∀ i, (z : (EuclideanSpace ℝ (Fin 3))) ∉ AS i →
          (w : (EuclideanSpace ℝ (Fin 3))) ∉ AS i →
        (∀ l, (p l : (EuclideanSpace ℝ (Fin 3))) ∉ Link.thinCollar τd (1 / 4)) →
          sweepDegree (Sp i) (pushChain (subtypeInclusion L.toLink.complement) 1
            (SingularSimplex.toChain (Hurewicz.pathSimplex p))) = WM (Φ z) (Φ w) i :=
    fun t ht {z w} p hp i hz hw' hpc => by
      rw [hWs t ht p (fun l => (hef (p l)).symm ▸ hp l) i hz hw' fun l hl => hpc l (hlow _ hl)]
      show _ = WM (φ (g (ψ _))) (φ (g (ψ _))) i
      rw [← hef, ← hef, hWM]
  have hy₀' : ∑ t : {s : {s // s ∈ T.complex.faces} // ¬s.1 ⊆ C},
      (-1 : ℤ) ^ (t.1.1.card - 1) = 0 := by
    rw [← hsum]
    exact (Fintype.sum_equiv cs _ _ fun b => by rw [hcard]).symm
  have hend' : ∀ t : {s : {s // s ∈ T.complex.faces} // ¬s.1 ⊆ C},
      Φ (e₀ (cs.symm t)) = T.extend (simplexBarycentre t.1.1) := fun t => by
    have h := (hef _).symm.trans (congrArg Subtype.val (hend (cs.symm t)))
    rw [show cell (cs.symm t).1 = t.1 from cell.apply_symm_apply _, hptv _ t.2] at h
    exact h
  have hSK : ∀ i, singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 (Sp i) ∈
      chainsWithin (Link.thinCollar τd (1 / 4)) 1 := fun i => by
    rw [hSb]
    exact htubes.tubeBoundary_mem_thinCollar i _ (by norm_num) (by norm_num)
  obtain ⟨⟨oE, hE⟩, -⟩ := SmoothTriangulation.exists_faces_isExactAbove (T := T) o
  have hk₀ := hR.fieldInvariant_sub_turned_eq_flagSweep (y₀ := y₀) htubes
    (fun i => htubes.tubeSign_ne_zero i) rfl hfloc hfinj hq₀ hfimage he0 he4 hbc hRc hbR
    hcol1 hcol2 (AS := AS) (fun i => subset_rfl) hSw hSK hcb hcbS hdeg hWp hE hy₀'
    (fun t => e₀ (cs.symm t)) hend' (fun t => r (cs.symm t))
    (fun t l => hrc _ l)
  refine ⟨θ, W, fun i => (-(∑ φ' : EndingFlag (fun r s : {s // s ∈ T.complex.faces} => r.1 ⊂ s.1)
        (fun s => ¬s.1 ⊆ C) 3, (-1 : ℤ) ^ φ'.deg • W (pt φ'.last) (bf φ')) +
      ∑ φ' : {φ' : EndingFlag (fun r s : {s // s ∈ T.complex.faces} => r.1 ⊂ s.1)
          (fun s => ¬s.1 ⊆ C) 3 // ¬φ'.first.1 ⊆ C},
        (-1 : ℤ) ^ φ'.1.deg • W (pt φ'.1.first) (bf φ'.1)) i,
    hW, hθ, ⟨εA, hA⟩, fun j => ?_⟩
  have e2 : (∑ b : {b : Σ n, Cell M n // ¬(cell b).1 ⊆ C}, (-1 : ℤ) ^ b.1.1 •
      pushChain (subtypeInclusion L.toLink.complement) 1
        (SingularSimplex.toChain (Hurewicz.pathSimplex (r b)))) =
      ∑ t : {s : {s // s ∈ T.complex.faces} // ¬s.1 ⊆ C}, (-1 : ℤ) ^ (t.1.1.card - 1) •
        pushChain (subtypeInclusion L.toLink.complement) 1
          (SingularSimplex.toChain (Hurewicz.pathSimplex (r (cs.symm t)))) :=
    Fintype.sum_equiv cs _ _ fun b => by rw [hcard, Equiv.symm_apply_apply]
  have hWpt : ∀ (t : {s // s ∈ T.complex.faces}) φ', ¬t.1 ⊆ C →
      WM (T.extend (simplexBarycentre t.1))
        (T'.extend (simplexBarycentre (EndingFlag.simplexOf F φ'))) = W (pt t) (bf φ') :=
    fun t φ' ht => by rw [← hptv t ht]; exact hWM _ (bf φ')
  have h5 := hk₀ j
  have hlast : ∀ φ' : EndingFlag (fun r s : {s // s ∈ T.complex.faces} => r.1 ⊂ s.1)
      (fun s => ¬s.1 ⊆ C) 3, WM (T.extend (simplexBarycentre φ'.last.1))
        (T'.extend (simplexBarycentre (EndingFlag.simplexOf F φ'))) = W (pt φ'.last) (bf φ') :=
    fun φ' => hWpt _ φ' φ'.mem_last
  have hfirst : ∀ φ' : {φ' : EndingFlag (fun r s : {s // s ∈ T.complex.faces} => r.1 ⊂ s.1)
      (fun s => ¬s.1 ⊆ C) 3 // ¬φ'.first.1 ⊆ C}, WM (T.extend (simplexBarycentre φ'.1.first.1))
        (T'.extend (simplexBarycentre (EndingFlag.simplexOf F φ'.1))) = W (pt φ'.1.first)
          (bf φ'.1) :=
    fun φ' => hWpt _ φ'.1 φ'.2
  simp only [hlast, hfirst] at h5
  have hWpt : ∀ (t : {s // s ∈ T.complex.faces}) φ', ¬t.1 ⊆ C →
      WM (T.extend (simplexBarycentre t.1))
        (T'.extend (simplexBarycentre (EndingFlag.simplexOf F φ'))) = W (pt t) (bf φ') :=
    fun t φ' ht => by rw [← hptv t ht]; exact hWM _ (bf φ')
  have h5 := hk₀ j
  have hlast : ∀ φ' : EndingFlag (fun r s : {s // s ∈ T.complex.faces} => r.1 ⊂ s.1)
      (fun s => ¬s.1 ⊆ C) 3, WM (T.extend (simplexBarycentre φ'.last.1))
        (T'.extend (simplexBarycentre (EndingFlag.simplexOf F φ'))) = W (pt φ'.last) (bf φ') :=
    fun φ' => hWpt _ φ' φ'.mem_last
  have hfirst : ∀ φ' : {φ' : EndingFlag (fun r s : {s // s ∈ T.complex.faces} => r.1 ⊂ s.1)
      (fun s => ¬s.1 ⊆ C) 3 // ¬φ'.first.1 ⊆ C}, WM (T.extend (simplexBarycentre φ'.1.first.1))
        (T'.extend (simplexBarycentre (EndingFlag.simplexOf F φ'.1))) = W (pt φ'.1.first)
          (bf φ'.1) :=
    fun φ' => hWpt _ φ'.1 φ'.2
  simp only [hlast, hfirst] at h5
  rw [e2]
  exact h5

open Classical in
set_option maxHeartbeats 400000 in -- long conjunctions are taken apart
/-- A reading of space at a setup, and for every cut along the carried cores by arcs in space the
chains, the linking values and the exponent at which the torsion of the simplices off the cores
and the charge agree. -/
theorem IsMeridianLift.exists_flagSweep_data
    {E : EulerStructure M} {u : NonsingularVectorField 3 M} (hEu : T.Corresponds E u)
    (hF : T.IsFlagSubdivision T' F) (hne : L.numComponents ≠ 0)
    (S : Link.IsShiftedSetup δ ψ σ τU T Q f d h g)
    (hτ : L.toLink.HasTubeFramings (fun i q => τ i (q.1, squeeze (δ i) q.2)) L.framingNumber)
    {k : Fin L.numComponents → ℤ}
    (hk : L.toLink.HasCharge o (fun i q => τ i (q.1, squeeze (δ i) q.2)) ψ
      (fun i q => σ i (q.1, squeeze (δ i) q.2)) u k)
    (ha : L.IsMeridianLift ψ cl a) (hfA : L.toLink.IsUnsignedAlexanderConwayFunction fA)
    (cell : (Σ n, Cell M n) ≃ {s // s ∈ T.complex.faces})
    (hcell : ∀ b, (cell b).1.card = b.1 + 1 ∧
      RelCWComplex.openCell b.1 b.2 = T.openSimplexImage (cell b).1 ∧
      cellCenter b.1 b.2 = T.extend (simplexBarycentre (cell b).1))
    {C : Finset (Fin T.numVertices)} (hCQ : C = Finset.univ.biUnion fun i => Q (Sum.inl i))
    (hcore : g '' tubeCores (fun i q => σ i (q.1, squeeze (δ i) q.2)) = T.simplex C)
    [Fintype {b : Σ n, Cell M n // ¬(cell b).1 ⊆ C}] :
    ∃ (φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (e : ↥(L.toLink.sphereImage)ᶜ ≃ₜ ↥(T.simplex C)ᶜ)
      (pt : {s // s ∈ T.complex.faces} → ↥(T.simplex C)ᶜ)
      (hpt : ∀ b : Σ n, Cell M n, ¬(cell b).1 ⊆ C → (pt (cell b) : M) = cellCenter b.1 b.2),
      IsIsotopicToIdIn (𝓡 3) (T.simplex C)ᶜ φ ∧ (∀ q ∈ T.simplex C, φ q = q) ∧
      (∀ q, (e q : M) = φ (g (ψ q))) ∧
      (∀ b, ¬(cell b).1 ⊆ C → ∃ z, e (L.toLink.complementMap z) = pt (cell b)) ∧
      ∀ (sgn : Fin L.numComponents → ℤˣ) (δc : Fin L.numComponents → C(Circle, M)),
        (∀ i, ((sgn i : ℤ) : ℝ) = tubeSign (fun q => τ i (q.1, squeeze (δ i) q.2))) →
        (∀ i (t : ℝ), δc i (Circle.exp (2 * π * t)) =
          φ (g (σ i (((sgn i : ℤ) : ℝ) * t, squeeze (δ i) 0)))) →
        (∀ b : Σ n, Cell M n, EulerSpider.CircleCut.OffCircles δc b ↔ ¬(cell b).1 ⊆ C) →
        ∀ (b₀ : {b : Σ n, Cell M n // ¬(cell b).1 ⊆ C}) {y₀ : ↥L.toLink.complement},
          e (L.toLink.complementMap y₀) = pt (cell b₀.1) →
        ∀ (s : EulerSpider M (e (L.toLink.complementMap y₀) : M)) (_ : s.CircleCut δc),
          (∑ b : {b : Σ n, Cell M n // ¬(cell b).1 ⊆ C}, (-1 : ℤ) ^ b.1.1) = 0 →
        ∀ (e₀ : {b : Σ n, Cell M n // ¬(cell b).1 ⊆ C} → ↥L.toLink.complement)
          (hend : ∀ b, e (L.toLink.complementMap (e₀ b)) = pt (cell b.1))
          (r : ∀ b, Path y₀ (e₀ b)),
          (∀ b, s.arc b.1 = Path.Homotopic.Quotient.mk (((r b).map
            (continuous_subtype_val.comp
              (e.continuous.comp L.toLink.complementMap.continuous))).cast
                rfl ((hpt b.1 b.2).symm.trans (congrArg Subtype.val (hend b).symm)))) →
        ∃ (A B : Fin L.numComponents → Set (EuclideanSpace ℝ (Fin 3)))
            (Sp : Fin L.numComponents → singularChains (EuclideanSpace ℝ (Fin 3)) 2)
          (θ : ↥(T.simplex C)ᶜ → Fin L.numComponents → ℤ)
          (W : ↥(T.simplex C)ᶜ → ↥(T.simplex C)ᶜ → Fin L.numComponents → ℤ)
          (kTop : Fin L.numComponents → ℤ),
          (∀ s ∈ T.complex.faces, ∀ (z w : ↥(T.simplex C)ᶜ) (γ : Path z w),
            (∀ l, (γ l : M) ∈ T.simplex s) → ∀ i, W z w i =
              -L.toLink.linkingCocycle i (Hurewicz.pathSimplex (γ.map e.symm.continuous)) +
                θ w i - θ z i) ∧
          (∀ {z w : ↥L.toLink.complement} (r : Path z w) (i), (z : (EuclideanSpace ℝ (Fin 3))) ∉ A
              i → (w : (EuclideanSpace ℝ (Fin 3))) ∉ A i →
            (∀ l, (r l : (EuclideanSpace ℝ (Fin 3))) ∉ B i) →
              sweepDegree (Sp i) (pushChain (subtypeInclusion L.toLink.complement) 1
                (SingularSimplex.toChain (Hurewicz.pathSimplex r))) =
                -L.toLink.linkingCocycle i
                    (Hurewicz.pathSimplex (r.map L.toLink.complementMap.continuous)) +
                  (θ (e (L.toLink.complementMap w)) i - θ (e (L.toLink.complementMap z)) i)) ∧
          (∀ i, (y₀ : (EuclideanSpace ℝ (Fin 3))) ∉ A i) ∧
              (∀ i b, (e₀ b : (EuclideanSpace ℝ (Fin 3))) ∉ A i) ∧
          (∀ i b l, (r b l : (EuclideanSpace ℝ (Fin 3))) ∉ B i) ∧
          (∃ ε : ℤˣ, ∀ v : Fin L.numComponents → ℂ, (∀ i, exp (2 * v i) ≠ 1) →
            ∀ hq : IsSquareZero
              (fun t : {t : {t // t ∈ T.complex.faces} // ¬t.1 ⊆ C} => t.1.1.card - 1)
              fun r t => (twist (fun r t : {t // t ∈ T.complex.faces} => simplexIncidence r.1 t.1)
                (fun r t => exponentChar v (-W (pt t) (pt r))) r.1 t.1 : ℂ),
            ((ofFaces _ _ hq).IsAcyclic ↔ fA v ≠ 0) ∧ ∀ hF : (ofFaces _ _ hq).IsAcyclic,
              hF.torsion = ((ε : ℤ) : ℂ) * exp (∑ i, (kTop i : ℂ) * v i) * fA v) ∧
          ∃ (q : Abelianization (FundamentalGroup M (e (L.toLink.complementMap y₀) : M)))
            (l n : Fin L.numComponents → ℤ),
            q • s.eulerStructure = E ∧
            cl (hurewiczHom _ (Additive.ofMul q)) =
              ∑ j, l j • (QuotientAddGroup.mk (a j) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) ∧
            ∀ j, k j = (kTop j - 2 * sweepDegree (Sp j)
              (∑ b : {b : Σ n, Cell M n // ¬(cell b).1 ⊆ C}, (-1 : ℤ) ^ b.1.1 •
                pushChain (subtypeInclusion L.toLink.complement) 1
                  (SingularSimplex.toChain (Hurewicz.pathSimplex (r b))))) +
              2 * l j + 2 * ∑ i, L.linkingMatrix j i * n i := by
  have : IsManifold (𝓡 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have gl := hk.1
  let σ' := fun i (q : ℝ × ℂ) => σ i (q.1, squeeze (δ i) q.2)
  let τ' := fun i (q : ℝ × ℂ) => τ i (q.1, squeeze (δ i) q.2)
  let St : Fin L.numComponents → ShiftedTube M := fun i =>
    .ofProfile (σ' i) (f (Sum.inl i)) (d (Sum.inl i)) (gl.solid_localDiffeomorph i)
      (gl.solid_periodic i)
      (fun p q hpq => (gl.solid_eq_imp hpq).2)
      (S.profile _).1 ⟨1, (S.profile _).2.2.1⟩ (S.profile _).2.2.2
  have hh : ∀ i x, g ((St i).tube x) = (St i).tube ((St i).shift x) := fun i x =>
    S.tori_apply_tube i x.1 x.2
  have hslope : ∀ i t v, HasStrictDerivAt (St i).curve v t →
      Tendsto (fun x : ℝ × ℝ => deriv (fun t => (St i).family (x.1, t)) x.2)
        (𝓝[{x | 0 < x.1}] (0, t)) (𝓝 v) := fun i t v hv =>
    (S.profile (Sum.inl i)).1.tendsto_deriv t v hv
  have hloc : ∀ x ∉ tubeCores σ', IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g x := fun x hx =>
    S.tori_isLocalDiffeomorphAt x fun i t h' => hx (mem_iUnion.2 ⟨i, t, by
      simpa [σ', squeeze_zero] using h'⟩)
  have hnear : ∀ N : Set M, IsOpen N → (∀ i t, σ' i (t, 0) ∈ N) →
      ∃ (U : Set M) (H : M → M), IsIsotopicToIdIn (𝓡 3) U H ∧ EqOn H g Nᶜ ∧ H '' N = g '' N ∧
        ∀ i x, ∃ z, H (σ' i x) = σ' i (x.1, z) := fun N hN hm => by
    obtain ⟨H, h1, h2, h3, h4, -⟩ := S.tori_stage N hN fun i t => by
      simpa [σ', squeeze_zero] using hm i t
    exact ⟨_, H, h1, h2, h3, h4⟩
  obtain ⟨ε₀, hε₀, hcharge⟩ := ha.exists_charge_translation_of_reading hτ hk hEu hF St
    (fun i => rfl) hslope g hh hnear hcore
  have : Nonempty (Fin L.numComponents) := ⟨⟨0, Nat.pos_of_ne_zero hne⟩⟩
  have hcne : (tubeCores σ').Nonempty :=
    ⟨σ' (Classical.arbitrary _) (0, 0), mem_iUnion.2 ⟨_, 0, rfl⟩⟩
  obtain ⟨A, B, θc, χ, εc, φ, δφ, e', c', b, R, hR, he0, he4, he40, heδ, hc0, hc8, hφ, hfix, hq₀,
    hq4, hfloc, hfinj, hfimage, hb, hb0, hlb, hlR, hbA, hbc, hRc, hbR, hbne, hw, hchains⟩ :=
    exists_collar_equalDegreeChains gl hτ hF St (fun i => rfl) g hh hloc hcore hcne
      (lt_min hε₀ one_half_pos)
  have he40' : 4 * e' ≤ ε₀ := he40.trans (min_le_left _ _)
  have he4' : e' < 1 / 4 := by linarith [he40.trans (min_le_right _ _)]
  have hzero : ∀ q, T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) q = 0 ↔ q ∈ T.simplex C :=
    fun q => hF.offWeight_eq_zero_iff C q
  have hpos : ∀ q, 0 < T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) q ↔
      q ∉ T.simplex C := fun q => by
    rw [(SmoothTriangulation.offWeight_nonneg _ q).lt_iff_ne', ne_eq, hzero]
  have hφC : ∀ q ∈ T.simplex C, φ q = q := fun q hq =>
    (hfix q (by rw [(hzero q).2 hq]; linarith)).self_of_nhds
  have hφ' : IsIsotopicToIdIn (𝓡 3) (T.simplex C)ᶜ φ := by
    convert hφ using 1
    exact Set.ext fun q => (hpos q).symm
  obtain ⟨e, he⟩ := gl.exists_coresComplementHomeomorph (g.trans φ.toHomeomorph)
    (C := T.simplex C) (by
      rw [show ⋃ i, range (fun t => σ' i (t, 0)) = tubeCores σ' from rfl]
      refine Subset.antisymm ?_ fun q hq => ?_
      · rintro _ ⟨x, hx, rfl⟩
        have hx' : g x ∈ T.simplex C := hcore.subset ⟨x, hx, rfl⟩
        show φ (g x) ∈ _
        rwa [hφC _ hx']
      · obtain ⟨x, hx, rfl⟩ := hcore.superset hq
        exact ⟨x, hx, hφC _ hq⟩)
  have hef : ∀ z : ↥L.toLink.complement, (e (L.toLink.complementMap z) : M) =
      φ (g (ψ (toSphereThree (z : (EuclideanSpace ℝ (Fin 3)))))) := fun z => he _
  -- the marks
  obtain ⟨pt, hptv, hread⟩ := exists_marks hF hR e hq₀
    (hfimage.superset.trans fun _ ⟨x, hx, hxe⟩ => ⟨⟨x, hx⟩, (hef _).trans hxe⟩)
  have hpt : ∀ b : Σ n, Cell M n, ¬(cell b).1 ⊆ C → (pt (cell b) : M) = cellCenter b.1 b.2 :=
    fun b hb => (hptv _ hb).trans (hcell b).2.2.symm
  refine ⟨φ, e, pt, hpt, hφ', hφC, he, fun b hb => hread _ hb,
    fun sgn δc hsgn hδc hiff b₀ {y₀} hy₀ s K hsum e₀ hend r harcs => ?_⟩
  -- narrow tubes off the arcs
  let Φ := fun z : (EuclideanSpace ℝ (Fin 3)) => φ (g (ψ (toSphereThree z)))
  have hδ' : ∀ i (t : ℝ), δc i (Circle.exp (2 * π * t)) =
      g (σ' i (tubeSign (τ' i) * t, 0)) := fun i t => by
    rw [hδc, hsgn]
    simp only [σ', squeeze_zero]
    exact hφC _ (hcore.subset ⟨_, mem_iUnion.2 ⟨i, _, by simp [squeeze_zero]; rfl⟩, rfl⟩)
  have := Fintype.ofFinite (Subtype (EulerSpider.CircleCut.OffCircles δc))
  obtain ⟨dd, ⟨hdd0, hddc⟩, hoff, hrc⟩ :=
    exists_scale_forall_ne gl hc0 fun b => (r b).toContinuousMap
  have htubes := gl.tubes.scale hdd0.ne'
  obtain ⟨hcol1, hcol2, hex⟩ := hchains dd ⟨hdd0, hddc⟩
  obtain ⟨εs, Sp, cb, hSb, hSw, hcb, hcbS, hspan, hdeg⟩ :=
    hex htubes (r := 1 / 8) (by norm_num) (by norm_num)
  let AS : Fin L.numComponents → Set (EuclideanSpace ℝ (Fin 3)) := fun _ =>
    L.toLink.complement \ {x | Φ x ∈ T'.barycentres}
  obtain ⟨θ, W, kTop, hW, hθ, hA, hk₀⟩ := exists_exponent_of_chains hF S gl hfA cell
    (fun b => (hcell b).1) hCQ St (fun _ => rfl) hh hcore hφ' he hptv hR he0 he4 he4' hq₀ hq4 hfloc
    hfinj hfimage hbc hRc hbR htubes hcol1 hcol2 hSb hSw hcb hcbS hspan hdeg hsum e₀ hend r
    (fun b l => hrc b l _ (by norm_num))
  -- the ends are barycentres of the subdivision, so off the chains
  have hbary : ∀ σ' ∈ T'.complex.faces, T'.extend (simplexBarycentre σ') ∈ T'.barycentres :=
    fun σ' hσ => ⟨⟨_, T'.simplexBarycentre_mem_realization hσ⟩, ⟨σ', hσ, rfl⟩,
      (T'.extend_apply _).symm⟩
  have hmarkA : ∀ (z : ↥L.toLink.complement), (e (L.toLink.complementMap z) : M) ∈ T'.barycentres →
      ∀ i, (z : (EuclideanSpace ℝ (Fin 3))) ∉ AS i := fun z hz i h' => h'.2 (by
        show φ (g (ψ (toSphereThree (z : (EuclideanSpace ℝ (Fin 3)))))) ∈ T'.barycentres
        rw [← hef]
        exact hz)
  have hptA : ∀ (s : {s // s ∈ T.complex.faces}) (z : ↥L.toLink.complement), ¬s.1 ⊆ C →
      e (L.toLink.complementMap z) = pt s → ∀ i, (z : (EuclideanSpace ℝ (Fin 3))) ∉ AS i := fun s z
          hs hz => hmarkA z (by
    obtain ⟨v, hv⟩ := hF.exists_vertex s.2
    have hvf := T'.complex.singleton_mem v
    have h := hbary _ hvf
    rw [SmoothTriangulation.extend_simplexBarycentre_eq hF.exists_linear hvf] at h
    rw [hz, hptv s hs]
    simpa [simplexBarycentre, hv] using h)
  have hyA : ∀ i, (y₀ : (EuclideanSpace ℝ (Fin 3))) ∉ AS i := hptA _ _ b₀.2 hy₀
  have hzA : ∀ i b, (e₀ b : (EuclideanSpace ℝ (Fin 3))) ∉ AS i := fun i b => hptA _ _ b.2 (hend b) i
  have hlow : ∀ z : ↥L.toLink.complement,
      (z : (EuclideanSpace ℝ (Fin 3))) ∈ (⋃ j, (fun q => τ' j (tubeScale dd q)) ''
          {q : ℝ × ℂ | ‖q.2‖ ≤ 1 / 8}) →
        (z : (EuclideanSpace ℝ (Fin 3))) ∈ Link.thinCollar (fun i => τ' i ∘ tubeScale dd) (1 / 4)
            := fun z hz => by
    obtain ⟨j, q, hq, hqe⟩ := mem_iUnion.1 hz
    refine ⟨j, q, fun h0 => z.2 (mem_iUnion.2 ⟨j, q.1, ?_⟩), hq.trans_lt (by norm_num), hqe⟩
    rw [← hqe, ← gl.tubes.core j q.1]
    simp [tubeScale, h0, τ']
  have hall := hcharge hR he0 he4.le he40' heδ hφ hfix hq₀ hc8 hw hb hb0 hlb
    hlR hbA hRc hbR hbne (δ := δc) hδ' K
    (fun b => e₀ ⟨b.1, (hiff b.1).1 b.2⟩) (fun b => r ⟨b.1, (hiff b.1).1 b.2⟩)
    (fun b => ⟨_, (harcs ⟨b.1, (hiff b.1).1 b.2⟩).symm, fun l => hef _⟩)
    dd ⟨hdd0, hddc⟩ (fun b l i p hp => hoff _ l i p hp) (r' := 1 / 8)
  have hsub : ∀ i, AS i ⊆ L.toLink.complement \ insert (y₀ : (EuclideanSpace ℝ (Fin 3)))
      (range fun b : Subtype (EulerSpider.CircleCut.OffCircles δc) =>
        (e₀ ⟨b.1, (hiff b.1).1 b.2⟩ : (EuclideanSpace ℝ (Fin 3)))) := fun i x hx =>
            ⟨hx.1, fun hxe => by
    rcases hxe with rfl | ⟨b, rfl⟩
    exacts [hyA i hx, hzA i _ hx]⟩
  have hSw' := fun i => chainsWithin_mono (hsub i) (hSw i)
  obtain ⟨q, l, n, hq, hcl, hkk⟩ := hall (by norm_num) (by norm_num) htubes εs Sp cb
    hSb hSw' hcb (fun i => by rw [hcbS, hSb, gl.tubes.collarField_scale hdd0])
  refine ⟨AS, fun _ => ⋃ j, (fun q => τ' j (tubeScale dd q)) '' {q : ℝ × ℂ | ‖q.2‖ ≤ 1 / 8}, Sp, θ,
    W, kTop, hW, hθ, hyA, hzA, fun i b l hl => hrc b l _ (by norm_num) (hlow _ hl), hA, q, l, n, hq,
    hcl, fun j => ?_⟩
  rw [hkk j, ← hk₀ j]
  have e1 : (∑ b : {b : Σ n, Cell M n // ¬(cell b).1 ⊆ C}, (-1 : ℤ) ^ b.1.1 •
      pushChain (subtypeInclusion L.toLink.complement) 1
        (SingularSimplex.toChain (Hurewicz.pathSimplex (r b)))) =
      ∑ b : Subtype (EulerSpider.CircleCut.OffCircles δc), cellSign b.1 •
        pushChain (subtypeInclusion L.toLink.complement) 1
          (SingularSimplex.toChain (Hurewicz.pathSimplex (r ⟨b.1, (hiff b.1).1 b.2⟩))) :=
    (Fintype.sum_equiv (Equiv.subtypeEquivRight hiff) _ _ fun b => rfl).symm
  rw [← e1]

/-- At a setup the torsion of the cells of the triangulation is glued from that of the cores and
of the cells off them, with the monomial of the charge. -/
theorem IsMeridianLift.exists_torsion_parts (hT : T.IsBarycentricCellStructure)
    {E : EulerStructure M} {u : NonsingularVectorField 3 M} (hEu : T.Corresponds E u)
    (hF : T.IsFlagSubdivision T' F) (hne : L.numComponents ≠ 0)
    (S : Link.IsShiftedSetup δ ψ σ τU T Q f d h g) (hU : U.numComponents = 1)
    (hlk : ∀ j i, ∃ hd : AreDisjointLoops (U.curve j) (L.curve i), Canon.linkingNumber hd = 1)
    (hτ₀ : L.toLink.HasTubeFramings τ L.framingNumber) (g₀ : L.toLink.IsSurgeryGluing o τ ψ σ)
    (hτ : L.toLink.HasTubeFramings (fun i q => τ i (q.1, squeeze (δ i) q.2)) L.framingNumber)
    {k : Fin L.numComponents → ℤ}
    (hk : L.toLink.HasCharge o (fun i q => τ i (q.1, squeeze (δ i) q.2)) ψ
      (fun i q => σ i (q.1, squeeze (δ i) q.2)) u k)
    {η : HomologyOrientation M} (hη : IsCanonicalHomologyOrientation o η)
    (ha : L.IsMeridianLift ψ cl a) (ha' : ∀ i, ∀ j : ℤ, a i ≠ 2 * j)
    (hfA : L.toLink.IsAlexanderConwayFunction fA) :
    ∃ (x : M) (δc : Fin L.numComponents → C(Circle, M)) (s : EulerSpider M x)
      (K : s.CircleCut δc) (hbC : K.complex.realComplex.HomologyBasis)
      (hbQ : (K.restPart.baseChange realAugmentation).HomologyBasis)
      (k₀ : Fin L.numComponents → ℤ) (q : Abelianization (FundamentalGroup M x))
      (l n : Fin L.numComponents → ℤ),
      (∀ i (γ : Abelianization (FundamentalGroup M x)),
        hurewiczHom x (Additive.ofMul γ) = loopHomologyClass (δc i) →
          phaseCharacter (cl.comp (hurewiczHom x)) (MonoidAlgebra.of ℤ _ γ) =
            exp (π * I * a i)) ∧
      K.complex.IsPositiveBasis η hbC ∧
      0 < (-1) ^ L.sigmaPos * ((BasedChainComplex.extensionSign K.split 3 : ℤ) : ℝ) *
        K.complex.realComplex.signRefinedTorsion hbC *
          ((K.circlePart.baseChange realAugmentation).signRefinedTorsion K.basis *
            (K.restPart.baseChange realAugmentation).signRefinedTorsion hbQ) ∧
      ((¬(K.restPart.baseChange (phaseCharacter (cl.comp (hurewiczHom x)))).IsAcyclic ∧
          fA (fun i => π * I * a i / 2) = 0) ∨
        ∃ hQ : (K.restPart.baseChange (phaseCharacter (cl.comp (hurewiczHom x)))).IsAcyclic,
          ((SignType.sign ((K.restPart.baseChange realAugmentation).signRefinedTorsion hbQ) : ℤ) :
            ℂ) * hQ.torsion = (-1) ^ L.numComponents *
              (∏ j, exp ((k₀ j : ℂ) * (π * I * a j / 2))) * fA (fun i => π * I * a i / 2)) ∧
      q • s.eulerStructure = E ∧
      cl (hurewiczHom x (Additive.ofMul q)) =
        ∑ j, l j • (QuotientAddGroup.mk (a j) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) ∧
      ∀ j, k j = k₀ j + 2 * l j + 2 * ∑ i, L.linkingMatrix j i * n i := by
  classical
  have : IsManifold (𝓡 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have gl := hk.1
  obtain ⟨cell, hcell3⟩ := hT.exists_cellEquiv
  have hcell' : ∀ b, (cell b).1.card = b.1 + 1 ∧
      RelCWComplex.openCell b.1 b.2 = T.openSimplexImage (cell b).1 :=
    fun b => ⟨(hcell3 b).1, (hcell3 b).2.1⟩
  have := Fintype.ofFinite (Σ n, Cell M n)
  set C := Finset.univ.biUnion fun i => Q (Sum.inl i) with hCdef
  have hd : ∀ a b, a ≠ b → Disjoint (T.simplex (Q a)) (T.simplex (Q b)) := fun a b hab => by
    have himage : ∀ a, T.simplex (Q a) =
        h '' range (fun t => Link.coresLinkTubes δ ψ σ τU a (t, 0)) := by
      rintro (i | j)
      · simp only [Link.coresLinkTubes, Sum.elim_inl, squeeze_zero, S.image_core]
      · simp only [Link.coresLinkTubes, Sum.elim_inr, S.isOpenTubeFamily.core, S.image_link]
    rw [himage, himage, disjoint_image_iff h.injective, Set.disjoint_left]
    rintro _ ⟨t, rfl⟩ ⟨u, hu⟩
    exact hab (S.eq_imp b a _ _ hu).1.symm
  obtain ⟨hCs, hCf⟩ := T.toTriangulation.simplex_biUnion_of_disjoint hd S.exists_subset
    (Finset.univ.image Sum.inl)
  have hC : ∀ t ∈ T.complex.faces, t ⊆ C ↔ ∃ i, t ⊆ Q (Sum.inl i) := fun t ht => by
    refine ⟨fun htC => ?_, fun ⟨i, hi⟩ => hi.trans
      (Finset.subset_biUnion_of_mem (fun i => Q (Sum.inl i)) (Finset.mem_univ i))⟩
    obtain ⟨a, ha, hta⟩ := hCf t ht (htC.trans Finset.image_biUnion.ge)
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    exact ⟨i, hta⟩
  have hgh : ∀ i, g '' range (fun t => σ i (t, squeeze (δ i) 0)) = T.simplex (Q (Sum.inl i)) :=
    fun i => by
      rw [← S.image_core i, ← range_comp, ← range_comp]
      refine congrArg range (funext fun t => ?_)
      have h1 := S.tori_apply_tube i t 0
      have h2 := S.apply_tube (Sum.inl i) t 0
      simp only [Link.coresLinkTubes, Sum.elim_inl, squeeze_zero] at h1 h2
      simp only [comp_apply, squeeze_zero, h1, h2]
  have hcore : g '' tubeCores (fun i q => σ i (q.1, squeeze (δ i) q.2)) = T.simplex C := by
    have hCs' : T.simplex C = ⋃ i, T.simplex (Q (Sum.inl i)) := by
      rw [hCdef, ← Finset.image_biUnion, hCs]
      simp
    rw [hCs', tubeCores, image_iUnion]
    exact iUnion_congr hgh
  obtain ⟨φ, e, pt, hpt, hφ', hφC, he, hcen, hdata⟩ :=
    ha.exists_flagSweep_data hEu hF hne S hτ hk hfA.1 cell hcell3 hCdef hcore
  -- the carried cores and the cut
  obtain ⟨Ψ, hΨ, -, hΨ0, hΨ1, -⟩ := id hφ'
  have hφhom : ((φ.toHomeomorph : M ≃ₜ M) : C(M, M)).Homotopic (ContinuousMap.id M) :=
    ⟨(⟨{ toFun := fun p => Ψ (p.1 : ℝ) p.2
         continuous_toFun := hΨ.continuous.comp
           ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd) },
        fun y => hΨ0 y, fun y => congrFun hΨ1 y⟩ :
      ContinuousMap.Homotopy (ContinuousMap.id M) (φ.toHomeomorph : C(M, M))).symm⟩
  let m : M ≃ₜ M := g.trans φ.toHomeomorph
  have hm : (m : C(M, M)).Homotopic (ContinuousMap.id M) := hφhom.comp S.tori_homotopic
  obtain ⟨sgn, δc, hsgn, hδc, hδr, hδi, hδd, hφδ⟩ := ha.exists_carried_cores gl m hm
  have hrange : ∀ i, range (δc i) = T.simplex (Q (Sum.inl i)) := fun i => by
    rw [hδr, ← hgh i, ← range_comp, ← range_comp]
    refine congrArg range (funext fun t => ?_)
    exact hφC _ ((hgh i).subset.trans (image_mono (preimage_mono (closedSimplex_mono
      (Finset.subset_biUnion_of_mem (fun i => Q (Sum.inl i)) (Finset.mem_univ i)))))
        ⟨_, ⟨t, rfl⟩, rfl⟩)
  have hiff : ∀ b : Σ n, Cell M n,
      EulerSpider.CircleCut.OffCircles δc b ↔ ¬(cell b).1 ⊆ C := fun b => by
    obtain ⟨z, hz, hzb⟩ := (hcell' b).2.subset (cellCenter_mem_openCell b)
    rw [hC _ (cell b).2, not_exists]
    refine forall_congr' fun i => not_congr ⟨fun hs v hv => ?_, fun hs => ?_⟩
    · rw [hrange] at hs
      by_contra hvQ
      have h0 := ((Triangulation.mem_simplex_iff_weights _).1
        (hs (cellCenter_mem_openCell b))).2 v hvQ
      rw [← hzb] at h0
      simp only [Triangulation.weights, Homeomorph.symm_apply_apply] at h0
      exact (hz.2 v hv).ne' h0
    · rw [hrange, (hcell' b).2]
      rintro _ ⟨w, hw, rfl⟩
      exact ⟨w, closedSimplex_mono hs hw.1, rfl⟩
  have : PathConnectedSpace M := by
    have : LocallyPathConnectedSpace M :=
      ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
    exact pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hVu : IsPathConnected (univ : Set ↥L.toLink.complement) :=
    pathConnectedSpace_iff_univ.1
      (isPathConnected_iff_pathConnectedSpace.1 L.toLink.isPathConnected_complement)
  -- a mark off the cores as base point
  obtain ⟨z₁, hz₁⟩ := L.toLink.isPathConnected_complement.nonempty
  obtain ⟨t₁, ht₁, hz₁t⟩ := mem_iUnion₂.1
    (T.homeo.symm (e (L.toLink.complementMap ⟨z₁, hz₁⟩) : M)).2
  have ht₁C : ¬(cell (cell.symm ⟨t₁, ht₁⟩)).1 ⊆ C := fun h' => by
    rw [cell.apply_symm_apply] at h'
    exact (e (L.toLink.complementMap ⟨z₁, hz₁⟩)).2
      ⟨_, closedSimplex_mono h' hz₁t, T.homeo.apply_symm_apply _⟩
  obtain ⟨y₀, hy₀⟩ := hcen _ ht₁C
  obtain ⟨q₀, -⟩ := EulerStructure.exists_spider (e (L.toLink.complementMap y₀) : M) E
  obtain ⟨s, ⟨K⟩, e₀, hend, r, harcs, -⟩ := SmoothTriangulation.exists_circleCut_space_arcs cell
    hcell' e pt hpt δc hδi hδd hrange hC hVu (mem_univ y₀)
    (fun b hb => (hcen b hb).imp fun z hz => ⟨mem_univ _, hz⟩) q₀
  have hsum : ∑ b : {b : Σ n, Cell M n // ¬(cell b).1 ⊆ C}, (-1 : ℤ) ^ b.1.1 = 0 := by
    have := Fintype.ofFinite (Subtype (EulerSpider.CircleCut.OffCircles δc))
    refine Eq.trans ?_ (K.exists_eulerChain (fun b => (s.arc b.1).out)
      fun b => Quotient.out_eq _).1
    exact (Fintype.sum_equiv (Equiv.subtypeEquivRight hiff) _ _ fun b => rfl).symm
  obtain ⟨A, B, Sp, θ, W, kTop, hW, hθ, hyA, hzA, hVB, hA, qh, l, n, hq, hl, hkk⟩ :=
    hdata sgn δc hsgn hδc hiff ⟨_, ht₁C⟩ hy₀ s K hsum e₀ hend r harcs
  obtain ⟨μ, hμc, hμ⟩ :=
    (T.toTriangulation.isSimplicialCells cell hcell').exists_sign_cellCongr_simplexOf
  obtain ⟨hR, π', hmap, hπ, hcut⟩ := ha.exists_circleCut_signedTorsion_eq cell hcell' hτ gl ha' e
    (gl.homotopic_exteriorMap e _ hm fun p => he p) rfl K hrange hC hμ
  obtain ⟨hbC, hbQ, hpos, hsign, D, hD, hB⟩ := SpatialFramedLink.exists_cutBasis_sign hT hF hne S hU
    hlk hτ₀ g₀ hτ gl hη hfA cell hcell' hφ' e he hW hpt hμc hsgn hδc K hR π' hmap hπ
  have hz := hcut hbQ (mapHomologyBasis _ hmap hbQ)
    (by simp only [Module.Basis.det_self, Finset.prod_const_one, zero_lt_one]) W θ hW hθ pt hpt
    hsum e₀ hend r harcs hyA hzA hVB kTop hfA.1.continuousOn hA D hD hB
  exact ⟨_, δc, s, K, hbC, hbQ, _, qh, l, n, fun i γ hγ => hφδ i _ γ hγ, hpos, hsign, hz, hq, hl,
    hkk⟩

end SpatialFramedLink

namespace SpatialFramedLink

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [CompactSpace M]
  [ConnectedSpace M] [CWComplex (univ : Set M)] [RelCWComplex.Finite (univ : Set M)]
  {o : ManifoldOrientation (𝓡 3) M} {L : SpatialFramedLink}
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M}
  {c : singularHomology 1 M →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
  {a : Fin L.numComponents → ℂ}

/-- **The torsion of a surgery at a charge.** -/
theorem IsMeridianLift.isTuraevTorsion_of_hasCharge (T : SmoothTriangulation 3 M)
    {e : EulerStructure M} {u : NonsingularVectorField 3 M} (hu : T.Corresponds e u)
    {η : HomologyOrientation M} (hη : IsCanonicalHomologyOrientation o η) (x : M) (hc : c ≠ 0)
    (hτ : L.toLink.HasTubeFramings τ L.framingNumber) {k : Fin L.numComponents → ℤ}
    (hk : L.toLink.HasCharge o τ ψ σ u k) (ha : L.IsMeridianLift ψ c a)
    (ha' : ∀ i, ∀ j : ℤ, a i ≠ 2 * j) {fA : (Fin L.numComponents → ℂ) → ℂ}
    (hfA : L.toLink.IsAlexanderConwayFunction fA) :
    IsTuraevTorsion (phaseCharacter (c.comp (hurewiczHom x))) e η
      ((-1) ^ L.sigmaPos *
        (∏ j, exp ((k j : ℂ) * (π * I * a j / 2)) / (exp (π * I * a j) - 1)) *
        fA (fun j => π * I * a j / 2)) := by
  have : IsManifold (𝓡 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨U, hU, hUL, hlk⟩ := Link.exists_knot_linking_one L ∅ finite_empty
  rw [union_empty] at hUL
  obtain ⟨δ, τU, T', X, Q, f, d, h, g, T'', X'', F, hk', S, hT', hT'u, -, -, hlin, hne, hinj, -,
    hchain, -⟩ := hk.exists_shiftedSetup hu U.toLink hUL
  have hF : T'.IsFlagSubdivision T'' F := ⟨hlin, hne, hinj, fun s hs => ((hchain s).1 hs).2⟩
  obtain ⟨x₁, δc, s, K, hbC, hbQ, k₀, q, l, n, hδc, hpos, hsign, hz, hq, hl, hkk⟩ :=
    @exists_torsion_parts M _ _ _ _ _ _ X.cw X.finite_space T' T'' o L U.toLink τ ψ σ δ τU Q f d h g
      F c a fA hT' (X.eulerEquiv e) u hT'u hF (hk.1.numComponents_ne_zero hc) S hU hlk
      hτ hk.1 (hτ.shrink S.pos) k hk' η hη ha ha' hfA
  exact (ha.isTuraevTorsion_of_circleCut hτ hk.1 ha' X hδc K hpos hsign hz hq hl hkk
    ).phaseCharacter_changeBasePoint c x

end SpatialFramedLink

end Canon
