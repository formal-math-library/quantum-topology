import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.PointAtInfinity
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MiddleWindingsSetup
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ShiftedSetupCores
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CoreHalfEdges
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.ExteriorFlags
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.ExteriorValues
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.MiddleConstants
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.RibbonSpanned

/-!
# The monomial of the simplices off the cores of a surgery

At a setup of a surgery let the linking values of the segments between the flags into the cores be
the sweeps of chains spanned by ribbons. Then these flags have constant real torsion, so the
simplices off the cores, twisted by linking values, have for torsion the Alexander–Conway function
times the monomial of the two sums of segments to the flags.

## Main results

* `Canon.SpatialFramedLink.exists_sign_torsion_cores_eq_exp_mul`
-/

noncomputable section

open Set Function Complex Topology
open scoped Manifold ContDiff
open Canon.BasedChainComplex (IsSquareZero twist ofFaces)
open Canon.SolidTorusCore

namespace Canon.SpatialFramedLink

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [CompactSpace M]
  [ConnectedSpace M] {T T' : SmoothTriangulation 3 M} {o : ManifoldOrientation (𝓡 3) M}
  {L : SpatialFramedLink} {U : Link}
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M} {δ : Fin L.numComponents → ℝ}
  {τU : Fin U.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  {Q : Fin L.numComponents ⊕ Fin U.numComponents → Finset (Fin T.numVertices)}
  {f : Fin L.numComponents ⊕ Fin U.numComponents → C(ℝ, ℂ)}
  {c : Fin L.numComponents ⊕ Fin U.numComponents → ℝ × ℝ → ℂ} {h g : M ≃ₜ M}
  {F : Fin T'.numVertices → Finset (Fin T.numVertices)}
  {fA : (Fin L.numComponents → ℂ) → ℂ}

open Classical in
/-- **The monomial off the cores.** With linking values of paths in the simplices, the sweeps of
chains spanned by ribbons between the flags into the cores, as exponents, the simplices off the
cores are acyclic where the Alexander–Conway function is not zero, and have with one sign the
monomial of the segments from the last and the first faces to the flags times it. -/
theorem exists_sign_torsion_cores_eq_exp_mul (hF : T.IsFlagSubdivision T' F)
    (S : Link.IsShiftedSetup δ ψ σ τU T Q f c h g)
    (gl : L.toLink.IsSurgeryGluing o (fun i q => τ i (q.1, squeeze (δ i) q.2)) ψ
      (fun i q => σ i (q.1, squeeze (δ i) q.2)))
    (hfA : L.toLink.IsUnsignedAlexanderConwayFunction fA)
    {C : Finset (Fin T.numVertices)}
    (hC : C = Finset.univ.biUnion fun i => Q (Sum.inl i))
    {φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} (hφ : IsIsotopicToIdIn (𝓡 3) (T.simplex C)ᶜ φ)
    (e : ↥(L.toLink.sphereImage)ᶜ ≃ₜ ↥(T.simplex C)ᶜ) (he : ∀ q, (e q : M) = φ (g (ψ q)))
    {W : ↥(T.simplex C)ᶜ → ↥(T.simplex C)ᶜ → Fin L.numComponents → ℤ}
    {θ : ↥(T.simplex C)ᶜ → Fin L.numComponents → ℤ}
    (hW : ∀ s ∈ T.complex.faces, ∀ (x y : ↥(T.simplex C)ᶜ) (γ : Path x y),
      (∀ t, (γ t : M) ∈ T.simplex s) → ∀ i, W x y i =
        -L.toLink.linkingCocycle i (Hurewicz.pathSimplex (γ.map e.symm.continuous)) +
          θ y i - θ x i)
    {pt : {s // s ∈ T.complex.faces} → ↥(T.simplex C)ᶜ}
    (hpt : ∀ s, ¬s.1 ⊆ C → (pt s : M) = T.extend (simplexBarycentre s.1))
    {bf : EndingFlag (fun r s : {s // s ∈ T.complex.faces} => r.1 ⊂ s.1)
      (fun s => ¬s.1 ⊆ C) 3 → ↥(T.simplex C)ᶜ}
    (hbf : ∀ φ', (bf φ' : M) = T'.extend (simplexBarycentre (EndingFlag.simplexOf F φ')))
    (St : Fin L.numComponents → ShiftedTube M)
    (hSt : ∀ i, (St i).tube = fun q => σ i (q.1, squeeze (δ i) q.2))
    (hgt : ∀ i x, g ((St i).tube x) = (St i).tube ((St i).shift x))
    (hcore : g '' tubeCores (fun i q => σ i (q.1, squeeze (δ i) q.2)) = T.simplex C)
    (hq₀ : T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C)
      (φ (g (ψ SphereThree.northPole))) < 1 / 4)
    {Sp : Fin L.numComponents → singularChains (EuclideanSpace ℝ (Fin 3)) 2}
    (hSp : T.IsRibbonSpanned T' F C St (fun z => φ (g (ψ (toSphereThree z))))
      L.toLink.complement Sp)
    (hsweep : ∀ r s, r.first.1 ⊆ C → EndingFlag.incidence r s ≠ 0 →
      ∀ γ : SingularSimplex ↥L.toLink.complement 1,
      (∀ x, φ (g (ψ (toSphereThree (γ x : (EuclideanSpace ℝ (Fin 3)))))) =
        T'.extend (x.1 0 • simplexBarycentre (EndingFlag.simplexOf F r) +
          x.1 1 • simplexBarycentre (EndingFlag.simplexOf F s))) →
      ∀ i, -W (bf s) (bf r) i = FieldDegree.sweepDegree (Sp i)
        (SingularSimplex.toChain ((subtypeInclusion L.toLink.complement).comp γ))) :
    ∃ ε : ℤˣ, ∀ u : Fin L.numComponents → ℂ, (∀ i, exp (2 * u i) ≠ 1) →
      ∀ hQ : IsSquareZero (fun s : {s : {s // s ∈ T.complex.faces} // ¬s.1 ⊆ C} => s.1.1.card - 1)
        fun r s => (twist (fun r s : {s // s ∈ T.complex.faces} => simplexIncidence r.1 s.1)
          (fun r s => exponentChar u (-W (pt s) (pt r))) r.1 s.1 : ℂ),
      ((ofFaces _ _ hQ).IsAcyclic ↔ fA u ≠ 0) ∧ ∀ hA : (ofFaces _ _ hQ).IsAcyclic,
        hA.torsion = ((ε : ℤ) : ℂ) * exp (∑ i,
          ((-(∑ s : EndingFlag (fun r s : {s // s ∈ T.complex.faces} => r.1 ⊂ s.1)
                (fun s => ¬s.1 ⊆ C) 3, (-1 : ℤ) ^ s.deg • W (pt s.last) (bf s)) +
            ∑ s : {f : EndingFlag (fun r s : {s // s ∈ T.complex.faces} => r.1 ⊂ s.1)
                (fun s => ¬s.1 ⊆ C) 3 // ¬f.first.1 ⊆ C},
              (-1 : ℤ) ^ s.1.deg • W (pt s.1.first) (bf s.1)) i : ℂ) * u i) * fA u := by
  have : IsManifold (𝓡 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact
      (EuclideanSpace ℝ (Fin 3)) M
  have : Nonempty M := ConnectedSpace.toNonempty
  -- the faces spanned in the cores are vertices and edges
  have hcard : ∀ s ∈ T.complex.faces, s ⊆ C → s.card ≤ 2 := fun s hs hsC => by
    refine ShiftedTube.card_le_two_of_subset (S := St) (fun i j p q _ _ hpq => ?_)
      (fun q => ?_) hs hsC
    · simp only [hSt] at hpq
      exact Sum.inl_injective (S.eq_imp (Sum.inl i) (Sum.inl j) _ _ hpq).1
    · rw [T.offWeight_compl_eq_zero_iff, ← hcore]
      have hpt₀ : ∀ i t, g (σ i (t, squeeze (δ i) 0)) = (St i).tube (t, (St i).curve t) :=
        fun i t => by
        have h₁ := hgt i (t, 0)
        rw [ShiftedTube.shift_apply] at h₁
        simpa [hSt, (St i).family_zero] using h₁
      simp only [tubeCores, image_iUnion, mem_iUnion, mem_image, mem_range]
      exact ⟨fun ⟨i, _, ⟨t, rfl⟩, e'⟩ => ⟨i, t, (hpt₀ i t).symm.trans e'⟩,
        fun ⟨i, t, e'⟩ => ⟨i, _, ⟨t, rfl⟩, (hpt₀ i t).trans e'⟩⟩
  obtain ⟨oK, hK, -⟩ := T.exists_isCoreComplex (isOrientableManifold_of_manifoldOrientation o)
    (manifoldBoundary_eq_empty_iff.2 manifoldInterior_eq_univ_of_chartedSpace) hcard
  obtain ⟨⟨oE, hE⟩, hunit, haug⟩ := T.exists_faces_isExactAbove o
  -- the components of the cores
  have hcont : ∀ i, Continuous fun t => σ i (t, 0) := fun i => by
    have h₁ : Continuous fun q : ℝ × ℂ => σ i (q.1, squeeze (δ i) q.2) :=
      continuous_iff_continuousAt.2 fun q =>
        (gl.solid_localDiffeomorph i q).contMDiffAt.continuousAt
    simpa [comp_def, squeeze_zero] using
      h₁.comp (continuous_id.prodMk (continuous_const (y := (0 : ℂ))))
  have hper : ∀ i, Periodic (fun t => σ i (t, 0)) 1 := fun i t => by
    simpa [squeeze_zero] using gl.solid_periodic i t 0
  have hQC : ∀ i, Q (Sum.inl i) ⊆ C := fun i =>
    hC ▸ Finset.subset_biUnion_of_mem (fun i => Q (Sum.inl i)) (Finset.mem_univ i)
  -- the band in space
  have hlast : ∀ r, (bf r : M) ∈ T.simplex r.last.1 := fun r => by
    have hrange : ∀ s : {s // s ∈ T.complex.faces}, ∃ v, F v = s.1 := fun s => hF.exists_vertex s.2
    have hne := EndingFlag.simplexOf_nonempty (face := fun s : {s // s ∈ T.complex.faces} => s.1)
      hrange (f := r)
    rw [hbf r, hF.simplex_eq, T'.toTriangulation.extend_apply
      ⟨_, mem_iUnion₂.2 ⟨_, hF.simplexOf_mem_faces r,
        simplexBarycentre_mem_closedSimplex hne⟩⟩, Triangulation.mem_simplex_iff_weights]
    simpa [Triangulation.weights] using closedSimplex_mono
      (fun v hv => Finset.mem_filter.2
        ⟨Finset.mem_univ v, (EndingFlag.first_subset_of_mem hv).2⟩)
      (simplexBarycentre_mem_closedSimplex hne)
  have hpt' : ∀ s : {s // s ∈ T.complex.faces}, ¬s.1 ⊆ C → (pt s : M) ∈ T.simplex s.1 :=
    fun s hs => by
    have hm := simplexBarycentre_mem_closedSimplex (T.complex.isRelLowerSet_faces s.2).1
    rw [hpt s hs, T.toTriangulation.extend_apply ⟨_, mem_iUnion₂.2 ⟨_, s.2, hm⟩⟩]
    exact ⟨_, hm, rfl⟩
  let rd : C(↥L.toLink.complement, M) :=
    ⟨fun z => e (L.toLink.complementMap z), continuous_subtype_val.comp
      (e.continuous.comp L.toLink.complementMap.continuous)⟩
  have hrd : IsEmbedding rd :=
    IsEmbedding.subtypeVal.comp (e.isEmbedding.comp
      (.of_comp L.toLink.complementMap.continuous continuous_subtype_val
        (isOpenEmbedding_toSphereThree.isEmbedding.comp IsEmbedding.subtypeVal)))
  have hrd' : ∀ z : ↥L.toLink.complement, rd z = φ (g (ψ (toSphereThree z))) := fun z => he _
  have hrange : T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) ⁻¹' Icc (1 / 4 : ℝ) (3 / 4) ⊆
      range rd := fun q hq => by
    have hqC : q ∈ (T.simplex C)ᶜ := fun hmem => by
      have h₁ : (1 / 4 : ℝ) ≤ 0 := (hF.offWeight_eq_zero_iff C q).2 hmem ▸ hq.1
      norm_num at h₁
    have hN : (e.symm ⟨q, hqC⟩ : SphereThree) ≠ SphereThree.northPole := fun hn => by
      have h₁ : q = φ (g (ψ SphereThree.northPole)) := by
        rw [← hn, ← he, e.apply_symm_apply]
      exact (h₁ ▸ hq₀).not_ge hq.1
    obtain ⟨z, hz⟩ := L.toLink.exists_complementMap_comp
      (ContinuousMap.const Unit (e.symm ⟨q, hqC⟩)) fun _ => hN
    refine ⟨z (), ?_⟩
    have h₂ : L.toLink.complementMap (z ()) = e.symm ⟨q, hqC⟩ := DFunLike.congr_fun hz ()
    show (e (L.toLink.complementMap (z ())) : M) = q
    rw [h₂, e.apply_symm_apply]
  have hinter : ∀ X : Set M, Subtype.val '' (rd ⁻¹' X) =
      L.toLink.complement ∩ (fun z => φ (g (ψ (toSphereThree z)))) ⁻¹' X := fun X => by
    ext z
    refine ⟨fun ⟨z', hz', e'⟩ => e' ▸ ⟨z'.2, ?_⟩, fun ⟨hz, hzX⟩ => ⟨⟨z, hz⟩, ?_, rfl⟩⟩
    · rwa [mem_preimage, ← hrd']
    · rwa [mem_preimage, hrd']
  -- the ribbons
  obtain ⟨κ, _, R, k, d, hR, hgen, -, n, Rb, S₀, hRb, hRbV, hS₀, hSpeq, -, hw⟩ := hSp
  choose b hb using fun l i => show ∃ x : {s // s ∈ T.complex.faces}, x.1 = d l i ∩ d l (i + 1) from
    ⟨⟨_, ((hR l).1.wall i).1.mem⟩, rfl⟩
  choose t ht using fun l i => show ∃ x : {s // s ∈ T.complex.faces}, x.1 = d l i from
    ⟨⟨_, ((hR l).1.tet i).1.mem⟩, rfl⟩
  let G := fun r s : EndingFlag (fun r s : {s // s ∈ T.complex.faces} => r.1 ⊂ s.1)
    (fun s => ¬s.1 ⊆ C) 3 => -W (bf s) (bf r)
  have hG : ∀ r s, r.first.1 ⊆ C → EndingFlag.incidence r s ≠ 0 →
      ∀ γ : SingularSimplex ↥L.toLink.complement 1,
      (∀ x, rd (γ x) = T'.extend (x.1 0 • simplexBarycentre (EndingFlag.simplexOf F r) +
        x.1 1 • simplexBarycentre (EndingFlag.simplexOf F s))) →
      ∀ i, G r s i = FieldDegree.sweepDegree (∑ l, n l i • Rb l + S₀ i)
        (SingularSimplex.toChain ((subtypeInclusion L.toLink.complement).comp γ)) :=
    fun r s hr hrs γ hγ i => by
      rw [← hSpeq]
      exact hsweep r s hr hrs γ (fun x => (hrd' _).symm.trans (hγ x)) i
  obtain ⟨χ, -, hoff, hGχ⟩ := hF.exists_middle_crossings (δ := 1 / 4) (by norm_num) R hR hrd hrange
    (Rb := Rb) (fun l => hinter _ ▸ hRb l) (fun l => hinter _ ▸ hRbV l) (S₀ := S₀)
    (fun i => hinter _ ▸ hS₀ i) n G hG hb ht
  -- on flags with the same faces off the cores the values vanish
  have hG₀ : ∀ r s, r.first.1 ⊆ C → EndingFlag.incidence r s ≠ 0 →
      EndingFlag.restFaces (face := fun s : {s // s ∈ T.complex.faces} => s.1) r =
        EndingFlag.restFaces s → G r s = 0 := fun r s hr hrs hrest => by
    rw [hGχ r s hr hrs]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [hoff l r s hr hrs ⟨fun h' => ⟨(EndingFlag.first_subset_of_incidence
        (face := fun s : {s // s ∈ T.complex.faces} => s.1) hrs).trans h'.1,
      (EndingFlag.restFaces_iff (face := fun s : {s // s ∈ T.complex.faces} => s.1) hrest).1 h'.2⟩,
      fun h' => ⟨hr, (EndingFlag.restFaces_iff
        (face := fun s : {s // s ∈ T.complex.faces} => s.1) hrest).2 h'.2⟩⟩, zero_smul]
  obtain ⟨comp, hcomp, K, hKc⟩ := hF.exists_middle_constants hK hE hunit
    (C₁ := fun i => Q (Sum.inl i)) hQC (fun i _ => S.subset_of_inter_nonempty hC i)
    (fun v hv => by simpa [hC] using hv)
    (fun i j v hi hj => by
      by_contra hij
      exact Finset.disjoint_left.1 (S.disjoint_vertices (mt (fun e' => Sum.inl_injective e') hij))
        hi hj)
    (S.card_edges_eq_two hC hcont hper) (S.reflTransGen_edges hC hcont)
    (δ := 1 / 4) (by norm_num) R hR hb ht hrd hrange
    (Rb := Rb) (fun l => hinter _ ▸ hRb l) (fun l => hinter _ ▸ hRbV l) (S₀ := S₀)
    (fun i => hinter _ ▸ hS₀ i) n (P := fun l => n l ≠ 0) (fun l hl => not_not.1 hl)
    (fun l hl => by
      obtain ⟨w, hadd, hsum⟩ := hw l hl
      refine ⟨fun x y => w x.1 y.1, fun x y z hx hxC hxy hyz =>
        hadd _ _ _ ⟨x.2, hx, hxC⟩ y.2 z.2 hxy hyz, ?_⟩
      simp only [EndingFlag.windingSum, hb, ht]
      simpa [Finset.sum_sub_distrib] using hsum)
    G hG fun j u hu => S.exists_windingSum_exponentChar_ne_one gl hF
      (isOrientableManifold_of_manifoldOrientation o)
      (manifoldBoundary_eq_empty_iff.2 manifoldInterior_eq_univ_of_chartedSpace) hcard j (hQC j)
      (fun _ => S.subset_of_inter_nonempty hC j) hφ e he hW hbf (fun _ _ _ _ => rfl)
      (fun r s hr => hG₀ r s (hr.trans (hQC j))) hgen hb ht (hu j)
  exact hF.exists_sign_torsion_off_eq_exp_mul C hE hunit haug gl.tubes e W θ hW pt hpt' bf hlast
    comp hcomp K hKc hfA

end Canon.SpatialFramedLink

end
