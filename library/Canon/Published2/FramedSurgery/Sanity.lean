/-
Tests for surgery equivalence of oriented 3-manifolds and for surgery presentations.
-/
import Canon.Export.CGP.SpherePresentation
import Canon.Published2.FramedSurgery
import Canon.Lemmas.Clasper.FramedDehn
import Canon.Lemmas.Clasper.TubeSurgery
import Canon.Lemmas.Kirby.FennRourkeWitness
import Canon.Lemmas.Kirby.SurgeryExamples
import Canon.Lemmas.Kirby.SurgeryMirror
import Canon.Lemmas.Kirby.SurgeryUnknot
import Canon.Lemmas.Kirby.TubeTrace
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Manifold3.DehnSurgeryTube
import Canon.Lemmas.Manifold3.OrientedSurgeryClosed
import Canon.Lemmas.Manifold3.OrientedSurgeryDual
import Canon.Lemmas.Manifold3.RationalSurgeryHomology
import Canon.Lemmas.Manifold3.SlamDunk.Basic
import Canon.Lemmas.Manifold3.UnitFramedBracket
import Canon.Lemmas.Manifold3.UnknotSurgeryMirror
import Canon.Lemmas.Surgery.UnknotTubeSurgery

/-!
# Tests for `Published2.FramedSurgery`

* Surgery equivalence is reflexive and symmetric, does not see oriented diffeomorphisms, and agrees
  with surgery along framed solid tori in the sense of `Clasper.IsFramedSurgery`.
* A closed manifold homeomorphic to `S¹ × S²` is surgery equivalent to the 3-sphere, and so are
  closed manifolds with any finitely generated abelian group as their first homology; Euclidean
  space and the union of two 3-spheres are not.
* Manifolds that are surgery equivalent to the 3-sphere have a surgery presentation; the 3-sphere
  and `S¹ × S²` have one. Manifolds with a surgery presentation are compact and connected.
* Presentations of the library, `Export.SurgeryPresentation`, in which the result of surgery is
  identified with the manifold, are surgery presentations.
-/

namespace Published2.FramedSurgery.Sanity

open Manifold3 Metric
open scoped Manifold ContDiff

section Relation

variable {M N P : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P]
  {oM : Manifold.Orientation (𝓡 3) M} {oN : Manifold.Orientation (𝓡 3) N}
  {oP : Manifold.Orientation (𝓡 3) P}

/-- The relation in terms of families of solid tori, each framed by its parallel. -/
private theorem isSurgeryEquivalent_iff :
    IsSurgeryEquivalent oM oN ↔
      ∃ (n : ℕ) (κ : Fin n → ℝ × ℂ → M), Clasper.IsTubeSurgery oM κ oN := by
  constructor
  · rintro ⟨n, L, T, h⟩
    exact ⟨n, fun i => T i, n, Equiv.refl _, L, T, fun _ => rfl, h⟩
  · rintro ⟨n, κ, c, e, L, T, -, h⟩
    exact ⟨c, L, T, h⟩

/-- Every oriented 3-manifold is surgery equivalent to itself, by surgery on the empty link. -/
theorem isSurgeryEquivalent_refl (oM : Manifold.Orientation (𝓡 3) M) :
    IsSurgeryEquivalent oM oM :=
  ⟨0, _, _, Clasper.TubeSurgery.isOrientedDehnSurgery_emptyTube oM _ _⟩

/-- Surgery equivalence is symmetric: surgery on the dual link, which consists of the cores of the
new solid tori, leads back. -/
theorem isSurgeryEquivalent_symm [T2Space N] (h : IsSurgeryEquivalent oM oN) :
    IsSurgeryEquivalent oN oM := by
  obtain ⟨n, L, T, -, hT, e, k, r, s, he, hes, heo, hks, hko, hcov, hdet, hglue⟩ := h
  obtain ⟨K, T', e', hT', he', hes', heo', hcov', -, hglue'⟩ :=
    SurgeryData.exists_dual he hes heo hks
      (fun i x => SurgeryData.bijective_mfderiv_of_preservesAt (hko i x)) hcov hdet hglue
  have hdual : IsOrientedDehnSurgery oN T' s (fun _ => -1) oM :=
    ⟨inferInstance, fun i => by rw [funext (hT' i)]; exact hko i, e', fun i => T i, -r, fun _ => 0,
      he', hes', heo', fun i => T.contMDiff_self i, hT, hcov', fun i => by
        have := hdet i
        simp only [Pi.neg_apply]
        linarith, hglue'⟩
  have h1 : IsOrientedDehnSurgery oN T' (fun i => 0 + -s i * 1) (fun _ => 1) oM :=
    hdual.neg_coefficients fun i => Or.inr ⟨by ring, by ring⟩
  exact ⟨n, K, T'.twist fun i => -s i, h1.twist⟩

/-- Surgery equivalence does not see oriented diffeomorphisms. -/
theorem isSurgeryEquivalent_of_diffeomorphic (h : IsSurgeryEquivalent oM oN)
    (hN : oN.Diffeomorphic oP) : IsSurgeryEquivalent oM oP := by
  obtain ⟨n, κ, hκ⟩ := isSurgeryEquivalent_iff.1 h
  exact isSurgeryEquivalent_iff.2 ⟨n, κ, hκ.congr_right hN⟩

/-- A manifold that is surgery equivalent to a closed manifold is closed. -/
theorem compactSpace_and_t2Space_of_isSurgeryEquivalent [CompactSpace M]
    (h : IsSurgeryEquivalent oM oN) : CompactSpace N ∧ T2Space N := by
  obtain ⟨n, κ, hκ⟩ := isSurgeryEquivalent_iff.1 h
  exact ⟨hκ.compactSpace, hκ.t2Space⟩

/-- Comparison. The manifold `N` is surgery equivalent to `M` exactly if a map and new solid tori
present it as the result of surgery along the solid tori of some tube of a link in `M`. -/
theorem isSurgeryEquivalent_iff_exists_isFramedSurgery :
    IsSurgeryEquivalent oM oN ↔ ∃ (n : ℕ) (L : Knot.Link (𝓡 3) M n) (T : Knot.Tube L)
      (f : M → N) (ν : Fin n → ℝ × ℂ → N), Clasper.IsFramedSurgery oM (fun i => T i) oN f ν := by
  simp only [IsSurgeryEquivalent, Clasper.isOrientedDehnSurgery_iff_exists_isFramedSurgery]

end Relation

section Sphere

/-- Example. Some closed oriented manifold homeomorphic to `S¹ × S²` is surgery equivalent to the
3-sphere: the surgery is done on a great circle with the framing `0`. -/
theorem exists_isSurgeryEquivalent_sphere_circle_prod_sphere :
    ∃ N : BordismB.ClosedOrientedManifold 3,
      Nonempty (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ N.carrier) ∧
        IsSurgeryEquivalent (Manifold.sphereOrientation 3) N.orientation := by
  obtain ⟨N, h⟩ := exists_closed_isOrientedDehnSurgery
    ⟨sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, Manifold.sphereOrientation 3⟩
    (Knot.SphereTube.tube 0) (Knot.SphereTube.preserves_sphereOrientation 0)
    (p := fun _ => 0) (q := fun _ => 1) fun _ => isCoprime_one_right
  refine ⟨N, ?_, 1, _, _, h⟩
  obtain ⟨-, -, e, k, r, s, he, -, -, hks, hko, hcov, hdet, hglue⟩ := h
  exact Surgery.Unknot.isDehnSurgery_tube_zero.nonempty_homeomorph
    (SurgeryData.isDehnSurgery he.isEmbedding hks
      (fun i x => SurgeryData.bijective_mfderiv_of_preservesAt (hko i x)) hcov hdet hglue)

/-- Example. Every finitely generated abelian group is the first homology of a closed manifold that
is surgery equivalent to the 3-sphere: the surgery is done on a trivial link whose framings are the
orders of the cyclic factors. -/
theorem exists_isSurgeryEquivalent_sphere_abelianization {n : ℕ} (f : Fin n → ℕ) :
    ∃ N : BordismB.ClosedOrientedManifold 3,
      IsSurgeryEquivalent (Manifold.sphereOrientation 3) N.orientation ∧ ∀ x : N.carrier,
        Nonempty (Additive (Abelianization (FundamentalGroup N.carrier x)) ≃+ ∀ i, ZMod (f i)) := by
  obtain ⟨T, hT, hf⟩ := Knot.Tube.exists_preservesOrientation_sphereLinkingNumber_eq
    (Knot.unlink n).toSphere fun i => (f i : ℤ)
  obtain ⟨N, h⟩ := exists_closed_isOrientedDehnSurgery
    ⟨sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, Manifold.sphereOrientation 3⟩ T hT
    (p := fun _ => 0) (q := fun _ => 1) fun _ => isCoprime_one_right
  refine ⟨N, ⟨n, _, T, h⟩, fun x => ?_⟩
  obtain ⟨E⟩ := h.nonempty_abelianization_addEquiv_quotient x
  have hA (j i : Fin n) : surgeryRelationMatrix T (fun _ => 0) (fun _ => 1) j i =
      if j = i then (f i : ℤ) else 0 := by
    rw [surgeryRelationMatrix_apply, Knot.Link.linkingMatrix, Matrix.of_apply]
    by_cases hji : j = i
    · simp [hji, hf]
    · simp [hji, Knot.Link.linkingNumber_unlink]
  let φ : (Fin n → ℤ) →ₗ[ℤ] ∀ i, ZMod (f i) :=
    LinearMap.pi fun i => (Int.castAddHom (ZMod (f i))).toIntLinearMap ∘ₗ LinearMap.proj i
  have hφ : Function.Surjective φ := fun y =>
    ⟨fun i => (ZMod.intCast_surjective (y i)).choose, funext fun i =>
      (ZMod.intCast_surjective (y i)).choose_spec⟩
  have hker : Submodule.span ℤ (Set.range (surgeryRelationMatrix T (fun _ => 0) fun _ => 1)) =
      LinearMap.ker φ := by
    refine le_antisymm (Submodule.span_le.2 ?_) fun v hv => ?_
    · rintro _ ⟨j, rfl⟩
      refine funext fun i => ?_
      show ((surgeryRelationMatrix T (fun _ => 0) (fun _ => 1) j i : ℤ) : ZMod (f i)) = 0
      rw [hA]
      split_ifs <;> simp
    · have hd (i : Fin n) : (f i : ℤ) ∣ v i :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (congrFun hv i)
      choose c hc using hd
      have : v = ∑ j, c j • surgeryRelationMatrix T (fun _ => 0) (fun _ => 1) j := by
        funext i
        simp [hA, hc i, mul_comm]
      rw [this]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  exact ⟨E.trans ((Submodule.quotEquivOfEq _ _ hker).trans
    (φ.quotKerEquivOfSurjective hφ)).toAddEquiv⟩

/-- A manifold that is surgery equivalent to the 3-sphere has a surgery presentation. -/
theorem hasSurgeryPresentation_of_isSurgeryEquivalent {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    {o : Manifold.Orientation (𝓡 3) N}
    (h : IsSurgeryEquivalent (Manifold.sphereOrientation 3) o) : HasSurgeryPresentation N o := by
  obtain ⟨n, L, T, h⟩ := h
  obtain ⟨k, g, h1, h2, h3⟩ := Kirby.Trace.exists_homeomorph_boundary_of_isOrientedDehnSurgery h
  exact ⟨n, ⟨L, fun i => (T.corePair i).sphereLinkingNumber 0 1⟩, inferInstance, T, fun _ => rfl,
    k, g, h1, h2, h3⟩

/-- A framed link in the 3-sphere which is a surgery presentation of a 3-manifold with a chosen
identification makes this manifold one with a surgery presentation. -/
theorem hasSurgeryPresentation_of_surgeryPresentation {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    {o : Manifold.Orientation (𝓡 3) N} (P : Export.SurgeryPresentation o) :
    HasSurgeryPresentation N o := by
  obtain ⟨n, L, g, T, hT, hg⟩ := P
  obtain ⟨k, g, h1, h2, h3⟩ :=
    Kirby.Trace.exists_homeomorph_boundary_of_isOrientedDehnSurgery hg.isOrientedDehnSurgery
  exact ⟨n, L, inferInstance, T, hT, k, g, h1, h2, h3⟩

/-- Example. Every finitely generated abelian group is the first homology of a closed manifold with
a surgery presentation. If the group is not cyclic, a knot does not suffice. -/
theorem exists_hasSurgeryPresentation_abelianization {n : ℕ} (f : Fin n → ℕ) :
    ∃ N : BordismB.ClosedOrientedManifold 3,
      HasSurgeryPresentation N.carrier N.orientation ∧ ∀ x : N.carrier,
        Nonempty (Additive (Abelianization (FundamentalGroup N.carrier x)) ≃+ ∀ i, ZMod (f i)) :=
  let ⟨N, hN, h⟩ := exists_isSurgeryEquivalent_sphere_abelianization f
  ⟨N, hasSurgeryPresentation_of_isSurgeryEquivalent hN, h⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M}

/-- A manifold with a surgery presentation is a compact connected 3-manifold. -/
theorem closed_of_hasSurgeryPresentation (h : HasSurgeryPresentation M o) :
    CompactSpace M ∧ ConnectedSpace M ∧ Module.finrank ℝ E = 3 := by
  obtain ⟨n, L, h⟩ := h
  exact ⟨h.compactSpace, h.connectedSpace, h.finrank_eq⟩

/-- Reversing the orientation keeps surgery presentations: the mirror image of the framed link
presents the reversed manifold. -/
theorem hasSurgeryPresentation_neg (h : HasSurgeryPresentation M o) :
    HasSurgeryPresentation M (-o) := by
  obtain ⟨n, L, h⟩ := h
  exact ⟨n, _, h.mapDiffeo_of_reverses Kirby.conjDiffeomorph
    UnknotSurgery.conjDiffeomorph_preserves_neg⟩

/-- Example. The 3-sphere has a surgery presentation. -/
theorem hasSurgeryPresentation_sphere :
    HasSurgeryPresentation (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (Manifold.sphereOrientation 3) :=
  hasSurgeryPresentation_of_isSurgeryEquivalent (isSurgeryEquivalent_refl _)

/-- Example. The product `S¹ × S²` has a surgery presentation, with any orientation. -/
theorem hasSurgeryPresentation_circle_prod_sphere (o : Manifold.Orientation ((𝓡 1).prod (𝓡 2))
    (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    HasSurgeryPresentation (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) o :=
  ⟨1, _, Kirby.isSurgery_greatCircle_zero o⟩

/-- Non-example. The disjoint union of two 3-spheres has no surgery presentation. -/
theorem not_hasSurgeryPresentation_sum (o : Manifold.Orientation (𝓡 3)
    (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊕ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ¬ HasSurgeryPresentation _ o := fun h => by
  have := (closed_of_hasSurgeryPresentation h).2.1
  have hr : Set.range (Sum.inl : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊕ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = .univ :=
    isClopen_range_inl.eq_univ ⟨_, Knot.SphereTube.greatCircle 0 0, rfl⟩
  obtain ⟨x, hx⟩ := hr.symm ▸ Set.mem_univ (Sum.inr (Knot.SphereTube.greatCircle 0 0))
  cases hx

/-- Non-example. The disjoint union of two 3-spheres is a closed manifold that is not surgery
equivalent to the 3-sphere. -/
theorem not_isSurgeryEquivalent_sphere_sum (o : Manifold.Orientation (𝓡 3)
    (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊕ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ¬ IsSurgeryEquivalent (Manifold.sphereOrientation 3) o := fun h =>
  not_hasSurgeryPresentation_sum o (hasSurgeryPresentation_of_isSurgeryEquivalent h)

/-- Non-example. Euclidean 3-space is not surgery equivalent to the 3-sphere. -/
theorem not_isSurgeryEquivalent_sphere_euclideanSpace
    (o : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
    ¬ IsSurgeryEquivalent (Manifold.sphereOrientation 3) o := fun h =>
  noncompact_univ (EuclideanSpace ℝ (Fin 3))
    (isCompact_univ_iff.2 (compactSpace_and_t2Space_of_isSurgeryEquivalent h).1)

end Sphere

end Published2.FramedSurgery.Sanity
