/-
Surgery along the first meridians of the standard surface.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.CollarGluing
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Existence
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Surgery
import Canon.Other.Proofs.Lemmas.Manifold.SurgeryDiagram.Assembly
import Canon.Other.Proofs.Lemmas.Manifold.SurgeryDiagram.CrossingBands
import Canon.Trisection.Proofs.Standard.Model
import Canon.Trisection.Proofs.Standard.SlabHandlebody

/-!
# Surgery along the first meridians

The first `k` meridians of the standard surface, traversed backwards, pushed to the side where the
function is not negative and framed along the surface, are surgered.  The surface then splits the
manifold into two smooth handlebodies: in the surgered one the first meridians and the other rims
bound discs, in the other one all the meridians.

## Main definitions and results

* `HandleCalculus.Standard.IsSurgeredSplitting`: what is needed of such a splitting.
* `HandleCalculus.Standard.exists_surgeredSplitting`: it exists.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace HandleCalculus.Standard

open Canon Canon.SurgeryDiagram Manifold3

variable {G k : ℕ}

/-- The curves `x` on the standard surface bound discs in the closed side `U` of the collar
`C`. -/
def BoundDiscs {N : Type} [TopologicalSpace N] (m : HandleModel G)
    (C : m.f.ZeroSet × ℝ → N) (U : Set N) (x : Fin G → SimpleClosedCurve (𝓡 2) m.f.ZeroSet) :
    Prop :=
  ∀ i, ∃ D : ℂ → N, ContinuousOn D (closedBall 0 1) ∧ MapsTo D (closedBall 0 1) U ∧
    InjOn D (sphere 0 1) ∧ D '' sphere 0 1 = (fun p => C (p, 0)) '' (x i).range

/-- The first `k` meridians and the other rims. -/
def mixedCurve (m : HandleModel G) (k : ℕ) (i : Fin G) : SimpleClosedCurve (𝓡 2) m.f.ZeroSet :=
  if (i : ℕ) < k then m.sphere.meridian i else m.sphere.rim i

/-- The squeezed collar of the standard surface in the surgered manifold, increasing towards the
negative values of the function. -/
def turnedCollar {N : Type} (m : HandleModel G) (ψ : SphereThree → N) (z : m.f.ZeroSet × ℝ) : N :=
  surgeredCollar ψ m.collar.layerCollar (z.1, -z.2)

/-- The surgered manifold split along the standard surface: `U` is the side of the pushed
meridians. -/
structure IsSurgeredSplitting (m : HandleModel G) (k : ℕ) (N : ClosedOrientedManifold 3)
    (b : Fin k → SignedBand m.f.ZeroSet) (ψ : SphereThree → N.carrier) (U : Set N.carrier) :
    Prop where
  /-- The collar of the side. -/
  isSideCollar : IsSideCollar (turnedCollar m ψ) U
  /-- The collar is positive, the surface oriented with the decrease of the function. -/
  isOrientationPreserving : IsOrientationPreserving
    ((-m.orientation).prod ManifoldOrientation.real) N.orientation (turnedCollar m ψ)
  /-- The closed side is a smooth handlebody. -/
  isSmoothHandlebody : IsSmoothHandlebody G (closure U)
  /-- So is the rest. -/
  isSmoothHandlebody_compl : IsSmoothHandlebody G (closure (closure U)ᶜ)
  /-- The first meridians and the other rims bound discs in the closed side. -/
  discs : BoundDiscs m (turnedCollar m ψ) (closure U) (mixedCurve m k)
  /-- The meridians bound discs in the rest. -/
  discs_compl : BoundDiscs m (turnedCollar m ψ) (closure (closure U)ᶜ) m.sphere.meridian
  /-- The manifold is glued from the sphere along the pushed cores. -/
  exists_gluing : ∃ (hb : Pairwise (Disjoint on fun i => range (b i).band))
    (τ : Fin k → ℝ × ℂ → N.carrier),
    (surfaceLink m.collar.layerCollar b hb).toLink.IsSurgeryGluing N.orientation
      (surfaceTube m.collar.layerCollar b) ψ τ
  /-- The cores are the first meridians backwards. -/
  exists_core : ∀ i : Fin k, ∃ (h : (i : ℕ) < G) (t₀ : ℝ),
    ∀ t, (b i).band (t, 0) = m.sphere.meridian ⟨i, h⟩ (-(t + t₀))

/-- A slab gives its middle disc. -/
theorem exists_disc_of_slab {M : Type*} [TopologicalSpace M]
    {e : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × Icc (-1 : ℝ) 1 → M} (he : IsEmbedding e)
    {U : Set M} (hU : range e ⊆ U) :
    ∃ D : ℂ → M, ContinuousOn D (closedBall 0 1) ∧ MapsTo D (closedBall 0 1) U ∧
      InjOn D (sphere 0 1) ∧ D '' sphere 0 1 =
        e '' {w | ‖(w.1 : EuclideanSpace ℝ (Fin 2))‖ = 1 ∧ (w.2 : ℝ) = 0} := by
  set κ := Complex.orthonormalBasisOneI.repr
  let t₀ : Icc (-1 : ℝ) 1 := ⟨0, by norm_num⟩
  let v₀ : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨0, mem_closedBall_self zero_le_one⟩
  have : Nonempty M := ⟨e (v₀, t₀)⟩
  set D : ℂ → M := extend (fun v : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 => κ.symm v.1)
    (fun v => e (v, t₀)) fun _ => e (v₀, t₀)
  have hD : ∀ v : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, D (κ.symm v.1) = e (v, t₀) :=
    fun v => (κ.symm.injective.comp Subtype.val_injective).extend_apply _ _ v
  have hκ : ∀ z ∈ closedBall (0 : ℂ) 1, ∃ v : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      κ.symm v.1 = z := fun z hz => ⟨⟨κ z, by
    rwa [mem_closedBall_zero_iff, κ.norm_map, ← mem_closedBall_zero_iff]⟩, κ.symm_apply_apply z⟩
  refine ⟨D, ?_, fun z hz => ?_, fun z hz w hw h => ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict,
      show (closedBall (0 : ℂ) 1).domRestrict D = fun z : closedBall (0 : ℂ) 1 =>
        e (⟨κ z.1, by
          rw [mem_closedBall_zero_iff, κ.norm_map, ← mem_closedBall_zero_iff]
          exact z.2⟩, t₀) from funext fun z => by
        rw [← hD]
        simp [domRestrict]]
    exact he.continuous.comp
      (((κ.continuous.comp continuous_subtype_val).subtype_mk _).prodMk continuous_const)
  · obtain ⟨v, rfl⟩ := hκ z hz
    exact hD v ▸ hU (mem_range_self _)
  · obtain ⟨v, rfl⟩ := hκ z (sphere_subset_closedBall hz)
    obtain ⟨v', rfl⟩ := hκ w (sphere_subset_closedBall hw)
    rw [hD, hD] at h
    rw [show v = v' from congrArg Prod.fst (he.injective h)]
  · ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨v, rfl⟩ := hκ z (sphere_subset_closedBall hz)
      exact ⟨(v, t₀), ⟨by simpa [κ.symm.norm_map] using mem_sphere_zero_iff_norm.1 hz, rfl⟩,
        (hD v).symm⟩
    · rintro ⟨⟨v, t⟩, ⟨hv, (ht : (t : ℝ) = 0)⟩, rfl⟩
      exact ⟨κ.symm v.1, by simpa [κ.symm.norm_map] using hv,
        (hD v).trans (by rw [show t = t₀ from Subtype.ext ht])⟩

/-- The first meridians and the other rims as a maximal cut system. -/
theorem exists_mixedSystem (m : HandleModel G) (k : ℕ) :
    ∃ x : CutVertex G m.f.ZeroSet, x.curve = mixedCurve m k := by
  refine ⟨CutVertex.ofCutSystem m.orientation m.rimSystem
    (isCutSystem_of_meetsOnce m.orientation (x := mixedCurve m k)
      (y := fun i => if (i : ℕ) < k then m.sphere.rim i else m.sphere.meridian i)
      (fun i j hij => ?_) (fun i => ?_) fun i j hij => ?_), rfl⟩
  · show Disjoint (mixedCurve m k i).range (mixedCurve m k j).range
    unfold mixedCurve
    split_ifs
    · exact m.meridianSystem.isCutSystem.1 hij
    · exact m.disjoint_meridian_rim hij
    · exact (m.disjoint_meridian_rim hij.symm).symm
    · exact m.rimSystem.isCutSystem.1 hij
  · unfold mixedCurve
    split_ifs
    · exact m.sphere.meetsOnce_meridian_rim i
    · exact (m.sphere.meetsOnce_meridian_rim i).symm
  · unfold mixedCurve
    split_ifs
    · exact m.disjoint_meridian_rim hij
    · exact m.meridianSystem.isCutSystem.1 hij
    · exact m.rimSystem.isCutSystem.1 hij
    · exact (m.disjoint_meridian_rim hij.symm).symm

/-- **Surgery along the first meridians splits along the standard surface.** -/
theorem exists_surgeredSplitting (m : HandleModel G) (hk : k ≤ G) :
    ∃ (N : ClosedOrientedManifold 3) (b : Fin k → SignedBand m.f.ZeroSet)
      (ψ : SphereThree → N.carrier) (U : Set N.carrier),
      ConnectedSpace N.carrier ∧ IsSurgeredSplitting m k N b ψ U := by
  set c := m.collar.layerCollar
  set W := (toSphereThree '' m.f.lowSide)ᶜ
  have hne : Nonempty m.f.ZeroSet := inferInstance
  obtain ⟨e₁, he₁, hrim₁, hpre₁, hball₁⟩ :=
    m.collar.exists_slabs_high m.bounded_lowSide m.orientation m.rimSystem fun i => by
      obtain ⟨D, hD, hDp, hDt⟩ := m.exists_rimDisc i
      exact ⟨D, hD, hDp, hDt⟩
  obtain ⟨e₀, he₀, hrim₀, hball₀⟩ :=
    m.collar.exists_slabs_low m.bounded_lowSide m.orientation m.meridianSystem
      m.exists_meridianDisc
  let γ : Fin k → SimpleClosedCurve (𝓡 2) m.f.ZeroSet := fun i =>
    (m.sphere.meridian (i.castLE hk)).reparam _ SimpleClosedCurve.isParameterChange_neg
  have hγr : ∀ i, (γ i).range = (m.sphere.meridian (i.castLE hk)).range := fun i =>
    SimpleClosedCurve.range_reparam _ _
  obtain ⟨b, t₀, η, ρ, e₂, hcore, hb, he₂, hone, hrim₂, hη, hρ, happly, hmeet⟩ :=
    exists_crossingBands m.orientation c he₁ hball₁ hrim₁
      m.rimSystem.isCutSystem.2.isPreconnected (Fin.castLE_injective hk) (γ := γ)
      (fun i j hij => by
        show Disjoint (γ i).range (γ j).range
        rw [hγr, hγr]
        exact m.meridianSystem.isCutSystem.1 ((Fin.castLE_injective hk).ne hij))
      (fun i j hj => by
        rw [hγr]
        exact m.disjoint_meridian_rim hj.symm)
      (fun i => (m.sphere.meetsOnce_meridian_rim _).1.of_range_eq (hγr i) rfl)
      (fun i => by rw [hγr]; exact (m.sphere.meetsOnce_meridian_rim _).2)
  have hr : CrossesRims c b e₂ (Fin.castLE hk) := CrossesRims.ofClauses hη ρ hρ happly hmeet
  obtain ⟨N, hN⟩ := SpatialFramedLink.exists_isSurgeryPresentation (surfaceLink c b hb)
  have hcon : ConnectedSpace N.carrier := hN.connectedSpace
  have hside : ∀ p t, toSphereThree (c.toFun (p, t)) ∈ W ↔ 0 ≤ t :=
    m.collar.sphereCollar_mem_high_iff
  have hopen : IsOpen (W \ middle c) := m.collar.isOpen_high_sdiff_middle m.bounded_lowSide
  obtain ⟨ψ, τ, e', g, he', hball', hrimσ, hrimo⟩ :=
    exists_surgeredSide hb hN hside hopen he₂ hone (Fin.castLE_injective hk) hr
  set A := ψ '' (Wᶜ ∪ middle c)
  set C := turnedCollar m ψ
  have hoff : Wᶜ ∪ middle c ⊆ (surfaceLink c b hb).toLink.sphereImageᶜ := fun q hq =>
    disjoint_left.1 (disjoint_sphereImage_surfaceLink c b hb hside) hq
  have hψc : ContinuousOn ψ (Wᶜ ∪ middle c) := fun q hq =>
    (g.exterior_localDiffeomorph q (hoff hq)).contMDiffAt.continuousAt.continuousWithinAt
  have hψi : InjOn ψ (Wᶜ ∪ middle c) := g.exterior_injective.mono hoff
  have hC0 : ∀ p, C (p, 0) = ψ (toSphereThree (c.toFun (p, 0))) := fun p => by
    show surgeredCollar ψ c (p, -0) = _
    rw [neg_zero, surgeredCollar_zero]
  have hlevel : ψ '' middle c = range fun p => C (p, 0) := by
    rw [middle, ← range_comp]
    exact congrArg range (funext fun p => (hC0 p).symm)
  have hA : IsClosed A := (he₀.isCompact.image_of_continuousOn hψc).isClosed
  have hWo : IsOpen Wᶜ := by
    rw [compl_compl]
    exact isOpenEmbedding_toSphereThree.isOpenMap _ m.f.isOpen_lowSide
  have hψo : IsOpen (ψ '' Wᶜ) := isOpen_iff_mem_nhds.2 <| by
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨Φ, hΦ, hΦe⟩ := g.exterior_localDiffeomorph q (hoff (.inl hq))
    refine Filter.mem_of_superset ((Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
      (hWo.inter Φ.open_source) inter_subset_right).mem_nhds ⟨q, ⟨hq, hΦ⟩, (hΦe hΦ).symm⟩) ?_
    rintro _ ⟨q', ⟨hq', hΦ'⟩, rfl⟩
    exact ⟨q', hq', hΦe hΦ'⟩
  have hmemU : ∀ p t, C (p, t) ∈ Aᶜ ↔ t < 0 := fun p t => by
    rw [mem_compl_iff, show C (p, t) = surgeredCollar ψ c (p, -t) from rfl,
      surgeredCollar_mem_image_iff g hside (p, -t)]
    simp
  have hcont : ∀ p, Continuous fun t => C (p, t) := fun p =>
    (isOpenEmbedding_surgeredCollar g).continuous.comp (continuous_const.prodMk continuous_neg)
  have hfrA : frontier A = ψ '' middle c := by
    refine subset_antisymm ?_ ?_
    · rw [hA.frontier_eq]
      rintro _ ⟨⟨q, hq | hq, rfl⟩, hni⟩
      · exact absurd (interior_maximal (image_mono subset_union_left) hψo ⟨q, hq, rfl⟩) hni
      · exact mem_image_of_mem ψ hq
    · rw [hlevel]
      rintro _ ⟨p, rfl⟩
      rw [hA.frontier_eq]
      refine ⟨not_not.1 fun h => lt_irrefl (0 : ℝ) ((hmemU p 0).1 h), fun hi => ?_⟩
      obtain ⟨t, ht, htn⟩ := ((((hcont p).tendsto 0).eventually
        (isOpen_interior.mem_nhds hi)).filter_mono (nhdsWithin_le_nhds (s := Iio (0 : ℝ)))).and
          self_mem_nhdsWithin |>.exists
      exact (hmemU p t).2 htn (interior_subset ht)
  have hC : IsSideCollar C Aᶜ := by
    have hemb : IsOpenEmbedding C := (isOpenEmbedding_surgeredCollar g).comp
      ((Homeomorph.refl m.f.ZeroSet).prodCongr (Homeomorph.neg ℝ)).isOpenEmbedding
    refine ⟨fun z => ?_, hemb.injective, hmemU, hA.isOpen_compl, ?_⟩
    · have hσ : ContDiff ℝ ∞ fun t : ℝ => Real.arctan t / Real.pi :=
        Real.contDiff_arctan.div_const _
      have hσ' : ∀ t, 0 < deriv (fun t : ℝ => Real.arctan t / Real.pi) t := fun t => by
        rw [deriv_div_const, Real.deriv_arctan]
        positivity
      have hd₀ : IsLocalDiffeomorph 𝓘(ℝ) 𝓘(ℝ) ∞ fun t : ℝ => Real.arctan t / Real.pi := fun t =>
        isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_univ hσ.contMDiff.contMDiffOn (mem_univ t)
          (show PreservesOrientationAt ManifoldOrientation.real ManifoldOrientation.real _ t from
            preservesOrientationAt_line_of_deriv_pos (hσ' t)).bijective
      have hd : IsLocalDiffeomorph 𝓘(ℝ) 𝓘(ℝ) ∞ fun t : ℝ => Real.arctan (-t) / Real.pi :=
        hd₀.comp (ContinuousLinearEquiv.neg ℝ (M := ℝ)).toDiffeomorph.isLocalDiffeomorph
      exact ((((Diffeomorph.refl (𝓡 2) m.f.ZeroSet ∞).isLocalDiffeomorph.prodMap hd z).comp _ _
        (m.collar.isLocalDiffeomorph _)).comp _ _
          (CircleSurgery.isLocalDiffeomorphAt_toSphereThree _)).comp _ _
            (g.exterior_localDiffeomorph _ (sphereCollar_arctan_notMem (hb := hb) (z.1, -z.2)))
    · rw [frontier_compl, hfrA, hlevel, prod_singleton, image_image, ← image_univ]
  have hclU : closure Aᶜ = (ψ '' Wᶜ)ᶜ := by
    rw [closure_eq_self_union_frontier, frontier_compl, hfrA]
    have hdisj : Disjoint (ψ '' Wᶜ) (ψ '' middle c) := disjoint_left.2 fun y hy hy' => by
      obtain ⟨_, ⟨p, rfl⟩, e⟩ := hy'
      rw [← e, ← surgeredCollar_zero (ψ := ψ) (c := c)] at hy
      exact ((surgeredCollar_mem_iff g hside (p, 0)).2 le_rfl) hy
    ext y
    simp only [A, image_union, mem_union, mem_compl_iff, not_or]
    exact ⟨fun h => h.elim (fun h => h.1) fun h h' => disjoint_left.1 hdisj h' h,
      fun h => (em (y ∈ ψ '' middle c)).symm.imp (fun h' => ⟨h, h'⟩) id⟩
  have hclV : closure (closure Aᶜ)ᶜ = A := by
    rw [hC.closure_compl_closure, compl_compl]
  -- the systems
  obtain ⟨x, hx⟩ := exists_mixedSystem m k
  let S : ClosedOrientedManifold 2 := m.surface
  have : ConnectedSpace S.carrier := m.connectedSpace
  have hball₂ : ∀ z ∈ slabComplement e' (ψ '' Wᶜ)ᶜ,
      Nonempty (connectedComponentIn (slabComplement e' (ψ '' Wᶜ)ᶜ) z ≃ₜ
        closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := fun z hz => by
    obtain ⟨h⟩ := hball'
    have : PreconnectedSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      Subtype.preconnectedSpace (convex_closedBall _ _).isPreconnected
    have hpre : IsPreconnected (slabComplement e' (ψ '' Wᶜ)ᶜ) := by
      simpa [h.symm.surjective.range_comp] using
        isPreconnected_range (continuous_subtype_val.comp h.symm.continuous)
    exact ⟨(Homeomorph.setCongr (hpre.connectedComponentIn hz)).trans h⟩
  have hrim₃ : ∀ i, e' i '' {w | ‖(w.1 : EuclideanSpace ℝ (Fin 2))‖ = 1 ∧ (w.2 : ℝ) = 0} =
      (fun p => C (p, 0)) '' (mixedCurve m k i).range := fun i => by
    unfold mixedCurve
    split_ifs with hi
    · obtain ⟨j, rfl⟩ : ∃ j, Fin.castLE hk j = i := ⟨⟨i, hi⟩, Fin.ext rfl⟩
      rw [hrimσ, image_image]
      have : (b j).core.range = (γ j).range := by
        exact Subset.antisymm (fun _ ⟨s, h⟩ => ⟨s + t₀ _, (hcore _ s).symm.trans h⟩)
          fun _ ⟨s, h⟩ => ⟨s - t₀ j, (hcore j _).trans (by simpa using h)⟩
      rw [this, hγr]
      exact image_congr fun p _ => (hC0 p).symm
    · have hnot : i ∉ range (Fin.castLE hk) := fun ⟨j, hj⟩ => hi (hj ▸ j.isLt)
      rw [hrimo i hnot, hrim₂ i hnot, image_image]
      exact image_congr fun p _ => (hC0 p).symm
  have hs₀ := he₀.transport hψc hψi
  have hrim₄ : ∀ i, (fun i => ψ ∘ e₀ i) i '' {w | ‖(w.1 : EuclideanSpace ℝ (Fin 2))‖ = 1 ∧
      (w.2 : ℝ) = 0} = (fun p => C (p, 0)) '' (m.sphere.meridian i).range := fun i => by
    rw [image_comp, hrim₀, image_image]
    exact image_congr fun p _ => (hC0 p).symm
  refine ⟨N, b, ψ, Aᶜ, hcon, hC, ?_, ?_, ?_, fun i => ?_, fun i => ?_, ⟨hb, τ, g⟩,
    fun i => ⟨i.isLt.trans_le hk, t₀ i, fun t => hcore i t⟩⟩
  · have hneg : IsOrientationPreserving ((-m.orientation).prod ManifoldOrientation.real)
        (m.orientation.prod ManifoldOrientation.real) (Prod.map id fun t : ℝ => -t) := fun z => by
      have h := IsOrientationPreserving.prodMap (isOrientationPreserving_id (-m.orientation))
        (fun t => preservesOrientationAt_neg_real t) mdifferentiable_id
        ((contDiff_neg (n := ∞)).contMDiff.mdifferentiable (by simp)) z
      have e : ((-m.orientation).prod (-ManifoldOrientation.real)).orient (z.1, -z.2) =
          (m.orientation.prod ManifoldOrientation.real).orient (z.1, -z.2) := by
        rw [ManifoldOrientation.prod_orient, ManifoldOrientation.prod_orient,
          ManifoldOrientation.neg_orient, ManifoldOrientation.neg_orient,
          prodOrientation_neg_left, prodOrientation_neg_right]
        exact neg_neg (prodOrientation (m.orientation.orient z.1)
          (ManifoldOrientation.real.orient (-z.2)))
      change PreservesOrientation _ _
        ((m.orientation.prod ManifoldOrientation.real).orient (z.1, -z.2))
      rw [← e]
      exact h
    have hp : IsOrientationPreserving (m.orientation.prod ManifoldOrientation.real) N.orientation
        (surgeredCollar ψ c) := fun a =>
      (preservesOrientationAt_surgeredCollar (F := m.surface) (c := c) m.preserves_collar g a).2
    exact IsOrientationPreserving.comp hp hneg
      (fun a =>
        (preservesOrientationAt_surgeredCollar (F := m.surface) (c := c) m.preserves_collar g a).1)
      (mdifferentiable_id.prodMap ((contDiff_neg (n := ∞)).contMDiff.mdifferentiable (by simp)))
  · rw [hclU]
    have := isSmoothHandlebody_of_slabs (S := S) hC x (e := e') (by
      rw [hclU]
      exact (congrArg (SlabsInBody e' _) hlevel).mp he') (fun i => by rw [hrim₃, hx]; rfl)
      (by rw [hclU]; exact hball₂)
    rwa [hclU] at this
  · rw [hclV]
    have := isSmoothHandlebody_of_slabs (S := S) hC.turn m.meridianSystem
      (e := fun i => ψ ∘ e₀ i) (by
        rw [hclV]
        exact (congrArg (SlabsInBody _ _) (hlevel.trans (congrArg range (funext fun p => by
          simp only [neg_zero])))).mp hs₀) (fun i => by
        simp only [HandleModel.meridianSystem_curve, neg_zero]
        exact hrim₄ i)
      (by
        rw [hclV]
        exact fun z hz => he₀.nonempty_homeomorph_component_transport hψc hψi hball₀ hz)
    rwa [hclV] at this
  · rw [← hrim₃, hclU]
    exact exists_disc_of_slab (he'.isEmbedding i) (he'.range_subset i)
  · rw [← hrim₄, hclV]
    exact exists_disc_of_slab (hs₀.isEmbedding i) (hs₀.range_subset i)

end HandleCalculus.Standard

end
