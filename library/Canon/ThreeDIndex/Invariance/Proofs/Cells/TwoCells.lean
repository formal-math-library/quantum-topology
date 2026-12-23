/-
The triangulations of a 2-cell from the two cells at it, joined by flips.
-/
import Canon.Lemmas.SpineCalculus.Filling.CellSets
import Canon.ThreeDIndex.Invariance.Proofs.Cells.Quadruples
import Canon.ThreeDIndex.Invariance.Proofs.Regular.ConeFlips

/-!
# 2-cells

The common sites of two cells, if there are at least three, lie on a plane of vectors and give a
convex polygon of the Klein model.  Either cell cuts out a regular triangulation of it, and the
two are joined by flips of triangulated cones.

## Main results

* `SpineCalculus.exists_face_heights`: either cell triangulates it regularly.
* `SpineCalculus.exists_flips`: flips join the two triangulations.
-/

noncomputable section

open Set Hyperbolic Hyperbolic.SiteCells Hyperbolic.CompleteStructure Function
open SpineCalculus.EpsteinPenner
open scoped MatrixGroups OnePoint Classical

namespace SpineCalculus

-- equality of points is decided as in the files on regular triangulations
attribute [local instance 2000] decEqPoint

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ}
  {g : Fin k → SL(2, ℂ)} {hΓ : S.Γ ≤ orientationPreserving} {m l : Fin k → S.Γ}
  {a b : Fin k → ℂ}

/-- Vectors of sites lie over their Klein points for the height and the Klein coordinates. -/
theorem isConeOver_sitePoint (h : S.IsCuspCoordinates m l g a b) :
    Regular.IsConeOver height kleinMap (univ : Set (CuspSite hΓ g)) sitePoint
      fun v : CuspSite hΓ g => v.vec := by
  refine ⟨fun u w e => frameEquiv.injective ?_, fun v _ => (height_smul_ofKlein_kleinPoint v).1,
    fun v _ => ?_, (sitePoint_injective h).injOn⟩
  · have e1 : height u = height w := congrArg Prod.fst e
    have e2 : kleinMap u = kleinMap w := congrArg Prod.snd e
    show Matrix.vecCons (height u) (kleinMap u) = Matrix.vecCons (height w) (kleinMap w)
    rw [e1, e2]
  · rw [sitePoint, ← klein_vec, klein, smul_inv_smul₀ (height_smul_ofKlein_kleinPoint v).1.ne']

/-- The affine span of some Klein points is that of more exactly when this holds for the spans of
the vectors. -/
theorem affineSpan_image_sitePoint_eq_iff (h : S.IsCuspCoordinates m l g a b)
    {G G' : Finset (CuspSite hΓ g)} (hGG : G ⊆ G') :
    affineSpan ℝ (G.image sitePoint : Set (Fin 3 → ℝ)) =
        affineSpan ℝ (G'.image sitePoint : Set (Fin 3 → ℝ)) ↔
      Submodule.span ℝ ((fun v : CuspSite hΓ g => v.vec) '' G) =
        Submodule.span ℝ ((fun v : CuspSite hΓ g => v.vec) '' G') := by
  have hC := isConeOver_sitePoint (hΓ := hΓ) h
  constructor
  · intro e
    refine le_antisymm (Submodule.span_mono (image_mono (Finset.coe_subset.2 hGG)))
      (Submodule.span_le.2 ?_)
    rintro _ ⟨v, hv, rfl⟩
    refine hC.mem_span_of_mem_affineSpan (s := G') (subset_univ _) hGG hv ?_
    rw [e]
    exact subset_affineSpan ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hv))
  · intro e
    refine le_antisymm (affineSpan_mono ℝ (Finset.coe_subset.2 (Finset.image_mono _ hGG)))
      (affineSpan_le.2 ?_)
    intro p hp
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hp
    by_contra hn
    obtain ⟨f, hf, hfv⟩ := Regular.exists_affine_eq_one hn
    obtain ⟨φ, hφ⟩ := hC.exists_linear f
    have hle : Submodule.span ℝ ((fun v : CuspSite hΓ g => v.vec) '' G) ≤ LinearMap.ker φ := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨w, hw, rfl⟩
      simp [hφ w (mem_univ _), hf _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hw))]
    have hmem : v.vec ∈ Submodule.span ℝ ((fun v : CuspSite hΓ g => v.vec) '' G) :=
      e.symm ▸ Submodule.subset_span ⟨v, hv, rfl⟩
    have h0 := LinearMap.mem_ker.1 (hle hmem)
    simp only [hφ v (mem_univ _), hfv, mul_one] at h0
    exact (height_smul_ofKlein_kleinPoint v).1.ne' h0

/-- The Klein points of sites are in convex position. -/
theorem isConvexPosition_image_sitePoint (h : S.IsCuspCoordinates m l g a b)
    (F : Finset (CuspSite hΓ g)) : Regular.IsConvexPosition (F.image sitePoint) := by
  intro p hp hmem
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hp
  have hsub : (F.image sitePoint : Set (Fin 3 → ℝ)) \ {sitePoint v} ⊆
      kleinPoint '' (cuspPoint hΓ g '' (F.erase v : Set (CuspSite hΓ g))) := by
    rintro q ⟨hq, hne⟩
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hq)
    exact ⟨_, ⟨u, Finset.mem_coe.2 (Finset.mem_erase.2 ⟨fun e => hne (e ▸ rfl), hu⟩), rfl⟩, rfl⟩
  obtain ⟨c, hc, hce⟩ := exists_combination_of_mem_convexHull _ (convexHull_mono hsub hmem)
  obtain ⟨hpos, hve⟩ := height_smul_ofKlein_kleinPoint v
  have h0 : polar v.vec (ofKlein (sitePoint v)) = 0 := by
    have hq := (vec_cuspSite_mem v).2.2
    have h2 : polar v.vec v.vec = 0 := by rw [polar_self, hq, mul_zero]
    conv at h2 => arg 1; arg 2; rw [← hve]
    rw [map_smul, smul_eq_mul, mul_eq_zero] at h2
    exact h2.resolve_left hpos.ne'
  rw [← hce, map_sum] at h0
  simp only [map_smul, smul_eq_mul] at h0
  have hone : ∀ u ∈ F.erase v, 1 ≤ polar v.vec u.vec := fun u hu =>
    one_le_polar_cuspSite h (Finset.mem_erase.1 hu).1.symm
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun u hu =>
    mul_nonneg (hc u hu) (zero_le_one.trans (hone u hu))).1 h0
  have hz : ofKlein (sitePoint v) = 0 := by
    rw [← hce]
    refine Finset.sum_eq_zero fun u hu => ?_
    rw [(mul_eq_zero.1 (hall u hu)).resolve_right (zero_lt_one.trans_le (hone u hu)).ne', zero_smul]
  have := height_ofKlein (sitePoint v)
  rw [hz, map_zero] at this
  exact zero_ne_one this

/-- The bases of the Klein points of a 2-cell are triangles. -/
theorem card_of_isBasisIn_image_sitePoint (h : S.IsCuspCoordinates m l g a b)
    {F : Finset (CuspSite hΓ g)}
    (hF : Module.finrank ℝ (Submodule.span ℝ ((fun v : CuspSite hΓ g => v.vec) '' F)) = 3)
    {B : Finset (Fin 3 → ℝ)} (hB : Regular.IsBasisIn (F.image sitePoint) B) : B.card = 3 := by
  obtain ⟨G, hG, rfl⟩ := Finset.subset_image_iff.1 hB.subset
  have hG' : G ⊆ F := Finset.coe_subset.1 hG
  rw [Finset.card_image_of_injective _ (sitePoint_injective h)]
  have hi : LinearIndepOn ℝ (fun v : CuspSite hΓ g => v.vec) (G : Set (CuspSite hΓ g)) :=
    linearIndepOn_finset_iff.2 fun c hc =>
      ((isConeOver_sitePoint h).affineIndependent_iff (subset_univ _)).1 hB.indep c hc
  have e := finrank_span_eq_card hi.linearIndependent
  rw [← image_eq_range (fun v : CuspSite hΓ g => v.vec) (G : Set (CuspSite hΓ g)),
    (affineSpan_image_sitePoint_eq_iff h hG').1 hB.span, hF] at e
  simpa using e.symm

/-- **A cell triangulates the 2-cell regularly.** -/
theorem exists_face_heights (h : S.IsCuspCoordinates m l g a b) (hk : 0 < k)
    {A B : Finset (CuspSite hΓ g)}
    (hA : Filling.IsCellSet (cuspSites (hΓ := hΓ) hk h) A)
    (hB : Filling.IsCellSet (cuspSites (hΓ := hΓ) hk h) B) {R : Finset (Fin 4 → CuspSite hΓ g)}
    (hR : IsQuadrupleTriangulation h hk (Filling.centre (cuspSites (hΓ := hΓ) hk h) A) R) :
    ∃ ω, Regular.IsSimplicial ((A ∩ B).image sitePoint) ω ∧
      Regular.IsConeOver.coneSimplices (A ∩ B) sitePoint ω =
        Filling.faceTrace (fun v : CuspSite hΓ g => v.vec) (A ∩ B)
          (R.image fun t => Finset.univ.image t) := by
  obtain ⟨hv, hcA⟩ := hA.centre_spec
  obtain ⟨ω, hω, hfacet, hall⟩ := hR.exists_heights hv
  have hC := isConeOver_sitePoint (hΓ := hΓ) h
  set φ := Filling.facetForm (cuspSites (hΓ := hΓ) hk h) A B
  obtain ⟨L, hL⟩ := hC.exists_affine φ
  have hval : ∀ v, height v.vec * L (sitePoint v) = φ v.vec := fun v => hL v trivial
  have hmem : ∀ p, p ∈ cellConfiguration h hk hv ↔ ∃ v ∈ A, sitePoint v = p := fun p => by
    rw [← Finset.mem_coe, coe_cellConfiguration, cellPoints, image_image, hcA]
    rfl
  have hl : ∀ p ∈ cellConfiguration h hk hv, 0 ≤ L p := fun p hp => by
    obtain ⟨v, hvA, rfl⟩ := (hmem p).1 hp
    refine nonneg_of_mul_nonneg_right ?_ (height_smul_ofKlein_kleinPoint v).1
    rw [hval]
    exact (hA.facetForm_nonneg hB hvA).1
  have hZ : Regular.zeroSet (cellConfiguration h hk hv) L = (A ∩ B).image sitePoint := by
    ext p
    rw [Regular.mem_zeroSet, Finset.mem_image]
    constructor
    · rintro ⟨hp, h0⟩
      obtain ⟨v, hvA, rfl⟩ := (hmem p).1 hp
      refine ⟨v, Finset.mem_inter.2 ⟨hvA, (hA.facetForm_nonneg hB hvA).2.1 ?_⟩, rfl⟩
      show φ v.vec = 0
      rw [← hval, h0, mul_zero]
    · rintro ⟨v, hvF, rfl⟩
      obtain ⟨hvA, hvB⟩ := Finset.mem_inter.1 hvF
      refine ⟨(hmem _).2 ⟨v, hvA, rfl⟩, ?_⟩
      exact (mul_eq_zero.1 ((hval v).trans ((hA.facetForm_nonneg hB hvA).2.2 hvB))).resolve_left
        (height_smul_ofKlein_kleinPoint v).1.ne'
  have hsimp : Regular.IsSimplicial ((A ∩ B).image sitePoint) ω := hZ ▸ hω.zeroSet hl
  refine ⟨ω, hsimp, ?_⟩
  have htrace : ∀ (t : Fin 4 → CuspSite hΓ g) (F : Finset (Fin 3 → ℝ)),
      (F : Set (Fin 3 → ℝ)) = range (fun i => sitePoint (t i)) →
      F ∩ (A ∩ B).image sitePoint =
        (Finset.univ.image t ∩ (A ∩ B)).image sitePoint := fun t F hF => by
    rw [Finset.image_inter (Finset.univ.image t) (A ∩ B) (sitePoint_injective h)]
    congr 1
    refine Finset.coe_injective (hF.trans ?_)
    simp [← range_comp, Function.comp_def]
  have hind : ∀ G ⊆ A ∩ B,
      Regular.IsConeOver.indices (A ∩ B) sitePoint (G.image sitePoint) = G := fun G hG => by
    ext v
    simp only [Regular.IsConeOver.indices, Finset.mem_filter,
      (sitePoint_injective h).mem_finset_image]
    exact ⟨fun h => h.2, fun h => ⟨hG h, h⟩⟩
  ext G
  simp only [Regular.IsConeOver.coneSimplices, Filling.faceTrace, Finset.mem_image,
    Finset.mem_filter, hsimp.mem_simplices]
  constructor
  · rintro ⟨B, hB, rfl⟩
    rw [← hZ, Regular.isFacet_zeroSet_iff hl, hZ] at hB
    obtain ⟨F, hF, rfl, hspan⟩ := hB
    obtain ⟨t, ht, hFt⟩ := hall F hF
    rw [htrace t F hFt, hind _ Finset.inter_subset_right]
    refine ⟨⟨_, ⟨t, ht, rfl⟩, rfl⟩, ?_⟩
    rw [htrace t F hFt] at hspan
    exact (affineSpan_image_sitePoint_eq_iff h Finset.inter_subset_right).1 hspan
  · rintro ⟨⟨_, ⟨t, ht, rfl⟩, rfl⟩, hspan⟩
    obtain ⟨F, hF, hFt⟩ := hfacet t ht
    refine ⟨F ∩ (A ∩ B).image sitePoint, ?_, ?_⟩
    · rw [← hZ, Regular.isFacet_zeroSet_iff hl]
      refine ⟨F, hF, rfl, ?_⟩
      rw [hZ, htrace t F hFt]
      exact (affineSpan_image_sitePoint_eq_iff h Finset.inter_subset_right).2 hspan
    · rw [htrace t F hFt, hind _ Finset.inter_subset_right]

/-- **The two triangulations of a 2-cell are joined by flips.** -/
theorem exists_flips (h : S.IsCuspCoordinates m l g a b) (hk : 0 < k)
    {A B : Finset (CuspSite hΓ g)}
    (hA : Filling.IsCellSet (cuspSites (hΓ := hΓ) hk h) A)
    (hB : Filling.IsCellSet (cuspSites (hΓ := hΓ) hk h) B) (hne : A ≠ B) (h3 : 3 ≤ (A ∩ B).card)
    {R R' : Finset (Fin 4 → CuspSite hΓ g)}
    (hR : IsQuadrupleTriangulation h hk (Filling.centre (cuspSites (hΓ := hΓ) hk h) A) R)
    (hR' : IsQuadrupleTriangulation h hk (Filling.centre (cuspSites (hΓ := hΓ) hk h) B) R') :
    ∃ (n : ℕ) (q : ℕ → Fin 4 → CuspSite hΓ g) (T : ℕ → Finset (Finset (CuspSite hΓ g))),
      (∀ j ≤ n, Filling.IsConeTriangulation (cuspSites (hΓ := hΓ) hk h).site (A ∩ B) (T j)) ∧
      (∀ j < n, Filling.IsFlip (cuspSites (hΓ := hΓ) hk h).site (T j) (T (j + 1)) (q j)) ∧
      T 0 = Filling.faceTrace (cuspSites (hΓ := hΓ) hk h).site (A ∩ B)
        (R.image fun t => Finset.univ.image t) ∧
      T n = Filling.faceTrace (cuspSites (hΓ := hΓ) hk h).site (A ∩ B)
        (R'.image fun t => Finset.univ.image t) := by
  obtain ⟨ω, hω, e₀⟩ := exists_face_heights h hk hA hB hR
  obtain ⟨ω', hω', e₁⟩ := exists_face_heights h hk hB hA hR'
  rw [Finset.inter_comm] at hω' e₁
  set w := (cuspSites (hΓ := hΓ) hk h).site
  set F := A ∩ B
  have hC := isConeOver_sitePoint (hΓ := hΓ) h
  have hfin := (Filling.span_inter_eq_ker (quad_site_cuspSites h hk) hA hB hne h3).2
  have hchain := hC.exists_flip_chain (s := F) (subset_univ _)
    (isConvexPosition_image_sitePoint h F)
    (fun C hC => card_of_isBasisIn_image_sitePoint h hfin hC) hω hω'
  have hstart := hC.isConeTriangulation (s := F) (subset_univ _) hω
  suffices key : ∀ U, Relation.ReflTransGen
      (fun T T' => Filling.IsConeTriangulation w F T ∧ Filling.IsConeTriangulation w F T' ∧
        ∃ q, Filling.IsFlip w T T' q) (Regular.IsConeOver.coneSimplices F sitePoint ω) U →
      ∃ (n : ℕ) (q : ℕ → Fin 4 → CuspSite hΓ g) (T : ℕ → Finset (Finset (CuspSite hΓ g))),
        (∀ j ≤ n, Filling.IsConeTriangulation w F (T j)) ∧
        (∀ j < n, Filling.IsFlip w (T j) (T (j + 1)) (q j)) ∧
        T 0 = Regular.IsConeOver.coneSimplices F sitePoint ω ∧ T n = U by
    obtain ⟨n, q, T, h1, h2, h0, hn⟩ := key _ hchain
    exact ⟨n, q, T, h1, h2, h0.trans e₀, hn.trans e₁⟩
  intro U hU
  induction hU with
  | refl =>
    exact ⟨0, fun _ _ => (Orbit.of 1 ⟨0, hk⟩ : CuspSite hΓ g),
      fun _ => Regular.IsConeOver.coneSimplices F sitePoint ω,
      fun _ _ => hstart, fun _ hj => absurd hj (Nat.not_lt_zero _), rfl, rfl⟩
  | @tail U V _ hstep ih =>
    obtain ⟨n, q, T, h1, h2, h0, hn⟩ := ih
    obtain ⟨-, hV, p, hp⟩ := hstep
    refine ⟨n + 1, fun j => if j < n then q j else p, fun j => if j ≤ n then T j else V,
      fun j hj => ?_, fun j hj => ?_, ?_, ?_⟩
    · show Filling.IsConeTriangulation w F (if j ≤ n then T j else V)
      split_ifs with hjn
      exacts [h1 j hjn, hV]
    · show Filling.IsFlip w (if j ≤ n then T j else V) (if j + 1 ≤ n then T (j + 1) else V)
        (if j < n then q j else p)
      rcases Nat.lt_or_ge j n with hjn | hjn
      · rw [if_pos hjn.le, if_pos hjn, if_pos (Nat.succ_le_iff.2 hjn)]
        exact h2 j hjn
      · obtain rfl : j = n := by omega
        rw [if_pos le_rfl, if_neg (lt_irrefl _), if_neg (by omega), hn]
        exact hp
    · rw [← h0]
      exact if_pos (Nat.zero_le n)
    · exact if_neg (by omega)

end SpineCalculus
