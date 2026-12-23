/-
Regular triangulations of the cells by positive quadruples of sites.
-/
import Canon.Lemmas.SpineCalculus.EpsteinPenner.CanonicalCells
import Canon.ThreeDIndex.Invariance.Proofs.Cells.Orientation
import Canon.ThreeDIndex.Invariance.Proofs.Regular.Cover
import Canon.ThreeDIndex.Invariance.Proofs.Regular.Generic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Triangulations of a cell

Generic heights on the Klein points of a cell give a regular triangulation; each of its simplices
is the set of points of exactly one chosen quadruple of sites with positive determinant.  The cones
over the quadruples cover the cone over the cell and overlap only in common sites.

## Main results

* `SpineCalculus.exists_quadruples`: the quadruples of a choice of generic heights.
* `SpineCalculus.exists_quadruple_combination`: their cones cover.
* `SpineCalculus.exists_eq_of_quadruple_combination`: coefficients agree on common sites.
-/

noncomputable section

open Set Hyperbolic Hyperbolic.SiteCells Hyperbolic.CompleteStructure Function
open SpineCalculus.EpsteinPenner
open scoped MatrixGroups OnePoint

namespace SpineCalculus

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ}
  {g : Fin k → SL(2, ℂ)} {hΓ : S.Γ ≤ orientationPreserving} {m l : Fin k → S.Γ}
  {a b : Fin k → ℂ} (h : S.IsCuspCoordinates m l g a b) (hk : 0 < k)

/-- Equality of points decided classically, as in the files on regular triangulations. -/
abbrev decEqPoint : DecidableEq (Fin 3 → ℝ) := fun _ _ => Classical.propDecidable _

/-- The Klein point of a site. -/
def sitePoint (v : CuspSite hΓ g) : Fin 3 → ℝ := kleinPoint (cuspPoint hΓ g v)

include h in
/-- Different sites have different Klein points. -/
theorem sitePoint_injective : Injective (sitePoint (hΓ := hΓ) (g := g)) := fun v w e => by
  by_contra hne
  obtain ⟨hv, ev⟩ := height_smul_ofKlein_kleinPoint v
  obtain ⟨hw, ew⟩ := height_smul_ofKlein_kleinPoint w
  simp only [sitePoint] at e
  rw [← e] at ew
  have := one_le_polar_cuspSite h hne
  rw [← ev, ← ew, map_smul, map_smul, LinearMap.smul_apply, polar_self] at this
  have hq := (vec_cuspSite_mem v).2.2
  rw [← ev, quad_smul, mul_eq_zero, sq_eq_zero_iff] at hq
  rw [hq.resolve_left hv.ne', mul_zero, smul_zero, smul_zero] at this
  linarith

/-- The Klein points of the sites in contact. -/
def cellConfiguration {x : Space} (hx : IsVertex (cuspSites (hΓ := hΓ) hk h) x) :
    Finset (Fin 3 → ℝ) :=
  hx.1.finite_contact.toFinset.image sitePoint

/-- The Klein points of the sites in contact are those of the vertices of the cell. -/
theorem coe_cellConfiguration {x : Space} (hx : IsVertex (cuspSites (hΓ := hΓ) hk h) x) :
    (cellConfiguration h hk hx : Set (Fin 3 → ℝ)) =
      kleinPoint '' cellPoints (hΓ := hΓ) h hk x := by
  rw [cellConfiguration, Finset.coe_image, Finite.coe_toFinset, cellPoints, image_image]
  rfl

/-- The configuration spans. -/
theorem affineSpan_cellConfiguration {x : Space} (hx : IsVertex (cuspSites (hΓ := hΓ) hk h) x) :
    affineSpan ℝ (cellConfiguration h hk hx : Set (Fin 3 → ℝ)) = ⊤ := by
  rw [coe_cellConfiguration]
  exact (affineSpan_eq_top_iff _).2 hx.2

/-- **Heights with simplicial facets give positive quadruples of sites**, one for each simplex. -/
theorem exists_quadruples {x : Space} (hx : IsVertex (cuspSites (hΓ := hΓ) hk h) x)
    {ω : (Fin 3 → ℝ) → ℝ} (hω : Regular.IsSimplicial (cellConfiguration h hk hx) ω) :
    ∃ R : Finset (Fin 4 → CuspSite hΓ g),
      (∀ t ∈ R, (∀ i, t i ∈ EpsteinPenner.contact (cuspSites (hΓ := hΓ) hk h) x) ∧
        0 < coneDet (fun i => (t i).vec) ∧ IsPositiveTetrahedron (fun i => cuspPoint hΓ g (t i))) ∧
      (∀ t ∈ R, ∀ t' ∈ R, range t = range t' → t = t') ∧
      (∀ t ∈ R, ∃ F, Regular.IsFacet (cellConfiguration h hk hx) ω F ∧
        (F : Set (Fin 3 → ℝ)) = range fun i => sitePoint (t i)) ∧
      (∀ F, Regular.IsFacet (cellConfiguration h hk hx) ω F → ∃ t ∈ R,
        (F : Set (Fin 3 → ℝ)) = range fun i => sitePoint (t i)) ∧
      Geometry.IsRegularTriangulation (kleinPoint '' cellPoints (hΓ := hΓ) h hk x)
        {F | ∃ t ∈ R, F = kleinPoint '' range fun i => cuspPoint hΓ g (t i)} := by
  classical
  have htop := affineSpan_cellConfiguration h hk hx
  set A := cellConfiguration h hk hx with hA
  have hone : ∀ F, Regular.IsFacet A ω F → ∃ t : Fin 4 → CuspSite hΓ g,
      (∀ i, t i ∈ EpsteinPenner.contact (cuspSites (hΓ := hΓ) hk h) x) ∧
      0 < coneDet (fun i => (t i).vec) ∧
      (F : Set (Fin 3 → ℝ)) = range fun i => sitePoint (t i) := fun F hF => by
    have hi : AffineIndependent ℝ ((↑) : F → Fin 3 → ℝ) := hω F hF
    have hcard : F.card = 4 := by
      have h' := hi.affineSpan_eq_top_iff_card_eq_finrank_add_one.1 (by
        rw [Subtype.range_coe, hF.span, htop])
      simpa using h'
    have hmem : ∀ p ∈ F, ∃ v ∈ EpsteinPenner.contact (cuspSites (hΓ := hΓ) hk h) x,
        sitePoint v = p := fun p hp => by
      simpa [hA, cellConfiguration] using hF.subset hp
    choose f hf hfp using hmem
    let e : Fin 4 ≃ F := (F.equivFinOfCardEq hcard).symm
    set t₀ : Fin 4 → CuspSite hΓ g := fun i => f (e i) (e i).2
    have hrange : range (fun i => sitePoint (t₀ i)) = (F : Set (Fin 3 → ℝ)) := by
      ext p
      simp only [t₀, mem_range, hfp, Finset.mem_coe]
      exact ⟨by rintro ⟨i, rfl⟩; exact (e i).2, fun hp => ⟨e.symm ⟨p, hp⟩, by simp⟩⟩
    have hind : LinearIndependent ℝ fun i => (t₀ i).vec := by
      refine linearIndependent_of_top_le_span_of_card_eq_finrank ?_ (by rw [finrank_space]; rfl)
      rw [top_le_iff, range_comp' (g := Orbit.vec), ← affineSpan_eq_top_iff, image_image,
        ← range_comp]
      exact (congrArg (affineSpan ℝ) hrange).trans (hF.span.trans htop)
    obtain ⟨π, hπ⟩ := exists_coneDet_pos hind
    exact ⟨t₀ ∘ π, fun i => hf _ _, hπ,
      hrange.symm.trans (π.surjective.range_comp fun i => sitePoint (t₀ i)).symm⟩
  choose τ hτ hτpos hτF using hone
  have hfin : {F | Regular.IsFacet A ω F}.Finite :=
    A.powerset.finite_toSet.subset fun F hF => Finset.mem_powerset.2 hF.subset
  refine ⟨hfin.toFinset.attach.image fun F => τ F.1 (hfin.mem_toFinset.1 F.2), ?_, ?_, ?_, ?_,
    ?_⟩
  · intro t ht
    obtain ⟨F, -, rfl⟩ := Finset.mem_image.1 ht
    refine ⟨hτ _ _, hτpos _ _, ?_⟩
    exact (isPositiveTetrahedron_iff_coneDet_pos (fun i => (vec_cuspSite_mem _).1)
      (fun i => (vec_cuspSite_mem _).2.1) fun i => (vec_cuspSite_mem _).2.2).2 (hτpos _ _)
  · intro t ht t' ht' he
    obtain ⟨F, -, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨F', -, rfl⟩ := Finset.mem_image.1 ht'
    have : (F.1 : Set (Fin 3 → ℝ)) = F'.1 := by
      rw [hτF F.1 (hfin.mem_toFinset.1 F.2), hτF F'.1 (hfin.mem_toFinset.1 F'.2),
        range_comp' (g := sitePoint), range_comp' (g := sitePoint), he]
    obtain rfl : F = F' := Subtype.ext (Finset.coe_injective this)
    rfl
  · intro t ht
    obtain ⟨F, -, rfl⟩ := Finset.mem_image.1 ht
    exact ⟨F.1, hfin.mem_toFinset.1 F.2, hτF _ _⟩
  · exact fun F hF => ⟨_, Finset.mem_image.2
      ⟨⟨F, hfin.mem_toFinset.2 hF⟩, Finset.mem_attach _ _, rfl⟩, hτF F hF⟩
  · have := hω.isRegularTriangulation
    rw [coe_cellConfiguration] at this
    convert this using 1
    ext P
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨F, -, rfl⟩ := Finset.mem_image.1 ht
      exact ⟨F.1, hfin.mem_toFinset.1 F.2, (hτF _ _).trans (range_comp _ _)⟩
    · rintro ⟨F, hF, rfl⟩
      exact ⟨_, Finset.mem_image.2 ⟨⟨F, hfin.mem_toFinset.2 hF⟩, Finset.mem_attach _ _, rfl⟩,
        (hτF F hF).trans (range_comp _ _)⟩

/-- **The cones over the quadruples cover**: a non-negative combination of sites in contact is one
of the sites of a single quadruple. -/
theorem exists_quadruple_combination {x : Space} (hx : IsVertex (cuspSites (hΓ := hΓ) hk h) x)
    {ω : (Fin 3 → ℝ) → ℝ} {R : Finset (Fin 4 → CuspSite hΓ g)}
    (hpos : ∀ t ∈ R, 0 < coneDet fun i => (t i).vec)
    (hR : ∀ F, Regular.IsFacet (cellConfiguration h hk hx) ω F → ∃ t ∈ R,
      (F : Set (Fin 3 → ℝ)) = range fun i => sitePoint (t i))
    {s : Finset (CuspSite hΓ g)}
    (hs : ↑s ⊆ EpsteinPenner.contact (cuspSites (hΓ := hΓ) hk h) x)
    {c : CuspSite hΓ g → ℝ} (hc : ∀ v ∈ s, 0 ≤ c v) :
    ∃ t ∈ R, ∃ d : Fin 4 → ℝ, (∀ i, 0 ≤ d i) ∧ ∑ i, d i • (t i).vec = ∑ v ∈ s, c v • v.vec := by
  classical
  set y := ∑ v ∈ s, c v • v.vec with hy
  rcases eq_or_ne y 0 with hy0 | hy0
  · obtain ⟨F, hF⟩ := Regular.exists_isFacet (cellConfiguration h hk hx) ω
    obtain ⟨t, ht, -⟩ := hR F hF
    exact ⟨t, ht, 0, fun _ => le_rfl, by simp [hy0]⟩
  have hH : 0 < height y := by
    obtain ⟨v, hv, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy0
    rw [hy, map_sum]
    refine Finset.sum_pos' (fun w hw => ?_) ⟨v, hv, ?_⟩ <;> rw [map_smul, smul_eq_mul]
    · exact mul_nonneg (hc w hw) (height_smul_ofKlein_kleinPoint w).1.le
    · exact mul_pos ((hc v hv).lt_of_ne' fun e => hne (by simp [e]))
        (height_smul_ofKlein_kleinPoint v).1
  have hmem : klein y ∈ convexHull ℝ (cellConfiguration h hk hx : Set (Fin 3 → ℝ)) := by
    refine convexHull_mono ?_ (klein_combination_mem_convexHull s c hc hy0)
    rw [coe_cellConfiguration, cellPoints]
    exact image_mono (image_mono hs)
  obtain ⟨F, hF, hyF⟩ := Regular.exists_isFacet_mem_convexHull ω hmem
  obtain ⟨t, ht, hFt⟩ := hR F hF
  have e : range (fun i => sitePoint (t i)) =
      kleinPoint '' (cuspPoint hΓ g '' ((Finset.univ.image t : Finset _) : Set _)) := by
    simp [← range_comp, Function.comp_def, sitePoint]
  rw [hFt, e] at hyF
  obtain ⟨d, hd, hdy⟩ := exists_combination_of_mem_convexHull _ hyF
  refine ⟨t, ht, fun i => height y * d (t i), fun i => mul_nonneg hH.le (hd _ (by simp)), ?_⟩
  have hinj : Injective t := fun i j hij =>
    (linearIndependent_of_coneDet_ne_zero (hpos t ht).ne').injective (congrArg Orbit.vec hij)
  calc ∑ i, (height y * d (t i)) • (t i).vec
      = height y • ∑ v ∈ Finset.univ.image t, d v • v.vec := by
        rw [Finset.sum_image fun i _ j _ => @hinj i j, Finset.smul_sum]
        simp_rw [mul_smul]
    _ = y := by rw [hdy, height_smul_ofKlein_klein hH.ne']

/-- **The cones overlap only in common sites**: equal non-negative combinations of the sites of
two quadruples have the same coefficient on each site. -/
theorem exists_eq_of_quadruple_combination {x : Space}
    (hx : IsVertex (cuspSites (hΓ := hΓ) hk h) x) {ω : (Fin 3 → ℝ) → ℝ}
    {t t' : Fin 4 → CuspSite hΓ g} (hpos : 0 < coneDet fun i => (t i).vec)
    (hpos' : 0 < coneDet fun i => (t' i).vec) {F F' : Finset (Fin 3 → ℝ)}
    (hF : Regular.IsFacet (cellConfiguration h hk hx) ω F)
    (hF' : Regular.IsFacet (cellConfiguration h hk hx) ω F')
    (ht : (F : Set (Fin 3 → ℝ)) = range fun i => sitePoint (t i))
    (ht' : (F' : Set (Fin 3 → ℝ)) = range fun i => sitePoint (t' i))
    {d d' : Fin 4 → ℝ} (hd : ∀ i, 0 ≤ d i) (hd' : ∀ i, 0 ≤ d' i)
    (he : ∑ i, d i • (t i).vec = ∑ i, d' i • (t' i).vec) {i : Fin 4} (hi : d i ≠ 0) :
    ∃ j, t' j = t i ∧ d' j = d i := by
  classical
  have hinj : ∀ {u : Fin 4 → CuspSite hΓ g}, 0 < coneDet (fun i => (u i).vec) → Injective u :=
    fun hu i j hij =>
      (linearIndependent_of_coneDet_ne_zero hu.ne').injective (congrArg Orbit.vec hij)
  set y := ∑ i, d i • (t i).vec with hy
  set H := ∑ i, d i * height (t i).vec with hH
  have hH' : H = ∑ i, d' i * height (t' i).vec := by
    have := congrArg height he
    rw [hy, map_sum, map_sum] at this
    simpa [hH] using this
  have hpi : ∀ (u : Fin 4 → CuspSite hΓ g) (b : Fin 4 → ℝ), (∀ i, 0 ≤ b i) →
      ∀ i, b i ≠ 0 → 0 < ∑ i, b i * height (u i).vec := fun u b hb i hbi =>
    Finset.sum_pos' (fun j _ => mul_nonneg (hb j) (height_smul_ofKlein_kleinPoint _).1.le)
      ⟨i, Finset.mem_univ _, mul_pos ((hb i).lt_of_ne' hbi) (height_smul_ofKlein_kleinPoint _).1⟩
  have hHpos : 0 < H := hpi t d hd i hi
  -- the weights on the Klein points of either quadruple
  have key : ∀ (u : Fin 4 → CuspSite hΓ g) (b : Fin 4 → ℝ) (G : Finset (Fin 3 → ℝ)),
      Injective u → (G : Set (Fin 3 → ℝ)) = range (fun i => sitePoint (u i)) →
      ∑ i, b i • (u i).vec = y → ∑ i, b i * height (u i).vec = H → (∀ i, 0 ≤ b i) →
      ∃ w : (Fin 3 → ℝ) → ℝ, (∀ i, w (sitePoint (u i)) = b i * height (u i).vec / H) ∧
        (∀ p ∈ G, 0 ≤ w p) ∧ ∑ p ∈ G, w p = 1 ∧ ∑ p ∈ G, w p • p = klein y := by
    intro u b G hu hG huy huH hb
    have hsu : Injective fun i => sitePoint (u i) := (sitePoint_injective h).comp hu
    have hGe : G = Finset.univ.image fun i => sitePoint (u i) := by
      apply Finset.coe_injective
      simp [hG]
    refine ⟨extend (fun i => sitePoint (u i)) (fun i => b i * height (u i).vec / H) 0,
      fun i => hsu.extend_apply _ _ i, fun p hp => ?_, ?_, ?_⟩
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (hGe ▸ hp)
      rw [hsu.extend_apply]
      exact div_nonneg (mul_nonneg (hb j) (height_smul_ofKlein_kleinPoint _).1.le) hHpos.le
    · rw [hGe, Finset.sum_image fun i _ j _ e => hsu e]
      simp_rw [hsu.extend_apply]
      rw [← Finset.sum_div, huH, div_self hHpos.ne']
    · rw [hGe, Finset.sum_image fun i _ j _ e => hsu e]
      simp_rw [hsu.extend_apply]
      rw [klein, ← huy, map_sum, map_sum, Finset.smul_sum]
      have hsum : (∑ i, height (b i • (u i).vec)) = H := by simpa using huH
      rw [hsum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, sitePoint, ← klein_vec, klein, smul_smul, smul_smul]
      congr 1
      field_simp [(height_smul_ofKlein_kleinPoint (u i)).1.ne']
  obtain ⟨w, hw, hw0, hw1, hwy⟩ := key t d F (hinj hpos) ht hy.symm hH.symm hd
  obtain ⟨w', hw', hw0', hw1', hwy'⟩ := key t' d' F' (hinj hpos') ht' he.symm hH'.symm hd'
  have common : ∀ j, d' j ≠ 0 → t' j ∈ range t := fun j hj => by
    by_contra hnot
    have := hF'.weight_eq_zero hF hw0' hw1' hwy' hw0 hw1 hwy
      (Finset.mem_coe.1 (ht'.symm ▸ mem_range_self j)) (p := sitePoint (t' j)) fun hp => hnot <| by
        obtain ⟨i', e⟩ :=
          mem_range.1 (ht ▸ Finset.mem_coe.2 hp : _ ∈ range fun i => sitePoint (t i))
        exact ⟨i', sitePoint_injective h e⟩
    rw [hw', div_eq_zero_iff, mul_eq_zero] at this
    exact (this.resolve_right hHpos.ne').elim hj (height_smul_ofKlein_kleinPoint _).1.ne'
  let e : Fin 4 → ℝ := fun i => ∑ j, if t' j = t i then d' j else 0
  have hde : d = e := by
    refine funext fun i => sub_eq_zero.1 ?_
    refine Fintype.linearIndependent_iff.1 (linearIndependent_of_coneDet_ne_zero hpos.ne')
      (d - e) ?_ i
    simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, sub_eq_zero, e, Finset.sum_smul]
    rw [Finset.sum_comm, ← hy, he]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases eq_or_ne (d' j) 0 with hj | hj
    · simp [hj]
    obtain ⟨i', hi'⟩ := common j hj
    rw [Finset.sum_eq_single i' (fun b _ hb => by
      rw [if_neg fun e => hb (hinj hpos (hi'.trans e).symm), zero_smul]) (by simp), if_pos hi'.symm,
      hi']
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (congrFun hde i ▸ hi : e i ≠ 0)
  rw [ne_eq, ite_eq_right_iff, not_forall] at hj
  obtain ⟨hji, -⟩ := hj
  refine ⟨j, hji, ?_⟩
  rw [congrFun hde i]
  simp only [e]
  rw [Finset.sum_eq_single j (fun b _ hb => if_neg fun e => hb (hinj hpos' (e.trans hji.symm)))
    (by simp), if_pos hji]

end SpineCalculus
