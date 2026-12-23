/-
Triangulations of all cells by quadruples of sites, equivariantly.
-/
import Canon.ThreeDIndex.Invariance.Proofs.Cells.Triangulation
import Canon.ThreeDIndex.Invariance.Proofs.Regular.Projective
import Canon.Lemmas.SpineCalculus.Filling.ConeTriangulation
import Canon.Lemmas.SpineCalculus.Filling.EquivariantChoice

/-!
# Quadruples over a cell

A family of quadruples of sites triangulates a cell when its members are positive, one for each
simplex of a regular triangulation of the cell.  The group carries such families to such families,
their cones triangulate the cone over the cell, and they can be chosen equivariantly on all cells.

## Main definitions

* `SpineCalculus.IsQuadrupleTriangulation`: the families.

## Main results

* `SpineCalculus.exists_isQuadrupleTriangulation`: every cell has one.
* `SpineCalculus.IsQuadrupleTriangulation.smul`: the group carries them.
* `SpineCalculus.IsQuadrupleTriangulation.isConeTriangulation`: their cones.
* `SpineCalculus.exists_equivariant_isQuadrupleTriangulation`: an equivariant choice.
-/

noncomputable section

open Set Hyperbolic Hyperbolic.SiteCells Hyperbolic.CompleteStructure Function
open SpineCalculus.EpsteinPenner
open scoped MatrixGroups OnePoint

namespace SpineCalculus

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ}
  {g : Fin k → SL(2, ℂ)} {hΓ : S.Γ ≤ orientationPreserving} {m l : Fin k → S.Γ}
  {a b : Fin k → ℂ} (h : S.IsCuspCoordinates m l g a b) (hk : 0 < k)

/-- The quadruples `R` triangulate the cell of `x` regularly. -/
structure IsQuadrupleTriangulation (x : Space) (R : Finset (Fin 4 → CuspSite hΓ g)) : Prop where
  mem : ∀ t ∈ R, ∀ i : Fin 4, t i ∈ EpsteinPenner.contact (cuspSites (hΓ := hΓ) hk h) x
  pos : ∀ t ∈ R, 0 < coneDet fun i => (t i).vec
  eq_of_range : ∀ t ∈ R, ∀ t' ∈ R, range t = range t' → t = t'
  regular : Geometry.IsRegularTriangulation (kleinPoint '' cellPoints (hΓ := hΓ) h hk x)
    {F | ∃ t ∈ R, F = kleinPoint '' range fun i => cuspPoint hΓ g (t i)}

variable {h hk} {x : Space} {R : Finset (Fin 4 → CuspSite hΓ g)}

namespace IsQuadrupleTriangulation

variable (hR : IsQuadrupleTriangulation h hk x R)
include hR

/-- The members are injective. -/
theorem injective {t : Fin 4 → CuspSite hΓ g} (ht : t ∈ R) : Injective t := fun _ _ e =>
  (linearIndependent_of_coneDet_ne_zero (hR.pos t ht).ne').injective (congrArg Orbit.vec e)

/-- The vectors of a member span. -/
theorem span_eq_top {t : Fin 4 → CuspSite hΓ g} (ht : t ∈ R) :
    Submodule.span ℝ (range fun i => (t i).vec) = ⊤ :=
  (linearIndependent_of_coneDet_ne_zero (hR.pos t ht).ne').span_eq_top_of_card_eq_finrank
    (by rw [finrank_space]; rfl)

/-- **A member lies in one cell only.** -/
theorem eq_of_mem {t : Fin 4 → CuspSite hΓ g} (ht : t ∈ R) {x' : Space}
    (h' : ∀ i, t i ∈ EpsteinPenner.contact (cuspSites (hΓ := hΓ) hk h) x') : x = x' := by
  refine sub_eq_zero.1 (eq_zero_of_forall_polar_eq_zero fun z => ?_)
  have hz : z ∈ Submodule.span ℝ (range fun i => (t i).vec) :=
    (hR.span_eq_top ht).symm ▸ Submodule.mem_top
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i, rfl⟩ := hz
    have e := (hR.mem t ht i : _ = (1 : ℝ)).trans (h' i : _ = (1 : ℝ)).symm
    simp only [Sites.value, site_cuspSites] at e
    simp [map_sub, polar_comm x, polar_comm x', e]
  | zero => simp
  | add z w _ _ hz hw => rw [map_add, hz, hw, add_zero]
  | smul c z _ hz => rw [map_smul, hz, smul_zero]

/-- The heights of a family: the simplices are the sets of points of the members. -/
theorem exists_heights (hx : IsVertex (cuspSites (hΓ := hΓ) hk h) x) :
    ∃ ω, Regular.IsSimplicial (cellConfiguration h hk hx) ω ∧
      (∀ t ∈ R, ∃ F, Regular.IsFacet (cellConfiguration h hk hx) ω F ∧
        (F : Set (Fin 3 → ℝ)) = range fun i => sitePoint (t i)) ∧
      ∀ F, Regular.IsFacet (cellConfiguration h hk hx) ω F → ∃ t ∈ R,
        (F : Set (Fin 3 → ℝ)) = range fun i => sitePoint (t i) := by
  have hreg := hR.regular
  rw [← coe_cellConfiguration h hk hx] at hreg
  obtain ⟨ω, hω, e⟩ := Regular.exists_isSimplicial_of_isRegularTriangulation hreg
  refine ⟨ω, hω, fun t ht => ?_, fun F hF => ?_⟩
  · obtain ⟨F, hF, hFt⟩ := e.subset ⟨t, ht, rfl⟩
    exact ⟨F, hF, hFt.trans (range_comp _ _).symm⟩
  · obtain ⟨t, ht, hFt⟩ := e.symm.subset ⟨F, hF, rfl⟩
    exact ⟨t, ht, hFt.trans (range_comp _ _).symm⟩

open Classical in
/-- **The cones over the members triangulate the cone over the cell.** -/
theorem isConeTriangulation (hx : IsVertex (cuspSites (hΓ := hΓ) hk h) x) :
    Filling.IsConeTriangulation (fun v : CuspSite hΓ g => v.vec) hx.1.finite_contact.toFinset
      (R.image fun t => Finset.univ.image t) := by
  obtain ⟨ω, -, hfacet, hall⟩ := hR.exists_heights hx
  have hcoe : ∀ t : Fin 4 → CuspSite hΓ g, ((Finset.univ.image t : Finset _) : Set _) = range t :=
    fun t => by simp
  refine ⟨fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, fun z hz => ?_, ?_⟩
  · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hs
    intro v hv
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
    exact hx.1.finite_contact.mem_toFinset.2 (hR.mem t ht i)
  · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hs
    rw [hcoe, linearIndepOn_range_iff (hR.injective ht)]
    exact linearIndependent_of_coneDet_ne_zero (hR.pos t ht).ne'
  · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hs
    rw [hcoe, ← range_comp, Finite.coe_toFinset]
    exact (hR.span_eq_top ht).trans hx.2.symm
  · obtain ⟨c, hc, rfl⟩ := hz
    obtain ⟨t, ht, d, hd, hde⟩ := exists_quadruple_combination h hk hx hR.pos hall
      (s := c.support) (fun v hv => hx.1.finite_contact.mem_toFinset.1 (hc.support_subset hv))
      (c := c) fun v _ => hc.nonneg v
    refine ⟨_, Finset.mem_image.2 ⟨t, ht, rfl⟩, ?_⟩
    have hz : Finsupp.linearCombination ℝ (fun v : CuspSite hΓ g => v.vec) c =
        ∑ i, d i • (t i).vec := by
      rw [hde, Finsupp.linearCombination_apply]
      rfl
    rw [hz]
    exact Filling.InCone.sum _ fun i _ =>
      (Filling.InCone.vertex (Finset.mem_image_of_mem t (Finset.mem_univ i))).smul (hd i)
  · intro s hs s' hs' c c' hc hc' e
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨t', ht', rfl⟩ := Finset.mem_image.1 hs'
    obtain ⟨F, hF, hFt⟩ := hfacet t ht
    obtain ⟨F', hF', hFt'⟩ := hfacet t' ht'
    have esum : ∀ (u : Fin 4 → CuspSite hΓ g), Injective u → ∀ b : CuspSite hΓ g →₀ ℝ,
        b.support ⊆ Finset.univ.image u →
        Finsupp.linearCombination ℝ (fun v : CuspSite hΓ g => v.vec) b = ∑ i, b (u i) • (u i).vec :=
      fun u hu b hb => by
        rw [Finsupp.linearCombination_apply,
          Finsupp.sum_of_support_subset b hb (fun v r => r • v.vec) fun v _ => zero_smul ℝ _,
          Finset.sum_image fun i _ j _ e => hu e]
    have he : ∑ i, c (t i) • (t i).vec = ∑ i, c' (t' i) • (t' i).vec := by
      rw [← esum t (hR.injective ht) c hc.support_subset,
        ← esum t' (hR.injective ht') c' hc'.support_subset, e]
    ext v
    by_cases hv : c v = 0
    · by_contra hne
      have hv' : c' v ≠ 0 := fun h0 => hne (hv.trans h0.symm)
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (hc'.support_subset (Finsupp.mem_support_iff.2 hv'))
      obtain ⟨i, hi, hi'⟩ := exists_eq_of_quadruple_combination h hk hx (hR.pos t' ht')
        (hR.pos t ht) hF' hF hFt' hFt (fun _ => hc'.nonneg _) (fun _ => hc.nonneg _) he.symm hv'
      exact hv' (hi'.symm.trans (hi ▸ hv))
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (hc.support_subset (Finsupp.mem_support_iff.2 hv))
      obtain ⟨j, hj, hj'⟩ := exists_eq_of_quadruple_combination h hk hx (hR.pos t ht)
        (hR.pos t' ht') hF hF' hFt hFt' (fun _ => hc.nonneg _) (fun _ => hc'.nonneg _) he hv
      rw [← hj', hj]

open Classical in
/-- **The group carries quadruple triangulations.** -/
theorem smul (hx : IsVertex (cuspSites (hΓ := hΓ) hk h) x) (γ : S.Γ) :
    IsQuadrupleTriangulation h hk ((cuspSiteAction (hΓ := hΓ) hk h).rep γ x)
      (R.image fun t => γ • t) := by
  set ρ := cuspSiteAction (hΓ := hΓ) hk h
  have hvec : ∀ v : CuspSite hΓ g, (γ • v).vec = S.linearAction hΓ γ v.vec := fun v =>
    Orbit.vec_smul _ _
  refine ⟨fun t ht i => ?_, fun t ht => ?_, fun t ht t' ht' e => ?_, ?_⟩
  · obtain ⟨t, htR, rfl⟩ := Finset.mem_image.1 ht
    rw [contact_rep]
    exact Set.smul_mem_smul_set (hR.mem t htR i)
  · obtain ⟨t, htR, rfl⟩ := Finset.mem_image.1 ht
    have e : (fun i => ((γ • t) i).vec) = S.linearAction hΓ γ ∘ fun i => (t i).vec :=
      funext fun i => hvec _
    rw [e, coneDet_map]
    exact mul_pos (det_congruence_pos _) (hR.pos t htR)
  · obtain ⟨t, htR, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨t', htR', rfl⟩ := Finset.mem_image.1 ht'
    rw [hR.eq_of_range t htR t' htR' ?_]
    have e' : (γ • ·) '' range t = (γ • ·) '' range t' := by
      rw [← range_comp, ← range_comp]
      exact e
    exact (MulAction.injective γ).image_injective e'
  · set L := (S.linearAction hΓ γ : Space →ₗ[ℝ] Space) with hL
    set P := EpsteinPenner.contact (cuspSites (hΓ := hΓ) hk h) x with hP
    have hinj : Injective (height.prod kleinMap) := fun u w e => frameEquiv.injective <| by
      have e1 : height u = height w := congrArg Prod.fst e
      have e2 : kleinMap u = kleinMap w := congrArg Prod.snd e
      show Matrix.vecCons (height u) (kleinMap u) = Matrix.vecCons (height w) (kleinMap w)
      rw [e1, e2]
    have hproj : ∀ v : CuspSite hΓ g, kleinMap v.vec = height v.vec • sitePoint v := fun v => by
      rw [sitePoint, ← klein_vec, klein,
        smul_inv_smul₀ (height_smul_ofKlein_kleinPoint v).1.ne']
    have hC : Regular.IsConeOver height kleinMap P sitePoint fun v : CuspSite hΓ g => v.vec :=
      ⟨hinj, fun v _ => (height_smul_ofKlein_kleinPoint v).1, fun v _ => hproj v,
        (sitePoint_injective h).injOn⟩
    have hC' : Regular.IsConeOver (height ∘ₗ L) (kleinMap ∘ₗ L) P (fun v => sitePoint (γ • v))
        fun v : CuspSite hΓ g => v.vec := by
      have hLinj : Injective L := fun u w e => by
        have e' := congrArg (S.linearAction hΓ γ⁻¹) e
        simpa [hL, ← Module.End.mul_apply, ← map_mul] using e'
      refine ⟨hinj.comp hLinj, fun v _ => ?_, fun v _ => ?_,
        ((sitePoint_injective h).comp (MulAction.injective γ)).injOn⟩
      · show 0 < height (L v.vec)
        rw [hL, ← hvec]
        exact (height_smul_ofKlein_kleinPoint _).1
      · show kleinMap (L v.vec) = height (L v.vec) • _
        rw [hL, ← hvec]
        exact hproj _
    have himg : kleinPoint '' cellPoints (hΓ := hΓ) h hk x = sitePoint '' P := by
      rw [cellPoints, image_image]
      rfl
    have himg' : kleinPoint '' cellPoints (hΓ := hΓ) h hk (ρ.rep γ x) =
        (fun v => sitePoint (γ • v)) '' P := by
      rw [cellPoints, contact_rep, image_image, ← Set.image_smul, image_image]
      rfl
    have hreg := hR.regular
    rw [himg] at hreg
    have e : {F | ∃ t ∈ R, F = kleinPoint '' range fun i => cuspPoint hΓ g (t i)} =
        (fun G => sitePoint '' G) '' ((fun t : Fin 4 → CuspSite hΓ g => range t) '' R) := by
      ext F
      simp [← range_comp, Function.comp_def, sitePoint, eq_comm]
    rw [e] at hreg
    have htop : affineSpan ℝ (sitePoint '' P) = ⊤ := himg ▸ (affineSpan_eq_top_iff _).2 hx.2
    have htop' : affineSpan ℝ ((fun v => sitePoint (γ • v)) '' P) = ⊤ :=
      himg' ▸ (affineSpan_eq_top_iff _).2 (isVertex_rep ρ γ hx).2
    have := hC.isRegularTriangulation_transfer hC' htop htop'
      (by rintro _ ⟨t, ht, rfl⟩ _ ⟨i, rfl⟩; exact hR.mem t ht i) hx.1.finite_contact hreg
    rw [himg']
    convert this using 1
    ext F
    simp [← range_comp, Function.comp_def, sitePoint, eq_comm]

end IsQuadrupleTriangulation

/-- Every cell has a quadruple triangulation. -/
theorem exists_isQuadrupleTriangulation (hx : IsVertex (cuspSites (hΓ := hΓ) hk h) x) :
    ∃ R : Finset (Fin 4 → CuspSite hΓ g), IsQuadrupleTriangulation h hk x R := by
  obtain ⟨ω, hω⟩ := Regular.exists_isSimplicial (cellConfiguration h hk hx)
  obtain ⟨R, hpos, hinj, -, -, hreg⟩ := exists_quadruples h hk hx hω
  exact ⟨R, fun t ht => (hpos t ht).1, fun t ht => (hpos t ht).2.1, hinj, hreg⟩

variable (h hk) in
open Classical in
/-- **Quadruple triangulations of all cells can be chosen equivariantly.** -/
theorem exists_equivariant_isQuadrupleTriangulation :
    ∃ R : Space → Finset (Fin 4 → CuspSite hΓ g),
      (∀ (γ : S.Γ) x, IsVertex (cuspSites (hΓ := hΓ) hk h) x →
        R ((cuspSiteAction (hΓ := hΓ) hk h).rep γ x) = (R x).image fun t => γ • t) ∧
      ∀ x, IsVertex (cuspSites (hΓ := hΓ) hk h) x → IsQuadrupleTriangulation h hk x (R x) := by
  set ρ := cuspSiteAction (hΓ := hΓ) hk h
  let _ : MulAction S.Γ Space :=
    { smul := fun γ x => ρ.rep γ x
      one_smul := fun x => show ρ.rep 1 x = x by rw [map_one]; rfl
      mul_smul := fun γ δ x => show ρ.rep (γ * δ) x = ρ.rep γ (ρ.rep δ x) by rw [map_mul]; rfl }
  exact Filling.exists_equivariant_choice (D := {x | IsVertex (cuspSites (hΓ := hΓ) hk h) x})
    (fun γ x hx => isVertex_rep ρ γ hx)
    (fun γ x hx e => ρ.free γ x hx.1.mem_future e)
    (fun γ R => R.image fun t => γ • t)
    (fun γ δ R => by simp [Finset.image_image, Function.comp_def, mul_smul])
    (fun x R => IsVertex (cuspSites (hΓ := hΓ) hk h) x → IsQuadrupleTriangulation h hk x R)
    (fun γ x hx R hR _ => (hR hx).smul hx γ)
    (fun x hx => (exists_isQuadrupleTriangulation hx).imp fun R hR _ => hR)
    |>.imp fun R hR => ⟨hR.1, fun x hx => hR.2 x hx hx⟩

end SpineCalculus
