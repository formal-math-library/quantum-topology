/-
The solid tetrahedra of a subordinate triangulation as quadruples of sites.
-/
import Canon.ThreeDIndex.Invariance.Proofs.Cells.Steps
import Canon.ThreeDIndex.Invariance.Proofs.Lift.Basic

/-!
# Solid lifts and quadruples

In a triangulation subordinate to the Epstein–Penner decomposition the solid lifts in the cells,
read as quadruples of sites, are an equivariant choice of quadruple triangulations.  Each quadruple
comes from exactly one lift and each solid lift from exactly one cell.

## Main definitions

* `SpineCalculus.solidQuadruples`: the quadruples of the solid lifts in a cell.

## Main results

* `SpineCalculus.isQuadrupleChoice_solidQuadruples`: they form an equivariant choice.
* `SpineCalculus.existsUnique_lift_of_mem_solidQuadruples`: one lift for each quadruple.
* `SpineCalculus.existsUnique_cell_of_isSolidIn`: one cell for each solid lift.
-/

noncomputable section

open Set Function TuraevViro TuraevViro.GluedTetrahedra Hyperbolic Hyperbolic.CompleteStructure
  Hyperbolic.SiteCells
open SpineCalculus.EpsteinPenner
open scoped Manifold MatrixGroups OnePoint

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {T : GluedTetrahedra M} {S : CompleteStructure ↥((𝓡∂ 3).interior M)} {k : ℕ}
  {g : Fin k → SL(2, ℂ)} {hΓ : S.Γ ≤ orientationPreserving} {m l : Fin k → S.Γ} {a b : Fin k → ℂ}
  {v : T.Lift S → Fin 4 → OnePoint ℂ}

variable (v) (h : S.IsCuspCoordinates m l g a b) (hk : 0 < k)

/-- A quadruple is solid in the cell of `x` when it is the quadruple of the vertices of a solid
lift there. -/
def IsSolidQuadruple (x : Space) (t : Fin 4 → CuspSite hΓ g) : Prop :=
  ∃ L : T.Lift S, IsSolidIn v (cellPoints (hΓ := hΓ) h hk x) L ∧
    ∀ i, cuspPoint hΓ g (t i) = v L i

open Classical in
/-- The quadruples of the solid lifts in the cell of `x`. -/
def solidQuadruples (x : Space) : Finset (Fin 4 → CuspSite hΓ g) :=
  if hx : IsVertex (cuspSites (hΓ := hΓ) hk h) x then
    (Fintype.piFinset fun _ => hx.1.finite_contact.toFinset).filter (IsSolidQuadruple v h hk x)
  else ∅

variable {v h hk}

/-- The members are the solid quadruples in contact. -/
theorem mem_solidQuadruples {x : Space} (hx : IsVertex (cuspSites (hΓ := hΓ) hk h) x)
    {t : Fin 4 → CuspSite hΓ g} :
    t ∈ solidQuadruples v h hk x ↔ IsSolidQuadruple v h hk x t := by
  classical
  rw [solidQuadruples, dif_pos hx, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨And.right, fun ht => ⟨fun i => ?_, ht⟩⟩
  obtain ⟨L, ⟨hL, -⟩, htL⟩ := ht
  obtain ⟨u, hu, hue⟩ := hL ⟨i, rfl⟩
  have e : t i = u := cuspPoint_injective h ((htL i).trans hue.symm)
  exact hx.1.finite_contact.mem_toFinset.2 (e ▸ hu)

/-- A solid lift in a cell gives a quadruple there. -/
theorem exists_mem_solidQuadruples {x : Space} (hx : IsVertex (cuspSites (hΓ := hΓ) hk h) x)
    {L : T.Lift S} (hL : IsSolidIn v (cellPoints (hΓ := hΓ) h hk x) L) :
    ∃ t ∈ solidQuadruples v h hk x, ∀ i, cuspPoint hΓ g (t i) = v L i := by
  choose t _ ht using fun i => hL.1 (mem_range_self i)
  exact ⟨t, (mem_solidQuadruples hx).2 ⟨L, hL, ht⟩, ht⟩

variable (h hk) in
/-- **The solid lifts give a quadruple triangulation of every cell.** -/
theorem isQuadrupleTriangulation_solidQuadruples (hg : S.IsEqualVolumeSystem g)
    (hfill : IsFilled v {P | S.IsCanonicalCell g P}) {x : Space}
    (hx : IsVertex (cuspSites (hΓ := hΓ) hk h) x) :
    IsQuadrupleTriangulation h hk x (solidQuadruples (hΓ := hΓ) v h hk x) := by
  obtain ⟨hreg, hinj⟩ := hfill.1 (cellPoints (hΓ := hΓ) h hk x)
    ((isCanonicalCell_iff_exists_isVertex (hΓ := hΓ) h hk hg _).2 ⟨x, hx, rfl⟩)
  refine ⟨fun t ht i => ?_, fun t ht => ?_, fun t ht t' ht' e => ?_, ?_⟩
  · classical
    rw [solidQuadruples, dif_pos hx, Finset.mem_filter, Fintype.mem_piFinset] at ht
    exact hx.1.finite_contact.mem_toFinset.1 (ht.1 i)
  · obtain ⟨L, ⟨-, hpos⟩, htL⟩ := (mem_solidQuadruples hx).1 ht
    rw [← funext htL] at hpos
    exact (isPositiveTetrahedron_iff_coneDet_pos (fun _ => (vec_cuspSite_mem _).1)
      (fun _ => (vec_cuspSite_mem _).2.1) fun _ => (vec_cuspSite_mem _).2.2).1 hpos
  · obtain ⟨L, hL, htL⟩ := (mem_solidQuadruples hx).1 ht
    obtain ⟨L', hL', htL'⟩ := (mem_solidQuadruples hx).1 ht'
    have hLL : L = L' := hinj hL hL' (by
      show range (v L) = range (v L')
      rw [← funext htL, ← funext htL']
      exact (range_comp (cuspPoint hΓ g) t).trans
        ((congrArg _ e).trans (range_comp (cuspPoint hΓ g) t').symm))
    subst hLL
    exact funext fun i => cuspPoint_injective h ((htL i).trans (htL' i).symm)
  · convert hreg using 1
    ext F
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨L, hL, htL⟩ := (mem_solidQuadruples hx).1 ht
      exact ⟨L, hL, by rw [← funext htL]⟩
    · rintro ⟨L, hL, rfl⟩
      obtain ⟨t, ht, htL⟩ := exists_mem_solidQuadruples hx hL
      exact ⟨t, ht, by rw [← funext htL]⟩

variable (h hk) in
/-- **Each quadruple comes from exactly one solid lift.** -/
theorem existsUnique_lift_of_mem_solidQuadruples (hg : S.IsEqualVolumeSystem g)
    (hfill : IsFilled v {P | S.IsCanonicalCell g P}) {x : Space}
    (hx : IsVertex (cuspSites (hΓ := hΓ) hk h) x) {t : Fin 4 → CuspSite hΓ g}
    (ht : t ∈ solidQuadruples v h hk x) :
    ∃! L : T.Lift S, IsSolidIn v (cellPoints (hΓ := hΓ) h hk x) L ∧
      ∀ i, cuspPoint hΓ g (t i) = v L i := by
  obtain ⟨L, hL, htL⟩ := (mem_solidQuadruples hx).1 ht
  refine ⟨L, ⟨hL, htL⟩, fun L' hL' => ?_⟩
  refine (hfill.1 _ ((isCanonicalCell_iff_exists_isVertex (hΓ := hΓ) h hk hg _).2
    ⟨x, hx, rfl⟩)).2 hL'.1 hL ?_
  show range (v L') = range (v L)
  rw [← funext htL, ← funext hL'.2]

variable (h hk) in
/-- **A solid lift lies in exactly one cell.** -/
theorem existsUnique_cell_of_isSolidIn (hg : S.IsEqualVolumeSystem g)
    (hfill : IsFilled v {P | S.IsCanonicalCell g P}) {P : Set (OnePoint ℂ)}
    (hP : S.IsCanonicalCell g P) {L : T.Lift S} (hL : IsSolidIn v P L) :
    ∃! x : Space, IsVertex (cuspSites (hΓ := hΓ) hk h) x ∧
      ∃ t ∈ solidQuadruples v h hk x, ∀ i, cuspPoint hΓ g (t i) = v L i := by
  obtain ⟨x, hx, rfl⟩ := exists_eq_cellPoints hΓ hP h hk
  obtain ⟨t, ht, htL⟩ := exists_mem_solidQuadruples hx hL
  refine ⟨x, ⟨hx, t, ht, htL⟩, fun y ⟨hy, u, hu, huL⟩ => ?_⟩
  obtain rfl : u = t := funext fun i => cuspPoint_injective h ((huL i).trans (htL i).symm)
  exact (isQuadrupleTriangulation_solidQuadruples h hk hg hfill hy).eq_of_mem hu
    ((isQuadrupleTriangulation_solidQuadruples h hk hg hfill hx).mem u ht)

variable [T2Space M] [CompactSpace M]

/-- Translates of solid quadruples are solid. -/
theorem isSolidQuadruple_smul (hv : ∀ L : T.Lift S, L.HasIdealVertices (v L)) {x : Space}
    {t : Fin 4 → CuspSite hΓ g} (ht : IsSolidQuadruple v h hk x t) (γ : S.Γ) :
    IsSolidQuadruple v h hk ((cuspSiteAction (hΓ := hΓ) hk h).rep γ x) (γ • t) := by
  obtain ⟨L, ⟨hL, hpos⟩, htL⟩ := ht
  have hA := moebius_lift hΓ γ
  refine ⟨Lift.smul γ L, ⟨?_, ?_⟩, fun i => ?_⟩
  · rw [Lift.vertex_smul hΓ hv]
    rintro _ ⟨i, rfl⟩
    obtain ⟨u, hu, hue⟩ := hL ⟨i, rfl⟩
    refine ⟨γ • u, ?_, by rw [cuspPoint_smul hA, hue]⟩
    rw [contact_rep]
    exact Set.smul_mem_smul_set hu
  · rw [Lift.vertex_smul hΓ hv]
    exact (isPositiveTetrahedron_moebius_iff _ _).2 hpos
  · rw [Lift.vertex_smul hΓ hv, Pi.smul_apply, cuspPoint_smul hA, htL]

variable (h hk) in
/-- **The solid quadruples are an equivariant choice of quadruple triangulations.** -/
theorem isQuadrupleChoice_solidQuadruples (hv : ∀ L : T.Lift S, L.HasIdealVertices (v L))
    (hg : S.IsEqualVolumeSystem g) (hfill : IsFilled v {P | S.IsCanonicalCell g P}) :
    IsQuadrupleChoice h hk (solidQuadruples (hΓ := hΓ) v h hk) := by
  classical
  set ρ := cuspSiteAction (hΓ := hΓ) hk h
  refine ⟨fun x hx => isQuadrupleTriangulation_solidQuadruples h hk hg hfill hx,
    fun γ x hx => ?_⟩
  ext t
  rw [mem_solidQuadruples (isVertex_rep ρ γ hx), Finset.mem_image]
  constructor
  · intro ht
    refine ⟨γ⁻¹ • t, (mem_solidQuadruples hx).2 ?_, smul_inv_smul _ _⟩
    have := isSolidQuadruple_smul hv ht γ⁻¹
    rwa [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] at this
  · rintro ⟨t, ht, rfl⟩
    exact isSolidQuadruple_smul hv ((mem_solidQuadruples hx).1 ht) γ

end SpineCalculus

end
