/-
Chains of regular steps between equivariant triangulations of all cells.
-/
import Canon.ThreeDIndex.Invariance.Proofs.Cells.Quadruples
import Canon.ThreeDIndex.Invariance.Proofs.Regular.Walls

/-!
# Changing one orbit of cells at a time

A choice of quadruple triangulations that moves with the group can be changed on a single orbit of
cells.  There are finitely many orbits, and two regular triangulations of a cell are joined by
regular steps; so any two choices are joined by steps each changing one orbit by one regular step.

## Main definitions

* `SpineCalculus.IsQuadrupleChoice`: equivariant choices on all cells.
* `SpineCalculus.quadruplePoints`: the simplices of a family.
* `SpineCalculus.IsCellStep`: the steps.

## Main results

* `SpineCalculus.IsQuadrupleChoice.exists_update`: changing one orbit.
* `SpineCalculus.IsQuadrupleChoice.exists_chain`: any two choices are joined by steps.
-/

noncomputable section

open Set Hyperbolic Hyperbolic.SiteCells Hyperbolic.CompleteStructure Function
open SpineCalculus.EpsteinPenner
open scoped MatrixGroups OnePoint Classical Pointwise

namespace SpineCalculus

-- equality of points is decided as in the files on regular triangulations
attribute [local instance 2000] decEqPoint

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ}
  {g : Fin k → SL(2, ℂ)} {hΓ : S.Γ ≤ orientationPreserving} {m l : Fin k → S.Γ}
  {a b : Fin k → ℂ} (h : S.IsCuspCoordinates m l g a b) (hk : 0 < k)

/-- Quadruple triangulations of all cells that move with the group. -/
structure IsQuadrupleChoice (R : Space → Finset (Fin 4 → CuspSite hΓ g)) : Prop where
  isTriangulation : ∀ x, IsVertex (cuspSites (hΓ := hΓ) hk h) x →
    IsQuadrupleTriangulation h hk x (R x)
  smul : ∀ (γ : S.Γ) x, IsVertex (cuspSites (hΓ := hΓ) hk h) x →
    R ((cuspSiteAction (hΓ := hΓ) hk h).rep γ x) = (R x).image fun t => γ • t

/-- The simplices of a family of quadruples in the Klein model. -/
def quadruplePoints (R : Finset (Fin 4 → CuspSite hΓ g)) : Finset (Finset (Fin 3 → ℝ)) :=
  R.image fun t => Finset.univ.image fun i => sitePoint (t i)

/-- A step: outside the orbit of one cell nothing changes, and in that cell the simplices stay or
change by one regular step. -/
def IsCellStep (R R' : Space → Finset (Fin 4 → CuspSite hΓ g)) : Prop :=
  ∃ x, ∃ hx : IsVertex (cuspSites (hΓ := hΓ) hk h) x,
    (∀ y, IsVertex (cuspSites (hΓ := hΓ) hk h) y →
      (∀ γ : S.Γ, (cuspSiteAction (hΓ := hΓ) hk h).rep γ x ≠ y) → R' y = R y) ∧
    (quadruplePoints (R' x) = quadruplePoints (R x) ∨
      Regular.IsRegularStep (cellConfiguration h hk hx) (quadruplePoints (R x))
        (quadruplePoints (R' x)))

variable {h hk}

/-- The simplices of a family given by the facets of simplicial heights. -/
theorem quadruplePoints_eq {A : Finset (Fin 3 → ℝ)} {ω : (Fin 3 → ℝ) → ℝ}
    (hω : Regular.IsSimplicial A ω) {R : Finset (Fin 4 → CuspSite hΓ g)}
    (hfacet : ∀ t ∈ R, ∃ F, Regular.IsFacet A ω F ∧
      (F : Set (Fin 3 → ℝ)) = range fun i => sitePoint (t i))
    (hall : ∀ F, Regular.IsFacet A ω F → ∃ t ∈ R,
      (F : Set (Fin 3 → ℝ)) = range fun i => sitePoint (t i)) :
    quadruplePoints R = Regular.simplices A ω := by
  ext F
  rw [quadruplePoints, Finset.mem_image, hω.mem_simplices]
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨G, hG, hGt⟩ := hfacet t ht
    convert hG using 1
    exact Finset.coe_injective (by simp [hGt])
  · intro hF
    obtain ⟨t, ht, hFt⟩ := hall F hF
    exact ⟨t, ht, Finset.coe_injective (by simp [hFt])⟩

namespace IsQuadrupleChoice

variable {R R' : Space → Finset (Fin 4 → CuspSite hΓ g)} (hR : IsQuadrupleChoice h hk R)

include hR

/-- **One orbit of cells can be given any triangulation.** -/
theorem exists_update {x : Space} (hx : IsVertex (cuspSites (hΓ := hΓ) hk h) x)
    {r : Finset (Fin 4 → CuspSite hΓ g)} (hr : IsQuadrupleTriangulation h hk x r) :
    ∃ R', IsQuadrupleChoice h hk R' ∧ R' x = r ∧
      ∀ y, IsVertex (cuspSites (hΓ := hΓ) hk h) y →
        (∀ γ : S.Γ, (cuspSiteAction (hΓ := hΓ) hk h).rep γ x ≠ y) → R' y = R y := by
  set ρ := cuspSiteAction (hΓ := hΓ) hk h
  set R' : Space → Finset (Fin 4 → CuspSite hΓ g) := fun y =>
    if e : ∃ γ : S.Γ, ρ.rep γ x = y then r.image fun t => e.choose • t else R y with hR'
  have hin : ∀ γ : S.Γ, R' (ρ.rep γ x) = r.image fun t => γ • t := fun γ => by
    have e : ∃ δ : S.Γ, ρ.rep δ x = ρ.rep γ x := ⟨γ, rfl⟩
    have : e.choose = γ := by
      refine (inv_mul_eq_one.1 (ρ.free _ x hx.1.mem_future ?_)).symm
      rw [map_mul, Module.End.mul_apply, e.choose_spec, ← Module.End.mul_apply, ← map_mul,
        inv_mul_cancel, map_one, Module.End.one_apply]
    simp only [hR', dif_pos e, this]
  refine ⟨R', ⟨fun y hy => ?_, fun γ y hy => ?_⟩, ?_, fun y _ hy => ?_⟩
  · by_cases e : ∃ γ : S.Γ, ρ.rep γ x = y
    · obtain ⟨γ, rfl⟩ := e
      rw [hin]
      exact hr.smul hx γ
    · simp only [hR', dif_neg e]
      exact hR.isTriangulation y hy
  · by_cases e : ∃ δ : S.Γ, ρ.rep δ x = y
    · obtain ⟨δ, rfl⟩ := e
      rw [← Module.End.mul_apply, ← map_mul, hin, hin, Finset.image_image]
      simp only [Function.comp_def, mul_smul]
    · have e' : ¬∃ δ : S.Γ, ρ.rep δ x = ρ.rep γ y := fun ⟨δ, hδ⟩ => e ⟨γ⁻¹ * δ, by
        rw [map_mul, Module.End.mul_apply, hδ, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel,
          map_one, Module.End.one_apply]⟩
      show R' (ρ.rep γ y) = (R' y).image _
      simp only [hR', dif_neg e, dif_neg e']
      exact hR.smul γ y hy
  · have := hin 1
    rwa [map_one, Module.End.one_apply, show (r.image fun t => (1 : S.Γ) • t) = r by simp] at this
  · simp only [hR', dif_neg (show ¬∃ γ : S.Γ, ρ.rep γ x = y from not_exists.2 hy)]

/-- One orbit of cells reaches the values of another choice by steps. -/
theorem exists_chain_at (hR' : IsQuadrupleChoice h hk R') {x : Space}
    (hx : IsVertex (cuspSites (hΓ := hΓ) hk h) x) :
    ∃ Q, IsQuadrupleChoice h hk Q ∧
      Relation.ReflTransGen
        (fun P P' => IsQuadrupleChoice h hk P' ∧ IsCellStep h hk P P') R Q ∧
      ∀ y, IsVertex (cuspSites (hΓ := hΓ) hk h) y →
        ((∀ γ : S.Γ, (cuspSiteAction (hΓ := hΓ) hk h).rep γ x ≠ y) → Q y = R y) ∧
          ((∃ γ : S.Γ, (cuspSiteAction (hΓ := hΓ) hk h).rep γ x = y) → Q y = R' y) := by
  obtain ⟨ω, hω, hf, ha⟩ := (hR.isTriangulation x hx).exists_heights hx
  obtain ⟨ω', hω', hf', ha'⟩ := (hR'.isTriangulation x hx).exists_heights hx
  have hpath := Regular.reflTransGen_isRegularStep hω hω'
  rw [← quadruplePoints_eq hω hf ha, ← quadruplePoints_eq hω' hf' ha'] at hpath
  have key : ∀ U, Relation.ReflTransGen (Regular.IsRegularStep (cellConfiguration h hk hx))
      (quadruplePoints (R x)) U → ∃ Q, IsQuadrupleChoice h hk Q ∧
        Relation.ReflTransGen
          (fun P P' => IsQuadrupleChoice h hk P' ∧ IsCellStep h hk P P') R Q ∧
        quadruplePoints (Q x) = U ∧ ∀ y, IsVertex (cuspSites (hΓ := hΓ) hk h) y →
          (∀ γ : S.Γ, (cuspSiteAction (hΓ := hΓ) hk h).rep γ x ≠ y) → Q y = R y := by
    intro U hU
    induction hU with
    | refl => exact ⟨R, hR, Relation.ReflTransGen.refl, rfl, fun _ _ _ => rfl⟩
    | @tail U V _ hstep ih =>
      obtain ⟨Q, hQ, hchain, hQU, hoff⟩ := ih
      obtain ⟨η, hη, hV⟩ := hstep.2.2
      obtain ⟨r, hpos, hinj, hrf, hra, hreg⟩ := exists_quadruples h hk hx hη
      obtain ⟨Q', hQ', hQx, hQoff⟩ := hQ.exists_update hx (r := r)
        ⟨fun t ht => (hpos t ht).1, fun t ht => (hpos t ht).2.1, hinj, hreg⟩
      have e : quadruplePoints (Q' x) = V := by rw [hQx, quadruplePoints_eq hη hrf hra, hV]
      refine ⟨Q', hQ', hchain.tail ⟨hQ', x, hx, hQoff, Or.inr ?_⟩, e, fun y hy hne => ?_⟩
      · rw [e, hQU]
        exact hstep
      · rw [hQoff y hy hne, hoff y hy hne]
  obtain ⟨Q, hQ, hchain, hQU, hoff⟩ := key _ hpath
  obtain ⟨Q', hQ', hQx, hQoff⟩ := hQ.exists_update hx (hR'.isTriangulation x hx)
  refine ⟨Q', hQ', hchain.tail ⟨hQ', x, hx, hQoff, Or.inl (by rw [hQx, hQU])⟩,
    fun y hy => ⟨fun hne => by rw [hQoff y hy hne, hoff y hy hne], ?_⟩⟩
  rintro ⟨γ, rfl⟩
  rw [hQ'.smul γ x hx, hR'.smul γ x hx, hQx]

end IsQuadrupleChoice

variable (h hk) in
/-- Finitely many cells meet all orbits. -/
theorem exists_finset_forall_isVertex : ∃ K : Finset Space,
    (∀ x ∈ K, IsVertex (cuspSites (hΓ := hΓ) hk h) x) ∧
      ∀ y, IsVertex (cuspSites (hΓ := hΓ) hk h) y →
        ∃ x ∈ K, ∃ γ : S.Γ, (cuspSiteAction (hΓ := hΓ) hk h).rep γ x = y := by
  set ρ := cuspSiteAction (hΓ := hΓ) hk h
  obtain ⟨F, hF⟩ := exists_finset_forall_vertex ρ
  have hfin : {x | IsVertex (cuspSites (hΓ := hΓ) hk h) x ∧
      EpsteinPenner.contact (cuspSites (hΓ := hΓ) hk h) x ⊆ F}.Finite := by
    refine Set.Finite.of_finite_image
      (f := fun x => EpsteinPenner.contact (cuspSites (hΓ := hΓ) hk h) x)
      (F.finite_toSet.finite_subsets.subset ?_) fun x hx y _ e =>
        hx.1.eq_of_contact_subset (subset_of_eq e)
    rintro _ ⟨x, hx, rfl⟩
    exact hx.2
  refine ⟨hfin.toFinset, fun x hx => (hfin.mem_toFinset.1 hx).1, fun y hy => ?_⟩
  obtain ⟨γ, hγ⟩ := hF y hy
  refine ⟨ρ.rep γ y, hfin.mem_toFinset.2 ⟨isVertex_rep ρ γ hy, contact_rep ρ γ y ▸ hγ⟩, γ⁻¹, ?_⟩
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

/-- **Any two choices are joined by steps each changing one orbit of cells by one regular step.** -/
theorem IsQuadrupleChoice.exists_chain {R R' : Space → Finset (Fin 4 → CuspSite hΓ g)}
    (hR : IsQuadrupleChoice h hk R) (hR' : IsQuadrupleChoice h hk R') :
    ∃ Q, IsQuadrupleChoice h hk Q ∧
      Relation.ReflTransGen
        (fun P P' => IsQuadrupleChoice h hk P' ∧ IsCellStep h hk P P') R Q ∧
      ∀ y, IsVertex (cuspSites (hΓ := hΓ) hk h) y → Q y = R' y := by
  obtain ⟨K, hK, hcover⟩ := exists_finset_forall_isVertex (hΓ := hΓ) h hk
  suffices key : ∀ s ⊆ K, ∃ Q, IsQuadrupleChoice h hk Q ∧
      Relation.ReflTransGen
        (fun P P' => IsQuadrupleChoice h hk P' ∧ IsCellStep h hk P P') R Q ∧
      ∀ x ∈ s, ∀ γ : S.Γ, Q ((cuspSiteAction (hΓ := hΓ) hk h).rep γ x) =
        R' ((cuspSiteAction (hΓ := hΓ) hk h).rep γ x) by
    obtain ⟨Q, hQ, hchain, hall⟩ := key K Finset.Subset.rfl
    refine ⟨Q, hQ, hchain, fun y hy => ?_⟩
    obtain ⟨x, hx, γ, rfl⟩ := hcover y hy
    exact hall x hx γ
  intro s hs
  induction s using Finset.induction with
  | empty => exact ⟨R, hR, Relation.ReflTransGen.refl, by simp⟩
  | @insert z s hz ih =>
    obtain ⟨Q, hQ, hchain, hall⟩ := ih ((Finset.subset_insert z s).trans hs)
    have hzv := hK z (hs (Finset.mem_insert_self z s))
    obtain ⟨Q', hQ', hchain', hval⟩ := hQ.exists_chain_at hR' hzv
    refine ⟨Q', hQ', hchain.trans hchain', fun x hx γ => ?_⟩
    have hy := isVertex_rep (cuspSiteAction (hΓ := hΓ) hk h) γ (hK x (hs hx))
    by_cases e : ∃ δ : S.Γ, (cuspSiteAction (hΓ := hΓ) hk h).rep δ z =
        (cuspSiteAction (hΓ := hΓ) hk h).rep γ x
    · exact (hval _ hy).2 e
    · rw [(hval _ hy).1 (not_exists.1 e)]
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact absurd ⟨γ, rfl⟩ e
      · exact hall x hx γ

variable (h hk) in
/-- An equivariant choice exists. -/
theorem exists_isQuadrupleChoice :
    ∃ R : Space → Finset (Fin 4 → CuspSite hΓ g), IsQuadrupleChoice h hk R :=
  let ⟨R, hmove, hR⟩ := exists_equivariant_isQuadrupleTriangulation (hΓ := hΓ) h hk
  ⟨R, hR, hmove⟩

end SpineCalculus
