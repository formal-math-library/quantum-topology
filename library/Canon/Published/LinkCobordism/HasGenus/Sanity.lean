/-
Tests for the genus of a link cobordism.
-/
import Canon.Knot.Cobordism.Sanity
import Canon.Knot.RibbonConcordance.Sanity
import Canon.Lemmas.Knot.Cobordism.CupDisc
import Canon.Lemmas.Knot.Cobordism.GenusOne
import Canon.Lemmas.Surface.DiscTheoremBoundary
import Canon.Lemmas.Surface.PlanarType
import Canon.Lemmas.Surface.TypeEuler
import Canon.Lemmas.Surface.TypeGenus
import Canon.Published.LinkCobordism.HasGenus
import Canon.Surface.Basic.Sanity

/-!
# Tests for the genus of a link cobordism

* A cobordism between two knots has genus `0` exactly when it is a concordance, an annulus from the
  one to the other.  So the cylinder over a knot has genus `0`.
* The cylinder over the round unknot with one handle has genus `1` and no other genus.
* The death of a circle, a disc, has genus `0`: one of the two links is empty there.
* The cylinder over a link of two components has no genus, as it is not connected.
* The genus of a cobordism is unique, and its Euler characteristic is `2 - 2 g - n₀ - n₁` for ends
  with `n₀` and `n₁` components.
-/

namespace Published.LinkCobordism.HasGenusTest

open Set
open scoped Manifold

variable {n₀ n₁ : ℕ}
  {L₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}

/-- Property. A cobordism with a genus is connected, and it has only one genus. -/
theorem connectedSpace_and_unique {S : Knot.LinkCobordism L₀ L₁} {g : ℕ} (h : HasGenus S g) :
    ConnectedSpace S.surface ∧ ∀ g', HasGenus S g' → g' = g :=
  ⟨Surface.BasicSanity.connectedSpace_of_isOfType h, fun _ h' =>
    Surface.IsOfType.genus_unique h' h⟩

/-- Value. A cobordism of genus `g` between links with `n₀` and `n₁` components has the Euler
characteristic `2 - 2 g - n₀ - n₁`. -/
theorem eulerCharacteristic_surface {S : Knot.LinkCobordism L₀ L₁} {g : ℕ} (h : HasGenus S g) :
    AlgebraicTopology.eulerCharacteristic S.surface = 2 - 2 * g - n₀ - n₁ := by
  have h1 := (Surface.IsOfType.eulerCharacteristic_eq_of_compact h).2
  push_cast at h1
  linarith

/-- Example. The cylinder over the round unknot with one handle is a cobordism of genus `1`, and of
no other genus. -/
theorem exists_hasGenus_one :
    ∃ S : Knot.LinkCobordism Knot.unknot Knot.unknot, ∀ g, HasGenus S g ↔ g = 1 := by
  obtain ⟨S, hS⟩ := Knot.LinkCobordism.exists_genus_one
  have hS' : HasGenus S 1 := hS
  exact ⟨S, fun g => ⟨(connectedSpace_and_unique hS').2 g, fun h => h ▸ hS'⟩⟩

/-- Example. The death of a circle is a cobordism of genus `0` from the round unknot to the empty
link. -/
theorem hasGenus_cupCobordism : HasGenus Knot.cupCobordism 0 :=
  Knot.isOfType_cupCobordism_surface

/-- Property. A cobordism between two knots has genus `0` exactly when it is a concordance of the
two knots. -/
theorem hasGenus_zero_iff_isConcordance
    {K₀ K₁ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (S : Knot.LinkCobordism K₀ K₁) : HasGenus S 0 ↔ S.IsConcordance := by
  have hbot : ∀ s, (K₀ 0 s, (0 : ℝ)) ∈ S.surface := fun s => by
    have h : K₀ 0 s ∈ {x | (x, (0 : ℝ)) ∈ S.surface} := by
      rw [S.surface_slice_zero]
      exact mem_iUnion.2 ⟨0, s, rfl⟩
    exact h
  have htop : ∀ s, (K₁ 0 s, (1 : ℝ)) ∈ S.surface := fun s => by
    have h : K₁ 0 s ∈ {x | (x, (1 : ℝ)) ∈ S.surface} := by
      rw [S.surface_slice_one]
      exact mem_iUnion.2 ⟨0, s, rfl⟩
    exact h
  constructor
  · intro h p hp
    have hc : IsPreconnected S.surface :=
      (isConnected_iff_connectedSpace.2 (connectedSpace_and_unique h).1).isPreconnected
    obtain ⟨f, -⟩ := Surface.IsOfType.exists_homeomorph_image_ball (m := 0) h
      Surface.isOfType_cylinder (W := fun k => k.elim0) (W' := fun k => k.elim0)
      (fun k => k.elim0) (fun k => k.elim0) (fun k => k.elim0) (fun k => k.elim0)
    rw [hc.connectedComponentIn hp]
    exact ⟨⟨f⟩, ⟨_, hbot 0, rfl⟩, _, htop 0, rfl⟩
  · intro h
    obtain ⟨⟨f⟩, -⟩ := h _ (hbot 0)
    have hC : connectedComponentIn S.surface (K₀ 0 0, (0 : ℝ)) = S.surface := by
      refine Subset.antisymm (connectedComponentIn_subset _ _) fun q hq => ?_
      obtain ⟨-, ⟨r, hr, hr0⟩, -⟩ := h q hq
      have hrK : r.1 ∈ {x | (x, (0 : ℝ)) ∈ S.surface} := by
        have hrS := connectedComponentIn_subset _ _ hr
        rwa [← Prod.mk.eta (p := r), hr0] at hrS
      rw [S.surface_slice_zero] at hrK
      obtain ⟨i, s, hs⟩ := mem_iUnion.1 hrK
      obtain rfl := Subsingleton.elim 0 i
      have hpre : IsPreconnected (range fun s => (K₀ 0 s, (0 : ℝ))) :=
        isPreconnected_range ((K₀.contMDiff 0).continuous.prodMk continuous_const)
      have hrC := hpre.subset_connectedComponentIn ⟨0, rfl⟩ (range_subset_iff.2 hbot)
        (show r ∈ range fun s => (K₀ 0 s, (0 : ℝ)) from ⟨s, Prod.ext hs hr0.symm⟩)
      rw [connectedComponentIn_eq hrC, ← connectedComponentIn_eq hr]
      exact mem_connectedComponentIn hq
    exact Surface.isOfType_cylinder.of_homeomorph
      (f.symm.trans (Homeomorph.setCongr hC))

/-- Example. The cylinder over a knot has genus `0`. -/
theorem hasGenus_cylinder
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    HasGenus (Knot.LinkCobordism.cylinder K) 0 :=
  (hasGenus_zero_iff_isConcordance _).2 (Knot.RibbonConcordanceTest.cylinder_isConcordance K)

/-- Non-example. The cylinder over a link with two components has no genus: it is not connected. -/
theorem not_hasGenus_cylinder
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2) (g : ℕ) :
    ¬ HasGenus (Knot.LinkCobordism.cylinder L) g := by
  intro h
  have hc : IsPreconnected (Knot.LinkCobordism.cylinder L).surface :=
    (isConnected_iff_connectedSpace.2 (connectedSpace_and_unique h).1).isPreconnected
  have hmem : ∀ i, (L i 0, (0 : ℝ)) ∈ (Knot.LinkCobordism.cylinder L).surface := fun i =>
    ⟨mem_iUnion.2 ⟨i, 0, rfl⟩, le_rfl, zero_le_one⟩
  have h0 := Knot.RibbonConcordanceTest.connectedComponentIn_cylinder L 0
    (p := (L 0 0, (0 : ℝ))) ⟨⟨0, rfl⟩, le_rfl, zero_le_one⟩
  rw [hc.connectedComponentIn (hmem 0)] at h0
  obtain ⟨⟨s, hs⟩, -⟩ := h0 ▸ hmem 1
  exact zero_ne_one (L.injective hs).1

end Published.LinkCobordism.HasGenusTest
