/-
Tests for the bijection between links of a surface without marked points and framed links.
-/
import Canon.Published2.MarkedSkein.Unmarked
import Canon.Skein.MarkedSkeinModule.Sanity
import Canon.Lemmas.Skein.ModuleLift

/-!
# Tests for `Published2.MarkedSkein.unmarkedLinkEquiv`

* The class of a link goes to the class of the framed link with the same points, and back; in
  particular the empty link corresponds to the empty link.  So two links of the surface without
  marked points are isotopic exactly when the framed links with their points are.
* Stacking corresponds to stacking.  A product of links of a marked surface has its second factor
  on top, a product of framed links its first, so the factors are exchanged.
* The reduction of the marked setting to the usual one: there is an isomorphism of the skein
  algebra of the surface without marked points onto the opposite of the usual skein algebra which
  carries the class of a link to the class of the corresponding framed link.
* In the annulus, the framed links corresponding to different numbers of parallel copies of the
  core have different classes.
* With marked points the links are no longer framed links of the thickened surface: a band between
  two marked points of the half-plane is not the set of points of any framed link.
-/

namespace Published2.MarkedSkein.UnmarkedSanity

open scoped Manifold ContDiff
open Set Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  [IsManifold I ∞ F] [T2Space F]

/-- The class of a link goes to the class of the framed link with the same points, and back. -/
theorem unmarkedLinkEquiv_mk (L : MarkedLink I (∅ : Set F))
    (K : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (h : (K : Set (F × ℝ)) = L.1) :
    unmarkedLinkEquiv (MarkedLinkClass.mk L) =
        Quotient.mk (FramedLink.isotopySetoid (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) K ∧
      unmarkedLinkEquiv.symm (Quotient.mk (FramedLink.isotopySetoid (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) K) =
        MarkedLinkClass.mk L := by
  obtain rfl : L.toFramedLink = K := FramedLink.ext h.symm
  exact ⟨rfl, (Equiv.symm_apply_eq _).2 rfl⟩

/-- The empty link corresponds to the empty link. -/
theorem unmarkedLinkEquiv_empty :
    unmarkedLinkEquiv (MarkedLinkClass.mk (MarkedLink.empty I (∅ : Set F))) =
      Quotient.mk (FramedLink.isotopySetoid (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) ∅ :=
  (unmarkedLinkEquiv_mk _ ∅ rfl).1

/-- Stacking corresponds to stacking, with the factors exchanged. -/
theorem unmarkedLinkEquiv_mul (x y : MarkedLinkClass I (∅ : Set F)) :
    unmarkedLinkEquiv (x * y) = unmarkedLinkEquiv y * unmarkedLinkEquiv x := by
  induction x using Quot.ind with | _ L₁ =>
  induction y using Quot.ind with | _ L₂ => rfl

/-- **The reduction to the usual skein algebra.** -/
theorem exists_algEquiv_skeinAlgebra [FiniteDimensional ℝ E] (o : Manifold.Orientation I F)
    (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ e : MarkedSkeinModule o (∅ : Set F) R A ≃ₐ[R] (SkeinAlgebra o R A)ᵐᵒᵖ,
      ∀ (L : MarkedLink I (∅ : Set F)) (K : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)),
        unmarkedLinkEquiv (MarkedLinkClass.mk L) =
            Quotient.mk (FramedLink.isotopySetoid (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) K →
          e (MarkedSkeinModule.mk o R A L) =
            MulOpposite.op (SkeinModule.mk (thickenedOrientation o) R A K) := by
  obtain ⟨e, he⟩ := MarkedSkeinSanity.exists_algEquiv_skeinAlgebra o R A
  refine ⟨e, fun L K h => ?_⟩
  rw [he L L.toFramedLink rfl]
  exact congrArg MulOpposite.op (SkeinModule.mk_eq_of_isotopic _ R A
    (Quotient.exact (s := FramedLink.isotopySetoid (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) h))

open Polynomial in
/-- In the annulus, `k` parallel copies of the core and `l` parallel copies of the core correspond
to different isotopy classes of framed links when `k ≠ l`. -/
theorem unmarkedLinkEquiv_annulus {k l : ℕ} (hkl : k ≠ l) :
    ∃ L L' : MarkedLink ((𝓡 1).prod 𝓘(ℝ, ℝ)) (∅ : Set (Circle × ℝ)),
      L.1 = (range fun a : Circle => (a, (0 : ℝ))) ×ˢ parallelStrip k ∧
      L'.1 = (range fun a : Circle => (a, (0 : ℝ))) ×ˢ parallelStrip l ∧
      unmarkedLinkEquiv (MarkedLinkClass.mk L) ≠ unmarkedLinkEquiv (MarkedLinkClass.mk L') := by
  obtain ⟨hL, e, he⟩ := MarkedSkeinSanity.exists_algEquiv_annulus ℤ 1
  obtain ⟨L, hL'⟩ := hL k
  obtain ⟨L', hL''⟩ := hL l
  refine ⟨L, L', hL', hL'', fun h => hkl ?_⟩
  have h1 : MarkedSkeinModule.mk annulusOrientation ℤ 1 L =
      MarkedSkeinModule.mk annulusOrientation ℤ 1 L' :=
    congrArg (fun c => (Submodule.Quotient.mk (Finsupp.single c (1 : ℤ)) :
      MarkedSkeinModule annulusOrientation ∅ ℤ 1)) (unmarkedLinkEquiv.injective h)
  have h2 := congrArg e h1
  rw [he k L hL', he l L' hL''] at h2
  simpa using congrArg natDegree h2

/-- With marked points the links are no longer framed links: the semicircular band from one marked
point of the half-plane to the other is not the set of points of a framed link. -/
theorem ne_coe_framedLink (K : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ)) :
    (MarkedSkeinSanity.arcLink 0).1 ≠ K := by
  obtain ⟨n, b, hb, hK⟩ := K.exists_bands
  intro h
  have hq : (HalfPlaneBand.pt 0 (-(7 / 8)), (0 : ℝ)) ∈ MarkedSkeinSanity.arc 0 :=
    ⟨rfl, 0, by simp, 0, by simp, by simp [HalfPlaneBand.pt_val_zero],
      by simp [HalfPlaneBand.pt_val_one]⟩
  rw [show MarkedSkeinSanity.arc 0 = bandSet b from h.trans hK] at hq
  obtain ⟨i, s, t, ht, hst⟩ := hq
  have h1 := hb.2.2.2.2 i s t ht
  rw [hst] at h1
  have h2 : (HalfPlaneBand.pt 0 (-(7 / 8)), (0 : ℝ)) ∈
      ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (EuclideanHalfSpace 2 × ℝ) := by
    rw [ModelWithCorners.boundary_of_boundaryless_right]
    exact ⟨HalfPlaneBand.pt_mem_boundary_iff.2 le_rfl, mem_univ _⟩
  exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 h1 h2

end Published2.MarkedSkein.UnmarkedSanity
