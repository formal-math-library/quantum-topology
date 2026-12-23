import Canon.Lemmas.Links2.CappedSurface
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.TypeBoundary
import Canon.Lemmas.Surface.TypeNormalForm
import Canon.Published2.CappedSurface
import Canon.Surface.Basic.Witnesses.TorusNotSphere

/-!
# Tests for capped surfaces

* The capped surface of a surface of genus `g` with `n` parametrised boundary circles is a closed
  surface of genus `g`, so the capped disc and the capped annulus are spheres. Capping all boundary
  circles closes every compact surface, orientable or not.
* The surface is a closed subspace, and the rest consists of one open disc for each circle, the
  closed disc being attached along this circle. Without circles nothing is added.
* A surface glued from a closed subspace and discs along their boundary circles is the capped
  surface of the subspace.
-/

namespace Published2.CappedSurfaceSanity

open Metric Set Function Topology

variable {A S : Type*} [TopologicalSpace S]

/-- The point of the Euclidean plane with the coordinates `Re z` and `± Im z`. -/
def plane (ε : ℤˣ) (z : ℂ) : EuclideanSpace ℝ (Fin 2) := !₂[z.re, ((ε : ℤ) : ℝ) * z.im]

theorem continuous_plane (ε : ℤˣ) : Continuous (plane ε) := by
  unfold plane
  fun_prop

theorem norm_plane (ε : ℤˣ) (z : ℂ) : ‖plane ε z‖ = ‖z‖ := by
  rw [EuclideanSpace.norm_eq, Complex.norm_def, Complex.normSq_apply, Fin.sum_univ_two]
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [plane, sq]

theorem injective_plane (ε : ℤˣ) : Injective (plane ε) := by
  intro z w h
  have h0 := congrArg (· 0) h
  have h1 := congrArg (· 1) h
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact Complex.ext (by simpa [plane] using h0) (by simpa [plane] using h1)
  · exact Complex.ext (by simpa [plane] using h0) (by simpa [plane] using h1)

theorem surjective_plane (ε : ℤˣ) : Surjective (plane ε) := by
  intro v
  refine ⟨⟨v 0, ((ε : ℤ) : ℝ) * v 1⟩, ?_⟩
  ext i
  rcases Int.units_eq_one_or ε with rfl | rfl <;> fin_cases i <;> simp [plane]

theorem plane_circle (ε : ℤˣ) (z : Circle) : plane ε z = Surface.circlePlane (z ^ (ε : ℤ)) := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simp [plane, Surface.circlePlane]
  · have h : ((z⁻¹ : Circle) : ℂ) = starRingEnd ℂ z := Circle.coe_inv_eq_conj z
    simp [plane, Surface.circlePlane, h]

/-- **Capping keeps the genus.** The capped surface of a surface of genus `g` with `n` boundary
circles is a closed surface of genus `g`, for every parametrisation of the circles. -/
theorem isOfType {g n : ℕ} (hS : Surface.IsOfType S g n 0) (ψ : Fin n → C(Circle, S))
    (hψ : Injective fun p : (_ : Fin n) × Circle => ψ p.1 p.2)
    (hbd : ∀ a z, ψ a z ∈ TopManifold.boundary 2 S) :
    Surface.IsOfType (CappedSurface ψ) g 0 0 := by
  obtain ⟨D, -, hD, hdisj, -⟩ := id hS
  obtain ⟨H, ε, hH⟩ := Surface.IsOfType.exists_homeomorph_compl_discs_of_circles (k := n) (m := 0)
    hS (γ := fun a => ψ a) (fun a => map_continuous (ψ a)) (fun a z w h => by
      have h' := hψ (a₁ := ⟨a, z⟩) (a₂ := ⟨a, w⟩) h
      simpa using h')
    (fun a z => by
      have h := hbd a z
      rwa [hS.topManifold_boundary_eq_setOf_not_isPlanarAt] at h)
    (fun a b hab => disjoint_left.2 fun x => by
      rintro ⟨z, rfl⟩ ⟨w, hw⟩
      exact hab (congrArg Sigma.fst (hψ (a₁ := ⟨b, w⟩) (a₂ := ⟨a, z⟩) hw)).symm)
    ⟨Homeomorph.refl _⟩ hD hdisj
  have hK : IsClosed ((⋃ j, D j '' ball 0 1)ᶜ : Set (Surface.standard g)) :=
    (isOpen_iUnion fun j => (hD j).isOpenMap _ isOpen_ball).isClosed_compl
  obtain ⟨e, -, -⟩ := CappedSurface.exists_homeomorph (ψ := ψ) (j := fun x => (H x : Surface.standard g))
    (hK.isClosedEmbedding_subtypeVal.comp H.isClosedEmbedding)
    (fun a => ⟨fun z => D a (plane (ε a) z), (hD a).continuous.comp
      ((continuous_plane _).comp continuous_subtype_val)⟩)
    (fun a z => (congrArg (D a) (plane_circle (ε a) z)).trans (hH a z).symm)
    (fun a b z w _ h => by
      have hmem (c : Fin n) (u : closedBall (0 : ℂ) 1) : plane (ε c) u ∈ closedBall 0 1 := by
        rw [mem_closedBall_zero_iff, norm_plane]
        exact mem_closedBall_zero_iff.1 u.2
      by_cases hab : a = b
      · subst hab
        exact ⟨rfl, Subtype.ext (injective_plane _ ((hD a).injective h))⟩
      · exact (disjoint_left.1 (hdisj hab) ⟨_, hmem a z, rfl⟩ ⟨_, hmem b w, h.symm⟩).elim)
    (fun a z hz => by
      rintro ⟨x, hx⟩
      refine (H x).2 (mem_iUnion.2 ⟨a, plane (ε a) z, ?_, hx.symm⟩)
      rwa [mem_ball_zero_iff, norm_plane])
    (fun x => by
      by_cases hx : x ∈ ⋃ j, D j '' ball 0 1
      · obtain ⟨a, v, hv, rfl⟩ := mem_iUnion.1 hx
        obtain ⟨z, rfl⟩ := surjective_plane (ε a) v
        rw [mem_ball_zero_iff, norm_plane] at hv
        exact .inr ⟨a, ⟨z, mem_closedBall_zero_iff.2 hv.le⟩, rfl⟩
      · exact .inl ⟨H.symm ⟨x, hx⟩, congrArg Subtype.val (H.apply_symm_apply _)⟩)
  exact Surface.isOfType_of_homeomorph_standard e

/-- **The capped disc is a sphere.** -/
theorem nonempty_homeomorph_sphere :
    Nonempty (CappedSurface (fun _ : Fin 1 => (⟨fun z => ⟨z, mem_closedBall_zero_iff.2 z.norm_coe.le⟩,
      by fun_prop⟩ : C(Circle, closedBall (0 : ℂ) 1))) ≃ₜ
        sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  rw [← Surface.standard_zero_eq_sphere]
  refine Surface.IsOfType.nonempty_homeomorph_standard
    (isOfType Surface.isOfType_closedBall_complex _ ?_ fun _ z => ?_)
  · rintro ⟨a, z⟩ ⟨b, w⟩ h
    obtain rfl := Subsingleton.elim a b
    exact congrArg (Sigma.mk a) (Subtype.ext (Subtype.mk.inj h))
  · rw [TopManifold.boundary_complexClosedBall]
    exact z.norm_coe

/-- Capping all boundary circles of a compact surface gives a closed surface. -/
theorem isClosedManifold [CompactSpace S] [Finite A] (hS : TopManifold.IsTopologicalManifold 2 S)
    (ψ : A → C(Circle, S)) (hψ : Injective fun p : (_ : A) × Circle => ψ p.1 p.2)
    (hbd : range (fun p : (_ : A) × Circle => ψ p.1 p.2) = TopManifold.boundary 2 S) :
    TopManifold.IsClosedManifold 2 (CappedSurface ψ) :=
  CappedSurface.isClosedManifold hS hψ hbd

/-- The surface is a closed subspace of the capped surface. -/
theorem isClosedEmbedding_inclusion (ψ : A → C(Circle, S)) :
    IsClosedEmbedding (CappedSurface.inclusion ψ) :=
  CappedSurface.isClosedEmbedding_inclusion

/-- For each circle there is a closed disc attached along it, and the open discs are disjoint, open
and make up the complement of the surface. -/
theorem exists_discs (ψ : A → C(Circle, S)) :
    ∃ d : A → C(closedBall (0 : ℂ) 1, CappedSurface ψ),
      (∀ a (z : Circle), d a ⟨z, mem_closedBall_zero_iff.2 z.norm_coe.le⟩ =
        CappedSurface.inclusion ψ (ψ a z)) ∧
      IsOpenEmbedding (fun p : (_ : A) × ball (0 : ℂ) 1 =>
        d p.1 ⟨p.2, ball_subset_closedBall p.2.2⟩) ∧
      range (fun p : (_ : A) × ball (0 : ℂ) 1 => d p.1 ⟨p.2, ball_subset_closedBall p.2.2⟩) =
        (range (CappedSurface.inclusion ψ))ᶜ :=
  ⟨CappedSurface.disc ψ, fun a z => CappedSurface.disc_circle a z _,
    CappedSurface.isOpenEmbedding_openDiscs, CappedSurface.range_openDiscs⟩

/-- A surface without boundary circles is its own capped surface. -/
theorem isHomeomorph_inclusion [IsEmpty A] (ψ : A → C(Circle, S)) :
    IsHomeomorph (CappedSurface.inclusion ψ) := by
  refine (isHomeomorph_iff_isEmbedding_surjective).2
    ⟨CappedSurface.isClosedEmbedding_inclusion.isEmbedding, fun p => ?_⟩
  rcases CappedSurface.exists_eq p with ⟨x, rfl⟩ | ⟨a, -⟩
  exacts [⟨x, rfl⟩, isEmptyElim a]

/-- If open discs are removed from a space, capping gives the space back. -/
theorem exists_homeomorph_of_discs [Finite A] {X : Type*} [TopologicalSpace X] [T2Space X]
    (D : A → ℂ → X) (hD : ∀ a, IsOpenEmbedding (D a))
    (hdisj : Pairwise fun a b => Disjoint (D a '' closedBall 0 1) (D b '' closedBall 0 1))
    (ψ : A → C(Circle, ↥(⋃ a, D a '' ball 0 1)ᶜ)) (hψ : ∀ a z, (ψ a z : X) = D a z) :
    ∃ e : CappedSurface ψ ≃ₜ X, ∀ x, e (CappedSurface.inclusion ψ x) = x := by
  obtain ⟨e, he, -⟩ := CappedSurface.exists_homeomorph (ψ := ψ) (j := Subtype.val)
    (isOpen_iUnion fun a => (hD a).isOpenMap _ isOpen_ball).isClosed_compl.isClosedEmbedding_subtypeVal
    (fun a => ⟨fun z => D a z, (hD a).continuous.comp continuous_subtype_val⟩)
    (fun a z => (hψ a z).symm)
    (fun a b z w _ h => by
      by_cases hab : a = b
      · subst hab
        exact ⟨rfl, Subtype.ext ((hD a).injective h)⟩
      · exact (disjoint_left.1 (hdisj hab) ⟨_, z.2, rfl⟩ ⟨_, w.2, h.symm⟩).elim)
    (fun a z hz => by
      rintro ⟨x, hx⟩
      exact x.2 (mem_iUnion.2 ⟨a, z, mem_ball_zero_iff.2 hz, hx.symm⟩))
    (fun x => by
      by_cases hx : x ∈ ⋃ a, D a '' ball 0 1
      · obtain ⟨a, z, hz, rfl⟩ := mem_iUnion.1 hx
        exact .inr ⟨a, ⟨z, ball_subset_closedBall hz⟩, rfl⟩
      · exact .inl ⟨⟨x, hx⟩, rfl⟩)
  exact ⟨e, he⟩

end Published2.CappedSurfaceSanity
