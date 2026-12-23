import Canon.Combinatorics.FiniteSimplicialComplex.Realization
import Canon.Lemmas.Analysis.Convex.PolytopeFace
import Canon.Lemmas.Combinatorics.SimplexHull
import Canon.Lemmas.NewtonPolygon.ExposedFace
import Canon.Published2.PolyhedralRealization
import Mathlib.Analysis.Convex.Radon
import Mathlib.Analysis.LocallyConvex.SeparatingDual

/-!
# Tests for polyhedral realisations

* Different cells are placed as different polytopes. The non-empty faces of the polytope of a cell
  are the polytopes of the cells on its boundary and the polytope itself, and two polytopes that
  meet do so in the polytope of a third cell.
* The minimal cells are points, and every polytope is the convex hull of the minimal cells below it.
  So a complex with two cells that have the same vertices has no realisation.
* For the complex of the simplices of a finite simplicial complex, placed as the convex hulls of
  their vertices, the definition gives back the geometric realisations of the library.
* The product of two realisations realises the product of the complexes. The product of three
  intervals is a cube, with 27 cells.
-/

namespace Published2.IsPolyhedralRealization

open Set Topology

section general

variable {P : Type*} [PartialOrder P] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {c : P → Set E}

/-- Different cells are placed as different polytopes. -/
theorem injective (h : IsPolyhedralRealization c) : Function.Injective c := fun x y hxy =>
  le_antisymm ((h.2 x y).1 hxy.subset) ((h.2 y x).1 hxy.superset)

/-- Every cell is placed as a convex polytope, the convex hull of finitely many points. -/
theorem exists_finset (h : IsPolyhedralRealization c) (x : P) :
    ∃ s : Finset E, s.Nonempty ∧ c x = convexHull ℝ (s : Set E) :=
  h.1.1 _ (mem_range_self x)

/-- The non-empty faces of the polytope of a cell `y` are the polytopes of the cells `x ≤ y`. -/
theorem isExposed_iff (h : IsPolyhedralRealization c) (y : P) (F : Set E) :
    F.Nonempty ∧ IsExposed ℝ (c y) F ↔ ∃ x ≤ y, c x = F := by
  constructor
  · rintro ⟨hF, hFy⟩
    obtain ⟨x, rfl⟩ := h.1.2.1 _ (mem_range_self y) F hF hFy
    exact ⟨x, (h.2 x y).1 hFy.subset, rfl⟩
  · rintro ⟨x, hxy, rfl⟩
    obtain ⟨s, hs, hx⟩ := h.exists_finset x
    refine ⟨hx ▸ convexHull_nonempty_iff.2 hs, ?_⟩
    have h' := (h.1.2.2.1 _ (mem_range_self y) _ (mem_range_self x)).1
    rwa [inter_eq_right.2 ((h.2 x y).2 hxy)] at h'

/-- Two polytopes that meet do so in the polytope of a cell on the boundary of both, or equal to one
of them. -/
theorem exists_inter (h : IsPolyhedralRealization c) {x y : P} (hxy : (c x ∩ c y).Nonempty) :
    ∃ z, z ≤ x ∧ z ≤ y ∧ c z = c x ∩ c y := by
  obtain ⟨z, hz⟩ := h.1.2.1 _ (mem_range_self x) _ hxy
    (h.1.2.2.1 _ (mem_range_self x) _ (mem_range_self y)).1
  exact ⟨z, (h.2 z x).1 (hz ▸ inter_subset_left), (h.2 z y).1 (hz ▸ inter_subset_right), hz⟩

/-- Every point of the space has a neighbourhood that meets only finitely many cells. -/
theorem exists_nhds (h : IsPolyhedralRealization c) (p : E) :
    ∃ U ∈ nhds p, {x | (c x ∩ U).Nonempty}.Finite := by
  obtain ⟨U, hU, hfin⟩ := h.1.2.2.2 p
  refine ⟨U, hU, .of_finite_image (f := rangeFactorization c) (hfin.subset ?_) ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hx
  · exact fun x _ y _ hxy => h.injective (congrArg Subtype.val hxy)

/-- A minimal cell is placed as a point. -/
theorem exists_eq_singleton (h : IsPolyhedralRealization c) {x : P} (hx : IsMin x) :
    ∃ p, c x = {p} := by
  obtain ⟨s, hs, hxs⟩ := h.exists_finset x
  obtain ⟨p, hp⟩ : ((convexHull ℝ (s : Set E)).extremePoints ℝ).Nonempty := by
    rw [← convexHull_nonempty_iff (𝕜 := ℝ), convexHull_extremePoints_convexHull s.finite_toSet]
    exact convexHull_nonempty_iff.2 hs
  obtain ⟨z, hz, hzp⟩ := (h.isExposed_iff x {p}).1 ⟨singleton_nonempty p,
    hxs ▸ isExposed_singleton_of_mem_extremePoints_convexHull s.finite_toSet hp⟩
  exact ⟨p, (congrArg c (hx.eq_of_le hz)).symm.trans hzp⟩

/-- The polytope of a cell is the convex hull of the minimal cells below it, its vertices. -/
theorem convexHull_iUnion (h : IsPolyhedralRealization c) (y : P) :
    convexHull ℝ (⋃ (x) (_ : IsMin x ∧ x ≤ y), c x) = c y := by
  obtain ⟨s, hs, hys⟩ := h.exists_finset y
  refine Subset.antisymm (convexHull_min (iUnion₂_subset fun x hx => (h.2 x y).2 hx.2)
    (hys ▸ convex_convexHull ℝ _)) ?_
  have h1 : c y = convexHull ℝ ((c y).extremePoints ℝ) := by
    rw [hys, convexHull_extremePoints_convexHull s.finite_toSet]
  rw [h1]
  refine convexHull_mono fun p hp => ?_
  obtain ⟨x, hxy, hxp⟩ := (h.isExposed_iff y {p}).1 ⟨singleton_nonempty p, by
    rw [hys] at hp ⊢
    exact isExposed_singleton_of_mem_extremePoints_convexHull s.finite_toSet hp⟩
  refine mem_iUnion₂.2 ⟨x, ⟨fun z hz => ?_, hxy⟩, hxp ▸ mem_singleton p⟩
  obtain ⟨t, ht, hzt⟩ := h.exists_finset z
  have hzx := (h.2 z x).2 hz
  rw [hxp] at hzx
  refine (h.2 x z).1 ?_
  rw [hxp, (subset_singleton_iff_eq.1 hzx).resolve_left
    (hzt ▸ (convexHull_nonempty_iff.2 ht).ne_empty)]

/-- Two cells of a realised complex that have the same vertices are equal. -/
theorem eq_of_forall_isMin (h : IsPolyhedralRealization c) {x y : P}
    (hxy : ∀ v, IsMin v → (v ≤ x ↔ v ≤ y)) : x = y := by
  refine h.injective ?_
  rw [← h.convexHull_iUnion x, ← h.convexHull_iUnion y]
  congr 1
  exact iUnion_congr fun v => iUnion_congr_Prop
    (and_congr_right fun hv => hxy v hv) fun _ => rfl

end general

section simplicial

variable {V : Type*} [Finite V] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [Finite V] in
/-- The non-empty faces of the convex hull of finitely many points are the convex hulls of some of
these points. -/
private theorem exists_eq_convexHull {f : V → E} {σ : Set V} {F : Set E} (hF : F.Nonempty)
    (h : IsExposed ℝ (convexHull ℝ (f '' σ)) F) :
    ∃ ρ ⊆ σ, ρ.Nonempty ∧ F = convexHull ℝ (f '' ρ) := by
  obtain ⟨l, rfl⟩ := h hF
  obtain ⟨p, hp, hmax⟩ := hF
  have hle : ∀ s ∈ f '' σ, (l : E →ₗ[ℝ] ℝ) s ≤ l p := fun s hs => hmax s (subset_convexHull ℝ _ hs)
  have hset : {s ∈ f '' σ | (l : E →ₗ[ℝ] ℝ) s = l p} = f '' {v ∈ σ | l (f v) = l p} := by
    ext s
    constructor
    · rintro ⟨⟨v, hv, rfl⟩, hs⟩
      exact ⟨v, ⟨hv, hs⟩, rfl⟩
    · rintro ⟨v, ⟨hv, hs⟩, rfl⟩
      exact ⟨⟨v, hv, rfl⟩, hs⟩
  have heq : {x ∈ convexHull ℝ (f '' σ) | ∀ y ∈ convexHull ℝ (f '' σ), l y ≤ l x} =
      convexHull ℝ (f '' {v ∈ σ | l (f v) = l p}) := by
    rw [← hset]
    refine Subset.antisymm (fun x hx => PlaneConvex.mem_convexHull_maximizers _ hle hx.1
      (le_antisymm (hmax x hx.1) (hx.2 p hp))) fun x hx => ?_
    have hx' : l x = l p := by
      refine le_antisymm (hmax x (convexHull_mono (fun s hs => hs.1) hx)) ?_
      exact convexHull_min (fun s hs => hs.2.ge)
        (convex_halfSpace_ge (l : E →ₗ[ℝ] ℝ).isLinear (l p)) hx
    exact ⟨convexHull_mono (fun s hs => hs.1) hx, fun y hy => (hmax y hy).trans_eq hx'.symm⟩
  refine ⟨_, fun v hv => hv.1, ?_, heq⟩
  rw [← image_nonempty (f := f), ← convexHull_nonempty_iff (𝕜 := ℝ), ← heq]
  exact ⟨p, hp, hmax⟩

/-- The convex hull of some vertices of a simplex is a face of the simplex. -/
private theorem isExposed_simplex {f : V → E} {σ ρ : Set V}
    (hσ : AffineIndependent ℝ fun v : σ => f v) (hρ : ρ ⊆ σ) :
    IsExposed ℝ (convexHull ℝ (f '' σ)) (convexHull ℝ (f '' ρ)) := by
  classical
  have := Fintype.ofFinite V
  rcases ρ.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
  · simpa using isExposed_empty
  -- the points `(f v, 1)` are linearly independent
  have hli : LinearIndependent ℝ fun v : σ => ((f v, 1) : E × ℝ) := by
    rw [linearIndependent_iff']
    intro s w hw
    refine affineIndependent_iff.1 hσ s w ?_ ?_
    · simpa [Prod.snd_sum] using congrArg Prod.snd hw
    · simpa [Prod.fst_sum] using congrArg Prod.fst hw
  obtain ⟨l, hl⟩ := SeparatingDual.dualMap_surjective_iff.2
    (show Function.Injective (Fintype.linearCombination ℝ fun v : σ => ((f v, 1) : E × ℝ)) from
      linearIndependent_iff_injective_fintypeLinearCombination.1 hli)
    (Fintype.linearCombination ℝ fun v : σ => if (v : V) ∈ ρ then (0 : ℝ) else -1)
  have hl' : ∀ v : σ, l (f v, 1) = if (v : V) ∈ ρ then 0 else -1 := fun v => by
    have h := LinearMap.congr_fun hl (Pi.single v 1)
    simpa [Fintype.linearCombination_apply_single] using h
  have hsplit : ∀ x : E, l (x, 1) = l.comp (.inl ℝ E ℝ) x + l (0, 1) := fun x => by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, ← map_add]
    simp
  have hset : f '' ρ = {s ∈ f '' σ | l.comp (.inl ℝ E ℝ) s = -l (0, 1)} := by
    ext s
    constructor
    · rintro ⟨v, hv, rfl⟩
      have h := hl' ⟨v, hρ hv⟩
      rw [hsplit, if_pos hv] at h
      exact ⟨⟨v, hρ hv, rfl⟩, by linarith⟩
    · rintro ⟨⟨v, hv, rfl⟩, hs⟩
      refine ⟨v, ?_, rfl⟩
      by_contra hvρ
      have h := hl' ⟨v, hv⟩
      rw [hsplit, if_neg hvρ, hs] at h
      norm_num at h
  rw [hset]
  refine PlaneConvex.isExposed_convexHull_maximizers _ ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    have h := hl' ⟨v, hv⟩
    rw [hsplit] at h
    split_ifs at h <;> linarith
  · have h : f v₀ ∈ f '' ρ := ⟨v₀, hv₀, rfl⟩
    rw [hset] at h
    exact ⟨f v₀, h⟩

/-- **Simplicial complexes.** The convex hulls of the images of the simplices under a map of the
vertices form a polyhedral realisation of the complex of non-empty simplices exactly when the map
determines a geometric realisation of the simplicial complex, and the underlying spaces agree. -/
theorem isGeometricRealization_iff (K : FiniteSimplicialComplex V) (f : V → E) (X : Set E) :
    K.IsGeometricRealization f X ↔
      IsPolyhedralRealization (fun σ : {σ // σ ∈ K.simplices ∧ σ.Nonempty} =>
        convexHull ℝ (f '' σ.1)) ∧
      X = ⋃ σ : {σ // σ ∈ K.simplices ∧ σ.Nonempty}, convexHull ℝ (f '' σ.1) := by
  have hX : ⋃ σ ∈ K.simplices, convexHull ℝ (f '' σ) =
      ⋃ σ : {σ // σ ∈ K.simplices ∧ σ.Nonempty}, convexHull ℝ (f '' σ.1) := by
    refine Subset.antisymm (iUnion₂_subset fun σ hσ x hx => ?_)
      (iUnion_subset fun σ => subset_biUnion_of_mem (u := fun σ => convexHull ℝ (f '' σ)) σ.2.1)
    exact mem_iUnion.2 ⟨⟨σ, hσ, (convexHull_nonempty_iff.1 ⟨x, hx⟩).of_image⟩, hx⟩
  constructor
  · rintro ⟨hinj, hind, hint, rfl⟩
    refine ⟨⟨⟨?_, ?_, ?_, locallyFinite_of_finite _⟩, ?_⟩, hX⟩
    · rintro _ ⟨σ, rfl⟩
      exact ⟨(f '' σ.1).toFinite.toFinset, by simpa using σ.2.2, by simp⟩
    · rintro _ ⟨σ, rfl⟩ F hF h
      obtain ⟨ρ, hρ, hne, rfl⟩ := exists_eq_convexHull hF h
      exact ⟨⟨ρ, K.subset_mem σ.2.1 hρ, hne⟩, rfl⟩
    · rintro _ ⟨σ, rfl⟩ _ ⟨τ, rfl⟩
      obtain ⟨⟨ρ, hρ, h⟩, ρ', hρ', h'⟩ := hint σ.1 σ.2.1 τ.1 τ.2.1
      exact ⟨h ▸ isExposed_simplex (hind σ.1 σ.2.1) hρ, h' ▸ isExposed_simplex (hind τ.1 τ.2.1) hρ'⟩
    · intro σ τ
      refine ⟨fun h v hv => ?_, fun h => convexHull_mono (image_mono h)⟩
      obtain ⟨-, ρ, hρ, hv'⟩ := hint {v} (K.singleton_mem v) τ.1 τ.2.1
      rw [image_singleton, convexHull_singleton, inter_eq_left.2 (singleton_subset_iff.2
        (h (subset_convexHull ℝ _ ⟨v, hv, rfl⟩)))] at hv'
      obtain ⟨w, hw⟩ : ρ.Nonempty := by
        rw [← image_nonempty (f := f), ← convexHull_nonempty_iff (𝕜 := ℝ), ← hv']
        exact singleton_nonempty _
      have h1 : f w ∈ ({f v} : Set E) := hv' ▸ subset_convexHull ℝ _ ⟨w, hw, rfl⟩
      exact hinj h1 ▸ hρ hw
  · rintro ⟨h, rfl⟩
    have hmeet : ∀ σ ∈ K.simplices, ∀ τ ∈ K.simplices,
        ∃ ρ, ρ ⊆ σ ∧ ρ ⊆ τ ∧ convexHull ℝ (f '' σ) ∩ convexHull ℝ (f '' τ) =
          convexHull ℝ (f '' ρ) := by
      intro σ hσ τ hτ
      rcases (convexHull ℝ (f '' σ) ∩ convexHull ℝ (f '' τ)).eq_empty_or_nonempty with he | hne
      · exact ⟨∅, empty_subset _, empty_subset _, by simpa using he⟩
      · obtain ⟨z, hz, hz', he⟩ := h.exists_inter
          (x := ⟨σ, hσ, (convexHull_nonempty_iff.1 (hne.mono inter_subset_left)).of_image⟩)
          (y := ⟨τ, hτ, (convexHull_nonempty_iff.1 (hne.mono inter_subset_right)).of_image⟩) hne
        exact ⟨z.1, hz, hz', he.symm⟩
    refine ⟨fun v w hvw => ?_, fun σ hσ => ?_, fun σ hσ τ hτ => ?_, hX.symm⟩
    · have := h.injective (a₁ := ⟨{v}, K.singleton_mem v, singleton_nonempty v⟩)
        (a₂ := ⟨{w}, K.singleton_mem w, singleton_nonempty w⟩) (by simp [hvw])
      exact singleton_eq_singleton_iff.1 (congrArg Subtype.val this)
    · by_contra hind
      obtain ⟨I, p, hp⟩ := Convex.radon_partition hind
      have himage : ∀ J : Set σ, (fun v : σ => f v) '' J = f '' (Subtype.val '' J) := fun J =>
        (image_image f Subtype.val J).symm
      rw [himage, himage] at hp
      obtain ⟨ρ, hI, hI', hρ⟩ := hmeet (Subtype.val '' I)
        (K.subset_mem hσ (Subtype.coe_image_subset σ I)) (Subtype.val '' Iᶜ)
        (K.subset_mem hσ (Subtype.coe_image_subset σ Iᶜ))
      rw [hρ] at hp
      obtain ⟨v, hv⟩ := (convexHull_nonempty_iff.1 ⟨p, hp⟩).of_image
      obtain ⟨a, ha, rfl⟩ := hI hv
      obtain ⟨b, hb, hab⟩ := hI' hv
      exact hb (Subtype.ext hab ▸ ha)
    · obtain ⟨ρ, h1, h2, he⟩ := hmeet σ hσ τ hτ
      exact ⟨⟨ρ, h1, he⟩, ρ, h2, he⟩

/-- The faces of a simplex, the convex hull of affinely independent points, realise the complex of
the non-empty sets of vertices. -/
theorem of_affineIndependent {p : V → E} (hp : AffineIndependent ℝ p) :
    IsPolyhedralRealization fun σ : {σ : Finset V // σ.Nonempty} => convexHull ℝ (p '' σ.1) := by
  classical
  have := Fintype.ofFinite V
  have hint := FiniteSimplicialComplex.convexHull_image_inter_of_affineIndependent p hp
  refine ⟨⟨?_, ?_, ?_, locallyFinite_of_finite _⟩, fun σ τ => ⟨fun h v hv => ?_, fun h =>
    convexHull_mono (image_mono (Finset.coe_subset.2 h))⟩⟩
  · rintro _ ⟨σ, rfl⟩
    exact ⟨σ.1.image p, σ.2.image p, by simp⟩
  · rintro _ ⟨σ, rfl⟩ F hF h
    obtain ⟨ρ, -, hne, rfl⟩ := exists_eq_convexHull hF h
    exact ⟨⟨ρ.toFinset, by simpa using hne⟩, by simp⟩
  · rintro _ ⟨σ, rfl⟩ _ ⟨τ, rfl⟩
    simp only [hint]
    exact ⟨isExposed_simplex (hp.comp_embedding (.subtype _)) inter_subset_left,
      isExposed_simplex (hp.comp_embedding (.subtype _)) inter_subset_right⟩
  · have h1 : p v ∈ convexHull ℝ (p '' {v}) ∩ convexHull ℝ (p '' τ.1) :=
      ⟨subset_convexHull ℝ _ ⟨v, rfl, rfl⟩, h (subset_convexHull ℝ _ ⟨v, hv, rfl⟩)⟩
    rw [hint] at h1
    obtain ⟨w, rfl, hw⟩ := (convexHull_nonempty_iff.1 ⟨_, h1⟩).of_image
    exact hw

end simplicial

section prod

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {c : P → Set E} {d : Q → Set F}

/-- The product of two faces is a face of the product. -/
private theorem isExposed_prod {A A' : Set E} {B B' : Set F} (hA : IsExposed ℝ A A')
    (hB : IsExposed ℝ B B') : IsExposed ℝ (A ×ˢ B) (A' ×ˢ B') := by
  intro hne
  obtain ⟨l, hl⟩ := hA hne.fst
  obtain ⟨m, hm⟩ := hB hne.snd
  obtain ⟨⟨a, b⟩, ha, hb⟩ := hne
  rw [hl] at ha
  rw [hm] at hb
  refine ⟨l.comp (.fst ℝ E F) + m.comp (.snd ℝ E F), Set.ext fun x => ?_⟩
  rw [hl, hm]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1.1, h2.1⟩, fun y hy => add_le_add (h1.2 y.1 hy.1) (h2.2 y.2 hy.2)⟩
  · rintro ⟨⟨h1, h2⟩, h⟩
    refine ⟨⟨h1, fun y hy => ?_⟩, h2, fun y hy => ?_⟩
    · have := h (y, x.2) ⟨hy, h2⟩
      simpa using this
    · have := h (x.1, y) ⟨h1, hy⟩
      simpa using this

/-- The non-empty faces of a product are the products of faces. -/
private theorem exists_prod {A : Set E} {B : Set F} {C : Set (E × F)} (hC : C.Nonempty)
    (h : IsExposed ℝ (A ×ˢ B) C) :
    ∃ A' B', A'.Nonempty ∧ B'.Nonempty ∧ IsExposed ℝ A A' ∧ IsExposed ℝ B B' ∧ C = A' ×ˢ B' := by
  obtain ⟨l, rfl⟩ := h hC
  obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, hmax⟩ := hC
  have hsplit : ∀ x : E × F, l x = l.comp (.inl ℝ E F) x.1 + l.comp (.inr ℝ E F) x.2 := fun x => by
    simp [← map_add]
  refine ⟨{x ∈ A | ∀ y ∈ A, l.comp (.inl ℝ E F) y ≤ l.comp (.inl ℝ E F) x},
    {x ∈ B | ∀ y ∈ B, l.comp (.inr ℝ E F) y ≤ l.comp (.inr ℝ E F) x},
    ⟨a, ha, fun y hy => ?_⟩, ⟨b, hb, fun y hy => ?_⟩, fun _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩,
    Set.ext fun x => ?_⟩
  · have := hmax (y, b) ⟨hy, hb⟩
    rw [hsplit, hsplit] at this
    linarith
  · have := hmax (a, y) ⟨ha, hy⟩
    rw [hsplit, hsplit] at this
    linarith
  · constructor
    · rintro ⟨⟨h1, h2⟩, h⟩
      refine ⟨⟨h1, fun y hy => ?_⟩, h2, fun y hy => ?_⟩
      · have := h (y, x.2) ⟨hy, h2⟩
        rw [hsplit, hsplit x] at this
        linarith
      · have := h (x.1, y) ⟨h1, hy⟩
        rw [hsplit, hsplit x] at this
        linarith
    · rintro ⟨h1, h2⟩
      refine ⟨⟨h1.1, h2.1⟩, fun y hy => ?_⟩
      rw [hsplit, hsplit x]
      exact add_le_add (h1.2 y.1 hy.1) (h2.2 y.2 hy.2)

/-- **Products.** The products of the polytopes of two realisations realise the product of the
complexes. -/
theorem prod (h : IsPolyhedralRealization c) (h' : IsPolyhedralRealization d) :
    IsPolyhedralRealization fun x : P × Q => c x.1 ×ˢ d x.2 := by
  have hc : ∀ x, (c x).Nonempty := fun x => ((h.isExposed_iff x _).2 ⟨x, le_rfl, rfl⟩).1
  have hd : ∀ x, (d x).Nonempty := fun x => ((h'.isExposed_iff x _).2 ⟨x, le_rfl, rfl⟩).1
  refine ⟨⟨?_, ?_, ?_, fun p => ?_⟩, fun x y => ?_⟩
  · rintro _ ⟨x, rfl⟩
    obtain ⟨s, hs, hs'⟩ := h.exists_finset x.1
    obtain ⟨t, ht, ht'⟩ := h'.exists_finset x.2
    exact ⟨s ×ˢ t, hs.product ht, by rw [Finset.coe_product, convexHull_prod, ← hs', ← ht']⟩
  · rintro _ ⟨x, rfl⟩ C hC hx
    obtain ⟨A, B, hA, hB, hA', hB', rfl⟩ := exists_prod hC hx
    obtain ⟨y, -, rfl⟩ := (h.isExposed_iff x.1 A).1 ⟨hA, hA'⟩
    obtain ⟨z, -, rfl⟩ := (h'.isExposed_iff x.2 B).1 ⟨hB, hB'⟩
    exact ⟨(y, z), rfl⟩
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    obtain ⟨h1, h2⟩ := h.1.2.2.1 _ (mem_range_self x.1) _ (mem_range_self y.1)
    obtain ⟨h3, h4⟩ := h'.1.2.2.1 _ (mem_range_self x.2) _ (mem_range_self y.2)
    simp only [prod_inter_prod]
    exact ⟨isExposed_prod h1 h3, isExposed_prod h2 h4⟩
  · obtain ⟨U, hU, hU'⟩ := h.exists_nhds p.1
    obtain ⟨W, hW, hW'⟩ := h'.exists_nhds p.2
    refine ⟨U ×ˢ W, prod_mem_nhds hU hW, ((hU'.prod hW').image
      (rangeFactorization fun x : P × Q => c x.1 ×ˢ d x.2)).subset ?_⟩
    rintro ⟨_, x, rfl⟩ ⟨y, hy, hy'⟩
    exact ⟨x, ⟨⟨y.1, hy.1, hy'.1⟩, y.2, hy.2, hy'.2⟩, rfl⟩
  · rw [prod_subset_prod_iff' ((hc x.1).prod (hd x.2)), h.2, h'.2]
    rfl

end prod

section examples

/-- **The cube.** Its vertices, edges, squares and the cube itself realise a complex with 27 cells,
the product of three segments, each with two ends. -/
theorem exists_cube :
    ∃ c : {σ : Finset (Fin 2) // σ.Nonempty} × {σ : Finset (Fin 2) // σ.Nonempty} ×
        {σ : Finset (Fin 2) // σ.Nonempty} → Set (ℝ × ℝ × ℝ),
      IsPolyhedralRealization c ∧ (range c).ncard = 27 ∧ Icc 0 1 ∈ range c ∧
        ⋃ x, c x = Icc 0 1 := by
  have hp : AffineIndependent ℝ fun i : Fin 2 => (i : ℝ) :=
    FiniteSimplicialComplex.affineIndependent_of_injective_of_le_two _
      (fun i j h => Fin.ext (Nat.cast_injective h)) (by decide)
  have h := of_affineIndependent hp
  have hu : convexHull ℝ ((fun i : Fin 2 => (i : ℝ)) '' (Finset.univ : Finset (Fin 2))) =
      Icc 0 1 := by
    simp [Fin.univ_succ, image_pair, convexHull_pair, segment_eq_Icc]
  have hcube := h.prod (h.prod h)
  let u : {σ : Finset (Fin 2) // σ.Nonempty} := ⟨_, Finset.univ_nonempty⟩
  have htop : (convexHull ℝ ((fun i : Fin 2 => (i : ℝ)) '' u.1) ×ˢ
      convexHull ℝ ((fun i : Fin 2 => (i : ℝ)) '' u.1) ×ˢ
        convexHull ℝ ((fun i : Fin 2 => (i : ℝ)) '' u.1)) = Icc 0 1 := by
    simp only [u, hu, Icc_prod_Icc]
    rfl
  refine ⟨_, hcube, ?_, ⟨(u, u, u), htop⟩, Subset.antisymm (iUnion_subset fun x => ?_) ?_⟩
  · rw [← Nat.card_coe_set_eq, Nat.card_range_of_injective hcube.injective,
      Nat.card_eq_fintype_card]
    decide
  · rw [← htop]
    exact (hcube.2 x (u, u, u)).2
      ⟨Finset.subset_univ _, Finset.subset_univ _, Finset.subset_univ _⟩
  · rw [← htop]
    exact subset_iUnion_of_subset (u, u, u) subset_rfl

/-- A digon, a complex of two edges with the same two ends, has no realisation. -/
theorem not_exists_digon {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ¬ ∃ c : {σ // σ ∈ ({{0}, {1}, {0, 1, 2}, {0, 1, 3}} : Finset (Finset (Fin 4)))} → Set E,
      IsPolyhedralRealization c := by
  rintro ⟨c, h⟩
  have := h.eq_of_forall_isMin (x := ⟨{0, 1, 2}, by decide⟩) (y := ⟨{0, 1, 3}, by decide⟩)
    (by unfold IsMin; decide)
  exact absurd (congrArg Subtype.val this) (by decide)

end examples

end Published2.IsPolyhedralRealization
