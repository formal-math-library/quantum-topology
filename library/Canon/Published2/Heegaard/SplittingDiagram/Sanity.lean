import Canon.Lemmas.Links2.ThreeManifold.CliffordDiscs
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold3.SmoothHeegaard
import Canon.Lemmas.WRT.SphereSplitting
import Canon.Manifold3.HeegaardDiagram
import Canon.Published2.Heegaard.SplittingDiagram

/-!
# Tests for Heegaard diagrams of splittings

The two factor circles of the Clifford torus form a Heegaard diagram of the 3-sphere, in this order
only. A diagram of a splitting gives a Heegaard diagram of its two pieces in the topological sense,
of the oppositely oriented manifold when the two systems are exchanged, and of no other orientation.
-/

namespace Published2.HeegaardSplittingDiagramTests

open BoundingDiscs CliffordDiscs Heegaard
open Set Metric Function Topology
open scoped Manifold ContDiff

section General

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold J ∞ F]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {g : ℕ} {oF : Manifold.Orientation J F}
  {o : Manifold.Orientation (𝓡 3) M} {C : F × ℝ → M} {U : Set M} {α β : Fin g → Set F}

/-- The surface of a diagram has one orientation only: a diagram of a splitting is no diagram of it
for the opposite orientation of the three-manifold. -/
theorem not_neg (h : IsSplittingDiagram oF o C U α β) : ¬ IsSplittingDiagram oF (-o) C U α β :=
  fun h' => by
    obtain ⟨p, -⟩ := h.lower_connected.1
    exact (h.preserves (p, 0)).not_neg (h'.preserves (p, 0))

/-- A system which is the boundary of a proper part of the surface is not one of a diagram. -/
theorem ne_frontier (h : IsSplittingDiagram oF o C U α β) {W : Set F} (hW : IsOpen W)
    (h₁ : W.Nonempty) (h₂ : (closure W)ᶜ.Nonempty) : ⋃ i, α i ≠ frontier W := fun hα => by
  have hc := h.lower_connected.isPreconnected
  rw [hα, hW.frontier_eq] at hc
  obtain ⟨x, -, hx, hx'⟩ := hc W (closure W)ᶜ hW isClosed_closure.isOpen_compl
    (fun x hx => (em (x ∈ closure W)).imp (fun h => by_contra fun h' => hx ⟨h, h'⟩) id)
    (h₁.imp fun x hx => ⟨fun h => h.2 hx, hx⟩) (h₂.imp fun x hx => ⟨fun h => hx h.1, hx⟩)
  exact hx' (subset_closure hx)

/-- The Heegaard surface is the image of the surface of the diagram. -/
theorem closure_inter_compl (h : IsSplittingDiagram oF o C U α β) :
    closure U ∩ Uᶜ = (fun p => C (p, 0)) '' univ := by
  rw [← sdiff_eq, ← h.isBicollarBounding.2.2.1.frontier_eq, h.isBicollarBounding.2.2.2.1]
  ext x
  constructor
  · rintro ⟨⟨p, t⟩, ⟨-, rfl : t = 0⟩, rfl⟩
    exact ⟨p, trivial, rfl⟩
  · rintro ⟨p, -, rfl⟩
    exact ⟨(p, 0), ⟨trivial, rfl⟩, rfl⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- Curves that bound disjoint discs are disjoint circles, bounding discs in the topological
sense. -/
theorem exists_circles {V : Set M} {γ : Fin g → Set M} (h : BoundDisjointDiscsIn V γ) :
    ∃ a : Fin g → Circle → M, (∀ i, IsEmbedding (a i) ∧ range (a i) = γ i) ∧
      (Pairwise fun i j => Disjoint (γ i) (γ j)) ∧
      ∀ i, ∃ f : closedBall (0 : ℂ) 1 → M, IsEmbedding f ∧
        (∀ z : closedBall (0 : ℂ) 1, if ‖(z : ℂ)‖ = 1 then f z ∈ γ i else f z ∈ V) ∧
        ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → f z = a i u := by
  obtain ⟨D, hD, hdisj⟩ := h
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  choose f hs hinj hd hfD hfC using fun i => (hD i).1
  have hc : ∀ i, ContinuousOn (f i) (closedBall 0 1) := fun i => by
    obtain ⟨W, -, hW, h⟩ := hs i
    exact h.continuousOn.mono hW
  have hu : ∀ u : Circle, (u : ℂ) ∈ closedBall (0 : ℂ) 1 := fun u =>
    mem_closedBall_zero_iff.2 u.norm_coe.le
  have hγ : ∀ i, γ i ⊆ D i := fun i => by
    rw [← hfD, ← hfC]
    exact image_mono sphere_subset_closedBall
  refine ⟨fun i u => f i u, fun i => ⟨(((hc i).comp_continuous (by fun_prop)
    hu).isClosedEmbedding fun u w h => Circle.ext (hinj i (hu u) (hu w) h)).isEmbedding, ?_⟩,
    fun i j hij => (hdisj hij).mono (hγ i) (hγ j), fun i => ⟨fun z => f i z,
      ((hc i).domRestrict.isClosedEmbedding fun z w h =>
        Subtype.ext (hinj i z.2 w.2 h)).isEmbedding, fun z => ?_, fun z u h => congrArg (f i) h⟩⟩
  · rw [← hfC]
    ext x
    exact ⟨fun ⟨u, hu⟩ => ⟨u, mem_sphere_zero_iff_norm.2 u.norm_coe, hu⟩,
      fun ⟨z, hz, hx⟩ => ⟨⟨z, hz⟩, hx⟩⟩
  · split_ifs with hz
    · exact hfC i ▸ mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 hz)
    · refine (hD i).2 ⟨hfD i ▸ mem_image_of_mem _ z.2, fun h => hz ?_⟩
      obtain ⟨w, hw, hwz⟩ := (hfC i).superset h
      exact hinj i (sphere_subset_closedBall hw) z.2 hwz ▸ mem_sphere_zero_iff_norm.1 hw

/-- A diagram of a splitting is a Heegaard diagram of the two pieces in the topological sense, for
suitable parametrisations of the circles. -/
theorem exists_isHeegaardDiagram (h : IsSplittingDiagram oF o C U α β) :
    ∃ a b : Fin g → Circle → M, (∀ i, range (a i) = (fun p => C (p, 0)) '' α i) ∧
      (∀ i, range (b i) = (fun p => C (p, 0)) '' β i) ∧
      Manifold3.IsHeegaardDiagram g (closure U) Uᶜ a b := by
  obtain ⟨a, ha, had, hfa⟩ := exists_circles h.lower_bounds
  obtain ⟨b, hb, hbd, hfb⟩ := exists_circles h.upper_bounds
  have hS := closure_inter_compl h
  have hsub : ∀ s : Set F, (fun p => C (p, 0)) '' s ⊆ closure U ∩ Uᶜ := fun s =>
    hS ▸ image_mono (subset_univ s)
  have hcon : ∀ s : Fin g → Set F, IsConnected (⋃ i, s i)ᶜ →
      IsConnected ((closure U ∩ Uᶜ) \ ⋃ i, (fun p => C (p, 0)) '' s i) := fun s hs => by
    have hi : Injective fun p => C (p, 0) := fun p q hpq =>
      congrArg Prod.fst (h.isBicollarBounding.2.1 hpq)
    rw [hS, ← image_iUnion, ← image_sdiff hi, ← compl_eq_univ_sdiff]
    exact hs.image _ (h.isBicollarBounding.1.contMDiff.continuous.comp (by fun_prop)).continuousOn
  refine ⟨a, b, fun i => (ha i).2, fun i => (hb i).2, h.isHeegaardSplitting.isHeegaardSplitting,
    fun i => (ha i).1, fun i => (hb i).1, fun i => (ha i).2 ▸ hsub _, fun i => (hb i).2 ▸ hsub _,
    ?_, ?_, fun i => ?_, fun i => ?_, ?_, ?_⟩
  · simpa only [(ha _).2] using had
  · simpa only [(hb _).2] using hbd
  · obtain ⟨f, hf, hfU, hfa⟩ := hfa i
    have hz : ∀ z, f z ∈ closure U ∧ (f z ∈ Uᶜ ↔ ‖(z : ℂ)‖ = 1) := fun z => by
      have := hfU z
      split_ifs at this with hz
      · exact ⟨(hsub _ this).1, iff_of_true (hsub _ this).2 hz⟩
      · exact ⟨subset_closure this, iff_of_false (fun h => h this) hz⟩
    exact ⟨f, hf, range_subset_iff.2 fun z => (hz z).1, fun z => (hz z).2, hfa⟩
  · obtain ⟨f, hf, hfU, hfb⟩ := hfb i
    have hz : ∀ z, f z ∈ Uᶜ ∧ (f z ∈ closure U ↔ ‖(z : ℂ)‖ = 1) := fun z => by
      have := hfU z
      split_ifs at this with hz
      · exact ⟨(hsub _ this).2, iff_of_true (hsub _ this).1 hz⟩
      · exact ⟨fun h => this (subset_closure h), iff_of_false this hz⟩
    exact ⟨f, hf, range_subset_iff.2 fun z => (hz z).1, fun z => (hz z).2, hfb⟩
  · simpa only [(ha _).2] using hcon α h.lower_connected
  · simpa only [(hb _).2] using hcon β h.upper_connected

end General

open WRT.Clifford

/-- The two factor circles of the Clifford torus form a Heegaard diagram of the 3-sphere, with the
orientation that the collar of the torus gives it. -/
theorem exists_isSplittingDiagram_clifford
    (oT : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle)) :
    ∃ o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (Skein.thickenedOrientation oT).Preserves o bicollar ∧
        IsSplittingDiagram oT o bicollar lower (fun _ : Fin 1 => {1} ×ˢ univ)
          fun _ => univ ×ˢ {1} := by
  obtain ⟨o, ho⟩ := exists_preserves_bicollar oT
  have hs : ∀ (V C : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)), BoundsDiscIn V C →
      BoundDisjointDiscsIn V fun _ : Fin 1 => C := fun V C ⟨D, hD⟩ =>
    ⟨fun _ => D, fun _ => hD, fun i j hij => (hij (Subsingleton.elim i j)).elim⟩
  refine ⟨o, ho, isSmoothHeegaardSplitting_lower, isBicollarBounding_lower, ho,
    hs _ _ boundsDiscIn_lower, hs _ _ ?_, ?_, ?_⟩
  · rw [closure_lower, compl_compl]
    exact boundsDiscIn_upper
  · rw [iUnion_const]
    exact isConnected_compl_factor.1
  · rw [iUnion_const]
    exact isConnected_compl_factor.2

/-- With the two circles exchanged they form no diagram of this splitting. -/
theorem not_isSplittingDiagram_clifford
    (oT : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle))
    (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ¬ IsSplittingDiagram oT o bicollar lower (fun _ : Fin 1 => univ ×ˢ {1})
      fun _ => {1} ×ˢ univ := fun h => by
  obtain ⟨D, hD, -⟩ := h.lower_bounds
  exact not_boundsDiscIn_lower ⟨D 0, hD 0⟩

/-- Without curves the Clifford torus is no diagram of the splitting into solid tori. -/
theorem not_isSplittingDiagram_empty
    (oT : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle))
    (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ¬ IsSplittingDiagram oT o bicollar lower (Fin.elim0 : Fin 0 → Set (Circle × Circle))
      Fin.elim0 := fun h =>
  one_ne_zero (isSmoothHeegaardSplitting_lower.isHeegaardSplitting.genus_eq_zero
    h.isHeegaardSplitting.isHeegaardSplitting)

/-- The Clifford torus is no diagram of the splitting into hemispheres, which it does not bound. -/
theorem not_isSplittingDiagram_hemisphere
    (oT : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle))
    (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ¬ IsSplittingDiagram oT o bicollar (WRT.Hemisphere.lower v)
      (Fin.elim0 : Fin 0 → Set (Circle × Circle)) Fin.elim0 := fun h => by
  have h1 : ∀ p, inner ℝ (bicollar (p, -1) : EuclideanSpace ℝ (Fin 4)) (v : _) < 0 := fun p =>
    (h.isBicollarBounding.2.2.2.2 p (-1)).2 (by norm_num)
  have h2 : (bicollar ((-1, -1), -1) : EuclideanSpace ℝ (Fin 4)) =
      (-1 : ℝ) • (bicollar ((1, 1), -1) : EuclideanSpace ℝ (Fin 4)) := by
    refine ext_coord ?_ ?_
    · rw [(coord_smul _ _).1, coord₁_bicollar, coord₁_bicollar]
      simp
    · rw [(coord_smul _ _).2, coord₂_bicollar, coord₂_bicollar]
      simp
  have h3 := h1 (-1, -1)
  rw [h2, inner_smul_left] at h3
  have h4 := h1 (1, 1)
  simp at h3
  linarith

end Published2.HeegaardSplittingDiagramTests
