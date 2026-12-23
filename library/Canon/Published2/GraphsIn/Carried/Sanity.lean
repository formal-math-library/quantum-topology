/-
Tests for maps that carry one framed graph onto another.
-/
import Canon.Lemmas.Links2.GraphsIn.AnnulusFraming
import Canon.Lemmas.Links2.GraphsIn.Framing
import Canon.Lemmas.Links2.GraphsIn.MapLaws
import Canon.Published2.GraphsIn.Carried

/-!
# Tests for `Published2.GraphsIn.IsFramingHomotopic` and `Published2.GraphsIn.IsCarriedBy`

The examples are the framings of a round annulus of space: two of them are homotopic exactly when
they make the same number of turns around the core.
-/

namespace Published2.GraphsIn.CarriedSanity

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff Manifold Topology

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M']
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'} {T T' : InManifold C o}

/-- Value. In a Hausdorff manifold every ribbon graph differs from itself by a homotopy of the
framing. -/
theorem isFramingHomotopic_refl [T2Space M] (T : InManifold C o) : IsFramingHomotopic T T := by
  obtain ⟨n, hn, hT⟩ := exists_framing T
  refine ⟨fun _ ↦ T, fun _ ↦ n, rfl, rfl, ?_, fun _ _ ↦ ⟨rfl, ?_⟩⟩
  · exact hn.comp continuous_snd.continuousOn fun p hp ↦ hp.2
  · exact strands_eq_of_framing T hT

/-- Value. The two ribbon graphs have the same coupons. -/
theorem coupons_eq (h : IsFramingHomotopic T T') : T'.coupons = T.coupons := by
  obtain ⟨G, n, rfl, rfl, -, h⟩ := h
  exact (h 1 (right_mem_Icc.2 zero_le_one)).1

/-- Value. The ribbons of the two graphs have the same points, directions and colours. -/
theorem exists_mem_strands_iff (h : IsFramingHomotopic T T') {x : M} {τ : TangentSpace I x}
    {X : C} :
    (∃ ν, (⟨x, τ, ν, X⟩ : Σ x : M, TangentSpace I x × TangentSpace I x × C) ∈ T'.strands) ↔
      ∃ ν, (⟨x, τ, ν, X⟩ : Σ x : M, TangentSpace I x × TangentSpace I x × C) ∈ T.strands := by
  obtain ⟨G, n, rfl, rfl, -, h⟩ := h
  rw [(h 1 (right_mem_Icc.2 zero_le_one)).2]
  exact ⟨fun ⟨ν, hν⟩ ↦ hν.1, fun hν ↦ ⟨n 1 x, hν, 1, one_pos, 0, by simp⟩⟩

/-- Value. The relation is symmetric. -/
theorem isFramingHomotopic_symm (h : IsFramingHomotopic T T') : IsFramingHomotopic T' T := by
  have hc := coupons_eq h
  have hs : ∀ z : Σ x : M, TangentSpace I x × TangentSpace I x × C,
      (∃ ν, (⟨z.1, z.2.1, ν, z.2.2.2⟩ : Σ x : M, TangentSpace I x × TangentSpace I x × C) ∈
        T'.strands) ↔ ∃ ν, (⟨z.1, z.2.1, ν, z.2.2.2⟩ :
          Σ x : M, TangentSpace I x × TangentSpace I x × C) ∈ T.strands :=
    fun z ↦ exists_mem_strands_iff h
  have hcore : Sigma.fst '' T'.strands = Sigma.fst '' T.strands := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨ν, hν⟩ := (hs z).1 ⟨_, hz⟩
      exact ⟨_, hν, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨ν, hν⟩ := (hs z).2 ⟨_, hz⟩
      exact ⟨_, hν, rfl⟩
  obtain ⟨G, n, h0, h1, hn, h⟩ := h
  have hI : ∀ t ∈ Icc (0 : ℝ) 1, 1 - t ∈ Icc (0 : ℝ) 1 := fun t ht ↦
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨fun t ↦ G (1 - t), fun t ↦ n (1 - t), by simpa using h1, by simpa using h0, ?_,
    fun t ht ↦ ⟨(h _ (hI t ht)).1.trans hc.symm, ?_⟩⟩
  · rw [hcore]
    exact hn.comp (f := fun p : ℝ × M ↦ (1 - p.1, p.2)) (by fun_prop) fun p hp ↦ ⟨hI _ hp.1, hp.2⟩
  · rw [(h _ (hI t ht)).2]
    ext z
    exact and_congr_left' (hs z).symm

/-- An example. Two framings of the round annulus of space, which begin at the angles `a` and `a'`
from the vertical and make `k` and `k'` turns around the core, are homotopic if and only if
`k = k'`. -/
theorem isFramingHomotopic_turnedAnnulus_iff (X : C) (a a' : ℝ) (k k' : ℤ) :
    IsFramingHomotopic (spaceGraph (turnedAnnulus X a k)) (spaceGraph (turnedAnnulus X a' k')) ↔
      k = k' := by
  have hcore : ∀ a k,
      Sigma.fst '' (spaceGraph (turnedAnnulus X a k)).strands = range roundStrand := by
    intro a k
    ext p
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨s, -, -, -, -, -, rfl⟩ := mem_strands_turnedAnnulus_iff.1 hz
      exact ⟨s, rfl⟩
    · rintro ⟨s, rfl⟩
      exact ⟨_, mem_strands_turnedAnnulus_iff.2 ⟨s, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩
  constructor
  · rintro ⟨G, n, h0, h1, hn, h⟩
    rw [hcore] at hn
    have hmem : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s, (⟨roundStrand s, deriv roundStrand s,
        n t (roundStrand s), X⟩ : Σ x : ℝ × ℝ × ℝ,
          TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x × TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x × C) ∈ (G t).strands := by
      intro t ht s
      rw [(h t ht).2]
      refine ⟨⟨turnedFrame a k s, mem_strands_turnedAnnulus_iff.2
        ⟨s, 1, one_pos, 1, one_pos, 0, ?_⟩⟩, 1, one_pos, 0, ?_⟩
      · simp only [one_smul, zero_smul, add_zero]
        rfl
      · simp only [one_smul, zero_smul, add_zero]
    have hfield : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a k, G t = spaceGraph (turnedAnnulus X a k) → ∀ s,
        ∃ b > (0 : ℝ), ∃ c : ℝ,
          n t (roundStrand s) = b • turnedFrame a k s + c • deriv roundStrand s := by
      intro t ht a k hG s
      have h2 : (⟨roundStrand s, deriv roundStrand s, turnedFrame a k s, X⟩ : Σ x : ℝ × ℝ × ℝ,
          TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x × TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x × C) ∈ (G t).strands := by
        rw [hG]
        refine mem_strands_turnedAnnulus_iff.2 ⟨s, 1, one_pos, 1, one_pos, 0, ?_⟩
        simp only [one_smul, zero_smul, add_zero]
        rfl
      exact framing_eq_of_mem_strands (G t) h2 (hmem t ht s)
    refine eq_of_homotopy_turnedFrame (n := n) ?_
      (fun t ht s ↦ (G t).linearIndependent_of_mem_strands (hmem t ht s))
      (hfield 0 (left_mem_Icc.2 zero_le_one) a k h0)
      (hfield 1 (right_mem_Icc.2 zero_le_one) a' k' h1)
    exact continuous_snd.comp_continuousOn
      ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℝ × ℝ)).continuous.comp_continuousOn hn)
  · rintro rfl
    obtain ⟨n, hn, hn'⟩ := exists_homotopy_turnedFrame a a' k
    refine ⟨fun t ↦ spaceGraph (turnedAnnulus X ((1 - t) * a + t * a') k), n, by simp, by simp, ?_,
      fun t _ ↦ ⟨by rw [coupons_turnedAnnulus, coupons_turnedAnnulus], ?_⟩⟩
    · rw [hcore]
      exact (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℝ × ℝ)).symm.continuous.comp_continuousOn
        (continuousOn_snd.prodMk hn)
    · exact strands_turnedAnnulus_eq X a _ k k (hn' t)

/-- Value. A map that embeds a neighbourhood of `T` carries `T` onto its image. -/
theorem isCarriedBy_map [T2Space M'] {f : M → M'} (h : EmbedsNear o o' f T.support) :
    IsCarriedBy f T (map T f h) :=
  ⟨h, isFramingHomotopic_refl _⟩

/-- Value. The identity carries `T` onto the graphs that differ from `T` by a homotopy of the
framing. -/
theorem isCarriedBy_id_iff : IsCarriedBy id T T' ↔ IsFramingHomotopic T T' := by
  have h : EmbedsNear o o id T.support := ⟨univ, isOpen_univ, subset_univ _,
    contMDiff_id.contMDiffOn, injOn_id _, fun p _ ↦ Manifold.Orientation.preservesAt_id _ p⟩
  have he : map T id h = T := ((eq_map_iff_carries T h T).2 (InManifold.carries_id T)).symm
  exact ⟨fun ⟨_, h'⟩ ↦ he ▸ h', fun h' ↦ ⟨h, he.symm ▸ h'⟩⟩

/-- Value. The points of `T'` are the images of the points of `T`. -/
theorem support_eq_image {T : InManifold C o} {T' : InManifold C o'} {f : M → M'}
    (h : IsCarriedBy f T T') : T'.support = f '' T.support := by
  obtain ⟨h, h'⟩ := h
  rw [← support_map T h, InManifold.support_eq_figure, InManifold.support_eq_figure, coupons_eq h']
  congr 1
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨ν, hν⟩ := (exists_mem_strands_iff h').1 ⟨_, hz⟩
    exact ⟨_, hν, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨ν, hν⟩ := (exists_mem_strands_iff h').2 ⟨_, hz⟩
    exact ⟨_, hν, rfl⟩

/-- A failure. A reflection of space carries no graph with a point onto another graph. -/
theorem not_isCarriedBy_spaceReflection {T T' : InManifold C spaceManifoldOrientation}
    (hT : T.support.Nonempty) : ¬ IsCarriedBy spaceReflection T T' := by
  rintro ⟨⟨U, -, hU, -, -, h⟩, -⟩
  obtain ⟨p, hp⟩ := hT
  exact not_preservesAt_spaceReflection p (h p (hU hp))

end Published2.GraphsIn.CarriedSanity
