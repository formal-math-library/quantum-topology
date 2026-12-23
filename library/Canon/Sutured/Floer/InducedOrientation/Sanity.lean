/-
Tests for induced orientation systems.
-/
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Count.PushedDisc
import Canon.Lemmas.FloerTheory.SuturedTests.OuterMultiplicity
import Canon.Lemmas.FurtherNotions.InducedSystem.Existence
import Canon.Lemmas.Sutured.FloerDataExists
import Canon.Lemmas.Sutured.OuterRegions
import Canon.Models.FurtherNotions.SuturedFloer.WrappedDiagram
import Canon.Sutured.Floer.InducedOrientation

/-!
# Tests for induced orientation systems

Every system is induced by itself through the identity, and systems induced by one system agree on
all rigid disks with a holomorphic image.  When the counted disks of two diagrams correspond, as in
the source, an induced system counts them with the same signs.  Through a local biholomorphism that
carries the circles of a diagram onto those of another, and is injective off the regions that reach
the boundary, every system induces one.  On a diagram with two rigid disks a system with another
sign on one of them is not induced, and a symmetry that exchanges the disks exchanges their signs.
The same diagram lies over another one by a map that is not injective, and not every system is
induced through it.
-/

namespace FurtherNotions.InducedOrientationSanity

open scoped Manifold ContDiff
open Function Set Metric HeegaardFloer SymmetricProductSpace Sutured

noncomputable section

section General

variable {M M' : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] [TopologicalSpace M']
  [ChartedSpace (EuclideanHalfSpace 3) M'] [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M'] [T2Space M']
  {o : Manifold.Orientation (𝓡∂ 3) M} {o' : Manifold.Orientation (𝓡∂ 3) M'}
  {γ : SuturedManifold o} {γ' : SuturedManifold o'} {D : BalancedDiagram γ} [Nonempty D.Surface]
  {D' : BalancedDiagram γ'} [Nonempty D'.Surface]
  {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)}
  {T' : SurfaceFloerData (range ∘ D'.lower) (range ∘ D'.upper)}

/-- Every system is induced by itself through the identity. -/
theorem isInducedOrientation_id (or : T.Orientations) : IsInducedOrientation id or or := by
  rintro ⟨x, hx⟩ ⟨y, hy⟩ ⟨x', hx'⟩ ⟨y', hy'⟩ φ φ' - u hu u' hu' huu' ε hε
  obtain rfl : u = u' := ContinuousMap.ext fun z =>
    SymmetricProductSpace.ext (by simpa using huu' z)
  obtain ⟨-, hW, rfl, -⟩ := hu
  obtain ⟨-, hW', rfl, -⟩ := hu'
  obtain rfl : x = x' := (hW.1 ⟨-Complex.I, by simp⟩ rfl).symm.trans (hW'.1 _ rfl)
  obtain rfl : y = y' := (hW.2.1 ⟨Complex.I, by simp⟩ rfl).symm.trans (hW'.2.1 _ rfl)
  exact hε

/-- Systems induced by one system agree on every rigid disk with a holomorphic image. -/
theorem sign_unique {p : D'.Surface → D.Surface} {or : T.Orientations} {or₁ or₂ : T'.Orientations}
    (h₁ : IsInducedOrientation p or or₁) (h₂ : IsInducedOrientation p or or₂) {x y : D.Generator}
    {x' y' : D'.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) y}
    {φ' : WhitneyClass (torus (range ∘ D'.lower)) (torus (range ∘ D'.upper)) (x' : D'.SymProduct)
      y'} (hφ' : IsMaslovIndex (range ∘ D'.lower) (range ∘ D'.upper) φ' 1)
    {u : C(closedBall (0 : ℂ) 1, D.SymProduct)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.size → ℂ) (complexStructurePath D.SymProduct) _ _ _ _ φ)
    {u' : C(closedBall (0 : ℂ) 1, D'.SymProduct)}
    (hu' : u' ∈ moduliSpace 𝓘(ℝ, Fin D'.size → ℂ) (complexStructurePath D'.SymProduct) _ _ _ _ φ')
    (huu' : ∀ z, points (u z) = (points (u' z)).map p) {ε₁ ε₂ : ℤ}
    (hε₁ : or₁.HasDiskSign (complexStructurePath D'.SymProduct) φ' {v | IsTranslate u' v} ε₁)
    (hε₂ : or₂.HasDiskSign (complexStructurePath D'.SymProduct) φ' {v | IsTranslate u' v} ε₂) :
    ε₁ = ε₂ :=
  FloerAnalysis.Orientation.hasDiskSign_unique or
    (h₁ x y x' y' φ φ' hφ' u hu u' hu' huu' ε₁ hε₁) (h₂ x y x' y' φ φ' hφ' u hu u' hu' huu' ε₂ hε₂)

/-- The classes of disks between two generators of a balanced diagram. -/
abbrev Classes (x y : D.Generator) : Type :=
  WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) y

/-- The disks of a class that are holomorphic for the complex structure, up to translation. -/
abbrev disks {x y : D.Generator} (φ : Classes x y) :
    Set (Set C(closedBall (0 : ℂ) 1, D.SymProduct)) :=
  unparametrizedModuli 𝓘(ℝ, Fin D.size → ℂ) (complexStructurePath D.SymProduct) _ _ _ _ φ

/-- The signed count of the differential is a sum over the classes of counted disks. -/
theorem signedCount_eq_finsum_mem (or : T.Orientations) (x y : D.Generator) :
    or.signedCount (complexStructurePath D.SymProduct) x y (D.IsCounted x y) =
      ∑ᶠ φ ∈ {φ : Classes x y | D.IsCounted x y φ ∧ (disks φ).Nonempty}, ∑ᶠ O ∈ disks φ,
        or.diskSign (complexStructurePath D.SymProduct) φ O := by
  refine finsum_congr fun φ => ?_
  by_cases hc : D.IsCounted x y φ
  · rcases (disks φ).eq_empty_or_nonempty with h | h <;> simp [hc, h]
  · simp [hc]

/-- **The source's setting**: when `p` carries the disks that the differential counts between two
generators one to one to those counted between two others, one disk in each class, an induced system
counts them with the same signs. -/
theorem signedCount_eq {p : D'.Surface → D.Surface} {or : T.Orientations} {or' : T'.Orientations}
    (h : IsInducedOrientation p or or') {x y : D.Generator} {x' y' : D'.Generator}
    {F : Classes x' y' → Classes x y}
    (hF : BijOn F {φ | D'.IsCounted x' y' φ ∧ (disks φ).Nonempty}
      {φ | D.IsCounted x y φ ∧ (disks φ).Nonempty})
    (h₁ : ∀ φ, D.IsCounted x y φ → (disks φ).Subsingleton)
    (h₁' : ∀ φ, D'.IsCounted x' y' φ → (disks φ).Subsingleton)
    (hp : ∀ φ, D'.IsCounted x' y' φ →
      ∀ u' ∈ moduliSpace 𝓘(ℝ, Fin D'.size → ℂ) (complexStructurePath D'.SymProduct) _ _ _ _ φ,
      (∃ u ∈ moduliSpace 𝓘(ℝ, Fin D.size → ℂ) (complexStructurePath D.SymProduct) _ _ _ _ (F φ),
        ∀ z, points (u z) = (points (u' z)).map p) ∧
      or'.diskSign (complexStructurePath D'.SymProduct) φ {v | IsTranslate u' v} ≠ 0) :
    or'.signedCount (complexStructurePath D'.SymProduct) x' y' (D'.IsCounted x' y') =
      or.signedCount (complexStructurePath D.SymProduct) x y (D.IsCounted x y) := by
  rw [signedCount_eq_finsum_mem, signedCount_eq_finsum_mem]
  refine finsum_mem_eq_of_bijOn F hF ?_
  rintro φ ⟨hφ, O, u', hu', rfl⟩
  obtain ⟨⟨u, hu, huu'⟩, hs⟩ := hp φ hφ u' hu'
  have hO' : disks φ = {{v | IsTranslate u' v}} :=
    (h₁' φ hφ).eq_singleton_of_mem ⟨u', hu', rfl⟩
  have hO : disks (F φ) = {{v | IsTranslate u v}} :=
    (h₁ _ (hF.mapsTo ⟨hφ, _, u', hu', rfl⟩).1).eq_singleton_of_mem ⟨u, hu, rfl⟩
  rw [hO', hO, finsum_mem_singleton, finsum_mem_singleton]
  have key : ∀ ε, or'.HasDiskSign (complexStructurePath D'.SymProduct) φ {v | IsTranslate u' v} ε →
      or.HasDiskSign (complexStructurePath D.SymProduct) (F φ) {v | IsTranslate u v} ε :=
    h x y x' y' (F φ) φ ((hφ.1 1).2 rfl) u hu u' hu' huu'
  by_cases hp1 : or'.HasDiskSign (complexStructurePath D'.SymProduct) φ {v | IsTranslate u' v} 1
  · rw [CoherentOrientation.diskSign, if_pos hp1, CoherentOrientation.diskSign, if_pos (key 1 hp1)]
  · by_cases hm1 : or'.HasDiskSign (complexStructurePath D'.SymProduct) φ
      {v | IsTranslate u' v} (-1)
    · have hn : ¬ or.HasDiskSign (complexStructurePath D.SymProduct) (F φ) {v | IsTranslate u v}
          1 := fun h₀ =>
        absurd (FloerAnalysis.Orientation.hasDiskSign_unique or h₀ (key _ hm1)) (by decide)
      rw [CoherentOrientation.diskSign, if_neg hp1, if_pos hm1, CoherentOrientation.diskSign,
        if_neg hn, if_pos (key _ hm1)]
    · exact absurd (by rw [CoherentOrientation.diskSign, if_neg hp1, if_neg hm1]) hs

/-- Holomorphic disks miss the regions that reach the boundary. -/
theorem notMem_outerRegions {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) y}
    {u : C(closedBall (0 : ℂ) 1, D.SymProduct)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.size → ℂ) (complexStructurePath D.SymProduct) _ _ _ _ φ)
    {z : closedBall (0 : ℂ) 1} {q : D.Surface} (hq : q ∈ points (u z)) : q ∉ D.outerRegions := by
  obtain ⟨-, hW, hφ, hol⟩ := hu
  intro ho
  have hoff := D.outerRegions_subset_offCurves ho
  exact FloerAnalysis.Stab.notMem_points_of_multiplicity_zero
    (fun k h => hoff (Or.inl (mem_iUnion.2 ⟨k, h⟩)))
    (fun k h => hoff (Or.inr (mem_iUnion.2 ⟨k, h⟩)))
    ⟨univ, isOpen_univ, fun _ _ => mem_univ _, fun t _ s _ v => rfl⟩ hW hol
    ((FarFloer.Sutured.hasClassMultiplicity_iff_of_mem_outerRegions _ ho 0).2 rfl) z hq

/-- So the values of the map on these regions do not matter. -/
theorem isInducedOrientation_congr {p q : D'.Surface → D.Surface} (h : EqOn p q D'.outerRegionsᶜ)
    {or : T.Orientations} {or' : T'.Orientations} :
    IsInducedOrientation p or or' ↔ IsInducedOrientation q or or' := by
  have key : ∀ {p q : D'.Surface → D.Surface}, EqOn p q D'.outerRegionsᶜ →
      IsInducedOrientation p or or' → IsInducedOrientation q or or' :=
    fun h hp x y x' y' φ φ' hφ' u hu u' hu' huu' => hp x y x' y' φ φ' hφ' u hu u' hu' fun z =>
      (huu' z).trans
        (Multiset.map_congr rfl fun _ hr => (h (notMem_outerRegions hu' hr)).symm)
  exact ⟨key h, key h.symm⟩

/-- **Every system induces one** through a holomorphic map that carries the circles of a balanced
diagram onto those of another and is injective off the regions that reach the boundary. -/
theorem exists_isInducedOrientation (hd : D'.size = D.size) {p : D'.Surface → D.Surface}
    (hp : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω p) (hinj : InjOn p D'.outerRegionsᶜ)
    (hl : ∀ k, p '' range (D'.lower k) = range (D.lower (Fin.cast hd k)))
    (hu : ∀ k, p '' range (D'.upper k) = range (D.upper (Fin.cast hd k)))
    (T' : SurfaceFloerData (range ∘ D'.lower) (range ∘ D'.upper)) (or : T.Orientations) :
    ∃ or' : T'.Orientations, IsInducedOrientation p or or' := by
  have hl' : ⋃ k, range (D'.lower k) ⊆ D'.outerRegionsᶜ := fun q hq ho => ho.1 (Or.inl hq)
  have hu' : ⋃ k, range (D'.upper k) ⊆ D'.outerRegionsᶜ := fun q hq ho => ho.1 (Or.inr hq)
  obtain ⟨or', h⟩ :=
    InducedSystem.exists_induced hd hp (hinj.mono hl') (hinj.mono hu') hl hu T' or
  refine ⟨or', fun x y x' y' φ φ' _ u hum u' hum' huu' ε hε => ?_⟩
  obtain ⟨K, hK, hKu⟩ := BalancedDiagram.exists_compact_points u'
  refine h x' y' x y ?_ ?_ φ' φ u' (K ∩ D'.outerRegionsᶜ)
    (hK.inter_right D'.isOpen_outerRegions.isClosed_compl) (hinj.mono inter_subset_right)
    (fun z q hq => ⟨hKu z q hq, notMem_outerRegions hum' hq⟩) u huu' hum ε hε
  · rw [← hum.2.choose.1 ⟨-Complex.I, by simp⟩ rfl, ← hum'.2.choose.1 ⟨-Complex.I, by simp⟩ rfl,
      huu']
  · rw [← hum.2.choose.2.1 ⟨Complex.I, by simp⟩ rfl,
      ← hum'.2.choose.2.1 ⟨Complex.I, by simp⟩ rfl, huu']

end General

/-! ### The round diagram -/

open RoundDiagram

variable {T T' : SurfaceFloerData (range ∘ diagram.lower) (range ∘ diagram.upper)}

/-- On the round diagram an induced system gives both disks the signs they had. -/
theorem hasDiskSign_of_id {or : T.Orientations} {or' : T'.Orientations}
    (h : IsInducedOrientation id or or') (s : Bool) {ε : ℤ}
    (hε : or'.HasDiskSign (x := start s) (y := finish s) complexPath (diskClass s)
      {v | IsTranslate (disk s) v} ε) :
    or.HasDiskSign (x := start s) (y := finish s) complexPath (diskClass s)
      {v | IsTranslate (disk s) v} ε :=
  h (start s) (finish s) (start s) (finish s) (diskClass s) (diskClass s)
    (isMaslovIndex_diskClass s) (disk s) (disk_mem s) (disk s) (disk_mem s) (fun z => by simp) ε hε

/-- Not every system is induced. -/
theorem exists_not_isInducedOrientation (or : T.Orientations) :
    ∃ or' : T.Orientations, ¬ IsInducedOrientation id or or' := by
  obtain ⟨or', h⟩ := exists_twisted or
  obtain ⟨ε, hε, hs⟩ := exists_hasDiskSign false (complexPath_mem_paths T) or
  refine ⟨or', fun hi => ?_⟩
  have := FloerAnalysis.Orientation.hasDiskSign_unique or hs (hasDiskSign_of_id hi false (h _ _ hs))
  rcases hε with rfl | rfl <;> norm_num at this

/-- So of two systems of one diagram one need not be induced by the other. -/
theorem exists_systems_not_isInducedOrientation :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (γ : SuturedManifold o) (D : BalancedDiagram γ)
      (_ : Nonempty D.Surface) (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper))
      (or or' : T.Orientations), ¬ IsInducedOrientation id or or' := by
  obtain ⟨T⟩ := diagram.nonempty_surfaceFloerData
  obtain ⟨or⟩ := T.nonempty_orientations
  obtain ⟨or', h⟩ := exists_not_isInducedOrientation or
  exact ⟨_, _, _, inferInstance, inferInstance, inferInstance, _, _, diagram, inferInstance, T, or,
    or', h⟩

/-- **Opposite signs**: a system induced by itself may give rigid disks between the same corners
both signs. -/
theorem exists_opposite_signs :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (γ : SuturedManifold o) (D : BalancedDiagram γ)
      (_ : Nonempty D.Surface) (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper))
      (or : T.Orientations) (x y : D.Generator) (φ : ℤˣ → WhitneyClass (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) (x : D.SymProduct) y),
      IsInducedOrientation id or or ∧
      ∀ ε, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) (φ ε) 1 ∧
        ∃ u ∈ moduliSpace 𝓘(ℝ, Fin D.size → ℂ) (complexStructurePath D.SymProduct) _ _ _ _ (φ ε),
          or.HasDiskSign (complexStructurePath D.SymProduct) (φ ε) {v | IsTranslate u v} ε := by
  obtain ⟨T⟩ := diagram.nonempty_surfaceFloerData
  -- a system with opposite signs on the two disks
  obtain ⟨or, σ, hσ, hor⟩ : ∃ (or : T.Orientations) (σ : Bool → ℤˣ), σ false = -σ true ∧ ∀ s,
      or.HasDiskSign (x := start s) (y := finish s) complexPath (diskClass s)
        {v | IsTranslate (disk s) v} (σ s) := by
    obtain ⟨or⟩ := T.nonempty_orientations
    have h : ∀ s, ∃ ε : ℤˣ, or.HasDiskSign (x := start s) (y := finish s) complexPath (diskClass s)
        {v | IsTranslate (disk s) v} ε := fun s => by
      obtain ⟨ε, hε, h⟩ := exists_hasDiskSign s (complexPath_mem_paths T) or
      obtain ⟨δ, rfl⟩ : ∃ δ : ℤˣ, (δ : ℤ) = ε := by
        rcases hε with rfl | rfl
        exacts [⟨1, rfl⟩, ⟨-1, rfl⟩]
      exact ⟨δ, h⟩
    choose σ hσ using h
    by_cases h : σ false = -σ true
    · exact ⟨or, σ, h, hσ⟩
    · obtain ⟨or', h'⟩ := exists_twisted or
      refine ⟨or', fun s => if s then σ s else -σ s, ?_, fun s => ?_⟩
      · rcases Int.units_eq_one_or (σ false) with h1 | h1 <;>
          rcases Int.units_eq_one_or (σ true) with h2 | h2 <;> simp_all
      · have := h' s _ (hσ s)
        cases s <;> simpa using this
  -- the corners of the two disks are the same
  have key : ∀ s, ∃ φ : WhitneyClass (torus lower) (torus upper) (start false).1 (finish false).1,
      IsMaslovIndex lower upper φ 1 ∧
        ∃ u ∈ moduliSpace 𝓘(ℝ, Fin 1 → ℂ) complexPath _ _ (start false).1 (finish false).1 φ,
          or.HasDiskSign (x := start false) (y := finish false) complexPath φ {v | IsTranslate u v}
            (σ s) := fun s => by
    have hs : start s = start false :=
      Subtype.ext ((corners_eq s).1.trans (corners_eq false).1.symm)
    have hf : finish s = finish false :=
      Subtype.ext ((corners_eq s).2.trans (corners_eq false).2.symm)
    rw [← hs, ← hf]
    exact ⟨diskClass s, isMaslovIndex_diskClass s, disk s, disk_mem s, hor s⟩
  choose φ hφ using key
  have hsurj : ∀ ε, ∃ s, σ s = ε := fun ε => by
    by_cases h : ε = σ true
    · exact ⟨true, h.symm⟩
    · refine ⟨false, ?_⟩
      rcases Int.units_eq_one_or ε with h1 | h1 <;>
        rcases Int.units_eq_one_or (σ true) with h2 | h2 <;> simp_all
  choose f hf using hsurj
  refine ⟨_, _, _, inferInstance, inferInstance, inferInstance, _, _, diagram, inferInstance, T, or,
    start false, finish false, fun ε => φ (f ε), isInducedOrientation_id or, fun ε => ?_⟩
  have := hφ (f ε)
  rwa [hf] at this

/-- A system induced through the half turn gives each of the two disks the sign of the other. -/
theorem hasDiskSign_of_turn {or : T.Orientations} {or' : T'.Orientations}
    (h : IsInducedOrientation turn or or') (s : Bool) {ε : ℤ}
    (hε : or'.HasDiskSign (x := start s) (y := finish s) complexPath (diskClass s)
      {v | IsTranslate (disk s) v} ε) :
    or.HasDiskSign (x := start !s) (y := finish !s) complexPath (diskClass !s)
      {v | IsTranslate (disk !s) v} ε :=
  h (start !s) (finish !s) (start s) (finish s) (diskClass !s) (diskClass s)
    (isMaslovIndex_diskClass s) (disk !s) (disk_mem !s) (disk s) (disk_mem s)
    (fun z => (congrArg points (disk_not s z)).trans (points_map _ _)) ε hε

/-- So a system that gives the two disks opposite signs is not induced by itself. -/
theorem exists_not_isInducedOrientation_turn
    (T : SurfaceFloerData (range ∘ diagram.lower) (range ∘ diagram.upper)) :
    ∃ or : T.Orientations, ¬ IsInducedOrientation turn or or := by
  obtain ⟨or⟩ := T.nonempty_orientations
  obtain ⟨or', h⟩ := exists_twisted or
  obtain ⟨ε, hε, hs⟩ := exists_hasDiskSign false (complexPath_mem_paths T) or
  by_cases hi : IsInducedOrientation turn or or
  · refine ⟨or', fun hi' => ?_⟩
    have := FloerAnalysis.Orientation.hasDiskSign_unique or'
      (h true ε (hasDiskSign_of_turn hi false hs)) (hasDiskSign_of_turn hi' false (h false ε hs))
    rcases hε with rfl | rfl <;> norm_num at this
  · exact ⟨or, hi⟩

/-- Every system of the round diagram induces one through the half turn. -/
theorem exists_isInducedOrientation_turn
    (T' : SurfaceFloerData (range ∘ diagram.lower) (range ∘ diagram.upper)) (or : T.Orientations) :
    ∃ or' : T'.Orientations, IsInducedOrientation turn or or' := by
  have key : ∀ A : Set Shell.Equator, (∀ w, turn w ∈ A ↔ w ∈ A) → turn '' A = A := fun A h =>
    (image_subset_iff.2 fun w hw => (h w).2 hw).antisymm fun w hw =>
      ⟨turn w, (h w).2 hw, turn_turn w⟩
  refine exists_isInducedOrientation (D := diagram) (D' := diagram) rfl isLocalDiffeomorph_turn
    (LeftInverse.injective turn_turn).injOn (fun k => key _ fun w => ?_)
    (fun k => key _ fun w => ?_) T' or
  · obtain rfl : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact turn_mem_lower
  · obtain rfl : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact turn_mem_upper

/-- **A map that is not injective** induces some systems and not others: the round diagram lies over
another one by a map that wraps an end of the surface, where no disk comes. -/
theorem exists_isInducedOrientation_not_injective :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (γ : SuturedManifold o) (D D' : BalancedDiagram γ)
      (_ : Nonempty D.Surface) (_ : Nonempty D'.Surface)
      (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper))
      (T' : SurfaceFloerData (range ∘ D'.lower) (range ∘ D'.upper)) (or : T.Orientations)
      (or₁ or₂ : T'.Orientations) (p : D'.Surface → D.Surface),
      IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω p ∧ ¬ Injective p ∧ IsInducedOrientation p or or₁ ∧
        ¬ IsInducedOrientation p or or₂ := by
  obtain ⟨T⟩ := WrappedDiagram.diagram.nonempty_surfaceFloerData
  obtain ⟨T'⟩ := diagram.nonempty_surfaceFloerData
  obtain ⟨or⟩ := SurfaceFloerData.nonempty_orientations (D := WrappedDiagram.diagram) T
  obtain ⟨or₁, h₁⟩ := exists_isInducedOrientation (D := WrappedDiagram.diagram) (D' := diagram) rfl
    WrappedDiagram.isLocalDiffeomorph_wrap WrappedDiagram.injOn_wrap WrappedDiagram.image_lower
    WrappedDiagram.image_upper T' or
  obtain ⟨or₂, h₂⟩ := exists_twisted or₁
  obtain ⟨ε, hε, hs⟩ := exists_hasDiskSign false (complexPath_mem_paths T') or₁
  refine ⟨_, _, _, inferInstance, inferInstance, inferInstance, _, _, WrappedDiagram.diagram,
    diagram, inferInstance, inferInstance, T, T', or, or₁, or₂, WrappedDiagram.wrap,
    WrappedDiagram.isLocalDiffeomorph_wrap, WrappedDiagram.not_injective_wrap, h₁, fun hi => ?_⟩
  -- the image of a disk is holomorphic, so its sign determines that of the disk
  have hm := disk_mem false
  obtain ⟨K, hK, hKu⟩ := BalancedDiagram.exists_compact_points (D := diagram) (disk false)
  obtain ⟨e, hKe, -, he, hed, hed'⟩ := FarFloer.Sutured.exists_piece isOpen_univ
    (fun p => WrappedDiagram.isLocalDiffeomorph_wrap p.1)
    (hK.inter_right diagram.isOpen_outerRegions.isClosed_compl) (subset_univ _)
    (WrappedDiagram.injOn_wrap.mono inter_subset_right)
  have hα : ∀ k, e '' range (diagram.lower k) = range (WrappedDiagram.diagram.lower k) :=
    he ▸ WrappedDiagram.image_lower
  have hβ : ∀ k, e '' range (diagram.upper k) = range (WrappedDiagram.diagram.upper k) :=
    he ▸ WrappedDiagram.image_upper
  let im : diagram.Generator → WrappedDiagram.diagram.Generator := fun x =>
    ⟨SymmetricProductSpace.map e x.1,
      (FarFloer.Sutured.image_torus_piece hα).subset (mem_image_of_mem _ x.2.1),
      (FarFloer.Sutured.image_torus_piece hβ).subset (mem_image_of_mem _ x.2.2)⟩
  obtain ⟨f, hf⟩ := FloerAnalysis.exists_isDomain (diskClass false)
  obtain ⟨v, φ, hv, hvu, -⟩ := FarFloer.Sutured.exists_pushed_disc (x := (im (start false)).1)
    (y := (im (finish false)).1) hed hed' (fun k p hp _ => hα k ▸ mem_image_of_mem e hp)
    (fun k p hp _ => hβ k ▸ mem_image_of_mem e hp) (points_map _ _) (points_map _ _) hm
    (fun z p hp => hKe ⟨hKu z p hp, notMem_outerRegions (D := diagram) hm hp⟩) hf
  have := sign_unique h₁ hi (isMaslovIndex_diskClass false) hv hm (fun z => he ▸ hvu z) hs
    (h₂ false ε hs)
  rcases hε with rfl | rfl <;> norm_num at this

end

end FurtherNotions.InducedOrientationSanity
