import Canon.Lemmas.Links2.StripHalves
import Canon.Lemmas.Skein.Cut.LiftCount
import Canon.Lemmas.Surface.EdgeGluingCut
import Canon.Published2.QuantumTrace.Lifts
import Canon.Published2.SurfaceGluing.Sanity
import Canon.Skein.CompatibleStates

/-!
# Tests of the lifts of a stated tangle

The lifts are the ones over which the splitting homomorphism and the triangular decomposition are
sums, and the compatible states of Bonahon and Wong. A tangle has finitely many, and `2ⁿ` if it
crosses the cut in `n` points. The lifts of an arc across a strip are worked out.
-/

namespace Published2.QuantumTraceLiftsTests

universe u

open _root_.Published2.QuantumTrace Skein Set
open SurfaceGluing (IsGluing)
open scoped Manifold ContDiff

section Links

variable {S S₁ : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
  [IsManifold (𝓡∂ 2) ∞ S₁] {o : Manifold.Orientation (𝓡∂ 2) S}
  {o₁ : Manifold.Orientation (𝓡∂ 2) S₁} {a b : Set S₁} {pr : S₁ → S}

/-- Link. The splitting homomorphism is a sum over the lifts to the one cut surface. -/
theorem mem_splittingLifts_iff (h : Surface.IsEdgeGluing o₁ o a b pr)
    (T : StatedSurfaceTangle (𝓡∂ 2) S) (T₁ : StatedSurfaceTangle (𝓡∂ 2) S₁) :
    T₁ ∈ IsSplittingHom.lifts pr T ↔
      (fun _ => T₁) ∈ lifts ((SurfaceGluing.Sanity.isGluing_one_iff o₁ o a b pr).2 h) T :=
  Iff.rfl

/-- Link. The triangular decomposition is a sum over the lifts to the triangles. -/
theorem triangularLifts_eq {F κ : Type*} {χ : F → S₁ → S} {a b : κ → Set (Σ _ : F, S₁)}
    (h : IsGluing (fun _ => o₁) o a b fun x => χ x.1 x.2) (T : StatedSurfaceTangle (𝓡∂ 2) S) :
    IsTriangularDecomposition.lifts χ T = lifts h T :=
  rfl

/-- Link. The lifts to the one cut surface are the tangles with compatible states. -/
theorem areCompatibleStates_iff (h : Surface.IsEdgeGluing o₁ o a b pr)
    {T : StatedSurfaceTangle (𝓡∂ 2) S} {T₁ : StatedSurfaceTangle (𝓡∂ 2) S₁} :
    AreCompatibleStates o₁ o pr T T₁ ↔
      (fun _ => T₁) ∈ lifts ((SurfaceGluing.Sanity.isGluing_one_iff o₁ o a b pr).2 h) T :=
  ⟨fun h' => ⟨fun _ => h'.bands, fun _ => h'.outer, fun _ _ => h'.glued⟩,
    fun h' => ⟨h.2.2.2.1, h.2.2.2.2.1, boundarySelfGluing_of_isEdgeGluing h, h'.1 (),
      h'.2.2 () (), h'.2.1 ()⟩⟩

/-- Value. If a tangle is vertically transverse to the arc along which the surface is glued and
meets it in `k` segments, then it has `2ᵏ` lifts. -/
theorem exists_ncard_lifts_eq (h : Surface.IsEdgeGluing o₁ o a b pr)
    {T : StatedSurfaceTangle (𝓡∂ 2) S} (hT : T.IsVerticallyTransverse (pr '' a)) :
    ∃ (k : ℕ) (x : Fin k → S) (lo hi : Fin k → ℝ), (∀ i, x i ∈ pr '' a ∧ lo i < hi i) ∧
      {p | p ∈ T.1.1 ∧ p.1 ∈ pr '' a} = ⋃ i, {x i} ×ˢ Icc (lo i) (hi i) ∧
      (Pairwise fun i i' =>
        Disjoint ({x i} ×ˢ Icc (lo i) (hi i)) ({x i'} ×ˢ Icc (lo i') (hi i'))) ∧
      (lifts ((SurfaceGluing.Sanity.isGluing_one_iff o₁ o a b pr).2 h) T).ncard = 2 ^ k := by
  have := h.t2Space
  have := h.secondCountableTopology
  have := h.t2Space_source
  obtain ⟨k, x, lo, hi, hx, hseg, hdis, -, hcard⟩ := h.isCutMap.exists_ncard_lifts_eq
    ((StatedTangle.isWallTransverse_iff h.isPreconnected_image T).2 hT)
  have hinj : Function.Injective fun (T₁ : StatedSurfaceTangle (𝓡∂ 2) S₁) (_ : Unit) => T₁ :=
    fun _ _ h' => congrFun h' ()
  rw [← ncard_image_of_injective _ hinj] at hcard
  refine ⟨k, x, lo, hi, hx, hseg, hdis, Eq.trans (congrArg ncard ?_) hcard⟩
  exact ext fun T₁ => ⟨fun h' => ⟨T₁ (), h', rfl⟩, by rintro ⟨_, h', rfl⟩; exact h'⟩

end Links

section Family

variable {ι κ : Type*} {P : ι → Type u} [∀ i, TopologicalSpace (P i)]
  [∀ i, ChartedSpace (EuclideanHalfSpace 2) (P i)] [∀ i, IsManifold (𝓡∂ 2) ∞ (P i)]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {oP : ∀ i, Manifold.Orientation (𝓡∂ 2) (P i)} {o : Manifold.Orientation I S}
  {a b : κ → Set (Σ i, P i)} {pr : (Σ i, P i) → S} {L L' : Type*}

/-- Property. A stated tangle has finitely many lifts. -/
theorem finite_lifts [Finite L] (h : IsGluing oP o a b pr) (T : StatedTangle I (I.boundary S) L) :
    (lifts h T).Finite :=
  have := h.finite_pieces
  (Set.Finite.pi' fun i => StatedTangle.finite_setOf_fst_eq (I := 𝓡∂ 2)
    (X := (𝓡∂ 2).boundary (P i)) (L := L) (Prod.map (fun x => pr ⟨i, x⟩) id ⁻¹' T.1.1)).subset
      fun _ h i => h.1 i

/-- Property. Two families of tangles that are both the preimage of a tangle have the same bands. -/
theorem bands_eq_of_isPreimage (h : IsGluing oP o a b pr) {T : StatedTangle I (I.boundary S) L}
    {T₁ T₁' : ∀ i, StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary (P i)) L'} (h₁ : IsPreimage h T T₁)
    (h₁' : IsPreimage h T T₁') (i : ι) : (T₁ i).1.1 = (T₁' i).1.1 :=
  (h₁ i).trans (h₁' i).symm

end Family

section Strip

open Bigon Links.StripHalves

variable {L : Type*} {n : ℕ}

/-- The strip is cut along its middle line into two halves, which are strips again. Here the lifts
are read in these two strips. -/
theorem tangleEquiv_mem_lifts_iff (T : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) L)
    (T₁ : Fin 2 → StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) L) :
    (fun i => tangleEquiv (T₁ i)) ∈ lifts isGluing T ↔
      StatedTangle.IsFaceLift IsCoproduct.half T T₁ := by
  refine and_congr (forall_congr' fun _ => tangleEquiv_eq_preimage_proj_iff) (and_congr ?_ ?_)
  · exact forall_congr' fun i => forall_congr' fun l => forall_congr' fun p =>
      imp_congr Iff.rfl (iff_congr (mem_tangleEquiv_ends_iff _ l p) Iff.rfl)
  · exact forall_congr' fun i => forall_congr' fun k => forall_congr' fun l =>
      forall_congr' fun p => forall_congr' fun q => imp_congr Iff.rfl (imp_congr Iff.rfl
        (iff_congr (mem_tangleEquiv_ends_iff _ l p) (mem_tangleEquiv_ends_iff _ l q)))

/-- Value. If `n` parallel arcs cross the middle line, then they have `2ⁿ` lifts, one for each
choice of a sign at every crossing point. -/
theorem ncard_lifts_levelTangle {y hl hr : Fin n → ℝ} (hy : Function.Injective y)
    (hL : ∀ i j, i ≠ j → 1 ≤ |hl i - hl j|) (hR : ∀ i j, i ≠ j → 1 ≤ |hr i - hr j|)
    (hM : ∀ i j, i ≠ j → 1 ≤ |midHeights hl hr i - midHeights hl hr j|) (η μ : Fin n → ℤˣ) :
    (lifts isGluing (levelTangle y hl hr hy hL hR (endLabels η μ))).ncard = 2 ^ n := by
  have hset : lifts isGluing (levelTangle y hl hr hy hL hR (endLabels η μ)) =
      range fun (ν : Fin n → ℤˣ) i => tangleEquiv
        (![levelTangle y hl (midHeights hl hr) hy hL hM (endLabels η ν),
          levelTangle y (midHeights hl hr) hr hy hM hR (endLabels ν μ)] i) := by
    refine ext fun T₁ => ?_
    obtain ⟨T₀, rfl⟩ : ∃ T₀ : Fin 2 → _, (fun i => tangleEquiv (T₀ i)) = T₁ :=
      ⟨fun i => tangleEquiv.symm (T₁ i), funext fun i => tangleEquiv.apply_symm_apply _⟩
    rw [tangleEquiv_mem_lifts_iff, isFaceLift_levelTangle_iff half_fst_snd hy hL hR hM]
    refine exists_congr fun ν => ⟨fun h => h ▸ rfl, fun h => funext fun i =>
      (tangleEquiv.injective (congrFun h i)).symm⟩
  have hinj : Function.Injective fun (ν : Fin n → ℤˣ) i => tangleEquiv
      (![levelTangle y hl (midHeights hl hr) hy hL hM (endLabels η ν),
        levelTangle y (midHeights hl hr) hr hy hM hR (endLabels ν μ)] i) := fun ν ν' h =>
    levelTangle_right_injective hy hL hM η (tangleEquiv.injective (congrFun h 0))
  rw [hset, ← image_univ, ncard_image_of_injective _ hinj, ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_units_int]

/-- Value. An arc with the states `η` and `μ` crosses the middle line. Its two halves, with any
states, are a lift exactly if the outer ends keep their states and the two new ends have the same
state. -/
theorem stripTangle_mem_lifts_iff {h₀ h₁ r : ℝ} (hr : 0 < r) (η μ ε δ ε' δ' : L) :
    (fun i => tangleEquiv (![stripTangle h₀ ((h₀ + h₁) / 2) r hr ε δ,
      stripTangle ((h₀ + h₁) / 2) h₁ r hr ε' δ'] i)) ∈ lifts isGluing (stripTangle h₀ h₁ r hr η μ) ↔
        ε = η ∧ δ = ε' ∧ δ' = μ := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  rw [tangleEquiv_mem_lifts_iff, show IsCoproduct.half = ![stripLeft, stripRight] from
    funext (Fin.forall_fin_two.2 ⟨half_zero_eq_stripLeft, half_one_eq_stripRight⟩)]
  constructor
  · rintro ⟨-, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · have h := (h2 0 ε ((⟨0, h0⟩, 0), h₀) ((stripLeft_mem_boundary_iff _).2 rfl)).1
        ((mem_stripTangle_ends hr _ _ _ _).2 ⟨rfl, .inl ⟨rfl, rfl, by simp [hr.le]⟩⟩)
      rcases ((mem_stripTangle_ends hr _ _ _ _).1 h).2 with h | h
      · exact h.1.symm
      · simp [stripLeft] at h
    · have h := (h3 0 1 δ ((⟨1, h1⟩, 0), (h₀ + h₁) / 2) ((⟨0, h0⟩, 0), (h₀ + h₁) / 2)
        ((stripLeft_eq_stripRight_iff _ _).2 ⟨rfl, rfl, rfl⟩) rfl).1
          ((mem_stripTangle_ends hr _ _ _ _).2 ⟨rfl, .inr ⟨rfl, rfl, by simp [hr.le]⟩⟩)
      rcases ((mem_stripTangle_ends hr _ _ _ _).1 h).2 with h | h
      · exact h.1.symm
      · simp at h
    · have h := (h2 1 δ' ((⟨1, h1⟩, 0), h₁) ((stripRight_mem_boundary_iff _).2 rfl)).1
        ((mem_stripTangle_ends hr _ _ _ _).2 ⟨rfl, .inr ⟨rfl, rfl, by simp [hr.le]⟩⟩)
      rcases ((mem_stripTangle_ends hr _ _ _ _).1 h).2 with h | h
      · simp [stripRight] at h
      · exact h.1.symm
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨Fin.forall_fin_two.2 ⟨stripTangle_bands_left hr _ _ _ _,
      stripTangle_bands_right hr _ _ _ _⟩, Fin.forall_fin_two.2
        ⟨fun l p hp => stripTangle_ends_left hr _ _ _ l p ((stripLeft_mem_boundary_iff _).1 hp),
          fun l p hp => stripTangle_ends_right hr _ _ _ l p ((stripRight_mem_boundary_iff _).1 hp)⟩,
      fun i k l p q hpq hh => ?_⟩
    fin_cases i <;> fin_cases k
    · rw [show p = q from Prod.ext (injective_stripLeft hpq) hh]
    · exact stripTangle_ends_middle hr _ _ _ l p q hpq hh
    · exact (stripTangle_ends_middle hr _ _ _ l q p hpq.symm hh.symm).symm
    · rw [show p = q from Prod.ext (injective_stripRight hpq) hh]

end Strip

end Published2.QuantumTraceLiftsTests
