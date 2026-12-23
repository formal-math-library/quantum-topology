/-
The bound of the growth rate by the simplicial volume for connected manifolds.
-/
import Canon.Bridge.Proofs.KneserMilnor.TopShrink
import Canon.Lemmas.SingularHomology.ChartBall
import Canon.Bridge.Proofs.KneserMilnor.Existence
import Canon.Manifold3.GromovNorm.Proofs.Additivity.Orientation
import Canon.TopManifold.PrimeDecomposition.Proofs.Existence
import Canon.TopManifold.PrimeDecomposition.Proofs.Irreducible
import Canon.Lemmas.Manifold3.SeifertSphereCircle
import Canon.TuraevViro.GromovNorm.Proofs.Assembly.Irreducible
import Canon.TuraevViro.GromovNorm.Proofs.Superadditive.Base
import Canon.TuraevViro.GromovNorm.Proofs.Superadditive.Collapse
import Canon.TuraevViro.GromovNorm.Proofs.Superadditive.Summands

/-!
# Connected manifolds

A connected manifold bounded by tori is a sphere or an iterated connected sum of primes, each
bounded by tori and irreducible or a product of a circle and a sphere. The rates of the summands
add up, and so do at most their simplicial volumes.

## Main results

* `TuraevViro.Assembly.isToralManifold_of_isConnectedSum`: the summands are bounded by tori.
* `TuraevViro.Assembly.sum_simplicialVolume_summands_le`: the norms of the prime summands add up
  to at most the norm of the sum.
* `TuraevViro.Assembly.upperGrowthRate_le_of_connectedSpace`: the bound.
-/

noncomputable section

open Set Function Topology TopManifold
open scoped EReal

namespace TuraevViro.Assembly

/-- An oriented manifold has an orientation of the interior. -/
theorem nonempty_rOrientation (A : OrientedManifold.{0} 3) :
    Nonempty (ROrientation ℤ 3 ↥(TopManifold.boundary 3 A.carrier)ᶜ) :=
  have := A.isTopologicalManifold.t2Space
  have : RegularSpace A.carrier := KneserMilnor.regularSpace_of_manifold A.isTopologicalManifold
  let i : ↥(TopManifold.boundary 3 A.carrier)ᶜ ≃ₜ ↥(manifoldInterior 3 A.carrier) :=
    Homeomorph.setCongr (Set.ext fun x => ⟨fun hx => fun {_} => hx, fun hx => hx⟩)
  let ⟨ρ, _⟩ := ROrientation.exists_of_isLocallyConsistent _
    (fun p => (A.orientation.toFun p).span_eq_top)
    (KneserMilnor.isLocallyConsistent_orientation A.orientation)
  let ⟨ν, _⟩ := ROrientation.exists_map_eq i i.isOpenEmbedding ρ
  ⟨ν⟩

/-- A manifold with an orientation of its interior is orientable. -/
theorem nonempty_orientation {M : Type} [TopologicalSpace M] (hM : IsTopologicalManifold 3 M)
    (μ : ROrientation ℤ 3 ↥(TopManifold.boundary 3 M)ᶜ) : Nonempty (Orientation 3 M) := by
  have := hM.t2Space
  have : RegularSpace M := KneserMilnor.regularSpace_of_manifold hM
  let i : ↥(manifoldInterior 3 M) ≃ₜ ↥(TopManifold.boundary 3 M)ᶜ :=
    Homeomorph.setCongr (Set.ext fun x => ⟨fun hx => hx, fun hx => fun {_} => hx⟩)
  obtain ⟨ρ, -⟩ := ROrientation.exists_map_eq i i.isOpenEmbedding μ
  refine ⟨⟨ρ.toFun, fun p => ?_⟩⟩
  obtain ⟨e₀, he₀⟩ := Manifold3.Additivity.exists_chart_interior (n := 2) hM (i p)
  obtain ⟨e, hx, het⟩ := AlgebraicTopology.exists_chart_target_eq_univ
    (i.toOpenPartialHomeomorph.trans e₀) (x := p)
      (by exact ⟨mem_univ _, he₀⟩)
  obtain ⟨r, hr, μB, hB, hμB⟩ :=
    AlgebraicTopology.homologyAlong.exists_ball_of_isLocallyConsistent ℤ
    ρ.isLocallyConsistent (fun p => (ρ.toFun p).span_eq_top) e hx
  exact ⟨e, hx, het, r, hr, μB, hB, hμB⟩

/-- The boundary tori of the first summand are among those of the sum. -/
theorem hasToroidalBoundary_left {A B P : OrientedManifold.{0} 3}
    {i₁ : EuclideanSpace ℝ (Fin 3) → A.carrier} {i₂ : EuclideanSpace ℝ (Fin 3) → B.carrier}
    {j₁ : A.carrier → P.carrier} {j₂ : B.carrier → P.carrier}
    (h : KneserMilnor.IsSumBy i₁ i₂ j₁ j₂) [CompactSpace A.carrier] [CompactSpace B.carrier]
    (hP : Manifold3.HasToroidalBoundary P.carrier) :
    Manifold3.HasToroidalBoundary A.carrier := by
  have := P.isTopologicalManifold.t2Space
  have := A.isTopologicalManifold.t2Space
  have := B.isTopologicalManifold.t2Space
  obtain ⟨k, ⟨e⟩⟩ := hP
  have side : ∀ {X Y : OrientedManifold.{0} 3} {i : EuclideanSpace ℝ (Fin 3) → X.carrier}
      {i' : EuclideanSpace ℝ (Fin 3) → Y.carrier} {j : X.carrier → P.carrier}
      {j' : Y.carrier → P.carrier}, KneserMilnor.IsSumBy i i' j j' →
      ∀ [CompactSpace X.carrier], (∀ a ∈ TopManifold.boundary 3 X.carrier, a ≠ i 0 ∧
        j a ∈ TopManifold.boundary 3 P.carrier) ∧
      ContinuousOn j (TopManifold.boundary 3 X.carrier) ∧
      IsClosed (j '' TopManifold.boundary 3 X.carrier) ∧
      (∀ a, a ≠ i 0 → j a ∈ TopManifold.boundary 3 P.carrier →
        a ∈ TopManifold.boundary 3 X.carrier) ∧
      ∀ x, i x ∉ TopManifold.boundary 3 X.carrier := by
    intro X Y i i' j j' h _
    have := X.isTopologicalManifold.t2Space
    have hi : ∀ x, i x ∉ TopManifold.boundary 3 X.carrier := fun x =>
      notMem_boundary_of_mem_source (h.chart₁.toOpenPartialHomeomorph i).symm
        (by simp)
    have hne : ∀ a ∈ TopManifold.boundary 3 X.carrier, a ≠ i 0 := fun a ha he => hi 0 (he ▸ ha)
    have hiff : ∀ a : ↥({i 0}ᶜ : Set X.carrier), j a ∈ TopManifold.boundary 3 P.carrier ↔
        (a : X.carrier) ∈ TopManifold.boundary 3 X.carrier := fun a =>
      (mem_boundary_iff_of_isOpenEmbedding h.piece₁ a).trans
        (mem_boundary_iff_of_isOpenEmbedding
          isOpen_compl_singleton.isOpenEmbedding_subtypeVal a).symm
    have hcont : ContinuousOn j (TopManifold.boundary 3 X.carrier) :=
      (continuousOn_iff_continuous_domRestrict.2 h.piece₁.continuous).mono fun a ha => hne a ha
    refine ⟨fun a ha => ⟨hne a ha, (hiff ⟨a, hne a ha⟩).2 ha⟩, hcont, ?_,
      fun a ha hja => (hiff ⟨a, ha⟩).1 hja, hi⟩
    exact ((isClosed_boundary_of_forall_exists_chart fun x =>
      X.isTopologicalManifold.exists_halfSpace_chart x).isCompact.image_of_continuousOn
        hcont).isClosed
  obtain ⟨h₁, hc₁, hcl₁, -, hi₁⟩ := side h
  obtain ⟨h₂, -, hcl₂, hb₂, hi₂⟩ := side h.swap
  let T : Set ↥(TopManifold.boundary 3 P.carrier) :=
    Subtype.val ⁻¹' (j₁ '' TopManifold.boundary 3 A.carrier)
  have hT : IsClopen T := by
    refine ⟨hcl₁.preimage continuous_subtype_val, isClosed_compl_iff.1 ?_⟩
    have hTc : Tᶜ = Subtype.val ⁻¹' (j₂ '' TopManifold.boundary 3 B.carrier) := by
      ext y
      constructor
      · intro hy
        rcases h.cover.ge (mem_univ (y : P.carrier)) with ⟨a, ha, hay⟩ | ⟨b, hb, hby⟩
        · exact absurd ⟨a, (side h).2.2.2.1 a ha (hay ▸ y.2), hay⟩ hy
        · exact ⟨b, hb₂ b hb (hby ▸ y.2), hby⟩
      · rintro ⟨b, hb, hby⟩ ⟨a, ha, hay⟩
        obtain ⟨x, -, rfl, -⟩ :=
          h.exists_of_eq (h₁ a ha).1 (h₂ b hb).1 (hay.trans hby.symm)
        exact hi₁ x ha
    rw [hTc]
    exact hcl₂.preimage continuous_subtype_val
  obtain ⟨l, ⟨eT⟩⟩ := Manifold3.GromovThurston.nonempty_homeomorph_fin_prod_of_isClopen e hT
  let φ : ↥(TopManifold.boundary 3 A.carrier) → ↥T := fun a =>
    ⟨⟨j₁ a, (h₁ a a.2).2⟩, a, a.2, rfl⟩
  have hφc : Continuous φ :=
    ((continuousOn_iff_continuous_domRestrict.1 hc₁).subtype_mk _).subtype_mk _
  have hφ : Bijective φ := by
    refine ⟨fun a b hab => Subtype.ext (h.injOn₁ (h₁ a a.2).1 (h₁ b b.2).1 ?_), fun y => ?_⟩
    · exact congrArg (fun w => (w.1.1 : P.carrier)) hab
    · obtain ⟨a, ha, hay⟩ := y.2
      exact ⟨⟨a, ha⟩, Subtype.ext (Subtype.ext hay)⟩
  have : CompactSpace ↥(TopManifold.boundary 3 A.carrier) := isCompact_iff_compactSpace.1
    (isClosed_boundary_of_forall_exists_chart fun x =>
      A.isTopologicalManifold.exists_halfSpace_chart x).isCompact
  exact ⟨l, ⟨(Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ hφ) hφc).trans eT⟩⟩

/-- The summands of a connected manifold bounded by tori are connected and bounded by tori. -/
theorem isToralManifold_of_isConnectedSum {A B P : OrientedManifold.{0} 3}
    (h : TopManifold.IsConnectedSum A B P) (hP : IsToralManifold P.carrier)
    [ConnectedSpace P.carrier] :
    (IsToralManifold A.carrier ∧ ConnectedSpace A.carrier) ∧
      IsToralManifold B.carrier ∧ ConnectedSpace B.carrier := by
  have := hP.compactSpace
  obtain ⟨⟨hcA, hnA⟩, hcB, hnB⟩ := KneserMilnor.compactSpace_connectedSpace_summands h
  obtain ⟨i₁, i₂, j₁, j₂, hs⟩ := KneserMilnor.exists_isSumBy h
  exact ⟨⟨⟨hcA, A.isTopologicalManifold, hasToroidalBoundary_left hs hP.tori,
    nonempty_rOrientation A⟩, hnA⟩, ⟨hcB, B.isTopologicalManifold,
    hasToroidalBoundary_left hs.swap hP.tori, nonempty_rOrientation B⟩, hnB⟩

/-- The summands of an iterated sum are bounded by tori, and bounds for their rates add up. -/
theorem upperGrowthRate_le_sum (hsum : SumBound) (v : OrientedManifold.{0} 3 → ℝ) :
    ∀ (L : List (OrientedManifold.{0} 3)) (M : OrientedManifold.{0} 3),
      IsToralManifold M.carrier → ConnectedSpace M.carrier → L ≠ [] →
      IsIteratedConnectedSum L M →
      (∀ P ∈ L, IsToralManifold P.carrier → ConnectedSpace P.carrier →
        ∀ T : GluedTetrahedra P.carrier, T.upperGrowthRate ≤ (v P : EReal)) →
      ∀ T : GluedTetrahedra M.carrier, T.upperGrowthRate ≤ (((L.map v).sum : ℝ) : EReal)
  | [], _, _, _, h, _, _ => absurd rfl h
  | [N], M, hM, hMc, _, ⟨e, _⟩, hv => by
    refine upperGrowthRate_le_of_homeomorph e ?_
    simpa using hv N (by simp) (hM.of_homeomorph e.symm)
      (e.symm.surjective.connectedSpace e.symm.continuous)
  | N :: N' :: L, M, hM, hMc, _, ⟨K, hK, hs⟩, hv => by
    obtain ⟨⟨hN, hNc⟩, hKt, hKc⟩ := isToralManifold_of_isConnectedSum hs hM
    rw [List.map_cons, List.sum_cons]
    exact hsum N K M hN hNc hKt hKc hM hs _ _ (hv N (by simp) hN hNc)
      (upperGrowthRate_le_sum hsum v (N' :: L) K hKt hKc (by simp) hK
        fun P hP => hv P (List.mem_cons_of_mem _ hP))

/-- Cell cocycles of the summands give one of an iterated sum. -/
theorem hasCellCocycle_of_isIteratedConnectedSum (t : OrientedManifold.{0} 3 → ℝ) :
    ∀ (L : List (OrientedManifold.{0} 3)) (M : OrientedManifold.{0} 3),
      IsToralManifold M.carrier → ConnectedSpace M.carrier → L ≠ [] →
      IsIteratedConnectedSum L M →
      (∀ P ∈ L, IsToralManifold P.carrier → ConnectedSpace P.carrier →
        Superadditive.HasCellCocycle P.carrier (t P)) →
      Superadditive.HasCellCocycle M.carrier (L.map t).sum
  | [], _, _, _, h, _, _ => absurd rfl h
  | [N], M, hM, hMc, _, ⟨e, _⟩, ht => by
    have hN := hM.of_homeomorph e.symm
    have hNc : ConnectedSpace N.carrier := e.symm.surjective.connectedSpace e.symm.continuous
    have := hN.compactSpace
    have := hM.t2Space
    simpa using (ht N (by simp) hN hNc).of_homeomorph hN.manifold e
  | N :: N' :: L, M, hM, hMc, _, ⟨K, hK, hs⟩, ht => by
    obtain ⟨⟨hN, hNc⟩, hKt, hKc⟩ := isToralManifold_of_isConnectedSum hs hM
    obtain ⟨i₁, i₂, j₁, j₂, h⟩ := KneserMilnor.exists_isSumBy hs
    have := hN.compactSpace
    have := hKt.compactSpace
    have := hM.compactSpace
    rw [List.map_cons, List.sum_cons]
    exact Superadditive.hasCellCocycle_of_isSumBy h hM.oriented.some hN.oriented.some
      hKt.oriented.some (ht N (by simp) hN hNc)
      (hasCellCocycle_of_isIteratedConnectedSum t (N' :: L) K hKt hKc (by simp) hK
        fun P hP => ht P (List.mem_cons_of_mem _ hP))

/-- **Superadditivity under connected sums.**  The simplicial volumes of prime summands whose
irreducible ones split into Seifert fibred and hyperbolic pieces add up to at most the simplicial
volume of the sum. -/
theorem sum_simplicialVolume_summands_le (hdec : DecompositionExists)
    {M : OrientedManifold.{0} 3} (hM : IsToralManifold M.carrier) [hMc : ConnectedSpace M.carrier]
    {L : List (OrientedManifold.{0} 3)} (hL : L ≠ []) (hit : IsIteratedConnectedSum L M)
    (hprime : ∀ P ∈ L, TopManifold.IsPrime P)
    (μ : ROrientation ℤ 3 ↥(TopManifold.boundary 3 M.carrier)ᶜ)
    (ν : ∀ P : OrientedManifold.{0} 3, ROrientation ℤ 3 ↥(TopManifold.boundary 3 P.carrier)ᶜ) :
    (L.map fun P => simplicialVolume (ν P)).sum ≤ simplicialVolume μ := by
  have := hM.compactSpace
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set ε : ℝ := δ / (L.length + 1) with hε
  have hεpos : 0 < ε := div_pos hδ (by positivity)
  have h := Superadditive.HasCellCocycle.le_simplicialVolume
    (hasCellCocycle_of_isIteratedConnectedSum (fun P => simplicialVolume (ν P) - ε) L M hM hMc
      hL hit fun P hP hPt hPc => ?_) hM.manifold μ
  · have hsum : ∀ l : List (OrientedManifold.{0} 3),
        (l.map fun P => simplicialVolume (ν P) - ε).sum =
          (l.map fun P => simplicialVolume (ν P)).sum - l.length * ε := fun l => by
      induction l with
      | nil => simp
      | cons a l ih => simp [ih]; ring
    have hle : (L.length : ℝ) * ε ≤ δ := by
      rw [hε, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith
    rw [hsum] at h
    linarith
  have := hPt.compactSpace
  have hzero : simplicialVolume (ν P) = 0 →
      Superadditive.HasCellCocycle P.carrier (simplicialVolume (ν P) - ε) := fun h0 =>
    Superadditive.hasCellCocycle_of_nonpos hPt.manifold (by linarith)
  rcases isIrreducible_or_homeomorph_circle_prod_sphere_of_isPrime_proved P (hprime P hP) with
    hirr | ⟨⟨e⟩⟩
  · rcases Superadditive.simplicialVolume_eq_zero_or_infinite hdec hPt hirr (ν P) with h0 | ⟨x, hx⟩
    · exact hzero h0
    · exact Superadditive.hasCellCocycle_of_isIrreducible hPt hirr x hx (ν P) (sub_lt_self _ hεpos)
  · have := hPt.t2Space
    obtain ⟨F⟩ := Manifold3.nonempty_seifertFibration_circle_prod_sphere
    exact hzero ((F.map e.symm).simplicialVolume_eq_zero (ν P))

/-- **The bound for connected manifolds.** -/
theorem upperGrowthRate_le_of_connectedSpace (hcut : CutTorusBound) (hcomp : ComponentsBound)
    (hsum : SumBound) (hsph : SphereBound) (hsf : SeifertBound) {D : ℝ} (hhyp : HyperbolicBound D)
    (hdec : DecompositionExists) {M : Type} [TopologicalSpace M]
    [ConnectedSpace M] (h : IsToralManifold M)
    (μ : ROrientation ℤ 3 ↥(TopManifold.boundary 3 M)ᶜ) (T : GluedTetrahedra M) :
    T.upperGrowthRate ≤ ((max D 0 * Hyperbolic.v3 * simplicialVolume μ : ℝ) : EReal) := by
  classical
  have := h.compactSpace
  have := h.t2Space
  set C : ℝ := max D 0 * Hyperbolic.v3
  have hC0 : 0 ≤ C := mul_nonneg (le_max_right _ _) Manifold3.GromovThurston.v3_pos.le
  by_cases hS : Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
  · exact (hsph M h (Or.inl hS) T).trans
      (EReal.coe_nonneg.2 (mul_nonneg hC0 (simplicialVolume_nonneg μ)))
  obtain ⟨o⟩ := nonempty_orientation h.manifold μ
  let Mo : OrientedManifold.{0} 3 := ⟨M, h.manifold, o⟩
  have : CompactSpace Mo.carrier := h.compactSpace
  have : ConnectedSpace Mo.carrier := ‹ConnectedSpace M›
  obtain ⟨L, hL, hprime, hit⟩ := exists_isIteratedConnectedSum_isPrime_proved Mo hS
  let v : OrientedManifold.{0} 3 → ℝ := fun P => simplicialVolume (nonempty_rOrientation P).some
  refine (upperGrowthRate_le_sum hsum (fun P => C * v P) L Mo h inferInstance hL hit
    (fun P hP hPt hPc T => ?_) T).trans (EReal.coe_le_coe_iff.2 ?_)
  · have := hPt.compactSpace
    rcases isIrreducible_or_homeomorph_circle_prod_sphere_of_isPrime_proved P
      (hprime P hP).2.2.2 with hirr | hcs
    · exact upperGrowthRate_le_of_isIrreducible hcut hcomp hsf hhyp hdec hPt hirr _ T
    · exact (hsph P.carrier hPt (Or.inr hcs) T).trans
        (EReal.coe_nonneg.2 (mul_nonneg hC0 (simplicialVolume_nonneg _)))
  · rw [List.sum_map_mul_left]
    exact mul_le_mul_of_nonneg_left (sum_simplicialVolume_summands_le hdec (M := Mo) h hL hit
      (fun P hP => (hprime P hP).2.2.2) μ fun P => (nonempty_rOrientation P).some) hC0

end TuraevViro.Assembly
