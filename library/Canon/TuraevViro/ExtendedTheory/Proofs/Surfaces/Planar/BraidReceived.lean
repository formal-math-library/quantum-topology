/-
The surface of the pair of pants carried to the target of an exchange of legs.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.Proofs.MovedValue
import Canon.Lemmas.ShortProofs.TuraevViro.TwistArcs.HalfTwistArcs
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.ExchangedSurface
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.MovedSpines
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.PieceSpineMaps
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.PieceSpines

/-!
# The receiving side of the braiding

The target of an exchange of legs has a planar model with the image of the standard pair of
pants, in which the moved surface is cut along the three circles and the arcs of the braiding,
each moved to the next.  The surface of the pair of pants, carried to the target as it stands in
the plane, has the legs exchanged.  Renumbered, it has the circles and the last two arcs at the
numbers and points of the circles and the first two moved arcs, with equal spines.

## Main results

* `ShortProofs.TuraevViroExtended.exists_planarDiffeo`: planar surfaces with one image.
* `ShortProofs.TuraevViroExtended.exists_exchangeDiffeo`: the exchange as it stands in the plane.
* `ShortProofs.TuraevViroExtended.IsBraidOrdered.exists_receivedSurface`: the receiving surface,
  with the hypotheses of `TuraevViro.Surfaces.IsCutThrough.hasBandValue_of_arcs`.
-/

open Function Set BordismB TuraevViro TuraevViro.Surfaces
open ShortProofs.TuraevViroExtended.Pieces (IsRelabelling)
open scoped Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViroExtended

/-- **Planar surfaces with one image** are diffeomorphic over the plane. -/
theorem exists_planarDiffeo {M N : BordismB.ClosedOrientedManifold 1} {W X : BordismB M N}
    {ι : W.carrier → ℂ} {κ : X.carrier → ℂ} (hι : W.IsPlanarEmbedding ι)
    (hκ : X.IsPlanarEmbedding κ) (hr : range ι = range κ) :
    ∃ J : W.carrier ≃ₘ^∞⟮𝓡∂ (1 + 1), 𝓡∂ (1 + 1)⟯ X.carrier,
      W.orientation.Preserves X.orientation J ∧ ∀ x, κ (J x) = ι x := by
  have h1 : ∀ x, ι x ∈ range κ := fun x => hr ▸ mem_range_self x
  have h2 : ∀ x, κ x ∈ range ι := fun x => hr.symm ▸ mem_range_self x
  choose f hf using h1
  choose g hg using h2
  have hd := hι.isSmoothDomain
  have hd' := hκ.isSmoothDomain
  let J : W.carrier ≃ₘ^∞⟮𝓡∂ (1 + 1), 𝓡∂ (1 + 1)⟯ X.carrier :=
    ⟨⟨f, g, fun x => hι.1 ((hg _).trans (hf x)), fun x => hκ.1 ((hf _).trans (hg x))⟩,
      hd.contMDiff_of_ambient hd' contDiff_id hf, hd'.contMDiff_of_ambient hd contDiff_id hg⟩
  refine ⟨J, fun x => ?_, hf⟩
  exact Manifold.IsSmoothDomain.preservesAt_of_ambient _ (F := id) (j := J) hf (hι.preserves x)
    (hκ.preserves (J x)) (by simp [ContinuousLinearMap.det]) differentiableAt_id
    (hι.2.1.mdifferentiable (by simp) _) (hκ.2.1.mdifferentiable (by simp) _)
    (J.mdifferentiable (by simp) _)

/-- The sloping half twist carries the circles of the legs to each other as they stand. -/
theorem slopingHalfTwist_pantsCircle (j : Fin 3) (θ : ℝ) :
    slopingHalfTwist (pantsCentres (Equiv.swap 1 2 j) +
        (pantsRadii (Equiv.swap 1 2 j) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
      pantsCentres j + (pantsRadii j : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
  have hn : ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  set u : ℂ := ((1 / 12 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) with hu
  have hun : ‖u‖ = 1 / 12 := by
    rw [hu, norm_mul, hn, Complex.norm_real, mul_one, Real.norm_of_nonneg (by norm_num)]
  have hleg : ∀ c : ℂ, c = 1 / 4 ∨ c = -(1 / 4) →
      slopingHalfTwist (c + u) = -c + u := fun c hc => by
    rw [slopingHalfTwist_leg hc (by rw [hun]; norm_num), hun,
      show ((1 : ℝ) / 12) ^ 2 = 1 / 144 by norm_num, legSlope_inner, Complex.exp_pi_mul_I]
    ring
  fin_cases j
  · simp only [Equiv.swap_apply_def]
    simp [pantsCentres, pantsRadii, slopingHalfTwist_of_le (z := Complex.exp _) (by
      rw [hn]; norm_num : (7 : ℝ) / 16 ≤ ‖Complex.exp ((θ : ℂ) * Complex.I)‖), hn, waistSlope_one]
  · have e := hleg (1 / 4) (Or.inl rfl)
    simpa [pantsCentres, pantsRadii, hu, neg_div] using e
  · have e := hleg (-(1 / 4)) (Or.inr rfl)
    simpa [pantsCentres, pantsRadii, hu, neg_div] using e

variable {W X : BordismB (circle.sum circle) circle} {ι : W.carrier → ℂ} {κ : X.carrier → ℂ}

/-- **The exchange of legs as it stands in the plane.**  When `L` is the sloping half twist in
the models, the diffeomorphism which is the identity in the models keeps the outgoing circle and
exchanges the legs. -/
theorem exists_exchangeDiffeo (h : IsStandardPants W ι) (hκ : X.IsPlanarEmbedding κ)
    (hr : range κ = pantsAt (1 / 4)) {L : W.bendIn.carrier → X.bendIn.carrier}
    (hL : ∀ x, κ (L x) = slopingHalfTwist (ι x))
    (hfix : ∀ y, L (W.bendIn.outCollar (⟨0, le_rfl⟩, y)) = X.bendIn.outCollar (⟨0, le_rfl⟩, y)) :
    ∃ J : W.bendIn.carrier ≃ₘ^∞⟮𝓡∂ (1 + 1), 𝓡∂ (1 + 1)⟯ X.bendIn.carrier,
      W.bendIn.orientation.Preserves X.bendIn.orientation J ∧ (∀ x, κ (J x) = ι x) ∧
      ∀ j t, J (W.bendIn.outCollar (⟨0, le_rfl⟩, pantsLoops j t)) =
        X.bendIn.outCollar (⟨0, le_rfl⟩, pantsLoops (Equiv.swap 1 2 j) t) := by
  obtain ⟨J, hJ, hJκ⟩ := exists_planarDiffeo h.1 hκ (h.2.1.trans hr.symm)
  refine ⟨J, hJ, hJκ, fun j t => hκ.1 ?_⟩
  rw [← hfix]
  refine (hJκ _).trans (Eq.symm ((hL _).trans ?_))
  have e₁ := circleCurve_pantsLoops h j t
  have e₂ := circleCurve_pantsLoops h (Equiv.swap 1 2 j) t
  simp only [circleCurve] at e₁ e₂
  rw [e₁, e₂]
  exact slopingHalfTwist_pantsCircle j _

/-- The spine of two arcs on a surface homeomorphic to a standard pair of pants. -/
theorem isSphereSpine_received (h : IsStandardPants W ι)
    (hX : W.bendIn.carrier ≃ₜ X.bendIn.carrier) {κ₀ : Type}
    {q : κ₀ → (circle.sum (circle.sum circle).reverse).carrier} (e : κ₀ ≃ Fin 3)
    {γ : Fin 3 → ℝ → X.bendIn.carrier} {N : ℕ} (hN : 2 < N)
    {U : SurfaceTriangulation false X.bendIn q} {φ : Fin (3 * N) → Fin U.triangulation.numVertices}
    {v : Fin 3 → ℕ → Fin U.triangulation.numVertices}
    (hcut : IsCutThrough U pantsLoops γ N φ v) {en : Fin 3 → Fin 3}
    (hap : IsApart φ v (fun _ => 0) en) {A : Finset (Fin 3)} (hA : A.card = 2)
    (hen : ∀ j, j ≠ 0 → ∃ i ∈ A, en i = j) :
    IsSphereSpine U.closure.toMap (range Sum.inl) (spineEdges U φ v A) := by
  have : Finite κ₀ := Finite.of_equiv _ e.symm
  have : Fintype κ₀ := Fintype.ofFinite κ₀
  have : Nonempty κ₀ := ⟨e.symm 0⟩
  have : ConnectedSpace W.bendIn.carrier := h.connectedSpace
  have : PreconnectedSpace X.bendIn.carrier :=
    DenseRange.preconnectedSpace hX.surjective.denseRange hX.continuous
  refine hcut.isSphereSpine hap hN isCircleLoops_pantsLoops (by simpa using Nat.card_congr e)
    (j₀ := 0) (hasGenus_closure U ?_) (by rw [hA]) fun j => ?_
  · rw [Fintype.card_congr e, Fintype.card_fin,
      ← AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph hX]
    exact (eulerCharacteristic_of_isStandardPants h).trans (by norm_num)
  · rcases eq_or_ne j 0 with rfl | hj
    · exact .refl
    · obtain ⟨i, hi, rfl⟩ := hen j hj
      exact .single ⟨i, hi, Or.inl rfl⟩

variable {κ₀ : Type} {q : κ₀ → (circle.sum (circle.sum circle).reverse).carrier}
  {γ : Fin 3 → ℝ → W.bendIn.carrier} {N : ℕ} {hN : 2 < N}
  {U : SurfaceTriangulation false W.bendIn q} {φ : Fin (3 * N) → Fin U.triangulation.numVertices}
  {v : Fin 3 → ℕ → Fin U.triangulation.numVertices} {p : Fin U.triangulation.numVertices → ℂ}

/-- **The receiving surface of the braiding.**  On the target the surface moved by `L` is cut
through the moved arcs.  The surface carried by the exchange `J`, with the same simplices up to
numbering, has the moved arcs `0`, `1` as its arcs `1`, `2`; the two spines have the same labels
and points and are equal. -/
theorem IsBraidOrdered.exists_receivedSurface (hord : IsBraidOrdered p hN φ v)
    (h : IsStandardPants W ι) (hκ : X.IsPlanarEmbedding κ) (hr : range κ = pantsAt (1 / 4))
    (L : W.bendIn.carrier ≃ₘ^∞⟮𝓡∂ (1 + 1), 𝓡∂ (1 + 1)⟯ X.bendIn.carrier)
    (hLo : W.bendIn.orientation.Preserves X.bendIn.orientation L)
    (hL : ∀ x, κ (L x) = slopingHalfTwist (ι x))
    (hfix : ∀ y, L (W.bendIn.outCollar (⟨0, le_rfl⟩, y)) = X.bendIn.outCollar (⟨0, le_rfl⟩, y))
    (e : κ₀ ≃ Fin 3) (hq : ∀ x, q x = pantsLoops (e x) 0)
    (hγ : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, braidArc i t = ι (γ i t))
    (hends : ∀ i, γ i 0 = W.bendIn.outCollar (⟨0, le_rfl⟩, pantsLoops 0 0) ∧
      γ i 1 = W.bendIn.outCollar (⟨0, le_rfl⟩, pantsLoops (![2, 1, 2] i) 0))
    (hcut : IsCutThrough U pantsLoops γ N φ v) (hstr : IsStraight U.triangulation p)
    (hP : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → {a, b, c} ∈ U.triangulation.faces →
      (U.triangulation.IsPositiveOrdering W.bendIn.orientation ![a, b, c] ↔ 0 < area p a b c)) :
    ∃ (J : W.bendIn.carrier ≃ₘ^∞⟮𝓡∂ (1 + 1), 𝓡∂ (1 + 1)⟯ X.bendIn.carrier)
      (U'' : SurfaceTriangulation false X.bendIn q)
      (τ : Fin U.triangulation.numVertices ≃ Fin U''.triangulation.numVertices) (ε : κ₀ ≃ κ₀)
      (φ'' : Fin (3 * N) → Fin U''.triangulation.numVertices)
      (ρ : Fin U.triangulation.numVertices → ℕ) (ρ'' : Fin U''.triangulation.numVertices → ℕ)
      (f : Fin U.triangulation.numVertices → Fin U''.triangulation.numVertices)
      (g : U.triangulation.complex.toPreAbstractSimplicialComplex.Dart →
        U''.triangulation.complex.toPreAbstractSimplicialComplex.Dart),
      (W.bendIn.orientation.Preserves X.bendIn.orientation J ∧ (∀ x, κ (J x) = ι x) ∧
        ∀ j t, J (W.bendIn.outCollar (⟨0, le_rfl⟩, pantsLoops j t)) =
          X.bendIn.outCollar (⟨0, le_rfl⟩, pantsLoops (Equiv.swap 1 2 j) t)) ∧
      (IsRelabelling U.closure U''.closure τ ε ∧ (∀ a, e (ε a) = Equiv.swap 1 2 (e a)) ∧
        (∀ s, s.image τ ∈ U''.triangulation.faces ↔ s ∈ U.triangulation.faces) ∧
        (∀ (y : U.triangulation.complex.stdRealization)
          (y' : U''.triangulation.complex.stdRealization),
          (∀ u, (y' : Fin U''.triangulation.numVertices → ℝ) (τ u) =
            (y : Fin U.triangulation.numVertices → ℝ) u) →
          U''.triangulation.toHomeomorph y' = J (U.triangulation.toHomeomorph y)) ∧
        ∀ j a, φ'' (finProdFinEquiv (j, a)) =
          τ (φ (finProdFinEquiv (Equiv.swap 1 2 j, a)))) ∧
      IsCutThrough (movedSurface U L hLo hfix) pantsLoops (fun i => L ∘ γ i) N φ v ∧
      IsCutThrough U'' pantsLoops (fun i => J ∘ γ i) N φ'' (fun i a => τ (v i a)) ∧
      IsApart (U := movedSurface U L hLo hfix) φ v (fun _ => 0) ![2, 1, 2] ∧
      IsApart φ'' (fun i a => τ (v i a)) (fun _ => 0) ![1, 2, 1] ∧
      BijOn (fun i : Fin 3 => i + 1) ↑({0, 1} : Finset (Fin 3)) ↑({1, 2} : Finset (Fin 3)) ∧
      (∀ i ∈ ({0, 1} : Finset (Fin 3)), ∀ t ∈ Icc (0 : ℝ) 1, J (γ (i + 1) t) = L (γ i t)) ∧
      IsSphereSpine (movedSurface U L hLo hfix).closure.toMap (range Sum.inl)
        (spineEdges (movedSurface U L hLo hfix) φ v {0, 1}) ∧
      IsSphereSpine U''.closure.toMap (range Sum.inl)
        (spineEdges U'' φ'' (fun i a => τ (v i a)) {1, 2}) ∧
      (∀ j a, f (φ (finProdFinEquiv (j, a))) = φ'' (finProdFinEquiv (j, a))) ∧
      (∀ i ∈ ({0, 1} : Finset (Fin 3)), ∀ a ≤ N, f (v i a) = τ (v (i + 1) a)) ∧
      (∀ d, d.edge ∈ spineEdges U φ v {0, 1} → (g d).1 = (f d.1.1, f d.1.2)) ∧
      IsSpineMap (movedSurface U L hLo hfix).closure.toMap (range Sum.inl)
        (spineEdges (movedSurface U L hLo hfix) φ v {0, 1}) U''.closure.toMap (range Sum.inl)
        (spineEdges U'' φ'' (fun i a => τ (v i a)) {1, 2}) g ∧
      StrictMono ρ ∧ StrictMono ρ'' ∧ (∀ m, ρ'' (φ'' m) = ρ (φ m)) ∧
      ∀ i ∈ ({0, 1} : Finset (Fin 3)), ∀ a ≤ N, ρ'' (τ (v (i + 1) a)) = ρ (v i a) := by
  classical
  have hN0 : 0 < N := by omega
  set σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hap := isApart_braid h hγ hends hN0 hcut
  obtain ⟨J, hJo, hJκ, hJc⟩ := exists_exchangeDiffeo h hκ hr hL hfix
  let ε : κ₀ ≃ κ₀ := (e.trans σ).trans e.symm
  obtain ⟨T₂, τ₀, hτ₀mono, hrel₀, hfaces₀, hpt₀⟩ := exists_exchangedSurface (p' := q) U J hJo ε
    fun a => by
      rw [hq, hJc, hq (ε a), show e (ε a) = σ (e a) from e.apply_symm_apply _]
  have hcut₂ : IsCutThrough T₂ (fun j => pantsLoops (σ j)) (fun i => J ∘ γ i) N (τ₀ ∘ φ)
      (fun i a => τ₀ (v i a)) := by
    refine ⟨hτ₀mono.comp hcut.strictMono, fun j a ha => ?_,
      fun i a ha => isParametrisedEdge_of_equiv τ₀ J hfaces₀ hpt₀ (hcut.arc i a ha),
      fun s hs hx => ?_⟩
    · obtain ⟨h1, h2, h3⟩ := isParametrisedEdge_of_equiv τ₀ J hfaces₀ hpt₀ (hcut.circle j a ha)
      exact ⟨h1, h2, fun t ht hy => (h3 t ht hy).trans (hJc j _)⟩
    · have hback : ∀ t, s.image τ₀.symm = t → s = t.image τ₀ := fun t ht => by
        rw [← ht, Finset.image_image, τ₀.self_comp_symm, Finset.image_id]
      rcases hcut.full (s.image τ₀.symm) ((hfaces₀ _).1 (hback _ rfl ▸ hs)) (fun x hx' => by
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx'
          refine (hx u hu).imp (fun ⟨m, hm⟩ => ⟨m, by rw [← hm]; simp⟩) ?_
          rintro ⟨i, a, ha, rfl⟩
          exact ⟨i, a, ha, τ₀.symm_apply_apply _⟩) with h | ⟨i, a, ha, h⟩ | ⟨j, a, ha, h⟩
      · rw [Finset.card_image_of_injective _ τ₀.symm.injective] at h
        exact Or.inl h
      · exact Or.inr (Or.inl ⟨i, a, ha, by
          rw [hback _ h, Finset.image_insert, Finset.image_singleton]⟩)
      · exact Or.inr (Or.inr ⟨j, a, ha, by
          rw [hback _ h, Finset.image_insert, Finset.image_singleton]
          rfl⟩)
  have hap₂ : IsApart (τ₀ ∘ φ) (fun i a => τ₀ (v i a)) (fun _ => 0) ![2, 1, 2] :=
    ⟨fun i a h0 h ⟨m, hm⟩ => hap.notMem_range i a h0 h ⟨m, τ₀.injective hm⟩,
      fun i i' a b h0 h hb he => hap.eq_of_eq i i' a b h0 h hb (τ₀.injective he),
      fun i h => congrArg τ₀ (hap.start i h), fun i h => congrArg τ₀ (hap.finish i h)⟩
  have hcutT := hcut.movedSurface L hLo hfix
  have hapT : IsApart (U := movedSurface U L hLo hfix) φ v (fun _ => 0) ![2, 1, 2] :=
    ⟨hap.notMem_range, hap.eq_of_eq, hap.start, hap.finish⟩
  have hbij : BijOn (fun i : Fin 3 => i + 1) ↑({0, 1} : Finset (Fin 3))
      ↑({1, 2} : Finset (Fin 3)) := by
    refine ⟨fun i hi => ?_, (add_left_injective 1).injOn, fun i hi => ?_⟩ <;>
      simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hi
    · rcases hi with rfl | rfl <;> simp
    · rcases hi with rfl | rfl
      exacts [⟨0, by simp, rfl⟩, ⟨1, by simp, rfl⟩]
  obtain ⟨U'', τ₁, φ'', ρ, ρ'', hrel₁, hfaces₁, hpt₁, -, hφ'', hcut'', hap'', hρ, hρ'', hlabφ,
      hlabv⟩ := hcutT.exists_renumbered hcut₂ (st := fun _ => 0) (en := ![2, 1, 2]) hapT
    (st' := fun _ => 0) (en' := ![2, 1, 2]) hap₂ (σ := σ)
    (fun j => congrArg pantsLoops (Equiv.swap_apply_self 1 2 j)) hbij (fun i _ => rfl)
    (fun i hi => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> rfl) hN0 0
  have hrel : IsRelabelling U.closure U''.closure (τ₀.trans τ₁) ε := hrel₀.trans hrel₁
  have hφ : ∀ j a, φ'' (finProdFinEquiv (j, a)) =
      (τ₀.trans τ₁) (φ (finProdFinEquiv (σ j, a))) := fun j a => hφ'' j a
  obtain ⟨f, hfφ, hfv, -, g, hgf, hg⟩ := hord.exists_spineMap hN hcut hap hstr hP hcut hap hstr hP
    hord
  have hfaces : ∀ s, s.image (τ₀.trans τ₁) ∈ U''.triangulation.faces ↔
      s ∈ U.triangulation.faces := fun s => by
    rw [← hfaces₀, ← hfaces₁, Finset.image_image]
    rfl
  have hap3 : IsApart φ'' (fun i a => (τ₀.trans τ₁) (v i a)) (fun _ => 0) ![1, 2, 1] := by
    have e₁ : ⇑σ.symm ∘ (fun _ : Fin 3 => (0 : Fin 3)) = fun _ => 0 := funext fun _ => rfl
    have e₂ : ⇑σ.symm ∘ ![2, 1, 2] = (![1, 2, 1] : Fin 3 → Fin 3) :=
      funext fun i => by fin_cases i <;> rfl
    rw [← e₁, ← e₂]
    exact hap''
  refine ⟨J, U'', τ₀.trans τ₁, ε, φ'', ρ, ρ'', (τ₀.trans τ₁) ∘ f, hrel.mapDart ∘ g,
    ⟨hJo, hJκ, hJc⟩, ⟨hrel, fun a => e.apply_symm_apply _, hfaces, fun y y' hy => ?_, hφ⟩, hcutT,
    hcut'', hapT, hap3, hbij, fun i hi t ht => hκ.1 ?_,
    isSphereSpine_received h L.toHomeomorph e hN hcutT hapT rfl fun j hj => ?_,
    isSphereSpine_received h L.toHomeomorph e hN hcut'' hap3 rfl fun j hj => ?_,
    fun j a => ?_, fun i hi a ha => congrArg _ (hfv i hi a ha), fun d hd => ?_, ?_, hρ, hρ'',
    hlabφ, hlabv⟩
  · obtain ⟨z, hz⟩ := HQFT.StateSum.exists_extend_mem_stdRealization (T' := T₂.triangulation)
      τ₀.injective (fun s hs => (hfaces₀ s).2 hs) y
    have hv : ∀ u, z.1 (τ₀ u) = y.1 u := fun u =>
      (congrFun hz _).trans (τ₀.injective.extend_apply _ _ u)
    rw [← hpt₀ y z hv]
    refine hpt₁ z y' fun u => ?_
    obtain ⟨u, rfl⟩ := τ₀.surjective u
    exact (hy u).trans (hv u).symm
  · rw [hJκ, hL, ← hγ _ t ht, ← hγ i t ht]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    exacts [braidArc_one t, braidArc_two t]
  · fin_cases j
    exacts [absurd rfl hj, ⟨1, by simp, rfl⟩, ⟨0, by simp, rfl⟩]
  · fin_cases j
    exacts [absurd rfl hj, ⟨2, by simp, rfl⟩, ⟨1, by simp, rfl⟩]
  · exact (congrArg _ (hfφ j a)).trans (hφ j a).symm
  · exact Prod.ext (congrArg (τ₀.trans τ₁) (congrArg Prod.fst (hgf d hd)))
      (congrArg (τ₀.trans τ₁) (congrArg Prod.snd (hgf d hd)))
  · have key := isSpineMap_renumbered hrel hφ hg
    rw [show (movedSurface U L hLo hfix).closure.toMap = U.closure.toMap from toMap_copyClosure _ _]
    exact key

end ShortProofs.TuraevViroExtended
