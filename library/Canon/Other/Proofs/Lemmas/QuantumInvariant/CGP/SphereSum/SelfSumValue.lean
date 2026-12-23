import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.SelfColumn
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.SelfSum

/-!
# The value of a self-sum itself

A self-sum shows the diagram of vertical strands in the upper cube of the column. So its
invariant, with any class that agrees with its own away from the column and the sphere, is the
linear form of the column at the encircling by the Kirby colour of the class on the meridian of
the circle.

## Main results

* `Canon.ColouredTriple.exists_isDrawing_id_of_windowReading`
* `Canon.ColouredTriple.eq_encircled_of_columnFunctional`
-/

noncomputable section

open CategoryTheory Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon.ColouredTriple

open CircleSurgery Skein Skein.RibbonTangle UnrolledWeightModule

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [r.AtLeastTwo] {X Y : ColouredTriple r} {φ₁ φ₂ : E3 → Y.manifold.carrier}
  {e : Y.manifold.carrier → X.manifold.carrier}
  {t : List (TangleEnd (UnrolledWeightModule r))} {x : Fin t.length → ℝ} {f : ℝ → ℝ}
  {L U : SpatialFramedLink} {hap : L.IsApart U}
  {τ : Fin (L.join U hap).numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  {ψ : SphereThree → X.manifold.carrier}
  {σ : Fin (L.join U hap).numComponents → ℝ × ℂ → X.manifold.carrier} {G₀ G₁ : SpaceRibbonGraph r}
  {g₀ : Fin (L.join U hap).numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
  {B : AmbientIsotopy}

/-- Read beside the circle, a self-sum shows in the upper cube of the column the diagram of
vertical strands. -/
theorem exists_isDrawing_id_of_windowReading (hf : ContDiff ℝ ∞ f) (hf' : ∀ s, 0 < deriv f s)
    (hg : (L.join U hap).toLink.IsSurgeryGluing X.manifold.orientation τ ψ σ)
    (hR : X.IsReadBy (L.join U hap) ψ G₀ g₀)
    (hGP : (RibbonPicture.ofGraph G₀.1).map (ψ ∘ toSphereThree) = RibbonPicture.ofGraph X.graph)
    (hwin : ∀ v ∈ range boxShell, ‖v‖ ≤ 3 →
      windowMap v ∉ (L.join U hap).toLink.image ∧ ψ (toSphereThree (windowMap v)) = e (φ₁ v))
    (hmem : ∀ W' ⊆ columnBox (-2) 5,
      ∀ z ∈ L.toLink.image ∪ (G₀.1.image ∪ (boxSpace ∘ windowColumn f) '' columnBox 2 4),
        B.toFun 1 z ∈ W' ↔ z ∈ (boxSpace ∘ windowColumn f) '' W')
    (hgerm : ∀ z ∈ L.toLink.image ∪ (G₀.1.image ∪ (boxSpace ∘ windowColumn f) '' columnBox 2 4),
      z ∈ (boxSpace ∘ windowColumn f) '' columnBox (-2) 5 →
        (boxSpace ∘ windowColumn f) ∘ B.toFun 1 =ᶠ[𝓝 z] id)
    (hG₁ : RibbonPicture.ofGraph G₁.1 = (RibbonPicture.ofGraph G₀.1).map (B.toFun 1))
    (hrow : IsStraightRow (RibbonPicture.ofGraph G₁.1) t (Encircled.lane t.length) (-2) 5) :
    ∃ P, IsDrawing P (SlicedTangle.id t) ∧
      (RibbonPicture.ofGraph X.graph).restrict
          ((e ∘ φ₁ ∘ boxShell ∘ windowColumn f) '' columnBox 2 4) =
        P.map (e ∘ φ₁ ∘ boxShell ∘ windowColumn f ∘ axisAffine (fun _ => 1) !₂[0, 3, 0]) := by
  have hin : ∀ z, boxShell (windowColumn f z) ∈ range boxShell ∧
      ‖boxShell (windowColumn f z)‖ ≤ 3 := fun z =>
    ⟨⟨_, rfl⟩, (norm_boxShell_windowColumn_mem f z).2.le⟩
  have hκ : (e ∘ φ₁ ∘ boxShell ∘ windowColumn f) =
      (ψ ∘ toSphereThree) ∘ (boxSpace ∘ windowColumn f) := funext fun z => by
    show e (φ₁ (boxShell (windowColumn f z))) = ψ (toSphereThree (boxSpace (windowColumn f z)))
    rw [← windowMap_boxShell]
    exact ((hwin _ (hin z).1 (hin z).2).2).symm
  obtain ⟨P, hP, hPX⟩ := SpaceRibbonGraph.exists_isDrawing_id_column
    (K := (L.join U hap).toLink.imageᶜ) hg.injOn_comp_toSphereThree
    (fun z hz => (hg.isLocalDiffeomorphAt_comp_toSphereThree hz).mdifferentiableAt (by simp))
    ((isPositiveEmbedding_boxSpace_windowColumn hf hf').2.1.contDiff.differentiable (by simp))
    (fun z => by
      show boxSpace (windowColumn f z) ∉ (L.join U hap).toLink.image
      rw [← windowMap_boxShell]
      exact (hwin _ (hin z).1 (hin z).2).1)
    ((B.smooth_at 1).differentiable (by simp)) (fun _ hz => disjoint_right.1 hR.disjoint hz)
    (fun W hW z hz => hmem W hW z (.inr (.inl hz)))
    (fun z hz => hgerm z (.inr (.inl hz))) hG₁ hrow hGP
  refine ⟨P, hP, ?_⟩
  rw [hκ, hPX, show e ∘ φ₁ ∘ boxShell ∘ windowColumn f ∘ axisAffine (fun _ => 1) !₂[0, 3, 0] =
    (e ∘ φ₁ ∘ boxShell ∘ windowColumn f) ∘ axisAffine (fun _ => 1) !₂[0, 3, 0] from rfl, hκ]
  rfl

/-- **The value of a self-sum itself.** A linear form that gives the invariants of the triples
that differ from a self-sum only in the cube gives that of the self-sum, with any class that
agrees with its own away from the column and the sphere, at the encircling alone. -/
theorem eq_encircled_of_columnFunctional {γ : C(Circle, ↥X.graph.imageᶜ)}
    {P : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))}
    {W : (endsObject id t ⟶ endsObject id t) →ₗ[ℂ] ℂ} {N : ℂ}
    (hP : IsDrawing P (SlicedTangle.id t))
    (hPX : (RibbonPicture.ofGraph X.graph).restrict
        ((e ∘ φ₁ ∘ boxShell ∘ windowColumn f) '' columnBox 2 4) =
      P.map (e ∘ φ₁ ∘ boxShell ∘ windowColumn f ∘ axisAffine (fun _ => 1) !₂[0, 3, 0]))
    (hval : ∀ (T : EmbeddedRibbonGraph (UnrolledWeightModule r)
          (CouponColour (UnrolledWeightModule r)) (𝓡 3) X.manifold.carrier) (hT : T.numEnds = 0)
        (θ : singularHomology 1 ↥T.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (P : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)))
        (d : SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) t t)
        (a : ℂ),
        (RibbonPicture.ofGraph T).restrict ((e ∘ φ₁ ∘ boxShell ∘ windowColumn f ∘
            axisAffine (fun _ => 1) !₂[0, 3, 0]) '' modelBox)ᶜ =
          (RibbonPicture.ofGraph X.graph).restrict ((e ∘ φ₁ ∘ boxShell ∘ windowColumn f ∘
            axisAffine (fun _ => 1) !₂[0, 3, 0]) '' modelBox)ᶜ →
        (∀ (c : C(Circle, ↥X.graph.imageᶜ)) (c' : C(Circle, ↥T.imageᶜ)),
          (∀ u, (c u : X.manifold.carrier) = c' u) →
          (∀ u, (c' u : X.manifold.carrier) ∉
            (e ∘ φ₁ ∘ boxShell ∘ windowColumn f) '' columnBox 2 4 ∪
              e '' (φ₁ '' Metric.sphere 0 2)) →
          θ (loopHomologyClass c') = X.omega (loopHomologyClass c)) →
        IsDrawing P d →
        (RibbonPicture.ofGraph T).restrict
            ((e ∘ φ₁ ∘ boxShell ∘ windowColumn f) '' columnBox 2 4) =
          P.map (e ∘ φ₁ ∘ boxShell ∘ windowColumn f ∘ axisAffine (fun _ => 1) !₂[0, 3, 0]) →
        (∀ γ' : C(Circle, ↥T.imageᶜ), (∀ w, (γ' w : X.manifold.carrier) = γ w) →
          θ (loopHomologyClass γ') = QuotientAddGroup.mk a) →
        (∀ n : ℤ, a ≠ n) →
        ∀ v : ℂ, IsCGPInvariant ⟨X.manifold, T, hT, θ⟩ v →
          v = N * W ((kirbyColour r a).sum fun V z => z •
            ((SlicedTangle.encircling true t V).eval id (fun _ _ g => g) ≫
              d.eval id fun _ _ g => g)))
    {θ : singularHomology 1 ↥X.graph.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hθ : ∀ c : C(Circle, ↥X.graph.imageᶜ),
      (∀ u, (c u : X.manifold.carrier) ∉
        (e ∘ φ₁ ∘ boxShell ∘ windowColumn f) '' columnBox 2 4 ∪
          e '' (φ₁ '' Metric.sphere 0 2)) →
      θ (loopHomologyClass c) = X.omega (loopHomologyClass c))
    {a : ℂ} (ha : θ (loopHomologyClass γ) = QuotientAddGroup.mk a) (ha' : ∀ n : ℤ, a ≠ n)
    {v : ℂ} (hv : IsCGPInvariant ⟨X.manifold, X.graph, X.isClosed, θ⟩ v) :
    v = N * W ((kirbyColour r a).sum fun V z => z •
      (SlicedTangle.encircling true t V).eval id (fun _ _ g => g)) := by
  rw [hval X.graph X.isClosed θ P (SlicedTangle.id t) a rfl (fun c c' h hc => ?_) hP hPX
    (fun γ' hγ' => ?_) ha' v hv]
  · simp only [SlicedTangle.eval_id, Category.comp_id]
  · rw [show c = c' from ContinuousMap.ext fun u => Subtype.ext (h u)]
    exact hθ c' hc
  · rwa [show γ' = γ from ContinuousMap.ext fun w => Subtype.ext (hγ' w)]

end Canon.ColouredTriple

end
