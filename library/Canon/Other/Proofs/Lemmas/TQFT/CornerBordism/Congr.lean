import Canon.Other.Proofs.Lemmas.Manifold.Glue.Congr
import Canon.Other.Proofs.TQFT.CornerBordism.Horizontal
import Canon.Other.Proofs.TQFT.CornerBordism.Vertical

/-!
# Both compositions respect equivalence

Equivalent bordisms with corners have equivalent vertical and horizontal composites.
-/

open scoped Manifold ContDiff Topology
open Set Filter Topology Function

noncomputable section

namespace Canon.Manifold

/-- A property holding near the zero section of a compact manifold holds below some height. -/
theorem exists_height_of_eventually {A : Type*} [TopologicalSpace A] [CompactSpace A]
    {P : A × EuclideanHalfSpace 1 → Prop} (h : ∀ a, ∀ᶠ p in 𝓝 (a, 0), P p) :
    ∃ δ > 0, ∀ a s, halfLineCoord s < δ → P (a, s) := by
  obtain ⟨δ, hδ, hδP⟩ := exists_collar_subset (c := fun p : A × EuclideanHalfSpace 1 ↦ p)
    continuous_id isOpen_interior (U := interior {p | P p})
    fun a ↦ mem_interior_iff_mem_nhds.2 (h a)
  exact ⟨δ, hδ, fun a s hs ↦ interior_subset (hδP a s hs)⟩

namespace CollarGluing.FaceData

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  {H₀ : Type*} [TopologicalSpace H₀] {J₀ : ModelWithCorners ℝ E₀ H₀}
  {Y₀ : Type*} [TopologicalSpace Y₀] [ChartedSpace H₀ Y₀] [IsManifold J₀ ∞ Y₀] [CompactSpace Y₀]
  {A B : Type*} [TopologicalSpace A] [ChartedSpace (ModelProd H₀ (EuclideanHalfSpace 1)) A]
  [IsManifold (J₀.prod (𝓡∂ 1)) ∞ A] [TopologicalSpace B]
  [ChartedSpace (ModelProd H₀ (EuclideanHalfSpace 1)) B] [IsManifold (J₀.prod (𝓡∂ 1)) ∞ B]
  [CompactSpace A] [CompactSpace B]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace (ModelProd H₀ (EuclideanHalfSpace 1)) Y]
  [IsManifold (J₀.prod (𝓡∂ 1)) ∞ Y]
  {Y' : Type*} [TopologicalSpace Y'] [ChartedSpace (ModelProd H₀ (EuclideanHalfSpace 1)) Y']
  [IsManifold (J₀.prod (𝓡∂ 1)) ∞ Y']
  {M N M' N' : Type*} [TopologicalSpace M]
  [ChartedSpace (ModelProd (ModelProd H₀ (EuclideanHalfSpace 1)) (EuclideanHalfSpace 1)) M]
  [IsManifold ((J₀.prod (𝓡∂ 1)).prod (𝓡∂ 1)) ∞ M] [TopologicalSpace N]
  [ChartedSpace (ModelProd (ModelProd H₀ (EuclideanHalfSpace 1)) (EuclideanHalfSpace 1)) N]
  [IsManifold ((J₀.prod (𝓡∂ 1)).prod (𝓡∂ 1)) ∞ N] [TopologicalSpace M']
  [ChartedSpace (ModelProd (ModelProd H₀ (EuclideanHalfSpace 1)) (EuclideanHalfSpace 1)) M']
  [IsManifold ((J₀.prod (𝓡∂ 1)).prod (𝓡∂ 1)) ∞ M'] [TopologicalSpace N']
  [ChartedSpace (ModelProd (ModelProd H₀ (EuclideanHalfSpace 1)) (EuclideanHalfSpace 1)) N']
  [IsManifold ((J₀.prod (𝓡∂ 1)).prod (𝓡∂ 1)) ∞ N']
  {G₀ : CollarGluing J₀ Y₀ A B} {G : CollarGluing (J₀.prod (𝓡∂ 1)) Y M N}
  {G' : CollarGluing (J₀.prod (𝓡∂ 1)) Y' M' N'} (D : FaceData G₀ G) (D' : FaceData G₀ G')

/-- A map of glued manifolds that carries the collars of two faces into each other near the zero
sections carries the collar of the glued face into the other one near its zero section. -/
theorem exists_height_collar_eq {F : G.Space → G'.Space} {φ : M → M'} {ψ : N → N'}
    (hl : ∀ w, F (G.inl w) = G'.inl (φ w)) (hr : ∀ w, F (G.inr w) = G'.inr (ψ w))
    (h₁ : ∀ a, ∀ᶠ p in 𝓝 (a, 0), φ (D.face₁ p) = D'.face₁ p)
    (h₂ : ∀ b, ∀ᶠ p in 𝓝 (b, 0), ψ (D.face₂ p) = D'.face₂ p) :
    ∃ δ > 0, ∀ q s, halfLineCoord s < δ → F (D.collar (q, s)) = D'.collar (q, s) := by
  obtain ⟨δ₁, hδ₁, e₁⟩ := exists_height_of_eventually h₁
  obtain ⟨δ₂, hδ₂, e₂⟩ := exists_height_of_eventually h₂
  refine ⟨min (min δ₁ δ₂) (min (D.width / 8) (D'.width / 8)), lt_min (lt_min hδ₁ hδ₂)
    (lt_min (by linarith [D.width_pos]) (by linarith [D'.width_pos])), fun q s hs ↦ ?_⟩
  simp only [lt_min_iff] at hs
  rcases G₀.exists_inl_or_inr q with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · rw [D.collar_inl_of_le hs.2.1.le, D'.collar_inl_of_le hs.2.2.le, hl, e₁ a s hs.1.1]
  · rw [D.collar_inr_of_le hs.2.1.le, D'.collar_inr_of_le hs.2.2.le, hr, e₂ b s hs.1.2]

/-- The same, as germs along the zero section. -/
theorem eventually_collar_eq {F : G.Space → G'.Space} {φ : M → M'} {ψ : N → N'}
    (hl : ∀ w, F (G.inl w) = G'.inl (φ w)) (hr : ∀ w, F (G.inr w) = G'.inr (ψ w))
    (h₁ : ∀ a, ∀ᶠ p in 𝓝 (a, 0), φ (D.face₁ p) = D'.face₁ p)
    (h₂ : ∀ b, ∀ᶠ p in 𝓝 (b, 0), ψ (D.face₂ p) = D'.face₂ p) (q : G₀.Space) :
    F ∘ D.collar =ᶠ[𝓝 (q, 0)] D'.collar := by
  obtain ⟨δ, hδ, e⟩ := D.exists_height_collar_eq D' hl hr h₁ h₂
  have hopen : IsOpen {p : G₀.Space × EuclideanHalfSpace 1 | halfLineCoord p.2 < δ} :=
    isOpen_lt (continuous_halfLineCoord.comp continuous_snd) continuous_const
  filter_upwards [hopen.mem_nhds (show halfLineCoord (0 : EuclideanHalfSpace 1) < δ by
    rwa [halfLineCoord_zero])] with p hp
  exact e p.1 p.2 hp

end CollarGluing.FaceData

end Canon.Manifold

namespace Canon.CornerBordism

open Canon.Manifold

variable {d : ℕ} {X Y Z : ClosedOrientedManifold d}

/-- Vertical composition respects equivalence. -/
theorem vcomp_congr {W W' W'' : Bordism X Y} {M M' : CornerBordism W W'}
    {N N' : CornerBordism W' W''} (hM : IsEquivalent M M') (hN : IsEquivalent N N') :
    IsEquivalent (M.vcomp N) (M'.vcomp N') := by
  obtain ⟨φ, hφ, hb, ht, hi, ho⟩ := hM
  obtain ⟨ψ, hψ, hb', ht', hi', ho'⟩ := hN
  let F := CollarGluing.congr (G := M.vgluing N) (G' := M'.vgluing N') ht hb'
  have hd : ∀ {T : ClosedOrientedManifold d}
      {D : CollarGluing.FaceData T.doubleGluing (M.vgluing N)}
      {D' : CollarGluing.FaceData T.doubleGluing (M'.vgluing N')},
      (∀ a, ∀ᶠ p in 𝓝 (a, 0), φ (D.face₁ p) = D'.face₁ p) →
      (∀ a, ∀ᶠ p in 𝓝 (a, 0), ψ (D.face₂ p) = D'.face₂ p) → ∀ a : T.carrier × Icc (0 : ℝ) 1,
        F ∘ (D.collar ∘ Prod.map T.cylinderDouble id) =ᶠ[𝓝 (a, 0)]
          D'.collar ∘ Prod.map T.cylinderDouble id := fun {T D D'} h₁ h₂ a ↦
    ((T.cylinderDouble.continuous.prodMap continuous_id).tendsto' (a, (0 : EuclideanHalfSpace 1))
      (T.cylinderDouble a, 0) rfl).eventually
      (D.eventually_collar_eq D' (fun _ ↦ rfl) (fun _ ↦ rfl) h₁ h₂ (T.cylinderDouble a))
  exact ⟨F, Manifold.CollarGluing.isOrientationPreserving_congr
      (hc₁ := M.isOrientationPreserving_vgluing₁ N) (hc₂ := M.isOrientationReversing_vgluing₂ N)
      (hc₁' := M'.isOrientationPreserving_vgluing₁ N')
      (hc₂' := M'.isOrientationReversing_vgluing₂ N') ht hb' hφ hψ,
    fun w ↦ (hb w).mono fun p hp ↦ congrArg (M'.vgluing N').inl hp,
    fun w ↦ (ht' w).mono fun p hp ↦ congrArg (M'.vgluing N').inr hp,
    hd (D := inFace M N) (D' := inFace M' N') hi hi',
    hd (D := outFace M N) (D' := outFace M' N') ho ho'⟩

/-- Horizontal composition respects equivalence. -/
theorem hcomp_congr {W W' : Bordism X Y} {V V' : Bordism Y Z} {M M' : CornerBordism W W'}
    {N N' : CornerBordism V V'} (hM : IsEquivalent M M') (hN : IsEquivalent N N') :
    IsEquivalent (M.hcomp N) (M'.hcomp N') := by
  obtain ⟨φ, hφ, hb, ht, hi, ho⟩ := hM
  obtain ⟨ψ, hψ, hb', ht', hi', ho'⟩ := hN
  exact ⟨CollarGluing.congr (G := M.hgluing N) (G' := M'.hgluing N') ho hi',
    Manifold.CollarGluing.isOrientationPreserving_congr
      (hc₁ := M.isOrientationPreserving_outSide) (hc₂ := N.isOrientationReversing_inSide)
      (hc₁' := M'.isOrientationPreserving_outSide) (hc₂' := N'.isOrientationReversing_inSide)
      ho hi' hφ hψ,
    (botFace M N).eventually_collar_eq (botFace M' N') (fun _ ↦ rfl) (fun _ ↦ rfl) hb hb',
    (topFace M N).eventually_collar_eq (topFace M' N') (fun _ ↦ rfl) (fun _ ↦ rfl) ht ht',
    fun x ↦ (hi x).mono fun p hp ↦ congrArg (M'.hgluing N').inl hp,
    fun y ↦ (ho' y).mono fun p hp ↦ congrArg (M'.hgluing N').inr hp⟩

end Canon.CornerBordism
