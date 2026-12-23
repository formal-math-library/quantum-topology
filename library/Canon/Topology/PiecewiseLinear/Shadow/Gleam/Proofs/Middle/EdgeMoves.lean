/-
Moves that make the block of a triangle extend.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Middle.LowMove
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Middle.TurningMove

/-!
# Moves along disc edges

An iterate of the twist of a disc edge, or of its inverse, makes a low extension extend over the
block of the first triangle and changes it only at the two triangles on the edge.  If that iterate
does not turn by itself, there was nothing to repair.

## Main results

* `HandleCalculus.exists_lowMove_rimTurning_eq_zero`: the iterate.
* `HandleCalculus.exists_blockExtends_move`: **the move.**
-/

noncomputable section

open Set Function Geometry Geometry.SimplicialComplex Canon Canon.Ends
open Canon.GluingSpines (chainSet restrict fullSet IsVertexIso)

namespace HandleCalculus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [DecidableEq F]
  {K : SimplicialComplex ℝ E} {K' : SimplicialComplex ℝ F} {c c₁ : Finset E → E}
  {c' c₁' : Finset F → F} {hc : IsCentreMap K c} {hc' : IsCentreMap K' c'}
  {ω : K.Orientation 4} {ω' : K'.Orientation 4} {X : Set E} {X' : Set F} {f : E → F}
  (hK : K.IsCombinatorialManifoldWithBoundary 4) (hK' : K'.IsCombinatorialManifoldWithBoundary 4)
  (hX : IsFlatSimpleSubpolyhedron X K.space) (hX' : IsFlatSimpleSubpolyhedron X' K'.space)
  (hfull : fullSet K X = X) (hfull' : fullSet K' X' = X')
  (hiso : IsVertexIso f (restrict K X) (restrict K' X')) (hf : IsPiecewiseAffineBijOn f X X')
  (haff : ∀ s ∈ (restrict K X).faces, ∃ g : E →ᴬ[ℝ] F, EqOn f g (convexHull ℝ (s : Set E)))
  (hcc : ∀ s ∈ (restrict K X).faces, c' (s.image f) = f (c s))
  (hc₁ : IsCentreMap (derived K c hc) c₁) (hc₁' : IsCentreMap (derived K' c' hc') c₁')
  (hcent : ∀ r ∈ (restrict (derived K c hc) X).faces, c₁' (r.image f) = f (c₁ r))
  {H : E → F} (hH : IsLowExtension hc hc' c₁ c₁' ω ω' X f H)
  {e σ σ' : Finset E} (he : e ∈ (restrict K X).faces) (hec : e.card = 2)
  (hσ : σ ∈ (restrict K X).faces) (hσc : σ.card = 3) (hσ' : σ' ∈ (restrict K X).faces)
  (hσ'c : σ'.card = 3) (hne : σ ≠ σ') (heσ : e ⊆ σ) (heσ' : e ⊆ σ')
  (honly : ∀ τ ∈ (restrict K X).faces, τ.card = 3 → e ⊆ τ → τ = σ ∨ τ = σ')
include hK hK' hX hX' hfull hfull' hiso hf haff hcc hc₁ hc₁' hcent hH he hec hσ hσc hσ' hσ'c hne
  heσ heσ' honly

/-- **The iterate.**  A low move at the edge, keeping the fibres in the first triangle, kills the
turning there; if it does not turn by itself, the turning was zero. -/
theorem exists_lowMove_rimTurning_eq_zero {γ : ℝ → E} (hγ : MarkedSphere.IsLoopParam γ
      (chainSet (derived K c hc) c₁ (lowChains K c σ \ {{c σ}})))
    {p : E} (hp : p ∈ chainSet (derived K c hc) c₁ (upChains K c σ \ {{c σ}})) {ν : F → ℂ}
    (hν : ContinuousOn ν (chainSet (derived K' c' hc') c₁' (upChains K' c' (σ.image f))))
    (hνi : InjOn ν (chainSet (derived K' c' hc') c₁' (upChains K' c' (σ.image f))))
    (hν0 : ν (c' (σ.image f)) = 0) {ν₀ : E → ℂ}
    (hν₀ : ContinuousOn ν₀ (chainSet (derived K c hc) c₁ (upChains K c σ)))
    (hν₀i : InjOn ν₀ (chainSet (derived K c hc) c₁ (upChains K c σ))) (hν₀0 : ν₀ (c σ) = 0) :
    ∃ R₂ : E → E, IsLowMove hc c₁ ω X e R₂ ∧
      (∀ x ∈ dualCell (derived K c hc) c₁ {c σ, c e},
        (splitMap σ hc₁ (R₂ x)).1 = (splitMap σ hc₁ x).1) ∧
      rimTurning hc₁ hc₁' σ (σ.image f) ν (H ∘ R₂) γ p = 0 ∧
      (rimTurning hc₁ hc₁ σ σ ν₀ R₂ γ p = 0 →
        rimTurning hc₁ hc₁' σ (σ.image f) ν H γ p = 0) := by
  obtain ⟨R, R', hR, hR', hinv, hfib, hturn⟩ := exists_lowTwist (ω := ω) hK hX hfull hc₁ he hec hσ
    hσc hσ' hσ'c hne heσ heσ' honly
  obtain ⟨hσim, hσX'⟩ := hiso.image_mem hσ
  have hKc : ∀ s ∈ K.faces, s.card ≤ 5 := fun s hs ↦
    card_le_of_isCombinatorialManifoldWithBoundary (m := 3) hK hs
  have hσ3' : (σ.image f).card = 3 := (hiso.card_image hσ).trans hσc
  have hmax : ∀ τ ∈ K.faces, σ ⊆ τ → (τ : Set E) ⊆ X → τ = σ := fun τ hτ hστ hτX ↦
    (Finset.eq_of_subset_of_card_le hστ
      (by have := card_le_three_of_subset hfull hX.1 hτ hτX; omega)).symm
  have hmax' : ∀ τ ∈ K'.faces, σ.image f ⊆ τ → (τ : Set F) ⊆ X' → τ = σ.image f :=
    fun τ hτ hστ hτX ↦ (Finset.eq_of_subset_of_card_le hστ
      (by have := card_le_three_of_subset hfull' hX'.1 hτ hτX; omega)).symm
  obtain ⟨v, w, -, hev⟩ := Finset.card_eq_two.1 hec
  have hp' : p ∈ chainSet (derived K c hc) c₁ (upChains K c σ) := chainSet_mono sdiff_subset hp
  have hpc : p ≠ c σ := fun h ↦ by
    have hs : ({c σ} : Finset E) ∈ (derived K c hc).faces :=
      singleton_mem_derived.2 ⟨σ, hσ.1, rfl⟩
    rw [h, ← hc₁.apply_singleton hs, centre_mem_chainSet_iff hc₁ hs] at hp
    exact hp.2 (by rw [hc₁.apply_singleton hs]; rfl)
  have hU : ∀ τ ∈ K.faces, τ ⊂ σ → dualCell (derived K c hc) c₁ {c σ, c τ} ⊆ lowUnion hc c₁ X :=
    fun τ hτ hτσ ↦ junction_subset_lowUnion hσ hσc hτ hτσ
  have hmoves : ∀ T ∈ ({R, R'} : Set (E → E)), ContinuousOn T (lowUnion hc c₁ X) ∧
      MapsTo T (lowUnion hc c₁ X) (lowUnion hc c₁ X) ∧ InjOn T (lowUnion hc c₁ X) ∧
      ∀ τ ∈ K.faces, τ ⊂ σ →
        MapsTo T (dualCell (derived K c hc) c₁ {c σ, c τ})
          (dualCell (derived K c hc) c₁ {c σ, c τ}) ∧
        (∀ x ∈ dualCell (derived K c hc) c₁ {c σ, c τ}, T x ∈ X ↔ x ∈ X) ∧
        (τ ≠ e → EqOn T id (dualCell (derived K c hc) c₁ {c σ, c τ})) := by
    intro T hT
    have hT' : IsLowMove hc c₁ ω X e T := by rcases hT with rfl | rfl <;> assumption
    refine ⟨hT'.bijOn.isPiecewiseAffineOn.1, hT'.bijOn.bijOn.mapsTo, hT'.bijOn.bijOn.injOn,
      fun τ hτ hτσ ↦ ⟨?_, fun x hx ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩,
        hT'.fix_junction hσ hσc hτ hτσ⟩⟩
    · have himg := hT'.image τ ⟨hτ, (Finset.coe_subset.2 hτσ.subset).trans hσ.2⟩ σ hσ
        (by have := Finset.card_lt_card hτσ; omega) hσc hτσ.subset
      rw [Finset.pair_comm] at himg
      exact fun x hx ↦ himg.subset (mem_image_of_mem T hx)
    · have hxU := hU τ hτ hτσ hx
      have h' := hT'.bijOn.bijOn.mapsTo hxU
      rwa [← hT'.bijOn.bijOn.injOn h' hxU (hT'.eqOn ⟨h, h'⟩)]
    · rw [hT'.eqOn ⟨h, hU τ hτ hτσ hx⟩]
      exact h
  have hfib' : ∀ x ∈ dualCell (derived K c hc) c₁ {c σ, c e},
      (splitMap σ hc₁ (R x)).1 = (splitMap σ hc₁ x).1 := hfib R (by simp)
  have hspec := fun τ (hτ : τ ∈ K.faces) (hτσ : τ ⊂ σ) ↦ hH.junction_spec hc₁ hc₁' hfull hfull'
    hiso hf.bijOn.mapsTo haff hcc hcent hσ hσc hτ hτσ
  obtain ⟨δ, hδ, hsteps⟩ := exists_rimTurning_iterate hK.1 hK'.1 hc₁ hc₁' hfull hfull' hσ.1 hσc
    hσ.2 hσim hσX' (hf.bijOn.injOn.mono hσ.2) hmax hmax' hec heσ hev hγ hp' hpc hν hνi hν0 hU
    hmoves hfib' (fun τ hτ hτσ x hx ↦ hinv.1 (hU τ hτ hτσ hx)) hturn
    hH.bijOn.isPiecewiseAffineOn.1 hH.bijOn.bijOn.injOn
    (fun τ hτ hτσ x hx ↦ (hspec τ hτ hτσ).1.subset (mem_image_of_mem H hx))
    (fun τ hτ hτσ ↦ (hspec τ hτ hτσ).2)
  -- the identity in the place of the low extension
  have hid := exists_rimTurning_iterate (f := id) (X' := X) hK.1 hK.1 hc₁ hc₁ hfull hfull hσ.1 hσc
    hσ.2 (by rw [Finset.image_id]; exact hσ.1) (by rw [Finset.image_id]; exact hσ.2)
    (injOn_id _) hmax (by rw [Finset.image_id]; exact hmax) hec heσ hev hγ hp' hpc
    (ν' := ν₀) (by rw [Finset.image_id]; exact hν₀) (by rw [Finset.image_id]; exact hν₀i)
    (by rw [Finset.image_id]; exact hν₀0) hU hmoves hfib'
    (fun τ hτ hτσ x hx ↦ hinv.1 (hU τ hτ hτσ hx)) hturn (H := id) continuousOn_id (injOn_id _)
    (fun τ _ _ x hx ↦ by rw [Finset.image_id, Finset.image_id]; exact hx) (fun _ _ _ _ _ ↦ Iff.rfl)
  simp only [Finset.image_id, id_comp] at hid
  obtain ⟨δ₀, hδ₀, hsteps₀⟩ := hid
  have hzero : rimTurning hc₁ hc₁ σ σ ν₀ id γ p = 0 := by
    have hne0 : ν₀ p ≠ 0 := fun h ↦ hpc (hν₀i hp' (chainSet_mono (sep_subset _ _)
      ((chainSet_upChains_of_maximal hσ.1 hc₁ hσ.2 hmax).symm.subset rfl)) (h.trans hν₀0.symm))
    refine Complex.logTurns_eq (n := 0) ?_
    rw [show (fun t : unitInterval ↦ rimValue hc₁ hc₁ σ σ ν₀ id (γ t, p)) = fun _ ↦ ν₀ p from
      funext fun t ↦ ?_, Complex.logChange_const hne0, Int.cast_zero, zero_mul]
    obtain ⟨τ, hτ, hτσ, hγτ⟩ := exists_face_of_mem_lowRim hc₁ hσ.1
      (hγ.image ▸ mem_image_of_mem γ t.2 :
        γ t ∈ chainSet (derived K c hc) c₁ (lowChains K c σ \ {{c σ}}))
    simp only [rimValue, id]
    rw [(invFunOn_mem_junction hc₁ hσ.1 hτ hτσ.subset hγτ hp').2]
  set n := rimTurning hc₁ hc₁' σ (σ.image f) ν H γ p
  have hfibiter : ∀ T ∈ ({R, R'} : Set (E → E)), ∀ (k : ℕ),
      ∀ x ∈ dualCell (derived K c hc) c₁ {c σ, c e},
        (splitMap σ hc₁ (T^[k] x)).1 = (splitMap σ hc₁ x).1 := by
    intro T hT k
    induction k with
    | zero => exact fun _ _ ↦ rfl
    | succ k ih =>
      intro x hx
      rw [iterate_succ_apply, ih _ (((hmoves T hT).2.2.2 e he.1
        (heσ.ssubset_of_ne fun h ↦ by rw [h] at hec; omega)).1 hx), hfib T hT x hx]
  have hback : ∀ δ' : ℤ, δ' = 1 ∨ δ' = -1 → (n.natAbs : ℤ) * δ' = 0 → n = 0 := fun δ' hδ' h ↦ by
    rcases hδ' with rfl | rfl <;> omega
  rcases exists_eq_zero_of_iterate (w := fun T : E → E ↦
      rimTurning hc₁ hc₁' σ (σ.image f) ν (H ∘ T) γ p) (u := fun k ↦ R^[k]) (u' := fun k ↦ R'^[k])
      (n := n) hδ (fun k ↦ (hsteps k).1) (fun k ↦ (hsteps k).2) with h | h
  · refine ⟨R^[n.natAbs], hR.iterate hK.1 hKc hc₁ _, hfibiter R (by simp) _, h, fun h₀ ↦ ?_⟩
    rw [(hsteps₀ _).1, hzero, zero_add] at h₀
    exact hback δ₀ hδ₀ h₀
  · refine ⟨R'^[n.natAbs], hR'.iterate hK.1 hKc hc₁ _, hfibiter R' (by simp) _, h, fun h₀ ↦ ?_⟩
    rw [(hsteps₀ _).2, hzero, zero_sub, neg_eq_zero] at h₀
    exact hback δ₀ hδ₀ h₀

/-- **The move.**  Some low extension extends over the block of the first triangle and over every
block off the edge over which the given one extends. -/
theorem exists_blockExtends_move :
    ∃ H' : E → F, IsLowExtension hc hc' c₁ c₁' ω ω' X f H' ∧
      BlockExtends hc hc' c₁ c₁' X f σ H' ∧
      ∀ τ ∈ (restrict K X).faces, τ.card = 3 → ¬ e ⊆ τ →
        BlockExtends hc hc' c₁ c₁' X f τ H → BlockExtends hc hc' c₁ c₁' X f τ H' := by
  obtain ⟨γ, p, ν, hγ, hp, hν, hνi, hν0⟩ := exists_rimData hK hK' hX hX' hiso hc₁ hc₁' hσ hσc
  obtain ⟨-, -, ν₀, -, -, hν₀, hν₀i, hν₀0⟩ := exists_rimData (f := id) hK hK hX hX
    (⟨injOn_id _, by simp⟩ : IsVertexIso id (restrict K X) (restrict K X)) hc₁ hc₁ hσ hσc
  rw [Finset.image_id] at hν₀ hν₀i hν₀0
  obtain ⟨R₂, hR₂, -, hzero, -⟩ := exists_lowMove_rimTurning_eq_zero hK hK' hX hX' hfull hfull'
    hiso hf haff hcc hc₁ hc₁' hcent hH he hec hσ hσc hσ' hσ'c hne heσ heσ' honly hγ hp hν hνi hν0
    hν₀ hν₀i hν₀0
  have hH' := hH.comp_move hR₂ hK.1
    (fun s hs ↦ card_le_of_isCombinatorialManifoldWithBoundary (m := 3) hK hs) hc₁
  refine ⟨H ∘ R₂, hH', blockExtends_of_rimTurning_eq_zero hH' hK hK' hX hX' hfull hfull' hiso hf
    haff hcc hc₁ hc₁' hcent hσ hσc hγ hp hν hνi hν0 hzero, fun τ hτ hτc hτe h ↦ ?_⟩
  obtain ⟨H₂, hH₂, hH₂f, hH₂H⟩ := h
  refine ⟨H₂, hH₂, hH₂f, fun ρ hρ hρc hρτ x hx ↦ ?_⟩
  have hρe : ρ ≠ e := fun h ↦ hτe (h ▸ hρτ)
  rw [comp_apply, hR₂.fix ρ hρ hρc hρe (dualCell_anti (by simp) hx)]
  exact hH₂H ρ hρ hρc hρτ hx

end HandleCalculus
