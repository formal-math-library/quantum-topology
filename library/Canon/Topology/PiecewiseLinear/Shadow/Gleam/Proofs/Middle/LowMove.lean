/-
The twist moves of disc edges on the union of the low blocks.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.ShadowBlocks.EdgeMove
import Canon.Bridge.Proofs.PiecewiseLinear.ShadowBlocks.EdgeCones
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Middle.LowExtension
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Reconstruction.Gluing
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Reconstruction.NhdGluing
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Setting.Dichotomy

/-!
# Low moves

A low move at an edge is a self-bijection of the union of the blocks of vertices and edges, fixed
on the shadow and outside the block of the edge, that keeps each shared cell.  Low moves compose
and turn low extensions into low extensions; the twist across a disc edge gives one with its
inverse.

## Main definitions

* `HandleCalculus.IsLowMove`.

## Main results

* `HandleCalculus.IsLowExtension.comp_move`: low extensions after low moves.
* `HandleCalculus.exists_lowTwist`: the twist of a disc edge and its inverse.
-/

noncomputable section

open Set Function Geometry Geometry.SimplicialComplex Canon Canon.Ends
open Canon.GluingSpines (chainSet restrict fullSet IsVertexIso isCompactPolyhedron_iUnion)
open scoped Real

namespace HandleCalculus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [DecidableEq F]
  {K : SimplicialComplex ℝ E} {K' : SimplicialComplex ℝ F} {c : Finset E → E}
  {c' : Finset F → F}

/-- A self-bijection of the low union that is a move at the edge `e`. -/
structure IsLowMove (hc : IsCentreMap K c) (c₁ : Finset E → E) (ω : K.Orientation 4) (X : Set E)
    (e : Finset E) (R : E → E) : Prop where
  /-- It is a piecewise affine bijection of the low union. -/
  bijOn : IsPiecewiseAffineBijOn R (lowUnion hc c₁ X) (lowUnion hc c₁ X)
  /-- It keeps orientations. -/
  sign : HasSign ω ω R (lowUnion hc c₁ X) 1
  /-- It is fixed on the shadow. -/
  eqOn : EqOn R id (X ∩ lowUnion hc c₁ X)
  /-- It is fixed on the other blocks. -/
  fix : ∀ ρ ∈ (restrict K X).faces, ρ.card ≤ 2 → ρ ≠ e →
    EqOn R id (dualCell (derived K c hc) c₁ {c ρ})
  /-- It carries the block of the edge onto itself. -/
  block : R '' dualCell (derived K c hc) c₁ {c e} = dualCell (derived K c hc) c₁ {c e}
  /-- It carries the cells shared with the blocks of triangles onto themselves. -/
  image : ∀ ρ ∈ (restrict K X).faces, ∀ σ ∈ (restrict K X).faces, ρ.card ≤ 2 → σ.card = 3 →
    ρ ⊆ σ → R '' dualCell (derived K c hc) c₁ {c ρ, c σ} = dualCell (derived K c hc) c₁ {c ρ, c σ}

variable {hc : IsCentreMap K c} {hc' : IsCentreMap K' c'} {c₁ : Finset E → E}
  {c₁' : Finset F → F} {ω : K.Orientation 4} {ω' : K'.Orientation 4} {X : Set E} {f : E → F}
  {e σ : Finset E} {R S : E → E} {H : E → F}

omit [FiniteDimensional ℝ E] in
/-- A low move is fixed on the cells of the triangle off the edge. -/
theorem IsLowMove.fix_junction (h : IsLowMove hc c₁ ω X e R) (hσ : σ ∈ (restrict K X).faces)
    (hσ3 : σ.card = 3) {τ : Finset E} (hτ : τ ∈ K.faces) (hτσ : τ ⊂ σ) (hne : τ ≠ e) :
    EqOn R id (dualCell (derived K c hc) c₁ {c σ, c τ}) :=
  (h.fix τ ⟨hτ, (Finset.coe_subset.2 hτσ.subset).trans hσ.2⟩
    (by have := Finset.card_lt_card hτσ; omega) hne).mono (dualCell_anti (by simp))

/-- The low union is a compact polyhedron inside the manifold. -/
theorem isCompactPolyhedron_lowUnion (hK : K.faces.Finite)
    (hc₁ : IsCentreMap (derived K c hc) c₁) :
    IsCompactPolyhedron (lowUnion hc c₁ X) ∧ lowUnion hc c₁ X ⊆ K.space := by
  have : Finite {τ ∈ (restrict K X).faces | τ.card ≤ 2} :=
    (hK.subset fun _ h ↦ h.1.1).to_subtype
  refine ⟨?_, iUnion₂_subset fun τ _ ↦ (dualCell_subset_space hc₁).trans
    (isSubdivision_derived hc).space_eq.subset⟩
  rw [lowUnion, biUnion_eq_iUnion]
  exact isCompactPolyhedron_iUnion fun τ ↦ isCompactPolyhedron_dualCell (finite_derived hK)

omit [FiniteDimensional ℝ E] in
/-- The identity is a low move. -/
theorem isLowMove_id : IsLowMove hc c₁ ω X e id where
  bijOn := ⟨isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ E) _, bijOn_id _⟩
  sign := hasSign_id ω _
  eqOn := eqOn_refl _ _
  fix _ _ _ _ := eqOn_refl _ _
  block := image_id _
  image _ _ _ _ _ _ _ := image_id _

/-- Low moves compose. -/
theorem IsLowMove.comp (hK : K.faces.Finite) (hKc : ∀ s ∈ K.faces, s.card ≤ 5)
    (hc₁ : IsCentreMap (derived K c hc) c₁) (hR : IsLowMove hc c₁ ω X e R)
    (hS : IsLowMove hc c₁ ω X e S) : IsLowMove hc c₁ ω X e (R ∘ S) where
  bijOn := hR.bijOn.comp hS.bijOn
  sign := by
    obtain ⟨⟨P, hP, hPs⟩, hU⟩ := isCompactPolyhedron_lowUnion (X := X) hK hc₁
    have := HasSign.comp_bijOn (m := 3) hK hK hKc hKc hP hP (hPs.subset.trans hU)
      (hPs.subset.trans hU) (g := S) (h := R) (by rw [hPs]; exact hS.bijOn)
      (by rw [hPs]; exact hR.bijOn.isPiecewiseAffineOn) (by rw [hPs]; exact hS.sign)
      (by rw [hPs]; exact hR.sign)
    rwa [hPs, one_mul] at this
  eqOn x hx := by
    rw [comp_apply, hS.eqOn hx]
    exact hR.eqOn hx
  fix ρ hρ hρc hne x hx := by
    rw [comp_apply, hS.fix ρ hρ hρc hne hx]
    exact hR.fix ρ hρ hρc hne hx
  block := by rw [image_comp, hS.block, hR.block]
  image ρ hρ σ hσ hρc hσc h := by
    rw [image_comp, hS.image ρ hρ σ hσ hρc hσc h, hR.image ρ hρ σ hσ hρc hσc h]

/-- Iterates of low moves are low moves. -/
theorem IsLowMove.iterate (hK : K.faces.Finite) (hKc : ∀ s ∈ K.faces, s.card ≤ 5)
    (hc₁ : IsCentreMap (derived K c hc) c₁) (hR : IsLowMove hc c₁ ω X e R) (k : ℕ) :
    IsLowMove hc c₁ ω X e R^[k] := by
  induction k with
  | zero => exact isLowMove_id
  | succ k ih =>
    rw [iterate_succ]
    exact ih.comp hK hKc hc₁ hR

/-- A low extension after a low move is one. -/
theorem IsLowExtension.comp_move (h : IsLowExtension hc hc' c₁ c₁' ω ω' X f H)
    (hR : IsLowMove hc c₁ ω X e R) (hK : K.faces.Finite)
    (hKc : ∀ s ∈ K.faces, s.card ≤ 5)
    (hc₁ : IsCentreMap (derived K c hc) c₁) :
    IsLowExtension hc hc' c₁ c₁' ω ω' X f (H ∘ R) where
  bijOn := h.bijOn.comp hR.bijOn
  eqOn x hx := by
    rw [comp_apply, hR.eqOn hx]
    exact h.eqOn hx
  sign := by
    obtain ⟨⟨P, hP, hPs⟩, hU⟩ := isCompactPolyhedron_lowUnion (X := X) hK hc₁
    have := HasSign.comp_bijOn (m := 3) hK hK hKc hKc hP hP (hPs.subset.trans hU)
      (hPs.subset.trans hU) (g := R) (h := H) (by rw [hPs]; exact hR.bijOn)
      (by rw [hPs]; exact h.bijOn.isPiecewiseAffineOn) (by rw [hPs]; exact hR.sign)
      (by rw [hPs]; exact h.sign)
    rwa [hPs, one_mul] at this
  block ρ hρ hρc := by
    rw [image_comp]
    rcases eq_or_ne ρ e with rfl | hne
    · rw [hR.block, h.block ρ hρ hρc]
    · rw [(hR.fix ρ hρ hρc hne).image_eq, image_id, h.block ρ hρ hρc]
  image ρ hρ σ hσ hρc hσc hρσ := by
    rw [image_comp, hR.image ρ hρ σ hσ hρc hσc hρσ, h.image ρ hρ σ hσ hρc hσc hρσ]

/-- **The twist and its inverse.**  Across an edge in just two triangles the twist extends to a
low move with an inverse low move, keeping the fibres over the arc in the first triangle. -/
theorem exists_lowTwist (hK : K.IsCombinatorialManifoldWithBoundary 4)
    (hX : IsFlatSimpleSubpolyhedron X K.space) (hfull : fullSet K X = X)
    (hc₁ : IsCentreMap (derived K c hc) c₁) {σ' : Finset E}
    (he : e ∈ (restrict K X).faces) (hec : e.card = 2)
    (hσ : σ ∈ (restrict K X).faces) (hσc : σ.card = 3) (hσ' : σ' ∈ (restrict K X).faces)
    (hσ'c : σ'.card = 3) (hne : σ ≠ σ') (heσ : e ⊆ σ) (heσ' : e ⊆ σ')
    (honly : ∀ τ ∈ (restrict K X).faces, τ.card = 3 → e ⊆ τ → τ = σ ∨ τ = σ') :
    ∃ R R' : E → E, IsLowMove hc c₁ ω X e R ∧ IsLowMove hc c₁ ω X e R' ∧
      InvOn R' R (lowUnion hc c₁ X) (lowUnion hc c₁ X) ∧
      (∀ T ∈ ({R, R'} : Set (E → E)), ∀ x ∈ dualCell (derived K c hc) c₁ {c σ, c e},
        (splitMap σ hc₁ (T x)).1 = (splitMap σ hc₁ x).1) ∧
      ∀ γ : ℝ → E, ContinuousOn γ (Icc 0 1) →
        BijOn γ (Icc 0 1) (chainSet (derived K c hc) c₁ {a ∈ lowChains K c σ | c e ∈ a}) →
      ∀ p ∈ chainSet (derived K c hc) c₁ (upChains K c σ), p ≠ c σ →
      ∀ x : unitInterval → E, (∀ t, x t ∈ dualCell (derived K c hc) c₁ {c σ, c e} ∧
        splitMap σ hc₁ (x t) = (γ t, p)) →
      ∀ ν : E → ℂ, ContinuousOn ν (chainSet (derived K c hc) c₁ (upChains K c σ)) →
        InjOn ν (chainSet (derived K c hc) c₁ (upChains K c σ)) → ν (c σ) = 0 →
        Complex.logChange (fun t ↦ ν (splitMap σ hc₁ (R (x t))).2) = 2 * π * Complex.I ∨
        Complex.logChange (fun t ↦ ν (splitMap σ hc₁ (R (x t))).2) = -(2 * π * Complex.I) := by
  classical
  obtain ⟨v, w, hvw, rfl⟩ := Finset.card_eq_two.1 hec
  obtain ⟨R₀, hR₀, hR₀s, hR₀X, hR₀a, hR₀b, hR₀σ, hR₀σ', hfib, hturn⟩ := exists_edgeMove hK ω hX
    hfull hc₁ hσ.1 hσc hσ.2 hσ'.1 hσ'c hσ'.2 hne hvw heσ heσ'
    fun τ hτ hτ3 heτ hτX ↦ honly τ ⟨hτ, hτX⟩ hτ3 heτ
  have hR₀v : ∀ u ∈ ({v, w} : Finset E),
      EqOn R₀ id (dualCell (derived K c hc) c₁ {c {v, w}, u}) := fun u hu ↦ by
    rw [Finset.pair_comm]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl <;> assumption
  set e : Finset E := {v, w}
  have hT : (derived K c hc).faces.Finite := finite_derived hK.1
  let Low := {τ ∈ (restrict K X).faces | τ.card ≤ 2}
  have : Finite Low := (hK.1.subset fun _ h ↦ h.1.1).to_subtype
  have heLow : e ∈ Low := ⟨he, hec.le⟩
  -- the twist on its block and the identity on the others
  let h : Low → E → E := fun ρ ↦ if (ρ : Finset E) = e then R₀ else id
  have hmeet : ∀ ρ ∈ Low, ρ ≠ e →
      EqOn R₀ id (dualCell (derived K c hc) c₁ {c e} ∩ dualCell (derived K c hc) c₁ {c ρ}) := by
    intro ρ hρ hρe x hx
    obtain ⟨hj, hor⟩ := block_inter hc hc₁ he.1 hρ.1.1
    rw [hj] at hx
    rcases hor (by rw [hj]; exact ⟨x, hx⟩) with hle | hle
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 (show ρ.card = 1 by
        have := Finset.card_lt_card (hle.ssubset_of_ne hρe)
        have := Finset.card_pos.2 (K.nonempty_of_mem_faces hρ.1.1)
        omega)
      rw [hc.apply_singleton hρ.1.1] at hx
      exact hR₀v v (Finset.singleton_subset_iff.1 hle) hx
    · exact absurd (Finset.eq_of_subset_of_card_le hle (by have := hρ.2; omega)).symm hρe
  have hhe : ∀ ρ : Low, IsPiecewiseAffineBijOn (h ρ) (dualCell (derived K c hc) c₁ {c (ρ : Finset E)})
      (dualCell (derived K c hc) c₁ {c (ρ : Finset E)}) := fun ρ ↦ by
    by_cases hρ : (ρ : Finset E) = e
    · simp only [h, if_pos hρ]
      rw [hρ]
      exact hR₀
    · simp only [h, if_neg hρ]
      exact ⟨isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ E) _, bijOn_id _⟩
  have hagree : ∀ ρ τ : Low,
      EqOn (h ρ) (h τ) (dualCell (derived K c hc) c₁ {c (ρ : Finset E)} ∩ dualCell (derived K c hc) c₁ {c (τ : Finset E)}) := by
    intro ρ τ x hx
    by_cases hρ : (ρ : Finset E) = e <;> by_cases hτ : (τ : Finset E) = e <;>
      simp only [h, hρ, hτ, if_true, if_false]
    · exact hmeet τ τ.2 hτ ⟨hρ ▸ hx.1, hx.2⟩
    · exact (hmeet ρ ρ.2 hρ ⟨hτ ▸ hx.2, hx.1⟩).symm
  obtain ⟨R, hR, hRh⟩ := exists_bijOn_glue (B := fun ρ : Low ↦ dualCell (derived K c hc) c₁ {c (ρ : Finset E)})
    (B' := fun ρ : Low ↦ dualCell (derived K c hc) c₁ {c (ρ : Finset E)}) (h := h)
    (fun ρ ↦ isCompactPolyhedron_dualCell hT) hhe hagree fun ρ τ z hz ↦ by
      by_cases hρτ : ρ = τ
      · subst hρτ
        obtain ⟨w, hw, hwz⟩ := (hhe ρ).bijOn.surjOn hz.1
        exact ⟨w, ⟨hw, hw⟩, hwz⟩
      · refine ⟨z, hz, ?_⟩
        by_cases hρ : (ρ : Finset E) = e
        · simp only [h, if_pos hρ]
          exact hmeet τ τ.2 (fun he' ↦ hρτ (Subtype.ext (hρ.trans he'.symm))) ⟨hρ ▸ hz.1, hz.2⟩
        · simp only [h, if_neg hρ, id]
  have hU : (⋃ ρ : Low, dualCell (derived K c hc) c₁ {c (ρ : Finset E)}) = lowUnion hc c₁ X :=
    (biUnion_eq_iUnion Low fun ρ _ ↦ dualCell (derived K c hc) c₁ {c ρ}).symm
  rw [hU] at hR
  have hRe : EqOn R R₀ (dualCell (derived K c hc) c₁ {c e}) := fun x hx ↦ by
    rw [hRh ⟨e, heLow⟩ hx]
    simp [h]
  have hRfix : ∀ ρ ∈ Low, ρ ≠ e → EqOn R id (dualCell (derived K c hc) c₁ {c ρ}) := fun ρ hρ hρe x hx ↦ by
    rw [hRh ⟨ρ, hρ⟩ hx]
    simp [h, hρe]
  have hsub : ∀ ρ ∈ Low, dualCell (derived K c hc) c₁ {c ρ} ⊆ lowUnion hc c₁ X := fun ρ hρ ↦
    subset_biUnion_of_mem (u := fun ρ ↦ dualCell (derived K c hc) c₁ {c ρ}) hρ
  have hje : dualCell (derived K c hc) c₁ {c e, c σ} ⊆ dualCell (derived K c hc) c₁ {c e} := dualCell_anti (by simp)
  have hRmove : IsLowMove hc c₁ ω X e R :=
    { bijOn := hR
      sign := by
        rw [← hU]
        refine hasSign_glue (h := h) hK.1
          (fun s hs ↦ card_le_of_isCombinatorialManifoldWithBoundary (m := 3) hK hs)
          (fun ρ ↦ isCompactPolyhedron_dualCell hT)
          (fun ρ ↦ (dualCell_subset_space hc₁).trans (isSubdivision_derived hc).space_eq.subset)
          hRh fun ρ ↦ ?_
        by_cases hρ : (ρ : Finset E) = e
        · simp only [h, if_pos hρ]
          rw [hρ]
          exact hR₀s
        · simp only [h, if_neg hρ]
          exact hasSign_id ω _
      eqOn := fun x hx ↦ by
        obtain ⟨ρ, hρ, hxρ⟩ := mem_iUnion₂.1 hx.2
        by_cases hρe : ρ = e
        · rw [hρe] at hxρ
          exact (hRe hxρ).trans (hR₀X ⟨hx.1, hxρ⟩)
        · exact hRfix ρ hρ hρe hxρ
      fix := fun ρ hρ hρc hne ↦ hRfix ρ ⟨hρ, hρc⟩ hne
      block := hRe.image_eq.trans hR₀.bijOn.image_eq
      image := fun ρ hρ τ hτ hρc hτc hρτ ↦ by
        by_cases hρe : ρ = e
        · subst hρe
          rw [(hRe.mono (dualCell_anti (by simp))).image_eq]
          rcases honly τ hτ hτc hρτ with rfl | rfl
          exacts [hR₀σ, hR₀σ']
        · rw [((hRfix ρ ⟨hρ, hρc⟩ hρe).mono (dualCell_anti (by simp))).image_eq, image_id] }
  obtain ⟨⟨P, hP, hPs⟩, -⟩ := isCompactPolyhedron_lowUnion (X := X) hK.1 hc₁
  obtain ⟨R', hR', hinv⟩ := exists_symm_space hP (f := R) (by rw [hPs]; exact hR)
  rw [hPs] at hR' hinv
  have hback : ∀ J ⊆ lowUnion hc c₁ X, R '' J = J → R' '' J = J := fun J hJ hRJ ↦ by
    conv_lhs => rw [← hRJ, ← image_comp]
    exact (EqOn.image_eq (f₂ := id) fun x hx ↦ hinv.1 (hJ hx)).trans (image_id _)
  have hR'move : IsLowMove hc c₁ ω X e R' :=
    { bijOn := hR'
      sign := hRmove.sign.symm hR'.bijOn.mapsTo fun y hy ↦ hinv.2 hy
      eqOn := fun x hx ↦ by
        conv_lhs => rw [← show R x = x from hRmove.eqOn hx]
        exact hinv.1 hx.2
      fix := fun ρ hρ hρc hne x hx ↦ by
        conv_lhs => rw [← show R x = x from hRmove.fix ρ hρ hρc hne hx]
        exact hinv.1 (hsub ρ ⟨hρ, hρc⟩ hx)
      block := hback _ (hsub e heLow) hRmove.block
      image := fun ρ hρ τ hτ hρc hτc hρτ ↦
        hback _ ((dualCell_anti (by simp)).trans (hsub ρ ⟨hρ, hρc⟩))
          (hRmove.image ρ hρ τ hτ hρc hτc hρτ) }
  refine ⟨R, R', hRmove, hR'move, hinv, fun S hS x hx ↦ ?_,
    fun γ hγ hγb p hp hpc x hx ν hν hνi hν0 ↦ ?_⟩
  · rw [Finset.pair_comm] at hx
    have hfR : ∀ y ∈ dualCell (derived K c hc) c₁ {c e, c σ},
        (splitMap σ hc₁ (R y)).1 = (splitMap σ hc₁ y).1 := fun y hy ↦ by
      rw [hRe (hje hy)]
      exact hfib y hy
    rcases hS with rfl | rfl
    · exact hfR x hx
    · have hmem : S x ∈ dualCell (derived K c hc) c₁ {c e, c σ} :=
        (hR'move.image e he σ hσ hec.le hσc heσ).subset (mem_image_of_mem S hx)
      have h := hfR _ hmem
      rw [hinv.2 (hsub e heLow (hje hx))] at h
      exact h.symm
  · have hx' : ∀ t, x t ∈ dualCell (derived K c hc) c₁ {c e, c σ} ∧ splitMap σ hc₁ (x t) = (γ t, p) :=
      fun t ↦ ⟨Finset.pair_comm (c σ) (c e) ▸ (hx t).1, (hx t).2⟩
    rw [show (fun t ↦ ν (splitMap σ hc₁ (R (x t))).2) =
      fun t ↦ ν (splitMap σ hc₁ (R₀ (x t))).2 from funext fun t ↦ by rw [hRe (hje (hx' t).1)]]
    exact hturn γ hγ hγb p hp hpc x hx' ν hν hνi hν0

end HandleCalculus
