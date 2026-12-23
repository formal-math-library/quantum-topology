/-
The turnings of the potentials of a reflection round a triangle.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Signature.AngleFactor
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Signature.JunctionLogs
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Signature.ReversedCircle
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Signature.RoundCancel

/-!
# Turnings at a triangle

A reflection of the blocks of vertices and edges reverses the circles round a triangle `σ` of the
polyhedron, so the sum of a generator there and its composite is a difference on each cell of
`σ`.  If the reflection turns `n` times in a positive product chart of the block of `σ`, then the
differences of these functions at the flags, over the values of the generator round them, add up
to `-n`.

## Main results

* `ShadowSignature.exists_generator_turning`: the generator and its turning.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Geometry.SimplicialComplex.Orientation Canon Canon.Ends
open Canon.GluingSpines (chainSet restrict fullSet isCompact_of_isCompactPolyhedron)
open Canon.MarkedSphere (toComplex)
open HandleCalculus HandleCalculus.LineField SimplicialCochain

namespace ShadowSignature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  [FiniteDimensional ℝ E] {K : SimplicialComplex ℝ E} {c c₁ : Finset E → E}
  {hc : IsCentreMap K c} {X : Set E}

/-- The sign of a coloured simplex and the two turnings give the turning over the value. -/
theorem mul_div_eq_neg {ε T T' n d : ℝ} (hε : ε * ε = 1) (hd : d ≠ 0)
    (h : ε * T * T' = -(2 * Real.pi) ^ 2) (h' : T' ^ 2 = (2 * Real.pi) ^ 2) :
    d * n * ((d * (ε * T'))⁻¹ * T) = -n := by
  have hT : T' ≠ 0 := fun e => by
    rw [e] at h'
    exact pow_ne_zero 2 (mul_ne_zero two_ne_zero Real.pi_ne_zero) (by simpa using h'.symm)
  have hε0 : ε ≠ 0 := fun e => by simp [e] at hε
  field_simp
  refine mul_left_cancel₀ hε0 (mul_left_cancel₀ hT ?_)
  linear_combination n * h + n * T' ^ 2 * hε + n * h'

variable {hc₁ : IsCentreMap (derived K c hc) c₁} (hK : K.IsCombinatorialManifoldWithBoundary 4)
  (hdim : ∀ s ∈ K.faces, s.card ≤ 5) (ω : K.Orientation 4)
  (hX : IsFlatSimpleSubpolyhedron X K.space) (hfull : fullSet K X = X)
  (h3 : ∀ r ∈ (restrict K X).faces, r.card ≤ 3)
  (hbdry : ∀ s ∈ ((derived K c hc).boundary 4).faces, ∀ x ∈ s, x ∉ centresIn K c X)
  (hD : (derived K c hc).faces.Finite) {H : E → E} {M : SimplicialComplex ℝ E} {r : E → E}
  (hM : IsReflectedSubdivision hc₁ X H M r) (hMfin : M.faces.Finite) (hMsp : M.space = K.space)
  (hH : ∀ τ ∈ K.faces, ↑τ ⊆ X → τ.card ≤ 2 → IsPiecewiseAffineBijOn H
    (dualCell (derived K c hc) c₁ {c τ}) (dualCell (derived K c hc) c₁ {c τ}))
  (hfix : ∀ τ ∈ K.faces, ↑τ ⊆ X → τ.card ≤ 2 →
    EqOn H id (X ∩ dualCell (derived K c hc) c₁ {c τ}))
  (hsign : ∀ τ ∈ K.faces, ↑τ ⊆ X → τ.card ≤ 2 →
    HasSign ω ω H (dualCell (derived K c hc) c₁ {c τ}) (-1))
  {σ : Finset E} (hσ : σ ∈ K.faces) (hσX : ↑σ ⊆ X) (hσ3 : σ.card = 3)
  (hHJ : ∀ τ ∈ K.faces, τ ⊂ σ → H '' dualCell (derived K c hc) c₁ {c τ, c σ} =
    dualCell (derived K c hc) c₁ {c τ, c σ})
include hK hdim hX hfull h3 hbdry hM hMfin hMsp hH hfix hsign hσ hσX hσ3 hHJ

/-- **The generator round a triangle and its turning.** -/
theorem exists_generator_turning :
    ∃ u : E → E → ℝ, IsClosedOn (derived K c hc) (offCentres K c X σ) u ∧
      (∀ χ, IsClosedOn (derived K c hc) (offCentres K c X σ) χ → ∃ m : ℝ,
        IsExactOn (derived K c hc) (offCentres K c X σ) fun x y => χ x y - m * u x y) ∧
      (∀ τ ∈ K.faces, τ ⊂ σ → ∃ h : E → ℝ, ∀ s ∈ M.faces,
        ↑s ⊆ dualCell (derived K c hc) c₁ {c τ, c σ} \ X → ∀ p ∈ s, ∀ q ∈ s,
          u (pushUp K c p) (pushUp K c q) + u (pushUp K c (H p)) (pushUp K c (H q)) = h q - h p) ∧
      ∀ h : Finset E → E → ℝ, (∀ τ ∈ K.faces, τ ⊂ σ → ∀ s ∈ M.faces,
        ↑s ⊆ dualCell (derived K c hc) c₁ {c τ, c σ} \ X → ∀ p ∈ s, ∀ q ∈ s,
          u (pushUp K c p) (pushUp K c q) + u (pushUp K c (H p)) (pushUp K c (H q)) =
            h τ q - h τ p) →
      ∀ g α β n, IsTriangleChart hc₁ X σ g α β → ω.IsPositiveCube g → HasBlockTurning g H n →
      ∀ p : (Fin 3 → E) → E,
        (∀ t ∈ fronts hD (centreColour K c) (centresIn K c X), t 2 = c σ →
          p t ∈ M.vertices ∧ p t ∈ dualCell (derived K c hc) c₁ {t 0, t 1, t 2} \ X) →
        ∑ t ∈ fronts hD (centreColour K c) (centresIn K c X) with t 2 = c σ,
          (h (faceAt K c (t 1)) (p t) - h (faceAt K c (t 0)) (p t)) /
            roundValue hD (derivedOrientation hc hdim ω).toFun (centreColour K c) u t = -n := by
  classical
  set oD := derivedOrientation hc hdim ω
  have hV : centresBeyond K c σ = offCentres K c X σ := centresBeyond_triangle h3 hσ3
  obtain ⟨q₀, hq₀⟩ := exists_sphere_triangle hc hK.1 hX hfull hσ hσX hσ3
  obtain ⟨Φ, hΦc, hΦ0, hΦex⟩ := exists_angle hc hK.1 hq₀
  set u := Complex.segTurn Φ with hudef
  have hclosed := isClosedOn_segTurn hc hΦc hΦ0
  have hτ2 : ∀ τ, τ ⊂ σ → τ.card ≤ 2 := fun τ h => by
    have := Finset.card_lt_card h; omega
  have hτX : ∀ τ : Finset E, τ ⊂ σ → ↑τ ⊆ X := fun τ h => (Finset.coe_subset.2 h.subset).trans hσX
  have hchain : ∀ τ ∈ K.faces, τ ⊂ σ → IsFaceChain K {τ, σ} := fun τ hτ hτσ =>
    ⟨by simp [hτ, hσ], by simp [hτσ.subset]⟩
  refine ⟨u, hV ▸ hclosed, fun χ hχ => ?_, fun τ hτ hτσ => ?_, ?_⟩
  · obtain ⟨m, hm⟩ := exists_sub_mul_angle hc hK.1 hX hfull hσ hσX hσ3 hΦc hΦ0 hΦex
      (hV.symm ▸ hχ)
    exact ⟨m, hV ▸ hm⟩
  · obtain ⟨h, hh⟩ := isExactOn_junction_of_sign hK hX hfull h3 hc₁ ω hσ hσX hσ3 hτσ hτ
      (hH τ hτ (hτX τ hτσ) (hτ2 τ hτσ)) (hfix τ hτ (hτX τ hτσ) (hτ2 τ hτσ))
      (hsign τ hτ (hτX τ hτσ) (hτ2 τ hτσ)) (hHJ τ hτ hτσ)
      (by simpa using hM.classes _ (hchain τ hτ hτσ))
      (fun s hs hsV => hM.adapted τ hτ (hτX τ hτσ) (hτ2 τ hτσ) s hs
        ((hsV.trans sdiff_subset).trans (dualCell_anti (by simp)))) hclosed
    exact ⟨h, hh⟩
  intro h hh g α β n hg hgω hn p hp
  set S := {t ∈ fronts hD (centreColour K c) (centresIn K c X) | t 2 = c σ} with hSdef
  have hmem : ∀ t ∈ S, t ∈ fronts hD (centreColour K c) (centresIn K c X) ∧ t 2 = c σ :=
    fun t ht => Finset.mem_filter.1 ht
  have hflag : ∀ t ∈ S, ∃ (v : E) (e : Finset E), {v} ∈ K.faces ∧ e ∈ K.faces ∧ {v} ⊂ e ∧ e ⊂ σ ∧
      t = ![c {v}, c e, c σ] := fun t ht => by
    obtain ⟨v, e, σ', hv, he, hσ', hve, heσ, -, -, -, rfl⟩ := exists_faces_of_front hc (hmem t ht).1
    obtain rfl : σ' = σ := hc.injOn hσ' hσ (by simpa using (hmem _ ht).2)
    exact ⟨v, e, hv, he, hve, heσ, rfl⟩
  -- the flag of the chart
  obtain ⟨v, hv, hvcol, hv2, y₀, hy₀, y₁, hy₁, hn₀, hn₁, hTT, hT'⟩ :=
    exists_signed_flag hK hdim ω hσ hσ3 hg hgω
  set t₁ : Fin 3 → E := ![v 0, v 1, v 2] with ht₁def
  have ht₁ : t₁ ∈ S := by
    have hvi : ∀ i : Fin 5, (centreColour K c (v i) : ℕ) = i := fun i =>
      congrArg Fin.val (congrFun hvcol i)
    have hA : ∀ i : Fin 5, i ≤ 2 → v i ∈ centresIn K c X := fun i hi => by
      have hA2 : v 2 ∈ centresIn K c X := hv2 ▸ (centre_mem_centresIn hc hσ).2 hσX
      rcases hi.lt_or_eq with hlt | rfl
      · exact centresIn_down hc hv.2 (Finset.mem_image_of_mem v (Finset.mem_univ _))
          (Finset.mem_image_of_mem v (Finset.mem_univ 2))
          (Fin.lt_def.2 (by rw [hvi, hvi]; exact hlt)) hA2
      · exact hA2
    refine Finset.mem_filter.2 ⟨mem_fronts.2 ⟨⟨?_, ?_⟩, fun i => ?_⟩, hv2⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd (hv.1 hij) (by decide)
    · exact (derived K c hc).down_closed hv.2
        (by simp [t₁, Finset.subset_iff, Fin.exists_fin_succ]; tauto) (Finset.univ_nonempty.image _)
    · fin_cases i <;> exact ⟨hA _ (by decide), hvi _⟩
  obtain ⟨d, hd, hd0, hround⟩ := exists_turning_roundValue hdim (ω := oD) hbdry h3 hfull hσ hσX hσ3
    hg hΦc hΦ0 hΦex
  set R := roundValue hD oD.toFun (centreColour K c) u with hRdef
  set T := turn3 (squareCoord α) y₀ (c σ) (c₁ {c σ, v 1}) (c₁ {c σ, v 1, v 0}) with hTdef
  set T' := turn3 (squareCoord β) y₁ (c σ) (c₁ {c σ, v 3}) (c₁ {c σ, v 3, v 4}) with hT'def
  have hRt : R t₁ = d * ((oD.toFun v : ℝ) * T') := by
    rw [hround t₁ ht₁, sum_circleTurn_eq hdim (ω := oD) hbdry hσ hσX hg hv hvcol hv2 hy₁ hn₁]
  have hε : (oD.toFun v : ℝ) * oD.toFun v = 1 := by
    rcases oD.toFun_eq_one_or v hv with e | e <;> simp [e]
  -- the logarithms on the cells of the faces
  choose! L a hLc hLe hLv using fun τ (hτ : τ ∈ K.faces) (hτσ : τ ⊂ σ) =>
    exists_junctionLog hK.1 hX hfull h3 hM hMfin
      (hMsp ▸ (dualCell_subset_space hc₁).trans (isSubdivision_derived hc).space_eq.subset)
      ((hH τ hτ (hτX τ hτσ) (hτ2 τ hτσ)).1.1.mono (dualCell_anti (by simp))) hτ hσ hτσ hσX hσ3
      hΦc hΦ0 (hh τ hτ hτσ)
  have hcancel : ∀ j : Fin 3, j ≠ 2 → ∀ k, ∑ t ∈ S with t ∘ j.succAbove = k, (R t)⁻¹ = 0 :=
    inv_roundValue_cancel hdim hbdry hσ hσX hσ3 u
  have hJ : ∀ τ ∈ K.faces, τ ⊂ σ → MapsTo H (dualCell (derived K c hc) c₁ {c τ, c σ} \ X)
      (dualCell (derived K c hc) c₁ {c τ, c σ} \ X) := fun τ hτ hτσ => by
    simpa using hM.mapsTo _ (hchain τ hτ hτσ) (by simp [hτX τ hτσ, hσX])
      ⟨τ, by simp, hτ2 τ hτσ⟩
  have hHc : ContinuousOn H
      (⋃ τ ∈ {τ ∈ K.faces | τ ⊂ σ}, dualCell (derived K c hc) c₁ {c τ, c σ}) := by
    rw [biUnion_eq_iUnion]
    have : Finite {τ ∈ K.faces | τ ⊂ σ} := (σ.powerset.finite_toSet.subset fun τ hτ =>
      Finset.mem_coe.2 (Finset.mem_powerset.2 hτ.2.subset)).to_subtype
    exact (locallyFinite_of_finite _).continuousOn_iUnion
      (fun τ => (isCompact_of_isCompactPolyhedron (isCompactPolyhedron_dualCell hD)).isClosed)
      fun τ => ((hH τ.1 τ.2.1 (hτX _ τ.2.2) (hτ2 _ τ.2.2)).1.1).mono (dualCell_anti (by simp))
  let z₀ : ℂ := toComplex ![1 / 2, 0]
  have hz₀ : toComplex.symm z₀ ∈ plBall 2 := fun i => by
    fin_cases i <;> simp [z₀, abs_of_pos]
    norm_num
  have hz0 : z₀ ≠ 0 := (map_ne_zero_iff _ toComplex.injective).2 fun e => by
    simpa using congrFun e 0
  have hsum := hg.sum_flag_potentials hσ hfull hσX hJ hHc hΦc hΦ0 hd hn hz₀ hz0 hσ3 hflag hcancel
    (h := h) (L := L) (a := a) (fun τ hτ hτσ => ⟨hLc τ hτ hτσ, hLe τ hτ hτσ⟩)
    (B := fun x => Complex.segTurn Φ x (pushUp K c x) +
      Complex.segTurn Φ (H x) (pushUp K c (H x)))
    (p := p) (fun t ht => (hp t (hmem t ht).1 (hmem t ht).2).2) fun t ht i => by
      obtain ⟨hpM, hpC, hpX⟩ := hp t (hmem t ht).1 (hmem t ht).2
      obtain ⟨v, e, hv, he, hve, heσ, rfl⟩ := hflag t ht
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.castSucc_zero,
        show (Fin.castSucc (1 : Fin 2)) = 1 from rfl, Matrix.cons_val, faceAt_centre hc hv,
        faceAt_centre hc he] at hpC ⊢
      · rw [hLv {v} hv (hve.trans heσ) _ hpM
          ⟨dualCell_anti (by simp) hpC, hpX⟩]
        ring
      · rw [hLv e he heσ _ hpM ⟨dualCell_anti (by simp) hpC, hpX⟩]
        ring
  rw [sum_rimTurn_eq hσ hσ3 hg hflag hcancel ht₁
    (show y₀ ∈ openFace ({t₁ 2, c₁ {t₁ 2, t₁ 1}, c₁ {t₁ 2, t₁ 1, t₁ 0}} : Finset E) by
      simpa [t₁, hv2] using hy₀) hn₀] at hsum
  calc ∑ t ∈ S, (h (faceAt K c (t 1)) (p t) - h (faceAt K c (t 0)) (p t)) / R t
      = ∑ t ∈ S, (R t)⁻¹ * (h (faceAt K c (t 1)) (p t) - h (faceAt K c (t 0)) (p t)) :=
        Finset.sum_congr rfl fun t _ => div_eq_inv_mul _ _
    _ = d * n * ((d * ((oD.toFun v : ℝ) * T'))⁻¹ * T) := by
        rw [hsum, hRt]; simp [t₁, hv2, hTdef]
    _ = -n := mul_div_eq_neg hε hd0 hTT hT'

end ShadowSignature
