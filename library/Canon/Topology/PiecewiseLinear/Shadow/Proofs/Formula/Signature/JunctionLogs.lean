/-
Logarithms of reflected angles on the cells of a triangle.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Signature.JunctionCone
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Signature.ReflectedBlocks

/-!
# Logarithms on junctions

On the cell of a triangle of a flat polyhedron and a face of it, let the turnings of an angle round
the triangle and of its composite by a reflection, read at the pushes, add up to the differences of
a potential.  Then the product of the two has a continuous logarithm on the cell off the
polyhedron, whose imaginary part is the potential up to one constant and the turnings to the
pushes.

## Main results

* `ShadowSignature.exists_junctionLog`: the logarithm.
-/

noncomputable section

open Set Filter Topology Geometry Geometry.SimplicialComplex Canon Canon.Ends
open Canon.GluingSpines (fullSet restrict chainSet_subset_space fullSet_derived)
open HandleCalculus SimplicialCochain

namespace ShadowSignature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  [FiniteDimensional ℝ E] {K : SimplicialComplex ℝ E} {c c₁ : Finset E → E}
  {hc : IsCentreMap K c} {hc₁ : IsCentreMap (derived K c hc) c₁} {X : Set E} {σ τ : Finset E}
  {H : E → E} {M : SimplicialComplex ℝ E} {r : E → E}

/-- **A logarithm on a junction.**  A potential of the turnings of an angle round a triangle and
of its composite by a reflection is the imaginary part of a logarithm of their product, up to one
constant and the turnings to the pushes. -/
theorem exists_junctionLog (hK : K.faces.Finite) (hX : IsFlatSimpleSubpolyhedron X K.space)
    (hfull : fullSet K X = X) (h3 : ∀ r ∈ (restrict K X).faces, r.card ≤ 3)
    (hM : IsReflectedSubdivision hc₁ X H M r) (hMfin : M.faces.Finite)
    (hMJ : dualCell (derived K c hc) c₁ {c τ, c σ} ⊆ M.space)
    (hH : ContinuousOn H (dualCell (derived K c hc) c₁ {c τ, c σ}))
    (hτ : τ ∈ K.faces) (hσ : σ ∈ K.faces) (hτσ : τ ⊂ σ) (hσX : ↑σ ⊆ X) (hσ3 : σ.card = 3)
    {Φ : E → ℂ} (hΦc : ContinuousOn Φ (beyondSet K c σ)) (hΦ0 : ∀ x ∈ beyondSet K c σ, Φ x ≠ 0)
    {h : E → ℝ}
    (hh : ∀ s ∈ M.faces, ↑s ⊆ dualCell (derived K c hc) c₁ {c τ, c σ} \ X → ∀ p ∈ s, ∀ q ∈ s,
      Complex.segTurn Φ (pushUp K c p) (pushUp K c q) +
        Complex.segTurn Φ (pushUp K c (H p)) (pushUp K c (H q)) = h q - h p) :
    ∃ (L : E → ℂ) (a : ℝ), ContinuousOn L (dualCell (derived K c hc) c₁ {c τ, c σ} \ X) ∧
      (∀ x ∈ dualCell (derived K c hc) c₁ {c τ, c σ} \ X, Complex.exp (L x) = Φ x * Φ (H x)) ∧
      ∀ p ∈ M.vertices, p ∈ dualCell (derived K c hc) c₁ {c τ, c σ} \ X →
        h p = a + (L p).im + Complex.segTurn Φ p (pushUp K c p) +
          Complex.segTurn Φ (H p) (pushUp K c (H p)) := by
  classical
  set J := dualCell (derived K c hc) c₁ {c τ, c σ} with hJdef
  have hτX : (τ : Set E) ⊆ X := (Finset.coe_subset.2 hτσ.subset).trans hσX
  have hτ2 : τ.card ≤ 2 := by have := Finset.card_lt_card hτσ; omega
  have hC₁ : IsFaceChain K {τ, σ} := ⟨by simp [hτ, hσ], by simp [hτσ.subset]⟩
  obtain ⟨hMS, hMX, -⟩ : IsOffSubdivision (derived (derived K c hc) c₁ hc₁) M r J X := by
    simpa using hM.classes _ hC₁
  have hHJ : MapsTo H (J \ X) (J \ X) := by
    simpa using hM.mapsTo _ hC₁ (by simp [hτX, hσX]) ⟨τ, by simp, hτ2⟩
  have hby : J \ X ⊆ beyondSet K c σ := fun x hx =>
    mem_beyondSet_of_nearSet hc hfull hσX (mem_nearSet_of_cell hc₁ hσ hx.1) hx.2
  -- the product and the pieces on which it has logarithms
  set Ψ : E → ℂ := fun y => Φ y * Φ (H y) with hΨdef
  have hΨc : ContinuousOn Ψ (J \ X) := (hΦc.mono hby).mul
    (hΦc.comp (hH.mono sdiff_subset) fun y hy => hby (hHJ hy))
  have hΨ0 : ∀ y ∈ J \ X, Ψ y ≠ 0 := fun y hy =>
    mul_ne_zero (hΦ0 _ (hby hy)) (hΦ0 _ (hby (hHJ hy)))
  have hpiece : ∀ t ∈ M.faces, Convex ℝ (convexHull ℝ (t : Set E) ∩ (J \ X)) := fun t ht => by
    have e : convexHull ℝ (t : Set E) ∩ J = convexHull ℝ (↑t ∩ J) := by
      refine subset_antisymm (fun x hx => hMS.mem_convexHull_inter ht hx.1 hx.2) fun x hx => ?_
      refine ⟨convexHull_mono inter_subset_left hx, ?_⟩
      rw [show ↑t ∩ J = ((t.filter (· ∈ J) : Finset E) : Set E) by ext y; simp] at hx
      obtain ⟨s, hst, hs, hxs⟩ := exists_mem_openFace hx
      exact (hMS s (M.down_closed ht (hst.trans (Finset.filter_subset _ _)) hs) x hxs).2
        fun y hy => (Finset.mem_filter.1 (hst hy)).2
    have e' : convexHull ℝ (↑t ∩ J) \ X =
        convexHull ℝ (↑t ∩ J) ∩ (convexHull ℝ (t : Set E) \ X) := by
      rw [← inter_sdiff_assoc, inter_eq_left.2 (convexHull_mono inter_subset_left)]
    rw [← inter_sdiff_assoc, e, e']
    exact (convex_convexHull ℝ _).inter (hMX.convex_sdiff ht)
  have hlog := fun t (ht : t ∈ M.faces) => Complex.exists_log_segTurn (hpiece t ht)
    (hΨc.mono inter_subset_right) fun y hy => hΨ0 y hy.2
  choose! l hlc hle hlt using hlog
  -- the potential of the product
  let P : E → ℝ := fun p => h p - Complex.segTurn Φ p (pushUp K c p) -
    Complex.segTurn Φ (H p) (pushUp K c (H p))
  have hedge : ∀ t ∈ M.faces, ∀ v ∈ t, v ∈ J \ X → ∀ w ∈ t, w ∈ J \ X →
      P w - P v = Complex.segTurn Ψ v w := by
    intro t ht v hv hvV w hw hwV
    have hs : ({v, w} : Finset E) ∈ M.faces :=
      M.down_closed ht (Finset.insert_subset hv (Finset.singleton_subset_iff.2 hw)) (by simp)
    have hsV : ↑({v, w} : Finset E) ⊆ J \ X := pair_subset_of_mem hvV hwV
    obtain ⟨d, hd, hsd⟩ := exists_hull hM hτ hs
    obtain ⟨d', hd', hsd'⟩ := hM.adapted τ hτ hτX hτ2 _ hs
      ((hsV.trans sdiff_subset).trans (dualCell_anti (by simp)))
    have hseg : segment ℝ v w ⊆ J \ X := fun z hz =>
      ((hpiece t ht).segment_subset ⟨subset_convexHull ℝ _ hv, hvV⟩
        ⟨subset_convexHull ℝ _ hw, hwV⟩ hz).2
    have hvw : segment ℝ v w ⊆ convexHull ℝ (({v, w} : Finset E) : Set E) := by
      rw [← convexHull_pair, Finset.coe_pair]
    have hin : ∀ z ∈ segment ℝ v w, H z ∈ convexHull ℝ (d' : Set E) ∩ beyondSet K c σ :=
      fun z hz => ⟨hsd' (mem_image_of_mem H (hvw hz)), hby (hHJ (hseg hz))⟩
    have hHc : ContinuousOn H (segment ℝ v w) := hH.mono fun z hz => (hseg hz).1
    have h₁ : Complex.segTurn Ψ v w =
        Complex.segTurn Φ v w + Complex.segTurn Φ (H v) (H w) := by
      rw [← Complex.segTurn_comp (convex_inter_beyondSet hc hd') (hΦc.mono inter_subset_right)
        (fun y hy => hΦ0 y hy.2) hHc hin]
      exact Complex.segTurn_mul (hΦc.mono fun z hz => hby (hseg hz))
        (hΦc.comp hHc fun z hz => hby (hHJ (hseg hz))) (fun z hz => hΦ0 z (hby (hseg hz)))
        fun z hz => hΦ0 _ (hby (hHJ (hseg hz)))
    have h₂ := segTurn_upFace hc hΦc hΦ0 hd ⟨hsd (by simp), hby hvV⟩ ⟨hsd (by simp), hby hwV⟩
    have h₃ := segTurn_upFace hc hΦc hΦ0 hd' (hin v (left_mem_segment ℝ v w))
      (hin w (right_mem_segment ℝ v w))
    have := hh _ hs hsV v (by simp) w (by simp)
    simp only [P, pushUp] at this h₂ h₃ ⊢
    linarith
  -- one phase for all vertices
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, ∀ v ∈ M.vertices, v ∈ J \ X →
      Complex.arg (Ψ v * Complex.exp (-(P v * Complex.I))) = θ := by
    refine exists_eq_const ?_ fun s hs hsV x hx y hy => ?_
    · have hj := isJoinedOn_cell hM hfull (C₀ := {τ, σ}) (t := σ) hC₁ (by simp)
        (by simp [hτσ.subset]) hσX
        (centresBeyond_triangle (c := c) h3 hσ3 ▸ isJoinedOn_triangle hc hK hX hfull hσ hσX hσ3)
      simpa using hj
    · have hx' : x ∈ convexHull ℝ (s : Set E) ∩ (J \ X) := ⟨subset_convexHull ℝ _ hx, hsV hx⟩
      have hy' : y ∈ convexHull ℝ (s : Set E) ∩ (J \ X) := ⟨subset_convexHull ℝ _ hy, hsV hy⟩
      have hd := (hedge s hs x hx (hsV hx) y hy (hsV hy)).trans (hlt s hs x hx' y hy')
      have key : ∀ z ∈ convexHull ℝ (s : Set E) ∩ (J \ X),
          Ψ z * Complex.exp (-(P z * Complex.I)) = Real.exp (l s z).re *
            Complex.exp ((((l s z).im - P z : ℝ) : ℂ) * Complex.I) := fun z hz => by
        rw [← hle s hs z hz, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
        congr 1
        apply Complex.ext <;> simp
        ring
      rw [key x hx', key y hy', Complex.arg_real_mul _ (Real.exp_pos _),
        Complex.arg_real_mul _ (Real.exp_pos _)]
      congr 4
      linarith
  -- an argument at each point, from a vertex of its face
  have hv₀ : ∀ x ∈ J \ X, ∃ v, ∀ t ∈ M.faces, x ∈ convexHull ℝ (t : Set E) →
      v ∈ t ∧ v ∈ J \ X := by
    intro x hx
    obtain ⟨f, hf, hxf⟩ := exists_face_mem_openFace M (hMJ hx.1)
    obtain ⟨v, hvf, hvX⟩ := not_subset.1 (mt (hMX f hf x hxf).2 hx.2)
    refine ⟨v, fun t ht hxt => ?_⟩
    exact ⟨face_subset_of_mem hf ht hxf hxt (Finset.mem_coe.1 hvf), (hMS f hf x hxf).1 hx.1 hvf, hvX⟩
  choose! v₀ hv₀ using hv₀
  let A : E → ℝ := fun x => θ + P (v₀ x) + Complex.segTurn Ψ (v₀ x) x
  let L : E → ℂ := fun x => (Real.log ‖Ψ x‖ : ℂ) + (A x : ℂ) * Complex.I
  have hA : ∀ t ∈ M.faces, ∀ x ∈ convexHull ℝ (t : Set E) ∩ (J \ X), ∀ v ∈ t, v ∈ J \ X →
      A x = θ + P v + ((l t x).im - (l t v).im) := by
    intro t ht x hx v hv hvV
    obtain ⟨hw, hwV⟩ := hv₀ x hx.2 t ht hx.1
    have hm : ∀ {u}, u ∈ t → u ∈ J \ X → u ∈ convexHull ℝ (t : Set E) ∩ (J \ X) := fun hu huV =>
      ⟨subset_convexHull ℝ _ hu, huV⟩
    have := hedge t ht v hv hvV _ hw hwV
    rw [hlt t ht v (hm hv hvV) _ (hm hw hwV)] at this
    simp only [A, hlt t ht _ (hm hw hwV) x hx]
    linarith
  have hL : ∀ t ∈ M.faces, ∀ x ∈ convexHull ℝ (t : Set E) ∩ (J \ X), ∀ v ∈ t, v ∈ J \ X →
      L x = l t x + ((θ + P v - (l t v).im : ℝ) : ℂ) * Complex.I := fun t ht x hx v hv hvV => by
    have e : Real.log ‖Ψ x‖ = (l t x).re := by
      rw [← hle t ht x hx, Complex.norm_exp, Real.log_exp]
    simp only [L, e, hA t ht x hx v hv hvV]
    apply Complex.ext <;> simp
    ring
  refine ⟨L, -θ, fun x hx => ?_, fun x hx => ?_, fun p hp hpV => ?_⟩
  · -- continuity, piece by piece
    have hcover : J \ X = ⋃ t : M.faces, convexHull ℝ ((t : Finset E) : Set E) ∩ (J \ X) := by
      rw [← iUnion_inter, eq_comm, inter_eq_right]
      intro y hy
      obtain ⟨t, ht, hyt⟩ := mem_space_iff.1 (hMJ hy.1)
      exact mem_iUnion.2 ⟨⟨t, ht⟩, hyt⟩
    have := hMfin.to_subtype
    rw [ContinuousWithinAt, hcover, nhdsWithin_iUnion, tendsto_iSup]
    rintro ⟨t, ht⟩
    by_cases hxt : x ∈ convexHull ℝ (t : Set E)
    · obtain ⟨hv, hvV⟩ := hv₀ x hx t ht hxt
      refine (((hlc t ht).add continuousOn_const).congr fun y hy =>
        hL t ht y hy _ hv hvV) x ⟨hxt, hx⟩
    · have : x ∉ closure (convexHull ℝ (t : Set E) ∩ (J \ X)) := fun h => hxt
        (closure_minimal inter_subset_left (t.finite_toSet.isClosed_convexHull ℝ) h)
      rw [notMem_closure_iff_nhdsWithin_eq_bot.1 this]
      exact tendsto_bot
  · obtain ⟨t, ht, hxt⟩ := mem_space_iff.1 (hMJ hx.1)
    obtain ⟨hv, hvV⟩ := hv₀ x hx t ht hxt
    set v := v₀ x
    have hv' : v ∈ convexHull ℝ (t : Set E) ∩ (J \ X) := ⟨subset_convexHull ℝ _ hv, hvV⟩
    have hphase := Complex.norm_mul_exp_arg_mul_I (Ψ v * Complex.exp (-(P v * Complex.I)))
    rw [hθ v (M.down_closed ht (by simpa using hv) (by simp)) hvV, norm_mul,
      ← hle t ht v hv', Complex.norm_exp, Complex.norm_exp, ← Complex.exp_add,
      Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add,
      ← Complex.exp_add] at hphase
    have hone : Complex.exp (((θ + P v - (l t v).im : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [show (((θ + P v - (l t v).im : ℝ) : ℂ) * Complex.I) =
        ((((l t v).re : ℂ) + (((-(P v * Complex.I) : ℂ)).re : ℂ)) + (θ : ℂ) * Complex.I) -
          (l t v + -(P v * Complex.I)) by apply Complex.ext <;> simp; ring,
        Complex.exp_sub, hphase, div_self (Complex.exp_ne_zero _)]
    rw [hL t ht x ⟨hxt, hx⟩ v hv hvV, Complex.exp_add, hone, mul_one, hle t ht x ⟨hxt, hx⟩]
  · have hp' : p ∈ convexHull ℝ (({p} : Finset E) : Set E) ∩ (J \ X) :=
      ⟨by simp, hpV⟩
    have := hA {p} hp p hp' p (by simp) hpV
    simp only [L, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, Complex.I_re, this, P]
    ring

end ShadowSignature
