/-
The pairing of a cocycle with its dual chain, read from a reflection of the blocks.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Signature.ReflectedBlocks

/-!
# The pairing through a reflection

Round the centre of a triangle of the polyhedron a dual cocycle is a multiple of the generator, and
the dual chain is that multiple times the value of the generator round it.  A reflection of the
blocks then reads the pairing of the cocycle with the chain as minus half the sum, over the flags,
of the squares of the chain times the turnings of the generators.

## Main definitions and results

* `ShadowSignature.roundValue`: the value of a function of pairs round a triangle.
* `ShadowSignature.flagTurn`: the turning at a flag.
* `ShadowSignature.roundValue_eq_mul`, `ShadowSignature.dualChain_eq_roundValue`: values round
  triangles and the dual chain.
* `ShadowSignature.two_mul_sum_eq_neg_turn`: the pairing.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines
open HandleCalculus SimplicialCochain

namespace ShadowSignature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E} {c c₁ : Finset E → E} {hc : IsCentreMap K c} {X : Set E}

/-- The value of `u` on the back edges of the coloured 4-simplices with front `t`. -/
def roundValue {L : SimplicialComplex ℝ E} (hL : L.faces.Finite) (ω : (Fin 5 → E) → ℤ)
    (col : E → Fin 5) (u : E → E → ℝ) (t : Fin 3 → E) : ℝ :=
  ∑ v ∈ listings 4 hL with col ∘ v = id ∧ ![v 0, v 1, v 2] = t, (ω v : ℝ) * u (v 3) (v 4)

/-- The face whose centre is a given point. -/
def faceAt (K : SimplicialComplex ℝ E) (c : Finset E → E) (y : E) : Finset E :=
  Function.invFunOn c K.faces y

/-- The difference at the point `p` of the potentials of the edge and of the vertex of a flag on
the cell of its triangle, over the value round the triangle. -/
def flagTurn {L : SimplicialComplex ℝ E} (hL : L.faces.Finite) (ω : (Fin 5 → E) → ℤ)
    (K : SimplicialComplex ℝ E) (c : Finset E → E) (u : Finset E → E → E → ℝ)
    (h : Finset E → Finset E → E → ℝ) (p : E) (t : Fin 3 → E) : ℝ :=
  (h (faceAt K c (t 1)) (faceAt K c (t 2)) p - h (faceAt K c (t 0)) (faceAt K c (t 2)) p) /
    roundValue hL ω (centreColour K c) (u (faceAt K c (t 2))) t

omit [DecidableEq E] in
theorem faceAt_centre (hc : IsCentreMap K c) {r : Finset E} (hr : r ∈ K.faces) :
    faceAt K c (c r) = r :=
  hc.injOn.leftInvOn_invFunOn hr

/-- The centres of a front are those of a flag in the polyhedron. -/
theorem exists_faces_of_front (hc : IsCentreMap K c) {hD : (derived K c hc).faces.Finite}
    {t : Fin 3 → E} (ht : t ∈ fronts hD (centreColour K c) (centresIn K c X)) :
    ∃ (v : E) (e σ : Finset E), {v} ∈ K.faces ∧ e ∈ K.faces ∧ σ ∈ K.faces ∧ {v} ⊂ e ∧ e ⊂ σ ∧
      ↑σ ⊆ X ∧ e.card = 2 ∧ σ.card = 3 ∧ t = ![c {v}, c e, c σ] := by
  obtain ⟨x, hx, rfl⟩ := exists_flag_of_front hc ht
  have hi : ∀ i, (Finset.Iic i).image x ∈ (restrict K X).faces := image_Iic_mem hx
  have hcard : ∀ i : Fin 3, ((Finset.Iic i).image x).card = i + 1 := card_image_Iic hx.1
  have h0 : (Finset.Iic (0 : Fin 3)).image x = {x 0} := by
    rw [show Finset.Iic (0 : Fin 3) = {0} by decide, Finset.image_singleton]
  have hlt : ∀ i j : Fin 3, i < j → (Finset.Iic i).image x ⊂ (Finset.Iic j).image x :=
    fun i j hij => (Finset.image_subset_image (Finset.Iic_subset_Iic.2 hij.le)).ssubset_of_ne
      fun e => by have := congrArg Finset.card e; rw [hcard, hcard] at this; omega
  refine ⟨x 0, _, _, h0 ▸ (hi 0).1, (hi 1).1, (hi 2).1, h0 ▸ hlt 0 1 (by decide),
    hlt 1 2 (by decide), (hi 2).2, hcard 1, hcard 2, funext fun i => ?_⟩
  fin_cases i
  · exact congrArg c h0
  · rfl
  · rfl

variable {hD : (derived K c hc).faces.Finite} (hdim : ∀ s ∈ K.faces, s.card ≤ 5)
  {ω : (derived K c hc).Orientation 4} {φ : (Fin 3 → E) → ℝ}
  (hbdry : ∀ s ∈ ((derived K c hc).boundary 4).faces, ∀ x ∈ s, x ∉ centresIn K c X)
  (h3 : ∀ r ∈ (restrict K X).faces, r.card ≤ 3)
include hdim hbdry h3

omit h3 in
/-- A function of the facets with a centre in the polyhedron adds up to zero over the sorted
simplices. -/
theorem sum_omit_centre_eq_zero {σ : Finset E} (hσ : σ ∈ K.faces) (hσX : ↑σ ⊆ X) (j : Fin 5)
    (f : (Fin 4 → E) → ℝ) (hf : ∀ g, f g ≠ 0 → c σ ∈ range g) :
    ∑ v ∈ listings 4 hD with centreColour K c ∘ v = id,
      (ω.toFun v : ℝ) * f (v ∘ j.succAbove) = 0 := by
  have key := sum_omit_of_colour (hK := hD)
    (fun v hv => injective_col_comp (fun s hs => injOn_centreColour hdim hs) hv) ω 1 j f
    fun g hg => by
      by_contra h
      obtain ⟨i, hi⟩ := hf g h
      exact hbdry _ hg.2 (g i) (Finset.mem_image_of_mem g (Finset.mem_univ i))
        (hi ▸ (centre_mem_centresIn hc hσ).2 hσX)
  refine Eq.trans ?_ key
  exact Finset.sum_congr (Finset.filter_congr fun v _ => by simp) fun _ _ => rfl

/-- **Values round a triangle do not see differences.** -/
theorem roundValue_eq_mul {σ : Finset E} (hσ : σ ∈ K.faces) (hσX : ↑σ ⊆ X)
    (hσ3 : σ.card = 3) {χ u : E → E → ℝ} {m : ℝ}
    (hm : IsExactOn (derived K c hc) (offCentres K c X σ) fun x y => χ x y - m * u x y)
    {t : Fin 3 → E} (ht : t 2 = c σ) :
    roundValue hD ω.toFun (centreColour K c) χ t =
      m * roundValue hD ω.toFun (centreColour K c) u t := by
  classical
  obtain ⟨η, hη⟩ := hm
  set col := centreColour K c
  have hback : ∀ v ∈ listings 4 hD, col ∘ v = id → ![v 0, v 1, v 2] = t →
      χ (v 3) (v 4) = m * u (v 3) (v 4) + (η (v 4) - η (v 3)) := by
    intro v hv hcol hvt
    have hv2 : v 2 = c σ := (congrFun hvt 2).trans ht
    obtain ⟨C, hC, -, hCv⟩ := mem_derived.1 (mem_listings.1 hv).2
    have hbig : ∀ i : Fin 5, 2 < i → v i ∈ offCentres K c X σ := fun i hi => by
      obtain ⟨r, hr, hrv⟩ := Finset.mem_image.1
        (hCv.symm ▸ Finset.mem_image_of_mem v (Finset.mem_univ i) : v i ∈ C.image c)
      obtain ⟨r', hr', hrv'⟩ := Finset.mem_image.1
        (hCv.symm ▸ Finset.mem_image_of_mem v (Finset.mem_univ 2) : v 2 ∈ C.image c)
      obtain rfl := hc.injOn (hC.1 r' hr') hσ (hrv'.trans hv2)
      have hcr := congrArg Fin.val (congrFun hcol i)
      rw [Function.comp_apply, ← hrv] at hcr
      simp only [col] at hcr
      rw [centreColour_apply hc (hC.1 r hr)] at hcr
      have hlt : (2 : ℕ) < i := hi
      have hcard : 3 < r.card := by simp at hcr; omega
      refine ⟨r, ⟨hC.1 r hr, ?_, fun hrX => ?_⟩, hrv⟩
      · refine ((hC.2 r' hr' r hr).resolve_right fun h => ?_).ssubset_of_ne fun e => ?_
        · have := Finset.card_le_card h; omega
        · rw [e] at hσ3; omega
      · have := h3 r ⟨hC.1 r hr, hrX⟩
        omega
    have h := hη ({v 3, v 4} : Finset E)
      ((derived K c hc).down_closed (mem_listings.1 hv).2
        (by simp [Finset.insert_subset_iff]) (by simp))
      (pair_subset_of_mem (hbig 3 (by decide)) (hbig 4 (by decide))) (v 3) (by simp) (v 4) (by simp)
    linarith
  have hzero : ∀ j : Fin 5, 2 < j → ∀ k : Fin 4, 2 < k → ∀ l : Fin 5, l = j.succAbove k →
      ∑ v ∈ listings 4 hD with col ∘ v = id ∧ ![v 0, v 1, v 2] = t,
        (ω.toFun v : ℝ) * η (v l) = 0 := by
    intro j hj k hk l hl
    have hlow : ∀ i : Fin 4, i ≤ 2 → (j.succAbove i : ℕ) = i := fun i hi => by
      rw [Fin.succAbove_of_castSucc_lt _ _ (lt_of_le_of_lt (Fin.castSucc_le_castSucc_iff.2 hi) hj)]
      rfl
    refine Eq.trans ?_ (sum_omit_centre_eq_zero (hD := hD) (ω := ω) hdim hbdry hσ hσX j
      (fun g => if ![g 0, g 1, g 2] = t then η (g k) else 0)
      fun g hg => ⟨2, (congrFun (ite_ne_right_iff.1 hg).1 2).trans ht⟩)
    rw [← Finset.filter_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    have e : ∀ i : Fin 4, i ≤ 2 → ∀ i' : Fin 5, (i' : ℕ) = i → v (j.succAbove i) = v i' :=
      fun i hi i' h => congrArg v (Fin.ext ((hlow i hi).trans h.symm))
    simp only [Function.comp_apply]
    rw [e 0 (by decide) 0 rfl, e 1 (by decide) 1 rfl, e 2 (by decide) 2 rfl, ← hl]
    split_ifs <;> simp
  have h4 := hzero 3 (by decide) 3 (by decide) 4 rfl
  have h3' := hzero 4 (by decide) 3 (by decide) 3 rfl
  rw [roundValue, roundValue, Finset.mul_sum, Finset.sum_congr rfl (g := fun v =>
    m * ((ω.toFun v : ℝ) * u (v 3) (v 4)) +
      ((ω.toFun v : ℝ) * η (v 4) - (ω.toFun v : ℝ) * η (v 3))) fun v hv => by
      obtain ⟨hv, hcol, hvt⟩ := Finset.mem_filter.1 hv
      rw [hback v hv hcol hvt]; ring,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, h4, h3', sub_zero, add_zero]

/-- **The dual chain is a multiple of the value round the triangle.** -/
theorem dualChain_eq_roundValue {σ : Finset E} (hσ : σ ∈ K.faces) (hσX : ↑σ ⊆ X)
    (hσ3 : σ.card = 3) {u : E → E → ℝ} {m : ℝ}
    (hm : IsExactOn (derived K c hc) (offCentres K c X σ) fun x y => φ ![c σ, x, y] - m * u x y)
    {t : Fin 3 → E} (ht : t 2 = c σ) :
    dualChain hD ω.toFun (centreColour K c) φ t =
      m * roundValue hD ω.toFun (centreColour K c) u t := by
  rw [← roundValue_eq_mul hdim hbdry h3 hσ hσX hσ3 hm ht]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [show v 2 = c σ from (congrFun (Finset.mem_filter.1 hv).2.2 2).trans ht]

variable [FiniteDimensional ℝ E] {hc₁ : IsCentreMap (derived K c hc) c₁} {H : E → E}
  {M : SimplicialComplex ℝ E} {r : E → E} (hM : IsReflectedSubdivision hc₁ X H M r)
  (hfull : fullSet K X = X) (hK : K.faces.Finite)
  (hX : IsFlatSimpleSubpolyhedron X K.space)
  (hφ : φ ∈ cocycles (derived K c hc) ((derived K c hc).boundary 4) 2)
  (hsupp : ∀ u, (∀ i, u i ∉ centresIn K c X) → φ u = 0)
  {u : Finset E → E → E → ℝ}
  (hgen : ∀ σ ∈ K.faces, ↑σ ⊆ X → σ.card = 3 → ∀ χ,
    IsClosedOn (derived K c hc) (offCentres K c X σ) χ → ∃ m : ℝ,
      IsExactOn (derived K c hc) (offCentres K c X σ) fun x y => χ x y - m * u σ x y)
  {h : Finset E → Finset E → E → ℝ}
  (hh : ∀ τ ∈ K.faces, ∀ σ ∈ K.faces, τ ⊂ σ → ↑σ ⊆ X → σ.card = 3 → ∀ s ∈ M.faces,
    ↑s ⊆ dualCell (derived K c hc) c₁ {c τ, c σ} \ X → ∀ p ∈ s, ∀ q ∈ s,
      u σ (pushUp K c p) (pushUp K c q) + u σ (pushUp K c (H p)) (pushUp K c (H q)) =
        h τ σ q - h τ σ p)
include hM hfull hK hX hφ hsupp hgen hh

/-- **The pairing through the turnings.** -/
theorem two_mul_sum_eq_neg_turn {n : (Fin 3 → E) → ℝ}
    (hn : IsFrontCycle (fronts hD (centreColour K c) (centresIn K c X)) n)
    (hd : ∀ t ∈ fronts hD (centreColour K c) (centresIn K c X),
      dualChain hD ω.toFun (centreColour K c) φ t = n t)
    {p : (Fin 3 → E) → E}
    (hp : ∀ t ∈ fronts hD (centreColour K c) (centresIn K c X), p t ∈ M.vertices ∧
      p t ∈ dualCell (derived K c hc) c₁ {t 0, t 1, t 2} \ X) :
    2 * ∑ t ∈ fronts hD (centreColour K c) (centresIn K c X), φ t * n t =
      -∑ t ∈ fronts hD (centreColour K c) (centresIn K c X),
        n t ^ 2 * flagTurn hD ω.toFun K c u h (p t) t := by
  classical
  choose! m hm using fun σ (hσ : σ ∈ K.faces) (hσX : (σ : Set E) ⊆ X) (hσ3 : σ.card = 3) =>
    hgen σ hσ hσX hσ3 _ (isClosedOn_round hφ hsupp hσ)
  obtain ⟨a, b, hab⟩ := exists_flag_constants hM hfull hφ hsupp hK hX h3 hm hh
  set S := fronts hD (centreColour K c) (centresIn K c X)
  -- the constants drop out
  have hsum : ∀ (j : Fin 3) (f : (Fin 2 → E) → ℝ),
      ∑ t ∈ S, n t * f (t ∘ j.succAbove) = 0 := fun j f =>
    sum_mul_comp_eq_zero (hn j) f
  have key : ∀ t ∈ S, 2 * (φ t * n t) + n t ^ 2 * flagTurn hD ω.toFun K c u h (p t) t =
      n t * b (Function.invFunOn (fun v => c {v}) {v | {v} ∈ K.faces} (t 0)) (faceAt K c (t 1)) +
        n t * a (faceAt K c (t 0)) (faceAt K c (t 2)) -
        n t * a (faceAt K c (t 1)) (faceAt K c (t 2)) := by
    intro t ht
    obtain ⟨v, e, σ, hv, he, hσ, hve, heσ, hσX, he2, hσ3, rfl⟩ := exists_faces_of_front hc ht
    obtain ⟨hpM, hpJ⟩ := hp _ ht
    have hab' := hab v e σ hv he hσ hve heσ hσX he2 hσ3 _ hpM (by simpa using hpJ)
    have hround := dualChain_eq_roundValue (hD := hD) (ω := ω) hdim hbdry h3 hσ hσX hσ3
      (hm σ hσ hσX hσ3) (t := ![c {v}, c e, c σ]) rfl
    rw [hd _ ht] at hround
    have hw : Function.invFunOn (fun v => c {v}) {v | {v} ∈ K.faces} (c {v}) = v :=
      Set.InjOn.leftInvOn_invFunOn (s := {v : E | ({v} : Finset E) ∈ K.faces})
        (f := fun v => c ({v} : Finset E))
        (fun x hx y hy h => Finset.singleton_inj.1 (hc.injOn hx hy h)) hv
    simp only [flagTurn, Matrix.cons_val, faceAt_centre hc hv, faceAt_centre hc he,
      faceAt_centre hc hσ]
    rw [hw]
    set R := roundValue hD ω.toFun (centreColour K c) (u σ) ![c {v}, c e, c σ]
    set δ := h e σ (p ![c {v}, c e, c σ]) - h {v} σ (p ![c {v}, c e, c σ])
    have hmd : n ![c {v}, c e, c σ] ^ 2 * (δ / R) = n ![c {v}, c e, c σ] * (m σ * δ) := by
      rw [hround]
      by_cases hR : R = 0
      · simp [hR]
      · field_simp
    rw [hmd]
    linear_combination n ![c {v}, c e, c σ] * hab'
  have htot := Finset.sum_congr rfl key (s₂ := S)
  have h2 := hsum 2 fun g => b (Function.invFunOn (fun v => c {v}) {v | {v} ∈ K.faces} (g 0)) (faceAt K c (g 1))
  have h1 := hsum 1 fun g => a (faceAt K c (g 0)) (faceAt K c (g 1))
  have h0 := hsum 0 fun g => a (faceAt K c (g 0)) (faceAt K c (g 1))
  simp only [Function.comp_apply, show (2 : Fin 3).succAbove 0 = 0 by decide,
    show (2 : Fin 3).succAbove 1 = 1 by decide, show (1 : Fin 3).succAbove 0 = 0 by decide,
    show (1 : Fin 3).succAbove 1 = 2 by decide, show (0 : Fin 3).succAbove 0 = 1 by decide,
    show (0 : Fin 3).succAbove 1 = 2 by decide] at h0 h1 h2
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, h0, h1, h2,
    ← Finset.mul_sum] at htot
  linarith

end ShadowSignature
