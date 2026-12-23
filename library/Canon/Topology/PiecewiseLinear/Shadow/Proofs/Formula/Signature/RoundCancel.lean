/-
The values round a triangle and the turnings of the square around it cancel at the edges.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Signature.ReflectedPairing
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Signature.RimPolygon

/-!
# Cancellation round a triangle

An edge through the centre of a triangle of the polyhedron lies on two fronts, and the values
round these add up to zero, so their inverses do as well.  The circle round the centre is made of
two segments for each simplex on a front; weighted by the signs, their turnings add up to the sign
of one simplex times the turning round a point of its triangle near the middle.

## Main results

* `ShadowSignature.inv_roundValue_cancel`: the inverse values at an edge.
* `ShadowSignature.sum_circleTurn_eq`: the circle.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends
open Canon.GluingSpines (chainSet restrict)
open Canon.MarkedSphere (toComplex)
open HandleCalculus SimplicialCochain

namespace ShadowSignature

/-- If at most two numbers add up to zero, so do their inverses. -/
theorem sum_inv_eq_zero {ι : Type*} {F : Finset ι} {R : ι → ℝ} (hF : F.card ≤ 2)
    (h : ∑ t ∈ F, R t = 0) : ∑ t ∈ F, (R t)⁻¹ = 0 := by
  classical
  interval_cases hn : F.card
  · simp [Finset.card_eq_zero.1 hn]
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hn
    simp_all
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hn
    rw [Finset.sum_pair hab] at h ⊢
    rw [eq_neg_of_add_eq_zero_left h, inv_neg, neg_add_cancel]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E} {c c₁ : Finset E → E} {hc : IsCentreMap K c} {X : Set E}
  {hD : (derived K c hc).faces.Finite} (hdim : ∀ s ∈ K.faces, s.card ≤ 5)
  {ω : (derived K c hc).Orientation 4}
  (hbdry : ∀ s ∈ ((derived K c hc).boundary 4).faces, ∀ x ∈ s, x ∉ centresIn K c X) {σ : Finset E}
include hdim hbdry

/-- The values round a triangle cancel at an edge. -/
theorem roundValue_cancel (hσ : σ ∈ K.faces) (hσX : ↑σ ⊆ X) (u : E → E → ℝ) {j : Fin 3}
    (hj : j ≠ 2) {k : Fin 2 → E} (hk : k 1 = c σ) :
    ∑ t ∈ ({t ∈ fronts hD (centreColour K c) (centresIn K c X) | t 2 = c σ} : Finset _)
      with t ∘ j.succAbove = k, roundValue hD ω.toFun (centreColour K c) u t = 0 := by
  classical
  obtain ⟨j', hj'⟩ : ∃ j' : Fin 5, j'.succAbove 2 = 3 ∧ j'.succAbove 3 = 4 ∧
      ∀ (v : Fin 5 → E) (i : Fin 2), ![v 0, v 1, v 2] (j.succAbove i) =
        v (j'.succAbove (i.castLE (by omega))) := by
    fin_cases j
    · exact ⟨0, by decide, by decide, fun v i => by fin_cases i <;> rfl⟩
    · exact ⟨1, by decide, by decide, fun v i => by fin_cases i <;> rfl⟩
    · exact absurd rfl hj
  refine Eq.trans ?_ (sum_omit_centre_eq_zero (hD := hD) (ω := ω) hdim hbdry hσ hσX j'
    (fun g => if (fun i : Fin 2 => g (i.castLE (by omega))) = k then u (g 2) (g 3) else 0)
    fun g h => ⟨1, ?_⟩)
  · simp only [roundValue, Function.comp_apply, hj'.1, hj'.2.1, mul_ite, mul_zero]
    rw [← Finset.sum_filter, Finset.sum_comm' (t' := {v ∈ listings 4 hD |
        centreColour K c ∘ v = id ∧ (fun i : Fin 2 => v (j'.succAbove (i.castLE (by omega)))) = k})
      (s' := fun v => {![v 0, v 1, v 2]}) fun t v => ?_]
    · simp only [Finset.sum_singleton, Finset.filter_filter]
    simp only [Finset.mem_filter, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨-, htk⟩, hv, hcol, rfl⟩
      exact ⟨rfl, hv, hcol, funext fun i => (hj'.2.2 v i).symm.trans (congrFun htk i)⟩
    · rintro ⟨rfl, hv, hcol, hvk⟩
      have hv' := mem_listings.1 hv
      have hc' : ∀ i, centreColour K c (v i) = i := fun i => congrFun hcol i
      have htk : ![v 0, v 1, v 2] ∘ j.succAbove = k :=
        funext fun i => (hj'.2.2 v i).trans (congrFun hvk i)
      have h2 : v 2 = c σ := by
        have h := (congrFun htk 1).trans hk
        fin_cases j
        · exact h
        · exact h
        · exact absurd rfl hj
      have hA : v 2 ∈ centresIn K c X := h2 ▸ (centre_mem_centresIn hc hσ).2 hσX
      have hd : ∀ i, i < 2 → v i ∈ centresIn K c X := fun i hi =>
        centresIn_down hc hv'.2 (x := v i) (y := v 2) (by simp) (by simp)
          (by rwa [hc', hc']) hA
      refine ⟨⟨⟨mem_fronts.2 ⟨?_, fun i => ?_⟩, h2⟩, htk⟩, hv, hcol, rfl⟩
      · convert isOrderedFace_comp hv' (e := (![0, 1, 2] : Fin 3 → Fin 5)) (by decide) using 1
        funext i; fin_cases i <;> rfl
      · fin_cases i
        · exact ⟨hd 0 (by decide), congrArg Fin.val (hc' 0)⟩
        · exact ⟨hd 1 (by decide), congrArg Fin.val (hc' 1)⟩
        · exact ⟨hA, congrArg Fin.val (hc' 2)⟩
  · exact (congrFun (ite_ne_right_iff.1 h).1 1).trans hk

/-- **The inverse values round a triangle cancel at an edge.** -/
theorem inv_roundValue_cancel (hσ : σ ∈ K.faces) (hσX : ↑σ ⊆ X) (hσ3 : σ.card = 3)
    (u : E → E → ℝ) (j : Fin 3) (hj : j ≠ 2) (k : Fin 2 → E) :
    ∑ t ∈ ({t ∈ fronts hD (centreColour K c) (centresIn K c X) | t 2 = c σ} : Finset _)
      with t ∘ j.succAbove = k, (roundValue hD ω.toFun (centreColour K c) u t)⁻¹ = 0 := by
  classical
  rcases Finset.eq_empty_or_nonempty
    ({t ∈ ({t ∈ fronts hD (centreColour K c) (centresIn K c X) | t 2 = c σ} : Finset _) |
      t ∘ j.succAbove = k}) with h | ⟨t₀, ht₀⟩
  · rw [h, Finset.sum_empty]
  simp only [Finset.mem_filter] at ht₀
  obtain ⟨⟨hf₀, h₀2⟩, hk⟩ := ht₀
  have hk1 : k 1 = c σ := by
    rw [← hk, ← h₀2]
    fin_cases j
    exacts [rfl, rfl, absurd rfl hj]
  refine sum_inv_eq_zero ?_ (roundValue_cancel hdim hbdry hσ hσX u hj hk1)
  -- two fronts through the edge
  have hflag : ∀ {t : Fin 3 → E}, t ∈ fronts hD (centreColour K c) (centresIn K c X) →
      t 2 = c σ → ∃ (x : E) (e : Finset E), {x} ∈ K.faces ∧ e ∈ K.faces ∧ {x} ⊂ e ∧ e ⊂ σ ∧
        e.card = 2 ∧ t = ![c {x}, c e, c σ] := fun {t} ht ht2 => by
    obtain ⟨x, e, τ, hx, he, hτ, hxe, heτ, -, he2, -, rfl⟩ := exists_faces_of_front hc ht
    obtain rfl := hc.injOn hτ hσ ht2
    exact ⟨x, e, hx, he, hxe, heτ, he2, rfl⟩
  obtain ⟨x₀, e₀, hx₀, he₀, hxe₀, heσ₀, he₀2, rfl⟩ := hflag hf₀ h₀2
  fin_cases j
  · refine le_of_le_of_eq ((Finset.card_le_card (t := e₀.image fun x => ![c {x}, c e₀, c σ])
      fun t ht => ?_).trans Finset.card_image_le) he₀2
    simp only [Finset.mem_filter] at ht
    obtain ⟨x, e, hx, he, hxe, -, -, rfl⟩ := hflag ht.1.1 ht.1.2
    obtain rfl := hc.injOn he he₀ (congrFun (ht.2.trans hk.symm) 0)
    exact Finset.mem_image.2 ⟨x, hxe.subset (Finset.mem_singleton_self x), rfl⟩
  · have hx₀σ : x₀ ∈ σ := (hxe₀.trans heσ₀).subset (Finset.mem_singleton_self x₀)
    refine le_of_le_of_eq ((Finset.card_le_card
      (t := (σ.erase x₀).image fun y => ![c {x₀}, c {x₀, y}, c σ]) fun t ht => ?_).trans
      Finset.card_image_le) (by rw [Finset.card_erase_of_mem hx₀σ, hσ3])
    simp only [Finset.mem_filter] at ht
    obtain ⟨x, e, hx, he, hxe, heσ, he2, rfl⟩ := hflag ht.1.1 ht.1.2
    obtain rfl : x = x₀ :=
      Finset.singleton_inj.1 (hc.injOn hx hx₀ (congrFun (ht.2.trans hk.symm) 0))
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 he2
    have hm := hxe.subset (Finset.mem_singleton_self x)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl
    · exact Finset.mem_image.2 ⟨b, Finset.mem_erase.2 ⟨hab.symm, heσ.subset (by simp)⟩, rfl⟩
    · exact Finset.mem_image.2 ⟨a, Finset.mem_erase.2 ⟨hab, heσ.subset (by simp)⟩,
        by rw [Finset.pair_comm]⟩
  · exact absurd rfl hj

variable {hc₁ : IsCentreMap (derived K c hc) c₁}
  {g : (Fin 4 → ℝ) → E} {α β : (Fin 2 → ℝ) → E}

/-- **The circle round a triangle.** -/
theorem sum_circleTurn_eq (hσ : σ ∈ K.faces) (hσX : ↑σ ⊆ X)
    (hg : IsTriangleChart hc₁ X σ g α β) {v : Fin 5 → E} (hv : (derived K c hc).IsOrderedFace v)
    (hvcol : centreColour K c ∘ v = id) (hv2 : v 2 = c σ) {y₁ : E}
    (hy₁ : y₁ ∈ openFace ({c σ, c₁ {c σ, v 3}, c₁ {c σ, v 3, v 4}} : Finset E))
    (hn₁ : ‖Function.invFunOn β (plBall 2) y₁‖ < 1 / 2) :
    ∑ w ∈ listings 4 hD with centreColour K c ∘ w = id ∧ ![w 0, w 1, w 2] = ![v 0, v 1, v 2],
      (ω.toFun w : ℝ) * (Complex.segTurn (squareCoord β) (c₁ {c σ, w 3}) (c₁ {c σ, w 3, w 4}) +
        Complex.segTurn (squareCoord β) (c₁ {c σ, w 3, w 4}) (c₁ {c σ, w 4})) =
      (ω.toFun v : ℝ) * turn3 (squareCoord β) y₁ (c σ) (c₁ {c σ, v 3}) (c₁ {c σ, v 3, v 4}) := by
  classical
  set S := {w ∈ listings 4 hD | centreColour K c ∘ w = id ∧
    ![w 0, w 1, w 2] = ![v 0, v 1, v 2]} with hSdef
  have hSmem : ∀ w ∈ S, (derived K c hc).IsOrderedFace w ∧
      (∀ i, centreColour K c (w i) = i) ∧ w 0 = v 0 ∧ w 1 = v 1 ∧ w 2 = c σ := fun w hw => by
    obtain ⟨hw, hcol, hwv⟩ := Finset.mem_filter.1 hw
    exact ⟨mem_listings.1 hw, congrFun hcol, congrFun hwv 0, congrFun hwv 1,
      (congrFun hwv 2).trans hv2⟩
  have hO : c₁ {c σ} = c σ := hc₁.apply_singleton (singleton_mem_derived.2 ⟨σ, hσ, rfl⟩)
  -- the chains around the centre
  have hup : ∀ w ∈ S, ∀ r : Finset E, r ⊆ {c σ, w 3, w 4} → c σ ∈ r →
      r ∈ (derived K c hc).faces ∧ r ∈ upChains K c σ := by
    intro w hw r hr hσr
    obtain ⟨hwo, hcol, -, -, hw2⟩ := hSmem w hw
    refine ⟨(derived K c hc).down_closed hwo.2
      (hr.trans (by simp [Finset.insert_subset_iff, ← hw2]))
      ⟨_, hσr⟩, hσr, fun τ hτ hm => ?_⟩
    obtain ⟨x, hx, hxw⟩ := exists_flag_eq hdim hwo (funext hcol)
    have hi : ∀ i, (Finset.Iic i).image x ∈ K.faces := image_Iic_mem hx
    have hσ' : (Finset.Iic 2).image x = σ :=
      hc.injOn (hi 2) hσ ((congrFun hxw 2).trans hw2)
    obtain ⟨i, hi2, hτi⟩ : ∃ i : Fin 5, 2 ≤ i ∧ c τ = w i := by
      have := hr hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h | h | h
      exacts [⟨2, le_rfl, h.trans hw2.symm⟩, ⟨3, by decide, h⟩, ⟨4, by decide, h⟩]
    rw [← hσ', hc.injOn hτ (hi i) (hτi.trans (congrFun hxw i).symm)]
    exact Finset.image_subset_image (Finset.Iic_subset_Iic.2 hi2)
  have hchain : ∀ w ∈ S, ∀ x ∈ ({w 3, w 4} : Finset E),
      IsFaceChain (derived K c hc) {{c σ}, {c σ, x}, {c σ, w 3, w 4}} ∧
        ↑({{c σ}, {c σ, x}, {c σ, w 3, w 4}} : Finset (Finset E)) ⊆ upChains K c σ := by
    intro w hw x hx
    have h₁ : ({c σ} : Finset E) ⊆ {c σ, x} := by simp
    have h₂ : ({c σ, x} : Finset E) ⊆ {c σ, w 3, w 4} :=
      Finset.insert_subset (by simp) (Finset.singleton_subset_iff.2 (by simp at hx ⊢; tauto))
    have m₁ := hup w hw {c σ} (h₁.trans h₂) (by simp)
    have m₂ := hup w hw _ h₂ (by simp)
    have m₃ := hup w hw _ subset_rfl (by simp)
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨m₁.1, m₂.1, m₃.1⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨⟨.inl subset_rfl, .inl h₁, .inl (h₁.trans h₂)⟩,
        ⟨.inr h₁, .inl subset_rfl, .inl h₂⟩, .inr (h₁.trans h₂), .inr h₂, .inl subset_rfl⟩
    · simp only [Finset.coe_insert, Finset.coe_singleton, Set.insert_subset_iff,
        Set.singleton_subset_iff]
      exact ⟨m₁.2, m₂.2, m₃.2⟩
  have himg : ∀ w : Fin 5 → E, ∀ x,
      ({{c σ}, {c σ, x}, {c σ, w 3, w 4}} : Finset (Finset E)).image c₁ =
        {c σ, c₁ {c σ, x}, c₁ {c σ, w 3, w 4}} := fun w x => by simp [hO]
  have hswap : ∀ w : Fin 5 → E, ({c σ, c₁ {c σ, w 3, w 4}, c₁ {c σ, w 4}} : Finset E) =
      {c σ, c₁ {c σ, w 4}, c₁ {c σ, w 3, w 4}} := fun w => by ext; simp; tauto
  have hface : ∀ w ∈ S, ∀ x ∈ ({w 3, w 4} : Finset E),
      ({c σ, c₁ {c σ, x}, c₁ {c σ, w 3, w 4}} : Finset E) ∈
          (derived (derived K c hc) c₁ hc₁).faces ∧
        convexHull ℝ (({c σ, c₁ {c σ, x}, c₁ {c σ, w 3, w 4}} : Finset E) : Set E) ⊆
          chainSet (derived K c hc) c₁ (upChains K c σ) := fun w hw x hx => by
    rw [← himg w x]
    exact ⟨mem_derived.2 ⟨_, (hchain w hw x hx).1, by simp, rfl⟩,
      fun y hy => mem_iUnion₂.2 ⟨_, hchain w hw x hx, hy⟩⟩
  -- the ends balance
  have hend : ∀ j : Fin 5, 2 < j → ∀ φ : E → ℝ,
      ∑ w ∈ S, (ω.toFun w : ℝ) * φ (w (j.succAbove 3)) = 0 := by
    intro j hj φ
    refine Eq.trans ?_ (sum_omit_centre_eq_zero (hD := hD) (ω := ω) hdim hbdry hσ hσX j
      (fun g => if ![g 0, g 1, g 2] = ![v 0, v 1, v 2] then φ (g 3) else 0) fun g h => ⟨2, ?_⟩)
    · have hlow : ∀ i : Fin 4, i ≤ 2 → j.succAbove i = i.castSucc := fun i hi =>
        Fin.succAbove_of_castSucc_lt _ _
          (lt_of_le_of_lt (Fin.castSucc_le_castSucc_iff.2 hi) hj)
      simp only [Function.comp_apply, hlow 0 (by decide), hlow 1 (by decide), hlow 2 (by decide),
        mul_ite, mul_zero]
      rw [← Finset.sum_filter, Finset.filter_filter, hSdef]
      rfl
    · exact (congrFun (ite_ne_right_iff.1 h).1 2).trans hv2
  have hvS : v ∈ S := Finset.mem_filter.2 ⟨mem_listings.2 hv, hvcol, rfl⟩
  have hne : ∀ w ∈ S, ∀ i j : Fin 5, i ≠ j → w i ≠ w j := fun w hw i j hij e =>
    hij ((hSmem w hw).1.1 e)
  -- the triangle through the point
  have hin : ∀ w ∈ S, c₁ {c σ, w 3, w 4} ∈
      ({c σ, c₁ {c σ, v 3}, c₁ {c σ, v 3, v 4}} : Finset E) → w = v := by
    intro w hw hm
    rw [← himg v (v 3), Finset.mem_image] at hm
    obtain ⟨r, hr, he⟩ := hm
    obtain rfl := hc₁.injOn ((hchain v hvS _ (by simp)).1.1 r hr)
      (hup w hw _ subset_rfl (by simp)).1 he
    have hsub : ({c σ, w 3, w 4} : Finset E) ⊆ {c σ, v 3, v 4} := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with h | h | h <;> rw [h] <;> simp [Finset.insert_subset_iff]
    have hsame : ∀ i : Fin 5, 2 < i → w i = v i := fun i hi => by
      have hm : w i ∈ ({c σ, v 3, v 4} : Finset E) := hsub (by
        fin_cases i <;> simp at hi ⊢)
      obtain ⟨l, hl⟩ : ∃ l, w i = v l := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        exacts [⟨2, h.trans hv2.symm⟩, ⟨3, h⟩, ⟨4, h⟩]
      have := congrArg (centreColour K c) hl
      rw [(hSmem w hw).2.1, (hSmem v hvS).2.1] at this
      rwa [← this] at hl
    obtain ⟨-, -, h0, h1, h2⟩ := hSmem w hw
    funext i
    fin_cases i
    exacts [h0, h1, h2.trans hv2.symm, hsame 3 (by decide), hsame 4 (by decide)]
  refine sum_segTurn_eq_turn3 (F := squareCoord β) (L := derived (derived K c hc) c₁ hc₁)
    (U := chainSet (derived K c hc) c₁ (upChains K c σ))
    (fun w hw => (hface w hw _ (by simp)).1) (fun w hw => hswap w ▸ (hface w hw _ (by simp)).1)
    (continuousOn_injOn_squareCoord hg.bijOn_up).1 (continuousOn_injOn_squareCoord hg.bijOn_up).2
    ?_ (fun φ => hend 4 (by decide) fun y => φ (c₁ {c σ, y}))
    (fun φ => hend 3 (by decide) fun y => φ (c₁ {c σ, y})) hvS hy₁ ?_
    (fun w hw e => hin w hw (by rw [← e]; simp)) ?_ ?_
  · rintro s - ⟨w, hw, rfl | rfl⟩
    exacts [(hface w hw _ (by simp)).2, hswap w ▸ (hface w hw _ (by simp)).2]
  · rw [← himg v (v 3), Finset.card_image_of_injOn (hc₁.injOn.mono (hchain v hvS _ (by simp)).1.1)]
    have h32 := hv2 ▸ hne v hvS 3 2 (by decide)
    have h42 := hv2 ▸ hne v hvS 4 2 (by decide)
    have h43 := hne v hvS 4 3 (by decide)
    refine Finset.card_eq_three.2 ⟨_, _, _, fun e => ?_, fun e => ?_, fun e => ?_, rfl⟩
    · have : v 3 ∈ ({c σ} : Finset E) := e ▸ (by simp)
      simp [h32] at this
    · have : v 4 ∈ ({c σ} : Finset E) := e ▸ (by simp)
      simp [h42] at this
    · have : v 4 ∈ ({c σ, v 3} : Finset E) := e ▸ (by simp)
      simp [h42, h43] at this
  · intro w hw e
    obtain rfl := hin w hw (by rw [← e]; simp)
    have h32 := hv2 ▸ hne w hw 3 2 (by decide)
    have h42 := hv2 ▸ hne w hw 4 2 (by decide)
    have h43 := hne w hw 4 3 (by decide)
    have hm : c₁ {c σ, w 4} ∈ ({c σ, c₁ {c σ, w 3}, c₁ {c σ, w 3, w 4}} : Finset E) :=
      e ▸ (by simp)
    rw [← himg w (w 3), Finset.mem_image] at hm
    obtain ⟨r, hr, he⟩ := hm
    obtain rfl := hc₁.injOn ((hchain w hw _ (by simp)).1.1 r hr)
      (hup w hw _ (by simp [Finset.insert_subset_iff]) (by simp)).1 he
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with h | h | h
    · have : w 4 ∈ ({c σ} : Finset E) := h ▸ (by simp)
      simp [h42] at this
    · have : w 4 ∈ ({c σ, w 3} : Finset E) := h ▸ (by simp)
      simp [h42, h43] at this
    · have : w 3 ∈ ({c σ, w 4} : Finset E) := h ▸ (by simp)
      simp [h32, h43.symm] at this
  · -- the segments are on the rim
    intro w hw y hy
    refine lt_of_lt_of_le (norm_toComplex_lt_one hn₁) ?_
    have hrim : ∀ x ∈ ({w 3, w 4} : Finset E), segment ℝ (c₁ {c σ, x}) (c₁ {c σ, w 3, w 4}) ⊆
        β '' plSphere 1 := by
      intro x hx y hy
      rw [hg.up_rim]
      refine mem_iUnion₂.2 ⟨({{c σ, x}, {c σ, w 3, w 4}} : Finset (Finset E)),
        ⟨⟨fun r hr => (hchain w hw x hx).1.1 r (Finset.mem_insert_of_mem hr),
          fun r hr q hq => (hchain w hw x hx).1.2 r (Finset.mem_insert_of_mem hr) q
            (Finset.mem_insert_of_mem hq)⟩, fun r hr => ⟨(hchain w hw x hx).2
              (Finset.mem_insert_of_mem hr), fun e => ?_⟩⟩,
        by simpa [convexHull_pair] using hy⟩
      obtain ⟨i, hi, hxi⟩ : ∃ i : Fin 5, i ≠ 2 ∧ w i ∈ r := by
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hr hx
        rcases hr with rfl | rfl
        · rcases hx with rfl | rfl
          exacts [⟨3, by decide, by simp⟩, ⟨4, by decide, by simp⟩]
        · exact ⟨3, by decide, by simp⟩
      rw [Set.mem_singleton_iff.1 e, Finset.mem_singleton, ← (hSmem w hw).2.2.2.2] at hxi
      exact hne w hw i 2 hi hxi
    obtain ⟨p, hp, rfl⟩ : y ∈ β '' plSphere 1 := hy.elim (fun h => hrim _ (by simp) h)
      fun h => hrim (w 4) (by simp) (by rwa [segment_symm])
    simpa [squareCoord, hg.bijOn_up.bijOn.injOn.leftInvOn_invFunOn hp.1]
      using one_le_norm_toComplex hp

end ShadowSignature
