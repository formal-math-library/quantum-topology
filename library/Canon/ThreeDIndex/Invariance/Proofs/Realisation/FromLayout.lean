/-
The model of an equivariant layout.
-/
import Canon.ThreeDIndex.Invariance.Proofs.Filling.Global
import Canon.ThreeDIndex.Invariance.Proofs.Filling.Quotient
import Canon.ThreeDIndex.Invariance.Proofs.Filling.Simplex
import Canon.ThreeDIndex.Invariance.Proofs.Realisation.Model

/-!
# The model of a layout

Each representative tetrahedron of an equivariant layout is mapped by the positions of its points
in thin wedges.  Glued points have the same position, every point of the open cone is a position,
and two points with one position are joined by gluings around their weights, so this is a model.

## Main definitions

* `SpineCalculus.Filling.Layout.OrbitData.model`: the model.

## Main results

* `SpineCalculus.Filling.Layout.OrbitData.eqvGen_simplexStep`: chains of gluings descend to the
  representatives.
-/

noncomputable section

open Set Function Hyperbolic Hyperbolic.SiteCells SpineCalculus.Realisation
open Finsupp (linearCombination)

namespace SpineCalculus.Filling

variable {ι G : Type*} [DecidableEq ι] [Group G] [MulAction G ι] {S : Sites ι} {ρ : S.Action G}
  {L : Layout ι} {κ ε : ℝ}

/-- Weights on numbered vertices are the weights of their coordinates. -/
theorem IsWeights.eq_weightsOf {v : Fin 4 → ι} (hv : Injective v) {c : ι →₀ ℝ}
    (hc : IsWeights (Finset.univ.image v) c) : weightsOf v (fun i => c (v i)) = c := by
  ext a
  by_cases ha : a ∈ Finset.univ.image v
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    exact weightsOf_apply hv _ i
  · rw [Finsupp.notMem_support_iff.1 fun h => ha (hc.support_subset h),
      Finsupp.notMem_support_iff.1 fun h => ha
        ((isWeights_weightsOf v fun i => hc.nonneg (v i)).support_subset h)]

omit [DecidableEq ι] in
/-- The total of the weights of coordinates is their sum. -/
theorem sum_weightsOf (v : Fin 4 → ι) (x : Fin 4 → ℝ) :
    linearCombination ℝ (fun _ : ι => (1 : ℝ)) (weightsOf v x) = ∑ i, x i := by
  simp [weightsOf_eq_sum]

namespace Layout.OrbitData

variable (O : L.OrbitData ρ) (hE : L.IsEquivariant ρ) (hL : IsLayout S L)

include hE hL

/-- The moved numbering runs once through the moved vertices. -/
theorem injective_and_image_smul (g : G) (t : O.Tet) :
    Injective (fun i => g • O.vertex t i) ∧
      Finset.univ.image (fun i => g • O.vertex t i) = L.verts (moveNode g (O.node t)) :=
  have h := (O.isNumbering t).smul hE (O.isTet t) g
  ⟨h.injective hL (hE.isTet (O.isTet t) g).1, h.image_eq⟩

omit hE hL in
/-- The two sides of a moved face have one triangle. -/
theorem image_side (g : G) (f : O.Face) :
    (Finset.univ.erase (O.side (f, true)).2).image
        (fun i => (g * O.deck f) • O.vertex (O.side (f, true)).1 i) =
      (Finset.univ.erase (O.side (f, false)).2).image
        (fun i => g • O.vertex (O.side (f, false)).1 i) := by
  have he : Finset.univ.erase (O.side (f, true)).2 =
      (Finset.univ.erase (O.side (f, false)).2).image (O.perm f) := by
    rw [Finset.image_erase (O.perm f).injective, Finset.image_univ_equiv, O.perm_apex]
  rw [he, Finset.image_image]
  refine Finset.image_congr fun b hb => ?_
  simp only [comp_apply, mul_smul]
  rw [O.vertex_glue f b (Finset.ne_of_mem_erase hb)]

/-- The sides of a moved face are mates at their triangle. -/
theorem mate_smul (g : G) (f : O.Face) :
    L.Mate S (moveNode g (O.node (O.side (f, false)).1))
      (moveNode (g * O.deck f) (O.node (O.side (f, true)).1))
      ((Finset.univ.erase (O.side (f, false)).2).image
        fun i => g • O.vertex (O.side (f, false)).1 i) := by
  have h := hE.mate hL (O.mate f) g
  rwa [← moveNode_mul, Finset.image_image] at h

/-- Weights on the triangle of a moved face make one step. -/
theorem simplexStep_face (g : G) (f : O.Face) {c : ι →₀ ℝ}
    (hc : c.support ⊆ (Finset.univ.erase (O.side (f, false)).2).image
      fun i => g • O.vertex (O.side (f, false)).1 i) :
    SimplexStep O.side O.perm
      ((O.side (f, false)).1, fun i => c (g • O.vertex (O.side (f, false)).1 i))
      ((O.side (f, true)).1, fun i => c ((g * O.deck f) • O.vertex (O.side (f, true)).1 i)) := by
  have h0 := (O.injective_and_image_smul hE hL g (O.side (f, false)).1).1
  have h1 := (O.injective_and_image_smul hE hL (g * O.deck f) (O.side (f, true)).1).1
  refine ⟨f, rfl, ?_, rfl, funext fun i => ?_⟩
  · by_contra hne
    obtain ⟨b, hb, e⟩ := Finset.mem_image.1 (hc (Finsupp.mem_support_iff.2 hne))
    exact Finset.ne_of_mem_erase hb (h0 e)
  obtain ⟨b, rfl⟩ := (O.perm f).surjective i
  show c ((g * O.deck f) • O.vertex (O.side (f, true)).1 (O.perm f b)) =
    c (g • O.vertex (O.side (f, false)).1 ((O.perm f).symm (O.perm f b)))
  rw [Equiv.symm_apply_apply]
  rcases eq_or_ne b (O.side (f, false)).2 with rfl | hb
  · rw [O.perm_apex]
    have z : ∀ {v : Fin 4 → ι} {a : Fin 4}, Injective v →
        c.support ⊆ (Finset.univ.erase a).image v → c (v a) = 0 := fun {v a} hv hs => by
      by_contra hne
      obtain ⟨b, hb, e⟩ := Finset.mem_image.1 (hs (Finsupp.mem_support_iff.2 hne))
      exact Finset.ne_of_mem_erase hb (hv e)
    have hc1 := hc
    rw [← O.image_side g f] at hc1
    exact (z h1 hc1).trans (z h0 hc).symm
  · rw [mul_smul, O.vertex_glue f b hb]

/-- **Chains of gluings around a support descend to the representatives.** -/
theorem eqvGen_simplexStep {σ : Finset ι} {u u' : Node ι} (h : L.Conn S σ u u') {c : ι →₀ ℝ}
    (hc : c.support ⊆ σ) :
    (L.IsTet S u ↔ L.IsTet S u') ∧ ∀ p p' : G × O.Tet, moveNode p.1 (O.node p.2) = u →
      moveNode p'.1 (O.node p'.2) = u' →
      Relation.EqvGen (SimplexStep O.side O.perm)
        (p.2, fun i => c (p.1 • O.vertex p.2 i)) (p'.2, fun i => c (p'.1 • O.vertex p'.2 i)) := by
  induction h with
  | rel u u' h =>
    obtain ⟨t, hσ, hm⟩ := h
    obtain ⟨htu, htu', hts, ht3⟩ : L.IsTet S u ∧ L.IsTet S u' ∧ t ⊆ L.verts u ∧ t.card = 3 := by
      rcases hm with h | h <;> obtain ⟨⟨h1, h2, -⟩, h3, h4, h5⟩ := hL.glued_spec h
      exacts [⟨h1, h2, h3, h5⟩, ⟨h2, h1, h4, h5⟩]
    refine ⟨iff_of_true htu htu', fun p p' hp hp' => ?_⟩
    obtain ⟨hinj, himg⟩ := O.injective_and_image_smul hE hL p.1 p.2
    rw [hp] at himg
    set w := fun i => p.1 • O.vertex p.2 i
    obtain ⟨a, ha⟩ : ∃ a, w a ∉ t := by
      by_contra! hall
      have := Finset.card_le_card (fun x hx => by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
        exact hall i : Finset.univ.image w ⊆ t)
      rw [Finset.card_image_of_injective _ hinj, ht3, Finset.card_univ, Fintype.card_fin] at this
      omega
    have hta : t = (Finset.univ.erase a).image w := Finset.eq_of_subset_of_card_le (fun x hx => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (himg.symm ▸ hts hx : x ∈ Finset.univ.image w)
      exact Finset.mem_image_of_mem w (Finset.mem_erase.2 ⟨fun e => ha (e ▸ hx),
        Finset.mem_univ i⟩)) (by simp [Finset.card_image_of_injective _ hinj, ht3])
    obtain ⟨⟨f, b⟩, hf⟩ := O.side.surjective (p.2, a)
    have huniq := hL.existsUnique_mate htu hts ht3
    have hrep := fun q (hq : moveNode q.1 (O.node q.2) = u') =>
      (O.existsUnique_moveNode u' htu').unique (y₁ := p') (y₂ := q) hp' hq
    cases b with
    | false =>
      have h1 : (O.side (f, false)).1 = p.2 := by rw [hf]
      have h2 : (O.side (f, false)).2 = a := by rw [hf]
      have hm' := O.mate_smul hE hL p.1 f
      rw [h1, h2, hp, ← hta] at hm'
      have e := hrep (p.1 * O.deck f, (O.side (f, true)).1) (huniq.unique hm' hm)
      have := O.simplexStep_face hE hL p.1 f (c := c) (by rw [h1, h2, ← hta]; exact hc.trans hσ)
      rw [h1] at this
      rw [e]
      exact .rel _ _ this
    | true =>
      have h1 : (O.side (f, true)).1 = p.2 := by rw [hf]
      have h2 : (O.side (f, true)).2 = a := by rw [hf]
      have himage := O.image_side (p.1 * (O.deck f)⁻¹) f
      rw [inv_mul_cancel_right, h1, h2, ← hta] at himage
      have hm' := O.mate_smul hE hL (p.1 * (O.deck f)⁻¹) f
      rw [inv_mul_cancel_right, h1, hp, ← himage] at hm'
      have e := hrep (p.1 * (O.deck f)⁻¹, (O.side (f, false)).1) (huniq.unique hm'.symm hm)
      have := O.simplexStep_face hE hL (p.1 * (O.deck f)⁻¹) f (c := c)
        (himage ▸ hc.trans hσ)
      rw [inv_mul_cancel_right, h1] at this
      rw [e]
      exact .symm _ _ (.rel _ _ this)
  | refl u =>
    refine ⟨Iff.rfl, fun p p' hp hp' => ?_⟩
    have hu : L.IsTet S u := hp ▸ (hE.isTet (O.isTet p.2) p.1).1
    rw [(O.existsUnique_moveNode u hu).unique (y₁ := p) (y₂ := p') hp hp']
    exact .refl _
  | symm u u' _ ih =>
    exact ⟨ih.1.symm, fun p p' hp hp' => .symm _ _ (ih.2 p' p hp' hp)⟩
  | trans u v u' _ _ ih ih' =>
    refine ⟨ih.1.trans ih'.1, fun p p' hp hp' => ?_⟩
    obtain ⟨q, hq, -⟩ :=
      O.existsUnique_moveNode v (ih.1.1 (hp ▸ (hE.isTet (O.isTet p.2) p.1).1))
    exact .trans _ _ _ (ih.2 p q hp hq) (ih'.2 q p' hq hp')

omit hE hL in
/-- Coordinates of a tetrahedron are weights on its vertices. -/
theorem isWeights_vertex (t : O.Tet) {x : Fin 4 → ℝ} (hx : ∀ i, 0 ≤ x i) :
    IsWeights (L.verts (O.node t)) (weightsOf (O.vertex t) x) :=
  (O.isNumbering t).image_eq ▸ isWeights_weightsOf (O.vertex t) hx

omit hE in
/-- Two coordinates of a point off the vertices are not zero. -/
theorem two_le_card_support (t : O.Tet) {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4))
    (hlt : ∀ a, x a < 1) : 2 ≤ (weightsOf (O.vertex t) x).support.card := by
  have hinj := (O.isNumbering t).injective hL (O.isTet t)
  obtain ⟨a, ha⟩ : ∃ a, x a ≠ 0 := by
    by_contra! h
    simpa [h] using hx.2
  obtain ⟨b, hba, hb⟩ : ∃ b, b ≠ a ∧ x b ≠ 0 := by
    by_contra! h
    have := hx.2
    rw [Finset.sum_eq_single a (fun b _ hb => h b hb) (by simp)] at this
    exact (hlt a).ne this
  exact Finset.one_lt_card.2 ⟨O.vertex t a, by simpa [weightsOf_apply hinj] using ha,
    O.vertex t b, by simpa [weightsOf_apply hinj] using hb, fun e => hba (hinj e).symm⟩

end Layout.OrbitData

namespace Layout.OrbitData

variable (O : L.OrbitData ρ) (hE : L.IsEquivariant ρ) (h : IsSlim S L κ ε)

include hE h

omit hE in
/-- The positions of a tetrahedron lie in the open cone off the vertices. -/
theorem position_mem_future (t : O.Tet) {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4))
    (hlt : ∀ a, x a < 1) :
    L.position S κ (O.node t) (weightsOf (O.vertex t) x) ∈ future :=
  h.position_mem_future (O.isTet t) (O.isWeights_vertex t hx.1)
    (O.two_le_card_support h.isLayout t hx hlt)

/-- Glued points have one position. -/
theorem position_glue (f : O.Face) {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4))
    (h0 : x (O.side (f, false)).2 = 0) :
    ρ.rep (O.deck f) (L.position S κ (O.node (O.side (f, true)).1)
        (weightsOf (O.vertex (O.side (f, true)).1) (x ∘ (O.perm f).symm))) =
      L.position S κ (O.node (O.side (f, false)).1)
        (weightsOf (O.vertex (O.side (f, false)).1) x) := by
  have hL := h.isLayout
  set v := O.vertex (O.side (f, false)).1
  rw [← hE.position_rep hL κ (O.isTet _), mapDomain_weightsOf]
  have hw : weightsOf (fun i => O.deck f • O.vertex (O.side (f, true)).1 i)
      (x ∘ (O.perm f).symm) = weightsOf v x := by
    rw [← weightsOf_comp_perm _ (O.perm f), show (x ∘ (O.perm f).symm) ∘ O.perm f = x from
      funext fun b => congrArg x ((O.perm f).symm_apply_apply b),
      weightsOf_eq_sum, weightsOf_eq_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rcases eq_or_ne b (O.side (f, false)).2 with rfl | hb
    · simp [h0]
    · rw [comp_apply, O.vertex_glue f b hb]
  rw [hw]
  refine (h.position_eq_of_mate (O.mate f) ⟨(isWeights_weightsOf v hx.1).nonneg, ?_⟩).symm
  intro a ha
  obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 ((isWeights_weightsOf v hx.1).support_subset ha)
  refine Finset.mem_image_of_mem v (Finset.mem_erase.2 ⟨fun e => ?_, Finset.mem_univ b⟩)
  subst e
  rw [Finsupp.mem_support_iff,
    weightsOf_apply ((O.isNumbering _).injective hL (O.isTet _))] at ha
  exact ha h0

/-- Every ray of the open cone is met. -/
theorem exists_position_eq {y : Space} (hy : y ∈ future) :
    ∃ t, ∃ x ∈ stdSimplex ℝ (Fin 4), ∃ (γ : G) (c : ℝ), 0 < c ∧ (∀ a, x a < 1) ∧
      ρ.rep γ (L.position S κ (O.node t) (weightsOf (O.vertex t) x)) = c • y := by
  have hL := h.isLayout
  obtain ⟨u, d, hu, hd, he⟩ := h.exists_position hy
  obtain ⟨⟨g, t⟩, hgt, -⟩ := O.existsUnique_moveNode u hu
  subst hgt
  obtain ⟨hinj, himg⟩ := O.injective_and_image_smul hE hL g t
  set w := fun i => g • O.vertex t i
  have hdw : weightsOf w (fun i => d (w i)) = d := IsWeights.eq_weightsOf hinj (himg.symm ▸ hd)
  set r := ∑ i, d (w i)
  have hr : 0 < r := by
    refine (Finset.sum_nonneg fun i _ => hd.nonneg (w i)).lt_of_ne' fun hr => hy.2.ne' ?_
    have h0 : (fun i => d (w i)) = 0 := funext fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hd.nonneg (w i)).1 hr i (Finset.mem_univ i)
    have hd0 : d = 0 := by rw [← hdw, h0, map_zero]
    have := L.position_smul S κ (moveNode g (O.node t)) d (r := 0) le_rfl
    rw [zero_smul, zero_smul, ← hd0, he] at this
    simp [this, quad]
  set x : Fin 4 → ℝ := r⁻¹ • fun i => d (w i) with hxdef
  have hx : x ∈ stdSimplex ℝ (Fin 4) :=
    ⟨fun i => mul_nonneg (inv_nonneg.2 hr.le) (hd.nonneg (w i)),
      by simp [hxdef, ← Finset.mul_sum, r, inv_mul_cancel₀ hr.ne']⟩
  have hkey : ρ.rep g (L.position S κ (O.node t) (weightsOf (O.vertex t) x)) = r⁻¹ • y := by
    rw [← hE.position_rep hL κ (O.isTet t), mapDomain_weightsOf, hxdef, map_smul, hdw,
      L.position_smul S κ _ _ (inv_nonneg.2 hr.le), he]
  refine ⟨t, x, hx, g, r⁻¹, inv_pos.2 hr, fun a => ?_, hkey⟩
  by_contra! hle
  have hsingle : x = Pi.single a 1 := by
    have h1 : x a = 1 :=
      le_antisymm (hx.2 ▸ Finset.single_le_sum (fun i _ => hx.1 i) (Finset.mem_univ a)) hle
    funext b
    rcases eq_or_ne b a with rfl | hb
    · simpa using h1
    · have := Finset.add_le_sum (fun i _ => hx.1 i) (Finset.mem_univ a) (Finset.mem_univ b) hb.symm
      rw [hx.2] at this
      rw [Pi.single_eq_of_ne hb]
      linarith [hx.1 b]
  have ha : O.vertex t a ∈ L.verts (O.node t) :=
    (O.isNumbering t).image_eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ a)
  rw [hsingle, weightsOf_single, h.position_single (O.isTet t) ha zero_le_one, one_smul] at hkey
  have := congrArg quad hkey
  rw [ρ.quad_rep, hL.null, quad_smul] at this
  exact (mul_pos (pow_pos (inv_pos.2 hr) 2) hy.2).ne this

/-- Points with one ray are joined by gluings. -/
theorem eqvGen_of_position_eq {t t' : O.Tet} {x x' : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4))
    (hx' : x' ∈ stdSimplex ℝ (Fin 4)) (hlt : ∀ a, x a < 1) (γ : G) {r : ℝ} (hr : 0 < r)
    (he : ρ.rep γ (L.position S κ (O.node t) (weightsOf (O.vertex t) x)) =
      r • L.position S κ (O.node t') (weightsOf (O.vertex t') x')) :
    Relation.EqvGen (SimplexStep O.side O.perm) (t, x) (t', x') := by
  have hL := h.isLayout
  have hfut := ρ.rep_mem_future γ _ (O.position_mem_future h t hx hlt)
  rw [← hE.position_rep hL κ (O.isTet t), mapDomain_weightsOf] at hfut he
  rw [← L.position_smul S κ _ _ hr.le, ← map_smul] at he
  obtain ⟨hinj, himg⟩ := O.injective_and_image_smul hE hL γ t
  obtain ⟨hw, hconn⟩ := h.position_injective_global (hE.isTet (O.isTet t) γ).1 (O.isTet t')
    (himg ▸ isWeights_weightsOf _ hx.1)
    (O.isWeights_vertex t' fun i => mul_nonneg hr.le (hx'.1 i)) hfut he
  have hr1 : r = 1 := by
    have := congrArg (linearCombination ℝ fun _ : ι => (1 : ℝ)) hw
    rw [sum_weightsOf, sum_weightsOf, hx.2] at this
    simpa [← Finset.mul_sum, hx'.2] using this.symm
  have := (O.eqvGen_simplexStep hE hL hconn Finset.Subset.rfl).2 (γ, t) (1, t') rfl (moveNode_one _)
  convert this using 2
  · exact funext fun i => (weightsOf_apply hinj x i).symm
  · funext i
    rw [hw, one_smul, weightsOf_apply ((O.isNumbering t').injective hL (O.isTet t')), hr1]
    simp

omit hE in
/-- One size of straight corners serves all representatives. -/
theorem exists_cornerSize : ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 3 ∧ ∀ t a, ∀ x ∈ stdSimplex ℝ (Fin 4),
    1 - θ ≤ x a → ∀ l ∈ Icc (0 : ℝ) 1,
      L.position S κ (O.node t) (weightsOf (O.vertex t) (l • x + (1 - l) • Pi.single a 1)) =
        l • L.position S κ (O.node t) (weightsOf (O.vertex t) x) +
          (1 - l) • S.site (O.vertex t a) := by
  obtain ⟨θ, hθ, hθ3⟩ := ((Filter.eventually_all.2 fun t : O.Tet =>
    exists_corner (L := L) (S := S) κ (O.node t) (O.vertex t)).and
      (Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 3 by norm_num))).exists
  refine ⟨θ, hθ3.1, hθ3.2, fun t a x hx hxa l hl => ?_⟩
  rw [hθ t a x hx hxa l hl, weightsOf_single, h.position_single (O.isTet t)
    ((O.isNumbering t).image_eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ a)) zero_le_one,
    one_smul]

/-- **The model of a layout:** its representatives, mapped by the positions in thin wedges. -/
def model (hone : ∀ ⦃a b⦄, a ≠ b → 1 ≤ polar (S.site a) (S.site b)) : Realisation.Model S ρ where
  Tet := O.Tet
  Face := O.Face
  side := O.side
  perm := O.perm
  perm_apex := O.perm_apex
  sign_perm := O.sign_perm
  deck := O.deck
  vertex := O.vertex
  vertex_glue := O.vertex_glue
  map := fun t x => L.position S κ (O.node t) (weightsOf (O.vertex t) x)
  θ := (O.exists_cornerSize h).choose
  θ_pos := (O.exists_cornerSize h).choose_spec.1
  θ_le := (O.exists_cornerSize h).choose_spec.2.1
  null := h.isLayout.null
  one_le_polar := hone
  continuousOn_map := fun t =>
    (L.continuous_and_isStraightAt_position S κ (O.node t) (O.vertex t)).1.continuousOn
  map_corner := (O.exists_cornerSize h).choose_spec.2.2
  map_mem_future := fun t _ hx hlt => O.position_mem_future h t hx hlt
  map_glue := fun f _ hx h0 => O.position_glue hE h f hx h0
  exists_map_eq := fun _ hy => O.exists_position_eq hE h hy
  eqvGen_of_map_eq := fun _ _ _ hx _ hx' hlt _ γ _ hr he =>
    O.eqvGen_of_position_eq hE h hx hx' hlt γ hr he

end Layout.OrbitData

end SpineCalculus.Filling

end
