/-
Weights on the triangles of a polyhedron as chains of a subdivision.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Orientable.SignedSubdivision
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Setting.FacetConnected

/-!
# Cycles on a subdivision of a signed polyhedron

Let `R` subdivide a complex `T` of dimension two whose triangles are signed.  A weight of the
triangles of `T` gives a triangle of `R` the signed weight of the triangle around it.  If the
signed weights add up to zero at each edge of `T`, so they do at each edge of `R`, and each such
chain of `R` comes from a weight.

## Main results

* `ShadowSignature.regionChain`: the chain of a weight.
* `ShadowSignature.sum_regionChain_eq_zero`: it is a cycle.
* `ShadowSignature.exists_regionWeight`: every cycle is one.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines
open HandleCalculus HandleCalculus.Shadow

namespace ShadowSignature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {T R : SimplicialComplex ℝ E} {ε : T.RegionOrientation} {m : Finset E → ℝ}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The entries of a triple. -/
theorem image_triple (a x y : E) : Finset.univ.image ![a, x, y] = ({a, x, y} : Finset E) := by
  ext z; simp [Fin.exists_fin_succ, eq_comm]

open Classical in
/-- The weight of the triangle around three points, with the sign of their listing in it. -/
def regionChain (T : SimplicialComplex ℝ E) (ε : T.RegionOrientation) (m : Finset E → ℝ)
    (v : Fin 3 → E) : ℝ :=
  if h : ∃ p : Fin 3 → E, T.IsOrderedFace p ∧
      ∀ i, v i ∈ convexHull ℝ (Finset.univ.image p : Set E) then
    (ε.toFun h.choose * unitSign (baryDet T h.choose v) : ℤ) * m (Finset.univ.image h.choose)
  else 0

theorem unitSign_of_pos {d : ℝ} (h : 0 < d) : unitSign d = 1 := if_pos h

theorem unitSign_of_neg {d : ℝ} (h : d < 0) : unitSign d = -1 := if_neg h.not_gt

/-- An edge of a triangle lies in it. -/
theorem pair_convexHull_subset {t : Finset E} {x y : E} (hx : x ∈ convexHull ℝ (t : Set E))
    (hy : y ∈ convexHull ℝ (t : Set E)) :
    convexHull ℝ (({x, y} : Finset E) : Set E) ⊆ convexHull ℝ (t : Set E) :=
  convexHull_min (by
    intro z hz
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
      mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    exacts [hx, hy]) (convex_convexHull ℝ _)

variable (hdim : ∀ s ∈ T.faces, s.card ≤ 3)
include hdim

/-- Three independent points lie in one triangle at most. -/
theorem eq_of_points {v : Fin 3 → E} (hv : R.IsOrderedFace v) {t t' : Finset E} (ht : t ∈ T.faces)
    (ht' : t' ∈ T.faces) (h : ∀ i, v i ∈ convexHull ℝ (t : Set E))
    (h' : ∀ i, v i ∈ convexHull ℝ (t' : Set E)) : t = t' := by
  have hsub : ((Finset.univ.image v : Finset E) : Set E) ⊆
      affineSpan ℝ ((t ∩ t' : Finset E) : Set E) := fun z hz => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
    refine convexHull_subset_affineSpan _ ?_
    rw [Finset.coe_inter]
    exact T.inter_subset_convexHull ht ht' ⟨h i, h' i⟩
  have hc := (R.indep hv.2).card_le_card_of_subset_affineSpan hsub
  rw [Finset.card_image_of_injective _ hv.1, Finset.card_univ, Fintype.card_fin] at hc
  have e₁ := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left (s₁ := t) (s₂ := t'))
    ((hdim t ht).trans hc)
  have e₂ := Finset.eq_of_subset_of_card_le (Finset.inter_subset_right (s₁ := t) (s₂ := t'))
    ((hdim t' ht').trans hc)
  exact e₁.symm.trans e₂

omit hdim in
/-- Independent points of a triangle have a determinant. -/
theorem baryDet_ne_zero_of_face {p v : Fin 3 → E} (hp : T.IsOrderedFace p)
    (hv : R.IsOrderedFace v) (hvp : ∀ i, v i ∈ convexHull ℝ (Finset.univ.image p : Set E)) :
    baryDet T p v ≠ 0 := by
  refine baryDet_ne_zero hp.2 hp.1 (fun _ hz => by simpa using hz)
    (fun i => Finset.mem_image_of_mem p (Finset.mem_univ i)) hvp ?_
  exact (R.indep hv.2).comp_embedding
    ⟨fun i => ⟨v i, Finset.mem_image_of_mem v (Finset.mem_univ i)⟩,
      fun _ _ h => hv.1 (congrArg Subtype.val h)⟩

/-- The chain read in any listing of the triangle around. -/
theorem regionChain_eq {p v : Fin 3 → E} (hp : T.IsOrderedFace p) (hv : R.IsOrderedFace v)
    (hvp : ∀ i, v i ∈ convexHull ℝ (Finset.univ.image p : Set E)) :
    regionChain T ε m v =
      (ε.toFun p * unitSign (baryDet T p v) : ℤ) * m (Finset.univ.image p) := by
  classical
  have h : ∃ q : Fin 3 → E, T.IsOrderedFace q ∧
      ∀ i, v i ∈ convexHull ℝ (Finset.univ.image q : Set E) := ⟨p, hp, hvp⟩
  have heq := eq_of_points hdim hv h.choose_spec.1.2 hp.2 h.choose_spec.2 hvp
  have hr : ∀ i, ∃ j, p j = h.choose i := fun i => by
    have := heq ▸ Finset.mem_image_of_mem h.choose (Finset.mem_univ i)
    simpa using this
  choose j hj using hr
  obtain ⟨π, hπ⟩ : ∃ π : Equiv.Perm (Fin 3), h.choose = p ∘ π :=
    ⟨Equiv.ofBijective j (Finite.injective_iff_bijective.1 fun a b e =>
      h.choose_spec.1.1 (by rw [← hj a, ← hj b, e])), funext fun i => (hj i).symm⟩
  rw [regionChain, dif_pos h, heq]
  congr 2
  rw [hπ, ε.toFun_comp_perm, baryDet_comp_left,
    unitSign_mul (baryDet_ne_zero_of_face hp hv hvp)]
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with e | e <;> simp [e]

variable (hsub : IsSubdivision R T)
include hsub

omit hdim in
/-- A triangle of a subdivision has a triangle around it. -/
theorem exists_listing_around (hdim : ∀ s ∈ T.faces, s.card ≤ 3) {v : Fin 3 → E}
    (hv : R.IsOrderedFace v) :
    ∃ p : Fin 3 → E, T.IsOrderedFace p ∧
      ∀ i, v i ∈ convexHull ℝ (Finset.univ.image p : Set E) := by
  obtain ⟨t, ht, hvt⟩ := hsub.exists_face _ hv.2
  have hc := (R.indep hv.2).card_le_card_of_subset_affineSpan
    (hvt.trans (convexHull_subset_affineSpan _))
  rw [Finset.card_image_of_injective _ hv.1, Finset.card_univ, Fintype.card_fin] at hc
  obtain ⟨p, hp, hpt⟩ := exists_listing ((hdim t ht).antisymm hc)
  exact ⟨p, ⟨hp, hpt ▸ ht⟩, fun i => hpt.symm ▸ hvt (by simp)⟩

variable (hR : R.faces.Finite)
include hR

omit hdim in
/-- Two triangles at an edge in one triangle lie on opposite sides. -/
theorem eq_or_baryDet_neg {p : Fin 3 → E} (hp : T.IsOrderedFace p) {x y a b : E}
    (ha : R.IsOrderedFace ![a, x, y]) (hb : R.IsOrderedFace ![b, x, y])
    (hap : ∀ i, ![a, x, y] i ∈ convexHull ℝ (Finset.univ.image p : Set E))
    (hbp : b ∈ convexHull ℝ (Finset.univ.image p : Set E)) :
    a = b ∨ baryDet T p ![a, x, y] * baryDet T p ![b, x, y] < 0 := by
  refine or_iff_not_imp_right.2 fun hge => ?_
  have hbp' : ∀ i, ![b, x, y] i ∈ convexHull ℝ (Finset.univ.image p : Set E) := fun i => by
    fin_cases i
    exacts [hbp, hap 1, hap 2]
  have hna := baryDet_ne_zero_of_face hp ha hap
  have hnb := baryDet_ne_zero_of_face hp hb hbp'
  obtain ⟨k, hk⟩ : ∃ k, 0 < baryDet T p ![a, x, y] * baryDet T p ![p k, x, y] := by
    by_contra! hcon
    have := mul_self_pos.2 hna
    nth_rw 2 [baryDet_expand hp.2 hp.1 rfl] at this
    rw [Finset.mul_sum] at this
    refine this.not_ge (Finset.sum_nonpos fun i _ => ?_)
    rw [mul_left_comm]
    exact mul_nonpos_of_nonneg_of_nonpos ((bary_spec hp.2 (hap 0)).1 _) (hcon i)
  have hxy : x ≠ y := fun e =>
    absurd (ha.1 (show ![a, x, y] 1 = ![a, x, y] 2 from e)) (by decide)
  obtain ⟨q, -, huniq⟩ := exists_side_triangle hR hsub.space_eq hsub.exists_face hp.2 hp.1 rfl hxy
    (R.down_closed ha.2 (by rw [image_triple]; exact Finset.subset_insert _ _)
      (Finset.insert_nonempty _ _)) (pair_convexHull_subset (hap 1) (hap 2)) k hk
  exact (huniq a ⟨ha, hap 0, mul_self_pos.2 hna⟩).trans
    (huniq b ⟨hb, hbp, (not_lt.1 hge).lt_of_ne (mul_ne_zero hna hnb).symm⟩).symm

/-- The third vertices of the triangles at an edge. -/
def apices (x y : E) : Finset E := by
  classical exact (hR.toFinset.biUnion id).filter fun a => R.IsOrderedFace ![a, x, y]

omit hdim hsub in
theorem mem_apices {x y a : E} : a ∈ apices hR x y ↔ R.IsOrderedFace ![a, x, y] := by
  classical
  rw [apices, Finset.mem_filter, and_iff_right_iff_imp]
  exact fun ha => Finset.mem_biUnion.2 ⟨_, hR.mem_toFinset.2 ha.2,
    Finset.mem_image_of_mem ![a, x, y] (Finset.mem_univ 0)⟩

omit hR in
/-- The face that carries an edge: the edge is on it or across it. -/
theorem exists_edgeCarrier {x y : E} (hxy : x ≠ y) (he : ({x, y} : Finset E) ∈ R.faces) :
    ∃ s ∈ T.faces, x ∈ convexHull ℝ (s : Set E) ∧ y ∈ convexHull ℝ (s : Set E) ∧
      (s.card = 2 ∨ s.card = 3) ∧
      (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ openFace s ∧
      ∀ t ∈ T.faces, x ∈ convexHull ℝ (t : Set E) → y ∈ convexHull ℝ (t : Set E) → s ⊆ t := by
  have hm : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ openFace ({x, y} : Finset E) :=
    ⟨fun _ => 1 / 2, fun _ _ => by norm_num, by norm_num [Finset.sum_pair hxy],
      by rw [Finset.sum_pair hxy]⟩
  obtain ⟨s, hs, hms⟩ := exists_face_mem_openFace T
    (hsub.space_eq ▸ openFace_subset_space (K := R) he hm)
  have h := convexHull_subset_of_mem_openFace (K := T) hsub.exists_face he hs hm
    (openFace_subset_convexHull s hms)
  have hx : x ∈ convexHull ℝ (s : Set E) := h (subset_convexHull ℝ _ (by simp))
  have hy : y ∈ convexHull ℝ (s : Set E) := h (subset_convexHull ℝ _ (by simp))
  refine ⟨s, hs, hx, hy, ?_, hms, fun t ht htx hty => face_subset_of_mem hs ht hms
    (pair_convexHull_subset htx hty (openFace_subset_convexHull _ hm))⟩
  have h2 : 2 ≤ s.card := by
    by_contra hlt
    obtain ⟨z, hz⟩ : ∃ z, s = {z} := Finset.card_eq_one.1 (by
      have := (T.nonempty_of_mem_faces hs).card_pos
      omega)
    rw [hz, Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] at hx hy
    exact hxy (hx.trans hy.symm)
  have := hdim s hs
  omega

omit [DecidableEq E] hdim hsub hR in
/-- The determinant at an edge on a side of a triangle. -/
theorem baryDet_side {s : Finset E} (hs : s ∈ T.faces) {p : Fin 3 → E} {x y : E}
    (hx : x ∈ convexHull ℝ (s : Set E)) (hy : y ∈ convexHull ℝ (s : Set E)) (hps : p 0 ∉ s)
    (a : E) :
    baryDet T p ![a, x, y] =
      bary T (p 0) a * (bary T (p 1) x * bary T (p 2) y - bary T (p 1) y * bary T (p 2) x) := by
  simp [baryDet, Matrix.det_fin_three, (bary_spec hs hx).2.1 _ hps, (bary_spec hs hy).2.1 _ hps]
  ring

omit hR in
/-- The triangles at an edge across a triangle lie in it. -/
theorem mem_of_card_three {x y : E} {s : Finset E} (hs3 : s.card = 3)
    (hmin : ∀ t ∈ T.faces, x ∈ convexHull ℝ (t : Set E) → y ∈ convexHull ℝ (t : Set E) → s ⊆ t)
    {a : E} (ha : R.IsOrderedFace ![a, x, y]) :
    ∀ i, ![a, x, y] i ∈ convexHull ℝ (s : Set E) := by
  obtain ⟨p, hp, hvp⟩ := exists_listing_around hsub hdim ha
  rw [Finset.eq_of_subset_of_card_le (hmin _ hp.2 (hvp 1) (hvp 2)) (by
    rw [hs3, Finset.card_image_of_injective _ hp.1]; simp)]
  exact hvp

/-- At an edge on a side the sum of a chain is the flux there, up to a sign. -/
theorem sum_regionChain_side (hT : T.faces.Finite) {x y u w : E} (hxy : x ≠ y)
    (he : ({x, y} : Finset E) ∈ R.faces) (huw : u ≠ w) (hs : ({u, w} : Finset E) ∈ T.faces)
    (hxs : x ∈ convexHull ℝ (({u, w} : Finset E) : Set E))
    (hys : y ∈ convexHull ℝ (({u, w} : Finset E) : Set E))
    (hmin : ∀ t ∈ T.faces, x ∈ convexHull ℝ (t : Set E) → y ∈ convexHull ℝ (t : Set E) →
      ({u, w} : Finset E) ⊆ t) :
    ∃ σ : ℝ, σ ≠ 0 ∧ ∑ a ∈ apices hR x y, regionChain T ε m ![a, x, y] =
      σ * ∑ᶠ z, (ε.toFun ![z, u, w] : ℝ) * m {z, u, w} := by
  classical
  have hpair := pair_convexHull_subset hxs hys
  set μ := bary T u x * bary T w y - bary T u y * bary T w x with hμ
  have hμ0 : μ ≠ 0 := fun h => by
    obtain ⟨-, -, hx1, hx2⟩ := bary_spec hs hxs
    obtain ⟨-, -, hy1, hy2⟩ := bary_spec hs hys
    rw [Finset.sum_pair huw] at hx1 hy1 hx2 hy2
    have e : bary T u x = bary T u y := by
      rw [hμ, show bary T w y = 1 - bary T u y by linarith,
        show bary T w x = 1 - bary T u x by linarith] at h
      linarith
    exact hxy (by rw [← hx2, ← hy2, e, show bary T w x = bary T w y by linarith])
  -- the apices of `T` at the carrier
  set Z := (hT.toFinset.biUnion id).filter fun z => T.IsOrderedFace ![z, u, w] with hZ
  have hmemZ : ∀ {z}, T.IsOrderedFace ![z, u, w] → z ∈ Z := fun {z} hz =>
    Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨_, hT.mem_toFinset.2 hz.2,
      Finset.mem_image_of_mem ![z, u, w] (Finset.mem_univ 0)⟩, hz⟩
  have hout : ∀ z, T.IsOrderedFace ![z, u, w] → z ∉ ({u, w} : Finset E) := fun z hz h => by
    rcases Finset.mem_insert.1 h with e | e
    · exact absurd (hz.1 (show ![z, u, w] 0 = ![z, u, w] 1 from e)) (by decide)
    · exact absurd (hz.1 (show ![z, u, w] 0 = ![z, u, w] 2 from Finset.mem_singleton.1 e))
        (by decide)
  have hsz : ∀ z, ({u, w} : Finset E) ⊆ Finset.univ.image ![z, u, w] := fun z => by
    rw [image_triple]; exact Finset.subset_insert _ _
  have hdet : ∀ z, T.IsOrderedFace ![z, u, w] → ∀ a,
      baryDet T ![z, u, w] ![a, x, y] = bary T z a * μ := fun z hz a =>
    baryDet_side hs hxs hys (hout z hz) a
  have hin : ∀ z a, a ∈ convexHull ℝ (Finset.univ.image ![z, u, w] : Set E) → ∀ i,
      ![a, x, y] i ∈ convexHull ℝ (Finset.univ.image ![z, u, w] : Set E) := fun z a ha i => by
    fin_cases i
    exacts [ha, convexHull_mono (Finset.coe_subset.2 (hsz z)) hxs,
      convexHull_mono (Finset.coe_subset.2 (hsz z)) hys]
  have hside : ∀ z, T.IsOrderedFace ![z, u, w] → ∃! a, R.IsOrderedFace ![a, x, y] ∧
      a ∈ convexHull ℝ (Finset.univ.image ![z, u, w] : Set E) := fun z hz => by
    have hz1 : bary T z z = 1 := by
      have := bary_eq (K := T) (T.down_closed hz.2 (Finset.singleton_subset_iff.2
        (Finset.mem_image_of_mem ![z, u, w] (Finset.mem_univ 0)))
        (Finset.singleton_nonempty _)) (w := fun _ => 1) (fun _ _ => zero_le_one) (by simp) z
      simpa using this
    have hk : baryDet T ![z, u, w] ![![z, u, w] 0, x, y] = μ := by
      rw [hdet z hz]
      simp [hz1]
    obtain ⟨a, ⟨ha, hat, -⟩, huniq⟩ := exists_side_triangle hR hsub.space_eq hsub.exists_face
      hz.2 hz.1 rfl hxy he (hpair.trans (convexHull_mono (Finset.coe_subset.2 (hsz z)))) 0
      (c := μ) (by rw [hk]; exact mul_self_pos.2 hμ0)
    refine ⟨a, ⟨ha, hat⟩, fun b hb => huniq b ⟨hb.1, hb.2, ?_⟩⟩
    have hne := baryDet_ne_zero_of_face hz hb.1 (hin z b hb.2)
    rw [hdet z hz] at hne ⊢
    rw [mul_left_comm]
    exact mul_pos (((bary_spec hz.2 hb.2).1 z).lt_of_ne (left_ne_zero_of_mul hne).symm)
      (mul_self_pos.2 hμ0)
  have hval : ∀ z, T.IsOrderedFace ![z, u, w] → ∀ a, R.IsOrderedFace ![a, x, y] →
      a ∈ convexHull ℝ (Finset.univ.image ![z, u, w] : Set E) →
      regionChain T ε m ![a, x, y] =
        (unitSign μ : ℝ) * ((ε.toFun ![z, u, w] : ℝ) * m {z, u, w}) := fun z hz a ha hat => by
    have hne := baryDet_ne_zero_of_face hz ha (hin z a hat)
    rw [regionChain_eq hdim hz ha (hin z a hat), hdet z hz, image_triple]
    rw [hdet z hz] at hne
    have hpos : 0 < bary T z a :=
      ((bary_spec hz.2 hat).1 z).lt_of_ne (left_ne_zero_of_mul hne).symm
    rw [show unitSign (bary T z a * μ) = unitSign μ by
      simp only [unitSign, mul_pos_iff_of_pos_left hpos]]
    push_cast
    ring
  refine ⟨(unitSign μ : ℝ), by rcases unitSign_eq_one_or μ with e | e <;> simp [e], ?_⟩
  rw [finsum_eq_sum_of_support_subset _ (s := Z) fun z hz => hmemZ (by_contra fun h => hz (by
    simp [ε.toFun_eq_zero _ h])), Finset.mul_sum]
  refine (Finset.sum_bij (fun z hz => (hside z (Finset.mem_filter.1 hz).2).choose)
    (fun z hz => ?_) (fun z hz z' hz' e => ?_) (fun a ha => ?_) fun z hz => ?_).symm
  · exact (mem_apices hR).2 (hside z (Finset.mem_filter.1 hz).2).choose_spec.1.1
  · have h := (hside z (Finset.mem_filter.1 hz).2).choose_spec.1
    have h' := (hside z' (Finset.mem_filter.1 hz').2).choose_spec.1
    rw [← e] at h'
    have heq := eq_of_points hdim h.1 (Finset.mem_filter.1 hz).2.2
      (Finset.mem_filter.1 hz').2.2 (hin z _ h.2) (hin z' _ h'.2)
    have hmem : z ∈ Finset.univ.image ![z', u, w] :=
      heq ▸ Finset.mem_image_of_mem ![z, u, w] (Finset.mem_univ 0)
    rw [image_triple, Finset.mem_insert] at hmem
    exact hmem.resolve_right (hout z (Finset.mem_filter.1 hz).2)
  · have ha' := (mem_apices hR).1 ha
    obtain ⟨p, hp, hvp⟩ := exists_listing_around hsub hdim ha'
    have hsp := hmin _ hp.2 (hvp 1) (hvp 2)
    obtain ⟨z, hz, hzs⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show ({u, w} : Finset E).card < (Finset.univ.image p).card by
        rw [Finset.card_pair huw, Finset.card_image_of_injective _ hp.1]; simp)
    have hzz : z ≠ u ∧ z ≠ w := by simpa using hzs
    have himg : Finset.univ.image ![z, u, w] = Finset.univ.image p := by
      rw [image_triple]
      refine Finset.eq_of_subset_of_card_le (Finset.insert_subset hz hsp) ?_
      rw [Finset.card_image_of_injective _ hp.1,
        Finset.card_insert_of_notMem (by simp [hzz]), Finset.card_pair huw]
      simp
    have hzT : T.IsOrderedFace ![z, u, w] := by
      refine ⟨fun i j h => ?_, himg ▸ hp.2⟩
      fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
    exact ⟨z, hmemZ hzT,
      ((hside z hzT).choose_spec.2 a ⟨ha', himg ▸ hvp 0⟩).symm⟩
  · have h := (hside z (Finset.mem_filter.1 hz).2).choose_spec.1
    exact (hval z (Finset.mem_filter.1 hz).2 _ h.1 h.2).symm

/-- **A weight with flux zero gives a cycle.** -/
theorem sum_regionChain_eq_zero (hT : T.faces.Finite)
    (hm : ∀ u w : E, ∑ᶠ z, (ε.toFun ![z, u, w] : ℝ) * m {z, u, w} = 0) {x y : E} :
    ∑ a ∈ apices hR x y, regionChain T ε m ![a, x, y] = 0 := by
  classical
  rcases (apices hR x y).eq_empty_or_nonempty with h0 | ⟨a₀, ha₀⟩
  · simp [h0]
  have ha₀' := (mem_apices hR).1 ha₀
  have hxy : x ≠ y := fun e =>
    absurd (ha₀'.1 (show ![a₀, x, y] 1 = ![a₀, x, y] 2 from e)) (by decide)
  have he : ({x, y} : Finset E) ∈ R.faces := R.down_closed ha₀'.2
    (by rw [image_triple]; exact Finset.subset_insert _ _) (Finset.insert_nonempty _ _)
  obtain ⟨s, hs, hxs, hys, hsc, hms, hmin⟩ := exists_edgeCarrier hdim hsub hxy he
  have hpair := pair_convexHull_subset hxs hys
  rcases hsc with hs2 | hs3
  · obtain ⟨u, w, huw, rfl⟩ := Finset.card_eq_two.1 hs2
    obtain ⟨σ, -, h⟩ := sum_regionChain_side hdim hsub hR hT (ε := ε) (m := m) hxy he huw hs hxs hys hmin
    rw [h, hm, mul_zero]
  · obtain ⟨p, hp, rfl⟩ := exists_listing hs3
    have hp' : T.IsOrderedFace p := ⟨hp, hs⟩
    have hall := fun a (ha : a ∈ apices hR x y) =>
      mem_of_card_three hdim hsub hs3 hmin ((mem_apices hR).1 ha)
    set d := fun a => baryDet T p ![a, x, y]
    -- the midpoint balances the vertices, so some are on each side
    have hmid : ∑ i, bary T (p i) ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) * d (p i) = 0 := by
      rw [← baryDet_expand hs hp rfl]
      have hb : ∀ j, bary T j ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) =
          (1 / 2) * bary T j x + (1 / 2) * bary T j y := fun j => by
        obtain ⟨hx0, hx3, hx1, hx2⟩ := bary_spec hs hxs
        obtain ⟨hy0, hy3, hy1, hy2⟩ := bary_spec hs hys
        have h := bary_eq (K := T) hs (w := fun z => (1 / 2) * bary T z x + (1 / 2) * bary T z y)
          (fun z _ => add_nonneg (mul_nonneg (by norm_num) (hx0 z))
            (mul_nonneg (by norm_num) (hy0 z)))
          (by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx1, hy1]; norm_num) j
        simp_rw [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, hx2, hy2] at h
        rw [h]
        split_ifs with hj
        · rfl
        · simp [hx3 j hj, hy3 j hj]
      simp only [baryDet, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hb]
      ring
    have hpos : ∀ i, 0 < bary T (p i) ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) := fun i =>
      (bary_pos_iff hs hms _).2 (Finset.mem_image_of_mem p (Finset.mem_univ i))
    have hd₀ : d a₀ ≠ 0 := baryDet_ne_zero_of_face hp' ha₀' (hall a₀ ha₀)
    obtain ⟨i, hi⟩ : ∃ i, d (p i) ≠ 0 := by
      by_contra! hz
      refine hd₀ ?_
      simp only [d] at hz ⊢
      rw [baryDet_expand hs hp rfl]
      simp [hz]
    -- one triangle on each side
    have hex : ∀ c : ℝ, (∃ k, 0 < c * d (p k)) → ∃ a ∈ apices hR x y, 0 < c * d a :=
      fun c ⟨k, hk⟩ => by
        obtain ⟨a, ⟨ha, -, hc⟩, -⟩ := exists_side_triangle hR hsub.space_eq hsub.exists_face hs hp
          rfl hxy he hpair k hk
        exact ⟨a, (mem_apices hR).2 ha, hc⟩
    obtain ⟨a, ha, hca⟩ := hex (d (p i)) ⟨i, mul_self_pos.2 hi⟩
    obtain ⟨b, hb, hcb⟩ := hex (-d (p i)) (by
      by_contra! hc
      have := Finset.sum_pos' (s := Finset.univ)
        (f := fun k => d (p i) * (bary T (p k) ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) * d (p k)))
        (fun k _ => by
          rw [mul_left_comm]
          exact mul_nonneg (hpos k).le (by linarith [hc k]))
        ⟨i, Finset.mem_univ _, by rw [mul_left_comm]; exact mul_pos (hpos i) (mul_self_pos.2 hi)⟩
      rw [← Finset.mul_sum, hmid, mul_zero] at this
      exact lt_irrefl _ this)
    have hab : a ≠ b := fun e => by rw [e] at hca; linarith
    have hopp : ∀ a b, a ∈ apices hR x y → b ∈ apices hR x y → a ≠ b → d a * d b < 0 :=
      fun a b ha hb hne => (eq_or_baryDet_neg hsub hR hp' ((mem_apices hR).1 ha)
        ((mem_apices hR).1 hb) (hall a ha) (hall b hb 0)).resolve_left hne
    have hset : apices hR x y = {a, b} := by
      ext c
      refine ⟨fun hc => ?_, fun hc => ?_⟩
      · by_contra hne
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hne
        nlinarith [hopp a b ha hb hab, hopp a c ha hc (Ne.symm hne.1),
          hopp b c hb hc (Ne.symm hne.2)]
      · rcases Finset.mem_insert.1 hc with rfl | hc
        exacts [ha, Finset.mem_singleton.1 hc ▸ hb]
    rw [hset, Finset.sum_pair hab, regionChain_eq hdim hp' ((mem_apices hR).1 ha) (hall a ha),
      regionChain_eq hdim hp' ((mem_apices hR).1 hb) (hall b hb)]
    have h := hopp a b ha hb hab
    rcases mul_neg_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp [d] at h1 h2 <;> simp [unitSign, h1, h2, h1.not_gt, h2.not_gt]

omit [DecidableEq E] hdim hR in
/-- The faces of the subdivision in a triangle cover it. -/
theorem space_restrict_hull {t : Finset E} (ht : t ∈ T.faces) :
    (restrict R (convexHull ℝ (t : Set E))).space = convexHull ℝ (t : Set E) := by
  refine Subset.antisymm (fun z hz => ?_) fun z hz => ?_
  · obtain ⟨r, hr, hzr⟩ := mem_space_iff.1 hz
    exact convexHull_min hr.2 (convex_convexHull ℝ _) hzr
  · obtain ⟨r, hr, hzr⟩ :=
      exists_face_mem_openFace R (hsub.space_eq.symm ▸ T.convexHull_subset_space ht hz)
    exact mem_space_iff.2 ⟨r, ⟨hr, (subset_convexHull ℝ _).trans
      (convexHull_subset_of_mem_openFace (K := T) hsub.exists_face hr ht hzr hz)⟩,
      openFace_subset_convexHull r hzr⟩

omit hdim in
/-- The faces of the subdivision in a triangle form a surface. -/
theorem isCombinatorialManifoldWithBoundary_restrict_hull [FiniteDimensional ℝ E] {t : Finset E} (ht : t ∈ T.faces)
    (h3 : t.card = 3) :
    (restrict R (convexHull ℝ (t : Set E))).IsCombinatorialManifoldWithBoundary 2 :=
  isCombinatorialManifoldWithBoundary_of_bijOn (m := 1)
    (isCombinatorialManifoldWithBoundary_sphere_or_ball (m := 1) finite_faceComplex
      (.inr (isCombinatorialBall_faceComplex (T.indep ht) h3)))
    (hR.subset fun _ hr => hr.1) (f := id)
    ⟨isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ E) _,
      by rw [space_restrict_hull hsub ht, space_faceComplex]; exact bijOn_id _⟩

omit hR in
/-- An edge of the complex contains an edge of the subdivision. -/
theorem exists_edge_in_edge (hR : R.faces.Finite) {u w : E} (huw : u ≠ w)
    (he : ({u, w} : Finset E) ∈ T.faces) :
    ∃ x y, x ≠ y ∧ ({x, y} : Finset E) ∈ R.faces ∧
      x ∈ convexHull ℝ (({u, w} : Finset E) : Set E) ∧
      y ∈ convexHull ℝ (({u, w} : Finset E) : Set E) ∧
      ∀ t ∈ T.faces, x ∈ convexHull ℝ (t : Set E) → y ∈ convexHull ℝ (t : Set E) →
        ({u, w} : Finset E) ⊆ t := by
  have hinf : (convexHull ℝ (({u, w} : Finset E) : Set E)).Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ =>
      (1 / ((n : ℝ) + 1)) • u + (1 - 1 / ((n : ℝ) + 1)) • w) (fun a b h => ?_) fun n => ?_
    · have h' : ((1 / ((a : ℝ) + 1)) - 1 / ((b : ℝ) + 1)) • (u - w) = 0 := by
        rw [← sub_eq_zero] at h
        rw [← h]
        module
      have := (smul_eq_zero.1 h').resolve_right (sub_ne_zero.2 huw)
      rw [sub_eq_zero, one_div, one_div, inv_inj, add_left_inj] at this
      exact_mod_cast this
    · have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 (by simp)
      exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp))
        (subset_convexHull ℝ _ (by simp)) (by positivity) (by linarith) (by ring)
  obtain ⟨z, hz, hzv⟩ := (hinf.sdiff (hR.biUnion fun r _ => r.finite_toSet)).nonempty
  obtain ⟨r, hr, hzr⟩ :=
    exists_face_mem_openFace R (hsub.space_eq.symm ▸ T.convexHull_subset_space he hz)
  have hrs := convexHull_subset_of_mem_openFace (K := T) hsub.exists_face hr he hzr hz
  have hle := (R.indep hr).card_le_card_of_subset_affineSpan
    (((subset_convexHull ℝ _).trans hrs).trans (convexHull_subset_affineSpan _))
  rw [Finset.card_pair huw] at hle
  have h1 : r.card ≠ 1 := fun h => by
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 h
    rw [openFace_singleton, mem_singleton_iff] at hzr
    exact hzv (mem_biUnion hr (by simp [hzr]))
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1
    (show r.card = 2 by have := (R.nonempty_of_mem_faces hr).card_pos; omega)
  obtain ⟨s, hs, hxs, hys, hsc, -, hmin⟩ := exists_edgeCarrier hdim hsub hxy hr
  have hse : s = {u, w} := by
    refine Finset.eq_of_subset_of_card_le (hmin _ he (hrs (subset_convexHull ℝ _ (by simp)))
      (hrs (subset_convexHull ℝ _ (by simp)))) ?_
    rw [Finset.card_pair huw]
    omega
  subst hse
  exact ⟨x, y, hxy, hr, hxs, hys, hmin⟩

/-- **Every cycle comes from a weight with flux zero.** -/
theorem exists_regionWeight [FiniteDimensional ℝ E] (hT : T.faces.Finite) {f : (Fin 3 → E) → ℝ}
    (hperm : ∀ v, R.IsOrderedFace v → ∀ π : Equiv.Perm (Fin 3),
      f (v ∘ π) = (Equiv.Perm.sign π : ℤ) * f v)
    (hcyc : ∀ x y, ∑ a ∈ apices hR x y, f ![a, x, y] = 0) :
    ∃ m : Finset E → ℝ, (∀ u w : E, ∑ᶠ z, (ε.toFun ![z, u, w] : ℝ) * m {z, u, w} = 0) ∧
      ∀ v, R.IsOrderedFace v → f v = regionChain T ε m v := by
  classical
  -- the weight read on a triangle of the subdivision
  let g : (Fin 3 → E) → ℝ := fun v => f v * regionChain T ε (fun _ => 1) v
  have hone : ∀ {p v : Fin 3 → E}, T.IsOrderedFace p → R.IsOrderedFace v →
      (∀ i, v i ∈ convexHull ℝ (Finset.univ.image p : Set E)) →
      g v = f v * (ε.toFun p * unitSign (baryDet T p v) : ℤ) := fun hp hv hvp => by
    simp only [g]
    rw [regionChain_eq hdim hp hv hvp, mul_one]
  have hg : ∀ v, R.IsOrderedFace v → ∀ π : Equiv.Perm (Fin 3), g (v ∘ π) = g v := by
    intro v hv π
    obtain ⟨p, hp, hvp⟩ := exists_listing_around hsub hdim hv
    have hv' : R.IsOrderedFace (v ∘ π) := ⟨hv.1.comp π.injective, by
      rw [← Finset.image_image, Finset.image_univ_equiv]; exact hv.2⟩
    show g (v ∘ π) = _
    rw [hone hp hv' (fun i => hvp (π i)), hone hp hv hvp, hperm v hv π,
      baryDet_comp_right, unitSign_mul (baryDet_ne_zero_of_face hp hv hvp)]
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with e | e <;> simp [e]
  have hgimg : ∀ v v', R.IsOrderedFace v → R.IsOrderedFace v' →
      Finset.univ.image v = Finset.univ.image v' → g v = g v' := fun v v' hv hv' h => by
    have hr : ∀ i, ∃ j, v j = v' i := fun i => by
      have := h ▸ Finset.mem_image_of_mem v' (Finset.mem_univ i)
      simpa using this
    choose j hj using hr
    rw [show v' = v ∘ Equiv.ofBijective j (Finite.injective_iff_bijective.1 fun a b e =>
      hv'.1 (by rw [← hj a, ← hj b, e])) from funext fun i => (hj i).symm, hg v hv]
  -- the same on all triangles inside one triangle
  have hconst : ∀ t ∈ T.faces, t.card = 3 → ∀ v v', R.IsOrderedFace v → R.IsOrderedFace v' →
      (∀ i, v i ∈ convexHull ℝ (t : Set E)) → (∀ i, v' i ∈ convexHull ℝ (t : Set E)) →
        g v = g v' := by
    intro t ht h3 v v' hv hv' hvt hvt'
    have hM := isCombinatorialManifoldWithBoundary_restrict_hull hsub hR ht h3
    have hmem : ∀ v : Fin 3 → E, R.IsOrderedFace v → (∀ i, v i ∈ convexHull ℝ (t : Set E)) →
        Finset.univ.image v ∈ (restrict R (convexHull ℝ (t : Set E))).faces ∧
          (Finset.univ.image v).card = 3 := fun v hv h => ⟨⟨hv.2, fun z hz => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz; exact h i⟩,
        by rw [Finset.card_image_of_injective _ hv.1]; simp⟩
    have hchain := reflTransGen_shareFacet hM
      (by rw [space_restrict_hull hsub ht]; exact (convex_convexHull ℝ _).isPreconnected)
      (hmem v hv hvt).1
      (hmem v hv hvt).2 (hmem v' hv' hvt').1 (hmem v' hv' hvt').2
    suffices h : ∀ r, Relation.ReflTransGen (ShareFacet (restrict R (convexHull ℝ (t : Set E))) 2)
        (Finset.univ.image v) r → ∀ v', R.IsOrderedFace v' → Finset.univ.image v' = r →
          g v = g v' from h _ hchain v' hv' rfl
    intro r hr
    induction hr with
    | refl => exact fun v' hv' e => hgimg v v' hv hv' e.symm
    | @tail r r' _ hrr ih =>
      intro v₂ hv₂ e₂
      obtain ⟨⟨hrR, hrt⟩, ⟨hrR', hrt'⟩, hrc, hrc', hcap⟩ := hrr
      obtain ⟨x, y, hxy, hcap'⟩ := Finset.card_eq_two.1 hcap
      obtain ⟨a, har, hax⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (show (r ∩ r').card < r.card by omega)
      obtain ⟨b, hbr, hbx⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (show (r ∩ r').card < r'.card by omega)
      have hlist : ∀ c (r : Finset E), c ∈ r → c ∉ ({x, y} : Finset E) →
          ({x, y} : Finset E) ⊆ r → r.card = 3 →
            Function.Injective ![c, x, y] ∧ Finset.univ.image ![c, x, y] = r := by
        intro c r hc hcn hsub h3
        have hcc : c ≠ x ∧ c ≠ y := by simpa using hcn
        refine ⟨fun i j h => by fin_cases i <;> fin_cases j <;> simp_all [eq_comm], ?_⟩
        rw [image_triple]
        exact Finset.eq_of_subset_of_card_le (Finset.insert_subset hc hsub) (by
          rw [h3, Finset.card_insert_of_notMem hcn, Finset.card_pair hxy])
      obtain ⟨hai, hae⟩ := hlist a r har (hcap' ▸ hax) (hcap' ▸ Finset.inter_subset_left) hrc
      obtain ⟨hbi, hbe⟩ := hlist b r' hbr (hcap' ▸ hbx) (hcap' ▸ Finset.inter_subset_right) hrc'
      have hA : R.IsOrderedFace ![a, x, y] := ⟨hai, hae ▸ hrR⟩
      have hB : R.IsOrderedFace ![b, x, y] := ⟨hbi, hbe ▸ hrR'⟩
      rw [ih _ hA hae, ← hgimg _ v₂ hB hv₂ (hbe.trans e₂.symm)]
      obtain ⟨p, hp, rfl⟩ := exists_listing h3
      have hp' : T.IsOrderedFace p := ⟨hp, ht⟩
      have hat : ∀ i, ![a, x, y] i ∈ convexHull ℝ (Finset.univ.image p : Set E) := fun i =>
        hrt (hae ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
      have hbt : ∀ i, ![b, x, y] i ∈ convexHull ℝ (Finset.univ.image p : Set E) := fun i =>
        hrt' (hbe ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
      have hab : a ≠ b := fun e => hax (Finset.mem_inter.2 ⟨har, e ▸ hbr⟩)
      have hopp := (eq_or_baryDet_neg hsub hR hp' hA hB hat (hbt 0)).resolve_left hab
      -- the edge is on no side, so there are just these two
      have he : ({x, y} : Finset E) ∈ R.faces :=
        R.down_closed hrR (hcap' ▸ Finset.inter_subset_left) (Finset.insert_nonempty _ _)
      obtain ⟨s, hs, hxs, hys, hsc, -, hmin⟩ := exists_edgeCarrier hdim hsub hxy he
      have hs3 : s.card = 3 := hsc.resolve_left fun hs2 => by
        have hsp := hmin _ ht (hat 1) (hat 2)
        obtain ⟨z, hz, hzs⟩ := Finset.exists_mem_notMem_of_card_lt_card
          (show s.card < (Finset.univ.image p).card by omega)
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hz
        have hd := fun c => baryDet_side (T := T) (p := p ∘ Equiv.swap 0 k) hs hxs hys
          (by simpa using hzs) c
        simp only [baryDet_comp_left, Function.comp_apply, Equiv.swap_apply_left] at hd
        have h0 : ∀ c, c ∈ convexHull ℝ (Finset.univ.image p : Set E) → 0 ≤ bary T (p k) c :=
          fun c hc => (bary_spec ht hc).1 _
        have hab' : ((Equiv.Perm.sign (Equiv.swap 0 k) : ℤ) : ℝ) * baryDet T p ![a, x, y] *
            (((Equiv.Perm.sign (Equiv.swap 0 k) : ℤ) : ℝ) * baryDet T p ![b, x, y]) < 0 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.swap 0 k)) with e | e <;>
            simpa [e] using hopp
        rw [hd a, hd b, mul_mul_mul_comm] at hab'
        exact absurd hab' (not_lt.2 (mul_nonneg (mul_nonneg (h0 a (hat 0)) (h0 b (hbt 0)))
          (mul_self_nonneg _)))
      have hst : s = Finset.univ.image p :=
        Finset.eq_of_subset_of_card_le (hmin _ ht (hat 1) (hat 2)) (by omega)
      have hset : apices hR x y = {a, b} := by
        ext c
        refine ⟨fun hc => ?_, fun hc => ?_⟩
        · by_contra hne
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hne
          have hct : ∀ i, ![c, x, y] i ∈ convexHull ℝ (Finset.univ.image p : Set E) :=
            hst ▸ mem_of_card_three hdim hsub hs3 hmin ((mem_apices hR).1 hc)
          have h₁ := (eq_or_baryDet_neg hsub hR hp' hA ((mem_apices hR).1 hc) hat
            (hct 0)).resolve_left (Ne.symm hne.1)
          have h₂ := (eq_or_baryDet_neg hsub hR hp' hB ((mem_apices hR).1 hc) hbt
            (hct 0)).resolve_left (Ne.symm hne.2)
          nlinarith [mul_pos_of_neg_of_neg hopp h₁, mul_neg_of_pos_of_neg
            (mul_pos_of_neg_of_neg hopp h₁) h₂, sq_nonneg (baryDet T p ![a, x, y] *
              baryDet T p ![b, x, y] * baryDet T p ![c, x, y])]
        · rcases Finset.mem_insert.1 hc with rfl | hc
          exacts [(mem_apices hR).2 hA, Finset.mem_singleton.1 hc ▸ (mem_apices hR).2 hB]
      have h0 := hcyc x y
      rw [hset, Finset.sum_pair hab, add_eq_zero_iff_eq_neg] at h0
      rw [hone hp' hA hat, hone hp' hB hbt, h0]
      rcases mul_neg_iff.1 hopp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp [unitSign_of_pos, unitSign_of_neg, h1, h2]
  -- the weights
  have hpick : ∀ t ∈ T.faces, t.card = 3 → ∃ v, R.IsOrderedFace v ∧
      ∀ i, v i ∈ convexHull ℝ (t : Set E) := fun t ht h3 => by
    have hM := isCombinatorialManifoldWithBoundary_restrict_hull hsub hR ht h3
    have hne : (restrict R (convexHull ℝ (t : Set E))).space.Nonempty := by
      rw [space_restrict_hull hsub ht]
      exact (Finset.coe_nonempty.2 (T.nonempty_of_mem_faces ht)).mono (subset_convexHull ℝ _)
    obtain ⟨z, hz⟩ := hne
    obtain ⟨r, hr, -⟩ := mem_space_iff.1 hz
    obtain ⟨q, hq, -, hqc⟩ := exists_topFace hM hr
    obtain ⟨v, hv, rfl⟩ := exists_listing hqc
    exact ⟨v, ⟨hv, hq.1⟩, fun i => hq.2 (Finset.mem_image_of_mem v (Finset.mem_univ i))⟩
  choose! pick hp₁ hp₂ using hpick
  let m : Finset E → ℝ := fun t => g (pick t)
  have hfm : ∀ v, R.IsOrderedFace v → f v = regionChain T ε m v := fun v hv => by
    obtain ⟨p, hp, hvp⟩ := exists_listing_around hsub hdim hv
    have h3 : (Finset.univ.image p).card = 3 := by
      rw [Finset.card_image_of_injective _ hp.1]; simp
    rw [regionChain_eq hdim hp hv hvp, show m (Finset.univ.image p) = g v from
      hconst _ hp.2 h3 _ _ (hp₁ _ hp.2 h3) hv (hp₂ _ hp.2 h3) hvp, hone hp hv hvp]
    rcases ε.toFun_eq_one_or p hp with e | e <;>
      rcases unitSign_eq_one_or (baryDet T p v) with e' | e' <;> simp [e, e']
  refine ⟨m, fun u w => ?_, hfm⟩
  rcases eq_or_ne u w with rfl | huw
  · exact finsum_eq_zero_of_forall_eq_zero fun z => by
      rw [ε.toFun_eq_zero _ fun h => absurd
        (h.1 (show ![z, u, u] 1 = ![z, u, u] 2 from rfl)) (by decide)]
      simp
  by_cases he : ({u, w} : Finset E) ∈ T.faces
  swap
  · exact finsum_eq_zero_of_forall_eq_zero fun z => by
      rw [ε.toFun_eq_zero _ fun h => he (T.down_closed h.2
        (by rw [image_triple]; exact Finset.subset_insert _ _) (Finset.insert_nonempty _ _))]
      simp
  obtain ⟨x, y, hxy, hxyR, hxs, hys, hmin⟩ := exists_edge_in_edge hdim hsub hR huw he
  obtain ⟨σ, hσ, h⟩ :=
    sum_regionChain_side hdim hsub hR hT (ε := ε) (m := m) hxy hxyR huw he hxs hys hmin
  refine (mul_eq_zero.1 (h.symm.trans ?_)).resolve_left hσ
  rw [← hcyc x y]
  exact Finset.sum_congr rfl fun a ha => (hfm _ ((mem_apices hR).1 ha)).symm

end ShadowSignature
