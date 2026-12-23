import Canon.Export.Skein.ShiftedLift
import Canon.Lemmas.Export.Skein.UTurnSlide
import Canon.Lemmas.Skein.MullerAlgebra
import Canon.Lemmas.Skein.MullerShift
import Canon.Lemmas.Skein.StatedAlgebra
import Canon.Lemmas.Skein.TangleUnstack
import Canon.Lemmas.Skein.Wall.ParamDiffeo
import Canon.Lemmas.MixedLemmas.Skein.BoundarySlide
import Canon.Published2.MullerShift
import Canon.Skein.ReducedStated.Sanity

/-!
# Tests for the shift map

* There is at most one shift map, and it is a homomorphism of algebras.
* On a surface without marked points it exists.  When every boundary point is marked there is none.
* A shift of a tangle is a shifted lift of it in the sense of `Export.IsShiftedLift`.
* In the half-plane with the marked points `(0, 0)` and `(0, 1)`, moving down by half a unit slides
  the marked points; moving up does not, nor does moving down by a whole unit.  It shifts the U-turn
  between the two marked points, with the states `+` and not with the states `-`.
* The zero map is not the shift map of the half-plane marked at the origin.
-/

namespace Published2.MullerShift.Sanity

open Set Skein Filter Export MixedLemmas.Skein
open scoped Manifold ContDiff Topology

noncomputable section

section General

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o d : Manifold.Orientation (𝓡∂ 2) S} {U : TopologicalSpace.Opens S}
  {R : Type*} [CommRing R] {r : Rˣ}
  {f g : MullerSkein o ((U : Set S)ᶜ) R (r ^ 2) →ₗ[R] ReducedStatedSkein (o.restrictOpens U) R r}

/-- There is at most one shift map. -/
theorem eq_of_isShiftMap (hf : IsShiftMap o d r f) (hg : IsShiftMap o d r g) : f = g := by
  refine LinearMap.ext fun x => ?_
  refine MullerSkein.induction_on o _ R (r ^ 2) (p := fun x => f x = g x) x (fun T => ?_) ?_
    (fun x y hx hy => ?_) fun c x hx => ?_
  · obtain ⟨T', hT'⟩ := (hf T).1
    rw [(hf T).2 T' hT', (hg T).2 T' hT']
  · rw [map_zero, map_zero]
  · rw [map_add, map_add, hx, hy]
  · rw [map_smul, map_smul, hx]

/-- A shift of the empty tangle is empty. -/
theorem eq_empty_of_isShift {T' : StatedSurfaceTangle (𝓡∂ 2) U}
    (h : IsShift d (StatedTangle.empty (𝓡∂ 2) ((U : Set S)ᶜ) Unit) T') :
    T' = StatedTangle.empty (𝓡∂ 2) ((𝓡∂ 2).boundary U) ℤˣ := by
  obtain ⟨-, Φ, -, he⟩ := h
  refine T'.eq_empty_of_fst_eq ?_
  rw [show (StatedTangle.empty (𝓡∂ 2) ((U : Set S)ᶜ) Unit).1.1 = ∅ from rfl, image_empty,
    image_eq_empty] at he
  exact he

/-- The shift map preserves the unit. -/
theorem map_one_of_isShiftMap (hf : IsShiftMap o d r f) : f 1 = 1 := by
  obtain ⟨T', hT'⟩ := (hf (StatedTangle.empty (𝓡∂ 2) ((U : Set S)ᶜ) Unit)).1
  rw [MullerSkein.one_def, (hf _).2 T' hT', eq_empty_of_isShift hT', ← StatedSkein.one_def,
    map_one]

/-- A shift of a stack is the stack of two shifts. -/
theorem exists_eq_stack_of_isShift {T₁ T₂ : MarkedTangle (𝓡∂ 2) ((U : Set S)ᶜ)}
    {T' : StatedSurfaceTangle (𝓡∂ 2) U} (h : IsShift d (T₁.stack T₂) T') :
    ∃ Q₁ Q₂, IsShift d T₁ Q₁ ∧ IsShift d T₂ Q₂ ∧ T' = Q₁.stack Q₂ := by
  obtain ⟨hp, Φ, hΦ, he⟩ := h
  obtain ⟨Q₁, Q₂, rfl⟩ := T'.exists_eq_stack fun p hp => by
    have h1 : Prod.map (Subtype.val : U → S) (id : ℝ → ℝ) p ∈
        Prod.map (fun x => (Φ (1, x)).2) id '' (T₁.stack T₂).1.1 := he ▸ mem_image_of_mem _ hp
    obtain ⟨q, hq, hqp⟩ := h1
    have h2 : q.2 = p.2 := congrArg Prod.snd hqp
    rw [← h2]
    exact Height.snd_ne_zero_of_mem_layers hq
  have key : ∀ {A B : Type _} (j : A → B) (k : ℝ → ℝ) (Z : Set (A × ℝ)),
      Prod.map j id '' (Prod.map id k '' Z) = Prod.map id k '' (Prod.map j id '' Z) := by
    intro A B j k Z
    rw [image_image, image_image]
    rfl
  rw [StatedTangle.stack_fst, StatedTangle.stack_fst, image_union, image_union, key, key, key,
    key] at he
  obtain ⟨h1, h2⟩ := Height.layers_injective he
  have hp' : Prod.map id Height.up '' Q₁.1.2 (-1) ∪ Prod.map id Height.down '' Q₂.1.2 (-1) = ∅ :=
    hp
  rw [union_empty_iff, image_eq_empty, image_eq_empty] at hp'
  exact ⟨Q₁, Q₂, ⟨hp'.1, Φ, hΦ, h1⟩, ⟨hp'.2, Φ, hΦ, h2⟩, rfl⟩

/-- The shift map is multiplicative. -/
theorem map_mul_of_isShiftMap (hf : IsShiftMap o d r f)
    (x y : MullerSkein o ((U : Set S)ᶜ) R (r ^ 2)) : f (x * y) = f x * f y := by
  refine MullerSkein.induction_on o _ R (r ^ 2) (p := fun x => f (x * y) = f x * f y) x
    (fun T₁ => ?_) (by simp)
    (fun x x' hx hx' => by rw [add_mul, map_add, map_add, hx, hx', add_mul])
    fun c x hx => by rw [smul_mul_assoc, map_smul, hx, map_smul, smul_mul_assoc]
  refine MullerSkein.induction_on o _ R (r ^ 2)
    (p := fun y => f (MullerSkein.mk o _ R (r ^ 2) T₁ * y) =
      f (MullerSkein.mk o _ R (r ^ 2) T₁) * f y) y (fun T₂ => ?_) (by simp)
    (fun x x' hx hx' => by rw [mul_add, map_add, map_add, hx, hx', mul_add])
    fun c x hx => by rw [mul_smul_comm, map_smul, hx, map_smul, mul_smul_comm]
  obtain ⟨T', hT'⟩ := (hf (T₁.stack T₂)).1
  obtain ⟨Q₁, Q₂, h₁, h₂, rfl⟩ := exists_eq_stack_of_isShift hT'
  rw [MullerSkein.mk_mul_mk, (hf _).2 _ hT', (hf _).2 _ h₁, (hf _).2 _ h₂, ← map_mul,
    StatedSkein.mk_mul_mk]

/-- When every boundary point is marked, no isotopy slides the marked points off. -/
theorem not_isSlide_of_boundary_subset {P : Set S} (hP : (𝓡∂ 2).boundary S ⊆ P)
    (hne : P.Nonempty) (Φ : (ℝ × S) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡∂ 2), 𝓘(ℝ, ℝ).prod (𝓡∂ 2)⟯ (ℝ × S)) :
    ¬ IsSlide d P Φ := fun h => by
  obtain ⟨p, hp⟩ := hne
  obtain ⟨hout, ψ, hψ, -, hev⟩ := h.2.2 p hp
  obtain ⟨u, ⟨y, -, hy0, -, hy⟩, hu⟩ := (hev.and (Ioc_mem_nhdsGT (zero_lt_one' ℝ))).exists
  exact hout u hu (hP (hy ▸ (hψ.2.2.2 y).2 hy0))

/-- When every boundary point is marked, there is no shift map. -/
theorem not_isShiftMap_of_boundary_subset (hU : (𝓡∂ 2).boundary S ⊆ (U : Set S)ᶜ)
    (hne : ((U : Set S)ᶜ).Nonempty) : ¬ IsShiftMap o d r f := fun h => by
  obtain ⟨-, -, Φ, hΦ, -⟩ := (h (StatedTangle.empty (𝓡∂ 2) ((U : Set S)ᶜ) Unit)).1
  exact not_isSlide_of_boundary_subset hU hne Φ hΦ

end General

section Unmarked

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- A system of bands without ends does not meet the boundary. -/
theorem notMem_boundary_of_isEmpty {n m : ℕ} [hm : IsEmpty (Fin m)]
    {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
    (h : IsBandSystem ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) c a) {p : S × ℝ} (hp : p ∈ bandSystemSet c a) :
    p ∉ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) := by
  rcases hp with ⟨i, s, t, ht, rfl⟩ | hp
  · exact Set.disjoint_left.1 (ModelWithCorners.disjoint_interior_boundary (M := S × ℝ))
      (h.1.2.2.2.2 i s t ht)
  · obtain ⟨j, -⟩ := mem_iUnion.1 hp
    exact hm.elim j

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- A system of bands without ends is a tangle for every end locus. -/
theorem isTangleParam_of_isEmpty {P : Set S} {n m : ℕ} [hm : IsEmpty (Fin m)]
    {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
    (h : IsBandSystem ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) c a) : IsTangleParam (𝓡∂ 2) P c a :=
  ⟨h, fun j => hm.elim j, fun j => hm.elim j,
    fun _ hp _ _ hpb => absurd hpb (notMem_boundary_of_isEmpty h hp)⟩

/-- The stages of an isotopy of the surface, as diffeomorphisms of the thickened surface. -/
def stage (Φ : (ℝ × S) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡∂ 2), 𝓘(ℝ, ℝ).prod (𝓡∂ 2)⟯ (ℝ × S))
    (h : ∀ p, (Φ p).1 = p.1) (u : ℝ) :
    (S × ℝ) ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, ℝ), (𝓡∂ 2).prod 𝓘(ℝ, ℝ)⟯ (S × ℝ) where
  toFun p := ((Φ (u, p.1)).2, p.2)
  invFun p := ((Φ.symm (u, p.1)).2, p.2)
  left_inv p := by
    refine Prod.ext ?_ rfl
    show (Φ.symm (u, (Φ (u, p.1)).2)).2 = p.1
    rw [show (u, (Φ (u, p.1)).2) = Φ (u, p.1) from
      Prod.ext (h (u, p.1)).symm rfl, Φ.symm_apply_apply]
  right_inv p := by
    have h' : (Φ.symm (u, p.1)).1 = u := by
      have := h (Φ.symm (u, p.1))
      rw [Φ.apply_symm_apply] at this
      exact this.symm
    refine Prod.ext ?_ rfl
    show (Φ (u, (Φ.symm (u, p.1)).2)).2 = p.1
    rw [show (u, (Φ.symm (u, p.1)).2) = Φ.symm (u, p.1) from Prod.ext h'.symm rfl,
      Φ.apply_symm_apply]
  contMDiff_toFun := (contMDiff_snd.comp (Φ.contMDiff.comp
    (contMDiff_const.prodMk contMDiff_fst))).prodMk contMDiff_snd
  contMDiff_invFun := (contMDiff_snd.comp (Φ.symm.contMDiff.comp
    (contMDiff_const.prodMk contMDiff_fst))).prodMk contMDiff_snd

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The stages of an isotopy depend smoothly on the time and on the point. -/
theorem contMDiff_stage (Φ : (ℝ × S) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡∂ 2), 𝓘(ℝ, ℝ).prod (𝓡∂ 2)⟯ (ℝ × S))
    (h : ∀ p, (Φ p).1 = p.1) : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)))
      ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ fun q : ℝ × S × ℝ => stage Φ h q.1 q.2 :=
  (contMDiff_snd.comp (Φ.contMDiff.comp (contMDiff_fst.prodMk
    (contMDiff_fst.comp contMDiff_snd)))).prodMk (contMDiff_snd.comp contMDiff_snd)

/-- When all marked points lie on the boundary, a shift of a tangle is a shifted lift of it. -/
theorem isShiftedLift_of_isShift {d : Manifold.Orientation (𝓡∂ 2) S}
    {U : TopologicalSpace.Opens S} (hP : (U : Set S)ᶜ ⊆ (𝓡∂ 2).boundary S)
    {T : MarkedTangle (𝓡∂ 2) ((U : Set S)ᶜ)} {T' : StatedSurfaceTangle (𝓡∂ 2) U}
    (h : IsShift d T T') : IsShiftedLift d T T' := by
  obtain ⟨hplus, Φ, hΦ, him⟩ := h
  obtain ⟨n, m, c, a, σ, hp, hB, -⟩ := T.2
  have h0 : ∀ p, stage Φ hΦ.1 0 p = p := fun p =>
    Prod.ext (congrArg Prod.snd (hΦ.2.1 p.1)) rfl
  have himage : ∀ u, bandSystemSet (fun i q => stage Φ hΦ.1 u (c i q))
      (fun j q => stage Φ hΦ.1 u (a j q)) = stage Φ hΦ.1 u '' T.1.1 := fun u => by
    rw [hB]
    exact TangleStack.bandSystemSet_comp (stage Φ hΦ.1 u) c a
  have hbd : ∀ u, ∀ p : S × ℝ, (stage Φ hΦ.1 u p).1 ∈ (𝓡∂ 2).boundary S ↔
      p.1 ∈ (𝓡∂ 2).boundary S := fun u p => by
    rw [← TangleStack.mem_boundary_prod_real_iff, ← TangleStack.mem_boundary_prod_real_iff]
    exact KRel.mem_boundary_diffeomorph_iff _ _
  -- the points of the tangle over the boundary are marked and leave the marked points
  have hmark : ∀ p ∈ T.1.1, p.1 ∈ (𝓡∂ 2).boundary S → p.1 ∈ (U : Set S)ᶜ := fun p hp' hb => by
    rw [hB] at hp'
    obtain ⟨j, t, ht, s, hs, rfl⟩ := hp.exists_end_of_mem_boundary hp'
      (TangleStack.mem_boundary_prod_real_iff.2 hb)
    exact (hp.2.1 j t ht s hs).1
  have hU : ∀ u ∈ Ioc (0 : ℝ) 1, ∀ p ∈ T.1.1, (stage Φ hΦ.1 u p).1 ∈ U := fun u hu p hp' => by
    by_contra hn
    have hb := (hbd u p).1 (hP hn)
    exact (hΦ.2.2 p.1 (hmark p hp' hb)).1 u hu hn
  -- an end stays on one boundary edge
  have hcomp : ∀ u ∈ Ioc (0 : ℝ) 1, ∀ p ∈ T.1.1, p.1 ∈ (𝓡∂ 2).boundary S →
      connectedComponentIn ((U : Set S) ∩ (𝓡∂ 2).boundary S) (stage Φ hΦ.1 u p).1 =
        connectedComponentIn ((U : Set S) ∩ (𝓡∂ 2).boundary S) (stage Φ hΦ.1 1 p).1 :=
    fun u hu p hp' hb => by
    have hcon : IsPreconnected ((fun v => (stage Φ hΦ.1 v p).1) '' Icc u 1) :=
      isPreconnected_Icc.image _ (Continuous.continuousOn (continuous_snd.comp
        (Φ.continuous.comp (continuous_id.prodMk continuous_const))))
    have hsub : (fun v => (stage Φ hΦ.1 v p).1) '' Icc u 1 ⊆
        (U : Set S) ∩ (𝓡∂ 2).boundary S := by
      rintro _ ⟨v, hv, rfl⟩
      exact ⟨hU v ⟨hu.1.trans_le hv.1, hv.2⟩ p hp', (hbd v p).2 hb⟩
    exact connectedComponentIn_eq (hcon.subset_connectedComponentIn
      (mem_image_of_mem _ (left_mem_Icc.2 hu.2)) hsub (mem_image_of_mem _ (right_mem_Icc.2 hu.2)))
  refine ⟨hplus, n, m, fun u i q => stage Φ hΦ.1 u (c i q), fun u j q => stage Φ hΦ.1 u (a j q),
    ⟨fun i => ?_, fun j => ?_⟩, ?_, ?_, fun u hu => ⟨⟨hp.1.comp_diffeomorph _, ?_, ?_, ?_⟩, ?_⟩,
    fun j t ht => ⟨?_, fun u _ s _ => rfl⟩, ?_⟩
  · exact (contMDiff_stage Φ hΦ.1).comp (contDiff_fst.contMDiff.prodMk
      ((hp.1.1.1 i).comp contDiff_snd.contMDiff))
  · exact (contMDiff_stage Φ hΦ.1).comp_contMDiffOn (contDiff_fst.contMDiff.contMDiffOn.prodMk
      ((hp.1.2.1 j).comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2))
  · simp only [h0]
    exact hp
  · simp only [h0]
    exact hB
  · intro j t ht s hs
    have htr : (t, s) ∈ bandRect := ⟨by rcases ht with rfl | rfl <;> simp, hs⟩
    have hmem : a j (t, s) ∈ T.1.1 := hB ▸ Or.inr (mem_iUnion.2 ⟨j, _, htr, rfl⟩)
    refine ⟨⟨hU u hu _ hmem, (hbd u _).2 (hP (hp.2.1 j t ht s hs).1)⟩, ?_⟩
    show (Φ (u, (a j (t, s)).1)).2 = (Φ (u, (a j (t, 0)).1)).2
    rw [(hp.2.1 j t ht s hs).2]
  · exact hp.2.2.1
  · rw [himage]
    rintro _ ⟨p, hpT, rfl⟩ _ ⟨q, hqT, rfl⟩ hpb hqb hpq hheight
    have hpb' := (hbd u p).1 (TangleStack.mem_boundary_prod_real_iff.1 hpb)
    have hqb' := (hbd u q).1 (TangleStack.mem_boundary_prod_real_iff.1 hqb)
    rw [hcomp u hu p hpT hpb', hcomp u hu q hqT hqb'] at hpq
    have hlift : ∀ p ∈ T.1.1, ∃ x ∈ T'.1.1, ((x.1 : S), x.2) = stage Φ hΦ.1 1 p := fun p hp' => by
      have h1 : stage Φ hΦ.1 1 p ∈ Prod.map Subtype.val id '' T'.1.1 := him ▸ mem_image_of_mem _ hp'
      exact h1
    obtain ⟨x, hx, hxp⟩ := hlift p hpT
    obtain ⟨y, hy, hyq⟩ := hlift q hqT
    have hX : (Subtype.val ⁻¹' ((U : Set S) ∩ (𝓡∂ 2).boundary S) : Set U) = (𝓡∂ 2).boundary U := by
      ext z
      exact ⟨fun hz => (𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.2 hz.2,
        fun hz => ⟨z.2, (𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1 hz⟩⟩
    have hxb : (x.1 : S) ∈ (𝓡∂ 2).boundary S := by
      rw [show (x.1 : S) = _ from congrArg Prod.fst hxp]
      exact (hbd 1 p).2 hpb'
    have hyb : (y.1 : S) ∈ (𝓡∂ 2).boundary S := by
      rw [show (y.1 : S) = _ from congrArg Prod.fst hyq]
      exact (hbd 1 q).2 hqb'
    rw [← show (x.1 : S) = _ from congrArg Prod.fst hxp,
      ← show (y.1 : S) = _ from congrArg Prod.fst hyq] at hpq
    have hc := connectedComponentIn_preimage_val_eq inter_subset_left ⟨x.1.2, hxb⟩ hpq
    rw [hX] at hc
    obtain ⟨n', m', c', a', σ', h', hB', -⟩ := T'.2
    rw [hB'] at hx hy
    have hxy : x = y := h'.2.2.2 x hx y hy (TangleStack.mem_boundary_prod_real_iff.2
      ((𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.2 hxb))
      (TangleStack.mem_boundary_prod_real_iff.2
      ((𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.2 hyb)) hc
      ((congrArg Prod.snd hxp).trans (hheight.trans (congrArg Prod.snd hyq).symm))
    rw [(stage Φ hΦ.1 1).injective (hxp.symm.trans (hxy ▸ hyq))]
  · rw [himage]
    rintro _ ⟨p, hpT, rfl⟩
    exact hU u hu p hpT
  · obtain ⟨-, ψ, hψ, hψ0, hev⟩ := hΦ.2.2 _ (hp.2.1 j t ht 0 (by norm_num)).1
    refine ⟨ψ, hψ, 0, fun k => ?_, rfl, ?_, hev⟩
    · show |(0 : ℝ)| ≤ 3
      norm_num
    · exact hψ0.trans (congrArg Prod.fst (h0 _)).symm
  · rw [himage]
    exact him

/-- On a surface without marked points the shift map exists: it sends the class of a framed link to
its class in the reduced stated skein algebra. -/
theorem exists_isShiftMap_top (o d : Manifold.Orientation (𝓡∂ 2) S) (R : Type*) [CommRing R]
    (r : Rˣ) : ∃ f : MullerSkein o (((⊤ : TopologicalSpace.Opens S) : Set S)ᶜ) R (r ^ 2) →ₗ[R]
      ReducedStatedSkein (o.restrictOpens ⊤) R r, IsShiftMap o d r f := by
  set P : Set S := ((⊤ : TopologicalSpace.Opens S) : Set S)ᶜ with hPdef
  have hP : ∀ x, x ∉ P := fun x hx => hx trivial
  have hV : ∀ x : S, (𝓡∂ 2).IsInteriorPoint x → x ∈ (⊤ : TopologicalSpace.Opens S) :=
    fun x _ => trivial
  have hPV : P ⊆ ((⊤ : TopologicalSpace.Opens S) : Set S) := fun x hx => absurd hx (hP x)
  have hPb : P ⊆ (𝓡∂ 2).boundary S := fun x hx => absurd hx (hP x)
  have hcomp : ∀ x y : (⊤ : TopologicalSpace.Opens S), (x : S) ∈ P → (y : S) ∈ P →
      connectedComponentIn ((𝓡∂ 2).boundary (⊤ : TopologicalSpace.Opens S)) x =
        connectedComponentIn ((𝓡∂ 2).boundary (⊤ : TopologicalSpace.Opens S)) y →
      connectedComponentIn P (x : S) = connectedComponentIn P (y : S) :=
    fun x _ hx => absurd hx (hP x)
  obtain ⟨F, hF⟩ := MullerSkein.exists_algHom_plusLift (o := o) hV hPV hPb hcomp R r
    fun T T' U' ⟨_, _, _, _, _, _, D, _, _, _, _, hD, _⟩ _ =>
      absurd (hD 0 ⟨le_rfl, zero_le_one⟩).2 (hP _)
  refine ⟨(ReducedStatedSkein.ofStatedSkein (o.restrictOpens ⊤) R r).toLinearMap ∘ₗ
    F.toLinearMap, fun T => ?_⟩
  obtain ⟨V₀, hV₀⟩ := StatedTangle.exists_isPlusLift hV hPV hPb hcomp T
  refine ⟨⟨V₀, hV₀.2.2, Diffeomorph.refl _ _ _, ⟨fun _ => rfl, fun _ => rfl,
    fun p hp => absurd hp (hP p)⟩, ?_⟩, fun T' hT' => ?_⟩
  · rw [← hV₀.1]
    exact (image_id _).symm
  obtain ⟨hplus, Φ, hΦ, him⟩ := hT'
  obtain ⟨n, m, c, a, σ, h, hB, he⟩ := T.2
  have hm : IsEmpty (Fin m) := ⟨fun j => hP _ (h.2.1 j 0 (Or.inl rfl) 0
    ⟨by norm_num, zero_le_one⟩).1⟩
  have hsys := fun u => h.1.comp_diffeomorph (stage Φ hΦ.1 u)
  let T₁ : StatedTangle (𝓡∂ 2) P Unit := ⟨(bandSystemSet (fun i q => stage Φ hΦ.1 1 (c i q))
    (fun j q => stage Φ hΦ.1 1 (a j q)), bandEnds (fun j q => stage Φ hΦ.1 1 (a j q)) σ),
    n, m, _, _, σ, isTangleParam_of_isEmpty (hsys 1), rfl, rfl⟩
  have hiso : T.IsotopicB T₁ := by
    refine ⟨n, m, fun u i q => stage Φ hΦ.1 u (c i q), fun u j q => stage Φ hΦ.1 u (a j q), σ,
      ⟨fun i => ?_, fun j => hm.elim j⟩, fun u _ => isTangleParam_of_isEmpty (hsys u), ?_, rfl⟩
    · have hc : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
          fun q : ℝ × ℝ × ℝ => c i q.2 := (h.1.1.1 i).comp contDiff_snd.contMDiff
      exact (contMDiff_snd.comp (Φ.contMDiff.comp
        (contDiff_fst.contMDiff.prodMk (contMDiff_fst.comp hc)))).prodMk (contMDiff_snd.comp hc)
    · have h0 : ∀ p, stage Φ hΦ.1 0 p = p := fun p =>
        Prod.ext (congrArg Prod.snd (hΦ.2.1 p.1)) rfl
      simp only [h0]
      exact Prod.ext hB he
  have hT₁ : T₁.1.1 = Prod.map (fun x => (Φ (1, x)).2) id '' T.1.1 := by
    rw [hB]
    exact TangleStack.bandSystemSet_comp (stage Φ hΦ.1 1) c a
  have hends : ∀ l, T'.1.2 l = ∅ := fun l => by
    refine eq_empty_iff_forall_notMem.2 fun p hp => ?_
    have hpT : Prod.map Subtype.val id p ∈ T₁.1.1 := by
      rw [hT₁, ← him]
      exact mem_image_of_mem _ (T'.snd_subset_fst l hp)
    refine notMem_boundary_of_isEmpty (hsys 1) hpT (TangleStack.mem_boundary_prod_real_iff.2 ?_)
    refine (𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1 ?_
    obtain ⟨n', m', c', a', σ', h', -, he'⟩ := T'.2
    rw [he'] at hp
    obtain ⟨j, s, hs, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := hp
    · exact (h'.2.1 j 0 (Or.inl rfl) s hs).1
    · exact (h'.2.1 j 1 (Or.inr rfl) s hs).1
  have hT' : T₁.IsPlusLift ⊤ T' := by
    refine ⟨hT₁.trans him.symm, ?_, hends _⟩
    rw [hends, image_empty]
    refine eq_empty_iff_forall_notMem.2 fun p hp => ?_
    obtain ⟨j, -⟩ := hp
    exact hm.elim j
  show ReducedStatedSkein.ofStatedSkein (o.restrictOpens ⊤) R r (F _) = _
  rw [hF T V₀ hV₀, StatedSkein.mk_eq_of_isotopic (hV₀.isotopic hV hPV hPb hcomp hiso hT')]

end Unmarked

section HalfPlane

open MarkedHalfPlane HalfPlaneBoundary SurfaceDiagram

/-- The isotopy of the half-plane that slides it along its boundary with the speed `v`. -/
abbrev slideIsotopy (v : ℝ) := SurfaceDiagram.slide !₂[0, v] (by simp)

/-- The isotopy moves the boundary point `(0, b)` to `(0, b + u v)`. -/
theorem slideIsotopy_bpt (v u b : ℝ) : (slideIsotopy v (u, bpt b)).2 = bpt (b + u * v) :=
  slideFlow_bpt v u b

/-- A marked point of the half-plane is `(0, 0)` or `(0, 1)`. -/
theorem exists_eq_bpt {p : EuclideanHalfSpace 2} (hp : p ∈ (opens : Set _)ᶜ) :
    ∃ b : ℝ, (b = 0 ∨ b = 1) ∧ p = bpt b := by
  have h := not_not.1 (mt (mem_opens_iff p).2 hp)
  exact ⟨p.1 1, h.2, eq_bpt h.1⟩

/-- The boundary point `(0, b)` is marked only for `b = 0` and `b = 1`. -/
theorem bpt_mem_compl_iff {b : ℝ} : bpt b ∈ (opens : Set _)ᶜ ↔ b = 0 ∨ b = 1 := by
  rw [mem_compl_iff, SetLike.mem_coe, mem_opens_iff, not_not, bpt_val_zero, bpt_val_one]
  simp

/-- Moving the half-plane down by half a unit slides the two marked points along the boundary. -/
theorem isSlide_down : IsSlide halfPlaneOrientation (opens : Set _)ᶜ (slideIsotopy (-1 / 2)) := by
  refine ⟨fun p => rfl, fun x => Prod.ext rfl (slideFlow_zero _ x), fun p hp => ?_⟩
  obtain ⟨b, hb, rfl⟩ := exists_eq_bpt hp
  refine ⟨fun u hu h => ?_, stretch 1 b, isOrientedHalfDisc_stretch one_pos b,
    stretch_one_zero b, ?_⟩
  · rw [slideIsotopy_bpt, bpt_mem_compl_iff] at h
    rcases hb with rfl | rfl <;> rcases h with h | h <;> linarith [hu.1, hu.2]
  · filter_upwards [eventually_stretch_eq_slideFlow (-1 / 2) b, self_mem_nhdsWithin] with u hu hu0
    refine ⟨bpt (u * (-1 / 2)), hu.1, bpt_val_zero _, ?_, hu.2⟩
    rw [bpt_val_one]
    have : 0 < u := hu0
    linarith

/-- Moving the half-plane up is no slide: the boundary runs down. -/
theorem not_isSlide_up :
    ¬ IsSlide halfPlaneOrientation (opens : Set _)ᶜ (slideIsotopy (1 / 2)) := fun h => by
  obtain ⟨-, ψ, hψ, h0, hev⟩ := h.2.2 (bpt 0) (bpt_mem_compl_iff.2 (Or.inl rfl))
  obtain ⟨u, ⟨y, -, hy0, hy1, hy⟩, hu⟩ := (hev.and self_mem_nhdsWithin).exists
  have hlt := snd_lt_snd_of_isOrientedHalfDisc hψ (x := 0) rfl hy0 hy1
  rw [hy, h0, slideIsotopy_bpt, bpt_val_one, bpt_val_one] at hlt
  have : 0 < u := hu
  linarith

/-- Moving the half-plane down by a whole unit is no slide: the upper marked point arrives at the
lower one. -/
theorem not_isSlide_far :
    ¬ IsSlide halfPlaneOrientation (opens : Set _)ᶜ (slideIsotopy (-1)) := fun h => by
  refine (h.2.2 (bpt 1) (bpt_mem_compl_iff.2 (Or.inr rfl))).1 1 ⟨one_pos, le_rfl⟩ ?_
  rw [slideIsotopy_bpt, bpt_mem_compl_iff]
  exact Or.inl (by ring)

/-- The U-turn between the two marked points, moved down by half a unit and stated `+`, is a shift
of the U-turn. -/
theorem isShift_uTurn : IsShift halfPlaneOrientation ShiftedUTurn.tangle (UTurnSlide.raised 0) := by
  refine ⟨UTurnSlide.isPlusStated_raised 0, slideIsotopy (-1 / 2), isSlide_down, ?_⟩
  refine (UTurnSlide.image_raised 0).trans ?_
  rw [UTurnSlide.tangle_bands 0, show UTurnSlide.family 0 1 = fun _ : Fin 1 =>
      verticalBand (UTurnSlide.core 1) (fun t => 2 * t + 0 * UTurnSlide.profile 1) (1 / 2) from rfl,
    show UTurnSlide.family 0 0 = fun _ : Fin 1 =>
      verticalBand (UTurnSlide.core 0) (fun t => 2 * t + 0 * UTurnSlide.profile 0) (1 / 2) from rfl,
    bandSystemSet_fin_zero_one, bandSystemSet_fin_zero_one, image_image]
  refine image_congr fun p _ => ?_
  refine Prod.ext ?_ (by simp [verticalBand])
  show UTurnSlide.core 1 p.1 = slideFlow (-1 / 2) 1 (UTurnSlide.core 0 p.1)
  refine Skein.halfPlane_ext ?_ ?_
  · rw [slideFlow_val_zero]
    rfl
  · rw [slideFlow_val_one, UTurnSlide.core, UTurnSlide.core, arch_val_one, arch_val_one]
    simp [UTurnSlide.profile]
    ring

/-- With the state `-` at both ends it is none. -/
theorem not_isShift_minus (d : Manifold.Orientation (𝓡∂ 2) (EuclideanHalfSpace 2)) :
    ¬ IsShift d ShiftedUTurn.tangle (arcTangle (UTurnSlide.isTangleParam_raised 0) (-1) (-1)) :=
  fun h => by
    have h1 : IsPlusStated _ := h.1
    refine eq_empty_iff_forall_notMem.1 h1
      (verticalBand ShiftedUTurn.shift (fun t => 2 * t + 0) (1 / 2) (0, 0)) ?_
    exact ⟨0, 0, by norm_num, Or.inl ⟨rfl, rfl⟩⟩

/-- The zero map is not the shift map of the half-plane marked at the origin. -/
theorem not_isShiftMap_zero :
    ¬ IsShiftMap halfPlaneOrientation halfPlaneOrientation F9.i
      (0 : MullerSkein halfPlaneOrientation
        ((puncturedHalfPlane : Set (EuclideanHalfSpace 2))ᶜ) F9 (F9.i ^ 2) →ₗ[F9]
          ReducedStatedSkein (halfPlaneOrientation.restrictOpens puncturedHalfPlane)
            F9 F9.i) := fun h => by
  have := ReducedStatedSanity.nontrivial_puncturedHalfPlane_F9
  exact zero_ne_one (map_one_of_isShiftMap h)

end HalfPlane

end

end Published2.MullerShift.Sanity
