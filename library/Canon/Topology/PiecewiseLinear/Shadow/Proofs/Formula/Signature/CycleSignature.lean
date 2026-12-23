/-
The signature read on the weights of the regions of a shadow.
-/
import Canon.Lemmas.Topology.PiecewiseLinear.Cochain.DualCocycle
import Canon.Lemmas.Topology.PiecewiseLinear.Cochain.SupportedSignature
import Canon.Topology.PiecewiseLinear.Collapse
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Orientable.SimpleTriangulation
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Signature.LinkClasses
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Signature.RegionCycles
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Signature.RegionWeights

/-!
# The signature of a collapsible manifold on the weights of regions

When an oriented 4-manifold collapses onto a shadow, its classes are the weights of the regions
with flux zero, and its signature is that of any form on them which gives, in the triangulations
around the shadow, the values of dual cocycles on their cycles.

## Main definitions and results

* `ShadowSignature.fluxFree`: the weights with flux zero.
* `ShadowSignature.weightChain`: their chains.
* `ShadowSignature.signature_eq_of_pairing`: the signature.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines
open HandleCalculus SimplicialCochain
open scoped QuadraticMap

namespace ShadowSignature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {T : SimplicialComplex ℝ E} {ρ : Type*}

/-- The weights of the regions whose signed sums round every edge vanish. -/
def fluxFree (hT : T.faces.Finite) (ε : T.RegionOrientation) (region : Finset E → ρ) :
    Submodule ℝ (ρ → ℝ) where
  carrier := {n | ∀ u w : E, ∑ᶠ z, (ε.toFun ![z, u, w] : ℝ) * n (region {z, u, w}) = 0}
  zero_mem' := fun u w => finsum_eq_zero_of_forall_eq_zero fun z => by simp
  add_mem' {n n'} h h' u w := by
    have hfin : ∀ n : ρ → ℝ, (Function.support fun z =>
        (ε.toFun ![z, u, w] : ℝ) * n (region {z, u, w})).Finite := fun n =>
      (hT.biUnion fun s _ => s.finite_toSet).subset fun z hz => by
        refine mem_biUnion (x := Finset.univ.image ![z, u, w]) (by_contra fun hf => hz ?_)
          (Finset.mem_image_of_mem ![z, u, w] (Finset.mem_univ 0))
        simp [ε.toFun_eq_zero _ fun hv => hf hv.2]
    simp only [Pi.add_apply, mul_add]
    rw [finsum_add_distrib (hfin n) (hfin n'), h u w, h' u w, add_zero]
  smul_mem' := fun a n h u w => by
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ a]
    rw [← mul_finsum, h u w, mul_zero]

/-- Chains depend linearly on the weights. -/
theorem regionChain_linear (ε : T.RegionOrientation) (r : ℝ) (m m' : Finset E → ℝ)
    (v : Fin 3 → E) : regionChain T ε (fun t => r * m t + m' t) v =
      r * regionChain T ε m v + regionChain T ε m' v := by
  unfold regionChain
  split_ifs <;> ring

/-- The chain of a weight of the regions. -/
def weightChain (hT : T.faces.Finite) (ε : T.RegionOrientation) (region : Finset E → ρ) :
    fluxFree hT ε region →ₗ[ℝ] ((Fin 3 → E) → ℝ) where
  toFun n := regionChain T ε fun t => n.1 (region t)
  map_add' n n' := funext fun v => by
    have h := regionChain_linear ε 1 (fun t => n.1 (region t)) (fun t => n'.1 (region t)) v
    simp only [one_mul] at h
    exact h
  map_smul' a n := funext fun v => by
    have h := regionChain_linear ε a (fun t => n.1 (region t)) (fun _ => 0) v
    simp only [add_zero] at h
    rw [show regionChain T ε (fun _ => (0 : ℝ)) v = 0 by unfold regionChain; split_ifs <;> simp,
      add_zero] at h
    exact h

variable {K : SimplicialComplex ℝ E} {c : Finset E → E} {X : Set E}

/-- A derived triangle in the polyhedron is a listing in its centres. -/
theorem isOrderedFace_restrict_derived (hc : IsCentreMap K c) (hfull : fullSet K X = X) {n : ℕ}
    {v : Fin (n + 1) → E} :
    (restrict (derived K c hc) X).IsOrderedFace v ↔
      (derived K c hc).IsOrderedFace v ∧ ∀ i, v i ∈ centresIn K c X := by
  refine ⟨fun ⟨hi, hf, hX⟩ => ⟨⟨hi, hf⟩, fun i => ?_⟩, fun ⟨hv, hA⟩ => ⟨hv.1, hv.2, fun z hz => ?_⟩⟩
  · obtain ⟨C, hC, -, hCv⟩ := mem_derived.1 hf
    obtain ⟨r, hr, hrv⟩ := Finset.mem_image.1
      (hCv.symm ▸ Finset.mem_image_of_mem v (Finset.mem_univ i) : v i ∈ C.image c)
    rw [← hrv, centre_mem_centresIn hc (hC.1 r hr)]
    exact (centre_mem_iff hc hfull (hC.1 r hr)).1
      (hrv ▸ hX (Finset.mem_coe.2 (Finset.mem_image_of_mem v (Finset.mem_univ i))))
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
    exact centresIn_subset hc hfull (hA i)

/-- The derived subdivision of a subdivision is a subdivision. -/
theorem isSubdivision_restrict_derived (hc : IsCentreMap K c) (hfull : fullSet K X = X)
    (hsub : IsSubdivision (restrict K X) T) :
    IsSubdivision (restrict (derived K c hc) X) T := by
  have h := isSubdivision_derived (isCentreMap_restrict (A := X) hc)
  refine ⟨?_, fun s hs => ?_⟩
  · rw [← hsub.space_eq, space_restrict, space_restrict, fullSet_derived hc hfull, hfull]
  · obtain ⟨t, ht, hst⟩ := h.exists_openFace_subset (faces_restrict_derived hc hfull ▸ hs)
    obtain ⟨r, hr, htr⟩ := hsub.exists_face t ht
    exact ⟨r, hr, (subset_convexHull ℝ _).trans ((convexHull_subset_of_openFace_subset hst).trans
      (convexHull_min htr (convex_convexHull ℝ _)))⟩

variable {hc : IsCentreMap K c} {hD : (derived K c hc).faces.Finite}
  {f : (Fin 3 → E) → ℝ} (hdim : ∀ s ∈ K.faces, s.card ≤ 5) (hfull : fullSet K X = X)
  (h3 : ∀ r ∈ (restrict K X).faces, r.card ≤ 3)
  (hRfin : (restrict (derived K c hc) X).faces.Finite)
  (hperm : ∀ v, (restrict (derived K c hc) X).IsOrderedFace v → ∀ π : Equiv.Perm (Fin 3),
    f (v ∘ π) = (Equiv.Perm.sign π : ℤ) * f v)
include hdim hfull h3 hperm

/-- The sum of the fronts at an edge with colours in order is that of the triangles there. -/
theorem sum_fronts_eq_sum_apices (j : Fin 3) {g : Fin 2 → E}
    (hg : ∀ k, (centreColour K c (g k) : ℕ) = j.succAbove k) :
    ∑ t ∈ fronts hD (centreColour K c) (centresIn K c X) with t ∘ j.succAbove = g, f t =
      (-1 : ℝ) ^ (j : ℕ) * ∑ a ∈ apices hRfin (g 0) (g 1), f ![a, g 0, g 1] := by
  classical
  have hins : ∀ a, (Fin.insertNth (α := fun _ => E) j a g) = ![a, g 0, g 1] ∘ ⇑(Fin.cycleRange j) :=
    fun a => by
    funext k
    fin_cases j <;> fin_cases k <;> rfl
  have hfront : ∀ t : Fin 3 → E, t ∈ fronts hD (centreColour K c) (centresIn K c X) ↔
      (restrict (derived K c hc) X).IsOrderedFace t ∧ ∀ i, (centreColour K c (t i) : ℕ) = i :=
    fun t => by
      rw [mem_fronts, isOrderedFace_restrict_derived hc hfull, and_assoc]
      exact and_congr_right fun _ => forall_and
  have hface : ∀ a, (restrict (derived K c hc) X).IsOrderedFace ![a, g 0, g 1] →
      Fin.insertNth (α := fun _ => E) j a g ∈ fronts hD (centreColour K c) (centresIn K c X) := fun a ha => by
    refine (hfront _).2 ⟨hins a ▸ (isOrderedFace_comp_perm _ _).2 ha, fun i => ?_⟩
    rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨k, rfl⟩
    · rw [Fin.insertNth_apply_same]
      have h := (isOrderedFace_restrict_derived hc hfull).1 ha
      have hle := Fin.le_def.1 (centreColour_le_two hc h3 (h.2 0))
      have hinj := injective_col_comp (fun s hs => injOn_centreColour hdim hs) h.1
      have h0 : ∀ k, (centreColour K c a : ℕ) ≠ i.succAbove k := fun k e => by
        have := hinj (show (centreColour K c ∘ ![a, g 0, g 1]) 0 =
          (centreColour K c ∘ ![a, g 0, g 1]) k.succ from Fin.ext (by
            fin_cases k <;> simpa using e.trans (hg _).symm))
        exact absurd this.symm (Fin.succ_ne_zero k)
      have := h0 0
      have := h0 1
      simp at hle
      fin_cases i <;> simp [Fin.succAbove] at * <;> omega
    · rw [Fin.insertNth_apply_succAbove]
      exact hg k
  rw [Finset.mul_sum]
  refine Finset.sum_nbij' (fun t => t j) (fun a => Fin.insertNth j a g) (fun t ht => ?_)
    (fun a ha => ?_) (fun t ht => ?_) (fun a _ => Fin.insertNth_apply_same _ _ _) fun t ht => ?_
  · simp only [Finset.mem_filter] at ht
    refine (mem_apices hRfin).2 ((isOrderedFace_comp_perm _ (Fin.cycleRange j)).1 ?_)
    rw [← hins, ← ht.2]
    exact (Fin.insertNth_self_removeNth j t).symm ▸ ((hfront t).1 ht.1).1
  · exact Finset.mem_filter.2 ⟨hface a ((mem_apices hRfin).1 ha),
      funext fun k => Fin.insertNth_apply_succAbove (α := fun _ => E) j a g k⟩
  · simp only [Finset.mem_filter] at ht
    rw [← ht.2]
    exact Fin.insertNth_self_removeNth j t
  · simp only [Finset.mem_filter] at ht
    have hte : t = Fin.insertNth j (t j) g := by
      rw [← ht.2]; exact (Fin.insertNth_self_removeNth j t).symm
    conv_lhs => rw [hte, hins, hperm _ ((isOrderedFace_comp_perm _ (Fin.cycleRange j)).1
      (hins (t j) ▸ hte ▸ ((hfront t).1 ht.1).1)), Fin.sign_cycleRange]
    push_cast
    rfl

/-- The cycles on the fronts are those on the triangles of the polyhedron. -/
theorem isFrontCycle_iff_apices :
    IsFrontCycle (fronts hD (centreColour K c) (centresIn K c X)) f ↔
      ∀ x y, ∑ a ∈ apices hRfin x y, f ![a, x, y] = 0 := by
  classical
  constructor
  · intro h x y
    rcases (apices hRfin x y).eq_empty_or_nonempty with h0 | ⟨a, ha⟩
    · simp [h0]
    obtain ⟨hv, hA⟩ := (isOrderedFace_restrict_derived hc hfull).1 ((mem_apices hRfin).1 ha)
    have hinj := injective_col_comp (fun s hs => injOn_centreColour hdim hs) hv
    have hlt : ∀ i, (centreColour K c (![a, x, y] i) : ℕ) < 3 := fun i => by
      have := Fin.le_def.1 (centreColour_le_two hc h3 (hA i))
      simp only [Fin.val_two] at this
      omega
    have hxy : (centreColour K c x : ℕ) ≠ centreColour K c y := fun e =>
      absurd (hinj (show (centreColour K c ∘ ![a, x, y]) 1 = (centreColour K c ∘ ![a, x, y]) 2
        from Fin.ext e)) (by decide)
    have key : ∀ x y : E, (centreColour K c x : ℕ) < centreColour K c y →
        (centreColour K c y : ℕ) < 3 → ∑ a ∈ apices hRfin x y, f ![a, x, y] = 0 := by
      intro x y hlt hy
      obtain ⟨j, hj⟩ : ∃ j : Fin 3, (centreColour K c x : ℕ) = j.succAbove 0 ∧
          (centreColour K c y : ℕ) = j.succAbove 1 := by
        have : ∀ p q : Fin 3, p < q → ∃ j : Fin 3, p = j.succAbove 0 ∧ q = j.succAbove 1 := by decide
        obtain ⟨j, h1, h2⟩ := this ⟨centreColour K c x, hlt.trans hy⟩ ⟨centreColour K c y, hy⟩ hlt
        exact ⟨j, congrArg Fin.val h1, congrArg Fin.val h2⟩
      have hs := sum_fronts_eq_sum_apices hdim hfull h3 hRfin hperm (hD := hD) j (g := ![x, y])
        fun k => by fin_cases k <;> [exact hj.1; exact hj.2]
      rw [h j ![x, y], eq_comm] at hs
      simpa using hs
    rcases lt_or_gt_of_ne hxy with hl | hl
    · exact key x y hl (hlt 2)
    · have hflip : ∀ a, (restrict (derived K c hc) X).IsOrderedFace ![a, x, y] →
          f ![a, y, x] = -f ![a, x, y] := fun a ha => by
        rw [show (![a, y, x] : Fin 3 → E) = ![a, x, y] ∘ ⇑(Equiv.swap (1 : Fin 3) 2) by
          funext k; fin_cases k <;> rfl, hperm _ ha, Equiv.Perm.sign_swap (by decide)]
        simp
      have hap : apices hRfin y x = apices hRfin x y := by
        ext b
        rw [mem_apices, mem_apices, show (![b, y, x] : Fin 3 → E) =
          ![b, x, y] ∘ ⇑(Equiv.swap (1 : Fin 3) 2) by funext k; fin_cases k <;> rfl,
          isOrderedFace_comp_perm]
      have h' := key y x hl (hlt 1)
      rw [hap, Finset.sum_congr rfl fun b hb => hflip b ((mem_apices hRfin).1 hb),
        Finset.sum_neg_distrib, neg_eq_zero] at h'
      exact h'
  · intro h j g
    by_cases hg : ∃ t ∈ fronts hD (centreColour K c) (centresIn K c X), t ∘ j.succAbove = g
    · obtain ⟨t, ht, rfl⟩ := hg
      rw [sum_fronts_eq_sum_apices hdim hfull h3 hRfin hperm j (g := t ∘ j.succAbove)
        fun k => ((mem_fronts.1 ht).2 _).2, h, mul_zero]
    · exact Finset.sum_eq_zero fun t ht => absurd ⟨t, (Finset.mem_filter.1 ht).1,
        (Finset.mem_filter.1 ht).2⟩ hg

omit hdim hfull h3 hperm

/-- **The signature on the weights of the regions.** -/
theorem signature_eq_of_pairing [FiniteDimensional ℝ E] {W : SimplicialComplex ℝ E}
    {oW : W.Orientation 4} (hW : W.IsCombinatorialManifoldWithBoundary 4) {X : Set E}
    (hX : IsFlatSimpleSubpolyhedron X W.space) (hcol : PolyhedronCollapses W.space X)
    {T : SimplicialComplex ℝ E} (hT : T.faces.Finite) (hTX : T.space = X)
    (ε : T.RegionOrientation) (region : Finset E → Regions X)
    (hreg : ∀ t ∈ T.faces, t.card = 3 →
      (region t).1 = regionAt X ((3 : ℝ)⁻¹ • ∑ y ∈ t, y))
    (q : QuadraticForm ℝ (fluxFree hT ε region))
    (hq : ∀ (K : SimplicialComplex ℝ E) (oK : K.Orientation 4) (c : Finset E → E)
      (hc : IsCentreMap K c), IsOrientedRefinement oW oK →
      K.IsCombinatorialManifoldWithBoundary 4 → fullSet K X = X →
      Disjoint X (K.boundary 4).space → IsSubdivision (restrict K X) T →
      (∀ σ ∈ (restrict K X).faces, σ.card = 3 → ∃ e σ', e ∈ (restrict K X).faces ∧ e.card = 2 ∧
        σ' ∈ (restrict K X).faces ∧ σ'.card = 3 ∧ σ' ≠ σ ∧ e ⊆ σ ∧ e ⊆ σ' ∧
        ∀ τ ∈ (restrict K X).faces, τ.card = 3 → e ⊆ τ → τ = σ ∨ τ = σ') →
      ∀ (hdim : ∀ s ∈ K.faces, s.card ≤ 5) (hD : (derived K c hc).faces.Finite),
      ∀ z, ∀ φ ∈ cocycles (derived K c hc) ((derived K c hc).boundary 4) 2,
        (∀ u, (∀ i, u i ∉ centresIn K c X) → φ u = 0) →
        (∀ t ∈ fronts hD (centreColour K c) (centresIn K c X),
          dualChain hD (derivedOrientation hc hdim oK).toFun (centreColour K c) φ t =
            weightChain hT ε region z t) →
        ∑ t ∈ fronts hD (centreColour K c) (centresIn K c X),
          φ t * weightChain hT ε region z t = q z) :
    oW.signature = (sigPos q : ℤ) - sigNeg q := by
  classical
  obtain ⟨S, L, hS, hSW, hL, hSL⟩ := hcol
  obtain ⟨K, oK, hK, hKm, hfull, hdisj, hsub, hedge, href⟩ :=
    exists_shadowTriangulation hW oW hX hS hSW hT hTX
  obtain ⟨c, hc⟩ := exists_isCentreMap K
  have hXK : IsFlatSimpleSubpolyhedron X K.space := hK.space_eq.symm ▸ hX
  have hD : (derived K c hc).faces.Finite := finite_derived hK.finite
  have hdim := hK.card_le
  set oD := derivedOrientation hc hdim oK
  have hXT : IsClosedPLSimplePolyhedron T.space := hTX.symm ▸ hX.1
  have hT3 := (Shadow.triangles_of_isClosedPLSimplePolyhedron hT hXT).1
  have h3 : ∀ r ∈ (restrict K X).faces, r.card ≤ 3 := fun r hr => by
    obtain ⟨t, ht, hrt⟩ := hsub.exists_face r hr
    exact ((K.indep hr.1).card_le_card_of_subset_affineSpan
      (hrt.trans (convexHull_subset_affineSpan _))).trans (hT3 t ht)
  have hRfin : (restrict (derived K c hc) X).faces.Finite := hD.subset fun _ h => h.1
  have hR := isSubdivision_restrict_derived hc hfull hsub
  have hinj : ∀ s ∈ (derived K c hc).faces, Set.InjOn (centreColour K c) s :=
    fun s hs => injOn_centreColour hdim hs
  have hdown : ∀ s ∈ (derived K c hc).faces, ∀ x ∈ s, ∀ y ∈ s,
      centreColour K c x < centreColour K c y → y ∈ centresIn K c X → x ∈ centresIn K c X :=
    fun s hs x hx y hy => centresIn_down hc hs hx hy
  have hbd : ((derived K c hc).boundary 4).space = (K.boundary 4).space :=
    (isCombinatorialManifoldWithBoundary_of_isSubdivision hKm hD (isSubdivision_derived hc)).2
  have hbdry : ∀ s ∈ ((derived K c hc).boundary 4).faces, ∀ x ∈ s, x ∉ centresIn K c X :=
    fun s hs x hx hA => Set.disjoint_left.1 hdisj (centresIn_subset hc hfull hA)
      (hbd ▸ (((derived K c hc).boundary 4).subset_space hs (Finset.mem_coe.2 hx)))
  -- chains of weights alternate
  have hperm : ∀ m, ∀ v, (restrict (derived K c hc) X).IsOrderedFace v →
      ∀ π : Equiv.Perm (Fin 3),
        regionChain T ε m (v ∘ π) = (Equiv.Perm.sign π : ℤ) * regionChain T ε m v := by
    intro m v hv π
    obtain ⟨p, hp, hvp⟩ := exists_listing_around hR hT3 hv
    rw [regionChain_eq hT3 hp ((isOrderedFace_comp_perm v π).2 hv) fun i => hvp _,
      regionChain_eq hT3 hp hv hvp, Shadow.baryDet_comp_right,
      Shadow.unitSign_mul (baryDet_ne_zero_of_face hp hv hvp)]
    push_cast
    ring
  have : Finite (Regions X) := by subst hTX; exact finite_regions hT hXT
  rw [← hK.signature_eq, ← (isOrientedRefinement_derived
    (isOrientedRefinement_self hK.finite hdim oK) hKm hc).signature_eq]
  refine signature_eq_of_dualCocycles (hK := hD) (ω := oD) (A := centresIn K c X) hinj
    (fun χ hχ h0 => mem_coboundaries_of_vanish_on_fronts hc hdim h3 hfull hS
      (hK.space_eq.trans hSW.symm) href hSL hL hχ h0) hdown
    (fun n hn => exists_dualCocycle hinj hdown (fun x hx => centreColour_le_two hc h3 hx) hbdry
      (fun σ hσ h2 => exists_sorted_through hc hKm hσ h2)
      (fun m hj hval => frontChain_eq_zero_of_value hc hj hval) hn
      (fun e he h1 => exists_primitive_edgeLink hc hdim hXK hfull hK.finite hKm h3 oD hbdry he h1)
      fun a ha h0 ψ hψ hcl => exists_primitive_vertexLink hc hdim hXK hfull hK.finite ha h0 hψ hcl)
    (weightChain hT ε region) q ?_ ?_
    fun z φ hφ hsupp hd => hq K oK c hc hK hKm hfull hdisj hsub hedge hdim hD z φ hφ hsupp hd
  · exact fun z => (isFrontCycle_iff_apices hdim hfull h3 hRfin (hperm _)).2 fun x y =>
      sum_regionChain_eq_zero hT3 hR hRfin (m := fun t => z.1 (region t)) hT fun u w => z.2 u w
  · intro n hn
    -- the alternating function of a cycle
    let f : (Fin 3 → E) → ℝ := fun v => if (restrict (derived K c hc) X).IsOrderedFace v then
      ∑ π : Equiv.Perm (Fin 3),
        if v ∘ π ∈ fronts hD (centreColour K c) (centresIn K c X) then
          ((Equiv.Perm.sign π : ℤ) : ℝ) * n (v ∘ π) else 0 else 0
    have hfS : ∀ t ∈ fronts hD (centreColour K c) (centresIn K c X), f t = n t := fun t ht => by
      have htR : (restrict (derived K c hc) X).IsOrderedFace t :=
        (isOrderedFace_restrict_derived hc hfull).2
          ⟨(mem_fronts.1 ht).1, fun i => ((mem_fronts.1 ht).2 i).1⟩
      simp only [f]
      rw [if_pos htR]
      refine (Finset.sum_eq_single (1 : Equiv.Perm (Fin 3)) (fun π _ hπ => if_neg fun h => ?_)
        (by simp)).trans (by simp [ht])
      exact hπ (Equiv.ext fun i => Fin.ext
        (((mem_fronts.1 ht).2 (π i)).2.symm.trans ((mem_fronts.1 h).2 i).2))
    have hfperm : ∀ v, (restrict (derived K c hc) X).IsOrderedFace v →
        ∀ π : Equiv.Perm (Fin 3), f (v ∘ π) = (Equiv.Perm.sign π : ℤ) * f v := fun v hv π => by
      simp only [f]
      rw [if_pos hv, if_pos ((isOrderedFace_comp_perm v π).2 hv), Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft π) _ _ fun τ => ?_
      simp only [Equiv.coe_mulLeft, Equiv.Perm.coe_mul, Function.comp_assoc, Equiv.Perm.sign_mul]
      split_ifs
      · rcases Int.units_eq_one_or (Equiv.Perm.sign π) with e | e <;> simp [e]
      · simp
    have hcyc := (isFrontCycle_iff_apices hdim hfull h3 hRfin hfperm (hD := hD)).1 fun j g =>
      (Finset.sum_congr rfl fun t ht => hfS t (Finset.mem_filter.1 ht).1).trans (hn j g)
    obtain ⟨m, hm, hfm⟩ := exists_regionWeight hT3 hR hRfin (ε := ε) hT hfperm hcyc
    subst hTX
    obtain ⟨N, hN⟩ := exists_regionValue hT hXT hm region hreg
    have hNmem : N ∈ fluxFree hT ε region := fun u w => by
      refine (finsum_congr fun z => ?_).trans (hm u w)
      by_cases hf : T.IsOrderedFace ![z, u, w]
      · have hf2 := hf.2
        rw [image_triple] at hf2
        rw [hN _ hf2 (by
          rw [← image_triple z u w, Finset.card_image_of_injective _ hf.1]; simp)]
      · simp [ε.toFun_eq_zero _ hf]
    refine ⟨⟨N, hNmem⟩, fun t ht => ?_⟩
    have htR : (restrict (derived K c hc) T.space).IsOrderedFace t :=
      (isOrderedFace_restrict_derived hc hfull).2
        ⟨(mem_fronts.1 ht).1, fun i => ((mem_fronts.1 ht).2 i).1⟩
    obtain ⟨p, hp, hvp⟩ := exists_listing_around hR hT3 htR
    show regionChain T ε (fun t => N (region t)) t = n t
    rw [← hfS t ht, hfm t htR, regionChain_eq hT3 hp htR hvp, regionChain_eq hT3 hp htR hvp,
      hN _ hp.2 (by rw [Finset.card_image_of_injective _ hp.1]; simp)]

end ShadowSignature
