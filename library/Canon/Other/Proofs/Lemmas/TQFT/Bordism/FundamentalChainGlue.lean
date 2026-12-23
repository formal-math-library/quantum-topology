import Canon.Other.Proofs.Lemmas.TQFT.Bordism.FundamentalChain

/-!
# Fundamental chains of composite, disjoint and equivalent bordisms

Relative fundamental chains of bordisms are carried to one another by composition, disjoint union
and orientation preserving diffeomorphisms.
-/

noncomputable section

open Module Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.Bordism

open FiniteGauge

private theorem finrank_collar {d : ℕ} :
    finrank ℝ (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1)) = d + 1 := by
  simp

/-- Relative fundamental chains of composable bordisms with cancelling boundaries along the seam
add up to one of the composite. -/
theorem isFundamentalCycle_comp_zsmul {m : ℕ} {X Y Z : ClosedOrientedManifold (m + 1)}
    (W : Bordism X Y) (W' : Bordism Y Z) {zX : singularChains X.carrier (m + 1)}
    (hX : IsFundamentalCycle X.orientation zX) {zY : singularChains Y.carrier (m + 1)}
    {zZ : singularChains Z.carrier (m + 1)} (hZ : IsFundamentalCycle Z.orientation zZ)
    {c : singularChains W.carrier (m + 2)} (hc : IsFundamentalCycle W.orientation c)
    (hb : singularBoundary W.carrier (m + 1) c =
      (-1 : ℤ) ^ (m + 1) •
        (pushChain (outInclusion W) (m + 1) zY - pushChain (inInclusion W) (m + 1) zX))
    {c' : singularChains W'.carrier (m + 2)} (hc' : IsFundamentalCycle W'.orientation c')
    (hb' : singularBoundary W'.carrier (m + 1) c' =
      (-1 : ℤ) ^ (m + 1) •
        (pushChain (outInclusion W') (m + 1) zZ - pushChain (inInclusion W') (m + 1) zY)) :
    let C : singularChains (W.comp W').carrier (m + 2) :=
      pushChain (⟨(W.gluing W').inl, (W.gluing W').continuous_inl⟩ :
          C(W.carrier, (W.comp W').carrier)) (m + 2) c +
        pushChain (⟨(W.gluing W').inr, (W.gluing W').continuous_inr⟩ :
          C(W'.carrier, (W.comp W').carrier)) (m + 2) c'
    IsFundamentalCycle (W.comp W').orientation C ∧
      singularBoundary (W.comp W').carrier (m + 1) C =
        (-1 : ℤ) ^ (m + 1) • (pushChain (outInclusion (W.comp W')) (m + 1) zZ -
          pushChain (inInclusion (W.comp W')) (m + 1) zX) := by
  intro C
  let G := W.gluing W'
  let jl : C(W.carrier, (W.comp W').carrier) := ⟨G.inl, G.continuous_inl⟩
  let jr : C(W'.carrier, (W.comp W').carrier) := ⟨G.inr, G.continuous_inr⟩
  have hseam : jl.comp (outInclusion W) = jr.comp (inInclusion W') :=
    ContinuousMap.ext fun y ↦ G.inl_collar_zero y
  have hbd : singularBoundary (W.comp W').carrier (m + 1) C =
      (-1 : ℤ) ^ (m + 1) • (pushChain (outInclusion (W.comp W')) (m + 1) zZ -
        pushChain (inInclusion (W.comp W')) (m + 1) zX) := by
    show singularBoundary (W.comp W').carrier (m + 1)
      (pushChain jl (m + 2) c + pushChain jr (m + 2) c') = _
    rw [map_add, ← pushChain_singularBoundary, ← pushChain_singularBoundary, hb, hb',
      map_zsmul, map_zsmul, map_sub, map_sub, ← pushChain_comp, ← pushChain_comp, ← pushChain_comp,
      ← pushChain_comp, hseam,
      show outInclusion (W.comp W') = jr.comp (outInclusion W') from rfl,
      show inInclusion (W.comp W') = jl.comp (inInclusion W) from rfl]
    simp only [zsmul_sub]
    abel
  refine ⟨?_, hbd⟩
  obtain ⟨T, hT, hTb⟩ := (W.comp W').exists_isFundamentalCycle_boundary_eq_zsmul hX hZ
  have hz : IsSingularCycle (C - T) := by
    show singularBoundary (W.comp W').carrier (m + 1) (C - T) = 0
    rw [map_sub, hbd, hTb, sub_self]
  rw [isFundamentalCycle_iff] at hc hc' hT ⊢
  have hl : ∀ w ∈ G.away₁, (collarModel (m + 1)).IsInteriorPoint (jl w) →
      IsNullAway {jl w} (C - T) := fun w hw hp ↦ by
    have hd := G.isLocalDiffeomorphAt_inl hw
    have hcl := (hc.2 w ((hd.isInteriorPoint_iff (by simp)).2 hp)).pushChain
      (o' := (W.comp W').orientation) (f := jl) finrank_collar
      ((hd.isInteriorPoint_iff (by simp)).2 hp) hp (hd.mdifferentiableAt (by simp))
      (G.preservesOrientationAt_inl (hc₁ := W.isOrientationPreserving_gluing₁ W')
        (hc₂ := W.isOrientationReversing_gluing₂ W') hw) fun v hv ↦ G.inl_injective hv
    refine (hcl.congr ?_).isNullAway_sub hp (hT.2 _ hp)
    show IsNullAway _ (pushChain jl (m + 2) c + pushChain jr (m + 2) c' - _)
    rw [add_sub_cancel_left]
    exact isNullAway_of_mem (pushChain_mem jr (B := {jl w}ᶜ)
      (fun v (hv : G.inr v = G.inl w) ↦ G.inl_ne_inr hw hv.symm) c')
  have hr : ∀ w ∈ G.away₂, (collarModel (m + 1)).IsInteriorPoint (jr w) →
      IsNullAway {jr w} (C - T) := fun w hw hp ↦ by
    have hd := G.isLocalDiffeomorphAt_inr hw
    have hcl := (hc'.2 w ((hd.isInteriorPoint_iff (by simp)).2 hp)).pushChain
      (o' := (W.comp W').orientation) (f := jr) finrank_collar
      ((hd.isInteriorPoint_iff (by simp)).2 hp) hp (hd.mdifferentiableAt (by simp))
      (G.preservesOrientationAt_inr (hc₁ := W.isOrientationPreserving_gluing₁ W')
        (hc₂ := W.isOrientationReversing_gluing₂ W') hw) fun v hv ↦ G.inr_injective hv
    refine (hcl.congr ?_).isNullAway_sub hp (hT.2 _ hp)
    show IsNullAway _ (pushChain jl (m + 2) c + pushChain jr (m + 2) c' - _)
    rw [add_sub_cancel_right]
    exact isNullAway_of_mem (pushChain_mem jl (B := {jr w}ᶜ)
      (fun v (hv : G.inl v = G.inr w) ↦ G.inr_ne_inl hw hv.symm) c)
  refine ⟨?_, fun p hp ↦ (hT.2 p hp).congr ?_⟩
  · show singularBoundary (W.comp W').carrier (m + 1) C ∈ _
    rw [hbd, ← hTb]
    exact hT.1
  rcases G.exists_away_or_zero p with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩ | ⟨y, rfl⟩
  · exact hl w hw hp
  · exact hr w hw hp
  · -- at the seam: being null is constant near the point, and points off the seam come close
    obtain ⟨K, hK, hiff⟩ := exists_nhds_isNullAway_iff_of_mem_source
      ((W.comp W').interiorChart (G.seam (y, 0)))
      ((W.comp W').mem_interiorChart_source hp) hz
    obtain ⟨q, ⟨hqK, hqi⟩, w, hw, rfl⟩ := mem_closure_iff_nhds.1 (G.mem_closure_inl_away y) _
      (inter_mem hK (((collarModel (m + 1)).isOpen_interior (M := (W.comp W').carrier)
        one_ne_zero).mem_nhds hp))
    exact hiff _ hqK _ (mem_of_mem_nhds hK) (hl w hw hqi)

/-- The same for bordisms of surfaces, where the sign is one. -/
theorem isFundamentalCycle_comp {X Y Z : ClosedOrientedManifold 2} (W : Bordism X Y)
    (W' : Bordism Y Z) {zX : singularChains X.carrier 2}
    (hX : IsFundamentalCycle X.orientation zX) {zY : singularChains Y.carrier 2}
    {zZ : singularChains Z.carrier 2} (hZ : IsFundamentalCycle Z.orientation zZ)
    {c : singularChains W.carrier 3} (hc : IsFundamentalCycle W.orientation c)
    (hb : singularBoundary W.carrier 2 c =
      pushChain (outInclusion W) 2 zY - pushChain (inInclusion W) 2 zX)
    {c' : singularChains W'.carrier 3} (hc' : IsFundamentalCycle W'.orientation c')
    (hb' : singularBoundary W'.carrier 2 c' =
      pushChain (outInclusion W') 2 zZ - pushChain (inInclusion W') 2 zY) :
    let C : singularChains (W.comp W').carrier 3 :=
      pushChain (⟨(W.gluing W').inl, (W.gluing W').continuous_inl⟩ :
          C(W.carrier, (W.comp W').carrier)) 3 c +
        pushChain (⟨(W.gluing W').inr, (W.gluing W').continuous_inr⟩ :
          C(W'.carrier, (W.comp W').carrier)) 3 c'
    IsFundamentalCycle (W.comp W').orientation C ∧
      singularBoundary (W.comp W').carrier 2 C =
        pushChain (outInclusion (W.comp W')) 2 zZ - pushChain (inInclusion (W.comp W')) 2 zX := by
  intro C
  obtain ⟨h, h'⟩ := W.isFundamentalCycle_comp_zsmul W' (zY := zY) hX hZ hc (hb.trans (by norm_num))
    hc' (hb'.trans (by norm_num))
  exact ⟨h, h'.trans (by norm_num)⟩

variable {d : ℕ} {X Y X' Y' : ClosedOrientedManifold d}

/-- Fundamental chains of two bordisms add up to one of their disjoint union. -/
theorem isFundamentalCycle_sum (W : Bordism X Y) (W' : Bordism X' Y')
    {c : singularChains W.carrier (d + 1)} (hc : IsFundamentalCycle W.orientation c)
    {c' : singularChains W'.carrier (d + 1)} (hc' : IsFundamentalCycle W'.orientation c') :
    IsFundamentalCycle (W.sum W').orientation
      (pushChain (⟨Sum.inl, continuous_inl⟩ : C(W.carrier, (W.sum W').carrier)) (d + 1) c +
        pushChain (⟨Sum.inr, continuous_inr⟩ : C(W'.carrier, (W.sum W').carrier)) (d + 1) c') := by
  rw [isFundamentalCycle_iff] at hc hc' ⊢
  have hbd : (collarModel d).boundary (W.sum W').carrier =
      Sum.inl '' (collarModel d).boundary W.carrier ∪
        Sum.inr '' (collarModel d).boundary W'.carrier :=
    ModelWithCorners.boundary_disjointUnion
  refine ⟨?_, ?_⟩
  · show singularBoundary (W.sum W').carrier d (_ + _) ∈ _
    rw [map_add, ← pushChain_singularBoundary, ← pushChain_singularBoundary]
    refine add_mem (pushChain_mem_chainsWithin _ (fun x hx ↦ ?_) hc.1)
      (pushChain_mem_chainsWithin _ (fun x hx ↦ ?_) hc'.1)
    · rw [hbd]; exact Or.inl ⟨x, hx, rfl⟩
    · rw [hbd]; exact Or.inr ⟨x, hx, rfl⟩
  · rintro (x | x) hx
    · have hx' : (collarModel d).IsInteriorPoint x :=
        ((isLocalDiffeomorph_inl (I := collarModel d) (n := ∞) x).isInteriorPoint_iff
          (by simp)).2 hx
      refine ((hc.2 x hx').pushChain (o' := (W.sum W').orientation) finrank_collar
        (f := ⟨Sum.inl, continuous_inl⟩) hx' hx (mdifferentiableAt_inl x)
        (ManifoldOrientation.isOrientationPreserving_inl _ _ x)
        fun y h ↦ Sum.inl_injective h).congr ?_
      rw [add_sub_cancel_left]
      exact isNullAway_of_mem (pushChain_mem _ (B := {Sum.inl x}ᶜ) (fun a ↦ Sum.inr_ne_inl) c')
    · have hx' : (collarModel d).IsInteriorPoint x :=
        ((isLocalDiffeomorph_inr (I := collarModel d) (n := ∞) x).isInteriorPoint_iff
          (by simp)).2 hx
      refine ((hc'.2 x hx').pushChain (o' := (W.sum W').orientation) finrank_collar
        (f := ⟨Sum.inr, continuous_inr⟩) hx' hx (mdifferentiableAt_inr x)
        (ManifoldOrientation.isOrientationPreserving_inr _ _ x)
        fun y h ↦ Sum.inr_injective h).congr ?_
      rw [add_sub_cancel_right]
      exact isNullAway_of_mem (pushChain_mem _ (B := {Sum.inr x}ᶜ) (fun a ↦ Sum.inl_ne_inr) c)

/-- An orientation preserving diffeomorphism carries fundamental chains to fundamental chains. -/
theorem isFundamentalCycle_pushChain_diffeomorph {W W' : Bordism X Y}
    (φ : W.carrier ≃ₘ^∞⟮collarModel d, collarModel d⟯ W'.carrier)
    (hφ : IsOrientationPreserving W.orientation W'.orientation φ)
    {c : singularChains W.carrier (d + 1)} (hc : IsFundamentalCycle W.orientation c) :
    IsFundamentalCycle W'.orientation
      (pushChain (⟨φ, φ.continuous⟩ : C(W.carrier, W'.carrier)) (d + 1) c) := by
  rw [isFundamentalCycle_iff] at hc ⊢
  refine ⟨?_, fun y hy ↦ ?_⟩
  · show singularBoundary W'.carrier d _ ∈ _
    rw [← pushChain_singularBoundary]
    refine pushChain_mem_chainsWithin _ (fun x hx ↦ ?_) hc.1
    rw [← φ.image_boundary (by simp)]
    exact mem_image_of_mem _ hx
  · obtain ⟨x, rfl⟩ := φ.surjective y
    have hx : (collarModel d).IsInteriorPoint x :=
      ((φ.isLocalDiffeomorph x).isInteriorPoint_iff (by simp)).2 hy
    exact (hc.2 x hx).pushChain (f := ⟨φ, φ.continuous⟩) finrank_collar hx hy
      ((φ.mdifferentiable (by simp)) x) (hφ x) fun z h ↦ φ.injective h

end Canon.Bordism

end
