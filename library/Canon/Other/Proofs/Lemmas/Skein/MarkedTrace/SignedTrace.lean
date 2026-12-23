import Canon.Other.Proofs.Lemmas.Skein.MarkedTrace.EdgeLevels
import Canon.Other.Proofs.Lemmas.Skein.MarkedTrace.LevelledDiagram
import Canon.Other.Proofs.Lemmas.Skein.MarkedTrace.RaisedStateSum
import Canon.Other.Proofs.Lemmas.Skein.MarkedTrace.Assembly
import Canon.Other.Proofs.Lemmas.Skein.MarkedTrace.Segments
import Canon.Other.Proofs.Lemmas.Skein.HeightExchange.EndHeights
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.LeadingTerm.PlusPiece
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.CuttingChange
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.LeadingTerm.SplitSum
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Specialisation

/-!
# The trace of a normal link with signs

For a normal link with all signs `+` the loops are put, at levels ordered alike across each face
with a boundary side, below the arcs. In the state sum of the trace only states without bad arcs
in those faces then count, which bounds the exponents at the first corners.

## Main results

* `Canon.IdealTriangulation.IsQuantumTrace.exponents_of_normal`
-/

noncomputable section

open Set
open scoped Manifold TensorProduct

namespace Canon

open Skein BasedQuantumTorus MulOpposite TriangleGluing

universe u

namespace IdealTriangulation.IsQuantumTrace

variable {S : MarkedSurface} {T : IdealTriangulation S} {K : Type u} [Field K] {ω : Kˣ}
  {g : StatedSkeinAlgebra S.puncturedOrientation ω⁻¹ →ₐ[K] (T.gluing.balancedAlgebra ω)ᵐᵒᵖ}
  (hhom : ∀ (P : MarkedSurface), P.IsIdealTriangle → ∀ (T' : IdealTriangulation P)
    (g : StatedSkeinAlgebra P.puncturedOrientation ω⁻¹ →ₐ[K]
      (T'.gluing.ChekhovFockAlgebra ω)ᵐᵒᵖ),
    (T'.HasCornerValues ω fun α =>
      unop (g (StatedSkeinAlgebra.mk P.puncturedOrientation ω⁻¹ α))) →
    ∀ γ : StatedTangle P.punctured, ∃ c : K,
      unop (g (StatedSkeinAlgebra.mk P.puncturedOrientation ω⁻¹ γ)) =
        c • monomial ω T'.gluing.skewAdjacency (signSum (T'.endEdge γ.toTangle) γ.state))
include hhom

/-- **The exponents of the trace of a normal link.** They have nonnegative coordinates at the
first corners, none is flat if a strand is parallel to the boundary, and if the turning strands
hug the boundary the greatest flat one is the signed exponent. -/
theorem exponents_of_normal (hg : T.IsQuantumTrace ω g) (hear : T.gluing.HasNoEar)
    {α : StatedTangle S.punctured} (hα : α.IsPlus) {c : Fin T.numFaces × Fin 3 → ℕ}
    (hc : T.IsNormalWithColour α.toTangle c) {x : T.gluing.ChekhovFockAlgebra ω}
    (hx : x = ((unop (g (StatedSkeinAlgebra.mk S.puncturedOrientation ω⁻¹ α)) :
      T.gluing.balancedAlgebra ω) : T.gluing.ChekhovFockAlgebra ω)) :
    (∀ y, (basis ω T.gluing.skewAdjacency).repr x y ≠ 0 → T.gluing.IsFirstNonneg y) ∧
    (T.gluing.HasBoundaryChain c → ∀ y, (basis ω T.gluing.skewAdjacency).repr x y ≠ 0 →
      ¬T.gluing.IsFlat y) ∧
    ∀ H, T.gluing.IsHug c H →
      (basis ω T.gluing.skewAdjacency).repr x (T.gluing.signedExponent c H) ≠ 0 ∧
      ∀ y, (basis ω T.gluing.skewAdjacency).repr x y ≠ 0 → T.gluing.IsFlat y →
        y ≤ T.gluing.signedExponent c H := by
  classical
  obtain ⟨G, Tp, π, gp, htri, hG, hcorner, hsum⟩ := id hg
  obtain ⟨G₀, Tp₀, π₀, β₀, htri₀, hG₀, hn₀⟩ := hc.exists_isNormal
  obtain ⟨β, hn⟩ := hn₀.exists_isNormal_of_isCompatible htri₀ hG₀ htri hG
  have hd := hn.isEmbeddedDiagram
  -- the levelled diagram
  obtain ⟨X, lev, hX, hlev, hmemX, hlevinj, hmono⟩ := hn.exists_levels htri hG hear hc
  have := S.secondCountableTopology_carrier
  have : LocallyCompactSpace S.punctured := S.punctured.isOpen.locallyCompactSpace
  let mk := StatedSkeinAlgebra.mk (R := K) S.puncturedOrientation ω⁻¹
  obtain ⟨α', ⟨w, hw⟩, hd', hplus', hsh, hbdry, hhalf, htop, htr, hatX⟩ :=
    α.exists_levelled hd hX lev hlev
      (r := fun a b => ∃ z : ℤ, mk a = (((ω⁻¹) ^ z : Kˣ) : K) • mk b)
      (fun h => ⟨0, by
        rw [zpow_zero, Units.val_one, one_smul]
        exact StatedSkeinAlgebra.mk_eq_of_isIsotopic h⟩)
      (fun ⟨a, h₁⟩ ⟨b, h₂⟩ => ⟨a + b, by rw [h₁, h₂, smul_smul, zpow_add, Units.val_mul]⟩)
      fun u hu p q hpq hlt hgap hu' => StatedTangle.exists_zpow_mk_withEndHeights_swap_of_eq α hd
        hu hpq hlt hgap hu' ((hα p).trans (hα q).symm)
  have hα' : α'.IsPlus := hplus' hα
  have hmem : ∀ {z}, z ∈ α'.image → ∀ {e}, ¬T.gluing.IsBoundaryEdge e →
      (z.1 : S.carrier) ∈ (T.edge e).inner → z.1 ∈ X :=
    fun {z} hz {e} he hze => hmemX e he z.1 (hsh ▸ mem_image_of_mem _ hz) hze
  obtain ⟨β', hn'⟩ := hn.exists_isNormal_of_heights hG hd' hsh htr fun e he z hz z' hz' hzz => by
    rcases lt_or_gt_of_ne (hhalf z hz.1) with hlt | hlt
    · have hlt' : z'.2 < 1 / 2 := lt_of_eq_of_lt hzz.symm hlt
      refine hd'.injOn_fst hz.1 hz'.1
        (hlevinj e he ⟨hmem hz.1 he hz.2, hz.2⟩ ⟨hmem hz'.1 he hz'.2, hz'.2⟩ ?_)
      rwa [← hatX z hz.1 hlt (hmem hz.1 he hz.2), ← hatX z' hz'.1 hlt' (hmem hz'.1 he hz'.2)]
    · exact htop z hz.1 z' hz'.1 hlt hzz
  have hc' : T.IsNormalWithColour α'.toTangle c := by
    refine ⟨⟨G, Tp, π, β', htri, hG, hn'⟩, fun h => ?_⟩
    rw [← hc.crossingCount_side h, IdealTriangulation.crossingCount,
      IdealTriangulation.crossingCount, ← image_image (fun x : S.punctured => (x : S.carrier)),
      hsh, image_image]
  -- the order of the segments
  have hheight : ∀ k (p : (β' k).End), ((β' k).endPoint p).height < 1 / 2 →
      ¬T.gluing.IsBoundaryEdge (π k ((Tp k).endEdge (β' k) p)) →
      ((β' k).endPoint p).height = lev (G.proj k ((β' k).endPoint p).proj.1) := fun k p hlt he =>
    have hz : G.thickProj k ((β' k).endPoint p).proj ∈ α'.image :=
      ⟨_, (hn'.isPreimage k).subset ((β' k).endPoint_mem_support p), rfl⟩
    hatX _ hz hlt (hmem hz he
      ((hG.1 k _).subset ⟨_, (Tp k).endOnEdge_endEdge (β' k) p, rfl⟩))
  obtain ⟨upper, raised, b, r, hr, hb, hur, hglue, hbd, hbdface, hsep⟩ :=
    hn'.exists_segmentOrder htri hG hbdry hhalf htop
      fun k hk p q hp hq hpq hnp hnq hlt => by
        rw [hheight k _ (hp _) (hnp _), hheight k _ (hq _) (hnq _)]
        rw [hheight k p (hp p.2) (hnp p.2), hheight k q (hq q.2) (hnq q.2)] at hlt
        exact hmono α'.toTangle β' hn' hsh k hk p q hpq hnp hnq hlt
  -- the values in the pieces
  have hd'' : ∀ k, (β' k).IsEmbeddedDiagram := hn'.isPreimage.isEmbeddedDiagram hd'
  have hplus : ∀ k (γ : Tangle (G.piece k).punctured), γ.IsEmbeddedDiagram → γ.numLoops = 0 →
      (∀ i, (Tp k).endEdge γ (i, false) ≠ (Tp k).endEdge γ (i, true)) → ∃ d : K, IsUnit d ∧
        unop (gp k (StatedSkeinAlgebra.mk (G.piece k).puncturedOrientation ω⁻¹ ⟨γ, fun _ => 1⟩)) =
          d • monomial ω (Tp k).gluing.skewAdjacency (signSum ((Tp k).endEdge γ) fun _ => 1) := by
    intro k γ hγ hγ₀ hne
    have := (G.piece k).secondCountableTopology_carrier
    have : LocallyCompactSpace (G.piece k).punctured :=
      (G.piece k).punctured.isOpen.locallyCompactSpace
    obtain ⟨z, hz⟩ := exists_value_const_eq_zpow_smul_monomial (htri k) (Tp k) ω (gp k) (hcorner k)
      γ hγ hγ₀ hne fun u hu p q hpq hlt hgap hu' => by
        obtain ⟨z, hz⟩ := StatedTangle.exists_zpow_mk_withEndHeights_swap_of_eq (R := K)
          (o := (G.piece k).puncturedOrientation) (A := ω⁻¹)
          (⟨γ, fun _ => 1⟩ : StatedTangle _) hγ hu hpq hlt hgap hu' rfl
        exact ⟨-z, by rw [zpow_neg, ← inv_zpow]; exact hz⟩
    exact ⟨_, Units.isUnit _, hz⟩
  choose v hv hzero hunit using fun k => exists_coeff_value_eq_smul_monomial_of_split (htri k)
    (Tp k) ω (gp k) (hcorner k) (hhom _ (htri k) (Tp k) (gp k) (hcorner k)) (hplus k) (β' k)
    (hn'.numLoops_eq k) (hd'' k) (hn'.endEdge_ne k) (raised k) (b k)
    (fun i _ => hb k i) (r k) (hr k) (hsep k)
  set x' : T.gluing.ChekhovFockAlgebra ω :=
    ((unop (g (mk α')) : T.gluing.balancedAlgebra ω) : T.gluing.ChekhovFockAlgebra ω) with hx'
  have hsum' := hsum α' β' hn'.isPreimage
  simp only [hv] at hsum'
  obtain ⟨hnn, hchain, hhug⟩ := hn'.repr_of_raisedStateSum htri hG hear hα' hc' upper raised b hb
    hur hglue hbd hbdface (x := x') v hsum' hzero
    fun k s h₁ h₂ => (hunit k s h₁ h₂).ne_zero
  -- back to the link
  have hscale : x = ((ω⁻¹ ^ w : Kˣ) : K) • x' := by
    rw [hx, hx', show StatedSkeinAlgebra.mk S.puncturedOrientation ω⁻¹ α = _ from hw, map_smul,
      unop_smul, Subalgebra.coe_smul]
  have hrepr : ∀ y, (basis ω T.gluing.skewAdjacency).repr x y ≠ 0 ↔
      (basis ω T.gluing.skewAdjacency).repr x' y ≠ 0 := fun y => by
    rw [hscale, map_smul, Finsupp.smul_apply]
    exact ⟨right_ne_zero_of_smul, fun h => smul_ne_zero (Units.ne_zero _) h⟩
  have hbal : ∀ y, (basis ω T.gluing.skewAdjacency).repr x y ≠ 0 → T.gluing.IsBalanced y :=
    fun y hy => QuantumTrace.isBalanced_of_mem_support (hx ▸ SetLike.coe_mem _)
      (Finsupp.mem_support_iff.2 hy)
  have hform : ∀ {y}, T.gluing.IsBalanced y → ∀ k,
      T.gluing.cornerForm k y = 2 * T.gluing.corner y k :=
    fun {y} hy k => (T.gluing.cornerForm_apply k y).trans (two_mul_corner hy k).symm
  refine ⟨fun y hy => ⟨hbal y hy, fun k hk => ?_⟩, fun hch y hy hflat => ?_,
    fun H hH => ⟨(hrepr _).2 (hhug H hH).1, fun y hy hflat => ?_⟩⟩
  · have := hform (hbal y hy) k
    have := hnn y ((hrepr y).1 hy) k hk
    omega
  · obtain ⟨k, hk, hne⟩ := hchain hch y ((hrepr y).1 hy)
    exact hne (by rw [hform (hbal y hy) k, hflat k hk, mul_zero])
  · exact (hhug H hH).2 y ((hrepr y).1 hy) fun k hk => by
      rw [hform (hbal y hy) k, hflat k hk, mul_zero]

end IdealTriangulation.IsQuantumTrace

end Canon

end
