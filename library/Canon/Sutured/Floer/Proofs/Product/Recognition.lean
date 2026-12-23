/-
A sutured manifold with both sides carrying its fundamental group is a product.
-/
import Canon.Bridge.Proofs.Sutured.PieceBridge.Parts
import Canon.Knot.StateSurface.Proofs.SurfaceModel
import Canon.Lemmas.Sutured.Balanced
import Canon.Lemmas.Sutured.SideSurface
import Canon.Manifold3.Fibration.Proofs.Product
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Parts

/-!
# Recognition of product sutured manifolds

A connected irreducible balanced sutured manifold whose two sides `R₊` and `R₋` are connected and
have, by inclusion, the fundamental group of the manifold is a product.

Route: the sides are read as smooth surfaces through the piece of the sutured manifold, the
annuli give the side over the boundary of `R₊`, and the recognition of a product between bordered
surfaces gives the homeomorphism.

## Main results

* `FarFloer.Sutured.isProduct_of_bijective_map`
-/

noncomputable section

open Set Function Topology Manifold
open scoped Manifold ContDiff unitInterval

namespace FarFloer.Sutured

open _root_.Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡∂ 3) M} (γ : SuturedManifold o)

/-- The edge points of one side of the sutures are those of the annuli. -/
theorem mem_annuli_iff_exists_edge {ε : ℝ} {R : Set M} (hR : γ.IsSide ε R) {x : M} (hx : x ∈ R) :
    x ∈ γ.annuli ↔ ∃ i z, x = γ.collar i (z, ε) := by
  refine ⟨hR.exists_eq_collar_of_mem_annuli hx, ?_⟩
  rintro ⟨i, z, rfl⟩
  exact mem_iUnion.2 ⟨i, _, hR.neg_one_le, rfl⟩

/-- **A side of the sutures is a compact surface whose boundary is its edge points**: it is
homeomorphic to a smooth one, by a homeomorphism carrying the boundary onto the edges. -/
theorem exists_surfaceModel [ConnectedSpace M] (hT : γ.tori = ∅) {ε : ℝ} {R : Set M}
    (hR : (ε = 1 ∧ R = γ.rPlus) ∨ (ε = -1 ∧ R = γ.rMinus)) :
    ∃ (P : Type) (_ : TopologicalSpace P) (_ : T2Space P) (_ : CompactSpace P)
      (_ : ChartedSpace (EuclideanHalfSpace 2) P) (_ : IsManifold (𝓡∂ 2) ∞ P) (g : P ≃ₜ R),
      ∀ p, p ∈ (𝓡∂ 2).boundary P ↔ ((g p : R) : M) ∈ γ.annuli := by
  obtain ⟨N, _, _, _, _, _, _, -, Pc, e, hm, -, -⟩ := γ.exists_pieceModel hT
  have hs : γ.IsSideOfPiece Pc e R ε := by
    rcases hR with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hm.isSideOfPiece_rPlus hT, hm.isSideOfPiece_rMinus hT]
  have hside : γ.IsSide ε R := by
    rcases hR with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [γ.isSide_rPlus, γ.isSide_rMinus]
  obtain ⟨φ, hφ⟩ := hm.exists_partHomeomorph hs
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  have hW : Canon.IsTopologicalManifoldWithBoundary 2 ↥{n : N | Pc.height n = 0 ∧ 0 ≤ ε * Pc.sign n}
      ∧ Canon.manifoldBoundary 2 ↥{n : N | Pc.height n = 0 ∧ 0 ≤ ε * Pc.sign n} =
        {x : ↥{n : N | Pc.height n = 0 ∧ 0 ≤ ε * Pc.sign n} | (x : N) ∈ Pc.sutures} := by
    rcases hR with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [show {n : N | Pc.height n = 0 ∧ 0 ≤ (1 : ℝ) * Pc.sign n} = Pc.rPlus by
        simp [Canon.Sutured.Piece.rPlus]]
      exact Pc.isTopologicalManifoldWithBoundary_rPlus
    · rw [show {n : N | Pc.height n = 0 ∧ 0 ≤ (-1 : ℝ) * Pc.sign n} = Pc.rMinus by
        simp [Canon.Sutured.Piece.rMinus]]
      exact Pc.isTopologicalManifoldWithBoundary_rMinus
  have hW' := hW.1.of_homeomorph φ.symm
  have : CompactSpace R := isCompact_iff_compactSpace.1 hside.isClosed.isCompact
  obtain ⟨P, _, _, _, _, _, ⟨g⟩⟩ := SkeinStructure.exists_halfPlaneModel hW'
  refine ⟨P, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, g,
    fun p => ?_⟩
  rw [← Canon.manifoldBoundary_eq_boundary (M := P), ← (g.trans φ).injective.mem_set_image,
    Canon.image_manifoldBoundary, hW.2, mem_ofPred_eq, mem_annuli_iff_exists_edge γ hside (g p).2,
    hm.sutures_eq hT, mem_iUnion]
  refine exists_congr fun i => ⟨fun ⟨z, hz⟩ => ⟨z, ?_⟩, fun ⟨z, hz⟩ => ⟨z, ?_⟩⟩
  · have h1 : φ ⟨_, hside.mem_edge i z⟩ = φ (g p) :=
      Subtype.ext ((hφ i z _).trans hz)
    exact (congrArg Subtype.val (φ.injective h1)).symm
  · have h1 : g p = ⟨_, hside.mem_edge i z⟩ := Subtype.ext hz
    show e (γ.suture i z) = (φ (g p) : N)
    rw [h1]
    exact (hφ i z _).symm

/-- **A sutured manifold whose two sides carry its fundamental group is a product.** -/
theorem isProduct_of_bijective_map [ConnectedSpace M] (hbal : γ.IsBalanced)
    (hirr : Manifold3.IsIrreducible M) (hcP : IsConnected γ.rPlus) (hcM : IsConnected γ.rMinus)
    (hπP : ∀ x : γ.rPlus, Bijective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(γ.rPlus, M)) x))
    (hπM : ∀ x : γ.rMinus, Bijective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(γ.rMinus, M)) x)) :
    γ.IsProduct := by
  have hT := hbal.tori_eq_empty
  have : ConnectedSpace γ.rPlus := isConnected_iff_connectedSpace.1 hcP
  have : ConnectedSpace γ.rMinus := isConnected_iff_connectedSpace.1 hcM
  -- there is an annulus
  obtain ⟨x₀, -, hx₀⟩ := hbal.1 (Classical.arbitrary M)
  obtain ⟨_, -, hy⟩ := hbal.2.2 x₀ hx₀
  obtain ⟨i₀₀, -, -⟩ := mem_iUnion.1 hy
  refine ⟨hT, fun x hx => ⟨γ.collar i₀₀ (1, 1), ?_, mem_iUnion.2 ⟨i₀₀, _, by norm_num, rfl⟩⟩, ?_⟩
  · rw [hcP.isPreconnected.connectedComponentIn hx]
    exact (γ.mem_rPlus_iff i₀₀ _).2 le_rfl
  obtain ⟨P, _, _, _, _, _, g, hg⟩ := exists_surfaceModel γ hT (R := γ.rPlus) (.inl ⟨rfl, rfl⟩)
  obtain ⟨Q, _, _, _, _, _, k, hk⟩ := exists_surfaceModel γ hT (R := γ.rMinus) (.inr ⟨rfl, rfl⟩)
  have : ConnectedSpace P := g.symm.surjective.connectedSpace g.symm.continuous
  have : ConnectedSpace Q := k.symm.surjective.connectedSpace k.symm.continuous
  let i₀ : C(P, M) :=
    (⟨Subtype.val, continuous_subtype_val⟩ : C(γ.rPlus, M)).comp (g : C(P, γ.rPlus))
  let i₁ : C(Q, M) :=
    (⟨Subtype.val, continuous_subtype_val⟩ : C(γ.rMinus, M)).comp (k : C(Q, γ.rMinus))
  have hr₀ : range i₀ = γ.rPlus := by
    show range (Subtype.val ∘ g) = _
    rw [g.surjective.range_comp, Subtype.range_coe]
  have hr₁ : range i₁ = γ.rMinus := by
    show range (Subtype.val ∘ k) = _
    rw [k.surjective.range_comp, Subtype.range_coe]
  -- the edges of the upper side
  let E : Fin γ.numAnnuli × Circle → ↥((𝓡∂ 2).boundary P) := fun q =>
    ⟨g.symm ⟨γ.collar q.1 (q.2, 1), γ.isSide_rPlus.mem_edge q.1 q.2⟩, by
      rw [hg, g.apply_symm_apply]
      exact mem_iUnion.2 ⟨q.1, _, by norm_num, rfl⟩⟩
  have hcc : ∀ t : ℝ, Continuous fun q : Fin γ.numAnnuli × Circle => γ.collar q.1 (q.2, t) :=
    fun t => continuous_prod_of_discrete_left.2 fun i =>
      (γ.collar i).contMDiff.continuous.comp (by fun_prop)
  have hEc : Continuous E := ((g.symm.continuous.comp ((hcc 1).subtype_mk _))).subtype_mk _
  have hinj : ∀ {i j z w t s}, γ.collar i (z, t) = γ.collar j (w, s) → i = j ∧ z = w ∧ t = s :=
    fun {i j z w t s} h => by
    obtain rfl : i = j := by_contra fun hij =>
      disjoint_left.1 (γ.collar_disjoint hij) (mem_range_self (z, t)) ⟨(w, s), h.symm⟩
    exact ⟨rfl, Prod.ext_iff.1 ((γ.collar_isEmbedding i).injective h)⟩
  have hE : Bijective E := by
    refine ⟨fun q q' h => ?_, fun p => ?_⟩
    · obtain ⟨h1, h2, -⟩ := hinj (congrArg Subtype.val (g.symm.injective (congrArg Subtype.val h)))
      exact Prod.ext h1 h2
    · obtain ⟨i, z, hz⟩ := γ.isSide_rPlus.exists_eq_collar_of_mem_annuli (g p).2 ((hg _).1 p.2)
      exact ⟨(i, z), Subtype.ext (g.symm_apply_eq.2 (Subtype.ext hz.symm))⟩
  let ψ : Fin γ.numAnnuli × Circle ≃ₜ ↥((𝓡∂ 2).boundary P) :=
    (show Continuous (Equiv.ofBijective E hE) from hEc).homeoOfEquivCompactToT2
  have hψ : ∀ p, γ.collar (ψ.symm p).1 ((ψ.symm p).2, 1) = g p := fun p => by
    conv_rhs => rw [← ψ.apply_symm_apply p]
    exact (congrArg Subtype.val (g.apply_symm_apply
      ⟨_, γ.isSide_rPlus.mem_edge (ψ.symm p).1 (ψ.symm p).2⟩)).symm
  let side : C(↥((𝓡∂ 2).boundary P) × I, M) :=
    ⟨fun q => γ.collar (ψ.symm q.1).1 ((ψ.symm q.1).2, 1 - 2 * (q.2 : ℝ)), by
      have : Continuous fun r : Fin γ.numAnnuli × Circle × ℝ => γ.collar r.1 r.2 :=
        continuous_prod_of_discrete_left.2 fun i => (γ.collar i).contMDiff.continuous
      exact this.comp (f := fun q : ↥((𝓡∂ 2).boundary P) × I =>
        ((ψ.symm q.1).1, (ψ.symm q.1).2, 1 - 2 * (q.2 : ℝ))) (by fun_prop)⟩
  have hsi : Injective side := fun q q' h => by
    obtain ⟨h1, h2, h3⟩ := hinj h
    exact Prod.ext (ψ.symm.injective (Prod.ext h1 h2)) (Subtype.ext (by linarith))
  have hrs : range side = γ.annuli := by
    refine Subset.antisymm (range_subset_iff.2 fun q => mem_iUnion.2 ⟨_, _, ?_, rfl⟩) ?_
    · exact ⟨by linarith [q.2.2.2], by linarith [q.2.2.1]⟩
    · rintro x hx
      obtain ⟨i, ⟨z, t⟩, ⟨ht1, ht2⟩, rfl⟩ := mem_iUnion.1 hx
      refine ⟨(ψ (i, z), ⟨(1 - t) / 2, by constructor <;> linarith⟩), ?_⟩
      show γ.collar (ψ.symm (ψ (i, z))).1 _ = _
      rw [ψ.symm_apply_apply]
      exact congrArg (fun s => γ.collar i (z, s)) (by ring)
  obtain ⟨H, hH0, hHs, hH1⟩ := Manifold3.exists_homeomorph_prod_of_boundary hirr
    ⟨_, (E (i₀₀, 1)).2⟩ i₀ i₁
    (IsEmbedding.subtypeVal.comp g.isEmbedding) (IsEmbedding.subtypeVal.comp k.isEmbedding)
    (hr₀ ▸ hr₁ ▸ γ.disjoint_rPlus_rMinus) side hsi
    (fun p => by
      show γ.collar _ (_, 1 - 2 * ((0 : I) : ℝ)) = (g p : M)
      rw [Icc.coe_zero, mul_zero, sub_zero, hψ])
    (by
      ext x
      constructor
      · rintro ⟨p, rfl⟩
        have hmem : side (p, 1) ∈ γ.rMinus := (γ.mem_rMinus_iff _ _).2 (by norm_num)
        refine ⟨k.symm ⟨_, hmem⟩, ?_, congrArg Subtype.val (k.apply_symm_apply _)⟩
        rw [hk, k.apply_symm_apply]
        exact hrs.subset (mem_range_self _)
      · rintro ⟨q, hq, rfl⟩
        obtain ⟨i, z, hz⟩ := γ.isSide_rMinus.exists_eq_collar_of_mem_annuli (k q).2 ((hk q).1 hq)
        refine ⟨ψ (i, z), ?_⟩
        show γ.collar (ψ.symm (ψ (i, z))).1 _ = (k q : M)
        rw [ψ.symm_apply_apply, hz]
        norm_num)
    (fun q hq => by
      have h : 1 ≤ 1 - 2 * (q.2 : ℝ) := (γ.mem_rPlus_iff _ _).1 (hr₀.subset hq)
      exact Subtype.ext (le_antisymm (by simp only [Icc.coe_zero]; linarith) q.2.2.1))
    (fun q hq => by
      have h : 1 - 2 * (q.2 : ℝ) ≤ -1 := (γ.mem_rMinus_iff _ _).1 (hr₁.subset hq)
      exact Subtype.ext (le_antisymm q.2.2.2 (by simp only [Icc.coe_one]; linarith)))
    (by
      rw [hr₀, hr₁, hrs, γ.boundary_eq, hT, union_empty]
      refine Subset.antisymm (union_subset (union_subset ?_ ?_) ?_)
        (union_subset (union_subset ?_ ?_) ?_)
      · exact subset_union_left.trans subset_union_left
      · exact subset_union_right
      · rintro x hx
        obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hx
        exact .inl (.inr (mem_iUnion.2 ⟨i, p, Ioo_subset_Icc_self hp, rfl⟩))
      · exact subset_union_left.trans subset_union_left
      · rintro x hx
        obtain ⟨i, ⟨z, t⟩, ⟨ht1, ht2⟩, rfl⟩ := mem_iUnion.1 hx
        rcases eq_or_lt_of_le ht2 with h | h
        · exact .inl (.inl ((γ.mem_rPlus_iff i _).2 h.ge))
        rcases eq_or_lt_of_le ht1 with h' | h'
        · exact .inl (.inr ((γ.mem_rMinus_iff i _).2 h'.ge))
        · exact .inr (mem_iUnion.2 ⟨i, _, ⟨h', h⟩, rfl⟩)
      · exact subset_union_right.trans subset_union_left)
    (fun p => by
      rw [funext fun v => FundamentalGroup.map_comp_apply
        (⟨Subtype.val, continuous_subtype_val⟩ : C(γ.rPlus, M)) (g : C(P, γ.rPlus)) p v]
      exact (hπP _).comp (FundamentalGroup.map_homeomorph_bijective g p))
    (fun q => by
      rw [funext fun v => FundamentalGroup.map_comp_apply
        (⟨Subtype.val, continuous_subtype_val⟩ : C(γ.rMinus, M)) (k : C(Q, γ.rMinus)) q v]
      exact (hπM _).comp (FundamentalGroup.map_homeomorph_bijective k q))
  -- rescale the interval
  let a : Icc (-1 : ℝ) 1 ≃ₜ I :=
    { toFun := fun t => ⟨(1 - t) / 2, by constructor <;> linarith [t.2.1, t.2.2]⟩
      invFun := fun t => ⟨1 - 2 * t, by constructor <;> linarith [t.2.1, t.2.2]⟩
      left_inv := fun t => Subtype.ext (by simp only; ring)
      right_inv := fun t => Subtype.ext (by simp only; ring)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have ha : ∀ {t : Icc (-1 : ℝ) 1}, a t = 1 ↔ (t : ℝ) = -1 := fun {t} => by
    rw [Subtype.ext_iff]
    show (1 - (t : ℝ)) / 2 = 1 ↔ _
    constructor <;> intro h <;> linarith
  refine ⟨(g.symm.prodCongr a).trans H, fun x => ?_, ?_, ?_⟩
  · show H (g.symm x, a ⟨1, _⟩) = _
    rw [show a ⟨1, by norm_num⟩ = 0 from Subtype.ext (by show (1 - (1 : ℝ)) / 2 = 0; norm_num), hH0]
    exact congrArg Subtype.val (g.apply_symm_apply x)
  · rw [← hr₁, ← hH1]
    ext y
    constructor
    · rintro ⟨⟨x, t⟩, ht, rfl⟩
      exact ⟨g.symm x, congrArg (fun s => H (g.symm x, s)) (ha.2 ht).symm⟩
    · rintro ⟨p, rfl⟩
      refine ⟨(g p, a.symm 1), ha.1 (a.apply_symm_apply 1), ?_⟩
      show H (g.symm (g p), a (a.symm 1)) = _
      rw [g.symm_apply_apply, a.apply_symm_apply]
  · conv_rhs => rw [← hrs]
    ext y
    constructor
    · rintro ⟨⟨x, t⟩, hx, rfl⟩
      exact ⟨(⟨g.symm x, (hg _).2 ((g.apply_symm_apply x).symm ▸ hx)⟩, a t), (hHs _ _).symm⟩
    · rintro ⟨⟨p, t⟩, rfl⟩
      refine ⟨(g p, a.symm t), (hg _).1 p.2, ?_⟩
      show H (g.symm (g p), a (a.symm t)) = _
      rw [g.symm_apply_apply, a.apply_symm_apply, hHs]

end FarFloer.Sutured
