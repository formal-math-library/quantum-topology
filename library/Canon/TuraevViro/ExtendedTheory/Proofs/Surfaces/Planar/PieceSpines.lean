/-
Spines of the sphere in the bent pair of pants and the bent cylinder.
-/
import Canon.Lemmas.Bordism.EulerChar
import Canon.Lemmas.Bordism.EulerGenus
import Canon.Lemmas.Bordism.SurfaceWeightHandle
import Canon.Lemmas.TuraevViro.ClosureGenus
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.ArcSpines
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.PieceAnnulus
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.PiecePants

/-!
# The spines of the braiding and of the twist

On a surface cut through the arcs of the braiding the edges of the circles and of two of the arcs
are a spine of the sphere, whether these are the arcs `0`, `1` or the arcs `1`, `2`; on one cut
through the arcs of the twist so are the edges of the circles and of either arc.

## Main results

* `ShortProofs.TuraevViroExtended.isApart_braid`, `ShortProofs.TuraevViroExtended.isApart_twist`:
  the arcs are apart.
* `ShortProofs.TuraevViroExtended.isSphereSpine_braid`: the two spines of the braiding.
* `ShortProofs.TuraevViroExtended.isSphereSpine_twist`: the two spines of the twist.
-/

open Function Set BordismB TuraevViro TuraevViro.Surfaces
open AlgebraicTopology (eulerCharacteristic)
open scoped Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable {W : BordismB (circle.sum circle) circle} {ι : W.carrier → ℂ}

/-- A standard pair of pants has Euler characteristic minus one. -/
theorem eulerCharacteristic_of_isStandardPants (h : IsStandardPants W ι) :
    eulerCharacteristic W.carrier = -1 := by
  rw [BordismB.Equiv.eulerCharacteristic_eq h.equiv_pants]
  have hw := BordismB.eulerWeight_mk_pants (κ := 1)
  rw [BordismB.Hom.eulerWeight_mk, BordismB.eulerWeight,
    BordismB.ClosedOrientedManifold.eulerCharacteristic_sum,
    BordismB.eulerCharacteristic_circle] at hw
  simp only [Int.cast_zero, add_zero, mul_zero, sub_zero, one_mul] at hw
  have h1 : ((eulerCharacteristic BordismB.pants.carrier : ℤ) : ℝ) = -1 :=
    BordismB.eq_of_exp_ofReal_eq (by push_cast; exact hw)
  exact_mod_cast h1

/-- The arcs of the braiding are apart. -/
theorem isApart_braid (h : IsStandardPants W ι) {κ : Type}
    {q : κ → (circle.sum (circle.sum circle).reverse).carrier}
    {γ : Fin 3 → ℝ → W.bendIn.carrier}
    (hγ : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, braidArc i t = ι (γ i t))
    (hends : ∀ i, γ i 0 = W.bendIn.outCollar (⟨0, le_rfl⟩, pantsLoops 0 0) ∧
      γ i 1 = W.bendIn.outCollar (⟨0, le_rfl⟩, pantsLoops (![2, 1, 2] i) 0))
    {N : ℕ} (hN : 0 < N) {U : SurfaceTriangulation false W.bendIn q}
    {φ : Fin (3 * N) → Fin U.triangulation.numVertices}
    {v : Fin 3 → ℕ → Fin U.triangulation.numVertices}
    (hcut : IsCutThrough U pantsLoops γ N φ v) : IsApart φ v (fun _ => 0) ![2, 1, 2] := by
  obtain ⟨γ', hγ', hin, -, hmeet, -⟩ := exists_braidArcs h.1.continuous h.1.1 h.2.1
  have heq : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, γ i t = γ' i t := fun i t ht =>
    h.1.1 ((hγ i t ht).symm.trans (hγ' i t ht))
  exact hcut.isApart_of_paths hN
    (fun i t ht => heq i t (Ioo_subset_Icc_self ht) ▸ hin i t ht)
    (fun i i' s hs t ht he => by
      rw [heq i s (Ioo_subset_Icc_self hs), heq i' t ht] at he
      by_contra hne
      rcases (hmeet i i' s (Ioo_subset_Icc_self hs) t ht he fun e' => hne
        (Prod.ext_iff.1 e')).1 with rfl | rfl
      exacts [lt_irrefl _ hs.1, lt_irrefl _ hs.2]) hends

/-- **The spines of the braiding.**  The circles and the arcs `0` and `1`, or `1` and `2`. -/
theorem isSphereSpine_braid (h : IsStandardPants W ι) {κ : Type}
    {q : κ → (circle.sum (circle.sum circle).reverse).carrier} (e : κ ≃ Fin 3)
    {γ : Fin 3 → ℝ → W.bendIn.carrier}
    (hγ : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, braidArc i t = ι (γ i t))
    (hends : ∀ i, γ i 0 = W.bendIn.outCollar (⟨0, le_rfl⟩, pantsLoops 0 0) ∧
      γ i 1 = W.bendIn.outCollar (⟨0, le_rfl⟩, pantsLoops (![2, 1, 2] i) 0))
    {N : ℕ} (hN : 2 < N) {U : SurfaceTriangulation false W.bendIn q}
    {φ : Fin (3 * N) → Fin U.triangulation.numVertices}
    {v : Fin 3 → ℕ → Fin U.triangulation.numVertices}
    (hcut : IsCutThrough U pantsLoops γ N φ v) {A : Finset (Fin 3)}
    (hA : A = {0, 1} ∨ A = {1, 2}) :
    IsFullSpine U.closure.toMap (range Sum.inl) (spineEdges U φ v A) ∧
      IsSphereSpine U.closure.toMap (range Sum.inl) (spineEdges U φ v A) := by
  have hap := isApart_braid h hγ hends (by omega : 0 < N) hcut
  refine ⟨hcut.isFullSpine hap hN, ?_⟩
  have : Finite κ := Finite.of_equiv _ e.symm
  have : Fintype κ := Fintype.ofFinite κ
  have : Nonempty κ := ⟨e.symm 0⟩
  have hc : ConnectedSpace W.bendIn.carrier := h.connectedSpace
  refine hcut.isSphereSpine hap hN isCircleLoops_pantsLoops (by simpa using Nat.card_congr e)
    (j₀ := 0) (hasGenus_closure U ?_) ?_ fun j => ?_
  · rw [Fintype.card_congr e, Fintype.card_fin]
    exact (eulerCharacteristic_of_isStandardPants h).trans (by norm_num)
  · rcases hA with rfl | rfl <;> rfl
  · fin_cases j
    · exact .refl
    · exact .single ⟨1, by rcases hA with rfl | rfl <;> simp, Or.inl rfl⟩
    · rcases hA with rfl | rfl
      exacts [.single ⟨0, by simp, Or.inl rfl⟩, .single ⟨2, by simp, Or.inl rfl⟩]

variable {S : BordismB circle circle} {f : circle.carrier → circle.carrier}
  {c : (Icc (0 : ℝ) 1 × circle.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 1), 𝓡∂ (1 + 1)⟯ S.carrier}

/-- The arcs of the twist are apart. -/
theorem isApart_twist {κ : Type} {q : κ → (circle.sum circle.reverse).carrier}
    {γ : Fin 2 → ℝ → S.bendIn.carrier}
    (hγ : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, twistArc i t = annulusModel c (γ i t))
    (hends : ∀ i, γ i 0 = S.bendIn.outCollar (⟨0, le_rfl⟩, annulusLoops 1 0) ∧
      γ i 1 = S.bendIn.outCollar (⟨0, le_rfl⟩, annulusLoops 0 0))
    {N : ℕ} (hN : 0 < N) {U : SurfaceTriangulation false S.bendIn q}
    {φ : Fin (2 * N) → Fin U.triangulation.numVertices}
    {v : Fin 2 → ℕ → Fin U.triangulation.numVertices}
    (hcut : IsCutThrough U annulusLoops γ N φ v) : IsApart φ v (fun _ => 1) fun _ => 0 := by
  obtain ⟨γ', hγ', hin, -, hmeet, -⟩ := exists_twistArcs contMDiff_annulusModel.continuous
    (injective_annulusModel (c := c)) range_annulusModel
  have heq : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, γ i t = γ' i t := fun i t ht =>
    injective_annulusModel ((hγ i t ht).symm.trans (hγ' i t ht))
  exact hcut.isApart_of_paths hN
    (fun i t ht => heq i t (Ioo_subset_Icc_self ht) ▸ hin i t ht)
    (fun i i' s hs t ht he => by
      rw [heq i s (Ioo_subset_Icc_self hs), heq i' t ht] at he
      by_contra hne
      rcases (hmeet i i' s (Ioo_subset_Icc_self hs) t ht he fun e' => hne
        (Prod.ext_iff.1 e')).1 with rfl | rfl
      exacts [lt_irrefl _ hs.1, lt_irrefl _ hs.2]) hends

/-- **The spines of the twist.**  The circles and one of the arcs. -/
theorem isSphereSpine_twist {κ : Type}
    {q : κ → (circle.sum circle.reverse).carrier} (e : κ ≃ Fin 2)
    {γ : Fin 2 → ℝ → S.bendIn.carrier}
    (hγ : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, twistArc i t = annulusModel c (γ i t))
    (hends : ∀ i, γ i 0 = S.bendIn.outCollar (⟨0, le_rfl⟩, annulusLoops 1 0) ∧
      γ i 1 = S.bendIn.outCollar (⟨0, le_rfl⟩, annulusLoops 0 0))
    {N : ℕ} (hN : 2 < N) {U : SurfaceTriangulation false S.bendIn q}
    {φ : Fin (2 * N) → Fin U.triangulation.numVertices}
    {v : Fin 2 → ℕ → Fin U.triangulation.numVertices}
    (hcut : IsCutThrough U annulusLoops γ N φ v) (i₀ : Fin 2) :
    IsFullSpine U.closure.toMap (range Sum.inl) (spineEdges U φ v {i₀}) ∧
      IsSphereSpine U.closure.toMap (range Sum.inl) (spineEdges U φ v {i₀}) := by
  have hap := isApart_twist hγ hends (by omega : 0 < N) hcut
  refine ⟨hcut.isFullSpine hap hN, ?_⟩
  have : Finite κ := Finite.of_equiv _ e.symm
  have : Fintype κ := Fintype.ofFinite κ
  refine hcut.isSphereSpine hap hN isCircleLoops_annulusLoops (by simpa using Nat.card_congr e)
    (j₀ := 1) (hasGenus_closure_of_annulus ((Fintype.card_congr e).trans (Fintype.card_fin 2))
      (c.toHomeomorph.symm.trans (Homeomorph.prodComm _ _)) U)
    rfl fun j => ?_
  fin_cases j
  exacts [.single ⟨i₀, Finset.mem_singleton_self _, Or.inl rfl⟩, .refl]

end ShortProofs.TuraevViroExtended
