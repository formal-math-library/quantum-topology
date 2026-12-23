import Canon.Other.Proofs.Lemmas.QuantumInvariant.ChainMail.BundleForm
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CraneYetter.Signature
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CraneYetter.Word

/-!
# The signature of the word of a combinatorial 4-manifold

The flux through a bundle is, up to sign, the coboundary of the coordinates of the triangles. So
on cocycles only the two crossings inside each block remain, and the meridians pair their
coordinates with the coboundary: the linking form has the signature of the manifold.

## Main results

* `Canon.CraneYetter.sigmaPos_sub_sigmaNeg_word`
-/

noncomputable section

namespace Canon.CraneYetter

open SlicedTangle
open ChainMail (sortBundles meridian)

universe u v

variable {V : Type u} [DecidableEq V] [Fintype V] (W : OrientedCombinatorialFourManifold V)
  {κ : Type v} (ec : W.Simplex 2 → κ) (dc : W.Simplex 3 → κ)

/-- The flux through the bundle at a side is the coboundary at its tetrahedron, with the opposite
of the sign of the side. -/
theorem flux_sideEnds (x : κ → ℝ) (p : W.Simplex 3 × Bool) :
    flux x (sideEnds W ec p) =
      (if p.2 then -1 else 1) * W.simplicialCoboundary ℝ 2 (x ∘ ec) p.1 := by
  obtain ⟨τ, _ | _⟩ := p <;>
    simp [sideEnds, bundle, W.simplicialCoboundary_two_apply] <;> ring

theorem flux_sideEnds_congr {x x' : κ → ℝ} (h : x ∘ ec = x' ∘ ec) (p : W.Simplex 3 × Bool) :
    flux x (sideEnds W ec p) = flux x' (sideEnds W ec p) := by
  rw [flux_sideEnds, flux_sideEnds, h]

private theorem gen_whisker (y : Slice κ (NoCoupon κ)) (l r : List (TangleEnd κ)) :
    (y.whisker l r).gen = y.gen :=
  rfl

/-- The form of a block depends only on the coordinates of the triangles. -/
theorem wordForm_block_congr {x x' : κ → ℝ} (h : x ∘ ec = x' ∘ ec) (ξ : W.Simplex 4) :
    wordForm x (block W ec ξ).slices = wordForm x' (block W ec ξ).slices := by
  have hx : ∀ s, x (ec s) = x' (ec s) := congrFun h
  rcases Int.units_eq_one_or (W.sign ξ) with hs | hs <;>
    simp [block, hs, positiveBlock, positiveCups, negativeBlock, negativeCups, ofGenerator,
      Slice.crossingForm, gen_whisker, wordForm_braidWord, hx, -List.map_map]

/-- On cocycles the form of a block is its signed block term. -/
theorem wordForm_block {x : κ → ℝ} (hx : W.simplicialCoboundary ℝ 2 (x ∘ ec) = 0)
    (ξ : W.Simplex 4) :
    wordForm x (block W ec ξ).slices = ((W.sign ξ : ℤ) : ℝ) * W.blockTerm ξ (x ∘ ec) := by
  obtain ⟨e234, e134, e124, e123⟩ := W.cocycle_four_simplex hx ξ
  simp only [Function.comp_apply] at e234 e134 e124 e123
  rcases Int.units_eq_one_or (W.sign ξ) with hs | hs <;>
    simp [block, hs, positiveBlock, positiveCups, negativeBlock, negativeCups, ofGenerator,
      Slice.crossingForm, gen_whisker, wordForm_braidWord,
      OrientedCombinatorialFourManifold.blockTerm, e234, e134, e124, e123, -List.map_map] <;>
    ring

/-- The form of a row of blocks is the sum of their forms. -/
theorem wordForm_blocks (x : κ → ℝ) : ∀ xs : List (W.Simplex 4),
    wordForm x (blocks W ec xs).slices =
      (xs.map fun ξ => wordForm x (block W ec ξ).slices).sum
  | [] => by simp [blocks]
  | ξ :: xs => by simp [blocks, SlicedTangle.tensor, wordForm_blocks x xs]

/-- A pair of bundles closed round its meridian adds twice the coordinate of the meridian times
the flux through the positive bundle. -/
theorem wordForm_tetrahedronCaps (x : κ → ℝ) (τ : W.Simplex 3) :
    wordForm x (tetrahedronCaps W ec dc τ).slices =
      -(2 * (x (dc τ) * W.simplicialCoboundary ℝ 2 (x ∘ ec) τ)) := by
  have hc : ∀ p q r s : κ, wordForm x (bundleCaps p q r s).slices = 0 := fun p q r s => by
    simp [bundleCaps, Slice.crossingForm]
  change wordForm x ((meridian (sideEnds W ec (τ, true)) (dc τ)).slices.map
    (Slice.whisker · [] (sideEnds W ec (τ, false))) ++ (bundleCaps _ _ _ _).slices) = _
  rw [wordForm_append, wordForm_map_whisker, hc, ChainMail.wordForm_meridian, flux_sideEnds]
  simp
  ring

/-- The form of the capped row. -/
theorem wordForm_caps (x : κ → ℝ) : ∀ ts : List (W.Simplex 3),
    wordForm x (caps W ec dc ts).slices =
      (ts.map fun τ => -(2 * (x (dc τ) * W.simplicialCoboundary ℝ 2 (x ∘ ec) τ))).sum
  | [] => by simp [caps]
  | τ :: ts => by
    simp [caps, SlicedTangle.tensor, wordForm_caps x ts, wordForm_tetrahedronCaps]

/-- **The signature of the word is that of the manifold.** -/
theorem sigmaPos_sub_sigmaNeg_word {m : ℕ} (ec : W.Simplex 2 → Fin m) (dc : W.Simplex 3 → Fin m)
    (hinj : Function.Injective (Sum.elim ec dc))
    (h : (word W ec dc : SlicedTangle (Fin m) (NoCoupon (Fin m)) [] []).IsComponentLabelled)
    {L : SpatialFramedLink}
    (hL : (word W ec dc :
      SlicedTangle (Fin m) (NoCoupon (Fin m)) [] []).linkDiagram.RepresentsFramed L) :
    (L.sigmaPos : ℤ) - L.sigmaNeg = W.signature := by
  have hec : Function.Injective ec := hinj.comp Sum.inl_injective
  let rest : List (Slice (Fin m) (NoCoupon (Fin m))) :=
    (blocks W ec Finset.univ.toList).slices ++
      (sortBundles (sideEnds W ec) (blockRow W) (capRow W) (blockRow_perm_capRow W)).slices
  refine W.sigmaPos_sub_sigmaNeg_eq_signature h hL hinj
    (fun z => wordForm (Function.extend ec z 0) rest) (fun x => ?_) fun z hz => ?_
  · have hx : x ∘ ec = Function.extend ec (x ∘ ec) 0 ∘ ec := funext fun s =>
      (hec.extend_apply _ _ s).symm
    show wordForm x ((blocks W ec _).slices ++ ((sortBundles (sideEnds W ec) _ _
      (blockRow_perm_capRow W)).slices ++ (caps W ec dc _).slices)) = _
    rw [← List.append_assoc, wordForm_append, wordForm_caps, Finset.sum_map_toList,
      sub_eq_add_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    congr 1
    simp only [rest, wordForm_append, wordForm_blocks,
      ChainMail.wordForm_sortBundles_congr (sideEnds W ec) (flux_sideEnds_congr W ec hx),
      wordForm_block_congr W ec hx]
  · have hz' : W.simplicialCoboundary ℝ 2 (Function.extend ec z 0 ∘ ec) = 0 := by
      rwa [Function.extend_comp hec]
    simp only [rest, wordForm_append, wordForm_blocks, Finset.sum_map_toList,
      wordForm_block W ec hz', Function.extend_comp hec]
    rw [ChainMail.wordForm_sortBundles_eq_zero (sideEnds W ec) fun p => by
      rw [flux_sideEnds, hz']; simp, add_zero]

end Canon.CraneYetter
