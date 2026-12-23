import Canon.Other.Proofs.Lemmas.Knot.Tangle.CrossingForm
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ChainMail.BundleForm
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ChainMail.Word
import Canon.Other.Proofs.Manifold.Surgery.Presentation

/-!
# The signature of the chain mail

Every crossing of the chain mail is with a whole bundle, so its linking form is a sum over the
triangles of the flux through the bundle times a linear form, which is twice the coordinate of the
meridian plus a form in the coordinates of the edges. Changing the sign of this linear form is an
involution that changes the sign of the linking form, so the signature is zero.

## Main result

* `Canon.ChainMail.sigmaPos_eq_sigmaNeg_word`
-/

noncomputable section

namespace Canon.ChainMail

open SlicedTangle OrientedSingularManifold

universe u v

variable {V : Type u} [DecidableEq V] [Fintype V] (T : OrientedSingularManifold V)

/-- The flux through the positive bundle of a triangle, as a linear form in the coordinates of
the edges. -/
def faceFlux (s : T.Simplex 2) : (T.Simplex 1 → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.proj (R := ℝ) (φ := fun _ : T.Simplex 1 => ℝ) (s.edge 1 2 (by decide)) +
    LinearMap.proj (R := ℝ) (φ := fun _ : T.Simplex 1 => ℝ) (s.edge 0 1 (by decide)) -
    LinearMap.proj (R := ℝ) (φ := fun _ : T.Simplex 1 => ℝ) (s.edge 0 2 (by decide))

variable {κ : Type v} (ec : T.Simplex 1 → κ) (dc : T.Simplex 2 → κ)

/-- A form that is a sum over the triangles of the flux times a linear form in the coordinates of
the edges. -/
def IsFluxForm (F : (κ → ℝ) → ℝ) : Prop :=
  ∃ K : T.Simplex 2 → ((T.Simplex 1 → ℝ) →ₗ[ℝ] ℝ),
    ∀ z, F z = ∑ s, faceFlux T s (z ∘ ec) * K s (z ∘ ec)

/-- Zero is a flux form. -/
theorem IsFluxForm.zero : IsFluxForm T ec fun _ => 0 :=
  ⟨0, fun z => by simp⟩

/-- The sum of two flux forms is a flux form. -/
theorem IsFluxForm.add {F G : (κ → ℝ) → ℝ} (hF : IsFluxForm T ec F) (hG : IsFluxForm T ec G) :
    IsFluxForm T ec fun z => F z + G z := by
  obtain ⟨K, hK⟩ := hF
  obtain ⟨K', hK'⟩ := hG
  exact ⟨K + K', fun z => by simp [hK, hK', mul_add, Finset.sum_add_distrib]⟩

/-- The flux through the bundle at a side is the flux through its triangle, with the sign of the
side. -/
theorem flux_sideEnds (z : κ → ℝ) (x : T.Simplex 2 × Bool) :
    flux z (sideEnds T ec x) = (if x.2 then 1 else -1) * faceFlux T x.1 (z ∘ ec) := by
  obtain ⟨s, _ | _⟩ := x <;> simp [sideEnds, faceFlux] <;> ring

/-- The flux through a row of bundles is a linear form in the coordinates of the edges. -/
theorem exists_flux_flatMap : ∀ A : List (T.Simplex 2 × Bool),
    ∃ L : (T.Simplex 1 → ℝ) →ₗ[ℝ] ℝ,
      ∀ z, flux z (A.flatMap (sideEnds T ec)) = L (z ∘ ec)
  | [] => ⟨0, fun z => by simp⟩
  | x :: A => by
    obtain ⟨L, hL⟩ := exists_flux_flatMap A
    exact ⟨(if x.2 then (1 : ℝ) else -1) • faceFlux T x.1 + L, fun z => by
      cases hx : x.2 <;> simp [flux_sideEnds, hL, hx]⟩

/-- The flux through a bundle times a linear form is a flux form. -/
theorem IsFluxForm.flux_mul (x : T.Simplex 2 × Bool) (L : (T.Simplex 1 → ℝ) →ₗ[ℝ] ℝ) :
    IsFluxForm T ec fun z => flux z (sideEnds T ec x) * L (z ∘ ec) := by
  classical
  refine ⟨Pi.single x.1 ((if x.2 then (1 : ℝ) else -1) • L), fun z => ?_⟩
  simp only [flux_sideEnds, Pi.single_apply]
  rw [Finset.sum_eq_single x.1 (fun s _ hs => by simp [hs]) (by simp)]
  cases hx : x.2 <;> simp [mul_comm]

/-- The crossing of a block is one of an edge over a bundle. -/
theorem isFluxForm_block (τ : T.Simplex 3) :
    IsFluxForm T ec fun z => wordForm z (block T ec τ).slices := by
  obtain ⟨K, hK⟩ := IsFluxForm.flux_mul T ec (side T (τ, 3))
    (LinearMap.proj (τ.edge 2 3 (by decide)))
  refine ⟨K, fun z => (Eq.trans ?_ (hK z))⟩
  have e01 : (τ.face 3).edge 0 1 (by decide) = τ.edge 0 1 (by decide) := rfl
  have e02 : (τ.face 3).edge 0 2 (by decide) = τ.edge 0 2 (by decide) := rfl
  have e12 : (τ.face 3).edge 1 2 (by decide) = τ.edge 1 2 (by decide) := rfl
  rcases Int.units_eq_one_or (T.sign τ) with h | h
  · simp [block, h, flux_sideEnds, side, inducedSign, pow_succ, faceFlux, e01, e02, e12,
      positiveBlock, tetrahedronBlock, blockCups, Slice.crossingForm, wordForm_passRight,
      -List.map_map]
    ring
  · simp [block, h, flux_sideEnds, side, inducedSign, pow_succ, faceFlux, e01, e02, e12,
      negativeBlock, tetrahedronBlock, blockCups, Slice.crossingForm, wordForm_passRight,
      -List.map_map]
    ring

/-- The crossings of a row of blocks give a flux form. -/
theorem isFluxForm_blocks : ∀ ts : List (T.Simplex 3),
    IsFluxForm T ec fun z => wordForm z (blocks T ec ts).slices
  | [] => by simpa [blocks] using IsFluxForm.zero T ec
  | τ :: ts => by
    simpa [blocks, SlicedTangle.tensor] using
      (isFluxForm_block T ec τ).add T ec (isFluxForm_blocks ts)

/-- A row of bundles crossing a bundle gives a flux form. -/
theorem isFluxForm_crossBundles (A : List (T.Simplex 2 × Bool)) (x : T.Simplex 2 × Bool) :
    IsFluxForm T ec fun z =>
      flux z (A.flatMap (sideEnds T ec)) * flux z (sideEnds T ec x) := by
  obtain ⟨M, hM⟩ := exists_flux_flatMap T ec A
  simpa [hM, mul_comm] using IsFluxForm.flux_mul T ec x M

/-- Sorting a row of bundles gives a flux form. -/
theorem isFluxForm_sortBundles : ∀ (L L' : List (T.Simplex 2 × Bool)) (h : L.Perm L'),
    IsFluxForm T ec fun z => wordForm z (sortBundles (sideEnds T ec) L L' h).slices
  | L, [], h => by simpa [sortBundles] using IsFluxForm.zero T ec
  | L, x :: L', h => by
    simpa [sortBundles, wordForm_braidWord] using (isFluxForm_crossBundles T ec _ x).add T ec
      (isFluxForm_sortBundles _ L' (perm_take_append_drop h))

/-- A meridian adds twice its coordinate times the flux through its bundle. -/
theorem wordForm_triangleCaps (z : κ → ℝ) (s : T.Simplex 2) :
    wordForm z (triangleCaps T ec dc s).slices = 2 * z (dc s) * faceFlux T s (z ∘ ec) := by
  have hc : ∀ a b c : κ, wordForm z (bundleCaps a b c).slices = 0 := fun a b c => by
    simp [bundleCaps, Slice.crossingForm]
  change wordForm z ((meridian (sideEnds T ec (s, true)) (dc s)).slices.map
    (Slice.whisker · [] (sideEnds T ec (s, false))) ++ (bundleCaps _ _ _).slices) = _
  rw [wordForm_append, wordForm_map_whisker, hc, wordForm_meridian, flux_sideEnds]
  simp

/-- The linking form of the row of capped triangles. -/
theorem wordForm_caps (z : κ → ℝ) : ∀ ts : List (T.Simplex 2),
    wordForm z (caps T ec dc ts).slices =
      (ts.map fun s => 2 * z (dc s) * faceFlux T s (z ∘ ec)).sum
  | [] => by simp [caps]
  | s :: ts => by
    simp [caps, SlicedTangle.tensor, wordForm_caps z ts, wordForm_triangleCaps]

/-- The linking form of the chain mail: the fluxes through the triangles times twice the
coordinates of the meridians plus linear forms in the coordinates of the edges. -/
theorem exists_wordForm_word : ∃ K : T.Simplex 2 → ((T.Simplex 1 → ℝ) →ₗ[ℝ] ℝ), ∀ z,
    wordForm z (word T ec dc).slices =
      ∑ s, faceFlux T s (z ∘ ec) * (2 * z (dc s) + K s (z ∘ ec)) := by
  obtain ⟨K, hK⟩ := (isFluxForm_blocks T ec Finset.univ.toList).add T ec
    (isFluxForm_sortBundles T ec (blockRow T) (capRow T) (blockRow_perm_capRow T))
  refine ⟨K, fun z => ?_⟩
  have h := hK z
  simp only [mul_add, Finset.sum_add_distrib, ← h]
  change wordForm z ((blocks T ec _).slices ++
    ((sortBundles (sideEnds T ec) _ _ (blockRow_perm_capRow T)).slices ++
      (caps T ec dc _).slices)) = _
  rw [wordForm_append, wordForm_append, wordForm_caps, Finset.sum_map_toList]
  rw [Finset.sum_congr rfl fun s (_ : s ∈ Finset.univ) =>
    mul_comm (faceFlux T s (z ∘ ec)) (2 * z (dc s))]
  ring

/-- **The chain mail has signature zero.** -/
theorem sigmaPos_eq_sigmaNeg_word {m : ℕ} (ec : T.Simplex 1 → Fin m) (dc : T.Simplex 2 → Fin m)
    (hdc : Function.Injective dc) (hne : ∀ e s, dc s ≠ ec e)
    (h : (word T ec dc :
      SlicedTangle (Fin m) (NoCoupon (Fin m)) [] []).IsComponentLabelled)
    {L : SpatialFramedLink}
    (hL : (word T ec dc :
      SlicedTangle (Fin m) (NoCoupon (Fin m)) [] []).linkDiagram.RepresentsFramed L) :
    L.sigmaPos = L.sigmaNeg := by
  obtain ⟨K, hK⟩ := exists_wordForm_word T ec dc
  let g : (Fin m → ℝ) → Fin m → ℝ := fun z =>
    Function.extend dc (fun s => -z (dc s) - K s (z ∘ ec)) z
  have hg : ∀ z s, g z (dc s) = -z (dc s) - K s (z ∘ ec) := fun z s => hdc.extend_apply _ _ _
  have hg' : ∀ z i, (∀ s, dc s ≠ i) → g z i = z i := fun z i hi =>
    Function.extend_apply' _ _ _ fun ⟨s, hs⟩ => hi s hs
  have hge : ∀ z, g z ∘ ec = z ∘ ec := fun z => funext fun e => hg' z _ (hne e)
  let φ : (Fin m → ℝ) →ₗ[ℝ] Fin m → ℝ :=
    { toFun := g
      map_add' := fun z w => funext fun i => by
        by_cases hi : ∃ s, dc s = i
        · obtain ⟨s, rfl⟩ := hi
          simp [hg, show (z + w) ∘ ec = z ∘ ec + w ∘ ec from rfl]
          ring
        · simp [hg' _ i fun s hs => hi ⟨s, hs⟩]
      map_smul' := fun c z => funext fun i => by
        by_cases hi : ∃ s, dc s = i
        · obtain ⟨s, rfl⟩ := hi
          simp [hg, show (c • z) ∘ ec = c • (z ∘ ec) from rfl]
          ring
        · simp [hg' _ i fun s hs => hi ⟨s, hs⟩] }
  refine h.sigmaPos_eq_sigmaNeg hL φ (fun z => funext fun i => ?_) fun z => ?_
  · show g (g z) i = z i
    by_cases hi : ∃ s, dc s = i
    · obtain ⟨s, rfl⟩ := hi
      rw [hg, hge, hg]
      ring
    · rw [hg' _ i fun s hs => hi ⟨s, hs⟩, hg' _ i fun s hs => hi ⟨s, hs⟩]
  · show wordForm (g z) _ = _
    rw [hK, hK, hge, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hg]
    ring

end Canon.ChainMail
