import Canon.Other.Proofs.Lemmas.Topology.TubeCoordinates
import Canon.Other.Proofs.Lemmas.Topology.TubePotential
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Weights of segments in the star of the axis of a tube

Convex pieces are mapped into an open periodic tube whose axis lies in a closed set `K`, and
values of paths off `K` are additive, homotopy invariant and vanish on the meridian of the tube.
Then the values of the segments off `K` between marked points are, up to the coboundary of a
function, a multiple of their turns along the tube, and those turns are defined and additive
also for segments that meet the axis.

## Main results

* `Canon.exists_tubeWeights`
-/

noncomputable section

open Set Topology Real AffineMap
open scoped unitInterval

namespace Canon

variable {M : Type*} [TopologicalSpace M] {K : Set M} {Φ : C(ℝ × ℂ, M)}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} {ι : Type*}

/-- The values of segments in the star of the axis of a tube are turns along it up to a
coboundary, when the meridian has the value zero. -/
theorem exists_tubeWeights (hper : ∀ (p : ℝ × ℂ) (k : ℤ), Φ (p.1 + k, p.2) = Φ p)
    (hopen : IsOpenMap Φ)
    (hinj : ∀ p q, Φ p = Φ q → q.2 = p.2 ∧ ∃ k : ℤ, q.1 = p.1 + k)
    (haxis : ∀ t : ℝ, Φ (t, 0) ∈ K) (hoffK : ∀ p : ℝ × ℂ, p.2 ≠ 0 → Φ p ∉ K)
    (val : ∀ ⦃x y : ↥Kᶜ⦄, Path x y → ℝ)
    (htrans : ∀ ⦃x y z : ↥Kᶜ⦄ (p : Path x y) (q : Path y z),
      val (p.trans q) = val p + val q)
    (hhom : ∀ ⦃x y : ↥Kᶜ⦄ (p q : Path x y), p.Homotopic q → val p = val q) {c : ℝ}
    (hc : ∀ (x y : ↥Kᶜ) (γ : Path x y), (∀ t : I, (γ t : M) = Φ ((t : ℝ), 1)) → val γ = c)
    (hm : ∀ (x y : ↥Kᶜ) (γ : Path x y),
      (∀ t : I, (γ t : M) = Φ (0, Complex.exp (2 * π * t * Complex.I))) → val γ = 0)
    (h : C(P, M)) (A : ι → Set E) (hA : ∀ s, Convex ℝ (A s)) (hAP : ∀ s, A s ⊆ P) (b : ι → E)
    (hb : ∀ s, b s ∈ A s) {star off : ι → Prop}
    (hstar : ∀ s, star s → ∀ y : P, (y : E) ∈ A s → h y ∈ range Φ)
    (hoff : ∀ r s, A r ⊆ A s → off r → ∀ y : P, (y : E) ∈ segment ℝ (b s) (b r) → h y ∉ K)
    (g : ι → ι → ℝ)
    (hg : ∀ r s, star s → A r ⊆ A s → off r → ∀ (x y : ↥Kᶜ) (γ : Path x y),
      (∀ t : I, ∃ z : P, (z : E) = lineMap (b s) (b r) (t : ℝ) ∧ (γ t : M) = h z) →
        g r s = val γ) :
    ∃ (u : ι → ι → ℝ) (φ : ι → ℝ),
      (∀ x t s, star t → star s → A x ⊆ A t → A t ⊆ A s → u x t + u t s = u x s) ∧
      (∀ r s, star s → A r ⊆ A s → off r → g r s = u r s + (φ r - φ s)) ∧
      ∀ r s, star s → A r ⊆ A s → ∀ ℓ : I → ℝ × ℂ, Continuous ℓ →
        (∀ t : I, ∀ z : P, (z : E) = lineMap (b s) (b r) (t : ℝ) → Φ (ℓ t) = h z) →
          u r s = c * ((ℓ 1).1 - (ℓ 0).1) := by
  classical
  -- the values in the tube
  let X : C({p : ℝ × ℂ // p.2 ≠ 0}, ↥Kᶜ) :=
    ⟨fun p => ⟨Φ p, hoffK p.1 p.2⟩, (Φ.continuous.comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨F, hF, hval⟩ := exists_puncturedTubePotential val htrans hhom X
    (fun p q hq => Subtype.ext (by
      show Φ q = Φ p
      rw [hq]
      simpa using hper p.1 1))
    c 0 (fun a a' γ hγ => hc _ _ _ fun t => congrArg Φ (hγ t))
    fun a a' γ hγ => hm _ _ _ fun t => congrArg Φ (hγ t)
  -- lifts of the pieces
  have hlift : ∀ s, star s → ∃ L : C(A s, ℝ × ℂ), ∀ a : A s, Φ (L a) = h ⟨a, hAP s a.2⟩ := by
    intro s hs
    have : ContractibleSpace (A s) := (hA s).contractibleSpace ⟨b s, hb s⟩
    have : LocallyPathConnectedSpace (A s) := (hA s).locallyPathConnectedSpace
    exact exists_tube_lift hper hopen hinj
      (h.comp ⟨fun a : A s => (⟨a, hAP s a.2⟩ : P), continuous_inclusion (hAP s)⟩)
      (range_subset_iff.2 fun a => hstar s hs _ a.2)
  choose! L hL using hlift
  let u : ι → ι → ℝ := fun r s => if hrs : b r ∈ A s then
    c * ((L s ⟨b r, hrs⟩).1 - (L s ⟨b s, hb s⟩).1) else 0
  let φ : ι → ℝ := fun r =>
    if hr : ∃ (p : ℝ × ℂ) (hP : b r ∈ P), p.2 ≠ 0 ∧ Φ p = h ⟨b r, hP⟩
    then F ⟨hr.choose, hr.choose_spec.choose_spec.1⟩ else 0
  have hφ : ∀ r (hP : b r ∈ P) (p : {p : ℝ × ℂ // p.2 ≠ 0}), Φ p.1 = h ⟨b r, hP⟩ → φ r = F p := by
    intro r hP p hp
    have hr : ∃ (p : ℝ × ℂ) (hP : b r ∈ P), p.2 ≠ 0 ∧ Φ p = h ⟨b r, hP⟩ := ⟨p.1, hP, p.2, hp⟩
    simp only [φ, dif_pos hr]
    obtain ⟨hz, k, hk⟩ := hinj p.1 hr.choose (hp.trans hr.choose_spec.choose_spec.2.symm)
    exact hF p ⟨hr.choose, _⟩ k (Prod.ext hk hz)
  have hsame : ∀ t s, star t → star s → ∀ hts : A t ⊆ A s, ∀ x y : A t,
      (L t x).1 - (L t y).1 = (L s ⟨x, hts x.2⟩).1 - (L s ⟨y, hts y.2⟩).1 := by
    intro t s ht hs hts x y
    have : PreconnectedSpace (A t) :=
      Subtype.preconnectedSpace (hA t).isPreconnected
    exact tubeLift_fst_sub_eq hinj (ℓ := L t) (ℓ' := fun a => L s ⟨a, hts a.2⟩) (L t).continuous
      ((L s).continuous.comp (continuous_inclusion hts))
      (fun a => (hL t ht a).trans (hL s hs ⟨a, hts a.2⟩).symm) x y
  -- the segment from `b s` to `b r` in a piece, and its lift
  have hseg : ∀ r s, star s → A r ⊆ A s → ∃ ℓ : I → ℝ × ℂ, Continuous ℓ ∧
      (∀ t : I, ∀ z : P, (z : E) = lineMap (b s) (b r) (t : ℝ) → Φ (ℓ t) = h z) ∧
      u r s = c * ((ℓ 1).1 - (ℓ 0).1) := by
    intro r s hs hrs
    have hmem : ∀ t : I, lineMap (b s) (b r) (t : ℝ) ∈ A s := fun t =>
      (hA s).lineMap_mem (hb s) (hrs (hb r)) t.2
    refine ⟨fun t => L s ⟨_, hmem t⟩, (L s).continuous.comp
      ((lineMap_continuous.comp continuous_subtype_val).subtype_mk _),
      fun t z hz => (hL s hs _).trans (congrArg h (Subtype.ext hz.symm)), ?_⟩
    simp only [u, dif_pos (hrs (hb r)), Set.Icc.coe_one, Set.Icc.coe_zero, lineMap_apply_one,
      lineMap_apply_zero]
  refine ⟨u, φ, fun x t s ht hs hxt hts => ?_, fun r s hs hrs hr => ?_,
    fun r s hs hrs ℓ hℓ hℓz => ?_⟩
  · simp only [u, dif_pos (hxt (hb x)), dif_pos (hts (hb t)), dif_pos (hts (hxt (hb x)))]
    rw [hsame t s ht hs hts ⟨b x, hxt (hb x)⟩ ⟨b t, hb t⟩]
    ring
  · obtain ⟨ℓ, hℓ, hℓz, hu⟩ := hseg r s hs hrs
    have hP : ∀ t : I, lineMap (b s) (b r) (t : ℝ) ∈ P := fun t =>
      hAP s ((hA s).lineMap_mem (hb s) (hrs (hb r)) t.2)
    have hK : ∀ t, Φ (ℓ t) ∉ K := fun t => by
      rw [hℓz t ⟨_, hP t⟩ rfl]
      exact hoff r s hrs hr _ (segment_eq_image_lineMap ℝ (b s) (b r) ▸ mem_image_of_mem _ t.2)
    have h2 : ∀ t, (ℓ t).2 ≠ 0 := fun t e => hK t (by
      rw [show ℓ t = ((ℓ t).1, 0) from Prod.ext rfl e]
      exact haxis _)
    let γ : Path (⟨ℓ 0, h2 0⟩ : {p : ℝ × ℂ // p.2 ≠ 0}) ⟨ℓ 1, h2 1⟩ :=
      { toFun := fun t => ⟨ℓ t, h2 t⟩
        continuous_toFun := hℓ.subtype_mk _
        source' := rfl
        target' := rfl }
    have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
    have : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
    obtain ⟨θ, hθ, hθe⟩ := exists_continuous_log (continuous_snd.comp hℓ) h2
    have hv := hval _ _ γ θ hθ hθe
    rw [← hg r s hs hrs hr _ _ (γ.map X.continuous)
      fun t => ⟨⟨_, hP t⟩, rfl, hℓz t ⟨_, hP t⟩ rfl⟩, zero_mul, add_zero, ← hu] at hv
    rw [hv, hφ r (hAP s (hrs (hb r))) ⟨ℓ 1, h2 1⟩ (hℓz 1 _ (by simp)),
      hφ s (hAP s (hb s)) ⟨ℓ 0, h2 0⟩ (hℓz 0 _ (by simp))]
  · obtain ⟨ℓ', hℓ', hℓ'z, hu⟩ := hseg r s hs hrs
    rw [hu]
    refine congrArg (c * ·) (tubeLift_fst_sub_eq hinj hℓ' hℓ (fun t => ?_) 1 0)
    have hP : lineMap (b s) (b r) (t : ℝ) ∈ P :=
      hAP s ((hA s).lineMap_mem (hb s) (hrs (hb r)) t.2)
    rw [hℓ'z t ⟨_, hP⟩ rfl, hℓz t ⟨_, hP⟩ rfl]

end Canon

end
