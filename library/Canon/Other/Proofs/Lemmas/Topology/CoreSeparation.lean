import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Order.IntermediateValue

/-!
# A two-sided set that carries a homotopy equivalence separates

Let a preconnected set have a slab in a space, the middle half of which is closed, and let a
homotopy equivalence into the space have its image in the middle level. The map to the circle
which turns once across the slab is then null-homotopic, so it lifts to the line and gives a
function whose zeros are the middle level and which has the sign of the height near it.

## Main results

* `Canon.exists_separatingFun`: the function;
* `Canon.isConnected_pos_of_adherent`: a side of such a function is connected.
-/

noncomputable section

open Set Filter Topology
open scoped Real unitInterval

namespace Canon

variable {X S Y : Type*} [TopologicalSpace X] [TopologicalSpace S] [TopologicalSpace Y]
  {c : S × Ioo (-1 : ℝ) 1 → X} {A : Set S}

/-- A preconnected two-sided level through which a homotopy equivalence into the space factors is
the zero set of a function with the signs of the sides. -/
theorem exists_separatingFun (hc : IsOpenEmbedding c) (hA : IsOpen A) (hAp : IsPreconnected A)
    (hcl : IsClosed (c '' A ×ˢ {t : Ioo (-1 : ℝ) 1 | |(t : ℝ)| ≤ 1 / 2}))
    (f : ContinuousMap.HomotopyEquiv Y X)
    (hf : ∀ y, f.toFun y ∈ c '' A ×ˢ {⟨0, by simp⟩}) :
    ∃ G : C(X, ℝ), (∀ x, G x = 0 ↔ x ∈ c '' A ×ˢ {⟨0, by simp⟩}) ∧
      ∀ s ∈ A, ∀ t : Ioo (-1 : ℝ) 1,
        ((t : ℝ) < 0 → G (c (s, t)) < 0) ∧ (0 < (t : ℝ) → 0 < G (c (s, t))) := by
  classical
  let ht : X → ℝ := Function.extend c (fun p => (p.2 : ℝ)) 0
  have htc : ∀ p, ht (c p) = p.2 := fun p => hc.injective.extend_apply _ _ p
  let g : X → ℝ := fun x => π * max (-1) (min 1 (2 * ht x))
  have hgc : ∀ p, ContinuousAt g (c p) := fun p => by
    refine continuousAt_const.mul (continuousAt_const.max (continuousAt_const.min
      (continuousAt_const.mul ?_)))
    rw [← hc.continuousAt_iff]
    exact (continuous_subtype_val.comp continuous_snd).continuousAt.congr
      (Eventually.of_forall fun q => (htc q).symm)
  set P := c '' A ×ˢ univ
  set T := c '' A ×ˢ {t : Ioo (-1 : ℝ) 1 | |(t : ℝ)| ≤ 1 / 2}
  have hPo : IsOpen P := hc.isOpenMap _ (hA.prod isOpen_univ)
  let θ : X → Circle := fun x => if x ∈ P then Circle.exp (g x + π) else 1
  have hθT : ∀ x ∉ T, θ x = 1 := fun x hx => by
    simp only [θ]
    split_ifs with hP
    · obtain ⟨⟨s, t⟩, ⟨hs, -⟩, rfl⟩ := hP
      have h2 : 1 / 2 < |(t : ℝ)| := not_le.1 fun h => hx ⟨_, ⟨hs, h⟩, rfl⟩
      simp only [g, htc]
      rcases lt_abs.1 h2 with h | h
      · rw [min_eq_left (by linarith), max_eq_right (by linarith), mul_one, ← two_mul]
        exact Circle.exp_two_pi
      · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
        simp
    · rfl
  have hθ : Continuous θ := continuous_iff_continuousAt.2 fun x => by
    by_cases hP : x ∈ P
    · have hg : ContinuousAt g x := by
        obtain ⟨p, -, rfl⟩ := hP
        exact hgc p
      exact (Circle.exp.continuous.continuousAt.comp (f := fun y => g y + π)
        (hg.add continuousAt_const)).congr
          (eventually_of_mem (hPo.mem_nhds hP) fun y hy => (if_pos hy).symm)
    · exact (continuousAt_const (y := (1 : Circle))).congr (eventually_of_mem
        (hcl.isOpen_compl.mem_nhds fun hT => hP (image_mono (prod_mono subset_rfl
          (subset_univ _)) hT)) fun y hy => (hθT y hy).symm)
  -- it is constant on the core, so it is null-homotopic and lifts
  let θ' : C(X, Circle) := ⟨θ, hθ⟩
  have hfθ : θ'.comp f.toFun = ContinuousMap.const Y (Circle.exp π) := by
    ext1 y
    obtain ⟨⟨s, t⟩, ⟨hs, ht0⟩, hy⟩ := hf y
    show θ (f.toFun y) = _
    rw [← hy]
    simp only [θ, if_pos (show c (s, t) ∈ P from ⟨_, ⟨hs, mem_univ t⟩, rfl⟩), g, htc]
    rw [show t = ⟨0, by simp⟩ from ht0]
    simp
  obtain ⟨K⟩ : (ContinuousMap.const X (Circle.exp π)).Homotopic θ' := by
    have := (ContinuousMap.Homotopic.refl θ').comp f.right_inv
    rwa [← ContinuousMap.comp_assoc, hfθ, ContinuousMap.const_comp, ContinuousMap.comp_id] at this
  have hK0 : ∀ x, K.toContinuousMap (0, x) = Circle.exp ((ContinuousMap.const X π) x) :=
    fun x => K.apply_zero x
  set Λ := Circle.isCoveringMap_exp.liftHomotopy K.toContinuousMap (ContinuousMap.const X π) hK0
  let L : C(X, ℝ) := Λ.comp ((ContinuousMap.const X 1).prodMk (ContinuousMap.id X))
  have hL : ∀ x, Circle.exp (L x) = θ x := fun x =>
    (congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts K.toContinuousMap _ hK0)
      ((1 : I), x)).trans (K.apply_one x)
  -- normalise it over the slab
  have hdiff : ∀ p ∈ A ×ˢ (univ : Set (Ioo (-1 : ℝ) 1)),
      Circle.exp (L (c p) - (g (c p) + π)) = 1 := fun p hp => by
    rw [Circle.exp_sub, hL, div_eq_one]
    exact if_pos ⟨p, hp, rfl⟩
  have hIoo : IsPreconnected (univ : Set (Ioo (-1 : ℝ) 1)) := by
    have := isPreconnected_Ioo (a := (-1 : ℝ)) (b := 1)
    have : PreconnectedSpace (Ioo (-1 : ℝ) 1) := Subtype.preconnectedSpace this
    exact isPreconnected_univ
  obtain ⟨d, hd, hdc⟩ : ∃ d : ℝ, Circle.exp d = 1 ∧
      ∀ p ∈ A ×ˢ (univ : Set (Ioo (-1 : ℝ) 1)), L (c p) - (g (c p) + π) = d := by
    rcases (A ×ˢ (univ : Set (Ioo (-1 : ℝ) 1))).eq_empty_or_nonempty with h0 | ⟨p₀, hp₀⟩
    · exact ⟨0, Circle.exp_zero, fun p hp => absurd hp (by simp [h0])⟩
    · exact ⟨_, hdiff p₀ hp₀, fun p hp => (hAp.prod hIoo).constant_of_mapsTo
        (f := fun p => L (c p) - (g (c p) + π)) (T := Circle.exp ⁻¹' {1})
        ⟨(Circle.isCoveringMap_exp 1).1⟩
        (fun q _ => (((L.continuous.comp hc.continuous).continuousAt).sub
          (((hgc q).comp hc.continuous.continuousAt).add continuousAt_const)).continuousWithinAt)
        hdiff hp hp₀⟩
  let G : C(X, ℝ) := ⟨fun x => L x - (d + π), L.continuous.sub continuous_const⟩
  have hG : ∀ s ∈ A, ∀ t : Ioo (-1 : ℝ) 1,
      G (c (s, t)) = π * max (-1) (min 1 (2 * (t : ℝ))) := fun s hs t => by
    show L (c (s, t)) - (d + π) = _
    have := hdc (s, t) ⟨hs, mem_univ t⟩
    simp only [g, htc] at this
    linarith
  refine ⟨G, fun x => ⟨fun hx => ?_, ?_⟩, fun s hs t => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have h1 : θ x = Circle.exp π := by
      rw [← hL, show L x = d + π from sub_eq_zero.1 hx, Circle.exp_add, hd, one_mul]
    obtain ⟨⟨s, t⟩, ⟨hs, ht'⟩, rfl⟩ : x ∈ T := by_contra fun hT => by
      rw [hθT x hT, eq_comm] at h1
      obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 h1
      have h2 : ((2 * m : ℤ) : ℝ) = 1 := by
        push_cast
        nlinarith [Real.pi_pos]
      exact absurd (show 2 * m = 1 by exact_mod_cast h2) (by omega)
    have ht'' : |(t : ℝ)| ≤ 1 / 2 := ht'
    rw [hG s hs t, min_eq_right (by linarith [(abs_le.1 ht'').2]),
      max_eq_right (by linarith [(abs_le.1 ht'').1])] at hx
    refine ⟨(s, t), ⟨hs, Subtype.ext ?_⟩, rfl⟩
    simpa [Real.pi_ne_zero] using hx
  · rintro ⟨⟨s, t⟩, ⟨hs, ht'⟩, rfl⟩
    rw [hG s hs t, show t = ⟨0, by simp⟩ from ht']
    simp
  · rw [hG s hs t]
    exact mul_neg_of_pos_of_neg Real.pi_pos
      (max_lt (by norm_num) (lt_of_le_of_lt (min_le_right _ _) (by linarith)))
  · rw [hG s hs t]
    exact mul_pos Real.pi_pos (lt_max_of_lt_right (lt_min one_pos (by linarith)))

omit [TopologicalSpace S] [TopologicalSpace Y] in
/-- The positive side of a function on a connected space is connected when all of it near the
zeros lies in one preconnected part and some value is not positive. -/
theorem isConnected_pos_of_adherent [PreconnectedSpace X] [LocallyConnectedSpace X] {G : X → ℝ}
    (hG : Continuous G) {Q : Set X} (hQ : IsPreconnected Q) (hne : Q.Nonempty)
    (hQG : ∀ x ∈ Q, 0 < G x) {x₁ : X} (hx₁ : G x₁ ≤ 0)
    (hadh : ∀ y, G y = 0 → ∀ᶠ z in 𝓝 y, 0 < G z → z ∈ Q) : IsConnected {x | 0 < G x} := by
  obtain ⟨q₀, hq₀⟩ := hne
  refine ⟨⟨q₀, hQG q₀ hq₀⟩, isPreconnected_of_forall q₀ fun x hx => ?_⟩
  set V : Set X := {x | 0 < G x}
  have hV : IsOpen V := isOpen_lt continuous_const hG
  set P := connectedComponentIn V x
  refine ⟨P, connectedComponentIn_subset _ _, ?_, mem_connectedComponentIn hx,
    isPreconnected_connectedComponentIn⟩
  suffices (P ∩ Q).Nonempty by
    obtain ⟨z, hz, hzQ⟩ := this
    rw [show P = connectedComponentIn V z from connectedComponentIn_eq hz]
    exact hQ.subset_connectedComponentIn hzQ hQG hq₀
  by_contra hmeet
  have hsub : univ ⊆ P := isPreconnected_univ.subset_of_closure_inter_subset
    hV.connectedComponentIn ⟨x, trivial, mem_connectedComponentIn hx⟩ fun y ⟨hy, _⟩ => by
      rcases lt_trichotomy (G y) 0 with hneg | h0 | hpos
      · obtain ⟨z, hz1, hz2⟩ :=
          mem_closure_iff_nhds.1 hy _ (hG.continuousAt.preimage_mem_nhds (Iio_mem_nhds hneg))
        exact absurd (show 0 < G z from connectedComponentIn_subset V x hz2)
          (not_lt.2 (le_of_lt hz1))
      · obtain ⟨z, hz1, hz2⟩ := mem_closure_iff_nhds.1 hy _ (hadh y h0)
        exact absurd ⟨z, hz2, hz1 (connectedComponentIn_subset V x hz2)⟩ hmeet
      · obtain ⟨z, hz, hzP⟩ := mem_closure_iff_nhds.1 hy _
          (hV.connectedComponentIn.mem_nhds (mem_connectedComponentIn (F := V) hpos))
        rw [show P = connectedComponentIn V z from connectedComponentIn_eq hzP,
          ← connectedComponentIn_eq hz]
        exact mem_connectedComponentIn hpos
  exact hx₁.not_gt (connectedComponentIn_subset V x (hsub (mem_univ x₁)))

end Canon
