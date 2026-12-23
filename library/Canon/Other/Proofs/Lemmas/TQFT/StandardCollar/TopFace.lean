import Canon.Other.Proofs.Lemmas.TQFT.StandardCollar

/-!
# The top face of the boundary collar of a standard handlebody

Over the middle of the disc with holes the profile is constant, so there the collar of the standard
handlebody lifts each point of the top face vertically.

## Main results

* `Canon.StandardCollar.collar_top`: the collar over the flat part of the top face;
* `Canon.StandardCollar.level_le_edge`: the depth of the collar is at most the edge.
-/

noncomputable section

open Set Filter
open scoped Manifold Topology ContDiff

namespace Canon.StandardCollar

open HandlebodyProfile RegularFunction

variable {g : ℕ}

/-- The depth of the collar is at most the edge. -/
theorem level_le_edge (g : ℕ) : level g ≤ edge := by
  refine le_of_forall_lt_imp_le_of_dense fun v hv => ?_
  rcases le_or_gt v 0 with h | h
  · exact h.trans edge_pos.le
  obtain ⟨y, -, hy⟩ := exists_climb_eq g (Classical.arbitrary _) h hv
  have h1 : rounded g (normalMap g y) = v := congrArg Prod.snd hy
  have h2 := profile_le_edge g (normalMap g y)
  unfold rounded at h1
  nlinarith [sq_nonneg (normalMap g y 2)]

/-- Over the flat part of the surface the gradient of the rounded profile is vertical. -/
theorem gradient_of_flat {q : EuclideanSpace ℝ (Fin 3)} (h : ∀ k, 1 / 2 < factor g k q) :
    gradient g q = !₂[0, 0, -(2 * q 2)] := by
  have he : rounded g =ᶠ[𝓝 q] fun x => edge - x 2 ^ 2 := by
    filter_upwards [(Filter.eventually_all.2 fun k =>
      (isOpen_lt continuous_const (contDiff_factor g k).continuous).mem_nhds (h k) :
        ∀ᶠ x in 𝓝 q, ∀ k, 1 / 2 < factor g k x)] with x hx
    rw [rounded, profile_eq_edge fun k => (hx k).le]
  have hd : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => edge - x 2 ^ 2) _ q :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt (x := q)).pow 2).const_sub edge
  ext i
  rw [gradient, he.fderiv_eq, hd.fderiv]
  fin_cases i <;> simp

/-- The flatness of a point depends on its horizontal coordinates alone. -/
theorem factor_congr {q q' : EuclideanSpace ℝ (Fin 3)} (h0 : q 0 = q' 0) (h1 : q 1 = q' 1)
    (k : Option (Fin g)) : factor g k q = factor g k q' := by
  cases k <;> simp [factor, h0, h1]

/-- The normal line at a flat point is vertical. -/
theorem normalMap_of_flat {a : Surface g} (h : ∀ k, 1 / 2 < factor g k (incl a)) (s : ℝ) :
    normalMap g (a, s) = !₂[incl a 0, incl a 1, incl a 2 * (1 - 2 * s)] := by
  ext i
  rw [normalMap, gradient_of_flat h]
  fin_cases i
  · simp
  · simp
  · simp; ring

/-- The normal lines of the band at a flat point end before the middle height. -/
theorem lt_half_of_mem_band {a : Surface g} (h : ∀ k, 1 / 2 < factor g k (incl a))
    (ha : incl a 2 = √edge) {s : ℝ} (hs : (a, s) ∈ band g) : s < 1 / 2 := by
  by_contra hn
  rw [not_lt] at hn
  have hb : ((a, (1 / 2 : ℝ)) ∈ band g) :=
    ⟨mem_univ _, by linarith [(width_spec g).1, hs.2.1], by linarith [hs.2.2]⟩
  let q : EuclideanSpace ℝ (Fin 3) := !₂[incl a 0, incl a 1, -√edge]
  have hq : ∀ k, 1 / 2 < factor g k q := fun k => by
    rw [factor_congr (q' := incl a) (by simp [q]) (by simp [q])]; exact h k
  let b : Surface g := ⟨q, by
    show rounded g q = 0
    rw [rounded, profile_eq_edge fun k => (hq k).le]
    simp [q, Real.sq_sqrt edge_pos.le]⟩
  have e : normalMap g (b, 1 / 2) = normalMap g (a, 1 / 2) := by
    rw [normalMap_of_flat h, normalMap_of_flat (a := b) hq]
    simp [b, q, incl]
  have hab : b = a := congrArg Prod.fst
    ((width_spec g).2.1 (show (b, (1 / 2 : ℝ)) ∈ band g from ⟨mem_univ _, hb.2⟩) hb e)
  have := congrArg (fun x => incl x 2) hab
  simp [b, q, incl] at this
  simp only [incl] at ha
  linarith [Real.sqrt_pos.2 edge_pos]

/-- Over the flat part of the top face the collar is vertical. -/
theorem collar_top {a : Surface g} (h : ∀ k, 1 / 2 < factor g k (incl a))
    (ha : incl a 2 = √edge) (t : openUnitInterval) :
    (collar g (a, t)).1 =
      !₂[incl a 0, incl a 1, 1 / 2 + √(edge - level g * (1 - t)) / (2 * √edge)] := by
  obtain ⟨hb, hc⟩ := sink_spec g (levelPoint_snd_mem g (a, t))
  set y := sink g (levelPoint g (a, t)) with hy
  obtain ⟨b, s⟩ := y
  obtain rfl : b = a := (congrArg Prod.fst hc :)
  have hflat : ∀ k, 1 / 2 < factor g k (normalMap g (b, s)) := fun k => by
    rw [factor_congr (q' := incl b) (by simp [normalMap_of_flat h])
      (by simp [normalMap_of_flat h])]
    exact h k
  have hv : rounded g (normalMap g (b, s)) = level g * (1 - t) := congrArg Prod.snd hc
  have hp : profile g (normalMap g (b, s)) = edge := profile_eq_edge fun k => (hflat k).le
  have h0 : 0 ≤ √edge * (1 - 2 * s) :=
    mul_nonneg (Real.sqrt_nonneg _) (by linarith [lt_half_of_mem_band h ha hb])
  have hz : √(edge - level g * (1 - t)) = √edge * (1 - 2 * s) := by
    rw [← Real.sqrt_sq h0, ← hv, rounded, hp, normalMap_of_flat h, ha]
    simp
  show squeeze g (normalMap g (sink g (levelPoint g (b, t)))) = _
  rw [← hy, squeeze, hp, hz, normalMap_of_flat h, ha]
  simp

end Canon.StandardCollar

end
