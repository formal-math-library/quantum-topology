import Canon.Lemmas.Links3.Surface.HandleWord

/-!
# Bounding pair maps

Two disjoint simple closed curves `γ₁`, `γ₂` on a surface that do not separate it but are homologous
are a bounding pair: together they cut the surface into two parts. The Dehn twists about them act in
the same way on the homology, so that `T_{γ₁} T_{γ₂}⁻¹` lies in the Torelli group.

On a surface of genus `g` with one boundary circle the pair is carried by a mapping class to a
standard one: `γ₂` is the curve `b_h` and `γ₁` runs along `b_h` and round the handles `p, …, h - 1`.

## Main definitions

* `Published3.BoundaryAut.curveTwist p h`: the Dehn twist about the standard curve `γ₁`.
* `Published3.BoundaryAut.boundingPairMap φ p h`: the bounding pair map.
-/

namespace Published3.BoundaryAut

open commutatorElement

variable {g : ℕ}

/-- The loop `[a_p, b_p] ⋯ [a_{h-1}, b_{h-1}] a_h b_h a_h⁻¹`, which runs round the handles
`p, …, h - 1` and along `b_h`. -/
def pairLoop (p h : Fin g) : FreeGroup (Fin g × Fin 2) :=
  handleWord g p h * (FreeGroup.of (h, 0) * FreeGroup.of (h, 1) * (FreeGroup.of (h, 0))⁻¹)

/-- The images of the generators `x` under the twist: `c x c⁻¹` on the handles `p, …, h - 1`, then
`c a_h` for `a_h`, and `x` for all others. Here `c` is the loop `pairLoop p h`, or its inverse for
the inverse twist. -/
def curveTwistImage (p h : Fin g) (c : FreeGroup (Fin g × Fin 2)) (x : Fin g × Fin 2) :
    FreeGroup (Fin g × Fin 2) :=
  if p ≤ x.1 ∧ x.1 < h then c * FreeGroup.of x * c⁻¹
  else if x = (h, 0) then c * FreeGroup.of x else FreeGroup.of x

private theorem lift_handleWord (p h : Fin g) (c : FreeGroup (Fin g × Fin 2)) :
    FreeGroup.lift (curveTwistImage p h c) (handleWord g p h) = c * handleWord g p h * c⁻¹ :=
  map_handleWord _ (MulAut.conj c).toMonoidHom fun i h1 h2 s => by
    simp [curveTwistImage, Fin.le_def, Fin.lt_def, h1, h2]

private theorem lift_pairLoop (p h : Fin g) {c : FreeGroup (Fin g × Fin 2)}
    (hc : Commute c (pairLoop p h)) :
    FreeGroup.lift (curveTwistImage p h c) (pairLoop p h) = pairLoop p h := by
  have h1 : FreeGroup.lift (curveTwistImage p h c) (pairLoop p h) = c * pairLoop p h * c⁻¹ := by
    rw [pairLoop, map_mul, lift_handleWord]
    simp [curveTwistImage]
    group
  rw [h1, hc.eq, mul_inv_cancel_right]

private theorem lift_curveTwistImage (p h : Fin g) {c : FreeGroup (Fin g × Fin 2)}
    (hc : FreeGroup.lift (curveTwistImage p h c⁻¹) c = c) (x : Fin g × Fin 2) :
    FreeGroup.lift (curveTwistImage p h c⁻¹) (curveTwistImage p h c x) = FreeGroup.of x := by
  by_cases h1 : p ≤ x.1 ∧ x.1 < h
  · simp only [curveTwistImage, h1, and_self, if_true, map_mul, map_inv, FreeGroup.lift_apply_of,
      inv_inv] at hc ⊢
    rw [hc]
    group
  · by_cases h2 : x = (h, 0)
    · subst h2
      simp only [curveTwistImage, lt_irrefl, and_false, if_false, if_true, map_mul,
        FreeGroup.lift_apply_of] at hc ⊢
      rw [hc]
      group
    · simp [curveTwistImage, h1, h2]

private theorem lift_surfaceWord (p h : Fin g) :
    FreeGroup.lift (curveTwistImage p h (pairLoop p h))
      (FreeGroup.mk (FlatConnection.surfaceWord g)) =
      FreeGroup.mk (FlatConnection.surfaceWord g) := by
  have h0 : handleWord g p h = handleWord g (min p h : Fin g) h := by
    rcases le_total p h with hp | hp
    · rw [min_eq_left hp]
    · rw [min_eq_right hp, handleWord_of_le le_rfl, handleWord_of_le hp]
  have h1 : FreeGroup.mk (FlatConnection.surfaceWord g) =
      handleWord g 0 (min p h : Fin g) * (handleWord g p h *
        ⁅FreeGroup.of (h, (0 : Fin 2)), FreeGroup.of (h, 1)⁆) * handleWord g (h.val + 1) g := by
    rw [h0, ← handleWord_succ, handleWord_mul (Fin.le_def.1 (min_le_right p h)) (Nat.le_succ _),
      handleWord_mul (Nat.zero_le _) ((Fin.le_def.1 (min_le_right p h)).trans (Nat.le_succ _)),
      handleWord_mul (Nat.zero_le _) h.2, handleWord_zero_self]
  have h2 : FreeGroup.lift (curveTwistImage p h (pairLoop p h)) (handleWord g 0 (min p h : Fin g)) =
      handleWord g 0 (min p h : Fin g) :=
    map_handleWord _ (MonoidHom.id _) fun i _ h1 s => by
      have h3 : i < p ∧ i < h := lt_min_iff.1 h1
      simp [curveTwistImage, h3.1.not_ge, h3.2.ne]
  have h3 : FreeGroup.lift (curveTwistImage p h (pairLoop p h)) (handleWord g (h.val + 1) g) =
      handleWord g (h.val + 1) g :=
    map_handleWord _ (MonoidHom.id _) fun i h1 _ s => by
      have h3 : h < i := h1
      simp [curveTwistImage, h3.not_gt, h3.ne']
  rw [h1, map_mul, map_mul, h2, h3, map_mul, lift_handleWord, map_commutatorElement]
  congr 2
  simp [curveTwistImage, pairLoop, commutatorElement_def]
  group

/-- The Dehn twist about the curve `pairLoop p h`. For `p = h` it is the twist about `b_h`, which
sends `a_h` to `a_h b_h` and fixes the other generators. -/
def curveTwist (p h : Fin g) : BoundaryAut g :=
  ofImages (curveTwistImage p h (pairLoop p h)) (curveTwistImage p h (pairLoop p h)⁻¹)
    (lift_curveTwistImage p h (lift_pairLoop p h (Commute.refl _).inv_left))
    (by
      simpa only [inv_inv] using lift_curveTwistImage p h (c := (pairLoop p h)⁻¹) (by
        rw [inv_inv, map_inv, lift_pairLoop p h (Commute.refl _)]))
    (by
      rw [← mk_surfaceWord, ← lift_surfaceWord p h, map_surfaceWord]
      simp only [FreeGroup.lift_apply_of])

/-- The **bounding pair map** `T_{γ₁} T_{γ₂}⁻¹` of the curves `γ₁ = φ (pairLoop p h)` and
`γ₂ = φ b_h`, where `p < h`. They are disjoint, homologous and not isotopic, and they cut off the
handles `p, …, h - 1`, carried over by the mapping class `φ`.

See more: putman-johnson-homomorphism-its p.9
Convention: the surface has genus `g` and one boundary circle; the pair of curves is given as the image of a standard pair under a mapping class; for `p ≥ h` the curves coincide. -/
def boundingPairMap (φ : BoundaryAut g) (p h : Fin g) : BoundaryAut g :=
  φ * (curveTwist p h * (curveTwist h h)⁻¹) * φ⁻¹

end Published3.BoundaryAut
