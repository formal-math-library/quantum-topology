import Canon.LMO.Invariant.Sanity
import Canon.Lemmas.LMO.UnknotSeries
import Canon.Published2.LMO.LinkClass

/-!
# Tests for the class `[ι_n(Ž(L))]` of a framed link

* The invariant `Ω_n(L)` of Le, Murakami and Ohtsuki is formed from this class of `L` and those of
  the unknots with framings `1` and `-1`.
* It is an isotopy invariant of framed links.
* Values: the link without components has the unit, the empty graph; for `n = 1` the unknot with
  framing `f` has `-f + (f² + 2)/48 θ`. So the framing counts, and the class is no invariant of the
  manifold obtained by surgery: the unknot with framing `1`, which gives the 3-sphere, does not
  have the unit.
* The class of the unknot is invertible when the framing is not zero, and not invertible, for
  `n = 1`, when it is zero.
-/

noncomputable section

namespace Published2.LMO.LinkClassSanity

open Jacobi _root_.LMO

open scoped Manifold

/-- The invariant `Ω_n(L)` is the class of `L` divided by powers of the classes of the unknots with
framings `1` and `-1`, the exponents being the numbers of positive and of negative eigenvalues of
the linking matrix of `L`. -/
theorem omega_eq (n : ℕ) {k : ℕ} (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) :
    omega n L =
      Ring.inverse (linkClass n (omega.unknot 1)) ^
          ((L.toSphere.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).posInertia *
        Ring.inverse (linkClass n (omega.unknot (-1))) ^
          ((L.toSphere.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).negInertia *
        linkClass n L :=
  rfl

/-- Isotopic links with the same framings have the same class. -/
theorem linkClass_eq_of_isotopic (n : ℕ) {k : ℕ}
    {K K' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k} (hK : K.IsMorse) (hK' : K'.IsMorse)
    (h : K.IsotopicB K') (w : Fin k → ℤ) :
    linkClass n (⟨K, w⟩ : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) =
      linkClass n ⟨K', w⟩ := by
  unfold linkClass
  rw [FurtherNotions.ModifiedIntegral.eq_foldr_of_isMorse hK,
    FurtherNotions.ModifiedIntegral.eq_foldr_of_isMorse hK',
    Kontsevich.finalFramedIntegral_eq_of_isotopic_of_isMorse hK hK' h w]

/-- The class of the link without components is the unit. -/
theorem linkClass_empty (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0) :
    linkClass n L = 1 := by
  have h : linkClass n L = Space.Truncated.mk ℂ n (∑ d ∈ Finset.range (n * (0 + 1) + 1),
      iota ℂ n 0 (modifiedIntegral L d)) := rfl
  rw [h, Finset.sum_eq_single 0]
  · rw [InvariantSanity.modifiedIntegral_empty, if_pos rfl, IotaSanity.iota_empty, map_one]
  · intro d _ hd
    rw [InvariantSanity.modifiedIntegral_empty, if_neg hd, map_zero]
  · intro h
    exact absurd (Finset.mem_range.2 (Nat.succ_pos _)) h

/-- For `n = 1` the unknot with framing `f` has the class of `-f` times the empty graph plus
`(f² + 2)/48` times the theta graph. -/
theorem linkClass_one_unknot (f : ℤ) :
    linkClass 1 (omega.unknot f) = Space.Truncated.mk ℂ 1
      ((-(f : ℂ)) • 1 + (((f : ℂ) ^ 2 + 2) / 48) • Diagram.theta.cls ℂ) :=
  iotaClass_one_unknot f

/-- The unknot with framing `1` does not have the class of the link without components, though
surgery on either link gives the 3-sphere. -/
theorem linkClass_unknot_one_ne_one : linkClass 1 (omega.unknot 1) ≠ 1 := by
  intro h
  have h1 : Space.Truncated.mk ℂ 1 ((1 : ℂ) • 1 + 0) = 1 := by rw [one_smul, add_zero, map_one]
  rw [linkClass_one_unknot, ← h1] at h
  have h2 := InvariantSanity.coeff_eq_of_mk_eq
    (Submodule.smul_mem _ _ InvariantSanity.theta_mem_trivalentPart) (Submodule.zero_mem _) h
  norm_num at h2

/-- The class of the unknot with a framing that is not zero is invertible, for every `n`. -/
theorem isUnit_linkClass_unknot (n : ℕ) {f : ℤ} (hf : f ≠ 0) :
    IsUnit (linkClass n (omega.unknot f)) :=
  isUnit_iotaClass_unknot n hf

/-- For `n = 1` the class of the unknot with framing zero, a multiple of the theta graph, is not
invertible. -/
theorem not_isUnit_linkClass_unknot_zero : ¬ IsUnit (linkClass 1 (omega.unknot 0)) := by
  rw [linkClass_one_unknot, Space.Truncated.isUnit_mk_smul_one_add_iff ℂ 1 _
    (Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem 1 InvariantSanity.theta_mem_trivalentPart))]
  simp

end Published2.LMO.LinkClassSanity

end
