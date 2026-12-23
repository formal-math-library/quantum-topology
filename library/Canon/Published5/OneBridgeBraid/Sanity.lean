import Canon.Published5.OneBridgeBraid
import Canon.Lemmas.Braid.ClosedBraid.SumKnot
import Canon.Lemmas.Braid.ClosedBraid.TorusKnot
import Canon.Lemmas.Braid.ConfLoop.Turns
import Canon.Lemmas.Braid.GammaGroup.KnotClosure
import Canon.Lemmas.Knot.TrefoilChiral
import Canon.Lemmas.Knot.TrefoilKnotted

/-!
# Tests for one-bridge braids

* The braid: its values for small parameters, its number of crossings, the torus braids for a
  bridge of width 0 or `w - 1`, and the full twist gained with `w` more twists.
* The knot: it is unique up to isotopy, it exists exactly when the permutation of the strands is
  one cycle, and it runs `w` times around the axis.
* Examples: the torus knots, and the right trefoil for `w = 4`, `b = 2`, `t = 1`.
* Non-examples: the left trefoil and the unknot for these parameters, and every knot for `w = 3`,
  `b = 1`.
-/

namespace Published5.OneBridgeBraidSanity

open scoped Manifold
open Metric Braid BraidGroup ClosedBraid

variable {w b : ℕ} {t : ℤ} {K K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-! ### The braid -/

/-- Value. The one-bridge braid with four strands, bridge width 2 and one twist. -/
theorem four_two_one : oneBridgeBraid 4 2 1 = σ 1 * σ 0 * (σ 2 * σ 1 * σ 0) := by
  rw [oneBridgeBraid, zpow_one]
  rfl

/-- Value. Without twists only the bridge remains. -/
theorem twist_zero : oneBridgeBraid 5 3 0 = σ 2 * σ 1 * σ 0 := by
  rw [oneBridgeBraid, zpow_zero, mul_one]
  rfl

/-- A bridge of width 0 leaves the torus braids. -/
theorem bridge_zero (w : ℕ) (t : ℤ) : oneBridgeBraid w 0 t = dualGarside w ^ t := by
  rw [oneBridgeBraid, descendingSegment_of_le le_rfl, one_mul]

/-- A bridge that passes all other strands is one more twist. -/
theorem bridge_full (w : ℕ) (t : ℤ) : oneBridgeBraid w (w - 1) t = dualGarside w ^ (t + 1) := by
  rw [oneBridgeBraid, add_comm, zpow_one_add]
  rfl

/-- With `w` more twists the braid gains a full twist, which a homeomorphism of the solid torus
removes. -/
theorem twist_add_width (w b : ℕ) (t : ℤ) :
    oneBridgeBraid w b (t + w) = oneBridgeBraid w b t * garside w ^ 2 := by
  rw [oneBridgeBraid, oneBridgeBraid, zpow_add, zpow_natCast, dualGarside_pow_card, mul_assoc]

/-- The braid has one crossing for each strand under the bridge and `w - 1` for each twist. -/
theorem exponentSum (hb : b ≤ w - 1) (t : ℤ) :
    Multiplicative.toAdd (BraidGroup.exponentSum w (oneBridgeBraid w b t)) =
      b + t * ((w - 1 : ℕ) : ℤ) := by
  have h (a : ℕ) (ha : a ≤ w - 1) :
      Multiplicative.toAdd (BraidGroup.exponentSum w (descendingSegment w 0 a)) = a := by
    have h1 := congrArg List.length (map_val_filter_finRange (w - 1) 0 a ha)
    rw [List.length_map, List.length_range', Nat.sub_zero] at h1
    rw [descendingSegment, toAdd_exponentSum_prod_map_σ, List.length_reverse, h1]
  rw [oneBridgeBraid, toAdd_exponentSum_mul, map_zpow, toAdd_zpow, h b hb, dualGarside,
    h _ le_rfl, smul_eq_mul]

/-! ### The knot -/

/-- The one-bridge braid knots are the images in the 3-sphere of the closures in space. -/
theorem iff_isClosure : IsOneBridgeBraidKnot w b t K ↔
    ∃ K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      IsClosure (oneBridgeBraid w b t) K₀ ∧ K.IsotopicB K₀.toSphere := by
  constructor
  · rintro ⟨u, f, K₀, hu, hK₀, hi, -⟩
    exact ⟨K₀, hu ▸ isClosure_of_isClosedBraid ⟨f, hK₀⟩, hi⟩
  · rintro ⟨K₀, ⟨u, K₁, hu, ⟨f, hf⟩, hi⟩, hK⟩
    refine ⟨u, f, K₁, hu, hf, hK.trans (Knot.Link.isotopic_toSphere_iff.2 hi.symm), fun p => ?_⟩
    obtain ⟨c, hc, -⟩ := hf.1 p
    rw [strandPerm_eq_toPerm_inv, hu, Equiv.Perm.sameCycle_inv] at hc
    rwa [Subsingleton.elim (0 : Fin 1) c]

/-- A knot isotopic to a one-bridge braid knot is one, with the same parameters. -/
theorem of_isotopic (h : IsOneBridgeBraidKnot w b t K) (hK : K'.IsotopicB K) :
    IsOneBridgeBraidKnot w b t K' := by
  obtain ⟨K₀, h₀, hi⟩ := iff_isClosure.1 h
  exact iff_isClosure.2 ⟨K₀, h₀, hK.trans hi⟩

/-- The parameters determine the knot up to isotopy. -/
theorem isotopic (h : IsOneBridgeBraidKnot w b t K) (h' : IsOneBridgeBraidKnot w b t K') :
    K.IsotopicB K' := by
  obtain ⟨K₀, h₀, hi⟩ := iff_isClosure.1 h
  obtain ⟨K₁, h₁, hi'⟩ := iff_isClosure.1 h'
  exact hi.trans ((Knot.Link.isotopic_toSphere_iff.2
    (Knot.Link.equivalent_iff_isotopic.1 (h₀.equivalent h₁))).trans hi'.symm)

/-- The parameters belong to a knot, and not to a link of several components, exactly when the
permutation of the strands is one cycle. -/
theorem exists_iff : (∃ K, IsOneBridgeBraidKnot w b t K) ↔
    1 ≤ w ∧ ∀ i j, (toPerm w (oneBridgeBraid w b t)).SameCycle i j := by
  rw [← exists_isClosure_iff]
  refine ⟨fun ⟨K, h⟩ => ?_, fun ⟨K, h⟩ => ⟨K.toSphere, iff_isClosure.2 ⟨K, h, .refl _⟩⟩⟩
  obtain ⟨K₀, h₀, -⟩ := iff_isClosure.1 h
  exact ⟨K₀, h₀⟩

/-- The knot runs `w` times around the axis, always in the same direction: up to isotopy it is a
curve that passes at the time `s` through the half-plane with the angle `w * s`. -/
theorem exists_winding (h : IsOneBridgeBraidKnot w b t K) :
    ∃ (K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (r z : ℝ → ℝ), (∀ s, 0 < r s) ∧
      (∀ s, K₀ 0 s = !₂[r s * Real.cos (w * s), r s * Real.sin (w * s), z s]) ∧
        K.IsotopicB K₀.toSphere := by
  obtain ⟨u, f, K₀, hu, hK₀, hi, -⟩ := h
  have hc := (isClosure_of_isClosedBraid ⟨f, hK₀⟩).sameCycle_strandPerm
  refine ⟨K₀, fun s => (strandPos u (f 0) (w * s)).1, fun s => (strandPos u (f 0) (w * s)).2,
    fun s => one_pos.trans_le (one_le_strandPos_fst u _ _), fun s => ?_, hi⟩
  rw [hK₀.2, minimalPeriod_eq_of_forall_sameCycle hc]
  rfl

/-- Non-example. With three strands and a bridge over one of them there is never a knot. -/
theorem not_three_one (t : ℤ) : ¬ IsOneBridgeBraidKnot 3 1 t K := by
  intro h
  have h1 := Equiv.Perm.isConj_of_forall_sameCycle (exists_iff.1 ⟨K, h⟩).2
    (sameCycle_toPerm_cycleBraid 3)
  have h2 := isConj_iff_eq.1 (MonoidHom.map_isConj Equiv.Perm.sign h1)
  have h3 : ∀ i, Equiv.Perm.sign (adjSwap 3 i) = -1 := by decide
  rw [show oneBridgeBraid 3 1 t = σ 0 * (σ 1 * σ 0) ^ t from rfl, toPerm_cycleBraid] at h2
  simp [h3] at h2

/-- Torus knots. With a bridge of width 0 the knot is the torus knot that winds `w` times along
the solid torus and `t` times around its core. -/
theorem torusKnot (w t : ℕ) (hw : 2 ≤ w) (ht : 1 ≤ t) (h : Int.gcd t w = 1) :
    IsOneBridgeBraidKnot w 0 t (Knot.torusKnot t w h) := by
  obtain ⟨K₀, h₀, hK₀⟩ := exists_isClosure_torusBraid w t hw ht h
  obtain ⟨γ, hγ⟩ := isConj_iff.1 (isConj_torusBraid_dualGarside_zpow w t)
  rw [iff_isClosure, bridge_zero]
  exact ⟨K₀, hγ ▸ h₀.conj γ, hK₀ ▸ .refl _⟩

/-- The closed braid does not change when its first part moves to the end. -/
theorem isClosure_rotate {n : ℕ} {α β : BraidGroup n}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (h : IsClosure (α * β) L) :
    IsClosure (β * α) L := by
  simpa [mul_assoc] using h.conj β

/-- Example. The right trefoil is the one-bridge braid knot with winding number 4, bridge width 2
and one twist. -/
theorem rightTrefoil : IsOneBridgeBraidKnot 4 2 1 Knot.rightTrefoil.toSphere := by
  refine iff_isClosure.2 ⟨_, ?_, .refl _⟩
  have h₃ : IsClosure (σ 0 * (σ 0 * σ 0 * σ 1) : BraidGroup 3) Knot.rightTrefoil := by
    simpa [pow_succ, mul_assoc] using isClosure_rightTrefoil.stabilise (1 : Fin 2) rfl true
  have h₄ : IsClosure (σ 0 * σ 0 * σ 1 * σ 0 * σ 2 : BraidGroup 4) Knot.rightTrefoil := by
    simpa using (isClosure_rotate h₃).stabilise (2 : Fin 3) rfl true
  have e : σ 2 * (σ 0 * σ 0 * σ 1 * σ 0) = (σ 0 * (σ 2 * σ 1 * σ 0) * σ 1 : BraidGroup 4) :=
    calc _ = σ 2 * σ 0 * (σ 0 * σ 1 * σ 0) := by simp only [mul_assoc]
      _ = σ 0 * σ 2 * (σ 1 * σ 0 * σ 1) := by
        rw [σ_comm' (n := 4) (i := 2) (j := 0) le_rfl, σ_braid (n := 4) (i := 0) (j := 1) rfl]
      _ = _ := by simp only [mul_assoc]
  rw [four_two_one, mul_assoc]
  exact isClosure_rotate (e ▸ isClosure_rotate h₄)

/-- Non-example. The left trefoil does not have these parameters. -/
theorem not_leftTrefoil : ¬ IsOneBridgeBraidKnot 4 2 1 Knot.leftTrefoil.toSphere := fun h =>
  Knot.not_isotopic_toSphere_leftTrefoil_rightTrefoil (isotopic h rightTrefoil)

/-- Non-example. The unknot does not have these parameters. -/
theorem not_unknot : ¬ IsOneBridgeBraidKnot 4 2 1 Knot.unknot.toSphere := fun h =>
  Knot.not_isotopic_rightTrefoil_unknot
    (Knot.Link.isotopic_toSphere_iff.1 (isotopic rightTrefoil h))

end Published5.OneBridgeBraidSanity
