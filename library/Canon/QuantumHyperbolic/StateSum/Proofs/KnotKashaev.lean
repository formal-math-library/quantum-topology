/-
The quantum hyperbolic invariant of a knot in the 3-sphere.
-/
import Canon.Bridge.Proofs.KnotPolynomial.Kashaev
import Canon.Lemmas.ColoredJones.Mirror
import Canon.Lemmas.ColoredJones.TrefoilThree
import Canon.Lemmas.Knot.StandardSymmetries
import Canon.Lemmas.LinkPoly.MortonCromwell.SphereMirror
import Canon.Lemmas.QuantumHyperbolic.BraidComplex.Bijective
import Canon.Lemmas.QuantumHyperbolic.BraidComplex.LinkImage
import Canon.Lemmas.QuantumHyperbolic.BraidComplex.Positivity
import Canon.Lemmas.QuantumHyperbolic.BraidComplex.Proofs.Assembly
import Canon.Lemmas.StatementNotions.QuantumHyperbolic.Reflection
import Canon.QuantumHyperbolic.StateSum.JonesValue
import Canon.QuantumHyperbolic.StateSum.Statements

/-!
# The quantum hyperbolic invariant of a knot in the 3-sphere

Every knot is a closed braid whose complex, glued onto the sphere, is a D-triangulation for the
trivial character with the contraction as state sum. As the poles come together the `N`-th power
of `N ^ 2` times the contraction tends to that of Kashaev's invariant, and it does not vary. This
is for the orientation that is not outward first, in which the signs of the complex are read; the
reflection of the sphere exchanges the orientations, and so for the outward-first orientation the
invariant is Kashaev's invariant of the mirror image, another number for the trefoil.

## Main results

* `QuantumHyperbolic.exists_eq_root_mul_ofLink_of_not_outward`
* `QuantumHyperbolic.exists_eq_root_mul_ofLink_sphereMirror_of_outward`
* `QuantumHyperbolic.stateSum_knot_eq_kashaev_proved`
-/

noncomputable section

open Metric SpineCalculus SpineCalculus.DoubledSphere QuantumHyperbolic.BraidComplex
open scoped Manifold Real

namespace QuantumHyperbolic

/-- For the orientation of the sphere that is not outward first the invariant of a knot is
`Kashaev.ofLink` up to a root of unity. -/
theorem exists_eq_root_mul_ofLink_of_not_outward (μ : TopManifold.ROrientation ℤ 3 S3)
    (hμ : ¬ IsOutwardFirstOrientation μ) (K : Knot.Link (𝓡 3) S3 1) (x₀ : S3) (N : ℕ) [NeZero N]
    (hN : Odd N) :
    Nonempty (DTriangulation S3 K.carrier (1 : FundamentalGroup S3 x₀ →* PSL2)) ∧
      ∀ T : DTriangulation S3 K.carrier (1 : FundamentalGroup S3 x₀ →* PSL2),
        ∃ ξ : ℂ, ξ ^ N = 1 ∧ (N : ℂ) ^ 2 * stateSum T N μ = ξ * Kashaev.ofLink K N ∧
          ((N : ℂ) ^ 2 * stateSum T N μ) ^ N = Kashaev.ofLink K N ^ N := by
  refine exists_eq_root_mul_ofLink hN μ (fun n w L hn hL h2 x ε h0 h1 => ?_) K x₀
  have hgen : ∀ k, k + 1 < n → ∃ c, gen w c = k := fun k hk =>
    exists_gen_eq (ColoredJones.isCycleOn_of_isClosure w L
      ⟨w, L, rfl, hL, Knot.Link.IsotopicB.refl L⟩).2 hk
  obtain ⟨f, hf, himage⟩ :=
    exists_homeomorph_toSphere_carrier hgen hn (sphereHomeo w hn hgen) rfl hL h2
  obtain ⟨T, hT⟩ := exists_dTriangulation_of_glued hn hgen hN (sphereHomeo w hn hgen) f himage
    (hf μ) x h0 h1 fun t => isPositive_dTriangulation_iff hgen hn _ _ rfl _ hμ t
  exact ⟨T, congrArg (· ^ N) hT⟩

/-- Kashaev's invariant of a knot of the sphere is the number `J_N`, by the theorem of Murakami
and Murakami. -/
theorem ofLink_eq_jonesValue (K : Knot.Link (𝓡 3) S3 1) {N : ℕ} (hN : N ≠ 0) :
    Kashaev.ofLink K N = jonesValue K N := by
  rw [Kashaev.ofLink_eq_eval₂_ofLink K hN, jonesValue]
  refine congrArg (fun u => LaurentPolynomial.eval₂ (Int.castRingHom ℂ) u _) (Units.ext ?_)
  rw [Units.val_mk0, Units.val_mk0]
  congr 1
  ring

/-- For the outward-first orientation the invariant of a knot is Kashaev's invariant of its
mirror image up to a root of unity: the reflection of the sphere carries the knot to its mirror
image and exchanges the orientations. -/
theorem exists_eq_root_mul_ofLink_sphereMirror_of_outward (μ : TopManifold.ROrientation ℤ 3 S3)
    (hμ : IsOutwardFirstOrientation μ) (K : Knot.Link (𝓡 3) S3 1) (x₀ : S3) (N : ℕ) [NeZero N]
    (hN : Odd N) :
    Nonempty (DTriangulation S3 K.carrier (1 : FundamentalGroup S3 x₀ →* PSL2)) ∧
      ∀ T : DTriangulation S3 K.carrier (1 : FundamentalGroup S3 x₀ →* PSL2),
        ∃ ξ : ℂ, ξ ^ N = 1 ∧ (N : ℂ) ^ 2 * stateSum T N μ = ξ * Kashaev.ofLink K.sphereMirror N ∧
          ((N : ℂ) ^ 2 * stateSum T N μ) ^ N = Kashaev.ofLink K.sphereMirror N ^ N := by
  obtain ⟨ν, hν, hpres⟩ :=
    StatementNotions.QuantumHyperbolic.isOrientationPreserving_sphereReflect μ hμ
  obtain ⟨τ⟩ := Knot.Tube.nonempty_sphere K
  have : ConnectedSpace S3 := Subtype.connectedSpace (isConnected_sphere
    (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) _ zero_le_one)
  refine ⟨(exists_eq_root_mul_ofLink_of_not_outward ν hν K x₀ N hN).1, fun T => ?_⟩
  let r := Knot.sphereReflect
  have himage : r '' K.carrier = K.sphereMirror.carrier :=
    StatementNotions.QuantumHyperbolic.sphereReflect_image_carrier K
  have hsymm : r.symm (r x₀) = x₀ := r.symm_apply_apply x₀
  obtain ⟨T', hT'⟩ : ∃ T' : DTriangulation S3 K.sphereMirror.carrier
      (1 : FundamentalGroup S3 (r x₀) →* PSL2), stateSum T' N ν = stateSum T N μ := by
    let η : Path.Homotopic.Quotient x₀ (r.symm (r x₀)) :=
      (Path.Homotopic.Quotient.refl x₀).cast rfl hsymm
    have hρ : ∀ ℓ, (1 : FundamentalGroup S3 (r x₀) →* PSL2) (FundamentalGroup.fromPath ℓ) =
        1 * (1 : FundamentalGroup S3 x₀ →* PSL2)
          (FundamentalGroup.fromPath (pullbackLoop r η ℓ)) * 1⁻¹ := fun ℓ => by simp
    exact ⟨imageDTriangulation T r himage η 1 hρ,
      stateSum_imageDTriangulation T r himage η 1 hρ hpres N⟩
  obtain ⟨ξ, hξ, h₁, h₂⟩ :=
    (exists_eq_root_mul_ofLink_of_not_outward ν hν K.sphereMirror (r x₀) N hN).2 T'
  exact ⟨ξ, hξ, by rw [← hT', h₁], by rw [← hT', h₂]⟩

/-- Kashaev's invariant of the mirror image of a knot is the value of the coloured Jones
polynomial at the inverse root of unity. -/
theorem ofLink_sphereMirror_eq_eval₂_invert (K : Knot.Link (𝓡 3) S3 1) {N : ℕ} (hN : N ≠ 0) :
    Kashaev.ofLink K.sphereMirror N = LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
      (Units.mk0 (Complex.exp (π * Complex.I / (2 * N))) (Complex.exp_ne_zero _))
      (LaurentPolynomial.invert (ColoredJones.ofLink K N)) := by
  obtain ⟨L₀, hL₀⟩ := K.exists_isotopic_toSphere
  have h : L₀.mirror.toSphere.IsotopicB K.sphereMirror := by
    rw [Knot.Link.sphereMirror_eq_reflected, Braid.mirror_toSphere_eq_mapDiffeo]
    exact (hL₀.mapDiffeo _).symm
  obtain ⟨m, w, w₂, L₂, -, hL₂, hiso⟩ := ColoredJones.exists_isClosure_mk L₀
  have hm : 1 ≤ m := by
    obtain ⟨f, -⟩ := hL₂
    exact (f 0).pos
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have h₁ : Braid.IsClosure
      (Braid.BraidGroup.mk (m + 1) (FreeGroup.mk (w₂.map fun x => (x.1, !x.2)))) L₀.mirror :=
    ⟨_, L₂.mirror, rfl, hL₂.mirror, Knot.Link.IsotopicB.mirror hiso⟩
  have h₂ : Braid.IsClosure (Braid.BraidGroup.mk (m + 1) (FreeGroup.mk w₂)) L₀ :=
    ⟨w₂, L₂, rfl, hL₂, hiso⟩
  rw [ofLink_eq_jonesValue _ hN, jonesValue, ColoredJones.ofLink_eq_invert_normalized h₁ h,
    ColoredJones.normalized_mirror,
    ← ColoredJones.ofLink_eq_invert_normalized h₂ hL₀.symm]

/-- The cube of Kashaev's invariant of the right-handed trefoil at `N = 3` is not that of its
mirror image. -/
theorem ofLink_trefoil_sphereMirror_pow_ne :
    Kashaev.ofLink Knot.rightTrefoil.toSphere.sphereMirror 3 ^ 3 ≠
      Kashaev.ofLink Knot.rightTrefoil.toSphere 3 ^ 3 := by
  intro h
  have hu : Complex.exp (π * Complex.I / (2 * ((3 : ℕ) : ℂ))) ^ 4 =
      Complex.exp (2 * π * Complex.I / 3) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hω := Complex.isPrimitiveRoot_exp 3 three_ne_zero
  push_cast at hω
  rw [ofLink_sphereMirror_eq_eval₂_invert _ three_ne_zero, ofLink_eq_jonesValue _ three_ne_zero,
    jonesValue, ColoredJones.ofLink_eq_invert_normalized
      ColoredJones.isClosure_mk_cube_rightTrefoil (Knot.Link.IsotopicB.refl _),
    ColoredJones.normalized_three_trefoil] at h
  simp only [map_add, map_sub, LaurentPolynomial.invert_T, LaurentPolynomial.eval₂_T,
    Units.val_zpow_eq_zpow_val, Units.val_mk0, neg_neg] at h
  generalize Complex.exp (π * Complex.I / (2 * ((3 : ℕ) : ℂ))) = u at hu h
  generalize Complex.exp (2 * π * Complex.I / 3) = ω at hu hω
  have key : ∀ j : ℤ, u ^ (4 * j) = ω ^ j := fun j => by
    rw [zpow_mul, ← hu]
    norm_cast
  have hω3 : ω ^ 3 = 1 := hω.pow_eq_one
  have p : ∀ j : ℤ, ω ^ j = ω ^ (j % 3).toNat := fun j => by
    conv_lhs => rw [← Int.emod_add_mul_ediv j 3, zpow_add₀ (hω.ne_zero three_ne_zero), zpow_mul]
    rw [show ω ^ (3 : ℤ) = 1 by exact_mod_cast hω3, one_zpow, mul_one, ← zpow_natCast,
      Int.toNat_of_nonneg (Int.emod_nonneg j (by norm_num))]
  rw [show (8 : ℤ) = 4 * 2 from rfl, show (20 : ℤ) = 4 * 5 from rfl,
    show (28 : ℤ) = 4 * 7 from rfl, show (32 : ℤ) = 4 * 8 from rfl,
    show (36 : ℤ) = 4 * 9 from rfl, show (40 : ℤ) = 4 * 10 from rfl,
    show (44 : ℤ) = 4 * 11 from rfl] at h
  simp only [← mul_neg, key, p, Int.reduceNeg, Int.reduceMod, Int.toNat_one, Int.toNat_zero,
    Int.reduceToNat, pow_zero, pow_one] at h
  have hsum : 1 + ω + ω ^ 2 = 0 := (mul_eq_zero.1
    (show (ω - 1) * (1 + ω + ω ^ 2) = 0 by linear_combination hω3)).resolve_left
    (sub_ne_zero.2 (hω.ne_one (by norm_num)))
  have h' : ω = ω ^ 2 := by
    grind
  exact hω.ne_one (by norm_num)
    ((mul_eq_left₀ (hω.ne_zero three_ne_zero)).1 (by linear_combination -h'))

/-- For the outward-first orientation the knot statement fails: at `N = 3` no root of unity makes
`N ^ 2` times the state sum of the right-handed trefoil its Kashaev invariant. -/
theorem exists_knot_stateSum_ne_kashaev_of_outward (μ : TopManifold.ROrientation ℤ 3 S3)
    (hμ : IsOutwardFirstOrientation μ) (x₀ : S3) :
    ∃ (K : Knot.Link (𝓡 3) S3 1)
      (T : DTriangulation S3 K.carrier (1 : FundamentalGroup S3 x₀ →* PSL2)),
      ((3 : ℕ) : ℂ) ^ 2 * stateSum T 3 μ ≠ Kashaev.ofLink K 3 ∧
        (((3 : ℕ) : ℂ) ^ 2 * stateSum T 3 μ) ^ 3 ≠ Kashaev.ofLink K 3 ^ 3 := by
  obtain ⟨⟨T⟩, hval⟩ := exists_eq_root_mul_ofLink_sphereMirror_of_outward μ hμ
    Knot.rightTrefoil.toSphere x₀ 3 (by decide)
  obtain ⟨-, -, -, h⟩ := hval T
  have hne := h.trans_ne ofLink_trefoil_sphereMirror_pow_ne
  exact ⟨_, T, fun e => hne (by rw [e]), hne⟩

/-- The proof of `QuantumHyperbolic.stateSum_knot_eq_kashaev`.

Route: the invariance of the state sum, here exact in the `N`-th power as the character is trivial,
is `SpineCalculus.pow_stateSum_eq_of_trivial`; the triangulation from a diagram is
`QuantumHyperbolic.BraidComplex.dTriangulation`, carried to the knot by
`QuantumHyperbolic.BraidComplex.exists_homeomorph_toSphere_carrier`, its signs given by
`QuantumHyperbolic.BraidComplex.isPositive_dTriangulation_iff`; its state sum tends to Kashaev's
R-matrix state sum by `QuantumHyperbolic.BraidComplex.tendsto_pow_value`, which is the knot's by
`Kashaev.ofLink_eq_invariant`, with the theorem of H. and J. Murakami on the coloured Jones
polynomial (`Kashaev.invariant_eq_reducedColoredJonesValue`);
`exists_eq_root_mul_ofLink_sphereMirror_of_outward` has the mirror.
Departures: diagrams are closed braids (`ColoredJones.exists_isClosure_mk`) with a pair of inverse
letters on the first two strands; the cocycle degenerates as two poles come together, and a limit
replaces the evaluation at a degenerate one; the braid on one strand is the unknot's example
`SpineCalculus.exists_dTriangulation_unknot_stateSum`. -/
theorem stateSum_knot_eq_kashaev_proved
    (μ : TopManifold.ROrientation ℤ 3 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hμ : IsOutwardFirstOrientation μ)
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (N : ℕ) [NeZero N] (hN : Odd N)
    (_hN3 : 3 ≤ N) :
    Nonempty (DTriangulation _ K.sphereMirror.carrier
        (1 : FundamentalGroup (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) x₀ →*
          Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)) ∧
      (∀ T T' : DTriangulation _ K.sphereMirror.carrier
          (1 : FundamentalGroup (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) x₀ →*
          Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ),
        ∃ ε ξ : ℂ, (ε = 1 ∨ ε = -1) ∧ ξ ^ N = 1 ∧ stateSum T' N μ = ε * ξ * stateSum T N μ) ∧
      ∀ T : DTriangulation _ K.sphereMirror.carrier
          (1 : FundamentalGroup (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) x₀ →*
          Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ),
        ∃ ε ξ : ℂ, (ε = 1 ∨ ε = -1) ∧ ξ ^ N = 1 ∧
          (N : ℂ) ^ 2 * stateSum T N μ = ε * ξ * Kashaev.ofLink K N := by
  obtain ⟨hne, hval⟩ :=
    exists_eq_root_mul_ofLink_sphereMirror_of_outward μ hμ K.sphereMirror x₀ N hN
  rw [LinkPoly.MortonCromwell.sphereMirror_sphereMirror_eq] at hval
  refine ⟨hne, fun T T' => ⟨1, ?_⟩, fun T => ⟨1, (hval T).imp fun ξ h => by simp [h.1, h.2.1]⟩⟩
  simpa using exists_root_mul_of_pow_eq (NeZero.ne N) (pow_stateSum_knot_eq hN μ _ T T')

end QuantumHyperbolic

end
