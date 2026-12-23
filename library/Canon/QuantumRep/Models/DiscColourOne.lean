/-
The operator space of the closed disc whose boundary and one marked point have the colour one,
at the level three.
-/
import Canon.Lemmas.QuantumRep.ColourOne
import Canon.Lemmas.FundamentalGroup.CircleFreeLoop
import Canon.QuantumRep.Models.Disc

/-!
# The closed disc with a boundary and a marked point of colour one

At a primitive twelfth root of unity `A`, the level `r = 3`, the scalar of the colour `1` is
`1` and that of the colour `0` is `-1`.  On the closed unit disc whose boundary circle has the
colour `1`, with one marked point of colour `1` in the open disc and any other marked points of
colour `0`, the class of the empty link in the operator space is not zero: the sphere with two
points of colour `1` has a line of states.

The thickened punctured disc is mapped into `ℝ³` around a fat hole at the marked point of
colour `1`, and the flat unknot is threaded through the hole, as for the plane
(`QuantumRep.OperatorSpace.mk_empty_ne_zero_plane_of_colour_one_zero`).  The band of a relation
of that marked point is on the side of a solid cylinder that the unknot runs through once.  The
band of a relation of the boundary, over the inner circle of a collar, is on the side of the
solid cylinder `Skein.outerCylinder`, whose discs leave the thickened disc through the collar,
pass around it and close above the link, across the hole: the unknot runs through it once as
well, because the inner circle of the collar is homotopic in the collar, which misses the marked
points, to the boundary circle, run once.  Both bands add one component and `2` to the total
self-linking number, so that the linking functional is multiplied by the scalar of the
colour `1`.  The band of a relation of a marked point of colour `0` is a trivial component
beside the unknot.

A collar that holds the marked point of colour `1` would give another value: its inner circle
may bound a disc without marked points, and the band over it is then a trivial component.

## Main results

* `QuantumRep.injective_sub_norm_mul`: the cone `z ↦ z - ‖z‖ a` over the unit circle translated
  by `-a` is injective when `‖a‖ < 1`.
* `QuantumRep.injective_arctan_of_periodic`: a map of `ℝ × ℂ` that is injective up to the period
  `2π` of its first variable is injective after `arctan`.
* `QuantumRep.exists_orientation_preserves_planeEquiv_symm_sub`: every orientation of the closed
  disc is carried to an orientation of the plane by the coordinate `x ↦ x - a`.
* `QuantumRep.OperatorSpace.mk_empty_ne_zero_disc_of_colour_one_zero`: the statement, for
  `A ^ 6 = -1`.
* `QuantumRep.OperatorSpace.mk_empty_ne_zero_disc_of_colour_one`: the case of a single marked
  point.
-/

open Set Metric Function

open scoped Manifold ContDiff

namespace QuantumRep

open Manifold (ClosedBall)

/-- The cone over the unit circle translated by `-a`: the map `z ↦ z - ‖z‖ a` of the plane,
which fixes `0` and takes the unit circle to the circle of radius `1` about `-a`.  It is
injective when `‖a‖ < 1`. -/
theorem injective_sub_norm_mul {a : ℂ} (ha : ‖a‖ < 1) :
    Injective fun z : ℂ => z - (‖z‖ : ℂ) * a := by
  intro z z' h
  have h1 : z - z' = ((‖z‖ - ‖z'‖ : ℝ) : ℂ) * a := by
    push_cast
    linear_combination h
  have h2 : ‖z - z'‖ ≤ ‖z - z'‖ * ‖a‖ := by
    calc ‖z - z'‖ = |‖z‖ - ‖z'‖| * ‖a‖ := by
          rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ‖z - z'‖ * ‖a‖ :=
          mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le z z') (norm_nonneg a)
  have h3 : ‖z - z'‖ = 0 := by
    nlinarith [norm_nonneg (z - z')]
  exact sub_eq_zero.1 (norm_eq_zero.1 h3)

/-- A map `G` of `ℝ × ℂ` that is injective up to the period `2π` of its first variable gives an
injective map `(w, t) ↦ G (arctan t, w)` of `ℂ × ℝ`: the values of `arctan` lie in an interval
shorter than the period. -/
theorem injective_arctan_of_periodic {Y : Type*} {G : ℝ × ℂ → Y}
    (hG : ∀ (s t : ℝ) (w w' : ℂ), G (s, w) = G (t, w') →
      w = w' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) :
    Injective fun q : ℂ × ℝ => G (Real.arctan q.2, q.1) := by
  rintro ⟨w, t⟩ ⟨w', t'⟩ h
  obtain ⟨hw, k, hk⟩ := hG _ _ _ _ h
  have h1 := Real.arctan_lt_pi_div_two t
  have h2 := Real.neg_pi_div_two_lt_arctan t
  have h3 := Real.arctan_lt_pi_div_two t'
  have h4 := Real.neg_pi_div_two_lt_arctan t'
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hk0 : k = 0 := by
    have hlt : (k : ℝ) < 1 :=
      lt_of_mul_lt_mul_right (by linarith : (k : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi)) hpi.le
    have hgt : (-1 : ℝ) < k :=
      lt_of_mul_lt_mul_right (by linarith : (-1 : ℝ) * (2 * Real.pi) < k * (2 * Real.pi)) hpi.le
    have h5 : k < 1 := by exact_mod_cast hlt
    have h6 : -1 < k := by exact_mod_cast hgt
    omega
  rw [hk0, Int.cast_zero, zero_mul, sub_eq_zero] at hk
  exact Prod.ext hw (Real.arctan_injective hk)

/-- **The orientation of the plane seen from the disc.**  For every orientation `o` of the
closed unit disc and every point `a` of the plane there is an orientation of the plane that the
coordinate `x ↦ x - a` of the disc, with values in `ℂ`, carries `o` to: the disc is connected
and the differential of the coordinate is bijective, so that the coordinate preserves a given
orientation of the plane or its opposite. -/
theorem exists_orientation_preserves_planeEquiv_symm_sub
    (o : Manifold.Orientation (𝓡∂ 2) (ClosedBall 2)) (a : ℂ) :
    ∃ o' : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ,
      o.Preserves o' fun x : ClosedBall 2 => ClosedBall.planeEquiv.symm x.val - a := by
  set Λ : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ :=
    (ClosedBall.planeEquiv.symm : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ).toContinuousLinearEquiv
    with hΛ
  set χ : EuclideanSpace ℝ (Fin 2) → ℂ := fun v => Λ v - a with hχ
  set ψ : ClosedBall 2 → ℂ := fun x => Λ x.val - a with hψ
  have hχs : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℂ) ∞ χ :=
    (Λ.contDiff.sub contDiff_const).contMDiff
  have hψs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ ψ := hχs.comp ClosedBall.contMDiff_val
  -- the differential of the coordinate is bijective
  have hψbij : ∀ x : ClosedBall 2, Bijective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) ψ x) := by
    intro x
    have hval : Bijective (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (ClosedBall.val : ClosedBall 2 → EuclideanSpace ℝ (Fin 2)) x) := by
      obtain ⟨T, hT, -⟩ := (ClosedBall.preserves_val (n := 2)) x
      have hfun : ⇑(mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          (ClosedBall.val : ClosedBall 2 → EuclideanSpace ℝ (Fin 2)) x) = ⇑T :=
        funext fun v => (hT v).symm
      rw [hfun]
      exact T.bijective
    have hχd : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℂ) χ x.val =
        (Λ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ) := by
      rw [mfderiv_eq_fderiv]
      exact (Λ.hasFDerivAt.sub_const a).fderiv
    have hcomp : mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) ψ x =
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℂ) χ x.val).comp
          (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
            (ClosedBall.val : ClosedBall 2 → EuclideanSpace ℝ (Fin 2)) x) :=
      mfderiv_comp x ((hχs _).mdifferentiableAt (by simp))
        ((ClosedBall.contMDiff_val x).mdifferentiableAt (by simp))
    have hfun : ⇑(mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) ψ x) = ⇑Λ ∘ ⇑(mfderiv (𝓡∂ 2)
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (ClosedBall.val : ClosedBall 2 → EuclideanSpace ℝ (Fin 2)) x) := by
      rw [hcomp, hχd]
      rfl
    rw [hfun]
    exact Λ.bijective.comp hval
  -- the disc is connected
  obtain ⟨x₀⟩ : Nonempty (ClosedBall 2) := inferInstance
  set o₁ : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ :=
    Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) (Module.finBasis ℝ ℂ).orientation with ho₁
  have hψ1 : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℂ) 1 ψ univ := (hψs.of_le (by simp)).contMDiffOn
  rcases Manifold.Orientation.preservesAt_or_neg o o₁ (hψbij x₀) with h | h
  · exact ⟨o₁, fun x => Manifold.Orientation.carriesOrientation_mfderiv_of_isPreconnected
      isOpen_univ isPreconnected_univ hψ1 (fun y _ => hψbij y) (mem_univ x₀) h (mem_univ x)⟩
  · exact ⟨-o₁, fun x => Manifold.Orientation.carriesOrientation_mfderiv_of_isPreconnected
      isOpen_univ isPreconnected_univ hψ1 (fun y _ => hψbij y) (mem_univ x₀) h (mem_univ x)⟩

/-- **The closed disc with a boundary and a marked point of colour `1`.**  Let `A ^ 6 = -1`, as
at the primitive twelfth roots of unity of the level `r = 3`, whose colours are `0` and `1`.  On
the closed unit disc with marked points `P`, whose boundary circle has the colour `1`, of which
the point `p` of the open disc has the colour `1` and the others the colour `0`, the class of
the empty link in the operator space is not zero.

The thickened disc punctured at `p` is embedded in `ℝ³` around a fat hole, and the flat unknot
is threaded through the hole (`QuantumRep.exists_fatTube_embedding`).  The linking functional of
`ℝ³`, applied to the image of a link together with the unknot, vanishes on the radical.  It
vanishes on the relations around `p`: the band of such a relation is on the side of a solid
cylinder that the unknot runs through once and the rest of the link misses.  It vanishes on the
relations along the boundary: the band over the inner circle of a collar is on the side of the
solid cylinder `Skein.outerCylinder`, filled across the hole above the link, which the rest of
the link misses; the inner circle is homotopic in the collar to the boundary circle, which
surrounds the hole, so that the unknot links it an odd number of times.  In both cases the band
adds one component and `2` to the total self-linking number, and the factor
`-(A² + A⁻²) A⁶ = A² + A⁻²` of the functional is the scalar `-(A⁴ + A⁻⁴)` of the colour `1`.
It vanishes on the relations around another marked point: the disc of such a relation does not
contain `p`, so its band is on the side of a solid cylinder that misses the link and the
unknot, and it adds one component and no linking, as the scalar `-(A² + A⁻²)` of the colour `0`
requires. -/
theorem OperatorSpace.mk_empty_ne_zero_disc_of_colour_one_zero
    (o : Manifold.Orientation (𝓡∂ 2) (ClosedBall 2)) {P : Set (ClosedBall 2)} {p : ClosedBall 2}
    (hpP : p ∈ P) (hp : ‖p.val‖ < 1) {A : ℂˣ} (hA : (A : ℂ) ^ 6 = -1)
    (c : ConnectedComponents ((𝓡∂ 2).boundary (ClosedBall 2)) → ℕ) (d : ClosedBall 2 → ℕ)
    (hc : ∀ b, c b = 1) (hd : d p = 1) (hd' : ∀ q ∈ P, q ≠ p → d q = 0) :
    OperatorSpace.mk o P A c d ∅ ≠ 0 := by
  -- the coordinate of the disc in which the marked point is the origin
  set Λ : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ :=
    (ClosedBall.planeEquiv.symm : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ).toContinuousLinearEquiv
    with hΛ
  have hΛn : ∀ v : EuclideanSpace ℝ (Fin 2), ‖Λ v‖ = ‖v‖ := fun v =>
    (ClosedBall.planeEquiv.symm : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ).norm_map v
  set c₀ : ℂ := Λ p.val with hc₀
  have hc₀n : ‖c₀‖ < 1 := by rw [hc₀, hΛn]; exact hp
  set χ : EuclideanSpace ℝ (Fin 2) → ℂ := fun v => Λ v - c₀ with hχ
  set ψ : ClosedBall 2 → ℂ := fun x => Λ x.val - c₀ with hψ
  have hχs : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℂ) ∞ χ :=
    (Λ.contDiff.sub contDiff_const).contMDiff
  have hψs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ ψ := hχs.comp ClosedBall.contMDiff_val
  have hψc : Continuous ψ := hψs.continuous
  have hψi : Injective ψ := fun x y h =>
    ClosedBall.ext (Λ.injective (sub_left_injective h))
  have hψ0 : ∀ x : ClosedBall 2, ψ x = 0 → x = p := fun x h =>
    ClosedBall.ext (Λ.injective (sub_eq_zero.1 h))
  have hψp : ψ p = 0 := sub_self _
  have hψn : ∀ x : ClosedBall 2, ‖ψ x + c₀‖ ≤ 1 := fun x => by
    rw [hψ, sub_add_cancel, hΛn]
    exact ClosedBall.norm_val_le x
  obtain ⟨o', ho'⟩ := exists_orientation_preserves_planeEquiv_symm_sub o c₀
  obtain ⟨G, hG, hper, hGinj, hlk, ⟨c₁, w₁, hw₁, hcore⟩, hj₀, hinj₀, ho₀, hdisjU⟩ :=
    exists_fatTube_embedding o'
  set j₀ : punctured ({0} : Set ℂ) × ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun q => G (Real.arctan q.2, fatCollar q.1) with hj₀def
  -- the punctured disc in the punctured plane
  have hpcl : p ∈ closure P := subset_closure hpP
  have hne : ∀ x : ClosedBall 2, x ≠ p → ψ x ≠ 0 := fun x hx h => hx (hψ0 x h)
  have hmem0 : ∀ x : ClosedBall 2, x ≠ p → ψ x ∈ punctured ({0} : Set ℂ) := fun x hx => by
    simpa [mem_punctured] using hne x hx
  have hvne : ∀ v : punctured P, (v : ClosedBall 2) ≠ p := fun v h => by
    have h' := v.2
    rw [mem_punctured, h] at h'
    exact h' hpcl
  set κ : punctured P → punctured ({0} : Set ℂ) :=
    fun v => ⟨ψ v.1, hmem0 v.1 (hvne v)⟩ with hκdef
  have hκ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ κ := by
    rw [← ContMDiff.subtypeVal_comp_iff]
    exact hψs.comp contMDiff_subtype_val
  have hκo : (o.restrictOpens (punctured P)).Preserves
      (o'.restrictOpens (punctured ({0} : Set ℂ))) κ :=
    Manifold.Orientation.preserves_restrictOpens_of_comp (j := ψ) (fun _ => rfl)
      (fun v => (hκ v).mdifferentiableAt (by simp))
      (fun x _ => (hψs x).mdifferentiableAt (by simp)) (fun x _ => ho' x)
  set ι : punctured P × ℝ → punctured ({0} : Set ℂ) × ℝ :=
    Prod.map κ id with hιdef
  have hι : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) ∞ ι :=
    hκ.prodMap contMDiff_id
  have hιo : (Skein.thickenedOrientation
      (o.restrictOpens (punctured P))).Preserves
      (Skein.thickenedOrientation (o'.restrictOpens (punctured ({0} : Set ℂ)))) ι :=
    Manifold.Orientation.Preserves.prodMap hκo
      (Manifold.Orientation.Preserves.id Manifold3.realLine)
      (hκ.mdifferentiable (by simp)) mdifferentiable_id
  set j : punctured P × ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun q => G (Real.arctan q.2, fatCollar (ψ q.1.1)) with hjdef
  have hjι : j = j₀ ∘ ι := rfl
  have hj : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ j := hj₀.comp hι
  have hκi : Injective κ := fun v v' h =>
    Subtype.ext (hψi (congrArg (fun r : punctured ({0} : Set ℂ) => (r : ℂ)) h))
  have hinj : Injective j := hinj₀.comp (hκi.prodMap injective_id)
  have ho : (Skein.thickenedOrientation
      (o.restrictOpens (punctured P))).Preserves
      (Manifold.Orientation.euclidean 3) j := by
    rw [hjι]
    exact fun q => (ho₀ _).comp (hιo q) ((hj₀ _).mdifferentiableAt (by simp))
      ((hι q).mdifferentiableAt (by simp))
  have hdisjU' : Disjoint (range j) (Skein.bandSet Skein.flatUnknotBand) :=
    hdisjU.mono_left (range_comp_subset_range ι j₀)
  -- the parameter
  have hA12 : A ^ 12 = 1 := by
    refine Units.ext ?_
    rw [Units.val_pow_eq_pow_val, show 12 = 6 * 2 from rfl, pow_mul, hA]
    norm_num
  have hab : (A : ℂ) * ((A⁻¹ : ℂˣ) : ℂ) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  -- the flat unknot, a framed link outside the image of the thickened punctured disc
  set U : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
    ⟨Skein.bandSet Skein.flatUnknotBand, 1, Skein.flatUnknotBand,
      Skein.isBandFamily_flatUnknotBand, rfl⟩ with hU
  have hUcoe : (U : Set (EuclideanSpace ℝ (Fin 3))) = Skein.bandSet Skein.flatUnknotBand := rfl
  have hdisj : Disjoint (range j) (U : Set (EuclideanSpace ℝ (Fin 3))) := hdisjU'
  set o₃ := Skein.thickenedOrientation (o.restrictOpens (punctured P))
    with ho₃
  set Φ : Skein.SkeinModule o₃ ℂ A →ₗ[ℂ] ℂ :=
    (Skein.linkingFunctional ℂ A hA12).comp
      (Skein.SkeinModule.unionRight o₃ (Manifold.Orientation.euclidean 3) ℂ A j U) with hΦ
  have hΦmk : ∀ L : Skein.FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (punctured P × ℝ),
      Φ (Skein.SkeinModule.mk o₃ ℂ A L) = Skein.linkingValue ℂ A 1 ((L.map j).union U) := by
    intro L
    rw [hΦ, LinearMap.comp_apply, Skein.SkeinModule.unionRight_mk hj hinj ho hdisj,
      Skein.linkingFunctional_mk]
  -- the tube map in the coordinates of the thickened plane
  set J : ℂ × ℝ → EuclideanSpace ℝ (Fin 3) := fun q => G (Real.arctan q.2, q.1) with hJ
  have hJc : Continuous J :=
    hG.continuous.comp ((Real.continuous_arctan.comp continuous_snd).prodMk continuous_fst)
  have hJi : Injective J := injective_arctan_of_periodic hGinj
  -- the image of a link, and of a cylinder over a subset of the disc
  set JS : ClosedBall 2 × ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun q => J (fatCollar (ψ q.1), q.2) with hJS
  have hcoe : ∀ L : Skein.FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (punctured P × ℝ),
      ((L.map j : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
        Set (EuclideanSpace ℝ (Fin 3))) = JS '' shadow L := by
    intro L
    rw [Skein.FramedLink.coe_map hj hinj ho L, shadow, image_image]
    rfl
  have hshp : ∀ (L : Skein.FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (punctured P × ℝ))
      (q : ClosedBall 2 × ℝ), q ∈ shadow L → q.1 ≠ p := by
    rintro L _ ⟨⟨v, t⟩, -, rfl⟩
    exact hvne v
  have hJSj₀ : ∀ (x : ClosedBall 2) (hx : x ≠ p) (t : ℝ),
      JS (x, t) = j₀ (⟨ψ x, hmem0 x hx⟩, t) := fun _ _ _ => rfl
  have hJSinj : ∀ (x x' : ClosedBall 2) (t t' : ℝ), x ≠ p → x' ≠ p →
      JS (x, t) = JS (x', t') → x = x' ∧ t = t' := by
    intro x x' t t' hx hx' h
    rw [hJSj₀ x hx, hJSj₀ x' hx'] at h
    have h' := hinj₀ h
    rw [Prod.mk.injEq, Subtype.mk.injEq] at h'
    exact ⟨hψi h'.1, h'.2⟩
  have himg : ∀ (W : Set (ClosedBall 2)) (T : Set ℝ),
      (fun q : ℂ × ℝ => J (fatCollar q.1, q.2)) '' ((ψ '' W) ×ˢ T) = JS '' (W ×ˢ T) := by
    intro W T
    ext x
    constructor
    · rintro ⟨⟨_, t⟩, ⟨⟨y, hy, rfl⟩, ht⟩, rfl⟩
      exact ⟨(y, t), ⟨hy, ht⟩, rfl⟩
    · rintro ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩
      exact ⟨(ψ y, t), ⟨⟨y, hy, rfl⟩, ht⟩, rfl⟩
  -- the edge of the flat unknot
  have hK := Skein.isBandFamily_flatUnknotBand.contDiff_edge_two_pi
  have hpK := Skein.isBandFamily_flatUnknotBand.periodic_edge_two_pi
  have hj₀K : ∀ q : punctured ({0} : Set ℂ) × ℝ, j₀ q ∈
      (range fun x : ℝ => Skein.flatUnknotBand 0 ((2 * Real.pi)⁻¹ * x, 1))ᶜ := by
    rintro q ⟨x, hx⟩
    refine Set.disjoint_left.1 hdisjU (mem_range_self q) ?_
    rw [← hx]
    exact ⟨0, (2 * Real.pi)⁻¹ * x, 1, by norm_num, rfl⟩
  have hζs : ∀ ζ : Circle, (ζ : ℂ) ∈ sphere (0 : ℂ) 1 := fun ζ =>
    mem_sphere_zero_iff_norm.2 (Circle.norm_coe ζ)
  -- the final computation with the scalar of the colour `1`
  have hfinal : ∀ L L' : Skein.FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (punctured P × ℝ),
      ((L'.map j).union U).numComponentsB = ((L.map j).union U).numComponentsB + 1 →
      ((L'.map j).union U).selfLinking = ((L.map j).union U).selfLinking + 2 →
      Φ (Skein.SkeinModule.mk o₃ ℂ A L' -
        peripheralValue (A : ℂ) 1 • Skein.SkeinModule.mk o₃ ℂ A L) = 0 := by
    intro L L' hn hs
    rw [map_sub, map_smul, hΦmk, hΦmk, Skein.linkingValue_of_selfLinking_add_two hA12 hn hs,
      peripheralValue, Units.val_inv_eq_inv_val, smul_eq_mul]
    have hinv : (A : ℂ) * (A : ℂ)⁻¹ = 1 := by rwa [Units.val_inv_eq_inv_val] at hab
    linear_combination (Skein.linkingValue ℂ A 1 ((L.map j).union U)) *
      ((-(A : ℂ) ^ 2 + (A : ℂ)⁻¹ ^ 4) * hA -
        ((A : ℂ) * (A : ℂ)⁻¹ + 1) *
          ((A : ℂ) ^ 4 + (A : ℂ) ^ 2 * ((A : ℂ) ^ 2 * (A : ℂ)⁻¹ ^ 2 + 1)) * hinv)
  -- the links of a relation, with the unknot
  have hX₀ : ∀ L : Skein.FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (punctured P × ℝ),
      (((L.map j).union U : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
        Set (EuclideanSpace ℝ (Fin 3))) =
        ((L.map j : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
          Set (EuclideanSpace ℝ (Fin 3))) ∪ Skein.bandSet Skein.flatUnknotBand := by
    intro L
    rw [Skein.FramedLink.coe_map_union hj hinj ho L hdisj,
      Skein.FramedLink.coe_map hj hinj ho L, hUcoe]
  have hYu : ∀ L : Skein.FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (punctured P × ℝ),
      Disjoint ((L.map j : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
        Set (EuclideanSpace ℝ (Fin 3))) (Skein.bandSet Skein.flatUnknotBand) := by
    intro L
    rw [Skein.FramedLink.coe_map hj hinj ho L]
    exact hdisjU'.mono_left (image_subset_range _ _)
  have hX₁ : ∀ (L L' : Skein.FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (punctured P × ℝ)) (W : Set (ClosedBall 2)),
      shadow L' = shadow L ∪ W ×ˢ Icc (-1) 1 →
      (((L'.map j).union U : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
        Set (EuclideanSpace ℝ (Fin 3))) =
        (((L.map j).union U : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
          Set (EuclideanSpace ℝ (Fin 3))) ∪ JS '' (W ×ˢ Icc (-1) 1) := by
    intro L L' W hL'
    rw [hX₀, hX₀, hcoe, hcoe, hL', image_union, union_right_comm]
  rw [Ne, OperatorSpace.mk_eq_zero_iff]
  intro hmem
  have hle : relations o₃ A c d ≤ LinearMap.ker Φ := by
    unfold relations
    refine sup_le (fun x hx => ?_) (Submodule.span_le.mpr ?_)
    · rw [LinearMap.mem_ker, hΦ, LinearMap.comp_apply,
        mem_radical_iff.mp hx j U hj hinj ho hdisj, map_zero]
    rintro x (⟨L, L', e, he0, hec, hei, hcl, hL, hL', rfl⟩ |
      ⟨L, L', e, b, hec, hei, heb, hcl, hL, hL', rfl⟩)
    · rw [SetLike.mem_coe, LinearMap.mem_ker]
      by_cases he0p : e 0 = p
      swap
      · -- a marked point of colour `0`: the solid cylinder over the disc, beside the unknot
        rw [hd' _ he0 he0p]
        have hez : ∀ z ∈ closedBall (0 : ℂ) 1, e z ≠ p := by
          intro z hz h
          have hmemp : p ∈ e '' closedBall 0 1 ∩ closure P := ⟨⟨z, hz, h⟩, hpcl⟩
          rw [hcl] at hmemp
          exact he0p (mem_singleton_iff.1 hmemp).symm
        set Ψ : ℂ × ℝ → EuclideanSpace ℝ (Fin 3) := fun q => JS (e q.1, q.2) with hΨ
        have hΨc : ContinuousOn Ψ Skein.solidCylinder := by
          refine hJc.comp_continuousOn (ContinuousOn.prodMk ?_ continuousOn_snd)
          refine continuousOn_fatCollar.comp
            (hψc.comp_continuousOn (hec.comp continuousOn_fst fun q hq => hq.1)) ?_
          intro q hq
          exact hne _ (hez q.1 hq.1)
        have hΨi : InjOn Ψ Skein.solidCylinder := by
          rintro ⟨z, t⟩ ⟨hz, -⟩ ⟨z', t'⟩ ⟨hz', -⟩ h
          obtain ⟨h1, h2⟩ := hJSinj _ _ _ _ (hez z hz) (hez z' hz') h
          exact Prod.ext (hei hz hz' h1) h2
        have himgΨ : ∀ (V : Set ℂ) (T : Set ℝ), Ψ '' (V ×ˢ T) = JS '' ((e '' V) ×ˢ T) := by
          intro V T
          ext x
          constructor
          · rintro ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩
            exact ⟨(e z, t), ⟨⟨z, hz, rfl⟩, ht⟩, rfl⟩
          · rintro ⟨⟨_, t⟩, ⟨⟨z, hz, rfl⟩, ht⟩, rfl⟩
            exact ⟨(z, t), ⟨hz, ht⟩, rfl⟩
        have hdisjΨ : Disjoint (Ψ '' Skein.solidCylinder)
            (((L.map j).union U : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
              Set (EuclideanSpace ℝ (Fin 3))) := by
          rw [hX₀, hcoe, Skein.solidCylinder, himgΨ, disjoint_union_right]
          constructor
          · rw [Set.disjoint_left]
            rintro x ⟨⟨_, t⟩, ⟨⟨z, hz, rfl⟩, -⟩, rfl⟩ ⟨⟨y, τ⟩, hy, h⟩
            obtain ⟨h1, -⟩ := hJSinj _ _ _ _ (hshp L _ hy) (hez z hz) h
            exact Set.disjoint_left.1 hL hy ⟨⟨z, hz, h1.symm⟩, mem_univ _⟩
          · refine hdisjU.mono_left ?_
            rintro x ⟨⟨_, t⟩, ⟨⟨z, hz, rfl⟩, -⟩, rfl⟩
            exact ⟨(⟨ψ (e z), hmem0 _ (hez z hz)⟩, t), rfl⟩
        have hunion := hX₁ L L' _ hL'
        rw [← himgΨ] at hunion
        obtain ⟨hn, hs⟩ :=
          Skein.FramedLink.numComponents_selfLinking_cylinderUnion hΨc hΨi hdisjΨ hunion
        rw [map_sub, map_smul, hΦmk, hΦmk, Skein.linkingValue_trivialUnion 1 hn hs,
          peripheralValue, Units.val_inv_eq_inv_val, smul_eq_mul]
        ring
      -- the marked point `p`: the solid cylinder over the disc, filled across the hole
      rw [he0p, hd]
      set e' : ℂ → ℂ := fun z => ψ (e z) with he'
      have he0' : e' 0 = 0 := by
        change ψ (e 0) = 0
        rw [he0p]
        exact hψp
      have hec' : ContinuousOn e' (closedBall 0 1) := hψc.comp_continuousOn hec
      have hei' : InjOn e' (closedBall 0 1) := fun z hz z' hz' h => hei hz hz' (hψi h)
      obtain ⟨η, hη, hsub⟩ := exists_closedBall_subset_image_ball hec' hei'
      rw [he0'] at hsub
      set Ψ : ℂ × ℝ → EuclideanSpace ℝ (Fin 3) :=
        fun q => J (fatCollarFill η (e' q.1), q.2) with hΨ
      have hcyl : Skein.solidCylinder ⊆ closedBall (0 : ℂ) 1 ×ˢ (univ : Set ℝ) :=
        prod_mono subset_rfl (subset_univ _)
      have hΨc : ContinuousOn Ψ Skein.solidCylinder :=
        (continuousOn_fatCollarFill_cylinder hJc hec' hη).mono hcyl
      have hΨi : InjOn Ψ Skein.solidCylinder :=
        (injOn_fatCollarFill_cylinder hJi hei' hη).mono hcyl
      have hsideeq : Ψ '' (sphere (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1) =
          JS '' ((e '' sphere (0 : ℂ) 1) ×ˢ Icc (-1) 1) := by
        rw [← himg, ← image_comp]
        exact image_sphere_fatCollarFill_cylinder hei' hsub _
      -- the image of the link misses the solid cylinder
      have hmiss : Disjoint (Ψ '' (closedBall (0 : ℂ) 1 ×ˢ (univ : Set ℝ)))
          ((L.map j : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
            Set (EuclideanSpace ℝ (Fin 3))) := by
        rw [hcoe, Set.disjoint_right]
        rintro x ⟨⟨y, t⟩, hq, rfl⟩
        refine fatCollar_notMem_image_fatCollarFill_cylinder hJi hη hsub (fun hz => ?_) t
        obtain ⟨z, hz, hzy⟩ := hz
        exact Set.disjoint_left.1 hL hq ⟨⟨z, hz, hψi hzy⟩, mem_univ _⟩
      -- the side of the cylinder lies in the image of the thickened punctured plane
      have hsiderange : Ψ '' (sphere (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1) ⊆ range j₀ := by
        rintro x ⟨⟨ζ, t⟩, ⟨hζ, -⟩, rfl⟩
        have hne' : e' ζ ≠ 0 := by
          intro h0
          have := hei' (sphere_subset_closedBall hζ) (mem_closedBall_self zero_le_one)
            (h0.trans he0'.symm)
          rw [this, mem_sphere_zero_iff_norm, norm_zero] at hζ
          exact zero_ne_one hζ
        refine ⟨(⟨e' ζ, by simpa [mem_punctured] using hne'⟩, t), ?_⟩
        change J (fatCollar (e' ζ), t) = J (fatCollarFill η (e' ζ), t)
        rw [fatCollarFill_of_mem_sphere hei' hsub hζ]
      -- the loop at height `1` on the side of the cylinder, in the complement of the edge
      have hloop : ∀ ζ : Circle, Ψ ((ζ : ℂ), 1) ∉
          range fun x : ℝ => Skein.flatUnknotBand 0 ((2 * Real.pi)⁻¹ * x, 1) := by
        intro ζ
        obtain ⟨q, hq⟩ := hsiderange ⟨((ζ : ℂ), 1), ⟨hζs ζ, by constructor <;> norm_num⟩, rfl⟩
        rw [← hq]
        exact hj₀K q
      have hΨloop : Continuous fun ζ : Circle => Ψ ((ζ : ℂ), 1) := by
        have hc1 : Continuous fun ζ : Circle => (((ζ : ℂ), (1 : ℝ)) : ℂ × ℝ) := by fun_prop
        exact continuousOn_univ.1 (((continuousOn_fatCollarFill_cylinder hJc hec' hη).comp
          hc1.continuousOn) fun ζ _ => ⟨sphere_subset_closedBall (hζs ζ), mem_univ _⟩)
      set ℓ : C(Circle, ↥(range fun x : ℝ =>
          Skein.flatUnknotBand 0 ((2 * Real.pi)⁻¹ * x, 1))ᶜ) :=
        ⟨fun ζ => ⟨Ψ ((ζ : ℂ), 1), hloop ζ⟩, hΨloop.subtype_mk _⟩ with hℓ
      have hval := loopLinking_fatTube_disc hK hpK hG hper hGinj hlk hw₁ hcore he0' hec' hei' ℓ
        fun ζ => by
          change J (fatCollarFill η (e' (ζ : ℂ)), 1) = _
          rw [fatCollarFill_of_mem_sphere hei' hsub (hζs ζ)]
      have hodd : Odd (Knot.loopLinking hK hpK ℓ) := by
        rcases hval with h | h <;> rw [h]
        · exact odd_one
        · exact Odd.neg odd_one
      have hin : Disjoint (Ψ '' (ball (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1))
          ((L.map j : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
            Set (EuclideanSpace ℝ (Fin 3))) :=
        hmiss.mono_left (image_mono (prod_mono ball_subset_closedBall (subset_univ _)))
      have hside : Disjoint (Ψ '' (sphere (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1))
          (((L.map j).union U : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
            Set (EuclideanSpace ℝ (Fin 3))) := by
        rw [hX₀, disjoint_union_right]
        exact ⟨hmiss.mono_left (image_mono (prod_mono sphere_subset_closedBall (subset_univ _))),
          hdisjU.mono_left hsiderange⟩
      obtain ⟨hn, hs⟩ := Skein.FramedLink.numComponents_selfLinking_piercedCylinderUnion
        hΨc hΨi Skein.isBandFamily_flatUnknotBand (hX₀ L) (hYu L) hin hside
        (hsideeq ▸ hX₁ L L' _ hL') ℓ (fun ζ => rfl) hodd
      exact hfinal L L' hn hs
    · -- the boundary: the solid cylinder outside the collar, filled across the hole
      rw [SetLike.mem_coe, LinearMap.mem_ker, hc b]
      have hlevel : ∀ (u : Circle) (s : ℝ), s ∈ Icc (0 : ℝ) 1 →
          ((u, s) : Circle × ℝ) ∈ (univ : Set Circle) ×ˢ Icc (0 : ℝ) 1 := fun u s hs =>
        ⟨mem_univ u, hs⟩
      have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
      have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      -- the collar misses the marked point
      have hep : ∀ (u : Circle) (s : ℝ), s ∈ Icc (0 : ℝ) 1 → e (u, s) ≠ p := by
        intro u s hs h
        refine Set.disjoint_left.1 hcl ⟨(u, s), hlevel u s hs, rfl⟩ ?_
        rw [h]
        exact hpcl
      -- a height above the link
      obtain ⟨H, hH, hHL⟩ : ∃ H : ℝ, 1 < H ∧ ∀ q ∈ shadow L, q.2 < H := by
        have hcomp : IsCompact (Prod.snd '' shadow L) :=
          ((L.isCompact_coe.image (continuous_subtype_val.prodMap continuous_id)).image
            continuous_snd)
        obtain ⟨M, hM⟩ := hcomp.bddAbove
        refine ⟨max M 1 + 1, by linarith [le_max_right M 1], fun q hq => ?_⟩
        have := hM ⟨q, hq, rfl⟩
        linarith [le_max_left M 1]
      -- a radius below the distances of the link and of the inner circle to the marked point
      obtain ⟨η, hη, hηL, hηe⟩ : ∃ η : ℝ, 0 < η ∧ (∀ q ∈ shadow L, η ≤ ‖ψ q.1‖) ∧
          ∀ u : Circle, η ≤ ‖ψ (e (u, 1))‖ := by
        set T : Set ℂ := (fun q : ClosedBall 2 × ℝ => ψ q.1) '' shadow L ∪
          range (fun u : Circle => ψ (e (u, 1))) with hT
        have hTc : IsCompact T := by
          refine ((L.isCompact_coe.image (continuous_subtype_val.prodMap continuous_id)).image
            (hψc.comp continuous_fst)).union (isCompact_range ?_)
          exact hψc.comp (hec.comp_continuous (continuous_id.prodMk continuous_const)
            fun u => hlevel u 1 h1I)
        have hT0 : (0 : ℂ) ∉ T := by
          rintro (⟨q, hq, h0⟩ | ⟨u, h0⟩)
          · exact hshp L q hq (hψ0 _ h0)
          · exact hep u 1 h1I (hψ0 _ h0)
        have hTne : T.Nonempty := ⟨_, Or.inr ⟨1, rfl⟩⟩
        refine ⟨Metric.infDist 0 T, (hTc.isClosed.notMem_iff_infDist_pos hTne).1 hT0,
          fun q hq => ?_, fun u => ?_⟩
        · have h := Metric.infDist_le_dist_of_mem (x := (0 : ℂ))
            (show ψ q.1 ∈ T from Or.inl ⟨q, hq, rfl⟩)
          rwa [dist_zero_left] at h
        · have h := Metric.infDist_le_dist_of_mem (x := (0 : ℂ))
            (show ψ (e (u, 1)) ∈ T from Or.inr ⟨u, rfl⟩)
          rwa [dist_zero_left] at h
      -- the collar, seen in the plane
      set ε : Circle × ℝ → ℂ := fun q => Λ (e q).val with hε
      have hεψ : ∀ q : Circle × ℝ, ε q - c₀ = ψ (e q) := fun _ => rfl
      have hεc : ContinuousOn ε (univ ×ˢ Icc (0 : ℝ) 1) :=
        (Λ.continuous.comp ClosedBall.continuous_val).comp_continuousOn hec
      have hεi : InjOn ε (univ ×ˢ Icc (0 : ℝ) 1) := fun q hq q' hq' h =>
        hei hq hq' (ClosedBall.ext (Λ.injective h))
      have hεn : ∀ u s, s ∈ Icc (0 : ℝ) 1 → ‖ε (u, s)‖ ≤ 1 := fun u s _ => by
        rw [hε, hΛn]
        exact ClosedBall.norm_val_le _
      have hεb : ∀ u, ‖ε (u, 0)‖ = 1 := by
        intro u
        have hmemb : e (u, 0) ∈ (𝓡∂ 2).boundary (ClosedBall 2) := by
          rw [← val_image_mk_preimage_boundary_disc b, ← heb]
          exact ⟨(u, 0), ⟨mem_univ _, rfl⟩, rfl⟩
        rw [ClosedBall.boundary_eq] at hmemb
        rw [hε, hΛn]
        exact hmemb
      -- the filled tube map, and the solid cylinder
      set J' : ℂ × ℝ → EuclideanSpace ℝ (Fin 3) :=
        fun q => J (fatCollarFill η (q.1 - c₀), q.2) with hJ'
      have hJ'c : Continuous J' :=
        hJc.comp (((continuous_fatCollarFill hη).comp (continuous_fst.sub continuous_const)).prodMk
          continuous_snd)
      have hJ'i : Injective J' := by
        rintro ⟨w, t⟩ ⟨w', t'⟩ h
        have h' := hJi h
        rw [Prod.mk.injEq] at h'
        exact Prod.ext (sub_left_injective (injective_fatCollarFill hη h'.1)) h'.2
      have hJ'JS : ∀ (x : ClosedBall 2) (t : ℝ), η ≤ ‖ψ x‖ → J' (Λ x.val, t) = JS (x, t) := by
        intro x t hx
        change J (fatCollarFill η (ψ x), t) = J (fatCollar (ψ x), t)
        rw [fatCollarFill_of_le hx]
      set Ψ : ℂ × ℝ → EuclideanSpace ℝ (Fin 3) := J' ∘ Skein.outerCylinder ε H with hΨ
      have hΨc : ContinuousOn Ψ Skein.solidCylinder :=
        hJ'c.comp_continuousOn (Skein.continuousOn_outerCylinder hεc hεn H)
      have hΨi : InjOn Ψ Skein.solidCylinder :=
        hJ'i.comp_injOn (Skein.injOn_outerCylinder hεi hεn hεb hH)
      have hΨside : ∀ (z : ℂ) (t : ℝ), ‖z‖ = 1 → Ψ (z, t) = JS (e (Jordan.dir z, 1), t) := by
        intro z t hz
        rw [hΨ, Function.comp_apply, Skein.outerCylinder_of_norm_eq_one ε H hz]
        exact hJ'JS _ t (hηe _)
      have hdir : ∀ u : Circle, Jordan.dir (u : ℂ) = u := by
        intro u
        apply Circle.ext
        rw [Jordan.coe_dir (Circle.coe_ne_zero u), Circle.norm_coe]
        simp
      have hsideeq : Ψ '' (sphere (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1) =
          JS '' ((e '' (univ ×ˢ {1})) ×ˢ Icc (-1) 1) := by
        ext x
        constructor
        · rintro ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩
          exact ⟨(e (Jordan.dir z, 1), t), ⟨⟨(Jordan.dir z, 1), ⟨mem_univ _, rfl⟩, rfl⟩, ht⟩,
            (hΨside z t (mem_sphere_zero_iff_norm.1 hz)).symm⟩
        · rintro ⟨⟨y, t⟩, ⟨⟨⟨u, s⟩, ⟨-, hs⟩, rfl⟩, ht⟩, rfl⟩
          have hs1 : s = 1 := hs
          subst hs1
          refine ⟨((u : ℂ), t), ⟨hζs u, ht⟩, ?_⟩
          rw [hΨside _ t (Circle.norm_coe u), hdir]
      -- the image of the link misses the solid cylinder
      have hmiss : Disjoint (Ψ '' Skein.solidCylinder)
          ((L.map j : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
            Set (EuclideanSpace ℝ (Fin 3))) := by
        rw [hcoe, Set.disjoint_left]
        rintro _ ⟨q', hq', rfl⟩ ⟨⟨y, τ⟩, hy, hyq⟩
        have hη1 : η ≤ ‖ψ y‖ := hηL (y, τ) hy
        have hq1 : J' (Λ y.val, τ) = JS (y, τ) := hJ'JS y τ hη1
        have hyq' : J' (Λ y.val, τ) = J' (Skein.outerCylinder ε H q') := hq1.trans hyq
        have h0 := hJ'i hyq'
        have h1 : Λ y.val = (Skein.outerCylinder ε H q').1 := congrArg Prod.fst h0
        have h2 : τ = (Skein.outerCylinder ε H q').2 := congrArg Prod.snd h0
        rcases Skein.outerCylinder_mem_or ε hεb H hq' with ⟨u, s, hs, h3⟩ | h3 | h3
        · have hye : y = e (u, s) := ClosedBall.ext (Λ.injective (h1.trans h3))
          exact Set.disjoint_left.1 hL hy ⟨⟨(u, s), hlevel u s hs, hye.symm⟩, mem_univ _⟩
        · rw [← h1, hΛn] at h3
          linarith [ClosedBall.norm_val_le y]
        · rw [← h2] at h3
          linarith [hHL _ hy]
      -- the side of the cylinder lies in the image of the thickened punctured plane
      have hsiderange : Ψ '' (sphere (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1) ⊆ range j₀ := by
        rintro x ⟨⟨z, t⟩, ⟨hz, -⟩, rfl⟩
        rw [hΨside z t (mem_sphere_zero_iff_norm.1 hz), hJSj₀ _ (hep _ 1 h1I)]
        exact mem_range_self _
      -- the loop at height `1` on the side of the cylinder, in the complement of the edge
      have hcirc : ∀ (u : Circle) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1),
          JS (e (u, s), 1) = j₀ (⟨ψ (e (u, s)), hmem0 _ (hep u s hs)⟩, 1) := fun _ _ _ => rfl
      set ℓ : C(Circle, ↥(range fun x : ℝ =>
          Skein.flatUnknotBand 0 ((2 * Real.pi)⁻¹ * x, 1))ᶜ) :=
        ⟨fun ζ => ⟨Ψ ((ζ : ℂ), 1), by
          rw [hΨside _ 1 (Circle.norm_coe ζ), hdir, hcirc ζ 1 h1I]
          exact hj₀K _⟩, by
          refine Continuous.subtype_mk ?_ _
          have hc1 : Continuous fun ζ : Circle => (((ζ : ℂ), (1 : ℝ)) : ℂ × ℝ) := by fun_prop
          exact continuousOn_univ.1 ((hΨc.comp hc1.continuousOn) fun ζ _ =>
            ⟨sphere_subset_closedBall (hζs ζ), by constructor <;> norm_num⟩)⟩ with hℓ
      -- the boundary circle, a circle around the hole
      set e₁ : ℂ → ℂ := fun z => z - (‖z‖ : ℂ) * c₀ with he₁
      have he₁0 : e₁ 0 = 0 := by simp [he₁]
      have he₁c : ContinuousOn e₁ (closedBall 0 1) :=
        (continuous_id.sub ((Complex.continuous_ofReal.comp continuous_norm).mul
          continuous_const)).continuousOn
      have he₁i : InjOn e₁ (closedBall 0 1) := (injective_sub_norm_mul hc₀n).injOn
      have he₁ne : ∀ ζ : Circle, e₁ (ζ : ℂ) ≠ 0 := by
        intro ζ h0
        have h := injective_sub_norm_mul hc₀n (h0.trans he₁0.symm)
        exact Circle.coe_ne_zero ζ h
      have he₁mem : ∀ ζ : Circle, e₁ (ζ : ℂ) ∈ punctured ({0} : Set ℂ) := fun ζ => by
        simpa [mem_punctured] using he₁ne ζ
      have he₁cc : Continuous fun ζ : Circle =>
          ((⟨e₁ (ζ : ℂ), he₁mem ζ⟩ : punctured ({0} : Set ℂ)), (1 : ℝ)) :=
        ((he₁c.comp_continuous continuous_subtype_val
          fun ζ => sphere_subset_closedBall (hζs ζ)).subtype_mk _).prodMk continuous_const
      set ℓ₀ : C(Circle, ↥(range fun x : ℝ =>
          Skein.flatUnknotBand 0 ((2 * Real.pi)⁻¹ * x, 1))ᶜ) :=
        ⟨fun ζ => ⟨j₀ (⟨e₁ (ζ : ℂ), he₁mem ζ⟩, 1), hj₀K _⟩,
          (hj₀.continuous.comp he₁cc).subtype_mk _⟩ with hℓ₀
      have hval := loopLinking_fatTube_disc hK hpK hG hper hGinj hlk hw₁ hcore he₁0 he₁c he₁i ℓ₀
        fun ζ => rfl
      -- the outer circle of the collar runs once around the boundary circle
      set θ : Circle → Circle := fun ζ => ⟨ε (ζ, 0), mem_sphere_zero_iff_norm.2 (hεb ζ)⟩
        with hθ
      have hθc : Continuous θ :=
        (hεc.comp_continuous (continuous_id.prodMk continuous_const)
          fun ζ => hlevel ζ 0 h0I).subtype_mk _
      have hθi : Injective θ := by
        intro ζ ζ' h
        have h1 : ε (ζ, 0) = ε (ζ', 0) := congrArg (fun r : Circle => (r : ℂ)) h
        have h2 := hεi (hlevel ζ 0 h0I) (hlevel ζ' 0 h0I) h1
        rw [Prod.mk.injEq] at h2
        exact h2.1
      have hhom : ℓ.Homotopic (ℓ₀.comp ⟨θ, hθc⟩) := by
        have hmemI : ∀ a : unitInterval × Circle, 1 - (a.1 : ℝ) ∈ Icc (0 : ℝ) 1 :=
          fun a => ⟨sub_nonneg.2 a.1.2.2, sub_le_self _ a.1.2.1⟩
        have hc1 : Continuous fun a : unitInterval × Circle => 1 - (a.1 : ℝ) :=
          continuous_const.sub (continuous_subtype_val.comp continuous_fst)
        have hcc : Continuous fun a : unitInterval × Circle =>
            ((⟨ψ (e (a.2, 1 - (a.1 : ℝ))), hmem0 _ (hep a.2 _ (hmemI a))⟩ :
              punctured ({0} : Set ℂ)), (1 : ℝ)) :=
          ((hψc.comp (hec.comp_continuous (continuous_snd.prodMk hc1)
            fun a => hlevel a.2 _ (hmemI a))).subtype_mk _).prodMk continuous_const
        refine ⟨{ toContinuousMap := ⟨fun a : unitInterval × Circle =>
            ⟨j₀ (⟨ψ (e (a.2, 1 - (a.1 : ℝ))), hmem0 _ (hep a.2 _ (hmemI a))⟩, 1), hj₀K _⟩,
              (hj₀.continuous.comp hcc).subtype_mk _⟩
                  map_zero_left := fun ζ => ?_
                  map_one_left := fun ζ => ?_ }⟩
        · apply Subtype.ext
          change j₀ (⟨ψ (e (ζ, 1 - ((0 : unitInterval) : ℝ))), _⟩, 1) = Ψ ((ζ : ℂ), 1)
          rw [hΨside _ 1 (Circle.norm_coe ζ), hdir, hcirc ζ 1 h1I]
          congr 3
          rw [Set.Icc.coe_zero, sub_zero]
        · apply Subtype.ext
          change j₀ (⟨ψ (e (ζ, 1 - ((1 : unitInterval) : ℝ))), _⟩, 1) =
            j₀ (⟨e₁ ((θ ζ : Circle) : ℂ), _⟩, 1)
          congr 3
          rw [Set.Icc.coe_one, sub_self]
          change ε (ζ, 0) - c₀ = ε (ζ, 0) - (‖ε (ζ, 0)‖ : ℂ) * c₀
          rw [hεb ζ, Complex.ofReal_one, one_mul]
      have hodd : Odd (Knot.loopLinking hK hpK ℓ) := by
        rw [Knot.loopLinking_eq_of_homotopic _ _ hhom, Knot.loopLinking_comp]
        refine Odd.mul ?_ ?_
        · rcases hval with h | h <;> rw [h]
          · exact odd_one
          · exact Odd.neg odd_one
        · rcases Circle.degree_eq_one_or_neg_one_of_injective ⟨θ, hθc⟩ hθi with h | h <;> rw [h]
          · exact odd_one
          · exact Odd.neg odd_one
      have hin : Disjoint (Ψ '' (ball (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1))
          ((L.map j : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
            Set (EuclideanSpace ℝ (Fin 3))) :=
        hmiss.mono_left (image_mono (prod_mono ball_subset_closedBall subset_rfl))
      have hside : Disjoint (Ψ '' (sphere (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1))
          (((L.map j).union U : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
            Set (EuclideanSpace ℝ (Fin 3))) := by
        rw [hX₀, disjoint_union_right]
        exact ⟨hmiss.mono_left (image_mono (prod_mono sphere_subset_closedBall subset_rfl)),
          hdisjU.mono_left hsiderange⟩
      obtain ⟨hn, hs⟩ := Skein.FramedLink.numComponents_selfLinking_piercedCylinderUnion
        hΨc hΨi Skein.isBandFamily_flatUnknotBand (hX₀ L) (hYu L) hin hside
        (hsideeq ▸ hX₁ L L' _ hL') ℓ (fun ζ => rfl) hodd
      exact hfinal L L' hn hs
  have h1 := hle hmem
  rw [LinearMap.mem_ker, hΦmk, Skein.linkingValue] at h1
  have hδ : -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2 ≠ 0 := by
    intro h0
    have h4 : (A : ℂ) ^ 4 = -1 := by
      linear_combination (-(A : ℂ) ^ 2) * h0 +
        (-(A : ℂ) * ((A⁻¹ : ℂˣ) : ℂ) - 1) * hab
    have h12 : (A : ℂ) ^ 12 = 1 := by
      rw [show 12 = 6 * 2 from rfl, pow_mul, hA]
      norm_num
    rw [show 12 = 4 * 3 from rfl, pow_mul, h4] at h12
    norm_num at h12
  exact mul_ne_zero (pow_ne_zero _ hδ) (pow_ne_zero _ (Units.ne_zero _)) h1

/-- **The closed disc with a boundary and one marked point of colour `1`.**  Let `A ^ 6 = -1`.
On the closed unit disc whose boundary circle has the colour `1`, with the single marked point
`p` of colour `1` in the open disc, the class of the empty link in the operator space is not
zero. -/
theorem OperatorSpace.mk_empty_ne_zero_disc_of_colour_one
    (o : Manifold.Orientation (𝓡∂ 2) (ClosedBall 2)) {p : ClosedBall 2} (hp : ‖p.val‖ < 1)
    {A : ℂˣ} (hA : (A : ℂ) ^ 6 = -1)
    (c : ConnectedComponents ((𝓡∂ 2).boundary (ClosedBall 2)) → ℕ) (d : ClosedBall 2 → ℕ)
    (hc : ∀ b, c b = 1) (hd : d p = 1) :
    OperatorSpace.mk o {p} A c d ∅ ≠ 0 :=
  OperatorSpace.mk_empty_ne_zero_disc_of_colour_one_zero o (mem_singleton p) hp hA c d hc hd
    fun _ hq hne => absurd (mem_singleton_iff.1 hq) hne

end QuantumRep
