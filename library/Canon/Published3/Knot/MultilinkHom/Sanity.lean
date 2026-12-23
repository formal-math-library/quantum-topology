/-
Tests for the homomorphism of a multilink.
-/
import Canon.Knot.PairLinkingNumber.Sanity
import Canon.Knot.Standard
import Canon.Lemmas.Knot.SatelliteFramedTube
import Canon.Lemmas.Knot.StereographicOrientation
import Canon.Lemmas.Links2.Homology.Hurewicz
import Canon.Lemmas.Links3.Knot.MultilinkClass
import Canon.Published3.Knot.MultilinkClass
import Canon.Published3.Knot.MultilinkHom

/-!
# Tests for the homomorphism of a multilink

On the class of a smooth loop the homomorphism is the weighted sum of linking numbers.  A component
with the multiplicity `1` counts alone when the other multiplicities vanish, and reversing the link
has the same effect as changing the signs of the multiplicities.  A loop which links the unknot once
is sent to its multiplicity.  The homomorphism factors over the first homology of the complement,
by a homomorphism that is a class of the multilink in the sense of `Published3.IsMultilinkClass`.
-/

namespace Published3.MultilinkHomSanity

open scoped Manifold ContDiff unitInterval

variable {n : ℕ} (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)

/-- The value on a smooth loop. -/
theorem multilinkHom_loop (m : Fin n → ℤ) {x : L.complement} {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {ℓ : Path x x} (hγ : ContDiff ℝ ∞ γ) (hp : Function.Periodic γ (2 * Real.pi))
    (hℓ : ∀ s : I, (ℓ s : EuclideanSpace ℝ (Fin 3)) = γ (2 * Real.pi * s)) :
    (multilinkHom L m x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ))).toAdd =
      ∑ i, m i * Knot.lk (L i) γ := by
  have h := (existsUnique_isLinkingHom L x).choose_spec.1 γ ℓ hγ hp hℓ
  have h' : linkingHom L x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ)) =
    Multiplicative.ofAdd fun i => Knot.lk (L i) γ := h
  simp [multilinkHom, h', AddMonoidHom.finsetSum_apply, mul_comm]

/-- With the multiplicity `1` for one component and `0` for the others, the homomorphism is the
linking number with that component. -/
theorem multilinkHom_single (i : Fin n) (x : L.complement) :
    multilinkHom L (Pi.single i 1) x = componentLinkingHom L i x := by
  ext g
  simp [multilinkHom, componentLinkingHom, Pi.single_apply]

/-- A smooth closed curve which traces a loop of the complement does not meet the link. -/
theorem ne_of_loop {x : L.complement} {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {ℓ : Path x x}
    (hp : Function.Periodic γ (2 * Real.pi))
    (hℓ : ∀ s : I, (ℓ s : EuclideanSpace ℝ (Fin 3)) = γ (2 * Real.pi * s)) (i : Fin n) (s t : ℝ) :
    L i s ≠ γ t := by
  obtain ⟨u, ⟨h0, h1⟩, hu⟩ := hp.exists_mem_Ico₀ Real.two_pi_pos t
  have h := (ℓ ⟨u / (2 * Real.pi), div_nonneg h0 Real.two_pi_pos.le,
    (div_le_one Real.two_pi_pos).2 h1.le⟩).2
  rw [hℓ, show 2 * Real.pi * (u / (2 * Real.pi)) = u by field_simp, ← hu] at h
  exact (L.mem_complement (γ t)).1 h i s

/-- Reversing the components of a link changes the homomorphism as changing the signs of their
multiplicities does. -/
theorem multilinkHom_reverse (m : Fin n → ℤ) {x : L.complement} {x' : L.reverse.complement}
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {ℓ : Path x x} {ℓ' : Path x' x'} (hγ : ContDiff ℝ ∞ γ)
    (hp : Function.Periodic γ (2 * Real.pi))
    (hℓ : ∀ s : I, (ℓ s : EuclideanSpace ℝ (Fin 3)) = γ (2 * Real.pi * s))
    (hℓ' : ∀ s : I, (ℓ' s : EuclideanSpace ℝ (Fin 3)) = γ (2 * Real.pi * s)) :
    multilinkHom L.reverse m x' (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ')) =
      multilinkHom L (-m) x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ)) := by
  refine Multiplicative.toAdd.injective ?_
  rw [multilinkHom_loop _ _ hγ hp hℓ', multilinkHom_loop _ _ hγ hp hℓ]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : Knot.lk (L.reverse i) γ = -Knot.lk (L i) γ :=
    Knot.LkSanity.lk_comp_neg_left ((L.contDiff i).of_le ENat.LEInfty.out)
      (hγ.of_le ENat.LEInfty.out) (L.periodic i) hp (ne_of_loop L hp hℓ i)
  rw [h, Pi.neg_apply, mul_neg, neg_mul]

/-- Some loop in the complement of the unknot is sent to the multiplicity of the unknot. -/
theorem exists_meridian_unknot : ∃ (x : Knot.unknot.complement)
    (g : FundamentalGroup Knot.unknot.complement x),
      ∀ m : ℤ, multilinkHom Knot.unknot (fun _ => m) x g = Multiplicative.ofAdd m := by
  let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => !₂[1 + Real.cos t, 0, -Real.sin t]
  have hγ : ContDiff ℝ ∞ γ := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i <;> simp [γ] <;> fun_prop
  have hp : Function.Periodic γ (2 * Real.pi) := fun t => by simp [γ]
  have hc : ∀ t, γ t ∈ Knot.unknot.complement := fun t => by
    rw [Knot.unknot.mem_complement]
    intro i s h
    have h' : γ t = Knot.hopfCurve 1 (-t) := by simp [Knot.hopfCurve, γ]
    have h₀ : Knot.hopfCurve 0 s = Knot.hopfCurve 1 (-t) := Knot.hopfCurve_zero ▸ h.trans h'
    exact absurd (Knot.hopfCurve_injective h₀).1 (by decide)
  let ℓ : Path (⟨γ 0, hc 0⟩ : Knot.unknot.complement) ⟨γ 0, hc 0⟩ :=
    { toFun := fun s => ⟨γ (2 * Real.pi * s), hc _⟩
      continuous_toFun := by
        have := hγ.continuous
        fun_prop
      source' := by simp
      target' := by simpa using hp 0 }
  refine ⟨_, FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ), fun m => ?_⟩
  refine Multiplicative.toAdd.injective ?_
  rw [multilinkHom_loop _ _ hγ hp fun _ => rfl, Fin.sum_univ_one]
  have h : Knot.lk (Knot.unknot 0) γ = 1 := Knot.LkSanity.lk_hopf_reversed
  rw [h, mul_one]
  rfl

/-! ### The class in the first homology -/

open AlgebraicTopology

/-- The value on any element, by the linking numbers with the components. -/
theorem toAdd_multilinkHom (m : Fin n → ℤ) (x : L.complement)
    (g : FundamentalGroup L.complement x) :
    (multilinkHom L m x g).toAdd = ∑ i, m i * (L.componentLinkingHom i x g).toAdd := by
  obtain ⟨γ, ℓ, hγ, hp, hℓ, rfl⟩ := LinkingVector.exists_closedCurve L.complement x g
  have h := (existsUnique_isLinkingHom L x).choose_spec.1 γ ℓ hγ hp hℓ
  have h' : linkingHom L x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ)) =
    Multiplicative.ofAdd fun i => Knot.lk (L i) γ := h
  simp only [LinkingVector.toAdd_componentLinkingHom L x _
    (hγ.of_le (by exact_mod_cast le_top)) hp hℓ]
  simp [multilinkHom, h', AddMonoidHom.finsetSum_apply, mul_comm]

/-- A tube that preserves the orientation of `ℝ³` has positive frames. -/
theorem coreFrameDet_pos {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (T : Knot.Tube L)
    (hT : T.PreservesOrientation (Manifold.Orientation.euclidean 3)) (i : Fin n) :
    0 < T.coreFrameDet i := by
  have h3 : ∀ q, (T.toSphere i q : EuclideanSpace ℝ (Fin 4)) 3 ≠ 1 := fun q =>
    Knot.apply_three_ne_one_of_ne_spherePole (Knot.stereoInv_ne_spherePole (T i q))
  have key := Knot.det3_fderiv_stereoProj_comp (T.toSphere.contDiff_coe i)
    (fun q => norm_eq_of_mem_sphere _) h3 (0, 0)
  rw [show (fun q => Knot.stereoProj (T.toSphere i q : EuclideanSpace ℝ (Fin 4))) = T i from
    funext fun q => Knot.stereoProj_stereoInv (T i q)] at key
  have hlt : (T.toSphere i (0, 0) : EuclideanSpace ℝ (Fin 4)) 3 < 1 := by
    refine lt_of_le_of_ne ?_ (h3 _)
    have h := PiLp.norm_apply_le (T.toSphere i (0, 0) : EuclideanSpace ℝ (Fin 4)) 3
    rw [norm_eq_of_mem_sphere] at h
    exact (le_abs_self _).trans h
  rw [Knot.Tube.coreFrameDet, key, div_pos_iff_of_pos_right (pow_pos (sub_pos.2 hlt) 3)]
  refine (Manifold.preservesAt_stdOrientationRealComplex_sphereOrientation_iff
    (((T.toSphere.contMDiff_self i) (0, 0)).mdifferentiableAt (by simp))).1 ?_
  exact Manifold.Orientation.PreservesAt.comp (g := Knot.stereoInv) (f := T i)
    (Knot.preserves_stereoInv (T i (0, 0))) (hT i (0, 0))
    (Knot.contMDiff_stereoInv.mdifferentiableAt (by simp))
    ((T.contMDiff_self i).mdifferentiableAt (by simp))

/-- The homomorphism factors over the first homology, by the class of the multilink for the
standard orientation of `ℝ³`. -/
theorem exists_isMultilinkClass (m : Fin n → ℤ) :
    ∃ φ : (singularChainComplexB ℤ L.complement).homology 1 →+ ℤ,
      IsMultilinkClass (Manifold.Orientation.euclidean 3) L m φ ∧
        ∀ x g, φ (Published2.Homology.hurewiczMap x g).toAdd = (multilinkHom L m x g).toAdd := by
  obtain ⟨T₀⟩ := Knot.Tube.nonempty L
  have hpc : IsPathConnected (L.complement : Set (EuclideanSpace ℝ (Fin 3))) := by
    have h := T₀.isPathConnected_complementOf Finset.univ
    rwa [L.complementOf_univ] at h
  have : PathConnectedSpace L.complement := isPathConnected_iff_pathConnectedSpace.1 hpc
  obtain ⟨y⟩ : Nonempty L.complement := inferInstance
  let φ : (singularChainComplexB ℤ L.complement).homology 1 →+ ℤ :=
    (MonoidHom.toAdditiveLeft (Abelianization.lift (multilinkHom L m y))).comp
      (Hurewicz.hurewiczAddEquiv (coeffEquiv.{0} ℤ) y).symm.toAddMonoidHom
  have hφ : ∀ x g, φ (Hurewicz.loopClass (coeffEquiv.{0} ℤ) x (Additive.ofMul g)) =
      (multilinkHom L m x g).toAdd := fun x g => by
    let P : Path x y := PathConnectedSpace.somePath _ _
    rw [← Hurewicz.loopClass_fundamentalGroupMulEquivOfPath (coeffEquiv.{0} ℤ) P
      (Additive.ofMul g), ← Hurewicz.hurewiczAddEquiv_apply]
    show MonoidHom.toAdditiveLeft (Abelianization.lift (multilinkHom L m y))
      ((Hurewicz.hurewiczAddEquiv _ y).symm _) = _
    rw [AddEquiv.symm_apply_apply]
    refine (congrArg Multiplicative.toAdd (Abelianization.lift_apply_of _ _)).trans ?_
    simp only [toAdd_multilinkHom, toMul_ofMul, Knot.Link.componentLinkingHom_mulEquivOfPath]
  refine ⟨φ, fun T hT i => ?_, fun x g => ?_⟩
  · rw [Multilink.peripheralClass_eq_loop, hφ, toAdd_multilinkHom]
    have h₁ := Knot.Link.toAdd_componentLinkingHom_meridianClass T i
    rw [Real.sign_of_pos (coreFrameDet_pos T hT i)] at h₁
    rw [Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)]
    · exact (congrArg (m i * ·) (Int.cast_injective (h₁.trans Int.cast_one.symm))).trans (mul_one _)
    · have h := Knot.Link.componentLinkingHom_meridianClass_of_ne T hj.symm (Path.refl _)
      rw [Knot.Link.componentLinkingHom_mulEquivOfPath] at h
      exact (congrArg (fun a => m j * Multiplicative.toAdd a) h).trans (mul_zero _)
  · exact (congrArg φ (Published2.Homology.toAdd_hurewiczMap x g)).trans (hφ x _)

end Published3.MultilinkHomSanity
