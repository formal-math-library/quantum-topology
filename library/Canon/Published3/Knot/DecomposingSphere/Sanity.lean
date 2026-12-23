/-
Tests for decomposing spheres of knots.
-/
import Canon.Lemmas.Knot.ConnectedSum
import Canon.Lemmas.Knot.OrientedSkeinTriple
import Canon.Lemmas.Knot.SmoothIsotopyExtension
import Canon.Lemmas.Knot.Solvable.CappedTube
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Knot.SumPosition
import Canon.Lemmas.Knot.SummandGroup
import Canon.Published3.Knot.DecomposingSphere

/-!
# Tests for `Published3.IsDecomposingSphere`

* Examples: the plane in the standard picture of a connected sum.  No sphere decomposes the trivial
  knot into a trefoil and another knot.
* Properties: a knot has a sphere that decomposes it into `X` and `Y` exactly if it is a connected
  sum of `X` and `Y`; the roles of `X` and `Y` can be exchanged; the sphere is a 2-sphere and meets
  the knot in two points.
-/

namespace Published3.DecomposingSphereSanity

open Set Metric
open scoped Manifold ContDiff

variable {S : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {X Y K X' Y' K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The standard picture: the plane, completed by the point at infinity, decomposes a connected sum
into its summands. -/
theorem plane {k₁ k₂ k : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : Knot.IsSumPosition (k₁ 0) (k₂ 0) (k 0)) :
    IsDecomposingSphere {x | (x : EuclideanSpace ℝ (Fin 4)) 0 = 0} k₁.toSphere k₂.toSphere
      k.toSphere :=
  ⟨k₁, k₂, k, fun _ => Diffeomorph.refl _ _ _, k.toSphere, h, .refl _, .refl _, contMDiff_snd,
    fun _ => rfl, image_id _, fun _ => rfl, .refl _⟩

/-- The knots with a decomposing sphere are the connected sums. -/
theorem isConnectedSum_iff {k₁ k₂ k : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} :
    Knot.IsConnectedSum k₁ k₂ k ↔
      ∃ S, IsDecomposingSphere S k₁.toSphere k₂.toSphere k.toSphere := by
  constructor
  · rintro ⟨l₁, l₂, l, h₁, h₂, h, hs⟩
    obtain ⟨ψ, hψ, h0, h1⟩ := h.toSphere.exists_diffeomorph_family_sphere
    exact ⟨_, l₁, l₂, l, ψ, k.toSphere, hs, h₁.toSphere, h₂.toSphere, hψ, fun x => by rw [h0]; rfl,
      rfl, h1 0, .refl _⟩
  · rintro ⟨S, l₁, l₂, l, ψ, K', hs, h₁, h₂, hψ, h0, -, h1, hK⟩
    obtain ⟨σ, h2⟩ := hK.equivalent
    have h3 : l.toSphere.IsotopicB K' := Knot.Link.isotopic_of_smoothAmbientIsotopic
      ⟨inferInstance, inferInstance, ψ, hψ, Diffeomorph.ext h0, funext fun p => by
        obtain ⟨i, t⟩ := p
        rw [Subsingleton.elim i 0]
        exact h1 t⟩
    rw [Subsingleton.elim σ 1] at h2
    exact ⟨l₁, l₂, l, Knot.Link.isotopic_of_isotopic_toSphere h₁,
      Knot.Link.isotopic_of_isotopic_toSphere h₂,
      Knot.Link.isotopic_of_isotopic_toSphere (h3.trans h2.symm), hs⟩

/-- No sphere decomposes the trivial knot into the left trefoil and another knot. -/
theorem not_unknot (k : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    ¬ IsDecomposingSphere S Knot.leftTrefoil.toSphere k.toSphere Knot.unknot.toSphere := fun h =>
  (Knot.not_isConnectedSum_leftTrefoil_unknot k).1 (isConnectedSum_iff.2 ⟨S, h⟩)

/-- The two summands play the same role: a half turn about the third axis exchanges the sides of the
plane. -/
theorem symm (h : IsDecomposingSphere S X Y K) : IsDecomposingSphere S Y X K := by
  obtain ⟨k₁, k₂, k, ψ, K', hs, hX, hY, hψ, h0, rfl, h1, hK⟩ := h
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  -- the turn by the angle `-πu` in the plane of the first two coordinates
  let R : ℝ → EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) := fun u =>
    InnerProductGeometry.coordRotation 0 1 (by decide) (u * -Real.pi)
  let Φ : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun u =>
    { toEquiv := Manifold.sphereEquiv (R u)
      contMDiff_toFun := (Manifold.contMDiff_sphereEquiv (R u)).of_le le_top
      contMDiff_invFun := (Manifold.contMDiff_sphereEquiv (R u).symm).of_le le_top }
  have hΦ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
      fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => Φ p.1 p.2 := by
    have h2 : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 4) => R q.1 q.2 := by
      rw [contDiff_euclidean]
      intro i
      simp only [R, InnerProductGeometry.coordRotation_apply]
      fin_cases i <;> simp <;> fun_prop
    exact ContMDiff.codRestrict_sphere (h2.contMDiff.comp
      (contMDiff_fst.prodMk_space (contMDiff_coe_sphere.comp contMDiff_snd))) _
  have hrot : ∀ x : EuclideanSpace ℝ (Fin 4), R 1 x = !₂[-x 0, -x 1, x 2, x 3] := by
    intro x
    ext i
    simp only [R, InnerProductGeometry.coordRotation_apply]
    fin_cases i <;> simp
  have hneg : ∀ x : EuclideanSpace ℝ (Fin 3),
      Φ 1 (Knot.stereoInv (Knot.rotZ Real.pi x)) = Knot.stereoInv x := by
    intro x
    have h2 : Knot.rotZ Real.pi x = !₂[-x 0, -x 1, x 2] := by simp [Knot.rotZ_apply]
    have h3 : ‖Knot.rotZ Real.pi x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [h2]
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
    refine Subtype.ext ((hrot _).trans ?_)
    rw [Knot.stereoInv_apply, Knot.stereoInv_apply, h3, h2]
    ext i
    fin_cases i <;> simp [neg_div]
  have hplane : Φ 1 '' {x | (x : EuclideanSpace ℝ (Fin 4)) 0 = 0} =
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | (x : EuclideanSpace ℝ (Fin 4)) 0 = 0} := by
    have h2 : ∀ x, (Φ 1 x : EuclideanSpace ℝ (Fin 4)) 0 = -(x : EuclideanSpace ℝ (Fin 4)) 0 :=
      fun x => congrArg (· 0) (hrot x)
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (h2 x).trans (neg_eq_zero.2 hx)
    · intro hy
      refine ⟨(Φ 1).symm y, ?_, (Φ 1).apply_symm_apply y⟩
      have h3 := h2 ((Φ 1).symm y)
      rw [(Φ 1).apply_symm_apply] at h3
      exact neg_eq_zero.1 (h3.symm.trans hy)
  refine ⟨k₂.swapSides, k₁.swapSides, k.swapSides, fun u => (Φ u).trans (ψ u),
    K'.reparam (fun _ t => t + Real.pi) (fun _ => contDiff_id.add contDiff_const) (by simp)
      (fun _ t => by ring), hs.swap,
    (Knot.Link.isotopic_swapSides _).toSphere.trans hY,
    (Knot.Link.isotopic_swapSides _).toSphere.trans hX,
    hψ.comp (contMDiff_fst.prodMk hΦ), fun x => (h0 _).trans (Subtype.ext ?_),
    (image_comp (ψ 1) (Φ 1) _).trans (congrArg _ hplane),
    fun t => (congrArg (ψ 1) (hneg _)).trans (h1 _),
    hK.trans ⟨1, fun _ t => t + Real.pi, fun _ => ⟨contDiff_id.add contDiff_const, by simp,
      fun _ => by ring, fun _ => rfl⟩⟩⟩
  ext i
  change R 0 x i = _
  simp only [R, InnerProductGeometry.coordRotation_apply]
  fin_cases i <;> simp

/-- The knot meets a decomposing sphere in two points. -/
theorem encard_inter (h : IsDecomposingSphere S X Y K) : (S ∩ K.carrier).encard = 2 := by
  obtain ⟨k₁, k₂, k, ψ, K', hs, -, -, -, -, rfl, h1, hK⟩ := h
  have h0 : ∀ x : EuclideanSpace ℝ (Fin 3),
      (Knot.stereoInv x : EuclideanSpace ℝ (Fin 4)) 0 = 0 ↔ x 0 = 0 := fun x => by
    rw [Knot.SumTubes.stereoInv_apply_zero, mul_eq_zero, or_iff_right (by positivity)]
  have h2 : ∀ t, Real.cos t = 0 → K' 0 t = ψ 1 (Knot.stereoInv !₂[0, Real.sin t, 0]) :=
    fun t ht => by rw [← h1, Knot.Link.toSphere_apply, hs.eq_circle ht, ht]
  have h3 : ψ 1 '' {x | (x : EuclideanSpace ℝ (Fin 4)) 0 = 0} ∩ K.carrier =
      {K' 0 (Real.pi / 2), K' 0 (-(Real.pi / 2))} := by
    rw [← hK.carrier_eq]
    ext x
    constructor
    · rintro ⟨⟨y, hy, hx⟩, hx'⟩
      obtain ⟨i, t, rfl⟩ := Knot.Link.mem_carrier.1 hx'
      rw [Subsingleton.elim i 0] at hx ⊢
      obtain rfl := (ψ 1).injective (hx.trans (h1 t).symm)
      have h4 := (hs.apply_zero_eq_zero_iff t).1 ((h0 _).1 hy)
      rcases sq_eq_one_iff.1 ((Real.sin_sq t).trans (by rw [h4]; ring)) with h5 | h5
      · exact Or.inl (by rw [h2 t h4, h5, h2 _ Real.cos_pi_div_two, Real.sin_pi_div_two])
      · refine Or.inr (mem_singleton_iff.2 ?_)
        rw [h2 t h4, h5, h2 _ (by simp), Real.sin_neg, Real.sin_pi_div_two]
    · have h4 : ∀ t, Real.cos t = 0 →
          K' 0 t ∈ ψ 1 '' {x | (x : EuclideanSpace ℝ (Fin 4)) 0 = 0} ∩ K'.carrier := fun t ht =>
        ⟨⟨_, (h0 _).2 ((hs.apply_zero_eq_zero_iff t).2 ht), h1 t⟩, Knot.Link.apply_mem_carrier ..⟩
      rintro (rfl | rfl)
      exacts [h4 _ Real.cos_pi_div_two, h4 _ (by simp)]
  rw [h3, encard_pair]
  intro h4
  obtain ⟨-, n, hn⟩ := K'.injective h4
  have h5 : (1 : ℝ) = n * 2 := by
    apply mul_right_cancel₀ Real.pi_ne_zero
    linarith
  have h6 : (1 : ℤ) = n * 2 := by exact_mod_cast h5
  omega

/-- A decomposing sphere is a 2-sphere. -/
theorem homeomorph (h : IsDecomposingSphere S X Y K) :
    Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  obtain ⟨-, -, -, ψ, -, -, -, -, -, -, rfl, -⟩ := h
  have h1 : ∀ x : EuclideanSpace ℝ (Fin 4), x 0 = 0 →
      (x ∈ sphere 0 1 ↔ (!₂[x 1, x 2, x 3] : EuclideanSpace ℝ (Fin 3)) ∈ sphere 0 1) := by
    intro x hx
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_succ, hx]
  have h2 : ∀ y : EuclideanSpace ℝ (Fin 3), !₂[y 0, y 1, y 2] = y := fun y => by
    ext i
    fin_cases i <;> rfl
  exact ⟨((ψ 1).toHomeomorph.image _).symm.trans
    { toFun := fun x => ⟨!₂[x.1.1 1, x.1.1 2, x.1.1 3], (h1 _ x.2).1 x.1.2⟩
      invFun := fun y => ⟨⟨!₂[0, y.1 0, y.1 1, y.1 2], (h1 _ rfl).2 ((h2 y).symm ▸ y.2)⟩, rfl⟩
      left_inv := fun x => Subtype.ext (Subtype.ext (by
        ext i
        fin_cases i
        exacts [x.2.symm, rfl, rfl, rfl]))
      right_inv := fun y => Subtype.ext (h2 y)
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        fun_prop
      continuous_invFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        fun_prop }⟩

end Published3.DecomposingSphereSanity
