import Canon.Published3.Virtual.CarterSurface
import Canon.GaussDiagram.Basic.Sanity
import Canon.Lemmas.Virtual.GaussDiagramMap
import Canon.Lemmas.Virtual.TorusIrreducible
import Canon.Virtual.SurfaceLink.Sanity

/-!
# Tests for diagrams that fill their surface

The meridian and the longitude cut the torus into one disc, so the virtual Hopf link in the
thickened torus is the canonical realization of its Gauss diagram.  The equator cuts the sphere into
two discs and realizes the circle without arrows; the meridian of the torus has the same Gauss
diagram, but it leaves an annulus.  In general a closed curve that avoids a cellularly embedded
diagram is null-homotopic.
-/

namespace Published3.SurfaceLink.Tests

open GaussDiagramB (unknotDiagram)
open Virtual Virtual.Witnesses
open Virtual.SurfaceLink.Sanity (unknotSphere)

/-- **Closed curves off the diagram**: if the diagram is cellularly embedded, every closed curve of
the surface that avoids it is null-homotopic. -/
theorem nullhomotopic_of_isCellular {P : Virtual.SurfaceLink} (h : IsCellular P)
    (γ : C(Circle, P.S)) (hγ : ∀ z, γ z ∉ shadow P) : γ.Nullhomotopic := by
  obtain ⟨e⟩ := h (γ 1) (hγ 1)
  have hmem : ∀ z, γ z ∈ connectedComponentIn (shadow P)ᶜ (γ 1) := by
    have h1 : Set.range γ ⊆ connectedComponentIn (shadow P)ᶜ (γ 1) :=
      (isPreconnected_range γ.continuous).subset_connectedComponentIn ⟨1, rfl⟩
        (Set.range_subset_iff.2 hγ)
    exact fun z => h1 ⟨z, rfl⟩
  have hc : ContractibleSpace (connectedComponentIn (shadow P)ᶜ (γ 1)) := e.contractibleSpace
  let γ' : C(Circle, connectedComponentIn (shadow P)ᶜ (γ 1)) :=
    ⟨fun z => ⟨γ z, hmem z⟩, γ.continuous.subtype_mk _⟩
  let ι : C(connectedComponentIn (shadow P)ᶜ (γ 1), P.S) := ⟨Subtype.val, continuous_subtype_val⟩
  exact ((id_nullhomotopic _).comp_left γ').comp_right ι

/-- The circle without the point `1` is homeomorphic to the line. -/
theorem nonempty_homeomorph_compl_one :
    Nonempty ({z : Circle | z ≠ 1} ≃ₜ EuclideanSpace ℝ (Fin 1)) := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := Complex.finrank_real_complex_fact
  let e : OpenPartialHomeomorph Circle (EuclideanSpace ℝ (Fin 1)) :=
    stereographic' (E := ℂ) 1 (1 : Circle)
  have hs : e.source = {z : Circle | z ≠ 1} := stereographic'_source (E := ℂ) (n := 1) (1 : Circle)
  have ht : e.target = Set.univ := stereographic'_target (E := ℂ) (n := 1) (1 : Circle)
  exact ⟨(Homeomorph.setCongr hs).symm.trans (e.toHomeomorphSourceTarget.trans
    ((Homeomorph.setCongr ht).trans (Homeomorph.Set.univ _)))⟩

/-- The virtual Hopf link: the meridian and the longitude leave the points of the torus both of
whose coordinates differ from `1`. -/
theorem compl_shadow_hopfPair :
    (shadow hopfPair)ᶜ = {z : Circle | z ≠ 1} ×ˢ {z : Circle | z ≠ 1} := by
  ext ⟨x, y⟩
  constructor
  · intro h
    refine ⟨fun hx => h ⟨(1 : Fin 2), ?_⟩, fun hy => h ⟨(0 : Fin 2), ?_⟩⟩
    · obtain ⟨t, rfl⟩ := Circle.exp_surjective y
      exact ⟨t, Prod.ext hx.symm rfl⟩
    · obtain ⟨t, rfl⟩ := Circle.exp_surjective x
      exact ⟨t, Prod.ext rfl hy.symm⟩
  · rintro ⟨hx, hy⟩ ⟨i, t, h⟩
    fin_cases i
    · exact hy (congrArg Prod.snd h).symm
    · exact hx (congrArg Prod.fst h).symm

/-- **The meridian and the longitude** cut the torus into one open disc. -/
theorem isCellular_hopfPair : IsCellular hopfPair := by
  intro x hx
  obtain ⟨e⟩ := nonempty_homeomorph_compl_one
  have hA : IsPreconnected {z : Circle | z ≠ 1} := by
    have h := isPreconnected_range (continuous_subtype_val.comp e.symm.continuous)
    rwa [Set.range_comp, e.symm.surjective.range_eq, Set.image_univ, Subtype.range_coe] at h
  have h : connectedComponentIn (shadow hopfPair)ᶜ x = (shadow hopfPair)ᶜ := by
    refine IsPreconnected.connectedComponentIn ?_ hx
    rw [compl_shadow_hopfPair]
    exact hA.prod hA
  rw [h, compl_shadow_hopfPair]
  exact ⟨(Homeomorph.Set.prod _ _).trans ((e.prodCongr e).trans
    (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (by simp)).toHomeomorph)⟩

/-- **The virtual Hopf link** in the thickened torus is the canonical realization of its Gauss
diagram, two circles joined by one arrow. -/
theorem isCarterRealization_hopfPair : IsCarterRealization hopfPair (hopfGauss 1) :=
  ⟨hopfPair_hasGaussDiagram, isCellular_hopfPair⟩

/-- **The meridian of the torus** is not cellularly embedded: its complement is an annulus. -/
theorem not_isCellular_meridianPair : ¬ IsCellular meridianPair := by
  intro h
  refine not_nullhomotopic_loopFst ?_
  have h1 : loopFstNeg.Nullhomotopic := nullhomotopic_of_isCellular h loopFstNeg (by
    rintro z ⟨i, t, hz⟩
    have h2 : ((1 : Circle) : ℂ) = ((-1 : Circle) : ℂ) := congrArg (fun x => (x.2 : ℂ)) hz
    norm_num at h2)
  obtain ⟨y, hy⟩ := h1
  exact ⟨y, homotopic_loopFstNeg.symm.trans hy⟩

/-- The open hemisphere on the side `σ = 1` or `σ = -1` of the equator. -/
def hemisphere (σ : ℝ) : Set S2 := {p | 0 < σ * p.1 2}

/-- An open hemisphere is homeomorphic to the plane, by central projection. -/
noncomputable def hemisphereHomeomorph (σ : ℝ) (hσ : σ * σ = 1) :
    hemisphere σ ≃ₜ EuclideanSpace ℝ (Fin 2) where
  toFun p := !₂[p.1.1 0 / p.1.1 2, p.1.1 1 / p.1.1 2]
  invFun x := ⟨⟨!₂[σ * x 0 / √(1 + x 0 ^ 2 + x 1 ^ 2), σ * x 1 / √(1 + x 0 ^ 2 + x 1 ^ 2),
      σ / √(1 + x 0 ^ 2 + x 1 ^ 2)], by
    have h : 0 < 1 + x 0 ^ 2 + x 1 ^ 2 := by positivity
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    simp [div_pow, Real.sq_sqrt h.le, mul_pow]
    field_simp
    linear_combination (1 + x 0 ^ 2 + x 1 ^ 2) * hσ⟩, by
    have h : 0 < 1 + x 0 ^ 2 + x 1 ^ 2 := by positivity
    show 0 < σ * (σ / √(1 + x 0 ^ 2 + x 1 ^ 2))
    rw [← mul_div_assoc, hσ]
    positivity⟩
  left_inv := by
    rintro ⟨⟨p, hp⟩, h⟩
    have h0 : 0 < σ * p 2 := h
    have hp2 : p 2 ≠ 0 := right_ne_zero_of_mul h0.ne'
    have hn : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1 := by
      have h1 := mem_sphere_zero_iff_norm.1 hp
      rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three] at h1
      simpa using h1
    have hs : √(1 + (p 0 / p 2) ^ 2 + (p 1 / p 2) ^ 2) = 1 / (σ * p 2) := by
      rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
      have hσ0 : σ ≠ 0 := left_ne_zero_of_mul (hσ ▸ one_ne_zero)
      field_simp
      linear_combination σ ^ 2 * hn + hσ
    refine Subtype.ext (Subtype.ext (PiLp.ext fun i => ?_))
    have hσ0 : σ ≠ 0 := left_ne_zero_of_mul (hσ ▸ one_ne_zero)
    fin_cases i
    · show σ * (p 0 / p 2) / √(1 + (p 0 / p 2) ^ 2 + (p 1 / p 2) ^ 2) = p 0
      rw [hs]
      field_simp
      linear_combination p 0 * hσ
    · show σ * (p 1 / p 2) / √(1 + (p 0 / p 2) ^ 2 + (p 1 / p 2) ^ 2) = p 1
      rw [hs]
      field_simp
      linear_combination p 1 * hσ
    · show σ / √(1 + (p 0 / p 2) ^ 2 + (p 1 / p 2) ^ 2) = p 2
      rw [hs]
      field_simp
      linear_combination hσ
  right_inv x := by
    have h : 0 < √(1 + x 0 ^ 2 + x 1 ^ 2) := Real.sqrt_pos.2 (by positivity)
    have hσ0 : σ ≠ 0 := left_ne_zero_of_mul (hσ ▸ one_ne_zero)
    refine PiLp.ext fun i => ?_
    fin_cases i
    · show σ * x 0 / √(1 + x 0 ^ 2 + x 1 ^ 2) / (σ / √(1 + x 0 ^ 2 + x 1 ^ 2)) = x 0
      field_simp
    · show σ * x 1 / √(1 + x 0 ^ 2 + x 1 ^ 2) / (σ / √(1 + x 0 ^ 2 + x 1 ^ 2)) = x 1
      field_simp
  continuous_toFun := by
    have h (p : hemisphere σ) : p.1.1 2 ≠ 0 := right_ne_zero_of_mul p.2.ne'
    fun_prop (disch := exact h _)
  continuous_invFun := by
    have h (x : EuclideanSpace ℝ (Fin 2)) : √(1 + x 0 ^ 2 + x 1 ^ 2) ≠ 0 :=
      (Real.sqrt_pos.2 (by positivity)).ne'
    fun_prop (disch := exact h _)

/-- The equator leaves the points of the sphere whose last coordinate is not zero. -/
theorem compl_shadow_unknotSphere : (shadow unknotSphere)ᶜ = {p : S2 | p.1 2 ≠ 0} := by
  ext p
  refine not_congr ⟨?_, fun h => ⟨(0 : Fin 1), ?_⟩⟩
  · rintro ⟨i, t, rfl⟩
    rfl
  · have hn : p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 = 1 := by
      have h1 := mem_sphere_zero_iff_norm.1 p.2
      rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three] at h1
      simpa using h1
    have h2 : p.1 2 = 0 := h
    have hc : ‖(⟨p.1 0, p.1 1⟩ : ℂ)‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_mk, Real.sqrt_eq_one]
      rw [h2] at hn
      linear_combination hn
    obtain ⟨t, ht⟩ := (Complex.norm_eq_one_iff _).1 hc
    have h3 : Real.cos t = p.1 0 := by
      rw [← Complex.exp_ofReal_mul_I_re, ht]
    have h4 : Real.sin t = p.1 1 := by
      rw [← Complex.exp_ofReal_mul_I_im, ht]
    refine ⟨t, Subtype.ext ((Virtual.SurfaceLink.Sanity.unknotSphere_proj t).trans ?_)⟩
    refine PiLp.ext fun k => ?_
    fin_cases k
    exacts [h3, h4, h2.symm]

/-- **The equator** cuts the sphere into two open discs. -/
theorem isCellular_unknotSphere : IsCellular unknotSphere := by
  intro x hx
  have key : ∀ (σ : ℝ) (hσ : σ * σ = 1) (p : S2), p ∈ hemisphere σ →
      connectedComponentIn {p : S2 | p.1 2 ≠ 0} p = hemisphere σ := by
    intro σ hσ p hp
    have hσ0 : σ ≠ 0 := left_ne_zero_of_mul (hσ ▸ one_ne_zero)
    have hopen : ∀ σ, IsOpen (hemisphere σ) := fun σ =>
      isOpen_lt continuous_const (by fun_prop)
    have hsub : hemisphere σ ⊆ {p : S2 | p.1 2 ≠ 0} := fun q hq => right_ne_zero_of_mul hq.ne'
    refine Set.Subset.antisymm ?_ (IsPreconnected.subset_connectedComponentIn ?_ hp hsub)
    · refine isPreconnected_connectedComponentIn.subset_left_of_subset_union (hopen σ) (hopen (-σ))
        ?_ ?_ ⟨p, mem_connectedComponentIn (hsub hp), hp⟩
      · refine Set.disjoint_left.2 fun q hq hq' => ?_
        have h1 : 0 < σ * q.1 2 := hq
        have h2 : 0 < -σ * q.1 2 := hq'
        linarith
      · intro q hq
        have h1 : q.1 2 ≠ 0 := connectedComponentIn_subset _ _ hq
        rcases lt_or_gt_of_ne (mul_ne_zero hσ0 h1) with h2 | h2
        · exact Or.inr (by show 0 < -σ * q.1 2; linarith)
        · exact Or.inl h2
    · have h := isPreconnected_range
        (continuous_subtype_val.comp (hemisphereHomeomorph σ hσ).symm.continuous)
      rwa [Set.range_comp, (hemisphereHomeomorph σ hσ).symm.surjective.range_eq, Set.image_univ,
        Subtype.range_coe] at h
  have hx' : (x : S2).1 2 ≠ 0 := compl_shadow_unknotSphere.subset hx
  show Nonempty (connectedComponentIn ((shadow unknotSphere)ᶜ : Set S2) (x : S2) ≃ₜ
    EuclideanSpace ℝ (Fin 2))
  rw [show ((shadow unknotSphere)ᶜ : Set S2) = _ from compl_shadow_unknotSphere]
  rcases lt_or_gt_of_ne hx' with h | h
  · rw [key (-1) (by norm_num) x (by show 0 < -1 * (x : S2).1 2; linarith)]
    exact ⟨hemisphereHomeomorph (-1) (by norm_num)⟩
  · rw [key 1 (by norm_num) x (by show 0 < 1 * (x : S2).1 2; linarith)]
    exact ⟨hemisphereHomeomorph 1 (by norm_num)⟩

/-- A knot whose projection is regular and whose height is constant has the Gauss diagram of one
circle without arrows. -/
theorem isGaussDiagramOfCrossings_unknotDiagram (pos : Fin 1 → ℝ → Fin 1 → ℝ → Prop)
    {cross : Fin 1 → ℝ → Fin 1 → ℝ → Prop} (h : ∀ i s j t, ¬ cross i s j t) :
    IsGaussDiagramOfCrossings cross pos unknotDiagram :=
  ⟨fun _ => [], fun e => e.1.elim0, fun _ => rfl, fun _ => List.Pairwise.nil, fun e => e.1.elim0,
    fun a => a.elim0, fun i s j t _ _ _ _ hc => absurd hc (h i s j t)⟩

/-- **The circle without arrows**: its canonical realization is the equator of the sphere. -/
theorem isCarterRealization_unknotSphere : IsCarterRealization unknotSphere unknotDiagram :=
  ⟨⟨Virtual.SurfaceLink.Sanity.isRegular_unknotSphere,
    isGaussDiagramOfCrossings_unknotDiagram _ fun _ _ _ _ h => lt_irrefl _ h.2⟩,
    isCellular_unknotSphere⟩

/-- The meridian of the torus has the Gauss diagram of the equator, without arrows. -/
theorem hasGaussDiagram_meridianPair : meridianPair.HasGaussDiagram unknotDiagram :=
  ⟨Virtual.SurfaceLink.Sanity.isRegular_meridianTorus,
    isGaussDiagramOfCrossings_unknotDiagram _ fun _ _ _ _ h => lt_irrefl _ h.2⟩

/-- **The meridian of the torus** is not the canonical realization of any Gauss diagram. -/
theorem not_isCarterRealization_meridianPair (G : GaussDiagramB meridianPair.n) :
    ¬ IsCarterRealization meridianPair G :=
  fun h => not_isCellular_meridianPair h.2

/-- With the other sign of its arrow the Gauss diagram of the virtual Hopf link is not realized by
this link. -/
theorem not_isCarterRealization_hopfPair : ¬ IsCarterRealization hopfPair (hopfGauss (-1)) := by
  intro h
  have h1 := h.1.writhe_eq hopfPair_hasGaussDiagram
  simp [GaussDiagramB.writhe] at h1

end Published3.SurfaceLink.Tests
