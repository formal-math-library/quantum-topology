/-
Tests for the cables of a link framed by a tubular neighbourhood.
-/
import Canon.Lasagna.Cable
import Canon.Lemmas.Knot.GaussLinking
import Canon.Lemmas.FurtherNotions.FlatCrossing.FlatCable
import Canon.Lemmas.Skein.TubeBand
import Canon.Published2.FramedCable.Tube
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Tests for the cables of a framed link

* There are disjoint discs about any different points; a reflection does not parametrise one.
* Each component of a cable is a parallel of the tube; one copy of each component, not pushed off,
  is the link itself, and no copies make the empty link.
* In `ℝ³` two copies of one component are linked like this component and the parallel on its solid
  torus: the framing decides.
* The tube of the cable lies in the tube of the link, and its parallels are linked with the copies
  like those of the link.
* The cable is the cable `Lasagna.cable` of the library without copies of the opposite direction,
  and the core of the cable `Skein.cable` of the bands of the tube.
-/

namespace Published2.FramedCable.TubeSanity

open scoped Manifold ContDiff

/-! ### Discs -/

/-- The determinant of a real linear map of the complex plane. -/
private theorem det_eq (A : ℂ →L[ℝ] ℂ) :
    A.det = (A 1).re * (A Complex.I).im - (A Complex.I).re * (A 1).im := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]

/-- The map of the plane onto a square with centre `c`. -/
private noncomputable def square (c : ℂ) (ε : ℝ) (z : ℂ) : ℂ :=
  c + ((ε * Real.arctan z.re : ℝ) + (ε * Real.arctan z.im : ℝ) * Complex.I)

private theorem contDiff_square (c : ℂ) (ε : ℝ) : ContDiff ℝ ∞ (square c ε) := by
  have h₁ := Real.contDiff_arctan (n := ∞).comp Complex.reCLM.contDiff
  have h₂ := Real.contDiff_arctan (n := ∞).comp Complex.imCLM.contDiff
  exact contDiff_const.add ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul h₁)).add
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul h₂)).mul contDiff_const))

private theorem det_square_pos (c : ℂ) {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    0 < (fderiv ℝ (square c ε) z).det := by
  have h₁ := ((Complex.reCLM.hasFDerivAt (x := z)).arctan.const_mul ε)
  have h₂ := ((Complex.imCLM.hasFDerivAt (x := z)).arctan.const_mul ε)
  have h := ((Complex.ofRealCLM.hasFDerivAt.comp z h₁).add
    ((Complex.ofRealCLM.hasFDerivAt.comp z h₂).mul_const Complex.I)).const_add c
  have hc : 0 < ε * (1 / (1 + Complex.reCLM z ^ 2)) := by positivity
  have hd : 0 < ε * (1 / (1 + Complex.imCLM z ^ 2)) := by positivity
  rw [show fderiv ℝ (square c ε) z = _ from h.fderiv, det_eq, smul_smul, smul_smul]
  generalize ε * (1 / (1 + Complex.reCLM z ^ 2)) = p at hc
  generalize ε * (1 / (1 + Complex.imCLM z ^ 2)) = q at hd
  simpa using mul_pos hc hd

/-- There are disjoint discs about any different points. -/
theorem exists_discs {k : ℕ} (w : Fin k ↪ ℂ) : ∃ D : Discs k, ∀ j, D.toFun j 0 = w j := by
  obtain ⟨δ, hw, hδ⟩ := ((Filter.eventually_all.2 fun i ↦ Filter.eventually_all.2 fun j ↦
    show ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), i ≠ j → δ ≤ ‖w i - w j‖ by
      by_cases h : i = j
      · exact .of_forall fun _ h' ↦ absurd h h'
      · filter_upwards [Ioo_mem_nhdsGT (norm_pos_iff.2 (sub_ne_zero.2 (w.injective.ne h)))]
          with δ hδ _ using hδ.2.le).and self_mem_nhdsWithin).exists
  replace hδ : 0 < δ := hδ
  have hπ := Real.pi_pos
  have hε : 0 < δ / (2 * Real.pi) := by positivity
  have hlt (x y : ℝ) : |δ / (2 * Real.pi) * Real.arctan x - δ / (2 * Real.pi) * Real.arctan y| <
      δ / 2 := by
    have h₁ := Real.arctan_lt_pi_div_two x
    have h₂ := Real.neg_pi_div_two_lt_arctan x
    have h₃ := Real.arctan_lt_pi_div_two y
    have h₄ := Real.neg_pi_div_two_lt_arctan y
    rw [← mul_sub, abs_mul, abs_of_pos hε, show δ / 2 = δ / (2 * Real.pi) * Real.pi by field_simp]
    exact mul_lt_mul_of_pos_left (abs_lt.2 ⟨by linarith, by linarith⟩) hε
  refine ⟨⟨fun j ↦ square (w j) (δ / (2 * Real.pi)), fun j ↦ contDiff_square _ _,
    fun j ↦ det_square_pos _ hε, fun {i j z z'} h ↦ ?_⟩, fun j ↦ by simp [square]⟩
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [square, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_re, Complex.I_im, mul_zero, mul_one,
    add_zero, zero_add] at hre him
  have hij : i = j := by
    by_contra hij
    have h₁ := (hw i j hij).trans (Complex.norm_le_abs_re_add_abs_im _)
    have h₂ := hlt z'.re z.re
    have h₃ := hlt z'.im z.im
    rw [Complex.sub_re, Complex.sub_im,
      show (w i).re - (w j).re = δ / (2 * Real.pi) * Real.arctan z'.re -
        δ / (2 * Real.pi) * Real.arctan z.re by linarith,
      show (w i).im - (w j).im = δ / (2 * Real.pi) * Real.arctan z'.im -
        δ / (2 * Real.pi) * Real.arctan z.im by linarith] at h₁
    linarith
  subst hij
  exact ⟨rfl, Complex.ext (Real.arctan_injective (mul_left_cancel₀ hε.ne' (add_left_cancel hre)))
    (Real.arctan_injective (mul_left_cancel₀ hε.ne' (add_left_cancel him)))⟩

/-- A reflection reverses the orientation and parametrises no disc. -/
theorem toFun_ne_conj (D : Discs 1) : D.toFun 0 ≠ star := fun h ↦ by
  have h₁ := D.det_pos 0 0
  have h₂ : HasFDerivAt (star : ℂ → ℂ) (Complex.conjCLE : ℂ →L[ℝ] ℂ) 0 :=
    Complex.conjCLE.hasFDerivAt
  rw [h, h₂.fderiv, det_eq] at h₁
  norm_num at h₁

/-! ### The copies -/

section Cable

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} (T : Knot.Tube L) {a : Fin n → ℕ} (D : ∀ i, Discs (a i))

/-- The solid torus around the `j`-th copy of the `i`-th component. -/
theorem cable_snd_apply (i : Fin n) (j : Fin (a i)) (t : ℝ) (z : ℂ) :
    (cable T D).2 (finSigmaFinEquiv ⟨i, j⟩) (t, z) = T i (t, (D i).toFun j z) := by
  show T (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨i, j⟩)).1 _ = _
  rw [Equiv.symm_apply_apply]

/-- The `j`-th copy of the `i`-th component. -/
theorem cable_fst_apply (i : Fin n) (j : Fin (a i)) (t : ℝ) :
    (cable T D).1 (finSigmaFinEquiv ⟨i, j⟩) t = T i (t, (D i).toFun j 0) :=
  cable_snd_apply T D i j t 0

/-- The points of the cable. -/
theorem mem_carrier_cable {x : M} :
    x ∈ (cable T D).1.carrier ↔ ∃ i j t, T i (t, (D i).toFun j 0) = x := by
  rw [Knot.Link.carrier, Set.mem_iUnion, finSigmaFinEquiv.surjective.exists, Sigma.exists]
  refine exists₂_congr fun i j ↦ exists_congr fun t ↦ ?_
  rw [cable_fst_apply]

/-- One copy of each component, in its place: the points are those of the link. -/
theorem carrier_cable_one (D : Fin n → Discs 1) (hD : ∀ i, (D i).toFun 0 0 = 0) :
    (cable T D).1.carrier = L.carrier := by
  ext x
  rw [mem_carrier_cable, Knot.Link.carrier, Set.mem_iUnion]
  refine exists_congr fun i ↦ ⟨fun ⟨j, t, h⟩ ↦ ⟨t, (T.core i t).symm.trans ?_⟩,
    fun ⟨t, h⟩ ↦ ⟨0, t, ?_⟩⟩
  · rwa [Subsingleton.elim j 0, hD] at h
  · rw [hD]
    exact (T.core i t).trans h

/-- No copies: the empty link. -/
theorem carrier_cable_zero (D : Fin n → Discs 0) : (cable T D).1.carrier = ∅ := by
  ext x
  rw [mem_carrier_cable]
  exact ⟨fun ⟨_, j, _⟩ ↦ j.elim0, False.elim⟩

/-- If the discs lie in the unit disc, the tube of the cable lies in the tube of the link. -/
theorem closedTube_cable_subset (hD : ∀ i j z, ‖(D i).toFun j z‖ < 1) :
    (cable T D).2.closedTube ⊆ T.openTube := by
  refine Set.iUnion_subset fun c ↦ ?_
  obtain ⟨⟨i, j⟩, rfl⟩ := finSigmaFinEquiv.surjective c
  rintro _ ⟨⟨t, z⟩, -, rfl⟩
  exact Set.mem_iUnion.2 ⟨i, (t, (D i).toFun j z), ⟨trivial, by simpa using hD i j z⟩,
    (cable_snd_apply T D i j t z).symm⟩

end Cable

/-! ### Linking numbers -/

section Linking

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (T : Knot.Tube L)

/-- Two different parallels on a solid torus are linked like its core and its longitude. -/
theorem linkingIntegral_parallels (i : Fin n) {w w' : ℂ} (h : w ≠ w') :
    Knot.linkingIntegral (fun t ↦ T i (t, w)) (fun t ↦ T i (t, w')) =
      Knot.linkingIntegral (L i) (T.parallel i 0) := by
  have hσ : ContDiff ℝ 2 fun p : ℝ × ℝ ↦ ((1 - Real.smoothTransition p.1 : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp
      (contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst))
  have hT : ContDiff ℝ 2 (T i) := by
    have h := T.contMDiff i
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact h.contDiff.of_le ENat.LEInfty.out
  have key := Knot.linkingIntegral_eq_of_contDiff_family
    (g₁ := fun u s ↦ T i (s, (1 - Real.smoothTransition u : ℝ) * w))
    (g₂ := fun u t ↦ T i (t, (1 - Real.smoothTransition u : ℝ) * w +
      Complex.exp ((1 - Real.smoothTransition u : ℝ) * Complex.log (w' - w))))
    (hT.comp (contDiff_snd.prodMk (hσ.mul contDiff_const)))
    (hT.comp (contDiff_snd.prodMk ((hσ.mul contDiff_const).add (hσ.mul contDiff_const).cexp)))
    (fun u t ↦ T.periodic i t _) (fun u t ↦ T.periodic i t _) (fun u s t e ↦ ?_) 0 1
  · change _ = Knot.linkingIntegral (fun t ↦ L i t) fun t ↦ T i (t, 1)
    simpa [Complex.exp_log (sub_ne_zero.2 h.symm), T.core] using key
  · have := (T.injective e).2.1
    exact Complex.exp_ne_zero _ (left_eq_add.1 this)

/-- **The framing decides**: two copies of the `i`-th component in a cable are linked like this
component and its parallel. -/
theorem linkingIntegral_cable {a : Fin n → ℕ} (D : ∀ i, Discs (a i)) (i : Fin n) {j j' : Fin (a i)}
    (h : j ≠ j') : Knot.linkingIntegral ((cable T D).1 (finSigmaFinEquiv ⟨i, j⟩))
        ((cable T D).1 (finSigmaFinEquiv ⟨i, j'⟩)) =
      Knot.linkingIntegral (L i) (T.parallel i 0) := by
  have h' : (D i).toFun j 0 ≠ (D i).toFun j' 0 := fun e ↦ h ((D i).injective e).1
  rw [← linkingIntegral_parallels T i h']
  exact congrArg₂ _ (funext (cable_fst_apply T D i j)) (funext (cable_fst_apply T D i j'))

/-- **The copies are framed like the link**: a copy is linked with its parallel like the component
of the link with its own. -/
theorem linkingIntegral_parallel_cable {a : Fin n → ℕ} (D : ∀ i, Discs (a i)) (i : Fin n)
    (j : Fin (a i)) : Knot.linkingIntegral ((cable T D).1 (finSigmaFinEquiv ⟨i, j⟩))
        ((cable T D).2.parallel (finSigmaFinEquiv ⟨i, j⟩) 0) =
      Knot.linkingIntegral (L i) (T.parallel i 0) := by
  have h : (D i).toFun j 0 ≠ (D i).toFun j 1 := fun h ↦ zero_ne_one ((D i).injective h).2
  rw [← linkingIntegral_parallels T i h]
  exact congrArg₂ _ (funext (cable_fst_apply T D i j))
    (funext fun t ↦ cable_snd_apply T D i j t 1)

end Linking

/-! ### The cables of the library -/

/-- The cable `Lasagna.cable` of a link in the 3-sphere, with copies of one direction only, has the
points of a cable. -/
theorem exists_carrier_lasagnaCable {n : ℕ}
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (T : Knot.Tube L)
    (a : Fin n → ℕ) :
    ∃ D : ∀ i, Discs (a i), (Lasagna.cable T (a, 0)).carrier = (cable T D).1.carrier := by
  choose D hD using fun i ↦ exists_discs (k := a i) ⟨fun j ↦ Lasagna.copyRadius j, fun _ _ h ↦
    Fin.ext (Lasagna.Strand.copyRadius_injective (Complex.ofReal_injective h))⟩
  refine ⟨D, ?_⟩
  ext x
  rw [mem_carrier_cable]
  constructor
  · rintro ⟨_, ⟨⟨i, j | j⟩, t, c, hc, rfl⟩, rfl⟩
    · refine ⟨i, j, t, ?_⟩
      rw [hD]
      simp [Lasagna.strandCurve, Lasagna.Strand.direction, Lasagna.Strand.point]
      rfl
    · exact j.elim0
  · rintro ⟨i, j, t, rfl⟩
    refine ⟨_, ⟨⟨i, Sum.inl j⟩, t, 1, one_pos, rfl⟩, ?_⟩
    rw [hD]
    simp [Lasagna.strandCurve, Lasagna.Strand.direction, Lasagna.Strand.point]
    rfl

/-- The bands of a tube frame its link, and the bands of their cable `Skein.cable` have the
components of a cable of the tube as cores. -/
theorem exists_skeinCable {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M] {n : ℕ}
    {L : Knot.Link (𝓡 3) M n} (T : Knot.Tube L) (a : Fin n → ℕ) :
    ∃ (D : ∀ i, Discs (a i)) (b : Fin (∑ i, a i) → ℝ × ℝ → M), Skein.IsBandFamily (𝓡 3) b ∧
      (Skein.cable (𝓡 3) (fun i p ↦ T i (2 * Real.pi * p.1, (p.2 : ℂ))) a : Set M) =
        Skein.bandSet b ∧
      ∀ c t, b c (t, 0) = (cable T D).1 c (2 * Real.pi * t) := by
  have hT := T.isBandFamily Function.injective_id
  choose D hD using fun i ↦ exists_discs (k := a i)
    ⟨fun j ↦ (Skein.stripCentre (a i) j : ℂ), fun j j' h ↦ by
      have hlt : StrictMono fun j : Fin (a i) ↦ Skein.stripCentre (a i) j := fun j j' h ↦ by
        linarith [Skein.stripCentre_add_lt_sub (Nat.zero_lt_of_lt j.2) h,
          Skein.stripWidth_pos (Nat.zero_lt_of_lt j.2)]
      exact hlt.injective (Complex.ofReal_injective h)⟩
  refine ⟨D, Skein.cableBands _ a, hT.cableBands a, Skein.coe_cable_eq_bandSet_cableBands hT a,
    fun c t ↦ ?_⟩
  obtain ⟨⟨i, j⟩, rfl⟩ := finSigmaFinEquiv.surjective c
  rw [FurtherNotions.FlatCrossing.cableBands_apply, cable_fst_apply, hD, mul_zero, add_zero]
  rfl

end Published2.FramedCable.TubeSanity
