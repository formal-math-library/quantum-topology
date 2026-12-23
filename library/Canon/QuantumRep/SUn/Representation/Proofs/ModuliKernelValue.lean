/-
The classes that act trivially on the moduli space of flat SU(n) connections.
-/
import Canon.Bridge.Proofs.Surface.DehnNielsenBaer.Inner
import Canon.Bridge.Proofs.Surface.PunctureNormal.SmoothClass
import Canon.Lemmas.FurtherTheory.Faithful.Marking.Push
import Canon.Lemmas.QuantisationTheory.HyperellipticKernel.Extension
import Canon.QuantumRep.SUn.Representation.Proofs.HyperellipticKernel
import Canon.QuantumRep.SUn.Representation.Proofs.Kernel.Forms

/-!
# The kernel of the action on the moduli space

An automorphism of the extension that fixes the moduli space of flat `SU(n)` connections is, on
the surface group, inner or, for `g = n = 2`, inner after an inversion of the generators.  A class
inducing an inner one is trivial, by the theorem of Baer.  For `d = 1` the inversion moves one
point, given by quaternions.  So the classes acting trivially are the identity and, for
`(g, n, d) = (2, 2, 0)` alone, the hyperelliptic class.

Route: `LowDimensionalTopology.SUn.exists_conj_or_hyperelliptic` for the trace-fixing endomorphisms,
`Surface.IsOfType.isotopicThrough_one_of_conj` for the injectivity.

## Main results

* `QuantumRep.SUn.moduliKernel_eq_singleton`: outside `(g, n, d) = (2, 2, 0)`.
* `QuantumRep.SUn.moduliKernel_eq_pair`: for `(g, n, d) = (2, 2, 0)`.
-/

open FurtherTheory.Faithful.Marking FlatConnection QuantisationTheory.HyperellipticKernel
open scoped Manifold ContDiff

noncomputable section

namespace QuantumRep.SUn

variable {g n : ℕ} {d : ZMod n}

/-- The element of the extension to which the inversion of the handles sends a generator. -/
def invertedWord (i : Fin g × Fin 2) : SurfaceGroupExtension g :=
  let x : Fin g × Fin 2 → SurfaceGroupExtension g := fun j => PresentedGroup.of (some j)
  let u := if (i.1 : ℕ) = 0 then x (i.1, 1) * x (i.1, 0) else x (i.1, 0) * x (i.1, 1)
  u * (x i)⁻¹ * u⁻¹

/-- An automorphism that fixes the moduli space is inner on the surface group or, for `g = n = 2`,
inner after the inversion of the handles. -/
theorem conj_or_invertedWord_of_fixes (hg : 2 ≤ g) (hn : 2 ≤ n)
    {α : SurfaceGroupExtension.centreAut g} (hα : ∀ x : SpecialUnitaryModuli g n d, α • x = x) :
    (∃ c, ∀ y, SurfaceGroupExtension.toSurfaceGroup g
      ((α : MulAut (SurfaceGroupExtension g)) y) =
        c * SurfaceGroupExtension.toSurfaceGroup g y * c⁻¹) ∨
    (g = 2 ∧ n = 2 ∧ ∃ c, ∀ i, SurfaceGroupExtension.toSurfaceGroup g
      ((α : MulAut (SurfaceGroupExtension g)) (PresentedGroup.of (some i))) =
        c * SurfaceGroupExtension.toSurfaceGroup g (invertedWord i) * c⁻¹) := by
  obtain ⟨p, rfl⟩ : ∃ p, g = p + 1 + 1 := ⟨g - 2, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + 1 := ⟨n - 2, by omega⟩
  let r := Canon.SurfaceWord.orientableWord (p + 1 + 1)
  have hr : FreeGroup.mk (surfaceWord (p + 1 + 1)) = r := LowDimensionalTopology.SUn.mk_surfaceWord _
  let ι : PresentedGroup {r} →* PresentedGroup {FreeGroup.mk (surfaceWord (p + 1 + 1))} :=
    PresentedGroup.toGroup (f := fun i => PresentedGroup.of i) fun s hs => by
      rw [Set.mem_singleton_iff.1 hs, ← hr,
        show FreeGroup.lift (fun i => PresentedGroup.of (rels := {FreeGroup.mk _}) i) =
          PresentedGroup.mk _ from FreeGroup.ext_hom _ _ fun i => by
            rw [FreeGroup.lift_apply_of]; rfl]
      exact PresentedGroup.one_of_mem (Set.mem_singleton _)
  have hof : ∀ i, ι (PresentedGroup.of i) =
      SurfaceGroupExtension.toSurfaceGroup _ (PresentedGroup.of (some i)) := fun i => by
    simp [ι, SurfaceGroupExtension.toSurfaceGroup]
  have hι : ∀ v, ι (PresentedGroup.mk _ v) =
      SurfaceGroupExtension.toSurfaceGroup _
        (PresentedGroup.mk (surfaceExtensionRels _) (FreeGroup.map some v)) :=
    DFunLike.congr_fun (f := ι.comp (PresentedGroup.mk _))
      (g := ((SurfaceGroupExtension.toSurfaceGroup _).comp (PresentedGroup.mk _)).comp
        (FreeGroup.map some))
      (FreeGroup.ext_hom _ _ fun i => by
        rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.comp_apply, FreeGroup.map.of]
        exact hof i)
  have hJ : SurfaceGroupExtension.toSurfaceGroup (p + 1 + 1)
      (SurfaceGroupExtension.centre (p + 1 + 1)) = 1 := PresentedGroup.toGroup.of _
  obtain ⟨φ, hφ, htf⟩ := LowDimensionalTopology.SUn.exists_traceFixing α hα (r := r) hr
  have key : ∀ i, SurfaceGroupExtension.toSurfaceGroup _
      ((α : MulAut (SurfaceGroupExtension (p + 1 + 1))) (PresentedGroup.of (some i))) =
        ι (φ (PresentedGroup.of i)) := fun i => by
    obtain ⟨v, e, hv⟩ := LowDimensionalTopology.SUn.exists_word_mul_centre
      ((α : MulAut (SurfaceGroupExtension (p + 1 + 1)))
        (PresentedGroup.mk _ (FreeGroup.map some (.of i))))
    rw [show PresentedGroup.of i = PresentedGroup.mk {r} (.of i) from rfl, hφ _ v e hv, hι]
    rw [FreeGroup.map.of] at hv
    change SurfaceGroupExtension.toSurfaceGroup _ ((α : MulAut (SurfaceGroupExtension (p + 1 + 1)))
      (PresentedGroup.mk _ (FreeGroup.of (some i)))) = _
    rw [hv, map_mul, map_zpow, hJ, one_zpow, mul_one]
  rcases LowDimensionalTopology.SUn.exists_conj_or_hyperelliptic
    (LowDimensionalTopology.SUn.centreScalar_pow d) htf with ⟨v, hv⟩ | ⟨hp, hm, v, hv⟩
  · refine .inl ⟨ι v, DFunLike.congr_fun (f := (SurfaceGroupExtension.toSurfaceGroup _).comp
      (α : MulAut (SurfaceGroupExtension (p + 1 + 1))).toMonoidHom)
      (g := (MulAut.conj (ι v)).toMonoidHom.comp (SurfaceGroupExtension.toSurfaceGroup _))
      (PresentedGroup.ext fun o => ?_)⟩
    change SurfaceGroupExtension.toSurfaceGroup _
      ((α : MulAut (SurfaceGroupExtension (p + 1 + 1))) _) = ι v * _ * (ι v)⁻¹
    rcases o with - | i
    · rw [show (α : MulAut (SurfaceGroupExtension (p + 1 + 1))) (PresentedGroup.of none) =
        SurfaceGroupExtension.centre _ from α.2, hJ,
        show SurfaceGroupExtension.toSurfaceGroup _ (PresentedGroup.of none) = 1 from hJ,
        mul_one, mul_inv_cancel]
    · rw [key, hv, map_mul, map_mul, map_inv, hof]
  · refine .inr ⟨by omega, by omega, ι v, fun i => ?_⟩
    rw [key, hv, map_mul, map_mul, map_inv]
    congr 2
    unfold Canon.CharacterVariety.CharacterRigidity.hyperellipticImage invertedWord
    dsimp only
    split_ifs <;> simp only [map_mul, map_inv, hof]

/-- The quaternion `i`. -/
private def unitI : Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  ⟨!![Complex.I, 0; 0, -Complex.I],
    Matrix.mem_specialUnitaryGroup_iff.2 ⟨Matrix.mem_unitaryGroup_iff.2 (by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.star_apply]),
      by simp [Matrix.det_fin_two]⟩⟩

/-- The quaternion `j`. -/
private def unitJ : Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  ⟨!![0, 1; -1, 0],
    Matrix.mem_specialUnitaryGroup_iff.2 ⟨Matrix.mem_unitaryGroup_iff.2 (by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.star_apply]),
      by simp [Matrix.det_fin_two]⟩⟩

/-- The quaternion `(1 + i + j + k) / 2`. -/
private def unitC : Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  ⟨!![⟨1/2, 1/2⟩, ⟨1/2, 1/2⟩; ⟨-1/2, 1/2⟩, ⟨1/2, -1/2⟩],
    Matrix.mem_specialUnitaryGroup_iff.2 ⟨Matrix.mem_unitaryGroup_iff.2 (by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.star_apply, Complex.ext_iff] <;> norm_num),
      by simp [Matrix.det_fin_two, Complex.ext_iff]; norm_num⟩⟩

/-- The holonomy `i, j, C, C` with `-1` round the puncture. -/
private def quaternionHolonomy : Option (Fin 2 × Fin 2) → Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  fun o => o.elim (specialUnitaryCentre 2 (1 : ZMod 2)).1
    fun i => if i.1 = 0 then (if i.2 = 0 then unitI else unitJ) else unitC

/-- The central element of `SU(2)` in degree one is `-1`. -/
private theorem coe_centre_one :
    ((specialUnitaryCentre 2 (1 : ZMod 2)).1 : Matrix.specialUnitaryGroup (Fin 2) ℂ).1 = -1 := by
  rw [LowDimensionalTopology.SUn.coe_specialUnitaryCentre, LowDimensionalTopology.SUn.centreScalar]
  norm_num [Complex.exp_pi_mul_I, ZMod.val_one]

/-- The inverse of `i`. -/
private theorem coe_inv_unitI : (unitI⁻¹).1 = !![-Complex.I, 0; 0, Complex.I] := by
  rw [show (unitI⁻¹).1 = star unitI.1 from rfl]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [unitI, Matrix.star_apply]

/-- The inverse of `j`. -/
private theorem coe_inv_unitJ : (unitJ⁻¹).1 = !![0, -1; 1, 0] := by
  rw [show (unitJ⁻¹).1 = star unitJ.1 from rfl]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [unitJ, Matrix.star_apply]

/-- The inverse of `(1 + i + j + k) / 2`. -/
private theorem coe_inv_unitC :
    (unitC⁻¹).1 = !![⟨1/2, -1/2⟩, ⟨-1/2, -1/2⟩; ⟨1/2, -1/2⟩, ⟨1/2, 1/2⟩] := by
  rw [show (unitC⁻¹).1 = star unitC.1 from rfl]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [unitC, Matrix.star_apply, Complex.ext_iff] <;> norm_num

/-- The quaternion holonomy is one of degree one. -/
private theorem quaternionHolonomy_mem :
    quaternionHolonomy ∈ centralHolonomyVariety 2 _ (specialUnitaryCentre 2 (1 : ZMod 2)) := by
  refine ⟨?_, rfl⟩
  rintro s (rfl | ⟨i, rfl⟩)
  · simp [quaternionHolonomy, surfaceWord, List.finRange_succ, FreeGroup.map.mk, FreeGroup.lift_mk]
    rw [mul_inv_eq_one]
    apply Subtype.ext
    simp only [Submonoid.coe_mul, coe_centre_one]
    rw [coe_inv_unitI, coe_inv_unitJ]
    simp [unitI, unitJ, Matrix.one_fin_two]
  · have hcomm : quaternionHolonomy (some i) * quaternionHolonomy none =
        quaternionHolonomy none * quaternionHolonomy (some i) :=
      Subgroup.mem_center_iff.1 (specialUnitaryCentre 2 (1 : ZMod 2)).2 _
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
    rw [← hcomm]
    group

/-- At a point of the moduli space fixed by an automorphism the automorphism keeps traces. -/
theorem trace_apply_of_smul_eq {α : SurfaceGroupExtension.centreAut g}
    (ρ : centralHolonomyVariety g _ (specialUnitaryCentre n d))
    (h : α • (Quotient.mk'' ρ : SpecialUnitaryModuli g n d) = Quotient.mk'' ρ)
    (y : SurfaceGroupExtension g) :
    (PresentedGroup.toGroup ρ.2.1 ((α : MulAut (SurfaceGroupExtension g)) y)).1.trace =
      (PresentedGroup.toGroup ρ.2.1 y).1.trace := by
  obtain ⟨k, hk⟩ := Quotient.exact' h
  let R := PresentedGroup.toGroup ρ.2.1
  have hR : R.comp α⁻¹.1.toMonoidHom =
      (MulAut.conj (ConjAct.ofConjAct k)).toMonoidHom.comp R :=
    PresentedGroup.ext fun o => by
      have := congrFun (congrArg Subtype.val hk) o
      show R (α⁻¹.1 (PresentedGroup.of o)) = ConjAct.ofConjAct k * R (PresentedGroup.of o) * _
      rw [show R (PresentedGroup.of o) = ρ.1 o from PresentedGroup.toGroup.of _]
      exact this.symm
  have e := DFunLike.congr_fun hR ((α : MulAut (SurfaceGroupExtension g)) y)
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
    Subgroup.coe_inv, MulAut.inv_apply_self] at e
  rw [e, Submonoid.coe_mul, Submonoid.coe_mul, Matrix.trace_mul_cycle, ← Submonoid.coe_mul,
    inv_mul_cancel, Submonoid.coe_one, one_mul]

/-- A sign times a conjugate of the matrix of an element. -/
private theorem exists_sign (R : SurfaceGroupExtension 2 →* Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (hR : (R (SurfaceGroupExtension.centre 2)).1 = -1) {b w v : SurfaceGroupExtension 2}
    (h : SurfaceGroupExtension.toSurfaceGroup 2 v =
      SurfaceGroupExtension.toSurfaceGroup 2 b * SurfaceGroupExtension.toSurfaceGroup 2 w *
        (SurfaceGroupExtension.toSurfaceGroup 2 b)⁻¹) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
      (R v).1 = s • ((R b).1 * (R w).1 * ((R b)⁻¹).1) := by
  have hk : (b * w * b⁻¹)⁻¹ * v ∈ (SurfaceGroupExtension.toSurfaceGroup 2).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul, map_mul, map_inv, h, inv_mul_cancel]
  obtain ⟨e, he⟩ := Subgroup.mem_zpowers_iff.1 (ker_toSurfaceGroup_le_zpowers 2 hk)
  rw [eq_inv_mul_iff_mul_eq] at he
  rw [← he, map_mul, map_mul, map_mul, map_inv, map_zpow]
  have hzz : R (SurfaceGroupExtension.centre 2) * R (SurfaceGroupExtension.centre 2) = 1 :=
    Subtype.ext (by simp [hR])
  rcases Int.even_or_odd e with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · refine ⟨1, .inl rfl, ?_⟩
    rw [← two_mul, zpow_mul, zpow_two, hzz, one_zpow, mul_one, one_smul]
    rfl
  · refine ⟨-1, .inr rfl, ?_⟩
    rw [zpow_add_one, zpow_mul, zpow_two, hzz, one_zpow, one_mul, Submonoid.coe_mul, hR]
    simp [Submonoid.coe_mul]

/-- The inverted handles at the quaternion holonomy. -/
private theorem invertedWord_quaternionHolonomy
    (R : SurfaceGroupExtension 2 →* Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (hR : ∀ i, R (PresentedGroup.of (some i)) = quaternionHolonomy (some i)) :
    (R (invertedWord (0, 0))).1 = unitI.1 ∧ (R (invertedWord (0, 1))).1 = unitJ.1 ∧
      (R (invertedWord (1, 0))).1 = (unitC⁻¹).1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [invertedWord, map_mul, map_inv, mul_inv_rev, hR, quaternionHolonomy,
      Option.elim_some, Fin.isValue, Fin.val_zero, Fin.val_one, one_ne_zero,
      ↓reduceIte]
  · simp only [Submonoid.coe_mul, coe_inv_unitI, coe_inv_unitJ]
    simp [unitI, unitJ]
  · simp only [Submonoid.coe_mul, coe_inv_unitI, coe_inv_unitJ]
    simp [unitI, unitJ]
  · rw [show unitC * unitC * unitC⁻¹ * (unitC⁻¹ * unitC⁻¹) = unitC⁻¹ by group]

/-- The traces that separate the quaternion holonomy from its inversion up to signs. -/
private theorem not_trace_signs {s₀ s₁ s₂ : ℂ} (h₀ : s₀ = 1 ∨ s₀ = -1) (h₁ : s₁ = 1 ∨ s₁ = -1)
    (h₂ : s₂ = 1 ∨ s₂ = -1) (e₂ : s₂ * ((unitC⁻¹).1).trace = unitC.1.trace)
    (e₀ : s₀ * s₂ * (unitI.1 * (unitC⁻¹).1).trace = (unitI.1 * unitC.1).trace)
    (e₁ : s₁ * s₂ * (unitJ.1 * (unitC⁻¹).1).trace = (unitJ.1 * unitC.1).trace)
    (e₃ : s₀ * s₁ * s₂ * (unitI.1 * unitJ.1 * (unitC⁻¹).1).trace =
      (unitI.1 * unitJ.1 * unitC.1).trace) : False := by
  rw [coe_inv_unitC] at e₀ e₁ e₂ e₃
  rcases h₀ with rfl | rfl <;> rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;>
    simp [unitI, unitJ, unitC, Matrix.trace_fin_two, Complex.ext_iff] at e₀ e₁ e₂ e₃ <;>
    linarith

/-- For `(g, n, d) = (2, 2, 1)` an automorphism that inverts the handles moves the point with
holonomy `i, j, C, C`, where `C = (1 + i + j + k) / 2`. -/
theorem exists_smul_ne_of_invertedWord (α : SurfaceGroupExtension.centreAut 2)
    (h : ∃ c, ∀ i, SurfaceGroupExtension.toSurfaceGroup 2
      ((α : MulAut (SurfaceGroupExtension 2)) (PresentedGroup.of (some i))) =
        c * SurfaceGroupExtension.toSurfaceGroup 2 (invertedWord i) * c⁻¹) :
    ∃ x : SpecialUnitaryModuli 2 2 (1 : ZMod 2), α • x ≠ x := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨b, rfl⟩ := surjective_toSurfaceGroup 2 c
  refine ⟨Quotient.mk'' ⟨quaternionHolonomy, quaternionHolonomy_mem⟩, fun hfix => ?_⟩
  have htr := trace_apply_of_smul_eq _ hfix
  set R := PresentedGroup.toGroup quaternionHolonomy_mem.1
  have hval : ∀ i, R (PresentedGroup.of (some i)) = quaternionHolonomy (some i) := fun i =>
    PresentedGroup.toGroup.of _
  have hRJ : (R (SurfaceGroupExtension.centre 2)).1 = -1 := by
    rw [show R (SurfaceGroupExtension.centre 2) = quaternionHolonomy none from
      PresentedGroup.toGroup.of _]
    exact coe_centre_one
  obtain ⟨hI', hJ', hC'⟩ := invertedWord_quaternionHolonomy R hval
  obtain ⟨s₀, hs₀, h₀⟩ := exists_sign R hRJ (hc (0, 0))
  obtain ⟨s₁, hs₁, h₁⟩ := exists_sign R hRJ (hc (0, 1))
  obtain ⟨s₂, hs₂, h₂⟩ := exists_sign R hRJ (hc (1, 0))
  rw [hI'] at h₀
  rw [hJ'] at h₁
  rw [hC'] at h₂
  have hconj : ∀ M N : Matrix (Fin 2) (Fin 2) ℂ,
      (R b).1 * M * ((R b)⁻¹).1 * ((R b).1 * N * ((R b)⁻¹).1) =
        (R b).1 * (M * N) * ((R b)⁻¹).1 := fun M N => by
    have hbb : ((R b)⁻¹).1 * (R b).1 = 1 := by
      rw [← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one]
    rw [mul_assoc ((R b).1 * M), ← mul_assoc ((R b)⁻¹).1, ← mul_assoc ((R b)⁻¹).1, hbb, one_mul]
    simp only [mul_assoc]
  have htc : ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
      ((R b).1 * M * ((R b)⁻¹).1).trace = M.trace := fun M => by
    rw [Matrix.trace_mul_cycle, ← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one, one_mul]
  have e₂ := htr (PresentedGroup.of (some (1, 0)))
  have e₀ := htr (PresentedGroup.of (some (0, 0)) * PresentedGroup.of (some (1, 0)))
  have e₁ := htr (PresentedGroup.of (some (0, 1)) * PresentedGroup.of (some (1, 0)))
  have e₃ := htr (PresentedGroup.of (some (0, 0)) * PresentedGroup.of (some (0, 1)) *
    PresentedGroup.of (some (1, 0)))
  have h00 : quaternionHolonomy (some (0, 0)) = unitI := rfl
  have h01 : quaternionHolonomy (some (0, 1)) = unitJ := rfl
  have h10 : quaternionHolonomy (some (1, 0)) = unitC := rfl
  simp only [map_mul, Submonoid.coe_mul, h₀, h₁, h₂, hval, h00, h01, h10, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, hconj, Matrix.trace_smul, htc, smul_eq_mul] at e₀ e₁ e₂ e₃
  exact not_trace_signs hs₀ hs₁ hs₂ (by linear_combination e₂) (by linear_combination e₀)
    (by linear_combination e₁) (by linear_combination e₃)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] (Sg : Surface.ClosedOriented S g) {p : S} {q : ({p}ᶜ : Set S)}
  {μ : Surface.PuncturedExtension p q ≃* SurfaceGroupExtension g}

/-- A class that induces a conjugation of the surface group is trivial. -/
theorem eq_one_of_forgetsTo_of_conj (hg : 2 ≤ g)
    {φ : Surface.Mod Sg.orientation ({p} : Set S)} {a : Surface.Mod Sg.orientation (∅ : Set S)}
    (hφ : ForgetsTo φ a) {α : SurfaceGroupExtension.centreAut g}
    (hα : Surface.Mod.InducesExtensionAut Sg μ φ α)
    (h : ∃ c, ∀ y, SurfaceGroupExtension.toSurfaceGroup g
      ((α : MulAut (SurfaceGroupExtension g)) y) =
        c * SurfaceGroupExtension.toSurfaceGroup g y * c⁻¹) : a = 1 := by
  obtain ⟨f, f₀, hf, rfl, rfl⟩ := hφ
  obtain ⟨c, hc⟩ := h
  obtain ⟨b, rfl⟩ := surjective_toSurfaceGroup g c
  obtain ⟨u, hu, hker, γ, e, he⟩ := exists_surjection_of_induces hg hα
  have hconj : ∀ z, (f : S ≃ₜ S).mulAutFundamentalGroup γ z =
      MulAut.conj (e⁻¹ * u b) z := fun z => by
    obtain ⟨y, rfl⟩ := hu z
    have hy : (b * y * b⁻¹)⁻¹ * (α : MulAut (SurfaceGroupExtension g)) y ∈ u.ker := by
      rw [hker]
      refine ker_toSurfaceGroup_le_zpowers g (MonoidHom.mem_ker.2 ?_)
      simp only [map_mul, map_inv, hc, inv_mul_cancel]
    rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one, he, map_mul, map_mul, map_inv] at hy
    rw [MulAut.conj_apply, mul_inv_rev, inv_inv]
    calc _ = e⁻¹ * (e * (f : S ≃ₜ S).mulAutFundamentalGroup γ (u y) * e⁻¹) * e := by group
      _ = _ := by rw [← hy]; group
  have hiso := Sg.isOfType.isotopicThrough_one_of_conj (one_le_two.trans hg) (f : S ≃ₜ S) γ
    (e⁻¹ * u b).unop⁻¹ fun a => by
      have h2 := congrArg MulOpposite.unop (hconj (MulOpposite.op a))
      simp only [MulAut.conj_apply, MulOpposite.unop_mul, MulOpposite.unop_inv,
        MulOpposite.unop_op] at h2 ⊢
      rw [inv_inv, mul_assoc]
      exact h2
  exact (QuotientGroup.eq_one_iff _).2 (Sg.isOfType.mem_smoothIsotopicToOne_of_homotopic
    (by omega) (hf ▸ hiso.homotopic))

/-- Two classes that act trivially on the moduli space are equal unless one is the identity, and
one other than the identity occurs only for `(g, n, d) = (2, 2, 0)`. -/
theorem eq_of_mem_moduliKernel (hg : 2 ≤ g) (hn : 2 ≤ n)
    {a b : Surface.Mod Sg.orientation (∅ : Set S)} (ha : a ∈ moduliKernel Sg μ n d)
    (hb : b ∈ moduliKernel Sg μ n d) :
    a = 1 ∨ (g = 2 ∧ n = 2 ∧ d = 0) ∧ (b = 1 ∨ a = b) := by
  obtain ⟨φ, hφ, α, hα, hαM⟩ := ha
  obtain ⟨ψ, hψ, β, hβ, hβM⟩ := hb
  rcases conj_or_invertedWord_of_fixes hg hn hαM with h | ⟨rfl, rfl, c, hc⟩
  · exact .inl (eq_one_of_forgetsTo_of_conj Sg hg hφ hα h)
  obtain rfl : d = 0 := by
    by_contra hd
    obtain rfl : d = 1 := by
      revert hd
      clear hαM hβM
      revert d
      decide
    obtain ⟨x, hx⟩ := exists_smul_ne_of_invertedWord α ⟨c, hc⟩
    exact hx (hαM x)
  refine .inr ⟨⟨rfl, rfl, rfl⟩, ?_⟩
  rcases conj_or_invertedWord_of_fixes hg hn hβM with h | ⟨-, -, c', hc'⟩
  · exact .inl (eq_one_of_forgetsTo_of_conj Sg hg hψ hβ h)
  refine .inr (mul_inv_eq_one.1 (eq_one_of_forgetsTo_of_conj Sg hg (φ := φ * ψ⁻¹) ?_
    (inducesExtensionAut_mul hα (inducesExtensionAut_inv hβ))
    ⟨c * c'⁻¹, fun y => ?_⟩))
  · obtain ⟨f, f₀, hf, rfl, rfl⟩ := hφ
    obtain ⟨k, k₀, hk, rfl, rfl⟩ := hψ
    exact ⟨f * k⁻¹, f₀ * k₀⁻¹, by simp [hf, hk], rfl, rfl⟩
  · have hext : (SurfaceGroupExtension.toSurfaceGroup 2).comp
        (α : MulAut (SurfaceGroupExtension 2)).toMonoidHom =
        (MulAut.conj (c * c'⁻¹)).toMonoidHom.comp ((SurfaceGroupExtension.toSurfaceGroup 2).comp
          (β : MulAut (SurfaceGroupExtension 2)).toMonoidHom) := by
      refine PresentedGroup.ext fun o => ?_
      change SurfaceGroupExtension.toSurfaceGroup 2 ((α : MulAut (SurfaceGroupExtension 2)) _) =
        c * c'⁻¹ * SurfaceGroupExtension.toSurfaceGroup 2
          ((β : MulAut (SurfaceGroupExtension 2)) _) * (c * c'⁻¹)⁻¹
      rcases o with - | i
      · rw [show (α : MulAut (SurfaceGroupExtension 2)) (PresentedGroup.of none) =
          PresentedGroup.of none from α.2,
          show (β : MulAut (SurfaceGroupExtension 2)) (PresentedGroup.of none) =
            PresentedGroup.of none from β.2,
          show SurfaceGroupExtension.toSurfaceGroup 2 (PresentedGroup.of none) = 1 from
            PresentedGroup.toGroup.of _, mul_one, mul_inv_cancel]
      · rw [hc, hc']
        group
    have h := DFunLike.congr_fun hext
      (((β⁻¹ : SurfaceGroupExtension.centreAut 2) : MulAut (SurfaceGroupExtension 2)) y)
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
      Subgroup.coe_inv, MulAut.apply_inv_self] at h
    exact h

/-- The identity acts trivially on the moduli space. -/
theorem one_mem_moduliKernel :
    (1 : Surface.Mod Sg.orientation (∅ : Set S)) ∈ moduliKernel Sg μ n d :=
  ⟨1, ⟨1, 1, rfl, rfl, rfl⟩, 1, map_one _, one_smul _⟩

/-- **Outside `(g, n, d) = (2, 2, 0)` only the identity acts trivially on the moduli space.** -/
theorem moduliKernel_eq_singleton (hg : 2 ≤ g) (hn : 2 ≤ n) (h : ¬(g = 2 ∧ n = 2 ∧ d = 0)) :
    moduliKernel Sg μ n d = {1} := by
  refine Set.Subset.antisymm (fun a ha => ?_)
    (Set.singleton_subset_iff.2 (one_mem_moduliKernel Sg))
  rcases eq_of_mem_moduliKernel Sg hg hn ha ha with h' | ⟨h', -⟩
  exacts [h', absurd h' h]

/-- **For `(g, n, d) = (2, 2, 0)` the classes that act trivially on the moduli space are the
identity and the hyperelliptic class.** -/
theorem moduliKernel_eq_pair (Sg : Surface.ClosedOriented S 2) {p : S} {q : ({p}ᶜ : Set S)}
    {μ : Surface.PuncturedExtension p q ≃* SurfaceGroupExtension 2}
    (hμ : MarkingPreservesOrientation Sg.orientation μ)
    {H : Surface.Mod Sg.orientation (∅ : Set S)} (hH : Surface.IsHyperellipticInvolution Sg H) :
    moduliKernel Sg μ 2 (0 : ZMod 2) = {1, H} := by
  have hmem := mem_moduliKernel_of_isHyperellipticInvolution Sg hμ hH
  refine Set.Subset.antisymm (fun a ha => ?_)
    (Set.insert_subset (one_mem_moduliKernel Sg) (Set.singleton_subset_iff.2 hmem))
  rcases eq_of_mem_moduliKernel Sg le_rfl le_rfl ha hmem with h | ⟨-, h | h⟩
  · exact .inl h
  · have h2 := ((Sg.center_mod.2 (Or.inr rfl)).2 H hH).1
    rw [h, orderOf_one] at h2
    norm_num at h2
  · exact .inr h

end QuantumRep.SUn

end
