/-
Automorphisms that fix the moduli space fix the points of Teichmüller space.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Marking.Automorphism
import Canon.Lemmas.FurtherTheory.Faithful.Marking.Intertwined
import Canon.Lemmas.QuantisationTheory.KernelInclusion
import Canon.QuantumRep.SUn.Representation.Proofs.Kernel.Extension
import Canon.QuantumRep.SUn.Representation.Proofs.Kernel.Forms

/-!
# The moduli kernel on Teichmüller space

An automorphism of the central extension that fixes the moduli space is, on the surface group,
inner or in genus two inner after the hyperelliptic involution.  At a point of Teichmüller space
the latter is intertwined by one minus the inverse of the separating curve, whose determinant is
not zero because the curve and its conjugate by a generator do not commute, and is positive
because both markings have positive area.

## Main result

* `LowDimensionalTopology.SUn.sameMarkedStructure_comp_of_fixes`
-/

open Matrix FlatConnection Canon.CharacterVariety QuantumRep.SUn Canon.SurfaceWord
  Canon.CharacterVariety.HandlebodyDensity Canon.CharacterVariety.CharacterRigidity
open scoped Manifold ContDiff MatrixGroups commutatorElement

noncomputable section

namespace LowDimensionalTopology.SUn

variable {g n : ℕ} {d : ZMod n}

/-- For a faithful real representation of the genus two group one minus the inverse of the
separating curve is invertible. -/
theorem det_sub_commutator_ne_zero {h : CharacterRigidity.SurfaceGroup 2 →* SL(2, ℝ)}
    (hinj : Function.Injective h) :
    (1 - (h (firstHandle 1 handleCommutator)⁻¹).1).det ≠ 0 := by
  set A := h (firstHandle 1 (.of 0))
  set C := h (firstHandle 1 handleCommutator)⁻¹
  set N := 1 - C.1 with hN
  intro hdet
  have htr : N.trace = 0 := by
    have h1 : N.det = 2 - C.1.trace := by
      rw [det_fin_two, trace_fin_two, hN]
      simp
      linear_combination det_eq C
    rw [hN, trace_sub, trace_one, Fintype.card_fin]
    push_cast
    linarith
  have hsq : N * N = 0 := by
    rw [det_fin_two] at hdet
    rw [trace_fin_two] at htr
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination N 0 0 * htr - hdet
    · linear_combination N 0 1 * htr
    · linear_combination N 1 0 * htr
    · linear_combination N 1 1 * htr - hdet
  set Y := h (firstHandle 1 (.of 1))
  have hC : Y * A * Y⁻¹ * A⁻¹ = C := by
    simp only [C, Y, A, handleCommutator, commutatorElement_def, map_mul, map_inv,
      _root_.mul_inv_rev,
      inv_inv, mul_assoc]
  obtain ⟨h0, -⟩ := conj_inv_mul_one_sub A Y
  rw [hC] at h0
  change _ * N = N * A.1 at h0
  clear_value N
  have hNAN : N * A.1 * N = 0 := by
    rw [← h0, mul_assoc, hsq, mul_zero]
  have hNAiN : N * (A⁻¹).1 * N = 0 := by
    rw [show (A⁻¹).1 = sTr A • 1 - A.1 from eq_sub_of_add_eq' (coe_add_coe_inv A), mul_sub,
      sub_mul, hNAN, Matrix.mul_smul, mul_one, Matrix.smul_mul, hsq, smul_zero, sub_zero]
  have hcomm : Commute (A * C * A⁻¹) C := by
    refine Subtype.ext ?_
    have hC1 : C.1 = 1 - N := by rw [hN, sub_sub_cancel]
    have hAA : A.1 * (A⁻¹).1 = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
    have h1 : A.1 * N * (A⁻¹).1 * N = 0 := by
      rw [mul_assoc A.1, mul_assoc A.1, hNAiN, mul_zero]
    have h2 : N * (A.1 * N * (A⁻¹).1) = 0 := by
      rw [← mul_assoc, ← mul_assoc, hNAN, zero_mul]
    simp only [Matrix.SpecialLinearGroup.coe_mul, hC1, mul_sub, sub_mul, mul_one, one_mul, hAA,
      h1, h2, sub_zero]
    abel
  set c := handleCommutator
  obtain ⟨r, hr, -⟩ := exists_retraction (m := 1) le_rfl
  have hA : A * C * A⁻¹ = h (firstHandle 1 (.of 0 * c⁻¹ * (.of 0)⁻¹)) := by
    simp [A, C, c, map_mul, map_inv]
  have hC' : C = h (firstHandle 1 c⁻¹) := by simp [C, c, map_inv]
  rw [hA, hC'] at hcomm
  have h1 : Commute (FreeGroup.of (0 : Fin 2) * c⁻¹ * (FreeGroup.of 0)⁻¹) c⁻¹ := by
    have := (Commute.of_map hinj hcomm).map r
    rwa [hr, hr] at this
  obtain ⟨k, hk⟩ := handleCommutator_centralizer.1 _ (Commute.inv_right_iff.1 h1)
  simp only at hk
  have hk' : FreeGroup.of (0 : Fin 2) * c * (FreeGroup.of 0)⁻¹ = c ^ (-k) := by
    rw [_root_.zpow_neg, hk]
    group
  obtain rfl : k = -1 := by linarith [handleCommutator_centralizer.2 _ _ hk']
  rw [neg_neg, zpow_one] at hk'
  obtain ⟨j, hj⟩ := handleCommutator_centralizer.1 _
    (commute_iff_eq _ _ |>.2 (mul_inv_eq_iff_eq_mul.1 hk'))
  let f : FreeGroup (Fin 2) →* Multiplicative ℤ :=
    FreeGroup.lift fun i => Multiplicative.ofAdd (if i = 0 then 1 else 0)
  have hf := congrArg f hj
  simp [f, handleCommutator, map_commutatorElement] at hf
  exact absurd (congrArg Multiplicative.toAdd hf) (by simp)

/-- **The kernel on Teichmüller space.**  For `g, n ≥ 2` an automorphism of the extension that
fixes every point of the moduli space fixes every point of Teichmüller space. -/
theorem sameMarkedStructure_comp_of_fixes (hg : 2 ≤ g) (hn : 2 ≤ n)
    (α : SurfaceGroupExtension.centreAut g)
    (hα : ∀ x : SpecialUnitaryModuli g n d, α • x = x)
    {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h) :
    SameMarkedStructure h (h.comp α.1.toMonoidHom) := by
  obtain ⟨p, rfl⟩ : ∃ p, g = p + 1 + 1 := ⟨g - 2, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q, n = q + 1 + 1 := ⟨n - 2, by omega⟩
  obtain ⟨φ, hφ, htf⟩ := exists_traceFixing α hα
    (r := Canon.SurfaceWord.orientableWord (p + 1 + 1)) (mk_surfaceWord _)
  have hJ : h (SurfaceGroupExtension.centre (p + 1 + 1)) = 1 := hh.1
  have hrel := PresentedGroup.one_of_mem (rels := surfaceExtensionRels (p + 1 + 1))
    (Set.mem_insert _ _)
  rw [map_mul, map_inv, mul_inv_eq_one, mk_surfaceWord] at hrel
  have hlift : ∀ w, FreeGroup.lift (markedGenerator h) w =
      h (PresentedGroup.mk _ (FreeGroup.map some w)) := DFunLike.congr_fun
    (g := (h.comp (PresentedGroup.mk _)).comp (FreeGroup.map some))
    (FreeGroup.ext_hom _ _ fun x => by simp [markedGenerator, PresentedGroup.of])
  have hkill : ∀ s ∈ ({orientableWord (p + 1 + 1)} : Set _),
      FreeGroup.lift (markedGenerator h) s = 1 := fun s hs => by
    rw [Set.mem_singleton_iff.1 hs, hlift]
    exact (congrArg h hrel).trans hJ
  set hb := PresentedGroup.toGroup hkill
  have hb_mk : ∀ w, hb (PresentedGroup.mk _ w) = h (PresentedGroup.mk _ (FreeGroup.map some w)) :=
    fun w => hlift w
  have key : ∀ x, markedGenerator (h.comp α.1.toMonoidHom) x = hb (φ (PresentedGroup.of x)) := by
    intro x
    obtain ⟨v, e, hv⟩ := exists_word_mul_centre
      (α.1 (PresentedGroup.mk _ (FreeGroup.map some (.of x))))
    rw [show PresentedGroup.of x =
      PresentedGroup.mk {orientableWord (p + 1 + 1)} (.of x) from rfl, hφ _ v e hv, hb_mk]
    show h (α.1 (PresentedGroup.mk _ (FreeGroup.of (some x)))) = _
    rw [← FreeGroup.map.of (f := some) (x := x), hv, map_mul, map_zpow, hJ, _root_.one_zpow,
      mul_one]
  have hh' := FurtherTheory.Faithful.Marking.isTeichmullerPoint_comp hh α
  rcases exists_conj_or_hyperelliptic (centreScalar_pow d) htf with ⟨u, hu⟩ | ⟨hp, -, u, hu⟩
  · refine sameMarkedStructure_of_intertwines hh hh' (M := (hb u).1)
      (by rw [(hb u).2]; exact one_ne_zero) fun x => ?_
    rw [key, hu, ← Matrix.SpecialLinearGroup.coe_mul, ← Matrix.SpecialLinearGroup.coe_mul,
      map_mul, map_mul, map_inv, inv_mul_cancel_right,
      show hb (PresentedGroup.of x) = markedGenerator h x from PresentedGroup.toGroup.of _]
  subst hp
  have hinj : Function.Injective hb := (injective_iff_map_eq_one hb).2 fun y hy => by
    obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ y
    rw [hb_mk] at hy
    have hmem : PresentedGroup.mk _ (FreeGroup.map some w) ∈
      (Subgroup.center SL(2, ℝ)).comap h := by
      rw [Subgroup.mem_comap, hy]
      exact one_mem _
    rw [hh.2.1] at hmem
    obtain ⟨k, hk⟩ := hmem
    let toS : SurfaceGroupExtension 2 →* CharacterRigidity.SurfaceGroup 2 := PresentedGroup.toGroup
      (f := fun o => o.elim 1 fun x => PresentedGroup.of x) fun s hs => by
        have hl : ∀ v, FreeGroup.lift (fun o => o.elim (1 : CharacterRigidity.SurfaceGroup 2)
          fun x =>
            PresentedGroup.of x) (FreeGroup.map some v) = PresentedGroup.mk _ v :=
          DFunLike.congr_fun (f := (FreeGroup.lift _).comp (FreeGroup.map some))
            (g := PresentedGroup.mk _) (FreeGroup.ext_hom _ _ fun x => by
              simp [PresentedGroup.of])
        rcases hs with rfl | ⟨x, rfl⟩
        · rw [map_mul, map_inv, hl, FreeGroup.lift_apply_of, Option.elim_none, inv_one, mul_one,
            mk_surfaceWord]
          exact PresentedGroup.one_of_mem (Set.mem_singleton _)
        · simp
    have hw : toS (PresentedGroup.mk _ (FreeGroup.map some w)) = PresentedGroup.mk _ w :=
      DFunLike.congr_fun (f := (toS.comp (PresentedGroup.mk _)).comp (FreeGroup.map some))
        (g := PresentedGroup.mk _) (FreeGroup.ext_hom _ _ fun x => by
          simp only [MonoidHom.comp_apply, FreeGroup.map.of]
          exact PresentedGroup.toGroup.of _) w
    rw [← hw, ← hk, map_zpow,
      show toS (SurfaceGroupExtension.centre 2) = 1 from PresentedGroup.toGroup.of _,
      _root_.one_zpow]
  set N := 1 - (hb (firstHandle 1 handleCommutator)⁻¹).1
  set a := hb u
  refine sameMarkedStructure_of_intertwines hh hh' (M := a.1 * N)
    (by rw [det_mul, a.2, one_mul]; exact det_sub_commutator_ne_zero hinj) fun x => ?_
  have hH : (hb (hyperellipticImage x)).1 * N = N * (hb (PresentedGroup.of x)).1 := by
    obtain ⟨h0, h1⟩ := conj_inv_mul_one_sub (hb (.of ((0 : Fin 2), (0 : Fin 2))))
      (hb (.of ((0 : Fin 2), (1 : Fin 2))))
    obtain ⟨h2, h3⟩ := conj_inv_mul_one_sub (hb (.of ((1 : Fin 2), (1 : Fin 2))))
      (hb (.of ((1 : Fin 2), (0 : Fin 2))))
    have e0 : firstHandle 1 handleCommutator = ⁅
        (PresentedGroup.of (0, 0) : CharacterRigidity.SurfaceGroup 2),
        (PresentedGroup.of (0, 1) : CharacterRigidity.SurfaceGroup 2)⁆ := by
      simp [handleCommutator, map_commutatorElement]
    have e1 := eq_inv_of_mul_eq_one_right commutator_mul_commutator
    simp only [← map_mul hb, ← map_inv hb] at h0 h1 h2 h3
    rw [show (PresentedGroup.of (0, 1) : CharacterRigidity.SurfaceGroup 2) *
        PresentedGroup.of (0, 0) *
      (PresentedGroup.of (0, 1))⁻¹ * (PresentedGroup.of (0, 0))⁻¹ =
      (firstHandle 1 handleCommutator)⁻¹ by rw [e0, commutatorElement_def]; group] at h0 h1
    rw [show (PresentedGroup.of (1, 0) : CharacterRigidity.SurfaceGroup 2) *
        PresentedGroup.of (1, 1) *
      (PresentedGroup.of (1, 0))⁻¹ * (PresentedGroup.of (1, 1))⁻¹ =
      (firstHandle 1 handleCommutator)⁻¹ by
        rw [e0, ← e1, commutatorElement_def]] at h2 h3
    obtain ⟨i, j⟩ := x
    fin_cases i <;> fin_cases j <;>
      simp only [hyperellipticImage, Fin.zero_eta, Fin.mk_one,
        one_ne_zero, if_true, if_false]
    exacts [h0, h1, h3, h2]
  rw [key, hu, map_mul, map_mul, map_inv, ← mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul,
    inv_mul_cancel_right, Matrix.SpecialLinearGroup.coe_mul, mul_assoc, hH, mul_assoc,
    show hb (PresentedGroup.of x) = markedGenerator h x from PresentedGroup.toGroup.of _]

/-- The classes that act trivially on the moduli space are in the kernel of every level. -/
theorem moduliKernel_subset_iInter_of_two_le {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    {Sg : Surface.ClosedOriented S g} {p : S} {q : ({p}ᶜ : Set S)}
    {μ : Surface.PuncturedExtension p q ≃* SurfaceGroupExtension g} {hg : 2 ≤ g} {hn : 1 ≤ n}
    {hμ : MarkingPreservesOrientation Sg.orientation μ} (hn2 : 2 ≤ n) (Q : QuantumModuli g n d)
    (u : ℕ+ → (SurfaceGroupExtension g →* SL(2, ℝ)) →
      (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
        ({p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ) →ₗ[ℂ]
        ({p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ))
    (hu : ∀ k, Q.IsProjectiveHitchinConnection k (u k))
    (ρ : ∀ k, Surface.Mod Sg.orientation ({p} : Set S) →*
      Equiv.Perm (Q.FlatProjectiveSection k (u k) (hu k)))
    (hρ : ∀ k, Q.IsQuantumRepresentation k (u k) Sg μ hg hn hμ (hu k) (ρ k)) :
    moduliKernel Sg μ n d ⊆
      ⋂ k, {φ₀ : Surface.Mod Sg.orientation (∅ : Set S) |
        ∃ φ ∈ (ρ k).ker, ForgetsTo φ φ₀} :=
  moduliKernel_subset_iInter Q
    (fun α hα _ hh => sameMarkedStructure_comp_of_fixes hg hn2 α hα hh) u hu ρ hρ

end LowDimensionalTopology.SUn
