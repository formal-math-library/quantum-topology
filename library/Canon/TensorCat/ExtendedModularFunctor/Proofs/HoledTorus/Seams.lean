/-
The torus with two round holes, glued from two spheres with three holes along two seams.
-/
import Canon.FurtherNotions.SurfaceUnion.Morphism
import Canon.TensorCat.ExtendedModularFunctor.Proofs.HoledTorus.DiscMaps
import Canon.TensorCat.ExtendedModularFunctor.Proofs.HoledTorus.GlueAnnulus
import Canon.TensorCat.ExtendedModularFunctor.Proofs.HoledTorus.GlueTorus
import Canon.TensorCat.ExtendedModularFunctor.Proofs.HoledTorus.RowMaps
import Canon.TensorCat.ExtendedModularFunctor.Proofs.HoledTorus.Standard
import Canon.TensorCat.ExtendedModularFunctor.Proofs.HoledTorus.TwoSeams

/-!
# The torus with two round holes

Two strips of width `1/2` with a round hole each give two spheres with three holes.  Side by side,
in either order, they give a strip of width one, whose ends glue to a torus with two holes.

## Main definitions

* `StatementNotions.HoledTorus.holes u`: the two holes, with parameters turned by `u`.
* `StatementNotions.HoledTorus.halfShift`: the translation of the torus by `1/2` along the rows.
* `StatementNotions.HoledTorus.twoSeams u`: the two ways to glue.

## Main results

* `StatementNotions.HoledTorus.firstSeam_twoSeams`, `secondSeam_twoSeams`: the two curves.
-/

open Set Metric AlgebraicTopology
open BordismB BordismB.ParametrizedSurface BordismPresentation.ModularFunctor
open FurtherNotions (surfaceSum surfaceSumUnion)

noncomputable section

namespace StatementNotions.HoledTorus

/-! ### The half shift -/

theorem torusPoint_add (ζ ξ : ℂ) : torusPoint (ζ + ξ) = torusPoint ζ + torusPoint ξ := by
  rw [torusPoint_eq_proj, torusPoint_eq_proj, torusPoint_eq_proj, map_add,
    Manifold.FlatTorus.proj_add]

theorem torusPoint_sub_half (ζ : ℂ) :
    torusPoint (ζ - 1 / 2) = torusPoint (ζ + ((1 / 2 : ℝ) : ℂ)) := by
  refine torusPoint_eq_iff.2 ⟨⟨1, ?_⟩, 0, by simp⟩
  simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re]
  norm_num

/-- The translation of the torus by `1/2` along the rows. -/
def halfShift : Manifold.FlatTorus 2 ≃ₜ Manifold.FlatTorus 2 :=
  Homeomorph.addRight (torusPoint (1 / 2))

theorem halfShift_torusPoint (ζ : ℂ) : halfShift (torusPoint ζ) = torusPoint (ζ + 1 / 2) :=
  (torusPoint_add _ _).symm

/-- The translation acts trivially on cohomology. -/
theorem map_halfShift_symm : singularCohomologyB.map ℝ ℝ 1
    (halfShift.symm : C(Manifold.FlatTorus 2, Manifold.FlatTorus 2)) = LinearMap.id := by
  let K : (halfShift.symm : C(Manifold.FlatTorus 2, Manifold.FlatTorus 2)).Homotopy
      (ContinuousMap.id _) :=
    { toFun := fun p => p.2 + -torusPoint ((1 - (p.1 : ℝ) : ℝ) / 2)
      continuous_toFun := continuous_snd.add (continuous_torusPoint.comp (by fun_prop)).neg
      map_zero_left := fun q => by
        show q + -torusPoint _ = q + -torusPoint (1 / 2)
        simp
      map_one_left := fun q => by
        have h0 : torusPoint 0 = 0 := by simpa using torusPoint_add 0 0
        simp [h0] }
  rw [singularCohomologyB.map_eq_of_homotopic ℝ ℝ 1 ⟨K⟩, singularCohomologyB.map_id]

variable (u : Circle)

/-! ### The holes -/

/-- The hole of the left strip. -/
abbrev leftHole : Holes (1 / 2) Unit := roundHole (-(1 / 4)) u

/-- The hole of the right strip. -/
abbrev rightHole : Holes (1 / 2) Unit := roundHole (1 / 4) u

/-- The two holes, with the left strip on the left. -/
abbrev holes : Holes 1 (Unit ⊕ Unit) := (leftHole u).append (rightHole u) (by norm_num)

/-- The two holes, with the left strip on the right. -/
abbrev swappedHoles : Holes 1 (Unit ⊕ Unit) := (rightHole u).append (leftHole u) (by norm_num)

theorem connectedSpace_torus : ConnectedSpace (Manifold.FlatTorus 2) :=
  surjective_torusPoint.connectedSpace continuous_torusPoint

/-- The half shift carries the swapped holes to the holes. -/
theorem isDiscHomeo_halfShift : IsDiscHomeo (S := torus (swappedHoles u)) (T := torus (holes u))
    (_root_.Equiv.sumComm Unit Unit) halfShift := by
  have : ConnectedSpace (torus (swappedHoles u)).surface.carrier := connectedSpace_torus
  refine isDiscHomeo_of_disc (.inl ()) fun k z _ => (halfShift_torusPoint _).trans ?_
  rcases k with k | k
  · show torusPoint ((rightHole u).disc k z - 1 / 2 + 1 / 2) =
      torusPoint ((rightHole u).disc k z + ((1 / 2 : ℝ) : ℂ) - 1 / 2)
    congr 1
    push_cast
    ring
  · show torusPoint ((leftHole u).disc k z + ((1 / 2 : ℝ) : ℂ) - 1 / 2 + 1 / 2) =
      torusPoint ((leftHole u).disc k z - 1 / 2)
    rw [sub_add_comm]
    refine (congrArg torusPoint ?_).trans (torusPoint_sub_half_eq_iff.2 ⟨1, 0, rfl⟩)
    push_cast
    ring

/-! ### The gluings -/

theorem exists_glueSecond :
    ∃ G : Gluing (annulus (swappedHoles u)) (.inl false) (.inl true) (torus (holes u)),
      (∀ ζ : ℂ, ζ.re ∈ Icc (0 : ℝ) 1 →
        G.toFun (StereoSphere.model (expPoint ζ : OnePoint ℂ)) = torusPoint ζ) ∧
        ∀ k, G.keep k = .inr k.swap := by
  obtain ⟨G, hG, hk⟩ := exists_gluing_torus (swappedHoles u)
  obtain ⟨G', hG', hk'⟩ := exists_gluing_comp G (isDiscHomeo_halfShift u) (by
    refine ((congrArg (fun f => Submodule.map f _) map_halfShift_symm).trans ?_).symm
    exact Submodule.map_id _)
  refine ⟨G', fun ζ hζ => ?_, fun k => (hk' k).trans (hk _)⟩
  exact (hG' _).trans ((congrArg halfShift (hG ζ hζ)).trans
    ((halfShift_torusPoint _).trans (by rw [sub_add_cancel])))

/-- The left sphere is standard. -/
def leftStandard : StandardSphere (annulus (leftHole u)) 3 :=
  (exists_standardSphere (-(1 / 4)) u).choose

/-- The right sphere is standard. -/
def rightStandard : StandardSphere (annulus (rightHole u)) 3 :=
  (exists_standardSphere (1 / 4) u).choose

theorem leftStandard_order : (leftStandard u).order 0 = .inl false ∧
    (leftStandard u).order 1 = .inr () ∧ (leftStandard u).order 2 = .inl true :=
  (exists_standardSphere (-(1 / 4)) u).choose_spec

theorem rightStandard_order : (rightStandard u).order 0 = .inl false ∧
    (rightStandard u).order 1 = .inr () ∧ (rightStandard u).order 2 = .inl true :=
  (exists_standardSphere (1 / 4) u).choose_spec

theorem exists_closeSecond :
    ∃ G : Gluing (surfaceSum (annulus (leftHole u)) (annulus (rightHole u)))
      (.inr ((rightStandard u).order 0)) (.inl ((leftStandard u).order 2)) (annulus (holes u)),
      (∀ y, G.toFun y = Sum.elim id (stretch (1 / 2)) y) ∧ ∀ k, G.keep k = appendKeep k := by
  rw [(rightStandard_order u).1, (leftStandard_order u).2.2]
  exact exists_gluing_annulus _ _ _ (surfaceSumUnion _ _)

theorem exists_closeFirst :
    ∃ G : Gluing (surfaceSum (annulus (leftHole u)) (annulus (rightHole u)))
      (.inl ((leftStandard u).order 0)) (.inr ((rightStandard u).order 2))
        (annulus (swappedHoles u)),
      (∀ y, G.toFun y = Sum.elim id (stretch (1 / 2)) y.swap) ∧
        ∀ k, G.keep k = (appendKeep k).swap := by
  rw [(leftStandard_order u).1, (rightStandard_order u).2.2]
  exact exists_gluing_annulus _ _ _ (swappedSplit _ _)

/-- **The torus with two round holes is glued along two seams**, in either order. -/
def twoSeams : TwoSeams (torus (holes u)) where
  left := annulus (leftHole u)
  right := annulus (rightHole u)
  both := surfaceSum (annulus (leftHole u)) (annulus (rightHole u))
  first := annulus (holes u)
  second := annulus (swappedHoles u)
  leftStandard := leftStandard u
  rightStandard := rightStandard u
  union := surfaceSumUnion _ _
  closeSecond := (exists_closeSecond u).choose
  closeFirst := (exists_closeFirst u).choose
  leftStart := .inl false
  rightEnd := .inl true
  rightStart := .inl false
  leftEnd := .inl true
  glueFirst := (exists_gluing_torus (holes u)).choose
  glueSecond := (exists_glueSecond u).choose
  keep_leftStart := by
    rw [(exists_closeSecond u).choose_spec.2, (leftStandard_order u).1]
    rfl
  keep_rightEnd := by
    rw [(exists_closeSecond u).choose_spec.2, (rightStandard_order u).2.2]
    rfl
  keep_rightStart := by
    rw [(exists_closeFirst u).choose_spec.2, (rightStandard_order u).1]
    rfl
  keep_leftEnd := by
    rw [(exists_closeFirst u).choose_spec.2, (leftStandard_order u).2.2]
    rfl
  leftHole := .inl ()
  rightHole := .inr ()
  keep_leftHole := by
    rw [(exists_gluing_torus (holes u)).choose_spec.2, (exists_closeSecond u).choose_spec.2,
      (leftStandard_order u).2.1]
    rfl
  keep_rightHole := by
    rw [(exists_gluing_torus (holes u)).choose_spec.2, (exists_closeSecond u).choose_spec.2,
      (rightStandard_order u).2.1]
    rfl
  keep_keep k := by
    rw [(exists_gluing_torus (holes u)).choose_spec.2, (exists_closeSecond u).choose_spec.2,
      (exists_glueSecond u).choose_spec.2, (exists_closeFirst u).choose_spec.2]
    rcases k with k | k <;> rfl
  toFun_toFun x hx := by
    have hs := (exists_closeSecond u).choose_spec.1
    have hf := (exists_closeFirst u).choose_spec.1
    have ht := (exists_gluing_torus (holes u)).choose_spec.1
    have ht' := (exists_glueSecond u).choose_spec.1
    rw [hs, hf]
    rcases x with x | x
    · obtain ⟨ζ, rfl, ⟨h0, h1⟩, -⟩ := (mem_body_annulus_iff _).1 (inl_mem_body_surfaceSum.1 hx)
      refine (ht ζ ⟨h0, by linarith⟩).trans (Eq.trans ?_
        ((congrArg _ (stretch_expPoint (1 / 2) ζ)).trans (ht' _ ?_)).symm)
      · exact torusPoint_sub_half ζ
      · rw [Complex.add_re, Complex.ofReal_re]
        constructor <;> linarith
    · obtain ⟨ζ, rfl, ⟨h0, h1⟩, -⟩ := (mem_body_annulus_iff _).1 (inr_mem_body_surfaceSum.1 hx)
      refine ((congrArg _ (stretch_expPoint (1 / 2) ζ)).trans (ht _ ?_)).trans
        (Eq.trans ?_ (ht' ζ ⟨h0, by linarith⟩).symm)
      · rw [Complex.add_re, Complex.ofReal_re]
        constructor <;> linarith
      · congr 1
        push_cast
        ring

/-! ### The seams -/

theorem glueFirst_twoSeams {ζ : ℂ} (hζ : ζ.re ∈ Icc (0 : ℝ) 1) :
    (twoSeams u).glueFirst.toFun (StereoSphere.model (expPoint ζ : OnePoint ℂ)) =
      torusPoint (ζ - 1 / 2) :=
  (exists_gluing_torus (holes u)).choose_spec.1 ζ hζ

theorem glueSecond_twoSeams {ζ : ℂ} (hζ : ζ.re ∈ Icc (0 : ℝ) 1) :
    (twoSeams u).glueSecond.toFun (StereoSphere.model (expPoint ζ : OnePoint ℂ)) = torusPoint ζ :=
  (exists_glueSecond u).choose_spec.1 ζ hζ

theorem keep_glueFirst (k : Unit ⊕ Unit) : (twoSeams u).glueFirst.keep k = .inr k :=
  (exists_gluing_torus (holes u)).choose_spec.2 k

theorem keep_glueSecond (k : Unit ⊕ Unit) : (twoSeams u).glueSecond.keep k = .inr k.swap :=
  (exists_glueSecond u).choose_spec.2 k

/-- The left end goes to a line of the torus. -/
theorem image_leftEnd {f : StereoSphere.S2 → Manifold.FlatTorus 2} {c : ℝ}
    (hf : ∀ ζ : ℂ, ζ.re = 0 → f (StereoSphere.model (expPoint ζ : OnePoint ℂ)) =
      torusPoint (ζ + c)) :
    f '' ((fun w : ℂ => StereoSphere.model (w : OnePoint ℂ)) '' sphere 0 1) =
      {q | q 0 = (c : AddCircle (1 : ℝ))} := by
  ext q
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hw
    obtain ⟨ζ, rfl⟩ := exists_expPoint_eq (norm_pos_iff.1 (hw ▸ one_pos))
    rw [norm_expPoint, Real.exp_eq_one_iff, mul_eq_zero_iff_left Real.two_pi_pos.ne'] at hw
    refine (congrFun (hf ζ hw) 0).trans ?_
    show (((ζ + c).re : ℝ) : AddCircle (1 : ℝ)) = _
    rw [Complex.add_re, hw, zero_add, Complex.ofReal_re]
  · intro hq
    obtain ⟨ξ, rfl⟩ := surjective_torusPoint q
    have h0 : (ξ.im * Complex.I : ℂ).re = 0 := by simp
    refine ⟨_, ⟨expPoint (ξ.im * Complex.I), ?_, rfl⟩, (hf _ h0).trans ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_expPoint, h0, mul_zero, Real.exp_zero]
    · rw [torusPoint_eq_coordPoint, torusPoint_eq_coordPoint ξ, Complex.add_re, h0, zero_add,
        Complex.ofReal_re, ← show ((ξ.re : ℝ) : AddCircle (1 : ℝ)) = c from hq]
      simp

/-- The first seam is the line `x = 1/2`. -/
theorem firstSeam_twoSeams :
    (twoSeams u).firstSeam = {q | q 0 = ((1 / 2 : ℝ) : AddCircle (1 : ℝ))} := by
  exact image_leftEnd (c := 1 / 2) fun ζ hζ =>
    (glueFirst_twoSeams u ⟨hζ.ge, hζ.trans_le zero_le_one⟩).trans (torusPoint_sub_half ζ)

/-- The second seam is the line `x = 0`. -/
theorem secondSeam_twoSeams : (twoSeams u).secondSeam = {q | q 0 = 0} := by
  refine image_leftEnd (c := 0) fun ζ hζ =>
    (glueSecond_twoSeams u ⟨hζ.ge, hζ.trans_le zero_le_one⟩).trans ?_
  rw [Complex.ofReal_zero, add_zero]

end StatementNotions.HoledTorus

end
