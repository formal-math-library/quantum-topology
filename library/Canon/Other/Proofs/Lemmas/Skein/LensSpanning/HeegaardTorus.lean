import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Skein.FramedLinkSupport
import Canon.Other.Proofs.Lemmas.Skein.LensSpanning.Shell
import Canon.Other.Proofs.Lemmas.Skein.Torus.LinearAutomorphism

/-!
# The skein algebra of the Heegaard torus acting on the skeins of a lens space

The thickened torus lies in a lens space as the shell of the second solid torus. Its upper half is
a shell in a tube about the core of that torus, and its lower half one in a tube about the core of
the other. A linear relation between skeins of one solid torus is therefore one between products
in the skein algebra of the torus, on the left for the second torus and on the right for the first.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon

namespace Skein.Torus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [T2Space N] [ChartedSpace H N] [IsManifold J ∞ N] {o' : ManifoldOrientation J N}
  {R : Type*} [CommRing R] {A : Rˣ}
  {g : Torus × openUnitInterval → N} {t : Circle × ℂ → N}
  {P : Torus × openUnitInterval → Circle × ℂ}

/-- If the upper half of an embedded thickened torus passes through a map `t` of the solid torus,
the image of a product is the union of the skein of the left factor in that solid torus with the
right factor in the lower half. -/
lemma map_mul_eq_union₂_of_raise (hg : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) J ∞ g)
    (hgi : Function.Injective g)
    (hgo : IsOrientationPreserving (thickeningOrientation orientation) o' g)
    (ht : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) J ∞ t) (hti : Function.Injective t)
    (hto : IsOrientationPreserving SolidTorus.orientation o' t)
    (hP : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ P)
    (hPi : Function.Injective P)
    (hPo : IsOrientationPreserving (thickeningOrientation orientation) SolidTorus.orientation P)
    (hfac : g ∘ raise (F := Torus) = t ∘ P)
    (hlo : IsOrientationPreserving (thickeningOrientation orientation) o'
      (g ∘ lower (F := Torus)))
    (hd : Disjoint (range t) (range (g ∘ lower (F := Torus))))
    (x y : SkeinAlgebra orientation R A) :
    SkeinModule.map R A hg hgi hgo (x * y) = SkeinModule.union₂ R A ht hti hto
      (hg.comp contMDiff_lower) (hgi.comp lower_injective) hlo hd
      (SkeinModule.map R A hP hPi hPo x) y := by
  let F : SkeinAlgebra orientation R A →ₗ[R] SkeinModule o' R A :=
    SkeinModule.map R A hg hgi hgo
  let Q : SkeinAlgebra orientation R A →ₗ[R] SkeinModule SolidTorus.orientation R A :=
    SkeinModule.map R A hP hPi hPo
  let B : SkeinModule SolidTorus.orientation R A →ₗ[R] SkeinAlgebra orientation R A →ₗ[R]
      SkeinModule o' R A :=
    SkeinModule.union₂ R A ht hti hto (hg.comp contMDiff_lower) (hgi.comp lower_injective) hlo hd
  show F (x * y) = B (Q x) y
  induction x using SkeinAlgebra.induction_on with
  | h0 => simp
  | hadd a b ha hb => rw [add_mul, map_add, ha, hb, map_add, map_add, LinearMap.add_apply]
  | hmk r L =>
  induction y using SkeinAlgebra.induction_on with
  | h0 => simp
  | hadd a b ha hb => rw [mul_add, map_add, ha, hb, map_add]
  | hmk s K =>
  simp only [smul_mul_assoc, mul_smul_comm, map_smul, LinearMap.smul_apply,
    SkeinAlgebra.mk_mul_mk]
  congr 2
  change SkeinModule.map R A hg hgi hgo (SkeinModule.mk _ R A (L.stack K)) =
    SkeinModule.union₂ R A ht hti hto (hg.comp contMDiff_lower) (hgi.comp lower_injective) hlo hd
      (SkeinModule.map R A hP hPi hPo (SkeinModule.mk _ R A L)) (SkeinModule.mk _ R A K)
  rw [SkeinModule.map_mk, SkeinModule.map_mk, SkeinModule.union₂_mk]
  refine SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq ?_)
  rw [FramedLink.support_map, FramedLink.stack, FramedLink.support_union,
    FramedLink.support_union, FramedLink.support_map, FramedLink.support_map,
    FramedLink.support_map, FramedLink.support_map, FramedLink.support_map, image_union,
    image_image, image_image, image_image, tangentMap_comp (hg.mdifferentiable (by simp))
      (contMDiff_lower.mdifferentiable (by simp))]
  congr 1
  refine image_congr' fun v => ?_
  have e := congrFun (congrArg (fun f => tangentMap (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) J f) hfac) v
  rw [tangentMap_comp (hg.mdifferentiable (by simp)) (contMDiff_raise.mdifferentiable (by simp)),
    tangentMap_comp (ht.mdifferentiable (by simp)) (hP.mdifferentiable (by simp))] at e
  exact e

/-- If the upper half of an embedded thickened torus passes through a map `t` of the solid torus,
the left factor of a product only matters through its skein in the solid torus. -/
lemma map_mul_eq_of_raise (hg : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) J ∞ g)
    (hgi : Function.Injective g)
    (hgo : IsOrientationPreserving (thickeningOrientation orientation) o' g)
    (ht : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) J ∞ t) (hti : Function.Injective t)
    (hto : IsOrientationPreserving SolidTorus.orientation o' t)
    (hP : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ P)
    (hPi : Function.Injective P)
    (hPo : IsOrientationPreserving (thickeningOrientation orientation) SolidTorus.orientation P)
    (hfac : g ∘ raise (F := Torus) = t ∘ P)
    (hd : Disjoint (range t) (range (g ∘ lower (F := Torus)))) {x x' : SkeinAlgebra orientation R A}
    {c : R} (h : SkeinModule.map R A hP hPi hPo x = c • SkeinModule.map R A hP hPi hPo x')
    (y : SkeinAlgebra orientation R A) :
    SkeinModule.map R A hg hgi hgo (x * y) = c • SkeinModule.map R A hg hgi hgo (x' * y) := by
  have hlo : IsOrientationPreserving (thickeningOrientation orientation) o'
      (g ∘ lower (F := Torus)) := fun p => PreservesOrientationAt.comp (hgo _)
    (isOrientationPreserving_lower orientation p) (hg.mdifferentiableAt (by simp))
    (contMDiff_lower.mdifferentiableAt (by simp))
  have key := fun z => map_mul_eq_union₂_of_raise (A := A) (R := R) hg hgi hgo ht hti hto hP hPi
    hPo hfac hlo hd z y
  rw [key, key, h, map_smul]
  rfl

/-- If the lower half of an embedded thickened torus passes through a map `t` of the solid torus,
the right factor of a product only matters through its skein in the solid torus. -/
lemma map_mul_eq_of_lower (hg : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) J ∞ g)
    (hgi : Function.Injective g)
    (hgo : IsOrientationPreserving (thickeningOrientation orientation) o' g)
    (ht : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) J ∞ t) (hti : Function.Injective t)
    (hto : IsOrientationPreserving SolidTorus.orientation o' t)
    (hP : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ P)
    (hPi : Function.Injective P)
    (hPo : IsOrientationPreserving (thickeningOrientation orientation) SolidTorus.orientation P)
    (hfac : g ∘ lower (F := Torus) = t ∘ P)
    (hd : Disjoint (range t) (range (g ∘ raise (F := Torus)))) {x x' : SkeinAlgebra orientation R A}
    {c : R} (h : SkeinModule.map R A hP hPi hPo x = c • SkeinModule.map R A hP hPi hPo x')
    (y : SkeinAlgebra orientation R A) :
    SkeinModule.map R A hg hgi hgo (y * x) = c • SkeinModule.map R A hg hgi hgo (y * x') := by
  have hlo : IsOrientationPreserving (thickeningOrientation orientation) o'
      (g ∘ raise (F := Torus)) := fun p => PreservesOrientationAt.comp (hgo _)
    (isOrientationPreserving_raise orientation p) (hg.mdifferentiableAt (by simp))
    (contMDiff_raise.mdifferentiableAt (by simp))
  let F : SkeinAlgebra orientation R A →ₗ[R] SkeinModule o' R A :=
    SkeinModule.map R A hg hgi hgo
  let Q : SkeinAlgebra orientation R A →ₗ[R] SkeinModule SolidTorus.orientation R A :=
    SkeinModule.map R A hP hPi hPo
  let B : SkeinModule SolidTorus.orientation R A →ₗ[R] SkeinAlgebra orientation R A →ₗ[R]
      SkeinModule o' R A :=
    SkeinModule.union₂ R A ht hti hto (hg.comp contMDiff_raise) (hgi.comp raise_injective) hlo hd
  suffices key : ∀ x y : SkeinAlgebra orientation R A, F (y * x) = B (Q x) y by
    show F (y * x) = c • F (y * x')
    rw [key, key, show Q x = c • Q x' from h, map_smul, LinearMap.smul_apply]
  intro x y
  induction x using SkeinAlgebra.induction_on with
  | h0 => simp
  | hadd a b ha hb => rw [mul_add, map_add, ha, hb, map_add, map_add, LinearMap.add_apply]
  | hmk r L =>
  induction y using SkeinAlgebra.induction_on with
  | h0 => simp
  | hadd a b ha hb => rw [add_mul, map_add, ha, hb, map_add]
  | hmk s K =>
  simp only [smul_mul_assoc, mul_smul_comm, map_smul, LinearMap.smul_apply,
    SkeinAlgebra.mk_mul_mk]
  rw [smul_comm r s]
  congr 2
  change SkeinModule.map R A hg hgi hgo (SkeinModule.mk _ R A (K.stack L)) =
    SkeinModule.union₂ R A ht hti hto (hg.comp contMDiff_raise) (hgi.comp raise_injective) hlo hd
      (SkeinModule.map R A hP hPi hPo (SkeinModule.mk _ R A L)) (SkeinModule.mk _ R A K)
  rw [SkeinModule.map_mk, SkeinModule.map_mk, SkeinModule.union₂_mk]
  refine SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq ?_)
  rw [FramedLink.support_map, FramedLink.stack, FramedLink.support_union,
    FramedLink.support_union, FramedLink.support_map, FramedLink.support_map,
    FramedLink.support_map, FramedLink.support_map, FramedLink.support_map, image_union,
    image_image, image_image, image_image, tangentMap_comp (hg.mdifferentiable (by simp))
      (contMDiff_raise.mdifferentiable (by simp)), union_comm]
  congr 1
  refine image_congr' fun v => ?_
  have e := congrFun (congrArg (fun f => tangentMap (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) J f) hfac) v
  rw [tangentMap_comp (hg.mdifferentiable (by simp)) (contMDiff_lower.mdifferentiable (by simp)),
    tangentMap_comp (ht.mdifferentiable (by simp)) (hP.mdifferentiable (by simp))] at e
  exact e

end Skein.Torus

namespace LensSpace

open SolidTorus (shell shellRadius tube)
open Skein (thickeningOrientation)
open Skein.Torus (map_mul_eq_of_raise map_mul_eq_of_lower)

variable {G : LensGluing}

/-- The second solid torus is included with its orientation. -/
theorem isOrientationPreserving_right :
    IsOrientationPreserving SolidTorus.orientation (orientation G) (right G) := fun x => by
  show PreservesOrientation _ _ (pushAt G (Function.surjInv surjective_proj (right G x)))
  rw [pushAt_eq_of_glued (Function.surjInv_eq surjective_proj (right G x))]
  exact preserves_pushAt_right x

/-- The first solid torus is included with its orientation. -/
theorem isOrientationPreserving_left :
    IsOrientationPreserving SolidTorus.orientation (orientation G) (left G) := fun x => by
  show PreservesOrientation _ _ (pushAt G (Function.surjInv surjective_proj (left G x)))
  rw [pushAt_eq_of_glued (Function.surjInv_eq surjective_proj (left G x))]
  exact preserves_pushAt_left x

variable (G) in
/-- The Heegaard torus, thickened, as the shell of the second solid torus. -/
def heegaard (p : Torus × openUnitInterval) : LensSpace G := right G (shell p)

/-- The thickened Heegaard torus is smoothly mapped. -/
lemma contMDiff_heegaard :
    ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (heegaard G) :=
  contMDiff_right.comp SolidTorus.contMDiff_shell

/-- The thickened Heegaard torus is embedded. -/
lemma heegaard_injective : Function.Injective (heegaard G) :=
  right_injective.comp SolidTorus.shell_injective

/-- The thickened Heegaard torus is included with its orientation. -/
lemma isOrientationPreserving_heegaard :
    IsOrientationPreserving (thickeningOrientation Skein.Torus.orientation) (orientation G)
      (heegaard G) := fun p =>
  PreservesOrientationAt.comp (isOrientationPreserving_right _)
    (SolidTorus.isOrientationPreserving_shell p) (contMDiff_right.mdifferentiableAt (by simp))
    (SolidTorus.contMDiff_shell.mdifferentiableAt (by simp))

/-- The shell avoids the core. -/
lemma shell_snd_ne_zero (p : Torus × openUnitInterval) : (shell p).2 ≠ 0 := by
  have : shell p ∈ range shell := mem_range_self p
  rwa [SolidTorus.range_shell] at this

variable (G) in
/-- The same thickened torus in the coordinates of the first solid torus. -/
def leftShell (p : Torus × openUnitInterval) : Circle × ℂ := G.symm.torusChange (shell p)

/-- The left shell is the thickened Heegaard torus in the first solid torus. -/
lemma left_leftShell (p : Torus × openUnitInterval) : left G (leftShell G p) = heegaard G p := by
  rw [leftShell, left_eq_right_torusChange (G.symm.torusChange_snd_ne_zero (shell_snd_ne_zero p)),
    G.torusChange_symm (shell_snd_ne_zero p)]
  rfl

/-- The left shell is smooth. -/
lemma contMDiff_leftShell :
    ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (leftShell G) := fun p =>
  (G.symm.contMDiffAt_torusChange (shell_snd_ne_zero p)).comp p (SolidTorus.contMDiff_shell p)

/-- The left shell is injective. -/
lemma leftShell_injective : Function.Injective (leftShell G) := fun p q h =>
  heegaard_injective (by rw [← left_leftShell, h, left_leftShell])

/-- The left shell preserves the orientation of the thickened torus. -/
lemma isOrientationPreserving_leftShell :
    IsOrientationPreserving (thickeningOrientation Skein.Torus.orientation) SolidTorus.orientation
      (leftShell G) := fun p =>
  PreservesOrientationAt.of_comp_left (isOrientationPreserving_left _)
    (by rw [show left G ∘ leftShell G = heegaard G from funext left_leftShell]
        exact isOrientationPreserving_heegaard p)
    (contMDiff_left.mdifferentiableAt (by simp)) (contMDiff_leftShell.mdifferentiableAt (by simp))

/-- The left shell in the coordinates of the first solid torus. -/
lemma leftShell_eq (p : Torus × openUnitInterval) :
    leftShell G p = (p.1.1 ^ (-G.q) * p.1.2 ^ G.p,
      (shellRadius p.2)⁻¹ • ((p.1.1 ^ G.b * p.1.2 ^ (-G.a) : Circle) : ℂ)) := by
  have hr := SolidTorus.shellRadius_pos p.2.2
  have hn := SolidTorus.norm_shell_snd p
  simp only [leftShell, LensGluing.torusChange, LensGluing.symm, hn]
  simp only [shell, Complex.real_smul, LensGluing.phase_ofReal_mul hr]

/-- The radius of the left shell at half a height is that of the tube. -/
lemma shellRadius_inv_lower {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) :
    (shellRadius (h / 2))⁻¹ = (√((shellRadius h)⁻¹ ^ 2 + 2))⁻¹ * (shellRadius h)⁻¹ := by
  have h0 := hh.1
  have h1 := sub_pos.2 hh.2
  rw [inv_pow, shellRadius, shellRadius, Real.sq_sqrt (by positivity), ← mul_inv,
    ← Real.sqrt_mul (by positivity)]
  congr 2
  field_simp
  ring

/-- The lower half of the thickened torus lies in a tube about the first core. -/
lemma heegaard_comp_lower :
    heegaard G ∘ Skein.lower (F := Torus) = (left G ∘ tube) ∘ leftShell G := by
  funext p
  simp only [Function.comp_apply, ← left_leftShell]
  congr 1
  refine Prod.ext ?_ ?_
  · simp [leftShell_eq, tube, Skein.lower]
  · simp only [tube, leftShell_eq, Skein.lower, norm_smul, Circle.norm_coe, mul_one, smul_smul,
      Real.norm_of_nonneg (inv_nonneg.2 (SolidTorus.shellRadius_pos p.2.2).le)]
    rw [shellRadius_inv_lower p.2.2]

/-- The upper half of the thickened torus lies in a tube about the second core. -/
lemma heegaard_comp_raise :
    heegaard G ∘ Skein.raise (F := Torus) = (right G ∘ tube) ∘ shell := by
  funext p
  exact congrArg (right G) (congrFun SolidTorus.shell_comp_raise p)

/-- The lower half of the thickened torus stays outside the tube about the second core. -/
lemma disjoint_rightTube_lower :
    Disjoint (range (right G ∘ tube)) (range (heegaard G ∘ Skein.lower (F := Torus))) := by
  show Disjoint (range (right G ∘ tube)) (range (right G ∘ (shell ∘ Skein.lower (F := Torus))))
  rw [range_comp, range_comp (right G)]
  exact (disjoint_image_iff right_injective).2 SolidTorus.disjoint_range_shell_lower

/-- The upper half of the thickened torus stays outside the tube about the first core. -/
lemma disjoint_leftTube_raise :
    Disjoint (range (left G ∘ tube)) (range (heegaard G ∘ Skein.raise (F := Torus))) := by
  rw [heegaard_comp_raise, disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨p, hp⟩
  obtain ⟨hx, he⟩ := left_eq_right_iff.1 hp.symm
  have hnorm := congrArg (fun y => ‖y.2‖) he
  simp only [LensGluing.norm_torusChange] at hnorm
  have h2 := SolidTorus.norm_tube_snd_lt_one (shell p)
  rw [← hnorm, inv_lt_one₀ (norm_pos_iff.2 hx)] at h2
  exact lt_asymm h2 (SolidTorus.norm_tube_snd_lt_one x)

variable {R : Type*} [CommRing R] {A : Rˣ}

variable (G R A) in
/-- The map of skein modules induced by the thickened Heegaard torus. -/
def heegaardMap : SkeinAlgebra Skein.Torus.orientation R A →ₗ[R] SkeinModule (orientation G) R A :=
  SkeinModule.map R A contMDiff_heegaard heegaard_injective isOrientationPreserving_heegaard

variable (R A) in
/-- The skein of a solid torus given by a skein of the shell about its core. -/
def shellMap : SkeinAlgebra Skein.Torus.orientation R A →ₗ[R]
    SkeinModule SolidTorus.orientation R A :=
  SkeinModule.map R A SolidTorus.contMDiff_shell SolidTorus.shell_injective
    SolidTorus.isOrientationPreserving_shell

variable (G R A) in
/-- The skein of the first solid torus given by a skein of the Heegaard torus. -/
def leftShellMap : SkeinAlgebra Skein.Torus.orientation R A →ₗ[R]
    SkeinModule SolidTorus.orientation R A :=
  SkeinModule.map R A (contMDiff_leftShell (G := G)) (leftShell_injective (G := G))
    (isOrientationPreserving_leftShell (G := G))

/-- A relation in the second solid torus holds for left factors. -/
theorem heegaardMap_mul_left {x x' : SkeinAlgebra Skein.Torus.orientation R A} {c : R}
    (h : shellMap R A x = c • shellMap R A x') (y : SkeinAlgebra Skein.Torus.orientation R A) :
    heegaardMap G R A (x * y) = c • heegaardMap G R A (x' * y) :=
  map_mul_eq_of_raise contMDiff_heegaard heegaard_injective isOrientationPreserving_heegaard
    (contMDiff_right.comp SolidTorus.contMDiff_tube)
    (right_injective.comp SolidTorus.tube_injective)
    (fun x => PreservesOrientationAt.comp (isOrientationPreserving_right _)
      (SolidTorus.isOrientationPreserving_tube x) (contMDiff_right.mdifferentiableAt (by simp))
      (SolidTorus.contMDiff_tube.mdifferentiableAt (by simp)))
    _ _ _ heegaard_comp_raise disjoint_rightTube_lower h y

/-- A relation in the first solid torus holds for right factors. -/
theorem heegaardMap_mul_right {x x' : SkeinAlgebra Skein.Torus.orientation R A} {c : R}
    (h : leftShellMap G R A x = c • leftShellMap G R A x')
    (y : SkeinAlgebra Skein.Torus.orientation R A) :
    heegaardMap G R A (y * x) = c • heegaardMap G R A (y * x') :=
  map_mul_eq_of_lower contMDiff_heegaard heegaard_injective isOrientationPreserving_heegaard
    (contMDiff_left.comp SolidTorus.contMDiff_tube)
    (left_injective.comp SolidTorus.tube_injective)
    (fun x => PreservesOrientationAt.comp (isOrientationPreserving_left _)
      (SolidTorus.isOrientationPreserving_tube x) (contMDiff_left.mdifferentiableAt (by simp))
      (SolidTorus.contMDiff_tube.mdifferentiableAt (by simp)))
    _ _ _ heegaard_comp_lower disjoint_leftTube_raise h y

end LensSpace

end Canon
