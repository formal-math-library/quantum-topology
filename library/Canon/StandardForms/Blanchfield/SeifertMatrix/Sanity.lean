/-
Tests of the Seifert matrix of a surface of the 3-sphere in a given basis.
-/
import Canon.StandardForms.Blanchfield.SeifertMatrix
import Canon.Knot.SphereSeifertMatrix
import Canon.Knot.Standard
import Canon.Lemmas.Knot.HandcuffGenus
import Canon.Lemmas.Knot.SeifertInvariance
import Canon.Lemmas.Knot.SeifertMatrixExistence
import Canon.Lemmas.Knot.SeifertMatrixHandle
import Canon.Lemmas.Knot.SeifertMatrixSurface
import Canon.Lemmas.Knot.SeifertSphere
import Canon.Lemmas.StandardForms.Blanchfield.ChartPresentation
import Canon.Lemmas.StandardForms.Blanchfield.CurveClass
import Canon.Lemmas.StandardForms.Blanchfield.PushOff

/-!
# Tests of the Seifert matrix in a basis

* There is exactly one for each Seifert surface and basis, whatever positive push-off is taken.
* In a rotated chart it is the matrix of linking numbers of curves with their push-offs along the
  normal (`Knot.IsSeifertMatrix.OfCurves`).  For a knot of `ℝ³` seen in the sphere and a surface
  off the pole it is thus a Seifert matrix of the knot in the sense of `Knot.IsSeifertMatrix` and
  of `Knot.IsSphereSeifertMatrix`.
* For the torus with one hole bounded by the unknot, in the basis of longitude and meridian, it
  has rows `0, 0` and `-1, 0`, and neither the transpose nor zero is one.
-/

namespace StandardForms.Blanchfield.SeifertMatrixSanity

open CategoryTheory AlgebraicTopology Metric Set Knot Topology
open scoped Manifold ContDiff

noncomputable section

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-- A surface has at most one Seifert matrix in a basis for a given push-off. -/
theorem isSeifertMatrixInBasis_unique {f : C(F, ↥Fᶜ)} {r : ℕ}
    {d : _root_.Module.Basis (Fin r) ℤ
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of F))}
    {A B : Matrix (Fin r) (Fin r) ℤ} (hA : IsSeifertMatrixInBasis K F f d A)
    (hB : IsSeifertMatrixInBasis K F f d B) : A = B :=
  Matrix.ext fun i j => (hA.2 i j).unique (hB.2 i j)

/-- The empty set has no Seifert matrix. -/
theorem not_isSeifertMatrixInBasis_empty
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (f : C((∅ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      ↥(∅ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ)) {r : ℕ}
    (d : _root_.Module.Basis (Fin r) ℤ
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of (∅ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))))
    (A : Matrix (Fin r) (Fin r) ℤ) : ¬ IsSeifertMatrixInBasis K ∅ f d A := by
  intro h
  obtain ⟨g, hg⟩ := h.1.1.1
  have : PathConnectedSpace (∅ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
    hg.pathConnectedSpace
  obtain ⟨x⟩ := (inferInstance : Nonempty (∅ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))
  exact x.2

/-- **Link with curves of `ℝ³`.**  If a rotation shows the surface as an oriented surface of `ℝ³`,
the matrix of linking numbers of curves with their push-offs along the normal is the Seifert
matrix in the basis of the classes of the curves, for every positive push-off. -/
theorem isSeifertMatrixInBasis_of_ofCurves
    (R : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
    (hdet : LinearMap.det
      (R.toLinearEquiv : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) = 1)
    (hR : ∀ x ∈ F, (x : EuclideanSpace ℝ (Fin 4)) ≠ R (EuclideanSpace.single 3 1))
    {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hk : ∀ s, (K 0 s : EuclideanSpace ℝ (Fin 4)) = R (stereoInv (k 0 s)))
    {S : Set (EuclideanSpace ℝ (Fin 3))} {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : IsSeifertMatrix.IsOrientedSurface k S ν) (χ : S ≃ₜ F)
    (hχ : ∀ x, ((χ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
      R (stereoInv (x : EuclideanSpace ℝ (Fin 3))))
    {f : C(F, ↥Fᶜ)} (hf : IsPositivePushOff K F f) {r : ℕ} (a : Fin r → C(Circle, S))
    (ha : ∀ i, ContDiff ℝ ∞ fun s : ℝ => (a i (Circle.exp s) : EuclideanSpace ℝ (Fin 3)))
    (d : _root_.Module.Basis (Fin r) ℤ
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of F)))
    (hd : ∀ i, curveClass ((χ : C(S, F)).comp (a i)) = d i) {A : Matrix (Fin r) (Fin r) ℤ}
    (hA : IsSeifertMatrix.OfCurves ν
      (fun i s => (a i (Circle.exp s) : EuclideanSpace ℝ (Fin 3))) A) :
    IsSeifertMatrixInBasis K F f d A := by
  have : Fact (_root_.Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hχΦ : ∀ x : S, (χ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      Manifold.sphereDiffeomorph (n := 3) R (stereoInv (x : EuclideanSpace ℝ (Fin 3))) :=
    fun x => Subtype.ext ((hχ x).trans (Manifold.coe_sphereDiffeomorph (n := 3) R _).symm)
  have hS : ∀ x, x ∈ S ↔ Manifold.sphereDiffeomorph (n := 3) R (stereoInv x) ∈ F := by
    refine fun x => ⟨fun hx => hχΦ ⟨x, hx⟩ ▸ (χ ⟨x, hx⟩).2, fun hx => ?_⟩
    have e := hχΦ (χ.symm ⟨_, hx⟩)
    rw [χ.apply_symm_apply] at e
    rw [stereoInv_injective ((Manifold.sphereDiffeomorph (n := 3) R).injective e)]
    exact (χ.symm ⟨_, hx⟩).2
  obtain ⟨ε, ⟨φ, hφ, hφf⟩, hAε⟩ := ((eventually_pushOff_homotopic R hdet hR
    (fun s => Subtype.ext ((Manifold.coe_sphereDiffeomorph (n := 3) R _).trans (hk s).symm)) hS h
    hf (χ : C(S, F)) hχΦ).and hA).exists
  refine ⟨hf, fun i j => .of_curves disjoint_compl_right R
    (fun s => (a i (Circle.exp s) : EuclideanSpace ℝ (Fin 3)))
    (IsSeifertMatrix.pushOff ν ε (fun s => (a j (Circle.exp s) : EuclideanSpace ℝ (Fin 3))))
    ((χ : C(S, F)).comp (a i)) (φ.comp (a j)) hdet (ha i)
    ((ha j).add ((h.2.2.2.1.comp (ha j)).const_smul ε)) (fun s => hχ _)
    (fun s => (congrArg Subtype.val (hφ _)).trans (Manifold.coe_sphereDiffeomorph (n := 3) R _))
    (hd i) ?_ (hAε i j)⟩
  rw [← hd j, homologyMap_curveClass]
  exact curveClass_eq_of_homotopic (hφf.comp (ContinuousMap.Homotopic.refl (a j)))

/-- A Seifert surface avoids some point, so a rotation shows it in `ℝ³`. -/
theorem exists_chart (hF : IsSeifertSurface K F) :
    ∃ (R : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
      (k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (S : Set (EuclideanSpace ℝ (Fin 3)))
      (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (χ : S ≃ₜ F),
      LinearMap.det (R.toLinearEquiv : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4))
        = 1 ∧
      (∀ x ∈ F, (x : EuclideanSpace ℝ (Fin 4)) ≠ R (EuclideanSpace.single 3 1)) ∧
      (∀ s, (K 0 s : EuclideanSpace ℝ (Fin 4)) = R (stereoInv (k 0 s))) ∧
      IsSeifertMatrix.IsOrientedSurface k S ν ∧
      ∀ x, ((χ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
        R (stereoInv (x : EuclideanSpace ℝ (Fin 3))) := by
  have : Fact (_root_.Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨g, hg⟩ := hF.1
  obtain ⟨q, hq⟩ := (ne_univ_iff_exists_notMem F).1 hF.ne_univ
  obtain ⟨R, hdet, hRq⟩ := exists_rotation_pole q
  have hR : ∀ y ∈ F,
      (y : EuclideanSpace ℝ (Fin 4)) ≠ R (EuclideanSpace.single (3 : Fin 4) 1) :=
    fun y hy hyq => hq (Subtype.ext (hyq.trans hRq) ▸ hy)
  obtain ⟨k, ν, hk, hS, -⟩ := exists_orientedSurface_preimage hF hg R hR
  let Φ := Manifold.sphereDiffeomorph (n := 3) R
  let S : Set (EuclideanSpace ℝ (Fin 3)) := (fun y => Φ (stereoInv y)) ⁻¹' F
  have hemb : IsEmbedding fun x : S => (⟨_, x.2⟩ : F) :=
    ((Φ.toHomeomorph.isEmbedding.comp isEmbedding_stereoInv).comp
      IsEmbedding.subtypeVal).codRestrict F _
  have hsurj : Function.Surjective fun x : S => (⟨_, x.2⟩ : F) := by
    rintro ⟨y, hy⟩
    obtain ⟨x, hx⟩ : Φ.symm y ∈ range stereoInv := by
      rw [range_stereoInv_eq_compl_pole]
      intro hpole
      refine hR y hy ?_
      rw [← Φ.apply_symm_apply y, mem_singleton_iff.1 hpole, Manifold.coe_sphereDiffeomorph]
      rfl
    have e : Φ (stereoInv x) = y := by rw [hx, Φ.apply_symm_apply]
    exact ⟨⟨x, show Φ (stereoInv x) ∈ F from e.symm ▸ hy⟩, Subtype.ext e⟩
  exact ⟨R, k, S, ν, hemb.toHomeomorphOfSurjective hsurj, hdet, hR,
    fun s => (congrArg Subtype.val (hk s)).symm.trans (Manifold.coe_sphereDiffeomorph (n := 3) R _),
    hS, fun x => Manifold.coe_sphereDiffeomorph (n := 3) R _⟩

/-- **Existence.**  Every Seifert surface with a positive push-off has a Seifert matrix in every
basis of its homology. -/
theorem exists_isSeifertMatrixInBasis {f : C(F, ↥Fᶜ)} (hf : IsPositivePushOff K F f) {r : ℕ}
    (d : _root_.Module.Basis (Fin r) ℤ
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of F))) :
    ∃ A : Matrix (Fin r) (Fin r) ℤ, IsSeifertMatrixInBasis K F f d A := by
  obtain ⟨R, k, S, ν, χ, hdet, hR, hk, hS, hχ⟩ := exists_chart hf.1
  obtain ⟨⟨g, hType⟩, hint, hedge, hν, hunit, ho⟩ := id hS
  have hplanar : ∀ q : S, Surface.IsPlanarAt q → (q : EuclideanSpace ℝ (Fin 3)) ∉ k.carrier :=
    fun q hpl hq => (hedge q hq).not_isPlanarAt hq hpl
  obtain ⟨x₀, a, b, hsm, -, had⟩ := exists_basis_curves k.isClosed_carrier hint hType hplanar χ d
  obtain ⟨A, hA⟩ := exists_isSeifertMatrixOfCurves (isCompact_iff_compactSpace.2 hType.compactSpace)
    hint hedge hν hunit (fun γ w h1 h2 => (ho γ w h1 h2).1)
    (fun i s => (a i (Circle.exp s) : EuclideanSpace ℝ (Fin 3))) hsm (fun i s => by simp)
    (fun i s => (a i (Circle.exp s)).2)
  exact ⟨A, isSeifertMatrixInBasis_of_ofCurves R hdet hR hk hS χ hχ hf a hsm d had hA⟩

/-- Any two positive push-offs of a surface are homotopic off it. -/
theorem homotopic_of_isPositivePushOff {f f' : C(F, ↥Fᶜ)} (hf : IsPositivePushOff K F f)
    (hf' : IsPositivePushOff K F f') : f.Homotopic f' := by
  have : Fact (_root_.Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨R, k, S, ν, χ, hdet, hR, hk, hS, hχ⟩ := exists_chart hf.1
  have hχΦ : ∀ x : S, (χ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      Manifold.sphereDiffeomorph (n := 3) R (stereoInv (x : EuclideanSpace ℝ (Fin 3))) :=
    fun x => Subtype.ext ((hχ x).trans (Manifold.coe_sphereDiffeomorph (n := 3) R _).symm)
  have hmem : ∀ x, x ∈ S ↔ Manifold.sphereDiffeomorph (n := 3) R (stereoInv x) ∈ F := by
    refine fun x => ⟨fun hx => hχΦ ⟨x, hx⟩ ▸ (χ ⟨x, hx⟩).2, fun hx => ?_⟩
    have e := hχΦ (χ.symm ⟨_, hx⟩)
    rw [χ.apply_symm_apply] at e
    rw [stereoInv_injective ((Manifold.sphereDiffeomorph (n := 3) R).injective e)]
    exact (χ.symm ⟨_, hx⟩).2
  have hk' : ∀ s, Manifold.sphereDiffeomorph (n := 3) R (stereoInv (k 0 s)) = K 0 s :=
    fun s => Subtype.ext ((Manifold.coe_sphereDiffeomorph (n := 3) R _).trans (hk s).symm)
  obtain ⟨ε, ⟨φ, hφ, hφf⟩, φ', hφ', hφf'⟩ :=
    ((eventually_pushOff_homotopic R hdet hR hk' hmem hS hf (χ : C(S, F)) hχΦ).and
      (eventually_pushOff_homotopic R hdet hR hk' hmem hS hf' (χ : C(S, F)) hχΦ)).exists
  obtain rfl : φ = φ' := ContinuousMap.ext fun x => Subtype.ext ((hφ x).trans (hφ' x).symm)
  have h := (hφf.symm.trans hφf').comp (ContinuousMap.Homotopic.refl (χ.symm : C(F, S)))
  have e : ∀ m : C(F, ↥Fᶜ), (m.comp (χ : C(S, F))).comp (χ.symm : C(F, S)) = m :=
    fun m => ContinuousMap.ext fun x => congrArg m (χ.apply_symm_apply x)
  rwa [e, e] at h

/-- **Independence of the push-off.**  All positive push-offs give the same matrices. -/
theorem isSeifertMatrixInBasis_iff_of_pushOff {f f' : C(F, ↥Fᶜ)} (hf : IsPositivePushOff K F f)
    (hf' : IsPositivePushOff K F f') {r : ℕ}
    (d : _root_.Module.Basis (Fin r) ℤ
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of F)))
    (A : Matrix (Fin r) (Fin r) ℤ) :
    IsSeifertMatrixInBasis K F f d A ↔ IsSeifertMatrixInBasis K F f' d A := by
  have e : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
      (TopCat.ofHom f)) = ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom f') :=
    singularHomologyFunctor_map_eq_of_homotopic (ModuleCat.of ℤ (ULift.{0} ℤ)) 1
      (homotopic_of_isPositivePushOff hf hf')
  exact ⟨fun h => ⟨hf', fun i j => e ▸ h.2 i j⟩, fun h => ⟨hf, fun i j => e.symm ▸ h.2 i j⟩⟩

/-- **Link with `Knot.IsSeifertMatrix`.**  For a knot of `ℝ³` seen in the sphere and a surface
off the pole, a Seifert matrix in a basis is a Seifert matrix of the knot. -/
theorem isSeifertMatrix_of_inBasis {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {S : Set (EuclideanSpace ℝ (Fin 3))} {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : IsSeifertMatrix.IsOrientedSurface k S ν) {f : C(stereoInv '' S, ↥(stereoInv '' S)ᶜ)}
    {r : ℕ} {d : _root_.Module.Basis (Fin r) ℤ
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of ↥(stereoInv '' S)))}
    {A : Matrix (Fin r) (Fin r) ℤ}
    (hA : IsSeifertMatrixInBasis k.toSphere (stereoInv '' S) f d A) : IsSeifertMatrix k A := by
  obtain ⟨⟨g, hType⟩, hint, hedge, hν, hunit, ho⟩ := id h
  let χ : S ≃ₜ stereoInv '' S := isEmbedding_stereoInv.homeomorphImage S
  have hplanar : ∀ q : S, Surface.IsPlanarAt q → (q : EuclideanSpace ℝ (Fin 3)) ∉ k.carrier :=
    fun q hpl hq => (hedge q hq).not_isPlanarAt hq hpl
  obtain ⟨x₀, a, b, hsm, hb, had⟩ := exists_basis_curves k.isClosed_carrier hint hType hplanar χ d
  obtain ⟨B, hB⟩ := exists_isSeifertMatrixOfCurves (isCompact_iff_compactSpace.2 hType.compactSpace)
    hint hedge hν hunit (fun γ w h1 h2 => (ho γ w h1 h2).1)
    (fun i s => (a i (Circle.exp s) : EuclideanSpace ℝ (Fin 3))) hsm (fun i s => by simp)
    (fun i s => (a i (Circle.exp s)).2)
  have hR : ∀ x ∈ stereoInv '' S, (x : EuclideanSpace ℝ (Fin 4)) ≠
      LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace.single 3 1) := by
    rintro x ⟨y, -, rfl⟩
    exact stereoInv_ne_pole y
  obtain rfl := isSeifertMatrixInBasis_unique hA
    (isSeifertMatrixInBasis_of_ofCurves (LinearIsometryEquiv.refl ℝ _) (by simp) hR
      (fun s => rfl) h χ (fun x => rfl) hA.1 a hsm d had hB)
  exact ⟨S, ν, h, x₀, a, b, hsm, hb, hB⟩

/-- **Link with `Knot.IsSphereSeifertMatrix`.**  For a knot of `ℝ³` seen in the sphere and a
surface off the pole, a Seifert matrix in a basis is one of the Seifert matrices that the library
attaches to the knot of the sphere. -/
theorem isSphereSeifertMatrix_of_inBasis {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {S : Set (EuclideanSpace ℝ (Fin 3))} {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : IsSeifertMatrix.IsOrientedSurface k S ν) {f : C(stereoInv '' S, ↥(stereoInv '' S)ᶜ)}
    {r : ℕ} {d : _root_.Module.Basis (Fin r) ℤ
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of ↥(stereoInv '' S)))}
    {A : Matrix (Fin r) (Fin r) ℤ}
    (hA : IsSeifertMatrixInBasis k.toSphere (stereoInv '' S) f d A) :
    IsSphereSeifertMatrix k.toSphere A := by
  obtain ⟨F, μ, a, hF, hμ, hunit, ho, hsm, hb, hS⟩ :=
    (isSeifertMatrix_of_inBasis h hA).exists_curves one_pos
  exact ⟨k, F, μ, Link.IsotopicB.refl _, ⟨hF, hμ, hunit, ho⟩, a, A, 1, hsm, hb, hS,
    by rw [Matrix.det_one]; exact isUnit_one, by simp⟩

/-- The torus with one hole of `ℝ³`, in the sphere. -/
def handle : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := stereoInv '' handleSurface

/-- The inverse stereographic projection between the two tori. -/
def handleChart : handleSurface ≃ₜ handle := isEmbedding_stereoInv.homeomorphImage handleSurface

/-- **Example.**  The torus with one hole bounded by the unknot has, in the basis of longitude
and meridian, the Seifert matrix with rows `0, 0` and `-1, 0`; its transpose and zero are none. -/
theorem isSeifertMatrixInBasis_handle :
    ∃ (f : C(handle, ↥handleᶜ)) (d : _root_.Module.Basis (Fin 2) ℤ
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of handle))),
      (∀ i, d i = curveClass ((handleChart : C(handleSurface, handle)).comp (handleBasisLoop i))) ∧
      IsSeifertMatrixInBasis unknot.toSphere handle f d !![0, 0; -1, 0] ∧
      ¬ IsSeifertMatrixInBasis unknot.toSphere handle f d !![0, -1; 0, 0] ∧
      ¬ IsSeifertMatrixInBasis unknot.toSphere handle f d 0 := by
  obtain ⟨x₀, b, hsm, hrep, hev⟩ := exists_seifertForm_handleSurface
  have hsurf := Handcuff.isSeifertSurface_unknot_handleSurface
  have hS : IsSeifertMatrix.IsOrientedSurface unknot handleSurface handleNormal :=
    ⟨hsurf.1, hsurf.2.1, hsurf.2.2, contDiff_handleNormal, fun _ hp => norm_handleNormal hp.1,
      fun _ _ hγ hw => handleSurface_velocity hγ hw⟩
  obtain ⟨g, hg⟩ := hsurf.1
  have : PathConnectedSpace handleSurface := hg.pathConnectedSpace
  let H := (singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))
  let χ : handleSurface ≃ₜ handle := handleChart
  let j : H.obj (TopCat.of handleSurface) ≅ H.obj (TopCat.of handle) :=
    H.mapIso (TopCat.isoOfHomeo χ)
  let e : Additive (Abelianization (FundamentalGroup handleSurface x₀)) ≃+
      H.obj (TopCat.of handle) :=
    (Hurewicz.hurewiczAddEquiv (coeffEquiv.{0} ℤ) x₀).trans j.toLinearEquiv.toAddEquiv
  let d := b.map e.toIntLinearEquiv
  have hd : ∀ i, curveClass ((χ : C(handleSurface, handle)).comp (handleBasisLoop i)) = d i := by
    intro i
    obtain ⟨γ, hγ, hbi⟩ := hrep i
    rw [← homologyMap_curveClass, curveClass_eq_hurewicz hγ]
    show _ = j.toLinearEquiv (Hurewicz.hurewiczAddEquiv (coeffEquiv.{0} ℤ) x₀ (b i))
    rw [hbi]
    rfl
  have hR : ∀ x ∈ handle, (x : EuclideanSpace ℝ (Fin 4)) ≠
      LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace.single 3 1) := by
    rintro x ⟨y, -, rfl⟩
    exact stereoInv_ne_pole y
  obtain ⟨f, hf⟩ := exists_isPositivePushOff hsurf.toSphere
  have hA : IsSeifertMatrixInBasis unknot.toSphere handle f d !![0, 0; -1, 0] :=
    isSeifertMatrixInBasis_of_ofCurves (LinearIsometryEquiv.refl ℝ _) (by simp) hR (fun s => rfl)
      hS χ (fun x => rfl) hf handleBasisLoop hsm d hd hev
  refine ⟨f, d, fun i => (hd i).symm, hA, fun h => ?_, fun h => ?_⟩
  · simpa using congrFun (congrFun (isSeifertMatrixInBasis_unique h hA) 0) 1
  · simpa using congrFun (congrFun (isSeifertMatrixInBasis_unique h hA) 1) 0

end

end StandardForms.Blanchfield.SeifertMatrixSanity
