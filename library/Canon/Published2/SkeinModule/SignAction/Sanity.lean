import Canon.Lemmas.FundamentalGroup.WindingSign
import Canon.Lemmas.Manifold.PuncturedTangentProduct
import Canon.Lemmas.Skein.ChebyshevFrobenius.ShadowGroupSkein
import Canon.Lemmas.Skein.ModTwoGrading
import Canon.Lemmas.Skein.PlanarBarrett
import Canon.Published2.SkeinModule.SignAction
import Canon.Published2.SkeinSignAction

/-!
# Tests for the sign action on a skein module

* Values: a framed knot is multiplied by the value of the class on its image, the empty link is
  fixed, and for a connected manifold the part of the skein module in the degree `v ∈ H₁(M; ℤ/2)` is
  multiplied by `ε(v)`.
* Naturality in the map `f` and in the manifold `M`, in particular for open subsets.
* For a thickened surface and its projection to the surface it is the action on the skein algebra.
* On the thickened open annulus the class that is not trivial does not act as the identity.
-/

namespace Published2.SkeinModule.SignActionSanity

open scoped Manifold ContDiff
open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {B : Type*} [TopologicalSpace B] [T2Space B]
  [PathConnectedSpace B] {o : Manifold.Orientation I M} {R : Type*} [CommRing R] {A : Rˣ}
  {f : C(M, B)} {b : B}

/-- The class of a framed knot is multiplied by the value on an element of the fundamental group
represented by its image. -/
theorem signAction_mk_knot (ε : FundamentalGroup B b →* ℤˣ) {K : FramedLink I M} {c : C(Circle, M)}
    (hc : K.HasCores fun _ : Fin 1 => c) {g : FundamentalGroup B b}
    (hg : g.RepresentsLoop (f.comp c)) :
    signAction o R A f b ε (Skein.SkeinModule.mk o R A K) = ε g • Skein.SkeinModule.mk o R A K := by
  rw [signAction_mk o R A ε hc (γ := fun _ => g) fun _ => hg, Fin.prod_univ_one]

/-- The empty link is fixed. -/
theorem signAction_mk_empty (ε : FundamentalGroup B b →* ℤˣ) :
    signAction o R A f b ε (Skein.SkeinModule.mk o R A ∅) = Skein.SkeinModule.mk o R A ∅ := by
  rw [signAction_mk o R A ε (FramedLink.hasCores_empty fun i : Fin 0 => i.elim0)
    (γ := fun i => i.elim0) (fun i => i.elim0), Fin.prod_univ_zero, one_smul]

omit [T2Space M] in
/-- Two automorphisms of the skein module which multiply the class of each framed link by a sign are
equal when the signs are. -/
theorem ext_mk {φ ψ : Skein.SkeinModule o R A ≃ₗ[R] Skein.SkeinModule o R A}
    (h : ∀ K, φ (Skein.SkeinModule.mk o R A K) = ψ (Skein.SkeinModule.mk o R A K)) : φ = ψ :=
  LinearEquiv.toLinearMap_injective (Skein.SkeinModule.hom_ext o R A h)

/-- Naturality in the map: a class of `B'`, pulled back along `h : B → B'`, acts along `f` as it
acts along `h ∘ f`. -/
theorem signAction_comp {B' : Type*} [TopologicalSpace B'] [T2Space B'] [PathConnectedSpace B']
    (h : C(B, B')) (ε : FundamentalGroup B' (h b) →* ℤˣ) :
    signAction o R A (h.comp f) (h b) ε =
      signAction o R A f b (ε.comp (FundamentalGroup.map h b)) := by
  refine ext_mk fun K => ?_
  obtain ⟨n, γ, c, hc, hγ⟩ := K.exists_hasCores_map f b
  rw [signAction_mk o R A ε hc (γ := fun i => FundamentalGroup.map h b (γ i)) fun i => (hγ i).map h,
    signAction_mk o R A _ hc hγ]
  rfl

/-- On a connected manifold a class `ε` acts on the part of the skein module in degree
`v ∈ H₁(M; ℤ/2)` by the scalar `ε(v)`. -/
theorem signAction_of_mem_gradedPart [PathConnectedSpace M] {x : M}
    (ε : FundamentalGroup M x →* ℤˣ) {v : ModTwoClass M x} {a : Skein.SkeinModule o R A}
    (ha : a ∈ Skein.SkeinModule.gradedPart o R A x v) :
    signAction o R A (ContinuousMap.id M) x ε a = v.1 ε • a := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨K, ⟨n, c, γ, hc, hγ, rfl⟩, rfl⟩
    rw [signAction_mk o R A ε hc hγ, Subgroup.val_finsetProd, Finset.prod_apply]
    rfl
  · simp
  · intro a b _ _ ha hb
    rw [map_add, ha, hb, smul_add]
  · intro r a _ ha
    rw [map_smul, ha, smul_comm]

/-- Naturality in the manifold: an orientation-preserving embedding `j : N → M` carries the action
of a class along `f ∘ j` to its action along `f`.  For an open subset of a connected manifold and
the identity map `f` this is the action of the class of the manifold on the skeins of the subset. -/
theorem map_signAction {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H' N] [IsManifold I' ∞ N] [T2Space N] {o' : Manifold.Orientation I' N}
    {j : C(N, M)} (hj : ContMDiff I' I ∞ j) (hinj : Function.Injective j) (ho : o'.Preserves o j)
    (ε : FundamentalGroup B b →* ℤˣ) (v : Skein.SkeinModule o' R A) :
    Skein.SkeinModule.map o' o R A j (signAction o' R A (f.comp j) b ε v) =
      signAction o R A f b ε (Skein.SkeinModule.map o' o R A j v) := by
  refine LinearMap.congr_fun (f := Skein.SkeinModule.map o' o R A j ∘ₗ
    (signAction o' R A (f.comp j) b ε).toLinearMap) (g := (signAction o R A f b ε).toLinearMap ∘ₗ
    Skein.SkeinModule.map o' o R A j) (Skein.SkeinModule.hom_ext o' R A fun K => ?_) v
  obtain ⟨n, γ, c, ⟨d, hd, hK, hc⟩, hγ⟩ := K.exists_hasCores_map (f.comp j) b
  have hd' := hd.comp_of_preserves hj hinj ho
  have hset : j '' (K : Set N) = bandSet fun i p => j (d i p) := by
    rw [hK]
    ext y
    simp only [bandSet, Set.mem_image, Set.mem_ofPred_eq]
    aesop
  have hmap : Skein.SkeinModule.map o' o R A j (Skein.SkeinModule.mk o' R A K) =
      Skein.SkeinModule.mk o R A ⟨j '' (K : Set N), n, _, hd', hset⟩ :=
    Skein.SkeinModule.map_mk_of_coe_eq hj hinj ho rfl
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe, hmap,
    signAction_mk o' R A ε ⟨d, hd, hK, hc⟩ hγ,
    signAction_mk o R A ε (c := fun i => j.comp (c i)) ⟨_, hd', hset, fun i s => congrArg j (hc i s)⟩
      hγ, Units.smul_def, map_zsmul, hmap, Units.smul_def]

section Surface

variable [FiniteDimensional ℝ E] {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  [IsManifold I ∞ F] [T2Space F] [PathConnectedSpace F] {oF : Manifold.Orientation I F} {x : F}

/-- For a thickened surface and its projection to the surface this is the action of the cohomology
of the surface on its skein algebra. -/
theorem signAction_fst (ε : FundamentalGroup F x →* ℤˣ) (v : Skein.SkeinAlgebra oF R A) :
    signAction (thickenedOrientation oF) R A ContinuousMap.fst x ε v =
      SkeinAlgebra.signAction oF R A x ε v := by
  refine LinearMap.congr_fun
    (f := (signAction (thickenedOrientation oF) R A ContinuousMap.fst x ε).toLinearMap)
    (g := (SkeinAlgebra.signAction oF R A x ε).toLinearMap)
    (Skein.SkeinModule.hom_ext _ R A fun K => ?_) v
  obtain ⟨n, γ, c, hc, hγ⟩ := K.exists_hasCores_map ContinuousMap.fst x
  exact (signAction_mk _ R A ε hc hγ).trans (SkeinAlgebra.signAction_mk oF R A ε hc hγ).symm

end Surface

section Annulus

open Manifold.PuncturedTangentBundle

variable (o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂˣ)

/-- The class of the circle that is not trivial, along the map of the thickened open annulus
`ℂˣ × ℝ` to the circle, multiplies the class of each circle around the puncture by `-1`. -/
theorem signAction_windingSign_unitsCircle (R : Type*) [CommRing R] (A : Rˣ) (z : Circle) (u : ℂˣ) :
    signAction (thickenedOrientation o) R A (unitsDirection.comp ContinuousMap.fst) z
        (FundamentalGroup.windingSign (ContinuousMap.id Circle) z)
        (curveClass o R A (Set.range (unitsCircleThrough u))) =
      -curveClass o R A (Set.range (unitsCircleThrough u)) := by
  obtain ⟨K, hK, hc⟩ := KCF.exists_hasCores_curveClass o R A (unitsCircleThrough u)
    (unitsCircleThrough_injective u) (contMDiff_unitsCircleThrough u)
    (mfderiv_unitsCircleThrough_ne_zero u) fun _ => BoundarylessManifold.isInteriorPoint
  obtain ⟨g, hg⟩ := FundamentalGroup.exists_representsLoop z
    (unitsDirection.comp (unitsCircleThrough u))
  rw [hK, signAction_mk_knot _ hc (g := g) hg, FundamentalGroup.windingSign_of_representsLoop _ hg,
    ContinuousMap.id_comp, Circle.degree_eq_one_of_eq_mul_const (unitsDirection u)
      (unitsDirection_unitsCircleThrough u), zpow_one, Units.smul_def, Units.val_neg, Units.val_one,
    neg_one_smul]

/-- This class does not act as the identity, at `A = -1` over the complex numbers. -/
theorem signAction_windingSign_ne_one (z : Circle) :
    signAction (thickenedOrientation o) ℂ (-1) (unitsDirection.comp ContinuousMap.fst) z
      (FundamentalGroup.windingSign (ContinuousMap.id Circle) z) ≠ 1 := fun h =>
  curveClass_ne_neg o (by norm_num) (unitsCircleThrough 1) (unitsCircleThrough_injective 1)
    (contMDiff_unitsCircleThrough 1) (mfderiv_unitsCircleThrough_ne_zero 1)
    (fun _ => BoundarylessManifold.isInteriorPoint)
    ((DFunLike.congr_fun h _).symm.trans (signAction_windingSign_unitsCircle o ℂ (-1) z 1))

end Annulus

end Published2.SkeinModule.SignActionSanity
