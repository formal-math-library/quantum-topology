/-
Skeins moved by a diffeomorphism, read in the two skein modules of a thickened surface.
-/
import Canon.Bridge.Proofs.Skein.LinkClassMap
import Canon.Bridge.Proofs.Skein.SkeinAlgebra
import Canon.Lemmas.QuantumRep.RepTransport
import Canon.Other.Proofs.Skein.SkeinAlgebra.Map

/-!
# Moved skeins in the two skein modules

For a surface `F` and a linear map from the skein module of `F × ℝ` of the other part of the library to ours
that sends links to their thickenings, the map is onto and commutes with `f × id` for a
diffeomorphism `f` of `F`.  So a diffeomorphism that fixes the skein algebra of the other part of the library
fixes the skein module of `F × ℝ`, at every parameter.

## Main results

* `QuantumRep.AsymptoticFaithfulness.surjective_of_hom`: the comparison is onto.
* `QuantumRep.AsymptoticFaithfulness.map_eq_self_of_inducedMap_eq_self`: fixed skein algebras
  give fixed skein modules.
* `QuantumRep.AsymptoticFaithfulness.exists_inducedMap_ne_of_mk_ne`: a framed link moved in the
  skein module gives a moved element of the skein algebra.
-/

open Set Function
open scoped Manifold ContDiff
open Skein.OtherBridge

noncomputable section

namespace QuantumRep.AsymptoticFaithfulness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  [BoundarylessManifold I F] {o : Manifold.Orientation I F}
  {R : Type*} [CommRing R] {A : Rˣ}
  (hom : Canon.SkeinModule (Skein.thickenedOrientation o).toOther R A →ₗ[R]
    Skein.SkeinModule (Skein.thickenedOrientation o) R A)
  (hhom : ∀ L K, linkClass L = Quotient.mk _ K →
    hom (Canon.SkeinModule.mk _ R A L) = Skein.SkeinModule.mk _ R A K)

include hhom in
/-- A linear map that sends links to their thickenings is onto. -/
theorem surjective_of_hom : Surjective hom := fun y => by
  induction y using Skein.SkeinModule.induction_on with
  | hmk K =>
    obtain ⟨L, hL⟩ := exists_linkClass_eq
      (Quotient.mk (Skein.FramedLink.isotopySetoid (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) K)
    exact ⟨_, hhom L K hL⟩
  | hadd x y hx hy =>
    obtain ⟨u, rfl⟩ := hx
    obtain ⟨v, rfl⟩ := hy
    exact ⟨u + v, map_add hom u v⟩
  | hsmul r x hx =>
    obtain ⟨u, rfl⟩ := hx
    exact ⟨r • u, map_smul hom r u⟩

include hhom in
/-- Thickening commutes with the maps of an injective orientation preserving smooth map. -/
theorem hom_map {k : F × ℝ → F × ℝ}
    (hk : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞ k) (hki : Injective k)
    (hko : Canon.IsOrientationPreserving (Skein.thickenedOrientation o).toOther
      (Skein.thickenedOrientation o).toOther k)
    (x : Canon.SkeinModule (Skein.thickenedOrientation o).toOther R A) :
    hom (Canon.SkeinModule.map R A hk hki hko x) =
      Skein.SkeinModule.map (Skein.thickenedOrientation o) (Skein.thickenedOrientation o) R A k
        (hom x) := by
  have hko' := ((Skein.thickenedOrientation o).preserves_toOther_iff _ k).1 hko
  induction x using Canon.SkeinModule.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hmk r L =>
    obtain ⟨K, hK⟩ := Quotient.mk_surjective (linkClass L)
    rw [map_smul, map_smul, map_smul, map_smul, Canon.SkeinModule.map_mk, hhom L K hK.symm,
      Skein.SkeinModule.map_mk hk hki hko']
    exact congrArg (r • ·) (hhom _ _ (linkClass_map hk hki hko' hko.injective_mfderiv
      (fun _ _ => BoundarylessManifold.isInteriorPoint) hK.symm))

variable {f : F → F} (hf : ContMDiff I I ∞ f) (hinj : Injective f)
  (ho : Canon.IsOrientationPreserving o.toOther o.toOther f)

include hhom in
/-- The comparison with the skein algebra commutes with the maps induced by `f`. -/
theorem hom_thickeningModuleEquiv_inducedMap (x : Canon.SkeinAlgebra o.toOther R A) :
    hom (thickeningModuleEquiv o R A (Canon.SkeinAlgebra.inducedMap R A hf hinj ho x)) =
      Skein.SkeinModule.map (Skein.thickenedOrientation o) (Skein.thickenedOrientation o) R A
        (Prod.map f id) (hom (thickeningModuleEquiv o R A x)) := by
  have hk : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞ (Prod.map f (id : ℝ → ℝ)) :=
    hf.prodMap contMDiff_id
  have hko : Canon.IsOrientationPreserving (Skein.thickenedOrientation o).toOther
      (Skein.thickenedOrientation o).toOther (Prod.map f (id : ℝ → ℝ)) :=
    ((Skein.thickenedOrientation o).preserves_toOther_iff _ _).2
      (preserves_prodMap_id hf ((o.preserves_toOther_iff o f).1 ho))
  rw [← hom_map hom hhom hk (hinj.prodMap injective_id) hko]
  refine congrArg hom ?_
  have hc : Prod.map f (id : ℝ → ℝ) ∘ fromThickening =
      (fromThickening : F × Canon.openUnitInterval → F × ℝ) ∘ Prod.map f id := rfl
  have hj := Canon.Skein.contMDiff_thicken hf
  have hjo := Canon.Skein.isOrientationPreserving_thicken hf ho
  have hs := contMDiff_fromThickening.comp hj
  have hi := fromThickening_injective.comp (hinj.prodMap (injective_id (α := Canon.openUnitInterval)))
  have hoo := (isOrientationPreserving_fromThickening o).comp hjo
    (contMDiff_fromThickening.mdifferentiable (by simp)) (hj.mdifferentiable (by simp))
  show Canon.SkeinModule.map R A contMDiff_fromThickening fromThickening_injective
      (isOrientationPreserving_fromThickening o)
      (Canon.SkeinModule.map R A hj (hinj.prodMap injective_id) hjo x) =
    Canon.SkeinModule.map R A hk (hinj.prodMap injective_id) hko
      (Canon.SkeinModule.map R A contMDiff_fromThickening fromThickening_injective
        (isOrientationPreserving_fromThickening o) x)
  exact (Canon.SkeinModule.map_map_apply rfl hj _ hjo contMDiff_fromThickening
    fromThickening_injective (isOrientationPreserving_fromThickening o) hs hi hoo x).trans
      (Canon.SkeinModule.map_map_apply hc.symm contMDiff_fromThickening fromThickening_injective
        (isOrientationPreserving_fromThickening o) hk (hinj.prodMap injective_id) hko hs hi hoo
        x).symm

include hhom in
/-- A map that fixes the skein algebra of the other part of the library fixes the skein module of `F × ℝ`. -/
theorem map_eq_self_of_inducedMap_eq_self
    (hfix : ∀ x : Canon.SkeinAlgebra o.toOther R A,
      Canon.SkeinAlgebra.inducedMap R A hf hinj ho x = x)
    (y : Skein.SkeinModule (Skein.thickenedOrientation o) R A) :
    Skein.SkeinModule.map (Skein.thickenedOrientation o) (Skein.thickenedOrientation o) R A
      (Prod.map f id) y = y := by
  obtain ⟨z, rfl⟩ := surjective_of_hom hom hhom y
  obtain ⟨x, rfl⟩ := (thickeningModuleEquiv o R A).surjective z
  exact (hom_thickeningModuleEquiv_inducedMap hom hhom hf hinj ho x).symm.trans
    (congrArg (fun u => hom (thickeningModuleEquiv o R A u)) (hfix x))

include hhom in
/-- If a framed link and its image under `f × id` differ in the skein module of `F × ℝ`, then `f`
moves the skein algebra of the other part of the library. -/
theorem exists_inducedMap_ne_of_mk_ne
    (h : ∃ L L' : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ),
      (L' : Set (F × ℝ)) = Prod.map f id '' (L : Set (F × ℝ)) ∧
      Skein.SkeinModule.mk (Skein.thickenedOrientation o) R A L' ≠
        Skein.SkeinModule.mk (Skein.thickenedOrientation o) R A L) :
    ∃ x : Canon.SkeinAlgebra o.toOther R A,
      Canon.SkeinAlgebra.inducedMap R A hf hinj ho x ≠ x := by
  obtain ⟨L, L', hLL', hne⟩ := h
  by_contra! hfix
  refine hne ?_
  rw [← Skein.SkeinModule.map_mk_of_coe_eq (hf.prodMap contMDiff_id)
    (hinj.prodMap injective_id) (preserves_prodMap_id hf ((o.preserves_toOther_iff o f).1 ho))
    hLL']
  exact map_eq_self_of_inducedMap_eq_self hom hhom hf hinj ho hfix _

end QuantumRep.AsymptoticFaithfulness
