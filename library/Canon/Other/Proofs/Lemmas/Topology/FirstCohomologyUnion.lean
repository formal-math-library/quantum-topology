import Canon.Other.Proofs.Lemmas.Topology.ClosedCurveClasses
import Canon.Other.Proofs.Lemmas.Topology.FirstCohomologyExtension
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.ModTwo
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# Classes modulo two on the union of two open sets

When two open sets meet in a path connected set, a homomorphism to `ℤ/2` on the first homology of
each, equal on the closed curves of their intersection, comes from exactly one on their union.

## Main results

* `Canon.existsUnique_hom_union`
-/

noncomputable section

open Set

namespace Canon

variable {X : Type} [TopologicalSpace X] {A B C : Set X}

/-- The restriction of a homomorphism on the first homology to a smaller set. -/
def restrictHom {G : Type*} [AddCommGroup G] (h : A ⊆ B) (u : singularHomology 1 B →+ G) :
    singularHomology 1 A →+ G :=
  u.comp (singularHomologyMap 1 (ContinuousMap.inclusion h))

@[simp] lemma restrictHom_closedCurveClass {G : Type*} [AddCommGroup G] (h : A ⊆ B)
    (u : singularHomology 1 B →+ G) (γ : C(Circle, A)) :
    restrictHom h u (closedCurveClass γ) =
      u (closedCurveClass ((ContinuousMap.inclusion h).comp γ)) := by
  rw [restrictHom, AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass]

lemma restrictHom_restrictHom {G : Type*} [AddCommGroup G] (h : A ⊆ B) (h' : B ⊆ C)
    (u : singularHomology 1 C →+ G) :
    restrictHom h (restrictHom h' u) = restrictHom (h.trans h') u := by
  refine AddMonoidHom.ext fun x => ?_
  simp only [restrictHom, AddMonoidHom.comp_apply, ← singularHomologyMap_comp]
  rfl

/-- A path connected space has no reduced homology in degree zero. -/
theorem reducedHomology_zero_eq_zero [PathConnectedSpace X] (y : ReducedHomology X 0) : y = 0 := by
  obtain ⟨z, rfl⟩ := reducedClass_surjective y
  exact reducedClass_eq_zero.2 (exists_boundary_eq_of_chainAugmentation_eq_zero z.2)

/-- Gluing classes modulo two across two open sets with path connected intersection. -/
theorem existsUnique_hom_union (hA : IsOpen A) (hB : IsOpen B) (hC : A ∪ B = C)
    (hconn : IsPathConnected (A ∩ B))
    (u : singularHomology 1 A →+ ZMod 2) (v : singularHomology 1 B →+ ZMod 2)
    (h : restrictHom inter_subset_left u = restrictHom inter_subset_right v) :
    ∃! w : singularHomology 1 C →+ ZMod 2,
      restrictHom (hC ▸ subset_union_left) w = u ∧ restrictHom (hC ▸ subset_union_right) w = v := by
  subst hC
  set U : Set ↥(A ∪ B) := Subtype.val ⁻¹' A
  set V : Set ↥(A ∪ B) := Subtype.val ⁻¹' B
  have hU : IsOpen U := hA.preimage continuous_subtype_val
  have hV : IsOpen V := hB.preimage continuous_subtype_val
  have hcov : U ∪ V = univ := eq_univ_of_forall fun p => p.2
  let fA : C(U, A) := ⟨fun p => ⟨p.1.1, p.2⟩, by fun_prop⟩
  let fB : C(V, B) := ⟨fun p => ⟨p.1.1, p.2⟩, by fun_prop⟩
  let gA : C(A, U) := ⟨fun p => ⟨⟨p.1, Or.inl p.2⟩, p.2⟩, by fun_prop⟩
  let gB : C(B, V) := ⟨fun p => ⟨⟨p.1, Or.inr p.2⟩, p.2⟩, by fun_prop⟩
  have hUV : PathConnectedSpace ↥(U ∩ V) := by
    have := isPathConnected_iff_pathConnectedSpace.1 hconn
    exact (show Function.Surjective (fun p : ↥(A ∩ B) =>
      (⟨⟨p.1, Or.inl p.2.1⟩, p.2⟩ : ↥(U ∩ V))) from fun q => ⟨⟨q.1.1, q.2⟩, rfl⟩).pathConnectedSpace
        (by fun_prop)
  have huv : ∀ x : singularHomology 1 ↥(U ∩ V),
      u (singularHomologyMap 1 fA (singularHomologyMap 1
        (ContinuousMap.inclusion inter_subset_left) x)) =
      v (singularHomologyMap 1 fB (singularHomologyMap 1
        (ContinuousMap.inclusion inter_subset_right) x)) := fun x => by
    let j : C(↥(U ∩ V), ↥(A ∩ B)) := ⟨fun p => ⟨p.1.1, p.2⟩, by fun_prop⟩
    have := DFunLike.congr_fun h (singularHomologyMap 1 j x)
    simp only [restrictHom, AddMonoidHom.comp_apply, ← singularHomologyMap_comp] at this ⊢
    exact this
  let Φ : singularHomology 1 U × singularHomology 1 V →+ singularHomology 1 ↥(A ∪ B) :=
    (singularHomologyMap 1 (subtypeInclusion U)).coprod
      (singularHomologyMap 1 (subtypeInclusion V))
  let Ψ : singularHomology 1 U × singularHomology 1 V →+ ZMod 2 :=
    (u.comp (singularHomologyMap 1 fA)).coprod (v.comp (singularHomologyMap 1 fB))
  let ι : ZMod 2 →+ AddCircle (1 : ℝ) :=
    ZMod.lift 2 ⟨zmultiplesHom _ ((1 / 2 : ℝ) : AddCircle (1 : ℝ)), by
      rw [zmultiplesHom_apply, ← AddCircle.coe_zsmul]; norm_num⟩
  have hι : Function.Injective ι := (injective_iff_map_eq_zero ι).2 fun a ha => by
    fin_cases a
    · rfl
    · have e : ι ((1 : ℤ) : ZMod 2) = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
        simp only [ι, ZMod.lift_coe, zmultiplesHom_apply, one_zsmul]
      change ι ((1 : ℤ) : ZMod 2) = 0 at ha
      rw [e, AddCircle.coe_eq_zero_iff] at ha
      obtain ⟨n, hn⟩ := ha
      rw [zsmul_eq_mul, mul_one] at hn
      have h2 : (2 * n : ℤ) = 1 := by
        have : (2 : ℝ) * n = 1 := by rw [hn]; norm_num
        exact_mod_cast this
      omega
  have hker : ∀ p, Φ p = 0 → Ψ p = 0 := fun p hp => hι (by
    obtain ⟨w, hw1, hw2⟩ := exists_singularHomology_hom_extension hU hV hcov
      (ι.comp (u.comp (singularHomologyMap 1 fA))) (ι.comp (v.comp (singularHomologyMap 1 fB)))
      fun x => congrArg ι (huv x)
    have e : w (Φ p) = ι (Ψ p) := by
      simp [Φ, Ψ, hw1, hw2]
    rw [map_zero, ← e, hp, map_zero])
  have hsurj : Function.Surjective Φ := fun x => by
    obtain ⟨x, rfl⟩ := (reducedHomologyEquiv _ 0).surjective x
    have hd := reducedHomology_zero_eq_zero (connectingMap hU hV hcov 0 x)
    obtain ⟨a, b, rfl⟩ := exists_eq_add_of_connectingMap_eq_zero hU hV hcov hd
    exact ⟨(reducedHomologyEquiv _ 0 a, reducedHomologyEquiv _ 0 b), by
      simp [Φ, reducedHomologyEquiv_naturality]⟩
  let w := Φ.liftOfSurjective hsurj ⟨Ψ, fun p hp => hker p hp⟩
  have hw : ∀ p, w (Φ p) = Ψ p := fun p =>
    AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨Ψ, _⟩ p
  refine ⟨w, ⟨AddMonoidHom.ext fun a => ?_, AddMonoidHom.ext fun b => ?_⟩, fun w' hw' => ?_⟩
  · have := hw (singularHomologyMap 1 gA a, 0)
    simp only [Φ, Ψ, AddMonoidHom.coprod_apply, map_zero, add_zero, AddMonoidHom.comp_apply,
      ← singularHomologyMap_comp] at this
    rw [show fA.comp gA = ContinuousMap.id _ from rfl, singularHomologyMap_id] at this
    exact this
  · have := hw (0, singularHomologyMap 1 gB b)
    simp only [Φ, Ψ, AddMonoidHom.coprod_apply, map_zero, zero_add, AddMonoidHom.comp_apply,
      ← singularHomologyMap_comp] at this
    rw [show fB.comp gB = ContinuousMap.id _ from rfl, singularHomologyMap_id] at this
    exact this
  · refine singularHomology_hom_ext hU hV hcov (fun y _ _ => reducedHomology_zero_eq_zero y)
      (fun x => ?_) fun y => ?_
    · refine Eq.trans ?_ ((hw (x, 0)).symm.trans (by simp [Φ]))
      have := DFunLike.congr_fun hw'.1 (singularHomologyMap 1 fA x)
      simp only [restrictHom, AddMonoidHom.comp_apply, ← singularHomologyMap_comp] at this
      simp only [Ψ, AddMonoidHom.coprod_apply, map_zero, add_zero, AddMonoidHom.comp_apply]
      exact this
    · refine Eq.trans ?_ ((hw (0, y)).symm.trans (by simp [Φ]))
      have := DFunLike.congr_fun hw'.2 (singularHomologyMap 1 fB y)
      simp only [restrictHom, AddMonoidHom.comp_apply, ← singularHomologyMap_comp] at this
      simp only [Ψ, AddMonoidHom.coprod_apply, map_zero, zero_add, AddMonoidHom.comp_apply]
      exact this

end Canon

end
