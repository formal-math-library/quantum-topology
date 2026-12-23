/-
The action of the mapping class group on cut systems.
-/
import Canon.Surface.CutSystem
import Canon.Surface.Homeotopy

/-!
# Mapping classes act on cut systems

On a compact manifold an isotopy of homeomorphisms moves every curve within its class, so the
action of homeomorphisms on cut systems passes to mapping classes.

## Main results

* `Surface.CutSystem.smul_eq_self_of_isotopicThrough`: a homeomorphism isotopic to the identity
  fixes every cut system.
* `Surface.CutSystem.instMulActionHomeoMod.image`: the image of a cut system under a mapping
  class.
* `Surface.CutSystem.instMulActionHomeoMod`, the action of mapping classes, and
  `Surface.CutSystem.mk_smul`.
-/

open scoped Manifold

namespace Surface

/-- On a compact space a homeomorphism isotopic to the identity moves every set to an isotopic
set. -/
theorem isotopicWithCompactSupport_image_of_isotopicThrough {X : Type*} [TopologicalSpace X]
    [CompactSpace X] {G : Subgroup (X ≃ₜ X)} {f : X ≃ₜ X}
    (h : Homeomorph.IsotopicThrough G f 1) (K : Set X) :
    IsotopicWithCompactSupport K (f '' K) := by
  obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopicThrough_iff.1 h.symm
  choose k _ hkF using hF
  have hk1 : k 1 = f := Homeomorph.ext fun x => (hkF 1 x).trans (h1 x)
  rw [← hk1]
  refine IsotopicWithCompactSupport.of_family k ?_ ?_ isCompact_univ (fun _ x hx => absurd trivial hx) K
  · simp only [hkF]
    exact F.continuous
  · exact Homeomorph.ext fun x => (hkF 0 x).trans (h0 x)

namespace CutSystem

/-- On a compact space a homeomorphism isotopic to the identity fixes every cut system. -/
theorem smul_eq_self_of_isotopicThrough {X : Type*} [TopologicalSpace X] [CompactSpace X] {g : ℕ}
    {G : Subgroup (X ≃ₜ X)} {f : X ≃ₜ X} (h : Homeomorph.IsotopicThrough G f 1)
    (s : CutSystem X g) : f • s = s := by
  have key : ∀ a : CurveClass X, CurveClass.map f a = a := fun a => by
    obtain ⟨C, hC, rfl⟩ := a.exists_mk
    exact CurveClass.mk_eq_mk_iff.2
      (isotopicWithCompactSupport_image_of_isotopicThrough h C).symm
  exact CutSystem.ext (by simp [smul_def, map, key])

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S] [CompactSpace S]
  {o : Manifold.Orientation I S} {P : Set S} {g : ℕ}

/-- The image of a cut system under a mapping class is its image under any homeomorphism of that
class: as `S` is compact, isotopic homeomorphisms give the same image. -/
def instMulActionHomeoMod.image (φ : HomeoMod o P) (s : CutSystem S g) : CutSystem S g :=
  Quotient.liftOn' φ (fun f => s.map (f : S ≃ₜ S)) fun f f' hf => by
    have h := smul_eq_self_of_isotopicThrough
      (Homeomorph.mem_isotopicToOne.1 (QuotientGroup.eq.1 (Quotient.sound' hf))) s
    rw [Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, inv_smul_eq_iff] at h
    exact h.symm

/-- The action of mapping classes on cut systems: the class of a homeomorphism `f` sends a cut
system to its image under `f`, which depends on the class of `f` alone as `S` is compact.

See more: standard notion (Hatcher–Thurston, A presentation for the mapping class group of a closed orientable surface, Topology 19 (1980), §1)
See more: bakalov-kirillov-lego-teichmuller-game p.25
See more: bakalov-kirillov-lego-teichmuller-game p.5
Convention: a left action by images of curves, on minimal cut systems of a closed surface, the action on all cut systems being `Surface.ESurface.CutSystem.instMulActionHomeoMod`; classes of orientation-preserving homeomorphisms fixing the boundary and preserving `P`, `P = ∅` in the source. -/
instance instMulActionHomeoMod : MulAction (HomeoMod o P) (CutSystem S g) where
  smul := instMulActionHomeoMod.image
  one_smul := map_refl
  mul_smul φ ψ s := Quotient.inductionOn₂' φ ψ fun f f' => map_trans (f' : S ≃ₜ S) (f : S ≃ₜ S) s

/-- A mapping class acts as each of its representatives. -/
theorem mk_smul (f : homeoGroup o P) (s : CutSystem S g) :
    (QuotientGroup.mk f : HomeoMod o P) • s = (f : S ≃ₜ S) • s :=
  rfl

end CutSystem

end Surface
