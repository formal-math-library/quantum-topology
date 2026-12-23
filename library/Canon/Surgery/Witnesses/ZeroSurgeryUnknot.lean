/-
The hypotheses of Gabai's theorems on the zero surgery, checked on the unknot.
-/
import Canon.Knot.Framing.Sanity
import Canon.Knot.Seifert.Sanity
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Surgery.UnknotSurgery
import Canon.Lemmas.SingularHomology.SphereClass
import Canon.Manifold3.CappedSurface.Sanity
import Canon.Manifold3.Irreducible.Sanity
import Canon.Manifold3.ThurstonNorm
import Canon.Surface.ChiMinus.Sanity
import Canon.TopManifold.Witnesses.ClosedSurface

/-!
# The zero surgery on the unknot

The theorems of Gabai on the zero surgery on a knot `K` of the 3-sphere are stated for a
zero-framed tube `T` of `K` and a space `W` with `Manifold3.IsDehnSurgery T (fun _ => 0)
(fun _ => 1) W`. Here these data are exhibited for the unknot, where everything is explicit: the
tube is the standard tube of the great circle and `W` is `S¹ × S²`.

* `Surgery.Unknot.exists_tube_unknot_toSphere`: the unknot of the 3-sphere has a zero-framed tube
  whose zero surgery is `S¹ × S²`.
* `Surgery.Unknot.exists_nonseparating_sphere`: the hypotheses of the genus bound hold together for
  the unknot and `g = 0`, with the sphere `{1} × S²`, and so does its conclusion.
* `Surgery.Unknot.exists_homeomorph_circle_prod_sphere`: the hypotheses of Property R hold together
  for the unknot, and so does its conclusion.
* `Surgery.Unknot.exists_isDehnSurgery_not_isIrreducible`: the zero surgery on the unknot is not
  irreducible and contains a non-separating 2-sphere, so the irreducibility theorem needs its
  hypothesis that the knot is not trivial.
* `Surgery.Unknot.exists_isCappedOff_thurstonNorm_eq`: the spanning disc of the unknot, a Seifert
  surface of least genus, capped off in the zero surgery is the sphere `{1} × S²`; every class
  that it carries has Thurston norm `0`, the complexity of the sphere.
-/

namespace Surgery.Unknot

open Metric

/-- The unknot of the 3-sphere has a zero-framed tube whose zero surgery is `S¹ × S²`. -/
theorem exists_tube_unknot_toSphere :
    ∃ T : Knot.Tube Knot.unknot.toSphere, T.IsZeroFramed ∧
      Manifold3.IsDehnSurgery T (fun _ => 0) (fun _ => 1)
        (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  rw [← greatCircle_eq_unknot_toSphere]
  exact ⟨Knot.SphereTube.tube 0, Knot.SphereTube.isZeroFramed_tube_zero, isDehnSurgery_tube_zero⟩

/-- The hypotheses of the genus bound hold together for the unknot: its zero surgery `S¹ × S²`
contains the locally flat sphere `{1} × S²`, a closed surface of genus `0` with connected
complement. The conclusion holds as well: the genus of the unknot is at most `0`. -/
theorem exists_nonseparating_sphere :
    ∃ (T : Knot.Tube Knot.unknot.toSphere)
      (S : Set (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)),
      T.IsZeroFramed ∧
      Manifold3.IsDehnSurgery T (fun _ => 0) (fun _ => 1)
        (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      TopManifold.IsProperSubmanifold 3 2 S ∧ Surface.IsOfType S 0 0 0 ∧ IsConnected Sᶜ ∧
      Knot.genus Knot.unknot.toSphere ≤ 0 := by
  obtain ⟨T, hT, hW⟩ := exists_tube_unknot_toSphere
  exact ⟨T, _, hT, hW, TopManifold.isProperSubmanifold_singleton_prod_sphere 1,
    TopManifold.isOfType_singleton_prod_sphere 1,
    TopManifold.isConnected_compl_singleton_prod_sphere 1,
    Knot.SeifertSanity.genus_unknot_toSphere.le⟩

/-- The hypotheses of Property R hold together for the unknot: its zero surgery is homeomorphic
to `S¹ × S²`. The conclusion holds as well, the knot being the unknot. -/
theorem exists_homeomorph_circle_prod_sphere :
    ∃ (T : Knot.Tube Knot.unknot.toSphere) (W : Type) (_ : TopologicalSpace W),
      T.IsZeroFramed ∧ Manifold3.IsDehnSurgery T (fun _ => 0) (fun _ => 1) W ∧
      Nonempty (W ≃ₜ Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      Knot.unknot.toSphere.IsotopicB Knot.unknot.toSphere := by
  obtain ⟨T, hT, hW⟩ := exists_tube_unknot_toSphere
  exact ⟨T, _, _, hT, hW, ⟨Homeomorph.refl _⟩, Knot.Link.IsotopicB.refl _⟩

/-- The zero surgery on the unknot is not irreducible: the unknot has a zero-framed tube whose
zero surgery, `S¹ × S²`, is not irreducible and contains an embedded 2-sphere, the middle level of
an open embedding of `S² × ℝ`, whose complement is connected. So both parts of the conclusion of
the irreducibility theorem fail for the unknot: the theorem needs its hypothesis that the knot is
not trivial. -/
theorem exists_isDehnSurgery_not_isIrreducible :
    ∃ (T : Knot.Tube Knot.unknot.toSphere) (W : Type) (_ : TopologicalSpace W),
      T.IsZeroFramed ∧ Manifold3.IsDehnSurgery T (fun _ => 0) (fun _ => 1) W ∧
      ¬ Manifold3.IsIrreducible W ∧
      ∃ c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → W, Topology.IsOpenEmbedding c ∧
        IsPreconnected (Set.range fun x => c (x, 0))ᶜ := by
  obtain ⟨T, hT, hW⟩ := exists_tube_unknot_toSphere
  refine ⟨T, _, _, hT, hW, fun h => Manifold3.not_isIrreducible_circle_prod_sphere ?_, ?_⟩
  · have e : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 = {x | ‖x‖ = 1} := by
      ext x
      simp
    exact h.of_homeomorph ((Homeomorph.refl Circle).prodCongr (Homeomorph.setCongr e))
  · obtain ⟨c, hc, hr⟩ := Circle.exists_isOpenEmbedding_range_eq_singleton_prod
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    exact ⟨c, hc, hr ▸ (TopManifold.isConnected_compl_singleton_prod_sphere 1).isPreconnected⟩

/-- The data of the theorem on the Thurston norm of the zero surgery, for the unknot. The spanning
disc `F` of the unknot is a Seifert surface whose genus is the genus of the knot, and it is capped
off in the zero surgery `S¹ × S²` to the sphere `S = {1} × S²`: a locally flat closed surface of
the genus of the knot, which carries a homology class. For every class `α` that it carries, `S`
is norm-minimising: it has a complexity, which is the Thurston norm of `α`, and this norm is
`2 g - 2 = 0`, for the genus `g = 0` of the unknot. -/
theorem exists_isCappedOff_thurstonNorm_eq :
    ∃ (T : Knot.Tube Knot.unknot.toSphere)
      (F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (S : Set (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)),
      T.IsZeroFramed ∧
      Manifold3.IsDehnSurgery T (fun _ => 0) (fun _ => 1)
        (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      Knot.IsSeifertSurface Knot.unknot.toSphere F ∧
      Surface.IsOfType F (Knot.genus Knot.unknot.toSphere) 1 0 ∧
      Manifold3.IsCappedOff T F S ∧
      TopManifold.IsProperSubmanifold 3 2 S ∧
      Surface.IsOfType S (Knot.genus Knot.unknot.toSphere) 0 0 ∧
      (∃ α, AlgebraicTopology.IsSurfaceClass S α) ∧
      ∀ α, AlgebraicTopology.IsSurfaceClass S α →
        (∃ c : ℕ, Surface.HasChiMinus S c ∧ Manifold3.thurstonNorm α = c) ∧
          Manifold3.thurstonNorm α = ((2 * Knot.genus Knot.unknot.toSphere - 2 : ℕ) : ℕ∞) := by
  have hg : Knot.genus Knot.unknot.toSphere = 0 := Knot.OpenBook.genus_unknot_toSphere
  obtain ⟨-, hz, hF, hFg, hcap, hSg⟩ := Manifold3.isCappedOff_seifertSurface_greatCircle
  rw [← greatCircle_eq_unknot_toSphere] at hg ⊢
  have hS := (Manifold3.IsCappedOff.isProperSubmanifold_of_hemisphereDisc hcap).1
  have hS0 : Surface.HasChiMinus
      ({q | q.1 = 1} : Set (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) 0 := by
    have h := Surface.ChiMinusSanity.hasChiMinus_of_isOfType hSg
    rwa [hg] at h
  have hnorm : ∀ α, AlgebraicTopology.IsSurfaceClass
      ({q | q.1 = 1} : Set (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) α →
      Manifold3.thurstonNorm α = 0 := by
    intro α hα
    refine le_antisymm ?_ bot_le
    unfold Manifold3.thurstonNorm
    exact iInf_le_of_le _ (iInf_le_of_le 0 (iInf_le_of_le hS (iInf_le_of_le hα
      (iInf_le_of_le hS0 le_rfl))))
  refine ⟨Knot.SphereTube.tube 0, _, _, hz, isDehnSurgery_tube_zero, hF, hFg, hcap, hS, hSg, ?_,
    fun α hα => ⟨⟨0, hS0, by rw [hnorm α hα]; rfl⟩, ?_⟩⟩
  · rw [Manifold3.setOf_fst_eq_one]
    exact AlgebraicTopology.exists_isSurfaceClass_singleton_prod_sphere 1
  · rw [hnorm α hα, hg]
    rfl

end Surgery.Unknot
