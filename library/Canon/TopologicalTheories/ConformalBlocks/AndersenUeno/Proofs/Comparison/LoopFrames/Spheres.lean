/-
The spheres of a loop frame.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.CutRank
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.PairSpheres
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.SourceTransport
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.StandardSpheres.Glueing

/-!
# The spheres of a loop frame

Two spheres with three points which glue to one with four are glued at a point of each.  A
sphere is glued from a sphere with three points and another, any two of its points lying over
given points of the first, and two spheres glue at a point of each in either order.

## Main results

* `FarTopology.ConformalBlocks.SkeinVacua.exists_glueing_threeSphere`: a three-pointed sphere
  split off.
* `FarTopology.ConformalBlocks.SkeinVacua.exists_summands`: the glued points of the four-pointed
  sphere.
* `FarTopology.ConformalBlocks.SkeinVacua.exists_glueing_union_isSphere_of_or`: either order.
-/

open BordismB BordismB.MarkedSurface AlgebraicTopology Set Function
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.ConformalBlocks.SkeinVacua

/-- **A three-pointed sphere split off a sphere**, two given points of which lie over two given
points of the three. -/
theorem exists_glueing_threeSphere {T : MarkedSurface} (hT : IsSphere T) {a b : T.points}
    (hab : a ≠ b) {x y z : (standardSphere 3).points} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃ (R : MarkedSurface) (t : R.points) (d : _)
      (G : (R.union (standardSphere 3)).Glueing (sumInl R (standardSphere 3) t)
        (sumInr R (standardSphere 3) z) d T),
      IsSphere R ∧ G.collapse a = Sum.inr x.1 ∧ G.collapse b = Sum.inr y.1 := by
  classical
  have := hT.1
  obtain ⟨j, rfl⟩ := (standardNumbering 3).surjective z
  have key : ∀ w : (standardSphere 3).points, w ≠ standardNumbering 3 j →
      ∃ k : Fin 2, w = standardNumbering 3 (j + k.succ) := fun w hw => by
    obtain ⟨i, rfl⟩ := (standardNumbering 3).surjective w
    obtain ⟨k, hk⟩ := Fin.exists_succ_eq.2 fun h : i - j = 0 =>
      hw (congrArg (standardNumbering 3) (sub_eq_zero.1 h))
    exact ⟨k, by rw [hk, add_sub_cancel]⟩
  obtain ⟨k₁, rfl⟩ := key x hxz
  obtain ⟨k₂, rfl⟩ := key y hyz
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card T.points = m + 2 :=
    Nat.exists_eq_add_of_le' (Fintype.one_lt_card_iff.2 ⟨a, b, hab⟩)
  let e₀ : Fin (m + 2) ≃ T.points := (finCongr hm.symm).trans (Fintype.equivFin T.points).symm
  let e := (e₀.setValue (Fin.natAdd m k₁) a).setValue (Fin.natAdd m k₂) b
  have hk : Fin.natAdd m k₁ ≠ Fin.natAdd m k₂ := fun h =>
    hxy (congrArg (fun k : Fin 2 => standardNumbering 3 (j + k.succ)) (Fin.natAdd_injective 2 m h))
  have hea : e (Fin.natAdd m k₁) = a := by
    have h1 : (e₀.setValue (Fin.natAdd m k₁) a) (Fin.natAdd m k₁) = a := Equiv.setValue_eq _ _ _
    refine Eq.trans ?_ h1
    show (e₀.setValue _ a) (Equiv.swap (Fin.natAdd m k₂) _ (Fin.natAdd m k₁)) = _
    refine congrArg _ (Equiv.swap_apply_of_ne_of_ne hk fun h => hab ?_)
    exact h1.symm.trans ((congrArg _ h).trans (Equiv.apply_symm_apply _ _))
  have heb : e (Fin.natAdd m k₂) = b := Equiv.setValue_eq _ _ _
  obtain ⟨f, hf⟩ := exists_markedDiffeo_standardSphere hT.2 _ e
  obtain ⟨d, hd⟩ := StandardSpheres.exists_isGlueingMap_pair (standardPoints (m + 1))
    (standardPoints 3) (standardRay (m + 1)) (standardRay 3) (standardNumbering (m + 1) 0)
    (standardNumbering 3 j)
  obtain ⟨G₀, -, hG₀⟩ := StandardSpheres.exists_glueing_standardSphere_concat (m := m) (n := 2)
    0 j d hd
  have := hT.subsingleton_cohomology
  obtain ⟨G, hG⟩ := StandardSpheres.exists_glueing_of_markedDiffeo G₀
    (⟨f.1.symm, f.2.symm⟩ : Morphism.MarkedDiffeo (standardSphere (m + 2)) T)
  have hpull : ∀ k, G.collapse (e k) = G₀.collapse (standardPoint (m + 2) k) := fun k => by
    refine Eq.trans ?_ (hG (standardPoint (m + 2) k))
    exact congrArg G.collapse ((f.1.symm_apply_apply _).symm.trans (congrArg f.1.symm (hf k)))
  refine ⟨standardSphere (m + 1), standardNumbering (m + 1) 0, d, G,
    isSphere_markedSphere _ _, ?_, ?_⟩
  · rw [← hea, hpull, hG₀]
    rfl
  · rw [← heb, hpull, hG₀]
    rfl

/-- **The two spheres are glued at a point of each**, as the glued sphere is connected and has
points over both. -/
theorem exists_summands {p q : ((standardSphere 3).union (standardSphere 3)).points}
    {c : Module.RaySpace (TangentSpace (𝓡 2)
        (p : ((standardSphere 3).union (standardSphere 3)).surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2)
        (q : ((standardSphere 3).union (standardSphere 3)).surface.carrier))}
    (G : ((standardSphere 3).union (standardSphere 3)).Glueing p q c (standardSphere 4))
    (hG : ∀ j : Fin 4, (∃ x, G.collapse (standardNumbering 4 j).1 = Sum.inl x) ↔ j = 0 ∨ j = 3) :
    ∃ w z : (standardSphere 3).points,
      (p = sumInl (standardSphere 3) (standardSphere 3) w ∧
        q = sumInr (standardSphere 3) (standardSphere 3) z) ∨
      (p = sumInr (standardSphere 3) (standardSphere 3) z ∧
        q = sumInl (standardSphere 3) (standardSphere 3) w) := by
  have : ConnectedSpace (standardSphere 4).surface.carrier :=
    (isSphere_markedSphere (standardPoints 4) (standardRay 4)).1
  have hconst : ∀ σ : ((standardSphere 3).union (standardSphere 3)).surface.carrier → Bool,
      Continuous σ → σ p = σ q → σ (G.collapse (standardPoint 4 0)) =
        σ (G.collapse (standardPoint 4 1)) := by
    intro σ hσ hpq
    let τ : Pinch (p : ((standardSphere 3).union (standardSphere 3)).surface.carrier) q → Bool :=
      Quotient.lift σ fun a b h => by
        rcases h with h | ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rw [h]
        · rw [ha, hb, hpq]
        · rw [ha, hb, hpq]
    exact PreconnectedSpace.constant (α := (standardSphere 4).surface.carrier)
      inferInstance ((hσ.quotient_lift _ : Continuous τ).comp G.continuous_pinch)
  obtain ⟨x₀, hx₀⟩ := (hG 0).2 (Or.inl rfl)
  obtain ⟨x₁, hx₁⟩ : ∃ x, G.collapse (standardPoint 4 1) = Sum.inr x := by
    rcases h : G.collapse (standardPoint 4 1) with x | x
    · exact absurd ((hG 1).1 ⟨x, h⟩) (by decide)
    · exact ⟨x, rfl⟩
  let σ : ((standardSphere 3).union (standardSphere 3)).surface.carrier → Bool :=
    Sum.elim (fun _ => true) fun _ => false
  have hσ : Continuous σ := continuous_const.sumElim continuous_const
  have hne : σ p ≠ σ q := fun h => by
    have := hconst σ hσ h
    rw [show G.collapse (standardPoint 4 0) = Sum.inl x₀ from hx₀, hx₁] at this
    exact Bool.noConfusion this
  obtain ⟨p | p, hp⟩ := p <;> obtain ⟨q | q, hq⟩ := q
  · exact absurd rfl hne
  · exact ⟨⟨p, Finset.inl_mem_disjSum.1 hp⟩, ⟨q, Finset.inr_mem_disjSum.1 hq⟩,
      Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨⟨q, Finset.inl_mem_disjSum.1 hq⟩, ⟨p, Finset.inr_mem_disjSum.1 hp⟩,
      Or.inr ⟨rfl, rfl⟩⟩
  · exact absurd rfl hne

/-- **Two spheres glue at a point of each, in either order.** -/
theorem exists_glueing_union_isSphere_of_or {S T : MarkedSurface} (hS : IsSphere S)
    (hT : IsSphere T) (a : S.points) (b : T.points) {u w : (S.union T).points}
    (h : (u = sumInl S T a ∧ w = sumInr S T b) ∨ (u = sumInr S T b ∧ w = sumInl S T a)) :
    ∃ (Z : MarkedSurface) (c : _) (_ : (S.union T).Glueing u w c Z), IsSphere Z := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact exists_glueing_union_isSphere hS hT a b
  obtain ⟨Z, c, G, hZ⟩ := exists_glueing_union_isSphere hT hS b a
  obtain ⟨σ, hσl, hσr⟩ := Comparison.exists_markedDiffeo_exchange T S
  have := hZ.subsingleton_cohomology
  obtain ⟨p', q', c', G', hp, hq, -⟩ := exists_glueing_of_source_markedDiffeo G σ
  obtain rfl : p' = sumInr S T b := Subtype.ext (hp.symm.trans (hσl _))
  obtain rfl : q' = sumInl S T a := Subtype.ext (hq.symm.trans (hσr _))
  exact ⟨Z, c', G', hZ⟩

end FarTopology.ConformalBlocks.SkeinVacua

end
