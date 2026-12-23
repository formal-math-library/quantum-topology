/-
Tests for the linking numbers of closed curves with the components of a link.
-/
import Canon.Published2.FramedLinkWrithe.Basic.Sanity
import Canon.Published2.LinkHomology.LinkingNumber
import Canon.Published2.LinkHomology.Sanity

/-!
# Tests for linking numbers of closed curves

* A meridian has the linking number `1` with its component and `0` with the others.
* The linking number of a knot with a component is that of the library, in the sphere and in
  Euclidean space; the parallel of a great circle that winds `k` times around it has the linking
  number `k`.
* Linking numbers are additive, change sign with the direction of the curve, and are equal for
  homotopic curves, whatever the base point.
* The curves that link no component are those that bound in the complement.
-/

namespace Published2.LinkHomology.LinkingNumberSanity

open scoped Manifold
open Metric FundamentalGroup

variable {n : ℕ} (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (i : Fin n)
  {x : L.complement}

/-- A positively oriented meridian of a component has the linking number `1` with it and `0` with
the other components. -/
theorem linkingNumber_meridian (j : Fin n) (γ : Path x x)
    (h : L.IsMeridian j (fromPath (Path.Homotopic.Quotient.mk γ))) :
    linkingNumber L i γ = if i = j then 1 else 0 := by
  rw [linkingNumber, linkingEquiv_meridian L h, Pi.single_apply]

/-- **Knots.**  The last component of a link, as a closed curve in the complement of the link of the
others, has with each of them the linking number of the two components. -/
theorem linkingNumber_lastLoop {m : ℕ}
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)) (i : Fin m) :
    linkingNumber L.initSublink i (L.lastLoop 0) =
      L.sphereLinkingNumber i.castSucc (Fin.last m) :=
  Sanity.linkingEquiv_lastLoop L i

/-- **Links in Euclidean space.**  For a link in `ℝ³`, carried to the sphere, this is the linking
number of the two components as disjoint links. -/
theorem linkingNumber_lastLoop_toSphere {m : ℕ}
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (m + 1)) (i : Fin m) :
    linkingNumber L.toSphere.initSublink i (L.toSphere.lastLoop 0) =
      FramedLinkWrithe.linkingNumber (L.component i.castSucc) (L.component (Fin.last m)) := by
  rw [linkingNumber_lastLoop, Knot.Link.sphereLinkingNumber_toSphere]
  refine Eq.trans ?_ (FramedLinkWrithe.WritheSanity.linkingNumber_sublink L
    fun _ _ => i.castSucc_lt_last.ne).symm
  rw [Fin.sum_univ_one, Fin.sum_univ_one]
  rfl

/-- The parallel `t ↦ (e^{it}, e^{ikt}) / √2` of the great circle `t ↦ (e^{it}, 0)` links it `k`
times. -/
theorem linkingNumber_parallel (k : ℤ) :
    linkingNumber ((Knot.SphereTube.tube k).corePair 0).initSublink 0
      (((Knot.SphereTube.tube k).corePair 0).lastLoop 0) = k :=
  congrFun (Sanity.linkingEquiv_parallel k) 0

/-- Homotopic curves have the same linking numbers. -/
theorem linkingNumber_eq_of_homotopic {γ δ : Path x x} (h : γ.Homotopic δ) :
    linkingNumber L i γ = linkingNumber L i δ := by
  rw [linkingNumber, linkingNumber, Path.Homotopic.Quotient.eq.2 h]

/-- The linking numbers of two curves run through one after the other add up. -/
theorem linkingNumber_trans (γ δ : Path x x) :
    linkingNumber L i (γ.trans δ) = linkingNumber L i γ + linkingNumber L i δ := by
  have h : fromPath (Path.Homotopic.Quotient.mk (γ.trans δ)) =
      fromPath (Path.Homotopic.Quotient.mk δ) * fromPath (Path.Homotopic.Quotient.mk γ) := rfl
  rw [linkingNumber, h, map_mul, toAdd_mul, map_add, Pi.add_apply, add_comm]
  rfl

/-- A curve run backwards has the opposite linking numbers. -/
theorem linkingNumber_symm (γ : Path x x) : linkingNumber L i γ.symm = -linkingNumber L i γ := by
  have h : fromPath (Path.Homotopic.Quotient.mk γ.symm) =
      (fromPath (Path.Homotopic.Quotient.mk γ))⁻¹ := rfl
  rw [linkingNumber, h, map_inv, toAdd_inv, map_neg, Pi.neg_apply]
  rfl

/-- **The base point does not matter**: a path to another base point may be added. -/
theorem linkingNumber_conj {y : L.complement} (p : Path y x) (γ : Path x x) :
    linkingNumber L i ((p.trans γ).trans p.symm) = linkingNumber L i γ := by
  have h : fromPath (Path.Homotopic.Quotient.mk ((p.trans γ).trans p.symm)) =
      fundamentalGroupMulEquivOfPath p.symm (fromPath (Path.Homotopic.Quotient.mk γ)) := by
    change _ = Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk p.symm).symm
      ((Path.Homotopic.Quotient.mk γ).trans (Path.Homotopic.Quotient.mk p.symm))
    rw [← Path.Homotopic.Quotient.mk_symm, Path.symm_symm]
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]
  rw [linkingNumber, h]
  refine congrArg (fun c => linkingEquiv L c i) ((Homology.toAdd_hurewiczMap y _).trans ?_)
  exact (Hurewicz.loopClass_fundamentalGroupMulEquivOfPath _ p.symm _).trans
    (Homology.toAdd_hurewiczMap x _).symm

/-- **Curves that link no component** are the null-homologous curves of the complement. -/
theorem linkingNumber_eq_zero_iff (γ : Path x x) : (∀ i, linkingNumber L i γ = 0) ↔
    Homology.hurewiczMap x (fromPath (Path.Homotopic.Quotient.mk γ)) = 1 := by
  rw [← Multiplicative.toAdd.injective.eq_iff, toAdd_one, ← (linkingEquiv L).map_eq_zero_iff]
  exact funext_iff.symm

end Published2.LinkHomology.LinkingNumberSanity
