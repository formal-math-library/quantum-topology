/-
Tests for the linking numbers with the components of a link on the homology of its complement.
-/
import Canon.AlgebraicTopology.SingularHomology.Cohomology
import Canon.Knot.MilnorInvariant
import Canon.Lemmas.Knot.MilnorFirstOrder
import Canon.Lemmas.Knot.SphereLinkingNumber
import Canon.Lemmas.Links2.LinkHomology.Cochain
import Canon.Lemmas.Links2.LinkHomology.Values
import Canon.Published2.LinkHomology

/-!
# Tests for linking numbers of homology classes

* The coordinates of a knot outside the link are its linking numbers with the components; they are
  `1` for the Hopf link and `0` for the unlink.
* A homomorphism on the homology of the complement is determined by one meridian for each component.
* The linking cochain is a cocycle, and its value on a closed curve is the linking number.
-/

namespace Published2.LinkHomology.Sanity

open scoped Manifold Simplicial
open Metric AlgebraicTopology Opposite FundamentalGroup

variable {n m : ℕ} (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)

/-- The isomorphism sends every meridian of the `i`-th component to the `i`-th standard vector. -/
theorem linkingEquiv_isMeridian (i : Fin n) (x : L.complement) (g : FundamentalGroup L.complement x)
    (hg : L.IsMeridian i g) : linkingEquiv L (Homology.hurewiczMap x g).toAdd = Pi.single i 1 :=
  linkingEquiv_meridian L hg

/-- A homomorphism to an abelian group is determined by its values on one meridian of each
component. -/
theorem eq_linkingHom {A : Type*} [AddCommGroup A] (a : Fin n → A)
    (f : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of L.complement) →+ A)
    (h : ∀ i, ∃ (x : L.complement) (g : FundamentalGroup L.complement x), L.IsMeridian i g ∧
      f (Homology.hurewiczMap x g).toAdd = a i) : f = linkingHom L a := by
  choose x g hg hf using h
  refine AddMonoidHom.ext fun c => ?_
  conv_lhs => rw [eq_sum_meridian L hg c, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul, hf]

/-- The homomorphism with the weights `a` sends a meridian of the `i`-th component to `a i`. -/
theorem linkingHom_isMeridian {A : Type*} [AddCommGroup A] (a : Fin n → A) (i : Fin n)
    (x : L.complement) (g : FundamentalGroup L.complement x) (hg : L.IsMeridian i g) :
    linkingHom L a (Homology.hurewiczMap x g).toAdd = a i := by
  show ∑ j, linkingEquiv L (Homology.hurewiczMap x g).toAdd j • a j = a i
  simp [linkingEquiv_meridian L hg, Pi.single_apply]

/-- **Knots.**  Let `L` be a link with `m + 1` components and `L'` the link of the first `m`
components.  The coordinates of the class of the last component in the complement of `L'` are its
linking numbers with the components of `L'`. -/
theorem linkingEquiv_lastLoop
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)) (i : Fin m) :
    linkingEquiv L.initSublink (Homology.hurewiczMap (L.lastPoint 0)
      (fromPath (Path.Homotopic.Quotient.mk (L.lastLoop 0)))).toAdd i =
      L.sphereLinkingNumber i.castSucc (Fin.last m) := by
  have := L.initSublink.pathConnectedSpace_complement_sphere
  let ψ : FundamentalGroup L.initSublink.complement (L.lastPoint 0) →* Multiplicative (Fin m → ℤ) :=
    (AddMonoidHom.toMultiplicative (linkingEquiv L.initSublink).toLinearMap.toAddMonoidHom).comp
      (Homology.hurewiczMap (L.lastPoint 0))
  have hker : ψ.ker = commutator _ := by
    ext g
    have h1 : g ∈ ψ.ker ↔ (Homology.hurewiczMap (L.lastPoint 0) g) = 1 :=
      (linkingEquiv L.initSublink).map_eq_zero_iff
    rw [h1, ← Abelianization.lift_apply_of (Homology.hurewiczMap (L.lastPoint 0)) g]
    refine ((injective_iff_map_eq_one' _).1
      (Homology.bijective_lift_hurewiczMap (L.lastPoint 0)).1 _).trans ?_
    exact QuotientGroup.eq_one_iff g
  have h := L.toAdd_apply_eq_sphereLinkingNumber i ψ hker
    (fun j g hg => congrArg Multiplicative.ofAdd (linkingEquiv_meridian L.initSublink hg))
    (L.lastLoop 0) (fun s => by
      show L (Fin.last m) (0 + 2 * Real.pi * s) = _
      rw [zero_add]) (Path.refl _)
  refine Eq.trans ?_ h
  exact congrArg (fun g => (ψ g).toAdd i) (fundamentalGroupMulEquivOfPath_refl _).symm

/-- **The Hopf link and its relatives.**  The parallel `t ↦ (e^{it}, e^{ikt}) / √2` of the great
circle `t ↦ (e^{it}, 0)` is `k` times the generator of the homology of the complement of the great
circle. -/
theorem linkingEquiv_parallel (k : ℤ) :
    linkingEquiv ((Knot.SphereTube.tube k).corePair 0).initSublink
      (Homology.hurewiczMap (((Knot.SphereTube.tube k).corePair 0).lastPoint 0)
        (fromPath (Path.Homotopic.Quotient.mk
          (((Knot.SphereTube.tube k).corePair 0).lastLoop 0)))).toAdd = fun _ => k := by
  funext i
  rw [linkingEquiv_lastLoop, Subsingleton.elim i 0]
  exact Knot.SphereTube.sphereLinkingNumber_corePair_tube k

/-- The components of an unlink are null-homologous in the complement of the others. -/
theorem hurewiczMap_unlink (m : ℕ) :
    Homology.hurewiczMap ((Knot.unlink (m + 1)).toSphere.lastPoint 0)
      (fromPath (Path.Homotopic.Quotient.mk ((Knot.unlink (m + 1)).toSphere.lastLoop 0))) = 1 := by
  refine Multiplicative.toAdd.injective ((linkingEquiv _).injective ?_)
  funext i
  rw [linkingEquiv_lastLoop, Knot.Link.sphereLinkingNumber_eq_of_isotopic_toSphere
    (Knot.Link.IsotopicB.refl _), Knot.Link.linkingNumber_unlink]
  simp

/-- The linking cochain is a cocycle. -/
theorem linkingCochain_mem_singularCocycles (i : Fin n) {x : L.complement} (p : ∀ y, Path x y) :
    linkingCochain L i p ∈ singularCocycles ℤ ℤ (TopCat.of L.complement) 1 := by
  refine LinearMap.mem_ker.2 (funext fun s => ?_)
  have h := linkingCochain_mem_oneCocycles L i p s
  rw [singularCochainCoboundary, Fin.sum_univ_three]
  simp only [LinearMap.smul_apply, LinearMap.add_apply, Pi.smul_apply, Pi.add_apply]
  show (-1 : ℤ) ^ 1 • ((-1 : ℤ) ^ 0 • linkingCochain L i p
      ((TopCat.toSSet.obj (TopCat.of L.complement)).δ 0 s) + (-1 : ℤ) ^ 1 • linkingCochain L i p
      ((TopCat.toSSet.obj (TopCat.of L.complement)).δ 1 s) + (-1 : ℤ) ^ 2 • linkingCochain L i p
      ((TopCat.toSSet.obj (TopCat.of L.complement)).δ 2 s)) = 0
  simp only [pow_zero, pow_one, one_smul, neg_smul, even_two, Even.neg_pow, one_pow]
  rw [← sub_eq_add_neg, h, neg_zero]

/-- On a closed curve of the complement, based at any point, the linking cochain takes the linking
number with the component as its value, whatever the paths that close up the simplices. -/
theorem linkingCochain_loop (i : Fin n) {x a : L.complement} (p : ∀ y, Path x y) (γ : Path a a) :
    linkingCochain L i p (SingularSimplex.ofPath γ) = linkingEquiv L (Homology.hurewiczMap a
      (fromPath (Path.Homotopic.Quotient.mk γ))).toAdd i :=
  linkingCochain_ofPath_loop L i p γ

/-- The paths that close up the simplices have the value zero, if the one to the base point is
constant. -/
theorem linkingCochain_base (i : Fin n) {x : L.complement} (p : ∀ y, Path x y)
    (hp : p x = Path.refl x) (y : L.complement) :
    linkingCochain L i p (SingularSimplex.ofPath (p y)) = 0 := by
  have h : fromPath (Path.Homotopic.Quotient.mk (((p x).trans (p y)).trans (p y).symm)) = 1 := by
    rw [hp]
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm]
    exact Path.Homotopic.Quotient.refl_trans _
  rw [linkingCochain_ofPath, h, map_one, toAdd_one, map_zero, Pi.zero_apply]

end Published2.LinkHomology.Sanity
