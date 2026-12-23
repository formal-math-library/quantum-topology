/-
The interval bundle over the Klein bottle among the pieces is Seifert fibred.
-/
import Canon.Bridge.Proofs.TorusTheorem.Fibre.VirtuallyBoundary
import Canon.Lemmas.Manifold3.SphereSubmanifoldTorsion
import Canon.Lemmas.Surface.KleinGroup
import Canon.Lemmas.Topology.IBundleHomotopyEquiv
import Canon.Manifold3.TorusDecomposition.Proofs.Slope

/-!
# Interval bundles over the Klein bottle

The group of the Klein bottle has an abelian subgroup of finite index with two generators, so in
it every free abelian subgroup of rank two has finite index. A toral piece that is an interval
bundle over the Klein bottle is therefore virtually boundary, hence Seifert fibred.

## Main results

* `Subgroup.finiteIndex_of_mulEquiv_int_prod`: the groups.
* `TuraevViro.Assembly.nonempty_seifertFibration_of_isIBundle`: the pieces.
-/

noncomputable section

open Set Function Topology

/-- In a group with a finite index abelian subgroup on two generators a free abelian subgroup of
rank two has finite index. -/
theorem Subgroup.finiteIndex_of_mulEquiv_int_prod {G : Type*} [Group G] {u v : G}
    (hA : (Subgroup.closure {u, v}).FiniteIndex) (hAc : IsMulCommutative (Subgroup.closure {u, v}))
    {P : Subgroup G} (e : P ≃* Multiplicative (ℤ × ℤ)) : P.FiniteIndex := by
  set A := Subgroup.closure {u, v}
  let u' : A := ⟨u, Subgroup.subset_closure (by simp)⟩
  let v' : A := ⟨v, Subgroup.subset_closure (by simp)⟩
  have hc : ∀ a b : A, a * b = b * a := fun a b => hAc.is_comm.comm a b
  let φ : Multiplicative (ℤ × ℤ) →* A :=
    { toFun := fun z => u' ^ z.toAdd.1 * v' ^ z.toAdd.2
      map_one' := by simp
      map_mul' := fun z w => by
        simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add]
        exact Commute.mul_mul_mul_comm (hc _ _) _ _ }
  have hφ : Surjective φ := by
    intro a
    have hle : A ≤ φ.range.map A.subtype := by
      refine (Subgroup.closure_le _).2 ?_
      rintro g (rfl | rfl)
      · exact ⟨u', ⟨.ofAdd (1, 0), by simp [φ]⟩, rfl⟩
      · exact ⟨v', ⟨.ofAdd (0, 1), by simp [φ]⟩, rfl⟩
    obtain ⟨b, ⟨z, rfl⟩, hb⟩ := hle a.2
    exact ⟨z, Subtype.ext hb⟩
  obtain ⟨n, hn, -, hnA⟩ := A.exists_pow_mem_of_index_ne_zero hA.index_ne_zero
    (e.symm (.ofAdd (1, 0)) : G)
  obtain ⟨m, hm, -, hmA⟩ := A.exists_pow_mem_of_index_ne_zero hA.index_ne_zero
    (e.symm (.ofAdd (0, 1)) : G)
  obtain ⟨p, hp⟩ := hφ ⟨_, hnA⟩
  obtain ⟨q, hq⟩ := hφ ⟨_, hmA⟩
  have hpq : (Subgroup.closure {p, q}).FiniteIndex := by
    refine NormalSurfaces.TorusFamily.finiteIndex_closure_pair (MulEquiv.refl _) fun i j h => ?_
    have h' := congrArg (fun z => ((φ z : A) : G)) h
    simp only [map_mul, map_zpow, map_one, hp, hq, Subgroup.coe_mul, Subgroup.coe_zpow,
      Subgroup.coe_one, ← zpow_natCast, ← zpow_mul] at h'
    have h'' : e.symm (.ofAdd (1, 0)) ^ ((n : ℤ) * i) * e.symm (.ofAdd (0, 1)) ^ ((m : ℤ) * j) =
        1 := Subtype.ext (by simpa using h')
    have h3 := congrArg (fun z => (e z).toAdd) h''
    simp [Prod.ext_iff] at h3
    omega
  have hB : (((Subgroup.closure {p, q}).map φ).map A.subtype).FiniteIndex :=
    ⟨by
      rw [Subgroup.index_map_subtype]
      exact mul_ne_zero (fun h => hpq.index_ne_zero (Nat.eq_zero_of_zero_dvd
        (h ▸ (Subgroup.closure {p, q}).index_map_dvd hφ))) hA.index_ne_zero⟩
  refine Subgroup.finiteIndex_of_le (H := ((Subgroup.closure {p, q}).map φ).map A.subtype) ?_
  rw [Subgroup.map_map, MonoidHom.map_closure, Subgroup.closure_le]
  rintro _ ⟨z, rfl | rfl, rfl⟩
  · rw [MonoidHom.comp_apply, hp]
    exact P.pow_mem (e.symm (.ofAdd (1, 0))).2 n
  · rw [MonoidHom.comp_apply, hq]
    exact P.pow_mem (e.symm (.ofAdd (0, 1))).2 m

namespace TuraevViro.Assembly

open NormalSurfaces.TorusUniqueness (IsToralPiece)

/-- **A toral piece that is an interval bundle over the Klein bottle is Seifert fibred.** -/
theorem nonempty_seifertFibration_of_isIBundle {X : Type} [TopologicalSpace X]
    (hXo : Manifold3.IsOrientableManifold X) (hX : IsToralPiece X) {F : Type} [TopologicalSpace F]
    {p : X → F} (hF : Surface.IsNonorientableOfGenus F 2) (hp : IsIBundle p) :
    Nonempty (Manifold3.SeifertFibration X) := by
  refine TorusTheorem.nonempty_seifertFibration_of_isVirtuallyBoundary hX hXo ?_
  have := hX.compactSpace
  have := hXo.1
  have : CompactSpace F := hp.compactSpace_base
  have : T2Space F := hp.t2Space_base
  obtain ⟨E, -⟩ := hp.exists_homotopyEquiv
  obtain ⟨y₀, hy₀⟩ := hX.boundary_nonempty
  let y : Canon.manifoldBoundary 3 X := ⟨y₀, hy₀⟩
  let η := FundamentalGroup.mulEquivOfHomotopyEquiv E y₀
  obtain ⟨-, u, v, hA, hAc⟩ := hF.fg_and_exists_finiteIndex_closure_pair (E y₀)
  set H := (FundamentalGroup.map
    (⟨Subtype.val, continuous_subtype_val⟩ : C(Canon.manifoldBoundary 3 X, X)) y).range
  obtain ⟨e⟩ := hX.nonempty_mulEquiv y
  have hH := Subgroup.finiteIndex_of_mulEquiv_int_prod hA hAc
    (((H.equivMapOfInjective η.toMonoidHom η.injective).symm.trans
      (MonoidHom.ofInjective (hX.isPi1Injective y)).symm).trans e)
  exact ⟨y, ⟨fun h => hH.index_ne_zero ((Subgroup.index_map_equiv H η).trans h)⟩⟩

end TuraevViro.Assembly

end
