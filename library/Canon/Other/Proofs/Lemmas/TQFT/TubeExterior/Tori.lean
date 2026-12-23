import Canon.Other.Proofs.Lemmas.Manifold.SumOrientation
import Canon.Other.Proofs.Lemmas.TQFT.Bordism.BoundaryRelationEnds
import Canon.Other.Proofs.Lemmas.TQFT.TubeExterior.Relation

/-!
# Finitely many tori

The closed oriented surface made of `k` flat tori. Its first real cohomology is given by the
values on the two coordinate loops of every torus, and its cup form is the symplectic form on
values on meridians and longitudes.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Matrix

namespace Canon.TubeExterior

/-- The surface made of `k` flat tori. -/
def tori : ℕ → ClosedOrientedManifold 2
  | 0 => .empty 2
  | k + 1 => FlatTorus.surface.disjointUnion (tori k)

instance : IsEmpty (tori 0).carrier :=
  inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 2).carrier)

/-- The tori as parts of their union. -/
def toriIncl : {k : ℕ} → Fin k → C(FlatTorus.Space 2, (tori k).carrier)
  | 0, i => i.elim0
  | _ + 1, i => Fin.cases inlMap (fun j => inrMap.comp (toriIncl j)) i

/-- Every point of the union is on one of the tori. -/
theorem exists_toriIncl_eq : ∀ {k : ℕ} (q : (tori k).carrier), ∃ i p, toriIncl i p = q
  | 0, q => isEmptyElim q
  | _ + 1, .inl p => ⟨0, p, rfl⟩
  | _ + 1, .inr q => by
      obtain ⟨i, p, rfl⟩ := exists_toriIncl_eq q
      exact ⟨i.succ, p, rfl⟩

/-- Distinct points of the tori are distinct in the union. -/
theorem toriIncl_injective :
    ∀ {k : ℕ}, Injective fun x : Fin k × FlatTorus.Space 2 => toriIncl x.1 x.2
  | 0, ⟨i, _⟩, _, _ => i.elim0
  | k + 1, ⟨i, p⟩, ⟨j, q⟩, h => by
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact Prod.ext rfl (Sum.inl_injective h)
        | succ j => exact absurd h Sum.inl_ne_inr
      | succ i =>
        induction j using Fin.cases with
        | zero => exact absurd h Sum.inr_ne_inl
        | succ j =>
          obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1
            (toriIncl_injective (a₁ := (i, p)) (a₂ := (j, q)) (Sum.inr_injective h))
          rfl

/-- Each torus is a part of the union. -/
theorem isLocalDiffeomorph_toriIncl :
    ∀ {k : ℕ} (i : Fin k), IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (toriIncl i)
  | 0, i => i.elim0
  | k + 1, i => by
      induction i using Fin.cases with
      | zero => exact fun p => isLocalDiffeomorph_inl (M' := (tori k).carrier) p
      | succ j =>
        exact fun p => (isLocalDiffeomorph_toriIncl j p).comp (𝓡 2)
          (FlatTorus.Space 2 ⊕ (tori k).carrier)
          (isLocalDiffeomorph_inr (M' := FlatTorus.Space 2) _)

/-- A part of a surface keeps its orientation in a union with another. -/
theorem isOrientationPreserving_inr_comp (S T : ClosedOrientedManifold 2)
    {U : ClosedOrientedManifold 2} {f : U.carrier → T.carrier}
    (hf : IsOrientationPreserving U.orientation T.orientation f)
    (hd : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ f) :
    IsOrientationPreserving U.orientation (S.disjointUnion T).orientation (Sum.inr ∘ f) :=
  fun p => PreservesOrientationAt.comp
    (S.orientation.isOrientationPreserving_inr T.orientation (f p))
    (hf p)
    (mdifferentiableAt_inr _) ((hd p).mdifferentiableAt (by simp))

/-- Each torus keeps its orientation in the union. -/
theorem isOrientationPreserving_toriIncl :
    ∀ {k : ℕ} (i : Fin k),
      IsOrientationPreserving FlatTorus.surface.orientation (tori k).orientation (toriIncl i)
  | 0, i => i.elim0
  | k + 1, i => by
      induction i using Fin.cases with
      | zero => exact FlatTorus.surface.orientation.isOrientationPreserving_inl (tori k).orientation
      | succ j =>
        exact isOrientationPreserving_inr_comp FlatTorus.surface (tori k)
          (isOrientationPreserving_toriIncl j) (isLocalDiffeomorph_toriIncl j)

/-- The values of a class of the union on the coordinate loops of the tori. -/
def toriValues (k : ℕ) :
    RealFirstCohomology (tori k).carrier →ₗ[ℝ] (Fin k → ℝ) × (Fin k → ℝ) where
  toFun u :=
    (fun i => u (singularHomologyMap 1 (toriIncl i) (FlatTorus.straightClass (Pi.single 0 1))),
      fun i => u (singularHomologyMap 1 (toriIncl i) (FlatTorus.straightClass (Pi.single 1 1))))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem toriValues_fst_zero {k : ℕ} (u : RealFirstCohomology (tori (k + 1)).carrier) :
    (toriValues (k + 1) u).1 0 =
      RealFirstCohomology.map (inlMap (Y := (tori k).carrier)) u
        (FlatTorus.straightClass (Pi.single 0 1)) := rfl

theorem toriValues_inrMap {k : ℕ} (u : RealFirstCohomology (tori (k + 1)).carrier) :
    toriValues k (RealFirstCohomology.map inrMap u) =
      (fun i => (toriValues (k + 1) u).1 i.succ, fun i => (toriValues (k + 1) u).2 i.succ) := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
    exact congrArg u (singularHomologyMap_comp _ _ _).symm

/-- A class of a torus is the combination of the coordinate classes by its two values. -/
theorem eq_coordinateClass (u : RealFirstCohomology (FlatTorus.Space 2)) :
    u = u (FlatTorus.straightClass (Pi.single 0 1)) • FlatTorus.coordinateClass 0 +
      u (FlatTorus.straightClass (Pi.single 1 1)) • FlatTorus.coordinateClass 1 := by
  refine FlatTorus.eq_of_straightClass fun i => ?_
  simp only [AddMonoidHom.add_apply, AddMonoidHom.smul_apply,
    FlatTorus.coordinateClass_straightClass]
  fin_cases i <;> simp

/-- The values determine the class and may be prescribed. -/
theorem bijective_toriValues : ∀ k : ℕ, Bijective (toriValues k)
  | 0 => by
      exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun v => ⟨0, Subsingleton.elim _ _⟩⟩
  | k + 1 => by
      refine ⟨fun u u' h => ?_, fun v => ?_⟩
      · refine RealFirstCohomology.eq_of_map_inlMap_of_map_inrMap ?_ ?_
        · exact FlatTorus.eq_of_straightClass fun j => by
            fin_cases j
            · exact congrArg (fun x => x.1 0) h
            · exact congrArg (fun x => x.2 0) h
        · refine (bijective_toriValues k).1 ?_
          rw [toriValues_inrMap, toriValues_inrMap, h]
      · obtain ⟨u', hu'⟩ := (bijective_toriValues k).2 (fun i => v.1 i.succ, fun i => v.2 i.succ)
        obtain ⟨w, hl, hr⟩ := exists_map_inlMap_eq_map_inrMap_eq
          (v.1 0 • FlatTorus.coordinateClass 0 + v.2 0 • FlatTorus.coordinateClass 1) u'
        have hr' := (toriValues_inrMap w).symm.trans ((congrArg _ hr).trans hu')
        refine ⟨w, Prod.ext (funext fun i => ?_) (funext fun i => ?_)⟩
        · induction i using Fin.cases with
          | zero =>
            refine (DFunLike.congr_fun hl (FlatTorus.straightClass (Pi.single 0 1))).trans ?_
            simp [FlatTorus.coordinateClass_straightClass]
          | succ j => exact congrFun (congrArg Prod.fst hr') j
        · induction i using Fin.cases with
          | zero =>
            refine (DFunLike.congr_fun hl (FlatTorus.straightClass (Pi.single 1 1))).trans ?_
            simp [FlatTorus.coordinateClass_straightClass]
          | succ j => exact congrFun (congrArg Prod.snd hr') j

/-- The cup form of the union is the symplectic form of the values. -/
theorem cupForm_tori : ∀ {k : ℕ} (u v : RealFirstCohomology (tori k).carrier),
    (tori k).cupForm u v = tubesForm (Fin k) (toriValues k u) (toriValues k v)
  | 0, u, v => by
      rw [Subsingleton.elim u 0]
      simp
  | k + 1, u, v => by
      refine (FlatTorus.surface.cupForm_disjointUnion (tori k) u v).trans ?_
      rw [cupForm_tori, toriValues_inrMap, toriValues_inrMap]
      conv_lhs =>
        rw [eq_coordinateClass (RealFirstCohomology.map inlMap u),
          eq_coordinateClass (RealFirstCohomology.map inlMap v)]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        FlatTorus.surface.cupForm_isAlt _,
        ← LinearMap.IsAlt.neg FlatTorus.surface.cupForm_isAlt (FlatTorus.coordinateClass 0)
          (FlatTorus.coordinateClass 1), tubesForm_apply, dotProduct, Fin.sum_univ_succ]
      rw [toriValues_fst_zero, toriValues_fst_zero, FlatTorus.cupForm_coordinateClass]
      show _ = (_ * RealFirstCohomology.map (inlMap (Y := (tori k).carrier)) v
          (FlatTorus.straightClass (Pi.single 1 1)) + _) -
        (RealFirstCohomology.map (inlMap (Y := (tori k).carrier)) u
          (FlatTorus.straightClass (Pi.single 1 1)) * _ + _)
      ring

end Canon.TubeExterior

end
