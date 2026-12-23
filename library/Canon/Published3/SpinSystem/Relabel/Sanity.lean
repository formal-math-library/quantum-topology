import Canon.Lemmas.Links3.SpinSystem.Relabel
import Canon.Published3.SpinSystem.Relabel

/-!
# Tests of the moved local observables

* a tensor product of operators goes to the tensor product of the moved operators, and moving the
  sites twice is moving them along the composed injection;
* the algebra of a finite set of sites goes onto that of its image, the map is injective, and it
  keeps the normalised trace;
* the shift moves the operators of each site to the next site; for two levels it is not surjective.
-/

namespace Published3.LocalObservables

open Quantum.Lattice SpinSystem

variable {U V W : Type*} [DecidableEq U] [DecidableEq V] [DecidableEq W] {d : W → ℕ}

/-- Value. The tensor product of the operators `A (φ x)` at the sites `x` of a finite set goes to
the tensor product of the operators `A y` at the sites `y` of its image. -/
theorem relabel_productOp (φ : V ↪ W) (X : Finset V) (A : ∀ y, Matrix (Fin (d y)) (Fin (d y)) ℂ) :
    relabel φ (of X (productOp fun x => A (φ x))) = of (X.map φ) (productOp fun y => A y) :=
  congrArg (of (X.map φ)) (opMatrix_injective (Matrix.ext fun u v =>
    (opMatrix_moveSites φ X _ u v).trans ((opMatrix_productOp _ _ _).trans
      ((Function.Bijective.prod_comp ⟨(siteMap φ X).injective, siteMap_surjective φ X⟩
        fun y => A y (u y) (v y)).trans (opMatrix_productOp _ u v).symm))))

/-- Property. Moving the sites along `ψ` and then along `φ` is moving them along `φ ∘ ψ`. -/
theorem relabel_relabel (ψ : U ↪ V) (φ : V ↪ W) (a : LocalObservables fun x => d (φ (ψ x))) :
    relabel φ (relabel (d := fun x => d (φ x)) ψ a) = relabel (ψ.trans φ) a := by
  obtain ⟨X, x, rfl⟩ := exists_of a
  have h : of _ (moveSites φ (X.map ψ) (moveSites (d := fun x => d (φ x)) ψ X x)) =
      of _ (moveSites (ψ.trans φ) X x) := by
    refine of_congr (Finset.map_map ψ φ X) fun u v => ?_
    rw [opMatrix_moveSites, opMatrix_moveSites]
    exact (opMatrix_moveSites (ψ.trans φ) X x u v).symm
  exact h

/-- Property. The identity of the sites moves nothing. -/
theorem relabel_refl (a : LocalObservables d) : relabel (.refl W) a = a := by
  obtain ⟨X, x, rfl⟩ := exists_of a
  exact of_congr Finset.map_refl fun u v => opMatrix_moveSites (.refl W) X x _ _

/-- Property. The algebra of a finite set of sites goes onto the algebra of its image. -/
theorem map_supportedOn (φ : V ↪ W) (X : Finset V) :
    (supportedOn X).map (relabel (d := d) φ) = supportedOn (X.map φ) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨moveSites φ X x, rfl⟩
  · rintro _ ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := moveSites_surjective φ X y
    exact ⟨of X x, ⟨x, rfl⟩, rfl⟩

/-- Property. Moving the sites keeps the normalised trace. -/
theorem normalizedTrace_relabel [∀ x, NeZero (d x)] (φ : V ↪ W)
    (a : LocalObservables fun x => d (φ x)) :
    normalizedTrace (relabel φ a) = normalizedTrace a := by
  obtain ⟨X, x, rfl⟩ := exists_of a
  exact DFunLike.congr_fun (volumeTrace_unique
    ((volumeTrace (X.map φ)).comp (moveSites φ X).toAlgHom.toLinearMap)
    ((congrArg _ (map_one (moveSites φ X))).trans (volumeTrace_one (d := d))) fun a b =>
      (congrArg _ (map_mul (moveSites φ X) a b)).trans ((volumeTrace_mul_comm _ _).trans
        (congrArg _ (map_mul (moveSites φ X) b a)).symm)) x

/-- Value. The shift moves an operator of the site `a` to the site `a + 1`. -/
theorem shift_site {n : ℕ} (a : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    TensorPower.shift n (of {a} (productOp fun _ => A)) = of {a + 1} (productOp fun _ => A) :=
  relabel_productOp (d := fun _ => n) (addRightEmbedding 1) {a} fun _ => A

/-- Non-example. For two levels the shift is not surjective: the projection on the first level of
the site `0` is not a shifted element. -/
theorem not_surjective_shift : ¬ Function.Surjective (TensorPower.shift 2) := fun h => by
  obtain ⟨a, ha⟩ := h (of {0} (productOp fun _ => Matrix.single 0 0 1))
  obtain ⟨X, x, rfl⟩ := exists_of a
  have h0 := of_injective (X.map (addRightEmbedding 1) ∪ {0})
    (((of_includeOp Finset.subset_union_left _).trans ha).trans
      (of_includeOp Finset.subset_union_right _).symm)
  have h1 := fun u => congrFun (congrFun (congrArg opMatrix h0) u) u
  simp only [opMatrix_includeOp, opMatrix_productOp, implies_true, if_true] at h1
  have h2 := (h1 fun i => if (i : ℕ) = 0 then 1 else 0).symm.trans (.trans ?_ (h1 fun _ => 0))
  · simp at h2
  · refine congrArg₂ (opMatrix _) ?_ ?_ <;> refine funext fun i => if_neg ?_ <;>
      obtain ⟨k, -, hk⟩ := Finset.mem_map.1 i.2 <;> exact hk ▸ k.succ_ne_zero

end Published3.LocalObservables
