import Canon.Algebra.Lie.Bialgebra.QuasiPoisson
import Canon.Lemmas.GroupScheme.ConstantGroup
import Canon.Lemmas.Links3.CharacterStack.RepresentationRings
import Canon.Published3.CharacterStack.ConjugationCoaction

/-!
# Tests for the conjugation coaction

* The coaction of a function has at a representation `ρ` and a point `g` the value of the function
  at the conjugate `g⁻¹ ρ g`.
* The coaction of a coordinate is given by the conjugation of the group on itself.
* The invariants are the functions with equal values at conjugate representations.
* For the group of a closed surface it is, up to the inverse of the group element, the action of the
  library on the functions on the representations.
* The action on the functions on the representations of the infinite cyclic group in the symmetric
  group on three letters is not trivial.
-/

namespace Published3.CharacterStack.ConjugationCoactionSanity

open TensorProduct AffineGroup RepAlgebra AlgebraicGeometry.GroupScheme ChainFactorization
  ClassicalCharacterVariety

universe u v w

variable {k : Type u} [CommRing k] {H : Type v} [CommRing H] [HopfAlgebra k H] {Γ : Type w}
  [Group Γ]

/-- The value of the coaction at a representation and a point of the group. -/
theorem lift_coact {R : Type (max u v w)} [CommRing R] [Algebra k R] (ρ : Γ →* Points k H R)
    (g : Points k H R) (f : RepAlgebra k H Γ) :
    Algebra.TensorProduct.lift (eval ρ) g.hom (fun _ _ => Commute.all _ _)
      ((conjCoaction k H Γ).coact f) = eval ((MulAut.conj g⁻¹).toMonoidHom.comp ρ) f := by
  let F : RepAlgebra k H Γ ⊗[k] H →ₐ[k] R :=
    Algebra.TensorProduct.lift (eval ρ) g.hom (fun _ _ => Commute.all _ _)
  refine AlgHom.congr_fun (φ₁ := F.comp (conjHom k H Γ)) (algHom_ext_universalRep fun γ => ?_) f
  have h1 : Points.map F (rightPoint k H (RepAlgebra k H Γ)) = g := Points.ext fun h => by
    simp [rightPoint, F]
  have h2 : F.comp Algebra.TensorProduct.includeLeft = eval ρ := AlgHom.ext fun a => by simp [F]
  rw [map_comp_conjHom, h1, h2]
  have h3 (σ : Γ →* Points k H R) : Points.map (eval σ) (universalRep γ) = σ γ :=
    map_eval_coordHom σ γ
  rw [h3, h3]
  simp

/-- The value of the conjugation coaction of a group on itself at two points. -/
theorem conj_hom_apply {A : Type*} [CommRing A] [Algebra k A] (p q : Points k H A) (h : H) :
    (p * q * p⁻¹).hom h = Algebra.TensorProduct.lmul' k
      (Algebra.TensorProduct.map p.hom q.hom (HopfAlgebra.conjCoaction (R := k) h)) := by
  have key (t : H ⊗[k] H) : Algebra.TensorProduct.lmul' k
      (Algebra.TensorProduct.map (p * q).hom p⁻¹.hom t) = Algebra.TensorProduct.lmul' k
        (Algebra.TensorProduct.map p.hom q.hom (TensorProduct.map
          (LinearMap.mul' k H ∘ₗ (HopfAlgebra.antipode k).lTensor H) LinearMap.id
            (TensorProduct.rightComm k H H H
              ((Coalgebra.comul (R := k) (A := H)).rTensor H t)))) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul a b =>
      have h2 (s : H ⊗[k] H) : Algebra.TensorProduct.lmul' k
          (Algebra.TensorProduct.map p.hom q.hom s) * p.hom (HopfAlgebra.antipode k b) =
          Algebra.TensorProduct.lmul' k (Algebra.TensorProduct.map p.hom q.hom (TensorProduct.map
            (LinearMap.mul' k H ∘ₗ (HopfAlgebra.antipode k).lTensor H) LinearMap.id
              (TensorProduct.rightComm k H H H (s ⊗ₜ[k] b)))) := by
        induction s using TensorProduct.induction_on with
        | zero => simp
        | add s t hs ht => simp only [map_add, add_mul, add_tmul, hs, ht]
        | tmul x y =>
          simp
          ring
      rw [LinearMap.rTensor_tmul, ← h2]
      simp [Points.mul_hom]
  exact key (Coalgebra.comul (R := k) h)

/-- The coaction of a coordinate: it is given by the conjugation of the group on itself. -/
theorem coact_coord (γ : Γ) (h : H) : (conjCoaction k H Γ).coact (coord γ h) =
    TensorProduct.comm k H (RepAlgebra k H Γ) (TensorProduct.map (HopfAlgebra.antipode k)
      (coordHom γ).toLinearMap (HopfAlgebra.conjCoaction h)) := by
  have h1 : conjHom k H Γ (coord γ h) = ((rightPoint k H (RepAlgebra k H Γ))⁻¹ *
      Points.map Algebra.TensorProduct.includeLeft (universalRep γ) *
        (rightPoint k H (RepAlgebra k H Γ))⁻¹⁻¹).hom h := eval_coord _ γ h
  refine (h1.trans (conj_hom_apply _ _ h)).trans ?_
  generalize HopfAlgebra.conjCoaction (R := k) h = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul x y =>
    simp [rightPoint]
    rfl

/-- The invariant functions are those with equal values at conjugate representations. -/
theorem mem_invariants_iff (f : RepAlgebra k H Γ) : f ∈ (conjCoaction k H Γ).invariants ↔
    ∀ (R : Type (max u v w)) [CommRing R] [Algebra k R] (ρ : Γ →* Points k H R) (g : Points k H R),
      eval ((MulAut.conj g).toMonoidHom.comp ρ) f = eval ρ f := by
  rw [RightComodule.mem_invariants]
  refine ⟨fun hf R _ _ ρ g => ?_, fun hf => ?_⟩
  · rw [← inv_inv g, ← lift_coact, hf]
    simp
  · let ρ : Γ →* Points k H (RepAlgebra k H Γ ⊗[k] H) :=
      (Points.map Algebra.TensorProduct.includeLeft).comp universalRep
    have h : eval ρ = Algebra.TensorProduct.includeLeft :=
      algHom_ext_universalRep fun γ => map_eval_coordHom ρ γ
    have h1 := hf (RepAlgebra k H Γ ⊗[k] H) ρ (rightPoint k H (RepAlgebra k H Γ))⁻¹
    rw [h] at h1
    exact h1

/-- The coordinate of a transposition is moved by the other permutations of three letters. -/
theorem coord_notMem_invariants :
    coord (Multiplicative.ofAdd 1) (FiniteGroupFunctions.delta (Equiv.swap 0 1)) ∉ (conjCoaction ℚ
      (FiniteGroupFunctions ℚ (Equiv.Perm (Fin 3))) (Multiplicative ℤ)).invariants := by
  intro hf
  rw [mem_invariants_iff] at hf
  let P : Equiv.Perm (Fin 3) →* Points ℚ (FiniteGroupFunctions ℚ (Equiv.Perm (Fin 3))) ℚ :=
    MonoidHom.mk' (fun σ => Points.of (FiniteGroupFunctions.evalAt σ))
      fun σ τ => (FiniteGroupFunctions.evalAt_mul_evalAt σ τ).symm
  let ρ : Multiplicative ℤ →* Points ℚ (FiniteGroupFunctions ℚ (Equiv.Perm (Fin 3))) ℚ :=
    zpowersHom _ (P (Equiv.swap 0 1))
  have hP (σ : Equiv.Perm (Fin 3)) :
      (P σ).hom (FiniteGroupFunctions.delta (Equiv.swap 0 1)) =
        if σ = Equiv.swap 0 1 then 1 else 0 :=
    FiniteGroupFunctions.evalAt_delta σ _
  have h := ((eval_coord _ _ _).symm.trans (hf ℚ ρ (P (Equiv.swap 1 2)))).trans (eval_coord _ _ _)
  simp only [ρ, MonoidHom.comp_apply, zpowersHom_apply, toAdd_ofAdd, zpow_one, hP] at h
  change (P _ * P _ * (P _)⁻¹).hom _ = _ at h
  rw [← map_inv, ← map_mul, ← map_mul, hP, if_neg (by decide), if_true] at h
  exact zero_ne_one h

/-- For a surface group the coaction is the conjugation action of the library, up to the inverse of
the group element. -/
theorem conjAction_eq (H : Type u) [CommRing H] [HopfAlgebra ℂ H] (g : ℕ)
    (e : RepAlgebra ℂ H (SurfaceGroup g) →ₐ[ℂ] ClassicalCharacterVariety.RepRing H g)
    (he : ∀ i x, e (coord (PresentedGroup.of i) x) = (repPoint H g i).hom x)
    (f : RepAlgebra ℂ H (SurfaceGroup g)) : conjAction H g (e f) =
      TensorProduct.map e.toLinearMap (HopfAlgebra.antipode ℂ) ((conjCoaction ℂ H _).coact f) := by
  let F := Algebra.TensorProduct.map e (HopfAlgebra.antipodeAlgHom ℂ H)
  refine DFunLike.congr_fun (algHom_ext_surface H g fun i => ?_ :
    (conjAction H g).comp e = F.comp (conjHom ℂ H _)) f
  have h1 : Points.map e (universalRep (PresentedGroup.of i)) = repPoint H g i := Points.ext (he i)
  have h2 : Points.map F (rightPoint ℂ H _) = (conjugator H g)⁻¹ := Points.ext fun x => by
    simp [F, rightPoint, conjugator]
  have h3 : F.comp Algebra.TensorProduct.includeLeft =
      (Algebra.TensorProduct.includeLeft : _ →ₐ[ℂ] _ ⊗[ℂ] H).comp e :=
    AlgHom.ext fun a => by simp [F]
  rw [map_comp_conjHom, h2, h3, Points.map_comp, Points.map_comp, h1, inv_inv]
  exact map_framedLift_universalPoint _ i

end Published3.CharacterStack.ConjugationCoactionSanity
