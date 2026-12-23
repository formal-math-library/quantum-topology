import Canon.Lemmas.Links2.SurfaceWord.SymplecticRep
import Canon.Lemmas.Links2.SurfaceWord.Twists
import Canon.Published2.SurfaceWord.BoundaryPushing

/-!
# Tests for the boundary-pushing subgroup

The twist about the boundary is in the subgroup, and so is a mapping class of a surface of genus two
that acts on the closed surface as the conjugation with `a₀⁻¹`. The subgroup is normal and it acts
trivially on homology. It does not contain the twist about `a₀`, nor the twist about the curve round
one of two handles, which acts trivially on homology as well.
-/

namespace Published2.BoundaryPushingSanity

open FreeGroup (of lift)
open SurfaceWord
open commutatorElement Matrix Published2.SurfaceGroup

variable {g : ℕ}

private theorem toClosed_mk (φ : stabilizer g) (w : FreeGroup (Fin g ⊕ Fin g)) :
    toClosed g φ (PresentedGroup.mk _ w) = PresentedGroup.mk _ (φ.1 w) :=
  rfl

private theorem mk_relator :
    PresentedGroup.mk {SurfaceGroup.relator g} (SurfaceGroup.relator g) = 1 :=
  PresentedGroup.one_of_mem rfl

/-- Example. The twist about the boundary is in the subgroup. -/
theorem boundingTwist_mem : boundingTwist (Nat.zero_add g).le ∈ boundaryPushing g := by
  refine ⟨1, (map_one _).trans (MulEquiv.ext fun x => Eq.symm ?_)⟩
  obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ x
  rw [toClosed_mk, boundingTwist_all, MulAut.conj_apply, map_mul, map_mul, map_inv, mk_relator,
    inv_one, one_mul, mul_one]
  rfl

/-- Property. The subgroup is normal. -/
theorem normal : (boundaryPushing g).Normal := by
  refine Subgroup.Normal.comap ⟨?_⟩ _
  rintro _ ⟨y, rfl⟩ ψ
  refine ⟨ψ y, MulEquiv.ext fun x => ?_⟩
  simp

/-- Property. Pushing the boundary acts trivially on homology. -/
theorem symplecticRep_of_mem {φ : stabilizer g} (h : φ ∈ boundaryPushing g) :
    symplecticRep g φ = 1 := by
  obtain ⟨y, hy⟩ := h
  refine symplecticRep_eq_one fun x => ?_
  have h1 := congrArg (homologyClass ℤ g) (DFunLike.congr_fun hy (PresentedGroup.of x))
  rw [MulAut.conj_apply, map_mul, map_mul, map_inv, mul_inv_cancel_comm] at h1
  exact h1.symm

/-- Counterexample. The twist about `a i` does not push the boundary. -/
theorem twistA_notMem (i : Fin g) : twistA i ∉ boundaryPushing g := by
  intro h
  have h1 := symplecticRep_single (twistA i) (.inr i)
  rw [symplecticRep_of_mem h, twistA_b, if_pos rfl, map_mul, map_inv, map_mul, map_inv] at h1
  have h2 := congrFun (h1.trans (congrArg₂ (fun x y => x - y)
    (congrArg Multiplicative.toAdd (homologyClass_of ℤ (.inr i)))
    (congrArg Multiplicative.toAdd (homologyClass_of ℤ (.inl i))))) (.inl i)
  simp at h2

/-- Counterexample. The twist about the curve round the second of two handles does not push the
boundary, although it acts trivially on homology. -/
theorem boundingTwist_notMem : boundingTwist (show 1 + 1 ≤ 2 from le_rfl) ∉ boundaryPushing 2 := by
  rintro ⟨y, hy⟩
  let x : Fin 2 ⊕ Fin 2 → Equiv.Perm (Fin 3) :=
    Sum.elim ![Equiv.swap 0 1, Equiv.swap 1 2] ![Equiv.swap 1 2, Equiv.swap 0 1]
  have hx : lift x (SurfaceGroup.relator 2) = 1 := by
    simp only [SurfaceGroup.relator, map_list_prod, List.map_ofFn, Function.comp_def,
      map_commutatorElement, FreeGroup.lift_apply_of]
    decide
  let f : SurfaceGroup 2 →* Equiv.Perm (Fin 3) := PresentedGroup.toGroup (f := x) <| by
    rintro _ rfl
    exact hx
  have h (z : Fin 2 ⊕ Fin 2) : f y * x z * (f y)⁻¹ =
      lift x ((boundingTwist (show 1 + 1 ≤ 2 from le_rfl)).1 (of z)) := by
    have h1 := congrArg f (DFunLike.congr_fun hy (PresentedGroup.of z))
    rwa [MulAut.conj_apply, map_mul, map_mul, map_inv, PresentedGroup.toGroup.of] at h1
  have h0 := boundingTwist_of_outside (show 1 + 1 ≤ 2 from le_rfl) (i := 0) (by decide)
  have h1 := (h (.inl 0)).trans (congrArg (lift x) h0.1)
  have h2 := (h (.inr 0)).trans (congrArg (lift x) h0.2)
  have h3 := (h (.inl 1)).trans
    (congrArg (lift x) (boundingTwist_of (show 1 + 1 ≤ 2 from le_rfl) (.inl 0)))
  have hr : FreeGroup.map (handles (show 1 + 1 ≤ 2 from le_rfl)) (SurfaceGroup.relator 1) =
      ⁅a (1 : Fin 2), b 1⁆ := by
    simp [SurfaceGroup.relator, map_commutatorElement]
  rw [hr, map_mul, map_mul, map_inv, map_commutatorElement] at h3
  have key : ∀ p : Equiv.Perm (Fin 3), p * x (.inl 0) * p⁻¹ = x (.inl 0) →
      p * x (.inr 0) * p⁻¹ = x (.inr 0) → p * x (.inl 1) * p⁻¹ ≠
        ⁅x (.inl 1), x (.inr 1)⁆ * x (.inl 1) * ⁅x (.inl 1), x (.inr 1)⁆⁻¹ := by
    decide
  refine key (f y) (h1.trans FreeGroup.lift_apply_of) (h2.trans FreeGroup.lift_apply_of) ?_
  exact h3

/-- Example. In genus two some mapping class acts on the closed surface as the conjugation with
`a₀⁻¹`: it pushes the boundary around the curve `a₀`. -/
theorem exists_push : ∃ φ ∈ boundaryPushing 2,
    toClosed 2 φ = MulAut.conj (PresentedGroup.of (.inl 0))⁻¹ := by
  let q : FreeGroup (Fin 2 ⊕ Fin 2) :=
    b 0 * (a 0)⁻¹ * (b 0)⁻¹ * (a 1 * b 1 * (a 1)⁻¹ * (b 1)⁻¹)
  let φ : stabilizer 2 := ofImages ![a 0, q * a 1 * q⁻¹] ![q * b 0 * a 0, q * b 1 * q⁻¹]
    ![a 0, q⁻¹ * a 1 * q] ![q⁻¹ * b 0 * (a 0)⁻¹, q⁻¹ * b 1 * q]
    (by simp [Fin.forall_fin_two, q, mul_assoc]) (by simp [Fin.forall_fin_two, q, mul_assoc])
    (by simp [commutatorElement_def, q, mul_assoc])
  have hq : PresentedGroup.mk {SurfaceGroup.relator 2} q = (PresentedGroup.of (.inl 0))⁻¹ := by
    refine eq_inv_of_mul_eq_one_right ((map_mul (PresentedGroup.mk _) (a 0) q).symm.trans ?_)
    have h1 : a 0 * q = SurfaceGroup.relator 2 := by
      simp [SurfaceGroup.relator, commutatorElement_def, q, mul_assoc]
    rw [h1, mk_relator]
  have h : toClosed 2 φ = MulAut.conj (PresentedGroup.of (.inl 0))⁻¹ := by
    refine MulEquiv.toMonoidHom_injective (PresentedGroup.ext fun x => ?_)
    refine (congrArg (PresentedGroup.mk _) (FreeGroup.lift_apply_of (x := x)
      (f := Sum.elim ![a 0, q * a 1 * q⁻¹] ![q * b 0 * a 0, q * b 1 * q⁻¹]))).trans ?_
    have ha (i : Fin 2) : PresentedGroup.mk {SurfaceGroup.relator 2} (a i) =
      PresentedGroup.of (.inl i) := rfl
    have hb (i : Fin 2) : PresentedGroup.mk {SurfaceGroup.relator 2} (b i) =
      PresentedGroup.of (.inr i) := rfl
    rcases x with i | i <;> revert i <;> simp [Fin.forall_fin_two, hq, ha, hb]
  exact ⟨φ, ⟨_, h.symm⟩, h⟩

end Published2.BoundaryPushingSanity
