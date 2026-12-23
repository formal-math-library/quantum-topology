import Canon.Lemmas.BraidRep.ModuleSwap
import Canon.Lemmas.TensorCat.VecFusion
import Canon.TensorCat.SymmetricPower
import Mathlib.Algebra.Category.FGModuleCat.Abelian

/-!
# Tests for symmetric powers

The action of the symmetric group on a tensor power, in a symmetric monoidal category:

* a braid acts as its permutation does, and this determines the action;
* the transposition of `i` and `i + 1` acts by the generator of the braid group action that
  applies the symmetry to the tensor factors `i` and `i + 1`; on `V ⊗ V` it is the symmetry
  `c_{V,V}`.

The symmetric power `S^n V`, in an abelian category with a symmetric monoidal structure:

* the quotient map `V^{⊗n} ⟶ S^n V` is an epimorphism, and the permutations, the braids and the
  generators act trivially on `S^n V`;
* a morphism out of `V^{⊗n}` that is not changed by the permutations factors through `S^n V`
  in exactly one way, and it is enough that it is not changed by the generators; every quotient
  of `V^{⊗n}` on which the permutations act trivially is a quotient of `S^n V`;
* `S^0 V` is the unit object and `S^1 V` is `V`: for `n ≤ 1` the quotient map is an isomorphism;
* the symmetric powers of the unit object are the unit object;
* `S^2 V` is the cokernel of `1 - σ`, for `σ` the symmetry of the two factors.

In the symmetric tensor category of finite-dimensional rational vector spaces:

* the symmetric square of the plane `ℚ²` is a proper quotient of `ℚ² ⊗ ℚ²`, and is not zero;
* the transposition acts non-trivially on `ℚ² ⊗ ℚ²`;
* the symmetric square of the line `ℚ` is not zero.
-/

namespace TensorCat

namespace SymmetricPowerSanity

open CategoryTheory MonoidalCategory Limits BraidRep

universe v u

section Action

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] (V : C)
  (n : ℕ)

/-- A braid acts on a tensor power as its permutation does. -/
theorem symmetricGroupAction_toPerm (b : Braid.BraidGroup n) :
    symmetricGroupAction V n (Braid.BraidGroup.toPerm n b) = rep V n b :=
  MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ b

/-- The action of the symmetric group is the only one through which the action of the braid
group factors. -/
theorem eq_symmetricGroupAction (φ : Equiv.Perm (Fin n) →* Aut (tensorPow V n))
    (h : φ.comp (Braid.BraidGroup.toPerm n) = rep V n) : φ = symmetricGroupAction V n := by
  ext1 s
  obtain ⟨b, rfl⟩ := Braid.BraidGroup.toPerm_surjective n s
  rw [symmetricGroupAction_toPerm, ← h, MonoidHom.comp_apply]

/-- The transposition of `i` and `i + 1` acts by the generator of the braid group action that
applies the symmetry to the tensor factors `i` and `i + 1`. -/
theorem symmetricGroupAction_swap (i : Fin n) :
    symmetricGroupAction V (n + 1) (Equiv.swap i.castSucc i.succ) = gen V n i := by
  rw [← rep_σ V n i, ← symmetricGroupAction_toPerm, Braid.BraidGroup.toPerm_σ_eq_swap]
  rfl

/-- On two factors, with `V^{⊗2}` read as `V ⊗ V`, the transposition acts by the symmetry
`c_{V,V}`. -/
theorem symmetricGroupAction_two_swap_hom :
    (symmetricGroupAction V 2 (Equiv.swap 0 1)).hom ≫ V ◁ (ρ_ V).hom =
      V ◁ (ρ_ V).hom ≫ (β_ V V).hom := by
  rw [← rep_two_σ_hom V, ← symmetricGroupAction_toPerm, Braid.BraidGroup.toPerm_σ_eq_swap]
  rfl

/-- The symmetric group acts trivially on the tensor powers of the unit object. -/
theorem symmetricGroupAction_unit : symmetricGroupAction (𝟙_ C) n = 1 :=
  (eq_symmetricGroupAction (𝟙_ C) n 1 (by rw [rep_unit, MonoidHom.one_comp])).symm

end Action

section Quotient

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Abelian C]
  (V : C) (n : ℕ)

/-- The quotient map onto the symmetric power is an epimorphism. -/
theorem epi_π : Epi (symmetricPower.π V n) :=
  wideCoequalizer.π_epi

/-- The symmetric group acts trivially on the symmetric power. -/
theorem symmetricGroupAction_hom_comp_π (s : Equiv.Perm (Fin n)) :
    (symmetricGroupAction V n s).hom ≫ symmetricPower.π V n = symmetricPower.π V n := by
  have h := wideCoequalizer.condition
    (fun s : Equiv.Perm (Fin n) => (symmetricGroupAction V n s).hom) s 1
  rw [map_one] at h
  exact h.trans (Category.id_comp _)

/-- The braid group acts trivially on the symmetric power. -/
theorem rep_hom_comp_π (b : Braid.BraidGroup n) :
    (rep V n b).hom ≫ symmetricPower.π V n = symmetricPower.π V n := by
  rw [← symmetricGroupAction_toPerm]
  exact symmetricGroupAction_hom_comp_π V n _

/-- The symmetry of two adjacent tensor factors acts trivially on the symmetric power. -/
theorem gen_hom_comp_π (i : Fin n) :
    (gen V n i).hom ≫ symmetricPower.π V (n + 1) = symmetricPower.π V (n + 1) := by
  rw [← symmetricGroupAction_swap]
  exact symmetricGroupAction_hom_comp_π V (n + 1) _

/-- The symmetric power is the largest quotient of the tensor power on which the symmetric
group acts trivially: a morphism out of the tensor power that is not changed by the
permutations factors through the symmetric power in exactly one way. -/
theorem existsUnique_π_comp_eq {W : C} (k : tensorPow V n ⟶ W)
    (hk : ∀ s : Equiv.Perm (Fin n), (symmetricGroupAction V n s).hom ≫ k = k) :
    ∃! d : symmetricPower V n ⟶ W, symmetricPower.π V n ≫ d = k := by
  refine ⟨wideCoequalizer.desc k fun s₁ s₂ => (hk s₁).trans (hk s₂).symm,
    wideCoequalizer.π_desc _ _, fun d hd => ?_⟩
  apply wideCoequalizer.hom_ext
  exact hd.trans (wideCoequalizer.π_desc _ _).symm

/-- It is enough for a morphism out of the tensor power to be unchanged by the symmetries of
adjacent tensor factors: it then factors through the symmetric power in exactly one way. -/
theorem existsUnique_π_comp_eq_of_gen {W : C} (k : tensorPow V (n + 1) ⟶ W)
    (hk : ∀ i : Fin n, (gen V n i).hom ≫ k = k) :
    ∃! d : symmetricPower V (n + 1) ⟶ W, symmetricPower.π V (n + 1) ≫ d = k := by
  refine existsUnique_π_comp_eq V (n + 1) k fun s => ?_
  obtain ⟨b, rfl⟩ := Braid.BraidGroup.toPerm_surjective (n + 1) s
  rw [symmetricGroupAction_toPerm]
  exact rep_hom_comp_eq_of_gen V n k hk b

/-- Every quotient of the tensor power on which the symmetric group acts trivially is a
quotient of the symmetric power. -/
theorem exists_epi_π_comp_eq {Q : C} (q : tensorPow V n ⟶ Q) [Epi q]
    (hq : ∀ s : Equiv.Perm (Fin n), (symmetricGroupAction V n s).hom ≫ q = q) :
    ∃ d : symmetricPower V n ⟶ Q, Epi d ∧ symmetricPower.π V n ≫ d = q := by
  obtain ⟨d, hd, -⟩ := existsUnique_π_comp_eq V n q hq
  exact ⟨d, epi_of_epi_fac hd, hd⟩

/-- For `n ≤ 1` the symmetric power is the tensor power: `S^0 V` is the unit object and `S^1 V`
is `V ⊗ 𝟙`. -/
theorem isIso_π_of_le_one (h : n ≤ 1) : IsIso (symmetricPower.π V n) := by
  have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.2 h
  refine wideCoequalizer.isIso_π_of_forall_eq_id _ fun s => ?_
  rw [Subsingleton.elim s 1, map_one]
  rfl

/-- The symmetric powers of the unit object are its tensor powers, hence the unit object. -/
theorem isIso_π_unit : IsIso (symmetricPower.π (𝟙_ C) n) := by
  refine wideCoequalizer.isIso_π_of_forall_eq_id _ fun s => ?_
  rw [symmetricGroupAction_unit]
  rfl

/-- The symmetric square is the cokernel of `1 - σ`, for `σ` the symmetry of the two tensor
factors: the degree two part of the quotient of the tensor algebra by the image of `1 - σ`. -/
theorem nonempty_isColimit_cokernelCofork_π_two :
    ∃ w : (𝟙 (tensorPow V 2) - (gen V 1 0).hom) ≫ symmetricPower.π V 2 = 0,
      Nonempty (IsColimit (CokernelCofork.ofπ (symmetricPower.π V 2) w)) := by
  have w : (𝟙 (tensorPow V 2) - (gen V 1 0).hom) ≫ symmetricPower.π V 2 = 0 := by
    rw [Preadditive.sub_comp, Category.id_comp, gen_hom_comp_π V 1 0, sub_self]
  have key : ∀ {W : C} (k : tensorPow V 2 ⟶ W),
      (𝟙 (tensorPow V 2) - (gen V 1 0).hom) ≫ k = 0 →
        ∃! d : symmetricPower V 2 ⟶ W, symmetricPower.π V 2 ≫ d = k := by
    intro W k hk
    refine existsUnique_π_comp_eq_of_gen V 1 k fun i => ?_
    rw [Preadditive.sub_comp, Category.id_comp, sub_eq_zero] at hk
    rw [Subsingleton.elim i 0]
    exact hk.symm
  exact ⟨w, ⟨CokernelCofork.IsColimit.ofπ _ _ (fun k hk => (key k hk).choose)
    (fun k hk => (key k hk).choose_spec.1)
    (fun k hk m hm => (key k hk).choose_spec.2 m hm)⟩⟩

end Quotient

section Module

/-- The finite-dimensional rational vector spaces form a tensor category, with the exchange of
the tensor factors as symmetry: a symmetric tensor category, the setting of the source. -/
theorem isTensor_fgModuleCat : IsTensor ℚ (FGModuleCat.{0} ℚ) :=
  fgModuleCat_isTensor

/-- The symmetric square of the plane `ℚ²` is a proper quotient of `ℚ² ⊗ ℚ²`: the quotient map
is not a monomorphism, as it identifies `e₀ ⊗ e₁` and `e₁ ⊗ e₀`. -/
theorem not_mono_π_plane : ¬ Mono (symmetricPower.π (FGModuleCat.of ℚ (Fin 2 → ℚ)) 2) := by
  intro h
  have h1 : (gen (FGModuleCat.of ℚ (Fin 2 → ℚ)) 1 0).hom ≫
      symmetricPower.π (FGModuleCat.of ℚ (Fin 2 → ℚ)) 2 =
        𝟙 _ ≫ symmetricPower.π (FGModuleCat.of ℚ (Fin 2 → ℚ)) 2 :=
    (gen_hom_comp_π (FGModuleCat.of ℚ (Fin 2 → ℚ)) 1 0).trans (Category.id_comp _).symm
  exact gen_fg_pi_two_ne_one (Iso.ext ((cancel_mono _).1 h1))

/-- The symmetric square of the plane `ℚ²` is not zero: the symmetric form `x ⊗ y ↦ x₀ y₀`
factors through it. -/
theorem π_plane_ne_zero : symmetricPower.π (FGModuleCat.of ℚ (Fin 2 → ℚ)) 2 ≠ 0 := by
  intro h
  obtain ⟨d, hd, -⟩ := existsUnique_π_comp_eq_of_gen (FGModuleCat.of ℚ (Fin 2 → ℚ)) 1
    (fgCoordForm ℚ 0 0) fun i => by
      rw [Subsingleton.elim i 0]
      exact gen_hom_comp_fgCoordForm_zero_zero
  rw [h, zero_comp] at hd
  exact fgCoordForm_zero_zero_ne_zero hd.symm

/-- The transposition acts non-trivially on the tensor square of the plane `ℚ²`. -/
theorem symmetricGroupAction_plane_swap_ne_one :
    symmetricGroupAction (FGModuleCat.of ℚ (Fin 2 → ℚ)) 2 (Equiv.swap 0 1) ≠ 1 := by
  rw [show (Equiv.swap 0 1 : Equiv.Perm (Fin 2)) =
    Equiv.swap (0 : Fin 1).castSucc (0 : Fin 1).succ from rfl, symmetricGroupAction_swap]
  exact gen_fg_pi_two_ne_one

/-- The symmetric square of the line `ℚ`, the unit object of the category of finite-dimensional
rational vector spaces, is not zero. -/
theorem π_unit_ne_zero : symmetricPower.π (𝟙_ (FGModuleCat.{0} ℚ)) 2 ≠ 0 := by
  intro h
  obtain ⟨i, hi, -⟩ := (isIso_π_unit (C := FGModuleCat.{0} ℚ) 2).out
  rw [h, zero_comp] at hi
  exact not_isZero_tensorPow_fg_unit 2 ((IsZero.iff_id_eq_zero _).2 hi.symm)

end Module

end SymmetricPowerSanity

end TensorCat
