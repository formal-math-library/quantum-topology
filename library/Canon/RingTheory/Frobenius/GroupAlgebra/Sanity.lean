import Canon.RingTheory.Frobenius.GroupAlgebra
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

noncomputable section

open CategoryTheory CrossedGroupAlgebra

namespace FrobeniusGroupAlgebraSanity

variable {π K : Type*} [Group π] [CommRing K]

/-- The group algebra of `ℤ/2 = ℤˣ` over `ℂ` is `ℂ × ℂ`, through `u ↦ (1, u)`. -/
theorem nonempty_groupAlgebra_unitsInt_algEquiv : Nonempty (MonoidAlgebra ℂ ℤˣ ≃ₐ[ℂ] ℂ × ℂ) := by
  let χ : ℤˣ →* ℂ × ℂ :=
    MonoidHom.prod 1 ((Int.castRingHom ℂ).toMonoidHom.comp (Units.coeHom ℤ))
  let f := MonoidAlgebra.lift ℂ (ℂ × ℂ) ℤˣ χ
  have hsurj : Function.Surjective f := by
    rintro ⟨a, b⟩
    refine ⟨MonoidAlgebra.single 1 ((a + b) / 2) + MonoidAlgebra.single (-1) ((a - b) / 2), ?_⟩
    rw [map_add, MonoidAlgebra.lift_single, MonoidAlgebra.lift_single]
    refine Prod.ext ?_ ?_ <;> simp [χ] <;> ring
  have e := MonoidAlgebra.coeffLinearEquiv ℂ (S := ℂ) (M := ℤˣ)
  have : FiniteDimensional ℂ (MonoidAlgebra ℂ ℤˣ) := Module.Finite.equiv e.symm
  have hrank : Module.finrank ℂ (MonoidAlgebra ℂ ℤˣ) = Module.finrank ℂ (ℂ × ℂ) := by
    rw [e.finrank_eq, Module.finrank_finsupp_self, Fintype.card_units_int,
      Module.finrank_eq_card_basis (Module.Basis.finTwoProd ℂ), Fintype.card_fin]
  have hinj : Function.Injective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank (f := f.toLinearMap)).2 hsurj
  exact ⟨AlgEquiv.ofBijective f ⟨hinj, hsurj⟩⟩

/-- Characterisation (generators): in the path algebra of `BF` the basis elements multiply as in
`F`, `e_g e_h = e_{g h}` (composition `h` then `g`). -/
theorem pathAlgebraOp_singleObj_mul {F : Type*} [Group F] (g h : F) :
    pathAlgebraOp K (⟨Quiver.SingleObj.star F, Quiver.SingleObj.star F, g⟩ :
        Σ x y : SingleObj F, x ⟶ y) * pathAlgebraOp K ⟨Quiver.SingleObj.star F, Quiver.SingleObj.star F, h⟩ =
      pathAlgebraOp K ⟨Quiver.SingleObj.star F, Quiver.SingleObj.star F, g * h⟩ := by
  refine Finsupp.lhom_ext fun n k => ?_
  rcases n with ⟨a, b, n⟩
  obtain rfl : a = Quiver.SingleObj.star F := rfl
  obtain rfl : b = Quiver.SingleObj.star F := rfl
  simp [pathAlgebraOp, SingleObj.comp_as_mul, mul_assoc]

/-- The path algebra of `BF` (one object, automorphisms `F`) is the group algebra `K⟨F⟩`. -/
theorem nonempty_pathAlgebra_singleObj_algEquiv (F : Type) [Group F] [Fintype F] :
    Nonempty (pathAlgebra K (SingleObj F) ≃ₐ[K] MonoidAlgebra K F) := by
  let ι : F → Σ x y : SingleObj F, x ⟶ y :=
    fun g => ⟨Quiver.SingleObj.star F, Quiver.SingleObj.star F, g⟩
  have hι : Function.Injective ι := fun g h hgh => by simpa [ι] using hgh
  have hone : pathAlgebraOp K (ι 1) = 1 := by
    refine Finsupp.lhom_ext fun n k => ?_
    rcases n with ⟨a, b, n⟩
    obtain rfl : a = Quiver.SingleObj.star F := rfl
    obtain rfl : b = Quiver.SingleObj.star F := rfl
    simp [pathAlgebraOp, ι, SingleObj.comp_as_mul]
  let G : F →* Module.End K ((Σ x y : SingleObj F, x ⟶ y) →₀ K) :=
    { toFun := fun g => pathAlgebraOp K (ι g)
      map_one' := hone
      map_mul' := fun g h => (pathAlgebraOp_singleObj_mul g h).symm }
  let f := MonoidAlgebra.lift K (Module.End K ((Σ x y : SingleObj F, x ⟶ y) →₀ K)) F G
  have hev : ∀ x, f x (Finsupp.single (ι 1) 1) = Finsupp.mapDomain ι x.coeff := by
    intro x
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, LinearMap.add_apply, hx, hy, MonoidAlgebra.coeff_add,
        Finsupp.mapDomain_add]
    | single α c =>
      rw [MonoidAlgebra.lift_single, MonoidAlgebra.coeff_single, Finsupp.mapDomain_single]
      simp [G, pathAlgebraOp, ι, SingleObj.comp_as_mul]
  have hinj : Function.Injective f := fun x y hxy => MonoidAlgebra.coeff_injective
    (Finsupp.mapDomain_injective hι (by rw [← hev x, ← hev y, hxy]))
  have hr : f.range = pathAlgebra K (SingleObj F) := by
    unfold pathAlgebra
    refine le_antisymm ?_ (Algebra.adjoin_le ?_)
    · intro y hy
      obtain ⟨x, rfl⟩ := (AlgHom.mem_range _).1 hy
      clear hy
      induction x using MonoidAlgebra.induction_linear with
      | zero => rw [map_zero]; exact zero_mem _
      | add x y hx hy => rw [map_add]; exact add_mem hx hy
      | single α c =>
        rw [MonoidAlgebra.lift_single]
        exact Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self (f := pathAlgebraOp K) (ι α))) c
    · rintro _ ⟨⟨a, b, g⟩, rfl⟩
      obtain rfl : a = Quiver.SingleObj.star F := rfl
      obtain rfl : b = Quiver.SingleObj.star F := rfl
      exact (AlgHom.mem_range _).2 ⟨MonoidAlgebra.single g 1, by
        rw [MonoidAlgebra.lift_single, one_smul]; rfl⟩
  exact ⟨((AlgEquiv.ofInjective f hinj).trans (Subalgebra.equivOfEq _ _ hr)).symm⟩

/-- Non-composable basis elements multiply to zero: in the path algebra of the discrete groupoid
on two objects, `e_{id_true} e_{id_false} = 0`. -/
theorem pathAlgebraOp_discrete_mul_eq_zero :
    pathAlgebraOp K (⟨⟨true⟩, ⟨true⟩, 𝟙 _⟩ : Σ x y : Discrete Bool, x ⟶ y) *
      pathAlgebraOp K ⟨⟨false⟩, ⟨false⟩, 𝟙 _⟩ = 0 := by
  refine Finsupp.lhom_ext fun n k => ?_
  by_cases hn : n.2.1 = ⟨false⟩ <;> simp [pathAlgebraOp, hn]

/-- Positive instance: `K × K` with `θ (a, b) = a + b` is semisimple Frobenius, `P₁ = (1, 0)`,
`P₂ = (0, 1)`, `θ₁ = θ₂ = 1`. -/
theorem isSemisimpleFrobenius_prod (k : Type*) [Field k] :
    IsSemisimpleFrobenius k (LinearMap.fst k k k + LinearMap.snd k k k) := by
  refine ⟨⟨fun x hx => ?_, fun y hy => ?_⟩, ⟨2, Module.Basis.finTwoProd k, fun i j => ?_⟩⟩
  · have h1 := hx (1, 0)
    have h2 := hx (0, 1)
    simp at h1 h2
    exact Prod.ext h1 h2
  · have h1 := hy (1, 0)
    have h2 := hy (0, 1)
    simp at h1 h2
    exact Prod.ext h1 h2
  · fin_cases i <;> fin_cases j <;> simp

/-- Non-instance (a vanishing trace `θ₂ = 0`): `K × K` with `θ (a, b) = a` is not semisimple
Frobenius, `(0, 1)` being orthogonal to everything. -/
theorem not_isSemisimpleFrobenius_fst (k : Type*) [Field k] :
    ¬ IsSemisimpleFrobenius k (LinearMap.fst k k k) := by
  intro h
  have := h.nondegenerate.1 (0, 1) (fun y => by simp)
  simp at this

/-- Non-instance (Frobenius but not semisimple): the dual numbers `ℚ[ε]` with `θ (a + b ε) = b`
have a non-degenerate trace form but no basis of orthogonal idempotents. -/
theorem not_isSemisimpleFrobenius_dualNumber :
    ¬ IsSemisimpleFrobenius ℚ (TrivSqZeroExt.sndHom ℚ ℚ : DualNumber ℚ →ₗ[ℚ] ℚ) := by
  rintro ⟨-, n, P, hP⟩
  have hidem : ∀ i, P i = 1 := by
    intro i
    have h := hP i i
    rw [if_pos rfl] at h
    have h1 := congrArg TrivSqZeroExt.fst h
    have h2 := congrArg TrivSqZeroExt.snd h
    rw [TrivSqZeroExt.fst_mul] at h1
    rw [DualNumber.snd_mul] at h2
    have hne := P.ne_zero i
    have ha : (P i).fst * ((P i).fst - 1) = 0 := by linear_combination h1
    rcases mul_eq_zero.1 ha with ha | ha
    · rw [ha] at h2
      exact absurd (TrivSqZeroExt.ext ha (by rw [TrivSqZeroExt.snd_zero]; linear_combination -h2)) hne
    · have ha' : (P i).fst = 1 := by linear_combination ha
      rw [ha'] at h2
      exact TrivSqZeroExt.ext ha' (by rw [TrivSqZeroExt.snd_one]; linear_combination h2)
  rcases n with _ | _ | n
  · exact one_ne_zero (P.repr.injective (Subsingleton.elim _ _) : (1 : DualNumber ℚ) = 0)
  · have := congrArg TrivSqZeroExt.snd (P.sum_repr DualNumber.eps)
    simp [hidem] at this
  · have := hP 0 1
    simp [hidem] at this

/-- Positive instance: `K` with `η (a, b) = a b` and the trivial action of any group. -/
theorem isFAlgebra_self : IsFAlgebra (LinearMap.mul K K) (1 : π →* K ≃ₐ[K] K) := by
  have hmul : Function.Bijective (LinearMap.mul K K) := by
    refine ⟨fun a b hab => ?_, fun g => ⟨g 1, LinearMap.ext_ring (by simp)⟩⟩
    simpa using LinearMap.congr_fun hab 1
  have := LinearMap.IsPerfPair.of_bijective _ hmul
  let e : (⊤ : Submodule K K) ≃ₗ[K] K := Submodule.topEquiv
  refine ⟨?_, mul_comm, fun _ _ _ => by simp⟩
  exact
    { independent := iSupIndep_subsingleton _
      iSup_eq_top := iSup_const
      one_mem := Submodule.mem_top
      mul_mem := fun _ _ _ _ _ _ => Submodule.mem_top
      projective := fun _ => Module.Projective.of_equiv e.symm
      finite := fun _ => Module.Finite.equiv e.symm
      isSymm := ⟨fun x y => by simp [mul_comm]⟩
      orthogonal := fun _ _ h => absurd (Subsingleton.elim _ _) h
      isPerfPair := fun _ => LinearMap.IsPerfPair.congr (LinearMap.mul K K) e e _ (by ext; simp [e])
      assoc := fun a b c => by simp [mul_assoc] }

/-- Non-instance (non-commutative): no form and action make `M₂(ℚ)` a π-F-algebra. -/
theorem not_isFAlgebra_matrix (η : LinearMap.BilinForm ℚ (Matrix (Fin 2) (Fin 2) ℚ))
    (φ : π →* Matrix (Fin 2) (Fin 2) ℚ ≃ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ) : ¬ IsFAlgebra η φ := by
  intro h
  have := congrFun (congrFun (h.mul_comm !![0, 1; 0, 0] !![0, 0; 1, 0]) 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at this

/-- The weighted form `η (f, g) = f 1 g 1 + 2 f (-1) g (-1)` on functions `ℤˣ → ℚ`. -/
def weightedForm : LinearMap.BilinForm ℚ (ℤˣ → ℚ) :=
  (LinearMap.mul ℚ ℚ).compl₁₂ (LinearMap.proj 1) (LinearMap.proj 1) +
    (2 : ℚ) • (LinearMap.mul ℚ ℚ).compl₁₂ (LinearMap.proj (-1)) (LinearMap.proj (-1))

/-- Non-instance (the action does not preserve `η`): translation on `ℤˣ → ℚ` swaps the weights of
`weightedForm`, so it is not a π-F-algebra although `(ℤˣ → ℚ, weightedForm)` is a commutative
Frobenius algebra. -/
theorem not_isFAlgebra_weightedForm :
    ¬ IsFAlgebra weightedForm (rightTranslation (K := ℚ) (L := ℚ) (π := ℤˣ)) := by
  intro h
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  have := h.form_map (-1) (Pi.single 1 1) (Pi.single 1 1)
  simp [weightedForm, rightTranslation, Pi.single_apply, hne] at this

/-- On a free module of finite rank the projective trace is Mathlib's trace. -/
theorem projectiveTrace_eq_trace (M : Type*) [AddCommGroup M] [Module K M] [Module.Free K M]
    [Module.Finite K M] : LinearMap.projectiveTrace K M = LinearMap.trace K M := by
  rw [LinearMap.trace_eq_contract']
  rfl

/-- Translation on functions `π → L` evaluated: `(β · F) x = F (x β)`. -/
theorem rightTranslation_apply {L : Type*} [Ring L] [Algebra K L] (β : π) (F : π → L) (x : π) :
    rightTranslation (K := K) β F x = F (x * β) :=
  rfl

/-- Every action of the trivial group is (vacuously) traceless. -/
theorem isTracelessAction_unit {L : Type*} [Ring L] [Algebra K L] [Module.Finite K L]
    [Module.Projective K L] (φ : Unit →* L ≃ₐ[K] L) : IsTracelessAction K L φ :=
  fun α hα _ => absurd (Subsingleton.elim α 1) hα

/-- Positive instance: the action of a finite group on the functions `π → K` by translation is
traceless (`Tr (c φα) = Σ_{x α = x} c x = 0` for `α ≠ 1`). -/
theorem isTracelessAction_rightTranslation [Fintype π] [DecidableEq π] :
    IsTracelessAction K (π → K) (rightTranslation (K := K) (L := K) (π := π)) := by
  intro α hα c
  rw [projectiveTrace_eq_trace, LinearMap.trace_eq_matrix_trace K (Pi.basisFun K π), Matrix.trace]
  refine Finset.sum_eq_zero fun x _ => ?_
  simp [rightTranslation_apply, mul_eq_left, hα]

/-- Non-instance: the trivial action of `ℤ/2` on `(ℤ/2)²` is not traceless
(`Tr (c · id) = c₁ + c₂` is `1` for `c = (1, 0)`, although `Tr id = 2 = 0`). -/
theorem not_isTracelessAction_trivial :
    ¬ IsTracelessAction (ZMod 2) (Fin 2 → ZMod 2) (1 : ℤˣ →* _ ≃ₐ[ZMod 2] _) := by
  intro h
  have := h (show (-1 : ℤˣ) ≠ 1 by decide) (Pi.single 0 1)
  rw [projectiveTrace_eq_trace, LinearMap.trace_eq_matrix_trace _ (Pi.basisFun _ _), Matrix.trace,
    Fin.sum_univ_two] at this
  simp at this

section Inhabitants

/-- Teleman's `A = ⊕_i ℂ P_i` at two idempotents `P₁ = (1, 0)`, `P₂ = (0, 1)` with
`θ₁ = θ₂ = 1`: `ℂ × ℂ` with `θ (a, b) = a + b` is a semisimple Frobenius algebra over `ℂ`.
Catalogue: qt-def-semisimple-frobenius-algebra. -/
theorem isSemisimpleFrobenius_prod_complex :
    IsSemisimpleFrobenius ℂ (LinearMap.fst ℂ ℂ ℂ + LinearMap.snd ℂ ℂ ℂ) :=
  isSemisimpleFrobenius_prod ℂ

variable (k : Type*) [Field k] (G : Type*) [Fintype G]

/-- The sum form `η (f, g) = Σ_x f x g x` on the functions `G → k` of a finite group: the trace
form of the commutative algebra `k^G` for the trace `f ↦ Σ_x f x`. -/
def sumForm : LinearMap.BilinForm k (G → k) :=
  LinearMap.mk₂ k (fun f g => ∑ x, f x * g x)
    (fun f f' g => by simp [add_mul, Finset.sum_add_distrib])
    (fun c f g => by simp [Finset.mul_sum, mul_assoc])
    (fun f g g' => by simp [mul_add, Finset.sum_add_distrib])
    (fun c f g => by simp [Finset.mul_sum, mul_left_comm])

theorem sumForm_apply (f g : G → k) : sumForm k G f g = ∑ x, f x * g x := rfl

/-- The sum form is symmetric. -/
theorem sumForm_isSymm : (sumForm k G).IsSymm :=
  ⟨fun f g => by simp only [sumForm_apply, mul_comm]⟩

variable [DecidableEq G]

/-- The sum form is non-degenerate: pairing with `δ_x` reads off the value at `x`. -/
theorem sumForm_injective : Function.Injective (sumForm k G) := by
  intro f g h
  funext x
  have := LinearMap.congr_fun h (Pi.single x 1)
  simpa [sumForm_apply, Pi.single_apply] using this

/-- The sum form is a perfect pairing of the finite-dimensional space `G → k` with itself. -/
theorem sumForm_isPerfPair : (sumForm k G).IsPerfPair :=
  LinearMap.IsPerfPair.of_injective (sumForm_injective k G) fun f g h =>
    sumForm_injective k G (LinearMap.ext fun x => by
      have hx : sumForm k G x f = sumForm k G x g := LinearMap.congr_fun h x
      rw [(sumForm_isSymm k G).eq f x, hx, (sumForm_isSymm k G).eq x g])

variable [Group G]

/-- Turaev's π-F-algebra on the functions `G → k` of a finite group: `(k^G, Σ_x f x g x)` is a
commutative Frobenius algebra (of rank `|G|`, pieces `L₁ = k^G`, `Lα = 0` otherwise) and the
right translation `(β · F) x = F (x β)` acts by algebra automorphisms preserving the sum form
(a reindexing of the sum by `x ↦ x β`).
Catalogue: qt-def-f-algebra. -/
theorem isFAlgebra_sumForm_rightTranslation :
    IsFAlgebra (sumForm k G) (rightTranslation (K := k) (L := k) (π := G)) := by
  have := sumForm_isPerfPair k G
  let e : (⊤ : Submodule k (G → k)) ≃ₗ[k] (G → k) := Submodule.topEquiv
  refine ⟨?_, fun a b => mul_comm a b, fun β a b => ?_⟩
  · exact
      { independent := iSupIndep_subsingleton _
        iSup_eq_top := iSup_const
        one_mem := Submodule.mem_top
        mul_mem := fun _ _ _ _ _ _ => Submodule.mem_top
        projective := fun _ => Module.Projective.of_equiv e.symm
        finite := fun _ => Module.Finite.equiv e.symm
        isSymm := sumForm_isSymm k G
        orthogonal := fun _ _ h => absurd (Subsingleton.elim _ _) h
        isPerfPair := fun _ => LinearMap.IsPerfPair.congr (sumForm k G) e e _ (by ext; simp [e])
        assoc := fun a b c => by simp [sumForm_apply, mul_assoc] }
  · simp only [sumForm_apply, rightTranslation_apply]
    exact Fintype.sum_equiv (Equiv.mulRight β) _ _ fun x => by simp

/-- The π-F-algebra of the functions on `ℤ/2 = ℤˣ` over `ℚ`: rank two, the translation by `-1`
swapping the two coordinates (the smallest π-F-algebra with a non-trivial action).
Catalogue: qt-def-f-algebra. -/
theorem isFAlgebra_sumForm_rightTranslation_unitsInt :
    IsFAlgebra (sumForm ℚ ℤˣ) (rightTranslation (K := ℚ) (L := ℚ) (π := ℤˣ)) :=
  isFAlgebra_sumForm_rightTranslation ℚ ℤˣ

/-- The π-F-algebra of the functions on the non-abelian group `S₃` over `ℚ`: rank six.
Catalogue: qt-def-f-algebra. -/
theorem isFAlgebra_sumForm_rightTranslation_perm3 :
    IsFAlgebra (sumForm ℚ (Equiv.Perm (Fin 3)))
      (rightTranslation (K := ℚ) (L := ℚ) (π := Equiv.Perm (Fin 3))) :=
  isFAlgebra_sumForm_rightTranslation ℚ (Equiv.Perm (Fin 3))

/-- Turaev's consequence in the model: the action of `ℤ/2` on `ℤˣ → ℚ` is traceless, so the
π-F-algebra `isFAlgebra_sumForm_rightTranslation_unitsInt` gives a crossed `ℤ/2`-algebra with
`Lα = 0` for `α ≠ 1`. -/
theorem isTracelessAction_rightTranslation_unitsInt :
    IsTracelessAction ℚ (ℤˣ → ℚ) (rightTranslation (K := ℚ) (L := ℚ) (π := ℤˣ)) :=
  isTracelessAction_rightTranslation

end Inhabitants

end FrobeniusGroupAlgebraSanity

namespace FrobeniusGroupAlgebraSanity

/-- Turaev's π-F-algebra of the functions `ℤˣ → ℚ` (rank two) with the sum form
`η (f, g) = Σ_x f x g x` and the right-translation action of `ℤ/2 = ℤˣ`, the translation by `-1`
swapping the two coordinates; the same model as `isFAlgebra_sumForm_rightTranslation_unitsInt`.
Catalogue: qt-def-f-algebra. -/
theorem isFAlgebra_ratFunUnitsInt :
    IsFAlgebra (sumForm ℚ ℤˣ) (rightTranslation (K := ℚ) (L := ℚ) (π := ℤˣ)) :=
  isFAlgebra_sumForm_rightTranslation ℚ ℤˣ

/-- Agreement with the source's group algebra `ℂ⟨F⟩` of a finite group `F`: Mathlib's
`MonoidAlgebra ℂ F` has a basis `(e_f)_{f ∈ F}` with `e_f = single f 1`, the basis elements
multiply by the group law, `e_f e_f' = e_{f f'}`, and the product of two formal linear
combinations `Σ a_f e_f` and `Σ b_g e_g` is the bilinear extension `Σ_{f,g} a_f b_g e_{f g}`.
Catalogue: qt-def-group-algebra-5. -/
theorem monoidAlgebra_basis_mul_agreement (F : Type*) [Group F] [Fintype F] :
    ∃ e : Module.Basis F ℂ (MonoidAlgebra ℂ F),
      (∀ f, e f = MonoidAlgebra.single f 1) ∧ (∀ f f', e f * e f' = e (f * f')) ∧
      ∀ a b : F → ℂ, (∑ f, a f • e f) * (∑ g, b g • e g) =
        ∑ f, ∑ g, (a f * b g) • e (f * g) := by
  have hmul : ∀ f f' : F, MonoidAlgebra.basis F ℂ f * MonoidAlgebra.basis F ℂ f' =
      MonoidAlgebra.basis F ℂ (f * f') := fun f f' => by
    simp only [MonoidAlgebra.basis_apply, MonoidAlgebra.single_mul_single, mul_one]
  refine ⟨MonoidAlgebra.basis F ℂ, MonoidAlgebra.basis_apply ℂ, hmul, fun a b => ?_⟩
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [smul_mul_smul_comm, hmul]

end FrobeniusGroupAlgebraSanity

namespace FrobeniusGroupAlgebraSanity

/-- In `ℚ[Mor B S₃]` the operator of `(0 1)` sends `e_{(1 2)}` to `e_{(0 1)(1 2)}`: it composes
on the left (`e_m e_n = e_{m ∘ n}`), and `(0 1)(1 2) ≠ (1 2)(0 1)`.
Catalogue: qt-def-path-algebra-groupoid-algebra. -/
theorem pathAlgebraOp_perm3_swap_single :
    CategoryTheory.pathAlgebraOp ℚ
        (⟨Quiver.SingleObj.star _, Quiver.SingleObj.star _, (Equiv.swap 0 1 : Equiv.Perm (Fin 3))⟩ :
          Σ x y : CategoryTheory.SingleObj (Equiv.Perm (Fin 3)), x ⟶ y)
        (Finsupp.single ⟨Quiver.SingleObj.star _, Quiver.SingleObj.star _,
          (Equiv.swap 1 2 : Equiv.Perm (Fin 3))⟩ 1) =
      Finsupp.single ⟨Quiver.SingleObj.star _, Quiver.SingleObj.star _,
        (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3))⟩ 1 := by
  simp [pathAlgebraOp, SingleObj.comp_as_mul]

/-- In `ℚ[Mor]` of the discrete category on `Bool`, the operator of `id_true` kills the basis
vector `e_{id_false}` (non-composable morphisms multiply to zero).
Catalogue: qt-def-path-algebra-groupoid-algebra. -/
theorem pathAlgebraOp_discrete_single_eq_zero :
    CategoryTheory.pathAlgebraOp ℚ
        (⟨⟨true⟩, ⟨true⟩, CategoryTheory.CategoryStruct.id _⟩ :
          Σ x y : CategoryTheory.Discrete Bool, x ⟶ y)
        (Finsupp.single ⟨⟨false⟩, ⟨false⟩, CategoryTheory.CategoryStruct.id _⟩ 1) = 0 := by
  simp [pathAlgebraOp]

/-- Non-instance over `ℚ` (a vanishing trace `θ₂ = 0`): `ℚ × ℚ` with `θ (a, b) = a`.
Catalogue: qt-def-semisimple-frobenius-algebra. -/
theorem not_isSemisimpleFrobenius_fst_rat :
    ¬ IsSemisimpleFrobenius ℚ (LinearMap.fst ℚ ℚ ℚ) :=
  not_isSemisimpleFrobenius_fst ℚ

/-- Non-instance (the action does not preserve `η`), with the weighted form
`η (f, g) = f 1 g 1 + 2 f (-1) g (-1)` on `ℤˣ → ℚ` written out: translation swaps the weights.
Catalogue: qt-def-f-algebra. -/
theorem not_isFAlgebra_unitsInt_weighted :
    ¬ CrossedGroupAlgebra.IsFAlgebra
      ((LinearMap.mul ℚ ℚ).compl₁₂ (LinearMap.proj 1) (LinearMap.proj 1) +
        (2 : ℚ) • (LinearMap.mul ℚ ℚ).compl₁₂ (LinearMap.proj (-1)) (LinearMap.proj (-1)) :
        LinearMap.BilinForm ℚ (ℤˣ → ℚ))
      (CrossedGroupAlgebra.rightTranslation (K := ℚ) (L := ℚ) (π := ℤˣ)) :=
  not_isFAlgebra_weightedForm

/-- Non-instance (non-commutative): `M₂(ℚ)` with its trace form `η (a, b) = tr (a b)` and the
trivial action of `ℤ/2 = ℤˣ` is not a π-F-algebra.
Catalogue: qt-def-f-algebra. -/
theorem not_isFAlgebra_matrix_traceForm :
    ¬ CrossedGroupAlgebra.IsFAlgebra
      ((LinearMap.mul ℚ (Matrix (Fin 2) (Fin 2) ℚ)).compr₂ (Matrix.traceLinearMap (Fin 2) ℚ ℚ))
      (1 : ℤˣ →* Matrix (Fin 2) (Fin 2) ℚ ≃ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ) :=
  not_isFAlgebra_matrix _ _

/-- Non-instance (the form is not a perfect pairing): `ℚ` with the zero form and the trivial
action of `ℤ/2 = ℤˣ` is commutative and the action preserves the form, yet `(ℚ, 0)` is not a
Frobenius algebra, so it is not a π-F-algebra.
Catalogue: qt-def-f-algebra. -/
theorem not_isFAlgebra_zero_form :
    ¬ CrossedGroupAlgebra.IsFAlgebra (0 : LinearMap.BilinForm ℚ ℚ) (1 : ℤˣ →* ℚ ≃ₐ[ℚ] ℚ) := by
  intro h
  have hinj := (h.isFrobenius.isPerfPair ()).bijective_left.1
  have h01 : (⟨1, Submodule.mem_top⟩ : (⊤ : Submodule ℚ ℚ)) = 0 := hinj (by ext; simp)
  exact one_ne_zero (congrArg Subtype.val h01)

end FrobeniusGroupAlgebraSanity

namespace FrobeniusGroupAlgebraSanity

/-- The action of `π` on the functions on a `π`-set `X`: `(β · f) x = f (β⁻¹ • x)`. An object of
this test file only: it is not a notion of the module. -/
def functionAction (K π X : Type*) [CommRing K] [Group π] [MulAction π X] :
    π →* (X → K) ≃ₐ[K] (X → K) where
  toFun β :=
    { toFun := fun f x => f (β⁻¹ • x)
      invFun := fun f x => f (β • x)
      left_inv := fun f => funext fun x => show f (β⁻¹ • β • x) = f x by rw [inv_smul_smul]
      right_inv := fun f => funext fun x => show f (β • β⁻¹ • x) = f x by rw [smul_inv_smul]
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  map_one' := AlgEquiv.ext fun f => funext fun x => show f ((1 : π)⁻¹ • x) = f x by
    rw [inv_one, one_smul]
  map_mul' β γ := AlgEquiv.ext fun f => funext fun x =>
    show f ((β * γ)⁻¹ • x) = f (γ⁻¹ • β⁻¹ • x) by rw [mul_inv_rev, mul_smul]

/-- The permutation action of `π` on the functions `X → K` on a finite `π`-set `X` is traceless
exactly when `π` acts freely on `X`, as `Tr (c φ_β) = Σ_{β x = x} c x`; this tests
`CrossedGroupAlgebra.IsTracelessAction`. A general consequence of the definition; no catalogue
node assigns it. -/
theorem isTracelessAction_functionAction_iff {K π X : Type*} [CommRing K] [Nontrivial K]
    [Group π] [Fintype X] [DecidableEq X] [MulAction π X] :
    CrossedGroupAlgebra.IsTracelessAction K (X → K) (functionAction K π X) ↔
      ∀ β : π, β ≠ 1 → ∀ x : X, β • x ≠ x := by
  have happ : ∀ (β : π) (f : X → K) (x : X), functionAction K π X β f x = f (β⁻¹ • x) :=
    fun _ _ _ => rfl
  have htr : ∀ (β : π) (c : X → K), LinearMap.projectiveTrace K (X → K)
      (LinearMap.mulLeft K c ∘ₗ (functionAction K π X β).toLinearMap) =
        ∑ x, if β⁻¹ • x = x then c x else 0 := by
    intro β c
    have h : LinearMap.projectiveTrace K (X → K) = LinearMap.trace K (X → K) := by
      rw [LinearMap.trace_eq_contract']
      rfl
    rw [h, LinearMap.trace_eq_matrix_trace K (Pi.basisFun K X), Matrix.trace]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [happ, Pi.single_apply]
  constructor
  ·
    intro h β hβ x hx
    have key := h hβ (Pi.single x 1)
    rw [htr, Finset.sum_eq_single x] at key
    · have hx' : β⁻¹ • x = x := by rw [inv_smul_eq_iff, hx]
      simp [hx'] at key
    · intro y _ hy
      simp [hy]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro h β hβ c
    rw [htr]
    exact Finset.sum_eq_zero fun x _ => if_neg (h β⁻¹ (inv_ne_one.2 hβ) x)

/-- The path algebra of a finite category has the morphisms as a `K`-basis `(e_m)`, with
`e_g e_f = e_{g ∘ f}` for composable morphisms, `e_m e_n = 0` when `n` does not end where `m`
starts, and unit `Σ_x e_{id_x}`; this tests `CategoryTheory.pathAlgebra` (and
`CategoryTheory.pathAlgebraOp`). -/
theorem pathAlgebra_basis_mul (K : Type*) [CommRing K] (C : Type*)
    [CategoryTheory.SmallCategory C] [CategoryTheory.FinCategory C] :
    ∃ e : Module.Basis (Σ x y : C, x ⟶ y) K (CategoryTheory.pathAlgebra K C),
      (∀ m, (e m : Module.End K ((Σ x y : C, x ⟶ y) →₀ K)) =
        CategoryTheory.pathAlgebraOp K m) ∧
      (∀ (x y z : C) (f : x ⟶ y) (g : y ⟶ z),
        e ⟨y, z, g⟩ * e ⟨x, y, f⟩ = e ⟨x, z, CategoryTheory.CategoryStruct.comp f g⟩) ∧
      (∀ m n : Σ x y : C, x ⟶ y, n.2.1 ≠ m.1 → e m * e n = 0) ∧
      ∑ x : C, e ⟨x, x, CategoryTheory.CategoryStruct.id x⟩ = 1 := by
  classical
  have hop : ∀ (m n : Σ x y : C, x ⟶ y) (k : K), pathAlgebraOp K m (Finsupp.single n k) =
      if h : n.2.1 = m.1 then Finsupp.single ⟨n.1, m.2.1, n.2.2 ≫ eqToHom h ≫ m.2.2⟩ k
      else 0 := by
    intro m n k
    by_cases h : n.2.1 = m.1 <;> simp [pathAlgebraOp, h]
  have hmul : ∀ m n : Σ x y : C, x ⟶ y, pathAlgebraOp K m * pathAlgebraOp K n =
      if h : n.2.1 = m.1 then pathAlgebraOp K ⟨n.1, m.2.1, n.2.2 ≫ eqToHom h ≫ m.2.2⟩
      else 0 := by
    intro m n
    refine Finsupp.lhom_ext fun k c => ?_
    rw [Module.End.mul_apply, hop n k]
    by_cases hk : k.2.1 = n.1
    · rw [dif_pos hk, hop]
      by_cases hn : n.2.1 = m.1
      · rw [dif_pos hn, dif_pos hn, hop, dif_pos hk]
        simp
      · rw [dif_neg hn, dif_neg hn, LinearMap.zero_apply]
    · rw [dif_neg hk, map_zero]
      by_cases hn : n.2.1 = m.1
      · rw [dif_pos hn, hop, dif_neg hk]
      · rw [dif_neg hn, LinearMap.zero_apply]
  have hone : ∑ x : C, pathAlgebraOp K ⟨x, x, 𝟙 x⟩ = 1 := by
    refine Finsupp.lhom_ext fun n k => ?_
    rw [LinearMap.sum_apply, Module.End.one_apply, Finset.sum_eq_single n.2.1]
    · rw [hop, dif_pos rfl]
      obtain ⟨a, b, g⟩ := n
      simp
    · intro x _ hx
      rw [hop, dif_neg (Ne.symm hx)]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hev : ∀ m : Σ x y : C, x ⟶ y,
      pathAlgebraOp K m (∑ x : C, Finsupp.single ⟨x, x, 𝟙 x⟩ 1) = Finsupp.single m 1 := by
    intro m
    rw [map_sum, Finset.sum_eq_single m.1]
    · rw [hop, dif_pos rfl]
      obtain ⟨a, b, g⟩ := m
      simp
    · intro x _ hx
      rw [hop, dif_neg hx]
    · intro h
      exact absurd (Finset.mem_univ _) h
  let v : (Σ x y : C, x ⟶ y) → pathAlgebra K C := fun m =>
    ⟨pathAlgebraOp K m, Algebra.subset_adjoin (Set.mem_range_self m)⟩
  have hvmul : ∀ m n : Σ x y : C, x ⟶ y, v m * v n =
      if h : n.2.1 = m.1 then v ⟨n.1, m.2.1, n.2.2 ≫ eqToHom h ≫ m.2.2⟩ else 0 := by
    intro m n
    refine Subtype.ext ?_
    rw [Subalgebra.coe_mul]
    change pathAlgebraOp K m * pathAlgebraOp K n = _
    rw [hmul]
    by_cases hn : n.2.1 = m.1
    · rw [dif_pos hn, dif_pos hn]
    · rw [dif_neg hn, dif_neg hn]
      rfl
  have hvone : ∑ x : C, v ⟨x, x, 𝟙 x⟩ = 1 := by
    refine Subtype.ext ?_
    rw [Subalgebra.coe_one, ← hone, AddSubmonoidClass.coe_finsetSum]
  have hli : LinearIndependent K v := by
    refine LinearIndependent.of_comp
      (LinearMap.applyₗ (∑ x : C, Finsupp.single ⟨x, x, 𝟙 x⟩ 1) ∘ₗ
        (pathAlgebra K C).val.toLinearMap) ?_
    have hcomp : ⇑(LinearMap.applyₗ
        (∑ x : C, Finsupp.single (⟨x, x, 𝟙 x⟩ : Σ x y : C, x ⟶ y) (1 : K)) ∘ₗ
          (pathAlgebra K C).val.toLinearMap) ∘ v =
        ⇑(Finsupp.basisSingleOne (R := K) (ι := Σ x y : C, x ⟶ y)) := by
      funext m
      simpa using hev m
    rw [hcomp]
    exact (Finsupp.basisSingleOne (R := K) (ι := Σ x y : C, x ⟶ y)).linearIndependent
  have hsp : ⊤ ≤ Submodule.span K (Set.range v) := by
    rintro ⟨x, hx⟩ -
    have hx' : x ∈ Algebra.adjoin K (Set.range (pathAlgebraOp K (C := C))) := hx
    induction hx' using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨m, rfl⟩ := hy
      exact Submodule.subset_span (Set.mem_range_self m)
    | algebraMap r =>
      have hr : (⟨algebraMap K _ r, hx⟩ : pathAlgebra K C) = r • ∑ x : C, v ⟨x, x, 𝟙 x⟩ := by
        rw [hvone]
        exact Subtype.ext (Algebra.algebraMap_eq_smul_one r)
      rw [hr]
      exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun x _ =>
        Submodule.subset_span (Set.mem_range_self _))
    | add y z hy hz ihy ihz =>
      have hyz := Submodule.add_mem _ (ihy hy) (ihz hz)
      exact hyz
    | mul y z hy hz ihy ihz =>
      have hle : Submodule.span K (Set.range v) * Submodule.span K (Set.range v) ≤
          Submodule.span K (Set.range v) := by
        rw [Submodule.span_mul_span]
        refine Submodule.span_le.2 ?_
        rintro _ ⟨_, ⟨m, rfl⟩, _, ⟨n, rfl⟩, rfl⟩
        simp only [hvmul]
        by_cases hn : n.2.1 = m.1
        · rw [dif_pos hn]
          exact Submodule.subset_span (Set.mem_range_self _)
        · rw [dif_neg hn]
          exact zero_mem _
      exact hle (Submodule.mul_mem_mul (ihy hy) (ihz hz))
  refine ⟨Module.Basis.mk hli hsp, fun m => ?_, fun x y z f g => ?_, fun m n hmn => ?_, ?_⟩
  · rw [Module.Basis.mk_apply]
  · rw [Module.Basis.mk_apply, Module.Basis.mk_apply, Module.Basis.mk_apply, hvmul, dif_pos rfl]
    simp
  · rw [Module.Basis.mk_apply, Module.Basis.mk_apply, hvmul, dif_neg hmn]
  · simp only [Module.Basis.mk_apply]
    exact hvone

/-- A `K`-algebra with a trace `θ` is a semisimple Frobenius algebra exactly when it is isomorphic
to a finite product `Kⁿ` on whose idempotents `P_i` the trace takes non-zero values
`θ_i = θ (P_i)`; this tests `IsSemisimpleFrobenius`. The row unfolds the declared predicate into
its normal form and starts from the definition, not from semisimplicity: it discharges nothing
of the classification theorem of finite-dimensional commutative semisimple Frobenius algebras,
which is stated in another carrier (`IsSemisimpleRing` with basic idempotents) with no bridge
row. -/
theorem isSemisimpleFrobenius_iff_algEquiv_pi {k A : Type*} [Field k] [Ring A] [Algebra k A]
    (θ : A →ₗ[k] k) :
    IsSemisimpleFrobenius k θ ↔
      ∃ (n : ℕ) (e : A ≃ₐ[k] (Fin n → k)), ∀ i, θ (e.symm (Pi.single i 1)) ≠ 0 := by
  constructor
  · rintro ⟨hnd, n, P, hP⟩
    have hmul : ∀ x y : A, P.equivFun (x * y) = P.equivFun x * P.equivFun y := by
      intro x y
      have h2 : (LinearMap.mul k A).compr₂ P.equivFun.toLinearMap =
          (LinearMap.mul k (Fin n → k)).compl₁₂ P.equivFun.toLinearMap
            P.equivFun.toLinearMap := by
        refine P.ext fun i => P.ext fun j => ?_
        funext l
        simp only [LinearMap.compr₂_apply, LinearMap.mul_apply', LinearMap.compl₁₂_apply,
          LinearEquiv.coe_coe, hP, Pi.mul_apply]
        by_cases hij : i = j
        · subst hij
          simp
        · by_cases hil : i = l
          · subst hil
            simp [Module.Basis.equivFun_apply, hij, Ne.symm hij]
          · simp [Module.Basis.equivFun_apply, hij, hil]
      exact LinearMap.congr_fun (LinearMap.congr_fun h2 x) y
    have hone : P.equivFun 1 = 1 := by
      funext j
      have h := congrFun (hmul (P j) 1) j
      simpa [Module.Basis.equivFun_apply] using h.symm
    refine ⟨n, AlgEquiv.ofLinearEquiv P.equivFun hone hmul, fun i hi => ?_⟩
    have hPi : (AlgEquiv.ofLinearEquiv P.equivFun hone hmul).symm (Pi.single i 1) = P i := by
      rw [AlgEquiv.symm_apply_eq]
      funext l
      simp [Pi.single_apply, eq_comm]
    rw [hPi] at hi
    refine P.ne_zero i (hnd.1 (P i) fun y => ?_)
    have hy : P i * y = P.equivFun y i • P i := by
      apply P.equivFun.injective
      rw [hmul, map_smul]
      funext l
      by_cases hil : i = l
      · subst hil
        simp [Module.Basis.equivFun_apply]
      · simp [Module.Basis.equivFun_apply, hil]
    simp only [LinearMap.compr₂_apply, LinearMap.mul_apply', hy, map_smul, hi, smul_zero]
  · rintro ⟨n, e, hθ⟩
    have hsingle : ∀ (x : A) (i : Fin n), x * e.symm (Pi.single i 1) =
        e x i • e.symm (Pi.single i 1) := by
      intro x i
      apply e.injective
      rw [map_mul, map_smul, e.apply_symm_apply]
      funext l
      by_cases hil : i = l
      · subst hil
        simp
      · simp [Ne.symm hil]
    have hsingle' : ∀ (x : A) (i : Fin n), e.symm (Pi.single i 1) * x =
        e x i • e.symm (Pi.single i 1) := by
      intro x i
      apply e.injective
      rw [map_mul, map_smul, e.apply_symm_apply]
      funext l
      by_cases hil : i = l
      · subst hil
        simp
      · simp [Ne.symm hil]
    refine ⟨⟨fun x hx => ?_, fun y hy => ?_⟩, n,
      (Pi.basisFun k (Fin n)).map e.symm.toLinearEquiv, fun i j => ?_⟩
    · apply e.injective
      rw [map_zero]
      funext i
      have h := hx (e.symm (Pi.single i 1))
      simp only [LinearMap.compr₂_apply, LinearMap.mul_apply', hsingle, map_smul, smul_eq_mul,
        mul_eq_zero] at h
      exact h.resolve_right (hθ i)
    · apply e.injective
      rw [map_zero]
      funext i
      have h := hy (e.symm (Pi.single i 1))
      simp only [LinearMap.compr₂_apply, LinearMap.mul_apply', hsingle', map_smul, smul_eq_mul,
        mul_eq_zero] at h
      exact h.resolve_right (hθ i)
    · simp only [Module.Basis.map_apply, Pi.basisFun_apply, AlgEquiv.toLinearEquiv_apply]
      rw [hsingle, e.apply_symm_apply]
      by_cases hij : i = j
      · subst hij
        simp
      · simp [hij]

variable {π K : Type*} [Group π] [CommRing K]

/-- The product of the group algebra `ℚ⟨ℤ/2⟩ = MonoidAlgebra ℚ (Multiplicative (ZMod 2))` is the
group law extended bilinearly (convolution): with `s` the generator, `s² = 1`,
`(2 e₁ + 3 e_s) (5 e₁ + 7 e_s) = (2·5 + 3·7) e₁ + (2·7 + 3·5) e_s = 31 e₁ + 29 e_s`.
The pointwise product of functions on the group would give `10 e₁ + 21 e_s` instead.
Catalogue: qt-def-group-algebra-5. -/
theorem monoidAlgebra_zmodTwo_convolution :
    (MonoidAlgebra.single (1 : Multiplicative (ZMod 2)) (2 : ℚ) +
        MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) 3) *
      (MonoidAlgebra.single (1 : Multiplicative (ZMod 2)) (5 : ℚ) +
        MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) 7) =
    MonoidAlgebra.single (1 : Multiplicative (ZMod 2)) (31 : ℚ) +
      MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) 29 := by
  have hs : (Multiplicative.ofAdd (1 : ZMod 2)) * Multiplicative.ofAdd (1 : ZMod 2) = 1 := by
    decide
  rw [show (31 : ℚ) = 2 * 5 + 3 * 7 by norm_num, show (29 : ℚ) = 2 * 7 + 3 * 5 by norm_num,
    MonoidAlgebra.single_add, MonoidAlgebra.single_add, add_mul, mul_add, mul_add,
    MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
    MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single]
  simp only [hs, one_mul, mul_one]
  abel

/-- The group algebra `ℚ⟨S₃⟩ = MonoidAlgebra ℚ (Equiv.Perm (Fin 3))` of the non-abelian group
`S₃` multiplies its basis elements in the order of the group law, `e_σ e_τ = e_{στ}`, for
`σ = (0 1)`, `τ = (1 2)`; and it is not commutative: `e_σ e_τ ≠ e_τ e_σ`, as `στ ≠ τσ`.
Catalogue: qt-def-group-algebra-5. -/
theorem monoidAlgebra_perm3_single_mul_single :
    MonoidAlgebra.single (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) (1 : ℚ) *
        MonoidAlgebra.single (Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 1 =
      MonoidAlgebra.single (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 1 ∧
    MonoidAlgebra.single (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) (1 : ℚ) *
        MonoidAlgebra.single (Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 1 ≠
      MonoidAlgebra.single (Equiv.swap 1 2 : Equiv.Perm (Fin 3)) (1 : ℚ) *
        MonoidAlgebra.single (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 1 := by
  have hne : (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) ≠
      Equiv.swap 1 2 * Equiv.swap 0 1 := by
    decide
  refine ⟨by rw [MonoidAlgebra.single_mul_single, one_mul], ?_⟩
  rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul, Ne,
    MonoidAlgebra.single_left_inj one_ne_zero]
  exact hne

end FrobeniusGroupAlgebraSanity
