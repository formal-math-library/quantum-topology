import Canon.RepresentationTheory.Modular.Graded
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.MonoidAlgebra.Grading
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

open CategoryTheory Limits TensorProduct

universe u v

/-- Base change of a trivial module is trivial.
Catalogue: rt-con-graded-algebra-poincar-polynomial. -/
theorem subsingleton_tensor_of_subsingleton' {R A M : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [AddCommGroup M] [Module R M] [Subsingleton M] : Subsingleton (A ⊗[R] M) := by
  have h : ∀ z : A ⊗[R] M, z = 0 := fun z => z.induction_on rfl
    (fun a m => by rw [Subsingleton.elim m 0, tmul_zero])
    (fun _ _ hx hy => by rw [hx, hy, add_zero])
  exact ⟨fun x y => by rw [h x, h y]⟩

section Shift

variable {C : Type u} [Category.{v} C] [Preadditive C] {Y : Type v} [AddCommGroup Y]
  [DecidableEq Y] [HasShift C Y] [∀ a : Y, (shiftFunctor C a).Additive]

/-- Characterisation (opposite product): in `E(P) = (End P)^{c,opp}` the product of two
degree-`0` elements `f`, `g` is `f ≫ g` (first `f`, then `g`), i.e. `E_0 = (End P)^{opp}`.
Catalogue: rt-con-endomorphism-algebra-e-e-projective-y-generator. -/
theorem gradedEndOp_of_mul_of_zero (P : C) (f g : P ⟶ P) :
    (DirectSum.of (fun τ : Y => ShiftedHom P P τ) 0 (ShiftedHom.mk₀ 0 rfl f) : GradedEndOp Y P) *
      DirectSum.of _ 0 (ShiftedHom.mk₀ 0 rfl g) =
        DirectSum.of (fun τ : Y => ShiftedHom P P τ) 0 (ShiftedHom.mk₀ 0 rfl (f ≫ g)) := by
  rw [DirectSum.of_mul_of]
  apply DirectSum.of_eq_of_gradedMonoid_eq
  have key : ∀ (m : Y) (hm : m = 0), GradedMonoid.mk (A := fun τ : Y => ShiftedHom P P τ) m
      (ShiftedHom.mk₀ m hm (f ≫ g)) = GradedMonoid.mk 0 (ShiftedHom.mk₀ 0 rfl (f ≫ g)) := by
    rintro m rfl; rfl
  exact (congrArg (GradedMonoid.mk (0 + 0))
    (ShiftedHom.mk₀_comp_mk₀ f g (add_comm 0 0) rfl rfl)).trans (key _ _)

omit [DecidableEq Y] [∀ a : Y, (shiftFunctor C a).Additive] in
/-- Degenerate: for a zero object `P`, `E(P) = 0`.
Catalogue: rt-con-endomorphism-algebra-e-e-projective-y-generator. -/
theorem gradedEndOp_subsingleton_of_isZero (P : C) (hP : IsZero P) :
    Subsingleton (GradedEndOp Y P) :=
  ⟨fun _ _ => DFinsupp.ext fun _ => hP.eq_of_src _ _⟩

/-- Characterisation (`A`-algebra): `algebraMap A E(P) r` is `r • 𝟙 P`, placed in degree `0`.
Catalogue: rt-con-endomorphism-algebra-e-e-projective-y-generator. -/
theorem gradedEndOp_algebraMap (A : Type*) [CommRing A] [Linear A C]
    [∀ a : Y, (shiftFunctor C a).Linear A] (P : C) (r : A) :
    algebraMap A (GradedEndOp Y P) r =
      DirectSum.of (fun τ : Y => ShiftedHom P P τ) 0 (ShiftedHom.mk₀ 0 rfl (r • 𝟙 P)) :=
  DirectSum.algebraMap_apply A _ r

/-- Characterisation: `E(Q)` acts on `_Γ T_Ω` by precomposition; in degree `0`,
`e • f = e ≫ f` for `e : Q ⟶ Q` and `f : Q ⟶ T P`.
Catalogue: rt-con-translation-functor. -/
theorem translationBimodule_of_smul_of_zero (T : C ⥤ C) (P Q : C) (e : Q ⟶ Q)
    (f : Q ⟶ T.obj P) :
    (DirectSum.of (fun τ : Y => ShiftedHom Q Q τ) 0 (ShiftedHom.mk₀ 0 rfl e)) •
      (DirectSum.of (fun τ : Y => ShiftedHom Q (T.obj P) τ) 0 (ShiftedHom.mk₀ 0 rfl f) :
        TranslationBimodule Y T P Q) =
      DirectSum.of (fun τ : Y => ShiftedHom Q (T.obj P) τ) 0 (ShiftedHom.mk₀ 0 rfl (e ≫ f)) := by
  rw [DirectSum.Gmodule.of_smul_of]
  apply DirectSum.of_eq_of_gradedMonoid_eq
  have key : ∀ (m : Y) (hm : m = 0), GradedMonoid.mk (A := fun τ : Y => ShiftedHom Q (T.obj P) τ)
      m (ShiftedHom.mk₀ m hm (e ≫ f)) = GradedMonoid.mk 0 (ShiftedHom.mk₀ 0 rfl (e ≫ f)) := by
    rintro m rfl; rfl
  exact (congrArg (GradedMonoid.mk ((0 : Y) +ᵥ (0 : Y)))
    (ShiftedHom.mk₀_comp_mk₀ e f (vadd_eq_add (0 : Y) (0 : Y)).symm rfl rfl)).trans (key _ _)

omit [DecidableEq Y] in
/-- Degenerate: if `T P = 0` then `_Γ T_Ω = 0` (the bimodule sees `T`, not `P`).
Catalogue: rt-con-translation-functor. -/
theorem translationBimodule_subsingleton_of_isZero (T : C ⥤ C) (P Q : C) (hP : IsZero (T.obj P)) :
    Subsingleton (TranslationBimodule Y T P Q) :=
  ⟨fun _ _ => DFinsupp.ext fun τ => ((shiftFunctor C τ).map_isZero hP).eq_of_tgt _ _⟩

/-- Characterisation (right action): `E(Ω)` acts on `_Γ T_Ω` through `T`; in degree `0`,
`f • e = f ≫ T e` for `e : P ⟶ P` and `f : Q ⟶ T P`.
Catalogue: rt-con-translation-functor. -/
theorem translationBimodule_op_smul_of_zero (T : C ⥤ C) [T.Additive] [T.CommShift Y] (P Q : C)
    (e : P ⟶ P) (f : Q ⟶ T.obj P) :
    MulOpposite.op
        (DirectSum.of (fun τ : Y => ShiftedHom P P τ) 0 (ShiftedHom.mk₀ 0 rfl e) :
          GradedEndOp Y P) •
      (DirectSum.of (fun τ : Y => ShiftedHom Q (T.obj P) τ) 0 (ShiftedHom.mk₀ 0 rfl f) :
        TranslationBimodule Y T P Q) =
      DirectSum.of (fun τ : Y => ShiftedHom Q (T.obj P) τ) 0
        (ShiftedHom.mk₀ 0 rfl (f ≫ T.map e)) := by
  have hr : ∀ (y : GradedEndOp Y P) (g : TranslationBimodule Y T P Q),
      MulOpposite.op y • g = TranslationBimodule.rightMulHom Y T P Q g y := fun _ _ => rfl
  rw [hr]
  simp only [TranslationBimodule.rightMulHom, DirectSum.toAddMonoid_of, AddMonoidHom.flip_apply,
    AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.compHom_apply_apply]
  apply DirectSum.of_eq_of_gradedMonoid_eq
  have key : ∀ (m : Y) (hm : m = 0), GradedMonoid.mk (A := fun τ : Y => ShiftedHom Q (T.obj P) τ)
      m (ShiftedHom.mk₀ m hm (f ≫ T.map e)) =
        GradedMonoid.mk 0 (ShiftedHom.mk₀ 0 rfl (f ≫ T.map e)) := by
    rintro m rfl; rfl
  change GradedMonoid.mk (0 + 0) ((ShiftedHom.mk₀ 0 rfl f).comp
    ((ShiftedHom.mk₀ 0 rfl e).map T) (add_comm 0 0)) = _
  rw [ShiftedHom.map_mk₀]
  exact (congrArg (GradedMonoid.mk ((0 : Y) + 0))
    (ShiftedHom.mk₀_comp_mk₀ f (T.map e) (add_comm (0 : Y) 0) rfl rfl)).trans (key _ _)

/-- Characterisation (bimodule axiom): the left `E(Γ)`-action and the right `E(Ω)`-action on
`_Γ T_Ω` commute, `x • (f • y) = (x • f) • y`.
Catalogue: rt-con-translation-functor. -/
theorem translationBimodule_smul_op_smul_comm (T : C ⥤ C) [T.Additive] [T.CommShift Y] (P Q : C)
    (x : GradedEndOp Y Q) (y : GradedEndOp Y P) (f : TranslationBimodule Y T P Q) :
    x • (MulOpposite.op y • f) = MulOpposite.op y • (x • f) :=
  ((TranslationBimodule.rightAction Y T P Q (MulOpposite.op y)).map_smul x f).symm

/-- Degenerate: if `T P = 0` then `T^! N = Hom_{E(Γ)}(0, N) = 0` for every `N`.
Catalogue: rt-con-right-adjoints-t-t-graded-translation-functors. -/
theorem translationRightAdjoint_obj_subsingleton (T : C ⥤ C) [T.Additive] [T.CommShift Y] (P Q : C)
    (hP : IsZero (T.obj P))
    (N : ModuleCat.{v} (DirectSum Y fun τ => ShiftedHom Q Q τ)) :
    Subsingleton ((translationRightAdjoint Y T P Q).obj N) := by
  have := translationBimodule_subsingleton_of_isZero (Y := Y) T P Q hP
  refine ⟨fun φ ψ => ModuleCat.hom_ext (LinearMap.ext fun x => ?_)⟩
  rw [Subsingleton.elim (α := TranslationBimodule Y T P Q) x 0, map_zero, map_zero]

/-- Characterisation: for `T = 𝟭` and `P = Q`, `T^!(N) = Hom_{E(P)}(E(P), N) ≅ N` by evaluation at
`1`.
Catalogue: rt-con-right-adjoints-t-t-graded-translation-functors. -/
theorem translationRightAdjoint_id_eval_bijective (P : C) (N : ModuleCat.{v} (GradedEndOp Y P)) :
    Function.Bijective fun φ : (translationRightAdjoint Y (𝟭 C) P P).obj N =>
      (φ : ModuleCat.of _ (TranslationBimodule Y (𝟭 C) P P) ⟶ N).hom (1 : GradedEndOp Y P) := by
  have hsm : ∀ (x : GradedEndOp Y P) (b : TranslationBimodule Y (𝟭 C) P P),
      x • b = x * @id (GradedEndOp Y P) b := by
    intro x b
    induction x using DirectSum.induction_on with
    | zero => rw [zero_smul, zero_mul]
    | add x x' hx hx' => rw [add_smul, add_mul, hx, hx']
    | of i x =>
      induction b using DirectSum.induction_on with
      | zero =>
        rw [smul_zero]; exact (mul_zero (DirectSum.of (fun τ : Y => ShiftedHom P P τ) i x)).symm
      | add b b' hb hb' =>
        rw [smul_add, hb, hb']
        exact (mul_add (DirectSum.of (fun τ : Y => ShiftedHom P P τ) i x) (@id (GradedEndOp Y P) b)
          (@id (GradedEndOp Y P) b')).symm
      | of j b =>
        exact (DirectSum.Gmodule.of_smul_of (A := fun τ : Y => ShiftedHom P P τ)
          (M := fun τ : Y => ShiftedHom P ((𝟭 C).obj P) τ) x b).trans (DirectSum.of_mul_of x b).symm
  refine ⟨fun φ ψ h => ModuleCat.hom_ext (LinearMap.ext fun b => ?_), fun n => ?_⟩
  · have hb : ∀ c : TranslationBimodule Y (𝟭 C) P P,
        @id (GradedEndOp Y P) c • @id (TranslationBimodule Y (𝟭 C) P P) (1 : GradedEndOp Y P) = c :=
      fun c => by rw [hsm]; exact mul_one (@id (GradedEndOp Y P) c)
    rw [← hb b, LinearMap.map_smul, LinearMap.map_smul]
    exact congrArg (fun m : N => @id (GradedEndOp Y P) b • m) h
  · refine ⟨ModuleCat.ofHom
      { toFun := fun b => @id (GradedEndOp Y P) b • n
        map_add' := fun b b' => add_smul (@id (GradedEndOp Y P) b) (@id (GradedEndOp Y P) b') n
        map_smul' := fun x b => by rw [hsm]; exact mul_smul x (@id (GradedEndOp Y P) b) n },
      one_smul _ n⟩

end Shift

section BlockAlgebra

variable (S k : Type*) [CommRing S] [CommRing k] [Algebra S k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear S C] (Y : Type v) [AddCommGroup Y] [DecidableEq Y] [HasShift C Y]
  [∀ a : Y, (shiftFunctor C a).Additive] [∀ a : Y, (shiftFunctor C a).Linear S]
  [HasFiniteBiproducts C] {ι : Type*} [Finite ι] (Q : ι → C)

/-- Characterisation (opposite): in `A`, `(1 ⊗ f) * (1 ⊗ g) = 1 ⊗ (f ≫ g)` for degree-`0`
endomorphisms `f`, `g` of `⊕ Q` (first `f`, then `g`).
Catalogue: rt-con-graded-algebra-poincar-polynomial. -/
theorem gradedBlockAlgebra_tmul_mul_tmul (f g : End (⨁ Q)) :
    ((1 : k) ⊗ₜ[S] DirectSum.of (fun τ : Y => ShiftedHom (⨁ Q) (⨁ Q) τ) 0
        (ShiftedHom.mk₀ 0 rfl f) : Linear.GradedBlockAlgebra Y S k Q) *
      (1 : k) ⊗ₜ[S] DirectSum.of (fun τ : Y => ShiftedHom (⨁ Q) (⨁ Q) τ) 0
        (ShiftedHom.mk₀ 0 rfl g) =
      (1 : k) ⊗ₜ[S] DirectSum.of (fun τ : Y => ShiftedHom (⨁ Q) (⨁ Q) τ) 0
        (ShiftedHom.mk₀ 0 rfl (f ≫ g)) := by
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, gradedEndOp_of_mul_of_zero]

omit [DecidableEq Y] [∀ a : Y, (shiftFunctor C a).Additive] in
/-- Degenerate: for `Ω₁ = ∅` the algebra `A` is the zero ring.
Catalogue: rt-con-graded-algebra-poincar-polynomial. -/
theorem gradedBlockAlgebra_subsingleton_of_isEmpty [IsEmpty ι] :
    Subsingleton (Linear.GradedBlockAlgebra Y S k Q) := by
  have hz : IsZero (⨁ Q) :=
    ⟨fun _ => ⟨⟨⟨0⟩, fun _ => biproduct.hom_ext' _ _ fun j => isEmptyElim j⟩⟩,
      fun _ => ⟨⟨⟨0⟩, fun _ => biproduct.hom_ext _ _ fun j => isEmptyElim j⟩⟩⟩
  have : Subsingleton (GradedEndOp Y (⨁ Q)) := gradedEndOp_subsingleton_of_isZero _ hz
  exact subsingleton_tensor_of_subsingleton'

omit [∀ a : Y, (shiftFunctor C a).Additive] in
/-- Characterisation (grading): for `x` in the internal degree-`n` piece `𝓗 τ n` of
`Hom(⊕ Q, (⊕ Q)⟦τ⟧)`, the element `1 ⊗ x` of `A` (with `x` in `Y`-degree `τ`) has degree `(τ, n)`.
Catalogue: rt-con-graded-algebra-poincar-polynomial. -/
theorem gradedBlockAlgebra_tmul_of_mem_grading
    (𝓗 : ∀ τ : Y, ℤ → AddSubgroup (ShiftedHom (⨁ Q) (⨁ Q) τ)) (τ : Y) (n : ℤ)
    (x : ShiftedHom (⨁ Q) (⨁ Q) τ) (hx : x ∈ 𝓗 τ n) :
    ((1 : k) ⊗ₜ[S] DirectSum.of (fun σ : Y => ShiftedHom (⨁ Q) (⨁ Q) σ) τ x :
        Linear.GradedBlockAlgebra Y S k Q) ∈
      Linear.GradedBlockAlgebra.grading Y S k Q 𝓗 (τ, n) := by
  have h : (1 : k) ⊗ₜ[S] x ∈ Linear.homBaseChangeGrading S k (𝓗 τ) n :=
    Submodule.subset_span ⟨x, hx, rfl⟩
  exact Submodule.mem_map_of_mem h

omit [∀ a : Y, (shiftFunctor C a).Additive] in
/-- Degenerate: the zero internal grading `𝓗 = ⊥` gives the zero piece `A_{(τ, n)} = 0` in every
degree.
Catalogue: rt-con-graded-algebra-poincar-polynomial. -/
theorem gradedBlockAlgebra_grading_bot (d : Y × ℤ) :
    Linear.GradedBlockAlgebra.grading Y S k Q (fun _ _ => ⊥) d = ⊥ := by
  have hb : Linear.homBaseChangeGrading S k
      (fun _ => (⊥ : AddSubgroup (ShiftedHom (⨁ Q) (⨁ Q) d.1))) d.2 = ⊥ :=
    Submodule.span_eq_bot.2 (by
      rintro _ ⟨g, hg, rfl⟩; rw [AddSubgroup.mem_bot.1 hg]; exact TensorProduct.tmul_zero _ _)
  rw [Linear.GradedBlockAlgebra.grading, hb, Submodule.map_bot]

end BlockAlgebra

/-- Degenerate: the zero internal grading `𝓗 = ⊥` of `A` gives `P(A,t) = 0`: a morphism
`g : Q λ ⟶ (Q μ)⟦τ⟧` whose block `π_λ ≫ g ≫ (ι_μ)⟦τ⟧'` of `⊕ Q` is `0` is itself `0`, so every
graded piece of every `k ⊗_S Hom(Q λ, (Q μ)⟦τ⟧)` is `0`.
Catalogue: rt-con-graded-algebra-poincar-polynomial. -/
theorem gradedBlockAlgebra_poincareMatrix_bot (S k : Type*) [CommRing S] [Field k] [Algebra S k]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear S C] (Y : Type*) [AddCommGroup Y]
    [HasShift C Y] [HasFiniteBiproducts C] {ι : Type*} [Finite ι] (Q : ι → C) :
    Linear.GradedBlockAlgebra.poincareMatrix Y S k Q (fun _ _ => ⊥) = 0 := by
  have hker : ∀ (i j : ι) (τ : Y) (g : Q i ⟶ (Q j)⟦τ⟧),
      biproduct.π Q i ≫ g ≫ (biproduct.ι Q j)⟦τ⟧' = 0 → g = 0 := by
    intro i j τ g h
    have h' := congrArg (fun f => biproduct.ι Q i ≫ f ≫ (biproduct.π Q j)⟦τ⟧') h
    simp only [biproduct.ι_π_self_assoc, Category.assoc, ← Functor.map_comp, biproduct.ι_π_self,
      Limits.zero_comp, Limits.comp_zero] at h'
    rwa [CategoryTheory.Functor.map_id, Category.comp_id] at h'
  have key : ∀ {X Z : C} (𝓖 : ℤ → AddSubgroup (X ⟶ Z)), (∀ n, ∀ g ∈ 𝓖 n, g = 0) →
      ∀ n, Module.finrank k (Linear.homBaseChangeGrading S k 𝓖 n) = 0 := by
    intro X Z 𝓖 h n
    have hb : Linear.homBaseChangeGrading S k 𝓖 n = ⊥ := Submodule.span_eq_bot.2 (by
      rintro _ ⟨g, hg, rfl⟩; rw [h n g hg]; exact TensorProduct.tmul_zero _ _)
    rw [hb]; exact finrank_bot k _
  funext i j
  refine finsum_eq_zero_of_forall_eq_zero fun d => ?_
  rw [key _ (fun n g hg => hker i j d.1 g (AddSubgroup.mem_bot.1 hg)) d.2]
  simp only [Nat.cast_zero, zero_mul]

/-- Characterisation (every `Y`-degree counts, §18.16 (L8)): if the `λμ` block of `A` is
concentrated in one degree `(τ₀, n₀)`, `τ₀` arbitrary, of dimension `r`, then
`P(A,t)_{λμ} = r · t^{n₀}`. The `Y`-degree-`0` reading of `A`'s grading gives `0` when `τ₀ ≠ 0`.
Catalogue: rt-con-graded-algebra-poincar-polynomial. -/
theorem gradedBlockAlgebra_poincareMatrix_concentrated (S k : Type*) [CommRing S] [Field k]
    [Algebra S k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear S C] (Y : Type*)
    [AddCommGroup Y] [HasShift C Y] [HasFiniteBiproducts C] {ι : Type*} [Finite ι] (Q : ι → C)
    (𝓗 : ∀ τ : Y, ℤ → AddSubgroup (ShiftedHom (⨁ Q) (⨁ Q) τ)) (i j : ι)
    (V : ∀ d : Y × ℤ, Submodule k (k ⊗[S] (Q i ⟶ (Q j)⟦d.1⟧)))
    (hV : ∀ d : Y × ℤ, V d = Linear.homBaseChangeGrading S k (fun n => (𝓗 d.1 n).comap
      (AddMonoidHom.mk' (fun g : Q i ⟶ (Q j)⟦d.1⟧ =>
        (biproduct.π Q i ≫ g ≫ (biproduct.ι Q j)⟦d.1⟧' : ShiftedHom (⨁ Q) (⨁ Q) d.1))
        fun g g' => by rw [Preadditive.add_comp, Preadditive.comp_add])) d.2)
    (τ₀ : Y) (n₀ : ℤ) (hconc : ∀ d ≠ (τ₀, n₀), V d = ⊥) (r : ℕ)
    (hr : Module.finrank k (V (τ₀, n₀)) = r) :
    Linear.GradedBlockAlgebra.poincareMatrix Y S k Q 𝓗 i j =
      (r : LaurentPolynomial ℤ) * LaurentPolynomial.T n₀ := by
  have h0 : ∀ d ≠ (τ₀, n₀), Module.finrank k (V d) = 0 := fun d hd => by
    rw [hconc d hd]; exact finrank_bot k _
  show ∑ᶠ d : Y × ℤ, _ = _
  rw [finsum_eq_single _ (τ₀, n₀) (fun d hd => by
    rw [← hV d, h0 d hd, Nat.cast_zero, zero_mul]), ← hV, hr]

/-- `ℚ` concentrated in degree `d`, as a graded space indexed by `Unit × Unit`.
Catalogue: rt-con-graded-algebra-poincar-polynomial. -/
def poincareConcentratedGrading (d : ℤ) : Unit → Unit → ℤ → Submodule ℚ ℚ :=
  fun _ _ n => if n = d then ⊤ else ⊥

/-- One object whose Hom space is `ℚ` in degree `1` has `P(A,t) = t` (sign test: a
positively graded `A` has entries in `ℤ[t]`).
Catalogue: rt-con-graded-algebra-poincar-polynomial. -/
theorem poincareMatrix_concentrated_one :
    Module.poincareMatrix ℚ (poincareConcentratedGrading 1) () () = LaurentPolynomial.T 1 := by
  have h0 : ∀ n ≠ 1, Module.finrank ℚ (poincareConcentratedGrading 1 () () n) = 0 := fun n hn =>
    (LinearEquiv.ofEq (poincareConcentratedGrading 1 () () n) ⊥ (if_neg hn)).finrank_eq.trans
      (finrank_bot ℚ ℚ)
  have h1 : Module.finrank ℚ (poincareConcentratedGrading 1 () () 1) = 1 :=
    (LinearEquiv.ofEq (poincareConcentratedGrading 1 () () 1) ⊤ (if_pos rfl)).finrank_eq.trans
      ((finrank_top ℚ ℚ).trans (Module.finrank_self ℚ))
  rw [Module.poincareMatrix, finsum_eq_single _ 1 (fun n hn => by simp [h0 n hn])]
  simp [h1]

/-- The semisimple case, `ℚ` in degree `0`, has `P(A,t) = 1`.
Catalogue: rt-con-graded-algebra-poincar-polynomial. -/
theorem poincareMatrix_concentrated_zero :
    Module.poincareMatrix ℚ (poincareConcentratedGrading 0) () () = 1 := by
  have h0 : ∀ n ≠ 0, Module.finrank ℚ (poincareConcentratedGrading 0 () () n) = 0 := fun n hn =>
    (LinearEquiv.ofEq (poincareConcentratedGrading 0 () () n) ⊥ (if_neg hn)).finrank_eq.trans
      (finrank_bot ℚ ℚ)
  have h1 : Module.finrank ℚ (poincareConcentratedGrading 0 () () 0) = 1 :=
    (LinearEquiv.ofEq (poincareConcentratedGrading 0 () () 0) ⊤ (if_pos rfl)).finrank_eq.trans
      ((finrank_top ℚ ℚ).trans (Module.finrank_self ℚ))
  rw [Module.poincareMatrix, finsum_eq_single _ 0 (fun n hn => by simp [h0 n hn])]
  simp [h1]

/-- Degenerate: zero graded pieces give the zero matrix.
Catalogue: rt-con-graded-algebra-poincar-polynomial. -/
theorem poincareMatrix_bot {ι : Type*} :
    Module.poincareMatrix ℚ (V := fun _ _ : ι => ℚ) (fun _ _ _ => ⊥) = 0 := by
  funext i j
  simp [Module.poincareMatrix]

/-- Example: the regular graded module, `ℚ[T, T⁻¹]` graded by degree (`ι = ℤ`, `k = ℚ`), as a
finitely generated graded module over itself. It is free of rank one and nonzero in every degree.
It is not the source's `C^k(Ω)` object `E_Ω ⊗_{S_k} k` of §18.6.
Catalogue: rt-def-graded-representation-category-c-k. -/
noncomputable def laurentRegular :
    GradedModuleCat.{0} (AddMonoidAlgebra.grade ℚ : ℤ → Submodule ℚ (AddMonoidAlgebra ℚ ℤ)) where
  carrier := AddMonoidAlgebra ℚ ℤ
  grading := AddMonoidAlgebra.grade ℚ

/-- Non-instance: multiplication by `T` is `ℚ[T, T⁻¹]`-linear but shifts degree by `1`, so it is
not a morphism of graded modules.
Catalogue: rt-def-graded-representation-category-c-k. -/
theorem not_exists_hom_mulLeft_T :
    ¬ ∃ f : laurentRegular ⟶ laurentRegular,
      f.hom =
        LinearMap.mulLeft (AddMonoidAlgebra ℚ ℤ) (AddMonoidAlgebra.single (1 : ℤ) (1 : ℚ)) := by
  rintro ⟨f, hf⟩
  have h1 := f.map_grading 0 (1 : AddMonoidAlgebra ℚ ℤ)
    (SetLike.one_mem_graded (AddMonoidAlgebra.grade ℚ))
  rw [hf] at h1
  change AddMonoidAlgebra.single (1 : ℤ) (1 : ℚ) * 1 ∈ AddMonoidAlgebra.grade ℚ (0 : ℤ) at h1
  have h2 := (AddMonoidAlgebra.mem_grade_iff ℚ (0 : ℤ) _).1 h1
  simp only [mul_one, AddMonoidAlgebra.coeff_single, Finsupp.support_single _ one_ne_zero,
    Finset.singleton_subset_iff, Finset.mem_singleton] at h2
  all_goals omega

/-- Instance: multiplication by the degree-`0` element `2` is a morphism.
Catalogue: rt-def-graded-representation-category-c-k.
Catalogue: rt-def-z-graded-representation-category-c-k. -/
theorem exists_hom_mulLeft_two :
    ∃ f : laurentRegular ⟶ laurentRegular,
      f.hom = LinearMap.mulLeft (AddMonoidAlgebra ℚ ℤ) (AddMonoidAlgebra.single (0 : ℤ) (2 : ℚ)) :=
  ⟨⟨LinearMap.mulLeft (AddMonoidAlgebra ℚ ℤ) (AddMonoidAlgebra.single (0 : ℤ) (2 : ℚ)),
    fun i x hx => by
      have := SetLike.mul_mem_graded (A := AddMonoidAlgebra.grade ℚ)
        (AddMonoidAlgebra.single_mem_grade (0 : ℤ) (2 : ℚ)) hx
      rw [zero_add] at this
      exact this⟩, rfl⟩

/-- Example: multiplication by the degree-`0` element `2` on the regular graded module
`ℚ[T, T⁻¹]` (`laurentRegular`), as a morphism of graded modules. It is a nonzero, non-identity
`R`-linear map with `f(M_i) ⊆ M_i`.
Catalogue: rt-def-graded-representation-category-c-k. -/
noncomputable def laurentRegularMulTwo : GradedModuleCat.Hom laurentRegular laurentRegular where
  hom := LinearMap.mulLeft (AddMonoidAlgebra ℚ ℤ) (AddMonoidAlgebra.single (0 : ℤ) (2 : ℚ))
  map_grading i x hx := by
    have := SetLike.mul_mem_graded (A := AddMonoidAlgebra.grade ℚ)
      (AddMonoidAlgebra.single_mem_grade (0 : ℤ) (2 : ℚ)) hx
    rw [zero_add] at this
    exact this

/-- The zero graded module: `PUnit` with every piece `⊥`.
Catalogue: rt-def-graded-representation-category-c-k. -/
def GradedModuleCat.zero {ι k R : Type*} [DecidableEq ι] [AddMonoid ι] [CommRing k] [Ring R]
    [Algebra k R] (𝒜 : ι → Submodule k R) [GradedAlgebra 𝒜] : GradedModuleCat.{v} 𝒜 where
  carrier := PUnit
  grading := fun _ => ⊥
  decomposition :=
    { decompose' := fun _ => 0
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _ }
  gradedSMul := ⟨fun _ _ _ _ _ _ => (Submodule.mem_bot k).2 (Subsingleton.elim _ _)⟩

/-- Degenerate: the zero graded module is a zero object of the graded representation category.
Catalogue: rt-def-graded-representation-category-c-k. -/
theorem GradedModuleCat.isZero_zero {ι k R : Type*} [DecidableEq ι] [AddMonoid ι] [CommRing k]
    [Ring R] [Algebra k R] (𝒜 : ι → Submodule k R) [GradedAlgebra 𝒜] :
    IsZero (GradedModuleCat.zero.{v} 𝒜) := by
  have : Subsingleton (GradedModuleCat.zero.{v} 𝒜).carrier := inferInstanceAs (Subsingleton PUnit)
  exact ⟨fun N => ⟨⟨⟨⟨0, fun _ _ _ => zero_mem _⟩⟩, fun f => GradedModuleCat.hom_ext
      (LinearMap.ext fun x => by
        rw [Subsingleton.elim x 0, map_zero]; exact (map_zero _).symm)⟩⟩,
    fun N => ⟨⟨⟨⟨0, fun _ _ _ => zero_mem _⟩⟩, fun f => GradedModuleCat.hom_ext
      (LinearMap.ext fun _ => Subsingleton.elim _ _)⟩⟩⟩

/-- Characterisation: every object is generated over `R` by finitely many homogeneous elements.
Catalogue: rt-def-z-graded-representation-category-c-k. -/
theorem GradedModuleCat.exists_finset_homogeneous_span {ι k R : Type*} [DecidableEq ι]
    [AddMonoid ι] [CommRing k] [Ring R] [Algebra k R] {𝒜 : ι → Submodule k R} [GradedAlgebra 𝒜]
    (M : GradedModuleCat.{v} 𝒜) :
    ∃ s : Finset M.carrier, (∀ x ∈ s, ∃ i, x ∈ M.grading i) ∧
      Submodule.span R (s : Set M.carrier) = ⊤ := by
  classical
  obtain ⟨t, ht⟩ := Module.Finite.fg_top (R := R) (M := M.carrier)
  refine ⟨t.biUnion fun x => (DirectSum.decompose M.grading x).support.image
    fun i => (DirectSum.decompose M.grading x i : M.carrier), ?_, ?_⟩
  · intro y hy
    obtain ⟨x, -, hx⟩ := Finset.mem_biUnion.1 hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨i, (DirectSum.decompose M.grading x i).2⟩
  · rw [eq_top_iff, ← ht, Submodule.span_le]
    intro x hx
    rw [← DirectSum.sum_support_decompose M.grading x]
    exact Submodule.sum_mem _ fun i hi => Submodule.subset_span (Finset.mem_coe.2
      (Finset.mem_biUnion.2 ⟨x, hx, Finset.mem_image.2 ⟨i, hi, rfl⟩⟩))

/-- Characterisation (opposite grading): `op x` has degree `i` in `Rᵐᵒᵖ` iff `x` has degree `i`.
Catalogue: rt-def-z-graded-representation-category-c-k. -/
theorem GradedAlgebra.op_mem_opGrading_iff {ι k R : Type*} [CommRing k] [Ring R] [Algebra k R]
    (𝒜 : ι → Submodule k R) (i : ι) (x : R) :
    MulOpposite.op x ∈ GradedAlgebra.opGrading 𝒜 i ↔ x ∈ 𝒜 i :=
  ⟨fun h => by
    obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.1 h
    rwa [← MulOpposite.op_injective hyx], fun h => Submodule.mem_map.2 ⟨x, h, rfl⟩⟩

/-- Characterisation (opposite grading is multiplicative): in `ℚ[T, T⁻¹]ᵐᵒᵖ`,
`op T * op T² = op T³` has degree `1 + 2 = 3`.
Catalogue: rt-def-z-graded-representation-category-c-k. -/
theorem op_mul_mem_opGrading_laurent :
    MulOpposite.op (AddMonoidAlgebra.single (1 : ℤ) (1 : ℚ)) *
        MulOpposite.op (AddMonoidAlgebra.single (2 : ℤ) (1 : ℚ)) ∈
      GradedAlgebra.opGrading (AddMonoidAlgebra.grade ℚ : ℤ → Submodule ℚ (AddMonoidAlgebra ℚ ℤ))
        3 := by
  have h := SetLike.mul_mem_graded (A := GradedAlgebra.opGrading
      (AddMonoidAlgebra.grade ℚ : ℤ → Submodule ℚ (AddMonoidAlgebra ℚ ℤ)))
    ((GradedAlgebra.op_mem_opGrading_iff _ 1 _).2 (AddMonoidAlgebra.single_mem_grade (1 : ℤ) 1))
    ((GradedAlgebra.op_mem_opGrading_iff _ 2 _).2 (AddMonoidAlgebra.single_mem_grade (2 : ℤ) 1))
  simpa only [Int.reduceAdd] using h

/-- The congruence `ζ(0) ≡ ζ(1) mod 3` on `{0, 1}`.
Catalogue: rt-con-e-s-q-e-q-functions-w-ws0-satisfying-19-10. -/
def mod3 : Unit → Fin 2 × Fin 2 × ℤ := fun _ => (0, 1, 3)

/-- `(1, 4)` satisfies `ζ(0) ≡ ζ(1) mod 3` (though `1 ≠ 4`).
Catalogue: rt-con-e-s-q-e-q-functions-w-ws0-satisfying-19-10. -/
theorem congruence_mem_test : (![1, 4] : Fin 2 → ℤ) ∈ Subalgebra.congruence ℤ mod3 :=
  fun _ => Ideal.mem_span_singleton.2 ⟨-1, by simp [mod3]⟩

/-- Non-instance: `(0, 1)` does not satisfy `ζ(0) ≡ ζ(1) mod 3`.
Catalogue: rt-con-e-s-q-e-q-functions-w-ws0-satisfying-19-10. -/
theorem congruence_not_mem_test : (![0, 1] : Fin 2 → ℤ) ∉ Subalgebra.congruence ℤ mod3 := by
  intro h
  have := Ideal.mem_span_singleton.1 (h ())
  simp [mod3] at this

/-- Degenerate: with no congruences, `E^Q` is the whole function algebra.
Catalogue: rt-con-e-s-q-e-q-functions-w-ws0-satisfying-19-10. -/
theorem congruence_eq_top_of_isEmpty {R D ι : Type*} [CommRing R] [IsEmpty ι]
    (c : ι → D × D × R) : Subalgebra.congruence R c = ⊤ :=
  eq_top_iff.2 fun _ _ i => isEmptyElim i

section TiedGrading

namespace GradedTiedSanity

/-- `M` concentrated in the single degree `c`: `M` in degree `c`, `0` elsewhere.
Catalogue: rt-con-graded-algebra-poincar-polynomial. -/
def concentrated (M : Type) [AddCommGroup M] (c : ℤ) : ℤ → AddSubgroup M :=
  fun n => if n = c then ⊤ else ⊥

theorem concentrated_self (M : Type) [AddCommGroup M] (c : ℤ) : concentrated M c c = ⊤ :=
  if_pos rfl

theorem concentrated_ne (M : Type) [AddCommGroup M] {c n : ℤ} (h : n ≠ c) :
    concentrated M c n = ⊥ :=
  if_neg h

/-- The decomposition of `M` concentrated in degree `c`.
Catalogue: rt-con-graded-algebra-poincar-polynomial. -/
abbrev concentratedDecomposition (M : Type) [AddCommGroup M] (c : ℤ) :
    DirectSum.Decomposition (concentrated M c) :=
  DirectSum.Decomposition.ofAddHom (ℳ := concentrated M c)
    ((DirectSum.of (fun n : ℤ => ↥(concentrated M c n)) c).comp
      { toFun := fun x => ⟨x, (concentrated_self M c).symm ▸ AddSubgroup.mem_top x⟩
        map_zero' := rfl
        map_add' := fun _ _ => rfl })
    (by
      refine AddMonoidHom.ext fun x => ?_
      simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.coe_mk,
        ZeroHom.coe_mk, DirectSum.coeAddMonoidHom_of, AddMonoidHom.id_apply])
    (by
      refine DirectSum.addHom_ext fun n y => ?_
      obtain ⟨y, hy⟩ := y
      simp only [AddMonoidHom.coe_comp, Function.comp_apply, DirectSum.coeAddMonoidHom_of,
        AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.id_apply]
      by_cases hn : n = c
      · subst hn; rfl
      · rw [concentrated_ne M hn, AddSubgroup.mem_bot] at hy
        subst hy
        exact (map_zero (DirectSum.of (fun n : ℤ => ↥(concentrated M c n)) c)).trans
          (map_zero (DirectSum.of (fun n : ℤ => ↥(concentrated M c n)) n)).symm)

/-- `ℚ` concentrated in degree `0` is a graded ring.
Catalogue: rt-con-graded-algebra-poincar-polynomial. -/
instance gradedMonoid : SetLike.GradedMonoid (concentrated ℚ 0) where
  one_mem := (concentrated_self ℚ 0).symm ▸ AddSubgroup.mem_top 1
  mul_mem := fun i j a b ha hb => by
    by_cases hi : i = 0
    · by_cases hj : j = 0
      · subst hi hj; exact (concentrated_self ℚ 0).symm ▸ AddSubgroup.mem_top _
      · rw [concentrated_ne ℚ hj, AddSubgroup.mem_bot] at hb
        rw [hb, mul_zero]
        exact zero_mem _
    · rw [concentrated_ne ℚ hi, AddSubgroup.mem_bot] at ha
      rw [ha, zero_mul]
      exact zero_mem _

/-- `ℚ` concentrated in degree `0` is a graded ring.
Catalogue: rt-con-graded-algebra-poincar-polynomial. -/
instance gradedRing : GradedRing (concentrated ℚ 0) :=
  { gradedMonoid, concentratedDecomposition ℚ 0 with }

/-- The identity shift by `ℤ` on `ℚ`-vector spaces.
Catalogue: rt-con-graded-algebra-poincar-polynomial. -/
instance shift : HasShift (ModuleCat.{0} ℚ) ℤ :=
  hasShiftMk _ ℤ
    { F := fun _ => 𝟭 _
      zero := Iso.refl _
      add := fun _ _ => Iso.refl _
      assoc_hom_app := fun _ _ _ _ => by cat_disch
      zero_add_hom_app := fun _ _ => by cat_disch
      add_zero_hom_app := fun _ _ => by cat_disch }

/-- The identity shift is additive.
Catalogue: rt-con-graded-algebra-poincar-polynomial. -/
instance shift_additive (n : ℤ) : (shiftFunctor (ModuleCat.{0} ℚ) n).Additive :=
  inferInstanceAs (𝟭 (ModuleCat.{0} ℚ)).Additive

/-- The identity shift is `ℚ`-linear.
Catalogue: rt-con-graded-algebra-poincar-polynomial. -/
instance shift_linear (n : ℤ) : (shiftFunctor (ModuleCat.{0} ℚ) n).Linear ℚ :=
  inferInstanceAs ((𝟭 (ModuleCat.{0} ℚ)).Linear ℚ)

/-- The inhabitant: `ℚ`-vector spaces with the identity shift by `Y = ℤ`, one object `ℚ`,
`S = k = ℚ` graded in degree `0`, and the graded Hom `Hom(ℚ, ℚ⟦τ⟧) = ℚ` placed in `ℤ`-degree `τ`: every
`Y`-degree `τ` carries a nonzero piece, in `ℤ`-degree `τ`.
Catalogue: rt-con-graded-algebra-poincar-polynomial. -/
noncomputable def tiedInhabitant : Linear.GradedBlockAlgebra.HomGrading ℤ ℚ ℚ
    (fun _ : Unit => ModuleCat.of ℚ ℚ) (concentrated ℚ 0) where
  piece τ := concentrated _ τ
  decomposition τ := concentratedDecomposition
    (ShiftedHom (⨁ fun _ : Unit => ModuleCat.of ℚ ℚ) (⨁ fun _ : Unit => ModuleCat.of ℚ ℚ) τ) τ
  one_mem := by simp only [concentrated_self, AddSubgroup.mem_top]
  proj_mem _ := by simp only [concentrated_self, AddSubgroup.mem_top]
  comp_mem := by
    intro a b m n x y hx hy
    by_cases hm : m = a
    · by_cases hn : n = b
      · subst hm hn; simp only [concentrated_self, AddSubgroup.mem_top]
      · rw [concentrated_ne _ hn, AddSubgroup.mem_bot] at hy
        rw [hy]
        simp only [ShiftedHom.comp_zero]
        exact zero_mem _
    · rw [concentrated_ne _ hm, AddSubgroup.mem_bot] at hx
      rw [hx]
      simp only [ShiftedHom.zero_comp]
      exact zero_mem _
  smul_mem := by
    intro j n τ s x hs hx
    by_cases hj : j = 0
    · subst hj
      rw [zero_add]
      by_cases hn : n = τ
      · subst hn; simp only [concentrated_self, AddSubgroup.mem_top]
      · rw [concentrated_ne _ hn, AddSubgroup.mem_bot] at hx ⊢
        rw [hx, smul_zero]
    · rw [concentrated_ne ℚ hj, AddSubgroup.mem_bot] at hs
      rw [hs, zero_smul]
      exact zero_mem _
  algebraMap_eq_zero := by
    intro j s hj hs
    rw [concentrated_ne ℚ hj, AddSubgroup.mem_bot] at hs
    rw [hs, map_zero]

/-- `𝟙` of `⊕ Q`, one object `ℚ`, is not zero.
Catalogue: rt-con-graded-algebra-poincar-polynomial. -/
theorem id_biprod_ne_zero :
    𝟙 (⨁ fun _ : Unit => ModuleCat.of ℚ ℚ) ≠ 0 := by
  intro h
  have h1 := congrArg (fun f => biproduct.ι (fun _ : Unit => ModuleCat.of ℚ ℚ) () ≫ f ≫
    biproduct.π (fun _ : Unit => ModuleCat.of ℚ ℚ) ()) h
  simp only [Category.id_comp, biproduct.ι_π_self, Limits.zero_comp, Limits.comp_zero] at h1
  have h2 := congrArg (fun f => f.hom (1 : ℚ)) h1
  simp only [ModuleCat.hom_id, LinearMap.id_apply, ModuleCat.hom_zero, LinearMap.zero_apply] at h2
  exact one_ne_zero h2

/-- Composition adds degrees, for any name of the target degree.
Catalogue: rt-con-graded-algebra-poincar-polynomial. -/
theorem comp_mem_of_eq {C : Type u} [Category.{v} C] [Preadditive C] {Y : Type v}
    [AddCommGroup Y] [DecidableEq Y] [HasShift C Y] [∀ a : Y, (shiftFunctor C a).Additive]
    {S k : Type*} [CommRing S] [CommRing k] [Algebra S k] [Linear S C]
    [∀ a : Y, (shiftFunctor C a).Linear S] [HasFiniteBiproducts C] {ι : Type*} [Finite ι]
    {Q : ι → C} {σ : Type*} [SetLike σ S] [AddSubgroupClass σ S] {𝒮 : ℤ → σ} [GradedRing 𝒮]
    (G : Linear.GradedBlockAlgebra.HomGrading Y S k Q 𝒮) {a b c : Y} (h : b + a = c)
    {m n p : ℤ} (hp : m + n = p) {x : ShiftedHom (⨁ Q) (⨁ Q) a} {y : ShiftedHom (⨁ Q) (⨁ Q) b}
    (hx : x ∈ G.piece a m) (hy : y ∈ G.piece b n) : x.comp y h ∈ G.piece c p := by
  subst hp
  obtain rfl : c = a + b := h.symm.trans (add_comm b a)
  exact G.comp_mem hx hy

/-- The two-object term: `ℚ`-vector spaces with the identity shift by `Y = ℤ`, two objects `ℚ`,
`S = k = ℚ` graded in degree `0`, and `Hom(ℚ², ℚ²⟦τ⟧)` placed in `ℤ`-degree `τ`.
Catalogue: rt-con-graded-algebra-poincar-polynomial. -/
noncomputable def tiedInhabitantTwo : Linear.GradedBlockAlgebra.HomGrading ℤ ℚ ℚ
    (fun _ : Bool => ModuleCat.of ℚ ℚ) (concentrated ℚ 0) where
  piece τ := concentrated _ τ
  decomposition τ := concentratedDecomposition
    (ShiftedHom (⨁ fun _ : Bool => ModuleCat.of ℚ ℚ) (⨁ fun _ : Bool => ModuleCat.of ℚ ℚ) τ) τ
  one_mem := by simp only [concentrated_self, AddSubgroup.mem_top]
  proj_mem _ := by simp only [concentrated_self, AddSubgroup.mem_top]
  comp_mem := by
    intro a b m n x y hx hy
    by_cases hm : m = a
    · by_cases hn : n = b
      · subst hm hn; simp only [concentrated_self, AddSubgroup.mem_top]
      · rw [concentrated_ne _ hn, AddSubgroup.mem_bot] at hy
        rw [hy]
        simp only [ShiftedHom.comp_zero]
        exact zero_mem _
    · rw [concentrated_ne _ hm, AddSubgroup.mem_bot] at hx
      rw [hx]
      simp only [ShiftedHom.zero_comp]
      exact zero_mem _
  smul_mem := by
    intro j n τ s x hs hx
    by_cases hj : j = 0
    · subst hj
      rw [zero_add]
      by_cases hn : n = τ
      · subst hn; simp only [concentrated_self, AddSubgroup.mem_top]
      · rw [concentrated_ne _ hn, AddSubgroup.mem_bot] at hx ⊢
        rw [hx, smul_zero]
    · rw [concentrated_ne ℚ hj, AddSubgroup.mem_bot] at hs
      rw [hs, zero_smul]
      exact zero_mem _
  algebraMap_eq_zero := by
    intro j s hj hs
    rw [concentrated_ne ℚ hj, AddSubgroup.mem_bot] at hs
    rw [hs, map_zero]

end GradedTiedSanity

/-- Nondegenerate: in the inhabitant the piece of `A` in degree `(1, 1)` (positive `ℤ`-degree) is
not zero: it holds `1 ⊗ 𝟙`, `𝟙 : ⊕ Q ⟶ (⊕ Q)⟦1⟧ = ⊕ Q`.
Catalogue: rt-con-graded-algebra-poincar-polynomial. -/
theorem tiedInhabitant_tiedGrading_one_one_ne_bot :
    Linear.GradedBlockAlgebra.tiedGrading ℤ ℚ ℚ (fun _ : Unit => ModuleCat.of ℚ ℚ)
      (GradedTiedSanity.concentrated ℚ 0) GradedTiedSanity.tiedInhabitant (1, 1) ≠ ⊥ := by
  intro h
  have hmem : (1 : ℚ) ⊗ₜ[ℚ] DirectSum.of (fun τ : ℤ => ShiftedHom
      (⨁ fun _ : Unit => ModuleCat.of ℚ ℚ) (⨁ fun _ : Unit => ModuleCat.of ℚ ℚ) τ) 1
        (𝟙 (⨁ fun _ : Unit => ModuleCat.of ℚ ℚ)) ∈
      Linear.GradedBlockAlgebra.tiedGrading ℤ ℚ ℚ (fun _ : Unit => ModuleCat.of ℚ ℚ)
        (GradedTiedSanity.concentrated ℚ 0) GradedTiedSanity.tiedInhabitant (1, 1) :=
    Submodule.mem_map_of_mem (Submodule.subset_span (Set.mem_image_of_mem _ (by
      show (𝟙 (⨁ fun _ : Unit => ModuleCat.of ℚ ℚ) : ShiftedHom _ _ (1 : ℤ)) ∈
        GradedTiedSanity.concentrated _ 1 1
      simp only [GradedTiedSanity.concentrated_self, AddSubgroup.mem_top])))
  rw [h, Submodule.mem_bot] at hmem
  have h2 := congrArg (fun z => (TensorProduct.lid ℚ _ z) 1) hmem
  simp only [TensorProduct.lid_tmul, one_smul, DirectSum.of_eq_same, map_zero,
    DirectSum.zero_apply] at h2
  exact GradedTiedSanity.id_biprod_ne_zero h2

/-- Test (the tie makes a grading): for every tied grading of the graded Hom, the pieces
`A_{(τ, n)}` of `A` are independent. A free family `𝓗 = ⊤` puts the same nonzero subspace in the
degrees `(0, 0)` and `(0, 1)`.
Catalogue: rt-con-graded-algebra-poincar-polynomial. -/
theorem tiedGrading_iSupIndep :
    ∀ (C : Type 1) [Category.{0} C] [Preadditive C] (Y : Type) [AddCommGroup Y] [DecidableEq Y]
      [HasShift C Y] [∀ a : Y, (shiftFunctor C a).Additive] (S k : Type) [CommRing S]
      [CommRing k] [Algebra S k] [Linear S C] [∀ a : Y, (shiftFunctor C a).Linear S]
      [HasFiniteBiproducts C] (ι : Type) [Finite ι] (Q : ι → C) (σ : Type) [SetLike σ S]
      [AddSubgroupClass σ S] (𝒮 : ℤ → σ) [GradedRing 𝒮]
      (G : Linear.GradedBlockAlgebra.HomGrading Y S k Q 𝒮),
      iSupIndep (Linear.GradedBlockAlgebra.tiedGrading Y S k Q 𝒮 G) := by
  intro C _ _ Y _ _ _ _ S k _ _ _ _ _ _ ι _ Q σ _ _ 𝒮 _ G
  exact (DirectSum.Decomposition.isInternal
    (Linear.GradedBlockAlgebra.tiedGrading Y S k Q 𝒮 G)).submodule_iSupIndep

/-- Characterisation: the tied grading is the pieces of its own family `G.piece`.
Catalogue: rt-con-graded-algebra-poincar-polynomial. -/
theorem tiedGrading_eq_grading {C : Type u} [Category.{v} C] [Preadditive C] (Y : Type v)
    [AddCommGroup Y] [DecidableEq Y] [HasShift C Y] [∀ a : Y, (shiftFunctor C a).Additive]
    (S k : Type*) [CommRing S] [CommRing k] [Algebra S k] [Linear S C]
    [∀ a : Y, (shiftFunctor C a).Linear S] [HasFiniteBiproducts C] {ι : Type*} [Finite ι]
    (Q : ι → C) {σ : Type*} [SetLike σ S] [AddSubgroupClass σ S] (𝒮 : ℤ → σ) [GradedRing 𝒮]
    (G : Linear.GradedBlockAlgebra.HomGrading Y S k Q 𝒮) :
    Linear.GradedBlockAlgebra.tiedGrading Y S k Q 𝒮 G =
      Linear.GradedBlockAlgebra.grading Y S k Q G.piece :=
  rfl

/-- Characterisation: `P(A,t)` of a tied grading is the matrix of its family `G.piece`.
Catalogue: rt-con-graded-algebra-poincar-polynomial. -/
theorem tiedPoincareMatrix_eq_poincareMatrix {C : Type u} [Category.{v} C] [Preadditive C]
    (Y : Type v) [AddCommGroup Y] [DecidableEq Y] [HasShift C Y]
    [∀ a : Y, (shiftFunctor C a).Additive] (S k : Type*) [CommRing S] [Field k] [Algebra S k]
    [Linear S C] [∀ a : Y, (shiftFunctor C a).Linear S] [HasFiniteBiproducts C] {ι : Type*}
    [Finite ι] (Q : ι → C) {σ : Type*} [SetLike σ S] [AddSubgroupClass σ S] (𝒮 : ℤ → σ)
    [GradedRing 𝒮] (G : Linear.GradedBlockAlgebra.HomGrading Y S k Q 𝒮) :
    Linear.GradedBlockAlgebra.tiedPoincareMatrix Y S k Q 𝒮 G =
      Linear.GradedBlockAlgebra.poincareMatrix Y S k Q G.piece :=
  rfl

/-- If the `λμ` block of `A`, for a tied grading, is concentrated in one degree
`(τ₀, n₀)` of dimension `r`, then `P(A,t)_{λμ} = r · t^{n₀}`.
Catalogue: rt-con-graded-algebra-poincar-polynomial. -/
theorem tiedPoincareMatrix_concentrated {C : Type u} [Category.{v} C] [Preadditive C]
    (Y : Type v) [AddCommGroup Y] [DecidableEq Y] [HasShift C Y]
    [∀ a : Y, (shiftFunctor C a).Additive] (S k : Type*) [CommRing S] [Field k] [Algebra S k]
    [Linear S C] [∀ a : Y, (shiftFunctor C a).Linear S] [HasFiniteBiproducts C] {ι : Type*}
    [Finite ι] (Q : ι → C) {σ : Type*} [SetLike σ S] [AddSubgroupClass σ S] (𝒮 : ℤ → σ)
    [GradedRing 𝒮] (G : Linear.GradedBlockAlgebra.HomGrading Y S k Q 𝒮) (i j : ι)
    (V : ∀ d : Y × ℤ, Submodule k (k ⊗[S] (Q i ⟶ (Q j)⟦d.1⟧)))
    (hV : ∀ d : Y × ℤ, V d = Linear.homBaseChangeGrading S k (fun n => (G.piece d.1 n).comap
      (AddMonoidHom.mk' (fun g : Q i ⟶ (Q j)⟦d.1⟧ =>
        (biproduct.π Q i ≫ g ≫ (biproduct.ι Q j)⟦d.1⟧' : ShiftedHom (⨁ Q) (⨁ Q) d.1))
        fun g g' => by rw [Preadditive.add_comp, Preadditive.comp_add])) d.2)
    (τ₀ : Y) (n₀ : ℤ) (hconc : ∀ d ≠ (τ₀, n₀), V d = ⊥) (r : ℕ)
    (hr : Module.finrank k (V (τ₀, n₀)) = r) :
    Linear.GradedBlockAlgebra.tiedPoincareMatrix Y S k Q 𝒮 G i j =
      (r : LaurentPolynomial ℤ) * LaurentPolynomial.T n₀ :=
  gradedBlockAlgebra_poincareMatrix_concentrated S k Y Q G.piece i j V hV τ₀ n₀ hconc r hr

/-- Dictionary (`τ ↦ -τ`): the source's degree-`τ` piece `Hom(P[τ], P)` (its `[τ]` is `⟦τ⟧`) is in
bijection with the degree-`-τ` piece `Hom(P, P⟦-τ⟧)` of `E(P)`, by `f ↦ η_P ≫ f⟦-τ⟧'` with
`η : 𝟭 ≅ ⟦τ⟧ ⋙ ⟦-τ⟧`.
Catalogue: rt-con-graded-algebra-poincar-polynomial. -/
theorem gradedEndOp_sourceDegree_bijective {C : Type u} [Category.{v} C] {Y : Type v}
    [AddCommGroup Y] [HasShift C Y] (P : C) (τ : Y) :
    Function.Bijective (fun f : P⟦τ⟧ ⟶ P =>
      ((shiftFunctorCompIsoId C τ (-τ) (add_neg_cancel τ)).inv.app P ≫ f⟦-τ⟧' :
        ShiftedHom P P (-τ))) := by
  have h : ∀ f : P⟦τ⟧ ⟶ P, (shiftEquiv C τ).toAdjunction.homEquiv P P f =
      (shiftFunctorCompIsoId C τ (-τ) (add_neg_cancel τ)).inv.app P ≫ f⟦-τ⟧' := fun f =>
    Adjunction.homEquiv_unit _ _ _ _
  exact funext h ▸ ((shiftEquiv C τ).toAdjunction.homEquiv P P).bijective

/-- Nondegenerate, two objects: in `GradedTiedSanity.tiedInhabitantTwo` the block from the first
object to the second has a nonzero element in degree `(1, 1)`: `𝟙 ℚ`.
Catalogue: rt-con-graded-algebra-poincar-polynomial. -/
theorem tiedInhabitantTwo_block_one_one_ne_bot :
    (GradedTiedSanity.tiedInhabitantTwo.piece 1 1).comap
      (AddMonoidHom.mk' (fun g : (fun _ : Bool => ModuleCat.of ℚ ℚ) false ⟶
          ((fun _ : Bool => ModuleCat.of ℚ ℚ) true)⟦(1 : ℤ)⟧ =>
        (biproduct.π (fun _ : Bool => ModuleCat.of ℚ ℚ) false ≫ g ≫
          (biproduct.ι (fun _ : Bool => ModuleCat.of ℚ ℚ) true)⟦(1 : ℤ)⟧' :
            ShiftedHom (⨁ fun _ : Bool => ModuleCat.of ℚ ℚ) (⨁ fun _ : Bool => ModuleCat.of ℚ ℚ)
              (1 : ℤ)))
        fun g g' => by rw [Preadditive.add_comp, Preadditive.comp_add]) ≠ ⊥ := by
  intro h
  have hmem : (𝟙 (ModuleCat.of ℚ ℚ) : (fun _ : Bool => ModuleCat.of ℚ ℚ) false ⟶
      ((fun _ : Bool => ModuleCat.of ℚ ℚ) true)⟦(1 : ℤ)⟧) ∈
      (GradedTiedSanity.tiedInhabitantTwo.piece 1 1).comap
      (AddMonoidHom.mk' (fun g : (fun _ : Bool => ModuleCat.of ℚ ℚ) false ⟶
          ((fun _ : Bool => ModuleCat.of ℚ ℚ) true)⟦(1 : ℤ)⟧ =>
        (biproduct.π (fun _ : Bool => ModuleCat.of ℚ ℚ) false ≫ g ≫
          (biproduct.ι (fun _ : Bool => ModuleCat.of ℚ ℚ) true)⟦(1 : ℤ)⟧' :
            ShiftedHom (⨁ fun _ : Bool => ModuleCat.of ℚ ℚ) (⨁ fun _ : Bool => ModuleCat.of ℚ ℚ)
              (1 : ℤ)))
        fun g g' => by rw [Preadditive.add_comp, Preadditive.comp_add]) := by
    show _ ∈ GradedTiedSanity.concentrated _ 1 1
    simp only [GradedTiedSanity.concentrated_self, AddSubgroup.mem_top]
  rw [h, AddSubgroup.mem_bot] at hmem
  have h2 := congrArg (fun f => f.hom (1 : ℚ)) hmem
  simp only [ModuleCat.hom_id, LinearMap.id_apply, ModuleCat.hom_zero, LinearMap.zero_apply] at h2
  exact one_ne_zero h2

/-- Test (the projections are homogeneous): for every tied grading, every block
`Hom(Q i, (Q j)⟦τ⟧)` is the sum of its pieces, the `g` with `π_i ≫ g ≫ (ι_j)⟦τ⟧'` of degree `n`.
Catalogue: rt-con-graded-algebra-poincar-polynomial. -/
theorem tiedGrading_block_iSup_eq_top :
    ∀ (C : Type 1) [Category.{0} C] [Preadditive C] (Y : Type) [AddCommGroup Y] [DecidableEq Y]
      [HasShift C Y] [∀ a : Y, (shiftFunctor C a).Additive] (S k : Type) [CommRing S]
      [CommRing k] [Algebra S k] [Linear S C] [∀ a : Y, (shiftFunctor C a).Linear S]
      [HasFiniteBiproducts C] (ι : Type) [Finite ι] (Q : ι → C) (σ : Type) [SetLike σ S]
      [AddSubgroupClass σ S] (𝒮 : ℤ → σ) [GradedRing 𝒮]
      (G : Linear.GradedBlockAlgebra.HomGrading Y S k Q 𝒮) (i j : ι) (τ : Y),
      ⨆ n : ℤ, (G.piece τ n).comap (AddMonoidHom.mk' (fun g : Q i ⟶ (Q j)⟦τ⟧ =>
        (biproduct.π Q i ≫ g ≫ (biproduct.ι Q j)⟦τ⟧' : ShiftedHom (⨁ Q) (⨁ Q) τ))
        fun g g' => by rw [Preadditive.add_comp, Preadditive.comp_add]) = ⊤ := by
  intro C _ _ Y _ _ _ _ S k _ _ _ _ _ _ ι _ Q σ _ _ 𝒮 _ G i j τ
  classical
  let _ : ∀ τ : Y, DirectSum.Decomposition (G.piece τ) := G.decomposition
  rw [eq_top_iff]
  rintro g -
  have hg : g = biproduct.ι Q i ≫ (biproduct.π Q i ≫ g ≫ (biproduct.ι Q j)⟦τ⟧') ≫
      (biproduct.π Q j)⟦τ⟧' := by
    simp only [Category.assoc, biproduct.ι_π_self_assoc, ← Functor.map_comp, biproduct.ι_π_self]
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
  rw [hg, ← DirectSum.sum_support_decompose (G.piece τ)
    (biproduct.π Q i ≫ g ≫ (biproduct.ι Q j)⟦τ⟧' : ShiftedHom (⨁ Q) (⨁ Q) τ),
    Preadditive.sum_comp, Preadditive.comp_sum]
  refine AddSubgroup.sum_mem _ fun n _ => AddSubgroup.mem_iSup_of_mem n ?_
  generalize hx : ((DirectSum.decompose (G.piece τ)
    (biproduct.π Q i ≫ g ≫ (biproduct.ι Q j)⟦τ⟧' : ShiftedHom (⨁ Q) (⨁ Q) τ) n :
      ShiftedHom (⨁ Q) (⨁ Q) τ)) = x
  have hxn : x ∈ G.piece τ n := hx ▸ (DirectSum.decompose (G.piece τ) _ n).2
  have h1 := GradedTiedSanity.comp_mem_of_eq G (add_zero τ) (zero_add n) (G.proj_mem i) hxn
  rw [ShiftedHom.mk₀_comp] at h1
  have h2 := GradedTiedSanity.comp_mem_of_eq G (zero_add τ) (add_zero n) h1 (G.proj_mem j)
  rw [ShiftedHom.comp_mk₀] at h2
  change biproduct.π Q i ≫ (biproduct.ι Q i ≫ x ≫ (biproduct.π Q j)⟦τ⟧') ≫
    (biproduct.ι Q j)⟦τ⟧' ∈ G.piece τ n
  simpa only [Functor.map_comp, Category.assoc] using h2

/-- Test (the blocks are graded): for every tied grading, the pieces of every block
`Hom(Q i, (Q j)⟦τ⟧)`, the `g` with `π_i ≫ g ≫ (ι_j)⟦τ⟧'` of degree `n`, are independent.
Catalogue: rt-con-graded-algebra-poincar-polynomial. -/
theorem tiedGrading_block_iSupIndep :
    ∀ (C : Type 1) [Category.{0} C] [Preadditive C] (Y : Type) [AddCommGroup Y] [DecidableEq Y]
      [HasShift C Y] [∀ a : Y, (shiftFunctor C a).Additive] (S k : Type) [CommRing S]
      [CommRing k] [Algebra S k] [Linear S C] [∀ a : Y, (shiftFunctor C a).Linear S]
      [HasFiniteBiproducts C] (ι : Type) [Finite ι] (Q : ι → C) (σ : Type) [SetLike σ S]
      [AddSubgroupClass σ S] (𝒮 : ℤ → σ) [GradedRing 𝒮]
      (G : Linear.GradedBlockAlgebra.HomGrading Y S k Q 𝒮) (i j : ι) (τ : Y),
      iSupIndep fun n : ℤ => (G.piece τ n).comap (AddMonoidHom.mk' (fun g : Q i ⟶ (Q j)⟦τ⟧ =>
        (biproduct.π Q i ≫ g ≫ (biproduct.ι Q j)⟦τ⟧' : ShiftedHom (⨁ Q) (⨁ Q) τ))
        fun g g' => by rw [Preadditive.add_comp, Preadditive.comp_add]) := by
  intro C _ _ Y _ _ _ _ S k _ _ _ _ _ _ ι _ Q σ _ _ 𝒮 _ G i j τ
  classical
  let _ : ∀ τ : Y, DirectSum.Decomposition (G.piece τ) := G.decomposition
  have hind := (DirectSum.Decomposition.isInternal (G.piece τ)).addSubgroup_iSupIndep
  rw [iSupIndep_def] at hind ⊢
  intro n
  rw [AddSubgroup.disjoint_def]
  intro g h1 h2
  have h2' := (iSup₂_le fun m hm => AddSubgroup.comap_mono (le_iSup₂ (f := fun m (_ : m ≠ n) =>
    G.piece τ m) m hm)) h2
  have h0 := AddSubgroup.disjoint_def.1 (hind n) h1 h2'
  change biproduct.π Q i ≫ g ≫ (biproduct.ι Q j)⟦τ⟧' = 0 at h0
  have hg : g = biproduct.ι Q i ≫ (biproduct.π Q i ≫ g ≫ (biproduct.ι Q j)⟦τ⟧') ≫
      (biproduct.π Q j)⟦τ⟧' := by
    simp only [Category.assoc, biproduct.ι_π_self_assoc, ← Functor.map_comp, biproduct.ι_π_self]
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
  rw [hg, h0, Limits.zero_comp, Limits.comp_zero]

/-- Near miss (the projections): on `ℚ`-spaces with the identity shift by `ℤ`, two objects `ℚ`, the
grading of `End(ℚ²)` by `d(b) - d(a)` on the block from `a` to `b`, conjugated by `𝟙 + N` (`N` maps
the first summand onto the second), decomposes each graded Hom, puts `𝟙` in degree `(0, 0)`, adds
degrees under composition and is stable under `S = ℚ` in degree `0`; but the projection onto the
first summand does not have degree `(0, 0)`.
Catalogue: rt-con-graded-algebra-poincar-polynomial. -/
theorem homGrading_projMem_nearMiss :
    ∃ piece : ∀ τ : ℤ, ℤ → AddSubgroup
        (ShiftedHom (⨁ fun _ : Bool => ModuleCat.of ℚ ℚ) (⨁ fun _ : Bool => ModuleCat.of ℚ ℚ) τ),
      (∀ τ : ℤ, Nonempty (DirectSum.Decomposition (piece τ))) ∧
      ShiftedHom.mk₀ 0 rfl (𝟙 (⨁ fun _ : Bool => ModuleCat.of ℚ ℚ)) ∈ piece 0 0 ∧
      (∀ {a b : ℤ} {m n : ℤ}
        {x : ShiftedHom (⨁ fun _ : Bool => ModuleCat.of ℚ ℚ)
          (⨁ fun _ : Bool => ModuleCat.of ℚ ℚ) a}
        {y : ShiftedHom (⨁ fun _ : Bool => ModuleCat.of ℚ ℚ)
          (⨁ fun _ : Bool => ModuleCat.of ℚ ℚ) b},
        x ∈ piece a m → y ∈ piece b n → x.comp y (add_comm b a) ∈ piece (a + b) (m + n)) ∧
      (∀ {j n τ : ℤ} {s : ℚ}
        {x : ShiftedHom (⨁ fun _ : Bool => ModuleCat.of ℚ ℚ)
          (⨁ fun _ : Bool => ModuleCat.of ℚ ℚ) τ},
        s ∈ GradedTiedSanity.concentrated ℚ 0 j → x ∈ piece τ n → s • x ∈ piece τ (j + n)) ∧
      ¬ ∀ i : Bool, ShiftedHom.mk₀ 0 rfl (biproduct.π (fun _ : Bool => ModuleCat.of ℚ ℚ) i ≫
        biproduct.ι (fun _ : Bool => ModuleCat.of ℚ ℚ) i) ∈ piece 0 0 := by
  let Q : Bool → ModuleCat.{0} ℚ :=
    fun _ => ModuleCat.of ℚ ℚ
  have ιπ_ne : ∀ {a b : Bool}, a ≠ b → biproduct.ι Q a ≫ biproduct.π Q b = 0 :=
    fun hab => biproduct.ι_π_ne Q hab
  have ιπ_ne_assoc : ∀ {a b : Bool}, a ≠ b → ∀ {Z : ModuleCat.{0} ℚ}
      (f : Q b ⟶ Z), biproduct.ι Q a ≫ biproduct.π Q b ≫ f = 0 := by
    intro a b hab Z f
    rw [← Category.assoc, ιπ_ne hab, Limits.zero_comp]
  obtain ⟨N, hN⟩ : ∃ N : (⨁ Q) ⟶ ⨁ Q, N = biproduct.π Q false ≫ biproduct.ι Q true := ⟨_, rfl⟩
  have NN : N ≫ N = 0 := by
    rw [hN, Category.assoc, ιπ_ne_assoc (by decide), Limits.comp_zero]
  obtain ⟨U, hUh, hUi⟩ : ∃ U : (⨁ Q) ≅ ⨁ Q, U.hom = 𝟙 _ + N ∧ U.inv = 𝟙 _ - N :=
    ⟨{ hom := 𝟙 _ + N
       inv := 𝟙 _ - N
       hom_inv_id := by
        rw [Preadditive.add_comp, Preadditive.comp_sub, Preadditive.comp_sub, NN, Category.id_comp,
          Category.comp_id, Category.id_comp]
        abel
       inv_hom_id := by
        rw [Preadditive.sub_comp, Preadditive.comp_add, Preadditive.comp_add, NN, Category.id_comp,
          Category.comp_id, Category.id_comp]
        abel }, rfl, rfl⟩
  obtain ⟨deg, hdf, hdt⟩ : ∃ deg : Bool → ℤ, deg false = 0 ∧ deg true = 1 :=
    ⟨fun b => if b then 1 else 0, rfl, rfl⟩
  let P : ℤ → Submodule ℚ ((⨁ Q) ⟶ ⨁ Q) := fun n =>
    { carrier := {x | ∀ a b : Bool, deg b - deg a ≠ n →
        biproduct.ι Q a ≫ U.hom ≫ x ≫ U.inv ≫ biproduct.π Q b = 0}
      add_mem' := fun {x y} hx hy a b hab => by
        rw [Preadditive.add_comp, Preadditive.comp_add, Preadditive.comp_add, hx a b hab,
          hy a b hab, add_zero]
      zero_mem' := fun a b _ => by rw [Limits.zero_comp, Limits.comp_zero, Limits.comp_zero]
      smul_mem' := fun s x hx a b hab => by
        rw [Linear.smul_comp, Linear.comp_smul, Linear.comp_smul, hx a b hab, smul_zero] }
  have recon : ∀ y : (⨁ Q) ⟶ ⨁ Q, (∑ p : Bool × Bool,
      biproduct.π Q p.1 ≫ (biproduct.ι Q p.1 ≫ y ≫ biproduct.π Q p.2) ≫ biproduct.ι Q p.2) = y := by
    intro y
    refine biproduct.hom_ext' _ _ fun a => biproduct.hom_ext _ _ fun b => ?_
    cases a <;> cases b <;>
    simp only [Category.assoc, Fintype.sum_prod_type, Fintype.univ_bool, Finset.mem_singleton,
      Bool.true_eq_false, Bool.false_eq_true, not_false_eq_true, Finset.sum_insert,
      Finset.sum_singleton, Preadditive.comp_add, Preadditive.add_comp, bicone_ι_π_self_assoc,
      bicone_ι_π_self, ne_eq, ιπ_ne_assoc, ιπ_ne, add_zero, zero_add, Category.comp_id,
      Limits.comp_zero]
  have conj_inv : ∀ x : (⨁ Q) ⟶ ⨁ Q, U.inv ≫ (U.hom ≫ x ≫ U.inv) ≫ U.hom = x := fun x => by
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  have term_mem : ∀ (a b : Bool) (g : Q a ⟶ Q b),
      U.inv ≫ biproduct.π Q a ≫ g ≫ biproduct.ι Q b ≫ U.hom ∈ P (deg b - deg a) := by
    intro a b g a' b' hne
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    by_cases ha : a' = a
    · subst ha
      have hb : b ≠ b' := fun hb => hne (by rw [hb])
      rw [biproduct.ι_π_self_assoc, ιπ_ne hb, Limits.comp_zero]
    · rw [ιπ_ne_assoc ha]
  have span : ∀ x : (⨁ Q) ⟶ ⨁ Q, x = ∑ p : Bool × Bool, U.inv ≫ biproduct.π Q p.1 ≫
      (biproduct.ι Q p.1 ≫ (U.hom ≫ x ≫ U.inv) ≫ biproduct.π Q p.2) ≫
        biproduct.ι Q p.2 ≫ U.hom := by
    intro x
    conv_lhs => rw [← conj_inv x, ← recon (U.hom ≫ x ≫ U.inv)]
    rw [Preadditive.sum_comp, Preadditive.comp_sum]
    simp only [Category.assoc]
  have hP_indep : iSupIndep P := by
    rw [iSupIndep_def]
    intro n
    rw [Submodule.disjoint_def]
    intro x hx hx'
    have hall : ∀ a b : Bool,
        biproduct.ι Q a ≫ (U.hom ≫ x ≫ U.inv) ≫ biproduct.π Q b = 0 := by
      intro a b
      simp only [Category.assoc]
      by_cases hab : deg b - deg a = n
      · let K : Submodule ℚ ((⨁ Q) ⟶ ⨁ Q) :=
          { carrier := {y | biproduct.ι Q a ≫ U.hom ≫ y ≫ U.inv ≫ biproduct.π Q b = 0}
            add_mem' := fun {x y} hx hy => by
              change _ = _ at hx hy ⊢
              rw [Preadditive.add_comp, Preadditive.comp_add, Preadditive.comp_add, hx, hy,
                add_zero]
            zero_mem' := by
              change _ = _
              rw [Limits.zero_comp, Limits.comp_zero, Limits.comp_zero]
            smul_mem' := fun s x hx => by
              change _ = _ at hx ⊢
              rw [Linear.smul_comp, Linear.comp_smul, Linear.comp_smul, hx, smul_zero] }
        have hle : (⨆ m, ⨆ (_ : m ≠ n), P m) ≤ K :=
          iSup₂_le fun m hm y hy => hy a b (by rw [hab]; exact fun h => hm h.symm)
        exact hle hx'
      · exact hx a b hab
    rw [span x]
    simp only [hall, Limits.zero_comp, Limits.comp_zero, Finset.sum_const_zero]
  have hP_top : ⨆ n, P n = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rw [span x]
    exact Submodule.sum_mem _ fun p _ => Submodule.mem_iSup_of_mem _ (term_mem p.1 p.2 _)
  have hint : DirectSum.IsInternal fun n => (P n).toAddSubgroup :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hP_indep hP_top
  have e1 : biproduct.ι Q false ≫ U.hom ≫ biproduct.π Q false = 𝟙 _ := by
    simp only [hUh, hN, Preadditive.add_comp, Category.id_comp, Category.assoc,
      biproduct.ι_π_self, ιπ_ne (show true ≠ false by decide), Limits.comp_zero, add_zero]
  have e2 : biproduct.ι Q false ≫ U.inv ≫ biproduct.π Q false = 𝟙 _ := by
    simp only [hUi, hN, Preadditive.sub_comp, Category.id_comp, Category.assoc,
      biproduct.ι_π_self, ιπ_ne (show true ≠ false by decide), Limits.comp_zero, sub_zero]
  have e3 : biproduct.ι Q false ≫ U.inv ≫ biproduct.π Q true =
      -𝟙 (ModuleCat.of ℚ ℚ) := by
    simp only [hUi, hN, Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp,
      Category.assoc, biproduct.ι_π_self, biproduct.ι_π_self_assoc,
      ιπ_ne (show false ≠ true by decide), zero_sub]
    rfl
  refine ⟨fun _ n => (P n).toAddSubgroup, fun _ => ⟨hint.chooseDecomposition⟩, ?_, ?_, ?_, ?_⟩
  · change ∀ a b : Bool, deg b - deg a ≠ 0 →
      biproduct.ι Q a ≫ U.hom ≫ 𝟙 _ ≫ U.inv ≫ biproduct.π Q b = 0
    intro a b hab
    rw [Category.id_comp, Iso.hom_inv_id_assoc]
    exact ιπ_ne fun h => hab (by rw [h, sub_self])
  · intro a b m n x y hx hy
    change ((x : (⨁ Q) ⟶ ⨁ Q) ≫ (y : (⨁ Q) ⟶ ⨁ Q)) ∈ P (m + n)
    change (x : (⨁ Q) ⟶ ⨁ Q) ∈ P m at hx
    change (y : (⨁ Q) ⟶ ⨁ Q) ∈ P n at hy
    intro a' d' hne
    have key : biproduct.ι Q a' ≫ U.hom ≫ ((x : (⨁ Q) ⟶ ⨁ Q) ≫ y) ≫ U.inv ≫
        biproduct.π Q d' = ∑ b' : Bool,
          (biproduct.ι Q a' ≫ U.hom ≫ x ≫ U.inv ≫ biproduct.π Q b') ≫
            (biproduct.ι Q b' ≫ U.hom ≫ y ≫ U.inv ≫ biproduct.π Q d') := by
      have hxy : ((x : (⨁ Q) ⟶ ⨁ Q) ≫ y) = x ≫ U.inv ≫
          (∑ b' : Bool, biproduct.π Q b' ≫ biproduct.ι Q b') ≫ U.hom ≫ y := by
        rw [biproduct.total, Category.id_comp, Iso.inv_hom_id_assoc]
      rw [hxy]
      simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
    rw [key]
    refine Finset.sum_eq_zero fun b' _ => ?_
    by_cases hb : deg b' - deg a' = m
    · rw [hy b' d' (by omega), Limits.comp_zero]
    · rw [hx a' b' hb, Limits.zero_comp]
  · intro j n τ s x hs hx
    by_cases hj : j = 0
    · subst hj
      rw [zero_add]
      exact (P n).smul_mem s hx
    · rw [GradedTiedSanity.concentrated_ne ℚ hj, AddSubgroup.mem_bot] at hs
      rw [hs, zero_smul]
      exact zero_mem _
  · intro hproj
    have h1 := hproj false
    change ∀ a b : Bool, deg b - deg a ≠ 0 → biproduct.ι Q a ≫ U.hom ≫
      (biproduct.π Q false ≫ biproduct.ι Q false) ≫ U.inv ≫ biproduct.π Q b = 0 at h1
    have h2 : (biproduct.ι Q false ≫ U.hom ≫ biproduct.π Q false) ≫
        (biproduct.ι Q false ≫ U.inv ≫ biproduct.π Q true) = 0 := by
      simpa only [Category.assoc] using h1 false true (by rw [hdf, hdt]; omega)
    rw [e1, e3, Category.id_comp, neg_eq_zero] at h2
    have h3 := congrArg (fun f => f.hom (1 : ℚ)) h2
    simp only [ModuleCat.hom_zero, LinearMap.zero_apply] at h3
    exact one_ne_zero h3

/-- Near miss (the decomposition): in the one-object model, the family `⊤` in every degree puts `𝟙`
and the projection in degree `(0, 0)`, adds degrees under composition and is stable under `S = ℚ`
in degree `0`; but `Hom(ℚ, ℚ⟦0⟧)` is not the direct sum of its pieces.
Catalogue: rt-con-graded-algebra-poincar-polynomial. -/
theorem homGrading_decomposition_nearMiss :
    ∃ piece : ∀ τ : ℤ, ℤ → AddSubgroup
        (ShiftedHom (⨁ fun _ : Unit => ModuleCat.of ℚ ℚ) (⨁ fun _ : Unit => ModuleCat.of ℚ ℚ) τ),
      ShiftedHom.mk₀ 0 rfl (𝟙 (⨁ fun _ : Unit => ModuleCat.of ℚ ℚ)) ∈ piece 0 0 ∧
      (∀ i : Unit, ShiftedHom.mk₀ 0 rfl (biproduct.π (fun _ : Unit => ModuleCat.of ℚ ℚ) i ≫
        biproduct.ι (fun _ : Unit => ModuleCat.of ℚ ℚ) i) ∈ piece 0 0) ∧
      (∀ {a b : ℤ} {m n : ℤ}
        {x : ShiftedHom (⨁ fun _ : Unit => ModuleCat.of ℚ ℚ)
          (⨁ fun _ : Unit => ModuleCat.of ℚ ℚ) a}
        {y : ShiftedHom (⨁ fun _ : Unit => ModuleCat.of ℚ ℚ)
          (⨁ fun _ : Unit => ModuleCat.of ℚ ℚ) b},
        x ∈ piece a m → y ∈ piece b n → x.comp y (add_comm b a) ∈ piece (a + b) (m + n)) ∧
      (∀ {j n τ : ℤ} {s : ℚ}
        {x : ShiftedHom (⨁ fun _ : Unit => ModuleCat.of ℚ ℚ)
          (⨁ fun _ : Unit => ModuleCat.of ℚ ℚ) τ},
        s ∈ GradedTiedSanity.concentrated ℚ 0 j → x ∈ piece τ n → s • x ∈ piece τ (j + n)) ∧
      ¬ Nonempty (DirectSum.Decomposition (piece 0)) := by
  refine ⟨fun _ _ => ⊤, AddSubgroup.mem_top _, fun _ => AddSubgroup.mem_top _,
    fun _ _ => AddSubgroup.mem_top _, fun _ _ => AddSubgroup.mem_top _, ?_⟩
  rintro ⟨d⟩
  have hind := (DirectSum.Decomposition.isInternal
    (fun _ : ℤ => (⊤ : AddSubgroup (ShiftedHom (⨁ fun _ : Unit => ModuleCat.of ℚ ℚ)
      (⨁ fun _ : Unit => ModuleCat.of ℚ ℚ) (0 : ℤ))))).addSubgroup_iSupIndep
  have h01 := AddSubgroup.disjoint_def.1 (hind.pairwiseDisjoint (show (0 : ℤ) ≠ 1 by decide))
    (AddSubgroup.mem_top (𝟙 (⨁ fun _ : Unit => ModuleCat.of ℚ ℚ) :
      ShiftedHom (⨁ fun _ : Unit => ModuleCat.of ℚ ℚ) (⨁ fun _ : Unit => ModuleCat.of ℚ ℚ)
        (0 : ℤ)))
    (AddSubgroup.mem_top _)
  exact GradedTiedSanity.id_biprod_ne_zero h01

/-- Near miss (composition): in the one-object model, `Hom(ℚ, ℚ⟦τ⟧) = ℚ` placed in `ℤ`-degree
`τ * τ` decomposes each graded Hom, puts `𝟙` and the projection in degree `(0, 0)` and is stable
under `S = ℚ` in degree `0`; but `𝟙 ∘ 𝟙` of degrees `(1, 1)` and `(1, 1)` is not of degree
`(2, 2)`.
Catalogue: rt-con-graded-algebra-poincar-polynomial. -/
theorem homGrading_compMem_nearMiss :
    ∃ piece : ∀ τ : ℤ, ℤ → AddSubgroup
        (ShiftedHom (⨁ fun _ : Unit => ModuleCat.of ℚ ℚ) (⨁ fun _ : Unit => ModuleCat.of ℚ ℚ) τ),
      (∀ τ : ℤ, Nonempty (DirectSum.Decomposition (piece τ))) ∧
      ShiftedHom.mk₀ 0 rfl (𝟙 (⨁ fun _ : Unit => ModuleCat.of ℚ ℚ)) ∈ piece 0 0 ∧
      (∀ i : Unit, ShiftedHom.mk₀ 0 rfl (biproduct.π (fun _ : Unit => ModuleCat.of ℚ ℚ) i ≫
        biproduct.ι (fun _ : Unit => ModuleCat.of ℚ ℚ) i) ∈ piece 0 0) ∧
      (∀ {j n τ : ℤ} {s : ℚ}
        {x : ShiftedHom (⨁ fun _ : Unit => ModuleCat.of ℚ ℚ)
          (⨁ fun _ : Unit => ModuleCat.of ℚ ℚ) τ},
        s ∈ GradedTiedSanity.concentrated ℚ 0 j → x ∈ piece τ n → s • x ∈ piece τ (j + n)) ∧
      ¬ ∀ {a b : ℤ} {m n : ℤ}
        {x : ShiftedHom (⨁ fun _ : Unit => ModuleCat.of ℚ ℚ)
          (⨁ fun _ : Unit => ModuleCat.of ℚ ℚ) a}
        {y : ShiftedHom (⨁ fun _ : Unit => ModuleCat.of ℚ ℚ)
          (⨁ fun _ : Unit => ModuleCat.of ℚ ℚ) b},
        x ∈ piece a m → y ∈ piece b n → x.comp y (add_comm b a) ∈ piece (a + b) (m + n) := by
  refine ⟨fun τ => GradedTiedSanity.concentrated _ (τ * τ), fun τ =>
    ⟨GradedTiedSanity.concentratedDecomposition _ (τ * τ)⟩, ?_, fun _ => ?_, ?_, ?_⟩
  · show _ ∈ GradedTiedSanity.concentrated _ (0 * 0) 0
    rw [mul_zero, GradedTiedSanity.concentrated_self]
    exact AddSubgroup.mem_top _
  · show _ ∈ GradedTiedSanity.concentrated _ (0 * 0) 0
    rw [mul_zero, GradedTiedSanity.concentrated_self]
    exact AddSubgroup.mem_top _
  · intro j n τ s x hs hx
    by_cases hj : j = 0
    · subst hj
      rw [zero_add]
      by_cases hn : n = τ * τ
      · subst hn
        change s • x ∈ GradedTiedSanity.concentrated _ (τ * τ) (τ * τ)
        rw [GradedTiedSanity.concentrated_self]
        exact AddSubgroup.mem_top _
      · change x ∈ GradedTiedSanity.concentrated _ (τ * τ) n at hx
        change s • x ∈ GradedTiedSanity.concentrated _ (τ * τ) n
        rw [GradedTiedSanity.concentrated_ne _ hn, AddSubgroup.mem_bot] at hx ⊢
        rw [hx, smul_zero]
    · rw [GradedTiedSanity.concentrated_ne ℚ hj, AddSubgroup.mem_bot] at hs
      rw [hs, zero_smul]
      exact zero_mem _
  · intro h
    have h1 : (𝟙 (⨁ fun _ : Unit => ModuleCat.of ℚ ℚ) : ShiftedHom
        (⨁ fun _ : Unit => ModuleCat.of ℚ ℚ) (⨁ fun _ : Unit => ModuleCat.of ℚ ℚ) (1 : ℤ)) ∈
        GradedTiedSanity.concentrated _ (1 * 1) 1 := by
      rw [mul_one, GradedTiedSanity.concentrated_self]
      exact AddSubgroup.mem_top _
    have h2 := h h1 h1
    change (𝟙 (⨁ fun _ : Unit => ModuleCat.of ℚ ℚ) ≫ 𝟙 (⨁ fun _ : Unit => ModuleCat.of ℚ ℚ) :
      ShiftedHom (⨁ fun _ : Unit => ModuleCat.of ℚ ℚ) (⨁ fun _ : Unit => ModuleCat.of ℚ ℚ)
        ((1 : ℤ) + 1)) ∈ GradedTiedSanity.concentrated _ ((1 + 1) * (1 + 1)) (1 + 1) at h2
    rw [GradedTiedSanity.concentrated_ne _ (by decide), AddSubgroup.mem_bot,
      Category.comp_id] at h2
    exact GradedTiedSanity.id_biprod_ne_zero h2

/-- Redundancy of `one_mem`: an additive subgroup of `Hom(⊕ Q, ⊕ Q)` that holds each projection
`π_i ≫ ι_i` onto a summand holds `𝟙`, as `𝟙 = ∑ i, π_i ≫ ι_i`.
Catalogue: rt-con-graded-algebra-poincar-polynomial. -/
theorem probe_one_mem_of_proj_mem {C : Type*} [Category C] [Preadditive C] (Y : Type*)
    [AddCommGroup Y] [HasShift C Y] [HasFiniteBiproducts C] {ι : Type} [Fintype ι]
    (Q : ι → C) (P : AddSubgroup (ShiftedHom (⨁ Q) (⨁ Q) (0 : Y)))
    (proj_mem : ∀ i : ι, ShiftedHom.mk₀ 0 rfl (biproduct.π Q i ≫ biproduct.ι Q i) ∈ P) :
    ShiftedHom.mk₀ 0 rfl (𝟙 (⨁ Q)) ∈ P := by
  classical
  have h : ∀ s : Finset ι, ShiftedHom.mk₀ (0 : Y) rfl
      (∑ i ∈ s, biproduct.π Q i ≫ biproduct.ι Q i) ∈ P := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      change (0 : (⨁ Q) ⟶ ⨁ Q) ≫ _ ∈ P
      rw [Limits.zero_comp]
      exact P.zero_mem
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      change (_ + _) ≫ _ ∈ P
      rw [Preadditive.add_comp]
      exact P.add_mem (proj_mem a) ih
  have ht : (∑ i, biproduct.π Q i ≫ biproduct.ι Q i) = 𝟙 (⨁ Q) := biproduct.total
  rw [← ht]
  exact h Finset.univ

end TiedGrading
