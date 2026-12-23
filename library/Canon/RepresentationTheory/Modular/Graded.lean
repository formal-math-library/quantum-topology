import Canon.RepresentationTheory.Modular.Endomorphism
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.DirectSum.Algebra
import Mathlib.Algebra.Module.GradedModule
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
import Mathlib.CategoryTheory.Shift.ShiftedHom
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.RingTheory.Ideal.Span

open CategoryTheory Limits DirectSum
open scoped TensorProduct

universe u v w

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Preadditive C] (Y : Type v) [AddCommGroup Y]
  [DecidableEq Y] [HasShift C Y] [∀ a : Y, (shiftFunctor C a).Additive]

namespace ShiftedHom

/-- `(End_C P)^{c,opp} = ⊕_τ Hom(P, P⟦τ⟧)` is a `Y`-graded ring: `x ∈ Hom(P, P⟦a⟧)` times
`y ∈ Hom(P, P⟦b⟧)` is `x.comp y` (first `x`, then `y`), of degree `a + b`; in degree `0`,
`x * y = x ≫ y`, the opposite of the product `y * x = x ≫ y` of `End P`. The unit is the
identity of `P`, in degree `0`.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §18.1, equation (1).
Catalogue: rt-con-endomorphism-algebra-e-e-projective-y-generator. -/
noncomputable instance gRing (P : C) : GRing fun τ : Y => ShiftedHom P P τ :=
  have key : ∀ {a b c c' : Y} (α : ShiftedHom P P a) (β : ShiftedHom P P b) (h : b + a = c)
      (h' : b + a = c'), GradedMonoid.mk (A := fun τ : Y => ShiftedHom P P τ) c (α.comp β h) =
        GradedMonoid.mk c' (α.comp β h') := by
    rintro a b c c' α β rfl rfl; rfl
  letI : GradedMonoid.GMul fun τ : Y => ShiftedHom P P τ := ⟨fun x y => x.comp y (add_comm _ _)⟩
  letI : GradedMonoid.GOne fun τ : Y => ShiftedHom P P τ := ⟨mk₀ 0 rfl (𝟙 P)⟩
  { mul := fun x y => x.comp y (add_comm _ _)
    one := mk₀ 0 rfl (𝟙 P)
    one_mul := by
      rintro ⟨a, x⟩; exact (key (mk₀ 0 rfl (𝟙 P)) x (add_comm a 0) (add_zero a)).trans
        (congrArg (GradedMonoid.mk a) (mk₀_id_comp 0 rfl x))
    mul_one := by
      rintro ⟨a, x⟩; exact (key x (mk₀ 0 rfl (𝟙 P)) (add_comm 0 a) (zero_add a)).trans
        (congrArg (GradedMonoid.mk a) (comp_mk₀_id x 0 rfl))
    mul_assoc := by
      rintro ⟨a, x⟩ ⟨b, y⟩ ⟨c, z⟩; exact (congrArg (GradedMonoid.mk (a + b + c))
        (comp_assoc x y z (add_comm b a) (add_comm c b) (by ac_rfl))).trans
          (key x (y.comp z (add_comm c b)) _ (add_comm (b + c) a))
    mul_zero := fun x => comp_zero P x _
    zero_mul := fun y => zero_comp P _ y _
    mul_add := fun x y z => comp_add x y z _
    add_mul := fun x y z => add_comp x y z _
    natCast := fun n => mk₀ 0 rfl (n • 𝟙 P)
    natCast_zero := by simp only [zero_nsmul, mk₀_zero]
    natCast_succ := fun n => by simp only [succ_nsmul, mk₀_add]
    intCast := fun n => mk₀ 0 rfl (n • 𝟙 P)
    intCast_ofNat := fun n => by simp only [natCast_zsmul]
    intCast_negSucc_ofNat := fun n => by simp only [negSucc_zsmul, mk₀_neg] }

/-- For an `A`-linear `C` with `A`-linear shifts, `⊕_τ Hom(P, P⟦τ⟧)` is a `Y`-graded `A`-algebra:
`r ∈ A` is `r • 𝟙 P` in degree `0`, central by `ShiftedHom.comp_smul` and `ShiftedHom.smul_comp`.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §18.1, equation (1).
Catalogue: rt-con-endomorphism-algebra-e-e-projective-y-generator. -/
noncomputable instance gAlgebra (A : Type*) [CommRing A] [Linear A C]
    [∀ a : Y, (shiftFunctor C a).Linear A] (P : C) :
    DirectSum.GAlgebra A fun τ : Y => ShiftedHom P P τ :=
  have key : ∀ {a b c c' : Y} (α : ShiftedHom P P a) (β : ShiftedHom P P b) (h : b + a = c)
      (h' : b + a = c'), GradedMonoid.mk (A := fun τ : Y => ShiftedHom P P τ) c (α.comp β h) =
        GradedMonoid.mk c' (α.comp β h') := by
    rintro a b c c' α β rfl rfl; rfl
  have left : ∀ (r : A) {a : Y} (x : ShiftedHom P P a),
      (mk₀ 0 rfl (r • 𝟙 P)).comp x (add_zero a) = r • x := fun r a x => by
    rw [mk₀_smul, smul_comp, mk₀_id_comp]
  have right : ∀ (r : A) {a : Y} (x : ShiftedHom P P a),
      x.comp (mk₀ 0 rfl (r • 𝟙 P)) (zero_add a) = r • x := fun r a x => by
    rw [mk₀_smul, comp_smul, comp_mk₀_id]
  { toFun :=
      { toFun := fun r => mk₀ 0 rfl (r • 𝟙 P)
        map_zero' := by simp only [zero_smul, mk₀_zero]
        map_add' := fun r s => by simp only [add_smul, mk₀_add] }
    map_one := by simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, one_smul]; rfl
    map_mul := fun r s => ((key _ _ (add_comm 0 0) (add_zero 0)).trans
      (congrArg (GradedMonoid.mk 0) ((left r _).trans (show r • mk₀ 0 rfl (s • 𝟙 P) =
        mk₀ 0 rfl ((r * s) • 𝟙 P) by rw [← mk₀_smul, mul_smul])))).symm
    commutes := by
      rintro r ⟨a, x⟩
      exact (key _ x _ (add_zero a)).trans ((congrArg (GradedMonoid.mk a)
        ((left r x).trans (right r x).symm)).trans (key x _ (add_comm 0 a) (zero_add a)).symm)
    smul_def := by
      rintro r ⟨a, x⟩
      exact (congrArg (GradedMonoid.mk a) (left r x).symm).trans (key _ x (add_zero a) _) }

/-- The graded Hom group `⊕_τ Hom(P, Z⟦τ⟧)` is a graded left module over `⊕_τ Hom(P, P⟦τ⟧)`,
acting by precomposition: `x • f = x.comp f` (first `x`, then `f`).
See more: Andersen–Jantzen–Soergel, Astérisque 220, §18.2, equations (1)-(2).
Catalogue: rt-con-translation-functor. -/
noncomputable instance gmodule (P Z : C) :
    Gmodule (fun τ : Y => ShiftedHom P P τ) (fun τ : Y => ShiftedHom P Z τ) :=
  have key : ∀ {a b c c' : Y} (α : ShiftedHom P P a) (β : ShiftedHom P Z b) (h : b + a = c)
      (h' : b + a = c'), GradedMonoid.mk (A := fun τ : Y => ShiftedHom P Z τ) c (α.comp β h) =
        GradedMonoid.mk c' (α.comp β h') := by
    rintro a b c c' α β rfl rfl; rfl
  { smul := fun {i j} x f => x.comp f ((add_comm j i).trans (vadd_eq_add i j).symm)
    one_smul := by
      rintro ⟨a, x⟩; exact (key (mk₀ 0 rfl (𝟙 P)) x _ (add_zero a)).trans
        (congrArg (GradedMonoid.mk a) (mk₀_id_comp 0 rfl x))
    mul_smul := by
      rintro ⟨a, x⟩ ⟨b, y⟩ ⟨c, z⟩; exact (congrArg (GradedMonoid.mk ((a + b) +ᵥ c))
        (comp_assoc x y z (add_comm b a) (add_comm c b) (by simp only [vadd_eq_add]; ac_rfl))).trans
          (key x (y.comp z (add_comm c b)) _ (by simp only [vadd_eq_add]; ac_rfl))
    smul_add := fun x f g => comp_add x f g _
    smul_zero := fun x => comp_zero Z x _
    add_smul := fun x x' f => add_comp x x' f _
    zero_smul := fun f => zero_comp P _ f _ }

/-- The biadditive pairing `Hom(Q, (T P)⟦a⟧) × Hom(P, P⟦b⟧) → Hom(Q, (T P)⟦a + b⟧)`,
`(f, y) ↦ f.comp (y.map T)`, for an additive `T` commuting with the shift.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §18.2, equations (1)-(2).
Catalogue: rt-con-translation-functor. -/
noncomputable def mapCompHom (T : C ⥤ C) [T.Additive] [T.CommShift Y] (P Q : C) (a b : Y) :
    ShiftedHom Q (T.obj P) a →+ ShiftedHom P P b →+ ShiftedHom Q (T.obj P) (a + b) :=
  AddMonoidHom.mk' (fun f => AddMonoidHom.mk' (fun y => f.comp (y.map T) (add_comm b a))
    fun y y' => by rw [ShiftedHom.map_add, comp_add]) fun f f' => by
      ext y; exact add_comp f f' _ _

end ShiftedHom

/-- `E(Ω) = E(Ω,P) := (End_C P)^{c,opp} = ⊕_{τ ∈ Y} Hom_C(P, P⟦τ⟧)`, the `Y`-graded ring of
finitely supported families of shifted endomorphisms of `P` (a projective `Y`-generator of
`C = C_A(Ω)`), with the opposite product `x * y = x ≫ y` (`ShiftedHom.gRing`); a `Y`-graded
`A`-algebra when `C` and its shifts are `A`-linear (`ShiftedHom.gAlgebra`). Degree convention
(`τ ↦ -τ`): the source's degree-`τ` piece `Hom(P[τ], P)` is the degree-`-τ` piece
`Hom(P, P⟦-τ⟧)` here, since the source's `[τ]` is Mathlib's `⟦τ⟧`.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §18.1, equation (1).
Catalogue: rt-con-endomorphism-algebra-e-e-projective-y-generator. -/
abbrev GradedEndOp (P : C) : Type v := ⨁ τ : Y, ShiftedHom P P τ

/-- The translation bimodule `_Γ T_Ω := ⊕_τ Hom(Q, (T P)⟦τ⟧)` for a translation functor
`T : C_A(Ω) → C_A(Γ)` (full subcategories of `C`) and projective `Y`-generators `P`, `Q`: a left
`E(Q)`-module by precomposition and, for `T` commuting with the shift, a right `E(P)`-module
through `T` (`TranslationBimodule.rightAction`). `_Ω T_Γ = TranslationBimodule Y T' Q P`; the
translation functor is `T = _Γ T_Ω ⊗_{E(Ω)} −`.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §18.2, equations (1)-(2).
Catalogue: rt-con-translation-functor. -/
abbrev TranslationBimodule (T : C ⥤ C) (P Q : C) : Type v := ⨁ τ : Y, ShiftedHom Q (T.obj P) τ

namespace TranslationBimodule

variable (T : C ⥤ C) [T.Additive] [T.CommShift Y] (P Q : C)

/-- The right multiplication `_Γ T_Ω × E(Ω) → _Γ T_Ω`, `f • y := f.comp (y.map T)` on homogeneous
elements (first `f`, then `T y`).
See more: Andersen–Jantzen–Soergel, Astérisque 220, §18.2, equations (1)-(2).
Catalogue: rt-con-translation-functor. -/
noncomputable def rightMulHom : (⨁ τ : Y, ShiftedHom Q (T.obj P) τ) →+
    (⨁ τ : Y, ShiftedHom P P τ) →+ ⨁ τ : Y, ShiftedHom Q (T.obj P) τ :=
  toAddMonoid fun a => AddMonoidHom.flip <| toAddMonoid fun b => AddMonoidHom.flip <|
    (of (fun τ : Y => ShiftedHom Q (T.obj P) τ) (a + b)).compHom.comp
      (ShiftedHom.mapCompHom Y T P Q a b)

/-- The right `E(Ω)`-action on `_Γ T_Ω` by `E(Γ)`-linear maps, `y ↦ (f ↦ f.comp (y.map T))`: a
ring map `E(Ω)ᵐᵒᵖ → End_{E(Γ)}(_Γ T_Ω)`, which makes `_Γ T_Ω` an `(E(Γ), E(Ω))`-bimodule.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §18.2, equations (1)-(2).
Catalogue: rt-con-translation-functor. -/
noncomputable def rightAction : (⨁ τ : Y, ShiftedHom P P τ)ᵐᵒᵖ →+*
    Module.End (⨁ τ : Y, ShiftedHom Q Q τ) (⨁ τ : Y, ShiftedHom Q (T.obj P) τ) :=
  have key : ∀ {X Z W : C} {a b c c' : Y} (α : ShiftedHom X Z a) (β : ShiftedHom Z W b)
      (h : b + a = c) (h' : b + a = c'), GradedMonoid.mk (A := fun τ : Y => ShiftedHom X W τ) c
        (α.comp β h) = GradedMonoid.mk c' (α.comp β h') := by
    rintro X Z W a b c c' α β rfl rfl; rfl
  have hof : ∀ {a b : Y} (f : ShiftedHom Q (T.obj P) a) (y : ShiftedHom P P b),
      rightMulHom Y T P Q (of _ a f) (of _ b y) = of _ (a + b) (f.comp (y.map T) (add_comm b a)) :=
    fun f y => by
      simp only [rightMulHom, toAddMonoid_of, AddMonoidHom.flip_apply, AddMonoidHom.coe_comp,
        Function.comp_apply, AddMonoidHom.compHom_apply_apply]; rfl
  have assoc : ∀ f u v, rightMulHom Y T P Q (rightMulHom Y T P Q f u) v =
      rightMulHom Y T P Q f (u * v) := by
    intro f u v
    induction f using DirectSum.induction_on with
    | zero => simp only [map_zero, AddMonoidHom.zero_apply]
    | add f f' hf hf' => simp only [map_add, AddMonoidHom.add_apply, hf, hf']
    | of a f =>
      induction u using DirectSum.induction_on with
      | zero => simp only [map_zero, zero_mul, AddMonoidHom.zero_apply]
      | add u u' hu hu' => simp only [map_add, add_mul, AddMonoidHom.add_apply, hu, hu']
      | of b x =>
        induction v using DirectSum.induction_on with
        | zero => simp only [map_zero, mul_zero]
        | add v v' hv hv' => simp only [map_add, mul_add, hv, hv']
        | of c y =>
          rw [hof, hof, of_mul_of, hof]
          refine of_eq_of_gradedMonoid_eq ((congrArg (GradedMonoid.mk (a + b + c))
            (ShiftedHom.comp_assoc f (x.map T) (y.map T) (add_comm b a) (add_comm c b)
              (by abel))).trans ((key f _ _ (add_comm (b + c) a)).trans ?_))
          exact congrArg (GradedMonoid.mk (a + (b + c)))
            (congrArg (fun z => f.comp z (add_comm (b + c) a)) (ShiftedHom.map_comp x y _ T).symm)
  have one : ∀ f, rightMulHom Y T P Q f 1 = f := by
    intro f
    induction f using DirectSum.induction_on with
    | zero => simp only [map_zero, AddMonoidHom.zero_apply]
    | add f f' hf hf' => simp only [map_add, AddMonoidHom.add_apply, hf, hf']
    | of a f =>
      rw [one_def, hof]
      refine of_eq_of_gradedMonoid_eq ((key f _ _ (zero_add a)).trans ?_)
      change GradedMonoid.mk a (f.comp ((ShiftedHom.mk₀ 0 rfl (𝟙 P)).map T) _) = _
      rw [ShiftedHom.map_mk₀, T.map_id, ShiftedHom.comp_mk₀_id]
  have smul : ∀ (e : ⨁ τ : Y, ShiftedHom Q Q τ) f y, rightMulHom Y T P Q (e • f) y =
      e • rightMulHom Y T P Q f y := by
    intro e f y
    induction e using DirectSum.induction_on with
    | zero => simp only [zero_smul, map_zero, AddMonoidHom.zero_apply]
    | add e e' he he' => simp only [add_smul, map_add, AddMonoidHom.add_apply, he, he']
    | of c e =>
      induction f using DirectSum.induction_on with
      | zero => simp only [smul_zero, map_zero, AddMonoidHom.zero_apply]
      | add f f' hf hf' => simp only [smul_add, map_add, AddMonoidHom.add_apply, hf, hf']
      | of a f =>
        induction y using DirectSum.induction_on with
        | zero => simp only [map_zero, smul_zero]
        | add y y' hy hy' => simp only [map_add, smul_add, hy, hy']
        | of b y =>
          rw [Gmodule.of_smul_of, hof, hof, Gmodule.of_smul_of]
          exact of_eq_of_gradedMonoid_eq ((congrArg (GradedMonoid.mk (c + a + b))
            (ShiftedHom.comp_assoc e f (y.map T) (add_comm a c) (add_comm b a)
              (by abel))).trans (key e _ _ _))
  { toFun := fun y =>
      { toFun := fun f => rightMulHom Y T P Q f y.unop
        map_add' := fun f f' => by rw [map_add, AddMonoidHom.add_apply]
        map_smul' := fun e f => smul e f y.unop }
    map_one' := LinearMap.ext one
    map_mul' := fun x y => LinearMap.ext fun f => (assoc f y.unop x.unop).symm
    map_zero' := LinearMap.ext fun f => map_zero (rightMulHom Y T P Q f)
    map_add' := fun x y => LinearMap.ext fun f => map_add (rightMulHom Y T P Q f) _ _ }

/-- `_Γ T_Ω` as a right `E(Ω)`-module: `op y • f = f.comp (y.map T)` on homogeneous elements.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §18.2, equations (1)-(2).
Catalogue: rt-con-translation-functor. -/
noncomputable instance rightModule :
    Module (⨁ τ : Y, ShiftedHom P P τ)ᵐᵒᵖ (⨁ τ : Y, ShiftedHom Q (T.obj P) τ) :=
  Module.compHom _ (rightAction Y T P Q)

/-- The ring map `E(Ω) → End_{E(Γ)}(_Γ T_Ω)ᵐᵒᵖ` of the right action, in `ModuleCat (E(Γ))`.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §18.15, unnumbered (opening paragraph).
Catalogue: rt-con-right-adjoints-t-t-graded-translation-functors. -/
noncomputable def endRingHom : (⨁ τ : Y, ShiftedHom P P τ) →+*
    (End (ModuleCat.of (⨁ τ : Y, ShiftedHom Q Q τ) (⨁ τ : Y, ShiftedHom Q (T.obj P) τ)))ᵐᵒᵖ :=
  (RingHom.op ((ModuleCat.endRingEquiv _).symm.toRingHom.comp (rightAction Y T P Q))).comp
    (RingEquiv.opOp (⨁ τ : Y, ShiftedHom P P τ)).toRingHom

end TranslationBimodule

/-- The right adjoint `T^! = Hom_{E(Γ)}(_Γ T_Ω, −)` of the graded translation functor, from
`E(Γ)`-modules to `E(Ω)`-modules (restriction of scalars along `TranslationBimodule.endRingHom`),
with `E(Γ) = ⊕_τ Hom(Q, Q⟦τ⟧)`. Ungraded: all modules and all module maps (`ModuleCat`), not the
finitely generated `Y`-graded modules and graded maps of the source.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §18.15, unnumbered (opening paragraph).
Catalogue: rt-con-right-adjoints-t-t-graded-translation-functors. -/
noncomputable def translationRightAdjoint (T : C ⥤ C) [T.Additive] [T.CommShift Y] (P Q : C) :
    ModuleCat.{v} (⨁ τ : Y, ShiftedHom Q Q τ) ⥤ ModuleCat.{v} (⨁ τ : Y, ShiftedHom P P τ) :=
  preadditiveCoyonedaObj (ModuleCat.of _ (⨁ τ : Y, ShiftedHom Q (T.obj P) τ)) ⋙
    ModuleCat.restrictScalars (TranslationBimodule.endRingHom Y T P Q)

/-- The algebra `A := (End^c(⊕_{λ ∈ Ω₁} Q̃(λ)) ⊗_{S} k)^{opp}` for a finite family `Q` of objects
of an `S`-linear category with `S`-linear shifts by `Y` (`S = S_k`, `k` an `S`-algebra via the
augmentation), as `k ⊗_S E(⊕ Q)`: `E = GradedEndOp` already carries the opposite product and the
`Y`-grading (with the convention `τ ↦ -τ`). Its `ℤ`-grading is `GradedBlockAlgebra.tiedGrading`.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §18.17, eq. (1)-(2).
Catalogue: rt-con-graded-algebra-poincar-polynomial. -/
abbrev Linear.GradedBlockAlgebra (S k : Type*) [CommRing S] [CommRing k] [Algebra S k]
    [Linear S C] [∀ a : Y, (shiftFunctor C a).Linear S] [HasFiniteBiproducts C] {ι : Type*}
    [Finite ι] (Q : ι → C) : Type _ :=
  k ⊗[S] ⨁ τ : Y, ShiftedHom (⨁ Q) (⨁ Q) τ

/-- Auxiliary: the pieces `A_{(τ, n)}` for an arbitrary family `𝓗`: `A_{(τ, n)}` is the `k`-span of
the `1 ⊗ f` with `f` in `𝓗 τ n ⊆ Hom(⊕ Q, (⊕ Q)⟦τ⟧)` (`homBaseChangeGrading`), placed in degree
`τ`. For a free `𝓗` this need not be a grading; the source's grading of `A` is
`Linear.GradedBlockAlgebra.tiedGrading`.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §18.17, eq. (1)-(2) (auxiliary; the printed
notion is `Linear.GradedBlockAlgebra.tiedGrading`).
Catalogue: rt-con-graded-algebra-poincar-polynomial. -/
noncomputable def Linear.GradedBlockAlgebra.grading (S k : Type*) [CommRing S] [CommRing k]
    [Algebra S k] [Linear S C] [∀ a : Y, (shiftFunctor C a).Linear S] [HasFiniteBiproducts C]
    {ι : Type*} [Finite ι] (Q : ι → C) (𝓗 : ∀ τ : Y, ℤ → AddSubgroup (ShiftedHom (⨁ Q) (⨁ Q) τ))
    (d : Y × ℤ) : Submodule k (k ⊗[S] ⨁ τ : Y, ShiftedHom (⨁ Q) (⨁ Q) τ) :=
  (homBaseChangeGrading S k (𝓗 d.1) d.2).map
    ((DirectSum.lof S Y (fun τ : Y => ShiftedHom (⨁ Q) (⨁ Q) τ) d.1).baseChange k)

omit [∀ a : Y, (shiftFunctor C a).Additive] in
/-- The pieces `A_{(τ, n)}` are the `k`-spans of the `1 ⊗ f`, `f ∈ 𝓗 τ n`, placed in degree `τ`.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §18.17, eq. (1)-(2).
Catalogue: rt-con-graded-algebra-poincar-polynomial. -/
theorem Linear.GradedBlockAlgebra.grading_eq_span (S k : Type*) [CommRing S] [CommRing k]
    [Algebra S k] [Linear S C] [∀ a : Y, (shiftFunctor C a).Linear S] [HasFiniteBiproducts C]
    {ι : Type*} [Finite ι] (Q : ι → C)
    (𝓗 : ∀ τ : Y, ℤ → AddSubgroup (ShiftedHom (⨁ Q) (⨁ Q) τ)) (d : Y × ℤ) :
    Linear.GradedBlockAlgebra.grading Y S k Q 𝓗 d = Submodule.span k
      ((fun y => (1 : k) ⊗ₜ[S] DirectSum.of (fun τ : Y => ShiftedHom (⨁ Q) (⨁ Q) τ) d.1 y) ''
        (𝓗 d.1 d.2 : Set (ShiftedHom (⨁ Q) (⨁ Q) d.1))) := by
  rw [Linear.GradedBlockAlgebra.grading, Linear.homBaseChangeGrading, Submodule.map_span,
    Set.image_image]
  rfl

/-- If each `Hom(⊕ Q, (⊕ Q)⟦τ⟧)` is the direct sum of the `𝓗 τ n`, a degree-`j` element of `S`
raises the degree by `j` and `S → k` kills the degrees `j ≠ 0`, then `A` is the internal direct sum
of the pieces `A_{(τ, n)}`: the projection `a ⊗ x ↦ a ⊗ (x_τ)_n` is well defined over `S`.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §18.17, eq. (1)-(2).
Catalogue: rt-con-graded-algebra-poincar-polynomial. -/
theorem Linear.GradedBlockAlgebra.grading_isInternal (S k : Type*) [CommRing S] [CommRing k]
    [Algebra S k] [Linear S C] [∀ a : Y, (shiftFunctor C a).Linear S] [HasFiniteBiproducts C]
    {ι : Type*} [Finite ι] (Q : ι → C)
    {σ : Type*} [SetLike σ S] [AddSubgroupClass σ S] (𝒮 : ℤ → σ) [GradedRing 𝒮]
    (𝓗 : ∀ τ : Y, ℤ → AddSubgroup (ShiftedHom (⨁ Q) (⨁ Q) τ))
    [∀ τ : Y, DirectSum.Decomposition (𝓗 τ)]
    (smul_mem : ∀ {j n : ℤ} {τ : Y} {s : S} {x : ShiftedHom (⨁ Q) (⨁ Q) τ}, s ∈ 𝒮 j →
      x ∈ 𝓗 τ n → s • x ∈ 𝓗 τ (j + n))
    (algebraMap_eq_zero : ∀ {j : ℤ} {s : S}, j ≠ 0 → s ∈ 𝒮 j → algebraMap S k s = 0) :
    DirectSum.IsInternal (Linear.GradedBlockAlgebra.grading Y S k Q 𝓗) :=
  have span : ∀ d : Y × ℤ, Linear.GradedBlockAlgebra.grading Y S k Q 𝓗 d =
      Submodule.span k ((fun y => (1 : k) ⊗ₜ[S] DirectSum.of
        (fun τ : Y => ShiftedHom (⨁ Q) (⨁ Q) τ) d.1 y) ''
          (𝓗 d.1 d.2 : Set (ShiftedHom (⨁ Q) (⨁ Q) d.1))) := fun d =>
    Linear.GradedBlockAlgebra.grading_eq_span Y S k Q 𝓗 d
  have kill : ∀ {j : ℤ} {s : S}, j ≠ 0 → s ∈ 𝒮 j →
      ∀ z : k ⊗[S] ⨁ τ : Y, ShiftedHom (⨁ Q) (⨁ Q) τ, s • z = 0 := fun hj hs z => by
    rw [← algebraMap_smul k _ z, algebraMap_eq_zero hj hs, zero_smul]
  have proj : ∀ d : Y × ℤ, ∃ p : (k ⊗[S] ⨁ τ : Y, ShiftedHom (⨁ Q) (⨁ Q) τ) →ₗ[k]
      k ⊗[S] ⨁ τ : Y, ShiftedHom (⨁ Q) (⨁ Q) τ, ∀ (e : Y × ℤ) (z),
        z ∈ Linear.GradedBlockAlgebra.grading Y S k Q 𝓗 e →
          p z = if e = d then z else 0 := by
    intro d
    let c : (⨁ τ : Y, ShiftedHom (⨁ Q) (⨁ Q) τ) →+ k ⊗[S] ⨁ τ : Y, ShiftedHom (⨁ Q) (⨁ Q) τ :=
      ((TensorProduct.mk S k _ 1).toAddMonoidHom.comp
        (DirectSum.of (fun τ : Y => ShiftedHom (⨁ Q) (⨁ Q) τ) d.1)).comp
        (((AddSubgroup.subtype (𝓗 d.1 d.2)).comp
          (DFinsupp.evalAddMonoidHom (β := fun n => 𝓗 d.1 n) d.2)).comp
          (((DirectSum.decomposeAddEquiv (𝓗 d.1)).toAddMonoidHom).comp
            (DFinsupp.evalAddMonoidHom (β := fun τ : Y => ShiftedHom (⨁ Q) (⨁ Q) τ) d.1)))
    have hc : ∀ x, c x = (1 : k) ⊗ₜ[S] DirectSum.of (fun τ : Y => ShiftedHom (⨁ Q) (⨁ Q) τ)
        d.1 ((DirectSum.decompose (𝓗 d.1) (x d.1) d.2 : ShiftedHom (⨁ Q) (⨁ Q) d.1)) :=
      fun _ => rfl
    have hsmul : ∀ (s : S) x, c (s • x) = s • c x := by
      intro s x
      rw [hc, hc, DirectSum.smul_apply]
      generalize x d.1 = y
      induction s using DirectSum.Decomposition.inductionOn 𝒮 with
      | zero => simp only [zero_smul, DirectSum.decompose_zero, DirectSum.zero_apply,
          ZeroMemClass.coe_zero, map_zero, TensorProduct.tmul_zero]
      | add s s' hs hs' => simp only [add_smul, DirectSum.decompose_add, DirectSum.add_apply,
          AddMemClass.coe_add, map_add, TensorProduct.tmul_add, hs, hs']
      | @homogeneous j s =>
        induction y using DirectSum.Decomposition.inductionOn (𝓗 d.1) with
        | zero => simp only [smul_zero, DirectSum.decompose_zero, DirectSum.zero_apply,
            ZeroMemClass.coe_zero, map_zero, TensorProduct.tmul_zero]
        | add y y' hy hy' => simp only [smul_add, DirectSum.decompose_add, DirectSum.add_apply,
            AddMemClass.coe_add, map_add, TensorProduct.tmul_add, hy, hy']
        | @homogeneous m y =>
          have hsy : (s : S) • (y : ShiftedHom (⨁ Q) (⨁ Q) d.1) ∈ 𝓗 d.1 (j + m) :=
            smul_mem s.2 y.2
          by_cases hj : j = 0
          · subst hj
            rw [zero_add] at hsy
            by_cases hm : m = d.2
            · subst hm
              rw [DirectSum.decompose_of_mem_same _ hsy, DirectSum.decompose_of_mem_same _ y.2,
                DirectSum.of_smul, TensorProduct.tmul_smul]
            · rw [DirectSum.decompose_of_mem_ne _ hsy hm, DirectSum.decompose_of_mem_ne _ y.2 hm,
                map_zero, TensorProduct.tmul_zero, smul_zero]
          · rw [kill hj s.2]
            by_cases hm : j + m = d.2
            · rw [← hm, DirectSum.decompose_of_mem_same _ hsy, DirectSum.of_smul,
                TensorProduct.tmul_smul, kill hj s.2]
            · rw [DirectSum.decompose_of_mem_ne _ hsy hm, map_zero, TensorProduct.tmul_zero]
    refine ⟨LinearMap.liftBaseChange k
      { toFun := c, map_add' := map_add c, map_smul' := hsmul }, fun e z hz => ?_⟩
    rw [span] at hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, hy, rfl⟩ := hx
      rw [LinearMap.liftBaseChange_tmul, one_smul]
      change c _ = _
      rw [hc]
      obtain ⟨τ, m⟩ := e
      obtain ⟨σ', n⟩ := d
      dsimp only at y hy ⊢
      by_cases hτ : τ = σ'
      · subst hτ
        rw [DirectSum.of_eq_same]
        by_cases hm : m = n
        · subst hm
          rw [DirectSum.decompose_of_mem_same _ hy, if_pos rfl]
        · rw [DirectSum.decompose_of_mem_ne _ hy hm, map_zero, TensorProduct.tmul_zero,
            if_neg (fun h => hm (Prod.ext_iff.1 h).2)]
      · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hτ), DirectSum.decompose_zero,
          DirectSum.zero_apply, ZeroMemClass.coe_zero, map_zero, TensorProduct.tmul_zero,
          if_neg (fun h => hτ (Prod.ext_iff.1 h).1)]
    | zero => rw [map_zero]; split_ifs <;> rfl
    | add x x' _ _ hx hx' => rw [map_add, hx, hx']; split_ifs <;> simp only [add_zero]
    | smul a x _ hx => rw [map_smul, hx]; split_ifs <;> simp only [smul_zero]
  have indep : iSupIndep (Linear.GradedBlockAlgebra.grading Y S k Q 𝓗) := by
    refine iSupIndep_of_dfinsupp_lsum_injective _ fun v w h => ?_
    ext e
    obtain ⟨p, hp⟩ := proj e
    have key : ∀ v : Π₀ d, Linear.GradedBlockAlgebra.grading Y S k Q 𝓗 d,
        p (DFinsupp.lsum ℕ (fun d =>
          (Linear.GradedBlockAlgebra.grading Y S k Q 𝓗 d).subtype) v) = v e := by
      intro v
      induction v using DFinsupp.induction with
      | h0 => rw [map_zero, map_zero, DFinsupp.zero_apply, ZeroMemClass.coe_zero]
      | ha d x f _ _ ih =>
        rw [map_add, map_add, ih, DFinsupp.lsum_single, Submodule.subtype_apply, hp d _ x.2,
          DFinsupp.add_apply, AddMemClass.coe_add]
        by_cases hd : d = e
        · subst hd; rw [if_pos rfl, DFinsupp.single_eq_same]
        · rw [if_neg hd, DFinsupp.single_eq_of_ne (Ne.symm hd), ZeroMemClass.coe_zero]
    have h' := congrArg p h
    rwa [key, key] at h'
  have top : ⨆ d, Linear.GradedBlockAlgebra.grading Y S k Q 𝓗 d = ⊤ := by
    rw [eq_top_iff]
    rintro z -
    induction z using TensorProduct.induction_on with
    | zero => exact Submodule.zero_mem _
    | add x x' hx hx' => exact Submodule.add_mem _ hx hx'
    | tmul a x =>
      rw [← mul_one a, ← smul_eq_mul, ← TensorProduct.smul_tmul']
      refine Submodule.smul_mem _ a ?_
      induction x using DirectSum.induction_on with
      | zero => rw [TensorProduct.tmul_zero]; exact Submodule.zero_mem _
      | add x x' hx hx' => rw [TensorProduct.tmul_add]; exact Submodule.add_mem _ hx hx'
      | of τ y =>
        induction y using DirectSum.Decomposition.inductionOn (𝓗 τ) with
        | zero => rw [map_zero, TensorProduct.tmul_zero]; exact Submodule.zero_mem _
        | add y y' hy hy' =>
          rw [map_add, TensorProduct.tmul_add]; exact Submodule.add_mem _ hy hy'
        | @homogeneous n y =>
          refine Submodule.mem_iSup_of_mem (τ, n) ?_
          rw [span]
          exact Submodule.subset_span ⟨y, y.2, rfl⟩
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top indep top

/-- If `𝟙` lies in `𝓗 0 0` and composition maps `𝓗 a m × 𝓗 b n` into `𝓗 (a + b) (m + n)`, the
pieces `A_{(τ, n)}` multiply as degrees add.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §18.17, eq. (1)-(2).
Catalogue: rt-con-graded-algebra-poincar-polynomial. -/
theorem Linear.GradedBlockAlgebra.grading_gradedMonoid (S k : Type*) [CommRing S] [CommRing k]
    [Algebra S k] [Linear S C] [∀ a : Y, (shiftFunctor C a).Linear S] [HasFiniteBiproducts C]
    {ι : Type*} [Finite ι] (Q : ι → C)
    (𝓗 : ∀ τ : Y, ℤ → AddSubgroup (ShiftedHom (⨁ Q) (⨁ Q) τ))
    (one_mem : ShiftedHom.mk₀ 0 rfl (𝟙 (⨁ Q)) ∈ 𝓗 0 0)
    (comp_mem : ∀ {a b : Y} {m n : ℤ} {x : ShiftedHom (⨁ Q) (⨁ Q) a}
      {y : ShiftedHom (⨁ Q) (⨁ Q) b}, x ∈ 𝓗 a m → y ∈ 𝓗 b n →
        x.comp y (add_comm b a) ∈ 𝓗 (a + b) (m + n)) :
    SetLike.GradedMonoid (Linear.GradedBlockAlgebra.grading Y S k Q 𝓗) where
  one_mem := by
    rw [Linear.GradedBlockAlgebra.grading_eq_span]
    exact Submodule.subset_span ⟨_, one_mem, rfl⟩
  mul_mem := fun d e x y hx hy => by
    rw [Linear.GradedBlockAlgebra.grading_eq_span] at hx hy ⊢
    have h := Submodule.mul_mem_mul hx hy
    rw [Submodule.span_mul_span] at h
    refine Submodule.span_le.2 ?_ h
    rintro _ ⟨_, ⟨u, hu, rfl⟩, _, ⟨w, hw, rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨u.comp w (add_comm e.1 d.1), comp_mem hu hw, ?_⟩
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, DirectSum.of_mul_of]
    rfl

/-- The `ℤ`-grading of the graded `Hom(⊕ Q, (⊕ Q)⟦τ⟧)`, tied as the source's: for each `τ` the
pieces `piece τ n` (`n ∈ ℤ`) decompose `Hom(⊕ Q, (⊕ Q)⟦τ⟧)` as a direct sum, `𝟙` and each
projection `π_λ ≫ ι_λ` onto a summand `Q λ` have degree `(0, 0)` (so the grading restricts to each
block `Hom(Q λ, (Q μ)⟦τ⟧)`, as the source grades each `Hom(Q̃λ, Q̃μ)`, §18.16 eq. (2)),
composition adds degrees, a degree-`j` element of `S` (for a grading `𝒮` of `S`) raises
the `ℤ`-degree by `j`, and `k` is an `S`-algebra through a map killing `𝒮 j` for `j ≠ 0` (for
`S = S_k`, the augmentation). The source computes these pieces from the graded objects
`Q̃_{S_k}(λ)` (§18.9, §18.16 eq. (2)); here they are data with these properties. Not claimed: that
every such datum comes from graded objects.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §18.17, eq. (1)-(2).
Catalogue: rt-con-graded-algebra-poincar-polynomial. -/
structure Linear.GradedBlockAlgebra.HomGrading (S k : Type*) [CommRing S] [CommRing k]
    [Algebra S k] [Linear S C] [∀ a : Y, (shiftFunctor C a).Linear S] [HasFiniteBiproducts C]
    {ι : Type*} [Finite ι] (Q : ι → C) {σ : Type*} [SetLike σ S] [AddSubgroupClass σ S]
    (𝒮 : ℤ → σ) [GradedRing 𝒮] where
  /-- The degree-`n` piece of `Hom(⊕ Q, (⊕ Q)⟦τ⟧)`. -/
  piece : ∀ τ : Y, ℤ → AddSubgroup (ShiftedHom (⨁ Q) (⨁ Q) τ)
  /-- Each `Hom(⊕ Q, (⊕ Q)⟦τ⟧)` is the direct sum of its pieces. -/
  decomposition : ∀ τ : Y, DirectSum.Decomposition (piece τ)
  /-- The identity has degree `(0, 0)`. Redundant given `proj_mem`, since `𝟙 = ∑ i, π_i ≫ ι_i`;
  kept as ordered. -/
  one_mem : ShiftedHom.mk₀ 0 rfl (𝟙 (⨁ Q)) ∈ piece 0 0
  /-- Each projection onto `Q i` has degree `(0, 0)`. -/
  proj_mem : ∀ i : ι, ShiftedHom.mk₀ 0 rfl (biproduct.π Q i ≫ biproduct.ι Q i) ∈ piece 0 0
  /-- Composition adds degrees. -/
  comp_mem : ∀ {a b : Y} {m n : ℤ} {x : ShiftedHom (⨁ Q) (⨁ Q) a}
    {y : ShiftedHom (⨁ Q) (⨁ Q) b}, x ∈ piece a m → y ∈ piece b n →
      x.comp y (add_comm b a) ∈ piece (a + b) (m + n)
  /-- A degree-`j` element of `S` raises the degree by `j`. -/
  smul_mem : ∀ {j n : ℤ} {τ : Y} {s : S} {x : ShiftedHom (⨁ Q) (⨁ Q) τ}, s ∈ 𝒮 j →
    x ∈ piece τ n → s • x ∈ piece τ (j + n)
  /-- `S → k` kills the elements of nonzero degree. -/
  algebraMap_eq_zero : ∀ {j : ℤ} {s : S}, j ≠ 0 → s ∈ 𝒮 j → algebraMap S k s = 0

/-- The `(Y × ℤ)`-grading of `A = k ⊗_S E(⊕ Q)` of a tied grading `G` of the graded Hom:
`A_{(τ, n)}` is the `k`-span of the `1 ⊗ f` with `f` of degree `n` in `Hom(⊕ Q, (⊕ Q)⟦τ⟧)`, placed
in `Y`-degree `τ` (the source's degree `-τ`, by the convention `τ ↦ -τ`). It is a graded algebra
(`Linear.GradedBlockAlgebra.tiedGrading.gradedAlgebra`).
See more: Andersen–Jantzen–Soergel, Astérisque 220, §18.17, eq. (1)-(2).
Catalogue: rt-con-graded-algebra-poincar-polynomial. -/
noncomputable def Linear.GradedBlockAlgebra.tiedGrading (S k : Type*) [CommRing S] [CommRing k]
    [Algebra S k] [Linear S C] [∀ a : Y, (shiftFunctor C a).Linear S] [HasFiniteBiproducts C]
    {ι : Type*} [Finite ι] (Q : ι → C) {σ : Type*} [SetLike σ S] [AddSubgroupClass σ S]
    (𝒮 : ℤ → σ) [GradedRing 𝒮] (G : Linear.GradedBlockAlgebra.HomGrading Y S k Q 𝒮)
    (d : Y × ℤ) : Submodule k (k ⊗[S] ⨁ τ : Y, ShiftedHom (⨁ Q) (⨁ Q) τ) :=
  Linear.GradedBlockAlgebra.grading Y S k Q G.piece d

/-- `A = k ⊗_S E(⊕ Q)` with the tied grading is a `(Y × ℤ)`-graded `k`-algebra: the pieces are
independent because the projection to `A_{(τ, n)}`, `a ⊗ x ↦ a ⊗ (x_τ)_n`, is well defined over `S`
(`k` kills the elements of `S` of nonzero degree), and they span `A` and multiply as degrees add.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §18.17, eq. (1)-(2).
Catalogue: rt-con-graded-algebra-poincar-polynomial. -/
noncomputable instance Linear.GradedBlockAlgebra.tiedGrading.gradedAlgebra (S k : Type*)
    [CommRing S] [CommRing k] [Algebra S k] [Linear S C] [∀ a : Y, (shiftFunctor C a).Linear S]
    [HasFiniteBiproducts C] {ι : Type*} [Finite ι] (Q : ι → C) {σ : Type*} [SetLike σ S]
    [AddSubgroupClass σ S] (𝒮 : ℤ → σ) [GradedRing 𝒮]
    (G : Linear.GradedBlockAlgebra.HomGrading Y S k Q 𝒮) :
    GradedAlgebra (Linear.GradedBlockAlgebra.tiedGrading Y S k Q 𝒮 G) :=
  letI : ∀ τ : Y, DirectSum.Decomposition (G.piece τ) := G.decomposition
  have : SetLike.GradedMonoid (Linear.GradedBlockAlgebra.tiedGrading Y S k Q 𝒮 G) :=
    Linear.GradedBlockAlgebra.grading_gradedMonoid Y S k Q G.piece G.one_mem G.comp_mem
  DirectSum.IsInternal.gradedAlgebra (Linear.GradedBlockAlgebra.grading_isInternal Y S k Q 𝒮
    G.piece G.smul_mem G.algebraMap_eq_zero)

end CategoryTheory

/-- The Poincaré polynomial matrix `P(A,t)_{λ,μ} := Σ_n dim_k (V_{λμ})_n t^n`, the graded rank
evaluated at `t⁻¹`, of a family of `ℤ`-graded `k`-spaces `V_{λμ}` (the source's graded rank is
`rk(⊕_i S(r_i)) = Σ_i t^{-r_i}`, a generator in degree `n` counting `t^{-n}`, so a positively graded
`A` has entries in `ℤ[t]`); for `A` see `Linear.GradedBlockAlgebra.tiedPoincareMatrix`.
An entry with infinitely many nonzero pieces is `0`, as is the dimension of an
infinite-dimensional piece.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §18.17, eq. (1)-(2).
Catalogue: rt-con-graded-algebra-poincar-polynomial. -/
noncomputable def Module.poincareMatrix (k : Type*) [Field k] {ι : Type*} {V : ι → ι → Type*}
    [∀ i j, AddCommGroup (V i j)] [∀ i j, Module k (V i j)] (𝓥 : ∀ i j, ℤ → Submodule k (V i j)) :
    Matrix ι ι (LaurentPolynomial ℤ) :=
  fun i j => ∑ᶠ n : ℤ, (Module.finrank k (𝓥 i j n) : LaurentPolynomial ℤ) * LaurentPolynomial.T n

/-- Auxiliary: `P(A,t)` for `A = Linear.GradedBlockAlgebra` with the pieces
`GradedBlockAlgebra.grading` of the same free `𝓗`, summed over every `Y`-degree:
`P(A,t)_{λμ} = Σ_{(τ, n) ∈ Y × ℤ} dim_k (V^τ_{λμ})_n t^n`, where
`V^τ_{λμ} = k ⊗_S Hom(Q λ, (Q μ)⟦τ⟧)` is the `Y`-degree-`τ` part of the `λμ` block of `A`; its
`n`-th piece (`homBaseChangeGrading`) is read off `A`'s grading at `(τ, n)`: the `g` whose block
`π_λ ≫ g ≫ (ι_μ)⟦τ⟧'` lies in `𝓗 τ n`.
The source's `Hom(Q̃λ, Q̃μ)` is `(Y × ℤ)`-graded (§18.16, eq. (2)) and its rank (§18.16, (L8)) sums
over `τ ∈ Y`; a sum over all of `Y` is unchanged by the regrading `τ ↦ -τ` of the degree
convention. An entry with infinitely many nonzero pieces is `0`, as is the dimension of an
infinite-dimensional piece. The source's matrix is `Linear.GradedBlockAlgebra.tiedPoincareMatrix`.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §18.17, eq. (1)-(2) (auxiliary; the printed
notion is `Linear.GradedBlockAlgebra.tiedPoincareMatrix`).
Catalogue: rt-con-graded-algebra-poincar-polynomial. -/
noncomputable abbrev CategoryTheory.Linear.GradedBlockAlgebra.poincareMatrix {C : Type*}
    [Category C] [Preadditive C] (Y : Type*) [AddCommGroup Y] [HasShift C Y] (S k : Type*)
    [CommRing S] [Field k] [Algebra S k] [Linear S C] [HasFiniteBiproducts C] {ι : Type*}
    [Finite ι] (Q : ι → C) (𝓗 : ∀ τ : Y, ℤ → AddSubgroup (ShiftedHom (⨁ Q) (⨁ Q) τ)) :
    Matrix ι ι (LaurentPolynomial ℤ) :=
  fun i j => ∑ᶠ d : Y × ℤ, (Module.finrank k (homBaseChangeGrading S k (fun n => (𝓗 d.1 n).comap
    (AddMonoidHom.mk' (fun g : Q i ⟶ (Q j)⟦d.1⟧ =>
      (biproduct.π Q i ≫ g ≫ (biproduct.ι Q j)⟦d.1⟧' : ShiftedHom (⨁ Q) (⨁ Q) d.1))
      fun g g' => by rw [Preadditive.add_comp, Preadditive.comp_add])) d.2) :
      LaurentPolynomial ℤ) * LaurentPolynomial.T d.2

/-- `P(A,t)` for `A = Linear.GradedBlockAlgebra` with the tied grading `G` of its graded Hom
(`Linear.GradedBlockAlgebra.tiedGrading`):
`P(A,t)_{λμ} = Σ_{(τ, n) ∈ Y × ℤ} dim_k (V^τ_{λμ})_n t^n`, `V^τ_{λμ} = k ⊗_S Hom(Q λ, (Q μ)⟦τ⟧)`,
with the pieces of `G` read on the `λμ` block, as in `Linear.GradedBlockAlgebra.poincareMatrix`.
An entry with infinitely many nonzero pieces is `0`, as is the dimension of an
infinite-dimensional piece.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §18.17, eq. (1)-(2).
Catalogue: rt-con-graded-algebra-poincar-polynomial. -/
noncomputable abbrev CategoryTheory.Linear.GradedBlockAlgebra.tiedPoincareMatrix {C : Type u}
    [Category.{v} C] [Preadditive C] (Y : Type v) [AddCommGroup Y] [DecidableEq Y] [HasShift C Y]
    [∀ a : Y, (shiftFunctor C a).Additive] (S k : Type*) [CommRing S] [Field k] [Algebra S k]
    [Linear S C] [∀ a : Y, (shiftFunctor C a).Linear S] [HasFiniteBiproducts C] {ι : Type*}
    [Finite ι] (Q : ι → C) {σ : Type*} [SetLike σ S] [AddSubgroupClass σ S] (𝒮 : ℤ → σ)
    [GradedRing 𝒮] (G : Linear.GradedBlockAlgebra.HomGrading Y S k Q 𝒮) :
    Matrix ι ι (LaurentPolynomial ℤ) :=
  Linear.GradedBlockAlgebra.poincareMatrix Y S k Q G.piece

/-- The category of finitely generated `ι`-graded modules `M = ⊕_i M_i` over an `ι`-graded
`k`-algebra `(R, 𝒜)`, with degree-preserving `R`-linear maps. `C^k(Ω)` is the case
`ι = Y × ℤ`, `R = E_Ω ⊗_{S_k} k`; `C_k(Ω)~` is `ι = Y × ℤ`, `R = B_kᵐᵒᵖ` (right `B_k`-modules)
with the grading `GradedAlgebra.opGrading`.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §18.18, prose.
See more: Andersen–Jantzen–Soergel, Astérisque 220, p. 181, prose.
Catalogue: rt-def-graded-representation-category-c-k.
Catalogue: rt-def-z-graded-representation-category-c-k. -/
structure GradedModuleCat {ι k R : Type*} [DecidableEq ι] [AddMonoid ι] [CommRing k] [Ring R]
    [Algebra k R] (𝒜 : ι → Submodule k R) [GradedAlgebra 𝒜] where
  /-- The underlying type of the module `M`. -/
  carrier : Type w
  /-- The additive group structure of `M`. -/
  [isAddCommGroup : AddCommGroup carrier]
  /-- The left `R`-module structure of `M`. -/
  [isModule : Module R carrier]
  /-- The `k`-module structure of `M`, in which the graded pieces are taken. -/
  [isModuleBase : Module k carrier]
  /-- The `k`-action on `M` is the restriction of the `R`-action along `k → R`. -/
  [isScalarTower : IsScalarTower k R carrier]
  /-- The graded pieces `M_i`, as `k`-submodules of `M`. -/
  grading : ι → Submodule k carrier
  /-- `M = ⊕_i M_i`: every element decomposes uniquely into homogeneous components. -/
  [decomposition : DirectSum.Decomposition grading]
  /-- The action is graded: `𝒜_i · M_j ⊆ M_{i+j}`. -/
  [gradedSMul : SetLike.GradedSMul 𝒜 grading]
  /-- `M` is finitely generated as an `R`-module. -/
  [finite : Module.Finite R carrier]

namespace GradedModuleCat

attribute [instance] isAddCommGroup isModule isModuleBase isScalarTower decomposition gradedSMul
  finite

variable {ι k R : Type*} [DecidableEq ι] [AddMonoid ι] [CommRing k] [Ring R] [Algebra k R]
  {𝒜 : ι → Submodule k R} [GradedAlgebra 𝒜]

/-- A morphism of graded modules: an `R`-linear map with `f(M_i) ⊆ N_i`.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §18.18, prose.
See more: Andersen–Jantzen–Soergel, Astérisque 220, p. 181, prose.
Catalogue: rt-def-graded-representation-category-c-k.
Catalogue: rt-def-z-graded-representation-category-c-k. -/
@[ext] structure Hom (M N : GradedModuleCat.{w} 𝒜) where
  /-- The underlying `R`-linear map. -/
  hom : M.carrier →ₗ[R] N.carrier
  /-- It preserves degrees: `f(M_i) ⊆ N_i`. -/
  map_grading : ∀ i, ∀ x ∈ M.grading i, hom x ∈ N.grading i

variable (𝒜) in
/-- Morphisms of graded modules are the `R`-linear maps with `f(M_i) ⊆ N_i`.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §18.18, prose.
See more: Andersen–Jantzen–Soergel, Astérisque 220, p. 181, prose.
Catalogue: rt-def-graded-representation-category-c-k.
Catalogue: rt-def-z-graded-representation-category-c-k. -/
instance category : Category (GradedModuleCat.{w} 𝒜) where
  Hom M N := Hom M N
  id _ := ⟨LinearMap.id, fun _ _ hx => hx⟩
  comp f g := ⟨g.hom ∘ₗ f.hom, fun i x hx => g.map_grading i _ (f.map_grading i x hx)⟩

/-- Morphisms are determined by their underlying linear maps.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §18.18, prose.
Catalogue: rt-def-graded-representation-category-c-k. -/
@[ext] lemma hom_ext {M N : GradedModuleCat.{w} 𝒜} {f g : M ⟶ N} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

/-- The linear map of a composite is the composite of the linear maps.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §18.18, prose.
Catalogue: rt-def-graded-representation-category-c-k. -/
@[simp] lemma hom_comp {M N L : GradedModuleCat.{w} 𝒜} (f : M ⟶ N) (g : N ⟶ L) :
    (f ≫ g).hom = g.hom ∘ₗ f.hom :=
  rfl

/-- The linear map of the identity is the identity.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §18.18, prose.
Catalogue: rt-def-graded-representation-category-c-k. -/
@[simp] lemma hom_id (M : GradedModuleCat.{w} 𝒜) : (𝟙 M : M ⟶ M).hom = LinearMap.id :=
  rfl

end GradedModuleCat

/-- The grading `i ↦ op(𝒜 i)` of `Rᵐᵒᵖ`; for commutative `ι` it is a graded algebra
(`op a * op b = op (b * a) ∈ op(𝒜 (j + i)) = op(𝒜 (i + j))`), so right `R`-modules are left
`Rᵐᵒᵖ`-modules in `GradedModuleCat`.
See more: Andersen–Jantzen–Soergel, Astérisque 220, p. 181, prose.
Catalogue: rt-def-z-graded-representation-category-c-k. -/
def GradedAlgebra.opGrading {ι k R : Type*} [CommRing k] [Ring R] [Algebra k R]
    (𝒜 : ι → Submodule k R) (i : ι) : Submodule k Rᵐᵒᵖ :=
  (𝒜 i).map (MulOpposite.opLinearEquiv k : R ≃ₗ[k] Rᵐᵒᵖ).toLinearMap

/-- `op(𝒜)` is a graded algebra for commutative `ι`: it is multiplicative, and `Rᵐᵒᵖ` is its
internal direct sum because `op` is a linear equivalence.
See more: Andersen–Jantzen–Soergel, Astérisque 220, p. 181, prose.
Catalogue: rt-def-z-graded-representation-category-c-k. -/
noncomputable instance GradedAlgebra.opGradedAlgebra {ι k R : Type*} [DecidableEq ι]
    [AddCommMonoid ι] [CommRing k] [Ring R] [Algebra k R] (𝒜 : ι → Submodule k R)
    [GradedAlgebra 𝒜] : GradedAlgebra (GradedAlgebra.opGrading 𝒜) :=
  have : SetLike.GradedMonoid (GradedAlgebra.opGrading 𝒜) :=
    { one_mem := Submodule.mem_map.2 ⟨1, SetLike.GradedOne.one_mem, rfl⟩
      mul_mem := fun i j _ _ hx hy => by
        obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.1 hx
        obtain ⟨b, hb, rfl⟩ := Submodule.mem_map.1 hy
        exact Submodule.mem_map.2 ⟨b * a, add_comm j i ▸ SetLike.GradedMul.mul_mem hb ha, rfl⟩ }
  DirectSum.IsInternal.gradedAlgebra (by
    have h := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top 𝒜).1
      (DirectSum.Decomposition.isInternal 𝒜)
    let e := Submodule.orderIsoMapComap (MulOpposite.opLinearEquiv k : R ≃ₗ[k] Rᵐᵒᵖ)
    have h1 : iSupIndep (e ∘ 𝒜) := (iSupIndep_map_orderIso_iff e).2 h.1
    have h2 : ⨆ i, e (𝒜 i) = ⊤ := by rw [← e.map_iSup, h.2, e.map_top]
    exact (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2 ⟨h1, h2⟩)

/-- The algebra `E^Q_R` of functions `ζ : D → R` (`D = W ∪ W s₀`) satisfying the congruences
`ζ(x) ≡ ζ(y) mod h` for each `(x, y, h)` in the family `c` (the congruences 19.10(4),(5)).
`E^Q_S` is the case `R = S`; `E^Q_A` is `R = A` with the images in `A` of the `h`.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §19.11, opening paragraph.
Catalogue: rt-con-e-s-q-e-q-functions-w-ws0-satisfying-19-10. -/
def Subalgebra.congruence (R : Type*) {D ι : Type*} [CommRing R] (c : ι → D × D × R) :
    Subalgebra R (D → R) where
  carrier := {ζ | ∀ i, ζ (c i).1 - ζ (c i).2.1 ∈ Ideal.span {(c i).2.2}}
  mul_mem' {ζ ξ} hζ hξ i := by
    have h := Ideal.add_mem _ (Ideal.mul_mem_left _ (ζ (c i).1) (hξ i))
      (Ideal.mul_mem_right (ξ (c i).2.1) _ (hζ i))
    rw [mul_sub, sub_mul, sub_add_sub_cancel] at h
    exact h
  add_mem' {ζ ξ} hζ hξ i := by
    simpa only [Pi.add_apply, add_sub_add_comm] using Ideal.add_mem _ (hζ i) (hξ i)
  algebraMap_mem' r i := (sub_self (algebraMap R R r)).symm ▸ Ideal.zero_mem _
