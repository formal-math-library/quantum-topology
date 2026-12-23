import Canon.RepresentationTheory.GeometricLanglands.Hitchin.Abelianization
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Algebra.Group.Subgroup.Actions
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Derivative

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace AlgebraicGeometry.Cameral

/-- The sheets `W = S₃` of the trivial cameral cover `W × pt → pt` of `GL₃`, acted on by
left multiplication, discrete. -/
def Sheets : Type := Equiv.Perm (Fin 3)

instance : MulAction (Equiv.Perm (Fin 3)) Sheets :=
  inferInstanceAs (MulAction (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3)))

instance : TopologicalSpace Sheets := ⊥

instance : DiscreteTopology Sheets := ⟨rfl⟩

/-- The trivial cover `W × pt → pt`. -/
def trivialCover : C(Sheets, PUnit.{1}) := ContinuousMap.const _ PUnit.unit

/-- The cocharacter lattice `ℤ³` of `GL₃` with the permutation action of `S₃`. -/
abbrev glThreeLattice := Representation.ofMulAction ℤ (Equiv.Perm (Fin 3)) (Fin 3)

/-- The identity sheet over the point. -/
def identitySheet : trivialCover ⁻¹' (Set.univ : Set PUnit.{1}) :=
  ⟨((1 : Equiv.Perm (Fin 3)) : Sheets), trivial⟩

/-- For the trivial `GL₃` cameral cover `W × pt → pt`, the fibre of `A = (p_* Λ)^W` is `Λ = ℤ³`:
evaluation at the identity sheet is a bijection `A(pt) → Λ`, a section being `f(w) = w · f(1)`.
Catalogue: rt-con-local-system-unramified-locus-cameral-cover. -/
theorem invariantSections_trivialCover_bijective :
    Function.Bijective fun f : invariantSections trivialCover (fun _ _ => rfl) glThreeLattice
      Set.univ => f.1 identitySheet := by
  constructor
  · intro f g hfg
    refine Subtype.ext (LocallyConstant.ext fun x => ?_)
    have hf : f.1 x = glThreeLattice x.1 (f.1 identitySheet) := f.2 x.1 identitySheet
    have hg : g.1 x = glThreeLattice x.1 (g.1 identitySheet) := g.2 x.1 identitySheet
    rw [hf, hg]
    exact congrArg _ hfg
  · intro v
    refine ⟨⟨⟨fun x => glThreeLattice x.1 v, IsLocallyConstant.of_discrete _⟩, ?_⟩, ?_⟩
    · intro w x
      exact congrArg (fun φ => φ v) (map_mul glThreeLattice w x.1)
    · show glThreeLattice 1 v = v
      rw [map_one]
      rfl

/-- The one-sheeted cover `pt → pt`, `S₃` acting trivially. -/
def pointCover : C(PUnit.{1}, PUnit.{1}) := ContinuousMap.id _

/-- The point of `p°⁻¹(U)` for `U = pt ∖ ∅`. -/
def unramifiedPoint : (restrictedCover (W := Equiv.Perm (Fin 3)) pointCover (fun _ _ => rfl)
    (∅ : Set PUnit.{1})ᶜ) ⁻¹'
      ((⊤ : TopologicalSpace.Opens (TopCat.of ↥(∅ : Set PUnit.{1})ᶜ)) :
        Set ↥(∅ : Set PUnit.{1})ᶜ) :=
  ⟨⟨PUnit.unit, show pointCover PUnit.unit ∈ (∅ : Set PUnit.{1})ᶜ from Set.notMem_empty _⟩,
    trivial⟩

/-- Non-instance: for `S₃` acting trivially on the one-sheeted cover `pt → pt`, no section of
`A = (p°_* Λ)^W` takes the non-invariant value `e₀ ∈ ℤ³` (sections take values in `Λ^W`).
Catalogue: rt-con-local-system-unramified-locus-cameral-cover. -/
theorem localSystem_point_ne_single
    (f : ((localSystem pointCover (fun _ _ => rfl) glThreeLattice
      (∅ : Set PUnit.{1})).obj (op ⊤) : Type)) :
    f.1 unramifiedPoint ≠ MonoidAlgebra.single 0 1 := by
  intro hf
  have h : f.1 unramifiedPoint = glThreeLattice (Equiv.swap 0 1) (f.1 unramifiedPoint) :=
    f.2 (Equiv.swap 0 1) unramifiedPoint
  rw [hf, Representation.ofMulAction_single, Equiv.Perm.smul_def, Equiv.swap_apply_left,
    MonoidAlgebra.single_left_inj one_ne_zero] at h
  exact absurd h (by decide)

/-- `ᴸA` pairs with `A` into `ℤ`: for `f ∈ A(V)` and `g ∈ ᴸA(V)` the function `x ↦ g(x)(f(x))` is
`W`-invariant, the identification `ᴸA = A^∨` in its easiest instance.
Catalogue: rt-con-local-system-unramified-locus-cameral-cover. -/
theorem invariantSections_dual_pairing {W : Type*} [Group W] {X Y Λ : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [MulAction W X] [AddCommGroup Λ] (p : C(X, Y))
    (hp : ∀ (w : W) (x : X), p (w • x) = p x) (ρ : Representation ℤ W Λ) (V : Set Y)
    (f : invariantSections p hp ρ V) (g : invariantSections p hp (Representation.dual ρ) V)
    (w : W) (x : p ⁻¹' V) :
    g.1 ⟨w • x.1, show p (w • x.1) ∈ V by rw [hp]; exact x.2⟩
      (f.1 ⟨w • x.1, show p (w • x.1) ∈ V by rw [hp]; exact x.2⟩) = g.1 x (f.1 x) := by
  rw [f.2 w x, g.2 w x]
  show g.1 x (ρ w⁻¹ (ρ w (f.1 x))) = g.1 x (f.1 x)
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]
  rfl

/-- On the unramified locus, sections of `ᴸA` pair `W`-invariantly with sections of `A`:
`g(w x)(f(w x)) = g(x)(f(x))`, so `ᴸA` carries the contragredient of the action on `A`.
Catalogue: rt-con-local-system-unramified-locus-cameral-cover. -/
theorem dualLocalSystem_pairing {W : Type*} [Group W] {X Y Λ : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [MulAction W X] [AddCommGroup Λ] (p : C(X, Y))
    (hp : ∀ (w : W) (x : X), p (w • x) = p x) (ρ : Representation ℤ W Λ) (S : Set Y)
    (V : TopologicalSpace.Opens (TopCat.of ↥Sᶜ)) (f : ((localSystem p hp ρ S).obj (op V) : Type))
    (g : ((dualLocalSystem p hp ρ S).obj (op V) : Type)) (w : W)
    (x : restrictedCover p hp Sᶜ ⁻¹' (V : Set ↥Sᶜ)) :
    g.1 ⟨w • x.1, show restrictedCover p hp Sᶜ (w • x.1) ∈ (V : Set ↥Sᶜ) by
        rw [show restrictedCover p hp Sᶜ (w • x.1) = restrictedCover p hp Sᶜ x.1 from
          Subtype.ext (hp w x.1.1)]; exact x.2⟩
      (f.1 ⟨w • x.1, show restrictedCover p hp Sᶜ (w • x.1) ∈ (V : Set ↥Sᶜ) by
        rw [show restrictedCover p hp Sᶜ (w • x.1) = restrictedCover p hp Sᶜ x.1 from
          Subtype.ext (hp w x.1.1)]; exact x.2⟩) = g.1 x (f.1 x) :=
  invariantSections_dual_pairing (restrictedCover p hp Sᶜ) (fun w x => Subtype.ext (hp w x.1)) ρ
    (V : Set ↥Sᶜ) f g w x

end AlgebraicGeometry.Cameral

namespace AlgebraicGeometry.FormalDiscGauge

/-- The gauge action `g · A = A − d g` of an additive group `M` (written multiplicatively)
on itself, for an additive map `d`. -/
abbrev additiveGaugeAction {M : Type} [AddCommGroup M] (d : M →+ M) :
    MulAction (Multiplicative M) M where
  smul g A := A - d g.toAdd
  one_smul A := show A - d (Multiplicative.toAdd 1) = A by simp
  mul_smul g h A := show A - d (g * h).toAdd = A - d h.toAdd - d g.toAdd by
    rw [toAdd_mul, map_add]; abel

/-- A finite shadow of the gauge presentation for the abelian group `H = ℤ/2`
(`Ad` trivial, `dlog = id`): connections `ZMod 2` (regular and meromorphic alike), `H(O) = 1`
inside `H(K) = ℤ/2` acting by `g · A = A − g`. -/
def zmodTwoGauge : FormalDiscGauge.{0} where
  arc := ↥(⊥ : Subgroup (Multiplicative (ZMod 2)))
  loop := Multiplicative (ZMod 2)
  arcToLoop := Subgroup.subtype _
  arcToLoop_injective := Subtype.val_injective
  regular := ZMod 2
  regularAction := letI := additiveGaugeAction (AddMonoidHom.id (ZMod 2))
    MulAction.compHom _ (Subgroup.subtype ⊥)
  meromorphic := ZMod 2
  meromorphicAction := additiveGaugeAction (AddMonoidHom.id (ZMod 2))
  adjoint := 1
  dlog g := g.toAdd
  dlog_mul _ _ := rfl
  smul_eq_adjoint_sub_dlog _ _ := rfl
  incl := id
  incl_injective := Function.injective_id
  incl_smul _ _ := rfl

/-- `LS^reg → LS^mer` is not full: the regular connections `0`, `1` are not gauge equivalent
under `H(O) = 1`, but their images are under `H(K) = ℤ/2` (`1 · 0 = 0 − 1 = 1`).
Catalogue: rt-con-natural-map-ls-reg-h-ls-mer-h. -/
theorem regularToMeromorphic_not_full : ¬ zmodTwoGauge.regularToMeromorphic.Full := by
  intro hfull
  let f : zmodTwoGauge.regularToMeromorphic.obj (ActionCategory.objEquiv _ _ (0 : ZMod 2)) ⟶
      zmodTwoGauge.regularToMeromorphic.obj (ActionCategory.objEquiv _ _ (1 : ZMod 2)) :=
    ⟨(Multiplicative.ofAdd (1 : ZMod 2) : Multiplicative (ZMod 2)),
      (by decide : (0 : ZMod 2) - 1 = 1)⟩
  obtain ⟨g, -⟩ := hfull.map_surjective f
  let a : ↥(⊥ : Subgroup (Multiplicative (ZMod 2))) := g.1
  have hg : (0 : ZMod 2) - a.1.toAdd = 1 := g.2
  rw [Subgroup.mem_bot.mp a.2] at hg
  exact absurd hg (by decide)

/-- `LS^reg → LS^mer` is faithful: `H(O) → H(K)` is injective, so distinct regular gauge
transformations stay distinct.
Catalogue: rt-con-natural-map-ls-reg-h-ls-mer-h. -/
theorem regularToMeromorphic_faithful (D : FormalDiscGauge.{0}) :
    D.regularToMeromorphic.Faithful where
  map_injective {_ _} _ _ h := Subtype.ext (D.arcToLoop_injective (congrArg Subtype.val h))

/-- The gauge action of `H(O)` on `𝔥[[t]]dt` is the restriction of the gauge action of `H(K)`:
`g · A = Ad_g A − dlog g` inside `𝔥((t))dt`.
Catalogue: rt-con-natural-map-ls-reg-h-ls-mer-h. -/
theorem incl_smul_eq_adjoint_sub_dlog (D : FormalDiscGauge.{0}) (g : D.arc) (A : D.regular) :
    D.incl (g • A) = D.adjoint (D.arcToLoop g) (D.incl A) - D.dlog (D.arcToLoop g) :=
  (D.incl_smul g A).trans (D.smul_eq_adjoint_sub_dlog _ _)

section AdditiveGauge

open PowerSeries LaurentSeries HahnSeries

/-- The derivative of `ℂ((t))` restricts to the derivative of `ℂ[[t]]`. -/
theorem laurentDerivative_coe (f : ℂ⟦X⟧) :
    LaurentSeries.derivative ℂ (f : ℂ⸨X⸩) = ((d⁄dX ℂ f : ℂ⟦X⟧) : ℂ⸨X⸩) := by
  ext n
  rw [LaurentSeries.derivative_apply, hasseDeriv_coeff, coeff_coe, coeff_coe]
  rcases n with m | m
  · simp only [Int.ofNat_eq_natCast]
    rw [if_neg (by omega), if_neg (by omega), coeff_derivative, Nat.cast_one]
    rw [show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast,
      Ring.choose_one_right, mul_comm]
    norm_num [nsmul_eq_mul]
  · rw [if_pos (Int.negSucc_lt_zero m)]
    rcases m with _ | m
    · simp
    · rw [if_pos (by omega), smul_zero]

/-- The gauge presentation for the smooth group scheme `H = 𝔾_a` at the test ring `ℂ`: the arc
group `H(O) = ℂ[[t]]` inside the loop group `H(K) = ℂ((t))`, acting on the connection forms
`ℂ[[t]]dt ⊆ ℂ((t))dt` by `g · A = A − dg` (for abelian `H = 𝔾_a`, `g (d + A) g⁻¹ = d + A − dg`:
`Ad` is trivial and `dlog = d/dt`); compatibility is that `d/dt` on `ℂ((t))` restricts to `d/dt`
on `ℂ[[t]]`.
See more: glc-ii-kac-moody-fle, §B.7.12, (B.15), with `H = 𝔾_a`.
Catalogue: rt-con-natural-map-ls-reg-h-ls-mer-h. -/
def additiveGauge : FormalDiscGauge.{0} where
  arc := Multiplicative ℂ⟦X⟧
  loop := Multiplicative ℂ⸨X⸩
  arcToLoop := AddMonoidHom.toMultiplicative (ofPowerSeries ℤ ℂ).toAddMonoidHom
  arcToLoop_injective := ofPowerSeries_injective
  regular := ℂ⟦X⟧
  regularAction := additiveGaugeAction (d⁄dX ℂ : ℂ⟦X⟧ →ₗ[ℂ] ℂ⟦X⟧).toAddMonoidHom
  meromorphic := ℂ⸨X⸩
  meromorphicAction := additiveGaugeAction (LaurentSeries.derivative ℂ).toAddMonoidHom
  adjoint := 1
  dlog g := LaurentSeries.derivative ℂ g.toAdd
  dlog_mul g h := by
    show LaurentSeries.derivative ℂ (g.toAdd + h.toAdd) =
      LaurentSeries.derivative ℂ g.toAdd + LaurentSeries.derivative ℂ h.toAdd
    rw [map_add]
  smul_eq_adjoint_sub_dlog _ _ := rfl
  incl := ofPowerSeries ℤ ℂ
  incl_injective := ofPowerSeries_injective
  incl_smul g A := by
    show ((A - d⁄dX ℂ g.toAdd : ℂ⟦X⟧) : ℂ⸨X⸩) =
      (A : ℂ⸨X⸩) - LaurentSeries.derivative ℂ (g.toAdd : ℂ⸨X⸩)
    rw [laurentDerivative_coe, coe_sub]

/-- The gauge formula in the model `H = 𝔾_a` at `ℂ`: `g ∈ H(O) = ℂ[[t]]` acts on
`A ∈ ℂ[[t]]dt` by `g · A = A − dg`.
Catalogue: rt-con-natural-map-ls-reg-h-ls-mer-h. -/
theorem additiveGauge_smul (g A : ℂ⟦X⟧) :
    (show additiveGauge.arc from Multiplicative.ofAdd g) • (show additiveGauge.regular from A) =
      (show additiveGauge.regular from A - d⁄dX ℂ g) :=
  rfl

end AdditiveGauge

end AlgebraicGeometry.FormalDiscGauge

namespace CategoryTheory.ShriekSheafFormalism

namespace HitchinAbelianization

/-- An object of the model over `X`, a degree `ofAdd d` and a trace function. -/
abbrev Model (X : Type) : Type := Multiplicative ℤ × (X → ℚ)

/-- `f^*` in the model, `(d, φ) ↦ (d, φ ∘ f)`, as a monoid map. -/
def modelPull {X Y : Type} (f : X ⟶ Y) : Model Y →* Model X :=
  (MonoidHom.id _).prodMap (MonoidHom.pi fun x => Pi.evalMonoidHom (fun _ : Y => ℚ) (f x))

/-- The shift `[n]` of the model, `(ofAdd d, φ) ↦ (ofAdd (d − n), φ)`. -/
def modelShift (X : Type) : ShiftMkCore (Discrete (Model X)) ℤ where
  F n := Discrete.functor fun p => ⟨(Multiplicative.ofAdd (-n) * p.1, p.2)⟩
  zero := Discrete.natIso fun p => eqToIso (Discrete.ext (Prod.ext
    (show Multiplicative.ofAdd (-(0 : ℤ)) * p.as.1 = p.as.1 by simp) rfl))
  add n m := Discrete.natIso fun p => eqToIso (Discrete.ext (Prod.ext
    (show Multiplicative.ofAdd (-(n + m)) * p.as.1 =
        Multiplicative.ofAdd (-m) * (Multiplicative.ofAdd (-n) * p.as.1) by
      rw [← mul_assoc, ← ofAdd_add, neg_add, add_comm]) rfl))
  assoc_hom_app _ _ _ _ := Subsingleton.elim _ _
  zero_add_hom_app _ _ := Subsingleton.elim _ _
  add_zero_hom_app _ _ := Subsingleton.elim _ _

/-- The function-level model of a sheaf formalism on `Type`. -/
def model : ShriekSheafFormalism (Type) where
  D X := Discrete (Model X)
  hasShift X := hasShiftMk _ _ (modelShift X)
  pull f := Discrete.monoidalFunctor (modelPull f)
  pushShriek f := Discrete.functor fun p => ⟨(p.1, fun y => ∑ᶠ x ∈ {x | f x = y}, p.2 x)⟩
  pullId _ := Discrete.natIso fun _ => Iso.refl _
  pullComp _ _ := Discrete.natIso fun _ => Iso.refl _
  pushShriekId _ := Discrete.natIso fun p => eqToIso (Discrete.ext (Prod.ext rfl
    (funext fun y => by simp)))

/-- The fibre sum along a bijection is evaluation at the preimage. -/
theorem finsum_fibre_equiv {X Y : Type} (e : X ≃ Y) (φ : X → ℚ) (y : Y) :
    ∑ᶠ x ∈ {x | e x = y}, φ x = φ (e.symm y) := by
  rw [show {x | e x = y} = {e.symm y} from Set.ext fun _ => e.eq_symm_apply.symm,
    finsum_mem_singleton]

/-- Translation by `c` on `ℤ`. -/
def addEquiv (c : ℤ) : ℤ ≃ ℤ where
  toFun n := n + c
  invFun n := n - c
  left_inv n := by simp
  right_inv n := by simp

/-- The translation family `(n, x) ↦ n + μ(x)` on `ℤ × C̃`. -/
def translateBy {Ct : Type} (μ : Ct → ℤ) : (ℤ ⊗ Ct : Type) ⟶ ℤ :=
  TypeCat.ofHom fun z : ℤ × Ct => z.1 + μ z.2

/-- `(n, x) ↦ (n + μ(x), x)` as a bijection. -/
def translateEquiv {Ct : Type} (μ : Ct → ℤ) : ℤ × Ct ≃ ℤ × Ct where
  toFun z := (z.1 + μ z.2, z.2)
  invFun z := (z.1 - μ z.2, z.2)
  left_inv z := by simp
  right_inv z := by simp

/-- `(n, x) ↦ (n + μ(x), x)` is an automorphism of `ℤ × C̃` over `C̃`. -/
instance isIso_lift_translateBy {Ct : Type} (μ : Ct → ℤ) :
    IsIso (lift (translateBy μ) (snd (ℤ : Type) Ct)) :=
  (isIso_iff_bijective _).mpr (translateEquiv μ).bijective

/-- `(pr₁, pr₂)` is an isomorphism (it is the identity). -/
instance isIso_lift_fst_snd {C : Type*} [Category C] [CartesianMonoidalCategory C] (X Y : C) :
    IsIso (lift (fst X Y) (snd X Y)) := by
  rw [lift_fst_snd]
  infer_instance

end HitchinAbelianization

open HitchinAbelianization

/-- The push-forward `(^LTrans)_*` agrees with the integral transform whose kernel is the
structure sheaf of the graph, `q_*(p^*K ⊗ O)` (`abelianizedHeckeFunctor`), in every formalism.
Catalogue: rt-con-abelianized-hecke-functor-l-ab-h-x-c. -/
theorem abelianizedHeckePushforward_iso_kernel {C : Type*} [Category C]
    [CartesianMonoidalCategory C] (F : ShriekSheafFormalism C) {Higgs : C} (trans : Higgs ≅ Higgs) :
    Nonempty (F.abelianizedHeckeFunctor trans ≅ F.abelianizedHeckePushforward trans) :=
  ⟨Functor.isoWhiskerRight (F.pullId Higgs) (tensorRight (𝟙_ _) ⋙ F.pushShriek trans.hom) ≪≫
    Functor.leftUnitor _ ≪≫
    Functor.isoWhiskerRight (rightUnitorNatIso _) (F.pushShriek trans.hom) ≪≫
    Functor.leftUnitor _⟩

/-- Degenerate case: the identity automorphism gives the identity functor, in every formalism.
Catalogue: rt-con-abelianized-hecke-functor-l-ab-h-x-c. -/
theorem abelianizedHeckePushforward_refl {C : Type*} [Category C] [CartesianMonoidalCategory C]
    (F : ShriekSheafFormalism C) (Higgs : C) :
    Nonempty (F.abelianizedHeckePushforward (Iso.refl Higgs) ≅ 𝟭 _) :=
  ⟨F.pushShriekId Higgs⟩

/-- In the model, translating by `1` on `ℤ` moves a trace function forward:
`(Trans)_* φ = φ(· − 1)`.
Catalogue: rt-con-abelianized-hecke-functor-l-ab-h-x-c. -/
theorem abelianizedHeckePushforward_model (d : Multiplicative ℤ) (φ : ℤ → ℚ) :
    (model.abelianizedHeckePushforward (addEquiv 1).toIso).obj (⟨(d, φ)⟩ : Discrete (Model ℤ)) =
      (⟨(d, fun y => φ (y - 1))⟩ : Discrete (Model ℤ)) :=
  Discrete.ext (Prod.ext rfl (funext fun y => finsum_fibre_equiv (addEquiv 1) φ y))

/-- In the model, `^L_ab H_μ` for the family `(n, x̃) ↦ n + μ(x̃)` sends `φ` to
`(n, x̃) ↦ φ(n − μ(x̃))`.
Catalogue: rt-con-abelianized-hecke-operator-l-ab-h-d-b-coh. -/
theorem abelianizedHeckeOperator_model {Ct : Type} (μ : Ct → ℤ) (d : Multiplicative ℤ)
    (φ : ℤ → ℚ) :
    (model.abelianizedHeckeOperator (translateBy μ)).obj (⟨(d, φ)⟩ : Discrete (Model ℤ)) =
      (⟨(d, fun z : ℤ × Ct => φ (z.1 - μ z.2))⟩ : Discrete (Model (ℤ × Ct))) :=
  Discrete.ext (Prod.ext rfl (funext fun y =>
    finsum_fibre_equiv (translateEquiv μ) (fun z => φ z.1) y))

/-- Degenerate case `μ = 0`: for the trivial family `^LTrans_0 = pr₁` the operator is `pr₁^*`,
in every formalism.
Catalogue: rt-con-abelianized-hecke-operator-l-ab-h-d-b-coh. -/
theorem abelianizedHeckeOperator_fst {C : Type*} [Category C] [CartesianMonoidalCategory C]
    (F : ShriekSheafFormalism C) (Higgs Ct : C) :
    Nonempty (F.abelianizedHeckeOperator (fst Higgs Ct) ≅ F.pull (fst Higgs Ct)) :=
  ⟨Functor.isoWhiskerLeft _ (eqToIso (congrArg F.pushShriek lift_fst_snd) ≪≫
    F.pushShriekId _) ≪≫ Functor.rightUnitor _⟩

/-- In the model, `^L_ab H_μ` restricted to `^LHiggs × {x̃}` is `^L_ab H^{μ,x̃} = (Trans^{μ,x̃})_*`,
the push-forward along translation by `μ(x̃)`.
Catalogue: rt-con-abelianized-hecke-operator-l-ab-h-d-b-coh. -/
theorem abelianizedHeckeOperator_restrict_model {Ct : Type} (μ : Ct → ℤ) (x₀ : Ct)
    (d : Multiplicative ℤ) (φ : ℤ → ℚ) :
    (model.pull (TypeCat.ofHom fun n : ℤ => ((n, x₀) : ℤ × Ct) : (ℤ : Type) ⟶ ℤ ⊗ Ct)).obj
        ((model.abelianizedHeckeOperator (translateBy μ)).obj (⟨(d, φ)⟩ : Discrete (Model ℤ))) =
      (model.abelianizedHeckePushforward (addEquiv (μ x₀)).toIso).obj
        (⟨(d, φ)⟩ : Discrete (Model ℤ)) :=
  Discrete.ext (Prod.ext rfl (funext fun n =>
    (finsum_fibre_equiv (translateEquiv μ) (fun z => φ z.1) (n, x₀)).trans
      (finsum_fibre_equiv (addEquiv (μ x₀)) φ n).symm))

/-- In the model, with `^LHecke = ℤ`, `p = 𝟙`, `q` translation by `1` and kernel `ψ`, the
classical-limit Hecke functor weights by the kernel on `^LHecke` and pushes along `q`:
`φ ↦ (y ↦ φ(y − 1) ψ(y − 1))`.
Catalogue: rt-con-classical-limit-hecke-functor-lh-x. -/
theorem classicalLimitHeckeFunctor_model (d : Multiplicative ℤ) (φ ψ : ℤ → ℚ) :
    (model.classicalLimitHeckeFunctor (𝟙 (ℤ : Type)) (addEquiv 1).toIso.hom
        (⟨(1, ψ)⟩ : Discrete (Model ℤ))).obj (⟨(d, φ)⟩ : Discrete (Model ℤ)) =
      (⟨(d, fun y => φ (y - 1) * ψ (y - 1))⟩ : Discrete (Model ℤ)) :=
  Discrete.ext (Prod.ext (mul_one d) (funext fun y =>
    finsum_fibre_equiv (addEquiv 1) (fun x => φ x * ψ x) y))

/-- Degenerate case: with `p = q = 𝟙` and the unit kernel the classical-limit Hecke functor is
the identity, in every formalism.
Catalogue: rt-con-classical-limit-hecke-functor-lh-x. -/
theorem classicalLimitHeckeFunctor_trivial {C : Type*} [Category C]
    [CartesianMonoidalCategory C] (F : ShriekSheafFormalism C) (Bun : C) :
    Nonempty (F.classicalLimitHeckeFunctor (𝟙 Bun) (𝟙 Bun) (𝟙_ _) ≅ 𝟭 _) :=
  ⟨Functor.isoWhiskerRight (F.pullId Bun) (tensorRight (𝟙_ _) ⋙ F.pushShriek (𝟙 Bun)) ≪≫
    Functor.leftUnitor _ ≪≫
    Functor.isoWhiskerRight (rightUnitorNatIso _) (F.pushShriek (𝟙 Bun)) ≪≫
    Functor.leftUnitor _ ≪≫ F.pushShriekId Bun⟩

end CategoryTheory.ShriekSheafFormalism
