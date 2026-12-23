import Canon.RepresentationTheory.GeometricLanglands.Whittaker.Clean
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Algebra.Ring.Rat
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.NormNum.Eq
import Mathlib.Tactic.Ring

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj

noncomputable section

namespace CleanSanity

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
      rw [← _root_.mul_assoc, ← ofAdd_add, neg_add, add_comm]) rfl))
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

/-- An additive monoid as an additive monoid object of `Type`. -/
@[reducible] def addMonObjOfAddMonoid (M : Type) [AddMonoid M] : AddMonObj M where
  zero := ↾fun _ => 0
  add := ↾fun p => p.1 + p.2
  zero_add := by ext ⟨_, x⟩; exact zero_add x
  add_zero := by ext ⟨x, _⟩; exact add_zero x
  add_assoc := by ext ⟨⟨x, y⟩, z⟩; exact _root_.add_assoc x y z

/-- A monoid as a monoid object of `Type`. -/
@[reducible] def monObjOfMonoid (M : Type) [Monoid M] : MonObj M where
  one := ↾fun _ => 1
  mul := ↾fun p => p.1 * p.2
  one_mul := by ext ⟨_, x⟩; exact _root_.one_mul x
  mul_one := by ext ⟨x, _⟩; exact _root_.mul_one x
  mul_assoc := by ext ⟨⟨x, y⟩, z⟩; exact _root_.mul_assoc x y z

attribute [local instance] addMonObjOfAddMonoid monObjOfMonoid

/-- An action of a monoid `M` on a type, as a module object of `Type`. -/
@[reducible] def modOfAct {M : Type} [Monoid M] (X : Type) (act : M → X → X)
    (h1 : ∀ x, act 1 x = x) (hmul : ∀ a b x, act (a * b) x = act a (act b x)) : ModObj M X where
  smul := ↾fun (p : M × X) => act p.1 p.2
  one_smul := by ext p; exact h1 p.2
  mul_smul := by ext p; exact hmul p.1.1 p.1.2 p.2

/-- The additive character `ψ(x) = (−1)^x` of `𝔽₂`. -/
def psi : Fin 2 → ℚ := fun x => if x = 0 then 1 else -1

/-- The Artin–Schreier sheaf `L_ψ` on `𝔾_a = 𝔽₂` in the model. -/
def psiSheaf : model.NontrivialCharacterSheaf (Fin 2) where
  obj := (⟨(1, psi)⟩ : Discrete _)
  addIso := eqToIso (Discrete.ext (Prod.ext (_root_.mul_one 1).symm (funext fun p =>
    show psi (p.1 + p.2) = psi p.1 * psi p.2 from
      (by
        intro a b
        fin_cases a <;> fin_cases b
        all_goals norm_num [psi]
        all_goals rfl : ∀ a b : Fin 2, psi (a + b) = psi a * psi b) p.1 p.2)))
  zeroIso := eqToIso (Discrete.ext (Prod.ext rfl (funext fun _ => rfl)))
  nontrivial := ⟨fun e => by
    have h := congrFun (congrArg _root_.Prod.snd (Discrete.eq_of_hom e.hom)) 1
    change psi 1 = 1 at h
    norm_num [psi] at h⟩

/-- The upper unipotent `N = {x ↦ x + b}` of `GL₂(𝔽₂)`, a copy of `𝔽₂`. -/
abbrev Upper : Type := Multiplicative (Fin 2)

/-- The lower unipotent `N⁻ = {x ↦ x/(cx + 1)}` of `GL₂(𝔽₂)`, a copy of `𝔽₂`. -/
def Lower : Type := Multiplicative (Fin 2)

/-- `N⁻` is a group. -/
instance : CommGroup Lower := inferInstanceAs (CommGroup (Multiplicative (Fin 2)))
/-- `N⁻` is finite. -/
instance : Fintype Lower := inferInstanceAs (Fintype (Multiplicative (Fin 2)))
/-- `N⁻` has decidable equality. -/
instance : DecidableEq Lower := inferInstanceAs (DecidableEq (Multiplicative (Fin 2)))

/-- The generator `b = 1` of `N`. -/
def upperGen : Upper := Multiplicative.ofAdd 1
/-- The generator `c = 1` of `N⁻`. -/
def lowerGen : Lower := (Multiplicative.ofAdd (1 : Fin 2) : Multiplicative (Fin 2))

/-- `N` on `P¹(𝔽₂) = {0, 1, ∞ = 2}`: `x ↦ x + 1` swaps `0, 1` and fixes `∞`. -/
def upperAct (b : Upper) (x : Fin 3) : Fin 3 := if b = 1 then x else ![1, 0, 2] x
/-- `N⁻` on `P¹(𝔽₂)`: `x ↦ x/(x + 1)` fixes `0` and swaps `1, ∞`. -/
def lowerAct (c : Lower) (x : Fin 3) : Fin 3 := if c = 1 then x else ![0, 2, 1] x

/-- The `N`-action on `P¹(𝔽₂)`. -/
instance upperMod : ModObj Upper (Fin 3) :=
  modOfAct _ upperAct (fun _ => if_pos rfl) (by decide)
/-- The `N⁻`-action on `P¹(𝔽₂)`. -/
instance lowerMod : ModObj Lower (Fin 3) :=
  modOfAct _ lowerAct (fun _ => if_pos rfl) (by decide)

/-- The character `ψ : N⁻ ≅ 𝔾_a(𝔽₂)`. -/
def psiL : Lower ⟶ Fin 2 := ↾fun c => if c = 1 then 0 else 1

/-- The point `a : pt → P¹(𝔽₂)`. -/
def pointAt (a : Fin 3) : 𝟙_ Type ⟶ Fin 3 := ↾fun _ => a

/-- The line `det n = ℓ` on the point, value `2`, degree `0`. -/
def ell : model.D (𝟙_ Type) := (⟨(1, fun _ => 2)⟩ : Discrete _)

/-- The skyscraper `δ_a` in degree `0`. -/
def delta (a : Fin 3) : model.D (Fin 3) := (⟨(1, fun x => if x = a then 1 else 0)⟩ : Discrete _)

/-- Sums over `N`. -/
theorem sum_upper (f : Upper → ℚ) : ∑ a, f a = f 1 + f upperGen := by
  rw [← Fintype.sum_equiv Multiplicative.ofAdd (fun i : Fin 2 => f (Multiplicative.ofAdd i)) f
    (fun _ => rfl), Fin.sum_univ_two]
  rfl

/-- Sums over `N⁻`. -/
theorem sum_lower (f : Lower → ℚ) : ∑ a, f a = f 1 + f lowerGen :=
  (Fintype.sum_equiv (Multiplicative.ofAdd : Fin 2 ≃ Multiplicative (Fin 2))
    (fun i => f (Multiplicative.ofAdd i)) f (fun _ => rfl)).symm.trans (Fin.sum_univ_two _)

/-- `ψ(1) = 0`. -/
@[simp] theorem psiL_one : psiL 1 = 0 := by decide
/-- `ψ(c) = 1`. -/
@[simp] theorem psiL_gen : psiL lowerGen = 1 := by decide

/-- `ψ(0) = 1`. -/
theorem psi_zero : psi 0 = 1 := if_pos rfl
/-- `ψ(1) = −1`. -/
theorem psi_one : psi 1 = -1 := if_neg (by decide)

/-- The values of `e_ψ = ψ^*L`. -/
@[simp] theorem ePsi_apply (c : Lower) :
    ((model.pull psiL).obj psiSheaf.obj).as.2 c = psi (psiL c) := rfl

/-- The unit of `D(X)`. -/
@[simp] theorem unit_as (X : Type) : (𝟙_ (model.D X)).as = (1, 1) := rfl

/-- `f^*` unfolded. -/
@[simp] theorem pull_as {X Y : Type} (f : X ⟶ Y) (M : model.D Y) :
    ((model.pull f).obj M).as = (M.as.1, fun x => M.as.2 (f x)) := rfl

/-- `⊗ det(n[1])` unfolded. -/
@[simp] theorem detTwist_as {Y : Type} (ℓ : model.D (𝟙_ Type)) (d : ℕ) (M : model.D Y) :
    ((model.detTwist ℓ d Y).obj M).as =
      (Multiplicative.ofAdd (-(d : ℤ)) * (M.as.1 * ℓ.as.1), fun y => M.as.2 y * ℓ.as.2 ⟨⟩) :=
  rfl

/-- Agreement (sheaf–function dictionary): in the function model `K ⋆! M` has trace function
`y ↦ Σ_{n·x = y} K(n) M(x)`, a finite sum over `N × Y`, the action entering through `γ[N, Y]`.
Catalogue: rt-con-compactly-supported-n-averaging-functor-f-cn-f-det-2. -/
theorem conv_apply {N Y : Type} [MonObj N] [ModObj N Y] [Fintype N] [Fintype Y] [DecidableEq Y]
    (K : model.D N) (M : model.D Y) (y : Y) :
    ((model.shriekConvolution N Y K).obj M).as.2 y =
      ∑ a : N, ∑ b : Y, if γ[N, Y] (a, b) = y then K.as.2 a * M.as.2 b else 0 := by
  classical
  show ∑ᶠ p ∈ {p : N × Y | γ[N, Y] p = y}, K.as.2 p.1 * M.as.2 p.2 = _
  rw [finsum_mem_def, finsum_eq_sum_of_fintype, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases h : γ[N, Y] (a, b) = y
  · rw [if_pos h, Set.indicator_of_mem (show ((a, b) : N × Y) ∈ {p : N × Y | γ[N, Y] p = y}
      from h)]
  · rw [if_neg h, Set.indicator_of_notMem (show ((a, b) : N × Y) ∉ {p : N × Y | γ[N, Y] p = y}
      from h)]

/-- The degree of `K ⋆! M`. -/
@[simp] theorem conv_fst {N Y : Type} [MonObj N] [ModObj N Y] (K : model.D N) (M : model.D Y) :
    ((model.shriekConvolution N Y K).obj M).as.1 = K.as.1 * M.as.1 := rfl

/-- The delta sheaf `a_!ℚ` at a point. -/
@[simp] theorem delta_point_as (a : Fin 3) :
    ((model.pushShriek (pointAt a)).obj (𝟙_ _)).as = (1, fun y => if a = y then 1 else 0) := by
  classical
  refine Prod.ext rfl (funext fun y => ?_)
  show ∑ᶠ x ∈ {x : PUnit | a = y}, (1 : ℚ) = _
  rw [finsum_mem_def, finsum_eq_sum_of_fintype]
  by_cases h : a = y
  · simp only [Finset.univ_unique, PUnit.default_eq_unit, h, Set.ofPred_true, Set.mem_univ,
      Set.indicator_of_mem, Finset.sum_const, Finset.card_singleton, one_smul, ↓reduceIte]
  · simp only [Finset.univ_unique, PUnit.default_eq_unit, h, Set.ofPred_false,
      Set.mem_empty_iff_false, not_false_eq_true, Set.indicator_of_notMem, Finset.sum_const_zero,
      ↓reduceIte]

/-- `K ⋆! M` for the `N`-action on `P¹(𝔽₂)`. -/
theorem conv_upper (K : model.D Upper) (M : model.D (Fin 3)) (y : Fin 3) :
    ((model.shriekConvolution Upper (Fin 3) K).obj M).as.2 y =
      ∑ a : Upper, ∑ b : Fin 3, if upperAct a b = y then K.as.2 a * M.as.2 b else 0 :=
  conv_apply K M y

/-- `K ⋆! M` for the `N⁻`-action on `P¹(𝔽₂)`. -/
theorem conv_lower (K : model.D Lower) (M : model.D (Fin 3)) (y : Fin 3) :
    ((model.shriekConvolution Lower (Fin 3) K).obj M).as.2 y =
      ∑ a : Lower, ∑ b : Fin 3, if lowerAct a b = y then K.as.2 a * M.as.2 b else 0 :=
  conv_apply K M y

/-- Computation: on `P¹(𝔽₂)`, `C_N ⋆! δ_0 ⊗ det(n[1])^{⊗2} = 4·(δ_0 + δ_1)[2]`:
the `N`-orbit of `0`, twisted twice by `det(n[1]) = ℓ[1]` with `ℓ = 2`.
Catalogue: rt-con-compactly-supported-n-averaging-functor-f-cn-f-det-2. -/
theorem compactAveraging_delta :
    (model.compactAveraging Upper (Fin 3) ell 1).obj (delta 0) =
      (⟨(Multiplicative.ofAdd (-2), fun y => if y = 2 then 0 else 4)⟩ : model.D (Fin 3)) := by
  refine Discrete.ext (Prod.ext ?_ (funext fun y => ?_))
  · rfl
  · simp only [ShriekSheafFormalism.compactAveraging, Functor.comp_obj, detTwist_as, conv_upper,
      sum_upper, Fin.sum_univ_three]
    fin_cases y <;>
      simp +decide only [unit_as, Pi.one_apply, delta, ell, ↓reduceIte] <;>
      norm_num

/-- Characterisation (it lands in `D(Y)^N`): for every `M`, `C_N ⋆! M ⊗ det(n[1])^{⊗2}` takes
the same value at the two points `0, 1` of an `N`-orbit.
Catalogue: rt-con-compactly-supported-n-averaging-functor-f-cn-f-det-2. -/
theorem compactAveraging_apply_zero_eq_one (M : model.D (Fin 3)) :
    ((model.compactAveraging Upper (Fin 3) ell 1).obj M).as.2 0 =
      ((model.compactAveraging Upper (Fin 3) ell 1).obj M).as.2 1 := by
  simp only [ShriekSheafFormalism.compactAveraging, Functor.comp_obj, detTwist_as, conv_upper,
    sum_upper, Fin.sum_univ_three]
  simp +decide only [unit_as, Pi.one_apply, ell, ↓reduceIte]
  ring

/-- The trivial group `N = pt` acting trivially on `P¹(𝔽₂)`. -/
instance punitMod : ModObj PUnit (Fin 3) :=
  modOfAct _ (fun _ x => x) (fun _ => rfl) (fun _ _ _ => rfl)

/-- Degenerate case: for the trivial group `N = pt` acting trivially, the trivial line `ℓ = 𝟙`
and `d = 0`, `C_N ⋆! M ⊗ det(n[1])^{⊗2} = M` for every `M` on `P¹(𝔽₂)`.
Catalogue: rt-con-compactly-supported-n-averaging-functor-f-cn-f-det-2. -/
theorem compactAveraging_punit_unit_zero (M : model.D (Fin 3)) :
    (model.compactAveraging PUnit (Fin 3) (𝟙_ _) 0).obj M = M := by
  refine Discrete.ext (Prod.ext ?_ (funext fun y => ?_))
  · simp only [ShriekSheafFormalism.compactAveraging, Functor.comp_obj, detTwist_as, conv_fst,
      unit_as, Nat.cast_zero, neg_zero, ofAdd_zero, _root_.one_mul, _root_.mul_one]
  · simp only [ShriekSheafFormalism.compactAveraging, Functor.comp_obj, detTwist_as, conv_apply,
      unit_as, Pi.one_apply, _root_.one_mul, _root_.mul_one, Fintype.sum_unique]
    exact Finset.sum_ite_eq' _ _ _ |>.trans (if_pos (Finset.mem_univ _))

/-- Characterisation (it lands in `D(Y)^{N⁻,ψ}`): for every `M`, `e_ψ ⋆! M` changes sign across
the free `N⁻`-orbit `{1, ∞}`, by `L(ψ(c)) = −1`.
Catalogue: rt-con-compactly-supported-whittaker-averaging-functor-e-adjunction. -/
theorem whittakerConvolution_apply_two (M : model.D (Fin 3)) :
    ((model.whittakerConvolution (Fin 3) psiL psiSheaf).obj M).as.2 2 =
      -((model.whittakerConvolution (Fin 3) psiL psiSheaf).obj M).as.2 1 := by
  simp only [ShriekSheafFormalism.whittakerConvolution, conv_lower, sum_lower, Fin.sum_univ_three]
  simp +decide only [ePsi_apply, psiL_one, psiL_gen, psi_zero, psi_one, ↓reduceIte]
  ring

/-- Characterisation (cleanness mechanism): for every `M`, `e_ψ ⋆! M` vanishes at `0`, the point
of `P¹(𝔽₂)` whose stabiliser `N⁻` meets `ψ` nontrivially.
Catalogue: rt-con-compactly-supported-whittaker-averaging-functor-e-adjunction. -/
theorem whittakerConvolution_apply_zero (M : model.D (Fin 3)) :
    ((model.whittakerConvolution (Fin 3) psiL psiSheaf).obj M).as.2 0 = 0 := by
  simp only [ShriekSheafFormalism.whittakerConvolution, conv_lower, sum_lower, Fin.sum_univ_three]
  simp +decide only [ePsi_apply, psiL_one, psiL_gen, psi_zero, psi_one, ↓reduceIte]
  ring

/-- Computation: `Dist_{G/B}(N⁻,ψ)` on `P¹(𝔽₂)` is `e_ψ` on the orbit `N⁻·∞ = {∞, 1}` (`1` at `∞`,
`L(ψ(c)) = −1` at `c·∞ = 1`) extended by `0` to the fixed point `0`, in degree `0`.
Catalogue: rt-con-clean-distribution-distg-b-g-b. -/
theorem cleanDistribution_eq :
    model.cleanDistribution psiL psiSheaf (pointAt 2) =
      (⟨(1, fun y => if y = 0 then 0 else if y = 1 then -1 else 1)⟩ : model.D (Fin 3)) := by
  refine Discrete.ext (Prod.ext ?_ (funext fun y => ?_))
  · rfl
  · simp only [ShriekSheafFormalism.cleanDistribution, ShriekSheafFormalism.whittakerConvolution,
      conv_lower, sum_lower, Fin.sum_univ_three]
    fin_cases y <;>
      simp +decide only [ePsi_apply, psiL_one, psiL_gen, psi_zero, psi_one, delta_point_as,
        ↓reduceIte] <;>
      norm_num

/-- Degenerate base point: based at the `N⁻`-fixed point `0`, where `ψ` is nontrivial on the
stabiliser, `e_ψ ⋆! δ_0 = 0` (`L(ψ(1)) + L(ψ(c)) = 1 − 1`).
Catalogue: rt-con-clean-distribution-distg-b-g-b. -/
theorem cleanDistribution_fixedPoint :
    (model.cleanDistribution psiL psiSheaf (pointAt 0)).as.2 = 0 := by
  funext y
  simp only [ShriekSheafFormalism.cleanDistribution, ShriekSheafFormalism.whittakerConvolution,
    conv_lower, sum_lower, Fin.sum_univ_three]
  fin_cases y <;>
    simp +decide only [ePsi_apply, psiL_one, psiL_gen, psi_zero, psi_one, delta_point_as,
      Pi.zero_apply, ↓reduceIte] <;>
    norm_num

/-- Computation: `Ξ = C_N ⋆! Dist ⊗ det(n[1])` on `P¹(𝔽₂)` is `(−2, −2, 4)` at `(0, 1, ∞)`,
in degree `−1`: `N` sums `Dist` over `{0, 1}` and doubles it at `∞`, and `det(n[1])` enters once.
Catalogue: rt-con-n-equivariant-d-module-g-b. -/
theorem bigProjectiveSheaf_eq :
    model.bigProjectiveSheaf Upper psiL psiSheaf (pointAt 2) ell 1 =
      (⟨(Multiplicative.ofAdd (-1), fun y => if y = 2 then 4 else -2)⟩ : model.D (Fin 3)) := by
  refine Discrete.ext (Prod.ext ?_ (funext fun y => ?_))
  · rfl
  · simp only [ShriekSheafFormalism.bigProjectiveSheaf, ShriekSheafFormalism.cleanDistribution,
      ShriekSheafFormalism.whittakerConvolution, detTwist_as, conv_upper, conv_lower, sum_upper,
      sum_lower, Fin.sum_univ_three]
    fin_cases y <;>
      simp +decide only [ePsi_apply, psiL_one, psiL_gen, psi_zero, psi_one, unit_as, Pi.one_apply,
        delta_point_as, ell, ↓reduceIte] <;>
      norm_num

/-- The Euler characteristic `Σ_y Ξ(y)` vanishes, as `RΓ_c(N⁻, e_ψ) = 0` for the nontrivial
character (`Ξ` with the constant sheaf in place of `e_ψ`, or `δ_∞` in place of `Dist`, fails).
Catalogue: rt-con-n-equivariant-d-module-g-b. -/
theorem bigProjectiveSheaf_sum :
    ∑ y, (model.bigProjectiveSheaf Upper psiL psiSheaf (pointAt 2) ell 1).as.2 y = 0 := by
  simp only [ShriekSheafFormalism.bigProjectiveSheaf, ShriekSheafFormalism.cleanDistribution,
    ShriekSheafFormalism.whittakerConvolution, detTwist_as, conv_upper, conv_lower, sum_upper,
    sum_lower, Fin.sum_univ_three]
  simp +decide only [ePsi_apply, psiL_one, psiL_gen, psi_zero, psi_one, unit_as, Pi.one_apply,
    delta_point_as, ell, ↓reduceIte]
  norm_num

/-- Degenerate case: for the trivial line `ℓ = 𝟙` and `d = 0`, `Ξ = C_N ⋆! Dist`, for every
`N`- and `N⁻`-space `Y`, `ψ`, `L` and point in the model.
Catalogue: rt-con-n-equivariant-d-module-g-b. -/
theorem bigProjectiveSheaf_unit_zero {N Nm Y Ga : Type} [MonObj N] [ModObj N Y] [MonObj Nm]
    [ModObj Nm Y] [AddMonObj Ga] (ψ : Nm ⟶ Ga) (L : model.NontrivialCharacterSheaf Ga)
    (o : 𝟙_ Type ⟶ Y) :
    model.bigProjectiveSheaf N ψ L o (𝟙_ _) 0 =
      (model.shriekConvolution N Y (𝟙_ _)).obj (model.cleanDistribution ψ L o) := by
  refine Discrete.ext (Prod.ext ?_ (funext fun y => ?_))
  · simp only [ShriekSheafFormalism.bigProjectiveSheaf, detTwist_as, unit_as, Nat.cast_zero,
      neg_zero, ofAdd_zero, _root_.one_mul, _root_.mul_one]
  · simp only [ShriekSheafFormalism.bigProjectiveSheaf, detTwist_as, unit_as, Pi.one_apply,
      _root_.mul_one]

/-- Degenerate case: for every pairing `ev : C ⥤ C ⥤ V` the identity functor is its own dual,
`ev(c, d) ≅ ev(c, d)`.
Catalogue: rt-con-right-adjoint-forgetful-functor-kl-dual-functor. -/
theorem nonempty_pairingTranspose_id {C V : Type*} [Category C] [Category V]
    (ev : C ⥤ C ⥤ V) : Nonempty (Functor.PairingTranspose ev ev (𝟭 C) (𝟭 C)) :=
  ⟨⟨Iso.refl _⟩⟩

/-- The pairing `(m, n) ↦ m + k·n` on the discrete category `ℕ`. -/
def addPairing (k : ℕ) : Discrete ℕ ⥤ Discrete ℕ ⥤ Discrete ℕ :=
  Discrete.functor fun m => Discrete.functor fun n => ⟨m + k * n⟩

/-- Translation `n ↦ n + j` on the discrete category `ℕ`. -/
def translate (j : ℕ) : Discrete ℕ ⥤ Discrete ℕ := Discrete.functor fun n => ⟨n + j⟩

/-- For the pairing `ev(m, n) = m + n`, translation by `1` is its own dual:
`m + (n + 1) = (m + 1) + n`.
Catalogue: rt-con-right-adjoint-forgetful-functor-kl-dual-functor. -/
theorem nonempty_pairingTranspose_translate :
    Nonempty (Functor.PairingTranspose (addPairing 1) (addPairing 1) (translate 1) (translate 1)) :=
  ⟨⟨Discrete.natIso fun m => Discrete.natIso fun n =>
    eqToIso (Discrete.ext (show m.as + 1 * (n.as + 1) = m.as + 1 + 1 * n.as by omega))⟩⟩

/-- Non-instance: for `ev(m, n) = m + n` the identity is not dual to translation by `1`
(`0 + 0 ≠ (0 + 1) + 0`).
Catalogue: rt-con-right-adjoint-forgetful-functor-kl-dual-functor. -/
theorem isEmpty_pairingTranspose_id :
    IsEmpty (Functor.PairingTranspose (addPairing 1) (addPairing 1) (translate 1) (𝟭 _)) :=
  ⟨fun t => by
    have h : (0 : ℕ) + 1 * 0 = 0 + 1 + 1 * 0 := Discrete.eq_of_hom ((t.iso.app ⟨0⟩).hom.app ⟨0⟩)
    omega⟩

/-- For the asymmetric pairing `ev(m, n) = m + 2n`, the dual of translation by `2` is translation
by `1`, on the second slot: `m + 2(n + 1) = (m + 2) + 2n`.
Catalogue: rt-con-right-adjoint-forgetful-functor-kl-dual-functor. -/
theorem nonempty_pairingTranspose_translate_two :
    Nonempty (Functor.PairingTranspose (addPairing 2) (addPairing 2) (translate 2) (translate 1)) :=
  ⟨⟨Discrete.natIso fun m => Discrete.natIso fun n =>
    eqToIso (Discrete.ext (show m.as + 2 * (n.as + 1) = m.as + 2 + 2 * n.as by omega))⟩⟩

open Matrix

/-- The dot-product pairing `ev(c, c') = c ⬝ᵥ c'` on the discrete category of `ℚ^X`. -/
def dotPairing (X : Type) [Fintype X] : Discrete (X → ℚ) ⥤ Discrete (X → ℚ) ⥤ Discrete ℚ :=
  Discrete.functor fun c => Discrete.functor fun c' => ⟨c ⬝ᵥ c'⟩

/-- The linear map `c ↦ A *ᵥ c` as a functor of discrete categories. -/
def mulVecFunctor {X Y : Type} [Fintype X] (A : Matrix Y X ℚ) :
    Discrete (X → ℚ) ⥤ Discrete (Y → ℚ) :=
  Discrete.functor fun c => ⟨A *ᵥ c⟩

/-- The orbit map `P¹(𝔽₂) → N\P¹(𝔽₂)`, `{0, 1} ↦ 0`, `{∞} ↦ 1`. -/
def orbitOf : Fin 3 → Fin 2 := ![0, 0, 1]

/-- `oblv : ℚ^{N\P¹(𝔽₂)} → ℚ^{P¹(𝔽₂)}`, an `N`-invariant function seen as a function,
i.e. pull-back along the orbit map (injective: the analogue of `oblv` being fully faithful). -/
def oblvMatrix : Matrix (Fin 3) (Fin 2) ℚ := Matrix.of fun y o => if orbitOf y = o then 1 else 0

/-- The dual of `oblv` is averaging: for the dot-product pairings (the self-dualities of
`ℚ^{N\P¹(𝔽₂)}` and `ℚ^{P¹(𝔽₂)}`), `⟨c, Av d⟩ = ⟨oblv c, d⟩` with `Av = oblvᵀ`, the sum of a
function over each `N`-orbit: the decategorified `Av^{L+(N')}_* ≃ (oblv_{L+(N')})^∨`.
See more: Gaitsgory et al., *GLC II: Kac–Moody localization and the FLE*, §12.5.2, unnumbered
  (p. 146).
Catalogue: rt-con-right-adjoint-forgetful-functor-kl-dual-functor. -/
def averagingTranspose :
    Functor.PairingTranspose (dotPairing (Fin 2)) (dotPairing (Fin 3))
      (mulVecFunctor oblvMatrix) (mulVecFunctor oblvMatrixᵀ) where
  iso := Discrete.natIso fun c => Discrete.natIso fun d => eqToIso (Discrete.ext
    (show c.as ⬝ᵥ (oblvMatrixᵀ *ᵥ d.as) = (oblvMatrix *ᵥ c.as) ⬝ᵥ d.as by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]))

/-- Computation: the dual functor `Av = oblvᵀ` sums over `N`-orbits, `(a, b, c) ↦ (a + b, c)`.
Catalogue: rt-con-right-adjoint-forgetful-functor-kl-dual-functor. -/
theorem averaging_apply (d : Fin 3 → ℚ) :
    oblvMatrixᵀ *ᵥ d = ![d 0 + d 1, d 2] := by
  funext o
  fin_cases o
  · simp only [mulVec, dotProduct, oblvMatrix, orbitOf, Fin.isValue, Fin.zero_eta,
      transpose_apply, of_apply, Fin.sum_univ_three, cons_val_zero, ↓reduceIte, _root_.one_mul,
      cons_val_one, cons_val, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, zero_mul, add_zero,
      Nat.succ_eq_add_one, Nat.reduceAdd]
  · simp only [mulVec, dotProduct, oblvMatrix, orbitOf, Fin.isValue, Fin.mk_one, transpose_apply,
      of_apply, Fin.sum_univ_three, cons_val_zero, Fin.zero_eq_one_iff, OfNat.ofNat_ne_one,
      ↓reduceIte, zero_mul, cons_val_one, add_zero, cons_val, _root_.one_mul, zero_add,
      Nat.succ_eq_add_one, Nat.reduceAdd, cons_val_fin_one]

end CleanSanity
