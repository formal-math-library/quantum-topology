/-
Operations on maps from the odd line and on its isometries.
-/
import Canon.Supergeometry.OddPath

/-!
# Changes of the odd coordinate and of the target

The action of `SuperCommAlgebra.OddIsometry` by the substitutions in `A[θ]`, and the ways
to move an `S`-point of `SM(ℝ^{0|1}, X)`: base change, reparametrisation and composition with a
smooth map.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace SuperCommAlgebra

variable {A B C : SuperCommAlgebra.{u}}

namespace OddIsometry

/-- An odd element squares to zero. -/
theorem translation_mul_self (g : OddIsometry A) : g.translation * g.translation = 0 := by
  have h : g.translation * g.translation = -(g.translation * g.translation) := by
    conv_lhs => rw [A.odd_comm _ _ g.parity_translation, g.parity_translation, neg_mul]
  have h₂ : (2 : ℝ) • (g.translation * g.translation) = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp h
  exact (smul_eq_zero.mp h₂).resolve_left two_ne_zero

/-- An isometry transported along a homomorphism of superalgebras. -/
def map (f : Hom A B) (g : OddIsometry A) : OddIsometry B :=
  ofParts (f g.sign) (f g.translation) (by rw [← f.map_parity, g.parity_sign])
    (by rw [← map_mul, g.sign_mul_sign, map_one])
    (by rw [← f.map_parity, g.parity_translation, map_neg])

theorem map_identity (f : Hom A B) : (1 : OddIsometry A).map f = 1 :=
  OddIsometry.ext (map_one f.toAlgHom) (map_zero f.toAlgHom)

/-- The substitution `θ ↦ sign · θ + translation` in `A[θ]`. -/
def substitute (g : OddIsometry A) : Hom A.adjoinOdd A.adjoinOdd where
  toFun x := ThetaPair.mk (x.const + g.translation * x.coeff) (g.sign * x.coeff)
  map_one' := by
    change ThetaPair.mk ((1 : A) + g.translation * 0) (g.sign * 0) = ThetaPair.mk 1 0
    simp
  map_mul' x y := by
    change ThetaPair.mk
        (x.const * y.const + g.translation * (x.coeff * y.const + A.parity x.const * y.coeff))
        (g.sign * (x.coeff * y.const + A.parity x.const * y.coeff)) =
      ThetaPair.mk (x.const + g.translation * x.coeff) (g.sign * x.coeff) *
        ThetaPair.mk (y.const + g.translation * y.coeff) (g.sign * y.coeff)
    have e : ∀ b, g.sign * b = b * g.sign := fun b => A.even_comm _ b g.parity_sign
    have o : ∀ b, g.translation * b = A.parity b * g.translation :=
      fun b => A.odd_comm _ b g.parity_translation
    ext
    · change x.const * y.const +
          g.translation * (x.coeff * y.const + A.parity x.const * y.coeff) =
        (x.const + g.translation * x.coeff) * (y.const + g.translation * y.coeff)
      have h₁ : g.translation * (A.parity x.const * y.coeff) =
          x.const * (g.translation * y.coeff) := by
        rw [← mul_assoc, o, A.parity_parity, mul_assoc]
      have h₂ : g.translation * x.coeff * (g.translation * y.coeff) = 0 := by
        rw [← mul_assoc, o x.coeff, mul_assoc (A.parity x.coeff), g.translation_mul_self,
          mul_zero, zero_mul]
      rw [mul_add g.translation, h₁, add_mul, mul_add, mul_add, h₂, add_zero,
        ← mul_assoc g.translation x.coeff]
      abel
    · change g.sign * (x.coeff * y.const + A.parity x.const * y.coeff) =
        g.sign * x.coeff * (y.const + g.translation * y.coeff) +
        A.parity (x.const + g.translation * x.coeff) * (g.sign * y.coeff)
      rw [map_add, map_mul, g.parity_translation]
      have h₁ : A.parity x.const * (g.sign * y.coeff) = g.sign * (A.parity x.const * y.coeff) := by
        rw [← mul_assoc, ← e, mul_assoc]
      have h₂ : -g.translation * A.parity x.coeff * (g.sign * y.coeff) =
          -(g.sign * x.coeff * (g.translation * y.coeff)) := by
        rw [neg_mul, neg_mul, o, A.parity_parity, ← mul_assoc, mul_assoc x.coeff, ← e, ← mul_assoc,
          ← e, mul_assoc _ g.translation]
      rw [mul_add, mul_add (g.sign * x.coeff), add_mul, h₁, h₂, ← mul_assoc g.sign x.coeff]
      abel
  map_zero' := by
    change ThetaPair.mk ((0 : A) + g.translation * 0) (g.sign * 0) = ThetaPair.mk 0 0
    simp
  map_add' x y := ThetaPair.ext
    (show x.const + y.const + g.translation * (x.coeff + y.coeff) = _ by
      change _ = x.const + g.translation * x.coeff + (y.const + g.translation * y.coeff)
      rw [mul_add]; abel)
    (mul_add _ _ _)
  commutes' r := by
    change ThetaPair.mk (algebraMap ℝ A r + g.translation * 0) (g.sign * 0) = ThetaPair.mk _ 0
    simp
  map_parity x := by
    change ThetaPair.mk (A.parity x.const + g.translation * -A.parity x.coeff)
      (g.sign * -A.parity x.coeff) =
      ThetaPair.mk (A.parity (x.const + g.translation * x.coeff))
        (-A.parity (g.sign * x.coeff))
    simp [map_mul, g.parity_translation, g.parity_sign]

theorem substitute_one (x : A.adjoinOdd) : (1 : OddIsometry A).substitute x = x := by
  change ThetaPair.mk (x.const + 0 * x.coeff) (1 * x.coeff) = x
  rw [zero_mul, add_zero, one_mul]
  rfl

end OddIsometry

end SuperCommAlgebra

namespace Supermanifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {X : Type u} [TopologicalSpace X] [ChartedSpace H X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {Y : Type u} [TopologicalSpace Y] [ChartedSpace G Y]

/-- The pullback of smooth functions on an open set along a smooth map of manifolds. -/
def precompFunction {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
    (g : C^∞⟮J, Y; I, X⟯) (V : Opens X) :
    C^∞⟮I, V; 𝓘(ℝ), ℝ⟯ →ₐ[ℝ]
      C^∞⟮J, Opens.comap (⟨g, g.contMDiff.continuous⟩ : C(Y, X)) V; 𝓘(ℝ), ℝ⟯ where
  toFun f := ⟨fun y => f ⟨g y.1, y.2⟩, f.contMDiff.comp
    ((ContMDiff.subtypeVal_comp_iff V _).mp (g.contMDiff.comp contMDiff_subtype_val))⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

namespace OddPath

variable {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G} [IsManifold I ∞ X]
  [IsManifold J ∞ Y] {S T : Supermanifold.{u}}

/-- The pullback of a smooth function on `X` to a global function `a + θ b` on `S × ℝ^{0|1}`. -/
def onGlobal (P : OddPath I X S) (f : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯) : (S.functions ⊤).adjoinOdd :=
  (S.restrict (map_top (Opens.comap P.toContinuousMap)).ge).adjoinOdd
    (P.pullback ⊤ ⟨fun x => f x.1, f.contMDiff.comp contMDiff_subtype_val⟩)

/-- The base change of a map `S × ℝ^{0|1} → X` along a morphism `T → S`. -/
def comp (P : OddPath I X S) (f : Supermanifold.Hom T S) : OddPath I X T where
  toContinuousMap := P.toContinuousMap.comp f.toContinuousMap
  pullback V :=
    (f.pullback (Opens.comap P.toContinuousMap V)).adjoinOdd.toAlgHom.comp (P.pullback V)
  parity_pullback V g := ((f.pullback _).adjoinOdd.map_parity _).symm.trans
    (congrArg _ (P.parity_pullback V g))
  pullback_restrict h g := by
    apply SuperCommAlgebra.ThetaPair.ext
    · change f.pullback _ (P.pullback _ (restrictFunction I h g)).const = _
      rw [P.pullback_restrict]
      exact f.pullback_restrict _ _
    · change f.pullback _ (P.pullback _ (restrictFunction I h g)).coeff = _
      rw [P.pullback_restrict]
      exact f.pullback_restrict _ _

/-- The composite with an isometry of the odd line over `S`. -/
def reparam (P : OddPath I X S) (g : SuperCommAlgebra.OddIsometry (S.functions ⊤)) :
    OddPath I X S where
  toContinuousMap := P.toContinuousMap
  pullback V := (g.map (S.restrict le_top)).substitute.toAlgHom.comp (P.pullback V)
  parity_pullback V f := ((g.map _).substitute.map_parity _).symm.trans
    (congrArg _ (P.parity_pullback V f))
  pullback_restrict h f := by
    change (g.map (S.restrict le_top)).substitute (P.pullback _ (restrictFunction I h f)) = _
    rw [P.pullback_restrict]
    have hr : ∀ a, S.restrict le_top a =
        S.restrict (OrderHomClass.mono (Opens.comap P.toContinuousMap) h) (S.restrict le_top a) :=
      fun a => (S.restrict_restrict _ _ a).symm
    apply SuperCommAlgebra.ThetaPair.ext
    · change _ + S.restrict le_top g.translation * _ =
        (S.restrict _).toAlgHom (_ + S.restrict le_top g.translation * _)
      rw [map_add, map_mul, ← hr]; rfl
    · change S.restrict le_top g.sign * _ =
        (S.restrict _).toAlgHom (S.restrict le_top g.sign * _)
      rw [map_mul, ← hr]; rfl

/-- The composite with a smooth map of manifolds. -/
def push (P : OddPath J Y S) (g : C^∞⟮J, Y; I, X⟯) : OddPath I X S where
  toContinuousMap := (⟨g, g.contMDiff.continuous⟩ : C(Y, X)).comp P.toContinuousMap
  pullback V := (P.pullback _).comp (precompFunction g V)
  parity_pullback V f :=
    P.parity_pullback (Opens.comap (⟨g, g.contMDiff.continuous⟩ : C(Y, X)) V)
      (precompFunction g V f)
  pullback_restrict {U V} h f := by
    have hn : precompFunction g U (restrictFunction I h f) =
        restrictFunction J (OrderHomClass.mono
          (Opens.comap (⟨g, g.contMDiff.continuous⟩ : C(Y, X))) h) (precompFunction g V f) := rfl
    change P.pullback _ (precompFunction g U (restrictFunction I h f)) = _
    rw [hn]
    exact P.pullback_restrict _ _

theorem reparam_one (P : OddPath I X S) :
    P.reparam (1 : SuperCommAlgebra.OddIsometry (S.functions ⊤)) = P := by
  obtain ⟨c, p, hp, hr⟩ := P
  have e : (fun V => (SuperCommAlgebra.OddIsometry.map (S.restrict le_top)
      (1 : SuperCommAlgebra.OddIsometry (S.functions ⊤))).substitute.toAlgHom.comp (p V)) = p := by
    funext V
    refine AlgHom.ext fun f => ?_
    refine Eq.trans ?_ (SuperCommAlgebra.OddIsometry.substitute_one (p V f))
    rw [SuperCommAlgebra.OddIsometry.map_identity]
    rfl
  unfold reparam
  congr 1

end OddPath

end Supermanifold

end
