import Canon.AlgebraicGeometry.DModule.LambdaModule
import Canon.AlgebraicGeometry.DModule.LambdaModule.Sanity
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Mathlib.Algebra.RingQuot
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.Etale.Kaehler

open CategoryTheory Limits AlgebraicGeometry

namespace RT.Witnesses.AlgebraicGeometry.DModule.LambdaModule

section Algebra

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

/-- The extension of a derivation of `A` along a formally étale `A`-algebra `B`. -/
noncomputable def extendDerivation [Algebra.FormallyEtale A B] (D : Derivation ℤ A A) :
    Derivation ℤ B B :=
  (LinearMap.liftBaseChange B ((Algebra.linearMap A B).comp D.liftKaehlerDifferential) ∘ₗ
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℤ A B).symm.toLinearMap).compDer
    (KaehlerDifferential.D ℤ B)

theorem extendDerivation_algebraMap [Algebra.FormallyEtale A B] (D : Derivation ℤ A A) (a : A) :
    extendDerivation D (algebraMap A B a) = algebraMap A B (D a) := by
  simp [extendDerivation, KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]

/-- Two derivations of a formally unramified `A`-algebra agreeing on `A` are equal. -/
theorem derivation_ext_of_formallyUnramified [Algebra.FormallyUnramified A B] {M : Type*}
    [AddCommGroup M] [Module B M] [Module A M] [IsScalarTower A B M] (D₁ D₂ : Derivation ℤ B M)
    (h : ∀ a, D₁ (algebraMap A B a) = D₂ (algebraMap A B a)) : D₁ = D₂ := by
  let E := D₁ - D₂
  have hE : ∀ a, E (algebraMap A B a) = 0 := fun a => by simp [E, h a]
  let E' : Derivation A B M :=
    { toFun := E
      map_add' := E.map_add
      map_smul' := fun r b => by
        rw [Algebra.smul_def, E.leibniz, hE, smul_zero, add_zero, RingHom.id_apply,
          algebraMap_smul]
      map_one_eq_zero' := E.map_one_eq_zero
      leibniz' := E.leibniz }
  ext b
  have : E' b = 0 := by
    rw [← E'.liftKaehlerDifferential_comp_D, Subsingleton.elim (KaehlerDifferential.D A B b) 0,
      map_zero]
  exact sub_eq_zero.1 this

/-- A derivation transported along a ring isomorphism. -/
def transportDerivation (e : A ≃+* B) (D : Derivation ℤ A A) : Derivation ℤ B B where
  toFun b := e (D (e.symm b))
  map_add' x y := by simp
  map_smul' n x := by simp
  map_one_eq_zero' := by simp
  leibniz' x y := by simp [D.leibniz]

/-- A derivation kills the image of `ℚ`. -/
theorem derivation_ratHom (D : Derivation ℤ B B) (ψ : ℚ →+* B) (q : ℚ) : D (ψ q) = 0 := by
  have hint : ∀ n : ℤ, D (ψ n) = 0 := fun n => by
    rw [map_intCast, ← eq_intCast (algebraMap ℤ B) n]
    exact D.map_algebraMap n
  have hden : (q.den : ℚ) * q = q.num := by
    rw [mul_comm]; exact Rat.mul_den_eq_num q
  have hd : D (ψ (q.den : ℚ)) = 0 := by
    have := hint q.den; rwa [Int.cast_natCast] at this
  have h1 : ψ (q.den : ℚ) * D (ψ q) = 0 := by
    have := congrArg D (congrArg ψ hden)
    rw [map_mul, D.leibniz, hd, smul_zero, add_zero, smul_eq_mul, hint] at this
    exact this
  have hu : ψ (q.den : ℚ)⁻¹ * ψ (q.den : ℚ) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ (by exact_mod_cast q.den_nz), map_one]
  rw [← one_mul (D (ψ q)), ← hu, mul_assoc, h1, mul_zero]

end Algebra

section AffineLine

/-- The affine line `𝔸¹_ℚ = Spec ℚ[x]`. -/
noncomputable abbrev line : Scheme.{0} := Spec (.of (Polynomial ℚ))

/-- The base `Spec ℚ`. -/
noncomputable abbrev point : Scheme.{0} := Spec (.of ℚ)

/-- The structure morphism `𝔸¹_ℚ ⟶ Spec ℚ`. -/
noncomputable def lineToPoint : line ⟶ point := Spec.map (CommRingCat.ofHom Polynomial.C)

/-- `∂/∂x` on the global functions `Γ(𝔸¹_ℚ, ⊤) ≅ ℚ[x]`. -/
noncomputable def dTop : Derivation ℤ Γ(line, ⊤) Γ(line, ⊤) :=
  transportDerivation (Scheme.ΓSpecIso (.of (Polynomial ℚ))).commRingCatIsoToRingEquiv.symm
    ((Polynomial.derivative' (R := ℚ)).restrictScalars ℤ)

/-- The coordinate `x` as a global function. -/
noncomputable def coord : Γ(line, ⊤) := (Scheme.ΓSpecIso (.of (Polynomial ℚ))).inv Polynomial.X

theorem dTop_coord : dTop coord = 1 := by
  change (Scheme.ΓSpecIso (.of (Polynomial ℚ))).inv (Polynomial.derivative'
    ((Scheme.ΓSpecIso (.of (Polynomial ℚ))).hom ((Scheme.ΓSpecIso (.of (Polynomial ℚ))).inv
      Polynomial.X))) = 1
  rw [Iso.inv_hom_id_apply]
  simp

/-- Restriction from global functions, as an algebra structure. -/
noncomputable def resAlg (U : line.Opens) : Algebra Γ(line, ⊤) Γ(line, U) :=
  (line.presheaf.map (homOfLE le_top).op).hom.toAlgebra

theorem resAlg_formallyEtale (U : line.affineOpens) :
    letI := resAlg U.1; Algebra.FormallyEtale Γ(line, ⊤) Γ(line, U) := by
  have h := HasRingHomProperty.appLE @Etale (𝟙 line) inferInstance
    ⟨⊤, isAffineOpen_top _⟩ U le_top
  simp only [Scheme.Hom.appLE, Scheme.Hom.id_app, Category.id_comp] at h
  exact h.formallyEtale

theorem res_comp {U V W : line.Opens} (i : V ⟶ U) (j : W ⟶ V) (k : W ⟶ U) (a : Γ(line, U)) :
    line.presheaf.map j.op (line.presheaf.map i.op a) = line.presheaf.map k.op a := by
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]; rfl

/-- `∂/∂x` on the functions of an affine open `U`: the unique extension of `dTop`. -/
noncomputable def dU (U : line.affineOpens) : Derivation ℤ Γ(line, U) Γ(line, U) :=
  letI := resAlg U.1; haveI := resAlg_formallyEtale U; extendDerivation dTop

theorem dU_res (U : line.affineOpens) (a : Γ(line, ⊤)) :
    dU U (line.presheaf.map (homOfLE le_top).op a) =
      line.presheaf.map (homOfLE le_top).op (dTop a) :=
  letI := resAlg U.1; haveI := resAlg_formallyEtale U; extendDerivation_algebraMap dTop a

theorem dU_map {U U' : line.affineOpens} (i : (U' : line.Opens) ⟶ U) (a : Γ(line, U)) :
    dU U' (line.presheaf.map i.op a) = line.presheaf.map i.op (dU U a) := by
  letI : Algebra Γ(line, U) Γ(line, U') := (line.presheaf.map i.op).hom.toAlgebra
  letI := resAlg U.1
  letI := resAlg U'.1
  haveI : IsScalarTower Γ(line, ⊤) Γ(line, U) Γ(line, U') :=
    IsScalarTower.of_algebraMap_eq fun b => (res_comp _ i _ b).symm
  haveI := resAlg_formallyEtale U
  have key := derivation_ext_of_formallyUnramified (A := Γ(line, ⊤))
    ((dU U').compAlgebraMap Γ(line, U)) ((Algebra.linearMap Γ(line, U) Γ(line, U')).compDer (dU U))
    (fun b => by
      change dU U' (line.presheaf.map i.op (line.presheaf.map (homOfLE le_top).op b)) =
        line.presheaf.map i.op (dU U (line.presheaf.map (homOfLE le_top).op b))
      rw [res_comp _ i (homOfLE le_top), dU_res, dU_res, res_comp])
  exact congrArg (fun D : Derivation ℤ Γ(line, U) Γ(line, U') => D a) key

/-- Every function on an open of `Spec ℚ` is a rational constant. -/
theorem point_sections (W : point.Opens) (t : Γ(point, W)) :
    ∃ q : ℚ, point.presheaf.map (homOfLE le_top).op ((Scheme.ΓSpecIso (.of ℚ)).inv q) = t := by
  by_cases hW : (default : point) ∈ W
  · have : W = ⊤ := eq_top_iff.2 fun x _ => by rwa [Subsingleton.elim x default]
    subst this
    refine ⟨(Scheme.ΓSpecIso (.of ℚ)).hom t, ?_⟩
    rw [Iso.hom_inv_id_apply]
    rw [show (homOfLE le_top : (⊤ : point.Opens) ⟶ ⊤) = 𝟙 _ from rfl, op_id,
      CategoryTheory.Functor.map_id]
    rfl
  · have : W = ⊥ := eq_bot_iff.2 fun x hx => hW (by rwa [Subsingleton.elim x default] at hx)
    subst this
    have := CommRingCat.subsingleton_of_isTerminal point.sheaf.isTerminalOfEmpty
    exact ⟨0, Subsingleton.elim _ _⟩

/-- The structure sheaf `𝒪_{𝔸¹}` as a module over itself. -/
noncomputable abbrev unitLine : line.Modules := SheafOfModules.unit line.ringCatSheaf

/-- Sections of `𝒪_{𝔸¹}` as a module are functions. -/
def unitSec (U : line.Opens) (v : Γ(unitLine, U)) : Γ(line, U) := v

/-- Functions as sections of `𝒪_{𝔸¹}` as a module. -/
def ofSec (U : line.Opens) (a : Γ(line, U)) : Γ(unitLine, U) := a

/-- The anchor `v ↦ v · ∂/∂x` on an affine open `U`. -/
noncomputable def tangentAnchor (U : line.affineOpens) :
    Γ(unitLine, U) →ₗ[Γ(line, U)] Derivation ℤ Γ(line, U) Γ(line, U) where
  toFun v := unitSec U v • dU U
  map_add' v w := add_smul (unitSec U v) (unitSec U w) (dU U)
  map_smul' r v := mul_smul r (unitSec U v) (dU U)

theorem tangentAnchor_apply (U : line.affineOpens) (v : Γ(unitLine, U)) (a : Γ(line, U)) :
    tangentAnchor U v a = unitSec U v * dU U a := rfl

/-- The relative tangent sheaf `T(𝔸¹_ℚ / Spec ℚ) = 𝒪 · ∂/∂x`: the unit sheaf with anchor
`v ↦ v · ∂/∂x` on every affine open (Simpson's `V = T(X/S)` for the smooth family
`𝔸¹_ℚ → Spec ℚ`). -/
noncomputable def relativeTangentLine : Scheme.InvolutiveVerticalSubsheaf lineToPoint where
  sheaf := unitLine
  isLocallyFree := Scheme.isLocallyFree_of_iso
    (hM := inferInstanceAs (SheafOfModules.free (R := line.ringCatSheaf) PUnit.{1}).IsLocallyFree)
    (coproductUniqueIso (fun _ : PUnit.{1} => unitLine) :
      SheafOfModules.free (R := line.ringCatSheaf) PUnit.{1} ≅ unitLine)
  anchor := tangentAnchor
  anchor_injective U v w h := by
    have := congrArg (fun D : Derivation ℤ Γ(line, U) Γ(line, U) =>
      D (line.presheaf.map (homOfLE le_top).op coord)) h
    simp only [tangentAnchor_apply, dU_res, dTop_coord, map_one, mul_one] at this
    exact this
  anchor_map i v a := by
    rw [tangentAnchor_apply, tangentAnchor_apply, dU_map, map_mul]
    rfl
  vertical U W h v t := by
    obtain ⟨q, rfl⟩ := point_sections W t
    rw [tangentAnchor_apply]
    exact mul_eq_zero_of_right _ (derivation_ratHom (dU U)
      ((Scheme.ΓSpecIso (.of ℚ)).inv ≫ point.presheaf.map (homOfLE le_top).op ≫
        lineToPoint.app W ≫ line.presheaf.map (homOfLE h).op).hom q)
  involutive U v w := by
    refine ⟨ofSec U (unitSec U v * dU U (unitSec U w) - unitSec U w * dU U (unitSec U v)), ?_⟩
    ext c
    simp only [tangentAnchor_apply, Derivation.commutator_apply, Derivation.leibniz, smul_eq_mul]
    change (unitSec U v * dU U (unitSec U w) - unitSec U w * dU U (unitSec U v)) * dU U c = _
    ring

end AffineLine

section Operator

/-- The presheaf map `𝒪 ⟶ a(𝒪 ⊗ 𝒪)`, `e ↦ e ⊗ 1` followed by sheafification. -/
noncomputable def unitTensorPre :
    (SheafOfModules.forget _).obj unitLine ⟶ (SheafOfModules.forget _).obj
      ((Scheme.Modules.tensorRight unitLine).obj unitLine) :=
  let P₀ : PresheafOfModules.{0} (line.presheaf ⋙ forget₂ CommRingCat RingCat) :=
    (SheafOfModules.forget _).obj unitLine
  let α : line.presheaf ⋙ forget₂ CommRingCat RingCat ⟶ line.ringCatSheaf.obj :=
    𝟙 line.ringCatSheaf.obj
  haveI : Presheaf.IsLocallyInjective (_root_.Opens.grothendieckTopology line) α :=
    Presheaf.isLocallyInjective_of_injective _ _ fun _ => Function.injective_id
  haveI : Presheaf.IsLocallySurjective (_root_.Opens.grothendieckTopology line) α :=
    Presheaf.isLocallySurjective_of_surjective _ _ fun _ => Function.surjective_id
  let η := (PresheafOfModules.sheafificationAdjunction (R := line.ringCatSheaf) α).unit.app
    (MonoidalCategory.tensorObj P₀ P₀)
  let φ := (MonoidalCategory.rightUnitor P₀).inv ≫ η
  PresheafOfModules.homMk ((PresheafOfModules.toPresheaf _).map φ)
    (fun X r m => (φ.app X).hom.map_smul r m)

/-- The identity operator `ψ : 𝒪 → 𝒪 ⊗ 𝒪`, `e ↦ e ⊗ 1`, of `𝒪_{𝔸¹}` with values in `W = 𝒪_{𝔸¹}`:
an `𝒪`-valued operator is an endomorphism, and this is the identity. -/
noncomputable def identityOperatorLine : Scheme.Modules.SheafWithOperator unitLine where
  sheaf := unitLine
  operator := (SheafOfModules.fullyFaithfulForget _).preimage unitTensorPre

end Operator

section DiffOp

variable {A : Type} [CommRing A] (δ : Derivation ℤ A A)

/-- The relations of `A[∂; δ]` on the free `ℤ`-algebra on `A ⊔ {∂}`. -/
inductive DiffRel : FreeAlgebra ℤ (Option A) → FreeAlgebra ℤ (Option A) → Prop
  | add (a b : A) : DiffRel (FreeAlgebra.ι ℤ (some (a + b)))
      (FreeAlgebra.ι ℤ (some a) + FreeAlgebra.ι ℤ (some b))
  | mul (a b : A) : DiffRel (FreeAlgebra.ι ℤ (some (a * b)))
      (FreeAlgebra.ι ℤ (some a) * FreeAlgebra.ι ℤ (some b))
  | one : DiffRel (FreeAlgebra.ι ℤ (some 1)) 1
  | comm (a : A) : DiffRel (FreeAlgebra.ι ℤ none * FreeAlgebra.ι ℤ (some a))
      (FreeAlgebra.ι ℤ (some a) * FreeAlgebra.ι ℤ none + FreeAlgebra.ι ℤ (some (δ a)))

/-- The ring of differential operators `A[∂; δ]`: generated by `A` and `∂` with
`∂ a = a ∂ + δ a`. -/
abbrev DiffOp : Type := RingQuot (DiffRel δ)

/-- The quotient map from the free algebra. -/
noncomputable def DiffOp.mk : FreeAlgebra ℤ (Option A) →ₐ[ℤ] DiffOp δ :=
  RingQuot.mkAlgHom ℤ (DiffRel δ)

/-- The scalars `A → A[∂; δ]`. -/
noncomputable def DiffOp.scalar : A →+* DiffOp δ :=
  { AddMonoidHom.mk' (fun a => DiffOp.mk δ (FreeAlgebra.ι ℤ (some a)))
      (fun a b => RingQuot.mkAlgHom_rel ℤ (DiffRel.add a b) |>.trans (map_add _ _ _)) with
    map_one' := (RingQuot.mkAlgHom_rel ℤ DiffRel.one).trans (map_one _)
    map_mul' := fun a b => (RingQuot.mkAlgHom_rel ℤ (DiffRel.mul a b)).trans (map_mul _ _ _) }

/-- The generator `∂`. -/
noncomputable def DiffOp.partial : DiffOp δ := DiffOp.mk δ (FreeAlgebra.ι ℤ none)

theorem DiffOp.partial_mul_scalar (a : A) :
    DiffOp.partial δ * DiffOp.scalar δ a =
      DiffOp.scalar δ a * DiffOp.partial δ + DiffOp.scalar δ (δ a) := by
  have := RingQuot.mkAlgHom_rel ℤ (DiffRel.comm (δ := δ) a)
  simpa [DiffOp.partial, DiffOp.scalar, DiffOp.mk] using this

variable {δ}

/-- The universal property of `A[∂; δ]`. -/
noncomputable def DiffOp.lift {R : Type} [Ring R] (φ : A →+* R) (r : R)
    (h : ∀ a, r * φ a = φ a * r + φ (δ a)) : DiffOp δ →+* R :=
  (RingQuot.liftAlgHom ℤ ⟨FreeAlgebra.lift ℤ (fun o => o.elim r φ), by
    intro x y hxy
    induction hxy with
    | add a b => simp
    | mul a b => simp
    | one => simp
    | comm a => simpa using h a⟩).toRingHom

@[simp] theorem DiffOp.lift_scalar {R : Type} [Ring R] (φ : A →+* R) (r : R)
    (h : ∀ a, r * φ a = φ a * r + φ (δ a)) (a : A) :
    DiffOp.lift φ r h (DiffOp.scalar δ a) = φ a := by
  simp [DiffOp.lift, DiffOp.scalar, DiffOp.mk, RingQuot.liftAlgHom_mkAlgHom_apply]

@[simp] theorem DiffOp.lift_partial {R : Type} [Ring R] (φ : A →+* R) (r : R)
    (h : ∀ a, r * φ a = φ a * r + φ (δ a)) :
    DiffOp.lift φ r h (DiffOp.partial δ) = r := by
  simp [DiffOp.lift, DiffOp.partial, DiffOp.mk, RingQuot.liftAlgHom_mkAlgHom_apply]

theorem DiffOp.ringHom_ext {R : Type} [Ring R] {f g : DiffOp δ →+* R}
    (hs : ∀ a, f (DiffOp.scalar δ a) = g (DiffOp.scalar δ a))
    (hp : f (DiffOp.partial δ) = g (DiffOp.partial δ)) : f = g := by
  have : f.toIntAlgHom = g.toIntAlgHom := by
    apply RingQuot.ringQuot_ext'
    apply FreeAlgebra.hom_ext
    funext o
    cases o with
    | none => exact hp
    | some a => exact hs a
  exact RingHom.ext fun x => congrArg (fun φ : DiffOp δ →ₐ[ℤ] R => φ x) this

variable (δ)

/-- `A[∂; δ]` acting on `A`: `a` by multiplication, `∂` by `δ`. -/
noncomputable def DiffOp.act : DiffOp δ →+* Module.End ℤ A :=
  DiffOp.lift (Algebra.lmul ℤ A).toRingHom δ.toLinearMap fun a => by
    ext m
    simp [Derivation.leibniz, mul_comm, add_comm]

theorem DiffOp.act_scalar (a m : A) : DiffOp.act δ (DiffOp.scalar δ a) m = a * m := by
  simp [DiffOp.act]

theorem DiffOp.act_partial (m : A) : DiffOp.act δ (DiffOp.partial δ) m = δ m := by
  simp [DiffOp.act]

/-- Nondegeneracy: `A ⟶ A[∂; δ]` is injective (it is faithful on `A`). -/
theorem DiffOp.scalar_injective : Function.Injective (DiffOp.scalar δ) := fun a b h => by
  have := congrArg (fun x => DiffOp.act δ x 1) h
  simpa [DiffOp.act_scalar] using this

end DiffOp

section Generic

variable {Y : Scheme.{0}} [IsAffine Y]

/-- Restriction from global functions of `Y`, as an algebra structure. -/
noncomputable def resAlgOf (U : Y.Opens) : Algebra Γ(Y, ⊤) Γ(Y, U) :=
  (Y.presheaf.map (homOfLE le_top).op).hom.toAlgebra

theorem resAlgOf_formallyEtale (U : Y.affineOpens) :
    letI := resAlgOf U.1; Algebra.FormallyEtale Γ(Y, ⊤) Γ(Y, U) := by
  have h := HasRingHomProperty.appLE @Etale (𝟙 Y) inferInstance
    ⟨⊤, isAffineOpen_top _⟩ U le_top
  simp only [Scheme.Hom.appLE, Scheme.Hom.id_app, Category.id_comp] at h
  exact h.formallyEtale

theorem resOf_comp {U V W : Y.Opens} (i : V ⟶ U) (j : W ⟶ V) (k : W ⟶ U) (a : Γ(Y, U)) :
    Y.presheaf.map j.op (Y.presheaf.map i.op a) = Y.presheaf.map k.op a := by
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]; rfl

theorem resOf_id {U : Y.Opens} (i : U ⟶ U) (a : Γ(Y, U)) : Y.presheaf.map i.op a = a := by
  rw [show i = 𝟙 U from rfl, op_id, CategoryTheory.Functor.map_id]; rfl

/-- The extension of a derivation `d` of `Γ(Y, ⊤)` to an affine open `U`. -/
noncomputable def extU (d : Derivation ℤ Γ(Y, ⊤) Γ(Y, ⊤)) (U : Y.affineOpens) :
    Derivation ℤ Γ(Y, U) Γ(Y, U) :=
  letI := resAlgOf U.1; haveI := resAlgOf_formallyEtale U; extendDerivation d

theorem extU_res (d : Derivation ℤ Γ(Y, ⊤) Γ(Y, ⊤)) (U : Y.affineOpens) (a : Γ(Y, ⊤)) :
    extU d U (Y.presheaf.map (homOfLE le_top).op a) =
      Y.presheaf.map (homOfLE le_top).op (d a) :=
  letI := resAlgOf U.1; haveI := resAlgOf_formallyEtale U; extendDerivation_algebraMap d a

theorem extU_map (d : Derivation ℤ Γ(Y, ⊤) Γ(Y, ⊤)) {U U' : Y.affineOpens}
    (i : (U' : Y.Opens) ⟶ U) (a : Γ(Y, U)) :
    extU d U' (Y.presheaf.map i.op a) = Y.presheaf.map i.op (extU d U a) := by
  letI : Algebra Γ(Y, U) Γ(Y, U') := (Y.presheaf.map i.op).hom.toAlgebra
  letI := resAlgOf U.1
  letI := resAlgOf U'.1
  haveI : IsScalarTower Γ(Y, ⊤) Γ(Y, U) Γ(Y, U') :=
    IsScalarTower.of_algebraMap_eq fun b => (resOf_comp _ i _ b).symm
  haveI := resAlgOf_formallyEtale U
  have key := derivation_ext_of_formallyUnramified (A := Γ(Y, ⊤))
    ((extU d U').compAlgebraMap Γ(Y, U))
    ((Algebra.linearMap Γ(Y, U) Γ(Y, U')).compDer (extU d U))
    (fun b => by
      change extU d U' (Y.presheaf.map i.op (Y.presheaf.map (homOfLE le_top).op b)) =
        Y.presheaf.map i.op (extU d U (Y.presheaf.map (homOfLE le_top).op b))
      rw [resOf_comp _ i (homOfLE le_top), extU_res, extU_res, resOf_comp])
  exact congrArg (fun D : Derivation ℤ Γ(Y, U) Γ(Y, U') => D a) key

/-- The structure sheaf `𝒪_Y` as a module over itself. -/
noncomputable abbrev unitOf (Y : Scheme.{0}) : Y.Modules := SheafOfModules.unit Y.ringCatSheaf

/-- Sections of `𝒪_Y` as a module are functions. -/
def secOf {U : Y.Opens} (v : Γ(unitOf Y, U)) : Γ(Y, U) := v

/-- Functions as sections of `𝒪_Y` as a module. -/
def toSecOf {U : Y.Opens} (a : Γ(Y, U)) : Γ(unitOf Y, U) := a

/-- The anchor `v ↦ v · d` on an affine open `U`. -/
noncomputable def anchorOf (d : Derivation ℤ Γ(Y, ⊤) Γ(Y, ⊤)) (U : Y.affineOpens) :
    Γ(unitOf Y, U) →ₗ[Γ(Y, U)] Derivation ℤ Γ(Y, U) Γ(Y, U) where
  toFun v := secOf v • extU d U
  map_add' v w := add_smul (secOf v) (secOf w) (extU d U)
  map_smul' r v := mul_smul r (secOf v) (extU d U)

theorem anchorOf_apply (d : Derivation ℤ Γ(Y, ⊤) Γ(Y, ⊤)) (U : Y.affineOpens)
    (v : Γ(unitOf Y, U)) (a : Γ(Y, U)) :
    anchorOf d U v a = secOf v * extU d U a := rfl

/-- The line subsheaf `𝒪 · d ⊂ T(Y / Spec ℚ)` spanned by a global derivation `d` with a global
coordinate `c`, `d c = 1`. -/
noncomputable def tangentOf (g : Y ⟶ point) (d : Derivation ℤ Γ(Y, ⊤) Γ(Y, ⊤)) (c : Γ(Y, ⊤))
    (hc : d c = 1) : Scheme.InvolutiveVerticalSubsheaf g where
  sheaf := unitOf Y
  isLocallyFree := Scheme.isLocallyFree_of_iso
    (hM := inferInstanceAs (SheafOfModules.free (R := Y.ringCatSheaf) PUnit.{1}).IsLocallyFree)
    (coproductUniqueIso (fun _ : PUnit.{1} => SheafOfModules.unit Y.ringCatSheaf) :
      SheafOfModules.free (R := Y.ringCatSheaf) PUnit.{1} ≅ SheafOfModules.unit Y.ringCatSheaf)
  anchor := anchorOf d
  anchor_injective U v w h := by
    have := congrArg (fun D : Derivation ℤ Γ(Y, U) Γ(Y, U) =>
      D (Y.presheaf.map (homOfLE le_top).op c)) h
    simp only [anchorOf_apply, extU_res, hc, map_one, mul_one] at this
    exact this
  anchor_map i v a := by
    rw [anchorOf_apply, anchorOf_apply, extU_map, map_mul]
    rfl
  vertical U W h v t := by
    obtain ⟨q, rfl⟩ := point_sections W t
    rw [anchorOf_apply]
    exact mul_eq_zero_of_right _ (derivation_ratHom (extU d U)
      ((Scheme.ΓSpecIso (.of ℚ)).inv ≫ point.presheaf.map (homOfLE le_top).op ≫
        g.app W ≫ Y.presheaf.map (homOfLE h).op).hom q)
  involutive U v w := by
    refine ⟨toSecOf (secOf v * extU d U (secOf w) - secOf w * extU d U (secOf v)), ?_⟩
    ext a
    simp only [anchorOf_apply, Derivation.commutator_apply, Derivation.leibniz, smul_eq_mul]
    change (secOf v * extU d U (secOf w) - secOf w * extU d U (secOf v)) * extU d U a = _
    ring

end Generic

section GenericPoint

open Polynomial

/-- The function field `ℚ(t)` of the affine line. -/
abbrev funField : Type := RatFunc ℚ

/-- The generic point `Spec ℚ(t)` of `𝔸¹_ℚ`. -/
noncomputable abbrev genPt : Scheme.{0} := Spec (.of funField)

/-- The structure morphism `Spec ℚ(t) ⟶ Spec ℚ`. -/
noncomputable def genToPoint : genPt ⟶ point :=
  Spec.map (CommRingCat.ofHom (algebraMap ℚ funField))

instance : Algebra.FormallyEtale ℚ[X] funField :=
  Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors ℚ[X])

/-- `d/dt` on `ℚ(t)`: the unique extension of `d/dt` on `ℚ[t]`. -/
noncomputable def dFun : @Derivation ℤ funField funField _ _ _ (Ring.toIntAlgebra _) _ _ :=
  extendDerivation ((Polynomial.derivative' (R := ℚ)).restrictScalars ℤ)

theorem dFun_algebraMap (p : ℚ[X]) :
    dFun (algebraMap ℚ[X] funField p) = algebraMap ℚ[X] funField (derivative p) :=
  extendDerivation_algebraMap _ p

/-- `Γ(Spec ℚ(t), ⊤) ≅ ℚ(t)`. -/
noncomputable abbrev genΓ : Γ(genPt, ⊤) ≃+* funField :=
  (Scheme.ΓSpecIso (.of funField)).commRingCatIsoToRingEquiv

/-- `d/dt` on the global functions of `Spec ℚ(t)`. -/
noncomputable def dGen : Derivation ℤ Γ(genPt, ⊤) Γ(genPt, ⊤) :=
  transportDerivation genΓ.symm dFun

/-- The coordinate `t` as a global function of `Spec ℚ(t)`. -/
noncomputable def coordGen : Γ(genPt, ⊤) := genΓ.symm (algebraMap ℚ[X] funField X)

theorem dGen_coordGen : dGen coordGen = 1 := by
  change genΓ.symm (dFun (genΓ (genΓ.symm (algebraMap ℚ[X] funField X)))) = 1
  rw [RingEquiv.apply_symm_apply, dFun_algebraMap, derivative_X, map_one, map_one]

/-- The relative tangent sheaf `T(Spec ℚ(t) / Spec ℚ) = 𝒪 · d/dt`. -/
noncomputable def tangentGen : Scheme.InvolutiveVerticalSubsheaf genToPoint :=
  tangentOf genToPoint dGen coordGen dGen_coordGen

/-- The ring map `ℚ[t] → Γ(Spec ℚ(t), U)`. -/
noncomputable def polyToGen (U : genPt.Opens) : ℚ[X] →+* Γ(genPt, U) :=
  (genPt.presheaf.map (homOfLE le_top).op).hom.comp
    (genΓ.symm.toRingHom.comp (algebraMap ℚ[X] funField))

theorem polyToGen_formallyUnramified (U : genPt.affineOpens) :
    letI := (polyToGen U.1).toAlgebra; Algebra.FormallyUnramified ℚ[X] Γ(genPt, U) := by
  letI : Algebra ℚ[X] Γ(genPt, ⊤) := (genΓ.symm.toRingHom.comp (algebraMap ℚ[X] funField)).toAlgebra
  letI := resAlgOf U.1
  letI := (polyToGen U.1).toAlgebra
  haveI : IsScalarTower ℚ[X] Γ(genPt, ⊤) Γ(genPt, U) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.FormallyUnramified ℚ[X] Γ(genPt, ⊤) :=
    Algebra.FormallyUnramified.of_equiv (A := funField)
      (AlgEquiv.ofRingEquiv (f := genΓ.symm) fun _ => rfl)
  haveI := resAlgOf_formallyEtale U
  exact Algebra.FormallyUnramified.comp ℚ[X] Γ(genPt, ⊤) Γ(genPt, U)

theorem polyToGen_X (U : genPt.Opens) :
    polyToGen U X = genPt.presheaf.map (homOfLE le_top).op coordGen := rfl

/-- `tangentGen` is all of `T(Spec ℚ(t) / Spec ℚ)`: every derivation is `D(t) · d/dt`. -/
theorem tangentGen_isRelativeTangent : tangentGen.IsRelativeTangent := by
  intro U W h D _
  refine ⟨toSecOf (D (genPt.presheaf.map (homOfLE le_top).op coordGen)), ?_⟩
  letI := (polyToGen U.1).toAlgebra
  haveI := polyToGen_formallyUnramified U
  refine derivation_ext_of_formallyUnramified (A := ℚ[X]) _ _ fun p => ?_
  change D (genPt.presheaf.map (homOfLE le_top).op coordGen) * extU dGen U (polyToGen U p) =
    D (polyToGen U p)
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, mul_add, hp, hq]
  | monomial n q =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, polyToGen_X, Derivation.leibniz,
      Derivation.leibniz, Derivation.leibniz_pow, Derivation.leibniz_pow, extU_res,
      dGen_coordGen, map_one]
    have h1 : ∀ E : Derivation ℤ Γ(genPt, U) Γ(genPt, U), E (polyToGen U (C q)) = 0 :=
      fun E => derivation_ratHom E ((polyToGen U).comp C) q
    rw [h1, h1]
    simp only [smul_eq_mul, smul_zero, add_zero, nsmul_eq_mul]
    ring

end GenericPoint

section Envelope

/-- A terminal ring is zero. -/
theorem subsingleton_of_isTerminal_ringCat {T : RingCat.{0}} (hT : IsTerminal T) :
    Subsingleton T := ⟨fun a b => by
  have := hT.hom_ext (RingCat.ofHom (FreeAlgebra.lift ℤ (fun _ : Unit => a)).toRingHom)
    (RingCat.ofHom (FreeAlgebra.lift ℤ (fun _ : Unit => b)).toRingHom)
  simpa using congrArg (fun f => f (FreeAlgebra.ι ℤ ())) this⟩

/-- The unique point of `Spec ℚ(t)`. -/
noncomputable abbrev pt : genPt := default

theorem top_le_of_mem {U : genPt.Opens} {y : genPt} (h : y ∈ U) : (⊤ : genPt.Opens) ≤ U :=
  fun x _ => by rwa [Subsingleton.elim x y]

theorem eq_bot_of_not_mem {U : genPt.Opens} (h : pt ∉ U) : U = ⊥ :=
  eq_bot_iff.2 fun x hx => h (by rwa [Subsingleton.elim x pt] at hx)

theorem sheaf_subsingleton (R : Sheaf (_root_.Opens.grothendieckTopology genPt) RingCat.{0})
    {U : genPt.Opens} (h : pt ∉ U) : Subsingleton (R.obj.obj (.op U)) :=
  subsingleton_of_isTerminal_ringCat (TopCat.Sheaf.isTerminalOfEqEmpty R (eq_bot_of_not_mem h))

/-- The ring map to a zero ring. -/
def toZeroRing (A S : Type) [Ring A] [Ring S] (h : Subsingleton S) : A →+* S where
  toFun _ := 0
  map_one' := Subsingleton.elim _ _
  map_mul' _ _ := Subsingleton.elim _ _
  map_zero' := rfl
  map_add' _ _ := Subsingleton.elim _ _

/-- `Γ(Spec ℚ(t), U) → Γ(Spec ℚ(t), ⊤)` for an open `U ∋ pt` (then `U = ⊤`). -/
noncomputable def toTop {U : genPt.Opens} {y : genPt} (h : y ∈ U) : Γ(genPt, U) →+* Γ(genPt, ⊤) :=
  (genPt.presheaf.map (homOfLE (top_le_of_mem h)).op).hom

/-- The ring of differential operators `ℚ(t)[∂]` on the global functions of `Spec ℚ(t)`. -/
abbrev DGen : Type := DiffOp dGen

/-- The presheaf `U ↦ (U → ℚ(t)[∂])` of `ℚ(t)[∂]`-valued functions on `Spec ℚ(t)`. -/
noncomputable def lamPre : genPt.Opensᵒᵖ ⥤ RingCat.{0} where
  obj U := RingCat.of (U.unop → DGen)
  map i := RingCat.ofHom
    { toFun := fun f x => f ⟨x.1, i.unop.le x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }

/-- `Λ = D_{ℚ(t)/ℚ}` as a sheaf of rings on the one-point space `Spec ℚ(t)`. -/
noncomputable def lamSheaf : Sheaf (_root_.Opens.grothendieckTopology genPt) RingCat.{0} :=
  ⟨lamPre, (Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget RingCat)).2
    (TopCat.Presheaf.toTypes_isSheaf genPt (fun _ => DGen))⟩

/-- The affine open `⊤` of `Spec ℚ(t)`. -/
noncomputable abbrev topAff : genPt.affineOpens := ⟨⊤, isAffineOpen_top _⟩

theorem extU_top (b : Γ(genPt, ⊤)) : extU dGen topAff b = dGen b := by
  have := extU_res dGen topAff b
  rwa [resOf_id, resOf_id] at this

theorem toTop_res {U : genPt.Opens} {y : genPt} (h : y ∈ U) (a : Γ(genPt, U)) :
    genPt.presheaf.map (homOfLE le_top).op (toTop h a) = a := by
  rw [toTop, resOf_comp _ _ (𝟙 U), resOf_id]

theorem toTop_map {U V : genPt.Opens} (i : V ⟶ U) {y : genPt} (h : y ∈ V) (a : Γ(genPt, U)) :
    toTop h (genPt.presheaf.map i.op a) = toTop (i.le h) a := by
  simp only [toTop]
  exact resOf_comp _ _ _ a

/-- `𝒪 ⟶ Λ`: a function `s` goes to the constant operator `s` (multiplication by `s`). -/
noncomputable def lamUnit : genPt.ringCatSheaf ⟶ lamSheaf :=
  ObjectProperty.homMk
    { app := fun U => RingCat.ofHom
        (Pi.ringHom fun x : U.unop => (DiffOp.scalar dGen).comp (toTop x.2))
      naturality := fun U V i => by
        ext s
        funext x
        exact congrArg (DiffOp.scalar dGen) (toTop_map i.unop x.2 s) }

/-- `V ⟶ Λ`: a vector field `v · d/dt` goes to the operator `v ∂`. -/
noncomputable def lamGen (U : genPt.Opens) : Γ(tangentGen.sheaf, U) →+ lamSheaf.obj.obj (.op U) :=
  AddMonoidHom.mk' (fun v x => DiffOp.scalar dGen (toTop x.2 (secOf v)) * DiffOp.partial dGen)
    fun v w => by
      funext x
      change DiffOp.scalar dGen (toTop x.2 (secOf v + secOf w)) * _ = _
      rw [map_add, map_add, add_mul]
      rfl

theorem lamUnit_app {U : genPt.Opens} (a : Γ(genPt, U)) (x : U) :
    (lamUnit.hom.app (.op U) a) x = DiffOp.scalar dGen (toTop x.2 a) := rfl

theorem lamGen_apply {U : genPt.Opens} (v : Γ(tangentGen.sheaf, U)) (x : U) :
    (lamGen U v) x = DiffOp.scalar dGen (toTop x.2 (secOf v)) * DiffOp.partial dGen := rfl

theorem tangentGen_anchor (U : genPt.affineOpens) (v : Γ(tangentGen.sheaf, U)) (a : Γ(genPt, U)) :
    tangentGen.anchor U v a = secOf v * extU dGen U a := rfl

theorem toTop_extU {U : genPt.affineOpens} {y : genPt} (h : y ∈ (U : genPt.Opens))
    (a : Γ(genPt, U)) :
    toTop h (extU dGen U a) = dGen (toTop h a) := by
  have := extU_map dGen (U := U) (U' := topAff) (homOfLE (top_le_of_mem h)) a
  rw [extU_top] at this
  exact this.symm

theorem lamSheaf_isRepresentation : tangentGen.IsRepresentation lamUnit lamGen := by
  refine ⟨fun i v => ?_, fun U v a => ?_, fun U v w z hz => ?_, fun U a v => ?_⟩
  · funext x
    change DiffOp.scalar dGen (toTop x.2 (genPt.presheaf.map i.op (secOf v))) * _ = _
    rw [toTop_map]
    rfl
  · funext x
    change DiffOp.scalar dGen (toTop x.2 (secOf v)) * DiffOp.partial dGen *
        DiffOp.scalar dGen (toTop x.2 a) - DiffOp.scalar dGen (toTop x.2 a) *
        (DiffOp.scalar dGen (toTop x.2 (secOf v)) * DiffOp.partial dGen) =
      DiffOp.scalar dGen (toTop x.2 (secOf v * extU dGen U a))
    rw [mul_assoc, DiffOp.partial_mul_scalar, map_mul, map_mul, toTop_extU, ← mul_assoc,
      ← map_mul, mul_comm (toTop x.2 a), map_mul]
    noncomm_ring
  · have hz' : secOf z = secOf v * extU dGen U (secOf w) - secOf w * extU dGen U (secOf v) := by
      have := congrArg (fun D : Derivation ℤ Γ(genPt, U) Γ(genPt, U) =>
        D (genPt.presheaf.map (homOfLE le_top).op coordGen)) hz
      simp only [Derivation.commutator_apply, tangentGen_anchor, Derivation.leibniz,
        extU_res, dGen_coordGen, map_one, mul_one, smul_eq_mul] at this
      rw [this]
    funext x
    change DiffOp.scalar dGen (toTop x.2 (secOf v)) * DiffOp.partial dGen *
        (DiffOp.scalar dGen (toTop x.2 (secOf w)) * DiffOp.partial dGen) -
      DiffOp.scalar dGen (toTop x.2 (secOf w)) * DiffOp.partial dGen *
        (DiffOp.scalar dGen (toTop x.2 (secOf v)) * DiffOp.partial dGen) =
      DiffOp.scalar dGen (toTop x.2 (secOf z)) * DiffOp.partial dGen
    simp only [hz', map_sub, map_mul, toTop_extU]
    have key : ∀ (sv sw dv dw P : DGen), P * sv = sv * P + dv → P * sw = sw * P + dw →
        sv * sw = sw * sv → sv * P * (sw * P) - sw * P * (sv * P) = (sv * dw - sw * dv) * P := by
      intro sv sw dv dw P e1 e2 e3
      calc sv * P * (sw * P) - sw * P * (sv * P) = sv * (P * sw) * P - sw * (P * sv) * P := by
            noncomm_ring
        _ = (sv * dw - sw * dv) * P + (sv * sw - sw * sv) * P * P := by
            rw [e1, e2]; simp only [mul_add, add_mul, sub_mul, mul_sub, mul_assoc]; abel
        _ = _ := by rw [e3, sub_self, zero_mul, zero_mul, add_zero]
    exact key _ _ _ _ _ (DiffOp.partial_mul_scalar dGen _) (DiffOp.partial_mul_scalar dGen _)
      (by rw [← map_mul, ← map_mul (DiffOp.scalar dGen), mul_comm])
  · funext x
    change DiffOp.scalar dGen (toTop x.2 (a * secOf v)) * _ =
      DiffOp.scalar dGen (toTop x.2 a) * (DiffOp.scalar dGen (toTop x.2 (secOf v)) * _)
    rw [map_mul, map_mul, mul_assoc]
    rfl

section Universal

variable (R : Sheaf (_root_.Opens.grothendieckTopology genPt) RingCat.{0})
  (u : genPt.ringCatSheaf ⟶ R) (g : ∀ U : genPt.Opens, Γ(tangentGen.sheaf, U) →+ R.obj.obj (.op U))

/-- The constant section `1` of `V = 𝒪 · d/dt` (the vector field `d/dt`). -/
noncomputable def oneSec (U : genPt.Opens) : Γ(tangentGen.sheaf, U) := toSecOf (1 : Γ(genPt, U))

theorem isRepresentation_top (hg : tangentGen.IsRepresentation u g) (a : Γ(genPt, ⊤)) :
    g ⊤ (oneSec ⊤) * u.hom.app _ a = u.hom.app _ a * g ⊤ (oneSec ⊤) + u.hom.app _ (dGen a) := by
  have := hg.2.1 topAff (oneSec ⊤) a
  rw [tangentGen_anchor, extU_top] at this
  rw [← sub_eq_iff_eq_add']
  rw [this]
  change u.hom.app _ (1 * dGen a) = _
  congr 1
  exact one_mul _

/-- The ring map `ℚ(t)[∂] → R(⊤)` given by `u` and `∂ ↦ g (d/dt)`. -/
noncomputable def liftTop (hg : tangentGen.IsRepresentation u g) : DGen →+* R.obj.obj (.op ⊤) :=
  DiffOp.lift (u.hom.app (.op ⊤)).hom (g ⊤ (oneSec ⊤)) (isRepresentation_top R u g hg)

theorem liftTop_scalar (hg : tangentGen.IsRepresentation u g) (a : Γ(genPt, ⊤)) :
    liftTop R u g hg (DiffOp.scalar dGen a) = u.hom.app (.op ⊤) a :=
  DiffOp.lift_scalar _ _ _ a

theorem liftTop_partial (hg : tangentGen.IsRepresentation u g) :
    liftTop R u g hg (DiffOp.partial dGen) = g ⊤ (oneSec ⊤) :=
  DiffOp.lift_partial _ _ _

open Classical in
/-- The component of `Λ ⟶ R` on `U`. -/
noncomputable def liftApp (hg : tangentGen.IsRepresentation u g) (U : genPt.Opens) :
    lamSheaf.obj.obj (.op U) →+* R.obj.obj (.op U) :=
  if h : pt ∈ U then
    (R.obj.map (homOfLE le_top).op).hom.comp
      ((liftTop R u g hg).comp (Pi.evalRingHom (fun _ : U => DGen) ⟨pt, h⟩))
  else toZeroRing _ _ (sheaf_subsingleton R h)

theorem liftApp_pos (hg : tangentGen.IsRepresentation u g) {U : genPt.Opens} (h : pt ∈ U)
    (f : lamSheaf.obj.obj (.op U)) :
    liftApp R u g hg U f = R.obj.map (homOfLE le_top).op (liftTop R u g hg (f ⟨pt, h⟩)) := by
  rw [liftApp, dif_pos h]
  rfl

theorem R_map_comp {U V W : genPt.Opens} (i : V ⟶ U) (j : W ⟶ V) (k : W ⟶ U)
    (a : R.obj.obj (.op U)) : R.obj.map j.op (R.obj.map i.op a) = R.obj.map k.op a := by
  rw [← RingCat.comp_apply, ← Functor.map_comp]; rfl

/-- The morphism `Λ ⟶ R` of the universal property. -/
noncomputable def lift (hg : tangentGen.IsRepresentation u g) : lamSheaf ⟶ R :=
  ObjectProperty.homMk
    { app := fun U => RingCat.ofHom (liftApp R u g hg U.unop)
      naturality := fun U V i => by
        ext f
        by_cases hV : pt ∈ V.unop
        · have hU : pt ∈ U.unop := i.unop.le hV
          change liftApp R u g hg V.unop (lamSheaf.obj.map i f) =
            R.obj.map i (liftApp R u g hg U.unop f)
          rw [liftApp_pos R u g hg hU, liftApp_pos R u g hg hV]
          exact (R_map_comp R _ i.unop _ _).symm
        · exact @Subsingleton.elim _ (sheaf_subsingleton R hV) _ _ }

theorem lift_app (hg : tangentGen.IsRepresentation u g) (U : genPt.Opens)
    (f : lamSheaf.obj.obj (.op U)) : (lift R u g hg).hom.app (.op U) f = liftApp R u g hg U f :=
  rfl

/-- A section of `Λ` over `U ∋ pt` is the restriction of a constant. -/
theorem lam_eq_res {U : genPt.Opens} (h : pt ∈ U) (f : lamSheaf.obj.obj (.op U)) :
    f = lamSheaf.obj.map (homOfLE le_top).op (fun _ : (⊤ : genPt.Opens) => f ⟨pt, h⟩) := by
  funext x
  change f x = f ⟨pt, h⟩
  congr
  exact Subtype.ext (Subsingleton.elim _ _)

/-- Constant sections `ℚ(t)[∂] → Λ(⊤)`. -/
noncomputable def constLam : DGen →+* lamSheaf.obj.obj (.op ⊤) := Pi.constRingHom _ DGen

theorem lamUnit_top (a : Γ(genPt, ⊤)) :
    lamUnit.hom.app (.op ⊤) a = fun _ => DiffOp.scalar dGen a := by
  funext x
  rw [lamUnit_app]
  congr 1

theorem lamGen_top : lamGen ⊤ (oneSec ⊤) = fun _ => DiffOp.partial dGen := by
  funext x
  rw [lamGen_apply]
  change DiffOp.scalar dGen (toTop x.2 1) * _ = _
  rw [map_one, map_one, one_mul]

theorem lift_unique (hg : tangentGen.IsRepresentation u g) (φ : lamSheaf ⟶ R)
    (h1 : lamUnit ≫ φ = u) (h2 : ∀ U v, φ.hom.app (.op U) (lamGen U v) = g U v) :
    φ = lift R u g hg := by
  have hΦ : (φ.hom.app (.op ⊤)).hom.comp constLam = liftTop R u g hg := by
    apply DiffOp.ringHom_ext
    · intro a
      rw [RingHom.comp_apply, liftTop_scalar, ← h1]
      exact congrArg (fun y => φ.hom.app (.op ⊤) y) (lamUnit_top a).symm
    · rw [RingHom.comp_apply, liftTop_partial, ← h2]
      exact congrArg (fun y => φ.hom.app (.op ⊤) y) lamGen_top.symm
  apply Sheaf.hom_ext
  ext U f
  by_cases h : pt ∈ U.unop
  · change φ.hom.app U f = liftApp R u g hg U.unop f
    rw [liftApp_pos R u g hg h, ← hΦ, RingHom.comp_apply]
    conv_lhs => rw [lam_eq_res h f]
    exact ConcreteCategory.congr_hom (φ.hom.naturality (homOfLE (le_top : U.unop ≤ ⊤)).op)
      (constLam (f ⟨pt, h⟩))
  · exact @Subsingleton.elim _ (sheaf_subsingleton R h) _ _

theorem lift_spec (hg : tangentGen.IsRepresentation u g) :
    lamUnit ≫ lift R u g hg = u ∧ ∀ U v, (lift R u g hg).hom.app (.op U) (lamGen U v) = g U v := by
  constructor
  · apply Sheaf.hom_ext
    ext U a
    by_cases h : pt ∈ U.unop
    · change liftApp R u g hg U.unop (lamUnit.hom.app U a) = u.hom.app U a
      rw [liftApp_pos R u g hg h]
      change R.obj.map _ (liftTop R u g hg (DiffOp.scalar dGen (toTop h a))) = _
      rw [liftTop_scalar]
      exact (ConcreteCategory.congr_hom (u.hom.naturality (homOfLE (le_top : U.unop ≤ ⊤)).op)
        (toTop h a)).symm.trans (congrArg (fun y => u.hom.app U y) (toTop_res h a))
    · exact @Subsingleton.elim _ (sheaf_subsingleton R h) _ _
  · intro U v
    rw [lift_app]
    by_cases h : pt ∈ U
    · rw [liftApp_pos R u g hg h, lamGen_apply, map_mul, liftTop_scalar,
        liftTop_partial, map_mul]
      have e1 : R.obj.map (homOfLE le_top).op (u.hom.app (.op ⊤) (toTop h (secOf v))) =
          u.hom.app (.op U) (secOf v) := by
        exact (ConcreteCategory.congr_hom (u.hom.naturality (homOfLE (le_top : U ≤ ⊤)).op)
          (toTop h (secOf v))).symm.trans
            (congrArg (fun y => u.hom.app (.op U) y) (toTop_res h (secOf v)))
      have e2 : R.obj.map (homOfLE le_top).op (g ⊤ (oneSec ⊤)) = g U (oneSec U) := by
        rw [← hg.1 (homOfLE le_top)]
        congr 1
      rw [e1, e2, ← hg.2.2.2]
      congr 1
      change secOf v * 1 = secOf v
      exact mul_one _
    · exact @Subsingleton.elim _ (sheaf_subsingleton R h) _ _

end Universal

/-- **`Λ(T(X/S)) = D_{ℚ(t)/ℚ}`** for `X = Spec ℚ(t)` (the generic point of `𝔸¹_ℚ`) over
`S = Spec ℚ`: the sheaf of rings of differential operators `ℚ(t)[∂]`, `∂ a - a ∂ = da/dt`,
generated by `𝒪_X` and the relative tangent sheaf `𝒪 · d/dt`. -/
noncomputable def envGen : tangentGen.Envelope where
  ring := lamSheaf
  unit := lamUnit
  gen := lamGen
  isRepresentation := lamSheaf_isRepresentation
  universal R u g hg :=
    ⟨lift R u g hg, lift_spec R u g hg, fun φ hφ => lift_unique R u g hg φ hφ.1 hφ.2⟩

/-- Nondegeneracy: `𝒪_X(X) = ℚ(t) → Λ(X) = ℚ(t)[∂]` is injective, so `Λ ≠ 0`. -/
theorem envGen_unit_injective : Function.Injective (envGen.unit.hom.app (.op ⊤)) :=
  fun a b h => DiffOp.scalar_injective dGen
    (congrFun ((lamUnit_top a).symm.trans (h.trans (lamUnit_top b))) ⟨pt, trivial⟩)

end Envelope

section DSing

/-- The structure sheaf of `Spec ℚ(t)` as an abelian presheaf. -/
noncomputable abbrev ab : genPt.Opensᵒᵖ ⥤ Ab.{0} :=
  (SheafOfModules.unit genPt.ringCatSheaf).val.presheaf

theorem gen_subsingleton {U : genPt.Opens} (h : pt ∉ U) : Subsingleton Γ(genPt, U) :=
  CommRingCat.subsingleton_of_isTerminal (genPt.sheaf.isTerminalOfEqEmpty (eq_bot_of_not_mem h))

/-- `Γ(⊤) ≃ Γ(U)` for `U ∋ pt`. -/
noncomputable def resEquiv {U : genPt.Opens} (h : pt ∈ U) : Γ(genPt, ⊤) ≃ₗ[ℤ] ab.obj (.op U) :=
  { toFun := genPt.presheaf.map (homOfLE le_top).op
    invFun := toTop h
    map_add' := map_add _
    map_smul' := fun n a => map_zsmul (genPt.presheaf.map (homOfLE le_top).op).hom n a
    left_inv := fun a => by
      change genPt.presheaf.map _ (genPt.presheaf.map _ a) = a
      rw [resOf_comp _ _ (𝟙 ⊤), resOf_id]
    right_inv := fun a => toTop_res h a }

open Classical in
/-- `Λ(U) = (U → ℚ(t)[∂])` acting on `𝒪(U)`: at the point, by `a ↦ a ·` and `∂ ↦ d/dt`. -/
noncomputable def actU (U : genPt.Opensᵒᵖ) : lamSheaf.obj.obj U →+* Module.End ℤ (ab.obj U) :=
  if h : pt ∈ U.unop then
    (resEquiv h).conjRingEquiv.toRingHom.comp
      ((DiffOp.act dGen).comp (Pi.evalRingHom (fun _ : U.unop => DGen) ⟨pt, h⟩))
  else toZeroRing _ _
    ⟨fun f g => LinearMap.ext fun x => @Subsingleton.elim _ (gen_subsingleton h) _ _⟩

theorem actU_pos {U : genPt.Opensᵒᵖ} (h : pt ∈ U.unop) (f : lamSheaf.obj.obj U) (m : ab.obj U) :
    actU U f m =
      genPt.presheaf.map (homOfLE le_top).op (DiffOp.act dGen (f ⟨pt, h⟩) (toTop h m)) := by
  rw [actU, dif_pos h]
  rfl

noncomputable instance modU (U : genPt.Opensᵒᵖ) : Module (lamSheaf.obj.obj U) (ab.obj U) :=
  Module.compHom _ (actU U)

theorem smul_def {U : genPt.Opensᵒᵖ} (f : lamSheaf.obj.obj U) (m : ab.obj U) :
    f • m = actU U f m := rfl

/-- The `Λ`-module `(𝒪, d/dt)`: `ℚ(t)` with `ℚ(t)[∂]` acting by multiplication and `d/dt`. -/
noncomputable def lamModule : SheafOfModules.{0} lamSheaf where
  val := PresheafOfModules.ofPresheaf ab fun U V i f m => by
    by_cases hV : pt ∈ V.unop
    · have hU : pt ∈ U.unop := i.unop.le hV
      rw [smul_def, smul_def, actU_pos hU, actU_pos hV]
      refine (resOf_comp (homOfLE le_top) i.unop (homOfLE le_top) _).trans ?_
      exact congrArg (fun y => genPt.presheaf.map (homOfLE le_top).op
        (DiffOp.act dGen (f ⟨pt, hU⟩) y)) (toTop_map i.unop hV m).symm
    · exact @Subsingleton.elim _ (gen_subsingleton hV) _ _
  isSheaf := (SheafOfModules.unit genPt.ringCatSheaf).isSheaf

/-- The structure sheaf is finitely presented (one generator, no relations). -/
theorem unit_isFinitePresentation {Z : Scheme.{0}} :
    SheafOfModules.IsFinitePresentation (SheafOfModules.unit Z.ringCatSheaf) := by
  have hF : SheafOfModules.IsFinitePresentation
      (SheafOfModules.free (R := Z.ringCatSheaf) PUnit.{1}) := by
    let P : SheafOfModules.Presentation (SheafOfModules.free (R := Z.ringCatSheaf) PUnit.{1}) :=
      SheafOfModules.presentationOfIsCokernelFree
        (0 : SheafOfModules.free (R := Z.ringCatSheaf) PEmpty.{1} ⟶ _) (𝟙 _) (by simp)
        (CokernelCofork.IsColimit.ofId _ rfl)
    let Q := P.quasicoherentData
    constructor
    refine ⟨Q.shrink, ?_⟩
    constructor
    intro i
    exact ⟨⟨inferInstanceAs (Finite PUnit)⟩, ⟨inferInstanceAs (Finite PEmpty)⟩⟩
  exact (SheafOfModules.isFinitePresentation _).prop_of_iso
    (coproductUniqueIso (fun _ : PUnit.{1} => SheafOfModules.unit Z.ringCatSheaf)) hF

/-- The underlying `𝒪`-module of `(𝒪, d/dt)`. -/
noncomputable abbrev lamModuleUnder : genPt.Modules :=
  (SheafOfModules.restrictScalars lamUnit).obj lamModule

/-- Sections of the structure ring sheaf are functions. -/
def rOf {U : genPt.Opensᵒᵖ} (r : genPt.ringCatSheaf.obj.obj U) : Γ(genPt, U.unop) := r

/-- Sections of the abelian presheaf are functions. -/
def mOf {U : genPt.Opensᵒᵖ} (m : ab.obj U) : Γ(genPt, U.unop) := m

/-- Functions as sections of the abelian presheaf. -/
def toAbOf {U : genPt.Opensᵒᵖ} (a : Γ(genPt, U.unop)) : ab.obj U := a

theorem lamModule_smul_unit (U : genPt.Opensᵒᵖ) (r : genPt.ringCatSheaf.obj.obj U)
    (m : ab.obj U) : (lamUnit.hom.app U r) • m = toAbOf (rOf r * mOf m) := by
  by_cases h : pt ∈ U.unop
  · rw [smul_def, actU_pos h]
    change genPt.presheaf.map _ (DiffOp.act dGen (DiffOp.scalar dGen (toTop h r)) (toTop h m)) = _
    rw [DiffOp.act_scalar]
    exact (congrArg _ (map_mul (toTop h) (rOf r) (mOf m)).symm).trans (toTop_res h _)
  · exact @Subsingleton.elim _ (gen_subsingleton h) _ _

/-- `𝒪 ≅` the underlying `𝒪`-module of `(𝒪, d/dt)` (the identity on sections). -/
noncomputable def unitIsoUnder : SheafOfModules.unit genPt.ringCatSheaf ≅ lamModuleUnder where
  hom := (SheafOfModules.fullyFaithfulForget _).preimage
    (PresheafOfModules.homMk (𝟙 _) fun U r m => (lamModule_smul_unit U r m).symm)
  inv := (SheafOfModules.fullyFaithfulForget _).preimage
    (PresheafOfModules.homMk (𝟙 _) fun U r m => lamModule_smul_unit U r m)
  hom_inv_id := by
    apply (SheafOfModules.fullyFaithfulForget _).map_injective
    ext U : 2
    rfl
  inv_hom_id := by
    apply (SheafOfModules.fullyFaithfulForget _).map_injective
    ext U : 2
    rfl

/-- **The `Λ^{D,sing}`-module `(𝒪_X, d/dt)`** on `X = Spec ℚ(t) → S = Spec ℚ`: the structure
sheaf with `ℚ(t)[∂]` acting by multiplication and `∂ ↦ d/dt` (the trivial flat connection);
its underlying `𝒪_X`-module is `𝒪_X`, coherent. -/
noncomputable def dSing :
    tangentGen.DSingModule tangentGen_isRelativeTangent envGen where
  module := lamModule
  coherent := (SheafOfModules.isFinitePresentation _).prop_of_iso unitIsoUnder
    unit_isFinitePresentation

/-- Nondegeneracy: `∂` acts on `(𝒪, d/dt)` as `d/dt`, so `∇_{d/dt} t = 1`. -/
theorem dSing_connection_coord :
    mOf (dSing.connection ⊤ (oneSec ⊤) (toAbOf (U := .op ⊤) coordGen)) = 1 := by
  change mOf (actU (.op ⊤) (lamGen ⊤ (oneSec ⊤)) (toAbOf coordGen)) = 1
  rw [actU_pos (U := .op ⊤) trivial, lamGen_apply]
  change genPt.presheaf.map _ (DiffOp.act dGen (DiffOp.scalar dGen (toTop (U := ⊤) (y := pt)
    trivial (1 : Γ(genPt, ⊤))) * DiffOp.partial dGen) (toTop (U := ⊤) (y := pt) trivial coordGen))
      = 1
  rw [map_one, map_one, one_mul, DiffOp.act_partial]
  rw [show toTop (U := ⊤) (y := pt) trivial coordGen = coordGen from resOf_id _ _,
    dGen_coordGen, map_one]

end DSing

section FrameBundle

variable {T P Y : Scheme.{0}}

/-- `U ↦ f⁻¹ U` is final: `⊤` is terminal among the opens `V` with `U ≤ f⁻¹ V`. -/
instance opensMap_final (f : T ⟶ Y) : (TopologicalSpace.Opens.map f.base).Final :=
  ⟨fun d => isConnected_of_isTerminal _
    (IsTerminal.ofUniqueHom (Y := StructuredArrow.mk (Y := ⊤) (homOfLE le_top))
      (fun A => StructuredArrow.homMk (homOfLE le_top) (Subsingleton.elim _ _))
      (fun A m => StructuredArrow.ext _ _ (Subsingleton.elim _ _)))⟩

instance pushforward_isRightAdjoint (f : T ⟶ Y) :
    (SheafOfModules.pushforward.{0} f.toRingCatSheafHom).IsRightAdjoint :=
  (Scheme.Modules.pullbackPushforwardAdjunction f).isRightAdjoint

/-- The unit sheaf `𝒪_Y`. -/
noncomputable abbrev unitM (Y : Scheme.{0}) : Y.Modules := SheafOfModules.unit Y.ringCatSheaf

/-- `f^* 𝒪_Y ⟶ 𝒪_T`, an isomorphism. -/
noncomputable def cU (f : T ⟶ Y) : (Scheme.Modules.pullback f).obj (unitM Y) ⟶ unitM T :=
  SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom

instance (f : T ⟶ Y) : IsIso (cU f) :=
  SheafOfModules.instIsIsoPullbackObjUnitToUnitOfFinal _

/-- `𝒪_Y ⟶ f_* 𝒪_T`. -/
noncomputable def uU (f : T ⟶ Y) : unitM Y ⟶ (Scheme.Modules.pushforward f).obj (unitM T) :=
  SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom

theorem homEquiv_cU (f : T ⟶ Y) :
    (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ (cU f) = uU f :=
  SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit _

theorem uU_comp (h : T ⟶ P) (p : P ⟶ Y) :
    uU p ≫ (Scheme.Modules.pushforward p).map (uU h) ≫
      ((Scheme.Modules.pushforwardComp h p).hom.app (unitM T)) = uU (h ≫ p) := by
  ext U x
  rfl

/-- `c_{h ≫ p} ∘ (pullbackComp) = c_h ∘ h^* c_p`. -/
theorem pullbackComp_cU (h : T ⟶ P) (p : P ⟶ Y) :
    (Scheme.Modules.pullbackComp h p).hom.app (unitM Y) ≫ cU (h ≫ p) =
      (Scheme.Modules.pullback h).map (cU p) ≫ cU h := by
  let adj := (Scheme.Modules.pullbackPushforwardAdjunction p).comp
    (Scheme.Modules.pullbackPushforwardAdjunction h)
  have hc := unit_conjugateEquiv adj (Scheme.Modules.pullbackPushforwardAdjunction (h ≫ p))
    (Scheme.Modules.pullbackComp h p).inv (unitM Y)
  rw [Scheme.Modules.conjugateEquiv_pullbackComp_inv] at hc
  simp only [Functor.comp_obj] at hc
  have e2 : adj.homEquiv _ _ ((Scheme.Modules.pullback h).map (cU p) ≫ cU h) ≫
      (Scheme.Modules.pushforwardComp h p).hom.app (unitM T) = uU (h ≫ p) := by
    rw [Adjunction.comp_homEquiv]
    dsimp only [Equiv.trans_apply]
    rw [Adjunction.homEquiv_naturality_left, homEquiv_cU, Adjunction.homEquiv_naturality_right,
      homEquiv_cU, Category.assoc, uU_comp]
  have e1 : adj.homEquiv _ _ ((Scheme.Modules.pullbackComp h p).hom.app (unitM Y) ≫ cU (h ≫ p)) ≫
      (Scheme.Modules.pushforwardComp h p).hom.app (unitM T) = uU (h ≫ p) := by
    rw [Adjunction.homEquiv_unit, Functor.map_comp, Category.assoc, Category.assoc,
      (Scheme.Modules.pushforwardComp h p).hom.naturality,
      (Scheme.Modules.pushforwardComp h p).hom.naturality_assoc]
    simp only [Functor.comp_obj]
    rw [reassoc_of% hc,
      ← Functor.map_comp_assoc, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp,
      ← homEquiv_cU, Adjunction.homEquiv_unit]
  apply adj.homEquiv _ _ |>.injective
  rw [← cancel_mono ((Scheme.Modules.pushforwardComp h p).hom.app (unitM T)), e1, e2]

/-- Functions as sections of `𝒪` as a module. -/
def toU {U : T.Opens} (a : Γ(T, U)) : Γ(unitM T, U) := a

/-- Sections of `𝒪` as a module are functions. -/
def ofU {U : T.Opens} (a : Γ(unitM T, U)) : Γ(T, U) := a

/-- The global section `x` as a compatible family of sections. -/
noncomputable def topSection {M : T.Modules} (x : Γ(M, ⊤)) : M.sections :=
  ⟨fun V => M.presheaf.map (homOfLE le_top : V.unop ⟶ ⊤).op x, fun {V V'} i => by
    change M.presheaf.map i _ = _
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    rfl⟩

/-- The morphism `𝒪_T ⟶ M` sending `1` to a global section `x`. -/
noncomputable def hat {M : T.Modules} (x : Γ(M, ⊤)) : unitM T ⟶ M :=
  M.unitHomEquiv.symm (topSection x)

theorem hat_app {M : T.Modules} (x : Γ(M, ⊤)) : (hat x).app ⊤ (toU 1) = x := by
  have := congrArg (fun s : SheafOfModules.sections M => s.val (.op ⊤))
    (M.unitHomEquiv.apply_symm_apply (topSection x))
  refine this.trans ?_
  change M.presheaf.map (𝟙 _) x = x
  rw [CategoryTheory.Functor.map_id]
  rfl

theorem app_res {M N : T.Modules} (φ : M ⟶ N) {U V : T.Opens} (i : V ⟶ U) (x : Γ(M, U)) :
    φ.app V (M.presheaf.map i.op x) = N.presheaf.map i.op (φ.app U x) :=
  ConcreteCategory.congr_hom (φ.mapPresheaf.naturality i.op) x

theorem res_one {U V : T.Opens} (i : V ⟶ U) :
    (unitM T).presheaf.map i.op (toU 1) = toU 1 :=
  map_one (T.presheaf.map i.op).hom

theorem uU_one (f : T ⟶ Y) (U : Y.Opens) : (uU f).app U (toU 1) = toU 1 :=
  map_one (f.app U).hom

theorem uU_apply (f : T ⟶ Y) (U : Y.Opens) (a : Γ(Y, U)) : (uU f).app U (toU a) = toU (f.app U a) :=
  rfl

theorem unit_hat (h : T ⟶ P) {M : P.Modules} (x : Γ(M, ⊤)) :
    hat x ≫ (Scheme.Modules.pullbackPushforwardAdjunction h).unit.app M =
      uU h ≫ (Scheme.Modules.pushforward h).map
        (inv (cU h) ≫ (Scheme.Modules.pullback h).map (hat x)) := by
  rw [← homEquiv_cU, ← Adjunction.homEquiv_naturality_right, IsIso.hom_inv_id_assoc,
    Adjunction.homEquiv_unit]
  exact ((Scheme.Modules.pullbackPushforwardAdjunction h).unit.naturality (hat x))

/-- An endomorphism `m` of `𝒪_T` with `c_h ≫ m = h^* y ≫ c_h` is multiplication by `h^♯ (y 1)`. -/
theorem endo_app (h : T ⟶ P) (y : unitM P ⟶ unitM P) (m : unitM T ⟶ unitM T)
    (hm : cU h ≫ m = (Scheme.Modules.pullback h).map y ≫ cU h) :
    ofU (m.app ⊤ (toU 1)) = h.appTop (ofU (y.app ⊤ (toU 1))) := by
  have e := congrArg ((Scheme.Modules.pullbackPushforwardAdjunction h).homEquiv _ _) hm
  rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_left, homEquiv_cU] at e
  have e' := congrArg (fun φ : unitM P ⟶ (Scheme.Modules.pushforward h).obj (unitM T) =>
    φ.app ⊤ (toU 1)) e
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, uU_one] at e'
  exact e'.trans (uU_apply h ⊤ _)

theorem pullbackCongr_rfl_app (g : T ⟶ Y) (w : g = g) (M : Y.Modules) :
    (Scheme.Modules.pullbackCongr w).hom.app M = 𝟙 _ := by
  simp [Scheme.Modules.pullbackCongr]

/-- The pullback along `h` of a global section `x` of `p^* 𝒪_Y` (the formula of `FrameBundle`),
read through `c_{h ≫ p}`, is `h^♯` of `x` read through `c_p`. -/
theorem pull_section (h : T ⟶ P) (p : P ⟶ Y) (g : T ⟶ Y) (w : h ≫ p = g)
    (x : Γ((Scheme.Modules.pullback p).obj (unitM Y), ⊤)) :
    ofU ((cU g).app ⊤ (((Scheme.Modules.pullbackCongr w).hom.app (unitM Y)).app ⊤
      (((Scheme.Modules.pullbackComp h p).hom.app (unitM Y)).app ⊤
        (((Scheme.Modules.pullback h).obj _).presheaf.map
          (homOfLE (Scheme.Hom.preimage_top h).ge).op
          (((Scheme.Modules.pullbackPushforwardAdjunction h).unit.app _).app ⊤ x))))) =
      h.appTop (ofU ((cU p).app ⊤ x)) := by
  subst w
  rw [pullbackCongr_rfl_app]
  set k := inv (cU h) ≫ (Scheme.Modules.pullback h).map (hat x)
  have A : ((Scheme.Modules.pullbackPushforwardAdjunction h).unit.app _).app ⊤ x =
      k.app (h ⁻¹ᵁ ⊤) (toU 1) := by
    have := congrArg (fun φ => Scheme.Modules.Hom.app φ ⊤ (toU 1)) (unit_hat h x)
    simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, hat_app] at this
    rw [this, uU_one]
    rfl
  rw [A, ← app_res, res_one]
  set m := inv (cU h) ≫ (Scheme.Modules.pullback h).map (hat x ≫ cU p) ≫ cU h
  have hkm : k ≫ (Scheme.Modules.pullbackComp h p).hom.app (unitM Y) ≫ cU (h ≫ p) = m := by
    rw [pullbackComp_cU]
    simp [k, m]
  have B := congrArg (fun φ => Scheme.Modules.Hom.app φ ⊤ (toU 1)) hkm
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at B
  simp only [Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
  rw [B, endo_app h (hat x ≫ cU p) m (by simp [m])]
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, hat_app]

/-- An isomorphism of `𝒪_T`-modules on sections over `U`, as a `Γ(T, U)`-linear equivalence. -/
noncomputable def appEquiv {G G' : T.Modules} (φ : G ⟶ G') [IsIso φ] (U : T.Opens) :
    Γ(G, U) ≃ₗ[Γ(T, U)] Γ(G', U) where
  toFun := φ.app U
  map_add' := map_add _
  map_smul' := Scheme.Modules.Hom.app_smul φ
  invFun := (inv φ).app U
  left_inv x := by
    rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, IsIso.hom_inv_id]
    rfl
  right_inv x := by
    rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, IsIso.inv_hom_id]
    rfl

theorem isFrame_iso {G G' : T.Modules} (φ : G ⟶ G') [IsIso φ] {n : ℕ} (e : Fin n → Γ(G, ⊤)) :
    Scheme.Modules.IsFrame G e ↔ Scheme.Modules.IsFrame G' (fun i => φ.app ⊤ (e i)) := by
  refine forall_congr' fun U => ?_
  have hf : (fun i => G'.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (φ.app ⊤ (e i))) =
      appEquiv φ U ∘ (fun i => G.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (e i)) :=
    funext fun i => (app_res φ _ _).symm
  rw [hf, Set.range_comp, show ⇑(appEquiv φ U) = ⇑(appEquiv φ U).toLinearMap from rfl,
    Submodule.span_image, Submodule.map_eq_top_iff]
  refine and_congr ⟨fun h => h.map' _ (appEquiv φ U).ker, fun h => h.of_comp _⟩ Iff.rfl

theorem isFrame_unit (a : Γ(T, ⊤)) :
    Scheme.Modules.IsFrame (unitM T) (fun _ : Fin 1 => toU a) ↔ IsUnit a := by
  constructor
  · intro h
    have h2 := (h ⊤).2
    rw [Set.range_const, Submodule.eq_top_iff'] at h2
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (h2 (toU 1))
    refine IsUnit.of_mul_eq_one r ?_
    rw [mul_comm]
    have e : (unitM T).presheaf.map (homOfLE (le_top : (⊤ : T.Opens) ≤ ⊤)).op (toU a) = toU a := by
      rw [show homOfLE (le_top : (⊤ : T.Opens) ≤ ⊤) = 𝟙 _ from rfl, op_id,
        CategoryTheory.Functor.map_id]
      rfl
    rw [e] at hr
    exact hr
  · intro ha U
    have hb : IsUnit (T.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op a) := ha.map _
    set b := T.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op a with hbdef
    change LinearIndependent Γ(T, U) (fun _ : Fin 1 => toU (U := U) b) ∧
      Submodule.span Γ(T, U) (Set.range fun _ : Fin 1 => toU (U := U) b) = ⊤
    refine ⟨?_, ?_⟩
    · rw [Fintype.linearIndependent_iff]
      intro g hg i
      rw [Fin.sum_univ_one] at hg
      rw [Subsingleton.elim i 0]
      exact (hb.mul_left_eq_zero).mp hg
    · rw [Set.range_const, Submodule.eq_top_iff']
      intro x
      refine Submodule.mem_span_singleton.mpr ⟨ofU x * ↑hb.unit⁻¹, ?_⟩
      change ofU x * ↑hb.unit⁻¹ * b = x
      rw [mul_assoc, IsUnit.val_inv_mul, mul_one]
      rfl

/-- `ℤ[t, t⁻¹]`, the coordinate ring of `𝔾_m = GL₁` over `ℤ`. -/
abbrev Laurent : Type := Localization.Away (Polynomial.X : Polynomial ℤ)

/-- `𝔾_m = Spec ℤ[t, t⁻¹]`. -/
noncomputable abbrev gm : Scheme.{0} := Spec (.of Laurent)

/-- `Spec ℤ`. -/
noncomputable abbrev specZ : Scheme.{0} := Spec (.of ℤ)

/-- The structure morphism `𝔾_m ⟶ Spec ℤ`. -/
noncomputable def gmProj : gm ⟶ specZ := specZIsTerminal.from _

/-- The coordinate `t`, a unit of `Γ(𝔾_m, ⊤)`. -/
noncomputable def tGm : Γ(gm, ⊤) :=
  (Scheme.ΓSpecIso (.of Laurent)).inv (algebraMap (Polynomial ℤ) Laurent Polynomial.X)

theorem tGm_isUnit : IsUnit tGm :=
  (IsLocalization.Away.algebraMap_isUnit _).map _

/-- The ring map `ℤ[t, t⁻¹] → Γ(T, ⊤)`, `t ↦ a`, for a unit `a`. -/
noncomputable def gmLift (a : Γ(T, ⊤)) (ha : IsUnit a) : Laurent →+* Γ(T, ⊤) :=
  IsLocalization.Away.lift (Polynomial.X : Polynomial ℤ)
    (g := Polynomial.eval₂RingHom (Int.castRingHom _) a) (by simpa using ha)

/-- The morphism `T ⟶ 𝔾_m` given by a unit `a` of `Γ(T, ⊤)`. -/
noncomputable def toGm (a : Γ(T, ⊤)) (ha : IsUnit a) : T ⟶ gm :=
  T.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (gmLift a ha))

theorem toGm_appTop (a : Γ(T, ⊤)) (ha : IsUnit a) : (toGm a ha).appTop tGm = a := by
  have h1 := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (gmLift a ha))
  have h2 := congrArg (fun φ => φ ((Scheme.ΓSpecIso _).inv
    (algebraMap (Polynomial ℤ) Laurent Polynomial.X))) h1
  simp only [CommRingCat.comp_apply, Iso.inv_hom_id_apply] at h2
  change T.toSpecΓ.appTop ((Spec.map (CommRingCat.ofHom (gmLift a ha))).appTop
    ((Scheme.ΓSpecIso _).inv (algebraMap (Polynomial ℤ) Laurent Polynomial.X))) = a
  rw [Scheme.toSpecΓ_appTop]
  exact h2.trans (by simp [gmLift])

theorem gm_hom_ext (h₁ h₂ : T ⟶ gm) (H : h₁.appTop tGm = h₂.appTop tGm) : h₁ = h₂ := by
  apply ext_of_isAffine
  rw [← cancel_epi (Scheme.ΓSpecIso (.of Laurent)).inv]
  apply CommRingCat.hom_ext
  apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial ℤ))
  apply Polynomial.ringHom_ext
  · intro n
    have key : ∀ f g : Polynomial ℤ →+* Γ(T, ⊤), f (Polynomial.C n) = g (Polynomial.C n) :=
      fun f g => (eq_intCast (f.comp Polynomial.C) n).trans
        (eq_intCast (g.comp Polynomial.C) n).symm
    exact key _ _
  · exact H

/-- The universal frame `t` of `gmProj^* 𝒪`. -/
noncomputable def gmFrame : Fin 1 → Γ((Scheme.Modules.pullback gmProj).obj (unitM specZ), ⊤) :=
  fun _ => (inv (cU gmProj)).app ⊤ (toU tGm)

theorem cU_gmFrame (i : Fin 1) : (cU gmProj).app ⊤ (gmFrame i) = toU tGm := by
  rw [gmFrame, ← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, IsIso.inv_hom_id]
  rfl

theorem isFrame_pullback (g : T ⟶ Y) (e : Fin 1 → Γ((Scheme.Modules.pullback g).obj (unitM Y), ⊤)) :
    Scheme.Modules.IsFrame _ e ↔ IsUnit (ofU ((cU g).app ⊤ (e 0))) := by
  rw [isFrame_iso (cU g), ← isFrame_unit]
  exact Iff.of_eq (congrArg _ (funext fun i => by rw [Subsingleton.elim i 0]; rfl))

/-- **The frame bundle of `𝒪` on `Spec ℤ` is `𝔾_m = GL₁ = Spec ℤ[t, t⁻¹]`**, with universal
frame the coordinate `t`: a frame of `g^* 𝒪 ≅ 𝒪_T` is a unit `a` of `Γ(T, ⊤)`, classified by
the unique `T ⟶ 𝔾_m` with `t ↦ a` (the trivial-bundle case `X × GL(n)` of the source, `n = 1`).
-/
noncomputable def gmFrameBundle : Scheme.FrameBundle (unitM specZ) 1 where
  total := gm
  proj := gmProj
  frame := gmFrame
  isFrame := by
    rw [isFrame_pullback, cU_gmFrame]
    exact tGm_isUnit
  universal T g e he := by
    rw [isFrame_pullback] at he
    refine ⟨toGm _ he, ⟨specZIsTerminal.hom_ext _ _, fun i => ?_⟩, fun h' ⟨w', hw'⟩ => ?_⟩
    · rw [Subsingleton.elim i 0]
      apply (appEquiv (cU g) ⊤).injective
      change ofU ((cU g).app ⊤ (e 0)) = ofU ((cU g).app ⊤ _)
      rw [pull_section, cU_gmFrame]
      exact (toGm_appTop _ he).symm
    · apply gm_hom_ext
      have := congrArg (fun x => ofU ((cU g).app ⊤ x)) (hw' 0)
      simp only at this
      rw [pull_section, cU_gmFrame] at this
      rw [toGm_appTop]
      exact this.symm

end FrameBundle

end RT.Witnesses.AlgebraicGeometry.DModule.LambdaModule
