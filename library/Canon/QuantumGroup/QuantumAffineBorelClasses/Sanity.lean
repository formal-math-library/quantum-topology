/-
Tests for tensor products, restrictions and multiplicities of modules over the Borel algebra.
-/
import Canon.GarsideBaxter.GrothendieckRing
import Canon.Lemmas.GarsideBaxter.Baxter.OneDimensionalWeights
import Canon.Lemmas.GarsideBaxter.Borel.HighestWeight
import Canon.Lemmas.GarsideBaxter.Examples.CharacterClasses
import Canon.Lemmas.GarsideBaxter.Examples.EvalPair
import Canon.Lemmas.GarsideBaxter.Examples.PrefundamentalSlTwo
import Canon.Lemmas.GarsideBaxter.Loop.BorelHopf
import Canon.Lemmas.GarsideBaxter.Loop.Tensor
import Canon.Lemmas.GarsideBaxter.Prefundamental.SymmetryScaling
import Canon.Lemmas.GarsideBaxter.QChar.GrothendieckMul
import Canon.Lemmas.GarsideBaxter.QChar.TrivialModule
import Canon.Lemmas.QuantumAffine.Borel.RestrictCategoryO
import Canon.Lemmas.QuantumAffine.CategoryO.Series
import Canon.Lemmas.QuantumAffine.CategoryO.TensorList
import Canon.Lemmas.QuantumGroup.QuantumAffine.BorelModules
import Canon.QuantumGroup.QuantumAffineBorel.Sanity
import Canon.QuantumGroup.QuantumAffineBorelClasses
import Canon.QuantumGroup.QuantumAffineModule.Sanity
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Tests for modules over the Borel algebra and their classes

* The restriction of a type 1 module has the same operators; on the evaluation module of `sl(2)`
  at `q = 2` the values of `e` and `k`.
* The empty tensor product is `[1]`, a product of one factor is that factor, one of `n + 1`
  factors is the product of the first with that of the rest,
  `[μ] ⊗ [ν] = [μν]` and no other `[ρ]`; a wrong `e` or a wrong `e_0` fails; a tensor product of
  type 1 modules for the opposite coproduct restricts to one here, with the factors reversed.
* The twist by `1` is the module, twists compose, `[μ](c) = [μ]`; the twist by `c` of the
  evaluation module at `a` is the one at `c a` and no other.
* A multiplicity is at most the dimension; `[μ]` and the evaluation module contain themselves
  once and nothing else; two copies of `[μ]` contain it twice.
* The class in the Grothendieck ring is additive in short exact sequences, that of a simple module
  is its own basis element, and those of `[μ]`, `[ν]` differ for `μ ≠ ν`.
* In category `O` its coefficients are natural numbers, also on infinite-dimensional objects: the
  sum of all `[q^(-2n)]` contains each once, `L^+_b` is one basis element. Outside, infinitely
  many copies of `[μ]` have the coefficient `⊤`.
* Two objects of `O` have one class exactly when they have one q-character. The class of a tensor
  product depends on the classes of the factors only, is the product of
  `GarsideBaxter.Borel.grothendieckMul`, and is distributive, commutative, associative, with unit
  the trivial module; it is not found by multiplying the ℓ-weights.
-/

namespace QuantumGroup

open TensorProduct
open scoped ModuleCat

namespace QuantumAffineBorelClassesSanity

open QuantumAffine QuantumAffine.Borel QuantumAffineBorelSanity

section general

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

omit [Fintype I] [DecidableEq I] in
/-- Value. The quantum loop algebra acts on a type 1 module as the quantum affine algebra. -/
theorem loopEnd_toLoop (V : TypeOneModule C q) (u : QuantumAffine C q) (v : V) :
    V.loopEnd (toLoop C q u) v = u • v :=
  LinearMap.congr_fun (RingQuot.liftAlgHom_mkAlgHom_apply ℂ _ _ u) v

/-- A vector of a type 1 module, in its restriction. -/
noncomputable def toRestrict (V : TypeOneModule C q) : V ≃ₗ[ℂ] restrict C q V where
  toFun v := v
  invFun v := v
  map_add' _ _ := rfl
  map_smul' c v := by
    show c • v = V.loopEnd (algebraMap ℂ (QuantumLoop C q) c) v
    rw [AlgHom.commutes]
    rfl

/-- Value. An element of the Borel algebra acts on the restriction as on the module. -/
theorem restrict_smul (V : TypeOneModule C q) (u : QuantumAffine C q)
    (h : toLoop C q u ∈ borel C q) (v : V) :
    (⟨_, h⟩ : borel C q) • toRestrict V v = toRestrict V (u • v) :=
  loopEnd_toLoop V u v

/-- Property. A restriction forgets only operators: it is nonzero when the module is. -/
theorem nontrivial_restrict :
    ∀ {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
      (V : TypeOneModule C q), Nontrivial V → Nontrivial (restrict C q V) :=
  fun _ h => h

/-- Property. Isomorphic modules have the same simple highest ℓ-weights. -/
theorem isSimpleOfLWeight_congr {V W : Type} [AddCommGroup V] [Module ℂ V] [Module (borel C q) V]
    [IsScalarTower ℂ (borel C q) V] [AddCommGroup W] [Module ℂ W] [Module (borel C q) W]
    [IsScalarTower ℂ (borel C q) W] (e : V ≃ₗ[borel C q] W) {Ψ : I → PowerSeries ℂ}
    (h : IsSimpleOfLWeight C q V Ψ) : IsSimpleOfLWeight C q W Ψ := by
  obtain ⟨hs, hΨ, v, hspan, he, hphi⟩ := h
  have := hs
  refine ⟨IsSimpleModule.congr e.symm, hΨ, e v, ?_,
    fun i => by rw [← map_smul, he, map_zero], fun i m => ?_⟩
  · have := congrArg (Submodule.map (e : V →ₗ[borel C q] W)) hspan
    rwa [Submodule.map_span, Set.image_singleton, Submodule.map_top,
      LinearMap.range_eq_top.2 e.surjective] at this
  · obtain ⟨hm, hmv⟩ := hphi i m
    refine ⟨hm, ?_⟩
    rw [← map_smul, hmv, ← algebraMap_smul (borel C q) (PowerSeries.coeff m (Ψ i)) v, map_smul,
      algebraMap_smul]

variable (V : ModuleCat.{0} (borel C q))

/-- Property. A chain of submodules is no longer than the dimension, so neither is a
multiplicity larger. -/
theorem compositionMultiplicity_le_finrank [Module.Finite ℂ V] (Ψ : I → PowerSeries ℂ) :
    compositionMultiplicity C q V Ψ ≤ Module.finrank ℂ V := by
  refine iSup_le fun s => ?_
  refine Nat.cast_le.2 (le_trans (Set.ncard_le_card _) ?_)
  rw [Nat.card_fin]
  have key : ∀ r : Fin (s.length + 1), (r : ℕ) ≤ Module.finrank ℂ ((s r).restrictScalars ℂ) := by
    intro r
    induction r using Fin.induction with
    | zero => simp
    | succ r ih =>
      have hlt := Submodule.finrank_lt_finrank_of_lt
        (show (s r.castSucc).restrictScalars ℂ < (s r.succ).restrictScalars ℂ from s.step r)
      simp only [Fin.val_castSucc, Fin.val_succ] at ih ⊢
      omega
  exact le_trans (by simpa using key (Fin.last s.length)) (Submodule.finrank_le _)

/-- Property. A simple module of highest ℓ-weight `Ψ` contains `L(Ψ)` once. -/
theorem compositionMultiplicity_simple [IsSimpleModule (borel C q) V] (Ψ : I → PowerSeries ℂ)
    (h : IsSimpleOfLWeight C q V Ψ) : compositionMultiplicity C q V Ψ = 1 := by
  refine le_antisymm (iSup_le fun s => ?_) ?_
  · have hl : s.length ≤ 1 := by
      by_contra hc
      have h01 := s.strictMono (show (⟨0, by omega⟩ : Fin (s.length + 1)) < ⟨1, by omega⟩ from
        Nat.zero_lt_one)
      have h12 := s.strictMono (show (⟨1, by omega⟩ : Fin (s.length + 1)) < ⟨2, by omega⟩ from
        Nat.one_lt_two)
      rcases eq_bot_or_eq_top (s.toFun ⟨1, by omega⟩) with e | e
      · exact (e ▸ h01).not_ge bot_le
      · exact (e ▸ h12).not_ge le_top
    exact_mod_cast le_trans (Set.ncard_le_card _) (by rw [Nat.card_fin]; exact hl)
  · refine le_iSup_of_le ((RelSeries.singleton _ (⊥ : Submodule (borel C q) V)).snoc ⊤
      (show (⊥ : Submodule (borel C q) V) < ⊤ from bot_lt_top)) ?_
    rw [Nat.one_le_cast, Nat.one_le_iff_ne_zero, Ne, Set.ncard_eq_zero, ← Ne,
      ← Set.nonempty_iff_ne_empty]
    refine ⟨⟨0, Nat.succ_pos _⟩, ?_⟩
    show IsSimpleOfLWeight C q (↥(⊤ : Submodule (borel C q) V) ⧸
      (⊥ : Submodule (borel C q) V).submoduleOf ⊤) Ψ
    exact isSimpleOfLWeight_congr ((Submodule.topEquiv.symm).trans
      (Submodule.quotEquivOfEqBot ((⊥ : Submodule (borel C q) V).submoduleOf ⊤)
        (by simp [Submodule.submoduleOf])).symm) h

/-- Property. A simple module contains no `L(Φ)` of an ℓ-weight that it has not. -/
theorem compositionMultiplicity_simple_zero [IsSimpleModule (borel C q) V]
    (Φ : I → PowerSeries ℂ) (h : ¬ IsSimpleOfLWeight C q V Φ) :
    compositionMultiplicity C q V Φ = 0 := by
  refine nonpos_iff_eq_zero.1 (iSup_le fun s => ?_)
  rw [nonpos_iff_eq_zero, Nat.cast_eq_zero, Set.ncard_eq_zero, Set.eq_empty_iff_forall_notMem]
  intro r hr
  have hlt := s.step r
  obtain hb : s r.castSucc = ⊥ := (eq_bot_or_eq_top _).resolve_right fun e =>
    (e ▸ (show s r.castSucc < s r.succ from hlt)).not_ge le_top
  obtain ht : s r.succ = ⊤ := (eq_bot_or_eq_top _).resolve_left fun e =>
    (e ▸ (show s r.castSucc < s r.succ from hlt)).not_ge bot_le
  refine h (isSimpleOfLWeight_congr ((Submodule.quotEquivOfEqBot _ ?_).trans
    ((LinearEquiv.ofEq _ _ ht).trans Submodule.topEquiv)) hr)
  simp [Submodule.submoduleOf, hb]

/-- Property. Two steps with quotient `L(Ψ)` give multiplicity at least two. -/
theorem two_le_compositionMultiplicity {V : ModuleCat.{0} (borel C q)}
    {L : Submodule (borel C q) V} (h01 : ⊥ < L) (h12 : L < ⊤) {Ψ : I → PowerSeries ℂ}
    (q1 : IsSimpleOfLWeight C q (↥L ⧸ (⊥ : Submodule (borel C q) V).submoduleOf L) Ψ)
    (q2 : IsSimpleOfLWeight C q
      (↥(⊤ : Submodule (borel C q) V) ⧸ L.submoduleOf (⊤ : Submodule (borel C q) V)) Ψ) :
    2 ≤ compositionMultiplicity C q V Ψ := by
  refine le_iSup_of_le (((RelSeries.singleton _ ⊥).snoc L h01).snoc ⊤
    (lt_of_eq_of_lt (RelSeries.last_snoc _ _ h01) h12)) ?_
  refine le_trans (le_of_eq (by norm_num : (2 : ℕ∞) = ((2 : ℕ) : ℕ∞))) (Nat.cast_le.2 ?_)
  rw [show (2 : ℕ) = (Set.univ : Set (Fin 2)).ncard by simp [Set.ncard_univ]]
  refine Set.ncard_le_ncard (fun r _ => ?_) (Set.toFinite _)
  fin_cases r
  · exact q1
  · exact q2

/-- The steps of a chain of length two in a plane have dimension one. -/
theorem finrank_steps {V : ModuleCat.{0} (borel C q)} [Module.Finite ℂ V]
    (h2 : Module.finrank ℂ V = 2) {L : Submodule (borel C q) V} (h01 : ⊥ < L) (h12 : L < ⊤) :
    Module.finrank ℂ (↥L ⧸ (⊥ : Submodule (borel C q) V).submoduleOf L) = 1 ∧
      Module.finrank ℂ
        (↥(⊤ : Submodule (borel C q) V) ⧸ L.submoduleOf (⊤ : Submodule (borel C q) V)) = 1 := by
  have hL : Module.finrank ℂ (L.restrictScalars ℂ) = 1 := by
    have a := Submodule.finrank_lt_finrank_of_lt
      (show (⊥ : Submodule (borel C q) V).restrictScalars ℂ < L.restrictScalars ℂ from h01)
    have b := Submodule.finrank_lt (show L.restrictScalars ℂ ≠ ⊤ from fun e =>
      h12.ne (Submodule.restrictScalars_injective ℂ _ _ e))
    simp at a b
    omega
  refine ⟨(LinearEquiv.finrank_eq
    ((Submodule.quotEquivOfEqBot ((⊥ : Submodule (borel C q) V).submoduleOf L)
      (by simp [Submodule.submoduleOf])).restrictScalars ℂ)).trans hL, ?_⟩
  have hsum := Submodule.finrank_quotient_add_finrank
    ((L.submoduleOf (⊤ : Submodule (borel C q) V)).restrictScalars ℂ)
  have e1 : Module.finrank ℂ
      ((L.submoduleOf (⊤ : Submodule (borel C q) V)).restrictScalars ℂ) = 1 :=
    (LinearEquiv.finrank_eq
      ((Submodule.submoduleOfEquivOfLe (le_top : L ≤ ⊤)).restrictScalars ℂ)).trans hL
  have e2 : Module.finrank ℂ (↥(⊤ : Submodule (borel C q) V)) = 2 :=
    (LinearEquiv.finrank_eq (Submodule.topEquiv.restrictScalars ℂ)).trans h2
  rw [e1, e2] at hsum
  have e3 := LinearEquiv.finrank_eq (Submodule.Quotient.restrictScalarsEquiv ℂ
    (L.submoduleOf (⊤ : Submodule (borel C q) V)))
  omega

/-- The tensor product of a pair as a binary one. -/
noncomputable def pairEquiv (A B : ModuleCat.{0} (borel C q)) :
    (⨂[ℂ] r, ↥(![A, B] r)) ≃ₗ[ℂ] A ⊗[ℂ] B :=
  LinearEquiv.ofLinearMap
    (PiTensorProduct.lift
      { toFun := fun v => TensorProduct.tmul ℂ (show A from v 0) (show B from v 1)
        map_update_add' := fun v i x y => by
          revert x y
          refine Fin.cases (fun x y => ?_) (fun t x y => ?_) i
          · simp only [Function.update_self,
              Function.update_of_ne (Fin.ne_of_val_ne one_ne_zero : (1 : Fin 2) ≠ 0)]
            exact TensorProduct.add_tmul _ _ _
          · rcases Subsingleton.elim t 0
            simp only [Function.update_of_ne (Fin.succ_ne_zero (0 : Fin 1)).symm]
            erw [Function.update_self, Function.update_self]
            erw [Function.update_self]
            exact TensorProduct.tmul_add _ _ _
        map_update_smul' := fun v i c x => by
          revert x
          refine Fin.cases (fun x => ?_) (fun t x => ?_) i
          · simp only [Function.update_self,
              Function.update_of_ne (Fin.ne_of_val_ne one_ne_zero : (1 : Fin 2) ≠ 0)]
            exact LinearMap.map_smul₂ (TensorProduct.mk ℂ A B) c _ _
          · rcases Subsingleton.elim t 0
            simp only [Function.update_of_ne (Fin.succ_ne_zero (0 : Fin 1)).symm]
            erw [Function.update_self, Function.update_self]
            exact LinearMap.map_smul (TensorProduct.mk ℂ A B _) c _ })
    (TensorProduct.lift (LinearMap.mk₂ ℂ
      (fun a b => PiTensorProduct.tprod ℂ (s := fun r => ↥(![A, B] r))
        (Fin.cons a (Fin.cons b isEmptyElim)))
      (fun a a' b => (PiTensorProduct.tprod ℂ (s := fun r => ↥(![A, B] r))).cons_add _ a a')
      (fun c a b => (PiTensorProduct.tprod ℂ (s := fun r => ↥(![A, B] r))).cons_smul _ c a)
      (fun a b b' =>
        ((PiTensorProduct.tprod ℂ (s := fun r => ↥(![A, B] r))).curryLeft a).cons_add _ b b')
      (fun c a b =>
        ((PiTensorProduct.tprod ℂ (s := fun r => ↥(![A, B] r))).curryLeft a).cons_smul _ c b)))
    (TensorProduct.ext' fun a b => by
      rw [LinearMap.comp_apply, TensorProduct.lift.tmul]
      erw [PiTensorProduct.lift.tprod]
      rfl)
    (PiTensorProduct.ext (MultilinearMap.ext fun v => by
      rw [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, PiTensorProduct.lift.tprod]
      show PiTensorProduct.tprod ℂ (s := fun r => ↥(![A, B] r))
        (Fin.cons (v 0) (Fin.cons (v 1) isEmptyElim)) = PiTensorProduct.tprod ℂ v
      congr 1
      funext r
      fin_cases r <;> rfl))

/-- The value of the identification. -/
theorem pairEquiv_tprod (A B : ModuleCat.{0} (borel C q)) (v : (r : Fin 2) → ↥(![A, B] r))
    {a : A} {b : B} (h₀ : v 0 = a) (h₁ : v 1 = b) :
    pairEquiv A B (PiTensorProduct.tprod ℂ v) = a ⊗ₜ b := by
  subst h₀ h₁
  exact PiTensorProduct.lift.tprod _

/-- Property. A tensor product of `n + 1` factors is the tensor product of the first factor with
that of the others, so the coproduct is iterated: `e` on a later factor meets a `k` on every
factor before it. -/
theorem tensor_iterate {n : ℕ} {M : Fin (n + 1) → ModuleCat.{0} (borel C q)}
    {T T' : ModuleCat.{0} (borel C q)} (hT : IsTensorProduct C q M T)
    (hT' : IsTensorProduct C q (fun r : Fin n => M r.succ) T') :
    IsTensorProduct C q ![M 0, T'] T := by
  obtain ⟨f, hf⟩ := CategoryO.exists_isBinaryTensor hT hT'
  refine ⟨(pairEquiv (M 0) T').trans f, fun v => ?_⟩
  have hv : ∀ (w : (r : Fin 2) → ↥(![M 0, T'] r)) (x : M 0) (y : T'), w 0 = x → w 1 = y →
      ((pairEquiv (M 0) T').trans f) (PiTensorProduct.tprod ℂ w) = f (x ⊗ₜ y) :=
    fun w x y hx hy => congrArg f (pairEquiv_tprod (M 0) T' w hx hy)
  obtain ⟨x, hx⟩ : ∃ x : M 0, v 0 = x := ⟨v 0, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : T', v 1 = y := ⟨v 1, rfl⟩
  rw [hv v x y hx hy]
  refine ⟨fun s i => ?_, fun i => ?_, fun l j h => ?_⟩
  · rw [hv _ (Borel.k C q s i • x) (Borel.k C q s i • y) (by rw [← hx]; rfl) (by rw [← hy]; rfl)]
    exact hf.k s i x y
  · rw [Fin.sum_univ_two, hv _ (Borel.e C q i • x) y (by simp [← hx]; rfl) (by simp [← hy]; rfl),
      hv _ (Borel.k C q 1 i • x) (Borel.e C q i • y) (by simp [← hx]; rfl) (by simp [← hy]; rfl)]
    exact hf.raising i x y
  · rw [Fin.sum_univ_two, hv _ (CategoryO.eZeroBorel (q := q) h • x) y (by simp [← hx]; rfl)
        (by simp [← hy]; rfl),
      hv _ (Borel.kZero C q 1 • x) (CategoryO.eZeroBorel (q := q) h • y) (by simp [← hx]; rfl)
        (by simp [← hy]; rfl)]
    exact hf.eZero l j h x y

end general

/-- The element `e_0` of `sl(2)` in the Borel algebra. -/
noncomputable abbrev e₀ : borel CartanDatum.slTwo two :=
  ⟨_, eZero_mem CartanDatum.slTwo two isHighestRootPath_nil⟩

/-- Property. A tensor product of one factor is that factor. -/
theorem tensor_single {M T : ModuleCat.{0} (borel CartanDatum.slTwo two)}
    (h : IsTensorProduct CartanDatum.slTwo two (fun _ : Fin 1 => M) T) :
    ∃ ψ : M ≃ₗ[ℂ] T, ∀ v : M,
      (∀ s i, ψ (Borel.k CartanDatum.slTwo two s i • v) =
        Borel.k CartanDatum.slTwo two s i • ψ v) ∧
      (∀ i, ψ (Borel.e CartanDatum.slTwo two i • v) = Borel.e CartanDatum.slTwo two i • ψ v) ∧
      ψ (e₀ • v) = e₀ • ψ v := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨(PiTensorProduct.subsingletonEquiv (0 : Fin 1)).symm.trans φ, fun v => ?_⟩
  have hs : ∀ w : M, ((PiTensorProduct.subsingletonEquiv (0 : Fin 1)).symm.trans φ) w =
      φ (PiTensorProduct.tprod ℂ fun _ => w) := fun w => by
    rw [LinearEquiv.trans_apply]
    congr 1
    rw [LinearEquiv.symm_apply_eq, PiTensorProduct.subsingletonEquiv_apply_tprod]
  simp only [hs]
  obtain ⟨hk, he, h0⟩ := hφ fun _ => v
  refine ⟨fun s i => (hk s i).symm, fun i => ?_, ?_⟩
  · rw [he i, Fin.sum_univ_one]
    congr 2
    funext t
    simp [Fin.eq_zero t]
  · rw [h0 [] 0 isHighestRootPath_nil, Fin.sum_univ_one]
    congr 2
    funext t
    simp [Fin.eq_zero t]

/-- Example. The empty tensor product is `[1]`. -/
theorem tensor_empty (M : Fin 0 → ModuleCat.{0} (borel CartanDatum.slTwo two)) :
    IsTensorProduct CartanDatum.slTwo two M (RepModule.cat (charRep 1)) := by
  refine ⟨(PiTensorProduct.isEmptyEquiv (Fin 0)).trans (RepModule.toCat (charRep 1)), fun v => ?_⟩
  simp only [LinearEquiv.trans_apply, PiTensorProduct.isEmptyEquiv_apply_tprod, RepModule.smul_toCat,
    Finset.univ_eq_empty, Finset.sum_empty]
  refine ⟨fun s i => ?_, fun i => ?_, fun l j h => ?_⟩
  · simp [charRep, borelCharacter_k]
  · rw [← map_zero (RepModule.toCat (charRep 1))]
    congr 1
    show borelCharacter two_sub_ne 1 _ * 1 = 0
    rw [borelCharacter_e, zero_mul]
  · obtain ⟨rfl, rfl⟩ := isHighestRootPath_slTwo h
    rw [← map_zero (RepModule.toCat (charRep 1))]
    congr 1
    show borelCharacter two_sub_ne 1 e₀ * 1 = 0
    rw [borelCharacter_eZero, zero_mul]

/-- The action on a one-dimensional module. -/
theorem char_smul (μ : ℂˣ) (b : borel CartanDatum.slTwo two) (z : ℂ) :
    b • RepModule.toCat (charRep μ) z = RepModule.toCat (charRep μ) (borelCharacter two_sub_ne μ b * z) :=
  rfl

/-- Example. `[μ] ⊗ [ν] = [μν]`. -/
theorem tensor_chars (μ ν : ℂˣ) :
    IsTensorProduct CartanDatum.slTwo two ![RepModule.cat (charRep μ), RepModule.cat (charRep ν)]
      (RepModule.cat (charRep (μ * ν))) := by
  let N : Fin 2 → ModuleCat.{0} (borel CartanDatum.slTwo two) :=
    ![RepModule.cat (charRep μ), RepModule.cat (charRep ν)]
  let φ : (⨂[ℂ] r, N r) ≃ₗ[ℂ] RepModule.cat (charRep (μ * ν)) :=
    (pairEquiv (RepModule.cat (charRep μ)) (RepModule.cat (charRep ν))).trans ((TensorProduct.congr (RepModule.toCat (charRep μ)).symm (RepModule.toCat (charRep ν)).symm).trans
      ((TensorProduct.lid ℂ ℂ).trans (RepModule.toCat (charRep (μ * ν)))))
  have hφ : ∀ (w : (r : Fin 2) → N r) (z₀ z₁ : ℂ), w 0 = RepModule.toCat (charRep μ) z₀ →
      w 1 = RepModule.toCat (charRep ν) z₁ →
      φ (PiTensorProduct.tprod ℂ w) = RepModule.toCat (charRep (μ * ν)) (z₀ * z₁) := by
    intro w z₀ z₁ h₀ h₁
    show RepModule.toCat (charRep (μ * ν)) ((TensorProduct.lid ℂ ℂ)
      (TensorProduct.congr (RepModule.toCat (charRep μ)).symm (RepModule.toCat (charRep ν)).symm
        (pairEquiv (RepModule.cat (charRep μ)) (RepModule.cat (charRep ν)) (PiTensorProduct.tprod ℂ w)))) = _
    rw [pairEquiv_tprod _ _ w h₀ h₁, TensorProduct.congr_tmul,
      LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, TensorProduct.lid_tmul,
      smul_eq_mul]
  refine ⟨φ, fun v => ?_⟩
  obtain ⟨z₀, h₀⟩ := (RepModule.toCat (charRep μ)).surjective (v 0)
  obtain ⟨z₁, h₁⟩ := (RepModule.toCat (charRep ν)).surjective (v 1)
  rw [hφ v z₀ z₁ h₀.symm h₁.symm]
  refine ⟨fun s i => ?_, fun i => ?_, fun l j h => ?_⟩
  · rw [hφ _ (((μ ^ (s : ℤ) : ℂˣ) : ℂ) * z₀) (((ν ^ (s : ℤ) : ℂˣ) : ℂ) * z₁), char_smul]
    · rw [borelCharacter_k, mul_zpow, Units.val_mul]
      congr 1
      ring
    · rw [← h₀]; erw [char_smul]; rw [borelCharacter_k]
    · rw [← h₁]; erw [char_smul]; rw [borelCharacter_k]
  · rw [Fin.sum_univ_two, hφ _ 0 z₁, hφ _ ((μ : ℂ) * z₀) 0, char_smul]
    · rw [borelCharacter_e]
      simp
    · simp only [zero_lt_one, if_true]
      rw [← h₀]; erw [char_smul]; rw [borelCharacter_k, Units.val_one, zpow_one]
    · simp only [lt_self_iff_false, if_false, if_true]
      rw [← h₁]; erw [char_smul]; rw [borelCharacter_e, zero_mul]
    · simp only [lt_self_iff_false, if_false, if_true]
      rw [← h₀]; erw [char_smul]; rw [borelCharacter_e, zero_mul]
    · simp only [Fin.lt_def, Fin.val_zero, Fin.val_one, Nat.not_lt_zero, if_false,
        one_ne_zero]
      exact h₁.symm
  · obtain ⟨rfl, rfl⟩ := isHighestRootPath_slTwo h
    have hz : ∀ ρ : ℂˣ, ∀ z : ℂ, e₀ • RepModule.toCat (charRep ρ) z = RepModule.toCat (charRep ρ) 0 := fun ρ z => by
      rw [RepModule.smul_toCat]
      congr 1
      show borelCharacter two_sub_ne ρ e₀ * z = 0
      rw [borelCharacter_eZero, zero_mul]
    rw [Fin.sum_univ_two, hφ _ 0 z₁,
      hφ _ (borelCharacter two_sub_ne μ (kZero CartanDatum.slTwo two 1) * z₀) 0, hz]
    · simp
    · simp only [zero_lt_one, if_true]
      rw [← h₀]; rfl
    · simp only [lt_self_iff_false, if_false, if_true]
      rw [← h₁]; exact hz ν z₁
    · simp only [lt_self_iff_false, if_false, if_true]
      rw [← h₀]; exact hz μ z₀
    · simp only [Fin.lt_def, Fin.val_zero, Fin.val_one, Nat.not_lt_zero, if_false,
        one_ne_zero]
      exact h₁.symm

/-- Non-example. `[μ] ⊗ [ν]` is no other one-dimensional module. -/
theorem tensor_chars_not {μ ν ρ : ℂˣ} (h : ρ ≠ μ * ν) :
    ¬ IsTensorProduct CartanDatum.slTwo two ![RepModule.cat (charRep μ), RepModule.cat (charRep ν)]
      (RepModule.cat (charRep ρ)) := by
  rintro ⟨φ, hφ⟩
  let N : Fin 2 → ModuleCat.{0} (borel CartanDatum.slTwo two) :=
    ![RepModule.cat (charRep μ), RepModule.cat (charRep ν)]
  let v : (r : Fin 2) → N r :=
    Fin.cons (RepModule.toCat (charRep μ) 1) (Fin.cons (RepModule.toCat (charRep ν) 1) isEmptyElim)
  have hne : PiTensorProduct.tprod ℂ v ≠ 0 := fun e => by
    have := congrArg (fun t => (TensorProduct.lid ℂ ℂ)
      (TensorProduct.congr (RepModule.toCat (charRep μ)).symm (RepModule.toCat (charRep ν)).symm
        (pairEquiv (RepModule.cat (charRep μ)) (RepModule.cat (charRep ν)) t))) e
    simp only [pairEquiv_tprod (RepModule.cat (charRep μ)) (RepModule.cat (charRep ν)) v (a := RepModule.toCat (charRep μ) 1)
      (b := RepModule.toCat (charRep ν) 1) rfl rfl, map_zero] at this
    simp at this
  obtain ⟨z, hz⟩ := (RepModule.toCat (charRep ρ)).surjective (φ (PiTensorProduct.tprod ℂ v))
  have hk := (hφ v).1 1 0
  have hv : (fun r => Borel.k CartanDatum.slTwo two 1 0 • v r) =
      fun r => (![(μ : ℂ), (ν : ℂ)] r) • v r := by
    funext r
    refine Fin.cases ?_ (fun t => ?_) r
    · show Borel.k CartanDatum.slTwo two 1 0 • RepModule.toCat (charRep μ) 1 = (μ : ℂ) • RepModule.toCat (charRep μ) 1
      rw [RepModule.smul_toCat, ← map_smul]; simp [charRep, borelCharacter_k]
    · rw [Fin.eq_zero t]
      show Borel.k CartanDatum.slTwo two 1 0 • RepModule.toCat (charRep ν) 1 = (ν : ℂ) • RepModule.toCat (charRep ν) 1
      rw [RepModule.smul_toCat, ← map_smul]; simp [charRep, borelCharacter_k]
  rw [hv, MultilinearMap.map_smul_univ, map_smul, ← hz, RepModule.smul_toCat, ← map_smul] at hk
  have h' := (RepModule.toCat (charRep ρ)).injective hk
  have hz0 : z ≠ 0 := fun e => by
    rw [e, map_zero] at hz
    exact hne (φ.map_eq_zero_iff.1 hz.symm)
  simp [charRep, borelCharacter_k, Fin.prod_univ_two, hz0] at h'
  exact h (Units.ext (by rw [h', Units.val_mul]))

/-- Non-example. The evaluation module is not the sum of its weights: `e` differs. -/
theorem tensor_eval_not_sum (a : ℂˣ) :
    ¬ IsTensorProduct CartanDatum.slTwo two (fun _ : Fin 1 => RepModule.cat (evalBorel a))
      (RepModule.cat (sumRep ![two, two⁻¹])) := by
  intro h
  obtain ⟨ψ, hψ⟩ := tensor_single h
  have he := (hψ (RepModule.toCat (evalBorel a) ![0, 1])).2.1 0
  obtain ⟨f, hf⟩ := (RepModule.toCat (sumRep ![two, two⁻¹])).surjective (ψ (RepModule.toCat (evalBorel a) ![0, 1]))
  have hzero : Borel.e CartanDatum.slTwo two 0 • RepModule.toCat (sumRep ![two, two⁻¹]) f = 0 := by
    rw [RepModule.smul_toCat, LinearEquiv.map_eq_zero_iff]
    exact Finsupp.ext fun p => by rw [sumRep_apply, borelCharacter_e, zero_mul]; rfl
  have hone : Borel.e CartanDatum.slTwo two 0 • RepModule.toCat (evalBorel a) ![0, 1] =
      RepModule.toCat (evalBorel a) ![1, 0] := by
    show Borel.e CartanDatum.slTwo two 0 • RepModule.of (evalBorel a) ![0, 1] = _
    rw [evalBorel_e]
    show RepModule.of (evalBorel a) _ = RepModule.of (evalBorel a) _
    congr 1
    funext p
    fin_cases p <;>
      simp [evalRep, x, freeX, evalGen, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [← hf, hzero, hone] at he
  have := (RepModule.toCat (evalBorel a)).map_eq_zero_iff.1 (ψ.map_eq_zero_iff.1 he)
  exact one_ne_zero (congrFun this 0)

/-- The action of `e` on an evaluation module. -/
theorem eval_e (c : ℂˣ) (w : Fin 2 → ℂ) :
    Borel.e CartanDatum.slTwo two 0 • RepModule.toCat (evalBorel c) w =
      RepModule.toCat (evalBorel c) ![w 1, 0] := by
  show Borel.e CartanDatum.slTwo two 0 • RepModule.of (evalBorel c) w = _
  rw [evalBorel_e]
  show RepModule.of (evalBorel c) _ = RepModule.of (evalBorel c) _
  congr 1
  funext p
  fin_cases p <;>
    simp [evalRep, x, freeX, evalGen, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The action of `e_0` on an evaluation module. -/
theorem eval_eZero (c : ℂˣ) (w : Fin 2 → ℂ) :
    e₀ • RepModule.toCat (evalBorel c) w =
      RepModule.toCat (evalBorel c) ![0, (c : ℂ) * 2⁻¹ * w 0] := by
  show e₀ • RepModule.of (evalBorel c) w = _
  rw [evalBorel_apply]
  show RepModule.of (evalBorel c) _ = RepModule.of (evalBorel c) _
  congr 1
  funext p
  rw [eZero_slTwo]
  fin_cases p <;>
    simp [evalRep, x, freeX, QuantumAffine.k, freeK, evalGen, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, qPow_two]

/-- Non-example. Evaluation modules at different points are different: `e_0` differs. -/
theorem tensor_eval_not_eval {a b : ℂˣ} (hab : a ≠ b) :
    ¬ IsTensorProduct CartanDatum.slTwo two (fun _ : Fin 1 => RepModule.cat (evalBorel a))
      (RepModule.cat (evalBorel b)) := by
  intro h
  obtain ⟨ψ, hψ⟩ := tensor_single h
  have he := eval_e
  have h0 := eval_eZero
  obtain ⟨u, hu⟩ := (RepModule.toCat (evalBorel b)).surjective (ψ (RepModule.toCat (evalBorel a) ![1, 0]))
  obtain ⟨w, hw⟩ := (RepModule.toCat (evalBorel b)).surjective (ψ (RepModule.toCat (evalBorel a) ![0, 1]))
  have e1 := (hψ (RepModule.toCat (evalBorel a) ![0, 1])).2.1 0
  rw [he, ← hw, he] at e1
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at e1
  rw [← hu] at e1
  have hu' := (RepModule.toCat (evalBorel b)).injective e1
  have e2 := (hψ (RepModule.toCat (evalBorel a) ![1, 0])).2.2
  rw [h0, ← hu, h0] at e2
  simp only [Matrix.cons_val_zero, mul_one] at e2
  have hsmul : (![0, (a : ℂ) * 2⁻¹] : Fin 2 → ℂ) = ((a : ℂ) * 2⁻¹) • ![0, 1] := by
    funext p; fin_cases p <;> simp
  rw [hsmul, map_smul, map_smul, ← hw, ← map_smul] at e2
  have hw' := (RepModule.toCat (evalBorel b)).injective e2
  have huw : u 0 = w 1 := by rw [hu']; simp
  have hne : u 0 ≠ 0 := fun h => by
    have hu0 : u = 0 := funext fun p => by
      rw [hu', ← huw, h]; fin_cases p <;> simp
    rw [hu0, map_zero] at hu
    exact one_ne_zero (congrFun ((RepModule.toCat (evalBorel a)).map_eq_zero_iff.1
      (ψ.map_eq_zero_iff.1 hu.symm)) 0)
  have := congrFun hw' 1
  simp [← huw, hne] at this
  exact hab (Units.ext this)

/-- Example. `[-1] ⊗ M(μ) = M(-μ)` for Verma modules: `k` stands to the left of `e`. -/
theorem tensor_sign_verma (μ a : ℂˣ) :
    IsTensorProduct CartanDatum.slTwo two ![RepModule.cat (charRep (-1)), RepModule.cat (vermaBorel two_sub_ne μ a)]
      (RepModule.cat (vermaBorel two_sub_ne (-μ) a)) := by
  let φ : (⨂[ℂ] r, ↥(![RepModule.cat (charRep (-1)), RepModule.cat (vermaBorel two_sub_ne μ a)] r)) ≃ₗ[ℂ]
      RepModule.cat (vermaBorel two_sub_ne (-μ) a) :=
    (pairEquiv (RepModule.cat (charRep (-1))) (RepModule.cat (vermaBorel two_sub_ne μ a))).trans
      ((TensorProduct.congr (RepModule.toCat (charRep (-1))).symm (RepModule.toCat (vermaBorel two_sub_ne μ a)).symm).trans
        ((TensorProduct.lid ℂ (ℕ → ℂ)).trans (RepModule.toCat (vermaBorel two_sub_ne (-μ) a))))
  have hφ : ∀ (w : (r : Fin 2) → ↥(![RepModule.cat (charRep (-1)), RepModule.cat (vermaBorel two_sub_ne μ a)] r)) (z : ℂ)
      (f : ℕ → ℂ), w 0 = RepModule.toCat (charRep (-1)) z → w 1 = RepModule.toCat (vermaBorel two_sub_ne μ a) f →
      φ (PiTensorProduct.tprod ℂ w) = RepModule.toCat (vermaBorel two_sub_ne (-μ) a) (z • f) := by
    intro w z f h₀ h₁
    show RepModule.toCat (vermaBorel two_sub_ne (-μ) a) ((TensorProduct.lid ℂ (ℕ → ℂ))
      (TensorProduct.congr (RepModule.toCat (charRep (-1))).symm (RepModule.toCat (vermaBorel two_sub_ne μ a)).symm
        (pairEquiv (RepModule.cat (charRep (-1))) (RepModule.cat (vermaBorel two_sub_ne μ a))
          (PiTensorProduct.tprod ℂ w)))) = _
    rw [pairEquiv_tprod _ _ w h₀ h₁, TensorProduct.congr_tmul, LinearEquiv.symm_apply_apply,
      LinearEquiv.symm_apply_apply, TensorProduct.lid_tmul]
  refine ⟨φ, fun v => ?_⟩
  obtain ⟨z, h₀⟩ := (RepModule.toCat (charRep (-1))).surjective (v 0)
  obtain ⟨f, h₁⟩ := (RepModule.toCat (vermaBorel two_sub_ne μ a)).surjective (v 1)
  rw [hφ v z f h₀.symm h₁.symm]
  refine ⟨fun s i => ?_, fun i => ?_, fun l j h => ?_⟩
  · rw [hφ _ ((((-1 : ℂˣ) ^ (s : ℤ) : ℂˣ) : ℂ) * z)
      (vermaRep CartanDatum.slTwo two μ a two_sub_ne (QuantumAffine.k _ _ s i) f)]
    · refine (vermaBorel_smul two_sub_ne _ _ _ _ _).trans (congrArg _ (funext fun j => ?_))
      rw [show (-μ : ℂˣ) = -1 * μ by simp]
      rcases Int.units_eq_one_or s with rfl | rfl <;>
        simp [vermaRep, QuantumAffine.k, freeK, vermaGen, vermaWeight]
    · rw [← h₀]; erw [char_smul]; rw [borelCharacter_k]
    · rw [← h₁]; exact vermaBorel_smul two_sub_ne μ a _ _ f
  · rw [Fin.sum_univ_two, hφ _ 0 f,
      hφ _ (((-1 : ℂˣ) : ℂ) * z)
        (vermaRep CartanDatum.slTwo two μ a two_sub_ne (x _ _ 1 i 0) f)]
    · rw [zero_smul, map_zero, zero_add]
      refine (vermaBorel_smul two_sub_ne _ _ _ _ _).trans (congrArg _ (funext fun j => ?_))
      simp [vermaRep, x, freeX, vermaGen, vermaRaise, vermaCoeff]
      ring
    · simp only [zero_lt_one, if_true]
      rw [← h₀]; erw [char_smul]; rw [borelCharacter_k, Units.val_one, zpow_one]
    · simp only [lt_self_iff_false, if_false, if_true]
      rw [← h₁]; exact vermaBorel_smul two_sub_ne μ a _ _ f
    · simp only [lt_self_iff_false, if_false, if_true]
      rw [← h₀]; erw [char_smul]; rw [borelCharacter_e, zero_mul]
    · simp only [Fin.lt_def, Fin.val_zero, Fin.val_one, Nat.not_lt_zero, if_false, one_ne_zero]
      exact h₁.symm
  · obtain ⟨rfl, rfl⟩ := isHighestRootPath_slTwo h
    have hk₀ : borelCharacter two_sub_ne (-1) (kZero CartanDatum.slTwo two 1) = -1 := by
      rw [show kZero CartanDatum.slTwo two 1 = Borel.k CartanDatum.slTwo two (-1) 0 from
        Subtype.ext (slTwo_node_zero two).2, borelCharacter_k]
      simp
    rw [Fin.sum_univ_two, hφ _ 0 f,
      hφ _ ((-1 : ℂ) * z)
        (vermaRep CartanDatum.slTwo two μ a two_sub_ne (eZero _ _ [] 0) f)]
    · rw [zero_smul, map_zero, zero_add]
      refine (vermaBorel_smul two_sub_ne _ _ _ _ _).trans (congrArg _ (funext fun j => ?_))
      rw [eZero_slTwo, show (-μ : ℂˣ) = -1 * μ by simp]
      rcases j with _ | j <;>
        simp [vermaRep, x, QuantumAffine.k, freeX, freeK, vermaGen, vermaLower, vermaWeight]
    · simp only [zero_lt_one, if_true]
      rw [← h₀]; erw [char_smul]; rw [hk₀]
    · simp only [lt_self_iff_false, if_false, if_true]
      rw [← h₁]; exact vermaBorel_smul two_sub_ne μ a _ _ f
    · simp only [lt_self_iff_false, if_false, if_true]
      rw [← h₀]
      show e₀ • RepModule.toCat (charRep (-1)) z = _
      rw [char_smul, borelCharacter_eZero, zero_mul]
    · simp only [Fin.lt_def, Fin.val_zero, Fin.val_one, Nat.not_lt_zero, if_false, one_ne_zero]
      exact h₁.symm

/-- Example. `[-1] ⊗ M(2) = M(-2)` at the point `1`. -/
theorem tensor_sign_verma_two :
    IsTensorProduct CartanDatum.slTwo (Units.mk0 2 two_ne_zero)
      ![RepModule.cat ((Algebra.lmul ℂ ℂ).comp (borelCharacter qPow_two_sub_inv_ne (-1))),
        RepModule.cat (vermaBorel qPow_two_sub_inv_ne (Units.mk0 2 two_ne_zero) 1)]
      (RepModule.cat (vermaBorel qPow_two_sub_inv_ne (-(Units.mk0 2 two_ne_zero)) 1)) :=
  tensor_sign_verma two 1

/-- Property. A tensor product of type 1 modules, whose coproduct is the opposite one, restricts
to the tensor product here with the factors reversed. -/
theorem restrict_tensor {q : ℂˣ} {V W T : TypeOneModule CartanDatum.slTwo q}
    (h : QuantumAffine.IsTensorProduct CartanDatum.slTwo q V W T) :
    Borel.IsTensorProduct CartanDatum.slTwo q
      ![restrict CartanDatum.slTwo q W, restrict CartanDatum.slTwo q V]
      (restrict CartanDatum.slTwo q T) := by
  obtain ⟨l, j, hlj, ψ, hψ⟩ := h
  obtain ⟨rfl, rfl⟩ := isHighestRootPath_slTwo hlj
  let N : Fin 2 → ModuleCat.{0} (borel CartanDatum.slTwo q) :=
    ![restrict CartanDatum.slTwo q W, restrict CartanDatum.slTwo q V]
  let φ : (⨂[ℂ] r, N r) ≃ₗ[ℂ] restrict CartanDatum.slTwo q T :=
    (pairEquiv (restrict CartanDatum.slTwo q W) (restrict CartanDatum.slTwo q V)).trans
      ((TensorProduct.congr (toRestrict W).symm (toRestrict V).symm).trans
      ((TensorProduct.comm ℂ W V).trans (ψ.trans (toRestrict T))))
  have hφ : ∀ (u : (r : Fin 2) → N r) (w : W) (v : V), u 0 = toRestrict W w →
      u 1 = toRestrict V v →
      φ (PiTensorProduct.tprod ℂ u) = toRestrict T (ψ (v ⊗ₜ w)) := by
    intro u w v h₀ h₁
    show toRestrict T (ψ ((TensorProduct.comm ℂ W V)
      (TensorProduct.congr (toRestrict W).symm (toRestrict V).symm
        (pairEquiv (restrict CartanDatum.slTwo q W) (restrict CartanDatum.slTwo q V)
          (PiTensorProduct.tprod ℂ u))))) = _
    rw [pairEquiv_tprod _ _ u h₀ h₁, TensorProduct.congr_tmul,
      LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, TensorProduct.comm_tmul]
  refine ⟨φ, fun u => ?_⟩
  obtain ⟨w, hw⟩ := (toRestrict W).surjective (u 0)
  obtain ⟨v, hv⟩ := (toRestrict V).surjective (u 1)
  obtain ⟨he, -, hk, h0, -⟩ := hψ v w
  rw [hφ u w v hw.symm hv.symm]
  refine ⟨fun s i => ?_, fun i => ?_, fun l' j' h' => ?_⟩
  · rw [hφ _ (QuantumAffine.k CartanDatum.slTwo q s i • w)
      (QuantumAffine.k CartanDatum.slTwo q s i • v) (by rw [← hw]; exact restrict_smul W _ _ w)
      (by rw [← hv]; exact restrict_smul V _ _ v)]
    exact (restrict_smul T _ _ _).trans (congrArg _ (hk s i))
  · rw [Fin.sum_univ_two,
      hφ _ (x CartanDatum.slTwo q 1 i 0 • w) v (by simp [← hw]; exact restrict_smul W _ _ w)
        (by simp [← hv]; rfl),
      hφ _ (QuantumAffine.k CartanDatum.slTwo q 1 i • w) (x CartanDatum.slTwo q 1 i 0 • v)
        (by simp [← hw]; exact restrict_smul W _ _ w)
        (by simp [← hv]; exact restrict_smul V _ _ v)]
    refine (restrict_smul T _ _ _).trans ((congrArg _ (he i)).trans ?_)
    rw [map_add, map_add, add_comm]
  · obtain ⟨rfl, rfl⟩ := isHighestRootPath_slTwo h'
    have hθ : kTheta CartanDatum.slTwo q [] 0 (-1) =
        (kMonomial CartanDatum.slTwo q (Finsupp.equivFunOnFinite.symm fun i =>
          -((1 : ℤˣ) : ℤ) * CartanDatum.slTwo.highestRoot i) : (QuantumAffine _ q)ˣ) := by
      rw [kTheta, hlj.2]
      simp
    rw [Fin.sum_univ_two,
      hφ _ (eZero CartanDatum.slTwo q [] 0 • w) v (by simp [← hw]; exact restrict_smul W _ _ w)
        (by simp [← hv]; rfl),
      hφ _ (kTheta CartanDatum.slTwo q [] 0 (-1) • w) (eZero CartanDatum.slTwo q [] 0 • v)
        (by simp [← hw]; rw [hθ]; exact restrict_smul W _ _ w)
        (by simp [← hv]; exact restrict_smul V _ _ v)]
    refine (restrict_smul T _ _ _).trans ((congrArg _ h0).trans ?_)
    rw [map_add, map_add, add_comm]

/-- The evaluation module as a type 1 module. -/
noncomputable def evalModule (a : ℂˣ) : TypeOneModule CartanDatum.slTwo two :=
  haveI : Module.Finite ℂ (RepModule (evalEnd CartanDatum.slTwo two a two_sub_ne)) :=
    inferInstanceAs (Module.Finite ℂ (Fin 2 → ℂ))
  { carrier := RepModule (evalEnd CartanDatum.slTwo two a two_sub_ne)
    typeOne := QuantumAffineModuleSanity.eval_isTypeOne CartanDatum.slTwo two a two_sub_ne }

/-- Value. On the restricted evaluation module `e` sends the second vector to the first and `k`
scales the first by `2`. -/
theorem restrict_eval_values (a : ℂˣ) :
    let V := evalModule a
    let ι := fun w => toRestrict V
      (RepModule.of (evalEnd CartanDatum.slTwo two a two_sub_ne) w)
    Borel.e CartanDatum.slTwo two 0 • ι ![0, 1] = ι ![1, 0] ∧
      Borel.k CartanDatum.slTwo two 1 0 • ι ![1, 0] = ι ![2, 0] := by
  refine ⟨(restrict_smul _ _ _ _).trans (congrArg _
      ((RepModule.smul_of _ _ _).trans (congrArg _ ?_))),
    (restrict_smul _ _ _ _).trans (congrArg _
      ((RepModule.smul_of _ _ _).trans (congrArg _ ?_)))⟩
  · funext p
    fin_cases p <;>
      simp [evalEnd_apply, evalRep, x, freeX, evalGen, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
  · funext p
    fin_cases p <;>
      simp [evalEnd_apply, evalRep, QuantumAffine.k, freeK, evalGen, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, qPow_two]

/-- Example. The twist by `c` of the evaluation module at `a` is the one at `c a`. -/
theorem twist_eval (c a : ℂˣ) :
    IsGradingTwist CartanDatum.slTwo two c (RepModule.cat (evalBorel a))
      (RepModule.cat (evalBorel (c * a))) := by
  refine ⟨(RepModule.toCat (evalBorel a)).symm.trans (RepModule.toCat (evalBorel (c * a))),
    fun v => ?_⟩
  obtain ⟨w, rfl⟩ := (RepModule.toCat (evalBorel a)).surjective v
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  refine ⟨fun s i => ?_, fun i => ?_, fun l j h => ?_⟩
  · have hk : ∀ b : ℂˣ, Borel.k CartanDatum.slTwo two s i • RepModule.toCat (evalBorel b) w =
        RepModule.toCat (evalBorel b) ((evalRep CartanDatum.slTwo two b two_sub_ne
          (QuantumAffine.k CartanDatum.slTwo two s i)).mulVec w) :=
      fun b => evalBorel_apply b _ (Borel.k CartanDatum.slTwo two s i).2 w
    rw [hk, hk, LinearEquiv.symm_apply_apply]
    congr 1
    simp [evalRep, QuantumAffine.k, freeK, evalGen]
  · rw [Fin.eq_zero i, eval_e, eval_e, LinearEquiv.symm_apply_apply]
  · obtain ⟨rfl, rfl⟩ := isHighestRootPath_slTwo h
    rw [eval_eZero, eval_eZero, LinearEquiv.symm_apply_apply, ← map_smul]
    congr 1
    funext p
    fin_cases p <;> simp [mul_assoc]

/-- Example. The twist by `c` of the evaluation Verma module at `a` is the one at `c a`. -/
theorem twist_verma (c μ a : ℂˣ) :
    IsGradingTwist CartanDatum.slTwo two c (RepModule.cat (vermaBorel two_sub_ne μ a))
      (RepModule.cat (vermaBorel two_sub_ne μ (c * a))) := by
  refine ⟨(RepModule.toCat (vermaBorel two_sub_ne μ a)).symm.trans
    (RepModule.toCat (vermaBorel two_sub_ne μ (c * a))), fun v => ?_⟩
  obtain ⟨f, rfl⟩ := (RepModule.toCat (vermaBorel two_sub_ne μ a)).surjective v
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  refine ⟨fun s i => ?_, fun i => ?_, fun l j h => ?_⟩
  · erw [vermaBorel_smul, vermaBorel_smul, LinearEquiv.symm_apply_apply]
    congr 1
    simp [vermaRep, QuantumAffine.k, freeK, vermaGen]
  · erw [vermaBorel_smul, vermaBorel_smul, LinearEquiv.symm_apply_apply]
    congr 1
    funext p
    simp [vermaRep, x, freeX, vermaGen, vermaRaise]
  · obtain ⟨rfl, rfl⟩ := isHighestRootPath_slTwo h
    erw [vermaBorel_smul, vermaBorel_smul, LinearEquiv.symm_apply_apply, ← map_smul]
    congr 1
    rw [eZero_slTwo]
    funext p
    rcases p with _ | p <;>
      simp [vermaRep, x, QuantumAffine.k, freeX, freeK, vermaGen, vermaLower, vermaPoint,
        vermaWeight, mul_assoc]

/-- Example. The twist by `2` of `M(2)` at the point `1` is `M(2)` at the point `2`. -/
theorem twist_verma_two :
    IsGradingTwist CartanDatum.slTwo (Units.mk0 2 two_ne_zero) (Units.mk0 2 two_ne_zero)
      (RepModule.cat (vermaBorel qPow_two_sub_inv_ne (Units.mk0 2 two_ne_zero) 1))
      (RepModule.cat
        (vermaBorel qPow_two_sub_inv_ne (Units.mk0 2 two_ne_zero) (Units.mk0 2 two_ne_zero))) := by
  simpa using twist_verma two two 1

/-- Property. A twist of an evaluation module that is an evaluation module is at the product. -/
theorem twist_eval_unique {c a b : ℂˣ}
    (h : IsGradingTwist CartanDatum.slTwo two c (RepModule.cat (evalBorel a))
      (RepModule.cat (evalBorel b))) : b = c * a := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨u, hu⟩ :=
    (RepModule.toCat (evalBorel b)).surjective (φ (RepModule.toCat (evalBorel a) ![1, 0]))
  obtain ⟨w, hw⟩ :=
    (RepModule.toCat (evalBorel b)).surjective (φ (RepModule.toCat (evalBorel a) ![0, 1]))
  have e1 := (hφ (RepModule.toCat (evalBorel a) ![0, 1])).2.1 0
  rw [eval_e, ← hw, eval_e] at e1
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at e1
  rw [← hu] at e1
  have hu' := (RepModule.toCat (evalBorel b)).injective e1
  have e2 := (hφ (RepModule.toCat (evalBorel a) ![1, 0])).2.2 [] 0 isHighestRootPath_nil
  rw [eval_eZero, ← hu, eval_eZero] at e2
  simp only [Matrix.cons_val_zero, mul_one] at e2
  have hsmul : (![0, (a : ℂ) * 2⁻¹] : Fin 2 → ℂ) = ((a : ℂ) * 2⁻¹) • ![0, 1] := by
    funext p; fin_cases p <;> simp
  rw [hsmul, map_smul, map_smul, ← hw, ← map_smul, ← map_smul] at e2
  have h1 := congrFun ((RepModule.toCat (evalBorel b)).injective e2) 1
  have huw : u 0 = w 1 := by rw [hu']; simp
  have hne : u 0 ≠ 0 := fun h => by
    have hu0 : u = 0 := funext fun p => by
      rw [hu', ← huw, h]; fin_cases p <;> simp
    rw [hu0, map_zero] at hu
    exact one_ne_zero (congrFun ((RepModule.toCat (evalBorel a)).map_eq_zero_iff.1
      (φ.map_eq_zero_iff.1 hu.symm)) 0)
  simp [← huw, hne, ← mul_assoc] at h1
  exact (Units.ext (by simpa using h1.symm) : b = c * a)

/-- Property. The twist by `1` is the module itself, and twists compose. -/
theorem twist_one_trans {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
    {c d : ℂˣ} {M N P : ModuleCat.{0} (borel C q)} (h : IsGradingTwist C q c M N)
    (h' : IsGradingTwist C q d N P) :
    IsGradingTwist C q 1 M M ∧ IsGradingTwist C q (d * c) M P := by
  refine ⟨⟨LinearEquiv.refl ℂ M, fun v => ⟨fun s i => rfl, fun i => rfl,
    fun l j hl => by simp⟩⟩, ?_⟩
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨ψ, hψ⟩ := h'
  refine ⟨φ.trans ψ, fun v => ⟨fun s i => ?_, fun i => ?_, fun l j hl => ?_⟩⟩
  · simp [(hφ v).1 s i, (hψ (φ v)).1 s i]
  · simp [(hφ v).2.1 i, (hψ (φ v)).2.1 i]
  · rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, Units.val_mul, mul_smul,
      ← map_smul ψ, (hφ v).2.2 l j hl, (hψ (φ v)).2.2 l j hl]

/-- Law. On the twist by `τ_a` an element `b` of the Borel algebra acts as `τ_a b` did: the loop
generators `x_{i,m}^±` and `φ_{i,m}^±` that lie in it, of degree `m`, act as `a ^ m` times
themselves. -/
theorem twist_degree {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q a : ℂˣ}
    {M N : ModuleCat.{0} (borel C q)} (h : IsGradingTwist C q a M N) :
    ∃ φ : M ≃ₗ[ℂ] N, ∀ (s : ℤˣ) (i : I) (m : ℤ) (v : M),
      (∀ hx : toLoop C q (x C q s i m) ∈ borel C q,
        (⟨_, hx⟩ : borel C q) • φ v = ((a ^ m : ℂˣ) : ℂ) • φ ((⟨_, hx⟩ : borel C q) • v)) ∧
      ∀ hφ : toLoop C q (phi C q s i m) ∈ borel C q,
        (⟨_, hφ⟩ : borel C q) • φ v = ((a ^ m : ℂˣ) : ℂ) • φ ((⟨_, hφ⟩ : borel C q) • v) := by
  obtain ⟨φ, hφ⟩ := h
  have key : ∀ (b : borel C q) (v : M), b • φ v = φ (GarsideBaxter.Borel.scaleBorel a b • v) := by
    rintro ⟨b, hb⟩
    induction hb using Algebra.adjoin_induction with
    | mem u hu =>
      intro v
      obtain ⟨s, i, rfl⟩ | ⟨i, rfl⟩ | ⟨l, j, hl, rfl⟩ := hu
      · refine ((hφ v).1 s i).symm.trans
          (congrArg (fun b : borel C q => φ (b • v)) (Subtype.ext ?_))
        simp [QuantumAffine.Borel.k]
      · refine ((hφ v).2.1 i).symm.trans
          (congrArg (fun b : borel C q => φ (b • v)) (Subtype.ext ?_))
        simp [QuantumAffine.Borel.e]
      · refine ((hφ v).2.2 l j hl).symm.trans ?_
        rw [← map_smul φ, ← smul_assoc]
        refine congrArg (fun b : borel C q => φ (b • v)) (Subtype.ext ?_)
        simp [GarsideBaxter.Borel.scaleLoop_toLoop, GarsideBaxter.Borel.scaleAffine_eZero]
    | algebraMap r =>
      intro v
      change algebraMap ℂ (borel C q) r • φ v =
        φ (GarsideBaxter.Borel.scaleBorel a (algebraMap ℂ (borel C q) r) • v)
      rw [AlgEquiv.commutes, algebraMap_smul, algebraMap_smul, map_smul]
    | add u w hu hw h1 h2 =>
      intro v
      change ((⟨u, hu⟩ : borel C q) + ⟨w, hw⟩) • φ v =
        φ (GarsideBaxter.Borel.scaleBorel a (⟨u, hu⟩ + ⟨w, hw⟩) • v)
      rw [map_add, add_smul, add_smul, map_add, h1, h2]
    | mul u w hu hw h1 h2 =>
      intro v
      change ((⟨u, hu⟩ : borel C q) * ⟨w, hw⟩) • φ v =
        φ (GarsideBaxter.Borel.scaleBorel a (⟨u, hu⟩ * ⟨w, hw⟩) • v)
      rw [map_mul, mul_smul, mul_smul, h2, h1]
  refine ⟨φ, fun s i m v => ⟨fun hx => ?_, fun hx => ?_⟩⟩ <;>
  · rw [key, ← map_smul φ, ← smul_assoc]
    exact congrArg (fun b : borel C q => φ (b • v)) (Subtype.ext (by simp))

/-- Example. `[μ]` twisted is `[μ]`, and no other `[ν]`. -/
theorem twist_char (c μ ν : ℂˣ) :
    IsGradingTwist CartanDatum.slTwo two c (RepModule.cat (charRep μ))
      (RepModule.cat (charRep ν)) ↔ μ = ν := by
  constructor
  · rintro ⟨φ, hφ⟩
    have hk := (hφ (RepModule.toCat (charRep μ) 1)).1 1 0
    obtain ⟨z, hz⟩ :=
      (RepModule.toCat (charRep ν)).surjective (φ (RepModule.toCat (charRep μ) 1))
    have hz0 : z ≠ 0 := fun e => by
      rw [e, map_zero] at hz
      exact one_ne_zero ((RepModule.toCat (charRep μ)).map_eq_zero_iff.1
        (φ.map_eq_zero_iff.1 hz.symm))
    have h1 : borelCharacter two_sub_ne μ (Borel.k CartanDatum.slTwo two 1 0) * (1 : ℂ) =
        (μ : ℂ) • 1 := by simp [borelCharacter_k]
    rw [char_smul, h1, map_smul, map_smul, ← hz, char_smul, ← map_smul] at hk
    have := (RepModule.toCat (charRep ν)).injective hk
    simp [borelCharacter_k, hz0] at this
    exact Units.ext this
  · rintro rfl
    refine ⟨LinearEquiv.refl ℂ _, fun v => ⟨fun s i => rfl, fun i => rfl, fun l j h => ?_⟩⟩
    obtain ⟨rfl, rfl⟩ := isHighestRootPath_slTwo h
    obtain ⟨z, rfl⟩ := (RepModule.toCat (charRep μ)).surjective v
    simp only [LinearEquiv.refl_apply]
    have h0 : e₀ • RepModule.toCat (charRep μ) z = 0 := by
      rw [char_smul, borelCharacter_eZero, zero_mul, map_zero]
    exact (congrArg _ h0).trans ((smul_zero (c : ℂ)).trans h0.symm)

/-- Value. `[μ]` contains itself once and no other `[ν]`. -/
theorem multiplicity_char (μ ν : ℂˣ) :
    compositionMultiplicity CartanDatum.slTwo two (RepModule.cat (charRep μ))
      (constantLWeight fun _ => ν) = if μ = ν then 1 else 0 := by
  have hs := isSimpleOfLWeight_congr (RepModule.catEquiv (charRep μ)) (char_isSimpleOfLWeight μ)
  have := hs.1
  split_ifs with h
  · subst h
    exact compositionMultiplicity_simple _ _ hs
  · refine compositionMultiplicity_simple_zero _ _ fun h' => h ?_
    have := char_lWeight_unique μ _
      (isSimpleOfLWeight_congr (RepModule.catEquiv (charRep μ)).symm h').2
    have := congrArg PowerSeries.constantCoeff (congrFun this 0)
    simp [constantLWeight] at this
    exact Units.ext this.symm

/-- Value. The evaluation module contains `L(evalTop)` once. -/
theorem multiplicity_eval (a : ℂˣ) :
    compositionMultiplicity CartanDatum.slTwo two (RepModule.cat (evalBorel a)) (evalTop a) = 1 :=
  haveI := (isSimpleOfLWeight_congr (RepModule.catEquiv (evalBorel a)) (eval_isSimpleOfLWeight a)).1
  compositionMultiplicity_simple _ _
    (isSimpleOfLWeight_congr (RepModule.catEquiv (evalBorel a)) (eval_isSimpleOfLWeight a))

/-- Two copies of `[μ]`. -/
noncomputable abbrev doubleRep (μ : ℂˣ) :
    borel CartanDatum.slTwo two →ₐ[ℂ] Module.End ℂ (Fin 2 →₀ ℂ) :=
  sumRep fun _ => μ

/-- Example. A one-dimensional subquotient of two copies of `[μ]` is `[μ]`. -/
theorem double_quotient_simple (μ : ℂˣ)
    (A B : Submodule (borel CartanDatum.slTwo two) (RepModule.cat (doubleRep μ)))
    (h1 : Module.finrank ℂ (↥B ⧸ A.submoduleOf B) = 1) :
    IsSimpleOfLWeight CartanDatum.slTwo two (↥B ⧸ A.submoduleOf B)
      (constantLWeight fun _ => μ) := by
  have hρ : ∀ (b : borel CartanDatum.slTwo two) (f : Fin 2 →₀ ℂ),
      (doubleRep μ) b f = borelCharacter two_sub_ne μ b • f := fun b f =>
    Finsupp.ext fun p => by rw [sumRep_apply]; simp
  obtain ⟨v, hv, hgen⟩ := finrank_eq_one_iff'.1 h1
  have hb : ∀ (b : borel CartanDatum.slTwo two) (x : ↥B ⧸ A.submoduleOf B),
      b • x = borelCharacter two_sub_ne μ b • x := by
    intro b x
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [← algebraMap_smul (borel CartanDatum.slTwo two) (borelCharacter two_sub_ne μ b)
      (Submodule.Quotient.mk (⟨x, hx⟩ : ↥B)), ← Submodule.Quotient.mk_smul,
      ← Submodule.Quotient.mk_smul]
    congr 1
    refine Subtype.ext ?_
    obtain ⟨f, rfl⟩ := (RepModule.toCat (doubleRep μ)).surjective x
    show b • RepModule.toCat (doubleRep μ) f = algebraMap ℂ (borel CartanDatum.slTwo two) _ • RepModule.toCat (doubleRep μ) f
    rw [RepModule.smul_toCat, RepModule.smul_toCat, AlgHom.commutes, Module.algebraMap_end_apply, hρ]
  have : Nontrivial (↥B ⧸ A.submoduleOf B) := nontrivial_of_ne v 0 hv
  refine ⟨isSimpleModule_iff_toSpanSingleton_surjective.2
    ⟨inferInstance, fun w hw y => ?_⟩, fun i => by simp [constantLWeight], v, ?_,
    fun i => by rw [hb, borelCharacter_e, zero_smul],
    fun i m => ⟨phi_mem_borel two_sub_ne qInt_two_ne i m, ?_⟩⟩
  · obtain ⟨c, rfl⟩ := hgen w
    obtain ⟨d, rfl⟩ := hgen y
    have hc : c ≠ 0 := fun e => hw (by rw [e, zero_smul])
    refine ⟨algebraMap ℂ _ (d * c⁻¹), ?_⟩
    rw [LinearMap.toSpanSingleton_apply, algebraMap_smul, smul_smul, mul_assoc,
      inv_mul_cancel₀ hc, mul_one]
  · refine Submodule.eq_top_iff'.2 fun y => ?_
    obtain ⟨d, rfl⟩ := hgen y
    rw [← algebraMap_smul (borel CartanDatum.slTwo two) d v]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · rw [hb, borelCharacter_phi, constantLWeight_coeff]

/-- Value. Two copies of `[μ]` contain it twice. -/
theorem multiplicity_double (μ : ℂˣ) :
    compositionMultiplicity CartanDatum.slTwo two (RepModule.cat (doubleRep μ))
      (constantLWeight fun _ => μ) = 2 := by
  have hρ : ∀ (b : borel CartanDatum.slTwo two) (f : Fin 2 →₀ ℂ),
      (doubleRep μ) b f = borelCharacter two_sub_ne μ b • f := fun b f =>
    Finsupp.ext fun p => by rw [sumRep_apply]; simp
  have : Module.Finite ℂ (RepModule.cat (doubleRep μ)) := Module.Finite.equiv (RepModule.toCat (doubleRep μ))
  refine le_antisymm ((compositionMultiplicity_le_finrank _ _).trans (le_of_eq ?_)) ?_
  · rw [← LinearEquiv.finrank_eq (RepModule.toCat (doubleRep μ))]
    simp
  let L : Submodule (borel CartanDatum.slTwo two) (RepModule.cat (doubleRep μ)) :=
    Submodule.span (borel CartanDatum.slTwo two) {RepModule.toCat (doubleRep μ) (Finsupp.single 0 1)}
  have hL : ∀ f, RepModule.toCat (doubleRep μ) f ∈ L ↔ f 1 = 0 := by
    intro f
    rw [Submodule.mem_span_singleton]
    constructor
    · rintro ⟨b, hb⟩
      rw [RepModule.smul_toCat, hρ, (RepModule.toCat (doubleRep μ)).injective.eq_iff] at hb
      rw [← hb]; simp
    · intro h
      refine ⟨algebraMap ℂ _ (f 0), ?_⟩
      rw [RepModule.smul_toCat, AlgHom.commutes, Module.algebraMap_end_apply]
      congr 1
      refine Finsupp.ext fun p => ?_
      fin_cases p <;> simp [h]
  have h01 : (⊥ : Submodule (borel CartanDatum.slTwo two) (RepModule.cat (doubleRep μ))) < L :=
    bot_lt_iff_ne_bot.2 fun e => by
      have := (Submodule.eq_bot_iff _).1 e _ ((hL (Finsupp.single 0 1)).2 (by simp))
      simp at this
  have h12 : L < ⊤ := lt_top_iff_ne_top.2 fun e => by
    have := (hL (Finsupp.single 1 1)).1 (e ▸ Submodule.mem_top)
    simp at this
  have hfin : Module.finrank ℂ (RepModule.cat (doubleRep μ)) = 2 := by
    rw [← LinearEquiv.finrank_eq (RepModule.toCat (doubleRep μ))]
    simp
  obtain ⟨q1, q2⟩ := finrank_steps hfin h01 h12
  exact two_le_compositionMultiplicity h01 h12 (double_quotient_simple μ ⊥ L q1)
    (double_quotient_simple μ L ⊤ q2)

/-- Property. The class is additive in short exact sequences. -/
theorem grothendieckClass_add {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
    {U V W : ModuleCat.{0} (borel C q)} (f : U →ₗ[borel C q] V) (g : V →ₗ[borel C q] W)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : LinearMap.range f = LinearMap.ker g) :
    grothendieckClass C q V = grothendieckClass C q U + grothendieckClass C q W :=
  funext fun Ψ => CategoryO.seriesMultiplicity_add Ψ f g hf hg hfg

/-- Value. The class of a simple module is the basis element of its highest ℓ-weight. -/
theorem grothendieckClass_simple {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I}
    {q : ℂˣ} (V : ModuleCat.{0} (borel C q)) (Ψ : I → PowerSeries ℂ)
    (h : IsSimpleOfLWeight C q V Ψ) :
    grothendieckClass C q V Ψ = 1 ∧
      ∀ Φ, ¬ IsSimpleOfLWeight C q V Φ → grothendieckClass C q V Φ = 0 :=
  haveI := h.1
  ⟨compositionMultiplicity_simple V Ψ h, fun Φ hΦ => compositionMultiplicity_simple_zero V Φ hΦ⟩

/-- Value and non-example. `[μ]` and two copies of it have the coefficients `1` and `2` at its
ℓ-weight, and `[ν]`, `ν ≠ μ`, has another class. -/
theorem grothendieckClass_chars {μ ν : ℂˣ} (h : μ ≠ ν) :
    grothendieckClass CartanDatum.slTwo two (RepModule.cat (doubleRep μ))
        (constantLWeight fun _ => μ) = 2 ∧
      grothendieckClass CartanDatum.slTwo two (RepModule.cat (charRep μ)) ≠
        grothendieckClass CartanDatum.slTwo two (RepModule.cat (charRep ν)) := by
  refine ⟨multiplicity_double μ, fun e => ?_⟩
  have e' := congrFun e (constantLWeight fun _ => μ)
  simp only [grothendieckClass, multiplicity_char, if_pos, if_neg h.symm] at e'
  exact one_ne_zero e'

/-- Property. A module that is an extension of itself by a module containing `L(Ψ)` contains it
infinitely often: the coefficient is `⊤`, which no natural number replaces. -/
theorem grothendieckClass_self_extension {I : Type} [Fintype I] [DecidableEq I]
    {C : CartanDatum I} {q : ℂˣ} {U V : ModuleCat.{0} (borel C q)} (f : U →ₗ[borel C q] V)
    (g : V →ₗ[borel C q] V) (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : LinearMap.range f = LinearMap.ker g) {Ψ : I → PowerSeries ℂ}
    (hU : grothendieckClass C q U Ψ ≠ 0) : grothendieckClass C q V Ψ = ⊤ := by
  have h := congrFun (grothendieckClass_add f g hf hg hfg) Ψ
  rw [Pi.add_apply] at h
  by_contra hV
  refine hU ((ENat.addLECancellable_of_ne_top hV).inj_left.1 ?_)
  rw [zero_add]
  exact h.symm

/-- Property. The restriction of a finite-dimensional module has finite coefficients. -/
theorem grothendieckClass_restrict {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I}
    {q : ℂˣ} (V : TypeOneModule C q) (Ψ : I → PowerSeries ℂ) :
    grothendieckClass C q (restrict C q V) Ψ ≤ Module.finrank ℂ (restrict C q V) :=
  compositionMultiplicity_le_finrank _ Ψ

section category

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
  (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)
include hC hind hq

/-- Property. On category `O` every coefficient is a natural number. -/
theorem grothendieckClass_ne_top {V : ModuleCat.{0} (borel C q)} (hV : IsCategoryO C q V)
    (Ψ : I → PowerSeries ℂ) : grothendieckClass C q V Ψ ≠ ⊤ :=
  GarsideBaxter.QChar.compositionMultiplicity_ne_top hC hind hq hV Ψ

/-- Property. The q-character map is injective on classes, and well defined: objects of `O` have
the same class exactly when they have the same q-character. -/
theorem grothendieckClass_eq_iff_qCharacter {V W : ModuleCat.{0} (borel C q)}
    (hV : IsCategoryO C q V) (hW : IsCategoryO C q W) :
    grothendieckClass C q V = grothendieckClass C q W ↔
      GarsideBaxter.Borel.qCharacter C q V = GarsideBaxter.Borel.qCharacter C q W := by
  constructor <;> intro h
  · have h' : GarsideBaxter.Borel.grothendieckClass C q V =
        GarsideBaxter.Borel.grothendieckClass C q W :=
      funext fun Ψ => congrArg (fun n : ℕ∞ => (n.toNat : ℤ)) (congrFun h Ψ)
    rw [← GarsideBaxter.QChar.expansion_grothendieckClass hC hind hq hV, h',
      GarsideBaxter.QChar.expansion_grothendieckClass hC hind hq hW]
  · have h' := GarsideBaxter.QChar.grothendieckClass_eq_of_qCharacter_eq hC hind hq hV hW h
    funext Ψ
    rw [← ENat.natCast_toNat (grothendieckClass_ne_top hC hind hq hV Ψ),
      ← ENat.natCast_toNat (grothendieckClass_ne_top hC hind hq hW Ψ)]
    exact congrArg Nat.cast (Int.ofNat_inj.1 (congrFun h' Ψ))

/-- Property. The class of an object is an element of the Grothendieck group of `O`; each of its
basis elements is that of a simple object. -/
theorem grothendieckClass_mem_group {V : ModuleCat.{0} (borel C q)} (hV : IsCategoryO C q V) :
    (fun Ψ => ((grothendieckClass C q V Ψ).toNat : ℤ)) ∈
        GarsideBaxter.Borel.grothendieckGroup C q ∧
      ∀ Ψ, grothendieckClass C q V Ψ ≠ 0 →
        ∃ L : ModuleCat.{0} (borel C q), IsCategoryO C q L ∧ IsSimpleOfLWeight C q L Ψ := by
  refine ⟨AddSubgroup.subset_closure ⟨V, hV, rfl⟩, fun Ψ h =>
    (GarsideBaxter.QChar.grothendieckClass_mem_admissible hC hind hq hV).1 Ψ ?_⟩
  refine Int.natCast_ne_zero.2 fun h0 => h ?_
  rw [← ENat.natCast_toNat (grothendieckClass_ne_top hC hind hq hV Ψ)]
  exact congrArg Nat.cast h0

/-- Property. `[M ⊗ N] = [M][N]` for the product of the Grothendieck ring, simple or not. -/
theorem grothendieckClass_tensor_eq_mul {M N T : ModuleCat.{0} (borel C q)}
    (hM : IsCategoryO C q M) (hN : IsCategoryO C q N) (hT : IsTensorProduct C q ![M, N] T) :
    IsCategoryO C q T ∧ (fun Ψ => ((grothendieckClass C q T Ψ).toNat : ℤ)) =
      GarsideBaxter.Borel.grothendieckMul C q
        (fun Ψ => ((grothendieckClass C q M Ψ).toNat : ℤ))
        (fun Ψ => ((grothendieckClass C q N Ψ).toNat : ℤ)) :=
  ⟨GarsideBaxter.QChar.isCategoryO_tensorProduct hC hq hM hN hT,
    GarsideBaxter.QChar.grothendieckClass_tensorProduct hC hind hq
      (fun _ _ => GarsideBaxter.Borel.exists_tensorProduct hC hind hq _) hM hN hT⟩

/-- Property. The product is one of classes: that of a tensor product depends on the factors
only through their classes. -/
theorem grothendieckClass_tensor_congr {M N M' N' T T' : ModuleCat.{0} (borel C q)}
    (hM : IsCategoryO C q M) (hN : IsCategoryO C q N) (hM' : IsCategoryO C q M')
    (hN' : IsCategoryO C q N') (hT : IsTensorProduct C q ![M, N] T)
    (hT' : IsTensorProduct C q ![M', N'] T')
    (eM : grothendieckClass C q M = grothendieckClass C q M')
    (eN : grothendieckClass C q N = grothendieckClass C q N') :
    grothendieckClass C q T = grothendieckClass C q T' := by
  obtain ⟨hTO, e⟩ := grothendieckClass_tensor_eq_mul hC hind hq hM hN hT
  obtain ⟨hTO', e'⟩ := grothendieckClass_tensor_eq_mul hC hind hq hM' hN' hT'
  rw [eM, eN, ← e'] at e
  funext Ψ
  rw [← ENat.natCast_toNat (grothendieckClass_ne_top hC hind hq hTO Ψ),
    ← ENat.natCast_toNat (grothendieckClass_ne_top hC hind hq hTO' Ψ)]
  exact congrArg Nat.cast (Int.ofNat_inj.1 (congrFun e Ψ))

/-- Property. The product distributes over sums: a short exact sequence tensored with an object
gives classes that add. -/
theorem grothendieckClass_tensor_add {U V W N TU TV TW : ModuleCat.{0} (borel C q)}
    (hV : IsCategoryO C q V) (hN : IsCategoryO C q N) (f : U →ₗ[borel C q] V)
    (g : V →ₗ[borel C q] W) (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : LinearMap.range f = LinearMap.ker g) (hTU : IsTensorProduct C q ![U, N] TU)
    (hTV : IsTensorProduct C q ![V, N] TV) (hTW : IsTensorProduct C q ![W, N] TW) :
    grothendieckClass C q TV = grothendieckClass C q TU + grothendieckClass C q TW := by
  have hU : IsCategoryO C q U := GarsideBaxter.QChar.isCategoryO_of_injective hV hf
  have hW : IsCategoryO C q W := GarsideBaxter.QChar.isCategoryO_of_surjective hV hg
  obtain ⟨oU, eU⟩ := grothendieckClass_tensor_eq_mul hC hind hq hU hN hTU
  obtain ⟨oV, eV⟩ := grothendieckClass_tensor_eq_mul hC hind hq hV hN hTV
  obtain ⟨oW, eW⟩ := grothendieckClass_tensor_eq_mul hC hind hq hW hN hTW
  funext Φ
  rw [Pi.add_apply, ← ENat.natCast_toNat (grothendieckClass_ne_top hC hind hq oU Φ),
    ← ENat.natCast_toNat (grothendieckClass_ne_top hC hind hq oV Φ),
    ← ENat.natCast_toNat (grothendieckClass_ne_top hC hind hq oW Φ), ← Nat.cast_add, Nat.cast_inj,
    ← Int.ofNat_inj, Nat.cast_add]
  refine (congrFun eV Φ).trans (Eq.trans ?_
    (congrArg₂ (· + ·) (congrFun eU Φ) (congrFun eW Φ)).symm)
  have hmem := fun {X : ModuleCat.{0} (borel C q)} (hX : IsCategoryO C q X) =>
    (grothendieckClass_mem_group hC hind hq hX).1
  have hfin := fun {X : ModuleCat.{0} (borel C q)} (hX : IsCategoryO C q X) =>
    GarsideBaxter.QChar.finite_grothendieckMul_terms hC hind hq
      (fun _ _ => GarsideBaxter.Borel.exists_tensorProduct hC hind hq _) (hmem hX) (hmem hN) Φ
  rw [GarsideBaxter.Borel.grothendieckMul, GarsideBaxter.Borel.grothendieckMul,
    GarsideBaxter.Borel.grothendieckMul]
  refine Eq.trans (finsum_congr fun p => ?_) (finsum_add_distrib (hfin hU) (hfin hW))
  rw [← add_mul, ← add_mul, ← Nat.cast_add, ← ENat.toNat_add
    (grothendieckClass_ne_top hC hind hq hU _) (grothendieckClass_ne_top hC hind hq hW _)]
  rw [show grothendieckClass C q V p.1 = _ from congrFun (grothendieckClass_add f g hf hg hfg) p.1]
  rfl

/-- Property. The product is commutative and associative. -/
theorem grothendieckClass_tensor_laws {L M N T T' A A' B' : ModuleCat.{0} (borel C q)}
    (hL : IsCategoryO C q L) (hM : IsCategoryO C q M) (hN : IsCategoryO C q N)
    (hT : IsTensorProduct C q ![M, N] T) (hT' : IsTensorProduct C q ![N, M] T')
    (hA : IsTensorProduct C q ![L, M] A) (hA' : IsTensorProduct C q ![A, N] A')
    (hB' : IsTensorProduct C q ![L, T] B') :
    grothendieckClass C q T = grothendieckClass C q T' ∧
      grothendieckClass C q A' = grothendieckClass C q B' := by
  have hO := fun {X Y Z : ModuleCat.{0} (borel C q)} (hX : IsCategoryO C q X)
    (hY : IsCategoryO C q Y) (hZ : IsTensorProduct C q ![X, Y] Z) =>
      GarsideBaxter.QChar.isCategoryO_tensorProduct hC hq hX hY hZ
  have hχ := fun {X Y Z : ModuleCat.{0} (borel C q)} (hX : IsCategoryO C q X)
    (hY : IsCategoryO C q Y) (hZ : IsTensorProduct C q ![X, Y] Z) =>
      GarsideBaxter.QChar.qCharacter_of_isTensorProduct hC hind hq hX hY hZ
  have hE := fun {X : ModuleCat.{0} (borel C q)} (hX : IsCategoryO C q X) =>
    GarsideBaxter.QChar.qCharacter_mem hC hind hq hX
  constructor
  · rw [grothendieckClass_eq_iff_qCharacter hC hind hq (hO hM hN hT) (hO hN hM hT'),
      hχ hM hN hT, hχ hN hM hT', GarsideBaxter.Baxter.lCharacterMul_comm]
  · rw [grothendieckClass_eq_iff_qCharacter hC hind hq (hO (hO hL hM hA) hN hA')
      (hO hL (hO hM hN hT) hB'), hχ (hO hL hM hA) hN hA', hχ hL hM hA,
      hχ hL (hO hM hN hT) hB', hχ hM hN hT,
      GarsideBaxter.Baxter.lCharacterMul_assoc hC hq (hE hL) (hE hM) (hE hN)]

/-- Property. The trivial module is the unit of the product. -/
theorem grothendieckClass_tensor_unit {E M T : ModuleCat.{0} (borel C q)}
    (hE : IsSimpleOfLWeight C q E 1) (hEO : IsCategoryO C q E) (hM : IsCategoryO C q M)
    (hT : IsTensorProduct C q ![E, M] T) : grothendieckClass C q T = grothendieckClass C q M := by
  obtain ⟨hTO, e⟩ := grothendieckClass_tensor_eq_mul hC hind hq hEO hM hT
  have e' := e.trans (GarsideBaxter.QChar.grothendieckMul_one hC hind hq
    (fun _ _ => GarsideBaxter.Borel.exists_tensorProduct hC hind hq _) hE
    (grothendieckClass_mem_group hC hind hq hM).1)
  funext Ψ
  rw [← ENat.natCast_toNat (grothendieckClass_ne_top hC hind hq hTO Ψ),
    ← ENat.natCast_toNat (grothendieckClass_ne_top hC hind hq hM Ψ)]
  exact congrArg Nat.cast (Int.ofNat_inj.1 (congrFun e' Ψ))

end category

section slTwo

open GarsideBaxter.SlTwoModels

variable {q : ℂˣ} (hq : ¬ IsOfFinOrder q)

open Classical in
/-- Value. The sum of all `[q^(-2n)]`, `n ≥ 0`, an object of `O` of infinite dimension and
infinite length, has the coefficient `1` at each of them and `0` elsewhere. -/
theorem grothendieckClass_infinite_sum :
    let μ : ℕ → ℂˣ := fun n => qPow CartanDatum.slTwo q 0 ^ (-2 * (n : ℤ))
    IsCategoryO CartanDatum.slTwo q (charSum hq μ) ∧
      ¬ Module.Finite ℂ (charSum hq μ) ∧
      grothendieckClass CartanDatum.slTwo q (charSum hq μ) =
        fun Φ => if ∃ n, Φ = constantLWeight (fun _ => μ n) then 1 else 0 := by
  intro μ
  have hμ : Function.Injective μ := fun _ _ h => GarsideBaxter.SlTwo.qPow_zpow_injective hq h
  refine ⟨charSum_isCategoryO hq μ hμ 1 fun n => ⟨n, by simp [μ]⟩, fun h => ?_,
    funext fun Φ => ?_⟩
  · have := Module.Finite.equiv
      (RepModule.toCat (diagHom (GarsideBaxter.SlTwo.qPow_sub_inv_ne_zero hq) μ)).symm
    exact not_finite_iff_infinite.2 (inferInstanceAs (Infinite ℕ))
      (Module.Finite.finite_basis (Finsupp.basisSingleOne (ι := ℕ) (R := ℂ)))
  · split_ifs with h
    · obtain ⟨n, rfl⟩ := h
      exact multiplicity_charSum hq μ hμ n
    · exact multiplicity_charSum_eq_zero hq μ hμ h

open Classical in
/-- Value. The infinite-dimensional prefundamental module `L^+_b` is an object of `O` whose
class is its one basis element, though it has infinitely many weights. -/
theorem grothendieckClass_prefundamental (b : ℂˣ) :
    let L := RepModule.cat (GarsideBaxter.SlTwo.prefundamentalRep hq b)
    IsCategoryO CartanDatum.slTwo q L ∧ ¬ Module.Finite ℂ L ∧
      grothendieckClass CartanDatum.slTwo q L =
        fun Φ => if Φ = prefundamentalLWeight 0 b 1 then 1 else 0 := by
  intro L
  have hs : IsSimpleOfLWeight CartanDatum.slTwo q L (prefundamentalLWeight 0 b 1) :=
    isSimpleOfLWeight_congr (RepModule.catEquiv _)
      (GarsideBaxter.SlTwo.prefundamental_isSimpleOfLWeight hq b)
  refine ⟨GarsideBaxter.QChar.isCategoryO_of_injective
      (GarsideBaxter.SlTwo.prefundamental_isCategoryO hq b)
      (f := (RepModule.catEquiv _).symm.toLinearMap) (RepModule.catEquiv _).symm.injective,
    fun h => ?_, funext fun Φ => ?_⟩
  · have := Module.Finite.equiv
      (RepModule.toCat (GarsideBaxter.SlTwo.prefundamentalRep hq b)).symm
    exact not_finite_iff_infinite.2 (inferInstanceAs (Infinite ℕ))
      (Module.Finite.finite_basis (Finsupp.basisSingleOne (ι := ℕ) (R := ℂ)))
  · have := hs.1
    split_ifs with h
    · subst h
      exact compositionMultiplicity_simple L _ hs
    · exact compositionMultiplicity_simple_zero L Φ fun h' => h
        (GarsideBaxter.Borel.IsHighestLWeight.unique (C := CartanDatum.slTwo)
          (CartanDatum.isFiniteType_typeA 1) GarsideBaxter.SlTwo.slTwo_isIndecomposable hq h'.2
          hs.2)

/-- Non-example. Infinitely many copies of `[μ]` have the coefficient `⊤` at it, and so lie
outside category `O`. -/
theorem grothendieckClass_infinite_copies (μ : ℂˣ) :
    grothendieckClass CartanDatum.slTwo q (charSum hq fun _ : ℕ => μ)
        (constantLWeight fun _ => μ) = ⊤ ∧
      ¬ IsCategoryO CartanDatum.slTwo q (charSum hq fun _ : ℕ => μ) := by
  have htop : grothendieckClass CartanDatum.slTwo q (charSum hq fun _ : ℕ => μ)
      (constantLWeight fun _ => μ) = ⊤ := by
    let hv := GarsideBaxter.SlTwo.qPow_sub_inv_ne_zero hq
    let ι₁ := RepModule.toCat (diagHom hv fun _ : Fin 1 => μ)
    let ι := RepModule.toCat (diagHom hv fun _ : ℕ => μ)
    let f : charSum hq (fun _ : Fin 1 => μ) →ₗ[borel CartanDatum.slTwo q]
        charSum hq fun _ : ℕ => μ :=
      { toFun := fun w => ι (Finsupp.single 0 (ι₁.symm w 0))
        map_add' := fun w w' => by simp
        map_smul' := fun b w => by
          obtain ⟨v, rfl⟩ := ι₁.surjective w
          simp only [ι, ι₁, RingHom.id_apply, RepModule.smul_toCat, LinearEquiv.symm_apply_apply]
          refine congrArg _ (Finsupp.ext fun n => ?_)
          rcases eq_or_ne n 0 with rfl | hn <;> simp [diagHom_apply, *] }
    let g : charSum hq (fun _ : ℕ => μ) →ₗ[borel CartanDatum.slTwo q]
        charSum hq fun _ : ℕ => μ :=
      { toFun := fun w => ι (Finsupp.comapDomain Nat.succ (ι.symm w) Nat.succ_injective.injOn)
        map_add' := fun w w' => by
          rw [← map_add]
          exact congrArg _ (Finsupp.ext fun n => by simp)
        map_smul' := fun b w => by
          obtain ⟨v, rfl⟩ := ι.surjective w
          simp only [ι, RingHom.id_apply, RepModule.smul_toCat, LinearEquiv.symm_apply_apply]
          exact congrArg _ (Finsupp.ext fun n => by simp [diagHom_apply]) }
    refine grothendieckClass_self_extension f g (fun w w' h => ι₁.symm.injective ?_)
      (fun w => ⟨ι ((ι.symm w).mapDomain Nat.succ), ?_⟩) ?_ ?_
    · have := DFunLike.congr_fun (ι.injective h) 0
      exact Finsupp.ext fun p => by rw [Fin.eq_zero p]; simpa using this
    · show ι _ = w
      rw [ι.symm_apply_apply, Finsupp.comapDomain_mapDomain _ Nat.succ_injective,
        ι.apply_symm_apply]
    · ext w
      obtain ⟨v, rfl⟩ := ι.surjective w
      rw [LinearMap.mem_range, LinearMap.mem_ker]
      show (∃ u, ι (Finsupp.single 0 (ι₁.symm u 0)) = ι v) ↔ ι _ = 0
      rw [ι.symm_apply_apply, LinearEquiv.map_eq_zero_iff]
      refine ⟨?_, fun h => ⟨ι₁ (Finsupp.single 0 (v 0)), congrArg ι (Finsupp.ext fun n => ?_)⟩⟩
      · rintro ⟨u, hu⟩
        rw [← ι.injective hu]
        exact Finsupp.ext fun n => by simp
      · rcases n with _ | n
        · simp
        · simpa using (DFunLike.congr_fun h n).symm
    · show compositionMultiplicity _ _ _ _ ≠ 0
      rw [multiplicity_charSum hq _ (fun a b _ => Subsingleton.elim a b) 0]
      exact one_ne_zero
  exact ⟨htop, fun hO => grothendieckClass_ne_top (C := CartanDatum.slTwo)
    (CartanDatum.isFiniteType_typeA 1) GarsideBaxter.SlTwo.slTwo_isIndecomposable hq hO _ htop⟩

/-- Value. The product multiplies modules, not ℓ-weights: the tensor product of the evaluation
modules at `a` and `a q⁻²` has `[L(1)]` in its class. -/
theorem grothendieckClass_eval_pair (a : ℂˣ) {T : ModuleCat.{0} (borel CartanDatum.slTwo q)}
    (hT : IsTensorProduct CartanDatum.slTwo q
      ![evalBorelModule hq a, evalBorelModule hq (a * q⁻¹ * q⁻¹)] T) :
    1 ≤ grothendieckClass CartanDatum.slTwo q T 1 ∧
      evalTopSeries q a * evalTopSeries q (a * q⁻¹ * q⁻¹) ≠ 1 := by
  refine ⟨multiplicity_one_eval_pair hq a hT, fun h => hq ?_⟩
  have h0 := congrArg PowerSeries.constantCoeff (congrFun h 0)
  simp only [Pi.mul_apply, map_mul, evalTopSeries_constantCoeff, Pi.one_apply, map_one] at h0
  exact isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, Units.ext (by
    rw [Units.val_pow_eq_pow_val, sq, h0]; rfl)⟩

end slTwo

/-- The parameter `2` is not a root of unity. -/
theorem not_isOfFinOrder_two : ¬ IsOfFinOrder two :=
  injective_zpow_iff_not_isOfFinOrder.1 fun _ _ h => two_zpow_injective h

/-- Value. `[μ][ν] = [μν]`: any tensor product of `[μ]` and `[ν]` has that class. -/
theorem grothendieckClass_char_product (μ ν : ℂˣ)
    {T : ModuleCat.{0} (borel CartanDatum.slTwo two)}
    (hT : IsTensorProduct CartanDatum.slTwo two
      ![RepModule.cat (charRep μ), RepModule.cat (charRep ν)] T) :
    grothendieckClass CartanDatum.slTwo two T (constantLWeight fun _ => μ * ν) = 1 ∧
      ∀ ρ, ρ ≠ μ * ν →
        grothendieckClass CartanDatum.slTwo two T (constantLWeight fun _ => ρ) = 0 := by
  obtain ⟨e⟩ := GarsideBaxter.Baxter.nonempty_equiv_of_isTensorProduct (tensor_chars μ ν) hT
  have h : ∀ ρ, grothendieckClass CartanDatum.slTwo two T (constantLWeight fun _ => ρ) =
      if μ * ν = ρ then 1 else 0 := fun ρ =>
    (GarsideBaxter.Multiplicity.multiplicity_congr e _).symm.trans (multiplicity_char (μ * ν) ρ)
  exact ⟨by rw [h, if_pos rfl], fun ρ hρ => by rw [h, if_neg hρ.symm]⟩

end QuantumAffineBorelClassesSanity

end QuantumGroup
