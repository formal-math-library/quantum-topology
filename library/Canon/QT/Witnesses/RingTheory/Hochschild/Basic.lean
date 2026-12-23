import Canon.RingTheory.Hochschild.Basic
import Canon.RingTheory.Hochschild.Basic.Sanity
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.LinearCombination

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace QT.Witnesses.RingTheory.Hochschild.Basic

/-- The sum of the face signs `1 + ∑_{i < n} (-1)^{i+1} + (-1)^{n+1}`. -/
def faceSignSum (n : ℕ) : ℤ := 1 + ∑ i : Fin n, (-1 : ℤ) ^ (i.val + 1) + (-1) ^ (n + 1)

theorem faceSignSum_succ (n : ℕ) : faceSignSum (n + 1) = faceSignSum n + (-1) ^ n := by
  simp only [faceSignSum, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
  ring

theorem faceSignSum_eq (n : ℕ) : faceSignSum n = if Even n then 0 else 1 := by
  induction n with
  | zero => simp [faceSignSum]
  | succ n ih =>
    rw [faceSignSum_succ, ih]
    rcases Nat.even_or_odd n with h | h
    · simp [h, h.neg_one_pow, Nat.even_add_one]
    · simp [h.neg_one_pow, Nat.even_add_one, Nat.not_even_iff_odd.mpr h]

theorem faceSignSum_succ_mul (n : ℕ) : faceSignSum (n + 1) * faceSignSum n = 0 := by
  rw [faceSignSum_eq, faceSignSum_eq]
  rcases Nat.even_or_odd n with h | h
  · simp [h]
  · simp [Nat.even_add_one, Nat.not_even_iff_odd.mpr h]

variable (R : Type) [CommRing R]

/-- `C_n(R, R) ≅ R`: `m ⊗ a₁ ⊗ ⋯ ⊗ aₙ ↦ m a₁ ⋯ aₙ`. -/
noncomputable def chainsEquiv (n : ℕ) : Algebra.HochschildChains R R R n ≃ₗ[R] R :=
  TensorProduct.lid R _ ≪≫ₗ (PiTensorProduct.constantBaseRingEquiv (Fin n) R).toLinearEquiv

variable {R}

theorem chainsEquiv_tmul {n : ℕ} (m : R) (a : Fin n → R) :
    chainsEquiv R n (m ⊗ₜ[R] PiTensorProduct.tprod R a) = m * ∏ i, a i := by
  simp [chainsEquiv, PiTensorProduct.constantBaseRingEquiv_tprod]

theorem prod_contractNth {n : ℕ} (a : Fin (n + 1) → R) (i : Fin n) :
    ∏ k, Fin.contractNth i.castSucc (· * ·) a k = ∏ k, a k := by
  have h := congrFun (Fin.partialProd_contractNth a i.castSucc) (Fin.last n)
  have hl : ∀ {m : ℕ} (f : Fin m → R), Fin.partialProd f (Fin.last m) = ∏ k, f k := by
    intro m f
    rw [Fin.partialProd, Fin.val_last, List.take_of_length_le (by simp), List.prod_ofFn]
  have hs : i.castSucc.succ.succAbove (Fin.last n) = Fin.last (n + 1) := by
    rw [Fin.succAbove_of_le_castSucc]
    · rfl
    · simp [Fin.le_def]
  rw [Function.comp_apply, hs, hl, hl] at h
  exact h

theorem chainsEquiv_boundary {n : ℕ} (m : R) (a : Fin (n + 1) → R) :
    chainsEquiv R n (Algebra.hochschildChainBoundary R m a) =
      (faceSignSum n : R) * (m * ∏ i, a i) := by
  simp only [Algebra.hochschildChainBoundary, map_add, map_sum, map_zsmul]
  simp only [chainsEquiv_tmul, prod_contractNth, faceSignSum, op_smul_eq_mul, smul_eq_mul,
    zsmul_eq_mul, Int.cast_add, Int.cast_sum, Int.cast_pow, Int.cast_neg, Int.cast_one,
    ← Finset.sum_mul]
  have e1 := Fin.prod_univ_succ a
  have e2 := Fin.prod_univ_castSucc a
  simp only [Fin.tail_def, Fin.init_def]
  linear_combination (-m) * e1 + (-((-1 : R) ^ (n + 1) * m)) * e2

theorem chainsEquiv_symm (n : ℕ) (x : R) :
    (chainsEquiv R n).symm x = x ⊗ₜ[R] PiTensorProduct.tprod R (fun _ => 1) := by
  apply (chainsEquiv R n).injective
  simp [chainsEquiv_tmul]

theorem faceSignSum_zero : faceSignSum 0 = 0 := by
  simp [faceSignSum]

variable (R) in
/-- The complex `C_*(R, R)` transported to `R` in every degree: `d_{n+1} = faceSignSum n`. -/
noncomputable def groundChainComplex : ChainComplex (ModuleCat.{0} R) ℕ :=
  ChainComplex.of (fun _ => ModuleCat.of R R)
    (fun n => ModuleCat.ofHom ((faceSignSum n : R) • LinearMap.id))
    (fun n => by
      ext
      have h : ((faceSignSum (n + 1) : R) * faceSignSum n) = 0 := by
        rw [← Int.cast_mul, faceSignSum_succ_mul, Int.cast_zero]
      simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
        LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, ModuleCat.hom_zero,
        LinearMap.zero_apply]
      rw [← mul_assoc, mul_comm (faceSignSum n : R), h, zero_mul])

variable (R) in
/-- The Hochschild complex `C_*(R, R)` of a commutative ring over itself. -/
noncomputable def groundHochschildChainComplex : Algebra.HochschildChainComplex R R R where
  complex := groundChainComplex R
  iso n := (chainsEquiv R n).symm.toModuleIso
  d_apply n m a := by
    apply (chainsEquiv R n).injective
    rw [chainsEquiv_boundary]
    simp only [groundChainComplex, ChainComplex.of_d]
    change chainsEquiv R n ((chainsEquiv R n).symm ((faceSignSum n : R) •
      chainsEquiv R (n + 1) (m ⊗ₜ[R] PiTensorProduct.tprod R a))) = _
    rw [LinearEquiv.apply_symm_apply, chainsEquiv_tmul, smul_eq_mul]

theorem groundChainComplex_d_one_zero : (groundChainComplex R).d 1 0 = 0 := by
  refine (ChainComplex.of_d (fun _ => ModuleCat.of R R)
    (fun n => ModuleCat.ofHom ((faceSignSum n : R) • LinearMap.id)) 0).trans ?_
  rw [faceSignSum_zero, Int.cast_zero, zero_smul]
  rfl

variable (R) in
/-- The normalised complex of `R` over itself: `R` in degree `0`, the zero module above. -/
def normalisedX : ℕ → ModuleCat.{0} R
  | 0 => ModuleCat.of R R
  | _ + 1 => ModuleCat.of R (⊥ : Submodule R R)

variable (R) in
/-- `C̄_*(R, R)`: `R` in degree `0`, zero above, zero differential. -/
noncomputable def normalisedComplex : ChainComplex (ModuleCat.{0} R) ℕ :=
  ChainComplex.of (normalisedX R) (fun _ => 0) (fun _ => by simp)

variable (R) in
/-- The projection `C_*(R, R) ⟶ C̄_*(R, R)`: the identity in degree `0`. -/
noncomputable def normalisedπf : ∀ n : ℕ,
    (groundHochschildChainComplex R).complex.X n ⟶ (normalisedComplex R).X n
  | 0 => ModuleCat.ofHom LinearMap.id
  | _ + 1 => 0

variable (R) in
/-- The normalised Hochschild complex `C̄_*(R, R)` of a commutative ring over itself. -/
noncomputable def groundNormalised : (groundHochschildChainComplex R).Normalised where
  complex := normalisedComplex R
  π := ChainComplex.ofHom (normalisedπf R) (fun i => by
    cases i with
    | zero =>
      change _ = (groundChainComplex R).d 1 0 ≫ _
      rw [groundChainComplex_d_one_zero]
      exact zero_comp.trans zero_comp.symm
    | succ n => simp [normalisedπf])
  π_surjective n := by
    cases n with
    | zero => exact fun y => ⟨y, rfl⟩
    | succ n =>
      intro y
      refine ⟨0, ?_⟩
      exact Subsingleton.elim (α := (⊥ : Submodule R R)) _ _
  ker_π n := by
    cases n with
    | zero =>
      rw [Algebra.degenerateHochschildChains_zero, Submodule.comap_bot]
      refine Submodule.ext fun (x : R) => ?_
      change x = 0 ↔ (chainsEquiv R 0).symm x = 0
      rw [LinearEquiv.map_eq_zero_iff]
    | succ n =>
      refine Submodule.ext fun (x : R) => ?_
      refine iff_of_true (Subsingleton.elim (α := (⊥ : Submodule R R)) _ _) ?_
      change (chainsEquiv R (n + 1)).symm x ∈ Algebra.degenerateHochschildChains R R R (n + 1)
      rw [chainsEquiv_symm, Algebra.degenerateHochschildChains]
      exact Submodule.subset_span ⟨x, fun _ => 1, ⟨0, rfl⟩, rfl⟩

variable (R) in
/-- The `R`-linear category with one object and endomorphism ring `R`: the one-object
category of the algebra `R`, with composition given by multiplication in `R` and identity `1`
(Moore–Segal §3.3). -/
structure GroundCat (R : Type) : Type

instance : Unique (GroundCat R) := ⟨⟨⟨⟩⟩, fun _ => rfl⟩

instance : Category.{0} (GroundCat R) where
  Hom _ _ := R
  id _ := (1 : R)
  comp f g := ((f : R) * g : R)
  id_comp f := one_mul (f : R)
  comp_id f := mul_one (f : R)
  assoc f g h := mul_assoc (f : R) g h

instance : Preadditive (GroundCat R) where
  homGroup _ _ := (inferInstance : AddCommGroup R)
  add_comp _ _ _ f f' g := add_mul (f : R) f' g
  comp_add _ _ _ f g g' := mul_add (f : R) g g'

instance : Linear R (GroundCat R) where
  homModule _ _ := (inferInstance : Module R R)
  smul_comp _ _ _ r f g := smul_mul_assoc r (f : R) g
  comp_smul _ _ _ f r g := mul_smul_comm r (f : R) g

theorem groundCat_comp {X Y Z : GroundCat R} (f : X ⟶ Y) (g : Y ⟶ Z) :
    f ≫ g = ((f : R) * g : R) := rfl

theorem groundCat_map_mul {n : ℕ} (X : ComposableArrows (GroundCat R) n) {a b c : Fin (n + 1)}
    (f : a ⟶ b) (g : b ⟶ c) : (X.map f : R) * X.map g = X.map (f ≫ g) :=
  (X.map_comp f g).symm

theorem groundCat_map_congr {n : ℕ} (X : ComposableArrows (GroundCat R) n)
    {a b a' b' : Fin (n + 1)} (f : a ⟶ b) (g : a' ⟶ b') (ha : a = a') (hb : b = b') :
    (X.map f : R) = X.map g := by
  subst ha hb
  rw [Subsingleton.elim f g]

theorem groundCat_prod_map {n : ℕ} (X : ComposableArrows (GroundCat R) n) :
    ∏ j : Fin n, (X.map (homOfLE (Fin.castSucc_le_succ j)) : R) =
      X.map (homOfLE (Fin.zero_le (Fin.last n))) := by
  induction n with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.prod_empty,
      groundCat_map_congr X _ (𝟙 (0 : Fin 1)) rfl rfl, X.map_id]
    rfl
  | succ n ih =>
    rw [Fin.prod_univ_castSucc]
    calc _ = (X.δlast.map (homOfLE (Fin.zero_le (Fin.last n))) : R) *
          X.map (homOfLE (Fin.castSucc_le_succ (Fin.last n))) := by
          rw [← ih X.δlast]; rfl
      _ = _ := by
          change (X.map ((Fin.castSuccFunctor (n + 1)).map
            (homOfLE (Fin.zero_le (Fin.last n)))) : R) * _ = _
          have := groundCat_map_mul X ((Fin.castSuccFunctor (n + 1)).map
            (homOfLE (Fin.zero_le (Fin.last n)))) (homOfLE (Fin.castSucc_le_succ (Fin.last n)))
          exact this.trans (groundCat_map_congr X _ _ rfl rfl)

open CategoryTheory.Linear

/-- The value `F(1, …, 1)` of a cochain of `GroundCat R`. -/
def cochainValue {k : ℕ} (F : HochschildCochain R (GroundCat R) k) : R :=
  F default (fun _ => (1 : R))

theorem cochain_apply {k : ℕ} (F : HochschildCochain R (GroundCat R) k)
    (Y : Fin (k + 1) → GroundCat R) (φ : Fin k → R) :
    (F Y φ : R) = (∏ j, φ j) * cochainValue F := by
  have h1 : ∀ Y Y' : Fin (k + 1) → GroundCat R,
      (F Y (fun _ => (1 : R)) : R) = F Y' (fun _ => (1 : R)) := by
    intro Y Y'
    obtain rfl := Subsingleton.elim Y Y'
    rfl
  rw [cochainValue, ← h1 Y, ← smul_eq_mul, ← MultilinearMap.map_smul_univ]
  simp

theorem cochain_eval {k : ℕ} (F : HochschildCochain R (GroundCat R) k)
    (Z : ComposableArrows (GroundCat R) k) :
    (F.eval Z : R) = cochainValue F * Z.map (homOfLE (Fin.zero_le (Fin.last k))) :=
  (cochain_apply F Z.obj _).trans (by rw [groundCat_prod_map, mul_comm])

variable (R) in
/-- `C^k(GroundCat R) ≅ R`: a cochain is `F(φ₁, …, φₖ) = φ₁ ⋯ φₖ r`. -/
noncomputable def cochainEquiv (k : ℕ) : R ≃ₗ[R] HochschildCochain R (GroundCat R) k where
  toFun r := fun _ => MultilinearMap.mkPiRing R (Fin k) r
  invFun F := cochainValue F
  map_add' r s := by
    funext Y
    ext
    simp [MultilinearMap.mkPiRing_apply]
  map_smul' c r := by
    funext Y
    ext
    simp [MultilinearMap.mkPiRing_apply]
  left_inv r := by simp [cochainValue, MultilinearMap.mkPiRing_apply]
  right_inv F := by
    funext Y
    ext
    exact ((cochain_apply F Y fun _ => 1).trans (by simp)).symm

theorem cochainValue_cochainEquiv {k : ℕ} (r : R) : cochainValue (cochainEquiv R k r) = r :=
  (cochainEquiv R k).left_inv r

theorem coboundary_eq {k : ℕ} (F : HochschildCochain R (GroundCat R) k)
    (X : ComposableArrows (GroundCat R) (k + 1)) :
    (CategoryTheory.Linear.hochschildCoboundary F X : R) = (faceSignSum k : R) *
      (cochainValue F * X.map (homOfLE (Fin.zero_le (Fin.last (k + 1))))) := by
  have t1 : X.map' 0 1 ≫ F.eval X.δ₀ =
      (cochainValue F * X.map (homOfLE (Fin.zero_le (Fin.last (k + 1)))) : R) := by
    rw [groundCat_comp, cochain_eval, mul_left_comm]
    congr 1
    exact (groundCat_map_mul X _ ((Fin.succFunctor (k + 1)).map
      (homOfLE (Fin.zero_le (Fin.last k))))).trans (groundCat_map_congr X _ _ rfl rfl)
  have t2 : ∀ i : Fin k, X.map (homOfLE (Fin.zero_le _)) ≫
      F.eval (X.whiskerLeft (Fin.succAboveOrderEmb i.succ.castSucc).monotone.functor) ≫
        X.map (homOfLE (Fin.le_last _)) =
      (cochainValue F * X.map (homOfLE (Fin.zero_le (Fin.last (k + 1)))) : R) := by
    intro i
    rw [groundCat_comp, groundCat_comp, cochain_eval, ComposableArrows.whiskerLeft_map,
      mul_assoc (cochainValue F), mul_left_comm]
    congr 1
    have h1 := groundCat_map_mul X ((Fin.succAboveOrderEmb i.succ.castSucc).monotone.functor.map
      (homOfLE (Fin.zero_le (Fin.last k)))) (homOfLE (Fin.le_last _))
    have h2 := groundCat_map_mul X
      (homOfLE (Fin.zero_le ((Fin.succAboveOrderEmb i.succ.castSucc) 0)))
      ((Fin.succAboveOrderEmb i.succ.castSucc).monotone.functor.map
        (homOfLE (Fin.zero_le (Fin.last k))) ≫ homOfLE (Fin.le_last _))
    exact (congrArg _ h1).trans (h2.trans (groundCat_map_congr X _ _ rfl rfl))
  have t3 : F.eval X.δlast ≫ X.map' k (k + 1) =
      (cochainValue F * X.map (homOfLE (Fin.zero_le (Fin.last (k + 1)))) : R) := by
    rw [groundCat_comp, cochain_eval, mul_assoc]
    congr 1
    have h := groundCat_map_mul X ((Fin.castSuccFunctor (k + 1)).map
      (homOfLE (Fin.zero_le (Fin.last k)))) (homOfLE (Fin.castSucc_le_succ (Fin.last k)))
    exact h.trans (groundCat_map_congr X _ _ rfl rfl)
  unfold CategoryTheory.Linear.hochschildCoboundary
  rw [t1, t3]
  simp only [t2]
  change (_ + ∑ i : Fin k, ((-1 : ℤ) ^ (i.val + 1)) • _ + ((-1 : ℤ) ^ (k + 1)) • _ : R) = _
  simp only [faceSignSum, zsmul_eq_mul, Int.cast_add, Int.cast_sum, Int.cast_pow, Int.cast_neg,
    Int.cast_one, ← Finset.sum_mul]
  ring

variable (R) in
/-- The cochain complex of `GroundCat R` transported to `R`: `d^k = faceSignSum k`. -/
noncomputable def groundCochainComplex : CochainComplex (ModuleCat.{0} R) ℕ :=
  CochainComplex.of (fun _ => ModuleCat.of R R)
    (fun k => ModuleCat.ofHom ((faceSignSum k : R) • LinearMap.id))
    (fun k => by
      ext
      have h : ((faceSignSum (k + 1) : R) * faceSignSum k) = 0 := by
        rw [← Int.cast_mul, faceSignSum_succ_mul, Int.cast_zero]
      simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
        LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, ModuleCat.hom_zero,
        LinearMap.zero_apply]
      rw [← mul_assoc, h, zero_mul])

variable (R) in
/-- The Hochschild cochain complex of the one-object linear category `GroundCat R`. -/
noncomputable def groundHochschildCochainComplex : HochschildCochainComplex R (GroundCat R) where
  complex := groundCochainComplex R
  iso k := (cochainEquiv R k).toModuleIso
  d_apply k F X := by
    simp only [groundCochainComplex, CochainComplex.of_d]
    change HochschildCochain.eval (cochainEquiv R (k + 1)
      ((faceSignSum k : R) • (cochainEquiv R k).symm F)) X = _
    rw [coboundary_eq]
    exact (cochain_eval _ X).trans (by
      rw [cochainValue_cochainEquiv, smul_eq_mul, mul_assoc]
      rfl)

variable (R) in
/-- The trace `θ_Y = id : End(Y) = R → R` of `GroundCat R`. -/
def groundTrace : ∀ Y : GroundCat R, (Y ⟶ Y) →ₗ[R] R := fun _ => LinearMap.id

theorem precomp_map_zero_last {k : ℕ} (Z : ComposableArrows (GroundCat R) k) {Y : GroundCat R}
    (φ : Y ⟶ Z.left) :
    ((Z.precomp φ).map (homOfLE (Fin.zero_le (Fin.last (k + 1)))) : R) =
      (φ : R) * Z.map (homOfLE (Fin.zero_le (Fin.last k))) := by
  have h := groundCat_map_mul (Z.precomp φ) (homOfLE (by simp : (0 : Fin (k + 2)) ≤ 1))
    ((Fin.succFunctor (k + 1)).map (homOfLE (Fin.zero_le (Fin.last k))))
  exact (groundCat_map_congr _ _ _ rfl rfl).trans h.symm

theorem isCyclicCochain_iff {n : ℕ} (x : R) :
    IsCyclicCochain (groundTrace R) (cochainEquiv R (n + 1) x).eval ↔
      x = (-1 : R) ^ (n + 1) * x := by
  have key : ∀ (X : ComposableArrows (GroundCat R) (n + 1))
      (φ₀ : X.obj (Fin.last (n + 1)) ⟶ X.obj 0),
      ((cochainEquiv R (n + 1) x).eval (X.δlast.precomp φ₀) ≫ X.map' n (n + 1) : R) =
        x * ((φ₀ : R) * X.map (homOfLE (Fin.zero_le (Fin.last (n + 1))))) := by
    intro X φ₀
    rw [groundCat_comp, cochain_eval, cochainValue_cochainEquiv, precomp_map_zero_last,
      mul_assoc, mul_assoc]
    congr 2
    have h := groundCat_map_mul X ((Fin.castSuccFunctor (n + 1)).map
      (homOfLE (Fin.zero_le (Fin.last n)))) (homOfLE (Fin.castSucc_le_succ (Fin.last n)))
    exact h.trans (groundCat_map_congr X _ _ rfl rfl)
  have key' : ∀ (X : ComposableArrows (GroundCat R) (n + 1))
      (φ₀ : X.obj (Fin.last (n + 1)) ⟶ X.obj 0),
      ((cochainEquiv R (n + 1) x).eval X ≫ φ₀ : R) =
        x * (X.map (homOfLE (Fin.zero_le (Fin.last (n + 1)))) * (φ₀ : R)) := by
    intro X φ₀
    rw [groundCat_comp, cochain_eval, cochainValue_cochainEquiv, mul_assoc]
  constructor
  · intro h
    have h1 := h ((Functor.const _).obj default) (1 : R)
    rw [key, key'] at h1
    change x * ((1 : R) * 1) = (-1 : R) ^ (n + 1) * (x * ((1 : R) * 1)) at h1
    simpa using h1
  · intro h X φ₀
    rw [key, key']
    simp only [groundTrace, LinearMap.id_apply]
    nth_rewrite 1 [h]
    ring

variable (R) in
/-- Cyclic cochains of `GroundCat R` in degree `n`: all of `R` for even `n`, zero for odd `n`. -/
noncomputable def cyclicSubmodule (n : ℕ) : Submodule R R := if Even n then ⊤ else ⊥

theorem mem_cyclicSubmodule_iff (h2 : ∀ x : R, x + x = 0 → x = 0) (n : ℕ) (x : R) :
    x ∈ cyclicSubmodule R n ↔
      IsCyclicHochschildCochain (groundTrace R) (cochainEquiv R n x) := by
  cases n with
  | zero => simp [cyclicSubmodule, IsCyclicHochschildCochain]
  | succ n =>
    rw [IsCyclicHochschildCochain, isCyclicCochain_iff, cyclicSubmodule]
    rcases Nat.even_or_odd (n + 1) with h | h
    · simp [h, h.neg_one_pow]
    · rw [if_neg (Nat.not_even_iff_odd.mpr h), h.neg_one_pow, Submodule.mem_bot]
      constructor
      · rintro rfl
        simp
      · intro hx
        apply h2
        nth_rewrite 1 [hx]
        ring

variable (R) in
/-- The cyclic cochain complex of `GroundCat R`: `R` in even degrees, zero in odd degrees. -/
noncomputable def cyclicComplex : CochainComplex (ModuleCat.{0} R) ℕ :=
  CochainComplex.of (fun n => ModuleCat.of R (cyclicSubmodule R n)) (fun _ => 0)
    (fun _ => by simp)

variable (R) in
/-- The cyclic subcomplex of `C^*(GroundCat R)` for the trace `θ = id`; its cohomology is
`HC^*(R) = R` in even degrees (`R` without `2`-torsion). -/
noncomputable def groundCyclicSubcomplex (h2 : ∀ x : R, x + x = 0 → x = 0) :
    (groundHochschildCochainComplex R).CyclicSubcomplex (groundTrace R) where
  trace_comp_comm f g := mul_comm (f : R) g
  nondegenerate f hf := (mul_one (f : R)).symm.trans (hf (1 : R))
  complex := cyclicComplex R
  ι := CochainComplex.ofHom (fun n => ModuleCat.ofHom (cyclicSubmodule R n).subtype) (fun n => by
    ext ⟨x, hx⟩
    rw [show (groundHochschildCochainComplex R).complex.d n (n + 1) =
        ModuleCat.ofHom ((faceSignSum n : R) • LinearMap.id) from
      CochainComplex.of_d (fun _ => ModuleCat.of R R)
        (fun k => ModuleCat.ofHom ((faceSignSum k : R) • LinearMap.id)) n,
      show (cyclicComplex R).d n (n + 1) = 0 from
      CochainComplex.of_d (fun n => ModuleCat.of R (cyclicSubmodule R n)) (fun _ => 0) n]
    change (faceSignSum n : R) * x = 0
    rw [faceSignSum_eq]
    by_cases h : Even n
    · simp [h]
    · simp only [cyclicSubmodule, if_neg h, Submodule.mem_bot] at hx
      simp [hx])
  ι_injective n := Subtype.val_injective
  mem_range_ι n x := by
    change x ∈ LinearMap.range (cyclicSubmodule R n).subtype ↔ _
    rw [Submodule.range_subtype]
    exact mem_cyclicSubmodule_iff h2 n x

/-- The Hochschild complex `C_*(ℚ, ℚ)` of the field `ℚ` over itself (Costello §7.4,
eq. 7.4.1, with `K = A = M = ℚ`): `C_n ≅ ℚ`, `d_{n+1} = 0` for even `n` and `id` for odd `n`,
so `HH_0(ℚ) = ℚ` and `HH_n(ℚ) = 0` for `n > 0`. -/
noncomputable def hochschildChainComplexRat : Algebra.HochschildChainComplex ℚ ℚ ℚ :=
  groundHochschildChainComplex ℚ

/-- The normalised Hochschild complex `C̄_*(ℚ, ℚ)` (Costello §7.4): every chain of positive
degree is degenerate, so `C̄_*(ℚ, ℚ)` is `ℚ` in degree `0` and zero above. -/
noncomputable def hochschildNormalisedRat :
    Algebra.HochschildChainComplex.Quotient hochschildChainComplexRat
      (Algebra.degenerateHochschildChains ℚ ℚ ℚ) :=
  groundNormalised ℚ

/-- The Hochschild cochain complex (Moore–Segal §3.3, eq. (3.14)-(3.15)) of the one-object
`ℚ`-linear category with endomorphism algebra `ℚ` (the source's single-object case, `O = ℚ`):
`C^k ≅ ℚ`, `d^k = 0` for even `k` and `id` for odd `k`, so `HH^*(ℚ) = ℚ` in degree `0`. -/
noncomputable def hochschildCochainComplexRat :
    CategoryTheory.Linear.HochschildCochainComplex ℚ (GroundCat ℚ) :=
  groundHochschildCochainComplex ℚ

theorem rat_two_torsion_free : ∀ x : ℚ, x + x = 0 → x = 0 := fun x h => by
  simpa [← two_mul] using h

/-- The cyclic subcomplex (Moore–Segal §3.3, p. 31) of `hochschildCochainComplexRat` for the
Frobenius trace `θ = id` on `End = ℚ`: `ℚ` in even degrees, zero in odd degrees, so
`HC^*(ℚ) = ℚ` in every even degree (Connes' `HC^*(k) = k[u]`). -/
noncomputable def cyclicSubcomplexRat :
    CategoryTheory.Linear.HochschildCochainComplex.CyclicSubcomplex (groundTrace ℚ)
      hochschildCochainComplexRat :=
  groundCyclicSubcomplex ℚ rat_two_torsion_free

/-- The Hochschild coboundary of `f : Aⁿ → M` for a bimodule `(M, l, r)`:
`a₀ f(a₁, …) + ∑ᵢ (-1)^{i+1} f(…, aᵢ aᵢ₊₁, …) + (-1)^{n+1} r(aₙ, f(…, aₙ₋₁))`. -/
def bimodCoboundary {A M : Type*} [Ring A] [AddCommGroup M] (l r : A → M → M) {n : ℕ}
    (f : (Fin n → A) → M) (a : Fin (n + 1) → A) : M :=
  l (a 0) (f (Fin.tail a)) +
    ∑ i : Fin n, (-1 : ℤ) ^ (i.val + 1) • f (Fin.contractNth i.castSucc (· * ·) a) +
    (-1 : ℤ) ^ (n + 1) • r (a (Fin.last n)) (f (Fin.init a))

section Faces

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k A]
  {M : Type*} [AddCommGroup M] [Module k M]

/-- The contraction `(a₀, …, aₙ) ↦ (…, a_c a_{c+1}, …)` at a natural position `c`. -/
def contr {n : ℕ} (c : ℕ) (a : Fin (n + 1) → A) : Fin n → A := fun i =>
  if (i : ℕ) < c then a i.castSucc else if (i : ℕ) = c then a i.castSucc * a i.succ else a i.succ

theorem contr_zero_zero {n : ℕ} (a : Fin (n + 2) → A) : contr 0 a 0 = a 0 * a 1 := by
  simp [contr]

theorem tail_contr_zero {n : ℕ} (a : Fin (n + 2) → A) :
    Fin.tail (contr 0 a) = Fin.tail (Fin.tail a) := by
  funext i; simp [contr, Fin.tail]

theorem contr_zero_of_pos {n j : ℕ} (hj : 0 < j) (a : Fin (n + 2) → A) : contr j a 0 = a 0 := by
  simp [contr, hj]

theorem tail_contr_of_pos {n j : ℕ} (hj : 0 < j) (a : Fin (n + 2) → A) :
    Fin.tail (contr j a) = contr (j - 1) (Fin.tail a) := by
  funext i
  simp only [contr, Fin.tail, Fin.val_succ, Fin.succ_castSucc]
  split_ifs <;> first | omega | rfl

theorem contr_contr {n c d : ℕ} (hcd : c ≤ d) (a : Fin (n + 2) → A) :
    contr c (contr (d + 1) a) = contr d (contr c a) := by
  funext i
  simp only [contr, Fin.val_castSucc, Fin.val_succ, Fin.succ_castSucc]
  split_ifs <;> first | omega | rfl | exact mul_assoc _ _ _ | exact (mul_assoc _ _ _).symm

theorem contr_last_of_lt {n c : ℕ} (hc : c < n) (a : Fin (n + 2) → A) :
    contr c a (Fin.last n) = a (Fin.last (n + 1)) := by
  simp only [contr, Fin.val_last]
  rw [if_neg (by omega), if_neg (by omega)]
  rfl

theorem init_contr_of_lt {n c : ℕ} (hc : c < n) (a : Fin (n + 2) → A) :
    Fin.init (contr c a) = contr c (Fin.init a) := by
  funext i
  simp only [contr, Fin.init, Fin.val_castSucc, Fin.succ_castSucc] <;>
    split_ifs <;> first | omega | rfl

theorem contr_last_self {n : ℕ} (a : Fin (n + 2) → A) :
    contr n a (Fin.last n) = a (Fin.last n).castSucc * a (Fin.last (n + 1)) := by
  simp only [contr, Fin.val_last, lt_irrefl, if_false, if_true]
  rfl

theorem init_contr_self {n : ℕ} (a : Fin (n + 2) → A) :
    Fin.init (contr n a) = Fin.init (Fin.init a) := by
  funext i
  simp only [contr, Fin.init, Fin.val_castSucc, i.isLt, if_true]

variable (l r : A →ₗ[k] M →ₗ[k] M)

/-- The `j`-th coface `Aⁿ → M` to `Aⁿ⁺¹ → M` of the Hochschild complex. -/
def face (n j : ℕ) (f : (Fin n → A) → M) (a : Fin (n + 1) → A) : M :=
  if j = 0 then l (a 0) (f (Fin.tail a))
  else if j = n + 1 then r (a (Fin.last n)) (f (Fin.init a)) else f (contr (j - 1) a)

theorem bimodCoboundary_eq (n : ℕ) (f : (Fin n → A) → M) (a : Fin (n + 1) → A) :
    bimodCoboundary (fun a m => l a m) (fun a m => r a m) f a =
      ∑ j ∈ Finset.range (n + 2), (-1 : ℤ) ^ j • face l r n j f a := by
  have hmid : ∑ i : Fin n, (-1 : ℤ) ^ (i.val + 1) • f (Fin.contractNth i.castSucc (· * ·) a) =
      ∑ j ∈ Finset.range n, (-1 : ℤ) ^ (j + 1) • face l r n (j + 1) f a := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => (-1 : ℤ) ^ (j + 1) • face l r n (j + 1) f a)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : (i : ℕ) + 1 ≠ n + 1 := by omega
    simp only [face, Nat.add_one_ne_zero, if_false, h1, Nat.add_sub_cancel]
    rfl
  rw [bimodCoboundary, hmid, Finset.sum_range_succ, Finset.sum_range_succ']
  simp only [face, ↓reduceIte, pow_zero, one_smul, Nat.add_one_ne_zero]
  abel

/-- The laws of an `A`-bimodule `(M, l, r)`. -/
structure IsBimodule : Prop where
  left_mul : ∀ a b m, l (a * b) m = l a (l b m)
  right_mul : ∀ a b m, r (a * b) m = r b (r a m)
  left_right : ∀ a b m, l a (r b m) = r b (l a m)

variable {l r}

theorem face_face (h : IsBimodule l r) {n i j : ℕ} (hij : i ≤ j) (hj : j ≤ n + 1)
    (f : (Fin n → A) → M) (a : Fin (n + 2) → A) :
    face l r (n + 1) (j + 1) (face l r n i f) a = face l r (n + 1) i (face l r n j f) a := by
  obtain rfl | ⟨hi0, hin⟩ | rfl : i = 0 ∨ (0 < i ∧ i ≤ n) ∨ i = n + 1 := by omega
  · obtain rfl | ⟨hj0, hjn⟩ | rfl : j = 0 ∨ (0 < j ∧ j ≤ n) ∨ j = n + 1 := by omega
    · have h1 : (0 + 1 : ℕ) ≠ n + 1 + 1 := by omega
      simp only [face, ↓reduceIte, Nat.add_one_ne_zero, h1, Nat.add_sub_cancel,
        contr_zero_zero, tail_contr_zero, h.left_mul, Nat.zero_ne_add_one, Fin.tail,
        Fin.succ_zero_eq_one]
    · have h1 : j + 1 ≠ n + 1 + 1 := by omega
      have h2 : j ≠ 0 := by omega
      have h3 : j ≠ n + 1 := by omega
      simp only [face, ↓reduceIte, Nat.add_one_ne_zero, h1, h2, h3, Nat.add_sub_cancel,
        contr_zero_of_pos hj0, tail_contr_of_pos hj0, Nat.zero_ne_add_one]
    · simp only [face, ↓reduceIte, Nat.add_one_ne_zero, h.left_right, Nat.add_sub_cancel,
        Fin.tail_init_eq_init_tail, Nat.zero_ne_add_one, Fin.init, Fin.tail, Fin.castSucc_zero,
        Fin.succ_last]
  · have hi1 : i ≠ 0 := by omega
    have hi2 : i ≠ n + 1 + 1 := by omega
    have hi3 : i ≠ n + 1 := by omega
    obtain ⟨hj0, hjn⟩ | rfl : (0 < j ∧ j ≤ n) ∨ j = n + 1 := by omega
    · have h1 : j + 1 ≠ n + 1 + 1 := by omega
      have h2 : j ≠ 0 := by omega
      have h3 : j ≠ n + 1 := by omega
      simp only [face, ↓reduceIte, Nat.add_one_ne_zero, h1, h2, h3, hi1, hi2, hi3,
        Nat.add_sub_cancel]
      rw [show j = (j - 1) + 1 by omega, contr_contr (by omega), Nat.add_sub_cancel]
    · simp only [face, ↓reduceIte, Nat.add_one_ne_zero, hi1, hi2, hi3,
        Nat.add_sub_cancel, contr_last_of_lt (show i - 1 < n by omega),
        init_contr_of_lt (show i - 1 < n by omega)]
  · obtain rfl : j = n + 1 := by omega
    have h1 : n + 1 ≠ n + 1 + 1 := by omega
    simp only [face, ↓reduceIte, Nat.add_one_ne_zero, h1, Nat.add_sub_cancel,
      contr_last_self, init_contr_self, h.right_mul, Fin.init]

theorem face_sum (m j : ℕ) (s : Finset ℕ) (z : ℕ → ℤ) (g : ℕ → (Fin m → A) → M)
    (a : Fin (m + 1) → A) :
    face l r m j (fun b => ∑ i ∈ s, z i • g i b) a = ∑ i ∈ s, z i • face l r m j (g i) a := by
  simp only [face]
  split_ifs <;> simp [map_sum, map_zsmul]

/-- `d² = 0` on functions. -/
theorem sum_face_sum_face (h : IsBimodule l r) (n : ℕ) (f : (Fin n → A) → M)
    (a : Fin (n + 2) → A) :
    ∑ J ∈ Finset.range (n + 3), (-1 : ℤ) ^ J • face l r (n + 1) J
      (fun b => ∑ I ∈ Finset.range (n + 2), (-1 : ℤ) ^ I • face l r n I f b) a = 0 := by
  set F : ℕ → ℕ → M := fun x y => face l r (n + 1) x (face l r n y f) a
  simp only [face_sum, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have hsplit : ∀ I ∈ Finset.range (n + 2),
      ∑ J ∈ Finset.range (n + 3), ((-1 : ℤ) ^ J * (-1) ^ I) • F J I =
        ∑ J ∈ Finset.range (I + 1), ((-1 : ℤ) ^ (J + I)) • F J I -
          ∑ j ∈ Finset.Ico I (n + 2), ((-1 : ℤ) ^ (I + j)) • F I j := by
    intro I hI
    rw [Finset.mem_range] at hI
    rw [← Finset.sum_range_add_sum_Ico _ (show I + 1 ≤ n + 3 by omega), sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun J _ => by rw [pow_add]
    · rw [show n + 3 = n + 2 + 1 by rfl, ← Finset.sum_Ico_add']
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_Ico] at hj
      simp only [F]
      rw [face_face h hj.1 (by omega), ← neg_smul]
      congr 1
      rw [pow_add, pow_succ]
      ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, sub_eq_zero]
  exact Finset.sum_comm' fun y x => by
    simp only [Finset.mem_range, Finset.mem_Ico]; omega

end Faces

section Multilinear

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k A]
  {M : Type*} [AddCommGroup M] [Module k M]

theorem exists_contr_update {n c : ℕ} (hc : c < n) (a : Fin (n + 1) → A) (i : Fin (n + 1)) :
    ∃ (i' : Fin n) (φ : A →ₗ[k] A), ∀ x, contr c (Function.update a i x) =
      Function.update (contr c a) i' (φ x) := by
  obtain hi | rfl | hi | hi : (i : ℕ) < c ∨ (i : ℕ) = c ∨ (i : ℕ) = c + 1 ∨ c + 1 < i := by omega
  · refine ⟨⟨i, by omega⟩, LinearMap.id, fun x => funext fun m => ?_⟩
    simp only [contr, Function.update_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ,
      LinearMap.id_apply]
    split_ifs <;> first | omega | rfl
  · refine ⟨⟨i, hc⟩, LinearMap.mulRight k (a ⟨i + 1, by omega⟩), fun x => funext fun m => ?_⟩
    simp only [contr, Function.update_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ,
      LinearMap.mulRight_apply]
    split_ifs <;> first | omega | rfl | (congr 2; ext; simp only [Fin.val_succ]; omega)
  · refine ⟨⟨c, hc⟩, LinearMap.mulLeft k (a ⟨c, by omega⟩), fun x => funext fun m => ?_⟩
    simp only [contr, Function.update_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ,
      LinearMap.mulLeft_apply]
    split_ifs <;> first | omega | rfl | (congr 2; ext; simp only [Fin.val_castSucc]; omega)
  · refine ⟨⟨i - 1, by omega⟩, LinearMap.id, fun x => funext fun m => ?_⟩
    simp only [contr, Function.update_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ,
      LinearMap.id_apply]
    split_ifs <;> first | omega | rfl

/-- The contraction coface `f ↦ f(…, a_c a_{c+1}, …)` on multilinear cochains. -/
def contrFace {n : ℕ} (c : Fin n) :
    MultilinearMap k (fun _ : Fin n => A) M →ₗ[k]
      MultilinearMap k (fun _ : Fin (n + 1) => A) M where
  toFun f := MultilinearMap.mk' (fun a => f (contr c a))
    (fun a i x y => by
      obtain ⟨i', φ, hφ⟩ := exists_contr_update (k := k) c.isLt a i
      rw [hφ, hφ, hφ, map_add, f.map_update_add])
    (fun a i t x => by
      obtain ⟨i', φ, hφ⟩ := exists_contr_update (k := k) c.isLt a i
      rw [hφ, hφ, map_smul, f.map_update_smul])
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (l r : A →ₗ[k] M →ₗ[k] M)

/-- The left coface `f ↦ a₀ f(a₁, …)`. -/
def leftFace {n : ℕ} :
    MultilinearMap k (fun _ : Fin n => A) M →ₗ[k]
      MultilinearMap k (fun _ : Fin (n + 1) => A) M where
  toFun f := LinearMap.uncurryLeft (M := fun _ : Fin (n + 1) => A)
    { toFun := fun a => (l a).compMultilinearMap f
      map_add' := fun a b => by ext; simp
      map_smul' := fun c a => by ext; simp }
  map_add' f g := by ext; simp [LinearMap.uncurryLeft_apply]
  map_smul' c f := by ext; simp [LinearMap.uncurryLeft_apply]

/-- The right coface `f ↦ f(…, aₙ₋₁) aₙ`. -/
def rightFace {n : ℕ} :
    MultilinearMap k (fun _ : Fin n => A) M →ₗ[k]
      MultilinearMap k (fun _ : Fin (n + 1) => A) M where
  toFun f := MultilinearMap.uncurryRight (M := fun _ : Fin (n + 1) => A)
    (r.flip.compMultilinearMap f)
  map_add' f g := by ext; simp [MultilinearMap.uncurryRight_apply]
  map_smul' c f := by ext; simp [MultilinearMap.uncurryRight_apply]

/-- The Hochschild coboundary on `k`-multilinear cochains. -/
def hochschildMap (n : ℕ) :
    MultilinearMap k (fun _ : Fin n => A) M →ₗ[k] MultilinearMap k (fun _ : Fin (n + 1) => A) M :=
  leftFace l + ∑ i : Fin n, (-1 : ℤ) ^ (i.val + 1) • contrFace i +
    (-1 : ℤ) ^ (n + 1) • rightFace r

theorem hochschildMap_apply (n : ℕ) (f : MultilinearMap k (fun _ : Fin n => A) M)
    (a : Fin (n + 1) → A) :
    hochschildMap l r n f a = bimodCoboundary (fun a m => l a m) (fun a m => r a m) f a := by
  simp only [hochschildMap, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    MultilinearMap.add_apply, MultilinearMap.smul_apply, MultilinearMap.sum_apply]
  rfl

variable {l r}

theorem hochschildMap_hochschildMap (h : IsBimodule l r) (n : ℕ)
    (f : MultilinearMap k (fun _ : Fin n => A) M) :
    hochschildMap l r (n + 1) (hochschildMap l r n f) = 0 := by
  ext a
  have hf : ⇑(hochschildMap l r n f) = fun b =>
      ∑ I ∈ Finset.range (n + 2), (-1 : ℤ) ^ I • face l r n I f b :=
    funext fun b => (hochschildMap_apply l r n f b).trans (bimodCoboundary_eq l r n f b)
  rw [hochschildMap_apply, bimodCoboundary_eq, hf]
  exact sum_face_sum_face h n f a

end Multilinear

section GeneralChains

variable {R : Type} [CommRing R] {A : Type} [Ring A] [Algebra R A]
  {M : Type} [AddCommGroup M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M]
  [SMulCommClass A Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]

variable (R A M) in
/-- The right action `a ↦ (m ↦ m a)` as an `R`-bilinear map. -/
def rightAct : A →ₗ[R] M →ₗ[R] M :=
  LinearMap.mk₂ R (fun a m => MulOpposite.op a • m)
    (fun a a' m => by rw [MulOpposite.op_add, add_smul])
    (fun c a m => by rw [MulOpposite.op_smul, smul_assoc])
    (fun a m m' => smul_add _ m m')
    (fun c a m => by
      rw [← algebraMap_smul Aᵐᵒᵖ c m, ← algebraMap_smul Aᵐᵒᵖ c (MulOpposite.op a • m), smul_smul,
        smul_smul, Algebra.commutes])

variable (R A M) in
/-- The left action `a ↦ (m ↦ a m)` as an `R`-bilinear map. -/
def leftAct : A →ₗ[R] M →ₗ[R] M :=
  LinearMap.mk₂ R (fun a m => a • m)
    (fun a a' m => add_smul a a' m)
    (fun c a m => smul_assoc c a m)
    (fun a m m' => smul_add a m m')
    (fun c a m => by
      rw [← algebraMap_smul A c m, ← algebraMap_smul A c (a • m), smul_smul, smul_smul,
        Algebra.commutes])

variable (R A M) in
/-- The bimodule `Hom_R(M, W)`: `(a φ)(m) = φ(m a)`, `(φ a)(m) = φ(a m)`. -/
def homLeft (W : Type) [AddCommGroup W] [Module R W] :
    A →ₗ[R] (M →ₗ[R] W) →ₗ[R] (M →ₗ[R] W) :=
  (LinearMap.llcomp R M M W).flip.comp (rightAct R A M)

variable (R A M) in
/-- The right action of the bimodule `Hom_R(M, W)`. -/
def homRight (W : Type) [AddCommGroup W] [Module R W] :
    A →ₗ[R] (M →ₗ[R] W) →ₗ[R] (M →ₗ[R] W) :=
  (LinearMap.llcomp R M M W).flip.comp (leftAct R A M)

theorem isBimodule_hom (W : Type) [AddCommGroup W] [Module R W] :
    IsBimodule (homLeft R A M W) (homRight R A M W) where
  left_mul a b φ := LinearMap.ext fun m => by
    change φ (MulOpposite.op (a * b) • m) = φ (MulOpposite.op b • MulOpposite.op a • m)
    rw [MulOpposite.op_mul, mul_smul]
  right_mul a b φ := LinearMap.ext fun m => by
    change φ ((a * b) • m) = φ (a • b • m)
    rw [mul_smul]
  left_right a b φ := LinearMap.ext fun m => by
    change φ (b • MulOpposite.op a • m) = φ (MulOpposite.op a • b • m)
    rw [smul_comm]

variable (R A M) in
/-- The `n`-chain `m ⊗ a₁ ⊗ ⋯ ⊗ aₙ`, multilinear in `a` with values in `Hom_R(M, Cₙ)`. -/
noncomputable def chainOf (n : ℕ) :
    MultilinearMap R (fun _ : Fin n => A) (M →ₗ[R] Algebra.HochschildChains R A M n) :=
  (TensorProduct.mk R M _).flip.compMultilinearMap (PiTensorProduct.tprod R)

variable (R A M) in
/-- The boundary `C_{n+1}(A, M) → C_n(A, M)`, the Hochschild coboundary of `chainOf n` lifted
to the tensor product. -/
noncomputable def chainBoundary (n : ℕ) :
    Algebra.HochschildChains R A M (n + 1) →ₗ[R] Algebra.HochschildChains R A M n :=
  TensorProduct.lift (PiTensorProduct.lift
    (hochschildMap (homLeft R A M _) (homRight R A M _) n (chainOf R A M n))).flip

omit [SMulCommClass A Aᵐᵒᵖ M] in
theorem chainBoundary_tmul_apply {n : ℕ} (m : M) (a : Fin (n + 1) → A) :
    chainBoundary R A M n (m ⊗ₜ[R] PiTensorProduct.tprod R a) =
      hochschildMap (homLeft R A M _) (homRight R A M _) n (chainOf R A M n) a m := by
  simp [chainBoundary]

omit [SMulCommClass A Aᵐᵒᵖ M] in
theorem chainBoundary_tmul {n : ℕ} (m : M) (a : Fin (n + 1) → A) :
    chainBoundary R A M n (m ⊗ₜ[R] PiTensorProduct.tprod R a) =
      Algebra.hochschildChainBoundary R m a := by
  rw [chainBoundary_tmul_apply, hochschildMap_apply]
  simp only [bimodCoboundary, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.smul_apply]
  rfl

theorem chainBoundary_comp_tmul {n : ℕ} (m : M) (a : Fin (n + 2) → A) :
    chainBoundary R A M n (chainBoundary R A M (n + 1) (m ⊗ₜ[R] PiTensorProduct.tprod R a)) =
      0 := by
  have hB : (fun b => chainBoundary R A M n ∘ₗ chainOf R A M (n + 1) b) =
      ⇑(hochschildMap (homLeft R A M _) (homRight R A M _) n (chainOf R A M n)) :=
    funext fun b => LinearMap.ext fun m' => chainBoundary_tmul_apply m' b
  have hc : chainBoundary R A M n ∘ₗ hochschildMap (homLeft R A M _) (homRight R A M _) (n + 1)
      (chainOf R A M (n + 1)) a = bimodCoboundary
        (fun a φ => homLeft R A M _ a φ) (fun a φ => homRight R A M _ a φ)
        (fun b => chainBoundary R A M n ∘ₗ chainOf R A M (n + 1) b) a := by
    rw [hochschildMap_apply]
    refine LinearMap.ext fun m' => ?_
    simp only [bimodCoboundary, LinearMap.comp_apply, LinearMap.add_apply,
      LinearMap.sum_apply, LinearMap.smul_apply, map_add, map_sum, map_zsmul]
    rfl
  rw [chainBoundary_tmul_apply, ← LinearMap.comp_apply, hc, hB, ← hochschildMap_apply,
    hochschildMap_hochschildMap (isBimodule_hom _)]
  rfl

theorem chainBoundary_comp (n : ℕ) :
    chainBoundary R A M n ∘ₗ chainBoundary R A M (n + 1) = 0 := by
  refine TensorProduct.ext' fun m x => ?_
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c a =>
    simp only [TensorProduct.tmul_smul, LinearMap.comp_apply, map_smul, chainBoundary_comp_tmul,
      smul_zero, LinearMap.zero_apply]
  | add x y hx hy =>
    rw [TensorProduct.tmul_add, map_add, hx, hy]
    simp only [LinearMap.zero_apply, add_zero]

variable (R A M) in
/-- The chain complex `M ⊗ A^{⊗ n}` with differential `chainBoundary`. -/
noncomputable def chainComplexOf : ChainComplex (ModuleCat.{0} R) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of R (Algebra.HochschildChains R A M n))
    (fun n => ModuleCat.ofHom (chainBoundary R A M n))
    (fun n => ModuleCat.hom_ext (chainBoundary_comp n))

theorem chainComplexOf_d (n : ℕ) :
    (chainComplexOf R A M).d (n + 1) n = ModuleCat.ofHom (chainBoundary R A M n) :=
  ChainComplex.of_d (fun n => ModuleCat.of R (Algebra.HochschildChains R A M n))
    (fun n => ModuleCat.ofHom (chainBoundary R A M n)) n

variable (R A M) in
/-- The Hochschild complex `C_*(A, M)` of an `A`-bimodule `M`. -/
noncomputable def hochschildChainComplexOf : Algebra.HochschildChainComplex R A M where
  complex := chainComplexOf R A M
  iso n := Iso.refl _
  d_apply n m a := by
    rw [chainComplexOf_d]
    exact chainBoundary_tmul m a

theorem contr_zero_eq_tail {n : ℕ} (a : Fin (n + 1) → A) (h : a 0 = 1) :
    contr 0 a = Fin.tail a := funext fun j => by
  simp only [contr, Nat.not_lt_zero, if_false, Fin.tail]
  split_ifs with h0
  · rw [show j.castSucc = 0 from Fin.ext (by simp [h0]), h, one_mul]
  · rfl

theorem contr_eq_init {n c : ℕ} (hc : c + 1 = n) (a : Fin (n + 1) → A)
    (h : a (Fin.last n) = 1) : contr c a = Fin.init a := funext fun j => by
  simp only [contr, Fin.init]
  split_ifs with h1 h2
  · rfl
  · rw [show j.succ = Fin.last n from Fin.ext (by simp; omega), h, mul_one]
  · omega

theorem contr_eq_contr_succ {n c : ℕ} (a : Fin (n + 1) → A)
    (h : ∀ j : Fin (n + 1), (j : ℕ) = c + 1 → a j = 1) : contr c a = contr (c + 1) a :=
  funext fun j => by
    simp only [contr]
    split_ifs <;> first
      | rfl | omega
      | (rw [h j.succ (by simp; omega), mul_one])
      | (rw [h j.castSucc (by simp; omega), one_mul])

omit [Module A M] [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M] [IsScalarTower R A M]
  [IsScalarTower R Aᵐᵒᵖ M] in
theorem tmul_mem_degenerate {n : ℕ} (m : M) (b : Fin n → A) (j : Fin n) (hj : b j = 1) :
    m ⊗ₜ[R] PiTensorProduct.tprod R b ∈ Algebra.degenerateHochschildChains R A M n :=
  Submodule.subset_span ⟨m, b, ⟨j, hj⟩, rfl⟩

omit [SMulCommClass A Aᵐᵒᵖ M] in
theorem chainBoundary_tmul_eq_sum {n : ℕ} (m : M) (a : Fin (n + 1) → A) :
    chainBoundary R A M n (m ⊗ₜ[R] PiTensorProduct.tprod R a) =
      ∑ J ∈ Finset.range (n + 2), (-1 : ℤ) ^ J •
        face (homLeft R A M _) (homRight R A M _) n J (chainOf R A M n) a m := by
  rw [chainBoundary_tmul_apply, hochschildMap_apply, bimodCoboundary_eq]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply]

omit [SMulCommClass A Aᵐᵒᵖ M] in
theorem chainBoundary_tmul_mem {n : ℕ} (m : M) (a : Fin (n + 1) → A) (i : Fin (n + 1))
    (hi : a i = 1) :
    chainBoundary R A M n (m ⊗ₜ[R] PiTensorProduct.tprod R a) ∈
      Algebra.degenerateHochschildChains R A M n := by
  set e : ℕ → Algebra.HochschildChains R A M n := fun J =>
    face (homLeft R A M _) (homRight R A M _) n J (chainOf R A M n) a m with he
  have ha : ∀ j : Fin (n + 1), (j : ℕ) = i → a j = 1 := fun j hj => (Fin.ext hj) ▸ hi
  have fz : e 0 = (MulOpposite.op (a 0) • m) ⊗ₜ[R] PiTensorProduct.tprod R (Fin.tail a) := by
    simp only [he, face, ↓reduceIte]; rfl
  have fl : e (n + 1) = (a (Fin.last n) • m) ⊗ₜ[R] PiTensorProduct.tprod R (Fin.init a) := by
    simp only [he, face, Nat.add_one_ne_zero, ↓reduceIte]; rfl
  have fm : ∀ J, J ≠ 0 → J ≠ n + 1 → e J = m ⊗ₜ[R] PiTensorProduct.tprod R (contr (J - 1) a) := by
    intro J h0 h1
    simp only [he, face, h0, h1, ↓reduceIte]; rfl
  have hpair : e i = e (i + 1) := by
    rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | hpos
    · have ha0 : a 0 = 1 := ha 0 (by simp [h0])
      rw [h0, fz, ha0, MulOpposite.op_one, one_smul, zero_add]
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn
        rw [fl, show a (Fin.last 0) = 1 from ha0, one_smul,
          Subsingleton.elim (Fin.init a) (Fin.tail a)]
      · rw [fm 1 one_ne_zero (by omega), Nat.sub_self, contr_zero_eq_tail a ha0]
    · rw [fm i (by omega) (by omega)]
      rcases Nat.lt_or_ge (i : ℕ) n with hn | hn
      · rw [fm (i + 1) (by omega) (by omega), Nat.add_sub_cancel]
        obtain ⟨c, hc⟩ : ∃ c, (i : ℕ) = c + 1 := ⟨i - 1, by omega⟩
        rw [hc, Nat.add_sub_cancel]
        exact congrArg _ (congrArg _ (contr_eq_contr_succ a fun j hj => ha j (by omega)))
      · have hin : (i : ℕ) = n := by omega
        rw [hin, fl, ha (Fin.last n) (by simp [hin]), one_smul,
          contr_eq_init (by omega) a (ha (Fin.last n) (by simp [hin]))]
  have hrest : ∀ J ∈ Finset.range (n + 2), J ≠ i → J ≠ i + 1 →
      e J ∈ Algebra.degenerateHochschildChains R A M n := by
    intro J hJ hJi hJi1
    rw [Finset.mem_range] at hJ
    rcases Nat.eq_zero_or_pos J with h0 | hpos
    · subst h0
      rw [fz]
      exact tmul_mem_degenerate _ _ ⟨i - 1, by omega⟩ (ha _ (by simp; omega))
    · rcases Nat.lt_or_ge J (n + 1) with hJn | hJn
      · rw [fm J (by omega) (by omega)]
        rcases Nat.lt_or_ge (i : ℕ) (J - 1) with hl | hl
        · refine tmul_mem_degenerate _ _ ⟨i, by omega⟩ ?_
          simp only [contr, hl, ↓reduceIte]
          exact ha _ (by simp)
        · refine tmul_mem_degenerate _ _ ⟨i - 1, by omega⟩ ?_
          simp only [contr, show ¬(i : ℕ) - 1 < J - 1 by omega,
            show (i : ℕ) - 1 ≠ J - 1 by omega, ↓reduceIte]
          exact ha _ (by simp; omega)
      · obtain rfl : J = n + 1 := by omega
        rw [fl]
        exact tmul_mem_degenerate _ _ ⟨i, by omega⟩ (ha _ (by simp))
  rw [chainBoundary_tmul_eq_sum]
  have hi1 : (i : ℕ) ∈ Finset.range (n + 2) := Finset.mem_range.2 (by omega)
  have hi2 : (i : ℕ) + 1 ∈ (Finset.range (n + 2)).erase i :=
    Finset.mem_erase.2 ⟨by omega, Finset.mem_range.2 (by omega)⟩
  rw [← Finset.add_sum_erase _ _ hi1, ← Finset.add_sum_erase _ _ hi2, ← add_assoc]
  refine add_mem ?_ (Submodule.sum_mem _ fun J hJ => ?_)
  · change (-1 : ℤ) ^ (i : ℕ) • e i + (-1 : ℤ) ^ ((i : ℕ) + 1) • e (i + 1) ∈ _
    rw [hpair, pow_succ, mul_neg_one, neg_smul, add_neg_cancel]
    exact zero_mem _
  · simp only [Finset.mem_erase] at hJ
    exact zsmul_mem (hrest J hJ.2.2 hJ.2.1 hJ.1) _

omit [SMulCommClass A Aᵐᵒᵖ M] in
theorem degenerate_le_comap (n : ℕ) :
    Algebra.degenerateHochschildChains R A M (n + 1) ≤
      (Algebra.degenerateHochschildChains R A M n).comap (chainBoundary R A M n) := by
  rw [Algebra.degenerateHochschildChains, Submodule.span_le]
  rintro x ⟨m, a, ⟨i, hi⟩, rfl⟩
  exact chainBoundary_tmul_mem m a i hi

variable (R A M) in
/-- The degree-`n` normalised chains `C_n(A, M) / D_n`. -/
abbrev NormalisedChains (n : ℕ) : Type :=
  Algebra.HochschildChains R A M n ⧸ Algebra.degenerateHochschildChains R A M n

variable (R A M) in
/-- The boundary of `C̄_*(A, M)`, induced by `chainBoundary`. -/
noncomputable def normalisedBoundary (n : ℕ) :
    NormalisedChains R A M (n + 1) →ₗ[R] NormalisedChains R A M n :=
  Submodule.mapQ _ _ (chainBoundary R A M n) (degenerate_le_comap n)

theorem normalisedBoundary_comp (n : ℕ) :
    normalisedBoundary R A M n ∘ₗ normalisedBoundary R A M (n + 1) = 0 := by
  refine LinearMap.ext fun x => ?_
  induction x using Submodule.Quotient.induction_on with
  | H y =>
    have h := LinearMap.congr_fun (chainBoundary_comp (R := R) (A := A) (M := M) n) y
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h ⊢
    simp only [normalisedBoundary, Submodule.mapQ_apply, h, Submodule.Quotient.mk_zero]

variable (R A M) in
/-- The chain complex `C̄_*(A, M)`. -/
noncomputable def normalisedComplexOf : ChainComplex (ModuleCat.{0} R) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of R (NormalisedChains R A M n))
    (fun n => ModuleCat.ofHom (normalisedBoundary R A M n))
    (fun n => ModuleCat.hom_ext (normalisedBoundary_comp n))

theorem normalisedComplexOf_d (n : ℕ) :
    (normalisedComplexOf R A M).d (n + 1) n = ModuleCat.ofHom (normalisedBoundary R A M n) :=
  ChainComplex.of_d (fun n => ModuleCat.of R (NormalisedChains R A M n))
    (fun n => ModuleCat.ofHom (normalisedBoundary R A M n)) n

variable (R A M) in
/-- The normalised Hochschild complex `C̄_*(A, M)` of an `A`-bimodule `M`, the quotient of
`hochschildChainComplexOf` by the degenerate chains. -/
noncomputable def normalisedOf : (hochschildChainComplexOf R A M).Normalised where
  complex := normalisedComplexOf R A M
  π := ChainComplex.ofHom
    (fun n => ModuleCat.ofHom (Algebra.degenerateHochschildChains R A M n).mkQ)
    (fun n => by
      change ModuleCat.ofHom _ ≫ (normalisedComplexOf R A M).d (n + 1) n =
        (chainComplexOf R A M).d (n + 1) n ≫ ModuleCat.ofHom _
      rw [normalisedComplexOf_d, chainComplexOf_d]
      exact ModuleCat.hom_ext (LinearMap.ext fun x => rfl))
  π_surjective n := Submodule.mkQ_surjective _
  ker_π n := by
    change LinearMap.ker (Algebra.degenerateHochschildChains R A M n).mkQ = Submodule.comap
      (LinearMap.id : Algebra.HochschildChains R A M n →ₗ[R] _) _
    rw [Submodule.ker_mkQ, Submodule.comap_id]

end GeneralChains

section AlgCat

/-- The `R`-linear category with one object and morphisms `A`, composed by `f ≫ g = f g`. -/
structure AlgCat (R A : Type) : Type

variable {R : Type} [CommRing R] {A : Type} [Ring A] [Algebra R A]

instance : Unique (AlgCat R A) := ⟨⟨⟨⟩⟩, fun _ => rfl⟩

instance : Category.{0} (AlgCat R A) where
  Hom _ _ := A
  id _ := (1 : A)
  comp f g := ((f : A) * g : A)
  id_comp f := one_mul (f : A)
  comp_id f := mul_one (f : A)
  assoc f g h := mul_assoc (f : A) g h

instance : Preadditive (AlgCat R A) where
  homGroup _ _ := (inferInstance : AddCommGroup A)
  add_comp _ _ _ f f' g := add_mul (f : A) f' g
  comp_add _ _ _ f g g' := mul_add (f : A) g g'

instance : Linear R (AlgCat R A) where
  homModule _ _ := (inferInstance : Module R A)
  smul_comp _ _ _ r f g := smul_mul_assoc r (f : A) g
  comp_smul _ _ _ f r g := mul_smul_comm r (f : A) g

omit [CommRing R] [Algebra R A] in
theorem algCat_map_congr {n : ℕ} (X : ComposableArrows (AlgCat R A) n) {a b a' b' : Fin (n + 1)}
    (f : a ⟶ b) (g : a' ⟶ b') (ha : a = a') (hb : b = b') : (X.map f : A) = X.map g := by
  subst ha hb
  rw [Subsingleton.elim f g]

omit [CommRing R] [Algebra R A] in
theorem algCat_map_comp {n : ℕ} (X : ComposableArrows (AlgCat R A) n) {a b c : Fin (n + 1)}
    (f : a ⟶ b) (g : b ⟶ c) : (X.map (f ≫ g) : A) = (X.map f : A) * (X.map g : A) :=
  X.map_comp f g

omit [CommRing R] [Algebra R A] in
theorem algCat_map_eq_one {n : ℕ} (X : ComposableArrows (AlgCat R A) n) {a b : Fin (n + 1)}
    (f : a ⟶ b) (h : a = b) : (X.map f : A) = 1 := by
  subst h
  rw [Subsingleton.elim f (𝟙 a), X.map_id]
  rfl

/-- The arrows `(φ₁, …, φₙ)` of a composable string. -/
def algArrows {n : ℕ} (X : ComposableArrows (AlgCat R A) n) : Fin n → A :=
  fun j => X.map (homOfLE (Fin.castSucc_le_succ j))

omit [CommRing R] [Algebra R A] in
theorem algArrows_δ₀ {n : ℕ} (X : ComposableArrows (AlgCat R A) (n + 1)) :
    algArrows X.δ₀ = Fin.tail (algArrows X) :=
  funext fun _ => algCat_map_congr X _ _ (Fin.ext rfl) rfl

omit [CommRing R] [Algebra R A] in
theorem algArrows_δlast {n : ℕ} (X : ComposableArrows (AlgCat R A) (n + 1)) :
    algArrows X.δlast = Fin.init (algArrows X) :=
  funext fun _ => algCat_map_congr X _ _ rfl (Fin.ext rfl)

theorem val_succAbove {n : ℕ} (p : Fin (n + 1)) (x : Fin n) :
    (p.succAbove x : ℕ) = if (x : ℕ) < p then (x : ℕ) else (x : ℕ) + 1 := by
  unfold Fin.succAbove
  split_ifs with h h' h' <;> simp_all [Fin.lt_def]

omit [CommRing R] [Algebra R A] in
theorem algArrows_whisker {k : ℕ} (X : ComposableArrows (AlgCat R A) (k + 1)) (i : Fin k) :
    algArrows (X.whiskerLeft (Fin.succAboveOrderEmb i.succ.castSucc).monotone.functor) =
      Fin.contractNth i.castSucc (· * ·) (algArrows X) := by
  funext j
  simp only [Fin.contractNth, Fin.val_castSucc]
  split_ifs with h1 h2
  · exact algCat_map_congr X _ _ (Fin.ext (by simp [val_succAbove]; omega))
      (Fin.ext (by simp [val_succAbove]; omega))
  · have hA : Fin.succAboveOrderEmb i.succ.castSucc j.castSucc = j.castSucc.castSucc :=
      Fin.ext (by simp [val_succAbove]; omega)
    have hB : Fin.succAboveOrderEmb i.succ.castSucc j.succ = j.succ.succ :=
      Fin.ext (by simp [val_succAbove]; omega)
    change (X.map _ : A) = _
    exact (algCat_map_congr X _ (homOfLE (Fin.castSucc_le_succ j.castSucc) ≫
      homOfLE (Fin.castSucc_le_succ j.succ)) hA hB).trans (algCat_map_comp X _ _)
  · exact algCat_map_congr X _ _ (Fin.ext (by simp [val_succAbove]; omega))
      (Fin.ext (by simp [val_succAbove]; omega))

variable (R A) in
/-- `C^k(AlgCat R A) ≅ Hom_R(A^{⊗ k}, A)`: a cochain is its value at the one object. -/
def algCochainEquiv (k : ℕ) :
    MultilinearMap R (fun _ : Fin k => A) A ≃ₗ[R] HochschildCochain R (AlgCat R A) k where
  toFun f := fun _ => f
  invFun F := F default
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv F := funext fun Y => by
    obtain rfl := Subsingleton.elim Y default
    rfl

theorem algCochain_eval {k : ℕ} (F : HochschildCochain R (AlgCat R A) k)
    (X : ComposableArrows (AlgCat R A) k) : (F.eval X : A) = F default (algArrows X) := by
  obtain h := Subsingleton.elim X.obj default
  change (F X.obj (algArrows X) : A) = _
  rw [h]

variable (R A) in
theorem isBimodule_mul : IsBimodule (LinearMap.mul R A) (LinearMap.mul R A).flip where
  left_mul a b m := mul_assoc a b m
  right_mul a b m := (mul_assoc m a b).symm
  left_right a b m := (mul_assoc a m b).symm

variable (R A) in
/-- The Hochschild complex of `A` over itself: `k`-multilinear maps, `d = hochschildMap`. -/
def algCochainComplex : CochainComplex (ModuleCat.{0} R) ℕ :=
  CochainComplex.of (fun k => ModuleCat.of R (MultilinearMap R (fun _ : Fin k => A) A))
    (fun k => ModuleCat.ofHom (hochschildMap (LinearMap.mul R A) (LinearMap.mul R A).flip k))
    (fun k => ModuleCat.hom_ext (LinearMap.ext fun f =>
      hochschildMap_hochschildMap (isBimodule_mul R A) k f))

theorem algCochainComplex_d (k : ℕ) :
    (algCochainComplex R A).d k (k + 1) =
      ModuleCat.ofHom (hochschildMap (LinearMap.mul R A) (LinearMap.mul R A).flip k) :=
  CochainComplex.of_d (fun k => ModuleCat.of R (MultilinearMap R (fun _ : Fin k => A) A))
    (fun k => ModuleCat.ofHom (hochschildMap (LinearMap.mul R A) (LinearMap.mul R A).flip k)) k

theorem hochschildCoboundary_algCat {k : ℕ} (F : HochschildCochain R (AlgCat R A) k)
    (X : ComposableArrows (AlgCat R A) (k + 1)) :
    (CategoryTheory.Linear.hochschildCoboundary F X : A) =
      bimodCoboundary (fun a m => a * m) (fun a m => m * a) (F default)
        (algArrows X) := by
  have t1 : (X.map' 0 1 ≫ F.eval X.δ₀ : A) =
      algArrows X 0 * F default (Fin.tail (algArrows X)) := by
    change (X.map' 0 1 : A) * (F.eval X.δ₀ : A) = _
    rw [algCochain_eval, algArrows_δ₀]
    rfl
  have t2 : ∀ i : Fin k, (X.map (homOfLE (Fin.zero_le _)) ≫
      F.eval (X.whiskerLeft (Fin.succAboveOrderEmb i.succ.castSucc).monotone.functor) ≫
        X.map (homOfLE (Fin.le_last _)) : A) =
      F default (Fin.contractNth i.castSucc (· * ·) (algArrows X)) := by
    intro i
    change (X.map _ : A) * ((F.eval _ : A) * X.map _) = _
    rw [algCat_map_eq_one X _ (Fin.ext (by simp)),
      algCat_map_eq_one X _ (Fin.ext (by simp)), one_mul, mul_one,
      algCochain_eval, algArrows_whisker]
  have t3 : (F.eval X.δlast ≫ X.map' k (k + 1) : A) =
      F default (Fin.init (algArrows X)) * algArrows X (Fin.last k) := by
    change (F.eval X.δlast : A) * (X.map' k (k + 1) : A) = _
    rw [algCochain_eval, algArrows_δlast]
    rfl
  unfold CategoryTheory.Linear.hochschildCoboundary
  rw [t1, t3]
  simp only [t2]
  rfl

variable (R A) in
/-- The Hochschild cochain complex of the one-object category `AlgCat R A`. -/
def algHochschildCochainComplex : HochschildCochainComplex R (AlgCat R A) where
  complex := algCochainComplex R A
  iso k := (algCochainEquiv R A k).toModuleIso
  d_apply k F X := by
    rw [algCochainComplex_d]
    change (HochschildCochain.eval (algCochainEquiv R A (k + 1)
      (hochschildMap (LinearMap.mul R A) (LinearMap.mul R A).flip k (F default))) X : A) = _
    rw [algCochain_eval, hochschildCoboundary_algCat]
    exact hochschildMap_apply _ _ k (F default) (algArrows X)

end AlgCat

section AlgCyclic

open CategoryTheory.Linear

variable {R : Type} [CommRing R] {A : Type} [Ring A] [Algebra R A]

/-- The rotation `(b₀, …, bₘ) ↦ (bₘ, b₀, …, bₘ₋₁)`. -/
def rot {m : ℕ} (b : Fin (m + 1) → A) : Fin (m + 1) → A := fun i =>
  if h : (i : ℕ) = 0 then b (Fin.last m) else b ⟨i - 1, by omega⟩

theorem rot_zero {m : ℕ} (b : Fin (m + 1) → A) : rot b 0 = b (Fin.last m) := rfl

theorem rot_succ {m : ℕ} (b : Fin (m + 1) → A) (i : Fin m) : rot b i.succ = b i.castSucc := by
  simp only [rot, Fin.val_succ, Nat.add_one_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
  rfl

theorem rot_last {m : ℕ} (b : Fin (m + 2) → A) :
    rot b (Fin.last (m + 1)) = b (Fin.last m).castSucc := by
  rw [← Fin.succ_last, rot_succ]

theorem rot_of_pos {m : ℕ} (b : Fin (m + 1) → A) (i : Fin (m + 1)) (hi : (i : ℕ) ≠ 0) :
    rot b i = b ⟨i - 1, by omega⟩ := by
  simp only [rot, hi, ↓reduceDIte]

omit [Ring A] [Algebra R A] in
theorem rot_one (b : Fin 1 → A) : rot b = b := funext fun i => by
  obtain rfl : i = 0 := Fin.fin_one_eq_zero i
  rfl

variable (θ : A →ₗ[R] R)

/-- `ψ_f(b₀, …, bₘ) = θ(f(b₀, …, bₘ₋₁) bₘ)`. -/
def traceForm {m : ℕ} (f : MultilinearMap R (fun _ : Fin m => A) A) (b : Fin (m + 1) → A) : R :=
  θ (f (Fin.init b) * b (Fin.last m))

/-- Connes' cyclicity of an `m`-cochain: `ψ_f(bₘ, b₀, …, bₘ₋₁) = (-1)^m ψ_f(b₀, …, bₘ)`. -/
def IsCyclicAlg {m : ℕ} (f : MultilinearMap R (fun _ : Fin m => A) A) : Prop :=
  ∀ b : Fin (m + 1) → A, traceForm θ f (rot b) = (-1) ^ m * traceForm θ f b

theorem traceForm_add {m : ℕ} (f g : MultilinearMap R (fun _ : Fin m => A) A)
    (b : Fin (m + 1) → A) : traceForm θ (f + g) b = traceForm θ f b + traceForm θ g b := by
  simp [traceForm, add_mul]

theorem traceForm_smul {m : ℕ} (c : R) (f : MultilinearMap R (fun _ : Fin m => A) A)
    (b : Fin (m + 1) → A) : traceForm θ (c • f) b = c * traceForm θ f b := by
  simp [traceForm, smul_mul_assoc]

variable (R A) in
/-- The cyclic `m`-cochains of `A` for `θ`. -/
def cyclicAlgSubmodule (m : ℕ) : Submodule R (MultilinearMap R (fun _ : Fin m => A) A) where
  carrier := {f | IsCyclicAlg θ f}
  add_mem' {f g} hf hg b := by
    rw [traceForm_add, traceForm_add, hf b, hg b]
    ring
  zero_mem' b := by simp [traceForm]
  smul_mem' c f hf b := by
    rw [traceForm_smul, traceForm_smul, hf b]
    ring

/-- The terms of `ψ_{df}`: `E₀(b) = θ(f(b₁, …, bₘ) (bₘ₊₁ b₀))` and `Eⱼ(b) = ψ_f(contr (j-1) b)`. -/
def cycTerm {m : ℕ} (f : MultilinearMap R (fun _ : Fin m => A) A) (j : ℕ)
    (b : Fin (m + 2) → A) : R :=
  if j = 0 then θ (f (Fin.tail (Fin.init b)) * (b (Fin.last (m + 1)) * b 0))
  else traceForm θ f (contr (j - 1) b)

theorem traceForm_hochschildMap (hθ : ∀ x y : A, θ (x * y) = θ (y * x)) {m : ℕ}
    (f : MultilinearMap R (fun _ : Fin m => A) A) (b : Fin (m + 2) → A) :
    traceForm θ (hochschildMap (LinearMap.mul R A) (LinearMap.mul R A).flip m f) b =
      ∑ j ∈ Finset.range (m + 2), (-1 : R) ^ j * cycTerm θ f j b := by
  rw [traceForm, hochschildMap_apply, bimodCoboundary_eq, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [smul_mul_assoc, map_zsmul, zsmul_eq_mul]
  push_cast
  congr 1
  simp only [face, cycTerm]
  by_cases h0 : j = 0
  · simp only [h0, ↓reduceIte, LinearMap.mul_apply']
    rw [mul_assoc, hθ]
    simp only [mul_assoc]
    rfl
  · by_cases h1 : j = m + 1
    · simp only [h1, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, traceForm,
        init_contr_self, contr_last_self, LinearMap.flip_apply, LinearMap.mul_apply', mul_assoc]
      rfl
    · simp only [h0, h1, ↓reduceIte, traceForm, init_contr_of_lt (show j - 1 < m by omega),
        contr_last_of_lt (show j - 1 < m by omega)]

omit [Algebra R A] in
theorem tail_init_rot {m : ℕ} (c : Fin (m + 2) → A) :
    Fin.tail (Fin.init (rot c)) = Fin.init (Fin.init c) := funext fun i => by
  simp only [Fin.tail, Fin.init]
  rw [← Fin.succ_castSucc, rot_succ]

omit [Algebra R A] in
theorem contr_zero_rot {m : ℕ} (c : Fin (m + 2) → A) :
    contr 0 (rot c) = rot (fun i : Fin (m + 1) =>
      if h : (i : ℕ) < m then c ⟨i + 1, by omega⟩ else c (Fin.last (m + 1)) * c 0) := by
  funext i
  simp only [contr, rot, Fin.val_castSucc, Fin.val_succ, Fin.val_last]
  split_ifs <;> first | omega | contradiction | rfl | (congr 1; ext; simp <;> omega) |
    (congr 2 <;> (ext; simp <;> omega)) | skip
  all_goals (congr 1; congr 1; ext; simp only [Fin.val_zero]; omega)

omit [Algebra R A] in
theorem contr_rot {m i : ℕ} (hi0 : 0 < i) (him : i ≤ m) (c : Fin (m + 2) → A) :
    contr i (rot c) = rot (contr (i - 1) c) := by
  funext j
  simp only [contr, rot, Fin.val_castSucc, Fin.val_succ, Fin.val_last]
  split_ifs <;> first | omega | contradiction | rfl | (congr 1; ext; simp <;> omega) |
    (congr 2 <;> (ext; simp <;> omega))

/-- Connes: for a symmetric trace the Hochschild coboundary of a cyclic cochain is cyclic. -/
theorem isCyclicAlg_hochschildMap (hθ : ∀ x y : A, θ (x * y) = θ (y * x)) {m : ℕ}
    (f : MultilinearMap R (fun _ : Fin m => A) A) (hf : IsCyclicAlg θ f) :
    IsCyclicAlg θ (hochschildMap (LinearMap.mul R A) (LinearMap.mul R A).flip m f) := by
  intro c
  have h0 : cycTerm θ f 0 (rot c) = cycTerm θ f (m + 1) c := by
    simp only [cycTerm, ↓reduceIte, Nat.add_one_ne_zero, Nat.add_sub_cancel, traceForm,
      tail_init_rot, init_contr_self, contr_last_self, rot_last, rot_zero]
  have h1 : cycTerm θ f 1 (rot c) = (-1) ^ m * cycTerm θ f 0 c := by
    set d : Fin (m + 1) → A := fun i =>
      if h : (i : ℕ) < m then c ⟨i + 1, by omega⟩ else c (Fin.last (m + 1)) * c 0 with hd
    have hinit : Fin.init d = Fin.tail (Fin.init c) := funext fun i => by
      simp only [hd, Fin.init, Fin.tail, Fin.val_castSucc, i.isLt, ↓reduceDIte]
      rfl
    have hlast : d (Fin.last m) = c (Fin.last (m + 1)) * c 0 := by
      simp [hd]
    simp only [cycTerm, one_ne_zero, ↓reduceIte, Nat.sub_self, contr_zero_rot]
    rw [← hd, hf d, traceForm, hinit, hlast]
  have hs : ∀ j ∈ Finset.range (m + 1), (-1 : R) ^ (j + 1) * cycTerm θ f (j + 1) (rot c) =
      (-1) ^ (m + 1) * ((-1) ^ j * cycTerm θ f j c) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have key : cycTerm θ f (j + 1) (rot c) = (-1) ^ m * cycTerm θ f j c := by
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · exact h1
      · simp only [cycTerm, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hj0.ne',
          contr_rot hj0 (by omega : j ≤ m)]
        exact hf _
    rw [key]
    ring
  rw [traceForm_hochschildMap θ hθ, traceForm_hochschildMap θ hθ, Finset.sum_range_succ',
    Finset.sum_congr rfl hs, ← Finset.mul_sum, Finset.sum_range_succ _ (m + 1), h0]
  have hsq : ((-1 : R) ^ (m + 1)) * (-1) ^ (m + 1) = 1 := by
    rw [← mul_pow]
    simp
  linear_combination (-cycTerm θ f (m + 1) c) * hsq

/-- The trace family `Y ↦ θ` of the one-object category `AlgCat R A`. -/
def algTrace : ∀ Y : AlgCat R A, (Y ⟶ Y) →ₗ[R] R := fun _ => θ

omit [CommRing R] [Algebra R A] in
theorem algArrows_precomp {n : ℕ} (Y : ComposableArrows (AlgCat R A) n) {Z : AlgCat R A}
    (φ : Z ⟶ Y.left) : algArrows (Y.precomp φ) = Fin.cons (α := fun _ => A) φ (algArrows Y) := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · rw [Fin.cons_zero]
    rfl
  · rw [Fin.cons_succ]
    rfl

omit [CommRing R] [Algebra R A] in
theorem map'_eq_algArrows {k : ℕ} (X : ComposableArrows (AlgCat R A) (k + 1)) :
    (X.map' k (k + 1) : A) = algArrows X (Fin.last k) :=
  algCat_map_congr X _ _ (Fin.ext rfl) (Fin.ext rfl)

omit [Algebra R A] in
theorem init_rot_snoc {k : ℕ} (a : Fin (k + 1) → A) (x : A) :
    Fin.init (rot (Fin.snoc (α := fun _ => A) a x)) =
      Fin.cons (α := fun _ => A) x (Fin.init a) := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [Fin.init, Fin.castSucc_zero, rot_zero, Fin.snoc_last, Fin.cons_zero]
  · simp only [Fin.init, Fin.cons_succ]
    rw [← Fin.succ_castSucc, rot_succ, Fin.snoc_castSucc]

theorem algTrace_precomp {k : ℕ} (F : HochschildCochain R (AlgCat R A) (k + 1))
    (X : ComposableArrows (AlgCat R A) (k + 1)) (φ₀ : X.obj (Fin.last (k + 1)) ⟶ X.obj 0) :
    algTrace θ (X.obj (Fin.last (k + 1))) (F.eval (X.δlast.precomp φ₀) ≫ X.map' k (k + 1)) =
      traceForm θ (F default) (rot (Fin.snoc (α := fun _ => A) (algArrows X) φ₀)) := by
  change θ ((F.eval (X.δlast.precomp φ₀) : A) * (X.map' k (k + 1) : A)) = _
  rw [algCochain_eval, algArrows_precomp, algArrows_δlast, map'_eq_algArrows, traceForm,
    init_rot_snoc, rot_last, Fin.snoc_castSucc]

theorem algTrace_comp {k : ℕ} (F : HochschildCochain R (AlgCat R A) (k + 1))
    (X : ComposableArrows (AlgCat R A) (k + 1)) (φ₀ : X.obj (Fin.last (k + 1)) ⟶ X.obj 0) :
    algTrace θ (X.obj 0) (F.eval X ≫ φ₀) =
      traceForm θ (F default) (Fin.snoc (α := fun _ => A) (algArrows X) φ₀) := by
  change θ ((F.eval X : A) * (φ₀ : A)) = _
  rw [algCochain_eval, traceForm, Fin.init_snoc, Fin.snoc_last]

/-- A cochain of `AlgCat R A` is cyclic for `algTrace θ` iff its value on `A` is Connes-cyclic. -/
theorem isCyclicHochschildCochain_algCat_iff {k : ℕ} (F : HochschildCochain R (AlgCat R A) k) :
    IsCyclicHochschildCochain (algTrace θ) F ↔ IsCyclicAlg θ (F default) := by
  cases k with
  | zero =>
    refine iff_of_true trivial fun b => ?_
    rw [rot_one, pow_zero, one_mul]
  | succ k =>
    change IsCyclicCochain (algTrace θ) F.eval ↔ _
    constructor
    · intro h b
      let X : ComposableArrows (AlgCat R A) (k + 1) :=
        ComposableArrows.mkOfObjOfMapSucc (fun _ => (default : AlgCat R A))
          (fun i => (Fin.init b i : A))
      have hX : algArrows X = Fin.init b := funext fun i =>
        (algCat_map_congr X _ _ (Fin.ext rfl) (Fin.ext rfl)).trans
          (ComposableArrows.mkOfObjOfMapSucc_map_succ _ _ i.val i.isLt)
      have := h X (b (Fin.last (k + 1)))
      rwa [algTrace_precomp, algTrace_comp, hX, Fin.snoc_init_self] at this
    · intro h X φ₀
      rw [algTrace_precomp, algTrace_comp]
      exact h _

variable (R A) in
/-- The cyclic cochain complex of `A` for a symmetric trace `θ`: the cyclic cochains, `d` the
Hochschild coboundary. -/
def algCyclicComplex (hθ : ∀ x y : A, θ (x * y) = θ (y * x)) :
    CochainComplex (ModuleCat.{0} R) ℕ :=
  CochainComplex.of (fun k => ModuleCat.of R (cyclicAlgSubmodule R A θ k))
    (fun k => ModuleCat.ofHom
      ((hochschildMap (LinearMap.mul R A) (LinearMap.mul R A).flip k).restrict
        fun f hf => isCyclicAlg_hochschildMap θ hθ f hf))
    (fun k => ModuleCat.hom_ext (LinearMap.ext fun f => Subtype.ext
      (hochschildMap_hochschildMap (isBimodule_mul R A) k f.1)))

theorem algCyclicComplex_d (hθ : ∀ x y : A, θ (x * y) = θ (y * x)) (k : ℕ) :
    (algCyclicComplex R A θ hθ).d k (k + 1) = ModuleCat.ofHom
      ((hochschildMap (LinearMap.mul R A) (LinearMap.mul R A).flip k).restrict
        fun f hf => isCyclicAlg_hochschildMap θ hθ f hf) :=
  CochainComplex.of_d (fun k => ModuleCat.of R (cyclicAlgSubmodule R A θ k))
    (fun k => ModuleCat.ofHom
      ((hochschildMap (LinearMap.mul R A) (LinearMap.mul R A).flip k).restrict
        fun f hf => isCyclicAlg_hochschildMap θ hθ f hf)) k

variable (R A) in
/-- The cyclic subcomplex of `C^*(AlgCat R A)` for a symmetric nondegenerate trace `θ`. -/
def algCyclicSubcomplex (hθ : ∀ x y : A, θ (x * y) = θ (y * x))
    (hnd : ∀ x : A, (∀ y : A, θ (x * y) = 0) → x = 0) :
    (algHochschildCochainComplex R A).CyclicSubcomplex (algTrace θ) where
  trace_comp_comm f g := hθ f g
  nondegenerate f hf := hnd f hf
  complex := algCyclicComplex R A θ hθ
  ι := CochainComplex.ofHom (fun k => ModuleCat.ofHom (cyclicAlgSubmodule R A θ k).subtype)
    (fun k => by
      rw [show (algHochschildCochainComplex R A).complex.d k (k + 1) = _ from
          algCochainComplex_d k,
        algCyclicComplex_d θ hθ k]
      rfl)
  ι_injective _ := Subtype.val_injective
  mem_range_ι k x := by
    change x ∈ LinearMap.range (cyclicAlgSubmodule R A θ k).subtype ↔ _
    rw [Submodule.range_subtype]
    exact (isCyclicHochschildCochain_algCat_iff θ (algCochainEquiv R A k x)).symm

end AlgCyclic

/-- The algebra `M₂(ℚ)` of `2 × 2` rational matrices, non-commutative. -/
abbrev Mat2 : Type := Matrix (Fin 2) (Fin 2) ℚ

/-- The Hochschild complex `C_*(M₂(ℚ), M₂(ℚ))` (Costello §7.4, eq. 7.4.1, with `K = ℚ` and
`A = M = M₂(ℚ)`): `C_n = M₂(ℚ) ⊗ M₂(ℚ)^{⊗ n}` with the boundary of eq. 7.4.1, so
`d₁(m ⊗ a) = m a - a m`, nonzero at `m = E₁₂`, `a = E₂₁`. -/
noncomputable def hochschildChainComplexMat : Algebra.HochschildChainComplex ℚ Mat2 Mat2 :=
  hochschildChainComplexOf ℚ Mat2 Mat2

/-- The normalised Hochschild complex `C̄_*(M₂(ℚ), M₂(ℚ))` (Costello §7.4): the quotient of
`hochschildChainComplexMat` by the span of the chains `m ⊗ a₁ ⊗ ⋯ ⊗ aₙ` with some `aᵢ = 1`. -/
noncomputable def hochschildNormalisedMat :
    Algebra.HochschildChainComplex.Quotient hochschildChainComplexMat
      (Algebra.degenerateHochschildChains ℚ Mat2 Mat2) :=
  normalisedOf ℚ Mat2 Mat2

/-- The Hochschild cochain complex (Moore–Segal §3.3, eq. (3.14)-(3.15)) of the one-object
`ℚ`-linear category with morphisms `M₂(ℚ)` (the source's single-object case; its endomorphism
algebra under `∘` is `M₂(ℚ)ᵐᵒᵖ ≅ M₂(ℚ)` by transposition): `C^k` is the `k`-multilinear maps
`M₂(ℚ)^k → M₂(ℚ)`, and `d⁰ e = (φ ↦ φ e - e φ)` is nonzero. -/
noncomputable def hochschildCochainComplexMat :
    CategoryTheory.Linear.HochschildCochainComplex ℚ (AlgCat ℚ Mat2) :=
  algHochschildCochainComplex ℚ Mat2

/-- The matrix trace `tr : M₂(ℚ) → ℚ`: symmetric, `tr(x y) = tr(y x)`, and nondegenerate. -/
noncomputable def traceMat2 : Mat2 →ₗ[ℚ] ℚ := Matrix.traceLinearMap (Fin 2) ℚ ℚ

/-- The cyclic subcomplex (Moore–Segal §3.3, p. 31, eq. 3.16) of the Hochschild cochains of the
one-object `ℚ`-linear category with morphisms `M₂(ℚ)`, for the Frobenius trace `θ = tr`: the
cochains `f` with `tr(f(bₘ, b₀, …) bₘ₋₁) = (-1)^m tr(f(b₀, …, bₘ₋₁) bₘ)`, closed under `d` by
Connes' argument (`isCyclicAlg_hochschildMap`). -/
noncomputable def cyclicSubcomplexMat :
    CategoryTheory.Linear.HochschildCochainComplex.CyclicSubcomplex (algTrace traceMat2)
      hochschildCochainComplexMat :=
  algCyclicSubcomplex ℚ Mat2 traceMat2 (fun x y => Matrix.trace_mul_comm x y)
    (fun x hx => Matrix.ext_iff_trace_mul_right.2 fun y => by simpa [traceMat2] using hx y)

end QT.Witnesses.RingTheory.Hochschild.Basic
