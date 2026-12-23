import Canon.AlgebraicGeometry.RanSpace.Unital.Structure
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.Localization.Away.AdjoinRoot

noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Prestack

namespace RT.Witnesses.AlgebraicGeometry.RanSpace.Unital.Structure

universe u

open scoped LaurentSeries TensorProduct

namespace LineModel

section Generic

variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A] {c : CurveCoordinate k A}

theorem deriv_one (T : DAlgCat c) : T.deriv 1 = 0 := by
  have := T.deriv_mul 1 1
  rw [one_mul, one_mul] at this
  linear_combination -this

/-- If `a b = 1` then `∇b = −b² ∇a`. -/
theorem deriv_of_mul_eq_one (T : DAlgCat c) {a b : T.ring} (h : a * b = 1) :
    T.deriv b = -(b * b * T.deriv a) := by
  have h1 := T.deriv_mul a b
  rw [h, deriv_one] at h1
  linear_combination -b * h1 - T.deriv b * h

/-- A bijective map of `D_X`-algebras is an isomorphism. -/
noncomputable def isoOfBijective {S T : DAlgCat c} (f : S ⟶ T)
    (hf : Function.Bijective f.toRingHom) : S ≅ T where
  hom := f
  inv :=
    { toRingHom := (RingEquiv.ofBijective f.toRingHom hf).symm.toRingHom
      comp_structureMap := RingHom.ext fun a => by
        apply (RingEquiv.ofBijective f.toRingHom hf).injective
        change f.toRingHom ((RingEquiv.ofBijective f.toRingHom hf).symm _) = _
        rw [← RingEquiv.ofBijective_apply f.toRingHom hf, RingEquiv.apply_symm_apply,
          RingEquiv.ofBijective_apply, ← RingHom.comp_apply, f.comp_structureMap]
      map_deriv := fun t => by
        apply (RingEquiv.ofBijective f.toRingHom hf).injective
        change f.toRingHom ((RingEquiv.ofBijective f.toRingHom hf).symm _) =
          f.toRingHom (S.deriv ((RingEquiv.ofBijective f.toRingHom hf).symm t))
        rw [f.map_deriv, ← RingEquiv.ofBijective_apply f.toRingHom hf,
          RingEquiv.apply_symm_apply]
        exact congrArg T.deriv ((RingEquiv.ofBijective f.toRingHom hf).apply_symm_apply t).symm }
  hom_inv_id := DAlgCat.Hom.ext <| RingHom.ext fun s =>
    (RingEquiv.ofBijective f.toRingHom hf).symm_apply_apply s
  inv_hom_id := DAlgCat.Hom.ext <| RingHom.ext fun t =>
    (RingEquiv.ofBijective f.toRingHom hf).apply_symm_apply t

section Completion

variable {B B' : Type u} [CommRing B] [CommRing B'] (I : Ideal B) (I' : Ideal B')

/-- A representative of the `n`-th component of a point of the `I`-adic completion. -/
noncomputable def lft (x : AdicCompletion I B) (n : ℕ) : B := (x.val n).out

theorem evalₐ_eq_of_val {x : AdicCompletion I B} {n : ℕ} {b : B}
    (h : x.val n = Submodule.Quotient.mk b) :
    AdicCompletion.evalₐ I n x = Ideal.Quotient.mk (I ^ n) b := by
  rw [← AdicCompletion.factor_eval_eq_evalₐ I x (n := n) (by simp)]
  change Submodule.factor _ (x.val n) = _
  rw [h]
  rfl

theorem evalₐ_eq_mk_lft (x : AdicCompletion I B) {m n : ℕ} (h : m ≤ n) :
    AdicCompletion.evalₐ I m x = Ideal.Quotient.mk (I ^ m) (lft I x n) := by
  refine evalₐ_eq_of_val I ?_
  rw [← x.prop h]
  conv_lhs => rw [← Submodule.Quotient.mk_out (x.val n)]
  rfl

theorem evalₐ_mono {x : AdicCompletion I B} {m n : ℕ} (h : m ≤ n) {b : B}
    (hb : AdicCompletion.evalₐ I n x = Ideal.Quotient.mk (I ^ n) b) :
    AdicCompletion.evalₐ I m x = Ideal.Quotient.mk (I ^ m) b := by
  rw [evalₐ_eq_mk_lft I x le_rfl, Ideal.Quotient.eq] at hb
  rw [evalₐ_eq_mk_lft I x h, Ideal.Quotient.eq]
  exact Ideal.pow_le_pow_right h hb

/-- The point of the completion given by an `I`-adic Cauchy sequence. -/
noncomputable def ofSeq (f : ℕ → B) (hf : ∀ m n, m ≤ n → f n - f m ∈ I ^ m) :
    AdicCompletion I B :=
  AdicCompletion.mk I B ⟨f, fun {m n} h => by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← neg_sub]
    exact neg_mem (hf m n h)⟩

theorem evalₐ_ofSeq (f : ℕ → B) (hf : ∀ m n, m ≤ n → f n - f m ∈ I ^ m) (n : ℕ) :
    AdicCompletion.evalₐ I n (ofSeq I f hf) = Ideal.Quotient.mk (I ^ n) (f n) :=
  AdicCompletion.evalₐ_mk I n _

theorem evalₐ_algebraMap (n : ℕ) (b : B) :
    AdicCompletion.evalₐ I n (algebraMap B (AdicCompletion I B) b) =
      Ideal.Quotient.mk (I ^ n) b := by
  rw [AdicCompletion.algebraMap_apply, AdicCompletion.evalₐ_of]
  rfl

section Deriv

variable (D : B →+ B) (hD : ∀ a b, D (a * b) = a * D b + b * D a)

include hD in
theorem deriv_mem_pow (n : ℕ) : ∀ b : B, b ∈ I ^ (n + 1) → D b ∈ I ^ n := by
  induction n with
  | zero => intro b _; rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
  | succ n ih =>
    intro b hb
    rw [pow_succ] at hb
    refine Submodule.mul_induction_on hb (fun a ha c hc => ?_) (fun a b ha hb => ?_)
    · rw [hD]
      refine add_mem (Ideal.mul_mem_right _ _ ha) ?_
      rw [pow_succ']
      exact Ideal.mul_mem_mul hc (ih a ha)
    · rw [map_add]; exact add_mem ha hb

include hD in
theorem deriv_sub_mem {n : ℕ} {a b : B} (h : a - b ∈ I ^ (n + 1)) : D a - D b ∈ I ^ n := by
  rw [← map_sub]
  exact deriv_mem_pow I D hD n _ h

/-- The connection on the completion: `(∇x)_n = ∇(x_{n+1})` modulo `I^n`. -/
noncomputable def cDerivFun (x : AdicCompletion I B) : AdicCompletion I B :=
  ofSeq I (fun n => D (lft I x (n + 1))) fun m n h => by
    refine deriv_sub_mem I D hD ?_
    rw [← Ideal.Quotient.eq, ← evalₐ_eq_mk_lft I x (by omega), evalₐ_eq_mk_lft I x le_rfl]

theorem evalₐ_cDerivFun {x : AdicCompletion I B} {n : ℕ} {b : B}
    (hb : AdicCompletion.evalₐ I (n + 1) x = Ideal.Quotient.mk (I ^ (n + 1)) b) :
    AdicCompletion.evalₐ I n (cDerivFun I D hD x) = Ideal.Quotient.mk (I ^ n) (D b) := by
  refine (evalₐ_ofSeq I _ _ n).trans ?_
  rw [Ideal.Quotient.eq]
  refine deriv_sub_mem I D hD ?_
  rw [← Ideal.Quotient.eq, ← hb, evalₐ_eq_mk_lft I x le_rfl]

theorem evalₐ_lft (x : AdicCompletion I B) (n : ℕ) :
    AdicCompletion.evalₐ I n x = Ideal.Quotient.mk (I ^ n) (lft I x n) :=
  evalₐ_eq_mk_lft I x le_rfl

/-- The connection on the completion as an additive map. -/
noncomputable def cDeriv : AdicCompletion I B →+ AdicCompletion I B where
  toFun := cDerivFun I D hD
  map_zero' := AdicCompletion.ext_evalₐ fun n => by
    rw [evalₐ_cDerivFun I D hD (b := 0) (by rw [map_zero, map_zero]), map_zero, map_zero,
      map_zero]
  map_add' x y := AdicCompletion.ext_evalₐ fun n => by
    rw [evalₐ_cDerivFun I D hD (b := lft I x (n + 1) + lft I y (n + 1))
      (by rw [map_add, map_add, evalₐ_lft, evalₐ_lft]), map_add, map_add, map_add,
      evalₐ_cDerivFun I D hD (evalₐ_lft I x (n + 1)),
      evalₐ_cDerivFun I D hD (evalₐ_lft I y (n + 1))]

theorem evalₐ_cDeriv {x : AdicCompletion I B} {n : ℕ} {b : B}
    (hb : AdicCompletion.evalₐ I (n + 1) x = Ideal.Quotient.mk (I ^ (n + 1)) b) :
    AdicCompletion.evalₐ I n (cDeriv I D hD x) = Ideal.Quotient.mk (I ^ n) (D b) :=
  evalₐ_cDerivFun I D hD hb

theorem cDeriv_mul (x y : AdicCompletion I B) :
    cDeriv I D hD (x * y) = x * cDeriv I D hD y + y * cDeriv I D hD x :=
  AdicCompletion.ext_evalₐ fun n => by
    rw [evalₐ_cDeriv I D hD (b := lft I x (n + 1) * lft I y (n + 1))
      (by rw [map_mul, map_mul, evalₐ_lft, evalₐ_lft]), hD, map_add, map_add, map_mul, map_mul,
      map_mul, map_mul, evalₐ_cDeriv I D hD (evalₐ_lft I x (n + 1)),
      evalₐ_cDeriv I D hD (evalₐ_lft I y (n + 1)), evalₐ_eq_mk_lft I x (Nat.le_succ n),
      evalₐ_eq_mk_lft I y (Nat.le_succ n)]

theorem cDeriv_algebraMap (b : B) :
    cDeriv I D hD (algebraMap B (AdicCompletion I B) b) =
      algebraMap B (AdicCompletion I B) (D b) :=
  AdicCompletion.ext_evalₐ fun n => by
    rw [evalₐ_cDeriv I D hD (evalₐ_algebraMap I (n + 1) b), evalₐ_algebraMap]

end Deriv

section Map

variable {I I'} (φ : B →+* B') (hφ : I.map φ ≤ I')

include hφ in
theorem map_mem_pow {m : ℕ} {b : B} (hb : b ∈ I ^ m) : φ b ∈ I' ^ m := by
  have h := Ideal.mem_map_of_mem φ hb
  rw [Ideal.map_pow] at h
  exact Ideal.pow_right_mono hφ m h

/-- The map of completions induced by `φ` with `φ(I) ⊆ I'`. -/
noncomputable def cMapFun (x : AdicCompletion I B) : AdicCompletion I' B' :=
  ofSeq I' (fun n => φ (lft I x n)) fun m n h => by
    rw [← map_sub]
    refine map_mem_pow φ hφ ?_
    rw [← Ideal.Quotient.eq, ← evalₐ_eq_mk_lft I x h, evalₐ_lft]

theorem evalₐ_cMapFun {x : AdicCompletion I B} {n : ℕ} {b : B}
    (hb : AdicCompletion.evalₐ I n x = Ideal.Quotient.mk (I ^ n) b) :
    AdicCompletion.evalₐ I' n (cMapFun φ hφ x) = Ideal.Quotient.mk (I' ^ n) (φ b) := by
  refine (evalₐ_ofSeq I' _ _ n).trans ?_
  rw [Ideal.Quotient.eq, ← map_sub]
  refine map_mem_pow φ hφ ?_
  rw [← Ideal.Quotient.eq, ← hb, evalₐ_lft]

/-- The map of completions as a ring map. -/
noncomputable def cMap : AdicCompletion I B →+* AdicCompletion I' B' where
  toFun := cMapFun φ hφ
  map_one' := AdicCompletion.ext_evalₐ fun n => by
    rw [evalₐ_cMapFun φ hφ (b := 1) (by rw [map_one, map_one]), map_one, map_one, map_one]
  map_mul' x y := AdicCompletion.ext_evalₐ fun n => by
    rw [evalₐ_cMapFun φ hφ (b := lft I x n * lft I y n)
      (by rw [map_mul, map_mul, evalₐ_lft, evalₐ_lft]), map_mul, map_mul, map_mul,
      evalₐ_cMapFun φ hφ (evalₐ_lft I x n), evalₐ_cMapFun φ hφ (evalₐ_lft I y n)]
  map_zero' := AdicCompletion.ext_evalₐ fun n => by
    rw [evalₐ_cMapFun φ hφ (b := 0) (by rw [map_zero, map_zero]), map_zero, map_zero, map_zero]
  map_add' x y := AdicCompletion.ext_evalₐ fun n => by
    rw [evalₐ_cMapFun φ hφ (b := lft I x n + lft I y n)
      (by rw [map_add, map_add, evalₐ_lft, evalₐ_lft]), map_add, map_add, map_add,
      evalₐ_cMapFun φ hφ (evalₐ_lft I x n), evalₐ_cMapFun φ hφ (evalₐ_lft I y n)]

theorem evalₐ_cMap {x : AdicCompletion I B} {n : ℕ} {b : B}
    (hb : AdicCompletion.evalₐ I n x = Ideal.Quotient.mk (I ^ n) b) :
    AdicCompletion.evalₐ I' n (cMap φ hφ x) = Ideal.Quotient.mk (I' ^ n) (φ b) :=
  evalₐ_cMapFun φ hφ hb

theorem cMap_algebraMap (b : B) :
    cMap φ hφ (algebraMap B (AdicCompletion I B) b) = algebraMap B' (AdicCompletion I' B') (φ b) :=
  AdicCompletion.ext_evalₐ fun n => by
    rw [evalₐ_cMap φ hφ (evalₐ_algebraMap I n b), evalₐ_algebraMap]

end Map

end Completion

/-- The formal completion of `Spec B` along `V(I)`: the `I`-adic completion with the induced
connection. -/
noncomputable def completion (T : DAlgCat c) (I : Ideal T.ring) : DAlgCat c where
  ring := CommRingCat.of (AdicCompletion I T.ring)
  structureMap := (algebraMap T.ring (AdicCompletion I T.ring)).comp T.structureMap
  deriv := cDeriv I T.deriv T.deriv_mul
  deriv_mul := cDeriv_mul I T.deriv T.deriv_mul
  deriv_structureMap a := by
    rw [RingHom.comp_apply, RingHom.comp_apply, cDeriv_algebraMap, T.deriv_structureMap]

/-- Restriction along the formal completion `Spf B^ → Spec B`. -/
noncomputable def toCompletion (T : DAlgCat c) (I : Ideal T.ring) : T ⟶ completion T I where
  toRingHom := algebraMap T.ring (AdicCompletion I T.ring)
  comp_structureMap := rfl
  map_deriv s := (cDeriv_algebraMap I T.deriv T.deriv_mul s).symm

/-- The map of formal completions induced by a horizontal `f` with `f(I) ⊆ I'`. -/
noncomputable def completionMap {T T' : DAlgCat c} (f : T ⟶ T') {I : Ideal T.ring}
    {I' : Ideal T'.ring} (h : I.map f.toRingHom ≤ I') : completion T I ⟶ completion T' I' where
  toRingHom := cMap f.toRingHom h
  comp_structureMap := RingHom.ext fun a => by
    change cMap f.toRingHom h (algebraMap _ _ (T.structureMap a)) = _
    rw [cMap_algebraMap]
    change algebraMap _ _ (f.toRingHom (T.structureMap a)) = algebraMap _ _ (T'.structureMap a)
    rw [← RingHom.comp_apply f.toRingHom, f.comp_structureMap]
  map_deriv x := AdicCompletion.ext_evalₐ fun n => by
    change AdicCompletion.evalₐ I' n (cMap f.toRingHom h (cDeriv I T.deriv T.deriv_mul x)) =
      AdicCompletion.evalₐ I' n (cDeriv I' T'.deriv T'.deriv_mul (cMap f.toRingHom h x))
    rw [evalₐ_cMap f.toRingHom h (evalₐ_cDeriv I T.deriv T.deriv_mul (evalₐ_lft I x (n + 1))),
      evalₐ_cDeriv I' T'.deriv T'.deriv_mul (evalₐ_cMap f.toRingHom h (evalₐ_lft I x (n + 1))),
      f.map_deriv]

theorem toCompletion_completionMap {T T' : DAlgCat c} (f : T ⟶ T') {I : Ideal T.ring}
    {I' : Ideal T'.ring} (h : I.map f.toRingHom ≤ I') :
    toCompletion T I ≫ completionMap f h = f ≫ toCompletion T' I' :=
  DAlgCat.Hom.ext <| RingHom.ext fun b => cMap_algebraMap f.toRingHom h b

section Invert

open Polynomial

variable {B : Type u} [CommRing B]

/-- Coefficientwise `D` on `B[v]`. -/
noncomputable def polyMap (D : B →+ B) : B[X] →+ B[X] where
  toFun p := ⟨⟨Finsupp.mapRange D D.map_zero p.toFinsupp.coeff⟩⟩
  map_zero' := by ext n; exact D.map_zero
  map_add' p q := by ext n; exact D.map_add _ _

theorem coeff_polyMap (D : B →+ B) (p : B[X]) (n : ℕ) : (polyMap D p).coeff n = D (p.coeff n) :=
  rfl

theorem polyMap_mul (D : B →+ B) (hD : ∀ a b, D (a * b) = a * D b + b * D a) (p q : B[X]) :
    polyMap D (p * q) = p * polyMap D q + q * polyMap D p := by
  ext n
  rw [coeff_polyMap, coeff_add, mul_comm q, coeff_mul, coeff_mul, coeff_mul, map_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ij _ => ?_
  rw [hD, coeff_polyMap, coeff_polyMap]
  ring

theorem polyMap_C (D : B →+ B) (b : B) : polyMap D (C b) = C (D b) := by
  ext n
  rw [coeff_polyMap, coeff_C, coeff_C]
  split_ifs <;> simp

theorem polyMap_X (D : B →+ B) (hD : D 1 = 0) : polyMap D X = 0 := by
  ext n
  rw [coeff_polyMap, coeff_X, coeff_zero]
  split_ifs <;> simp [hD]

/-- The connection on `B[v]`: `∇_B` on coefficients and `∇v = h`. -/
noncomputable def polyDeriv (D : B →+ B) (h : B[X]) : B[X] →+ B[X] :=
  polyMap D + (AddMonoidHom.mulLeft h).comp derivative.toAddMonoidHom

theorem polyDeriv_apply (D : B →+ B) (h p : B[X]) :
    polyDeriv D h p = polyMap D p + h * derivative p := rfl

theorem polyDeriv_mul (D : B →+ B) (hD : ∀ a b, D (a * b) = a * D b + b * D a) (h p q : B[X]) :
    polyDeriv D h (p * q) = p * polyDeriv D h q + q * polyDeriv D h p := by
  rw [polyDeriv_apply, polyDeriv_apply, polyDeriv_apply, polyMap_mul D hD, derivative_mul]
  ring

theorem polyDeriv_C (D : B →+ B) (h : B[X]) (b : B) : polyDeriv D h (C b) = C (D b) := by
  rw [polyDeriv_apply, polyMap_C, derivative_C, mul_zero, add_zero]

theorem polyDeriv_X (D : B →+ B) (hD : D 1 = 0) (h : B[X]) : polyDeriv D h X = h := by
  rw [polyDeriv_apply, polyMap_X D hD, derivative_X, mul_one, zero_add]

/-- A ring map out of `B[v]` intertwining the connections on `C b` and on `v` intertwines them. -/
theorem map_polyDeriv (D : B →+ B) (hD : ∀ a b, D (a * b) = a * D b + b * D a) (hD1 : D 1 = 0)
    (h : B[X]) (S : DAlgCat c) (ψ : B[X] →+* S.ring) (hC : ∀ b, ψ (C (D b)) = S.deriv (ψ (C b)))
    (hX : ψ h = S.deriv (ψ X)) (p : B[X]) : ψ (polyDeriv D h p) = S.deriv (ψ p) := by
  induction p using Polynomial.induction_on with
  | C a => rw [polyDeriv_C]; exact hC a
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, polyDeriv_mul D hD, map_add, map_mul ψ (C a * X ^ n),
      map_mul ψ X, ih, polyDeriv_X D hD1, hX, map_mul ψ (C a * X ^ n) X, S.deriv_mul]

/-- The generator `f v − 1`. -/
noncomputable abbrev gen (f : B) : B[X] := C f * X - 1

theorem polyDeriv_gen (D : B →+ B) (hD : ∀ a b, D (a * b) = a * D b + b * D a) (hD1 : D 1 = 0)
    (f : B) : polyDeriv D (-(X ^ 2 * C (D f))) (gen f) = -(X * C (D f)) * gen f := by
  rw [gen, map_sub, polyDeriv_mul D hD, polyDeriv_X D hD1, polyDeriv_C, ← C_1, polyDeriv_C, hD1,
    C_0, C_1]
  ring

theorem polyDeriv_mem_span (D : B →+ B) (hD : ∀ a b, D (a * b) = a * D b + b * D a)
    (hD1 : D 1 = 0) (f : B) :
    ∀ p ∈ Ideal.span {gen f}, polyDeriv D (-(X ^ 2 * C (D f))) p ∈ Ideal.span {gen f} :=
  fun p hp => by
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hp
    rw [polyDeriv_mul D hD, polyDeriv_gen D hD hD1]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _
      (Ideal.mem_span_singleton_self _)))
      (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))

/-- The connection induced on `B ⧸ I` by a connection preserving `I`. -/
def quotDeriv {E : Type u} [CommRing E] (D : E →+ E) (I : Ideal E) (hI : ∀ b ∈ I, D b ∈ I) :
    E ⧸ I →+ E ⧸ I where
  toFun q := Quotient.liftOn' q (fun b => Ideal.Quotient.mk I (D b)) fun a b h =>
    Ideal.Quotient.eq.2 (by rw [← map_sub]; exact hI _ ((Submodule.quotientRel_def _).1 h))
  map_zero' := by
    change Ideal.Quotient.mk I (D 0) = 0
    rw [map_zero, map_zero]
  map_add' q r := by
    induction q using Quotient.inductionOn'
    induction r using Quotient.inductionOn'
    change Ideal.Quotient.mk I (D (_ + _)) = _
    rw [map_add, map_add]
    rfl

theorem quotDeriv_mk {E : Type u} [CommRing E] (D : E →+ E) (I : Ideal E)
    (hI : ∀ b ∈ I, D b ∈ I) (b : E) :
    quotDeriv D I hI (Ideal.Quotient.mk I b) = Ideal.Quotient.mk I (D b) := rfl

end Invert

/-- `Spec T[f⁻¹] = Spec T[v]/(f v − 1)` with `∇v = −v² ∇f`. -/
noncomputable def invert (T : DAlgCat c) (f : T.ring) : DAlgCat c where
  ring := CommRingCat.of (AdjoinRoot (gen f))
  structureMap := (AdjoinRoot.of _).comp T.structureMap
  deriv := quotDeriv (polyDeriv T.deriv (-(Polynomial.X ^ 2 * Polynomial.C (T.deriv f))))
    (Ideal.span {gen f}) (polyDeriv_mem_span T.deriv T.deriv_mul (deriv_one T) f)
  deriv_mul a b := by
    induction a using AdjoinRoot.induction_on with | ih p => ?_
    induction b using AdjoinRoot.induction_on with | ih q => ?_
    change Ideal.Quotient.mk _ (polyDeriv _ _ (p * q)) =
      Ideal.Quotient.mk _ p * Ideal.Quotient.mk _ (polyDeriv _ _ q) +
        Ideal.Quotient.mk _ q * Ideal.Quotient.mk _ (polyDeriv _ _ p)
    rw [polyDeriv_mul T.deriv T.deriv_mul, map_add, map_mul, map_mul]
    rfl
  deriv_structureMap a := by
    change Ideal.Quotient.mk _ (polyDeriv _ _ (Polynomial.C (T.structureMap a))) =
      Ideal.Quotient.mk _ (Polynomial.C (T.structureMap (c.deriv a)))
    rw [polyDeriv_C, T.deriv_structureMap]

/-- The restriction `Spec T[f⁻¹] → Spec T`. -/
noncomputable def toInvert (T : DAlgCat c) (f : T.ring) : T ⟶ invert T f where
  toRingHom := AdjoinRoot.of _
  comp_structureMap := rfl
  map_deriv s := by
    change Ideal.Quotient.mk _ (Polynomial.C (T.deriv s)) =
      Ideal.Quotient.mk _ (polyDeriv _ _ (Polynomial.C s))
    rw [polyDeriv_C]

theorem of_mul_root (T : DAlgCat c) (f : T.ring) :
    AdjoinRoot.of (gen f) f * AdjoinRoot.root (gen f) = 1 := by
  have h := AdjoinRoot.mk_self (f := gen f)
  rw [gen, map_sub, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X, map_one, sub_eq_zero] at h
  exact h

theorem isUnit_toInvert (T : DAlgCat c) (f : T.ring) : IsUnit ((toInvert T f).toRingHom f) :=
  ⟨⟨_, _, of_mul_root T f, (mul_comm _ _).trans (of_mul_root T f)⟩, rfl⟩

theorem eval₂_gen {T S : DAlgCat c} {f : T.ring} (φ : T ⟶ S) (u : S.ring)
    (hu : φ.toRingHom f * u = 1) : Polynomial.eval₂ φ.toRingHom u (gen f) = 0 := by
  rw [gen, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X,
    Polynomial.eval₂_one, hu, sub_self]

/-- The map out of `T[f⁻¹]` extending `φ`, `v ↦ u` with `φ(f) u = 1`. -/
noncomputable def invertLift {T S : DAlgCat c} {f : T.ring} (φ : T ⟶ S) (u : S.ring)
    (hu : φ.toRingHom f * u = 1) : invert T f ⟶ S where
  toRingHom := AdjoinRoot.lift φ.toRingHom u (eval₂_gen φ u hu)
  comp_structureMap := RingHom.ext fun a => by
    change AdjoinRoot.lift φ.toRingHom u (eval₂_gen φ u hu)
      (AdjoinRoot.of (gen f) (T.structureMap a)) = _
    rw [AdjoinRoot.lift_of, ← RingHom.comp_apply, φ.comp_structureMap]
  map_deriv z := by
    induction z using AdjoinRoot.induction_on with | ih p => ?_
    change AdjoinRoot.lift φ.toRingHom u (eval₂_gen φ u hu)
        (AdjoinRoot.mk (gen f) (polyDeriv _ _ p)) =
      S.deriv (AdjoinRoot.lift φ.toRingHom u (eval₂_gen φ u hu) (AdjoinRoot.mk (gen f) p))
    rw [AdjoinRoot.lift_mk, AdjoinRoot.lift_mk]
    refine map_polyDeriv T.deriv T.deriv_mul (deriv_one T) _ S
      (Polynomial.eval₂RingHom φ.toRingHom u) (fun b => ?_) ?_ p
    · rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_C, φ.map_deriv]
    · rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, deriv_of_mul_eq_one S hu,
        Polynomial.eval₂_neg, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X,
        Polynomial.eval₂_C, φ.map_deriv]
      ring

theorem toInvert_invertLift {T S : DAlgCat c} {f : T.ring} (φ : T ⟶ S) (u : S.ring)
    (hu : φ.toRingHom f * u = 1) : toInvert T f ≫ invertLift φ u hu = φ :=
  DAlgCat.Hom.ext <| RingHom.ext fun _ => AdjoinRoot.lift_of (eval₂_gen φ u hu)

/-- The universal property of `T[f⁻¹]` among horizontal `T`-algebras in which `f` is a unit. -/
theorem invert_universal {T S : DAlgCat c} {f : T.ring} (φ : T ⟶ S)
    (hf : IsUnit (φ.toRingHom f)) : ∃! h : invert T f ⟶ S, toInvert T f ≫ h = φ := by
  obtain ⟨u, hu⟩ := hf.exists_right_inv
  refine ⟨invertLift φ u hu, toInvert_invertLift φ u hu, fun h hh => ?_⟩
  have hr : h.toRingHom (AdjoinRoot.root (gen f)) = u := by
    have e : h.toRingHom (AdjoinRoot.of (gen f) f) * h.toRingHom (AdjoinRoot.root (gen f)) = 1 :=
      (map_mul h.toRingHom _ _).symm.trans
        ((congrArg h.toRingHom (of_mul_root T f)).trans (map_one h.toRingHom))
    have e' : h.toRingHom (AdjoinRoot.of (gen f) f) = φ.toRingHom f := by
      rw [← hh]; rfl
    rw [e'] at e
    generalize h.toRingHom (AdjoinRoot.root (gen f)) = r at e ⊢
    linear_combination (-r) * hu + u * e
  refine DAlgCat.Hom.ext (Ideal.Quotient.ringHom_ext (Polynomial.ringHom_ext (fun b => ?_) ?_))
  · change h.toRingHom (AdjoinRoot.of (gen f) b) =
      AdjoinRoot.lift φ.toRingHom u (eval₂_gen φ u hu) (AdjoinRoot.of (gen f) b)
    rw [AdjoinRoot.lift_of, ← hh]
    rfl
  · change h.toRingHom (AdjoinRoot.root (gen f)) =
      AdjoinRoot.lift φ.toRingHom u (eval₂_gen φ u hu) (AdjoinRoot.root (gen f))
    rw [AdjoinRoot.lift_root, hr]

theorem isUnit_of_map_span {S : Type u} [CommRing S] {B : Type u} [CommRing B] (ψ : B →+* S)
    (f : B) (h : Ideal.map ψ (Ideal.span {f}) = ⊤) : IsUnit (ψ f) := by
  rwa [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_eq_top] at h

theorem map_span_eq_top {S : Type u} [CommRing S] {B : Type u} [CommRing B] (ψ : B →+* S)
    (f : B) (h : IsUnit (ψ f)) : Ideal.map ψ (Ideal.span {f}) = ⊤ := by
  rwa [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_eq_top]

/-- `invertLift` for `φ(f)` a unit. -/
noncomputable def invertLift' {T S : DAlgCat c} {f : T.ring} (φ : T ⟶ S)
    (hf : IsUnit (φ.toRingHom f)) : invert T f ⟶ S :=
  invertLift φ ↑hf.unit⁻¹ hf.mul_val_inv

theorem map_top_of_pow_le {B B' S : Type u} [CommRing B] [CommRing B'] [CommRing S]
    (φ : B →+* B') (ψ : B' →+* S) {I : Ideal B} {J : Ideal B'} (N : ℕ) (hJ : J ^ N ≤ I.map φ)
    (h : J.map ψ = ⊤) : I.map (ψ.comp φ) = ⊤ := by
  rw [← Ideal.map_map, eq_top_iff]
  have e : Ideal.map ψ (J ^ N) = ⊤ := by rw [Ideal.map_pow, h, Ideal.top_pow]
  rw [← e]
  exact Ideal.map_mono hJ

end Generic

open Polynomial

/-- The étale coordinate `(t, d/dt)` of `X = 𝔸¹ = Spec ℚ[t]`. -/
noncomputable def ddtQ : CurveCoordinate ℚ ℚ[X] where
  coord := X
  deriv := derivative'
  deriv_coord := by simp
  eq_smul_deriv ξ := derivation_ext (by simp)

section Line

variable {R : Type} [CommRing R] [Algebra ℚ R]

/-- `t ⊗ 1 − 1 ⊗ α`, the equation of the graph of the point `α` in `X_R`. -/
noncomputable def sR (α : R) : ℚ[X] ⊗[ℚ] R := X ⊗ₜ 1 - 1 ⊗ₜ α

/-- `ℚ[t] ⊗ R ≅ R[s]`, `t ↦ s + α`. -/
noncomputable def χ (α : R) : ℚ[X] ⊗[ℚ] R →+* R[X] :=
  (Algebra.TensorProduct.productMap (aeval (X + C α)) (IsScalarTower.toAlgHom ℚ R R[X])).toRingHom

/-- The inverse of `χ α`, `s ↦ t ⊗ 1 − 1 ⊗ α`. -/
noncomputable def χinv (α : R) : R[X] →+* ℚ[X] ⊗[ℚ] R :=
  eval₂RingHom Algebra.TensorProduct.includeRight.toRingHom (sR α)

theorem χ_tmul (α : R) (p : ℚ[X]) (r : R) : χ α (p ⊗ₜ r) = aeval (X + C α) p * C r := by
  simp [χ, Algebra.TensorProduct.productMap_apply_tmul]

theorem χ_sR (α : R) : χ α (sR α) = X := by
  rw [sR, map_sub, χ_tmul, χ_tmul, aeval_X, map_one, map_one, one_mul, mul_one]
  simp

theorem χinv_aeval (α : R) (p : ℚ[X]) : χinv α (aeval (X + C α) p) = p ⊗ₜ 1 := by
  have : (χinv α).comp (aeval (X + C α) : ℚ[X] →ₐ[ℚ] R[X]).toRingHom =
      Algebra.TensorProduct.includeLeftRingHom := by
    refine Polynomial.ringHom_ext (fun q => ?_) ?_
    · exact RingHom.congr_fun (Subsingleton.elim (((χinv α).comp _).comp C)
        (Algebra.TensorProduct.includeLeftRingHom.comp C)) q
    · simp [χinv, sR]
  exact RingHom.congr_fun this p

theorem χinv_χ (α : R) (z : ℚ[X] ⊗[ℚ] R) : χinv α (χ α z) = z := by
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | add z w hz hw => rw [map_add, map_add, hz, hw]
  | tmul p r =>
    rw [χ_tmul, map_mul, χinv_aeval]
    simp [χinv, Algebra.TensorProduct.tmul_mul_tmul]

theorem χ_χinv (α : R) (q : R[X]) : χ α (χinv α q) = q := by
  have : (χ α).comp (χinv α) = RingHom.id _ := by
    refine Polynomial.ringHom_ext (fun r => ?_) ?_
    · simp [χinv, χ_tmul]
    · simp [χinv, χ_sR]
  exact RingHom.congr_fun this q

theorem mem_span_pow_iff (α : R) (n : ℕ) (z : ℚ[X] ⊗[ℚ] R) :
    z ∈ Ideal.span {sR α ^ n} ↔ X ^ n ∣ χ α z := by
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨w, rfl⟩
    rw [map_mul, map_pow, χ_sR]
    exact dvd_mul_right _ _
  · rintro ⟨q, hq⟩
    refine ⟨χinv α q, ?_⟩
    rw [← χinv_χ α z, hq, map_mul, map_pow]
    simp [χinv]

theorem graphIdeal_eq (a : ℚ[X] →ₐ[ℚ] R) : graphIdeal a = Ideal.span {sR (a X)} := by
  have h : (Algebra.TensorProduct.productMap a (AlgHom.id ℚ R)).toRingHom =
      (evalRingHom 0).comp (χ (a X)) := by
    refine RingHom.ext fun z => ?_
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | add z w hz hw => rw [map_add, map_add, hz, hw]
    | tmul p r =>
      have hp : (evalRingHom (0 : R)).comp (aeval (X + C (a X)) : ℚ[X] →ₐ[ℚ] R[X]).toRingHom =
          a.toRingHom := by
        refine Polynomial.ringHom_ext (fun q => ?_) ?_
        · exact RingHom.congr_fun (Subsingleton.elim (((evalRingHom 0).comp _).comp C)
            (a.toRingHom.comp C)) q
        · simp
      rw [RingHom.comp_apply, χ_tmul, map_mul, ← RingHom.comp_apply (evalRingHom 0)]
      have := RingHom.congr_fun hp p
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_comp, RingHom.coe_coe,
        Function.comp_apply] at this
      simp [this, Algebra.TensorProduct.productMap_apply_tmul]
  ext z
  rw [graphIdeal, RingHom.mem_ker]
  have e := RingHom.congr_fun h z
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at e
  have e' := mem_span_pow_iff (a X) 1 z
  rw [pow_one, pow_one] at e'
  rw [e, RingHom.comp_apply, ← RingHom.mem_ker, ker_evalRingHom, C_0, sub_zero,
    Ideal.mem_span_singleton, e']

/-- `f_x = ∏_{a ∈ x} (t ⊗ 1 − 1 ⊗ a(t))`. -/
noncomputable def fx (x : RanPoints (ℚ[X] →ₐ[ℚ] R)) : ℚ[X] ⊗[ℚ] R :=
  ∏ a ∈ x.2.1.toFinset, sR (a X)

theorem ranIdeal_eq (x : RanPoints (ℚ[X] →ₐ[ℚ] R)) : ranIdeal x = Ideal.span {fx x} := by
  rw [ranIdeal, fx, ← Ideal.prod_span_singleton]
  exact Finset.prod_congr rfl fun a _ => graphIdeal_eq a

variable {R' : Type} [CommRing R'] [Algebra ℚ R']

/-- `1 ⊗ g : ℚ[t] ⊗ R → ℚ[t] ⊗ R'`, the ring map of `DAlgCat.curveMap g`. -/
noncomputable def cm (g : R →ₐ[ℚ] R') : ℚ[X] ⊗[ℚ] R →+* ℚ[X] ⊗[ℚ] R' :=
  (Algebra.TensorProduct.map (AlgHom.id ℚ ℚ[X]) g).toRingHom

theorem curveMap_sR (g : R →ₐ[ℚ] R') (α : R) : cm g (sR α) = sR (g α) := by
  simp [cm, sR]

theorem curveMap_fx (g : R →ₐ[ℚ] R') (x : RanPoints (ℚ[X] →ₐ[ℚ] R)) :
    cm g (fx x) =
      ∏ a ∈ x.2.1.toFinset, sR ((g.comp a) X) := by
  rw [fx, map_prod (cm g)]
  exact Finset.prod_congr rfl fun a _ => curveMap_sR g _

theorem fx_ranMap (g : R →ₐ[ℚ] R') (x : RanPoints (ℚ[X] →ₐ[ℚ] R))
    [DecidableEq (ℚ[X] →ₐ[ℚ] R')] :
    fx (ranMap g x) = ∏ b ∈ x.2.1.toFinset.image (fun a => g.comp a), sR (b X) := by
  rw [fx]
  congr 1
  exact Set.Finite.toFinset_image _ _ _

theorem map_ranIdeal_le (g : R →ₐ[ℚ] R') (x : RanPoints (ℚ[X] →ₐ[ℚ] R)) :
    (ranIdeal x).map (cm g) ≤ ranIdeal (ranMap g x) := by
  classical
  rw [ranIdeal_eq, ranIdeal_eq, Ideal.map_span, Set.image_singleton,
    Ideal.span_singleton_le_span_singleton,
    curveMap_fx, fx_ranMap, Finset.prod_comp (s := x.2.1.toFinset)
      (fun b : ℚ[X] →ₐ[ℚ] R' => sR (b X)) (fun a => g.comp a)]
  apply Finset.prod_dvd_prod_of_dvd
  intro b hb
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
  exact dvd_pow_self _ (Finset.card_ne_zero.2 ⟨a, Finset.mem_filter.2 ⟨ha, rfl⟩⟩)

theorem ranIdeal_pow_le (g : R →ₐ[ℚ] R') (x : RanPoints (ℚ[X] →ₐ[ℚ] R)) :
    ranIdeal (ranMap g x) ^ x.2.1.toFinset.card ≤
      (ranIdeal x).map (cm g) := by
  classical
  rw [ranIdeal_eq, ranIdeal_eq, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_pow,
    Ideal.span_singleton_le_span_singleton, curveMap_fx, fx_ranMap,
    Finset.prod_comp (s := x.2.1.toFinset) (fun b : ℚ[X] →ₐ[ℚ] R' => sR (b X))
      (fun a => g.comp a), ← Finset.prod_pow]
  apply Finset.prod_dvd_prod_of_dvd
  intro b _
  exact pow_dvd_pow _ (Finset.card_filter_le _ _)

theorem map_ranIdeal_le' (g : R →ₐ[ℚ] R') (x : RanPoints (ℚ[X] →ₐ[ℚ] R)) :
    (ranIdeal x).map (DAlgCat.curveMap (c := ddtQ) g).toRingHom ≤ ranIdeal (ranMap g x) :=
  map_ranIdeal_le g x

theorem ranIdeal_pow_le' (g : R →ₐ[ℚ] R') (x : RanPoints (ℚ[X] →ₐ[ℚ] R)) :
    ranIdeal (ranMap g x) ^ x.2.1.toFinset.card ≤
      (ranIdeal x).map (DAlgCat.curveMap (c := ddtQ) g).toRingHom :=
  ranIdeal_pow_le g x

theorem isUnit_of_map {B S : Type u} [CommRing B] [CommRing S] (ψ : B →+* S) {I : Ideal B}
    {f : B} (hI : I = Ideal.span {f}) (h : I.map ψ = ⊤) : IsUnit (ψ f) := by
  subst hI; exact isUnit_of_map_span ψ f h

theorem map_eq_top {B S : Type u} [CommRing B] [CommRing S] (ψ : B →+* S) {I : Ideal B}
    {f : B} (hI : I = Ideal.span {f}) (h : IsUnit (ψ f)) : I.map ψ = ⊤ := by
  subst hI; exact map_span_eq_top ψ f h

/-- `f_x`, typed in `O(X_R)`. -/
noncomputable def fxC (x : RanPoints (ℚ[X] →ₐ[ℚ] R)) : (DAlgCat.curve ddtQ R).ring := fx x

theorem ranIdeal_eqC (x : RanPoints (ℚ[X] →ₐ[ℚ] R)) :
    (ranIdeal x : Ideal (DAlgCat.curve ddtQ R).ring) = Ideal.span {fxC x} :=
  ranIdeal_eq x

/-- `D_x`: the `I_x`-adic completion of `ℚ[t] ⊗ R`. -/
noncomputable def diskL (R : Type) [CommRing R] [Algebra ℚ R]
    (x : RanPoints (ℚ[X] →ₐ[ℚ] R)) : DAlgCat ddtQ :=
  completion (DAlgCat.curve ddtQ R) (ranIdeal x)

/-- Restriction along `D_x → X_R`. -/
noncomputable def diskRes (R : Type) [CommRing R] [Algebra ℚ R]
    (x : RanPoints (ℚ[X] →ₐ[ℚ] R)) : DAlgCat.curve ddtQ R ⟶ diskL R x :=
  toCompletion _ _

/-- `D_x − x`: `f_x` inverted in `O(D_x)`. -/
noncomputable def puncturedL (R : Type) [CommRing R] [Algebra ℚ R]
    (x : RanPoints (ℚ[X] →ₐ[ℚ] R)) : DAlgCat ddtQ :=
  invert (diskL R x) ((diskRes R x).toRingHom (fxC x))

/-- Restriction along `D_x − x → D_x`. -/
noncomputable def punc (R : Type) [CommRing R] [Algebra ℚ R]
    (x : RanPoints (ℚ[X] →ₐ[ℚ] R)) : diskL R x ⟶ puncturedL R x :=
  toInvert _ _

/-- `X_R − x`: `f_x` inverted in `ℚ[t] ⊗ R`. -/
noncomputable def complementL (R : Type) [CommRing R] [Algebra ℚ R]
    (x : RanPoints (ℚ[X] →ₐ[ℚ] R)) : DAlgCat ddtQ :=
  invert (DAlgCat.curve ddtQ R) (fxC x)

/-- Restriction along `X_R − x → X_R`. -/
noncomputable def compRes (R : Type) [CommRing R] [Algebra ℚ R]
    (x : RanPoints (ℚ[X] →ₐ[ℚ] R)) : DAlgCat.curve ddtQ R ⟶ complementL R x :=
  toInvert _ _

/-- Base change `D_x → D_{g x}`. -/
noncomputable def diskMapL (g : R →ₐ[ℚ] R') (x : RanPoints (ℚ[X] →ₐ[ℚ] R)) :
    diskL R x ⟶ diskL R' (ranMap g x) :=
  completionMap (DAlgCat.curveMap g) (map_ranIdeal_le' g x)

theorem diskRes_diskMapL (g : R →ₐ[ℚ] R') (x : RanPoints (ℚ[X] →ₐ[ℚ] R)) :
    diskRes R x ≫ diskMapL g x = DAlgCat.curveMap g ≫ diskRes R' (ranMap g x) :=
  toCompletion_completionMap _ _

theorem isUnit_punc (x : RanPoints (ℚ[X] →ₐ[ℚ] R)) :
    IsUnit ((diskRes R x ≫ punc R x).toRingHom (fxC x)) := by
  rw [DAlgCat.comp_toRingHom, RingHom.comp_apply]
  exact isUnit_toInvert _ _

theorem isUnit_compRes (x : RanPoints (ℚ[X] →ₐ[ℚ] R)) :
    IsUnit ((compRes R x).toRingHom (fxC x)) :=
  isUnit_toInvert _ _

theorem isUnit_diskMap (g : R →ₐ[ℚ] R') (x : RanPoints (ℚ[X] →ₐ[ℚ] R)) :
    IsUnit ((diskRes R x ≫ diskMapL g x ≫ punc R' (ranMap g x)).toRingHom (fxC x)) := by
  refine isUnit_of_map _ (ranIdeal_eqC x) ?_
  rw [← Category.assoc, diskRes_diskMapL, Category.assoc]
  exact map_top_of_pow_le _ _ _ (ranIdeal_pow_le' g x)
    (map_eq_top _ (ranIdeal_eqC _) (isUnit_punc _))

theorem isUnit_complementMap (g : R →ₐ[ℚ] R') (x : RanPoints (ℚ[X] →ₐ[ℚ] R)) :
    IsUnit ((DAlgCat.curveMap g ≫ compRes R' (ranMap g x)).toRingHom (fxC x)) :=
  isUnit_of_map _ (ranIdeal_eqC x) (map_top_of_pow_le _ _ _ (ranIdeal_pow_le' g x)
    (map_eq_top _ (ranIdeal_eqC _) (isUnit_compRes _)))

theorem fx_singleton (a : ℚ[X] →ₐ[ℚ] R) : fx (RanPoints.singleton a) = sR (a X) := by
  simp [fx, RanPoints.singleton]

/-- `χ`, typed on `O(X_R)`. -/
noncomputable def χc (α : R) : (DAlgCat.curve ddtQ R).ring →+* R[X] := χ α

/-- `χinv`, typed on `O(X_R)`. -/
noncomputable def χcinv (α : R) : R[X] →+* (DAlgCat.curve ddtQ R).ring := χinv α

/-- `sR`, typed on `O(X_R)`. -/
noncomputable def sRc (α : R) : (DAlgCat.curve ddtQ R).ring := sR α

theorem χc_χcinv (α : R) (q : R[X]) : χc α (χcinv α q) = q := χ_χinv α q

section Single

variable (α : R) {I : Ideal (DAlgCat.curve ddtQ R).ring} (hI : I = Ideal.span {sRc α})

include hI in
theorem mem_pow_iff (n : ℕ) (z : (DAlgCat.curve ddtQ R).ring) : z ∈ I ^ n ↔ X ^ n ∣ χc α z := by
  rw [hI, Ideal.span_singleton_pow]
  exact mem_span_pow_iff α n z

/-- The comparison `O(D_x) → R⟦t⟧`, coefficientwise through `χ`. -/
noncomputable def ΦFun (z : AdicCompletion I (DAlgCat.curve ddtQ R).ring) : PowerSeries R :=
  PowerSeries.mk fun m => (χc α (lft I z (m + 1))).coeff m

include hI in
theorem coeff_Φ {z : AdicCompletion I (DAlgCat.curve ddtQ R).ring} {n : ℕ}
    {b : (DAlgCat.curve ddtQ R).ring}
    (hb : AdicCompletion.evalₐ I n z = Ideal.Quotient.mk (I ^ n) b) {m : ℕ} (hm : m < n) :
    PowerSeries.coeff m (ΦFun α z) = PowerSeries.coeff m ((χc α b : R[X]) : PowerSeries R) := by
  rw [ΦFun, PowerSeries.coeff_mk, Polynomial.coeff_coe]
  have h1 := evalₐ_mono I (show m + 1 ≤ n by omega) hb
  rw [evalₐ_lft, Ideal.Quotient.eq, mem_pow_iff α hI, map_sub (χc α)] at h1
  have := (Polynomial.X_pow_dvd_iff.1 h1) m (by omega)
  rwa [Polynomial.coeff_sub, sub_eq_zero] at this

omit [Algebra ℚ R] in
theorem coeff_mul_congr {f f' g g' : PowerSeries R} {m : ℕ}
    (hf : ∀ i ≤ m, PowerSeries.coeff i f = PowerSeries.coeff i f')
    (hg : ∀ i ≤ m, PowerSeries.coeff i g = PowerSeries.coeff i g') :
    PowerSeries.coeff m (f * g) = PowerSeries.coeff m (f' * g') := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun ij hij => ?_
  have := Finset.HasAntidiagonal.mem_antidiagonal.1 hij
  rw [hf _ (by omega), hg _ (by omega)]

/-- The comparison `O(D_x) → R⟦t⟧` as a ring map. -/
noncomputable def ΦR : AdicCompletion I (DAlgCat.curve ddtQ R).ring →+* PowerSeries R where
  toFun := ΦFun α
  map_one' := PowerSeries.ext fun m => by
    rw [coeff_Φ α hI (b := (1 : (DAlgCat.curve ddtQ R).ring)) (n := m + 1)
      (by rw [map_one, map_one]) (by omega), map_one (χc α),
      Polynomial.coe_one]
  map_mul' z w := PowerSeries.ext fun m => by
    rw [coeff_Φ α hI (b := lft I z (m + 1) * lft I w (m + 1)) (n := m + 1)
      (by rw [map_mul, map_mul, evalₐ_lft, evalₐ_lft]) (by omega), map_mul (χc α),
      Polynomial.coe_mul]
    exact (coeff_mul_congr (fun i hi => coeff_Φ α hI (evalₐ_lft I z (m + 1)) (by omega))
      (fun i hi => coeff_Φ α hI (evalₐ_lft I w (m + 1)) (by omega))).symm
  map_zero' := PowerSeries.ext fun m => by
    rw [coeff_Φ α hI (b := (0 : (DAlgCat.curve ddtQ R).ring)) (n := m + 1)
      (by rw [map_zero, map_zero]) (by omega), map_zero (χc α), Polynomial.coe_zero]
  map_add' z w := PowerSeries.ext fun m => by
    rw [coeff_Φ α hI (b := lft I z (m + 1) + lft I w (m + 1)) (n := m + 1)
      (by rw [map_add, map_add, evalₐ_lft, evalₐ_lft]) (by omega), map_add (χc α),
      Polynomial.coe_add,
      map_add, map_add, coeff_Φ α hI (evalₐ_lft I z (m + 1)) (by omega),
      coeff_Φ α hI (evalₐ_lft I w (m + 1)) (by omega)]

theorem ΦR_apply (z : AdicCompletion I (DAlgCat.curve ddtQ R).ring) : ΦR α hI z = ΦFun α z := rfl

theorem ΦR_algebraMap (b : (DAlgCat.curve ddtQ R).ring) :
    ΦR α hI (algebraMap _ _ b) = ((χc α b : R[X]) : PowerSeries R) :=
  PowerSeries.ext fun m => coeff_Φ α hI (evalₐ_algebraMap I (m + 1) b) (by omega)

theorem ΦR_injective : Function.Injective (ΦR α hI) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz => AdicCompletion.ext_evalₐ fun n => ?_
  rw [evalₐ_lft, map_zero, Ideal.Quotient.eq_zero_iff_mem, mem_pow_iff α hI,
    Polynomial.X_pow_dvd_iff]
  intro d hd
  have := coeff_Φ α hI (evalₐ_lft I z n) hd
  rw [ΦR_apply] at hz
  rw [hz, map_zero, Polynomial.coeff_coe] at this
  exact this.symm

theorem ΦR_surjective : Function.Surjective (ΦR α hI) := by
  intro F
  have hf : ∀ m n, m ≤ n → χcinv α (PowerSeries.trunc n F) - χcinv α (PowerSeries.trunc m F) ∈
      I ^ m := fun m n h => by
    rw [mem_pow_iff α hI, map_sub (χc α), χc_χcinv, χc_χcinv, Polynomial.X_pow_dvd_iff]
    intro d hd
    rw [Polynomial.coeff_sub, PowerSeries.coeff_trunc, PowerSeries.coeff_trunc,
      if_pos (by omega), if_pos hd, sub_self]
  refine ⟨ofSeq I (fun n => χcinv α (PowerSeries.trunc n F)) hf, PowerSeries.ext fun m => ?_⟩
  rw [ΦR_apply, coeff_Φ α hI (evalₐ_ofSeq I _ hf (m + 1)) (by omega), χc_χcinv,
    Polynomial.coeff_coe, PowerSeries.coeff_trunc, if_pos (by omega)]

theorem ΦR_sRc : ΦR α hI (algebraMap _ _ (sRc α)) = PowerSeries.X := by
  rw [ΦR_algebraMap]
  change ((χ α (sR α) : R[X]) : PowerSeries R) = _
  rw [χ_sR, Polynomial.coe_X]

theorem ΦR_tmul (a : ℚ[X]) :
    ΦR α hI (algebraMap (DAlgCat.curve ddtQ R).ring _ (a ⊗ₜ[ℚ] (1 : R))) =
      ((aeval (X + C α) a : R[X]) : PowerSeries R) := by
  refine (ΦR_algebraMap α hI _).trans ?_
  change ((χ α (a ⊗ₜ 1) : R[X]) : PowerSeries R) = _
  rw [χ_tmul, C_1, mul_one]

end Single

theorem derivative_aeval_shift (α : R) (p : ℚ[X]) :
    derivative (aeval (X + C α) p) = aeval (X + C α) (derivative p) := by
  have e : ∀ q : ℚ[X], aeval (X + C α) q = (q.map (algebraMap ℚ R)).comp (X + C α) :=
    fun q => by rw [comp, eval₂_map, aeval_def]; rfl
  rw [e, e, derivative_comp, derivative_add, derivative_X, derivative_C, add_zero, one_mul,
    derivative_map]

theorem χ_deriv (α : R) (b : (DAlgCat.curve ddtQ R).ring) :
    χc α ((DAlgCat.curve ddtQ R).deriv b) = derivative (χc α b) := by
  induction b using TensorProduct.induction_on with
  | zero =>
    change χ α (ddtQ.deriv.toLinearMap.rTensor R 0) = derivative (χ α 0)
    rw [map_zero, map_zero, map_zero]
  | add z w hz hw =>
    change χ α (ddtQ.deriv.toLinearMap.rTensor R (z + w)) = derivative (χ α (z + w))
    rw [map_add, map_add, map_add, derivative_add]
    exact congrArg₂ (· + ·) hz hw
  | tmul p r =>
    change χ α (ddtQ.deriv.toLinearMap.rTensor R (p ⊗ₜ r)) = derivative (χ α (p ⊗ₜ r))
    rw [LinearMap.rTensor_tmul, χ_tmul, χ_tmul, derivative_mul, derivative_C, mul_zero,
      add_zero, derivative_aeval_shift]
    rfl

theorem ΦR_cDeriv (α : R) {I : Ideal (DAlgCat.curve ddtQ R).ring} (hI : I = Ideal.span {sRc α})
    (z : AdicCompletion I (DAlgCat.curve ddtQ R).ring) (m : ℕ) :
    PowerSeries.coeff m (ΦR α hI (cDeriv I (DAlgCat.curve ddtQ R).deriv
      (DAlgCat.curve ddtQ R).deriv_mul z)) =
      PowerSeries.coeff (m + 1) (ΦR α hI z) * (m + 1) := by
  rw [ΦR_apply, ΦR_apply, coeff_Φ α hI (n := m + 1) (evalₐ_cDeriv I _ _
    (evalₐ_lft I z (m + 1 + 1))) (by omega), coeff_Φ α hI (evalₐ_lft I z (m + 1 + 1)) (by omega),
    Polynomial.coeff_coe, Polynomial.coeff_coe, χ_deriv, Polynomial.coeff_derivative]

theorem taylor_X (x₀ : FormalCoordinate ddtQ R) :
    x₀.taylor X = PowerSeries.C (x₀.point X) + PowerSeries.X := by
  have h0 := RingHom.congr_fun x₀.constantCoeff_taylor X
  have hd := x₀.taylor_deriv X
  have h1 : ddtQ.deriv X = 1 := ddtQ.deriv_coord
  rw [h1, map_one] at hd
  ext n
  rcases n with _ | m
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h0
    rw [h0]
    simp
  · have e := congrArg (PowerSeries.coeff m) hd
    rw [PowerSeries.coeff_derivative] at e
    have hu : IsUnit ((m : R) + 1) := by
      have := (algebraMap ℚ R).isUnit_map (isUnit_iff_ne_zero.2
        (Nat.cast_add_one_ne_zero m : ((m : ℚ) + 1) ≠ 0))
      simpa using this
    rcases m with _ | k
    · simp at e ⊢
      exact e.symm
    · simp only [PowerSeries.coeff_one, Nat.add_one_ne_zero, if_false] at e
      simp only [map_add, PowerSeries.coeff_C, PowerSeries.coeff_X]
      simp only [Nat.add_one_ne_zero, if_false, zero_add]
      rw [if_neg (by omega)]
      exact (hu.mul_left_eq_zero).1 e.symm

theorem coe_aeval_eq_taylor (x₀ : FormalCoordinate ddtQ R) (p : ℚ[X]) :
    ((aeval (X + C (x₀.point X)) p : R[X]) : PowerSeries R) = x₀.taylor p := by
  have : (Polynomial.coeToPowerSeries.ringHom (R := R)).comp
      (aeval (X + C (x₀.point X)) : ℚ[X] →ₐ[ℚ] R[X]).toRingHom =
      (x₀.taylor : ℚ[X] →+* PowerSeries R) := by
    refine Polynomial.ringHom_ext (fun q => ?_) ?_
    · exact RingHom.congr_fun (Subsingleton.elim
        (((Polynomial.coeToPowerSeries.ringHom (R := R)).comp
        (aeval (X + C (x₀.point X)) : ℚ[X] →ₐ[ℚ] R[X]).toRingHom).comp C)
        ((x₀.taylor : ℚ[X] →+* PowerSeries R).comp C)) q
    · rw [RingHom.coe_coe, taylor_X]
      simp [add_comm]
  exact RingHom.congr_fun this p

section Point

variable (x₀ : FormalCoordinate ddtQ R)

theorem ranIdeal_singleton :
    (ranIdeal (RanPoints.singleton x₀.point) : Ideal (DAlgCat.curve ddtQ R).ring) =
      Ideal.span {sRc (x₀.point X)} := by
  have h := ranIdeal_eq (RanPoints.singleton x₀.point)
  rw [fx_singleton] at h
  exact h

/-- `D_{x₀} → R⟦t⟧`, a map of `D_X`-algebras. -/
noncomputable def diskComp : diskL R (RanPoints.singleton x₀.point) ⟶ x₀.disk where
  toRingHom := ΦR (x₀.point X) (ranIdeal_singleton x₀)
  comp_structureMap := RingHom.ext fun a => by
    change ΦR _ (ranIdeal_singleton x₀)
      ((diskRes R (RanPoints.singleton x₀.point)).toRingHom (a ⊗ₜ[ℚ] (1 : R))) = x₀.taylor a
    exact (ΦR_tmul _ _ a).trans (coe_aeval_eq_taylor x₀ a)
  map_deriv z := PowerSeries.ext fun m => by
    change PowerSeries.coeff m (ΦR _ (ranIdeal_singleton x₀) (cDeriv _ _ _ z)) =
      PowerSeries.coeff m (PowerSeries.derivative R (ΦR _ (ranIdeal_singleton x₀) z))
    rw [PowerSeries.coeff_derivative]
    exact ΦR_cDeriv _ _ z m

theorem diskComp_bijective : Function.Bijective (diskComp x₀).toRingHom :=
  ⟨ΦR_injective _ (ranIdeal_singleton x₀), ΦR_surjective _ (ranIdeal_singleton x₀)⟩

/-- `D_x ≅ R⟦t⟧` at `x = {x₀}`. -/
noncomputable def diskSingletonIso : diskL R (RanPoints.singleton x₀.point) ≅ x₀.disk :=
  isoOfBijective (diskComp x₀) (diskComp_bijective x₀)

omit [Algebra ℚ R] in
theorem derivative_ofPowerSeries (g : PowerSeries R) :
    LaurentSeries.derivative (V := R) R (HahnSeries.ofPowerSeries ℤ R g) =
      HahnSeries.ofPowerSeries ℤ R (PowerSeries.derivative R g) := by
  ext n
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, PowerSeries.coeff_coe,
    PowerSeries.coeff_coe, Nat.cast_one, Ring.choose_one_right]
  split_ifs with h₁ h₂ h₂
  · rw [smul_zero]
  · exact absurd h₁ (by omega)
  · rw [show n + 1 = 0 by omega, zero_smul]
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.1 h₂)
    rw [show ((m : ℤ) + 1).natAbs = m + 1 by omega, show (m : ℤ).natAbs = m by omega,
      PowerSeries.coeff_derivative, zsmul_eq_mul]
    push_cast
    ring

/-- `R⟦t⟧ → R⸨t⸩`, a map of `D_X`-algebras. -/
noncomputable def toLaurent : x₀.disk ⟶ x₀.puncturedDisk where
  toRingHom := HahnSeries.ofPowerSeries ℤ R
  comp_structureMap := rfl
  map_deriv g := (derivative_ofPowerSeries g).symm

theorem diskComp_fx :
    (diskComp x₀).toRingHom ((diskRes R (RanPoints.singleton x₀.point)).toRingHom
      (fxC (RanPoints.singleton x₀.point))) = PowerSeries.X := by
  have h : fxC (RanPoints.singleton x₀.point) = sRc (x₀.point X) := fx_singleton _
  exact (congrArg (fun b => ΦR (x₀.point X) (ranIdeal_singleton x₀)
    ((diskRes R (RanPoints.singleton x₀.point)).toRingHom b)) h).trans
    (ΦR_sRc _ _)

omit [Algebra ℚ R] in
theorem isUnit_laurent_X : IsUnit (HahnSeries.ofPowerSeries ℤ R (PowerSeries.X : PowerSeries R)) :=
  IsLocalization.map_units R⸨X⸩ (⟨PowerSeries.X, 1, pow_one _⟩ :
    Submonoid.powers (PowerSeries.X : PowerSeries R))

theorem isUnit_punctured_single :
    IsUnit ((diskComp x₀ ≫ toLaurent x₀).toRingHom ((diskRes R
      (RanPoints.singleton x₀.point)).toRingHom (fxC (RanPoints.singleton x₀.point)))) := by
  rw [DAlgCat.comp_toRingHom, RingHom.comp_apply, diskComp_fx]
  exact isUnit_laurent_X

/-- `D_x − x → R⸨t⸩` at `x = {x₀}`, a map of `D_X`-algebras. -/
noncomputable def puncturedComp : puncturedL R (RanPoints.singleton x₀.point) ⟶ x₀.puncturedDisk :=
  invertLift' (diskComp x₀ ≫ toLaurent x₀) (isUnit_punctured_single x₀)

/-- `X_R → D_{x₀} → R⟦t⟧` is the Taylor expansion `a ⊗ r ↦ taylor a · r` at `x₀`. -/
theorem diskRes_diskComp :
    diskRes R (RanPoints.singleton x₀.point) ≫ diskComp x₀ = x₀.curveToDisk := by
  refine DAlgCat.Hom.ext (RingHom.ext fun z => ?_)
  induction z using TensorProduct.induction_on with
  | zero => exact (map_zero _).trans (map_zero _).symm
  | add z w hz hw =>
    exact (map_add _ z w).trans ((congrArg₂ (· + ·) hz hw).trans (map_add _ z w).symm)
  | tmul p r =>
    refine (ΦR_algebraMap (x₀.point X) (ranIdeal_singleton x₀) _).trans ?_
    change ((χ (x₀.point X) (p ⊗ₜ r) : R[X]) : PowerSeries R) =
      Algebra.TensorProduct.productMap x₀.taylor
        ((Algebra.ofId R (PowerSeries R)).restrictScalars ℚ) (p ⊗ₜ r)
    rw [χ_tmul, Polynomial.coe_mul, coe_aeval_eq_taylor, Polynomial.coe_C,
      Algebra.TensorProduct.productMap_apply_tmul]
    rfl

/-- `D_{x₀} − x₀ → D_{x₀}` becomes `R⟦t⟧ → R⸨t⸩` under the singleton comparisons. -/
theorem punc_puncturedComp :
    punc R (RanPoints.singleton x₀.point) ≫ puncturedComp x₀ =
      diskComp x₀ ≫ x₀.diskToPuncturedDisk :=
  toInvert_invertLift _ _ (isUnit_punctured_single x₀).mul_val_inv

end Point

omit [Algebra ℚ R] in
theorem lift_bijective {B : Type} [CommRing B] (fh : B) (Φ : B →+* PowerSeries R)
    (hΦ : Function.Bijective Φ) (hfX : Φ fh = PowerSeries.X) (u : R⸨X⸩)
    (hu : HahnSeries.ofPowerSeries ℤ R (Φ fh) * u = 1)
    (h : (gen fh).eval₂ ((HahnSeries.ofPowerSeries ℤ R).comp Φ) u = 0) :
    Function.Bijective (AdjoinRoot.lift ((HahnSeries.ofPowerSeries ℤ R).comp Φ) u h) := by
  rw [hfX] at hu
  have hLof : ∀ y, AdjoinRoot.lift ((HahnSeries.ofPowerSeries ℤ R).comp Φ) u h
      (AdjoinRoot.of _ y) = HahnSeries.ofPowerSeries ℤ R (Φ y) := fun y => AdjoinRoot.lift_of h
  have hLr : AdjoinRoot.lift ((HahnSeries.ofPowerSeries ℤ R).comp Φ) u h
      (AdjoinRoot.root _) = u := AdjoinRoot.lift_root h
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    have := IsLocalization.adjoin_inv fh
    obtain ⟨⟨y, s⟩, hys⟩ := IsLocalization.surj (Submonoid.powers fh) w
    have e := congrArg (AdjoinRoot.lift ((HahnSeries.ofPowerSeries ℤ R).comp Φ) u h) hys
    rw [map_mul, hw, zero_mul, AdjoinRoot.algebraMap_eq, hLof] at e
    have hy : y = 0 := hΦ.1 (by
      rw [map_zero]
      exact HahnSeries.ofPowerSeries_injective
        (e.symm.trans (map_zero (HahnSeries.ofPowerSeries ℤ R)).symm))
    rw [hy, map_zero] at hys
    exact (IsLocalization.map_units (AdjoinRoot (gen fh)) s).mul_left_eq_zero.1 hys
  · intro F
    obtain ⟨⟨p, s⟩, hps⟩ := IsLocalization.surj (Submonoid.powers (PowerSeries.X : PowerSeries R)) F
    obtain ⟨n, hn⟩ := s.2
    obtain ⟨y, rfl⟩ := hΦ.2 p
    refine ⟨AdjoinRoot.of _ y * AdjoinRoot.root _ ^ n, ?_⟩
    rw [map_mul, map_pow, hLof, hLr]
    change algebraMap (PowerSeries R) R⸨X⸩ (Φ y) * u ^ n = F
    rw [← hps, ← hn, map_pow, mul_assoc, ← mul_pow]
    change F * (HahnSeries.ofPowerSeries ℤ R PowerSeries.X * u) ^ n = F
    rw [hu, one_pow, mul_one]

theorem puncturedComp_bijective (x₀ : FormalCoordinate ddtQ R) :
    Function.Bijective (puncturedComp x₀).toRingHom :=
  lift_bijective _ (diskComp x₀).toRingHom (diskComp_bijective x₀) (diskComp_fx x₀) _
    (isUnit_punctured_single x₀).mul_val_inv
    (eval₂_gen (diskComp x₀ ≫ toLaurent x₀) _ (isUnit_punctured_single x₀).mul_val_inv)

end Line

/-- The Ran test spaces of `X = 𝔸¹ = Spec ℚ[t]`, `∂ = d/dt` (GLC IV §5.5.2–5.5.3): `D_x` the
`I_x`-adic completion of `ℚ[t] ⊗ R`, `D_x − x` and `X_R − x` obtained by inverting `f_x`, with the
restrictions and base changes; at `x = {x₀}`, `D_x ≅ R⟦t⟧` and `D_x − x ≅ R⸨t⸩`. -/
noncomputable def ranDisksLine : RanDiskData ddtQ where
  disk R _ _ x := diskL R x
  puncturedDisk R _ _ x := puncturedL R x
  complement R _ _ x := complementL R x
  curveRestrict R _ _ x := compRes R x
  diskRestrict R _ _ x := diskRes R x
  puncture R _ _ x := punc R x
  complementRestrict R _ _ x := invertLift' _ (isUnit_punc x)
  restrict_comm R _ _ x := toInvert_invertLift _ _ _
  map_curveRestrict R _ _ x := map_eq_top _ (ranIdeal_eqC x) (isUnit_compRes x)
  complement_universal R _ _ x T f hf := invert_universal f (isUnit_of_map _ (ranIdeal_eqC x) hf)
  diskEquiv R _ _ x := RingEquiv.refl _
  diskEquiv_diskRestrict R _ _ x := rfl
  map_puncture R _ _ x := map_eq_top _ (ranIdeal_eqC x) (isUnit_punc x)
  puncturedDisk_universal R _ _ x T f hf := invert_universal f (by
    have h := isUnit_of_map _ (ranIdeal_eqC x) hf
    exact h)
  diskMap g x := diskMapL g x
  puncturedDiskMap g x := invertLift' _ (isUnit_diskMap g x)
  complementMap g x := invertLift' _ (isUnit_complementMap g x)
  diskRestrict_diskMap g x := diskRes_diskMapL g x
  puncture_puncturedDiskMap g x := toInvert_invertLift _ _ _
  curveRestrict_complementMap g x := toInvert_invertLift _ _ _
  diskSingleton R _ _ x₀ := diskSingletonIso x₀
  puncturedDiskSingleton R _ _ x₀ := isoOfBijective (puncturedComp x₀) (puncturedComp_bijective x₀)
  diskRestrict_diskSingleton R _ _ x₀ := diskRes_diskComp x₀
  puncture_puncturedDiskSingleton R _ _ x₀ := punc_puncturedComp x₀

end LineModel

/-- The Taylor map at `0` of `K[t]`, `p ↦ p ∈ K⟦t⟧`, a map of `K`-algebras. -/
def coeAlgHom (K : Type) [CommRing K] : Polynomial K →ₐ[K] PowerSeries K :=
  { Polynomial.coeToPowerSeries.ringHom with
    commutes' := fun r => by
      change ((Polynomial.C r : Polynomial K) : PowerSeries K) = PowerSeries.C r
      exact Polynomial.coe_C r }

lemma coeAlgHom_apply (K : Type) [CommRing K] (p : Polynomial K) :
    coeAlgHom K p = (p : PowerSeries K) := rfl

/-- The point `0 ∈ 𝔸¹(ℚ)` with formal coordinate `t`: the Taylor map `ℚ[t] → ℚ⟦t⟧`. -/
def x₀Q : FormalCoordinate LineModel.ddtQ ℚ where
  point := Polynomial.aeval (0 : ℚ)
  taylor := coeAlgHom ℚ
  taylor_deriv a := (PowerSeries.derivative_coe a).symm
  constantCoeff_taylor := RingHom.ext fun a => by
    simp [coeAlgHom_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      Polynomial.coeff_zero_eq_aeval_zero]

/-- `d/dt` on `ℚ[t]` as an additive map. -/
abbrev dtQ : Polynomial ℚ →+ Polynomial ℚ := Polynomial.derivative.toAddMonoidHom

lemma dtQ_mul (a b : Polynomial ℚ) : dtQ (a * b) = a * dtQ b + b * dtQ a := by
  change Polynomial.derivative (a * b) = a * Polynomial.derivative b + b * Polynomial.derivative a
  rw [Polynomial.derivative_mul]
  ring

/-- `𝔸¹ = Spec ℚ[t][y]` over `X = Spec ℚ[t]` with `∇ = d/dt` on coefficients, `∇y = 0`. -/
def constLineQ : DAlgCat LineModel.ddtQ where
  ring := CommRingCat.of (Polynomial (Polynomial ℚ))
  structureMap := Polynomial.C
  deriv := LineModel.polyMap dtQ
  deriv_mul a b := LineModel.polyMap_mul dtQ dtQ_mul a b
  deriv_structureMap a := by
    change LineModel.polyMap dtQ (Polynomial.C a) = Polynomial.C (Polynomial.derivative a)
    rw [LineModel.polyMap_C]
    rfl

/-- `y ↦ v` is a horizontal section of `(𝔸¹, ∇y = 0)` over `T` when `∇v = 0`. -/
def constSectionQ (T : DAlgCat LineModel.ddtQ) (v : T.ring) (hv : T.deriv v = 0) :
    constLineQ.sections T :=
  ⟨Polynomial.eval₂RingHom T.structureMap v, RingHom.ext fun a => Polynomial.eval₂_C _ _,
    fun p => by
      change Polynomial.eval₂ T.structureMap v (LineModel.polyMap dtQ p) =
        T.deriv (Polynomial.eval₂ T.structureMap v p)
      induction p using Polynomial.induction_on with
      | C a =>
        rw [LineModel.polyMap_C, Polynomial.eval₂_C, Polynomial.eval₂_C, T.deriv_structureMap]
        rfl
      | add p q hp hq =>
        rw [map_add, Polynomial.eval₂_add, Polynomial.eval₂_add, map_add, hp, hq]
      | monomial n a ih =>
        rw [pow_succ, ← mul_assoc, LineModel.polyMap_mul dtQ dtQ_mul,
          LineModel.polyMap_X dtQ (by simp), mul_zero, zero_add, Polynomial.eval₂_X_mul,
          Polynomial.eval₂_mul_X, ih, T.deriv_mul, hv, mul_zero, zero_add, mul_comm]⟩

lemma constSectionQ_X (T : DAlgCat LineModel.ddtQ) (v : T.ring) (hv : T.deriv v = 0) :
    (constSectionQ T v hv).1 Polynomial.X = v :=
  Polynomial.eval₂_X _ _

/-- A section of `(𝔸¹, ∇y = 0)` is determined by the image of `y`. -/
lemma constLineQ_sections_ext {T : DAlgCat LineModel.ddtQ} (s t : constLineQ.sections T)
    (h : s.1 Polynomial.X = t.1 Polynomial.X) : s = t := by
  refine Subtype.ext (Polynomial.ringHom_ext (fun a => ?_) h)
  exact (RingHom.congr_fun s.2.1 a).trans (RingHom.congr_fun t.2.1 a).symm

/-- The image of `y` under a section of `(𝔸¹, ∇y = 0)` is horizontal. -/
lemma deriv_section_X {T : DAlgCat LineModel.ddtQ} (s : constLineQ.sections T) :
    T.deriv (s.1 Polynomial.X) = 0 := by
  rw [← s.2.2 Polynomial.X]
  change s.1 (LineModel.polyMap dtQ Polynomial.X) = 0
  rw [LineModel.polyMap_X dtQ (by simp)]
  exact s.1.map_zero

/-- The Ran test spaces of `(ℚ[t], d/dt)`. -/
abbrev lineD : RanDiskData LineModel.ddtQ := LineModel.ranDisksLine

/-- `x = {0} ∈ Ran(ℚ)`. -/
abbrev ranZeroQ : RanPoints (Polynomial ℚ →ₐ[ℚ] ℚ) := RanPoints.singleton x₀Q.point

/-- The constant `2` in `O(X_ℚ − 0)`, the image of `2 ∈ ℚ[t]`. -/
abbrev twoOffZero : (lineD.complement ℚ ranZeroQ).ring :=
  (lineD.complement ℚ ranZeroQ).structureMap (Polynomial.C 2)

lemma deriv_twoOffZero : (lineD.complement ℚ ranZeroQ).deriv twoOffZero = 0 := by
  rw [(lineD.complement ℚ ranZeroQ).deriv_structureMap]
  change (lineD.complement ℚ ranZeroQ).structureMap (Polynomial.derivative (Polynomial.C 2)) = 0
  rw [Polynomial.derivative_C, map_zero]

/-- An object `(x, z)` of `Sect_∇(X^gen, Z)_{Ran^untl}(ℚ)` for `X = 𝔸¹_ℚ` with `d/dt`, `Z` the
constant line `(𝔸¹, ∇y = 0)`: `x = {0}` and `z` the constant horizontal section `y = 2` on
`X − 0 = Spec ℚ[t, t⁻¹]`, in the Ran test spaces `lineD` of `(ℚ[t], d/dt)`. -/
def sectionsGenUntlLine : RanDiskData.SectionsGenUntl lineD constLineQ ℚ where
  pt := ranZeroQ
  sect := constSectionQ _ twoOffZero deriv_twoOffZero

/-- The section `z` of `sectionsGenUntlLine` sends `y` to `2`. -/
lemma sectionsGenUntlLine_sect_X :
    sectionsGenUntlLine.sect.1 Polynomial.X = twoOffZero :=
  constSectionQ_X _ _ deriv_twoOffZero

section Incidence

variable {X B : Scheme.{u}} (p : X ⟶ B)

/-- The tautological finite set over `Ran`, `S ↦ {(x, a) | x ∈ Ran(S), a ∈ x}`. -/
def ranIncidence : (AffineOver B)ᵒᵖ ⥤ Type u where
  obj S := {q : (ran p).obj S × (redPointsOver p).obj S // q.2 ∈ q.1.1}
  map g := TypeCat.ofHom fun q =>
    ⟨((ran p).map g q.1.1, (redPointsOver p).map g q.1.2), ⟨q.1.2, q.2, rfl⟩⟩
  map_id S := ConcreteCategory.hom_ext _ _ fun q => Subtype.ext (Prod.ext
    (ConcreteCategory.congr_hom ((ran p).map_id S) q.1.1)
    (ConcreteCategory.congr_hom ((redPointsOver p).map_id S) q.1.2))
  map_comp f g := ConcreteCategory.hom_ext _ _ fun q => Subtype.ext (Prod.ext
    (ConcreteCategory.congr_hom ((ran p).map_comp f g) q.1.1)
    (ConcreteCategory.congr_hom ((redPointsOver p).map_comp f g) q.1.2))

/-- The projection `(x, a) ↦ x` of the tautological finite set to `Ran`. -/
def ranIncidenceProj : ranIncidence p ⟶ ran p where
  app _ := TypeCat.ofHom fun q => q.1.1
  naturality _ _ _ := rfl

/-- The finite set underlying a point of `Ran^untl,*`. -/
abbrev starSet (x : Grothendieck (unitalRanStar p)) : Set ((redPointsOver p).obj x.base) :=
  (@id {s : Set ((redPointsOver p).obj x.base) // s.Finite} x.fiber).1

/-- The extension `(S, x) ↦ x` of the tautological finite set to `Ran^untl,*`, with the
inclusions `g(x) ⊆ x'` as transitions (and `∅` over `x = ∅`). -/
def incidenceExt : Grothendieck (unitalRanStar p) ⥤ Type u where
  obj x := {a : (redPointsOver p).obj x.base // a ∈ starSet p x}
  map g := TypeCat.ofHom fun a =>
    ⟨(redPointsOver p).map g.base a.1, g.fiber.down.down ⟨a.1, a.2, rfl⟩⟩
  map_id x := ConcreteCategory.hom_ext _ _ fun a => Subtype.ext
    (ConcreteCategory.congr_hom ((redPointsOver p).map_id x.base) a.1)
  map_comp f g := ConcreteCategory.hom_ext _ _ fun a => Subtype.ext
    (ConcreteCategory.congr_hom ((redPointsOver p).map_comp f.base g.base) a.1)

/-- The fibre of the tautological finite set over `x ∈ Ran(S)` is `x`. -/
def incidenceFibreEquiv (x : (ran p).Elements) :
    ((ranToUnitalRanStar p ⋙ incidenceExt p).obj x) ≃ (ranFibres (ranIncidenceProj p)).obj x where
  toFun a := ⟨⟨(x.2, a.1), a.2⟩, rfl⟩
  invFun z := ⟨z.1.1.2, by
    have h : z.1.1.1 = x.2 := z.2
    have hz := z.1.2
    rw [h] at hz
    exact hz⟩
  left_inv _ := rfl
  right_inv z := by
    have h : z.1.1.1 = x.2 := z.2
    exact Subtype.ext (Subtype.ext (Prod.ext h.symm rfl))

/-- The unital structure on the tautological finite set `Z = {(x, a) | a ∈ x} → Ran` of `p`:
`Z_{Ran^untl,*}(S, x) = x`, `Z_∅ = ∅`, with `ins.unit` the inclusions. -/
def incidenceUnital : UnitalRanExtension (ranToUnitalRanStar p) (ranIncidenceProj p) where
  ext := incidenceExt p
  iso := NatIso.ofComponents (fun x => (incidenceFibreEquiv p x).toIso) fun g => by
    refine ConcreteCategory.hom_ext _ _ fun a => ?_
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · exact g.2.symm
    · rfl

end Incidence

/-- The affine line `𝔸¹_ℚ = Spec ℚ[t] → Spec ℚ`. -/
abbrev lineQ : Spec (CommRingCat.of (Polynomial ℚ)) ⟶ Spec (CommRingCat.of ℚ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℚ (Polynomial ℚ)))

/-- The unital structure on the tautological finite set over `Ran(𝔸¹_ℚ)`: over `S` and a finite
set `x` of points of `𝔸¹_ℚ` it is `x` itself, over `∅` it is empty, and `x ⊆ x'` acts by
inclusion. -/
def lineIncidenceUnital :
    UnitalRanExtension (ranToUnitalRanStar lineQ) (ranIncidenceProj lineQ) :=
  incidenceUnital lineQ

section Prestack

variable {X B : Scheme.{u}} (p : X ⟶ B)

/-- `Ran` itself over `Ran`, with its unital structure `Z_{Ran^untl,*}(S, x) = pt`
(`Z_∅ = pt`, the unit). -/
def ranPointExt : Grothendieck (unitalRanStar p) ⥤ Type u :=
  (Functor.const _).obj PUnit.{u + 1}

/-- The fibre of `𝟙 : Ran → Ran` over `x` is a point. -/
def ranSelfFibreEquiv (x : (ran p).Elements) :
    ((ranToUnitalRanStar p ⋙ ranPointExt p).obj x) ≃ (ranFibres (𝟙 (ran p))).obj x where
  toFun _ := ⟨x.2, rfl⟩
  invFun _ := PUnit.unit
  left_inv _ := rfl
  right_inv z := Subtype.ext z.2.symm

/-- The unital structure on `𝟙 : Ran → Ran`. -/
def ranSelfUnital : UnitalRanExtension (ranToUnitalRanStar p) (𝟙 (ran p)) where
  ext := ranPointExt p
  iso := NatIso.ofComponents (fun x => (ranSelfFibreEquiv p x).toIso) fun g => by
    refine ConcreteCategory.hom_ext _ _ fun _ => ?_
    exact Subtype.ext g.2.symm

/-- The tautological finite set over `Ran` as an object of `PreStk^untl_/Ran`. -/
def incidencePrestack : UnitalPrestackOverRan p :=
  ⟨ranIncidence p, ranIncidenceProj p, incidenceUnital p⟩

/-- `Ran` itself as an object of `PreStk^untl_/Ran`. -/
def ranSelfPrestack : UnitalPrestackOverRan p :=
  ⟨ran p, 𝟙 _, ranSelfUnital p⟩

/-- The projection `(x, a) ↦ x` as a morphism of `PreStk^untl_/Ran`, with
`Z_{Ran^untl,*} → pt` on the extensions. -/
def incidenceProjHom : UnitalPrestackOverRan.Hom (incidencePrestack p) (ranSelfPrestack p) where
  map := ranIncidenceProj p
  w := Category.comp_id _
  extMap := { app := fun _ => TypeCat.ofHom fun _ => PUnit.unit }
  comm := by
    ext x z
    rfl

end Prestack

/-- The tautological finite set `Z = {(x, a) | a ∈ x} → Ran(𝔸¹_ℚ)` with its unital structure
(`Z_{Ran^untl,*}(S, x) = x`, `Z_∅ = ∅`, `ins.unit` the inclusions), an object of
`PreStk^untl_/Ran`. -/
def lineIncidencePrestack : UnitalPrestackOverRan lineQ :=
  incidencePrestack lineQ

/-- The projection `(x, a) ↦ x` from the tautological finite set over `Ran(𝔸¹_ℚ)` to `Ran` (with
`Ran^untl,* → Ran^untl,*` the identity unital structure `pt`), a morphism of `PreStk^untl_/Ran`
that is not an identity. -/
def lineIncidenceProjHom :
    UnitalPrestackOverRan.Hom (incidencePrestack lineQ) (ranSelfPrestack lineQ) :=
  incidenceProjHom lineQ

end RT.Witnesses.AlgebraicGeometry.RanSpace.Unital.Structure
