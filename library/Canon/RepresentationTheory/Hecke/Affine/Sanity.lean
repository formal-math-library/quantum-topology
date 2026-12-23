import Canon.GroupTheory.Coxeter.Examples
import Canon.RepresentationTheory.Hecke.Affine

noncomputable section

open LaurentPolynomial

open scoped Classical

namespace CoxeterSystem.AffineHeckeSanity

section General

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

theorem isLeftDescent_simple (i : B) : cs.IsLeftDescent (cs.simple i) i :=
  cs.isLeftDescent_iff_not_isLeftDescent_mul.mpr <| by
    rw [cs.simple_mul_simple_self]; exact cs.not_isLeftDescent_one i

theorem simple_ne_one (i : B) : cs.simple i ≠ 1 := fun h ↦ by
  simpa [h] using cs.length_simple i

theorem coe_heckeGenerator (i : B) :
    (cs.heckeGenerator i : Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹])) = cs.heckeOperator i := rfl

theorem heckeOperator_single_one (i : B) (a : ℤ[T;T⁻¹]) :
    cs.heckeOperator i (Finsupp.single 1 a) = Finsupp.single (cs.simple i) a := by
  simp [heckeOperator, cs.not_isLeftDescent_one i, Finsupp.smul_single]

theorem heckeOperator_single_simple (i : B) (a : ℤ[T;T⁻¹]) :
    cs.heckeOperator i (Finsupp.single (cs.simple i) a) =
      Finsupp.single 1 a + Finsupp.single (cs.simple i) (a * (T (-1) - T 1)) := by
  simp only [heckeOperator, Finsupp.linearCombination_single, isLeftDescent_simple cs i,
    ↓reduceIte, cs.simple_mul_simple_self]
  ext w
  simp only [Finsupp.smul_apply, Finsupp.add_apply, Finsupp.single_apply, smul_eq_mul]
  split_ifs <;> ring

theorem coe_heckeUnit_inv (i : B) :
    (((cs.heckeUnit i)⁻¹ : cs.heckeAlgebraˣ) : cs.heckeAlgebra) =
      cs.heckeGenerator i + algebraMap ℤ[T;T⁻¹] _ (T 1 - T (-1)) := rfl

theorem standardCoeff_algebraMap (a : ℤ[T;T⁻¹]) (y : W) :
    cs.standardCoeff (algebraMap ℤ[T;T⁻¹] cs.heckeAlgebra a) y = if y = 1 then a else 0 := by
  simp [standardCoeff, Finsupp.single_apply, eq_comm]

theorem standardCoeff_add (x y : cs.heckeAlgebra) (z : W) :
    cs.standardCoeff (x + y) z = cs.standardCoeff x z + cs.standardCoeff y z := by
  simp [standardCoeff]

theorem T_one_sub_T_neg_one_ne_zero : (T 1 - T (-1) : ℤ[T;T⁻¹]) ≠ 0 := fun h ↦ by
  have := congrArg (fun p : ℤ[T;T⁻¹] ↦ p.coeff 1) (sub_eq_zero.mp h)
  simp [T_apply] at this

/-- The coefficient of `h_s` in `h_s` is `1`. -/
theorem standardCoeff_heckeGenerator_simple (i : B) :
    cs.standardCoeff (cs.heckeGenerator i) (cs.simple i) = 1 := by
  rw [standardCoeff, coe_heckeGenerator, heckeOperator_single_one]
  simp

/-- The coefficient of `h_e` in `h_s² = 1 + (v⁻¹ − v) h_s` is `1`. -/
theorem standardCoeff_heckeGenerator_mul_self_one (i : B) :
    cs.standardCoeff (cs.heckeGenerator i * cs.heckeGenerator i) 1 = 1 := by
  rw [standardCoeff, Subalgebra.coe_mul, Module.End.mul_apply, coe_heckeGenerator,
    heckeOperator_single_one, heckeOperator_single_simple]
  simp [simple_ne_one cs i]

/-- The coefficient of `h_s` in `h_s² = 1 + (v⁻¹ − v) h_s` is `v⁻¹ − v`. -/
theorem standardCoeff_heckeGenerator_mul_self_simple (i : B) :
    cs.standardCoeff (cs.heckeGenerator i * cs.heckeGenerator i) (cs.simple i) = T (-1) - T 1 := by
  rw [standardCoeff, Subalgebra.coe_mul, Module.End.mul_apply, coe_heckeGenerator,
    heckeOperator_single_one, heckeOperator_single_simple]
  simp [(simple_ne_one cs i).symm]

/-- `b_s δ_e = δ_s + v δ_e` and `b_s δ_s = δ_e + v⁻¹ δ_s`, as one formula on `a δ_e + c δ_s`. -/
theorem klGenerator_apply (i : B) (a c : ℤ[T;T⁻¹]) :
    (cs.klGenerator i : Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹]))
        (Finsupp.single 1 a + Finsupp.single (cs.simple i) c) =
      Finsupp.single 1 (T 1 * a + c) + Finsupp.single (cs.simple i) (a + c * T (-1)) := by
  have hs := simple_ne_one cs i
  simp only [klGenerator, Subalgebra.coe_add, Subalgebra.coe_algebraMap, LinearMap.add_apply,
    Module.algebraMap_end_apply, map_add, heckeGenerator, heckeOperator_single_one,
    heckeOperator_single_simple, Finsupp.smul_single, smul_eq_mul]
  ext w
  simp only [Finsupp.add_apply, Finsupp.single_apply]
  by_cases h1 : (1 : W) = w <;> by_cases h2 : cs.simple i = w
  · exact absurd (h1.trans h2.symm) hs.symm
  all_goals simp only [h1, h2, if_true, if_false]; ring_nf

/-- The Bott–Samelson element of the empty sequence is `1`. -/
theorem klMonomial_nil : cs.klMonomial [] = 1 := by
  simp [klMonomial]

theorem klMonomial_pair_apply (i : B) :
    (cs.klMonomial [i, i] : Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹])) (Finsupp.single 1 1) =
      Finsupp.single 1 (T 2 + 1) + Finsupp.single (cs.simple i) (T 1 + T (-1)) := by
  have e : (Finsupp.single 1 1 : W →₀ ℤ[T;T⁻¹]) =
      Finsupp.single 1 1 + Finsupp.single (cs.simple i) 0 := by simp
  simp only [klMonomial, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    Subalgebra.coe_mul, Module.End.mul_apply]
  rw [e, klGenerator_apply, klGenerator_apply]
  congr 2
  · simp only [mul_one, add_zero, zero_mul, ← T_add]; norm_num
  · simp only [mul_one, add_zero, zero_mul, one_mul]

/-- The Bott–Samelson element `b_s b_s = (v² + 1) + (v + v⁻¹) h_s`: its coefficient at `h_e` is
`v² + 1`. -/
theorem standardCoeff_klMonomial_pair_one (i : B) :
    cs.standardCoeff (cs.klMonomial [i, i]) 1 = T 2 + 1 := by
  rw [standardCoeff, klMonomial_pair_apply]
  simp [simple_ne_one cs i]

/-- The Bott–Samelson element `b_s b_s = (v² + 1) + (v + v⁻¹) h_s`: its coefficient at `h_s` is
`v + v⁻¹`. -/
theorem standardCoeff_klMonomial_pair_simple (i : B) :
    cs.standardCoeff (cs.klMonomial [i, i]) (cs.simple i) = T 1 + T (-1) := by
  rw [standardCoeff, klMonomial_pair_apply]
  simp [(simple_ne_one cs i).symm]

/-- Every bar involution fixes the Kazhdan–Lusztig generator `b_s = h_s + v`. -/
theorem heckeBarInvolution_klGenerator (d : cs.HeckeBarInvolution) (i : B) :
    d.toRingHom (cs.klGenerator i) = cs.klGenerator i := by
  rw [klGenerator, map_add, d.map_heckeGenerator', d.map_algebraMap', coe_heckeUnit_inv,
    invert_T, add_assoc, ← map_add]
  congr 2
  ring

/-- No bar involution fixes the standard generator `h_s`. -/
theorem heckeBarInvolution_heckeGenerator_ne (d : cs.HeckeBarInvolution) (i : B) :
    d.toRingHom (cs.heckeGenerator i) ≠ cs.heckeGenerator i := fun h ↦ by
  rw [d.map_heckeGenerator', coe_heckeUnit_inv] at h
  have h2 : cs.standardCoeff (cs.heckeGenerator i + algebraMap ℤ[T;T⁻¹] _ (T 1 - T (-1))) 1 =
      cs.standardCoeff (cs.heckeGenerator i) 1 := by rw [h]
  rw [standardCoeff_add, standardCoeff_algebraMap, if_pos rfl, add_eq_left] at h2
  exact T_one_sub_T_neg_one_ne_zero h2

end General

section RankOne

variable {W : Type*} [Group W] {M : CoxeterMatrix Unit} (cs : CoxeterSystem M W)

theorem eq_one_or_eq_simple (w : W) : w = 1 ∨ w = cs.simple () := by
  obtain ⟨l, rfl⟩ := cs.wordProd_surjective w
  induction l with
  | nil => exact Or.inl cs.wordProd_nil
  | cons i l ih =>
    rw [cs.wordProd_cons]
    rcases ih with h | h <;> rw [h]
    · exact Or.inr (mul_one _)
    · exact Or.inl (cs.simple_mul_simple_self ())

/-- The semilinear involution `Θ` of `A[W]`, `Θ(a δ_w) = ā Θ(δ_w)`, `Θ(δ_e) = δ_e`,
`Θ(δ_s) = δ_s + (v − v⁻¹) δ_e = h_s⁻¹ δ_e`. -/
def theta (x : W →₀ ℤ[T;T⁻¹]) : W →₀ ℤ[T;T⁻¹] :=
  Finsupp.mapRange (fun p : ℤ[T;T⁻¹] ↦ invert p) (map_zero invert) x +
    Finsupp.single 1 ((T 1 - T (-1)) * invert (x (cs.simple ())))

theorem theta_apply (x : W →₀ ℤ[T;T⁻¹]) (w : W) :
    theta cs x w =
      invert (x w) + if w = 1 then (T 1 - T (-1)) * invert (x (cs.simple ())) else 0 := by
  simp [theta, Finsupp.single_apply, eq_comm]

theorem theta_theta (x : W →₀ ℤ[T;T⁻¹]) : theta cs (theta cs x) = x := by
  refine Finsupp.ext fun w ↦ ?_
  have hs : theta cs x (cs.simple ()) = invert (x (cs.simple ())) := by
    rw [theta_apply, if_neg (simple_ne_one cs ()), add_zero]
  have hi : ∀ p : ℤ[T;T⁻¹], invert (invert p) = p := fun p ↦ involutive_invert p
  rw [theta_apply, hs, theta_apply]
  by_cases hw : w = 1
  · rw [if_pos hw, if_pos hw, map_add, hi, map_mul, hi, map_sub, invert_T, invert_T, neg_neg]
    ring
  · rw [if_neg hw, if_neg hw, add_zero, add_zero, hi]

theorem theta_add (x y : W →₀ ℤ[T;T⁻¹]) : theta cs (x + y) = theta cs x + theta cs y := by
  refine Finsupp.ext fun w ↦ ?_
  simp only [theta_apply, Finsupp.add_apply, map_add]
  split_ifs <;> ring

theorem theta_smul (a : ℤ[T;T⁻¹]) (x : W →₀ ℤ[T;T⁻¹]) :
    theta cs (a • x) = invert a • theta cs x := by
  refine Finsupp.ext fun w ↦ ?_
  simp only [theta_apply, Finsupp.smul_apply, smul_eq_mul, map_mul]
  split_ifs <;> ring

theorem theta_zero : theta cs 0 = 0 := by
  refine Finsupp.ext fun w ↦ ?_
  simp [theta_apply]

/-- Conjugation by `Θ` on `End_A(A[W])`, a ring endomorphism. -/
def conjTheta :
    Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹]) →+* Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹]) where
  toFun φ :=
    { toFun := fun x ↦ theta cs (φ (theta cs x))
      map_add' := fun x y ↦ by simp only [theta_add, map_add]
      map_smul' := fun a x ↦ by
        simp only [theta_smul, map_smul, RingHom.id_apply]
        rw [involutive_invert a] }
  map_one' := LinearMap.ext fun x ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Module.End.one_apply, theta_theta]
  map_mul' φ ψ := LinearMap.ext fun x ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Module.End.mul_apply, theta_theta]
  map_zero' := LinearMap.ext fun x ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply, theta_zero]
  map_add' φ ψ := LinearMap.ext fun x ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, theta_add]

theorem conjTheta_apply (φ : Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹])) (x : W →₀ ℤ[T;T⁻¹]) :
    conjTheta cs φ x = theta cs (φ (theta cs x)) := rfl

theorem conjTheta_algebraMap (a : ℤ[T;T⁻¹]) :
    conjTheta cs (algebraMap ℤ[T;T⁻¹] _ a) = algebraMap ℤ[T;T⁻¹] _ (invert a) :=
  LinearMap.ext fun x ↦ by
    rw [conjTheta_apply, Module.algebraMap_end_apply, Module.algebraMap_end_apply, theta_smul,
      theta_theta]

theorem theta_single_one (a : ℤ[T;T⁻¹]) :
    theta cs (Finsupp.single 1 a) = Finsupp.single 1 (invert a) := by
  have hs := simple_ne_one cs ()
  refine Finsupp.ext fun w ↦ ?_
  rw [theta_apply]
  by_cases hw : w = 1
  · subst hw; simp [hs.symm]
  · simp [hw]

theorem theta_single_simple (a : ℤ[T;T⁻¹]) :
    theta cs (Finsupp.single (cs.simple ()) a) =
      Finsupp.single (cs.simple ()) (invert a) + Finsupp.single 1 ((T 1 - T (-1)) * invert a) := by
  have hs := simple_ne_one cs ()
  refine Finsupp.ext fun w ↦ ?_
  rw [theta_apply]
  by_cases hw : w = 1
  · subst hw; simp [hs.symm]
  · by_cases hw' : w = cs.simple ()
    · subst hw'; simp [hs]
    · simp [hw, hw']

theorem conjTheta_heckeOperator (i : Unit) :
    conjTheta cs (cs.heckeOperator i) =
      cs.heckeOperator i + algebraMap ℤ[T;T⁻¹] _ (T 1 - T (-1)) := by
  obtain ⟨⟩ := i
  have hs := simple_ne_one cs ()
  refine Finsupp.lhom_ext' fun w ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, conjTheta_apply, LinearMap.add_apply,
    Module.algebraMap_end_apply]
  rcases eq_one_or_eq_simple cs w with rfl | rfl
  · rw [theta_single_one, map_one, heckeOperator_single_one, theta_single_simple, map_one]
    simp [Finsupp.smul_single]
  · rw [theta_single_simple, map_one, map_add, heckeOperator_single_simple,
      heckeOperator_single_one]
    refine Finsupp.ext fun w ↦ ?_
    rw [theta_apply]
    by_cases hw : w = 1
    · subst hw
      simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, if_true, if_neg hs,
        if_neg hs.symm, smul_eq_mul, map_add, map_sub, map_one, invert_T, neg_neg, mul_one, one_mul,
        mul_zero, add_zero, zero_add]
      ring
    · by_cases hw' : w = cs.simple ()
      · subst hw'
        simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, if_true, if_neg hs,
          if_neg hs.symm, smul_eq_mul, map_add, map_sub, invert_T, neg_neg, mul_one, one_mul,
          add_zero, zero_add]
        ring
      · simp [hw, hw']

theorem conjTheta_mem {φ : Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹])} (hφ : φ ∈ cs.heckeAlgebra) :
    conjTheta cs φ ∈ cs.heckeAlgebra := by
  unfold heckeAlgebra at hφ ⊢
  refine Algebra.adjoin_induction (fun x hx ↦ ?_) (fun r ↦ ?_) (fun x y _ _ hx hy ↦ ?_)
    (fun x y _ _ hx hy ↦ ?_) hφ
  · obtain ⟨i, rfl⟩ := hx
    rw [conjTheta_heckeOperator]
    exact add_mem (Algebra.subset_adjoin ⟨i, rfl⟩) (Subalgebra.algebraMap_mem _ _)
  · rw [conjTheta_algebraMap]; exact Subalgebra.algebraMap_mem _ _
  · rw [map_add]; exact add_mem hx hy
  · rw [map_mul]; exact mul_mem hx hy

/-- The bar involution of a rank-one Hecke algebra: conjugation by `Θ`. -/
def rankOneBar : cs.HeckeBarInvolution where
  toFun x := ⟨conjTheta cs x, conjTheta_mem cs x.2⟩
  map_one' := Subtype.ext (map_one (conjTheta cs))
  map_mul' x y := Subtype.ext <| by
    simp only [Subalgebra.coe_mul]; exact map_mul (conjTheta cs) _ _
  map_zero' := Subtype.ext (map_zero (conjTheta cs))
  map_add' x y := Subtype.ext <| by
    simp only [Subalgebra.coe_add]; exact map_add (conjTheta cs) _ _
  map_algebraMap' a := Subtype.ext <| by
    show conjTheta cs ((algebraMap ℤ[T;T⁻¹] cs.heckeAlgebra a : cs.heckeAlgebra) :
        Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹])) =
      ((algebraMap ℤ[T;T⁻¹] cs.heckeAlgebra (invert a) : cs.heckeAlgebra) :
        Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹]))
    rw [Subalgebra.coe_algebraMap, Subalgebra.coe_algebraMap, conjTheta_algebraMap]
  map_heckeGenerator' i := Subtype.ext <| by
    show conjTheta cs (cs.heckeGenerator i : Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹])) =
      ((((cs.heckeUnit i)⁻¹ : cs.heckeAlgebraˣ) : cs.heckeAlgebra) :
        Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹]))
    rw [coe_heckeUnit_inv, Subalgebra.coe_add, Subalgebra.coe_algebraMap, coe_heckeGenerator]
    exact conjTheta_heckeOperator cs i

/-- In rank one a bar involution exists. -/
theorem nonempty_heckeBarInvolution : Nonempty cs.HeckeBarInvolution := ⟨rankOneBar cs⟩

/-- The rank-one family `c_e = 1`, `c_s = b_s = h_s + v`. -/
def rankOneKL (w : W) : cs.heckeAlgebra := if w = 1 then 1 else cs.klGenerator ()

theorem standardCoeff_one (y : W) : cs.standardCoeff 1 y = if y = 1 then 1 else 0 := by
  simpa using standardCoeff_algebraMap cs 1 y

theorem standardCoeff_klGenerator (y : W) : cs.standardCoeff (cs.klGenerator ()) y =
    if y = 1 then T 1 else if y = cs.simple () then 1 else 0 := by
  have hs := simple_ne_one cs ()
  rw [klGenerator, standardCoeff_add, standardCoeff_algebraMap, standardCoeff, coe_heckeGenerator,
    heckeOperator_single_one, Finsupp.single_apply]
  by_cases hy : y = 1
  · subst hy; simp [hs]
  · by_cases hy' : y = cs.simple ()
    · subst hy'; simp [hs]
    · simp [hy, hy', Ne.symm hy']

end RankOne

section TypeA1

/-- The Coxeter matrix of type `A₁`, on the one-point index set. -/
def coxeterMatrixA1 : CoxeterMatrix Unit where
  M := Matrix.of fun _ _ ↦ 1
  isSymm := Matrix.IsSymm.ext fun _ _ ↦ rfl
  diagonal _ := rfl
  off_diagonal _ _ h := absurd (Subsingleton.elim _ _) h

/-- The Coxeter system of type `A₁` on its Coxeter group `W = S₂`. -/
abbrev coxeterSystemA1 : CoxeterSystem coxeterMatrixA1 coxeterMatrixA1.Group :=
  coxeterMatrixA1.toCoxeterSystem

/-- The bar involution of the Hecke algebra of type `A₁` (`W = S₂`, `H = A ⊕ A h_s`): the ring
endomorphism with `v ↦ v⁻¹` and `h_s ↦ h_s⁻¹ = h_s + v − v⁻¹` (Libedinsky, §3.1). -/
def heckeBarA1 : coxeterSystemA1.HeckeBarInvolution := rankOneBar coxeterSystemA1

/-- In every Coxeter system the coefficient of `h_e` in the scalar `v` is `v`, not `v⁻¹`. Catches
a coefficient read through the bar map `v ↦ v⁻¹`.
Catalogue: rt-def-affine-hecke-algebra-4. -/
theorem standardCoeff_algebraMap_T_one :
    ∀ (B W : Type) [Group W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W),
      cs.standardCoeff (algebraMap ℤ[T;T⁻¹] cs.heckeAlgebra (T 1)) 1 = T 1 :=
  fun _ _ _ _ cs ↦ by rw [standardCoeff_algebraMap cs, if_pos rfl]

/-- Some rank-one Coxeter system (type `A₁`) has a bar involution. Catches `d(h_s) = h_s`: a
ring endomorphism semilinear for `v ↦ v⁻¹` cannot fix `h_s`, as `h_s (h_s + v − v⁻¹) = 1`.
Catalogue: rt-def-bar-involution-hecke-algebra-3. -/
theorem exists_nonempty_heckeBarInvolution :
    ∃ (W : Type) (_ : Group W) (M : CoxeterMatrix Unit) (cs : CoxeterSystem M W),
      Nonempty cs.HeckeBarInvolution :=
  ⟨_, _, _, coxeterSystemA1, ⟨heckeBarA1⟩⟩

end TypeA1

end CoxeterSystem.AffineHeckeSanity

namespace RootPairing.AffineHeckeSanity

open CoxeterSystem

section General

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N) {B : Type*} {C : CoxeterMatrix B}
  (cs : CoxeterSystem C P.affineWeylGroup)

/-- Every element of `W′` fixes the point `x`. -/
theorem apply_eq_of_mem_fixingParabolicSubgroup (x : M) {w : P.affineWeylGroup}
    (hw : w ∈ P.fixingParabolicSubgroup cs x) : (w : M ≃ᵃ[R] M) x = x := by
  unfold fixingParabolicSubgroup parabolicSubgroup at hw
  induction hw using Subgroup.closure_induction with
  | mem g hg => obtain ⟨b, hb, rfl⟩ := hg; exact hb
  | one => simp
  | mul g g' _ _ hg hg' =>
    rw [Subgroup.coe_mul, AffineEquiv.coe_mul, Function.comp_apply, hg', hg]
  | inv g _ hg =>
    rw [Subgroup.coe_inv, AffineEquiv.inv_def, AffineEquiv.symm_apply_eq, hg]

/-- A simple reflection moving `x` does not lie in `W′`. -/
theorem simple_notMem_fixingParabolicSubgroup (x : M) (b : B)
    (hb : ((cs.simple b : P.affineWeylGroup) : M ≃ᵃ[R] M) x ≠ x) :
    cs.simple b ∉ P.fixingParabolicSubgroup cs x :=
  fun h ↦ hb (apply_eq_of_mem_fixingParabolicSubgroup P cs x h)

/-- The translation by `m β` lies in `W_a`: it is `s_{β,m} s_{β,0}`. -/
theorem constVAdd_mem_affineWeylGroup {ι R M N : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) (i : ι) (m : ℤ) :
    AffineEquiv.constVAdd R M (m • P.root i) ∈ P.affineWeylGroup := by
  have e : P.affineReflection i m * P.affineReflection i 0 =
      AffineEquiv.constVAdd R M (m • P.root i) := by
    ext x
    simp [reflection_same, vadd_eq_add]
  rw [← e]
  exact mul_mem (Subgroup.subset_closure ⟨(i, m), rfl⟩) (Subgroup.subset_closure ⟨(i, 0), rfl⟩)

end General

section Affine

/-- The counterexample `W_a ≅ S₃` over `ZMod 3` is excluded: `ZMod 3` admits no structure of
ordered field (it has characteristic `3`). -/
theorem not_isStrictOrderedRing_zmod_three (o : LinearOrder (ZMod 3)) :
    ¬ @IsStrictOrderedRing (ZMod 3) _ o.toPartialOrder := fun h ↦ by
  have : CharZero (ZMod 3) := @IsStrictOrderedRing.toCharZero _ _ _ h
  exact absurd (Nat.cast_injective (R := ZMod 3) (ZMod.natCast_self 3 |>.trans Nat.cast_zero.symm))
    (by norm_num)

/-- Over an ordered field the affine Weyl group of a root pairing with a root is infinite: it
contains the translations by `m β`, `m ∈ ℤ`. -/
theorem infinite_affineWeylGroup {ι R M N : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) [Nonempty ι] : Infinite P.affineWeylGroup := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine Infinite.of_injective (fun m : ℤ ↦
    (⟨_, constVAdd_mem_affineWeylGroup P i m⟩ : P.affineWeylGroup)) fun m n h ↦ ?_
  have h0 := congrArg (fun w : P.affineWeylGroup ↦ (w : M ≃ᵃ[R] M) 0) h
  simp only [AffineEquiv.constVAdd_apply, vadd_eq_add, add_zero] at h0
  rw [← sub_eq_zero, ← sub_smul, ← Int.cast_smul_eq_zsmul R, smul_eq_zero] at h0
  rcases h0 with h0 | h0
  · exact sub_eq_zero.mp (Int.cast_eq_zero.mp h0)
  · exact absurd h0 (P.ne_zero i)

variable {ι R M N : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Finite ι]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (P : RootPairing ι R M N)
  [P.IsCrystallographic] [P.IsReduced] {B : Type*} {C : CoxeterMatrix B}
  (cs : CoxeterSystem C P.affineWeylGroup)

end Affine

section AffineA1

theorem mul_bijective : Function.Bijective (LinearMap.mul ℚ ℚ) := by
  refine ⟨fun x y h ↦ by simpa using LinearMap.congr_fun h 1, fun f ↦ ⟨f 1, ?_⟩⟩
  ext; simp

/-- The roots `±1` of `A₁` on the line. -/
def a1RootEmb : Bool ↪ ℚ := ⟨fun b ↦ bif b then 1 else -1, by
  intro a b h; cases a <;> cases b <;> first | rfl | (norm_num at h)⟩

/-- The coroots `±2` of `A₁` on the line. -/
def a1CorootEmb : Bool ↪ ℚ := ⟨fun b ↦ bif b then 2 else -2, by
  intro a b h; cases a <;> cases b <;> first | rfl | (norm_num at h)⟩

@[simp] theorem a1RootEmb_apply (b : Bool) : a1RootEmb b = bif b then 1 else -1 := rfl
@[simp] theorem a1CorootEmb_apply (b : Bool) : a1CorootEmb b = bif b then 2 else -2 := rfl

/-- The root pairing `A₁` over `ℚ` on `M = N = ℚ`: `α = 1`, `α^∨ = 2`, so `s_{α,m}(x) = m - x`. -/
def pairingA1 : RootPairing Bool ℚ ℚ ℚ where
  toLinearMap := LinearMap.mul ℚ ℚ
  isPerfPair_toLinearMap := LinearMap.IsPerfPair.of_bijective _ mul_bijective
  root := a1RootEmb
  coroot := a1CorootEmb
  root_coroot_two i := by cases i <;> norm_num
  reflectionPerm _ := Equiv.swap true false
  reflectionPerm_root i j := by
    cases i <;> cases j <;> norm_num [Equiv.swap_apply_left, Equiv.swap_apply_right]
  reflectionPerm_coroot i j := by
    cases i <;> cases j <;>
      norm_num [Equiv.swap_apply_left, Equiv.swap_apply_right]

@[simp] theorem pairingA1_root (b : Bool) : pairingA1.root b = bif b then 1 else -1 := rfl
@[simp] theorem pairingA1_coroot (b : Bool) : pairingA1.coroot b = bif b then 2 else -2 := rfl
@[simp] theorem pairingA1_toLinearMap (x y : ℚ) : pairingA1.toLinearMap x y = x * y := rfl

instance : pairingA1.IsCrystallographic where
  exists_value i j := by
    refine ⟨(bif j then 2 else -2) * (bif i then 1 else -1), ?_⟩
    cases i <;> cases j <;> simp [RootPairing.pairing, RootPairing.root']

instance : pairingA1.IsReduced where
  eq_or_eq_neg i j _ := by cases i <;> cases j <;> simp

theorem affineReflection_pairingA1 (b : Bool) (m : ℤ) (x : ℚ) :
    pairingA1.affineReflection b m x = (bif b then (m : ℚ) else -m) - x := by
  cases b <;> simp [RootPairing.reflection_apply, RootPairing.coroot'] <;> ring

/-- The affine reflection `s_{α,m}` of `A₁` as an element of `W_a`. -/
def sA1 (m : ℤ) : pairingA1.affineWeylGroup :=
  ⟨pairingA1.affineReflection true m, Subgroup.subset_closure ⟨(true, m), rfl⟩⟩

theorem sA1_apply (m : ℤ) (x : ℚ) :
    ((sA1 m : pairingA1.affineWeylGroup) : ℚ ≃ᵃ[ℚ] ℚ) x = m - x := by
  show pairingA1.affineReflection true m x = _
  rw [affineReflection_pairingA1]; rfl

theorem sA1_mul_self (m : ℤ) : sA1 m * sA1 m = 1 := by
  refine Subtype.ext (AffineEquiv.ext fun x ↦ ?_)
  simp only [Subgroup.coe_mul, AffineEquiv.coe_mul, Function.comp_apply, sA1_apply,
    OneMemClass.coe_one, AffineEquiv.coe_one, id_eq]
  ring

/-- The infinite dihedral group `⟨s₀, s₁ | s₀² = s₁² = 1⟩` maps to `W_a`, `s_i ↦ s_{α,i}`. -/
def toAffineA1 : CoxeterMatrix.infiniteDihedral.Group →* pairingA1.affineWeylGroup :=
  CoxeterMatrix.infiniteDihedral.toCoxeterSystem.lift ⟨fun i ↦ sA1 (i : ℕ), by
    intro i i'
    by_cases h : i = i'
    · subst h; simp [CoxeterMatrix.infiniteDihedral, sA1_mul_self]
    · simp [CoxeterMatrix.infiniteDihedral, h]⟩

/-- The simple reflection `s_i` of the infinite dihedral group. -/
abbrev uSimple (i : Fin 2) : CoxeterMatrix.infiniteDihedral.Group :=
  CoxeterMatrix.infiniteDihedral.toCoxeterSystem.simple i

theorem toAffineA1_simple (i : Fin 2) : toAffineA1 (uSimple i) = sA1 (i : ℕ) :=
  CoxeterSystem.lift_apply_simple _ _ i

/-- The translation `t = s₁ s₀`. -/
abbrev uT : CoxeterMatrix.infiniteDihedral.Group := uSimple 1 * uSimple 0

theorem toAffineA1_uT_zpow (k : ℤ) (x : ℚ) :
    ((toAffineA1 (uT ^ k) : pairingA1.affineWeylGroup) : ℚ ≃ᵃ[ℚ] ℚ) x = k + x := by
  have ht : ((toAffineA1 uT : pairingA1.affineWeylGroup) : ℚ ≃ᵃ[ℚ] ℚ) =
      AffineEquiv.constVAdd ℚ ℚ (1 : ℚ) := by
    ext x
    simp only [map_mul, toAffineA1_simple, Subgroup.coe_mul, AffineEquiv.coe_mul,
      Function.comp_apply, sA1_apply, AffineEquiv.constVAdd_apply, vadd_eq_add]
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, Int.cast_zero, Int.cast_one]
    ring
  rw [map_zpow, Subgroup.coe_zpow, ht, ← AffineEquiv.constVAdd_zsmul]
  simp

theorem toAffineA1_uT_zpow_mul (k : ℤ) (x : ℚ) :
    ((toAffineA1 (uT ^ k * uSimple 0) : pairingA1.affineWeylGroup) : ℚ ≃ᵃ[ℚ] ℚ) x = k - x := by
  rw [map_mul, Subgroup.coe_mul, AffineEquiv.coe_mul, Function.comp_apply, toAffineA1_uT_zpow,
    toAffineA1_simple, sA1_apply]
  simp only [Fin.val_zero, Nat.cast_zero, Int.cast_zero]
  ring

theorem uSimple_zero_mul_uT_zpow (k : ℤ) : uSimple 0 * uT ^ k = uT ^ (-k) * uSimple 0 := by
  have hs : ∀ i, uSimple i * uSimple i = 1 := fun i ↦ by simp
  have h1 : uSimple 0 * uT * (uSimple 0)⁻¹ = uT⁻¹ := by
    rw [inv_eq_of_mul_eq_one_right (hs 0), mul_inv_rev, inv_eq_of_mul_eq_one_right (hs 0),
      inv_eq_of_mul_eq_one_right (hs 1), mul_assoc, mul_assoc, hs 0, mul_one]
  have h0 : (uSimple 0)⁻¹ = uSimple 0 := inv_eq_of_mul_eq_one_right (hs 0)
  have h2 := conj_zpow (a := uSimple 0) (b := uT) (i := k)
  rw [h1, inv_zpow', h0] at h2
  rw [h2, mul_assoc (uSimple 0 * uT ^ k), hs 0, mul_one]

/-- Normal form in the infinite dihedral group: every element is `t^k` or `t^k s₀`. -/
theorem exists_normalForm (w : CoxeterMatrix.infiniteDihedral.Group) :
    ∃ k : ℤ, w = uT ^ k ∨ w = uT ^ k * uSimple 0 := by
  induction w using CoxeterMatrix.infiniteDihedral.toCoxeterSystem.simple_induction_left with
  | one => exact ⟨0, Or.inl (zpow_zero _).symm⟩
  | mul_simple_left w i ih =>
    have hs : ∀ i, uSimple i * uSimple i = 1 := fun i ↦ by simp
    have h1 : uSimple 1 = uT * uSimple 0 := by rw [mul_assoc, hs 0, mul_one]
    obtain ⟨k, rfl | rfl⟩ := ih <;> fin_cases i
    · exact ⟨-k, Or.inr (uSimple_zero_mul_uT_zpow k)⟩
    · refine ⟨1 - k, Or.inr ?_⟩
      show uSimple 1 * uT ^ k = _
      rw [h1, mul_assoc, uSimple_zero_mul_uT_zpow, ← mul_assoc, ← zpow_one_add, sub_eq_add_neg]
    · refine ⟨-k, Or.inl ?_⟩
      show uSimple 0 * (uT ^ k * uSimple 0) = _
      rw [← mul_assoc, uSimple_zero_mul_uT_zpow, mul_assoc, hs 0, mul_one]
    · refine ⟨1 - k, Or.inl ?_⟩
      show uSimple 1 * (uT ^ k * uSimple 0) = _
      rw [h1, mul_assoc uT, ← mul_assoc (uSimple 0) (uT ^ k), uSimple_zero_mul_uT_zpow,
        mul_assoc (uT ^ (-k)), hs 0, mul_one, ← zpow_one_add, sub_eq_add_neg]

theorem toAffineA1_injective : Function.Injective toAffineA1 := by
  refine (injective_iff_map_eq_one _).mpr fun w hw ↦ ?_
  have hw' : ∀ x : ℚ, ((toAffineA1 w : pairingA1.affineWeylGroup) : ℚ ≃ᵃ[ℚ] ℚ) x = x := by
    intro x; rw [hw]; rfl
  obtain ⟨k, rfl | rfl⟩ := exists_normalForm w
  · have := hw' 0
    rw [toAffineA1_uT_zpow, add_zero, Int.cast_eq_zero] at this
    rw [this, zpow_zero]
  · have h0 := hw' 0
    have h1 := hw' 1
    rw [toAffineA1_uT_zpow_mul] at h0 h1
    linarith

theorem toAffineA1_surjective : Function.Surjective toAffineA1 := by
  have hle :
      pairingA1.affineWeylGroup ≤ toAffineA1.range.map pairingA1.affineWeylGroup.subtype := by
    refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨⟨b, m⟩, rfl⟩
    refine ⟨toAffineA1 (uT ^ (bif b then m else -m) * uSimple 0), ⟨_, rfl⟩, ?_⟩
    ext x
    simp only [Subgroup.coe_subtype, toAffineA1_uT_zpow_mul, affineReflection_pairingA1]
    cases b <;> simp
  intro w
  obtain ⟨_, ⟨g, rfl⟩, hg⟩ := hle w.2
  exact ⟨g, Subtype.ext hg⟩

/-- The infinite dihedral Coxeter system on the affine Weyl group of `A₁`: `W_a` with the simple
reflections `s_{α,0}(x) = -x` and `s_{α,1}(x) = 1 - x`. -/
def coxeterSystemAffA1 : CoxeterSystem CoxeterMatrix.infiniteDihedral pairingA1.affineWeylGroup :=
  ⟨(MulEquiv.ofBijective toAffineA1 ⟨toAffineA1_injective, toAffineA1_surjective⟩).symm⟩

theorem coxeterSystemAffA1_simple (i : Fin 2) : coxeterSystemAffA1.simple i = sA1 (i : ℕ) :=
  toAffineA1_simple i

/-- In affine `A₁`, `W′(0)` is the subgroup `{1, s_{α,0}}` generated by `s_{α,0}` (the finite Weyl
group): `s_{α,0}` fixes `0`, `s_{α,1}` does not. -/
theorem fixingParabolicSubgroup_affA1_zero :
    pairingA1.fixingParabolicSubgroup coxeterSystemAffA1 0 =
      Subgroup.zpowers (coxeterSystemAffA1.simple 0) := by
  have h : {b | ((coxeterSystemAffA1.simple b : pairingA1.affineWeylGroup) : ℚ ≃ᵃ[ℚ] ℚ) 0 = 0} =
      {0} := by
    ext b
    fin_cases b <;> simp [coxeterSystemAffA1_simple, sA1_apply]
  rw [fixingParabolicSubgroup, h, parabolicSubgroup, Set.image_singleton,
    Subgroup.zpowers_eq_closure]

/-- In affine `A₁`, `W′(1/4) = ⊥`: the point `1/4` lies in the open alcove `(0, 1/2)` and is fixed
by no simple reflection. -/
theorem fixingParabolicSubgroup_affA1_quarter :
    pairingA1.fixingParabolicSubgroup coxeterSystemAffA1 (1 / 4) = ⊥ := by
  have h : {b | ((coxeterSystemAffA1.simple b : pairingA1.affineWeylGroup) : ℚ ≃ᵃ[ℚ] ℚ) (1 / 4) =
      1 / 4} = ∅ := by
    ext b
    fin_cases b <;> simp [coxeterSystemAffA1_simple, sA1_apply] <;> norm_num
  rw [fixingParabolicSubgroup, h, parabolicSubgroup, Set.image_empty, Subgroup.closure_empty]

/-- In affine `A₁`, at `ρ = α / 2 = 1/2` the subgroup is `⟨s_{α,1}⟩`: `s_{α,1}(x) = 1 - x` fixes
`1/2`, `s_{α,0}(x) = -x` moves it. If `A⁺ = (0, 1/2)`,
`⟨s_{α,1}⟩` is Lusztig's `W′` (`1/2` is the vertex of the alcove `(0, 1/2)` shared with
its image under `s_{α,1}`); in `A₂` the same reading at `ρ` gives `⊥` (see
`regime_a2_moves_rho`). -/
theorem fixingParabolicSubgroup_affA1_half :
    pairingA1.fixingParabolicSubgroup coxeterSystemAffA1 (1 / 2) =
      Subgroup.zpowers (coxeterSystemAffA1.simple 1) := by
  have h : {b | ((coxeterSystemAffA1.simple b : pairingA1.affineWeylGroup) : ℚ ≃ᵃ[ℚ] ℚ) (1 / 2) =
      1 / 2} = {1} := by
    ext b
    fin_cases b <;> simp [coxeterSystemAffA1_simple, sA1_apply] <;> norm_num
  rw [fixingParabolicSubgroup, h, parabolicSubgroup, Set.image_singleton,
    Subgroup.zpowers_eq_closure]

/-- Some simple reflection moving a point lies outside `W′` of that point (affine `A₁`,
`s_{α,1}` and `0`). Catches `W′` generated by the simple reflections moving the point.
Catalogue: rt-def-parabolic-subgroup-w-affine-weyl-group. -/
theorem exists_simple_notMem_fixingParabolicSubgroup :
    ∃ (P : RootPairing Bool ℚ ℚ ℚ) (B : Type) (C : CoxeterMatrix B)
      (cs : CoxeterSystem C P.affineWeylGroup) (x : ℚ) (b : B),
      ((cs.simple b : P.affineWeylGroup) : ℚ ≃ᵃ[ℚ] ℚ) x ≠ x ∧
        cs.simple b ∉ P.fixingParabolicSubgroup cs x := by
  have h : ((coxeterSystemAffA1.simple 1 : pairingA1.affineWeylGroup) : ℚ ≃ᵃ[ℚ] ℚ) 0 ≠ 0 := by
    rw [coxeterSystemAffA1_simple, sA1_apply]; norm_num
  exact ⟨pairingA1, _, _, coxeterSystemAffA1, 0, 1, h,
    simple_notMem_fixingParabolicSubgroup _ _ _ _ h⟩

end AffineA1

section RegimeA2

/-- The dot pairing `⟨x, y⟩ = x₁ y₁ + x₂ y₂` on `ℚ²`. -/
def a2Dot : ℚ × ℚ →ₗ[ℚ] ℚ × ℚ →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ (fun x y => x.1 * y.1 + x.2 * y.2)
    (fun _ _ _ => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

/-- `a2Dot x y = x₁ y₁ + x₂ y₂`. -/
theorem a2Dot_apply (x y : ℚ × ℚ) : a2Dot x y = x.1 * y.1 + x.2 * y.2 := rfl

/-- The dot pairing on `ℚ²` is perfect. -/
theorem a2Dot_isPerfPair : a2Dot.IsPerfPair := by
  refine LinearMap.IsPerfPair.of_injective (fun x y h => ?_) (fun x y h => ?_)
  · have h1 := LinearMap.congr_fun h (1, 0)
    have h2 := LinearMap.congr_fun h (0, 1)
    simp only [a2Dot_apply, mul_one, mul_zero, add_zero, zero_add] at h1 h2
    exact Prod.ext h1 h2
  · have h1 := LinearMap.congr_fun h (1, 0)
    have h2 := LinearMap.congr_fun h (0, 1)
    simp only [LinearMap.flip_apply, a2Dot_apply, one_mul, zero_mul, add_zero,
      zero_add] at h1 h2
    exact Prod.ext h1 h2

/-- The roots of `A₂` in the basis of simple roots: `α, β, α + β, -α, -β, -α - β`. -/
def a2RootFun : Fin 6 → ℚ × ℚ
  | 0 => (1, 0) | 1 => (0, 1) | 2 => (1, 1) | 3 => (-1, 0) | 4 => (0, -1) | 5 => (-1, -1)

/-- The coroots of `A₂` under the dot pairing: `α^∨ = (2, -1)`, `β^∨ = (-1, 2)`, … -/
def a2CorootFun : Fin 6 → ℚ × ℚ
  | 0 => (2, -1) | 1 => (-1, 2) | 2 => (1, 1) | 3 => (-2, 1) | 4 => (1, -2) | 5 => (-1, -1)

/-- The reflections of `A₂` as maps of the six indices (`s_α`, `s_β`, `s_{α+β}`). -/
def a2PermFun (i j : Fin 6) : Fin 6 :=
  match i.val % 3, j with
  | 0, 0 => 3 | 0, 1 => 2 | 0, 2 => 1 | 0, 3 => 0 | 0, 4 => 5 | 0, 5 => 4
  | 1, 0 => 2 | 1, 1 => 4 | 1, 2 => 0 | 1, 3 => 5 | 1, 4 => 1 | 1, 5 => 3
  | _, 0 => 4 | _, 1 => 3 | _, 2 => 5 | _, 3 => 1 | _, 4 => 0 | _, 5 => 2

/-- Each reflection of `A₂` is an involution of the indices. -/
theorem a2PermFun_invol : ∀ i j, a2PermFun i (a2PermFun i j) = j := by decide

/-- The roots of `A₂`. -/
def a2Root : Fin 6 ↪ ℚ × ℚ := ⟨a2RootFun, by decide⟩

/-- The coroots of `A₂`. -/
def a2Coroot : Fin 6 ↪ ℚ × ℚ := ⟨a2CorootFun, by decide⟩

/-- The reflections of `A₂` as permutations of the indices. -/
def a2Perm (i : Fin 6) : Fin 6 ≃ Fin 6 :=
  ⟨a2PermFun i, a2PermFun i, a2PermFun_invol i, a2PermFun_invol i⟩

/-- The reflections of `A₂` permute its roots. -/
theorem a2_reflection_root : ∀ i j : Fin 6,
    a2RootFun j - a2Dot (a2RootFun j) (a2CorootFun i) • a2RootFun i =
      a2RootFun (a2PermFun i j) := by
  decide +kernel

/-- The coreflections of `A₂` permute its coroots. -/
theorem a2_reflection_coroot : ∀ i j : Fin 6,
    a2CorootFun j - a2Dot (a2RootFun i) (a2CorootFun j) • a2CorootFun i =
      a2CorootFun (a2PermFun i j) := by
  decide +kernel

/-- The root system `A₂` over `ℚ`, on `M = N = ℚ²` with the dot pairing. -/
def pairingA2 : RootPairing (Fin 6) ℚ (ℚ × ℚ) (ℚ × ℚ) where
  toLinearMap := a2Dot
  isPerfPair_toLinearMap := a2Dot_isPerfPair
  root := a2Root
  coroot := a2Coroot
  root_coroot_two i := by
    show a2Dot (a2RootFun i) (a2CorootFun i) = 2
    rw [a2Dot_apply]
    fin_cases i <;> norm_num [a2RootFun, a2CorootFun]
  reflectionPerm := a2Perm
  reflectionPerm_root := a2_reflection_root
  reflectionPerm_coroot := a2_reflection_coroot

/-- `ρ = α + β` is half the sum of the positive roots of `A₂`: the three positive roots sum to
`2 • (1, 1)`. -/
theorem pairingA2_two_smul_rho :
    pairingA2.root 0 + pairingA2.root 1 + pairingA2.root 2 = (2 : ℚ) • ((1, 1) : ℚ × ℚ) := by
  show a2RootFun 0 + a2RootFun 1 + a2RootFun 2 = _
  ext <;> norm_num [a2RootFun]

/-- In `A₂` over `ℚ`, each of the affine reflections `s_{α,0}`, `s_{β,0}`, `s_{θ,1}` in the walls
of the fundamental alcove moves `ρ = α + β`, and `⟨ρ, θ^∨⟩ = 2`, so `ρ` lies outside the closed
fundamental alcove `{x | 0 ≤ ⟨x, γ^∨⟩ ≤ 1 for γ > 0}`. For a Coxeter system on `W_a` with these
simple reflections, `fixingParabolicSubgroup` at `ρ` is `⊥`, while Lusztig's `W′` is conjugate
to the finite Weyl group: identifying `W′` with the parabolic subgroup fixing `ρ` fails in `A₂`.
See more: Lusztig, *Singularities, character formulas, and a q-analog of weight multiplicities*,
§7, unnumbered (prose after the construction of `M`), p. 220.
Catalogue: rt-def-parabolic-subgroup-w-affine-weyl-group. -/
theorem regime_a2_moves_rho :
    pairingA2.affineReflection 0 0 (1, 1) ≠ (1, 1) ∧
      pairingA2.affineReflection 1 0 (1, 1) ≠ (1, 1) ∧
      pairingA2.affineReflection 2 1 (1, 1) ≠ (1, 1) ∧
      pairingA2.coroot' 2 (1, 1) = 2 := by
  have hc : ∀ i, pairingA2.coroot' i (1, 1) = a2Dot (1, 1) (a2CorootFun i) := fun _ ↦ rfl
  have hr : ∀ i, pairingA2.root i = a2RootFun i := fun _ ↦ rfl
  simp only [affineReflection_apply, reflection_apply, hc, hr, a2Dot_apply, a2RootFun,
    a2CorootFun]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [Prod.ext_iff]

end RegimeA2

end RootPairing.AffineHeckeSanity
