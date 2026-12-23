import Canon.Algebra.Lie.Extension.Cocycle
import Canon.RepresentationTheory.GeometricLanglands.KacMoody.Central
import Canon.RepresentationTheory.GeometricLanglands.KacMoody.VectorField

universe u v w

open scoped TensorProduct
open LieModule.Cohomology LaurentSeries

namespace Matrix

variable (k : Type u) [Field k]

def bandMatrices : Submodule k (Matrix ℤ ℤ k) where
  carrier := {A | ∃ N : ℕ, ∀ i j, (N : ℤ) < |i - j| → A i j = 0}
  add_mem' := by
    rintro A B ⟨N, hN⟩ ⟨M, hM⟩
    refine ⟨max N M, fun i j h => ?_⟩
    rw [Matrix.add_apply, hN i j (lt_of_le_of_lt (by exact_mod_cast le_max_left N M) h),
      hM i j (lt_of_le_of_lt (by exact_mod_cast le_max_right N M) h), add_zero]
  zero_mem' := ⟨0, fun _ _ _ => rfl⟩
  smul_mem' := by
    rintro c A ⟨N, hN⟩
    exact ⟨N, fun i j h => by rw [Matrix.smul_apply, hN i j h, smul_zero]⟩

def blockTraceTerm (A B : Matrix ℤ ℤ k) (p : ℤ × ℤ) : k :=
  if p.1 < 0 ∧ 0 ≤ p.2 then A p.1 p.2 * B p.2 p.1 else 0

noncomputable def blockTraceForm : LinearMap.BilinForm k (bandMatrices k) :=
  have hfin (A : bandMatrices k) (B : Matrix ℤ ℤ k) :
      (Function.support (blockTraceTerm k A B)).Finite := by
    obtain ⟨N, hN⟩ := A.2
    refine ((Set.finite_Icc (-(N : ℤ)) 0).prod (Set.finite_Icc 0 (N : ℤ))).subset fun p hp => ?_
    rw [Function.mem_support, blockTraceTerm] at hp
    split_ifs at hp with hc
    · have h3 := abs_le.mp (not_lt.mp fun h => hp (by rw [hN _ _ h, zero_mul]))
      exact ⟨⟨by linarith, hc.1.le⟩, ⟨hc.2, by linarith⟩⟩
    · exact absurd rfl hp
  LinearMap.mk₂ k (fun A B => ∑ᶠ p, blockTraceTerm k A B p)
    (fun A A' B => by
      rw [← finsum_add_distrib (hfin A B) (hfin A' B)]
      exact finsum_congr fun p => by
        simp only [blockTraceTerm]
        split_ifs <;> simp only [Submodule.coe_add, Matrix.add_apply, add_mul, add_zero])
    (fun c A B => by
      rw [smul_eq_mul, mul_finsum]
      exact finsum_congr fun p => by
        simp only [blockTraceTerm]
        split_ifs <;> simp only [Submodule.coe_smul, Matrix.smul_apply, smul_eq_mul, mul_assoc,
          mul_zero])
    (fun A B B' => by
      rw [← finsum_add_distrib (hfin A B) (hfin A B')]
      exact finsum_congr fun p => by
        simp only [blockTraceTerm]
        split_ifs <;> simp only [Submodule.coe_add, Matrix.add_apply, mul_add, add_zero])
    (fun c A B => by
      rw [smul_eq_mul, mul_finsum]
      exact finsum_congr fun p => by
        simp only [blockTraceTerm]
        split_ifs <;> simp only [Submodule.coe_smul, Matrix.smul_apply, smul_eq_mul, mul_left_comm,
          mul_zero])

noncomputable def glInfinityCocycle : LinearMap.BilinForm k (bandMatrices k) :=
  blockTraceForm k - (blockTraceForm k).flip

end Matrix

namespace LieAlgebra

def AbelianLie (V : Type*) : Type _ := V

namespace AbelianLie

variable (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V]

instance : AddCommGroup (AbelianLie V) := inferInstanceAs (AddCommGroup V)
instance : Module R (AbelianLie V) := inferInstanceAs (Module R V)
instance : LieRing (AbelianLie V) where
  bracket _ _ := 0
  add_lie _ _ _ := (add_zero 0).symm
  lie_add _ _ _ := (add_zero 0).symm
  lie_self _ := rfl
  leibniz_lie _ _ _ := (add_zero 0).symm
instance : LieAlgebra R (AbelianLie V) where
  lie_smul _ _ _ := (smul_zero _).symm
def equiv : AbelianLie V ≃ₗ[R] V := LinearEquiv.refl R V

variable {R V}

def twoCocycleOfAlternating (B : LinearMap.BilinForm R V) (hB : ∀ x, B x x = 0) :
    twoCocycle R (AbelianLie V) (TrivialLieModule R (AbelianLie V) R) where
  val := ⟨(B.compl₁₂ (equiv R V).toLinearMap (equiv R V).toLinearMap).compr₂
    (TrivialLieModule.equiv R (AbelianLie V) R).symm.toLinearMap, fun x => by
      simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, hB, map_zero]⟩
  property := (mem_twoCocycle_iff_of_trivial R _ _ _).mpr fun x y z => by
    have h (a b : AbelianLie V) : ⁅a, b⁆ = 0 := rfl
    simp only [h, map_zero, LinearMap.zero_apply, add_zero]

def lieHom {V' : Type*} [AddCommGroup V'] [Module R V'] (f : V →ₗ[R] V') :
    AbelianLie V →ₗ⁅R⁆ AbelianLie V' :=
  { (equiv R V').symm.toLinearMap ∘ₗ f ∘ₗ (equiv R V).toLinearMap with
    map_lie' := map_zero f }

@[simp]
theorem lieHom_apply {V' : Type*} [AddCommGroup V'] [Module R V'] (f : V →ₗ[R] V')
    (x : AbelianLie V) : lieHom f x = (equiv R V').symm (f (equiv R V x)) :=
  rfl

end AbelianLie

end LieAlgebra

namespace LieModule.Cohomology

variable {R L L' : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [LieRing L'] [LieAlgebra R L']

def twoCocycleComap (f : L →ₗ⁅R⁆ L') (c : twoCocycle R L' (TrivialLieModule R L' R)) :
    twoCocycle R L (TrivialLieModule R L R) where
  val := ⟨(c.1.1.compl₁₂ (f : L →ₗ[R] L') (f : L →ₗ[R] L')).compr₂
    ((TrivialLieModule.equiv R L R).symm.toLinearMap ∘ₗ
      (TrivialLieModule.equiv R L' R).toLinearMap),
    fun x => by
      simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, mem_twoCochain_iff.mp c.1.2,
        map_zero]⟩
  property := (mem_twoCocycle_iff_of_trivial R L _ _).mpr fun x y z => by
    have h := (mem_twoCocycle_iff_of_trivial R L' _ _).mp c.2 (f x) (f y) (f z)
    let e := (TrivialLieModule.equiv R L R).symm.toLinearMap ∘ₗ
      (TrivialLieModule.equiv R L' R).toLinearMap
    change e (c.1.1 (f x) (f ⁅y, z⁆)) = e (c.1.1 (f ⁅x, y⁆) (f z)) + e (c.1.1 (f y) (f ⁅x, z⁆))
    rw [← map_add, LieHom.map_lie, LieHom.map_lie, LieHom.map_lie]
    exact congrArg e h

end LieModule.Cohomology

namespace LieAlgebra

variable (k : Type u) [Field k] (g : Type v) [LieRing g] [LieAlgebra k g]
  {K : Type w} [CommRing K] [Algebra k K] (φ : K ≃ₐ[k] LaurentSeries k)

noncomputable def pointKacMoodyCocycle [CharZero k] (κ : LinearMap.BilinForm k g)
    (hκ : κ.lieInvariant g) (hκs : κ.IsSymm) :
    twoCocycle k (K ⊗[k] g) (TrivialLieModule k (K ⊗[k] g) k) :=
  twoCocycleComap (ExtendScalars.map φ.toAlgHom LieHom.id) (kacMoodyCocycle k g κ hκ hκs)

abbrev AffineKacMoodyAt [CharZero k] (κ : LinearMap.BilinForm k g) (hκ : κ.lieInvariant g)
    (hκs : κ.IsSymm) : Type _ :=
  ofTwoCocycle (pointKacMoodyCocycle k g φ κ hκ hκs)

def equivariantSections {G : Type*} [Group G] (B : Type*) [CommRing B] [Algebra k B]
    (ρ : G →* (B ≃ₐ[k] B)) (Ad : G →* (g ≃ₗ[k] g)) (hAd : ∀ γ x y, Ad γ ⁅x, y⁆ = ⁅Ad γ x, Ad γ y⁆) :
    LieSubalgebra k (B ⊗[k] g) :=
  let F (γ : G) : B ⊗[k] g →ₗ⁅k⁆ B ⊗[k] g :=
    ExtendScalars.map (ρ γ).toAlgHom { (Ad γ : g →ₗ[k] g) with map_lie' := hAd γ _ _ }
  { carrier := {s | ∀ γ, F γ s = s}
    add_mem' := fun ha hb γ => by rw [map_add, ha γ, hb γ]
    zero_mem' := fun γ => map_zero _
    smul_mem' := fun c _ ha γ => by rw [map_smul, ha γ]
    lie_mem' := fun ha hb γ => by rw [LieHom.map_lie, ha γ, hb γ] }

variable (n : Type v) [AddCommGroup n] [Module k n]

noncomputable def residueProductForm : LinearMap.BilinForm k (LaurentSeries k) :=
  (LinearMap.mul k (LaurentSeries k)).compr₂ (LaurentSeries.residue k)

def dualPairingForm : LinearMap.BilinForm k (n × Module.Dual k n) :=
  LinearMap.mk₂ k (fun x y => y.2 x.1 - x.2 y.1)
    (fun x x' y => by simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; abel)
    (fun c x y => by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply,
      smul_eq_mul, mul_sub])
    (fun x y y' => by simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; abel)
    (fun c x y => by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply,
      smul_eq_mul, mul_sub])

noncomputable def nilHeisenbergCocycle :
    twoCocycle k (AbelianLie (LaurentSeries k ⊗[k] (n × Module.Dual k n)))
      (TrivialLieModule k (AbelianLie (LaurentSeries k ⊗[k] (n × Module.Dual k n))) k) :=
  let ω := (residueProductForm k).tmul (dualPairingForm k n)
  have hω (f h : LaurentSeries k) (x y : n × Module.Dual k n) :
      ω (f ⊗ₜ x) (h ⊗ₜ y) = dualPairingForm k n x y * residueProductForm k f h := rfl
  have hanti (x y) : ω x y + ω y x = 0 := by
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.zero_apply, add_zero]
    | add a b ha hb => simp only [map_add, LinearMap.add_apply]; linear_combination ha + hb
    | tmul f u =>
      induction y using TensorProduct.induction_on with
      | zero => simp only [map_zero, LinearMap.zero_apply, add_zero]
      | add a b ha hb => simp only [map_add, LinearMap.add_apply]; linear_combination ha + hb
      | tmul h v =>
        simp only [hω, dualPairingForm, residueProductForm, LinearMap.mk₂_apply,
          LinearMap.compr₂_apply, LinearMap.mul_apply', mul_comm h f]
        ring
  AbelianLie.twoCocycleOfAlternating ω fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add a b ha hb =>
      simp only [map_add, LinearMap.add_apply]; linear_combination ha + hb + hanti a b
    | tmul f u => simp only [hω, dualPairingForm, LinearMap.mk₂_apply, sub_self, zero_mul]

abbrev NilHeisenberg : Type _ := ofTwoCocycle (nilHeisenbergCocycle k n)

theorem _root_.LieModule.Cohomology.twoCocycleComap_eq_zero {R L L' : Type*} [CommRing R]
    [LieRing L] [LieAlgebra R L] [LieRing L'] [LieAlgebra R L'] (f : L →ₗ⁅R⁆ L')
    (c : twoCocycle R L' (TrivialLieModule R L' R)) {x y : L} (h : c.1.1 (f x) (f y) = 0) :
    (twoCocycleComap f c).1.1 x y = 0 := by
  simp only [twoCocycleComap, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply,
    LieHom.coe_toLinearMap, h, map_zero]

theorem nilHeisenbergCocycle_powerSeries (p q : PowerSeries k ⊗[k] (n × Module.Dual k n)) :
    (nilHeisenbergCocycle k n).1.1
      ((AbelianLie.equiv k _).symm (((IsScalarTower.toAlgHom k (PowerSeries k)
        (LaurentSeries k)).toLinearMap.rTensor (n × Module.Dual k n)) p))
      ((AbelianLie.equiv k _).symm (((IsScalarTower.toAlgHom k (PowerSeries k)
        (LaurentSeries k)).toLinearMap.rTensor (n × Module.Dual k n)) q)) = 0 := by
  induction p using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add p p' hp hp' => simp only [map_add, LinearMap.add_apply, hp, hp', add_zero]
  | tmul a u =>
    induction q using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add q q' hq hq' => simp only [map_add, hq, hq', add_zero]
    | tmul b w =>
      have hr : residueProductForm k (HahnSeries.ofPowerSeries ℤ k a)
          (HahnSeries.ofPowerSeries ℤ k b) = 0 := by
        rw [residueProductForm, LinearMap.compr₂_apply, LinearMap.mul_apply',
          ← map_mul (HahnSeries.ofPowerSeries ℤ k) a b]
        simp only [LaurentSeries.residue, Int.reduceNeg, HahnSeries.coeff.linearMap_apply,
          ZeroHom.toFun_eq_coe, AddMonoidHom.toZeroHom_coe, HahnSeries.coeff.addMonoidHom_apply,
          PowerSeries.coeff_coe, Int.neg_neg_iff_pos, zero_lt_one, ↓reduceIte]
      change (TrivialLieModule.equiv k _ k).symm (dualPairingForm k n u w *
        residueProductForm k (HahnSeries.ofPowerSeries ℤ k a) (HahnSeries.ofPowerSeries ℤ k b))
        = 0
      rw [hr, mul_zero, map_zero]

noncomputable def NilHeisenberg.integralPart : LieSubalgebra k (NilHeisenberg k n) :=
  { (((LinearMap.range ((IsScalarTower.toAlgHom k (PowerSeries k)
      (LaurentSeries k)).toLinearMap.rTensor (n × Module.Dual k n))).comap
      (AbelianLie.equiv k _).toLinearMap).prod ⊥).comap
      ((ofProd (nilHeisenbergCocycle k n)).symm.linearEquiv k).toLinearMap with
    lie_mem' := fun {x y} hx hy => by
      obtain ⟨p, hp⟩ := (Submodule.mem_prod.mp (Submodule.mem_comap.mp hx)).1
      obtain ⟨q, hq⟩ := (Submodule.mem_prod.mp (Submodule.mem_comap.mp hy)).1
      have h : ⁅x, y⁆ = 0 := by
        rw [bracket_ofTwoCocycle, ← of_zero]
        refine congrArg _ (Prod.ext rfl ?_)
        change (nilHeisenbergCocycle k n).1.1 ((ofProd _).symm x).1 ((ofProd _).symm y).1 + 0 - 0
          = 0
        rw [add_zero, sub_zero, ← (AbelianLie.equiv k _).symm_apply_apply ((ofProd _).symm x).1,
          ← (AbelianLie.equiv k _).symm_apply_apply ((ofProd _).symm y).1]
        exact (congrArg₂ _ (congrArg _ hp) (congrArg _ hq)).symm.trans
          (nilHeisenbergCocycle_powerSeries k n p q)
      rw [h]
      exact Submodule.zero_mem _ }

abbrev NilHeisenbergAt : Type _ :=
  ofTwoCocycle (twoCocycleComap (AbelianLie.lieHom (φ.toLinearMap.rTensor (n × Module.Dual k n)))
    (nilHeisenbergCocycle k n))

noncomputable def NilHeisenbergAt.integralPart : LieSubalgebra k (NilHeisenbergAt k φ n) :=
  { (((LinearMap.range ((φ.symm.toAlgHom.comp (IsScalarTower.toAlgHom k (PowerSeries k)
      (LaurentSeries k))).toLinearMap.rTensor (n × Module.Dual k n))).comap
      (AbelianLie.equiv k _).toLinearMap).prod ⊥).comap
      ((ofProd _).symm.linearEquiv k).toLinearMap with
    lie_mem' := fun {x y} hx hy => by
      obtain ⟨p, hp⟩ := (Submodule.mem_prod.mp (Submodule.mem_comap.mp hx)).1
      obtain ⟨q, hq⟩ := (Submodule.mem_prod.mp (Submodule.mem_comap.mp hy)).1
      have hφ (r : PowerSeries k ⊗[k] (n × Module.Dual k n)) :
          φ.toLinearMap.rTensor _ (((φ.symm.toAlgHom.comp (IsScalarTower.toAlgHom k (PowerSeries k)
            (LaurentSeries k))).toLinearMap.rTensor (n × Module.Dual k n)) r) =
          (IsScalarTower.toAlgHom k (PowerSeries k) (LaurentSeries k)).toLinearMap.rTensor
            (n × Module.Dual k n) r := by
        rw [← LinearMap.rTensor_comp_apply]
        congr 2
        ext a
        simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
          AlgEquiv.coe_toAlgHom, AlgEquiv.toLinearMap_apply, AlgEquiv.apply_symm_apply]
      simp only [LinearEquiv.coe_coe, Equiv.linearEquiv_apply] at hp hq
      have hx1 := (LinearEquiv.eq_symm_apply (AbelianLie.equiv k _)).2 hp.symm
      have hy1 := (LinearEquiv.eq_symm_apply (AbelianLie.equiv k _)).2 hq.symm
      have h : ⁅x, y⁆ = 0 := by
        rw [bracket_ofTwoCocycle, ← of_zero]
        refine congrArg _ (Prod.ext rfl ?_)
        simp only [trivial_lie_zero, add_zero, sub_zero]
        rw [hx1, hy1]
        rw [twoCocycleComap_eq_zero (AbelianLie.lieHom (φ.toLinearMap.rTensor _))
          (nilHeisenbergCocycle k n) (by
            simp only [AbelianLie.lieHom_apply, LinearEquiv.apply_symm_apply, hφ,
              nilHeisenbergCocycle_powerSeries]), Prod.snd_zero]
      rw [h]
      exact Submodule.zero_mem _ }

end LieAlgebra
