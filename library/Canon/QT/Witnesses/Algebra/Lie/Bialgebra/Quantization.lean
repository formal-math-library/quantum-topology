import Canon.Algebra.Lie.Bialgebra.Quantization
import Canon.Algebra.Lie.Bialgebra.Quantization.Sanity
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Algebra.Algebra.Hom.Rat


noncomputable section

open scoped TensorProduct
open PowerSeries
open FormalLinearMap (seriesComp seriesTensor seriesConst)
open Finset (antidiagonal)

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace QT.Witnesses.Algebra.Lie.Bialgebra.Quantization


section Series

variable {V W X : Type*} [CommRing V] [Algebra ℚ V] [CommRing W] [Algebra ℚ W]
  [CommRing X] [Algebra ℚ X]

lemma sum4 {M : Type*} [AddCommMonoid M] (n : ℕ) (T : ℕ → ℕ → ℕ → ℕ → M) :
    ∑ p ∈ antidiagonal n, ∑ q ∈ antidiagonal p.2, ∑ r ∈ antidiagonal p.1, T q.1 q.2 r.1 r.2 =
    ∑ u ∈ antidiagonal n, ∑ v ∈ antidiagonal u.1, ∑ w ∈ antidiagonal u.2,
      T v.2 w.2 v.1 w.1 := by
  simp only [Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun x => ⟨(x.2.2.1 + x.2.1.1, x.2.2.2 + x.2.1.2), (x.2.2.1, x.2.1.1), (x.2.2.2, x.2.1.2)⟩)
    (fun y => ⟨(y.2.1.1 + y.2.2.1, y.2.1.2 + y.2.2.2), (y.2.1.2, y.2.2.2), (y.2.1.1, y.2.2.1)⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩, ⟨e, f⟩⟩ h
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_antidiagonal, and_true] at h ⊢
    omega
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩, ⟨e, f⟩⟩ h
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_antidiagonal, and_true] at h ⊢
    omega
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩, ⟨e, f⟩⟩ h
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_antidiagonal] at h
    obtain ⟨h1, h2, h3⟩ := h
    subst h1; subst h2; subst h3; rfl
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩, ⟨e, f⟩⟩ h
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_antidiagonal] at h
    obtain ⟨h1, h2, h3⟩ := h
    subst h2; subst h3; subst h1; rfl
  · intro _ _; rfl

lemma sum_ad_left {M : Type*} [AddCommMonoid M] (n : ℕ) (t : ℕ → ℕ → M)
    (h : ∀ i j, i ≠ 0 → t i j = 0) : ∑ p ∈ antidiagonal n, t p.1 p.2 = t 0 n := by
  rw [Finset.sum_eq_single_of_mem (0, n) (by simp)]
  rintro ⟨i, j⟩ hb hne
  refine h i j fun hi => hne ?_
  simp only [Finset.mem_antidiagonal] at hb
  subst hi; simp_all

lemma sum_ad_right {M : Type*} [AddCommMonoid M] (n : ℕ) (t : ℕ → ℕ → M)
    (h : ∀ i j, j ≠ 0 → t i j = 0) : ∑ p ∈ antidiagonal n, t p.1 p.2 = t n 0 := by
  rw [Finset.sum_eq_single_of_mem (n, 0) (by simp)]
  rintro ⟨i, j⟩ hb hne
  refine h i j fun hj => hne ?_
  simp only [Finset.mem_antidiagonal] at hb
  subst hj; simp_all

def cf (n : ℕ) : PowerSeries W →ₗ[ℚ] W where
  toFun := coeff n
  map_add' := map_add _
  map_smul' c s := coeff_smul n s c

def ser (F : V →ₗ[ℚ] PowerSeries W) : ℕ → V →ₗ[ℚ] W := fun n => cf n ∘ₗ F

@[simp] lemma ser_apply (F : V →ₗ[ℚ] PowerSeries W) (n : ℕ) (v : V) :
    ser F n v = coeff n (F v) := rfl

def Ca : W →ₐ[ℚ] PowerSeries W := (C (R := W)).toRatAlgHom

@[simp] lemma Ca_apply (w : W) : Ca w = C w := rfl

def mapA (φ : V →ₐ[ℚ] W) : PowerSeries V →ₐ[ℚ] PowerSeries W := (map φ.toRingHom).toRatAlgHom

@[simp] lemma coeff_mapA (φ : V →ₐ[ℚ] W) (n : ℕ) (s : PowerSeries V) :
    coeff n (mapA φ s) = φ (coeff n s) := coeff_map _ _ _

@[simp] lemma mapA_C (φ : V →ₐ[ℚ] W) (v : V) : mapA φ (C v) = C (φ v) := by
  ext n; simp [coeff_C]; split_ifs <;> simp

lemma mapA_mapA (φ : V →ₐ[ℚ] W) (ψ : W →ₐ[ℚ] X) (s : PowerSeries V) :
    mapA ψ (mapA φ s) = mapA (ψ.comp φ) s := by
  ext n; simp

def mapL (f : V →ₗ[ℚ] W) : PowerSeries V →ₗ[ℚ] PowerSeries W where
  toFun s := mk fun n => f (coeff n s)
  map_add' s t := by ext n; simp
  map_smul' c s := by ext n; simp

@[simp] lemma coeff_mapL (f : V →ₗ[ℚ] W) (n : ℕ) (s : PowerSeries V) :
    coeff n (mapL f s) = f (coeff n s) := by
  simp only [mapL, LinearMap.coe_mk, AddHom.coe_mk, coeff_mk]

lemma mapL_eq_mapA (f : V →ₗ[ℚ] W) (φ : V →ₐ[ℚ] W) (h : ∀ v, f v = φ v) (s : PowerSeries V) :
    mapL f s = mapA φ s := by
  ext n; simp [h]

def extL (F : W →ₗ[ℚ] PowerSeries X) : PowerSeries W →ₗ[ℚ] PowerSeries X where
  toFun s := mk fun n => ∑ p ∈ antidiagonal n, coeff p.1 (F (coeff p.2 s))
  map_add' s t := by ext n; simp [Finset.sum_add_distrib]
  map_smul' c s := by ext n; simp [Finset.smul_sum]

lemma coeff_extL (F : W →ₗ[ℚ] PowerSeries X) (n : ℕ) (s : PowerSeries W) :
    coeff n (extL F s) = ∑ p ∈ antidiagonal n, coeff p.1 (F (coeff p.2 s)) := by
  simp only [extL, LinearMap.coe_mk, AddHom.coe_mk, coeff_mk]

lemma extL_C (F : W →ₗ[ℚ] PowerSeries X) (w : W) : extL F (C w) = F w := by
  ext n
  rw [coeff_extL]
  simp only [coeff_C]
  rw [sum_ad_right n (fun i j => coeff i (F (if j = 0 then w else 0)))
    (fun i j hj => by simp [hj])]
  simp

lemma extL_mul (F : W →ₐ[ℚ] PowerSeries X) (a b : PowerSeries W) :
    extL F.toLinearMap (a * b) = extL F.toLinearMap a * extL F.toLinearMap b := by
  ext n
  simp only [coeff_extL, coeff_mul, map_sum, AlgHom.toLinearMap_apply, map_mul,
    Finset.sum_mul_sum]
  exact sum4 n fun q1 q2 r1 r2 => coeff r1 (F (coeff q1 a)) * coeff r2 (F (coeff q2 b))

def extA (F : W →ₐ[ℚ] PowerSeries X) : PowerSeries W →ₐ[ℚ] PowerSeries X :=
  AlgHom.ofLinearMap (extL F.toLinearMap) (by simpa using extL_C F.toLinearMap 1) (extL_mul F)

@[simp] lemma extA_C (F : W →ₐ[ℚ] PowerSeries X) (w : W) : extA F (C w) = F w :=
  extL_C F.toLinearMap w

lemma extA_apply (F : W →ₐ[ℚ] PowerSeries X) (s : PowerSeries W) :
    extA F s = extL F.toLinearMap s := rfl

lemma extA_mapA (F : W →ₐ[ℚ] PowerSeries X) (φ : V →ₐ[ℚ] W) (s : PowerSeries V) :
    extA F (mapA φ s) = extA (F.comp φ) s := by
  ext n; simp [extA_apply, coeff_extL]

lemma mapA_extA (F : W →ₐ[ℚ] PowerSeries X) (ψ : X →ₐ[ℚ] V) (s : PowerSeries W) :
    mapA ψ (extA F s) = extA ((mapA ψ).comp F) s := by
  ext n; simp [extA_apply, coeff_extL]

lemma extA_Ca (s : PowerSeries W) : extA (Ca : W →ₐ[ℚ] PowerSeries W) s = s := by
  ext n
  rw [extA_apply, coeff_extL]
  rw [sum_ad_left n (fun i j => coeff i ((Ca : W →ₐ[ℚ] PowerSeries W).toLinearMap (coeff j s)))
    (fun i j hi => by simp [coeff_C, hi])]
  simp

@[simp] lemma coeff_rescale_exp (c : W) (n : ℕ) :
    coeff n (rescale c (exp W)) = c ^ n * algebraMap ℚ W (1 / n.factorial) := by
  rw [coeff_rescale, coeff_exp]

lemma mapA_exp (φ : V →ₐ[ℚ] W) (c : V) :
    mapA φ (rescale c (exp V)) = rescale (φ c) (exp W) := by
  ext n; simp

lemma extA_exp (F : W →ₐ[ℚ] PowerSeries X) (c : W) (c' : X) (h : F c = C c') :
    extA F (rescale c (exp W)) = rescale c' (exp X) := by
  ext n
  rw [extA_apply, coeff_extL]
  have : ∀ j, F (coeff j (rescale c (exp W))) =
      C (c' ^ j * algebraMap ℚ X (1 / j.factorial)) := by
    intro j
    rw [coeff_rescale_exp, map_mul, map_pow, h, AlgHom.commutes, map_mul, map_pow,
      algebraMap_apply]
  simp only [AlgHom.toLinearMap_apply, this, coeff_C]
  rw [sum_ad_left n (fun i j => if i = 0 then c' ^ j * algebraMap ℚ X (1 / j.factorial) else 0)
    (fun i j hi => by simp [hi])]
  simp

@[simp] lemma constantCoeff_rescale_exp (c : W) : constantCoeff (rescale c (exp W)) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale_exp]; simp

@[simp] lemma constantCoeff_mapA (φ : V →ₐ[ℚ] W) (s : PowerSeries V) :
    constantCoeff (mapA φ s) = φ (constantCoeff s) := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_mapA, coeff_zero_eq_constantCoeff_apply]

variable {V' W' : Type*} [CommRing V'] [Algebra ℚ V'] [CommRing W'] [Algebra ℚ W']

def tensA (F : V →ₐ[ℚ] PowerSeries W) (G : V' →ₐ[ℚ] PowerSeries W') :
    V ⊗[ℚ] V' →ₐ[ℚ] PowerSeries (W ⊗[ℚ] W') :=
  Algebra.TensorProduct.productMap ((mapA Algebra.TensorProduct.includeLeft).comp F)
    ((mapA Algebra.TensorProduct.includeRight).comp G)

@[simp] lemma tensA_tmul (F : V →ₐ[ℚ] PowerSeries W) (G : V' →ₐ[ℚ] PowerSeries W')
    (v : V) (v' : V') :
    tensA F G (v ⊗ₜ v') =
      mapA Algebra.TensorProduct.includeLeft (F v) * mapA Algebra.TensorProduct.includeRight
        (G v') := by
  simp [tensA]

lemma seriesConst_eq (f : V →ₗ[ℚ] W) :
    seriesConst f = ser ((Ca : W →ₐ[ℚ] PowerSeries W).toLinearMap ∘ₗ f) := by
  funext n
  ext v
  rcases n with _ | n <;> simp [seriesConst, coeff_C]

lemma seriesComp_ser (G : W →ₗ[ℚ] PowerSeries X) (F : V →ₗ[ℚ] PowerSeries W) :
    seriesComp (ser G) (ser F) = ser (extL G ∘ₗ F) := by
  funext n
  ext v
  simp [FormalLinearMap.seriesComp, coeff_extL, LinearMap.sum_apply]

lemma seriesConst_comp_ser (f : W →ₗ[ℚ] X) (F : V →ₗ[ℚ] PowerSeries W) :
    seriesComp (seriesConst f) (ser F) = ser (mapL f ∘ₗ F) := by
  funext n
  ext v
  simp only [FormalLinearMap.seriesComp, LinearMap.sum_apply, LinearMap.comp_apply, ser_apply,
    LinearMap.coe_comp, Function.comp_apply, coeff_mapL]
  rw [sum_ad_left n (fun i j => (seriesConst f i) (coeff j (F v))) (fun i j hi => by
    simp [seriesConst, hi])]
  simp [seriesConst]

lemma ser_comp_seriesConst (F : W →ₗ[ℚ] PowerSeries X) (f : V →ₗ[ℚ] W) :
    seriesComp (ser F) (seriesConst f) = ser (F ∘ₗ f) := by
  funext n
  ext v
  simp only [FormalLinearMap.seriesComp, LinearMap.sum_apply, LinearMap.comp_apply]
  rw [sum_ad_right n (fun i j => (ser F i) (seriesConst f j v)) (fun i j hj => by
    simp [seriesConst, hj])]
  simp [seriesConst]

lemma seriesTensor_ser (F : V →ₐ[ℚ] PowerSeries W) (G : V' →ₐ[ℚ] PowerSeries W') :
    seriesTensor (ser F.toLinearMap) (ser G.toLinearMap) = ser (tensA F G).toLinearMap := by
  funext n
  refine TensorProduct.ext' fun v v' => ?_
  simp [FormalLinearMap.seriesTensor, coeff_mul, LinearMap.sum_apply,
    Algebra.TensorProduct.tmul_mul_tmul]

lemma rescale_zero_exp : rescale (0 : W) (exp W) = 1 := by
  ext n; rcases n with _ | n <;> simp [coeff_one]

lemma tmap_eq_algMap (f : V →ₗ[ℚ] W) (g : V' →ₗ[ℚ] W') (φ : V →ₐ[ℚ] W) (ψ : V' →ₐ[ℚ] W')
    (hf : ∀ v, f v = φ v) (hg : ∀ v, g v = ψ v) (t : V ⊗[ℚ] V') :
    TensorProduct.map f g t = Algebra.TensorProduct.map φ ψ t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [hf, hg]
  | add a b ha hb => simp [ha, hb]

end Series


def G : Type := ℚ × ℚ

instance : CommRing G := inferInstanceAs (CommRing (ℚ × ℚ))
instance : Algebra ℚ G := inferInstanceAs (Algebra ℚ (ℚ × ℚ))

def xG : G := ((1 : ℚ), (0 : ℚ))
def yG : G := ((0 : ℚ), (1 : ℚ))

lemma decomp (v : G) : v = (v : ℚ × ℚ).1 • xG + (v : ℚ × ℚ).2 • yG := by
  change (v : ℚ × ℚ) = ((v : ℚ × ℚ).1 • ((1 : ℚ), (0 : ℚ)) + (v : ℚ × ℚ).2 • ((0 : ℚ), (1 : ℚ)))
  refine Prod.ext ?_ ?_ <;> simp

def lin2 {B : Type*} [AddCommGroup B] [Module ℚ B] (X Y : B) : G →ₗ[ℚ] B where
  toFun v := (v : ℚ × ℚ).1 • X + (v : ℚ × ℚ).2 • Y
  map_add' v w := by
    change ((v : ℚ × ℚ).1 + (w : ℚ × ℚ).1) • X + ((v : ℚ × ℚ).2 + (w : ℚ × ℚ).2) • Y = _
    simp only [add_smul]; abel
  map_smul' c v := by
    change (c * (v : ℚ × ℚ).1) • X + (c * (v : ℚ × ℚ).2) • Y = c • (_ + _)
    simp only [mul_smul, smul_add, RingHom.id_apply]

@[simp] lemma lin2_x {B : Type*} [AddCommGroup B] [Module ℚ B] (X Y : B) :
    lin2 X Y xG = X := by
  change (1 : ℚ) • X + (0 : ℚ) • Y = X; simp

@[simp] lemma lin2_y {B : Type*} [AddCommGroup B] [Module ℚ B] (X Y : B) :
    lin2 X Y yG = Y := by
  change (0 : ℚ) • X + (1 : ℚ) • Y = Y; simp

def abelLieHom {B : Type*} [CommRing B] [Algebra ℚ B] (f : G →ₗ[ℚ] B) : G →ₗ⁅ℚ⁆ B :=
  { f with
    map_lie' := fun {a b} => by
      change f (a * b - b * a) = f a * f b - f b * f a
      rw [mul_comm a b, sub_self, map_zero, mul_comm, sub_self] }

local notation "U" => UniversalEnvelopingAlgebra ℚ G
local notation "ιU" => (UniversalEnvelopingAlgebra.ι ℚ : G →ₗ⁅ℚ⁆ U)

attribute [-simp] UniversalEnvelopingAlgebra.ι_apply

lemma ι_comm (a b : G) : ιU a * ιU b = ιU b * ιU a := by
  have h := (UniversalEnvelopingAlgebra.ι ℚ : G →ₗ⁅ℚ⁆ U).map_lie a b
  rw [Ring.lie_def, Ring.lie_def, mul_comm a b, sub_self, map_zero] at h
  exact sub_eq_zero.mp h.symm

lemma mk_surj : Function.Surjective (UniversalEnvelopingAlgebra.mkAlgHom ℚ G) := by
  intro u
  obtain ⟨t, ht⟩ := Quot.exists_rep u
  exact ⟨t, ht⟩

lemma commute_ι (v : G) (b : U) : Commute (ιU v) b := by
  obtain ⟨t, rfl⟩ := mk_surj b
  induction t using TensorAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_right _ _
  | ι w => exact ι_comm v w
  | mul a b ha hb => rw [map_mul]; exact ha.mul_right hb
  | add a b ha hb => rw [map_add]; exact ha.add_right hb

lemma U_comm (a b : U) : a * b = b * a := by
  obtain ⟨t, rfl⟩ := mk_surj a
  induction t using TensorAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes]; exact Algebra.commutes _ _
  | ι w => exact commute_ι w b
  | mul a c ha hc => rw [map_mul]; exact (Commute.mul_left ha hc).eq
  | add a c ha hc => rw [map_add]; exact (Commute.add_left ha hc).eq

instance : CommRing U := { (inferInstance : Ring U) with mul_comm := U_comm }

lemma hom_ext2 {A : Type*} [Ring A] [Algebra ℚ A] {f g : U →ₐ[ℚ] A}
    (hx : f (ιU xG) = g (ιU xG)) (hy : f (ιU yG) = g (ιU yG)) : f = g := by
  apply UniversalEnvelopingAlgebra.hom_ext
  refine LieHom.ext fun v => ?_
  simp only [LieHom.coe_comp, Function.comp_apply, AlgHom.coe_toLieHom]
  rw [decomp v]
  simp only [map_add, map_smul, hx, hy]

@[simp] lemma comul_ι (v : G) :
    Coalgebra.comul (R := ℚ) (ιU v) = ιU v ⊗ₜ[ℚ] (1 : U) + (1 : U) ⊗ₜ[ℚ] ιU v := by
  change UniversalEnvelopingAlgebra.comulAlgHom ℚ G (ιU v) = _
  rw [UniversalEnvelopingAlgebra.comulAlgHom, UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

@[simp] lemma counit_ι (v : G) : Coalgebra.counit (R := ℚ) (ιU v) = 0 := by
  change UniversalEnvelopingAlgebra.counitAlgHom ℚ G (ιU v) = 0
  rw [UniversalEnvelopingAlgebra.counitAlgHom, UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl


def K : PowerSeries U := rescale (ιU xG) (exp U)

def Kinv : PowerSeries U := rescale (-ιU xG) (exp U)

def comulH : U →ₐ[ℚ] PowerSeries (U ⊗[ℚ] U) :=
  UniversalEnvelopingAlgebra.lift ℚ (abelLieHom (lin2
    (C (ιU xG ⊗ₜ[ℚ] (1 : U) + (1 : U) ⊗ₜ[ℚ] ιU xG))
    (C (ιU yG ⊗ₜ[ℚ] (1 : U)) * mapA Algebra.TensorProduct.includeRight K +
      C ((1 : U) ⊗ₜ[ℚ] ιU yG))))

@[simp] lemma comulH_x :
    comulH (ιU xG) = C (ιU xG ⊗ₜ[ℚ] (1 : U) + (1 : U) ⊗ₜ[ℚ] ιU xG) := by
  rw [comulH, UniversalEnvelopingAlgebra.lift_ι_apply]; exact lin2_x _ _

@[simp] lemma comulH_y :
    comulH (ιU yG) = C (ιU yG ⊗ₜ[ℚ] (1 : U)) * mapA Algebra.TensorProduct.includeRight K +
      C ((1 : U) ⊗ₜ[ℚ] ιU yG) := by
  rw [comulH, UniversalEnvelopingAlgebra.lift_ι_apply]; exact lin2_y _ _

def antipodeH : U →ₐ[ℚ] PowerSeries U :=
  UniversalEnvelopingAlgebra.lift ℚ (abelLieHom (lin2 (C (-ιU xG)) (-(C (ιU yG) * Kinv))))

@[simp] lemma antipodeH_x : antipodeH (ιU xG) = C (-ιU xG) := by
  rw [antipodeH, UniversalEnvelopingAlgebra.lift_ι_apply]; exact lin2_x _ _

@[simp] lemma antipodeH_y : antipodeH (ιU yG) = -(C (ιU yG) * Kinv) := by
  rw [antipodeH, UniversalEnvelopingAlgebra.lift_ι_apply]; exact lin2_y _ _

private lemma m₂_tmul (X Y : U ⊗[ℚ] U) : TensorProduct.map (LinearMap.mul' ℚ U)
    (LinearMap.mul' ℚ U) (TensorProduct.tensorTensorTensorComm ℚ U U U U (X ⊗ₜ Y)) = X * Y := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp [TensorProduct.add_tmul, add_mul, ha, hb]
  | tmul a b =>
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | add c d hc hd => simp [TensorProduct.tmul_add, mul_add, hc, hd]
    | tmul c d => simp

lemma const_comp {V W X : Type*} [AddCommMonoid V] [Module ℚ V] [AddCommMonoid W] [Module ℚ W]
    [AddCommMonoid X] [Module ℚ X] (f : W →ₗ[ℚ] X) (H : ℕ → V →ₗ[ℚ] W) :
    seriesComp (seriesConst f) H = fun n => f ∘ₗ H n := by
  funext n
  rw [FormalLinearMap.seriesComp, sum_ad_left n (fun i j => seriesConst f i ∘ₗ H j)
    (fun i j hi => by simp [seriesConst, hi])]
  simp [seriesConst]

lemma comp_const {V W X : Type*} [AddCommMonoid V] [Module ℚ V] [AddCommMonoid W] [Module ℚ W]
    [AddCommMonoid X] [Module ℚ X] (H : ℕ → W →ₗ[ℚ] X) (f : V →ₗ[ℚ] W) :
    seriesComp H (seriesConst f) = fun n => H n ∘ₗ f := by
  funext n
  rw [FormalLinearMap.seriesComp, sum_ad_right n (fun i j => H i ∘ₗ seriesConst f j)
    (fun i j hj => by simp [seriesConst, hj])]
  simp [seriesConst]

lemma rescale_add_exp {W : Type*} [CommRing W] [Algebra ℚ W] (c d : W) :
    rescale (c + d) (exp W) = rescale c (exp W) * rescale d (exp W) :=
  (exp_mul_exp_eq_exp_add c d).symm

set_option maxHeartbeats 1600000 in
def queModel : QUEAlgebra ℚ G where
  mul := seriesConst (LinearMap.mul' ℚ U)
  unit := seriesConst (Algebra.linearMap ℚ U)
  comul := ser comulH.toLinearMap
  counit := seriesConst Coalgebra.counit
  antipode := ser antipodeH.toLinearMap
  mul_zero := Pi.single_eq_same _ _
  unit_zero := Pi.single_eq_same _ _
  counit_zero := Pi.single_eq_same _ _
  comul_zero := by
    have h : (constantCoeff (R := U ⊗[ℚ] U)).toRatAlgHom.comp comulH =
        Bialgebra.comulAlgHom ℚ U := hom_ext2 (by simp) (by simp [K])
    have h' : ser comulH.toLinearMap 0 = (Coalgebra.comul : U →ₗ[ℚ] U ⊗[ℚ] U) := by
      refine LinearMap.ext fun u => ?_
      simpa [coeff_zero_eq_constantCoeff_apply] using congr($h u)
    exact h'
  mul_assoc := by
    simp only [QuantizationSanity.seriesTensor_const, QuantizationSanity.seriesComp_const]
    congr 1
    exact TensorProduct.ext_threefold fun x y z => by simp [mul_assoc]
  unit_mul := by
    simp only [QuantizationSanity.seriesTensor_const, QuantizationSanity.seriesComp_const]
    congr 1
    exact TensorProduct.ext' fun r x => by simp [Algebra.smul_def]
  mul_unit := by
    simp only [QuantizationSanity.seriesTensor_const, QuantizationSanity.seriesComp_const]
    congr 1
    exact TensorProduct.ext' fun x r => by simp [Algebra.smul_def, Algebra.commutes]
  comul_mul := by
    rw [QuantizationSanity.seriesTensor_const, seriesTensor_ser, const_comp, const_comp,
      comp_const]
    funext n
    refine TensorProduct.ext' fun a b => ?_
    simp [coeff_mul, m₂_tmul, Algebra.TensorProduct.tmul_mul_tmul]
  comul_unit := by
    rw [QuantizationSanity.seriesTensor_const, QuantizationSanity.seriesComp_const,
      ser_comp_seriesConst]
    erw [seriesConst_eq]
    congr 1
    refine LinearMap.ext_ring ?_
    simp [Algebra.TensorProduct.one_def]
    rw [← Algebra.TensorProduct.one_def, map_one]
  counit_mul := by
    simp only [QuantizationSanity.seriesTensor_const, QuantizationSanity.seriesComp_const]
    congr 1
    exact TensorProduct.ext' fun x y => by simp
  counit_unit := by
    simp only [QuantizationSanity.seriesComp_const]
    congr 1
    exact LinearMap.ext_ring (by simp)
  counit_comul := by
    rw [QuantizationSanity.seriesTensor_const]
    erw [seriesConst_comp_ser, seriesConst_eq]
    congr 1
    have h : (mapA (Algebra.TensorProduct.map (Bialgebra.counitAlgHom ℚ U)
        (AlgHom.id ℚ U))).comp comulH =
        Ca.comp (Algebra.TensorProduct.lid ℚ U).symm.toAlgHom :=
      hom_ext2 (by simp) (by simp [mapA_mapA])
    refine LinearMap.ext fun u => ?_
    rw [LinearMap.comp_apply, mapL_eq_mapA _ _ (tmap_eq_algMap _ _ (Bialgebra.counitAlgHom ℚ U)
      (AlgHom.id ℚ U) (fun _ => rfl)
      (fun _ => rfl))]
    exact congr($h u)
  comul_counit := by
    rw [QuantizationSanity.seriesTensor_const]
    erw [seriesConst_comp_ser, seriesConst_eq]
    congr 1
    have h : (mapA (Algebra.TensorProduct.map (AlgHom.id ℚ U)
        (Bialgebra.counitAlgHom ℚ U))).comp comulH =
        Ca.comp (Algebra.TensorProduct.rid ℚ ℚ U).symm.toAlgHom :=
      hom_ext2 (by simp) (by simp [mapA_mapA, K, mapA_exp, rescale_zero_exp])
    refine LinearMap.ext fun u => ?_
    rw [LinearMap.comp_apply, mapL_eq_mapA _ _ (tmap_eq_algMap _ _ (AlgHom.id ℚ U)
      (Bialgebra.counitAlgHom ℚ U) (fun _ => rfl)
      (fun _ => rfl))]
    exact congr($h u)
  coassoc := by
    rw [seriesConst_eq (LinearMap.id : U →ₗ[ℚ] U), LinearMap.comp_id, seriesTensor_ser,
      seriesTensor_ser, seriesComp_ser, seriesComp_ser, const_comp]
    have e1 : extA (tensA comulH Ca) (rescale ((1 : U) ⊗ₜ[ℚ] ιU xG) (exp _)) =
        rescale ((1 : U ⊗[ℚ] U) ⊗ₜ[ℚ] ιU xG) (exp _) := extA_exp _ _ _ (by simp)
    have e2 : extA (tensA Ca comulH) (rescale ((1 : U) ⊗ₜ[ℚ] ιU xG) (exp _)) =
        rescale ((1 : U) ⊗ₜ[ℚ] (ιU xG ⊗ₜ[ℚ] (1 : U) + (1 : U) ⊗ₜ[ℚ] ιU xG)) (exp _) :=
      extA_exp _ _ _ (by simp [TensorProduct.tmul_add])
    have h : (mapA (Algebra.TensorProduct.assoc ℚ ℚ ℚ U U U).toAlgHom).comp
        ((extA (tensA comulH Ca)).comp comulH) = (extA (tensA Ca comulH)).comp comulH := by
      refine hom_ext2 ?_ ?_
      · simp [Algebra.TensorProduct.one_def, TensorProduct.tmul_add, TensorProduct.add_tmul]
        abel
      · simp [K, mapA_exp, e1, e2, mapA_mapA, Algebra.TensorProduct.one_def,
          TensorProduct.tmul_add, TensorProduct.add_tmul, rescale_add_exp]
        ring
    funext n
    refine LinearMap.ext fun u => ?_
    have := congr(coeff n $(congr($h u)))
    simp [extA_apply] at this
    exact this
  antipode_left := by
    rw [seriesConst_eq (LinearMap.id : U →ₗ[ℚ] U), LinearMap.comp_id, seriesTensor_ser,
      seriesComp_ser, QuantizationSanity.seriesComp_const]
    erw [seriesConst_comp_ser, seriesConst_eq]
    congr 1
    have e1 : extA (tensA antipodeH Ca) (rescale ((1 : U) ⊗ₜ[ℚ] ιU xG) (exp _)) =
        rescale ((1 : U) ⊗ₜ[ℚ] ιU xG) (exp _) := extA_exp _ _ _ (by simp)
    have h : (mapA (Algebra.TensorProduct.lmul' ℚ)).comp
        ((extA (tensA antipodeH Ca)).comp comulH) =
        Ca.comp ((Algebra.ofId ℚ U).comp (Bialgebra.counitAlgHom ℚ U)) := by
      refine hom_ext2 ?_ ?_
      · simp
      · simp [K, Kinv, mapA_exp, e1, mapA_mapA]
        rw [mul_assoc, exp_mul_exp_eq_exp_add, neg_add_cancel, rescale_zero_exp]
        simp
    refine LinearMap.ext fun u => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply,
      mapL_eq_mapA _ (Algebra.TensorProduct.lmul' ℚ) (fun _ => rfl)]
    exact congr($h u)
  antipode_right := by
    rw [seriesConst_eq (LinearMap.id : U →ₗ[ℚ] U), LinearMap.comp_id, seriesTensor_ser,
      seriesComp_ser, QuantizationSanity.seriesComp_const]
    erw [seriesConst_comp_ser, seriesConst_eq]
    congr 1
    have e1 : extA (tensA Ca antipodeH) (rescale ((1 : U) ⊗ₜ[ℚ] ιU xG) (exp _)) =
        rescale (-((1 : U) ⊗ₜ[ℚ] ιU xG)) (exp _) := extA_exp _ _ _ (by simp)
    have h : (mapA (Algebra.TensorProduct.lmul' ℚ)).comp
        ((extA (tensA Ca antipodeH)).comp comulH) =
        Ca.comp ((Algebra.ofId ℚ U).comp (Bialgebra.counitAlgHom ℚ U)) := by
      refine hom_ext2 ?_ ?_
      · simp
      · simp [K, Kinv, mapA_exp, e1, mapA_mapA]
    refine LinearMap.ext fun u => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply,
      mapL_eq_mapA _ (Algebra.TensorProduct.lmul' ℚ) (fun _ => rfl)]
    exact congr($h u)


def deltaG : G →ₗ[ℚ] G ⊗[ℚ] G := lin2 0 (yG ⊗ₜ[ℚ] xG - xG ⊗ₜ[ℚ] yG)

theorem queModel_isQuantization : queModel.IsQuantization deltaG := by
  refine LinearMap.ext fun v => ?_
  rw [decomp v]
  simp only [map_add, map_smul]
  congr 2
  · simp [QUEAlgebra.cobracket, queModel, deltaG, coeff_C]
  · simp [QUEAlgebra.cobracket, queModel, deltaG, coeff_C, K, coeff_mul,
      Finset.Nat.antidiagonal_succ, Algebra.TensorProduct.tmul_mul_tmul]

end QT.Witnesses.Algebra.Lie.Bialgebra.Quantization
