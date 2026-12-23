import Canon.RingTheory.HopfAlgebra.Quantized.Basic
import Canon.RingTheory.HopfAlgebra.Quantized.Basic.Sanity
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Choose.Sum


open PowerSeries Finset

universe u

noncomputable section

namespace QT.Witnesses.RingTheory.HopfAlgebra.Quantized.Basic

variable {k : Type u} [Field k]

local notation "𝕜" => PowerSeries k

@[instance_reducible]
def coeffAlgebra : Algebra 𝕜 (PowerSeries 𝕜) :=
  letI : Algebra 𝕜 𝕜 := Algebra.id 𝕜
  MvPowerSeries.instAlgebra (σ := Unit) (R := 𝕜) (A := 𝕜)

attribute [local instance 2000] coeffAlgebra

lemma coeffAlgebra_algebraMap (c : 𝕜) : algebraMap 𝕜 (PowerSeries 𝕜) c = C c :=
  MvPowerSeries.algebraMap_apply (R := 𝕜) (A := 𝕜) (σ := Unit)

local instance (priority := high) : Module 𝕜 (PowerSeries 𝕜) := Algebra.toModule

lemma coeff_smul' (n : ℕ) (c : 𝕜) (f : PowerSeries 𝕜) : coeff n (c • f) = c * coeff n f := by
  rw [Algebra.smul_def, coeffAlgebra_algebraMap, coeff_C_mul]

abbrev Idx : Type u := ULift.{u} ℕ

lemma isCoordContinuous_of_vanish {I K : Type*} (f : (I → 𝕜) →ₗ[𝕜] (K → 𝕜))
    (h : ∀ c, ∃ s : Finset I, ∀ x, (∀ i ∈ s, x i = 0) → f x c = 0) : IsCoordContinuous f := by
  classical
  intro c n
  obtain ⟨s, hs⟩ := h c
  refine ⟨s, fun x hx => ?_⟩
  choose y hy using hx
  let y' : I → 𝕜 := fun i => if hi : i ∈ s then y i hi else 0
  have h0 : f (x - (X ^ n : 𝕜) • y') c = 0 := hs _ fun i hi => by
    simp [y', hi, hy i hi]
  rw [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, sub_eq_zero, smul_eq_mul] at h0
  exact ⟨f y' c, h0⟩

def gaCoord : PowerSeries 𝕜 ≃ₗ[𝕜] (Idx → 𝕜) where
  toFun f i := coeff i.down f
  invFun g := PowerSeries.mk fun n => g ⟨n⟩
  map_add' f g := by funext i; simp
  map_smul' c f := by funext i; simp
  left_inv f := by ext n; simp
  right_inv g := by funext i; simp

@[simp] lemma gaCoord_apply (f : PowerSeries 𝕜) (i : Idx) : gaCoord f i = coeff i.down f := rfl

@[simp] lemma gaCoord_symm_apply (g : Idx → 𝕜) :
    (gaCoord (k := k)).symm g = PowerSeries.mk fun n => g ⟨n⟩ := rfl

def gaComul : PowerSeries 𝕜 →ₗ[𝕜] (Idx × Idx → 𝕜) where
  toFun f p := ((p.1.down + p.2.down).choose p.1.down : 𝕜) * coeff (p.1.down + p.2.down) f
  map_add' f g := by funext p; simp [mul_add]
  map_smul' c f := by funext p; simp; ring

@[simp] lemma gaComul_apply (f : PowerSeries 𝕜) (p : Idx × Idx) : gaComul f p =
    ((p.1.down + p.2.down).choose p.1.down : 𝕜) * coeff (p.1.down + p.2.down) f := rfl

def gaCounit : PowerSeries 𝕜 →ₐ[𝕜] 𝕜 :=
  { (constantCoeff : PowerSeries 𝕜 →+* 𝕜) with
    commutes' := fun c => by
      change constantCoeff (algebraMap 𝕜 (PowerSeries 𝕜) c) = c
      rw [coeffAlgebra_algebraMap, constantCoeff_C] }

@[simp] lemma gaCounit_apply (f : PowerSeries 𝕜) : gaCounit f = coeff 0 f := by
  simp [gaCounit]

def gaAntipode : PowerSeries 𝕜 →ₗ[𝕜] PowerSeries 𝕜 where
  toFun f := rescale (-1) f
  map_add' := map_add _
  map_smul' c f := by
    refine PowerSeries.ext fun n => ?_
    rw [coeff_smul', RingHom.id_apply, coeff_rescale, coeff_rescale, coeff_smul']; ring

@[simp] lemma gaAntipode_apply (f : PowerSeries 𝕜) : gaAntipode f = rescale (-1) f := rfl

def gaMul : (Idx × Idx → 𝕜) →ₗ[𝕜] (Idx → 𝕜) :=
  LinearMap.pi fun n => ∑ p ∈ antidiagonal n.down, LinearMap.proj (⟨p.1⟩, ⟨p.2⟩)

@[simp] lemma gaMul_apply (t : Idx × Idx → 𝕜) (n : Idx) :
    gaMul t n = ∑ p ∈ antidiagonal n.down, t (⟨p.1⟩, ⟨p.2⟩) := by
  simp [gaMul]

def gaMulTwo : (Idx × Idx → 𝕜) →ₗ[𝕜] (Idx × Idx → 𝕜) →ₗ[𝕜] (Idx × Idx → 𝕜) :=
  LinearMap.mk₂ 𝕜 (fun t t' q => ∑ p ∈ antidiagonal q.1.down ×ˢ antidiagonal q.2.down,
      t (⟨p.1.1⟩, ⟨p.2.1⟩) * t' (⟨p.1.2⟩, ⟨p.2.2⟩))
    (fun _ _ _ => by funext; simp [add_mul, sum_add_distrib])
    (fun _ _ _ => by funext; simp [mul_sum, mul_assoc])
    (fun _ _ _ => by funext; simp [mul_add, sum_add_distrib])
    (fun _ _ _ => by funext; simp [mul_sum, mul_left_comm])

@[simp] lemma gaMulTwo_apply (t t' : Idx × Idx → 𝕜) (q : Idx × Idx) :
    gaMulTwo t t' q = ∑ p ∈ antidiagonal q.1.down ×ˢ antidiagonal q.2.down,
      t (⟨p.1.1⟩, ⟨p.2.1⟩) * t' (⟨p.1.2⟩, ⟨p.2.2⟩) := rfl

def gaComulLeft : (Idx × Idx → 𝕜) →ₗ[𝕜] (Idx × (Idx × Idx) → 𝕜) :=
  LinearMap.pi fun q => ((q.1.down + q.2.1.down).choose q.1.down : 𝕜) •
    LinearMap.proj (⟨q.1.down + q.2.1.down⟩, q.2.2)

@[simp] lemma gaComulLeft_apply (t : Idx × Idx → 𝕜) (q : Idx × (Idx × Idx)) :
    gaComulLeft t q = ((q.1.down + q.2.1.down).choose q.1.down : 𝕜) *
      t (⟨q.1.down + q.2.1.down⟩, q.2.2) := rfl

def gaComulRight : (Idx × Idx → 𝕜) →ₗ[𝕜] (Idx × (Idx × Idx) → 𝕜) :=
  LinearMap.pi fun q => ((q.2.1.down + q.2.2.down).choose q.2.1.down : 𝕜) •
    LinearMap.proj (q.1, ⟨q.2.1.down + q.2.2.down⟩)

@[simp] lemma gaComulRight_apply (t : Idx × Idx → 𝕜) (q : Idx × (Idx × Idx)) :
    gaComulRight t q = ((q.2.1.down + q.2.2.down).choose q.2.1.down : 𝕜) *
      t (q.1, ⟨q.2.1.down + q.2.2.down⟩) := rfl

def gaCounitLeft : (Idx × Idx → 𝕜) →ₗ[𝕜] (Idx → 𝕜) :=
  LinearMap.pi fun n => LinearMap.proj (⟨0⟩, n)

def gaCounitRight : (Idx × Idx → 𝕜) →ₗ[𝕜] (Idx → 𝕜) :=
  LinearMap.pi fun n => LinearMap.proj (n, ⟨0⟩)

def gaAntipodeLeft : (Idx × Idx → 𝕜) →ₗ[𝕜] (Idx → 𝕜) :=
  LinearMap.pi fun n => ∑ p ∈ antidiagonal n.down, ((-1) ^ p.1 : 𝕜) • LinearMap.proj (⟨p.1⟩, ⟨p.2⟩)

def gaAntipodeRight : (Idx × Idx → 𝕜) →ₗ[𝕜] (Idx → 𝕜) :=
  LinearMap.pi fun n => ∑ p ∈ antidiagonal n.down, ((-1) ^ p.2 : 𝕜) • LinearMap.proj (⟨p.1⟩, ⟨p.2⟩)

@[simp] lemma gaAntipodeLeft_apply (t : Idx × Idx → 𝕜) (n : Idx) : gaAntipodeLeft t n =
    ∑ p ∈ antidiagonal n.down, (-1) ^ p.1 * t (⟨p.1⟩, ⟨p.2⟩) := by
  simp [gaAntipodeLeft]

@[simp] lemma gaAntipodeRight_apply (t : Idx × Idx → 𝕜) (n : Idx) : gaAntipodeRight t n =
    ∑ p ∈ antidiagonal n.down, (-1) ^ p.2 * t (⟨p.1⟩, ⟨p.2⟩) := by
  simp [gaAntipodeRight]

lemma choose_mul_choose (i j l : ℕ) :
    (i + j).choose i * (i + j + l).choose (i + j) = (j + l).choose j * (i + j + l).choose i := by
  have h := Nat.choose_mul (n := i + j + l) (k := i + j) (s := i) (by omega)
  rw [show i + j + l - i = j + l by omega, show i + j - i = j by omega] at h
  rw [mul_comm, h, mul_comm]

lemma alternating_choose (n : ℕ) :
    ∑ p ∈ antidiagonal n, ((-1 : 𝕜) ^ p.1 * (n.choose p.1 : 𝕜)) = if n = 0 then 1 else 0 := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have := congrArg (Int.cast : ℤ → 𝕜) (Int.alternating_sum_range_choose (n := n))
  push_cast at this
  rw [this]

lemma gaComul_mul (a b : PowerSeries 𝕜) (i j : ℕ) :
    ((i + j).choose i : 𝕜) * coeff (i + j) (a * b) =
      ∑ p ∈ antidiagonal i ×ˢ antidiagonal j,
        ((p.1.1 + p.2.1).choose p.1.1 : 𝕜) * coeff (p.1.1 + p.2.1) a *
          (((p.1.2 + p.2.2).choose p.1.2 : 𝕜) * coeff (p.1.2 + p.2.2) b) := by
  rw [coeff_mul, mul_sum, sum_product]
  have hl : ∀ q ∈ antidiagonal (i + j), ((i + j).choose i : 𝕜) * (coeff q.1 a * coeff q.2 b) =
      ∑ r ∈ antidiagonal i, (q.1.choose r.1 : 𝕜) * (q.2.choose r.2 : 𝕜) *
        (coeff q.1 a * coeff q.2 b) := fun q hq => by
    rw [HasAntidiagonal.mem_antidiagonal] at hq
    rw [← sum_mul, ← hq, Nat.add_choose_eq]; push_cast; rfl
  rw [sum_congr rfl hl, sum_comm]
  refine sum_congr rfl fun r hr => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hr
  let e : ℕ × ℕ → ℕ × ℕ := fun s => (r.1 + s.1, r.2 + s.2)
  have he : Set.InjOn e (antidiagonal j) := fun s _ s' _ h => by
    simp only [e, Prod.mk.injEq] at h; ext <;> omega
  have hsub : (antidiagonal j).image e ⊆ antidiagonal (i + j) := fun q hq => by
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hq
    rw [HasAntidiagonal.mem_antidiagonal] at hs ⊢; simp only [e]; omega
  rw [← sum_subset hsub, sum_image he]
  · refine sum_congr rfl fun s _ => ?_
    simp only [e]; ring
  · intro q hq hq'
    rw [HasAntidiagonal.mem_antidiagonal] at hq
    have : q.1 < r.1 ∨ q.2 < r.2 := by
      by_contra hc; push Not at hc
      exact hq' (mem_image.mpr ⟨(q.1 - r.1, q.2 - r.2),
        by rw [HasAntidiagonal.mem_antidiagonal]; omega,
        by simp only [e]; ext <;> simp <;> omega⟩)
    rcases this with h | h <;> simp [Nat.choose_eq_zero_of_lt h]

lemma antipodeLeft_comul (a : PowerSeries 𝕜) (n : ℕ) : ∑ p ∈ antidiagonal n,
    (-1 : 𝕜) ^ p.1 * (((p.1 + p.2).choose p.1 : 𝕜) * coeff (p.1 + p.2) a) =
      coeff n (C (coeff 0 a)) := by
  have h : ∀ p ∈ antidiagonal n,
      (-1 : 𝕜) ^ p.1 * (((p.1 + p.2).choose p.1 : 𝕜) * coeff (p.1 + p.2) a) =
        (-1 : 𝕜) ^ p.1 * (n.choose p.1 : 𝕜) * coeff n a := fun p hp => by
    rw [HasAntidiagonal.mem_antidiagonal] at hp; rw [hp]; ring
  rw [sum_congr rfl h, ← sum_mul, alternating_choose, coeff_C]
  split_ifs with hn <;> simp [hn]

lemma antipodeRight_comul (a : PowerSeries 𝕜) (n : ℕ) : ∑ p ∈ antidiagonal n,
    (-1 : 𝕜) ^ p.2 * (((p.1 + p.2).choose p.1 : 𝕜) * coeff (p.1 + p.2) a) =
      coeff n (C (coeff 0 a)) := by
  rw [← antipodeLeft_comul a n]
  refine Eq.trans ?_ (Finset.Nat.sum_antidiagonal_swap (f := fun p : ℕ × ℕ =>
    (-1 : 𝕜) ^ p.1 * (((p.1 + p.2).choose p.1 : 𝕜) * coeff (p.1 + p.2) a)))
  refine sum_congr rfl fun p _ => ?_
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [add_comm p.2 p.1, Nat.choose_symm_add]

def gaLimit : PowerSeries 𝕜 →+* PowerSeries k := PowerSeries.map constantCoeff

lemma gaLimit_coeff (b : PowerSeries 𝕜) (n : ℕ) :
    coeff n (gaLimit b) = constantCoeff (coeff n b) := coeff_map _ _ _

lemma mvCoeff_eq (g : PowerSeries k) (d : Unit →₀ ℕ) :
    MvPowerSeries.coeff d g = coeff (d ()) g := by
  rw [coeff_def rfl]

lemma gaLimit_surjective : Function.Surjective (gaLimit (k := k)) := fun g =>
  ⟨PowerSeries.map C g, PowerSeries.ext fun n => by simp [gaLimit_coeff, coeff_map]⟩

lemma gaLimit_eq_zero (b : PowerSeries 𝕜) : gaLimit b = 0 ↔ ∃ b', b = (X : 𝕜) • b' := by
  constructor
  · intro h
    have hd : ∀ n, (X : 𝕜) ∣ coeff n b := fun n => X_dvd_iff.mpr (by
      rw [← gaLimit_coeff, h, map_zero])
    choose c hc using hd
    exact ⟨PowerSeries.mk c, PowerSeries.ext fun n => by rw [coeff_smul', coeff_mk, hc]⟩
  · rintro ⟨b', rfl⟩
    refine PowerSeries.ext fun n => ?_
    rw [gaLimit_coeff, coeff_smul', map_mul, constantCoeff_X, zero_mul, map_zero]

lemma gaLimit_smul (c : 𝕜) (b : PowerSeries 𝕜) :
    gaLimit (c • b) = C (constantCoeff c) * gaLimit b := by
  refine PowerSeries.ext fun n => ?_
  rw [coeff_C_mul, gaLimit_coeff, gaLimit_coeff, coeff_smul', map_mul]

def formalAdditiveQFSH : QFSHAlgebra k (PowerSeries 𝕜) Idx where
  coord := gaCoord
  comul := gaComul
  counit := gaCounit
  antipode := gaAntipode
  continuous_mul := ⟨gaMul, isCoordContinuous_of_vanish _ fun c =>
      ⟨(antidiagonal c.down).image fun p => (⟨p.1⟩, ⟨p.2⟩), fun x hx => by
        rw [gaMul_apply]
        exact sum_eq_zero fun p hp => hx _ (mem_image_of_mem _ hp)⟩,
    fun a b => by funext n; simp [coeff_mul, PowerSeries.outerProduct]⟩
  continuous_comul := isCoordContinuous_of_vanish _ fun c =>
    ⟨{⟨c.1.down + c.2.down⟩}, fun x hx => by simp [hx]⟩
  continuous_counit := isCoordContinuous_of_vanish _ fun _ =>
    ⟨{⟨0⟩}, fun x hx => by simp [hx]⟩
  continuous_antipode := isCoordContinuous_of_vanish _ fun c =>
    ⟨{c}, fun x hx => by simp [hx]⟩
  coassoc := ⟨gaComulLeft, gaComulRight,
    isCoordContinuous_of_vanish _ fun c =>
      ⟨{(⟨c.1.down + c.2.1.down⟩, c.2.2)}, fun x hx => by simp [hx]⟩,
    isCoordContinuous_of_vanish _ fun c =>
      ⟨{(c.1, ⟨c.2.1.down + c.2.2.down⟩)}, fun x hx => by simp [hx]⟩,
    fun a b => by funext q; simp [PowerSeries.outerProduct, mul_assoc],
    fun a b => by funext q; simp [PowerSeries.outerProduct]; ring,
    LinearMap.ext fun f => by
      funext q
      simp only [LinearMap.comp_apply, gaComulLeft_apply, gaComulRight_apply, gaComul_apply]
      rw [← mul_assoc, ← mul_assoc, ← add_assoc]
      exact_mod_cast congrArg (· * coeff (q.1.down + q.2.1.down + q.2.2.down) f)
        (congrArg (Nat.cast : ℕ → 𝕜) (choose_mul_choose q.1.down q.2.1.down q.2.2.down))⟩
  comul_mul := ⟨gaMulTwo,
    fun t => isCoordContinuous_of_vanish _ fun c =>
      ⟨(antidiagonal c.1.down ×ˢ antidiagonal c.2.down).image fun p => (⟨p.1.2⟩, ⟨p.2.2⟩),
        fun x hx => by
          rw [gaMulTwo_apply]
          exact sum_eq_zero fun p hp => by rw [hx _ (mem_image_of_mem _ hp), mul_zero]⟩,
    fun t => isCoordContinuous_of_vanish _ fun c =>
      ⟨(antidiagonal c.1.down ×ˢ antidiagonal c.2.down).image fun p => (⟨p.1.1⟩, ⟨p.2.1⟩),
        fun x hx => by
          rw [LinearMap.flip_apply, gaMulTwo_apply]
          exact sum_eq_zero fun p hp => by rw [hx _ (mem_image_of_mem _ hp), zero_mul]⟩,
    fun a b c d => by
      funext q
      simp only [gaMulTwo_apply, PowerSeries.outerProduct, gaCoord_apply, coeff_mul,
        sum_mul_sum, ← sum_product']
      exact sum_congr rfl fun _ _ => by ring,
    fun a b => by funext q; exact gaComul_mul a b q.1.down q.2.down⟩
  comul_one := by
    funext q
    simp only [gaComul_apply, coeff_one, PowerSeries.outerProduct, gaCoord_apply]
    split_ifs <;> simp_all
  counit_comul := ⟨gaCounitLeft, gaCounitRight,
    isCoordContinuous_of_vanish _ fun c => ⟨{(⟨0⟩, c)}, fun x hx => by simp [gaCounitLeft, hx]⟩,
    isCoordContinuous_of_vanish _ fun c => ⟨{(c, ⟨0⟩)}, fun x hx => by simp [gaCounitRight, hx]⟩,
    fun a b => by funext n; simp [gaCounitLeft, PowerSeries.outerProduct],
    fun a b => by funext n; simp [gaCounitRight, PowerSeries.outerProduct, mul_comm],
    fun a => ⟨by funext n; simp [gaCounitLeft], by funext n; simp [gaCounitRight]⟩⟩
  antipode_comul := ⟨gaAntipodeLeft, gaAntipodeRight,
    isCoordContinuous_of_vanish _ fun c =>
      ⟨(antidiagonal c.down).image fun p => (⟨p.1⟩, ⟨p.2⟩), fun x hx => by
        rw [gaAntipodeLeft_apply]
        exact sum_eq_zero fun p hp => by rw [hx _ (mem_image_of_mem _ hp), mul_zero]⟩,
    isCoordContinuous_of_vanish _ fun c =>
      ⟨(antidiagonal c.down).image fun p => (⟨p.1⟩, ⟨p.2⟩), fun x hx => by
        rw [gaAntipodeRight_apply]
        exact sum_eq_zero fun p hp => by rw [hx _ (mem_image_of_mem _ hp), mul_zero]⟩,
    fun a b => by
      funext n
      simp [gaAntipodeLeft, PowerSeries.outerProduct, coeff_mul, mul_assoc],
    fun a b => by
      funext n
      simp [gaAntipodeRight, PowerSeries.outerProduct, coeff_mul, mul_left_comm],
    fun a => ⟨by
      funext n
      simp only [gaAntipodeLeft_apply, gaComul_apply, gaCoord_apply, gaCounit_apply,
        coeffAlgebra_algebraMap]
      exact antipodeLeft_comul a n.down, by
      funext n
      simp only [gaAntipodeRight_apply, gaComul_apply, gaCoord_apply, gaCounit_apply,
        coeffAlgebra_algebraMap]
      exact antipodeRight_comul a n.down⟩⟩
  classicalLimit := ⟨Unit, (gaLimit : PowerSeries 𝕜 →+* MvPowerSeries Unit k), gaLimit_surjective,
    gaLimit_eq_zero, gaLimit_smul,
    fun d => ⟨{⟨d ()⟩}, fun b hb => by
      rw [mvCoeff_eq, gaLimit_coeff]
      exact X_dvd_iff.mp (hb _ (mem_singleton_self _))⟩,
    fun j => ⟨{Finsupp.single () j.down}, fun b hb => X_dvd_iff.mpr (by
      have h := hb _ (mem_singleton_self _)
      rwa [mvCoeff_eq, gaLimit_coeff, Finsupp.single_eq_same] at h)⟩⟩

def formalAdditiveGroup : HFormalGroup.{u, u} k where
  Functions := PowerSeries 𝕜
  algebra := coeffAlgebra
  Index := Idx
  qfsh := formalAdditiveQFSH


section Dual

attribute [local instance 10] QuantizedBasicSanity.seriesAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

local notation "𝕌" => UniversalEnvelopingAlgebra k k
local notation "𝔸" => PowerSeries (UniversalEnvelopingAlgebra k k)

abbrev gen : 𝕌 := UniversalEnvelopingAlgebra.ι k (1 : k)

lemma ueaBasis_apply (n : Idx) :
    (QuantizedBasicSanity.ueaBasis (k := k)) n = gen ^ n.down := by
  simp [QuantizedBasicSanity.ueaBasis, QuantizedBasicSanity.polyEquivUEA, Polynomial.aeval_monomial]

lemma comul_gen : Coalgebra.comul (R := k) (gen : 𝕌) = gen ⊗ₜ 1 + 1 ⊗ₜ gen :=
  UniversalEnvelopingAlgebra.lift_ι_apply k (UniversalEnvelopingAlgebra.primitiveLieHom k k) 1

lemma counit_gen : Coalgebra.counit (R := k) (gen : 𝕌) = 0 :=
  UniversalEnvelopingAlgebra.lift_ι_apply k 0 1

lemma comul_gen_pow (N : ℕ) : Coalgebra.comul (R := k) ((gen : 𝕌) ^ N) =
    ∑ m ∈ range (N + 1), N.choose m • ((gen ^ m) ⊗ₜ[k] (gen ^ (N - m))) := by
  rw [← Bialgebra.comulAlgHom_apply, map_pow, Bialgebra.comulAlgHom_apply, comul_gen,
    (show Commute ((gen : 𝕌) ⊗ₜ[k] (1 : 𝕌)) (1 ⊗ₜ gen) by
      simp [Commute, SemiconjBy, Algebra.TensorProduct.tmul_mul_tmul]).add_pow]
  exact sum_congr rfl fun m _ => by
      rw [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow,
        Algebra.TensorProduct.tmul_mul_tmul, one_pow, one_pow, mul_one, one_mul]
      exact (nsmul_eq_mul' _ _).symm

lemma counit_gen_pow (n : ℕ) :
    Coalgebra.counit (R := k) ((gen : 𝕌) ^ n) = if n = 0 then 1 else 0 := by
  rw [← Bialgebra.counitAlgHom_apply, map_pow, Bialgebra.counitAlgHom_apply, counit_gen]
  cases n <;> simp

lemma sum_antidiagonal_three {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℕ → ℕ → ℕ → M) :
    ∑ p ∈ antidiagonal N, ∑ q ∈ antidiagonal p.2, f q.1 p.1 q.2 =
      ∑ r ∈ antidiagonal N, ∑ s ∈ antidiagonal r.2, f r.1 s.1 s.2 := by
  rw [sum_sigma', sum_sigma']
  refine sum_nbij' (fun x => ⟨(x.2.1, x.1.1 + x.2.2), (x.1.1, x.2.2)⟩)
    (fun x => ⟨(x.2.1, x.1.1 + x.2.2), (x.1.1, x.2.2)⟩) ?_ ?_ ?_ ?_ ?_
  all_goals
    rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩
    simp only [mem_sigma, HasAntidiagonal.mem_antidiagonal,
      Sigma.mk.inj_iff, Prod.mk.injEq, heq_eq_eq, and_true, true_and, imp_true_iff]
  all_goals omega

lemma coeff_series_smul (c : 𝕜) (a : 𝔸) (m : ℕ) :
    coeff m (c • a) = ∑ q ∈ antidiagonal m, coeff q.1 c • coeff q.2 a := by
  rw [QuantizedBasicSanity.series_smul, coeff_mul]
  simp [coeff_map, Algebra.smul_def]

def pairU (v : Idx → 𝕜) : 𝕌 →ₗ[k] 𝕜 := (QuantizedBasicSanity.ueaBasis (k := k)).constr k v

lemma pairU_gen_pow (v : Idx → 𝕜) (n : ℕ) : pairU v ((gen : 𝕌) ^ n) = v ⟨n⟩ := by
  rw [pairU, ← ueaBasis_apply ⟨n⟩, Module.Basis.constr_basis]

def pairS (v : Idx → 𝕜) : 𝔸 →ₗ[𝕜] 𝕜 where
  toFun a := PowerSeries.mk fun N => ∑ p ∈ antidiagonal N, coeff p.1 (pairU v (coeff p.2 a))
  map_add' a b := by ext N; simp [sum_add_distrib]
  map_smul' c a := by
    ext N
    simp only [coeff_mk, coeff_series_smul, map_sum, map_smul, RingHom.id_apply, smul_eq_mul,
      coeff_mul, mul_sum]
    exact sum_antidiagonal_three N fun i j l => coeff i c * coeff j (pairU v (coeff l a))

lemma pairS_C (v : Idx → 𝕜) (x : 𝕌) : pairS v (C x) = pairU v x := by
  ext N
  simp only [pairS, LinearMap.coe_mk, AddHom.coe_mk, coeff_mk]
  rw [sum_eq_single_of_mem (N, 0) (by simp)]
  · simp
  · rintro ⟨i, j⟩ hp hne
    rw [HasAntidiagonal.mem_antidiagonal] at hp
    have hj : j ≠ 0 := by rintro rfl; exact hne (by simp_all)
    simp [coeff_C, hj]

lemma dual_ext {F G : 𝔸 →ₗ[𝕜] 𝕜} (h : ∀ n : ℕ, F (C ((gen : 𝕌) ^ n)) = G (C (gen ^ n))) :
    F = G := by
  refine QuantizedBasicSanity.series_ext fun x => ?_
  rw [← (QuantizedBasicSanity.ueaBasis (k := k)).linearCombination_repr x,
    Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_sum, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← QuantizedBasicSanity.C_smul_C, map_smul, map_smul, ueaBasis_apply, h]

def pairSLin : (Idx → 𝕜) →ₗ[𝕜] Module.Dual 𝕜 𝔸 where
  toFun := pairS
  map_add' v w := dual_ext fun n => by
    rw [LinearMap.add_apply, pairS_C, pairS_C, pairS_C, pairU_gen_pow, pairU_gen_pow,
      pairU_gen_pow]
    rfl
  map_smul' c v := dual_ext fun n => by
    rw [LinearMap.smul_apply, pairS_C, pairS_C, pairU_gen_pow, pairU_gen_pow]
    rfl

@[simp] lemma pairSLin_apply (v : Idx → 𝕜) (a : 𝔸) : pairSLin v a = pairS v a := rfl

def wt : (Idx → 𝕜) →ₗ[𝕜] (Idx → 𝕜) :=
  LinearMap.pi fun i => ((i.down.factorial : ℕ) : 𝕜) • LinearMap.proj i

@[simp] lemma wt_apply (v : Idx → 𝕜) (i : Idx) : wt v i = (i.down.factorial : 𝕜) * v i := rfl

def toDualLin : PowerSeries 𝕜 →ₗ[𝕜] Module.Dual 𝕜 𝔸 :=
  pairSLin ∘ₗ wt ∘ₗ (gaCoord : PowerSeries 𝕜 ≃ₗ[𝕜] (Idx → 𝕜)).toLinearMap

lemma toDualLin_C_gen_pow (b : PowerSeries 𝕜) (n : ℕ) :
    toDualLin b (C ((gen : 𝕌) ^ n)) = (n.factorial : 𝕜) * coeff n b := by
  change pairS (wt (gaCoord b)) _ = _
  rw [pairS_C, pairU_gen_pow, wt_apply, gaCoord_apply]

variable [CharZero k]

def fromDual (φ : Module.Dual 𝕜 𝔸) : PowerSeries 𝕜 :=
  PowerSeries.mk fun n => (C ((n.factorial : k)⁻¹) : 𝕜) * φ (C ((gen : 𝕌) ^ n))

lemma C_inv_factorial_mul (n : ℕ) :
    (C ((n.factorial : k)⁻¹) : 𝕜) * (n.factorial : 𝕜) = 1 := by
  rw [← map_natCast (C (R := k)), ← map_mul, inv_mul_cancel₀ (by exact_mod_cast
    n.factorial_ne_zero), map_one]

def toDualEquiv : PowerSeries 𝕜 ≃ₗ[𝕜] Module.Dual 𝕜 𝔸 :=
  { toDualLin with
    invFun := fromDual
    left_inv := fun b => by
      refine PowerSeries.ext fun n => ?_
      change coeff n (fromDual (toDualLin b)) = _
      rw [fromDual, coeff_mk, toDualLin_C_gen_pow, ← mul_assoc, C_inv_factorial_mul, one_mul]
    right_inv := fun φ => dual_ext fun n => by
      change toDualLin (fromDual φ) _ = _
      rw [toDualLin_C_gen_pow, fromDual, coeff_mk, ← mul_assoc, mul_comm (n.factorial : 𝕜),
        C_inv_factorial_mul, one_mul] }

lemma toDualEquiv_C (b : PowerSeries 𝕜) (x : 𝕌) :
    toDualEquiv b (C x) = pairU (wt (gaCoord b)) x := pairS_C _ x

lemma toDualEquiv_C_gen_pow (b : PowerSeries 𝕜) (n : ℕ) :
    toDualEquiv b (C ((gen : 𝕌) ^ n)) = (n.factorial : 𝕜) * coeff n b :=
  toDualLin_C_gen_pow b n

omit [CharZero k] in
lemma coeff_shift (a : 𝔸) (j : ℕ) : coeff j (PowerSeries.mk fun p => coeff (p + 1) a) =
    coeff (j + 1) a := coeff_mk _ _

omit [CharZero k] in
lemma dvd_sub_partial (F : 𝔸 →ₗ[𝕜] 𝕜) (n : ℕ) (a : 𝔸) :
    (X : 𝕜) ^ n ∣ F a - ∑ j ∈ range n, (X : 𝕜) ^ j * F (C (coeff j a)) := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    have e : F a = X * F (PowerSeries.mk fun p => coeff (p + 1) a) + F (C (coeff 0 a)) := by
      conv_lhs => rw [eq_X_mul_shift_add_const a]
      rw [← QuantizedBasicSanity.X_smul_series (k := k) (U := 𝕌), map_add, map_smul, smul_eq_mul,
        coeff_zero_eq_constantCoeff_apply]
    obtain ⟨c, hc⟩ := ih (PowerSeries.mk fun p => coeff (p + 1) a)
    simp only [coeff_shift] at hc
    refine ⟨c, ?_⟩
    rw [sum_range_succ', e, pow_succ', mul_assoc, ← hc]
    simp only [pow_succ', mul_assoc, ← mul_sum, pow_zero, one_mul]
    ring

def pairTensor (b b' : PowerSeries 𝕜) : TensorProduct 𝕜 𝔸 𝔸 →ₗ[𝕜] 𝕜 :=
  TensorProduct.lift ((LinearMap.mul 𝕜 𝕜).compl₁₂ (toDualEquiv b) (toDualEquiv b'))

lemma pairTensor_tmul (b b' : PowerSeries 𝕜) (p q : 𝔸) :
    pairTensor b b' (p ⊗ₜ q) = toDualEquiv b p * toDualEquiv b' q := rfl

lemma pairTensor_comul (b b' : PowerSeries 𝕜) (x : 𝕌) :
    pairTensor b b' (QuantizedBasicSanity.constTensor (Coalgebra.comul (R := k) x)) =
      toDualEquiv (b * b') (C x) := by
  let Λ : 𝕌 →ₗ[k] 𝕜 :=
    { toFun := fun x => pairTensor b b'
        (QuantizedBasicSanity.constTensor (Coalgebra.comul (R := k) x))
      map_add' := fun x y => by simp only [map_add]
      map_smul' := fun r x => by
        rw [map_smul, QuantizedBasicSanity.constTensor_smul, map_smul, RingHom.id_apply,
          smul_eq_mul, PowerSeries.smul_eq_C_mul] }
  have hΛ : Λ = pairU (wt (gaCoord (b * b'))) := by
    refine (QuantizedBasicSanity.ueaBasis (k := k)).ext fun i => ?_
    obtain ⟨N⟩ := i
    rw [ueaBasis_apply]
    change pairTensor b b' (QuantizedBasicSanity.constTensor
      (Coalgebra.comul (R := k) ((gen : 𝕌) ^ N))) = pairU _ (gen ^ N)
    rw [comul_gen_pow, map_sum, map_sum, pairU_gen_pow, wt_apply, gaCoord_apply]
    change _ = (N.factorial : 𝕜) * coeff N (b * b')
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum]
    refine sum_congr rfl fun m hm => ?_
    have hm : m ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hm)
    rw [map_nsmul, map_nsmul, QuantizedBasicSanity.constTensor_tmul, pairTensor_tmul,
      toDualEquiv_C_gen_pow, toDualEquiv_C_gen_pow, nsmul_eq_mul]
    have h := congrArg (Nat.cast : ℕ → 𝕜) (Nat.choose_mul_factorial_mul_factorial hm)
    push_cast at h
    linear_combination (coeff m b * coeff (N - m) b') * h
  rw [toDualEquiv_C, ← hΛ]
  rfl

lemma toDualEquiv_one : toDualEquiv (1 : PowerSeries 𝕜) =
    (QuantizedBasicSanity.ueaSelfHopf (k := k)).counit.toLinearMap := dual_ext fun n => by
  rw [toDualEquiv_C_gen_pow, AlgHom.toLinearMap_apply]
  change _ = QuantizedBasicSanity.seriesCounit k 𝕌 (C (gen ^ n))
  rw [QuantizedBasicSanity.seriesCounit_C, counit_gen_pow]
  cases n <;> simp

lemma toDualEquiv_mul (b b' : PowerSeries 𝕜) (a : 𝔸) (n : ℕ) (l : List (𝔸 × 𝔸))
    (h : AdicCompletion.eval (Ideal.span {(X : 𝕜)}) _ n
        ((QuantizedBasicSanity.ueaSelfHopf (k := k)).comul a) =
      Submodule.Quotient.mk (l.map fun p => p.1 ⊗ₜ[𝕜] p.2).sum) :
    (X : 𝕜) ^ n ∣ toDualEquiv (b * b') a -
      (l.map fun p => toDualEquiv b p.1 * toDualEquiv b' p.2).sum := by
  have h' : (Submodule.Quotient.mk (QuantizedBasicSanity.partialComul k 𝕌 n a) :
      _ ⧸ (Ideal.span {(X : 𝕜)} ^ n • ⊤ : Submodule 𝕜 (TensorProduct 𝕜 𝔸 𝔸))) =
      Submodule.Quotient.mk (l.map fun p => p.1 ⊗ₜ[𝕜] p.2).sum := h
  obtain ⟨y, hy⟩ := (QuantizedBasicSanity.mem_pow_smul_top n _).mp
    ((Submodule.Quotient.eq _).mp h')
  have hl : (l.map fun p => toDualEquiv b p.1 * toDualEquiv b' p.2).sum =
      pairTensor b b' (l.map fun p => p.1 ⊗ₜ[𝕜] p.2).sum := by
    rw [map_list_sum, List.map_map]
    rfl
  have hp : pairTensor b b' (QuantizedBasicSanity.partialComul k 𝕌 n a) =
      ∑ j ∈ range n, (X : 𝕜) ^ j * toDualEquiv (b * b') (C (coeff j a)) := by
    simp only [QuantizedBasicSanity.partialComul, map_sum, map_smul, smul_eq_mul,
      pairTensor_comul]
  have e : toDualEquiv (b * b') a - pairTensor b b' (l.map fun p => p.1 ⊗ₜ[𝕜] p.2).sum =
      (toDualEquiv (b * b') a - pairTensor b b' (QuantizedBasicSanity.partialComul k 𝕌 n a)) +
        X ^ n * pairTensor b b' y := by
    have hX : (X : 𝕜) ^ n * pairTensor b b' y = pairTensor b b' ((X : 𝕜) ^ n • y) := by
      rw [map_smul, smul_eq_mul]
    rw [hX, ← hy, map_sub]
    ring
  rw [hl, e, hp]
  exact dvd_add (dvd_sub_partial _ n a) (dvd_mul_right _ _)

def suppN (a : 𝔸) (n : ℕ) : Finset Idx :=
  (range n).biUnion fun m => ((QuantizedBasicSanity.ueaBasis (k := k)).repr (coeff m a)).support

omit [CharZero k] in
lemma pairS_dvd (v : Idx → 𝕜) (a : 𝔸) (n : ℕ) (h : ∀ i ∈ suppN a n, (X : 𝕜) ^ n ∣ v i) :
    (X : 𝕜) ^ n ∣ pairS v a := by
  rw [X_pow_dvd_iff]
  intro N hN
  simp only [pairS, LinearMap.coe_mk, AddHom.coe_mk, coeff_mk]
  refine sum_eq_zero fun p hp => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hp
  rw [pairU, Module.Basis.constr_apply, Finsupp.sum, map_sum]
  refine sum_eq_zero fun i hi => ?_
  rw [PowerSeries.coeff_smul]
  have := h i (mem_biUnion.mpr ⟨p.2, mem_range.mpr (by omega), hi⟩)
  rw [X_pow_dvd_iff.mp this p.1 (by omega), smul_zero]

def innerVec (a' : 𝔸) : (Idx × Idx → 𝕜) →ₗ[𝕜] (Idx → 𝕜) :=
  LinearMap.pi fun i => pairSLin.flip a' ∘ₗ wt ∘ₗ LinearMap.funLeft 𝕜 𝕜 (fun i' => (i, i'))

def pairTwo (a a' : 𝔸) : (Idx × Idx → 𝕜) →ₗ[𝕜] 𝕜 :=
  pairSLin.flip a ∘ₗ wt ∘ₗ innerVec a'

omit [CharZero k] in
lemma pairTwo_apply (a a' : 𝔸) (t : Idx × Idx → 𝕜) :
    pairTwo a a' t = pairS (wt fun i => pairS (wt fun i' => t (i, i')) a') a := rfl

omit [CharZero k] in
lemma isCoordContinuous_pairTwo (a a' : 𝔸) :
    IsCoordContinuous (LinearMap.pi fun _ : Unit => pairTwo a a') := by
  intro _ n
  refine ⟨suppN a n ×ˢ suppN a' n, fun t ht => ?_⟩
  rw [LinearMap.pi_apply, pairTwo_apply]
  refine pairS_dvd _ _ _ fun i hi => ?_
  rw [wt_apply]
  refine Dvd.dvd.mul_left (pairS_dvd _ _ _ fun i' hi' => ?_) _
  rw [wt_apply]
  exact (ht _ (mem_product.mpr ⟨hi, hi'⟩)).mul_left _

lemma pairTwo_outer (a a' : 𝔸) (b b' : PowerSeries 𝕜) :
    pairTwo a a' (PowerSeries.outerProduct (gaCoord b) (gaCoord b')) =
      toDualEquiv b a * toDualEquiv b' a' := by
  have hin : innerVec a' (PowerSeries.outerProduct (gaCoord b) (gaCoord b')) =
      toDualEquiv b' a' • gaCoord b := by
    funext i
    change pairSLin (wt (gaCoord b i • gaCoord b')) a' = _
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, Pi.smul_apply, smul_eq_mul,
      mul_comm]
    rfl
  change pairSLin (wt (innerVec a' _)) a = _
  rw [hin, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_comm]
  rfl

lemma pairTwo_comul (a a' : 𝔸) (b : PowerSeries 𝕜) :
    pairTwo a a' (gaComul b) = toDualEquiv b (a * a') := by
  have key : pairSLin (wt (innerVec a' (gaComul b))) =
      toDualEquiv b ∘ₗ LinearMap.mulRight 𝕜 a' := by
    refine dual_ext fun i => ?_
    rw [pairSLin_apply, pairS_C, pairU_gen_pow, wt_apply, LinearMap.comp_apply,
      LinearMap.mulRight_apply]
    have key' : (i.factorial : 𝕜) • pairSLin (wt fun i' => gaComul b ((⟨i⟩ : ULift.{u} ℕ), i')) =
        toDualEquiv b ∘ₗ LinearMap.mulLeft 𝕜 (C ((gen : 𝕌) ^ i)) := by
      refine dual_ext fun j => ?_
      rw [LinearMap.smul_apply, pairSLin_apply, pairS_C, pairU_gen_pow, wt_apply,
        gaComul_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, ← map_mul, ← pow_add,
        toDualEquiv_C_gen_pow, smul_eq_mul]
      change (i.factorial : 𝕜) * ((j.factorial : 𝕜) * ((((i + j).choose i : ℕ) : 𝕜) *
        coeff (i + j) b)) = _
      have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right i j)
      rw [Nat.add_sub_cancel_left] at h
      replace h := congrArg (Nat.cast : ℕ → 𝕜) h
      push_cast at h
      linear_combination coeff (i + j) b * h
    exact LinearMap.congr_fun key' a'
  exact LinearMap.congr_fun key a

def formalAdditiveDual : (QuantizedBasicSanity.ueaSelfHopf (k := k)).DualFormalGroup where
  toHFormalGroup := formalAdditiveGroup
  toDual := toDualEquiv
  toDual_one := toDualEquiv_one
  toDual_mul := toDualEquiv_mul
  toDual_comul a a' := ⟨LinearMap.pi fun _ => pairTwo a a', isCoordContinuous_pairTwo a a',
    fun b b' => funext fun _ => pairTwo_outer a a' b b',
    fun b => funext fun _ => pairTwo_comul a a' b⟩

def formalAdditiveDualRat : (QuantizedBasicSanity.ueaSelfHopf (k := ℚ)).DualFormalGroup :=
  formalAdditiveDual


end Dual

end QT.Witnesses.RingTheory.HopfAlgebra.Quantized.Basic
