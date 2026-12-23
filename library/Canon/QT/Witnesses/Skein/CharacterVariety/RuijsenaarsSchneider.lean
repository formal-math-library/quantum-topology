import Canon.Skein.CharacterVariety.RuijsenaarsSchneider
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Algebra.TrivSqZeroExt.Basic

noncomputable section

open MvPolynomial RuijsenaarsSchneider

namespace QT.Witnesses.Skein.CharacterVariety.RuijsenaarsSchneider

variable {n : ℕ} {k : Type*} [Field k]

local notation "𝓟" => MvPolynomial (Fin n ⊕ Fin n) k
local notation "𝓛" => CoordinateRing n k

/-- The coordinate `y_s` of the phase space (`y (inl i) = x_i`, `y (inr i) = p_i`). -/
def coord (s : Fin n ⊕ Fin n) : 𝓛 := algebraMap 𝓟 𝓛 (X s)

/-- The dual-number lift `p ↦ (p, d p)` of a derivation `d : k[x, p] → L`. -/
def dualHom (d : Derivation k 𝓟 𝓛) : 𝓟 →+* TrivSqZeroExt 𝓛 𝓛 where
  toFun p := TrivSqZeroExt.inl (algebraMap 𝓟 𝓛 p) + TrivSqZeroExt.inr (d p)
  map_one' := TrivSqZeroExt.ext (by simp) (by simp)
  map_mul' a b := TrivSqZeroExt.ext (by simp) (by
    simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add,
      TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
      Derivation.leibniz, Algebra.smul_def, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
      smul_eq_mul, add_zero, zero_add]
    ring)
  map_zero' := TrivSqZeroExt.ext (by simp) (by simp)
  map_add' a b := TrivSqZeroExt.ext (by simp) (by simp)

/-- The dual-number lift of a derivation, extended to the localisation. -/
def dualLift (d : Derivation k 𝓟 𝓛) : 𝓛 →+* TrivSqZeroExt 𝓛 𝓛 :=
  IsLocalization.lift (M := denominators n k) (S := 𝓛) (P := TrivSqZeroExt 𝓛 𝓛)
    (g := dualHom d) fun s => TrivSqZeroExt.isUnit_iff_isUnit_fst.2 (by
      simpa [dualHom] using IsLocalization.map_units (M := denominators n k) 𝓛 s)

lemma dualLift_algebraMap (d : Derivation k 𝓟 𝓛) (p : 𝓟) :
    dualLift d (algebraMap 𝓟 𝓛 p) =
      TrivSqZeroExt.inl (algebraMap 𝓟 𝓛 p) + TrivSqZeroExt.inr (d p) :=
  IsLocalization.lift_eq (M := denominators n k) (S := 𝓛) (P := TrivSqZeroExt 𝓛 𝓛) _ p

lemma fst_dualLift (d : Derivation k 𝓟 𝓛) (x : 𝓛) : (dualLift d x).fst = x := by
  have h : (TrivSqZeroExt.fstHom 𝓛 𝓛 𝓛).toRingHom.comp (dualLift d) = RingHom.id 𝓛 :=
    IsLocalization.ringHom_ext (denominators n k) (RingHom.ext fun p => by
      simp [dualLift_algebraMap])
  exact congrArg (fun f : 𝓛 →+* 𝓛 => f x) h

/-- The extension of a derivation `k[x, p] → L` to a derivation of the localisation `L`. -/
def extend (d : Derivation k 𝓟 𝓛) : Derivation k 𝓛 𝓛 where
  toFun x := (dualLift d x).snd
  map_add' x y := by simp
  map_smul' c x := by
    have h0 : (dualLift d (algebraMap k 𝓛 c)).snd = 0 := by
      rw [IsScalarTower.algebraMap_apply k 𝓟 𝓛, dualLift_algebraMap]
      simp
    rw [Algebra.smul_def, map_mul, TrivSqZeroExt.snd_mul, h0, fst_dualLift,
      RingHom.id_apply, Algebra.smul_def]
    simp [smul_eq_mul]
  map_one_eq_zero' := by simp
  leibniz' x y := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, TrivSqZeroExt.snd_mul, fst_dualLift,
      smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    ring

lemma extend_algebraMap (d : Derivation k 𝓟 𝓛) (p : 𝓟) :
    extend d (algebraMap 𝓟 𝓛 p) = d p := by
  show (dualLift d _).snd = _
  simp [dualLift_algebraMap]

/-- A `k`-linear Leibniz map on `L` vanishing on the coordinates is zero. -/
lemma eq_zero_of_coord (F : 𝓛 →ₗ[k] 𝓛) (hF : ∀ a b, F (a * b) = F a * b + a * F b)
    (h : ∀ s, F (coord s) = 0) (x : 𝓛) : F x = 0 := by
  have h1 : F 1 = 0 := by
    have := hF 1 1
    simp only [mul_one, one_mul] at this
    linear_combination -this
  have hp (p : 𝓟) : F (algebraMap 𝓟 𝓛 p) = 0 := by
    induction p using MvPolynomial.induction_on with
    | C c =>
      have hc : algebraMap 𝓟 𝓛 (C c) = c • 1 := by
        rw [Algebra.smul_def, mul_one, IsScalarTower.algebraMap_apply k 𝓟 𝓛,
          MvPolynomial.algebraMap_eq]
      rw [hc, map_smul, h1, smul_zero]
    | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
    | mul_X p s hp => rw [map_mul, hF, hp, ← coord, h, zero_mul, mul_zero, add_zero]
  obtain ⟨⟨p, s⟩, rfl⟩ := IsLocalization.mk'_surjective (denominators n k) x
  have hs := IsLocalization.mk'_spec 𝓛 p s
  have := congrArg F hs
  rw [hF, hp, hp, mul_zero, add_zero] at this
  exact (IsLocalization.map_units 𝓛 s).mul_left_eq_zero.1 this

/-- The Euler derivation `y_s ∂_{y_s}` of `L`. -/
def euler (s : Fin n ⊕ Fin n) : Derivation k 𝓛 𝓛 :=
  extend (MvPolynomial.mkDerivation k (Pi.single s (coord s)))

lemma euler_coord (s t : Fin n ⊕ Fin n) :
    euler (k := k) s (coord t) = if t = s then coord t else 0 := by
  rw [euler, show coord t = algebraMap 𝓟 𝓛 (X t) from rfl, extend_algebraMap,
    MvPolynomial.mkDerivation_X, Pi.single_apply]
  split_ifs with h <;> simp [h, coord]

/-- The log-canonical bracket
`{f, g} = Σ_i (x_i ∂_{x_i} f · p_i ∂_{p_i} g - p_i ∂_{p_i} f · x_i ∂_{x_i} g)`. -/
def bracket : 𝓛 →ₗ[k] 𝓛 →ₗ[k] 𝓛 :=
  LinearMap.mk₂ k (fun f g => ∑ i, (euler (.inl i) f * euler (.inr i) g -
      euler (.inr i) f * euler (.inl i) g))
    (fun f f' g => by
      simp only [map_add, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring)
    (fun c f g => by
      simp only [Derivation.map_smul, Finset.smul_sum, smul_sub, smul_mul_assoc])
    (fun f g g' => by
      simp only [map_add, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring)
    (fun c f g => by
      simp only [Derivation.map_smul, Finset.smul_sum, smul_sub, mul_smul_comm])

lemma bracket_apply (f g : 𝓛) : bracket f g = ∑ i, (euler (.inl i) f * euler (.inr i) g -
    euler (.inr i) f * euler (.inl i) g) := rfl

lemma bracket_self (f : 𝓛) : bracket f f = 0 := by
  rw [bracket_apply]
  exact Finset.sum_eq_zero fun _ _ => by ring

lemma bracket_leibniz (a b c : 𝓛) : bracket a (b * c) = bracket a b * c + b * bracket a c := by
  simp only [bracket_apply, Derivation.leibniz, smul_eq_mul, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma bracket_antisymm (a b : 𝓛) : bracket a b = -bracket b a := by
  have h := bracket_self (a + b)
  simp only [map_add, LinearMap.add_apply, bracket_self, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h)

lemma bracket_one (a : 𝓛) : bracket a 1 = 0 := by
  have h := bracket_leibniz a 1 1
  simp only [mul_one, one_mul, left_eq_add] at h
  exact h

/-- The structure constants `{y_s, y_t} = c s t · y_s y_t`: `{x_i, p_j} = δ_ij x_i p_j`. -/
def const : Fin n ⊕ Fin n → Fin n ⊕ Fin n → 𝓛
  | .inl i, .inr j => if i = j then 1 else 0
  | .inr i, .inl j => if i = j then -1 else 0
  | _, _ => 0

lemma const_antisymm (s t : Fin n ⊕ Fin n) : const (k := k) s t = -const t s := by
  rcases s with i | i <;> rcases t with j | j <;> simp only [const, neg_zero] <;>
    split_ifs <;> simp_all

lemma bracket_const (a : 𝓛) (s t : Fin n ⊕ Fin n) : bracket a (const s t) = 0 := by
  rcases s with i | i <;> rcases t with j | j <;> simp only [const] <;> (try split_ifs) <;>
    simp [bracket_one]

lemma bracket_coord (s t : Fin n ⊕ Fin n) :
    bracket (coord s) (coord t) = const (k := k) s t * (coord s * coord t) := by
  rw [bracket_apply]
  simp only [euler_coord, ite_mul, mul_ite, zero_mul, mul_zero]
  rcases s with i | i <;> rcases t with j | j <;>
    simp [const, Finset.sum_ite_eq, eq_comm] <;> (try split_ifs) <;> (try simp_all) <;> ring

/-- The Jacobiator of the bracket, `c ↦ {a, {b, c}} - {{a, b}, c} - {b, {a, c}}`. -/
def jac (a b : 𝓛) : 𝓛 →ₗ[k] 𝓛 :=
  bracket a ∘ₗ bracket b - bracket (bracket a b) - bracket b ∘ₗ bracket a

lemma jac_apply (a b c : 𝓛) :
    jac a b c = bracket a (bracket b c) - bracket (bracket a b) c - bracket b (bracket a c) :=
  rfl

lemma jac_leibniz (a b c d : 𝓛) : jac a b (c * d) = jac a b c * d + c * jac a b d := by
  simp only [jac_apply, bracket_leibniz, map_add]
  ring

lemma jac_swap12 (a b c : 𝓛) : jac a b c = -jac b a c := by
  have h : bracket (bracket b a) c = -bracket (bracket a b) c := by
    rw [bracket_antisymm b a]; simp
  simp only [jac_apply, h]
  abel

lemma jac_swap23 (a b c : 𝓛) : jac a b c = -jac a c b := by
  have h1 : bracket a (bracket c b) = -bracket a (bracket b c) := by
    rw [bracket_antisymm c b, map_neg]
  have h2 : bracket (bracket a c) b = -bracket b (bracket a c) := bracket_antisymm _ _
  have h3 : bracket c (bracket a b) = -bracket (bracket a b) c := bracket_antisymm _ _
  simp only [jac_apply, h1, h2, h3]
  abel

lemma jac_cycle (a b c : 𝓛) : jac a b c = jac b c a := by
  rw [jac_swap12, jac_swap23, neg_neg]

lemma bracket_coord_mul (s t u : Fin n ⊕ Fin n) :
    bracket (coord s) (coord t * coord u) =
      (const (k := k) s t + const s u) * (coord s * coord t * coord u) := by
  rw [bracket_leibniz, bracket_coord, bracket_coord]
  ring

lemma jac_coord (s t u : Fin n ⊕ Fin n) : jac (k := k) (coord s) (coord t) (coord u) = 0 := by
  rw [jac_apply, bracket_coord, bracket_coord, bracket_coord, bracket_leibniz, bracket_const,
    bracket_coord_mul, bracket_antisymm (const s t * _), bracket_leibniz, bracket_const,
    bracket_coord_mul, bracket_leibniz, bracket_const, bracket_coord_mul,
    const_antisymm t s, const_antisymm u s, const_antisymm u t]
  ring

lemma jac_eq_zero (a b c : 𝓛) : jac a b c = 0 := by
  have h1 (s t : Fin n ⊕ Fin n) (c : 𝓛) : jac (coord s) (coord t) c = 0 :=
    eq_zero_of_coord _ (jac_leibniz _ _) (jac_coord s t) c
  have h2 (s : Fin n ⊕ Fin n) (b c : 𝓛) : jac (coord s) b c = 0 := by
    rw [jac_swap23]
    exact neg_eq_zero.2 (eq_zero_of_coord _ (jac_leibniz _ _) (fun t => by
      rw [jac_swap23, h1, neg_zero]) b)
  rw [jac_cycle]
  exact eq_zero_of_coord _ (jac_leibniz _ _) (fun s => by rw [← jac_cycle]; exact h2 s b c) a

/-- The log-canonical Poisson algebra on the coordinate ring of `T^*(kˣ)ⁿ_reg`. -/
def logCanonical : PoissonAlgebra k 𝓛 where
  bracket := bracket
  bracket_self := bracket_self
  jacobi a b c := by
    have := jac_eq_zero a b c
    rw [jac_apply, sub_sub, sub_eq_zero] at this
    exact this
  leibniz := bracket_leibniz

/-- The trigonometric Ruijsenaars–Schneider system with `n` particles over a field `k` at any
coupling `t`: the phase space `T^*(kˣ)ⁿ_reg` with its log-canonical Poisson bracket
`{x_i, p_j} = δ_ij x_i p_j`, `{x_i, x_j} = {p_i, p_j} = 0`. -/
def system (n : ℕ) (k : Type*) [Field k] (t : k) : TrigonometricRuijsenaarsSchneider n k t where
  poisson := logCanonical
  bracket_position_momentum i j := by
    show bracket (coord (.inl i)) (coord (.inr j)) = _
    rw [bracket_coord]
    simp only [const]
    split_ifs <;> simp [coord, position, momentum]
  bracket_position_position i j := by
    show bracket (coord (.inl i)) (coord (.inl j)) = _
    rw [bracket_coord]
    simp [const]
  bracket_momentum_momentum i j := by
    show bracket (coord (.inr i)) (coord (.inr j)) = _
    rw [bracket_coord]
    simp [const]

/-- The two-particle rational trigonometric Ruijsenaars–Schneider system at coupling `t = 3`
(Ben-Zvi–Brochier–Jordan, §1.5, p. 9: the phase space `T^*(ℚˣ)²_reg` with the log-canonical
bracket). -/
def twoParticleSystem : TrigonometricRuijsenaarsSchneider 2 ℚ 3 :=
  system 2 ℚ 3

end QT.Witnesses.Skein.CharacterVariety.RuijsenaarsSchneider
