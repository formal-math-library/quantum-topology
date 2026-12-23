import Canon.RepresentationTheory.Homological.GroupCohomology.CupProduct

namespace Given_944164e9

namespace GivenExample

def target : Prop :=
    ∃ (R : Type)
      (G : Type)
      (inst2 : CommRing.{0} R)
      (inst3 : Group.{0} G)
      (inst4 : Fintype.{0} G),
      Nontrivial.{0} R ∧
      Nontrivial.{0} G ∧
      ∃ (s : TateCohomology.CupProduct.{0} R G),
      (open CategoryTheory MonoidalCategory in
        ¬ IsUnit (Nat.cast (Fintype.card G) : R) ∧
          ∃ (M N P : Rep.{0} R G) (φ : M ⊗ N ⟶ P) (r q t : Int) (h : r + q = t)
            (x : tateCohomology M r) (y : tateCohomology N q),
            s.cup φ r q t h x y ≠ 0)

end GivenExample

open CategoryTheory MonoidalCategory

namespace TC

abbrev R := ZMod 2
abbrev G := ℤˣ

section comb
variable {V : Type} [AddCommGroup V] [Module R V]

def cs (n : ℕ) : Fin n → G := fun _ => -1

lemma cs_succ (n : ℕ) : cs (n + 1) = Fin.cons (-1) (cs n) := by
  funext k
  refine Fin.cases ?_ (fun k' => ?_) k <;> simp [cs]

lemma contract_zero {n : ℕ} (g : Fin (n + 2) → G) :
    Fin.contractNth 0 (· * ·) g = Fin.cons (g 0 * g 1) (Fin.tail (Fin.tail g)) := by
  funext k
  refine Fin.cases ?_ (fun k' => ?_) k
  · simp [Fin.contractNth]
  · simp [Fin.contractNth, Fin.tail]

lemma contract_succ {n : ℕ} (j : Fin (n + 1)) (g : Fin (n + 2) → G) :
    Fin.contractNth j.succ (· * ·) g = Fin.cons (g 0) (Fin.contractNth j (· * ·) (Fin.tail g)) := by
  funext k
  refine Fin.cases ?_ (fun k' => ?_) k
  · simp [Fin.contractNth]
  · simp [Fin.contractNth, Fin.tail]

lemma tail_eq_cs_iff {n : ℕ} (g : Fin (n + 2) → G) :
    Fin.tail g = cs (n + 1) ↔ g 1 = -1 ∧ Fin.tail (Fin.tail g) = cs n := by
  rw [cs_succ, ← Fin.cons_self_tail (Fin.tail g), Fin.cons_inj]
  simp [Fin.tail]

lemma contract_zero_eq_cs_iff {n : ℕ} (g : Fin (n + 2) → G) :
    Fin.contractNth 0 (· * ·) g = cs (n + 1) ↔ g 0 * g 1 = -1 ∧ Fin.tail (Fin.tail g) = cs n := by
  rw [contract_zero, cs_succ, Fin.cons_inj]

lemma contract_succ_eq_cs_iff {n : ℕ} (j : Fin (n + 1)) (g : Fin (n + 2) → G) :
    Fin.contractNth j.succ (· * ·) g = cs (n + 1) ↔
      g 0 = -1 ∧ Fin.contractNth j (· * ·) (Fin.tail g) = cs n := by
  rw [contract_succ, cs_succ, Fin.cons_inj]

lemma count_contract (m : V) : ∀ {n : ℕ} (g : Fin (n + 1) → G),
    ∑ j : Fin (n + 1), (if Fin.contractNth j (· * ·) g = cs n then m else 0) =
      if Fin.tail g = cs n then m else 0
  | 0, g => by
    have h1 : ∀ f : Fin 0 → G, f = cs 0 := fun f => Subsingleton.elim _ _
    simp [h1]
  | n + 1, g => by
    rw [Fin.sum_univ_succ]
    have ih := count_contract m (Fin.tail g)
    simp only [contract_succ_eq_cs_iff, contract_zero_eq_cs_iff, tail_eq_cs_iff]
    have hmm : m + m = 0 := ZModModule.add_self m
    by_cases h0 : g 0 = -1
    · simp only [h0, true_and]
      rw [ih]
      by_cases ht : Fin.tail (Fin.tail g) = cs n
      · simp only [ht, and_true, if_true]
        rcases Int.units_eq_one_or (g 1) with h1 | h1 <;> simp [h1, hmm]
      · simp [ht]
    · have h0' : g 0 = 1 := by
        rcases Int.units_eq_one_or (g 0) with h | h
        · exact h
        · exact absurd h h0
      simp [h0']

def inv {n : ℕ} (j : Fin (n + 1)) (g : Fin (n + 1) → G) : Fin (n + 1) → G :=
  fun i => if (i : ℕ) = j ∨ (i : ℕ) = j + 1 then -(g i) else g i

lemma inv_inv {n : ℕ} (j : Fin (n + 1)) (g : Fin (n + 1) → G) : inv j (inv j g) = g := by
  funext i
  unfold inv
  split_ifs <;> simp

lemma inv_ne {n : ℕ} (j : Fin (n + 1)) (g : Fin (n + 1) → G) : inv j g ≠ g := by
  intro h
  have h1 := congrFun h j
  simp only [inv, true_or, if_true] at h1
  revert h1
  generalize g j = u
  revert u
  decide

lemma contract_inv {n : ℕ} (j : Fin (n + 1)) (g : Fin (n + 1) → G) :
    Fin.contractNth j (· * ·) (inv j g) = Fin.contractNth j (· * ·) g := by
  funext k
  unfold Fin.contractNth inv
  have hk := k.isLt
  split_ifs <;> simp_all <;> omega

lemma sum_contract {n : ℕ} (j : Fin (n + 1)) (f : (Fin n → G) → V) :
    ∑ g : Fin (n + 1) → G, f (Fin.contractNth j (· * ·) g) = 0 := by
  refine Finset.sum_involution (fun g _ => inv j g) ?_ ?_ ?_ ?_
  · intro g _
    rw [contract_inv]
    exact ZModModule.add_self _
  · intro g _ _
    exact inv_ne j g
  · intro g _
    exact Finset.mem_univ _
  · intro g _
    exact inv_inv j g

omit [Module R V] in
lemma sum_cons {n : ℕ} (F : G → (Fin n → G) → V) :
    ∑ g : Fin (n + 1) → G, F (g 0) (Fin.tail g) = ∑ a : G, ∑ g' : Fin n → G, F a g' := by
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_equiv (Fin.consEquiv (fun _ => G)) _ _ ?_).symm
  rintro ⟨a, g'⟩
  simp [Fin.consEquiv]

end comb

noncomputable section maps
open groupCohomology groupHomology

variable (M : Rep.{0} R G)

lemma norm_apply (m : M.V) : M.ρ.norm m = m + M.ρ (-1) m := by
  have h : (Finset.univ : Finset G) = {1, -1} := rfl
  simp [Representation.norm, h, Finset.sum_pair (show (1 : G) ≠ -1 by decide)]

lemma add_self' {V : Type} [AddCommGroup V] [Module R V] (x : V) : x + x = 0 := ZModModule.add_self x

lemma neg_one_pow_smul {V : Type} [AddCommGroup V] [Module R V] (k : ℕ) (x : V) :
    ((-1 : R) ^ k) • x = x := by
  have : (-1 : R) = 1 := by decide
  rw [this, one_pow, one_smul]

def dC (n : ℕ) : ((Fin n → G) → M.V) →ₗ[R] ((Fin (n + 1) → G) → M.V) :=
  (inhomogeneousCochains.d M n).hom

def dH (n : ℕ) : ((Fin (n + 1) → G) →₀ M.V) →ₗ[R] ((Fin n → G) →₀ M.V) :=
  (inhomogeneousChains.d M n).hom

lemma dC_apply (n : ℕ) (f : (Fin n → G) → M.V) (g : Fin (n + 1) → G) :
    dC M n f g = M.ρ (g 0) (f (Fin.tail g)) +
      ∑ j : Fin (n + 1), f (Fin.contractNth j (· * ·) g) := by
  simp only [dC, inhomogeneousCochains.d_hom_apply, neg_one_pow_smul]
  rfl

lemma dH_single (n : ℕ) (g : Fin (n + 1) → G) (a : M.V) :
    dH M n (Finsupp.single g a) =
      Finsupp.single (Fin.tail g) (M.ρ (g 0)⁻¹ a) +
        ∑ j : Fin (n + 1), Finsupp.single (Fin.contractNth j (· * ·) g) a := by
  have := inhomogeneousChains.d_single (A := M) n g a
  simp only [neg_one_pow_smul] at this
  exact this

def tauC (n : ℕ) : ((Fin n → G) → M.V) →ₗ[R] M.V := ∑ g : Fin n → G, LinearMap.proj g

lemma tauC_apply (n : ℕ) (f : (Fin n → G) → M.V) : tauC M n f = ∑ g, f g := by
  simp [tauC, LinearMap.sum_apply]

lemma tauC_d (n : ℕ) (f : (Fin n → G) → M.V) :
    tauC M (n + 1) (dC M n f) = M.ρ.norm (tauC M n f) := by
  rw [tauC_apply, tauC_apply]
  simp only [dC_apply]
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  simp only [sum_contract, Finset.sum_const_zero, add_zero]
  rw [sum_cons (fun a g' => M.ρ a (f g')), Representation.norm, LinearMap.sum_apply]
  simp only [map_sum]

def rhoC (n : ℕ) : M.V →ₗ[R] ((Fin n → G) → M.V) := LinearMap.single R (fun _ => M.V) (cs n)

lemma rhoC_apply (n : ℕ) (m : M.V) (g : Fin n → G) : rhoC M n m g = if g = cs n then m else 0 := by
  simp [rhoC, Pi.single_apply]

lemma eq_cs_succ_iff {n : ℕ} (g : Fin (n + 1) → G) :
    g = cs (n + 1) ↔ g 0 = -1 ∧ Fin.tail g = cs n := by
  rw [cs_succ]
  conv_lhs => rw [← Fin.cons_self_tail g]
  rw [Fin.cons_inj]

lemma d_rhoC (n : ℕ) (m : M.V) :
    dC M n (rhoC M n m) = rhoC M (n + 1) (M.ρ.norm m) := by
  funext g
  simp only [dC_apply, rhoC_apply, count_contract, eq_cs_succ_iff, norm_apply]
  have hmm : m + m = 0 := add_self' m
  by_cases ht : Fin.tail g = cs n
  · rcases Int.units_eq_one_or (g 0) with h | h
    · simp [ht, h, hmm]
    · simp [ht, h, add_comm]
  · simp [ht]

def tauH (n : ℕ) : ((Fin n → G) →₀ M.V) →ₗ[R] M.V := Finsupp.lapply (cs n)

lemma tauH_apply (n : ℕ) (c : (Fin n → G) →₀ M.V) : tauH M n c = c (cs n) := rfl

lemma tauH_d (n : ℕ) (c : (Fin (n + 1) → G) →₀ M.V) :
    tauH M n (dH M n c) = M.ρ.norm (tauH M (n + 1) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single g a =>
    simp only [dH_single, tauH_apply, Finsupp.add_apply, Finsupp.finsetSum_apply,
      Finsupp.single_apply, count_contract, eq_cs_succ_iff]
    have haa : a + a = 0 := add_self' a
    by_cases ht : Fin.tail g = cs n
    · rcases Int.units_eq_one_or (g 0) with h | h
      · simp [ht, h, haa]
      · simp [ht, h, norm_apply, add_comm]
    · simp [ht]

def rhoH (n : ℕ) : M.V →ₗ[R] ((Fin n → G) →₀ M.V) := ∑ g : Fin n → G, Finsupp.lsingle g

lemma rhoH_apply (n : ℕ) (m : M.V) : rhoH M n m = ∑ g : Fin n → G, Finsupp.single g m := by
  simp [rhoH, LinearMap.sum_apply]

lemma d_rhoH (n : ℕ) (m : M.V) :
    dH M n (rhoH M (n + 1) m) = rhoH M n (M.ρ.norm m) := by
  rw [rhoH_apply, rhoH_apply, map_sum]
  simp only [dH_single]
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  simp only [sum_contract (V := (Fin n → G) →₀ M.V) _ (fun g' => Finsupp.single g' m),
    Finset.sum_const_zero, add_zero]
  rw [sum_cons (fun a g' => Finsupp.single g' (M.ρ a⁻¹ m)), Finset.sum_comm]
  refine Finset.sum_congr rfl (fun g' _ => ?_)
  rw [← Finsupp.single_finsetSum]
  refine congrArg _ ?_
  have h : (Finset.univ : Finset G) = {1, -1} := rfl
  rw [norm_apply, h, Finset.sum_pair (show (1 : G) ≠ -1 by decide)]
  simp

def dN : ((Fin 0 → G) →₀ M.V) →ₗ[R] ((Fin 0 → G) → M.V) := (Rep.tateNorm M).hom

lemma dN_single (g : Fin 0 → G) (a : M.V) : dN M (Finsupp.single g a) = fun _ => M.ρ.norm a := by
  simp only [dN, Rep.tateNorm_eq]
  funext v
  simp

lemma tauC_dN (c : (Fin 0 → G) →₀ M.V) : tauC M 0 (dN M c) = M.ρ.norm (tauH M 0 c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single g a =>
    have hg : g = cs 0 := Subsingleton.elim _ _
    simp [dN_single, tauC_apply, tauH_apply, hg]

lemma dN_rhoH (m : M.V) : dN M (rhoH M 0 m) = rhoC M 0 (M.ρ.norm m) := by
  rw [rhoH_apply, map_sum]
  funext v
  have hv : v = cs 0 := Subsingleton.elim _ _
  simp [dN_single, rhoC_apply, hv]

def tau : (n : ℤ) → (((tateComplex M).X n : ModuleCat R) →ₗ[R] M.V)
  | .ofNat k => tauC M k
  | .negSucc k => tauH M k

def rho : (n : ℤ) → (M.V →ₗ[R] ((tateComplex M).X n : ModuleCat R))
  | .ofNat k => rhoC M k
  | .negSucc k => rhoH M k

lemma tau_d (i j : ℤ) (h : i + 1 = j) (x : ((tateComplex M).X i : ModuleCat R)) :
    tau M j (((tateComplex M).d i j).hom x) = M.ρ.norm (tau M i x) := by
  obtain i | (_ | i) := i
  · obtain rfl : j = Int.ofNat (i + 1) := by simp [← h]
    have h1 : (tateComplex M).d (Int.ofNat i) (Int.ofNat (i + 1)) = inhomogeneousCochains.d M i :=
      inhomogeneousCochains.d_def M i
    rw [h1]
    exact tauC_d M i x
  · obtain rfl : j = 0 := by omega
    exact tauC_dN M x
  · obtain rfl : j = Int.negSucc i := by omega
    have h1 : (tateComplex M).d (Int.negSucc (i + 1)) (Int.negSucc i) = inhomogeneousChains.d M i :=
      inhomogeneousChains.d_def M i
    rw [h1]
    exact tauH_d M i x

lemma d_rho (i j : ℤ) (h : i + 1 = j) (m : M.V) :
    ((tateComplex M).d i j).hom (rho M i m) = rho M j (M.ρ.norm m) := by
  obtain i | (_ | i) := i
  · obtain rfl : j = Int.ofNat (i + 1) := by simp [← h]
    have h1 : (tateComplex M).d (Int.ofNat i) (Int.ofNat (i + 1)) = inhomogeneousCochains.d M i :=
      inhomogeneousCochains.d_def M i
    rw [h1]
    exact d_rhoC M i m
  · obtain rfl : j = 0 := by omega
    exact dN_rhoH M m
  · obtain rfl : j = Int.negSucc i := by omega
    have h1 : (tateComplex M).d (Int.negSucc (i + 1)) (Int.negSucc i) = inhomogeneousChains.d M i :=
      inhomogeneousChains.d_def M i
    rw [h1]
    exact d_rhoH M i m

section nat
variable {M} {M' : Rep.{0} R G} (f : M ⟶ M')

lemma tauC_map (k : ℕ) (x : (Fin k → G) → M.V) :
    tauC M' k (f.hom.toLinearMap.compLeft (Fin k → G) x) = f.hom (tauC M k x) := by
  simp [tauC_apply, map_sum]

lemma tauH_map (k : ℕ) (x : (Fin k → G) →₀ M.V) :
    tauH M' k (Finsupp.mapRange.linearMap f.hom.toLinearMap x) = f.hom (tauH M k x) := by
  simp [tauH_apply]

lemma map_rhoC (k : ℕ) (m : M.V) :
    f.hom.toLinearMap.compLeft (Fin k → G) (rhoC M k m) = rhoC M' k (f.hom m) := by
  funext g
  simp only [LinearMap.compLeft_apply, Function.comp_apply, rhoC_apply]
  split_ifs <;> simp

lemma map_rhoH (k : ℕ) (m : M.V) :
    Finsupp.mapRange.linearMap f.hom.toLinearMap (rhoH M k m) = rhoH M' k (f.hom m) := by
  rw [rhoH_apply, rhoH_apply, map_sum]
  simp

lemma tau_map (n : ℤ) (x : ((tateComplex M).X n : ModuleCat R)) :
    tau M' n (((tateComplex.map f).f n).hom x) = f.hom (tau M n x) := by
  obtain k | k := n
  · exact tauC_map f k x
  · have h1 : ((tateComplex.map f).f (Int.negSucc k)).hom = Finsupp.mapRange.linearMap f.hom.toLinearMap :=
      chainsMap_id_f_hom_eq_mapRange k f
    exact (congrArg (tauH M' k) (LinearMap.congr_fun h1 x)).trans (tauH_map f k x)

lemma map_rho (n : ℤ) (m : M.V) :
    ((tateComplex.map f).f n).hom (rho M n m) = rho M' n (f.hom m) := by
  obtain k | k := n
  · exact map_rhoC f k m
  · have h1 : ((tateComplex.map f).f (Int.negSucc k)).hom = Finsupp.mapRange.linearMap f.hom.toLinearMap :=
      chainsMap_id_f_hom_eq_mapRange k f
    exact (LinearMap.congr_fun h1 (rhoH M k m)).trans (map_rhoH f k m)

end nat

end maps

noncomputable section homology
open groupCohomology groupHomology

variable (M : Rep.{0} R G)

abbrev Z : Submodule R M.V := LinearMap.ker M.ρ.norm
abbrev B : Submodule R (Z M) := (LinearMap.range M.ρ.norm).comap (Z M).subtype
abbrev H : Type := Z M ⧸ B M

lemma iCycles_d_apply (n j : ℤ) (z : ((tateComplex M).cycles n : ModuleCat R)) :
    ((tateComplex M).d n j).hom (((tateComplex M).iCycles n).hom z) = 0 :=
  congrArg (fun φ => φ.hom z) ((tateComplex M).iCycles_d n j)

lemma toCycles_i_apply (i j : ℤ) (x : ((tateComplex M).X i : ModuleCat R)) :
    ((tateComplex M).iCycles j).hom (((tateComplex M).toCycles i j).hom x) =
      ((tateComplex M).d i j).hom x :=
  congrArg (fun φ => φ.hom x) ((tateComplex M).toCycles_i i j)

lemma iCycles_injective (n : ℤ) : Function.Injective ((tateComplex M).iCycles n).hom :=
  (ModuleCat.mono_iff_injective _).1 inferInstance

lemma homologyπ_surjective (n : ℤ) : Function.Surjective ((tateComplex M).homologyπ n).hom :=
  (ModuleCat.epi_iff_surjective _).1 inferInstance

lemma tau_mem_Z (n : ℤ) (z : ((tateComplex M).cycles n : ModuleCat R)) :
    tau M n (((tateComplex M).iCycles n).hom z) ∈ Z M := by
  rw [LinearMap.mem_ker, ← tau_d M n (n + 1) rfl, iCycles_d_apply, map_zero]

def thetaAux (n : ℤ) : ((tateComplex M).cycles n : ModuleCat R) →ₗ[R] H M :=
  (B M).mkQ ∘ₗ LinearMap.codRestrict (Z M) (tau M n ∘ₗ ((tateComplex M).iCycles n).hom)
    (tau_mem_Z M n)

lemma thetaAux_toCycles (n : ℤ) :
    ((tateComplex M).sc n).toCycles ≫ ModuleCat.ofHom (thetaAux M n) = 0 := by
  ext x
  have hp : (ComplexShape.up ℤ).prev n + 1 = n := by rw [CochainComplex.prev]; omega
  have h1 : ((tateComplex M).iCycles n).hom (((tateComplex M).sc n).toCycles.hom x) =
      ((tateComplex M).d ((ComplexShape.up ℤ).prev n) n).hom x :=
    toCycles_i_apply M _ n x
  show (B M).mkQ _ = 0
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  show tau M n (((tateComplex M).iCycles n).hom (((tateComplex M).sc n).toCycles.hom x)) ∈
    LinearMap.range M.ρ.norm
  rw [h1]
  exact ⟨_, (tau_d M _ n hp x).symm⟩

def theta (n : ℤ) : (tateCohomology M n : ModuleCat R) →ₗ[R] H M :=
  (((tateComplex M).sc n).descHomology (ModuleCat.ofHom (thetaAux M n)) (thetaAux_toCycles M n)).hom

lemma theta_π (n : ℤ) (z : ((tateComplex M).cycles n : ModuleCat R)) :
    theta M n (((tateComplex M).homologyπ n).hom z) =
      Submodule.Quotient.mk ⟨tau M n (((tateComplex M).iCycles n).hom z), tau_mem_Z M n z⟩ :=
  congrArg (fun φ => φ.hom z)
    (((tateComplex M).sc n).π_descHomology (ModuleCat.ofHom (thetaAux M n)) (thetaAux_toCycles M n))

lemma d_rho_Z (n j : ℤ) (h : n + 1 = j) (m : Z M) :
    ((tateComplex M).d n j).hom (rho M n m.1) = 0 := by
  rw [d_rho M n j h, LinearMap.mem_ker.1 m.2, map_zero]

def psiCyc (n : ℤ) : ModuleCat.of R (Z M) ⟶ (tateComplex M).cycles n :=
  (tateComplex M).liftCycles (ModuleCat.ofHom (rho M n ∘ₗ (Z M).subtype)) (n + 1) (by simp)
    (by ext m; exact d_rho_Z M n (n + 1) rfl m)

lemma i_psiCyc (n : ℤ) (m : Z M) :
    ((tateComplex M).iCycles n).hom ((psiCyc M n).hom m) = rho M n m.1 :=
  congrArg (fun φ : ModuleCat.of R (Z M) ⟶ (tateComplex M).X n => φ.hom m)
    ((tateComplex M).liftCycles_i _ _ _ _)

def psiAux (n : ℤ) : Z M →ₗ[R] (tateCohomology M n : ModuleCat R) :=
  ((tateComplex M).homologyπ n).hom ∘ₗ (psiCyc M n).hom

lemma psiAux_B (n : ℤ) : B M ≤ LinearMap.ker (psiAux M n) := by
  rintro ⟨m, hm⟩ ⟨m', hm'⟩
  rw [LinearMap.mem_ker]
  show ((tateComplex M).homologyπ n).hom ((psiCyc M n).hom ⟨m, hm⟩) = 0
  have h1 : (psiCyc M n).hom ⟨m, hm⟩ =
      ((tateComplex M).toCycles (n - 1) n).hom (rho M (n - 1) m') := by
    apply iCycles_injective M n
    rw [i_psiCyc, toCycles_i_apply, d_rho M (n - 1) n (by omega)]
    exact congrArg (rho M n) hm'.symm
  rw [h1]
  exact congrArg (fun φ => φ.hom (rho M (n - 1) m'))
    ((tateComplex M).toCycles_comp_homologyπ (n - 1) n)

def psi (n : ℤ) : H M →ₗ[R] (tateCohomology M n : ModuleCat R) :=
  (B M).liftQ (psiAux M n) (psiAux_B M n)

lemma psi_mk (n : ℤ) (m : Z M) :
    psi M n (Submodule.Quotient.mk m) = ((tateComplex M).homologyπ n).hom ((psiCyc M n).hom m) :=
  rfl

lemma psi_mk' (n : ℤ) (m : M.V) (hm : m ∈ Z M) (z : ((tateComplex M).cycles n : ModuleCat R))
    (hz : ((tateComplex M).iCycles n).hom z = rho M n m) :
    psi M n (Submodule.Quotient.mk ⟨m, hm⟩) = ((tateComplex M).homologyπ n).hom z := by
  rw [psi_mk]
  congr 1
  apply iCycles_injective M n
  rw [i_psiCyc, hz]

end homology

noncomputable section delta
open groupCohomology groupHomology

lemma delta_apply' {S : ShortComplex (Rep.{0} R G)} (hS : S.ShortExact) (n : ℤ)
    (x₂ : ((tateComplex S.X₂).X n : ModuleCat R))
    (z₃ : ((tateComplex S.X₃).cycles n : ModuleCat R))
    (hz₃ : ((tateComplex S.X₃).iCycles n).hom z₃ = ((tateComplex.map S.g).f n).hom x₂)
    (z₁ : ((tateComplex S.X₁).cycles (n + 1) : ModuleCat R))
    (hz₁ : ((tateComplex.map S.f).f (n + 1)).hom (((tateComplex S.X₁).iCycles (n + 1)).hom z₁) =
      ((tateComplex S.X₂).d n (n + 1)).hom x₂) :
    (TateCohomology.δ hS n).hom (((tateComplex S.X₃).homologyπ n).hom z₃) =
      ((tateComplex S.X₁).homologyπ (n + 1)).hom z₁ := by
  have hS' := TateCohomology.map_tateComplexFunctor_shortExact hS
  have hx₃ : ((tateComplex S.X₃).d n (n + 1)).hom (((tateComplex S.X₃).iCycles n).hom z₃) = 0 :=
    iCycles_d_apply S.X₃ n (n + 1) z₃
  have key := hS'.δ_apply n (n + 1) rfl (((tateComplex S.X₃).iCycles n).hom z₃) hx₃ x₂ hz₃.symm
    (((tateComplex S.X₁).iCycles (n + 1)).hom z₁) hz₁ (n + 1 + 1) (by simp)
  have e₃ : (tateComplex S.X₃).cyclesMk (((tateComplex S.X₃).iCycles n).hom z₃) (n + 1)
      (by simp) hx₃ = z₃ := by
    apply iCycles_injective S.X₃ n
    exact (tateComplex S.X₃).i_cyclesMk _ _ _ _
  have e₁ : ∀ h, (tateComplex S.X₁).cyclesMk (((tateComplex S.X₁).iCycles (n + 1)).hom z₁)
      (n + 1 + 1) (by simp) h = z₁ := by
    intro h
    apply iCycles_injective S.X₁ (n + 1)
    exact (tateComplex S.X₁).i_cyclesMk _ _ _ _
  rw [← e₃, ← e₁ _]
  exact key

lemma degree_facts {S : ShortComplex (Rep.{0} R G)} (hS : S.ShortExact) (n : ℤ) :
    Function.Surjective ((tateComplex.map S.g).f n).hom ∧
    Function.Injective ((tateComplex.map S.f).f n).hom ∧
    ∀ y : ((tateComplex S.X₂).X n : ModuleCat R), ((tateComplex.map S.g).f n).hom y = 0 →
      ∃ x : ((tateComplex S.X₁).X n : ModuleCat R), ((tateComplex.map S.f).f n).hom x = y := by
  have hS' := TateCohomology.map_tateComplexFunctor_shortExact hS
  have h := (HomologicalComplex.shortExact_iff_degreewise_shortExact _).1 hS' n
  exact ⟨h.moduleCat_surjective_g, h.moduleCat_injective_f,
    (ShortComplex.moduleCat_exact_iff _).1 h.exact⟩

def Conn (S : ShortComplex (Rep.{0} R G)) (a : H S.X₃) (c : H S.X₁) : Prop :=
  ∃ (m₂ : S.X₂.V) (m₁ : S.X₁.V) (h₃ : S.g.hom m₂ ∈ Z S.X₃) (h₁ : m₁ ∈ Z S.X₁),
    S.f.hom m₁ = S.X₂.ρ.norm m₂ ∧ a = Submodule.Quotient.mk ⟨S.g.hom m₂, h₃⟩ ∧
      c = Submodule.Quotient.mk ⟨m₁, h₁⟩

lemma map_d_apply {M M' : Rep.{0} R G} (f : M ⟶ M') (i j : ℤ)
    (x : ((tateComplex M).X i : ModuleCat R)) :
    ((tateComplex.map f).f j).hom (((tateComplex M).d i j).hom x) =
      ((tateComplex M').d i j).hom (((tateComplex.map f).f i).hom x) :=
  (congrArg (fun φ => φ.hom x) ((tateComplex.map f).comm i j)).symm

lemma conn_theta {S : ShortComplex (Rep.{0} R G)} (hS : S.ShortExact) (n : ℤ)
    (x : (tateCohomology S.X₃ n : ModuleCat R)) :
    Conn S (theta S.X₃ n x) (theta S.X₁ (n + 1) ((TateCohomology.δ hS n).hom x)) := by
  obtain ⟨z₃, rfl⟩ := homologyπ_surjective S.X₃ n x
  obtain ⟨x₂, hx₂⟩ := (degree_facts hS n).1 (((tateComplex S.X₃).iCycles n).hom z₃)
  have h0 : ((tateComplex.map S.g).f (n + 1)).hom (((tateComplex S.X₂).d n (n + 1)).hom x₂) = 0 := by
    rw [map_d_apply, hx₂, iCycles_d_apply]
  obtain ⟨x₁, hx₁⟩ := (degree_facts hS (n + 1)).2.2 _ h0
  have hd : ((tateComplex S.X₁).d (n + 1) (n + 1 + 1)).hom x₁ = 0 := by
    apply (degree_facts hS (n + 1 + 1)).2.1
    rw [map_d_apply, hx₁, map_zero]
    exact congrArg (fun φ => φ.hom x₂) ((tateComplex S.X₂).d_comp_d n (n + 1) (n + 1 + 1))
  let z₁ : ((tateComplex S.X₁).cycles (n + 1) : ModuleCat R) :=
    (tateComplex S.X₁).cyclesMk x₁ (n + 1 + 1) (by simp) hd
  have hz₁ : ((tateComplex S.X₁).iCycles (n + 1)).hom z₁ = x₁ :=
    (tateComplex S.X₁).i_cyclesMk _ _ _ _
  have hδ := delta_apply' hS n x₂ z₃ hx₂.symm z₁ (by rw [hz₁, hx₁])
  rw [hδ, theta_π, theta_π]
  refine ⟨tau S.X₂ n x₂, tau S.X₁ (n + 1) x₁, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← tau_map, hx₂]
    exact tau_mem_Z S.X₃ n z₃
  · rw [← hz₁]
    exact tau_mem_Z S.X₁ (n + 1) z₁
  · rw [← tau_map, hx₁, tau_d _ n (n + 1) rfl]
  · congr 2
    rw [← tau_map, hx₂]
  · congr 2
    rw [hz₁]

lemma delta_psi_of_conn {T : ShortComplex (Rep.{0} R G)} (hT : T.ShortExact) (n : ℤ)
    {a : H T.X₃} {c : H T.X₁} (h : Conn T a c) :
    (TateCohomology.δ hT n).hom (psi T.X₃ n a) = psi T.X₁ (n + 1) c := by
  obtain ⟨m₂, m₁, h₃, h₁, hf, rfl, rfl⟩ := h
  rw [psi_mk, psi_mk]
  refine delta_apply' hT n (rho T.X₂ n m₂) _ ?_ _ ?_
  · rw [i_psiCyc, map_rho]
  · rw [i_psiCyc, map_rho, hf, d_rho _ n (n + 1) rfl]

end delta

noncomputable section functoriality

variable {M M' : Rep.{0} R G} (f : M ⟶ M')

lemma norm_map (m : M.V) : M'.ρ.norm (f.hom m) = f.hom (M.ρ.norm m) := by
  rw [norm_apply, norm_apply, map_add, Rep.hom_comm_apply]

def Zmap : Z M →ₗ[R] Z M' :=
  f.hom.toLinearMap.restrict (p := Z M) (q := Z M') (fun m hm => by
    rw [LinearMap.mem_ker] at hm ⊢
    show M'.ρ.norm (f.hom m) = 0
    rw [norm_map, hm, map_zero])

lemma Zmap_B : B M ≤ (B M').comap (Zmap f) := by
  rintro ⟨m, hm⟩ ⟨m', hm'⟩
  refine ⟨f.hom m', ?_⟩
  rw [norm_map, hm']
  rfl

def Hmap : H M →ₗ[R] H M' := (B M).mapQ (B M') (Zmap f) (Zmap_B f)

lemma Hmap_mk (m : M.V) (hm : m ∈ Z M) (hm' : f.hom m ∈ Z M') :
    Hmap f (Submodule.Quotient.mk ⟨m, hm⟩) = Submodule.Quotient.mk ⟨f.hom m, hm'⟩ := rfl

lemma theta_map (n : ℤ) (x : (tateCohomology M n : ModuleCat R)) :
    theta M' n (((tateCohomologyFunctor n).map f).hom x) = Hmap f (theta M n x) := by
  obtain ⟨z, rfl⟩ := homologyπ_surjective M n x
  have h1 : ((tateCohomologyFunctor n).map f).hom (((tateComplex M).homologyπ n).hom z) =
      ((tateComplex M').homologyπ n).hom
        ((HomologicalComplex.cyclesMap (tateComplex.map f) n).hom z) :=
    congrArg (fun φ => φ.hom z) (HomologicalComplex.homologyπ_naturality (tateComplex.map f) n)
  have h2 : ((tateComplex M').iCycles n).hom
      ((HomologicalComplex.cyclesMap (tateComplex.map f) n).hom z) =
      ((tateComplex.map f).f n).hom (((tateComplex M).iCycles n).hom z) :=
    congrArg (fun φ => φ.hom z) (HomologicalComplex.cyclesMap_i (tateComplex.map f) n)
  rw [h1, theta_π, theta_π]
  have key : tau M' n (((tateComplex M').iCycles n).hom
      ((HomologicalComplex.cyclesMap (tateComplex.map f) n).hom z)) =
      f.hom (tau M n (((tateComplex M).iCycles n).hom z)) := by
    rw [h2, tau_map]
  exact congrArg (Submodule.Quotient.mk (p := B M')) (Subtype.ext key)

lemma psi_map (n : ℤ) (a : H M) :
    ((tateCohomologyFunctor n).map f).hom (psi M n a) = psi M' n (Hmap f a) := by
  obtain ⟨⟨m, hm⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  have h1 : ((tateCohomologyFunctor n).map f).hom
      (((tateComplex M).homologyπ n).hom ((psiCyc M n).hom ⟨m, hm⟩)) =
      ((tateComplex M').homologyπ n).hom
        ((HomologicalComplex.cyclesMap (tateComplex.map f) n).hom ((psiCyc M n).hom ⟨m, hm⟩)) :=
    congrArg (fun φ => φ.hom ((psiCyc M n).hom ⟨m, hm⟩))
      (HomologicalComplex.homologyπ_naturality (tateComplex.map f) n)
  have h2 : ((tateComplex M').iCycles n).hom
      ((HomologicalComplex.cyclesMap (tateComplex.map f) n).hom ((psiCyc M n).hom ⟨m, hm⟩)) =
      ((tateComplex.map f).f n).hom (((tateComplex M).iCycles n).hom ((psiCyc M n).hom ⟨m, hm⟩)) :=
    congrArg (fun φ => φ.hom ((psiCyc M n).hom ⟨m, hm⟩))
      (HomologicalComplex.cyclesMap_i (tateComplex.map f) n)
  have hm' : f.hom m ∈ Z M' := (Zmap f ⟨m, hm⟩).2
  rw [psi_mk, h1, Hmap_mk f m hm hm']
  refine (psi_mk' M' n (f.hom m) hm' _ ?_).symm
  rw [h2, i_psiCyc, map_rho]

end functoriality

noncomputable section thetapsi

variable (M : Rep.{0} R G)

lemma tauC_rhoC (n : ℕ) (m : M.V) : tauC M n (rhoC M n m) = m := by
  rw [tauC_apply]
  simp only [rhoC_apply]
  simp

lemma tauH_rhoH (n : ℕ) (m : M.V) : tauH M n (rhoH M n m) = m := by
  rw [tauH_apply, rhoH_apply]
  simp [Finsupp.finsetSum_apply, Finsupp.single_apply]

lemma tau_rho (n : ℤ) (m : M.V) : tau M n (rho M n m) = m := by
  obtain k | k := n
  · exact tauC_rhoC M k m
  · exact tauH_rhoH M k m

lemma theta_psi (n : ℤ) (a : H M) : theta M n (psi M n a) = a := by
  obtain ⟨⟨m, hm⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  rw [psi_mk, theta_π]
  congr 2
  rw [i_psiCyc, tau_rho]

end thetapsi

noncomputable section cup
open TensorProduct

variable {M N P : Rep.{0} R G} (φ : M ⊗ N ⟶ P)

def bil : M.V →ₗ[R] N.V →ₗ[R] P.V := TensorProduct.curry φ.hom.toLinearMap

lemma bil_apply (a : M.V) (b : N.V) : bil φ a b = φ.hom (a ⊗ₜ[R] b) := rfl

lemma rho_bil (g : G) (a : M.V) (b : N.V) :
    P.ρ g (bil φ a b) = bil φ (M.ρ g a) (N.ρ g b) := by
  rw [bil_apply, bil_apply, ← Rep.hom_comm_apply]
  rfl

lemma mem_Z_iff {M : Rep.{0} R G} (a : M.V) : a ∈ Z M ↔ M.ρ (-1) a = a := by
  rw [LinearMap.mem_ker, norm_apply]
  constructor
  · intro h
    rw [eq_neg_of_add_eq_zero_right h]
    exact ZModModule.neg_eq_self a
  · intro h
    rw [h]
    exact add_self' a

lemma bil_mem_Z {a : M.V} {b : N.V} (ha : a ∈ Z M) (hb : b ∈ Z N) : bil φ a b ∈ Z P := by
  rw [mem_Z_iff] at ha hb ⊢
  rw [rho_bil, ha, hb]

lemma bil_norm_left (a : M.V) {b : N.V} (hb : b ∈ Z N) :
    bil φ (M.ρ.norm a) b = P.ρ.norm (bil φ a b) := by
  rw [mem_Z_iff] at hb
  rw [norm_apply, norm_apply, rho_bil, hb, map_add, LinearMap.add_apply]

lemma bil_norm_right {a : M.V} (ha : a ∈ Z M) (b : N.V) :
    bil φ a (N.ρ.norm b) = P.ρ.norm (bil φ a b) := by
  rw [mem_Z_iff] at ha
  rw [norm_apply, norm_apply, rho_bil, ha, map_add]

def cupZ : Z M →ₗ[R] Z N →ₗ[R] Z P :=
  LinearMap.mk₂ R (fun a b => ⟨bil φ a.1 b.1, bil_mem_Z φ a.2 b.2⟩)
    (fun a a' b => Subtype.ext (by simp))
    (fun c a b => Subtype.ext (by simp))
    (fun a b b' => Subtype.ext (by simp))
    (fun c a b => Subtype.ext (by simp))

lemma cupZ_coe (a : Z M) (b : Z N) : (cupZ φ a b : P.V) = bil φ a.1 b.1 := rfl

lemma cupH_aux₁ : B N ≤ LinearMap.ker ((cupZ φ).compr₂ (B P).mkQ).flip := by
  rintro ⟨b, hb⟩ ⟨b', hb'⟩
  rw [LinearMap.mem_ker]
  ext a
  show (B P).mkQ (cupZ φ a ⟨b, hb⟩) = 0
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  refine ⟨bil φ a.1 b', ?_⟩
  rw [← bil_norm_right φ a.2, hb']
  rfl

def cupH₁ : Z M →ₗ[R] H N →ₗ[R] H P :=
  ((B N).liftQ ((cupZ φ).compr₂ (B P).mkQ).flip (cupH_aux₁ φ)).flip

lemma cupH₁_mk (a : Z M) (b : Z N) :
    cupH₁ φ a (Submodule.Quotient.mk b) = Submodule.Quotient.mk (cupZ φ a b) := rfl

lemma cupH_aux₂ : B M ≤ LinearMap.ker (cupH₁ φ) := by
  rintro ⟨a, ha⟩ ⟨a', ha'⟩
  rw [LinearMap.mem_ker]
  ext b
  show (Submodule.Quotient.mk (cupZ φ ⟨a, ha⟩ b) : H P) = 0
  rw [Submodule.Quotient.mk_eq_zero]
  refine ⟨bil φ a' b.1, ?_⟩
  rw [← bil_norm_left φ a' b.2, ha']
  rfl

def cupH : H M →ₗ[R] H N →ₗ[R] H P := (B M).liftQ (cupH₁ φ) (cupH_aux₂ φ)

lemma cupH_mk (a : Z M) (b : Z N) :
    cupH φ (Submodule.Quotient.mk a) (Submodule.Quotient.mk b) =
      Submodule.Quotient.mk (cupZ φ a b) := rfl

lemma cupH_mk' (a : M.V) (b : N.V) (ha : a ∈ Z M) (hb : b ∈ Z N) (hc : bil φ a b ∈ Z P) :
    cupH φ (Submodule.Quotient.mk ⟨a, ha⟩) (Submodule.Quotient.mk ⟨b, hb⟩) =
      Submodule.Quotient.mk ⟨bil φ a b, hc⟩ := rfl

lemma cupH_map {M' N' P' : Rep.{0} R G} (φ' : M' ⊗ N' ⟶ P') (f : M ⟶ M') (g : N ⟶ N')
    (h : P ⟶ P') (w : φ ≫ h = (f ⊗ₘ g) ≫ φ') (a : H M) (b : H N) :
    cupH φ' (Hmap f a) (Hmap g b) = Hmap h (cupH φ a b) := by
  obtain ⟨⟨m, hm⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨⟨n, hn⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  have key : h.hom (bil φ m n) = bil φ' (f.hom m) (g.hom n) :=
    congrArg (fun ψ : M ⊗ N ⟶ P' => ψ.hom (m ⊗ₜ[R] n)) w
  exact congrArg (Submodule.Quotient.mk (p := B P')) (Subtype.ext key.symm)

lemma conn_cup_left {S T : ShortComplex (Rep.{0} R G)} {N : Rep.{0} R G}
    (φ₁ : S.X₁ ⊗ N ⟶ T.X₁) (φ₂ : S.X₂ ⊗ N ⟶ T.X₂) (φ₃ : S.X₃ ⊗ N ⟶ T.X₃)
    (w₁ : φ₁ ≫ T.f = (S.f ▷ N) ≫ φ₂) (w₂ : φ₂ ≫ T.g = (S.g ▷ N) ≫ φ₃)
    {a : H S.X₃} {c : H S.X₁} (hac : Conn S a c) (b : H N) :
    Conn T (cupH φ₃ a b) (cupH φ₁ c b) := by
  obtain ⟨m₂, m₁, h₃, h₁, hf, rfl, rfl⟩ := hac
  obtain ⟨⟨n, hn⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  have key₁ : T.f.hom (bil φ₁ m₁ n) = bil φ₂ (S.f.hom m₁) n :=
    congrArg (fun ψ : S.X₁ ⊗ N ⟶ T.X₂ => ψ.hom (m₁ ⊗ₜ[R] n)) w₁
  have key₂ : T.g.hom (bil φ₂ m₂ n) = bil φ₃ (S.g.hom m₂) n :=
    congrArg (fun ψ : S.X₂ ⊗ N ⟶ T.X₃ => ψ.hom (m₂ ⊗ₜ[R] n)) w₂
  have hA : T.g.hom (bil φ₂ m₂ n) ∈ Z T.X₃ := by
    rw [key₂]
    exact bil_mem_Z φ₃ h₃ hn
  have hB : bil φ₁ m₁ n ∈ Z T.X₁ := bil_mem_Z φ₁ h₁ hn
  have hC : T.f.hom (bil φ₁ m₁ n) = T.X₂.ρ.norm (bil φ₂ m₂ n) := by
    rw [key₁, hf, bil_norm_left φ₂ m₂ hn]
  refine ⟨bil φ₂ m₂ n, bil φ₁ m₁ n, hA, hB, hC, ?_, rfl⟩
  exact congrArg (Submodule.Quotient.mk (p := B T.X₃)) (Subtype.ext key₂.symm)

lemma conn_cup_right {S T : ShortComplex (Rep.{0} R G)} {M : Rep.{0} R G}
    (φ₁ : M ⊗ S.X₁ ⟶ T.X₁) (φ₂ : M ⊗ S.X₂ ⟶ T.X₂) (φ₃ : M ⊗ S.X₃ ⟶ T.X₃)
    (w₁ : φ₁ ≫ T.f = (M ◁ S.f) ≫ φ₂) (w₂ : φ₂ ≫ T.g = (M ◁ S.g) ≫ φ₃)
    (a : H M) {b : H S.X₃} {c : H S.X₁} (hbc : Conn S b c) :
    Conn T (cupH φ₃ a b) (cupH φ₁ a c) := by
  obtain ⟨m₂, m₁, h₃, h₁, hf, rfl, rfl⟩ := hbc
  obtain ⟨⟨n, hn⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  have key₁ : T.f.hom (bil φ₁ n m₁) = bil φ₂ n (S.f.hom m₁) :=
    congrArg (fun ψ : M ⊗ S.X₁ ⟶ T.X₂ => ψ.hom (n ⊗ₜ[R] m₁)) w₁
  have key₂ : T.g.hom (bil φ₂ n m₂) = bil φ₃ n (S.g.hom m₂) :=
    congrArg (fun ψ : M ⊗ S.X₂ ⟶ T.X₃ => ψ.hom (n ⊗ₜ[R] m₂)) w₂
  have hA : T.g.hom (bil φ₂ n m₂) ∈ Z T.X₃ := by
    rw [key₂]
    exact bil_mem_Z φ₃ hn h₃
  have hB : bil φ₁ n m₁ ∈ Z T.X₁ := bil_mem_Z φ₁ hn h₁
  have hC : T.f.hom (bil φ₁ n m₁) = T.X₂.ρ.norm (bil φ₂ n m₂) := by
    rw [key₁, hf, bil_norm_right φ₂ hn m₂]
  refine ⟨bil φ₂ n m₂, bil φ₁ n m₁, hA, hB, hC, ?_, rfl⟩
  exact congrArg (Submodule.Quotient.mk (p := B T.X₃)) (Subtype.ext key₂.symm)

end cup

noncomputable section final
open TensorProduct

def cup {M N P : Rep.{0} R G} (φ : M ⊗ N ⟶ P) (r s t : ℤ) :
    (tateCohomology M r : ModuleCat R) →ₗ[R] (tateCohomology N s : ModuleCat R) →ₗ[R]
      (tateCohomology P t : ModuleCat R) :=
  ((cupH φ).compl₁₂ (theta M r) (theta N s)).compr₂ (psi P t)

lemma cup_apply {M N P : Rep.{0} R G} (φ : M ⊗ N ⟶ P) (r s t : ℤ)
    (x : (tateCohomology M r : ModuleCat R)) (y : (tateCohomology N s : ModuleCat R)) :
    cup φ r s t x y = psi P t (cupH φ (theta M r x) (theta N s y)) := rfl

lemma tau_zero (M : Rep.{0} R G) (f : (Fin 0 → G) → M.V) (v : Fin 0 → G) :
    tau M 0 f = f v := by
  show tauC M 0 f = f v
  rw [tauC_apply]
  have : ∀ w : Fin 0 → G, w = v := fun w => Subsingleton.elim _ _
  simp [this]

lemma rho_zero (M : Rep.{0} R G) (c : M.V) (v : Fin 0 → G) :
    (rho M 0 c : (Fin 0 → G) → M.V) v = c := by
  show rhoC M 0 c v = c
  rw [rhoC_apply, if_pos (Subsingleton.elim _ _)]

lemma sign_smul {V : Type} [AddCommGroup V] [Module R V] (u : ℤˣ) (z : V) : (u : ℤ) • z = z := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · simp only [Units.val_neg, Units.val_one, neg_smul, one_smul]
    exact ZModModule.neg_eq_self z

lemma cup_naturality' {M N P M' N' P' : Rep.{0} R G} (φ : M ⊗ N ⟶ P) (φ' : M' ⊗ N' ⟶ P')
    (f : M ⟶ M') (g : N ⟶ N') (h : P ⟶ P') (w : φ ≫ h = (f ⊗ₘ g) ≫ φ') (r s t : ℤ)
    (x : (tateCohomology M r : ModuleCat R)) (y : (tateCohomology N s : ModuleCat R)) :
    cup φ' r s t (((tateCohomologyFunctor r).map f).hom x)
      (((tateCohomologyFunctor s).map g).hom y) =
      ((tateCohomologyFunctor t).map h).hom (cup φ r s t x y) := by
  rw [cup_apply, cup_apply, theta_map, theta_map, cupH_map φ φ' f g h w, ← psi_map]

lemma cup_zero' {M N P : Rep.{0} R G} (φ : M ⊗ N ⟶ P)
    (x : ((tateComplex M).cycles 0 : ModuleCat R)) (y : ((tateComplex N).cycles 0 : ModuleCat R))
    (z : ((tateComplex P).cycles 0 : ModuleCat R))
    (hz : ∀ v : Fin 0 → G, ((tateComplex P).iCycles 0).hom z v =
      φ.hom (((tateComplex M).iCycles 0).hom x v ⊗ₜ[R] ((tateComplex N).iCycles 0).hom y v)) :
    cup φ 0 0 0 (((tateComplex M).homologyπ 0).hom x) (((tateComplex N).homologyπ 0).hom y) =
      ((tateComplex P).homologyπ 0).hom z := by
  show psi P 0 (cupH φ (theta M 0 (((tateComplex M).homologyπ 0).hom x))
    (theta N 0 (((tateComplex N).homologyπ 0).hom y))) = _
  rw [theta_π, theta_π]
  have hc : bil φ (tau M 0 (((tateComplex M).iCycles 0).hom x))
      (tau N 0 (((tateComplex N).iCycles 0).hom y)) ∈ Z P :=
    bil_mem_Z φ (tau_mem_Z M 0 x) (tau_mem_Z N 0 y)
  rw [cupH_mk' φ _ _ _ _ hc]
  refine psi_mk' P 0 _ hc z ?_
  funext v
  rw [hz v]
  refine ((rho_zero P _ v).trans ?_).symm
  exact congrArg₂ (fun a b => bil φ a b) (tau_zero M _ v) (tau_zero N _ v)

lemma cup_δ_left' {S T : ShortComplex (Rep.{0} R G)} (hS : S.ShortExact) (hT : T.ShortExact)
    {N : Rep.{0} R G} (φ₁ : S.X₁ ⊗ N ⟶ T.X₁) (φ₂ : S.X₂ ⊗ N ⟶ T.X₂) (φ₃ : S.X₃ ⊗ N ⟶ T.X₃)
    (w₁ : φ₁ ≫ T.f = (S.f ▷ N) ≫ φ₂) (w₂ : φ₂ ≫ T.g = (S.g ▷ N) ≫ φ₃) (r s t : ℤ)
    (x : (tateCohomology S.X₃ r : ModuleCat R)) (y : (tateCohomology N s : ModuleCat R)) :
    cup φ₁ (r + 1) s (t + 1) ((TateCohomology.δ hS r).hom x) y =
      (TateCohomology.δ hT t).hom (cup φ₃ r s t x y) := by
  show psi T.X₁ (t + 1) (cupH φ₁ (theta S.X₁ (r + 1) ((TateCohomology.δ hS r).hom x))
    (theta N s y)) = (TateCohomology.δ hT t).hom (psi T.X₃ t (cupH φ₃ (theta S.X₃ r x) (theta N s y)))
  exact (delta_psi_of_conn hT t (conn_cup_left φ₁ φ₂ φ₃ w₁ w₂ (conn_theta hS r x) _)).symm

lemma cup_δ_right' {S T : ShortComplex (Rep.{0} R G)} (hS : S.ShortExact) (hT : T.ShortExact)
    {M : Rep.{0} R G} (φ₁ : M ⊗ S.X₁ ⟶ T.X₁) (φ₂ : M ⊗ S.X₂ ⟶ T.X₂) (φ₃ : M ⊗ S.X₃ ⟶ T.X₃)
    (w₁ : φ₁ ≫ T.f = (M ◁ S.f) ≫ φ₂) (w₂ : φ₂ ≫ T.g = (M ◁ S.g) ≫ φ₃) (r s t : ℤ)
    (x : (tateCohomology M r : ModuleCat R)) (y : (tateCohomology S.X₃ s : ModuleCat R)) :
    cup φ₁ r (s + 1) (t + 1) x ((TateCohomology.δ hS s).hom y) =
      ((r.negOnePow : ℤˣ) : ℤ) • (TateCohomology.δ hT t).hom (cup φ₃ r s t x y) := by
  show psi T.X₁ (t + 1) (cupH φ₁ (theta M r x)
    (theta S.X₁ (s + 1) ((TateCohomology.δ hS s).hom y))) =
      ((r.negOnePow : ℤˣ) : ℤ) • (TateCohomology.δ hT t).hom
        (psi T.X₃ t (cupH φ₃ (theta M r x) (theta S.X₃ s y)))
  rw [sign_smul]
  exact (delta_psi_of_conn hT t (conn_cup_right φ₁ φ₂ φ₃ w₁ w₂ _ (conn_theta hS s y))).symm

def cupProduct : TateCohomology.CupProduct.{0} R G :=
  { cup := fun φ r s t _ => cup φ r s t
    cup_naturality := fun φ φ' f g h w r s t _ x y => cup_naturality' φ φ' f g h w r s t x y
    cup_zero := fun φ x y z hz => cup_zero' φ x y z hz
    cup_δ_left := fun hS hT _ φ₁ φ₂ φ₃ w₁ w₂ r s t _ x y =>
      cup_δ_left' hS hT φ₁ φ₂ φ₃ w₁ w₂ r s t x y
    cup_δ_right := fun hS hT _ φ₁ φ₂ φ₃ w₁ w₂ r s t _ x y =>
      cup_δ_right' hS hT φ₁ φ₂ φ₃ w₁ w₂ r s t x y }

lemma one_mem_Z : (1 : R) ∈ Z (𝟙_ (Rep.{0} R G)) := by
  rw [mem_Z_iff]
  rfl

end final
end TC

theorem GivenExample.solution : GivenExample.target := by
  refine ⟨TC.R, TC.G, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨⟨1, -1, by decide⟩⟩, TC.cupProduct, ?_, ?_⟩
  · rw [Fintype.card_units_int]
    decide
  · let U : Rep.{0} TC.R TC.G := 𝟙_ (Rep.{0} TC.R TC.G)
    let u : TC.H U := Submodule.Quotient.mk ⟨(1 : TC.R), TC.one_mem_Z⟩
    refine ⟨U, U, U, (λ_ U).hom, 0, 0, 0, rfl, TC.psi U 0 u, TC.psi U 0 u, ?_⟩
    intro h0
    have h1 : TC.psi U 0 (TC.cupH (λ_ U).hom (TC.theta U 0 (TC.psi U 0 u))
        (TC.theta U 0 (TC.psi U 0 u))) = 0 := h0
    rw [TC.theta_psi] at h1
    have h2 := congrArg (TC.theta U 0) h1
    rw [TC.theta_psi, map_zero] at h2
    have h3 : (Submodule.Quotient.mk (TC.cupZ (λ_ U).hom ⟨(1 : TC.R), TC.one_mem_Z⟩
        ⟨(1 : TC.R), TC.one_mem_Z⟩) : TC.H U) = 0 := h2
    rw [Submodule.Quotient.mk_eq_zero] at h3
    obtain ⟨m, hm⟩ := h3
    have h4 : U.ρ.norm m = 0 := by
      rw [TC.norm_apply]
      exact TC.add_self' m
    have h5 : TC.bil (λ_ U).hom (1 : TC.R) (1 : TC.R) = (1 : TC.R) := by
      show ((1 : TC.R) • (1 : TC.R) : TC.R) = 1
      exact one_smul _ _
    have h6 : U.ρ.norm m = TC.bil (λ_ U).hom (1 : TC.R) (1 : TC.R) := hm
    rw [h4, h5] at h6
    exact absurd h6 (by decide : ¬ ((0 : TC.R) = 1))

end Given_944164e9

universe u

open CategoryTheory Limits MonoidalCategory

namespace TateCohomology

abbrev C₂ := Multiplicative (ZMod 2)

set_option quotPrecheck false in
local notation "𝟙ℤ" => 𝟙_ (Rep.{0} ℤ C₂)

noncomputable def oneCochain : ModuleCat.of ℤ ℤ ⟶ (tateComplex 𝟙ℤ).X 0 :=
  ModuleCat.ofHom (LinearMap.pi fun _ => LinearMap.id)

theorem oneCochain_d : oneCochain ≫ (tateComplex 𝟙ℤ).d 0 1 = 0 := by
  have : (𝟙ℤ).IsTrivial := inferInstanceAs (Rep.trivial ℤ C₂ ℤ).IsTrivial
  have h : (groupCohomology.inhomogeneousCochains 𝟙ℤ).d 0 1 = 0 := by
    rw [← cancel_mono (groupCohomology.cochainsIso₁ 𝟙ℤ).hom, ← groupCohomology.comp_d₀₁_eq,
      groupCohomology.d₀₁_eq_zero, comp_zero, zero_comp]
  exact (congrArg (fun f => oneCochain ≫ f) h).trans comp_zero

noncomputable def oneCycle : (tateComplex 𝟙ℤ).cycles 0 :=
  ((tateComplex 𝟙ℤ).liftCycles oneCochain 1 (by simp) oneCochain_d).hom (1 : ℤ)

theorem iCycles_oneCycle : ((tateComplex 𝟙ℤ).iCycles 0).hom oneCycle = oneCochain.hom 1 :=
  congrArg (fun f => ModuleCat.Hom.hom f (1 : ℤ))
    ((tateComplex 𝟙ℤ).liftCycles_i oneCochain 1 (by simp) oneCochain_d)

noncomputable def oneClass : tateCohomology 𝟙ℤ 0 :=
  ((tateComplex 𝟙ℤ).homologyπ 0).hom oneCycle

theorem two_dvd_norm (c : (Fin 0 → C₂) →₀ (𝟙ℤ).V) (v : Fin 0 → C₂) :
    (2 : ℤ) ∣ ((Finsupp.lsum ℤ fun _ => LinearMap.pi fun _ => (𝟙ℤ).ρ.norm) c v : ℤ) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simpa only [map_add, Pi.add_apply] using dvd_add hf hg
  | single w m =>
    have hg : ∀ g : C₂, ((𝟙ℤ).ρ g) m = m := fun g => rfl
    rw [Finsupp.lsum_single, LinearMap.pi_apply, Representation.norm, LinearMap.sum_apply,
      Finset.sum_congr rfl fun g _ => hg g, Finset.sum_const, Finset.card_univ,
      Fintype.card_multiplicative, ZMod.card, two_nsmul]
    exact ⟨id m, (two_mul (id m : ℤ)).symm⟩

theorem oneClass_ne_zero : oneClass ≠ 0 := by
  intro hπ
  have key := congrArg (fun f => ModuleCat.Hom.hom f oneCycle) ((tateComplex 𝟙ℤ).homology_π_ι 0)
  have h0 : ((tateComplex 𝟙ℤ).pOpcycles 0).hom (oneCochain.hom 1) = 0 := by
    rw [← iCycles_oneCycle]
    refine key.symm.trans ?_
    show ((tateComplex 𝟙ℤ).homologyι 0).hom oneClass = 0
    rw [hπ]
    exact map_zero _
  have hmem := ((tateComplex 𝟙ℤ).sc 0).moduleCat_pOpcycles_eq_zero_iff (oneCochain.hom 1) |>.mp h0
  change oneCochain.hom 1 ∈
    LinearMap.range ((tateComplex 𝟙ℤ).d ((ComplexShape.up ℤ).prev 0) 0).hom at hmem
  rw [show (ComplexShape.up ℤ).prev 0 = -1 by simp, tateComplex_d_neg_one, Rep.tateNorm_eq] at hmem
  obtain ⟨c, hc⟩ := hmem
  have h3 : ((Finsupp.lsum ℤ fun _ => LinearMap.pi fun _ => (𝟙ℤ).ρ.norm) c default) =
      oneCochain.hom 1 default :=
    congrFun hc default
  have h2 := two_dvd_norm c default
  rw [h3] at h2
  have h4 : (2 : ℤ) ∣ 1 := h2
  norm_num at h4

theorem cup_oneClass_oneClass (c : CupProduct ℤ C₂) :
    c.cup (λ_ 𝟙ℤ).hom 0 0 0 (add_zero 0) oneClass oneClass = oneClass :=
  c.cup_zero (λ_ 𝟙ℤ).hom oneCycle oneCycle oneCycle fun v => by
    rw [iCycles_oneCycle]
    rfl

theorem cup_oneClass_oneClass_ne_zero (c : CupProduct ℤ C₂) :
    c.cup (λ_ 𝟙ℤ).hom 0 0 0 (add_zero 0) oneClass oneClass ≠ 0 := by
  rw [cup_oneClass_oneClass]
  exact oneClass_ne_zero

instance subsingleton_moduleCat_punit (X : ModuleCat.{0} PUnit.{1}) : Subsingleton X :=
  Module.subsingleton PUnit.{1} X

noncomputable def cupProductZeroRing : CupProduct PUnit.{1} C₂ where
  cup _ _ _ _ _ := 0
  cup_naturality := by intros; exact Subsingleton.elim _ _
  cup_zero := by intros; exact Subsingleton.elim _ _
  cup_δ_left := by intros; exact Subsingleton.elim _ _
  cup_δ_right := by intros; exact Subsingleton.elim _ _

end TateCohomology

namespace ProfiniteGrp

theorem openCompletion_subsingleton_of_indiscrete (G : Type u) [Group G] [TopologicalSpace G]
    [IndiscreteTopology G] : Subsingleton (openCompletion G) := by
  refine ⟨fun x y => ProfiniteGrp.limit_ext (openCompletionDiagram G) x y fun j => ?_⟩
  have hU : (j.1 : Set G) = Set.univ := by
    rcases (IndiscreteTopology.isOpen_iff _).1 j.2 with h | h
    · exact absurd (h ▸ j.1.one_mem : (1 : G) ∈ (∅ : Set G)) (Set.notMem_empty 1)
    · exact h
  have hsub : Subsingleton (GrpCat.of G ⧸ j.1.toSubgroup) :=
    ⟨fun a b => Quotient.inductionOn₂' a b fun a b => Quotient.sound' <|
      QuotientGroup.leftRel_apply.mpr (show a⁻¹ * b ∈ (j.1 : Set G) from hU ▸ Set.mem_univ _)⟩
  exact hsub.elim _ _

theorem openCompletion_eta_bijective (G : Type u) [Group G] [TopologicalSpace G]
    [DiscreteTopology G] [Finite G] : Function.Bijective (openCompletion.eta G) := by
  let : Finite (GrpCat.of G) := ‹Finite G›
  let b : {U : FiniteIndexNormalSubgroup (GrpCat.of G) // IsOpen (U : Set G)} :=
    ⟨{ toSubgroup := ⊥ }, isOpen_discrete _⟩
  refine ⟨fun x y hxy => ?_, fun z => ?_⟩
  · have h := congrArg (fun w : openCompletion G => w.val b) hxy
    have h' : (QuotientGroup.mk x : GrpCat.of G ⧸ (⊥ : Subgroup (GrpCat.of G))) =
        QuotientGroup.mk y :=
      h
    rw [QuotientGroup.eq, Subgroup.mem_bot, inv_mul_eq_one] at h'
    exact h'
  · obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective
      (z.val b : GrpCat.of G ⧸ (⊥ : Subgroup (GrpCat.of G)))
    refine ⟨g, ProfiniteGrp.limit_ext (openCompletionDiagram G) _ _ fun j => ?_⟩
    have hbj : b ⟶ j := homOfLE fun x hx => by
      rw [show x = 1 from (Subgroup.mem_bot).1 hx]
      exact j.1.one_mem
    rw [← z.2 hbj, ← hg]
    rfl

end ProfiniteGrp

namespace ContinuousCohomology

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A : Rep.{u} k G) [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousConstSMul k A]
  (hA : Continuous fun p : G × A => A.ρ p.1 p.2)

theorem locallyTrivial_of_isEmpty {V : Type*} [IsEmpty V] (D : V → Subgroup G) (n : ℕ) :
    locallyTrivial A hA D n = ⊤ :=
  iInf_of_empty _

theorem locallyTrivial_le_ker {V : Type*} (D : V → Subgroup G) (n : ℕ) (v : V) :
    locallyTrivial A hA D n ≤ LinearMap.ker (restriction A hA (D v) n).hom :=
  iInf_le _ v

theorem restriction_top_injective (n : ℕ) :
    Function.Injective (restriction A hA ⊤ n).hom := by
  let e : G →ₜ* (⊤ : Subgroup G) :=
    ⟨Subgroup.topEquiv.symm.toMonoidHom, continuous_id.subtype_mk _⟩
  let φ : Rep.res e.toMonoidHom (Rep.res (⊤ : Subgroup G).subtype A) ⟶ A :=
    ConcreteCategory.ofHom (C := Rep.{u} k G) ⟨LinearMap.id, fun _ => rfl⟩
  let b := inhomogeneousCochainsMap A hA
    (by exact hA.comp (continuous_subtype_val.prodMap continuous_id)) e φ continuous_id
  have hcomp : inhomogeneousCochainsMap (Rep.res (⊤ : Subgroup G).subtype A) _ hA
      ⟨(⊤ : Subgroup G).subtype, continuous_subtype_val⟩ (𝟙 _) continuous_id ≫ b = 𝟙 _ := by
    ext i x : 3
    rfl
  have h := congrArg (fun f => HomologicalComplex.homologyMap f n) hcomp
  simp only [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_id] at h
  have key : ∀ z, (HomologicalComplex.homologyMap b n).hom ((restriction A hA ⊤ n).hom z) = z :=
    fun z => congrArg (fun f => ModuleCat.Hom.hom f z) h
  intro x y hxy
  rw [← key x, ← key y, hxy]

theorem locallyTrivial_top (n : ℕ) :
    locallyTrivial A hA (fun _ : Unit => ⊤) n = ⊥ := by
  refine eq_bot_iff.2 fun x hx => (Submodule.mem_bot k).2 ?_
  have h0 := LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 hx ())
  exact restriction_top_injective A hA n (h0.trans (map_zero _).symm)

end ContinuousCohomology
