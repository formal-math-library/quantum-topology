import Canon.Other.Proofs.Lemmas.Subfactor.CommutantTrace
import Canon.Other.Proofs.Lemmas.Subfactor.ExtremalTower
import Canon.Other.Proofs.Lemmas.Subfactor.FactorSimple
import Canon.Other.Proofs.Lemmas.Subfactor.IndexGap.CommutantWeight
import Canon.Other.Proofs.Lemmas.Subfactor.RightMultiplication
import Canon.Other.Proofs.Lemmas.Subfactor.TowerLift

/-!
# A Jones tower on the standard form of one of its algebras

The algebras `P_0, …, P_{2c}` of a Jones tower act on `L²(P_c)`: `P_i` by left multiplication for
`i ≤ c`, and `P_{2c-i}` as the commutant of the right multiplications by `P_i`. The Jones
projections below `c` act by left multiplication, those above `c` by right multiplication by the
mirrored projection, and the one at `c` is the Jones projection of `P_{c-1} ⊂ P_c`.

## Main results

* `Canon.Subfactor.JonesTower.exists_isTowerRep`
-/

noncomputable section

open scoped InnerProductSpace ComplexConjugate

universe u

namespace Canon

namespace FiniteVonNeumannAlgebra

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M]

theorem conjOp_conjOp (S : L2 M →L[ℂ] L2 M) : conjOp (conjOp S) = S :=
  ContinuousLinearMap.ext fun ξ => by simp

theorem nontrivial_operators : Nontrivial (L2 M →L[ℂ] L2 M) := by
  refine nontrivial_of_ne 1 0 fun h0 => ?_
  have h1 := toL2_injective (a₁ := (1 : M)) (a₂ := 0)
    (by simpa using congrArg (fun S : L2 M →L[ℂ] L2 M => S (toL2 1)) h0)
  simpa [h1] using tr_one (M := M)

end FiniteVonNeumannAlgebra

namespace Subfactor

open FiniteVonNeumannAlgebra

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]
  (N : Subfactor M)

theorem conjOp_jonesProjection : conjOp N.jonesProjection = N.jonesProjection :=
  ext_toL2 fun x => by simp [jonesProjection_toL2, condExp_star]

omit [IIOneFactor M] in
/-- Let `e` satisfy `e x e = E_Q(x) e` on the image of `A`. If `S` commutes with the right
multiplications by the image of `Q` and is supported by right multiplication by `e`, then an average
over a basis of `A` over `Q` commutes with the right multiplications by the image of `A` and cuts
down to `S`. -/
theorem exists_rightMul_average {A : Type u} [CStarAlgebra A] [FiniteVonNeumannAlgebra A]
    [IIOneFactor A] {Q : Subfactor A} {B : Finset A} (hB : Q.IsPimsnerPopaBasis B)
    (β : A →⋆ₐ[ℂ] M) {e : M} (hcorner : ∀ x, e * β x * e = β (Q.condExp x : A) * e)
    (hcomm : ∀ a : Q, e * β (a : A) = β (a : A) * e) {S : L2 M →L[ℂ] L2 M}
    (hS : ∀ a : Q, S * rightMul (β (a : A)) = rightMul (β (a : A)) * S)
    (hr : S * rightMul e = S) :
    ∃ v, (∀ x, v * rightMul (β x) = rightMul (β x) * v) ∧ v * rightMul e = S := by
  have hrec := (isPimsnerPopaBasis_iff _ _).1 hB
  have hrec' : ∀ x, ∑ b ∈ B, (Q.condExp (x * b) : A) * star b = x := fun x => by
    have h1 := congrArg star (hrec (star x))
    simp only [star_sum, star_mul, star_star, ← StarMemClass.coe_star, ← Subfactor.condExp_star]
      at h1
    exact h1
  refine ⟨∑ b ∈ B, rightMul (β (star b)) * S * rightMul (β b), fun x => ?_, ?_⟩
  · calc (∑ b ∈ B, rightMul (β (star b)) * S * rightMul (β b)) * rightMul (β x)
        = ∑ b ∈ B, rightMul (β (star b)) * S * rightMul (β (x * b)) := by
          simp only [Finset.sum_mul, map_mul, rightMul_mul, mul_assoc]
      _ = ∑ b ∈ B, ∑ d ∈ B, rightMul (β (star b)) * (S *
            rightMul (β (Q.condExp (star d * (x * b)) : A))) * rightMul (β d) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          conv_lhs => rw [← hrec (x * b)]
          simp only [map_sum, map_mul, rightMul_mul, rightMul_sum, Finset.mul_sum, mul_assoc]
      _ = ∑ d ∈ B, rightMul (β (∑ b ∈ B, (Q.condExp (star d * x * b) : A) * star b)) *
            (S * rightMul (β d)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ => ?_
          simp only [map_sum, map_mul, rightMul_mul, rightMul_sum, Finset.sum_mul, hS]
          simp only [mul_assoc]
      _ = rightMul (β x) * ∑ b ∈ B, rightMul (β (star b)) * S * rightMul (β b) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [hrec', map_mul, rightMul_mul]
          simp only [mul_assoc]
  · calc (∑ b ∈ B, rightMul (β (star b)) * S * rightMul (β b)) * rightMul e
        = ∑ b ∈ B, rightMul (β (star b)) * (S * rightMul (β (Q.condExp b : A))) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _ => ?_
          calc _ = rightMul (β (star b)) * S * rightMul (e * β b * e) := by
                conv_lhs => rw [← hr]
                simp only [rightMul_mul, mul_assoc]
            _ = rightMul (β (star b)) * (S * rightMul e) * rightMul (β (Q.condExp b : A)) := by
                rw [hcorner, ← hcomm, rightMul_mul (e) _, ← mul_assoc]
                simp only [mul_assoc, ← rightMul_mul, ← hcomm]
            _ = _ := by rw [hr, mul_assoc]
      _ = rightMul (β (∑ b ∈ B, (Q.condExp (1 * b) : A) * star b)) * S := by
          simp only [hS, one_mul, map_sum, map_mul, rightMul_mul, rightMul_sum, Finset.sum_mul,
            mul_assoc]
      _ = S := by rw [hrec', map_one, rightMul_one, one_mul]

namespace JonesTower

variable {N : Subfactor M} (T : N.JonesTower)

theorem mem_basicConstruction_subLE {i c : ℕ} (h : i ≤ c)
    {S : L2 (T.obj c) →L[ℂ] L2 (T.obj c)} :
    S ∈ (T.subLE h).basicConstruction ↔
      ∀ a, S * rightMul (T.inclLE h a) = rightMul (T.inclLE h a) * S := by
  rw [mem_basicConstruction_iff_commute_rightMul]
  refine ⟨fun hS a => hS ⟨_, a, rfl⟩, fun hS n => ?_⟩
  obtain ⟨a, ha⟩ : (n : T.obj c) ∈ Set.range (T.inclLE h) := n.2
  rw [← ha]
  exact hS a

theorem subLE_succ (i : ℕ) : T.subLE i.le_succ = T.sub i :=
  SetLike.coe_injective <| by
    rw [T.coe_sub]
    show Set.range (T.inclLE i.le_succ) = _
    rw [T.inclLE_succ le_rfl, T.inclLE_self, StarAlgHom.comp_id]

/-- An action of `P_0, …, P_n` on `L²(P_c)`, for `c ≤ n ≤ 2 c`, extending the left multiplication:
it carries `P_{2c-i}` onto the commutant of the right multiplications by `P_i`, and the Jones
projections above `c` to the right multiplications by their mirror images. -/
structure IsTowerRep {c n : ℕ} (h : c ≤ n)
    (φ : T.obj n →⋆ₐ[ℂ] (L2 (T.obj c) →L[ℂ] L2 (T.obj c))) : Prop where
  apply_inclLE : ∀ x, φ (T.inclLE h x) = leftMul x
  range_eq : ∀ i j (hi : i ≤ c) (hj : j ≤ n), i + j = 2 * c →
    Set.range (φ.comp (T.inclLE hj)) = ((T.subLE hi).basicConstruction : Set _)
  apply_proj : ∀ k l (hk : k + 2 ≤ n) (hl : l + 2 ≤ c), k + l + 2 = 2 * c →
    φ (T.projIn hk) = rightMul (T.projIn hl)
  apply_proj_middle : ∀ k (hk : k + 2 ≤ n) (hkc : k + 1 = c),
    φ (T.projIn hk) = (T.subLE (show k ≤ c by omega)).jonesProjection

theorem isTowerRep_leftMul (c : ℕ) : T.IsTowerRep le_rfl (leftMul (M := T.obj c)) where
  apply_inclLE x := by rw [T.inclLE_self]; rfl
  range_eq i j hi hj hij := by
    obtain rfl : i = c := by omega
    obtain rfl : j = i := by omega
    rw [T.inclLE_self, StarAlgHom.comp_id]
    refine Set.Subset.antisymm (Set.range_subset_iff.2 fun x =>
      (T.subLE hi).leftMul_mem_basicConstruction x) fun S hS => exists_leftMul_eq fun a => ?_
    simpa [T.inclLE_self] using (T.mem_basicConstruction_subLE hi).1 hS a
  apply_proj k l hk hl h := by omega
  apply_proj_middle k hk hkc := by omega

variable {T}

namespace IsTowerRep

variable {c n : ℕ} {h : c ≤ n} {φ : T.obj n →⋆ₐ[ℂ] (L2 (T.obj c) →L[ℂ] L2 (T.obj c))}
  (hφ : T.IsTowerRep h φ)

include hφ

theorem mem_basicConstruction {i j : ℕ} (hi : i ≤ c) (hj : j ≤ n) (hij : i + j = 2 * c)
    (x : T.obj j) : φ (T.inclLE hj x) ∈ (T.subLE hi).basicConstruction := by
  rw [← SetLike.mem_coe, ← hφ.range_eq i j hi hj hij]
  exact ⟨x, rfl⟩

theorem exists_eq_of_mem {i j : ℕ} (hi : i ≤ c) (hj : j ≤ n) (hij : i + j = 2 * c)
    {S : L2 (T.obj c) →L[ℂ] L2 (T.obj c)} (hS : S ∈ (T.subLE hi).basicConstruction) :
    ∃ x, φ (T.inclLE hj x) = S := by
  rw [← SetLike.mem_coe, ← hφ.range_eq i j hi hj hij] at hS
  exact hS

end IsTowerRep

/-- The first step: `P_{c+1}` acts as the basic construction of `P_{c-1} ⊂ P_c`. -/
theorem exists_isTowerRep_succ_self (p : ℕ) :
    ∃ φ : T.obj (p + 2) →⋆ₐ[ℂ] (L2 (T.obj (p + 1)) →L[ℂ] L2 (T.obj (p + 1))),
      T.IsTowerRep (p + 1).le_succ φ := by
  obtain ⟨φ, -, hrange, hι, he⟩ := T.isBasicConstruction p
  refine ⟨φ, fun x => ?_, fun i j hi hj hij => ?_, fun k l hk hl h => by omega,
    fun k hk hkc => ?_⟩
  · rw [T.inclLE_succ le_rfl, T.inclLE_self]
    exact hι x
  · obtain rfl | rfl : j = p + 1 ∨ j = p + 2 := by omega
    · obtain rfl : i = p + 1 := by omega
      rw [← (T.isTowerRep_leftMul (p + 1)).range_eq (p + 1) (p + 1) le_rfl le_rfl (by omega)]
      congr 1
      funext x
      rw [T.inclLE_succ le_rfl, T.inclLE_self]
      exact hι x
    · obtain rfl : i = p := by omega
      rw [T.inclLE_self, StarAlgHom.comp_id, T.subLE_succ, hrange]
  · obtain rfl : k = p := by omega
    rw [T.projIn_self, T.subLE_succ, he]

/-- The relations of Temperley and Lieb between the projection mirrored from the old top one and
the projection mirrored from the new one. -/
theorem IsTowerRep.proj_relations {c q j : ℕ} {h : c ≤ q + 2}
    {φ : T.obj (q + 2) →⋆ₐ[ℂ] (L2 (T.obj c) →L[ℂ] L2 (T.obj c))} (hφ : T.IsTowerRep h φ)
    (hj : j + 2 ≤ c) (hq : j + q + 3 = 2 * c) :
    φ (T.proj q) * rightMul (T.projIn hj) * φ (T.proj q) =
        ((N.index.toReal⁻¹ : ℝ) : ℂ) • φ (T.proj q) ∧
      rightMul (T.projIn hj) * φ (T.proj q) * rightMul (T.projIn hj) =
        ((N.index.toReal⁻¹ : ℝ) : ℂ) • rightMul (T.projIn hj) := by
  by_cases hc : j + 3 ≤ c
  · have hG := hφ.apply_proj q (j + 1) le_rfl hc (by omega)
    rw [T.projIn_self] at hG
    have he : T.projIn hj = T.inclLE hc (T.incl (j + 2) (T.proj j)) := by
      rw [projIn, ← T.inclLE_trans (j + 2).le_succ hc, T.inclLE_succ le_rfl, T.inclLE_self]
      rfl
    rw [hG, he, projIn]
    constructor <;> rw [← rightMul_mul, ← rightMul_mul, ← rightMul_smul, ← map_mul, ← map_mul,
      ← map_smul, ← mul_assoc]
    · rw [T.proj_succ_mul_proj_mul_proj_succ]
    · rw [T.proj_mul_proj_succ_mul_proj]
  · obtain rfl : c = j + 2 := by omega
    obtain rfl : q = j + 1 := by omega
    have hG := hφ.apply_proj_middle (j + 1) le_rfl rfl
    rw [T.projIn_self, T.subLE_succ] at hG
    rw [T.projIn_self, hG]
    constructor <;> refine ext_toL2 fun x => ?_ <;>
      simp only [mul_apply_eq_comp, smul_apply, rightMul_toL2,
        jonesProjection_toL2, ← map_smul]
    · congr 1
      rw [condExp_mul_left, MulMemClass.coe_mul, T.condExp_sub_proj, mul_smul_comm, mul_one]
    · obtain ⟨m, hm⟩ := (T.isBasicConstruction j).exists_mul_proj_eq_of_hasFiniteIndex
        (T.hasFiniteIndex_sub j) x
      have h1 := T.condExp_sub_incl_proj_incl j m 1
      rw [map_one, mul_one, mul_one] at h1
      rw [hm, h1, smul_mul_assoc, ← hm]

/-- One step up: a representation of `P_{q+2}` extends to `P_{q+3}`. -/
theorem IsTowerRep.exists_succ {c q : ℕ} {h : c ≤ q + 2}
    {φ : T.obj (q + 2) →⋆ₐ[ℂ] (L2 (T.obj c) →L[ℂ] L2 (T.obj c))} (hφ : T.IsTowerRep h φ)
    (hc : c ≤ q + 1) {j : ℕ} (hj : j + 2 ≤ c) (hq : j + q + 3 = 2 * c) :
    ∃ Φ : T.obj (q + 3) →⋆ₐ[ℂ] (L2 (T.obj c) →L[ℂ] L2 (T.obj c)),
      T.IsTowerRep (h.trans (q + 2).le_succ) Φ := by
  set F := rightMul (T.projIn hj) with hFdef
  obtain ⟨hGFG, hFGF⟩ := hφ.proj_relations hj hq
  have hej : star (T.projIn hj) = T.projIn hj := by
    rw [projIn, ← map_star, (T.isBasicConstruction j).proj_star]
  have hejj : T.projIn hj * T.projIn hj = T.projIn hj := by
    rw [projIn, ← map_mul, (T.isBasicConstruction j).proj_mul_self]
  have hFF : F * F = F := by rw [hFdef, ← rightMul_mul, hejj]
  have hFc : ∀ a, F * φ (T.incl (q + 1) a) = φ (T.incl (q + 1) a) * F := fun a => by
    have hm := (T.mem_basicConstruction_subLE hj).1
      (hφ.mem_basicConstruction hj (Nat.le_succ (q + 1)) (by omega) a) (T.proj j)
    rw [T.inclLE_succ le_rfl, T.inclLE_self] at hm
    exact hm.symm
  obtain ⟨Φ, hι, he, hrange⟩ :=
    T.exists_lift_succ q φ (by rw [hFdef, star_rightMul, hej]) hFc hFGF hGFG
  have hinclLE : ∀ {i} (hi : i ≤ q + 2) (x : T.obj i),
      Φ (T.inclLE (hi.trans (q + 2).le_succ) x) = φ (T.inclLE hi x) := fun hi x => by
    rw [T.inclLE_succ hi]
    exact hι _
  have hjc : j ≤ c := by omega
  refine ⟨Φ, fun x => (hinclLE h x).trans (hφ.apply_inclLE x), fun i i' hi hi' hii' => ?_,
    fun k l hk hl hkl => ?_, fun k hk hkc => ?_⟩
  · rcases Nat.lt_or_eq_of_le hi' with hlt | rfl
    · rw [← hφ.range_eq i i' hi (Nat.le_of_lt_succ hlt) hii']
      congr 1
      funext x
      exact hinclLE _ x
    obtain rfl : i = j := by omega
    rw [T.inclLE_self, StarAlgHom.comp_id]
    have hstep : ∀ x, φ x ∈ (T.subLE hi).basicConstruction := fun x => by
      have hm := hφ.mem_basicConstruction (show i + 1 ≤ c by omega) le_rfl (by omega) x
      rw [T.inclLE_self, T.mem_basicConstruction_subLE] at hm
      rw [T.mem_basicConstruction_subLE]
      intro a
      rw [← T.inclLE_trans i.le_succ (show i + 1 ≤ c by omega)]
      exact hm _
    have hFmem : F ∈ (T.subLE hi).basicConstruction := by
      rw [T.mem_basicConstruction_subLE]
      intro a
      rw [hFdef, ← rightMul_mul, ← rightMul_mul, ← T.inclLE_trans (Nat.le_add_right i 2) hj,
        projIn, StarAlgHom.comp_apply, ← map_mul, ← map_mul, T.commute_proj_inclLE le_rfl]
    refine Set.Subset.antisymm (Set.range_subset_iff.2 fun y => ?_) fun S hS => hrange S ?_
    · obtain ⟨m, a, b, rfl⟩ := T.exists_sum_incl_mul_proj (q + 1) y
      simp only [map_sum, map_mul, hι, he]
      exact sum_mem fun r _ => mul_mem (mul_mem (hstep _) hFmem) (hstep _)
    intro x y
    set S' := F * (φ x * S * φ y) * F
    have hS' : S' ∈ (T.subLE hi).basicConstruction :=
      mul_mem (mul_mem hFmem (mul_mem (mul_mem (hstep _) hS) (hstep _))) hFmem
    obtain ⟨D, hD⟩ := exists_isPimsnerPopaBasis (T.sub i) (T.hasFiniteIndex_sub i)
    set β := (T.inclLE hj).comp (T.incl (i + 1))
    have hβ : ∀ x, β x = T.inclLE (show i + 1 ≤ c by omega) x := fun x => by
      rw [← T.inclLE_trans (i + 1).le_succ hj, T.inclLE_succ le_rfl, T.inclLE_self]
      rfl
    obtain ⟨v, hv, hvS⟩ := exists_rightMul_average hD β (e := T.projIn hj) (S := S')
      (fun x => by
        simp only [β, projIn, StarAlgHom.comp_apply, ← map_mul,
          (T.isBasicConstruction i).proj_mul_ι_mul_proj])
      (fun a => by
        simp only [β, projIn, StarAlgHom.comp_apply, ← map_mul,
          (T.isBasicConstruction i).proj_mul_ι])
      (fun a => by
        obtain ⟨a₀, ha⟩ : (a : T.obj (i + 1)) ∈ Set.range (T.incl i) := T.coe_sub i ▸ a.2
        rw [← ha, hβ, ← StarAlgHom.comp_apply]
        have h2 := (T.mem_basicConstruction_subLE hi).1 hS' a₀
        rwa [← T.inclLE_trans i.le_succ (show i + 1 ≤ c by omega), T.inclLE_succ le_rfl,
          T.inclLE_self, StarAlgHom.comp_id] at h2)
      (by rw [← hFdef]; simp only [S', mul_assoc, hFF])
    obtain ⟨v₀, hv₀⟩ := hφ.exists_eq_of_mem (show i + 1 ≤ c by omega) le_rfl (by omega)
      ((T.mem_basicConstruction_subLE _).2 fun a => hβ a ▸ hv a)
    rw [T.inclLE_self] at hv₀
    exact ⟨v₀, hvS.symm.trans (congrArg (· * F) hv₀.symm)⟩
  · by_cases hkq : k + 2 ≤ q + 2
    · exact (hinclLE hkq _).trans (hφ.apply_proj k l hkq hl hkl)
    · obtain rfl : k = q + 1 := by omega
      obtain rfl : l = j := by omega
      rw [T.projIn_self, he]
  · have hkq : k + 2 ≤ q + 2 := by omega
    exact (hinclLE hkq _).trans (hφ.apply_proj_middle k hkq hkc)

variable (T)

/-- Every algebra `P_n` with `c ≤ n ≤ 2 c` acts on `L²(P_c)`. -/
theorem exists_isTowerRep {c : ℕ} : ∀ {n : ℕ} (h : c ≤ n), n ≤ 2 * c →
    ∃ φ : T.obj n →⋆ₐ[ℂ] (L2 (T.obj c) →L[ℂ] L2 (T.obj c)), T.IsTowerRep h φ := by
  intro n h
  induction n, h using Nat.le_induction with
  | base => exact fun _ => ⟨_, T.isTowerRep_leftMul c⟩
  | succ n hn ih =>
    intro hn2
    obtain ⟨φ, hφ⟩ := ih (by omega)
    rcases Nat.lt_or_eq_of_le hn with hlt | rfl
    · obtain ⟨q, rfl⟩ : ∃ q, n = q + 2 := ⟨n - 2, by omega⟩
      exact hφ.exists_succ (by omega) (show 2 * c - q - 3 + 2 ≤ c by omega) (by omega)
    · obtain ⟨p, rfl⟩ : ∃ p, c = p + 1 := ⟨c - 1, by omega⟩
      exact T.exists_isTowerRep_succ_self p

end JonesTower

end Subfactor

end Canon

end
