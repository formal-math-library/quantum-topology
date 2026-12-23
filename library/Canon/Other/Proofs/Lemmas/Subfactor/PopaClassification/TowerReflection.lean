import Canon.Other.Proofs.Lemmas.Subfactor.PopaClassification.TowerRepresentation
import Canon.Other.Proofs.Lemmas.Subfactor.TowerUnion

/-!
# The reflection of a Jones tower

For an extremal subfactor the map `z ↦ φ⁻¹ (J (φ z)⋆ J)`, for the action `φ` of `P_{2c}` on
`L²(P_c)`, is a trace preserving anti-automorphism of `P_0′ ∩ P_{2c}`. It carries `P_a′ ∩ P_b` onto
`P_{2c-b}′ ∩ P_{2c-a}` and each Jones projection to its mirror image.

## Main results

* `Canon.Subfactor.JonesTower.exists_regionReflection`
-/

noncomputable section

open scoped InnerProductSpace ComplexConjugate

universe u

namespace Canon

namespace FiniteVonNeumannAlgebra

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M]

/-- The linear map `S ↦ J S⋆ J` of operators on `L²(M)`, which reverses products. -/
def conjStar : (L2 M →L[ℂ] L2 M) →ₗ[ℂ] (L2 M →L[ℂ] L2 M) where
  toFun S := conjOp (star S)
  map_add' S R := by rw [star_add, conjOp_add]
  map_smul' z S := by simp [conjOp_smul]

theorem conjStar_apply (S : L2 M →L[ℂ] L2 M) : conjStar S = conjOp (star S) := rfl

theorem conjStar_mul (S R : L2 M →L[ℂ] L2 M) : conjStar (S * R) = conjStar R * conjStar S := by
  simp only [conjStar_apply, star_mul, conjOp_mul]

theorem conjStar_star (S : L2 M →L[ℂ] L2 M) : conjStar (star S) = star (conjStar S) := by
  simp only [conjStar_apply, conjOp_star]

theorem conjStar_conjStar (S : L2 M →L[ℂ] L2 M) : conjStar (conjStar S) = S := by
  rw [conjStar_apply, conjStar_apply, ← conjOp_star, star_star, conjOp_conjOp]

theorem conjStar_one : conjStar (1 : L2 M →L[ℂ] L2 M) = 1 := by
  simp [conjStar_apply]

theorem conjStar_leftMul (a : M) : conjStar (leftMul a) = rightMul a := by
  rw [conjStar_apply, ← map_star, conjOp_leftMul, star_star]

theorem conjStar_rightMul (a : M) : conjStar (rightMul a) = leftMul a := by
  rw [← conjStar_leftMul, conjStar_conjStar]

theorem commute_conjStar {S R : L2 M →L[ℂ] L2 M} (h : Commute S (conjStar R)) :
    Commute R (conjStar S) := by
  have h1 := congrArg conjStar h.eq
  rw [conjStar_mul, conjStar_mul, conjStar_conjStar] at h1
  exact h1

end FiniteVonNeumannAlgebra

namespace Subfactor

open FiniteVonNeumannAlgebra

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]
  {N : Subfactor M}

theorem conjStar_jonesProjection (Q : Subfactor M) :
    conjStar Q.jonesProjection = Q.jonesProjection := by
  rw [conjStar_apply, Q.isStarProjection_jonesProjection.isSelfAdjoint.star_eq,
    conjOp_jonesProjection]

namespace JonesTower

variable {T : N.JonesTower}

theorem map_inclLE_injective {c n i : ℕ} (φ : T.obj n →⋆ₐ[ℂ] (L2 (T.obj c) →L[ℂ] L2 (T.obj c)))
    (hi : i ≤ n) : Function.Injective fun x => φ (T.inclLE hi x) :=
  have : Nontrivial (L2 (T.obj c) →L[ℂ] L2 (T.obj c)) := nontrivial_operators
  (RingHom.injective φ.toAlgHom.toRingHom).comp (injective_of_tr_eq _ (T.tr_inclLE hi))

namespace IsTowerRep

variable {c : ℕ} {h : c ≤ 2 * c}
  {φ : T.obj (2 * c) →⋆ₐ[ℂ] (L2 (T.obj c) →L[ℂ] L2 (T.obj c))} (hφ : T.IsTowerRep h φ)

include hφ

theorem conjStar_map {a : ℕ} (ha : a ≤ c) (x : T.obj a) :
    conjStar (φ (T.inclLE (ha.trans h) x)) = rightMul (T.inclLE ha x) := by
  rw [← T.inclLE_trans ha h, StarAlgHom.comp_apply, hφ.apply_inclLE, conjStar_leftMul]

theorem commute_reflect {a i : ℕ} (ha : a ≤ 2 * c) (hi : i ≤ 2 * c) (hai : a + i = 2 * c)
    (x : T.obj i) (y : T.obj a) :
    Commute (φ (T.inclLE hi x)) (conjStar (φ (T.inclLE ha y))) := by
  have key : ∀ {a i : ℕ} (hac : a ≤ c) (hi : i ≤ 2 * c), a + i = 2 * c →
      ∀ (x : T.obj i) (y : T.obj a),
        Commute (φ (T.inclLE hi x)) (conjStar (φ (T.inclLE (hac.trans h) y))) := by
    intro a i hac hi hai x y
    rw [hφ.conjStar_map hac]
    exact (T.mem_basicConstruction_subLE hac).1 (hφ.mem_basicConstruction hac hi hai x) y
  rcases le_total a c with hac | hac
  · exact key hac hi hai x y
  · exact commute_conjStar (key (show i ≤ c by omega) ha (by omega) y x)

theorem exists_eq_of_commute {a i : ℕ} (ha : a ≤ 2 * c) (hi : i ≤ 2 * c) (hai : a + i = 2 * c)
    {S : L2 (T.obj c) →L[ℂ] L2 (T.obj c)}
    (hS : ∀ y, Commute S (conjStar (φ (T.inclLE ha y)))) :
    ∃ x, φ (T.inclLE hi x) = S := by
  rcases le_total a c with hac | hac
  · refine hφ.exists_eq_of_mem hac hi hai ((T.mem_basicConstruction_subLE hac).2 fun y => ?_)
    have hy := hS y
    rwa [show ha = hac.trans h from rfl, hφ.conjStar_map hac] at hy
  · have hic : i ≤ c := by omega
    have hcomm : ∀ R ∈ (T.subLE hic).basicConstruction, Commute R (conjStar S) := fun R hR => by
      obtain ⟨y, rfl⟩ := hφ.exists_eq_of_mem hic ha (by omega) hR
      exact commute_conjStar (hS y)
    obtain ⟨n, hn⟩ := (T.subLE hic).exists_rightMul_eq_of_commute (S := conjStar S)
      (fun x => hcomm _ ((T.subLE hic).leftMul_mem_basicConstruction x))
      (hcomm _ (T.subLE hic).jonesProjection_mem_basicConstruction)
    obtain ⟨x, hx⟩ : (n : T.obj c) ∈ Set.range (T.inclLE hic) := n.2
    refine ⟨x, ?_⟩
    rw [← T.inclLE_trans hic h, StarAlgHom.comp_apply, hφ.apply_inclLE, hx, ← conjStar_rightMul,
      hn, conjStar_conjStar]

theorem reflect_proj {a q : ℕ} (ha : a + 2 ≤ 2 * c) (hq : q + 2 ≤ 2 * c)
    (haq : a + q + 2 = 2 * c) : conjStar (φ (T.projIn ha)) = φ (T.projIn hq) := by
  have key : ∀ {a q : ℕ} (hac : a + 2 ≤ c) (hq : q + 2 ≤ 2 * c), a + q + 2 = 2 * c →
      conjStar (φ (T.projIn (hac.trans h))) = φ (T.projIn hq) := by
    intro a q hac hq haq
    rw [hφ.apply_proj q a hq hac (by omega)]
    exact hφ.conjStar_map hac _
  by_cases hac : a + 2 ≤ c
  · exact key hac hq haq
  by_cases hqc : q + 2 ≤ c
  · rw [← key hqc ha (by omega), conjStar_conjStar]
  obtain rfl : q = a := by omega
  rw [hφ.apply_proj_middle q ha (by omega), conjStar_jonesProjection]

/-- The reflection of an element of `P_a′ ∩ P_b`. -/
theorem exists_reflect {a b i k : ℕ} (hab : a ≤ b) (hki : k ≤ i) (hb : b ≤ 2 * c) (hi : i ≤ 2 * c)
    (hai : a + i = 2 * c) (hbk : b + k = 2 * c) {X : T.obj b}
    (hX : X ∈ T.higherRelativeCommutant hab) :
    ∃ W ∈ T.higherRelativeCommutant hki,
      φ (T.inclLE hi W) = conjStar (φ (T.inclLE hb X)) := by
  obtain ⟨W, hW⟩ := hφ.exists_eq_of_commute (hab.trans hb) hi hai
    (S := conjStar (φ (T.inclLE hb X))) fun y => by
      rw [← T.inclLE_trans hab hb, StarAlgHom.comp_apply]
      show _ * _ = _ * _
      rw [← conjStar_mul, ← conjStar_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
        (T.mem_higherRelativeCommutant_iff hab X).1 hX]
  refine ⟨W, (T.mem_higherRelativeCommutant_iff hki W).2 fun y => map_inclLE_injective φ hi ?_, hW⟩
  have hk : k ≤ 2 * c := hki.trans hi
  show φ (T.inclLE hi _) = φ (T.inclLE hi _)
  simp only [map_mul, hW]
  rw [← StarAlgHom.comp_apply (T.inclLE hi), T.inclLE_trans]
  exact hφ.commute_reflect hb hk hbk y X

/-- Averaging over the mirrored basis is the conditional expectation one step down. -/
theorem reflect_average {a q : ℕ} (ha : a + 2 ≤ 2 * c) (hq : q + 2 ≤ 2 * c)
    (haq : a + q + 2 = 2 * c) {B : Finset (T.obj (a + 1))} (hB : (T.sub a).IsPimsnerPopaBasis B)
    (w : T.obj (q + 2)) :
    ((N.index.toReal⁻¹ : ℝ) : ℂ) • ∑ b ∈ B,
        conjStar (φ (T.inclLE ((a + 1).le_succ.trans ha) (star b))) * φ (T.inclLE hq w) *
          conjStar (φ (T.inclLE ((a + 1).le_succ.trans ha) b)) =
      φ (T.inclLE hq ((T.sub (q + 1)).condExp w : T.obj (q + 2))) := by
  set τ : ℂ := ((N.index.toReal⁻¹ : ℝ) : ℂ)
  set ψ := fun z => conjStar (φ (T.inclLE ((a + 1).le_succ.trans ha) z))
  have hq1 : q + 1 ≤ 2 * c := by omega
  have hup : ∀ z, T.inclLE hq (T.incl (q + 1) z) = T.inclLE hq1 z := fun z => by
    rw [← T.inclLE_trans (q + 1).le_succ hq, T.inclLE_succ le_rfl, T.inclLE_self]
    rfl
  have hup' : ∀ z, T.inclLE ha (T.incl (a + 1) z) =
      T.inclLE ((a + 1).le_succ.trans ha) z := fun z => by
    rw [← T.inclLE_trans (a + 1).le_succ ha, T.inclLE_succ le_rfl, T.inclLE_self]
    rfl
  have hc : ∀ z z', Commute (φ (T.inclLE hq1 z)) (ψ z') := fun z z' =>
    hφ.commute_reflect _ hq1 (by omega) z z'
  have hG : ∑ b ∈ B, ψ (star b) * φ (T.projIn hq) * ψ b = 1 := by
    rw [← hφ.reflect_proj ha hq haq, ← conjStar_one, ← map_one φ, ← map_one (T.inclLE ha),
      ← (T.isBasicConstruction a).sum_ι_mul_proj_mul_ι hB, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [map_mul, hup', conjStar_mul, ψ, projIn, mul_assoc]
  obtain ⟨m, x, y, rfl⟩ := T.exists_sum_incl_mul_proj q w
  simp only [map_sum, AddSubmonoidClass.coe_finsetSum, T.condExp_sub_incl_proj_incl, map_smul,
    map_mul, hup, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.smul_sum]
  congr 1
  calc ∑ b ∈ B, ψ (star b) * (φ (T.inclLE hq1 (x r)) * φ (T.projIn hq) *
        φ (T.inclLE hq1 (y r))) * ψ b
      = ∑ b ∈ B, φ (T.inclLE hq1 (x r)) * (ψ (star b) * φ (T.projIn hq) * ψ b) *
          φ (T.inclLE hq1 (y r)) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← mul_assoc (ψ (star b)), ← mul_assoc (ψ (star b)), ← (hc _ _).eq,
          mul_assoc _ (φ (T.inclLE hq1 (y r))) (ψ b), (hc (y r) b).eq]
        simp only [mul_assoc]
    _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum, hG, mul_one]

/-- The reflection preserves the trace. -/
theorem tr_eq_tr_of_reflect (hN : N.IsExtremal) : ∀ (i : ℕ) {a : ℕ} (hai : a + i = 2 * c)
    (X : T.obj (2 * c)), X ∈ T.higherRelativeCommutant (show a ≤ 2 * c by omega) →
      ∀ W : T.obj i, φ (T.inclLE (show i ≤ 2 * c by omega) W) = conjStar (φ X) →
        tr W = tr X
  | 0, a, hai, X, hX, W, hW => by
    obtain rfl : a = 2 * c := by omega
    obtain ⟨z, rfl⟩ := T.eq_smul_one_of_mem_center hX
    rw [map_smul, map_one, map_smul, conjStar_one] at hW
    have hWz : W = z • 1 := map_inclLE_injective φ (Nat.zero_le _) (by
      show φ _ = φ _
      rw [hW, map_smul, map_smul, map_one, map_one])
    rw [hWz, map_smul, map_smul, tr_one, tr_one]
  | 1, a, hai, X, hX, W, hW => by
    obtain ⟨q, hq, rfl⟩ : ∃ q, q + 2 = 2 * c ∧ a = q + 1 := ⟨2 * c - 2, by omega, by omega⟩
    obtain ⟨V, hV, heX, htr⟩ := T.exists_average hN (show q + 2 ≤ 2 * c by omega) hX
    obtain ⟨z, hz⟩ : ∃ z : ℂ, V = z • 1 := by
      have hscalar : ∀ {n} (hn : q + 2 = n) (V : T.obj n),
          V ∈ T.higherRelativeCommutant hn.le → ∃ z : ℂ, V = z • 1 := by
        rintro n rfl V hV
        exact T.eq_smul_one_of_mem_center hV
      exact hscalar hq V hV
    have hzX : z = tr X := by
      have h1 := htr 1 (one_mem _)
      rwa [one_mul, one_mul, hz, map_smul, tr_one, smul_eq_mul, mul_one] at h1
    have h2 := congrArg (fun S => conjStar (φ S)) heX
    change conjStar (φ (T.projIn hq.le * X * T.projIn hq.le)) =
      conjStar (φ (V * T.projIn hq.le)) at h2
    have h0 : (0 : ℕ) + 2 ≤ 2 * c := by omega
    simp only [map_mul, conjStar_mul, ← hW, hz, map_smul, smul_mul_assoc, one_mul,
      hφ.reflect_proj hq.le h0 (by omega)] at h2
    have h3 : T.proj 0 * T.incl 1 W * T.proj 0 = z • T.proj 0 := by
      refine map_inclLE_injective φ h0 ?_
      show φ _ = φ _
      simp only [map_mul, map_smul]
      rw [← StarAlgHom.comp_apply (T.inclLE h0), show (T.inclLE h0).comp (T.incl 1) =
        T.inclLE (show 1 ≤ 2 * c by omega) by
          rw [← T.inclLE_trans (Nat.le_succ 1) h0, T.inclLE_succ le_rfl, T.inclLE_self,
            StarAlgHom.comp_id]]
      rw [mul_assoc]
      exact h2
    rw [(T.isBasicConstruction 0).proj_mul_ι_mul_proj] at h3
    have h4 := (T.isBasicConstruction 0).ι_mul_proj_injective (b' := z • 1)
      (h3.trans (by rw [map_smul, map_one, smul_mul_assoc, one_mul]))
    rw [← hzX, ← (T.sub 0).trace_condExp W, h4, map_smul, tr_one, smul_eq_mul, mul_one]
  | q + 2, a, hai, X, hX, W, hW => by
    obtain ⟨B, hB, hwt⟩ := T.exists_basis_sum_tr_eq hN a
    have ha1 : a + 1 ≤ 2 * c := by omega
    set τ : ℂ := ((N.index.toReal⁻¹ : ℝ) : ℂ) with hτ
    set Z := τ • ∑ b ∈ B, T.inclLE ha1 b * X * T.inclLE ha1 (star b) with hZ
    have hZmem : Z ∈ T.higherRelativeCommutant ha1 := by
      refine SMulMemClass.smul_mem τ ((T.mem_higherRelativeCommutant_iff ha1 _).2 fun y =>
        commute_average hB (T.inclLE ha1) (fun z => ?_) y)
      obtain ⟨z₀, hz₀⟩ : (z : T.obj (a + 1)) ∈ Set.range (T.incl a) := T.coe_sub a ▸ z.2
      rw [← hz₀, ← StarAlgHom.comp_apply]
      have hz := (T.mem_higherRelativeCommutant_iff _ X).1 hX z₀
      rwa [← T.inclLE_trans a.le_succ ha1, T.inclLE_succ le_rfl, T.inclLE_self,
        StarAlgHom.comp_id] at hz
    have htrZ : tr Z = tr X := by
      obtain ⟨x, hx⟩ : ((T.subLE ha1).condExp X : T.obj (2 * c)) ∈ Set.range (T.inclLE ha1) :=
        ((T.subLE ha1).condExp X).2
      have htrx : ∀ y, tr (y * x) = tr (T.inclLE ha1 y * X) := fun y => by
        rw [← T.tr_inclLE ha1, map_mul, hx]
        exact (T.subLE ha1).trace_mul_condExp ⟨_, y, rfl⟩ X
      have hxc : ∀ z, T.incl a z * x = x * T.incl a z := fun z => by
        refine injective_of_tr_eq _ (T.tr_inclLE ha1) ?_
        set u : T.subLE ha1 := ⟨_, T.incl a z, rfl⟩
        rw [map_mul, map_mul, hx]
        have h1 := congrArg Subtype.val ((T.subLE ha1).condExp_mul_left u X)
        have h2 := congrArg Subtype.val ((T.subLE ha1).condExp_mul_right X u)
        simp only [MulMemClass.coe_mul] at h1 h2
        refine h1.symm.trans (Eq.trans ?_ h2)
        have hz := (T.mem_higherRelativeCommutant_iff _ X).1 hX z
        rw [← T.inclLE_trans a.le_succ ha1, T.inclLE_succ le_rfl, T.inclLE_self,
          StarAlgHom.comp_id] at hz
        rw [show (u : T.obj (2 * c)) * X = X * u from hz]
      rw [hZ, map_smul, map_sum, smul_eq_mul]
      have hterm : ∀ b, tr (T.inclLE ha1 b * X * T.inclLE ha1 (star b)) = tr (b * x * star b) :=
        fun b => by
          rw [tr_mul_comm, ← mul_assoc, ← map_mul, ← htrx, tr_mul_comm (b * x), mul_assoc]
      rw [Finset.sum_congr rfl fun b _ => hterm b, hwt x hxc, ← mul_assoc, hτ,
        ← Complex.ofReal_mul, inv_mul_cancel₀ (inv_pos.1 T.inv_index_pos).ne', Complex.ofReal_one,
        one_mul]
      have := htrx 1
      rwa [one_mul, map_one, one_mul] at this
    obtain ⟨W', hW'⟩ : ((T.sub (q + 1)).condExp W : T.obj (q + 2)) ∈ Set.range (T.incl (q + 1)) :=
      T.coe_sub (q + 1) ▸ ((T.sub (q + 1)).condExp W).2
    have hZW : φ (T.inclLE (show q + 1 ≤ 2 * c by omega) W') = conjStar (φ Z) := by
      have h1 := hφ.reflect_average (show a + 2 ≤ 2 * c by omega) (show q + 2 ≤ 2 * c by omega)
        (by omega) hB W
      rw [← hW', ← StarAlgHom.comp_apply (T.inclLE _), show
        (T.inclLE (show q + 2 ≤ 2 * c by omega)).comp (T.incl (q + 1)) =
          T.inclLE (show q + 1 ≤ 2 * c by omega) by
            rw [← T.inclLE_trans (q + 1).le_succ (show q + 2 ≤ 2 * c by omega),
              T.inclLE_succ le_rfl, T.inclLE_self, StarAlgHom.comp_id]] at h1
      rw [← h1, hZ, map_smul, map_smul, map_sum, map_sum, hW]
      refine congrArg (τ • ·) (Finset.sum_congr rfl fun b _ => ?_)
      simp only [map_mul, conjStar_mul, mul_assoc]
    have h2 := tr_eq_tr_of_reflect hN (q + 1) (a := a + 1) (by omega) Z hZmem W' hZW
    rw [← htrZ, ← h2, ← (T.sub (q + 1)).trace_condExp W, ← hW', T.tr_incl]

end IsTowerRep

open IsTowerRep in
/-- The reflection inside `P_{2c}`: the operators `φ x` and `φ (g x)` are exchanged by
`S ↦ J S⋆ J`. -/
theorem exists_reflectionMap {c : ℕ} {h : c ≤ 2 * c}
    {φ : T.obj (2 * c) →⋆ₐ[ℂ] (L2 (T.obj c) →L[ℂ] L2 (T.obj c))} (hφ : T.IsTowerRep h φ) :
    ∃ g : T.higherRelativeCommutant (Nat.zero_le (2 * c)) →ₗ[ℂ]
        T.higherRelativeCommutant (Nat.zero_le (2 * c)),
      ∀ x, φ (g x : T.obj (2 * c)) = conjStar (φ (x : T.obj (2 * c))) := by
  have hex : ∀ x : T.higherRelativeCommutant (Nat.zero_le (2 * c)),
      ∃ w : T.higherRelativeCommutant (Nat.zero_le (2 * c)),
        φ (w : T.obj (2 * c)) = conjStar (φ (x : T.obj (2 * c))) := fun x => by
    obtain ⟨w, hw, hw'⟩ := hφ.exists_reflect (Nat.zero_le (2 * c)) (Nat.zero_le (2 * c)) le_rfl
      le_rfl (by omega) (by omega) x.2
    rw [T.inclLE_self] at hw'
    exact ⟨⟨w, hw⟩, hw'⟩
  choose g hg using hex
  have hinj : Function.Injective φ := fun x y hxy => map_inclLE_injective φ le_rfl <| by
    simpa [T.inclLE_self] using hxy
  refine ⟨{ toFun := g, map_add' := fun x y => ?_, map_smul' := fun z x => ?_ }, hg⟩
  · refine Subtype.ext (hinj ?_)
    rw [hg, AddMemClass.coe_add, AddMemClass.coe_add, map_add, map_add, map_add, hg, hg]
  · refine Subtype.ext (hinj ?_)
    rw [hg, RingHom.id_apply, SetLike.val_smul, SetLike.val_smul, map_smul, map_smul, map_smul, hg]

/-- A linear map of `P_0′ ∩ P_n` as a map of the region of the union. -/
theorem exists_regionLinearMap (T : N.JonesTower) (n : ℕ)
    (g : T.higherRelativeCommutant (Nat.zero_le n) →ₗ[ℂ]
      T.higherRelativeCommutant (Nat.zero_le n)) :
    ∃ f : T.commutantRegion 0 n →ₗ[ℂ] T.Union,
      ∀ (x : T.commutantRegion 0 n) (X : T.higherRelativeCommutant (Nat.zero_le n)),
      T.toUnion n (X : T.obj n) = (x : T.Union) → f x = T.toUnion n (g X : T.obj n) := by
  let r : T.higherRelativeCommutant (Nat.zero_le n) →ₗ[ℂ] T.commutantRegion 0 n :=
    (((T.toUnion n).comp (T.higherRelativeCommutant (Nat.zero_le n)).subtype).codRestrict _
      fun X => (T.toUnion_mem_commutantRegion_iff _).2 X.2).toAlgHom.toLinearMap
  have hr : Function.Bijective r := by
    refine ⟨fun X Y h => Subtype.ext (T.toUnion_injective n (congrArg Subtype.val h)), fun x => ?_⟩
    obtain ⟨X, hX, hXx⟩ := (T.mem_commutantRegion (Nat.zero_le n)).1 x.2
    exact ⟨⟨X, hX⟩, Subtype.ext hXx⟩
  refine ⟨((T.toUnion n).comp (T.higherRelativeCommutant _).subtype).toAlgHom.toLinearMap ∘ₗ g ∘ₗ
    (LinearEquiv.ofBijective r hr).symm.toLinearMap, fun x X hx => ?_⟩
  have hX : (LinearEquiv.ofBijective r hr).symm x = X :=
    (LinearEquiv.symm_apply_eq _).2 (Subtype.ext hx.symm)
  exact congrArg (fun Z => T.toUnion n (g Z : T.obj n)) hX

/-- The reflection of `P_0′ ∩ P_{2c}` of an extremal subfactor, with its properties. -/
theorem exists_reflection (T : N.JonesTower) (hN : N.IsExtremal) (c : ℕ) :
    ∃ g : T.higherRelativeCommutant (Nat.zero_le (2 * c)) →ₗ[ℂ]
        T.higherRelativeCommutant (Nat.zero_le (2 * c)),
      (∀ x, g (g x) = x) ∧ g 1 = 1 ∧ (∀ x y, g (x * y) = g y * g x) ∧
      (∀ x, g (star x) = star (g x)) ∧ (∀ x, tr (g x : T.obj (2 * c)) = tr (x : T.obj (2 * c))) ∧
      (∀ a b (hab : a ≤ b) (hb : b ≤ 2 * c) (x : T.higherRelativeCommutant (Nat.zero_le (2 * c)))
        (Y : T.obj b), Y ∈ T.higherRelativeCommutant hab → (x : T.obj (2 * c)) = T.inclLE hb Y →
          ∃ V ∈ T.higherRelativeCommutant (show 2 * c - b ≤ 2 * c - a by omega),
            (g x : T.obj (2 * c)) = T.inclLE (show 2 * c - a ≤ 2 * c by omega) V) ∧
      ∀ k k' (hk : k + 2 ≤ 2 * c) (hk' : k' + 2 ≤ 2 * c), k + k' + 2 = 2 * c →
        ∀ x : T.higherRelativeCommutant (Nat.zero_le (2 * c)),
          (x : T.obj (2 * c)) = T.projIn hk → (g x : T.obj (2 * c)) = T.projIn hk' := by
  obtain ⟨φ, hφ⟩ := T.exists_isTowerRep (show c ≤ 2 * c by omega) le_rfl
  obtain ⟨g, hg⟩ := exists_reflectionMap hφ
  have hinj : Function.Injective φ := fun x y hxy => map_inclLE_injective φ le_rfl <| by
    simpa [T.inclLE_self] using hxy
  have hg_eq : ∀ {x : T.higherRelativeCommutant (Nat.zero_le (2 * c))} {Z : T.obj (2 * c)},
      φ Z = conjStar (φ (x : T.obj (2 * c))) → (g x : T.obj (2 * c)) = Z :=
    fun h => hinj ((hg _).trans h.symm)
  refine ⟨g, fun x => Subtype.ext (hg_eq (by rw [hg, conjStar_conjStar])),
    Subtype.ext (hg_eq (by rw [OneMemClass.coe_one, map_one, conjStar_one])),
    fun x y => Subtype.ext (hg_eq (by
      rw [MulMemClass.coe_mul, MulMemClass.coe_mul, map_mul, map_mul, hg, hg, conjStar_mul])),
    fun x => Subtype.ext (hg_eq (by
      rw [StarMemClass.coe_star, StarMemClass.coe_star, map_star, map_star, hg, conjStar_star])),
    fun x => hφ.tr_eq_tr_of_reflect hN (2 * c) (a := 0) (by omega) _ x.2 _
      (by rw [T.inclLE_self]; exact hg x),
    fun a b hab hb x Y hY hx => ?_, fun k k' hk hk' hkk' x hx => hg_eq ?_⟩
  · obtain ⟨V, hV, hV'⟩ := hφ.exists_reflect hab (show 2 * c - b ≤ 2 * c - a by omega) hb
      (show 2 * c - a ≤ 2 * c by omega) (by omega) (by omega) hY
    exact ⟨V, hV, hg_eq (by rw [hV', hx])⟩
  · rw [hx]
    exact (hφ.reflect_proj hk hk' hkk').symm

/-- A map of the regions given by a reflection carries each region onto its mirror image. -/
theorem image_commutantRegion_eq (T : N.JonesTower) {c : ℕ}
    {g : T.higherRelativeCommutant (Nat.zero_le (2 * c)) →ₗ[ℂ]
      T.higherRelativeCommutant (Nat.zero_le (2 * c))}
    (hgg : ∀ x, g (g x) = x)
    (hregion : ∀ a b (hab : a ≤ b) (hb : b ≤ 2 * c)
      (x : T.higherRelativeCommutant (Nat.zero_le (2 * c))) (Y : T.obj b),
      Y ∈ T.higherRelativeCommutant hab → (x : T.obj (2 * c)) = T.inclLE hb Y →
        ∃ V ∈ T.higherRelativeCommutant (show 2 * c - b ≤ 2 * c - a by omega),
          (g x : T.obj (2 * c)) = T.inclLE (show 2 * c - a ≤ 2 * c by omega) V)
    {f : T.commutantRegion 0 (2 * c) →ₗ[ℂ] T.Union}
    (hf : ∀ (x : T.commutantRegion 0 (2 * c))
      (X : T.higherRelativeCommutant (Nat.zero_le (2 * c))),
      T.toUnion (2 * c) (X : T.obj (2 * c)) = (x : T.Union) →
        f x = T.toUnion (2 * c) (g X : T.obj (2 * c)))
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ 2 * c) :
    f '' {x | (x : T.Union) ∈ T.commutantRegion a b} =
      (T.commutantRegion (2 * c - b) (2 * c - a) : Set T.Union) := by
  have hex : ∀ x : T.commutantRegion 0 (2 * c),
      ∃ X : T.higherRelativeCommutant (Nat.zero_le (2 * c)),
        T.toUnion (2 * c) (X : T.obj (2 * c)) = (x : T.Union) := fun x => by
    obtain ⟨X, hX, hXx⟩ := (T.mem_commutantRegion (Nat.zero_le _)).1 x.2
    exact ⟨⟨X, hX⟩, hXx⟩
  choose X hX using hex
  refine Set.Subset.antisymm (Set.image_subset_iff.2 fun x hx => ?_) fun y hy => ?_
  · obtain ⟨Y, hY, hYx⟩ := (T.mem_commutantRegion hab).1 hx
    obtain ⟨V, hV, hV'⟩ := hregion a b hab hb (X x) Y hY
      (T.toUnion_injective _ ((hX x).trans (hYx.symm.trans (T.toUnion_inclLE hb Y).symm)))
    rw [Set.mem_preimage, hf x (X x) (hX x), hV', T.toUnion_inclLE]
    exact (T.mem_commutantRegion _).2 ⟨V, hV, rfl⟩
  · have hle : 2 * c - a ≤ 2 * c := Nat.sub_le _ _
    have hy0 : y ∈ T.commutantRegion 0 (2 * c) := T.commutantRegion_mono (Nat.zero_le _) hle hy
    obtain ⟨Y, hY, hYy⟩ := (T.mem_commutantRegion (by omega)).1 hy
    obtain ⟨V, hV, hV'⟩ := hregion _ _ (by omega) hle (X ⟨y, hy0⟩) Y hY
      (T.toUnion_injective _ ((hX _).trans (hYy.symm.trans (T.toUnion_inclLE hle Y).symm)))
    have hmem : T.toUnion (2 * c) (g (X ⟨y, hy0⟩) : T.obj (2 * c)) ∈ T.commutantRegion a b := by
      have h1 := (T.mem_commutantRegion _).2 ⟨V, hV, rfl⟩
      rw [← T.toUnion_inclLE (Nat.sub_le _ _), ← hV'] at h1
      rwa [show 2 * c - (2 * c - a) = a by omega, show 2 * c - (2 * c - b) = b by omega] at h1
    refine ⟨⟨_, T.commutantRegion_mono (Nat.zero_le _) hb hmem⟩, hmem, ?_⟩
    rw [hf _ (g (X ⟨y, hy0⟩)) rfl, hgg]
    exact hX ⟨y, hy0⟩

/-- **Reflection of a Jones tower.** For an extremal subfactor of finite index, `P_0′ ∩ P_{2c}`
has a trace preserving anti-automorphism carrying `P_a′ ∩ P_b` onto `P_{2c-b}′ ∩ P_{2c-a}` and
each Jones projection to its mirror image. -/
theorem exists_regionReflection (T : N.JonesTower) (hN : N.IsExtremal) (c : ℕ) :
    ∃ f : T.commutantRegion 0 (2 * c) →ₗ[ℂ] T.Union, Function.Injective f ∧ f 1 = 1 ∧
      (∀ x y, f (x * y) = f y * f x) ∧ (∀ x, f (star x) = star (f x)) ∧
      (∀ x, T.unionTr (f x) = T.unionTr x) ∧
      (∀ a b, a ≤ b → b ≤ 2 * c → f '' {x | (x : T.Union) ∈ T.commutantRegion a b} =
        (T.commutantRegion (2 * c - b) (2 * c - a) : Set T.Union)) ∧
      ∀ k k' (x : T.commutantRegion 0 (2 * c)), k + k' + 2 = 2 * c →
        (x : T.Union) = T.toUnion (k + 2) (T.proj k) →
          f x = T.toUnion (k' + 2) (T.proj k') := by
  obtain ⟨g, hgg, hone, hmul, hstar, htr, hregion, hproj⟩ := T.exists_reflection hN c
  obtain ⟨f, hf⟩ := T.exists_regionLinearMap (2 * c) g
  have hex : ∀ x : T.commutantRegion 0 (2 * c),
      ∃ X : T.higherRelativeCommutant (Nat.zero_le (2 * c)),
        T.toUnion (2 * c) (X : T.obj (2 * c)) = (x : T.Union) := fun x => by
    obtain ⟨X, hX, hXx⟩ := (T.mem_commutantRegion (Nat.zero_le _)).1 x.2
    exact ⟨⟨X, hX⟩, hXx⟩
  choose X hX using hex
  refine ⟨f, fun x y hxy => ?_,
    (hf 1 1 (map_one (T.toUnion _))).trans
      ((congrArg (fun Z => T.toUnion (2 * c) (Subtype.val Z)) hone).trans (map_one (T.toUnion _))),
    fun x y => ?_, fun x => ?_, fun x => ?_, fun a b hab hb => ?_, fun k k' x hk hx => ?_⟩
  · rw [hf x (X x) (hX x), hf y (X y) (hX y)] at hxy
    have hXY : g (X x) = g (X y) := Subtype.ext (T.toUnion_injective _ hxy)
    have hXY' : X x = X y := (hgg _).symm.trans ((congrArg g hXY).trans (hgg _))
    exact Subtype.ext ((hX x).symm.trans
      ((congrArg (fun Z => T.toUnion (2 * c) (Subtype.val Z)) hXY').trans (hX y)))
  · rw [hf x (X x) (hX x), hf y (X y) (hX y), hf (x * y) (X x * X y)
      ((map_mul (T.toUnion _) _ _).trans (congrArg₂ (· * ·) (hX x) (hX y))), hmul]
    exact map_mul (T.toUnion _) _ _
  · rw [hf x (X x) (hX x), hf (star x) (star (X x))
      ((map_star (T.toUnion _) _).trans (congrArg star (hX x))), hstar]
    exact map_star (T.toUnion _) _
  · rw [hf x (X x) (hX x), ← hX x, T.unionTr_toUnion, T.unionTr_toUnion]
    exact htr _
  · exact T.image_commutantRegion_eq hgg hregion hf hab hb
  · have hk2 : k + 2 ≤ 2 * c := by omega
    have hk2' : k' + 2 ≤ 2 * c := by omega
    rw [hf x (X x) (hX x), hproj k k' hk2 hk2' hk (X x)
      (T.toUnion_injective _ ((hX x).trans (hx.trans (T.toUnion_inclLE hk2 _).symm)))]
    exact T.toUnion_inclLE hk2' _

end JonesTower

end Subfactor

end Canon

end
