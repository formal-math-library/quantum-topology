import Canon.RepresentationTheory.QuantumGroup.SlTwo.RootOfUnity

noncomputable section

namespace QuantumSl2

variable {k : Type*} [Field k]

open HalfLetter

/-- For `q² ≠ 1` the image of the Casimir `C` in `u_q sl₂` commutes with every element (ours: the
source asserts that the `B_n` are bilateral ideals and does not name the Casimir there).
See more: karuo-korinman-semi-weight, p. 29-30, unnumbered (paragraph after Lemma 4.19).
Catalogue: qt-con-bilateral-ideal-decomposition-of-u-q-sl2-into-blocks-b-n. -/
theorem toSmall_casimir_central (q : kˣ) (hq : (q : k) ^ 2 ≠ 1) (N : ℕ) (a : SmallUq q N) :
    Commute (UqTilde.toSmall q N (UqTilde.casimir q)) a := by
  have hgen : ∀ g : HalfLetter, Commute (UqTilde.casimir q) (UqTilde.gen q g) := by
    intro g
    have rel {x y} (r : HalfRel q x y) := RingQuot.mkAlgHom_rel k r
    have q0 : (q : k) ≠ 0 := Units.ne_zero q
    have d0 : (q : k) - (q : k)⁻¹ ≠ 0 := by
      rw [sub_ne_zero]
      intro h0
      apply hq
      rw [pow_two]
      nth_rewrite 2 [h0]
      exact mul_inv_cancel₀ q0
    have h1 : UqTilde.gen q kHalf * UqTilde.gen q kHalfInv = 1 := by
      have r := rel .kHalf_mul_inv; simp only [map_mul, map_one] at r; exact r
    have h2 : UqTilde.gen q kHalfInv * UqTilde.gen q kHalf = 1 := by
      have r := rel .inv_mul_kHalf; simp only [map_mul, map_one] at r; exact r
    have hE : UqTilde.gen q E * UqTilde.gen q kHalf =
        ((q : k)⁻¹) • (UqTilde.gen q kHalf * UqTilde.gen q E) := by
      have r := rel .E_kHalf
      simp only [map_mul, map_smul, Units.val_inv_eq_inv_val] at r; exact r
    have hF : UqTilde.gen q F * UqTilde.gen q kHalf =
        (q : k) • (UqTilde.gen q kHalf * UqTilde.gen q F) := by
      have r := rel .F_kHalf; simp only [map_mul, map_smul] at r; exact r
    have hEF : ((q : k) - (q : k)⁻¹) • (UqTilde.gen q E * UqTilde.gen q F -
        UqTilde.gen q F * UqTilde.gen q E) =
        UqTilde.gen q kHalf ^ 2 - UqTilde.gen q kHalfInv ^ 2 := by
      have r := rel .E_F
      simp only [map_smul, map_sub, map_mul, map_pow, Units.val_inv_eq_inv_val] at r; exact r
    have conj : ∀ (s : k), s ≠ 0 → ∀ x : UqTilde q,
        x * UqTilde.gen q kHalf = s • (UqTilde.gen q kHalf * x) →
        UqTilde.gen q kHalf * x = s⁻¹ • (x * UqTilde.gen q kHalf) ∧
        UqTilde.gen q kHalfInv * x = s • (x * UqTilde.gen q kHalfInv) ∧
        UqTilde.gen q kHalf ^ 2 * x = (s⁻¹ * s⁻¹) • (x * UqTilde.gen q kHalf ^ 2) ∧
        UqTilde.gen q kHalfInv ^ 2 * x = (s * s) • (x * UqTilde.gen q kHalfInv ^ 2) := by
      intro s hs x hx
      have a : UqTilde.gen q kHalf * x = s⁻¹ • (x * UqTilde.gen q kHalf) := by
        rw [hx, smul_smul, inv_mul_cancel₀ hs, one_smul]
      have b : UqTilde.gen q kHalfInv * x = s • (x * UqTilde.gen q kHalfInv) := by
        calc UqTilde.gen q kHalfInv * x
            = UqTilde.gen q kHalfInv * (x * UqTilde.gen q kHalf) * UqTilde.gen q kHalfInv := by
              rw [mul_assoc, mul_assoc, h1, mul_one]
          _ = s • (x * UqTilde.gen q kHalfInv) := by
              rw [hx, mul_smul_comm, smul_mul_assoc, ← mul_assoc, h2, one_mul]
      refine ⟨a, b, ?_, ?_⟩
      · rw [pow_two, mul_assoc, a, mul_smul_comm, ← mul_assoc, a, smul_mul_assoc, smul_smul,
          mul_assoc]
      · rw [pow_two, mul_assoc, b, mul_smul_comm, ← mul_assoc, b, smul_mul_assoc, smul_smul,
          mul_assoc]
    obtain ⟨aE, bE, cE, dE⟩ := conj _ (inv_ne_zero q0) _ hE
    obtain ⟨aF, bF, cF, dF⟩ := conj _ q0 _ hF
    have hFE : UqTilde.casimir q = UqTilde.gen q F * UqTilde.gen q E +
        (((q : k) - (q : k)⁻¹) ^ 2)⁻¹ • ((q : k) • UqTilde.gen q kHalf ^ 2 +
          (q : k)⁻¹ • UqTilde.gen q kHalfInv ^ 2) := by
      have hEF' : UqTilde.gen q E * UqTilde.gen q F = UqTilde.gen q F * UqTilde.gen q E +
          ((q : k) - (q : k)⁻¹)⁻¹ • (UqTilde.gen q kHalf ^ 2 - UqTilde.gen q kHalfInv ^ 2) := by
        rw [← hEF, smul_smul, inv_mul_cancel₀ d0, one_smul]; abel
      rw [UqTilde.casimir, Units.val_inv_eq_inv_val, hEF']
      have e : ((q : k) - (q : k)⁻¹)⁻¹ =
          (((q : k) - (q : k)⁻¹) ^ 2)⁻¹ * ((q : k) - (q : k)⁻¹) := by
        field_simp
      rw [e, ← smul_smul, add_assoc, ← smul_add]
      congr 2
      module
    have hEFc : UqTilde.casimir q = UqTilde.gen q E * UqTilde.gen q F +
        (((q : k) - (q : k)⁻¹) ^ 2)⁻¹ • ((q : k)⁻¹ • UqTilde.gen q kHalf ^ 2 +
          (q : k) • UqTilde.gen q kHalfInv ^ 2) := by
      rw [UqTilde.casimir, Units.val_inv_eq_inv_val]
    have hk : UqTilde.casimir q * UqTilde.gen q kHalf =
        UqTilde.gen q kHalf * UqTilde.casimir q := by
      have c1 : UqTilde.gen q kHalf ^ 2 * UqTilde.gen q kHalf =
          UqTilde.gen q kHalf * UqTilde.gen q kHalf ^ 2 := by
        rw [pow_two, mul_assoc]
      have c2 : UqTilde.gen q kHalfInv ^ 2 * UqTilde.gen q kHalf =
          UqTilde.gen q kHalf * UqTilde.gen q kHalfInv ^ 2 := by
        rw [pow_two, mul_assoc, h2, mul_one, ← mul_assoc, h1, one_mul]
      have c3 : UqTilde.gen q E * (UqTilde.gen q F * UqTilde.gen q kHalf) =
          UqTilde.gen q kHalf * (UqTilde.gen q E * UqTilde.gen q F) := by
        rw [← mul_assoc (UqTilde.gen q kHalf), aE, smul_mul_assoc, mul_assoc, aF, mul_smul_comm,
          smul_smul, inv_inv, mul_inv_cancel₀ q0, one_smul]
      rw [hEFc]
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_assoc, c1, c2, c3]
    cases g
    · show _ * _ = _ * _
      conv_lhs => rw [hEFc]
      conv_rhs => rw [hFE]
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, cE, dE, mul_assoc,
        smul_smul]
      match_scalars <;> field_simp
    · show _ * _ = _ * _
      conv_lhs => rw [hFE]
      conv_rhs => rw [hEFc]
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, cF, dF, mul_assoc,
        smul_smul]
      match_scalars <;> field_simp
    · exact hk
    · show _ * _ = _ * _
      calc UqTilde.casimir q * UqTilde.gen q kHalfInv
          = UqTilde.gen q kHalfInv * (UqTilde.gen q kHalf * UqTilde.casimir q) *
              UqTilde.gen q kHalfInv := by rw [← mul_assoc, h2, one_mul]
        _ = UqTilde.gen q kHalfInv * UqTilde.casimir q := by
              rw [← hk, mul_assoc, mul_assoc, h1, mul_one]
  have hC : ∀ y : UqTilde q, Commute (UqTilde.casimir q) y := by
    intro y
    obtain ⟨z, rfl⟩ := RingQuot.mkAlgHom_surjective k (HalfRel q) y
    induction z using FreeAlgebra.induction with
    | grade0 r => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_right _ _
    | grade1 g => exact hgen g
    | mul u v hu hv => rw [map_mul]; exact hu.mul_right hv
    | add u v hu hv => rw [map_add]; exact hu.add_right hv
  obtain ⟨z, rfl⟩ := RingQuot.mkAlgHom_surjective k (SmallRel q N) a
  have hz : RingQuot.mkAlgHom k (SmallRel q N) z =
      UqTilde.toSmall q N (RingQuot.mkAlgHom k (HalfRel q) z) := by
    rw [UqTilde.toSmall, RingQuot.liftAlgHom_mkAlgHom_apply]
  rw [hz]
  exact (hC _).map _

/-- `block q N n` is closed under right multiplication, for every `q`, `N`, `n`.
See more: karuo-korinman-semi-weight, p. 29-30, unnumbered (paragraph after Lemma 4.19).
Catalogue: qt-con-bilateral-ideal-decomposition-of-u-q-sl2-into-blocks-b-n. -/
theorem block_mul_right_mem (q : kˣ) (N n : ℕ) (x a : SmallUq q N) (hx : x ∈ block q N n) :
    x * a ∈ block q N n := by
  have e : LinearMap.mulLeft k (UqTilde.toSmall q N (UqTilde.casimir q)) -
      casimirEigenvalue q n • (1 : Module.End k (SmallUq q N)) =
      LinearMap.mulLeft k (UqTilde.toSmall q N (UqTilde.casimir q) -
        algebraMap k _ (casimirEigenvalue q n)) := by
    ext y
    simp only [LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.smul_apply,
      Module.End.one_apply, sub_mul]
    rw [Algebra.smul_def]
  obtain ⟨m, hm⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 hx
  refine (Module.End.mem_maxGenEigenspace _ _ _).2 ⟨m, ?_⟩
  rw [e, LinearMap.pow_mulLeft, LinearMap.mulLeft_apply] at hm ⊢
  rw [← mul_assoc, hm, zero_mul]

/-- `block q N n` is closed under left multiplication when the image of `C` is central.
See more: karuo-korinman-semi-weight, p. 29-30, unnumbered (paragraph after Lemma 4.19).
Catalogue: qt-con-bilateral-ideal-decomposition-of-u-q-sl2-into-blocks-b-n. -/
theorem block_mul_left_mem (q : kˣ) (N n : ℕ)
    (hc : ∀ a : SmallUq q N, Commute (UqTilde.toSmall q N (UqTilde.casimir q)) a)
    (x a : SmallUq q N) (hx : x ∈ block q N n) : a * x ∈ block q N n := by
  have e : LinearMap.mulLeft k (UqTilde.toSmall q N (UqTilde.casimir q)) -
      casimirEigenvalue q n • (1 : Module.End k (SmallUq q N)) =
      LinearMap.mulLeft k (UqTilde.toSmall q N (UqTilde.casimir q) -
        algebraMap k _ (casimirEigenvalue q n)) := by
    ext y
    simp only [LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.smul_apply,
      Module.End.one_apply, sub_mul]
    rw [Algebra.smul_def]
  obtain ⟨m, hm⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 hx
  refine (Module.End.mem_maxGenEigenspace _ _ _).2 ⟨m, ?_⟩
  rw [e, LinearMap.pow_mulLeft, LinearMap.mulLeft_apply] at hm ⊢
  rw [← mul_assoc, (((hc a).sub_left (Algebra.commute_algebraMap_left _ a)).pow_left m).eq,
    mul_assoc, hm, mul_zero]

/-- The block `B_n` of `u_q sl₂` as a bilateral ideal, for `q² ≠ 1`: its carrier is `block q N n`,
the generalized eigenspace of left multiplication by the Casimir `C` for `casimirEigenvalue q n`;
it is two-sided because the image of `C` in `u_q sl₂` is central (`toSmall_casimir_central`).
A characterisation, not the printed `B_n := (⊕ P_n(h)) ⊕ (⊕ P_n̄(h'))`. Not claimed: agreement
with that sum, nor `u_q sl₂ = B_{N-1} ⊕ ⊕_{n ≤ (N-3)/2} B_n`. Off the printed range
(`0 ≤ n ≤ (N - 3)/2` and `n = N - 1`) the index repeats as for `block`; `q² = 1` is excluded.
See more: karuo-korinman-semi-weight, p. 29-30, unnumbered (paragraph after Lemma 4.19).
Catalogue: qt-con-bilateral-ideal-decomposition-of-u-q-sl2-into-blocks-b-n. -/
def blockTwoSided (q : kˣ) (hq : (q : k) ^ 2 ≠ 1) (N n : ℕ) : TwoSidedIdeal (SmallUq q N) :=
  TwoSidedIdeal.mk' (block q N n) (block q N n).zero_mem (block q N n).add_mem
    (block q N n).neg_mem (block_mul_left_mem q N n (toSmall_casimir_central q hq N) _ _)
    (block_mul_right_mem q N n _ _)

end QuantumSl2

end
