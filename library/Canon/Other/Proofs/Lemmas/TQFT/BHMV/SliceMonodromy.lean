import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.FullTwist
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.JonesWenzl
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.LoopValue
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.StableIdempotent
import Canon.Other.Proofs.Lemmas.Skein.Threading.TwistPolynomial
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SliceModel

/-!
# The monodromy of the handle with a bundle

An operator has the sectors of a bunch of legs if on a vector of petals followed by what comes
through a clasp of `c` strands in the bunch it is the eigenvalue of a loop round `c` strands; the
operator of a curve round a bunch has them. A polynomial that takes the twists as values at these
eigenvalues then acts on the vectors of a coloured point as the full twist of the bunch. Hence the
twist of a bunch from the handle on times the opposite twist of the same bunch without the handle
is, up to the twist of the colour of the handle, the monodromy of the handle with the bundle.

## Main definitions

* `Canon.BHMVPlanar.HasBunchSectors`

## Main results

* `Canon.BHMVPlanar.aeval_sliceVector`
* `Canon.BHMVPlanar.monodromy_sliceVector`, `Canon.BHMVPlanar.monodromy_mul_monodromy`
-/

noncomputable section

open CategoryTheory Polynomial
open Canon.PlanarMatching (petalSize)
open Canon.StrandShift (rowOffset)
open scoped Manifold ContDiff

namespace Canon

namespace TL

variable {K : Type*} [Field K] {δ : K}

/-- An element built from cups and caps is the stable tangle of a morphism. -/
theorem exists_stableOf_of_isTurn {c d : ℕ} {f f' : StableTangle δ}
    (h : (stableStrands δ).IsTurn c d f f') :
    ∃ F : TLCat.of δ c ⟶ TLCat.of δ d, stableOf F = f := by
  induction h with
  | id c => exact ⟨_, stableOf_id c⟩
  | @cup c k hk =>
    refine ⟨padRight (c - k) (n := k + 0) (m := k + (1 + 1)) (by omega) (by omega)
      (tensorHom δ (𝟙 (TLCat.of δ k)) (diagram δ (PlanarMatching.nestedCup 1))), ?_⟩
    rw [stableOf_padRight]
    exact (sh_stableOf k _).symm
  | @cap c k hk =>
    refine ⟨padRight (c - k) (n := k + (1 + 1)) (m := k + 0) (by omega) (by omega)
      (tensorHom δ (𝟙 (TLCat.of δ k)) (diagram δ (PlanarMatching.nestedCap 1))), ?_⟩
    rw [stableOf_padRight]
    exact (sh_stableOf k _).symm
  | comp _ _ hf hg =>
    obtain ⟨F, hF⟩ := hf
    obtain ⟨G, hG⟩ := hg
    exact ⟨F ≫ G, by rw [← stableOf_mul, hF, hG]⟩
  | add _ _ hf hg =>
    obtain ⟨F, hF⟩ := hf
    obtain ⟨G, hG⟩ := hg
    exact ⟨F + G, by rw [map_add, hF, hG]⟩
  | smul a _ hf =>
    obtain ⟨F, hF⟩ := hf
    exact ⟨a • F, by rw [map_smul, hF]⟩

/-- A morphism of a bunch of strands on top of a stable tangle composes with its morphism. -/
theorem stableClose_sh_stableOf_mul (hδ : δ ≠ 0) {N k n m : ℕ} (h : N = k + n + m)
    (f : TLCat.of δ n ⟶ TLCat.of δ n) (z : StableTangle δ) :
    stableClose hδ N ((stableStrands δ).sh k (stableOf f) * z) =
      stableClose hδ N z ≫ eqToHom (of_congr h) ≫
        tensorHom δ (tensorHom δ (𝟙 (TLCat.of δ k)) f) (𝟙 (TLCat.of δ m)) ≫
          eqToHom (of_congr h.symm) := by
  rw [sh_stableOf, ← stableOf_padRight (k := m) h.symm h.symm, stableClose_stableOf_mul,
    padRight_apply]
  rfl

end TL

namespace BHMVPlanar

open Skein (twistPolynomial eval_twistPolynomial aeval_eq_zero_of_eval_loopEigen)
open Skein.Encircling (loopEigen)
open Skein.Slide (twistValue)

variable {K : Type*} [Field K] {A : Kˣ} {g : ℕ}

/-- The operator has the sectors of the bunch of `n` legs after the first `k` in the rows of the
petals `a`: on what comes through a clasp of `c` strands in the bunch, the eigenvalue of a loop
round `c` strands. -/
def HasBunchSectors (δ : K) (T : Module.End K (bhmvStateSpace K A [g])) (a : Fin g → ℕ)
    (k n : ℕ) : Prop :=
  ∀ (c m : ℕ) (h : petalSize a = k + n + m) (P : TemperleyLieb δ c), TL.IsInternalClasp P →
    ∀ (y : TLCat.of δ 0 ⟶ TLCat.of δ (petalSize a)) (G : TLCat.of δ n ⟶ TLCat.of δ c)
      (e : TLCat.of δ c ⟶ TLCat.of δ n),
      T (Submodule.mkQ _ (petalVector A δ a (y ≫ eqToHom (TL.of_congr h) ≫
          TL.tensorHom δ (TL.tensorHom δ (𝟙 (TLCat.of δ k)) (G ≫ P.asHom ≫ e))
            (𝟙 (TLCat.of δ m)) ≫ eqToHom (TL.of_congr h.symm)))) =
        loopEigen A c • Submodule.mkQ _ (petalVector A δ a (y ≫ eqToHom (TL.of_congr h) ≫
          TL.tensorHom δ (TL.tensorHom δ (𝟙 (TLCat.of δ k)) (G ≫ P.asHom ≫ e))
            (𝟙 (TLCat.of δ m)) ≫ eqToHom (TL.of_congr h.symm)))

variable {δ : K} {r j : ℕ}

/-- The loops round as many strands have the same value for the opposite parameter. -/
theorem loopEigen_inv (A : Kˣ) (c : ℕ) : loopEigen A⁻¹ c = loopEigen A c := by
  rw [loopEigen, loopEigen, inv_inv]
  ring

variable (hA : IsPrimitiveRoot A (4 * r)) (hr : 2 ≤ r)
include hA hr

/-- The quantum integers below the order do not vanish. -/
theorem qInt_sq_ne_zero {d : ℕ} (h0 : 0 < d) (hd : d < r) : qInt (A ^ 2) d ≠ 0 := by
  refine qInt_ne_zero_of_isPrimitiveRoot_sq (m := r) ?_ h0 hd
  rw [Units.val_pow_eq_pow_val, ← pow_mul]
  exact (IsPrimitiveRoot.coe_units_iff.2 hA).pow (by omega) (by ring)

variable (hδ : δ = -qInt (A ^ 2) 2) (hδ0 : δ ≠ 0)
  (hkill : ∀ (a : Fin g → ℕ) (k : ℕ) (x y : TL.StableTangle δ), sliceVector A hδ0 j a
    (x * (TL.stableStrands δ).sh k ((TL.stableStrands δ).projection (A ^ 2) (r - 1)) * y) = 0)
include hδ hkill

/-- **A bunch twisted.** On the vectors of a coloured point a polynomial with the twists of `B` as
values at the eigenvalues of loops, in an operator with the sectors of a bunch beginning at the
handle or behind it, is the full twist of the bunch. -/
theorem aeval_sliceVector {B : Kˣ} (hB : B = A ∨ B = A⁻¹) {Q : K[X]}
    (hQ : ∀ c < r - 1, Q.eval (loopEigen A c) = (-1) ^ c * (B : K) ^ (c ^ 2 + 2 * c))
    (hjr : j < r) {T : Module.End K (bhmvStateSpace K A [g + 1])} {a : Fin g → ℕ} {k n : ℕ}
    (hkn : k + n ≤ petalSize (Fin.cons (j / 2) a)) (hk : k = 0 ∧ j ≤ n ∨ j ≤ k)
    (hT : HasBunchSectors δ T (Fin.cons (j / 2) a) k n) (x : TL.StableTangle δ) :
    aeval T Q (sliceVector A hδ0 j a x) = sliceVector A hδ0 j a
      ((TL.stableStrands δ).sh k ((TL.stableStrands δ).fullTwist B n) * x) := by
  set S := TL.stableStrands δ
  obtain ⟨m, hm⟩ := Nat.le.dest hkn
  have hq : ∀ d : ℕ, 0 < d → d < r → qInt (A ^ 2) d ≠ 0 := fun d => qInt_sq_ne_zero hA hr
  have hδB : δ = -qInt (B ^ 2) 2 := by
    rcases hB with rfl | rfl
    · exact hδ
    · rwa [StrandShift.qInt_inv_sq_two]
  have hqeq : ∀ d : ℕ, qInt (B ^ 2) d = qInt (A ^ 2) d := fun d => by
    rcases hB with rfl | rfl
    · rfl
    · rw [inv_pow, qInt_inv]
  have hqB : ∀ d : ℕ, 0 < d → d < r → qInt (B ^ 2) d ≠ 0 := fun d => hqeq d ▸ hq d
  have hproj : ∀ l, S.projection (B ^ 2) l = S.projection (A ^ 2) l := fun l => by
    induction l with
    | zero => rfl
    | succ l ih => rw [StrandShift.projection_succ', StrandShift.projection_succ', ih, hqeq, hqeq]
  let W : TL.StableTangle δ →ₗ[K] bhmvStateSpace K A [g + 1] := (sliceVector A hδ0 j a).comp
    ((LinearMap.mulRight K x).comp (S.sh k).toLinearMap)
  have hW : ∀ z, W z = sliceVector A hδ0 j a (S.sh k z * x) := fun z => rfl
  have key := S.aeval_apply_eq_fullTwist hδB hqB (show r - 1 < r by omega) n W T (loopEigen A) Q hQ
    (fun y y' => by
      rw [hW, hproj, map_mul (S.sh k), map_mul (S.sh k), mul_assoc _ (S.sh k y') x]
      exact hkill a k _ _) ?_
  · simpa [hW] using key
  intro c hc f f' h h' hf hh
  have hcr : c < r := by omega
  obtain ⟨f₂, f₂', hf₂, w, hw⟩ : ∃ f₂ f₂', S.IsTurn c n f₂ f₂' ∧
      ∃ w, ∀ z, S.projection (A ^ 2) j * (S.sh k (f * z) * x) = S.sh k (f₂ * z) * w := by
    rcases hk with ⟨rfl, hjn⟩ | hjk
    · have hPj : S.IsTurn n n (S.projection (A ^ 2) j)
          (S.sh (n - j) (S.projection (A ^ 2) j)) := by
        have h := (StrandShift.isTurn_projection (S := S) hδ hq hjr).pad 0 (n - j)
        rwa [StrandShift.sh_zero, show 0 + j + (n - j) = n by omega] at h
      exact ⟨_, _, hf.comp hPj, x, fun z => by simp only [StrandShift.sh_zero, mul_assoc]⟩
    · exact ⟨_, _, hf, S.projection (A ^ 2) j * x, fun z => by
        rw [← mul_assoc, S.projection_comm (A ^ 2) _ hjk, mul_assoc]⟩
  obtain ⟨F, hF⟩ := TL.exists_stableOf_of_isTurn hf₂
  obtain ⟨H, hH⟩ := TL.exists_stableOf_of_isTurn hh
  have hunit : ∀ l, 1 ≤ l → l < c → IsUnit ((Chebyshev.S K (l : ℕ)).eval δ) := fun l _ hl => by
    have h2 : δ = -(((A ^ 2 : Kˣ) : K) + (((A ^ 2 : Kˣ)⁻¹ : Kˣ) : K)) := by
      rw [hδ]; simp [qInt, qNat, Finset.sum_range_succ]
    rw [h2, chebyshevS_eval_neg_eq_qInt]
    exact (mul_ne_zero (pow_ne_zero _ (by norm_num)) (hq (l + 1) l.succ_pos (by omega))).isUnit
  have hP : TL.IsInternalClasp (TL.jonesWenzl δ c) :=
    (TL.isJonesWenzl_jonesWenzl hunit).isInternalClasp
  have hv : W (f * S.projection (B ^ 2) c * h) = Submodule.mkQ _ (petalVector A δ
      (Fin.cons (j / 2) a) (TL.stableClose hδ0 _ w ≫ eqToHom (TL.of_congr hm.symm) ≫
        TL.tensorHom δ (TL.tensorHom δ (𝟙 (TLCat.of δ k))
          (H ≫ (TL.jonesWenzl δ c).asHom ≫ F)) (𝟙 (TLCat.of δ m)) ≫
        eqToHom (TL.of_congr hm))) := by
    rw [hW, sliceVector_apply, mul_assoc f, hw, hproj, TL.projection_stableStrands (A ^ 2) hδ,
      ← hF, ← hH, TL.stableOf_mul, TL.stableOf_mul, Category.assoc,
      TL.stableClose_sh_stableOf_mul hδ0 hm.symm]
  rw [hv]
  exact hT c m hm.symm _ hP _ H F

variable (hjr : j < r - 1) {a : Fin g → ℕ} {n : ℕ}
  (hn : j + n ≤ petalSize (Fin.cons (j / 2) a))
  {T₁ T₂ : Module.End K (bhmvStateSpace K A [g + 1])}
  (hT₁ : HasBunchSectors δ T₁ (Fin.cons (j / 2) a) 0 (j + n))
  (hT₂ : HasBunchSectors δ T₂ (Fin.cons (j / 2) a) j n)
include hjr hn hT₁ hT₂

/-- **The monodromy of the handle.** The twist of a bunch from the handle on, times the opposite
twist of it without the handle, times the inverse twist of the colour, is the monodromy of the
handle with the bundle; likewise with the directions exchanged. -/
theorem monodromy_sliceVector (x : TL.StableTangle δ) :
    (twistValue A⁻¹ j • (aeval T₁ (twistPolynomial A r) * aeval T₂ (twistPolynomial A⁻¹ r)))
        (sliceVector A hδ0 j a x) = sliceVector A hδ0 j a
          ((TL.stableStrands δ).blockBack A 0 j n * (TL.stableStrands δ).blockOver A 0 j n * x) ∧
      (twistValue A j • (aeval T₂ (twistPolynomial A r) * aeval T₁ (twistPolynomial A⁻¹ r)))
        (sliceVector A hδ0 j a x) = sliceVector A hδ0 j a
          ((TL.stableStrands δ).blockBack A⁻¹ 0 j n *
            (TL.stableStrands δ).blockOver A⁻¹ 0 j n * x) := by
  set S := TL.stableStrands δ
  set P := S.projection (A ^ 2) j
  have hq : ∀ d : ℕ, 0 < d → d < r → qInt (A ^ 2) d ≠ 0 := fun d => qInt_sq_ne_zero hA hr
  have hqeq : ∀ d : ℕ, qInt (A⁻¹ ^ 2) d = qInt (A ^ 2) d := fun d => by rw [inv_pow, qInt_inv]
  have hδ' : δ = -qInt (A⁻¹ ^ 2) 2 := by rwa [StrandShift.qInt_inv_sq_two]
  have hq' : ∀ d : ℕ, 0 < d → d < r → qInt (A⁻¹ ^ 2) d ≠ 0 := fun d => hqeq d ▸ hq d
  have hproj : ∀ l, S.projection (A⁻¹ ^ 2) l = S.projection (A ^ 2) l := fun l => by
    induction l with
    | zero => rfl
    | succ l ih => rw [StrandShift.projection_succ', StrandShift.projection_succ', ih, hqeq, hqeq]
  have hQ : ∀ c < r - 1, (twistPolynomial A r).eval (loopEigen A c) =
      (-1) ^ c * (A : K) ^ (c ^ 2 + 2 * c) := fun c hc => by
    rw [eval_twistPolynomial hA hc, twistValue]
  have hQ' : ∀ c < r - 1, (twistPolynomial A⁻¹ r).eval (loopEigen A c) =
      (-1) ^ c * ((A⁻¹ : Kˣ) : K) ^ (c ^ 2 + 2 * c) := fun c hc => by
    rw [← loopEigen_inv, eval_twistPolynomial (A := A⁻¹) hA.inv hc, twistValue]
  have hj' : j < r := by omega
  have hPv : ∀ z, sliceVector A hδ0 j a z = sliceVector A hδ0 j a (P * z) := fun z => by
    rw [sliceVector_apply, sliceVector_apply, ← mul_assoc P P, S.projection_mul_self hδ hq hj']
  have hturn : S.IsTurn (j + n) (j + n) P (S.sh n P) := by
    have h := (StrandShift.isTurn_projection (S := S) hδ hq hj').pad 0 n
    rwa [StrandShift.sh_zero, zero_add] at h
  have hP : S.IsTurn j j P P := StrandShift.isTurn_projection hδ hq hj'
  constructor
  · have h₁ := aeval_sliceVector hA hr hδ hδ0 hkill (.inl rfl) hQ hj' (k := 0) (by omega)
      (.inl ⟨rfl, Nat.le_add_right j n⟩) hT₁
    have h₂ := aeval_sliceVector hA hr hδ hδ0 hkill (.inr rfl) hQ' hj' hn (.inr le_rfl) hT₂
    rw [LinearMap.smul_apply, Module.End.mul_apply, h₂, h₁, StrandShift.sh_zero, hPv (_ * _),
      hPv (_ * x), ← mul_assoc P (S.blockBack A 0 j n * _), ← hP.monodromy_mul hδ n,
      S.monodromy_mul_projection hδ hq hj', ← map_smul, twistValue, ← mul_assoc P,
      ← hturn.fullTwist_mul hδ, mul_assoc (S.fullTwist A (j + n)), ← mul_assoc P,
      S.projection_comm (A ^ 2) _ le_rfl, smul_mul_assoc]
    simp only [mul_assoc]
    rfl
  · have h₁ := aeval_sliceVector hA hr hδ hδ0 hkill (.inr rfl) hQ' hj' (k := 0) (by omega)
      (.inl ⟨rfl, Nat.le_add_right j n⟩) hT₁
    have h₂ := aeval_sliceVector hA hr hδ hδ0 hkill (.inl rfl) hQ hj' hn (.inr le_rfl) hT₂
    have hm := S.monodromy_mul_projection hδ' hq' hj' n
    rw [hproj, inv_inv] at hm
    obtain ⟨f', hf'⟩ := S.exists_isTurn_fullTwist A n
    have hcomm : S.fullTwist A⁻¹ (j + n) * S.sh j (S.fullTwist A n) =
        S.sh j (S.fullTwist A n) * S.fullTwist A⁻¹ (j + n) := by
      simpa using (hf'.pad j 0).fullTwist_mul hδ'
    rw [LinearMap.smul_apply, Module.End.mul_apply, h₁, h₂, StrandShift.sh_zero, hPv (_ * _),
      hPv (_ * x), ← mul_assoc P (S.blockBack A⁻¹ 0 j n * _), ← hP.monodromy_mul hδ' n, hm,
      ← map_smul, twistValue, ← mul_assoc P, S.projection_comm (A ^ 2) _ le_rfl,
      mul_assoc (S.sh j (S.fullTwist A n)), ← mul_assoc P, ← hturn.fullTwist_mul hδ',
      hcomm, smul_mul_assoc]
    simp only [mul_assoc]
    rfl

omit hδ hkill hn hT₁ hT₂ hjr in
/-- The two monodromies are inverse to each other on the whole space. -/
theorem monodromy_mul_monodromy (j : ℕ)
    (hS₁ : aeval T₁ (Chebyshev.S K ((r : ℤ) - 1)) = 0)
    (hS₂ : aeval T₂ (Chebyshev.S K ((r : ℤ) - 1)) = 0) :
    (twistValue A⁻¹ j • (aeval T₁ (twistPolynomial A r) * aeval T₂ (twistPolynomial A⁻¹ r))) *
        (twistValue A j • (aeval T₂ (twistPolynomial A r) * aeval T₁ (twistPolynomial A⁻¹ r))) = 1 ∧
      (twistValue A j • (aeval T₂ (twistPolynomial A r) * aeval T₁ (twistPolynomial A⁻¹ r))) *
        (twistValue A⁻¹ j • (aeval T₁ (twistPolynomial A r) *
          aeval T₂ (twistPolynomial A⁻¹ r))) = 1 := by
  have hc : twistValue A⁻¹ j * twistValue A j = 1 := by
    rw [twistValue, twistValue, mul_mul_mul_comm, ← mul_pow, ← mul_pow, Units.inv_mul, one_pow,
      mul_one, neg_one_mul, neg_neg, one_pow]
  have hinv : ∀ {T : Module.End K (bhmvStateSpace K A [g + 1])},
      aeval T (Chebyshev.S K ((r : ℤ) - 1)) = 0 →
        aeval T (twistPolynomial A r) * aeval T (twistPolynomial A⁻¹ r) = 1 ∧
          aeval T (twistPolynomial A⁻¹ r) * aeval T (twistPolynomial A r) = 1 := fun {T} hT => by
    have h1 : aeval T (twistPolynomial A r * twistPolynomial A⁻¹ r - 1) = 0 := by
      refine aeval_eq_zero_of_eval_loopEigen hA (by omega) (fun c hc => ?_) hT
      rw [eval_sub, eval_mul, eval_one, eval_twistPolynomial hA hc, ← loopEigen_inv,
        eval_twistPolynomial (A := A⁻¹) hA.inv hc, twistValue, twistValue, mul_mul_mul_comm,
        ← mul_pow, ← mul_pow, Units.mul_inv, one_pow, mul_one, neg_one_mul, neg_neg, one_pow,
        sub_self]
    rw [map_sub, map_one, sub_eq_zero] at h1
    exact ⟨(map_mul (aeval T) _ _).symm.trans h1,
      (map_mul (aeval T) _ _).symm.trans ((congrArg _ (mul_comm _ _)).trans h1)⟩
  constructor
  · rw [smul_mul_assoc, mul_smul_comm, smul_smul, hc, one_smul, mul_assoc,
      ← mul_assoc (aeval T₂ _), (hinv hS₂).2, one_mul, (hinv hS₁).1]
  · rw [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm (twistValue A j), hc, one_smul,
      mul_assoc, ← mul_assoc (aeval T₁ _), (hinv hS₁).2, one_mul, (hinv hS₂).1]

end BHMVPlanar

end Canon

end
