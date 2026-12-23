import Canon.Lemmas.ColoredJones.ColouredBraidRep
import Canon.Lemmas.QuantumGroup.Sl2Weight.Casimir

/-!
# The `R`-matrix between two pairs of sites

For the doubled strands of a cable the four `R`-matrices that join a pair of sites to another
pair multiply to one `R`-matrix of the coproducts (the hexagon identities).  This file proves
this in an abstract algebra, and defines the `R`-matrix and the braiding of a weight
representation of quantum `sl₂` on the sites of a tensor power.

## Main results

* `ConjectureProofs.VolumeConjecture.Cable.theta_mul_step`: one step of the coproduct.
* `ConjectureProofs.VolumeConjecture.Cable.four_rmat`: the four `R`-matrices of two pairs.
* `ConjectureProofs.VolumeConjecture.Cable.cartanRel_repTwist`: the Cartan twists of a weight
  representation.
-/

open QuantumGroup QuantumGroup.Sl2RMatrix QuantumGroup.Sl2Weight SiteMatrix

noncomputable section

namespace ConjectureProofs.VolumeConjecture.Cable

section Abstract

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k A] {v : kˣ} {d : k}

/-- One step of the coproduct of the quasi-`R`-matrix, with the fixed leg on either side: if a
twist `D` commutes with `y` and turns `z` into `z κ`, and `y κ` and `x` commute up to `v²`, then
the product of the truncated quasi-`R`-matrices of `x` and of `y`, with the twist in between, is
the one of `x + y κ`. -/
theorem theta_mul_step {x y z κ D D' : A}
    (hq : y * κ * x = ((v : k) ^ 2) • (x * (y * κ))) (c : ℕ → k)
    (hadd : ∀ a b, c a * c b = c (a + b) * ((v : k) ^ (a * b) * qBinomial v (a + b) a))
    (n : ℕ) (hz : z ^ (n + 1) = 0) (hDy : Commute D y) (hDz : D * z = z * κ * D)
    (hzκ : Commute z κ) (hzy : Commute z y) (hzx : Commute z x) (hyκ : Commute y κ) :
    (∑ a ∈ Finset.range (n + 1), c a • (z ^ a * x ^ a)) * D *
        ((∑ b ∈ Finset.range (n + 1), c b • (z ^ b * y ^ b)) * D') =
      (∑ m ∈ Finset.range (n + 1), c m • (z ^ m * (x + y * κ) ^ m)) * (D * D') := by
  have hflip : ∀ (u : A), Commute z u →
      (∑ a ∈ Finset.range (n + 1), c a • (z ^ a * u ^ a)) =
        ∑ a ∈ Finset.range (n + 1), c a • (u ^ a * z ^ a) := fun u hu =>
    Finset.sum_congr rfl fun a _ => by rw [(hu.pow_pow a a).eq]
  rw [hflip x hzx, hflip y hzy, hflip _ (hzx.add_right (hzy.mul_right hzκ)),
    sum_add_pow_mul_pow (v := v) hq c hadd n hz]
  have hmove : D * ∑ b ∈ Finset.range (n + 1), c b • (y ^ b * z ^ b) =
      (∑ b ∈ Finset.range (n + 1), c b • (y ^ b * (z ^ b * κ ^ b))) * D := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    have s2 : SemiconjBy D (z ^ b) ((z * κ) ^ b) := SemiconjBy.pow_right hDz b
    rw [mul_smul_comm, smul_mul_assoc, ← mul_assoc, (hDy.pow_right b).eq, mul_assoc, s2.eq,
      hzκ.mul_pow b, ← mul_assoc]
  have hterm : ∀ a b : ℕ, x ^ a * z ^ a * (y ^ b * (z ^ b * κ ^ b)) =
      x ^ a * (y * κ) ^ b * z ^ (a + b) := by
    intro a b
    rw [mul_assoc, ← mul_assoc (z ^ a) (y ^ b), (hzy.pow_pow a b).eq, mul_assoc (y ^ b),
      ← mul_assoc (z ^ a), ← pow_add, (hzκ.pow_pow (a + b) b).eq, hyκ.mul_pow]
    simp only [mul_assoc]
  calc (∑ a ∈ Finset.range (n + 1), c a • (x ^ a * z ^ a)) * D *
        ((∑ b ∈ Finset.range (n + 1), c b • (y ^ b * z ^ b)) * D')
      = (∑ a ∈ Finset.range (n + 1), c a • (x ^ a * z ^ a)) *
          (D * ∑ b ∈ Finset.range (n + 1), c b • (y ^ b * z ^ b)) * D' := by
        simp only [mul_assoc]
    _ = (∑ a ∈ Finset.range (n + 1), c a • (x ^ a * z ^ a)) *
          (∑ b ∈ Finset.range (n + 1), c b • (y ^ b * (z ^ b * κ ^ b))) * (D * D') := by
        rw [hmove]
        simp only [mul_assoc]
    _ = _ := by
        congr 1
        rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [smul_mul_smul_comm, hterm]

variable {B : Type*} [Ring B] [Algebra k B] {ι : Type*}
  {φ : ι → B →ₐ[k] A} {E F K Kinv : B} {D : ι → ι → A} {c : ℕ → k} {n : ℕ}

/-- **The hexagon for two pairs.** The four `R`-matrices that join the legs `a`, `b` to the legs
`c'`, `d'` multiply to the quasi-`R`-matrix of the coproduct of `E` on `a`, `b` and of `F` on
`c'`, `d'`, times the four twists. -/
theorem four_rmat (hrel : Rel v d E F K Kinv)
    (hφ : ∀ i j, i ≠ j → ∀ x y, Commute (φ i x) (φ j y))
    (hD : CartanRel φ E F K Kinv D)
    (hadd : ∀ a b, c a * c b = c (a + b) * ((v : k) ^ (a * b) * qBinomial v (a + b) a))
    (hF : F ^ (n + 1) = 0) {a b c' d' : ι} (hab : a ≠ b) (hac : a ≠ c') (had : a ≠ d')
    (hbc : b ≠ c') (hbd : b ≠ d') (hcd : c' ≠ d')
    (hE : (φ a E + φ a K * φ b E) ^ (n + 1) = 0) :
    rmat φ E F D c n a d' * rmat φ E F D c n b d' *
        (rmat φ E F D c n a c' * rmat φ E F D c n b c') =
      (∑ m ∈ Finset.range (n + 1),
          c m • ((φ a E + φ a K * φ b E) ^ m * (φ d' F + φ c' F * φ d' Kinv) ^ m)) *
        (D a d' * D b d' * (D a c' * D b c')) := by
  rw [rmat_mul_rmat hrel hφ hD hadd hF hab had hbd,
    rmat_mul_rmat hrel hφ hD hadd hF hab hac hbc]
  unfold thetaCoprod
  refine theta_mul_step ?_ c hadd n hE ?_ ?_ ?_ ?_ ?_ (hφ c' d' hcd F Kinv)
  · rw [mul_assoc, ← map_mul, hrel.Kinv_mul_F, map_smul, map_mul, mul_smul_comm, ← mul_assoc,
      (hφ c' d' hcd F F).eq, mul_assoc]
  · exact (hD.comm_far a d' c' hac.symm hcd F).mul_left (hD.comm_far b d' c' hbc.symm hcd F)
  · have e1 : D a d' * D b d' * φ a E = φ a E * φ d' Kinv * (D a d' * D b d') := by
      rw [mul_assoc, (hD.comm_far b d' a hab had E).eq, ← mul_assoc, hD.conj_E a d' had,
        mul_assoc]
    have e2 : D a d' * D b d' * φ b E = φ b E * φ d' Kinv * (D a d' * D b d') := by
      rw [mul_assoc, hD.conj_E b d' hbd, ← mul_assoc, ← mul_assoc,
        (hD.comm_far a d' b hab.symm hbd E).eq, mul_assoc (φ b E),
        (hD.comm_Kinv a d' d').eq, ← mul_assoc, mul_assoc]
    have e3 : D a d' * D b d' * φ a K = φ a K * (D a d' * D b d') :=
      ((hD.comm_K a d' a).mul_left (hD.comm_K b d' a)).eq
    rw [mul_add, ← mul_assoc _ (φ a K), e3, mul_assoc (φ a K), e1, e2, add_mul (φ a E),
      add_mul]
    simp only [mul_assoc]
  · exact (hφ a d' had E Kinv).add_left
      ((hφ a d' had K Kinv).mul_left (hφ b d' hbd E Kinv))
  · exact (hφ a c' hac E F).add_left ((hφ a c' hac K F).mul_left (hφ b c' hbc E F))
  · exact (hφ a d' had E F).add_left ((hφ a d' had K F).mul_left (hφ b d' hbd E F))

end Abstract

section Weight

variable {𝕜 : Type*} [Field 𝕜] {I : Type*} [Fintype I] [DecidableEq I]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Cartan twist of a weight function on two sites: the diagonal matrix with the entries
`s ^ (-(wt wt'))`. -/
def repTwist (s : 𝕜ˣ) (wt : I → ℤ) (i j : ι) : Matrix (ι → I) (ι → I) 𝕜 :=
  Matrix.diagonal fun α => ((s ^ (-(wt (α i) * wt (α j))) : 𝕜ˣ) : 𝕜)

variable {v s : 𝕜ˣ} {d : 𝕜} {wt : I → ℤ} {E F : Matrix I I 𝕜}

/-- A nonzero entry of `E` of a weight representation raises the weight by `2`. -/
theorem wt_eq_of_E_ne_zero (h : IsRep v d wt E F) {b a : I} (hba : E b a ≠ 0) :
    wt b = wt a + 2 := by
  have h1 := congrFun (congrFun h.rel.K_mul_E b) a
  rw [kMat, Matrix.diagonal_mul, Matrix.smul_apply, Matrix.mul_diagonal, smul_eq_mul] at h1
  have h2 : ((v ^ wt b : 𝕜ˣ) : 𝕜) = ((v ^ (wt a + 2) : 𝕜ˣ) : 𝕜) := by
    refine mul_right_cancel₀ hba ?_
    rw [h1, zpow_add, Units.val_mul, zpow_ofNat, Units.val_pow_eq_pow_val]
    ring
  have h3 : v ^ (wt b - (wt a + 2)) = 1 := by
    rw [zpow_sub, Units.ext h2, mul_inv_cancel]
  have := h.generic _ h3
  omega

/-- A nonzero entry of `F` of a weight representation lowers the weight by `2`. -/
theorem wt_eq_of_F_ne_zero (h : IsRep v d wt E F) {b a : I} (hba : F b a ≠ 0) :
    wt b = wt a - 2 := by
  have := wt_eq_of_E_ne_zero h.swap hba
  omega

/-- The Cartan twists of a weight representation satisfy their relations with the generators
on the sites. -/
theorem cartanRel_repTwist (h : IsRep v d wt E F) (hs : s ^ 2 = v) :
    CartanRel (fun i : ι => singleHom i) E F (kMat v wt) (kMat v⁻¹ wt) (repTwist s wt) where
  symm i j := by
    unfold repTwist
    congr 1
    funext α
    rw [mul_comm (wt (α i))]
  conj_E i j hij := by
    have hK : singleHom j (kMat v⁻¹ wt) * repTwist s wt i j =
        Matrix.diagonal fun α : ι → I =>
          ((v⁻¹ ^ wt (α j) : 𝕜ˣ) : 𝕜) * ((s ^ (-(wt (α i) * wt (α j))) : 𝕜ˣ) : 𝕜) := by
      rw [singleHom_apply, kMat, single_diagonal, repTwist, Matrix.diagonal_mul_diagonal]
    rw [mul_assoc, hK]
    refine diagonal_mul_eq_mul_diagonal _ _ _ fun β α hba => ?_
    obtain ⟨h1, h2⟩ := single_ne_zero hba
    rw [h1 j hij.symm, wt_eq_of_E_ne_zero h h2, ← hs, ← Units.val_mul]
    congr 1
    rw [← zpow_natCast, ← zpow_neg, ← zpow_mul, ← zpow_add]
    congr 1
    push_cast
    ring
  conj_F i j hij := by
    have hK : singleHom j (kMat v wt) * repTwist s wt i j =
        Matrix.diagonal fun α : ι → I =>
          ((v ^ wt (α j) : 𝕜ˣ) : 𝕜) * ((s ^ (-(wt (α i) * wt (α j))) : 𝕜ˣ) : 𝕜) := by
      rw [singleHom_apply, kMat, single_diagonal, repTwist, Matrix.diagonal_mul_diagonal]
    rw [mul_assoc, hK]
    refine diagonal_mul_eq_mul_diagonal _ _ _ fun β α hba => ?_
    obtain ⟨h1, h2⟩ := single_ne_zero hba
    rw [h1 j hij.symm, wt_eq_of_F_ne_zero h h2, ← hs, ← Units.val_mul]
    congr 1
    rw [← zpow_natCast, ← zpow_mul, ← zpow_add]
    congr 1
    push_cast
    ring
  comm_K i j l := by
    rw [singleHom_apply, kMat, single_diagonal, repTwist]
    exact Matrix.commute_diagonal _ _
  comm_Kinv i j l := by
    rw [singleHom_apply, kMat, single_diagonal, repTwist]
    exact Matrix.commute_diagonal _ _
  comm_far i j l hli hlj x := by
    refine diagonal_mul_eq_mul_diagonal _ _ _ fun β α hba => ?_
    obtain ⟨h1, -⟩ := single_ne_zero hba
    rw [h1 i (Ne.symm hli), h1 j (Ne.symm hlj)]
  comm_D i j i' j' := Matrix.commute_diagonal _ _

variable (v s) (M : ℕ) (wt E F)

/-- The `R`-matrix of a weight representation on the sites `i` and `j`. -/
def repR (i j : ι) : Matrix (ι → I) (ι → I) 𝕜 :=
  rmat (fun i : ι => singleHom i) E F (repTwist s wt) (coeff v) M i j

/-- The braiding of a weight representation on the sites `i` and `j`. -/
def repBraiding (i j : ι) : Matrix (ι → I) (ι → I) 𝕜 :=
  permRows (Equiv.swap i j) (repR v s wt E F M i j)

variable {v s wt E F M}

omit [Fintype I] [DecidableEq ι] in
/-- Conjugation by a permutation of the sites moves a twist. -/
theorem permConj_repTwist (σ : Equiv.Perm ι) (i j : ι) :
    permConj σ (repTwist s wt i j) = repTwist s wt (σ.symm i) (σ.symm j) := by
  ext β α
  rw [permConj_apply, repTwist, repTwist, Matrix.diagonal_apply, Matrix.diagonal_apply]
  have hinj : β ∘ σ.symm = α ∘ σ.symm ↔ β = α :=
    ⟨fun h => funext fun l => by simpa using congrFun h (σ l), fun h => by rw [h]⟩
  by_cases h : β = α
  · rw [if_pos h, if_pos (hinj.2 h)]
    rfl
  · rw [if_neg h, if_neg fun h' => h (hinj.1 h')]

/-- Conjugation by a permutation of the sites moves an `R`-matrix. -/
theorem permConj_repR (σ : Equiv.Perm ι) (i j : ι) :
    permConj σ (repR v s wt E F M i j) = repR v s wt E F M (σ.symm i) (σ.symm j) := by
  unfold repR rmat theta
  rw [permConj_mul, permConj_repTwist, ColoredJones.permConj_eq_reindex, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul, map_mul, map_pow, map_pow, ← ColoredJones.permConj_eq_reindex,
    ← ColoredJones.permConj_eq_reindex, singleHom_apply, singleHom_apply, permConj_single,
    permConj_single]
  rfl

/-- The braidings of the four crossings of two doubled strands are the exchange of the two pairs
after the four `R`-matrices that join them. -/
theorem four_braidings {a b c d : ι} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) :
    repBraiding v s wt E F M b c * repBraiding v s wt E F M a b *
        repBraiding v s wt E F M c d * repBraiding v s wt E F M b c =
      permRows (Equiv.swap a c * Equiv.swap b d)
        (repR v s wt E F M a d * repR v s wt E F M a c * repR v s wt E F M b d *
          repR v s wt E F M b c) := by
  have hperm : Equiv.swap b c * Equiv.swap a b * Equiv.swap c d * Equiv.swap b c =
      Equiv.swap a c * Equiv.swap b d := by
    ext x
    simp only [Equiv.Perm.mul_apply]
    rcases eq_or_ne x a with rfl | hxa
    · simp [Equiv.swap_apply_def, hab, hac, had]
    rcases eq_or_ne x b with rfl | hxb
    · simp [Equiv.swap_apply_def, had.symm, hbd.symm, hcd.symm]
    rcases eq_or_ne x c with rfl | hxc
    · simp [Equiv.swap_apply_def, hab, hac, hbc, hbd, hcd, hbc.symm]
    rcases eq_or_ne x d with rfl | hxd
    · simp [Equiv.swap_apply_def, hbc, hab.symm, hac.symm,
        hbc.symm, hbd.symm, hcd.symm]
    simp [Equiv.swap_apply_def, hxa, hxb, hxc, hxd]
  have hmove : ∀ (σ : Equiv.Perm ι) (i j : ι) (X : Matrix (ι → I) (ι → I) 𝕜),
      repR v s wt E F M i j * permRows σ X =
        permRows σ (repR v s wt E F M (σ.symm i) (σ.symm j) * X) := fun σ i j X => by
    rw [mul_permRows, permConj_repR]
  have e1 : (Equiv.swap b c).symm c = b ∧ (Equiv.swap b c).symm d = d := by
    simp [Equiv.swap_apply_def, hbd.symm, hcd.symm]
  have e2 : (Equiv.swap c d * Equiv.swap b c).symm a = a ∧
      (Equiv.swap c d * Equiv.swap b c).symm b = c := by
    simp [Equiv.symm_apply_eq, Equiv.swap_apply_def, hab, hac, had, hbc, hbd]
  have e3 : (Equiv.swap a b * (Equiv.swap c d * Equiv.swap b c)).symm b = a ∧
      (Equiv.swap a b * (Equiv.swap c d * Equiv.swap b c)).symm c = d := by
    simp [Equiv.symm_apply_eq, Equiv.swap_apply_def, hab, hac, hac.symm, had,
      hbc.symm, hbd.symm, hcd.symm]
  unfold repBraiding
  rw [mul_assoc, mul_assoc, permRows_mul (Equiv.swap c d), hmove (Equiv.swap b c), e1.1, e1.2,
    permRows_permRows, permRows_mul (Equiv.swap a b),
    hmove (Equiv.swap c d * Equiv.swap b c), e2.1, e2.2, permRows_permRows,
    permRows_mul (Equiv.swap b c), hmove _ b c, e3.1, e3.2, permRows_permRows, ← hperm]
  simp only [mul_assoc]

/-- The `R`-matrices on two disjoint pairs of sites commute. -/
theorem repR_commute (h : IsRep v d wt E F) (hs : s ^ 2 = v) {i j l m : ι} (hil : i ≠ l)
    (him : i ≠ m) (hjl : j ≠ l) (hjm : j ≠ m) :
    Commute (repR v s wt E F M i j) (repR v s wt E F M l m) := by
  have hD := cartanRel_repTwist (ι := ι) h hs
  have hfar : ∀ {l : ι}, i ≠ l → j ≠ l → ∀ x : Matrix I I 𝕜,
      Commute (repR v s wt E F M i j) (singleHom l x) := fun {l} hil hjl x =>
    rmat_commute_far (fun _ _ hij x y => single_commute hij x y) hD hil hjl x
  have hΘ : Commute (repR v s wt E F M i j)
      (theta (fun i : ι => singleHom i) E F (coeff v) M l m) := by
    unfold theta
    exact Commute.sum_right _ _ _ fun r _ =>
      (((hfar hil hjl E).pow_right r).mul_right ((hfar him hjm F).pow_right r)).smul_right _
  have hΘD : Commute (theta (fun i : ι => singleHom i) E F (coeff v) M i j)
      (repTwist s wt l m) := by
    unfold theta
    exact Commute.sum_left _ _ _ fun r _ =>
      (((hD.comm_far l m i hil him E).symm.pow_left r).mul_left
        ((hD.comm_far l m j hjl hjm F).symm.pow_left r)).smul_left _
  refine hΘ.mul_right ?_
  exact hΘD.mul_left (hD.comm_D i j l m)

end Weight

end ConjectureProofs.VolumeConjecture.Cable
