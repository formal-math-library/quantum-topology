import Canon.Soergel.TwistedAction
import Canon.Lemmas.FurtherTheory.Soergel.ActionSeries
import Canon.Lemmas.FurtherTheory.Soergel.TensorAssociator
import Canon.Lemmas.Soergel.Basic
import Canon.Lemmas.Soergel.Demazure
import Canon.Lemmas.Soergel.Invariance
import Canon.Lemmas.Soergel.Monoidal
import Canon.Lemmas.Soergel.Symmetrizer.Invertible

/-!
# Tests for twisted actions of dot-sliding homotopies

The dot-sliding homotopies of a single crossing are computed and are the only ones, those of a
tensor product are computed on pure tensors. On the polynomial ring the only twisted action is the
trivial one for the identity permutation, and the Rouquier complex of a braid word has actions for
the inverse of the permutation of the braid alone. The first higher homotopy of every braid word
vanishes, the second one is the sum over the pairs of crossings, which is not zero on the full
twist on two strands, and the third one of a word on three strands fixes the bracketing.

Twisting the polynomial ring gives the twisted counit, relabelling the homotopies by the
permutation gives the other twist of the algebra, the two bracketings of three factors have the
same `ξ` and, up to a homotopy, the same `u`, and the y-ification of a tensor product is the tensor
product of the y-ifications. For words of one braid every homotopy equivalence of the complexes
extends to a morphism from the action of the first word to any action of that twist on the complex
of the second, which is unique up to homotopy.
-/

namespace Soergel.TwistedActionSanity

noncomputable section

open Soergel BimoduleComplex
open scoped TensorProduct

variable {k : Type} [CommRing k] {n : ℕ}

theorem lo_ne_hi (i : Fin (n - 1)) : lo n i ≠ hi n i := by
  intro h
  simpa [lo, hi] using congrArg Fin.val h

/-- On a positive crossing `ξ` of the lower strand is the map back sending `1` to
`x_lo ⊗ 1 - 1 ⊗ x_hi`, `ξ` of the upper strand is its negative, and every other `ξ` and every `u`
is zero. -/
theorem positive_values (i : Fin (n - 1)) (a : (soergel k n i).carrier)
    (f : MvPolynomial (Fin n) k) :
    (TwistedAction.positive k n i).ξ (lo n i) (a, f) = (unitMap k n i f, 0) ∧
      (TwistedAction.positive k n i).ξ (hi n i) (a, f) = (-unitMap k n i f, 0) ∧
      (∀ j, j ≠ lo n i → j ≠ hi n i → (TwistedAction.positive k n i).ξ j (a, f) = 0) ∧
      ∀ l, (TwistedAction.positive k n i).u l = 0 := by
  refine ⟨?_, ?_, fun j h1 h2 => ?_, fun l => rfl⟩
  · simp [TwistedAction.positive, TwistedAction.ofCone, crossingCoeff]
    rfl
  · simp [TwistedAction.positive, TwistedAction.ofCone, crossingCoeff, (lo_ne_hi i).symm]
    exact Prod.ext rfl neg_zero
  · simp [TwistedAction.positive, TwistedAction.ofCone, crossingCoeff, h1, h2]
    rfl

/-- On a negative crossing `ξ` of the lower strand is the multiplication and `ξ` of the upper
strand its negative. -/
theorem negative_values (i : Fin (n - 1)) (f : MvPolynomial (Fin n) k)
    (a : (soergel k n i).carrier) :
    (TwistedAction.negative k n i).ξ (lo n i) (f, a) = (mulMap k n i a, 0) ∧
      (TwistedAction.negative k n i).ξ (hi n i) (f, a) = (-mulMap k n i a, 0) := by
  constructor
  · simp [TwistedAction.negative, TwistedAction.ofCone, crossingCoeff]
    rfl
  · simp [TwistedAction.negative, TwistedAction.ofCone, crossingCoeff, (lo_ne_hi i).symm]
    exact Prod.ext rfl neg_zero

/-- The homotopies of a crossing are not zero. -/
theorem negative_xi_ne_zero [Nontrivial k] (i : Fin (n - 1)) :
    (TwistedAction.negative k n i).ξ (lo n i) ≠ 0 := by
  intro h
  have h1 := (negative_values (k := k) i 0
    ((1 : MvPolynomial (Fin n) k) ⊗ₜ[invariants k n i] 1)).1
  rw [h, mulMap_tmul, one_mul] at h1
  exact zero_ne_one (α := MvPolynomial (Fin n) k) (congrArg Prod.fst h1)

/-- The element of the term `B` of a positive crossing. -/
abbrev bottomTerm (i : Fin (n - 1)) (x : (soergel k n i).carrier) : (positiveEH k n i).carrier :=
  (x, (0 : ((Soergel.regular k n).shift (-1) 1).carrier))

/-- The action on a positive crossing is forced: for the transposition of its two strands its
complex has no other dot-sliding homotopies, and no higher ones. -/
theorem positive_forced (i : Fin (n - 1))
    (T : TwistedAction (positiveEH k n i) (Braid.BraidGroup.adjSwap n i)) :
    T.ξ = (TwistedAction.positive k n i).ξ ∧ ∀ l, T.u l = 0 := by
  have hlow : ∀ (f : Module.End k (positiveEH k n i).carrier) (p q : ℤ), q < 0 →
      (positiveEH k n i).HasBidegree f p q → ∀ x, f (bottomTerm i x) = 0 := by
    intro f p q hq hf x
    refine LinearMap.congr_fun (f := f ∘ₗ (LinearMap.inl k (soergel k n i).carrier
      ((Soergel.regular k n).shift (-1) 1).carrier :
        (soergel k n i).carrier →ₗ[k] (positiveEH k n i).carrier)) (g := 0) ?_ x
    refine Internal.ext_of_isInternal (fun c : ℤ × ℤ => (soergel k n i).piece c.1 c.2)
      (soergel k n i).isInternal ?_
    rintro ⟨a, b⟩ m hm
    rcases eq_or_ne b 0 with rfl | hb
    · obtain ⟨h1, h2⟩ := hf a 0 (bottomTerm i m) ⟨hm, zero_mem _⟩
      change _ ∈ (if 0 + q = 0 then soergelPiece k n i (a + p + 1) else ⊥) at h1
      change _ ∈ (if 0 + q - 1 = 0 then polyPiece k n (a + p - -1) else ⊥) at h2
      rw [if_neg (by omega)] at h1 h2
      exact Prod.ext ((Submodule.mem_bot k).mp h1) ((Submodule.mem_bot k).mp h2)
    · change m ∈ (if b = 0 then soergelPiece k n i (a + 1) else ⊥) at hm
      rw [if_neg hb] at hm
      rw [show m = 0 from (Submodule.mem_bot _).mp hm]
      exact (map_zero _).trans (map_zero _).symm
  have hsurj : ∀ m : (positiveEH k n i).carrier,
      ∃ x y, m = bottomTerm i x + (positiveEH k n i).d (bottomTerm i y) := by
    rintro ⟨x, f⟩
    let f' : MvPolynomial (Fin n) k := f
    refine ⟨x, f' ⊗ₜ[invariants k n i] 1, Prod.ext ?_ ?_⟩
    · exact (add_zero x).symm
    · let z : ((Soergel.regular k n).shift (-1) 1).carrier :=
        mulMap k n i (f' ⊗ₜ[invariants k n i] 1)
      have hz : z = f := (mulMap_tmul k n i f' 1).trans (mul_one f')
      change f = 0 + (z + ((Soergel.regular k n).shift (-1) 1).d 0)
      rw [hz, map_zero, add_zero, zero_add]
  have hzero : ∀ f : Module.End k (positiveEH k n i).carrier,
      (∀ x, f (bottomTerm i x) = 0) →
      (∀ x, f ((positiveEH k n i).d (bottomTerm i x)) = 0) → f = 0 := by
    intro f h1 h2
    refine LinearMap.ext fun m => ?_
    obtain ⟨x, y, rfl⟩ := hsurj m
    exact (map_add f _ _).trans ((congrArg₂ (· + ·) (h1 x) (h2 y)).trans (add_zero 0))
  refine ⟨funext fun j => sub_eq_zero.mp (hzero _ (fun x => ?_) fun x => ?_), fun l => ?_⟩
  · exact (congrArg₂ (· - ·) (hlow _ 2 (-1) (by norm_num) (T.hasBidegree_ξ j) x)
      (hlow _ 2 (-1) (by norm_num) ((TwistedAction.positive k n i).hasBidegree_ξ j) x)).trans
      (sub_zero 0)
  · have hD := hlow _ 2 (-1) (by norm_num) (T.hasBidegree_ξ j) x
    have hP := hlow _ 2 (-1) (by norm_num) ((TwistedAction.positive k n i).hasBidegree_ξ j) x
    have h1 := LinearMap.congr_fun (T.isTwistedAction.d_ξ j) (bottomTerm i x)
    have h2 := LinearMap.congr_fun ((TwistedAction.positive k n i).isTwistedAction.d_ξ j)
      (bottomTerm i x)
    simp only [LinearMap.add_apply, Module.End.mul_apply, hD, hP, map_zero, zero_add] at h1 h2
    exact sub_eq_zero.mpr (h1.trans h2.symm)
  · refine hzero _ (hlow _ (2 * l) (-2) (by norm_num) (T.hasBidegree_u l)) fun x => ?_
    have h := LinearMap.congr_fun (T.isTwistedAction.d_u l le_top) (bottomTerm i x)
    simp only [LinearMap.sub_apply, LinearMap.sum_apply, Module.End.mul_apply,
      hlow _ (2 * l) (-2) (by norm_num) (T.hasBidegree_u l) x, map_zero, zero_sub] at h
    rw [Finset.sum_eq_zero fun j _ => ?_] at h
    · exact neg_eq_zero.mp h
    · rw [hlow _ 2 (-1) (by norm_num) (T.hasBidegree_ξ j) x, map_zero]

/-- The action on a negative crossing is forced as well. -/
theorem negative_forced (i : Fin (n - 1))
    (T : TwistedAction (negativeEH k n i) (Braid.BraidGroup.adjSwap n i)) :
    T.ξ = (TwistedAction.negative k n i).ξ ∧ ∀ l, T.u l = 0 := by
  let A := (Soergel.regular k n).shift 1 (-1)
  let B := soergel k n i
  let N := negativeEH k n i
  let inA : A.carrier →ₗ[k] N.carrier := LinearMap.inl k A.carrier B.carrier
  let inB : B.carrier →ₗ[k] N.carrier := LinearMap.inr k A.carrier B.carrier
  have hpA : ∀ {a b : ℤ}, b ≠ -1 → A.piece a b = ⊥ := fun {a b} hb => by
    change (if b - -1 = 0 then polyPiece k n (a - 1) else ⊥) = ⊥
    rw [if_neg (by omega)]
  have hpB : ∀ {a b : ℤ}, b ≠ 0 → B.piece a b = ⊥ := fun {a b} hb => if_neg hb
  have hA : ∀ (f : Module.End k N.carrier) (p q : ℤ), q < 0 → N.HasBidegree f p q →
      f ∘ₗ inA = 0 := by
    intro f p q hq hf
    refine Internal.ext_of_isInternal (fun c : ℤ × ℤ => A.piece c.1 c.2) A.isInternal ?_
    rintro ⟨a, b⟩ m hm
    rcases eq_or_ne b (-1) with rfl | hb
    · obtain ⟨h1, h2⟩ := hf a (-1) (inA m) ⟨hm, zero_mem _⟩
      rw [hpA (by omega)] at h1
      rw [hpB (by omega)] at h2
      exact Prod.ext ((Submodule.mem_bot k).mp h1) ((Submodule.mem_bot k).mp h2)
    · rw [show m = 0 from (Submodule.mem_bot k).mp (hpA hb ▸ hm), map_zero, map_zero]
  have hB : ∀ (f : Module.End k N.carrier) (p q : ℤ), q < 0 → N.HasBidegree f p q →
      (LinearMap.snd k A.carrier B.carrier ∘ₗ f ∘ₗ inB = 0) ∧ (q ≠ -1 → f ∘ₗ inB = 0) := by
    intro f p q hq hf
    have h : ∀ a b m, m ∈ B.piece a b → (f (inB m)).2 = 0 ∧ (q ≠ -1 → f (inB m) = 0) := by
      intro a b m hm
      rcases eq_or_ne b 0 with rfl | hb
      · obtain ⟨h1, h2⟩ := hf a 0 (inB m) ⟨zero_mem _, hm⟩
        rw [hpB (by omega)] at h2
        have h2' := (Submodule.mem_bot k).mp h2
        refine ⟨h2', fun hq1 => Prod.ext ?_ h2'⟩
        rw [hpA (by omega)] at h1
        exact (Submodule.mem_bot k).mp h1
      · rw [show m = 0 from (Submodule.mem_bot k).mp (hpB hb ▸ hm), map_zero, map_zero]
        exact ⟨rfl, fun _ => rfl⟩
    exact ⟨Internal.ext_of_isInternal (fun c : ℤ × ℤ => B.piece c.1 c.2) B.isInternal
      fun c m hm => (h c.1 c.2 m hm).1, fun hq1 => Internal.ext_of_isInternal
      (fun c : ℤ × ℤ => B.piece c.1 c.2) B.isInternal fun c m hm => (h c.1 c.2 m hm).2 hq1⟩
  have hzero : ∀ f : Module.End k N.carrier, f ∘ₗ inA = 0 → f ∘ₗ inB = 0 → f = 0 :=
    fun f h1 h2 => LinearMap.prod_ext h1 h2
  refine ⟨funext fun j => sub_eq_zero.mp (hzero _ ?_ ?_), fun l => ?_⟩
  · rw [LinearMap.sub_comp, hA _ _ _ (by norm_num) (T.hasBidegree_ξ j),
      hA _ _ _ (by norm_num) ((TwistedAction.negative k n i).hasBidegree_ξ j), sub_zero]
  · refine LinearMap.ext fun x => ?_
    have hd : ∀ m : N.carrier, (N.d m).2 = unitMap k n i m.1 := fun m => add_zero _
    have hx : N.d (inB x) = 0 := Prod.ext (map_zero A.d) ((hd _).trans (map_zero _))
    have hT := LinearMap.congr_fun (T.isTwistedAction.d_ξ j) (inB x)
    have hP := LinearMap.congr_fun ((TwistedAction.negative k n i).isTwistedAction.d_ξ j) (inB x)
    rw [LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply, hx, map_zero,
      add_zero] at hT hP
    set y : N.carrier := (T.ξ j - (TwistedAction.negative k n i).ξ j) (inB x) with hy
    have h1 : N.d y = 0 := by
      rw [hy, LinearMap.sub_apply, map_sub, sub_eq_zero]
      exact hT.trans hP.symm
    have h2 := congrArg (mulMap k n i) ((hd y).symm.trans (congrArg Prod.snd h1))
    refine Prod.ext ((isRegular_X_sub_X (lo_ne_hi i)).left ((mulMap_unitMap k n i _).symm.trans
      (h2.trans ((map_zero (mulMap k n i)).trans (mul_zero _).symm))))
      (LinearMap.congr_fun (hB (T.ξ j - (TwistedAction.negative k n i).ξ j) 2 (-1) (by norm_num)
        fun a b m hm => sub_mem (T.hasBidegree_ξ j a b m hm)
          ((TwistedAction.negative k n i).hasBidegree_ξ j a b m hm)).1 x)
  · exact hzero _ (hA _ _ _ (by norm_num) (T.hasBidegree_u l))
      ((hB _ _ _ (by norm_num) (T.hasBidegree_u l)).2 (by norm_num))

/-- For the permutation `w` of the braid, `ξ j` is a homotopy between the left action of `x j`
and the right action of `x (w⁻¹ j)`. -/
theorem rouquierAction_homotopy (w : List (Fin (n - 1) × Bool)) (j : Fin n) :
    (rouquierEH k n w).d * (rouquierAction k n w).ξ j +
        (rouquierAction k n w).ξ j * (rouquierEH k n w).d =
      (rouquierEH k n w).xl j - (rouquierEH k n w).xr
        ((Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk w)))⁻¹ j) :=
  (rouquierAction k n w).isTwistedAction.d_ξ j

/-- The letters are read from left to right: in `σ₁ σ₂` the first strand passes both crossings, so
`ξ 0` is a homotopy between `x 0` on the left and `x 2` on the right. -/
theorem rouquierAction_first_strand :
    (rouquierEH k 3 [((0 : Fin (3 - 1)), true), (1, true)]).d *
          (rouquierAction k 3 [((0 : Fin (3 - 1)), true), (1, true)]).ξ 0 +
        (rouquierAction k 3 [((0 : Fin (3 - 1)), true), (1, true)]).ξ 0 *
          (rouquierEH k 3 [((0 : Fin (3 - 1)), true), (1, true)]).d =
      (rouquierEH k 3 [((0 : Fin (3 - 1)), true), (1, true)]).xl 0 -
        (rouquierEH k 3 [((0 : Fin (3 - 1)), true), (1, true)]).xr 2 := by
  refine (rouquierAction_homotopy _ 0).trans ?_
  rw [← Braid.strandPerm_eq_toPerm_inv]
  congr 2

theorem isBimodHom_xi {M : BimoduleComplex k n} {σ : Equiv.Perm (Fin n)}
    (S : TwistedAction M σ) (i : Fin n) : IsBimodHom M M 2 (-1) (S.ξ i) where
  xl j := fun m => LinearMap.congr_fun (S.isTwistedAction.x_ξ j i).eq.symm m
  xr j := fun m => LinearMap.congr_fun (S.isTwistedAction.y_ξ j i).eq.symm m
  mem := S.hasBidegree_ξ i

theorem isBimodHom_u {M : BimoduleComplex k n} {σ : Equiv.Perm (Fin n)}
    (S : TwistedAction M σ) (l : ℕ) : IsBimodHom M M (2 * l) (-2) (S.u l) where
  xl j := fun m => LinearMap.congr_fun (S.isTwistedAction.x_u j l).eq.symm m
  xr j := fun m => LinearMap.congr_fun (S.isTwistedAction.y_u j l).eq.symm m
  mem := S.hasBidegree_u l

/-- The higher homotopies of a twisted action satisfy `[d, u 1] = ∑ ξ i`. -/
theorem commutator_u_one {M : BimoduleComplex k n} {σ : Equiv.Perm (Fin n)}
    (T : TwistedAction M σ) : M.d * T.u 1 - T.u 1 * M.d = ∑ i, T.ξ i := by
  rw [T.isTwistedAction.d_u 1 le_top]
  simp

theorem eq_zero_of_hasBidegree_regular {f : Module.End k (Soergel.regular k n).carrier} {p q : ℤ}
    (hq : q ≠ 0) (h : (Soergel.regular k n).HasBidegree f p q) : f = 0 := by
  refine Internal.ext_of_isInternal (fun c : ℤ × ℤ => (Soergel.regular k n).piece c.1 c.2)
    (Soergel.regular k n).isInternal ?_
  rintro ⟨a, b⟩ m hm
  rw [LinearMap.zero_apply]
  by_cases hb : b = 0
  · subst hb
    have := h a 0 m hm
    change f m ∈ (if 0 + q = 0 then polyPiece k n (a + p) else ⊥) at this
    rw [zero_add, if_neg hq] at this
    exact (Submodule.mem_bot k).mp this
  · change m ∈ (if b = 0 then polyPiece k n a else ⊥) at hm
    rw [if_neg hb] at hm
    have hm0 : m = 0 := (Submodule.mem_bot k).mp hm
    rw [hm0, map_zero]

theorem lact_twistedRegular (σ : Equiv.Perm (Fin n)) :
    BimoduleComplex.lact (twistedRegular k n σ) = Algebra.lmul k (MvPolynomial (Fin n) k) :=
  MvPolynomial.algHom_ext fun i => (polyAct_X _ _ i).trans rfl

theorem ract_twistedRegular (σ : Equiv.Perm (Fin n)) :
    BimoduleComplex.ract (twistedRegular k n σ) =
      (Algebra.lmul k (MvPolynomial (Fin n) k)).comp (MvPolynomial.rename σ) :=
  MvPolynomial.algHom_ext fun i => (polyAct_X _ _ i).trans
    (congrArg (Algebra.lmul k _) (MvPolynomial.rename_X σ i).symm)

theorem eq_zero_of_hasBidegree_twisted {σ : Equiv.Perm (Fin n)}
    {f : Module.End k (twistedRegular k n σ).carrier} {p q : ℤ}
    (hq : q ≠ 0) (h : (twistedRegular k n σ).HasBidegree f p q) : f = 0 := by
  refine Internal.ext_of_isInternal (fun c : ℤ × ℤ => (twistedRegular k n σ).piece c.1 c.2)
    (twistedRegular k n σ).isInternal ?_
  rintro ⟨a, b⟩ m hm
  rw [LinearMap.zero_apply]
  by_cases hb : b = 0
  · subst hb
    have := h a 0 m hm
    change f m ∈ (if 0 + q = 0 then polyPiece k n (a + p) else ⊥) at this
    rw [zero_add, if_neg hq] at this
    exact (Submodule.mem_bot k).mp this
  · change m ∈ (if b = 0 then polyPiece k n a else ⊥) at hm
    rw [if_neg hb] at hm
    rw [show m = 0 from (Submodule.mem_bot k).mp hm, map_zero]

/-- On the polynomial ring itself all the homotopies of a twisted action are zero, by their
degrees. -/
theorem regular_trivial {σ : Equiv.Perm (Fin n)} (T : TwistedAction (Soergel.regular k n) σ) :
    (∀ i, T.ξ i = 0) ∧ ∀ l, T.u l = 0 :=
  ⟨fun i => eq_zero_of_hasBidegree_regular (by norm_num) (T.hasBidegree_ξ i),
    fun l => eq_zero_of_hasBidegree_regular (by norm_num) (T.hasBidegree_u l)⟩

/-- The degrees are required for every bound on the higher homotopies: also with the source's
bound the homotopies on the polynomial ring vanish. -/
theorem regular_trivial_bound {σ : Equiv.Perm (Fin n)} {N : ℕ∞}
    (T : TwistedAction (Soergel.regular k n) σ N) : (∀ i, T.ξ i = 0) ∧ ∀ l, T.u l = 0 :=
  ⟨fun i => eq_zero_of_hasBidegree_regular (by norm_num) (T.hasBidegree_ξ i),
    fun l => eq_zero_of_hasBidegree_regular (by norm_num) (T.hasBidegree_u l)⟩

/-- The polynomial ring has a twisted action for the identity and for no other permutation. -/
theorem regular_permutation [Nontrivial k] {σ : Equiv.Perm (Fin n)} :
    Nonempty (TwistedAction (Soergel.regular k n) σ) ↔ σ = 1 := by
  refine ⟨fun ⟨T⟩ => Equiv.ext fun i => ?_, fun h => h ▸ ⟨TwistedAction.regular k n⟩⟩
  have h := T.isTwistedAction.d_ξ i
  rw [(regular_trivial T).1 i, mul_zero, zero_mul, add_zero] at h
  have h1 : (0 : MvPolynomial (Fin n) k) =
      MvPolynomial.X i * 1 - MvPolynomial.X (σ i) * 1 :=
    LinearMap.congr_fun h (1 : MvPolynomial (Fin n) k)
  rw [mul_one, mul_one, eq_comm, sub_eq_zero] at h1
  exact (MvPolynomial.X_injective h1).symm

/-- Besides the sum of the variables also their product acts alike from both sides: on two
strands `x 0 * x 1` is symmetric. -/
theorem product_alike {M : BimoduleComplex k 2} {σ : Equiv.Perm (Fin 2)}
    (T : TwistedAction M σ) : M.xl 0 * M.xl 1 = M.xr 0 * M.xr 1 := by
  have hsym : (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) k).IsSymmetric :=
    fun e => by
      rw [map_mul, MvPolynomial.rename_X, MvPolynomial.rename_X]
      rcases (by decide : ∀ e : Equiv.Perm (Fin 2), e = 1 ∨ e = Equiv.swap 0 1) e with rfl | rfl
      · rfl
      · simp [mul_comm]
  simpa [lact, ract, polyAct] using T.lact_eq_ract _ hsym

/-- On a pure tensor the homotopy of a tensor product is `ξ i ⊗ 1` plus the homotopy `η (σ i)` on
the second factor with the sign of the degree of the first. -/
theorem tensor_xi_tmul {M N : BimoduleComplex k n} {σ τ : Equiv.Perm (Fin n)}
    (S : TwistedAction M σ) (T : TwistedAction N τ) (i : Fin n) (m : M.carrier) (m' : N.carrier) :
    (S.tensor T).ξ i (tmul M N m m') =
      tmul M N (S.ξ i m) m' + tmul M N (M.sign m) (T.ξ (σ i) m') :=
  rfl

/-- The first higher homotopy of a tensor product has no mixed term. -/
theorem tensor_u_one {M N : BimoduleComplex k n} {σ τ : Equiv.Perm (Fin n)}
    (S : TwistedAction M σ) (T : TwistedAction N τ) (m : M.carrier) (m' : N.carrier) :
    (S.tensor T).u 1 (tmul M N m m') = tmul M N (S.u 1 m) m' + tmul M N m (T.u 1 m') := by
  simp [TwistedAction.tensor, tensorHigher, tensorLeftEnd_tmul, tensorRightEnd_tmul]

/-- The second higher homotopy of a tensor product has the mixed term
`∑ i, ξ i ⊗ η (σ i)`. -/
theorem tensor_u_two {M N : BimoduleComplex k n} {σ τ : Equiv.Perm (Fin n)}
    (S : TwistedAction M σ) (T : TwistedAction N τ) (m : M.carrier) (m' : N.carrier) :
    (S.tensor T).u 2 (tmul M N m m') = tmul M N (S.u 2 m) m' + tmul M N m (T.u 2 m') +
      ∑ i, tmul M N (S.ξ i (M.sign m)) (T.ξ (σ i) m') := by
  simp only [TwistedAction.tensor_u _ _ le_top, tensorHigher, LinearMap.add_apply,
    LinearMap.sum_apply,
    hThree_two, one_mul]
  rfl

/-- The third higher homotopy of a tensor product has the mixed term
`∑ i, (x i + x' (σ i) + x'' (τ (σ i))) * (ξ i ⊗ η (σ i))`. -/
theorem tensor_u_three {M N : BimoduleComplex k n} {σ τ : Equiv.Perm (Fin n)}
    (S : TwistedAction M σ) (T : TwistedAction N τ) (m : M.carrier) (m' : N.carrier) :
    (S.tensor T).u 3 (tmul M N m m') = tmul M N (S.u 3 m) m' + tmul M N m (T.u 3 m') +
      ∑ i, (tmul M N (S.ξ i (M.sign m)) (N.xr (τ (σ i)) (T.ξ (σ i) m')) +
        tmul M N (M.xr (σ i) (S.ξ i (M.sign m))) (T.ξ (σ i) m') +
        tmul M N (M.xl i (S.ξ i (M.sign m))) (T.ξ (σ i) m')) := by
  have h3 : ∀ x y z : Module.End k (M.tensor N).carrier, hThree 3 x y z = z + y + x := by
    intro x y z
    simp [hThree, hTwo_two]
  simp only [TwistedAction.tensor_u _ _ le_top, tensorHigher, LinearMap.add_apply,
    LinearMap.sum_apply, h3, add_mul]
  rfl

/-- The counit: tensoring an action with the trivial one of the polynomial ring, on either side,
gives back its homotopies. -/
theorem tensor_regular {M : BimoduleComplex k n} {σ : Equiv.Perm (Fin n)} (S : TwistedAction M σ)
    (i : Fin n) (l : ℕ) (m : M.carrier) (r : (Soergel.regular k n).carrier) :
    (S.tensor (TwistedAction.regular k n)).ξ i (tmul M (Soergel.regular k n) m r) =
        tmul M (Soergel.regular k n) (S.ξ i m) r ∧
      (S.tensor (TwistedAction.regular k n)).u l (tmul M (Soergel.regular k n) m r) =
        tmul M (Soergel.regular k n) (S.u l m) r ∧
      ((TwistedAction.regular k n).tensor S).ξ i (tmul (Soergel.regular k n) M r m) =
        tmul (Soergel.regular k n) M ((Soergel.regular k n).sign r) (S.ξ i m) ∧
      ((TwistedAction.regular k n).tensor S).u l (tmul (Soergel.regular k n) M r m) =
        tmul (Soergel.regular k n) M r (S.u l m) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (congrArg (_ + ·) (BimoduleComplex.tmul_zero _ _ _)).trans (add_zero _)
  · simp [TwistedAction.tensor_u _ _ le_top, tensorHigher, TwistedAction.regular,
      tensorLeftEnd_tmul, tensorRightEnd_tmul]
  · exact (congrArg (· + _) (BimoduleComplex.zero_tmul _ _ _)).trans (zero_add _)
  · simp [TwistedAction.tensor_u _ _ le_top, tensorHigher, TwistedAction.regular,
      tensorLeftEnd_tmul, tensorRightEnd_tmul]
    refine Finset.sum_eq_zero fun c _ => ?_
    exact (congrArg _ ((congrArg (tensorLeftEnd _ _ _) (tensorLeftEnd_tmul _ _ _ _ _)).trans
      (BimoduleComplex.zero_tmul _ _ _))).trans (map_zero _)

/-- The first higher homotopy of the Rouquier complex of every braid word vanishes. -/
theorem word_u_one : ∀ w : List (Fin (n - 1) × Bool), (TwistedAction.word k n w).u 1 = 0
  | [] => rfl
  | a :: w => tensor_ext _ _ fun m m' => (tensor_u_one _ _ m m').trans <| by
      rw [show (TwistedAction.letter k n a).u 1 = 0 by rcases a with ⟨i, _ | _⟩ <;> rfl,
        word_u_one w]
      exact (congrArg₂ (· + ·) (BimoduleComplex.zero_tmul _ _ m')
        (BimoduleComplex.tmul_zero _ _ m)).trans (add_zero 0)

/-- The action of the empty word is the trivial one. -/
theorem rouquierAction_nil (i : Fin n) (l : ℕ) :
    (rouquierAction k n []).ξ i = 0 ∧ (rouquierAction k n []).u l = 0 :=
  ⟨rfl, rfl⟩

/-- The action of a word puts the action of its first letter on the first factor. -/
theorem rouquierAction_cons (a : Fin (n - 1) × Bool) (w : List (Fin (n - 1) × Bool)) (j : Fin n) :
    (rouquierAction k n (a :: w)).ξ j =
      ((TwistedAction.letter k n a).tensor (TwistedAction.word k n w)).ξ j :=
  rfl

/-- The higher homotopies of a word are those of its first letter and the rest. -/
theorem rouquierAction_cons_u (a : Fin (n - 1) × Bool) (w : List (Fin (n - 1) × Bool)) (l : ℕ) :
    (rouquierAction k n (a :: w)).u l =
      ((TwistedAction.letter k n a).tensor (TwistedAction.word k n w)).u l :=
  rfl

/-- The second higher homotopy of the action of any word: that of the rest of the word, plus, for
each strand, the homotopy of the first crossing followed by that of the rest at the strand it
becomes. -/
theorem rouquierAction_cons_u_two (a : Fin (n - 1) × Bool) (w : List (Fin (n - 1) × Bool))
    (m : (if a.2 then positiveEH k n a.1 else negativeEH k n a.1).carrier)
    (m' : (rouquierEH k n w).carrier) :
    (rouquierAction k n (a :: w)).u 2 (tmul _ _ m m') =
      tmul (if a.2 then positiveEH k n a.1 else negativeEH k n a.1) (rouquierEH k n w) m
          ((rouquierAction k n w).u 2 m') +
        ∑ j, tmul (if a.2 then positiveEH k n a.1 else negativeEH k n a.1) (rouquierEH k n w)
          ((TwistedAction.letter k n a).ξ j
            ((if a.2 then positiveEH k n a.1 else negativeEH k n a.1).sign m))
          ((rouquierAction k n w).ξ (Braid.BraidGroup.adjSwap n a.1 j) m') := by
  refine (tensor_u_two (TwistedAction.letter k n a) (TwistedAction.word k n w) m m').trans ?_
  rw [show (TwistedAction.letter k n a).u 2 = 0 by rcases a with ⟨i, _ | _⟩ <;> rfl]
  refine congrArg (· + _) ?_
  exact (congrArg (· + _) (BimoduleComplex.zero_tmul _ _ m')).trans (zero_add _)

/-- The homotopy of the crossing with index `m` of a braid word, at the strand that starts
at `i`. -/
def crossingXi : ∀ (w : List (Fin (n - 1) × Bool)) (_m : ℕ) (_i : Fin n),
    {f : Module.End k (rouquierEH k n w).carrier //
      IsBimodHom (rouquierEH k n w) (rouquierEH k n w) 2 (-1) f}
  | [], _, _ => ⟨0, IsBimodHom.zero _ _ _ _⟩
  | a :: w, 0, i =>
    ⟨tensorMap ((TwistedAction.letter k n a).ξ i) LinearMap.id
        (isBimodHom_xi (TwistedAction.letter k n a) i).xr fun _ _ => rfl,
      ((isBimodHom_xi (TwistedAction.letter k n a) i).tensorMap
        (IsBimodHom.id (rouquierEH k n w))).congr_deg (by norm_num) (by norm_num)⟩
  | a :: w, m + 1, i =>
    ⟨tensorMap (BimoduleComplex.sign _) (crossingXi w m (Braid.BraidGroup.adjSwap n a.1 i)).1
        (IsBimodHom.sign (if a.2 then positiveEH k n a.1 else negativeEH k n a.1)).xr
        (crossingXi w m (Braid.BraidGroup.adjSwap n a.1 i)).2.xl,
      ((IsBimodHom.sign (if a.2 then positiveEH k n a.1 else negativeEH k n a.1)).tensorMap
        (crossingXi w m (Braid.BraidGroup.adjSwap n a.1 i)).2).congr_deg (by norm_num)
          (by norm_num)⟩

/-- The homotopies of a braid word are the sums of those of its crossings. -/
theorem rouquierAction_xi_eq_sum : ∀ (w : List (Fin (n - 1) × Bool)) (i : Fin n),
    (rouquierAction k n w).ξ i = ∑ m ∈ Finset.range w.length, (crossingXi w m i).1
  | [], _ => rfl
  | a :: w, i => by
    let L := if a.2 then positiveEH k n a.1 else negativeEH k n a.1
    let X := rouquierEH k n w
    refine tensor_ext L X fun x y => ?_
    rw [List.length_cons, Finset.sum_range_succ', add_comm]
    refine (tensor_xi_tmul (TwistedAction.letter k n a) (TwistedAction.word k n w) i x y).trans
      (congrArg (_ + ·) ?_)
    refine (congrArg (tmul L X (L.sign x)) ((LinearMap.congr_fun
      (rouquierAction_xi_eq_sum w (Braid.BraidGroup.adjSwap n a.1 i)) y).trans
      (LinearMap.sum_apply _ _ y))).trans ((map_sum (tmulₗ L X (L.sign x)) _ _).trans ?_)
    exact (LinearMap.sum_apply (Finset.range w.length)
      (fun m => (crossingXi (k := k) (a :: w) (m + 1) i).1) (tmul L X x y)).symm

/-- For any number of crossings the second higher homotopy is the sum over the strands and the
pairs of crossings `m < l` of the composite of the homotopies of the two crossings at that
strand. -/
theorem rouquierAction_u_two : ∀ w : List (Fin (n - 1) × Bool),
    (rouquierAction k n w).u 2 = ∑ i, ∑ l ∈ Finset.range w.length, ∑ m ∈ Finset.range l,
      (crossingXi w m i).1 * (crossingXi w l i).1
  | [] => by
    refine Eq.trans (b := 0) rfl (Finset.sum_eq_zero fun i _ => rfl).symm
  | a :: w => by
    let L := if a.2 then positiveEH k n a.1 else negativeEH k n a.1
    let X := rouquierEH k n w
    let σ := Braid.BraidGroup.adjSwap n a.1
    let c := fun m i => (crossingXi (k := k) w m i).1
    let C : ℕ → Fin n → Module.End k (L.tensor X).carrier := fun m i => (crossingXi (a :: w) m i).1
    have happ : ∀ (Y : BimoduleComplex k n) (r : ℕ) (f : ℕ → Fin n → Module.End k Y.carrier)
        (t : Y.carrier), (∑ i, ∑ l ∈ Finset.range r, ∑ m ∈ Finset.range l, f m i * f l i) t =
          ∑ i, ∑ l ∈ Finset.range r, ∑ m ∈ Finset.range l, f m i (f l i t) := fun Y r f t => by
      simp only [LinearMap.sum_apply, Module.End.mul_apply]
    refine tensor_ext L X fun x y => ?_
    have h1 : tmul L X x ((rouquierAction k n w).u 2 y) = ∑ i, ∑ l ∈ Finset.range w.length,
        ∑ m ∈ Finset.range l, tmul L X x (c m (σ i) (c l (σ i) y)) := by
      rw [(LinearMap.congr_fun (rouquierAction_u_two w) y).trans (happ X w.length c y),
        Equiv.sum_comp σ fun i => ∑ l ∈ Finset.range w.length,
          ∑ m ∈ Finset.range l, tmul L X x (c m i (c l i y))]
      change tmulₗ L X x _ = _
      simp only [map_sum]
      rfl
    have h2 : ∀ i, tmul L X ((TwistedAction.letter k n a).ξ i (L.sign x))
        ((rouquierAction k n w).ξ (σ i) y) = ∑ l ∈ Finset.range w.length,
          tmul L X ((TwistedAction.letter k n a).ξ i (L.sign x)) (c l (σ i) y) := by
      intro i
      rw [rouquierAction_xi_eq_sum]
      exact (congrArg (tmul L X _) (LinearMap.sum_apply _ _ y)).trans (map_sum (tmulₗ L X _) _ _)
    have h3 : tmul L X x ((rouquierAction k n w).u 2 y) +
        ∑ i, tmul L X ((TwistedAction.letter k n a).ξ i (L.sign x))
          ((rouquierAction k n w).ξ (σ i) y) =
        ∑ i, ∑ l ∈ Finset.range (w.length + 1), ∑ m ∈ Finset.range l,
          C m i (C l i (tmul L X x y)) := by
      rw [add_comm, h1, Finset.sum_congr rfl fun i _ => h2 i, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_range_succ', Finset.sum_range_zero, add_zero, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_range_succ', add_comm]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun m _ => ?_) rfl
      exact congrArg (tmul L X · _) (L.sign_sign_apply x).symm
    exact (rouquierAction_cons_u_two a w x y).trans
      (h3.trans (happ (L.tensor X) (w.length + 1) C (tmul L X x y)).symm)

/-- The permutation of the action of a single crossing exchanges its strands. -/
theorem rouquierAction_singleton_perm (i : Fin (n - 1)) (b : Bool) :
    (Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk [(i, b)])))⁻¹ (lo n i) =
      hi n i := by
  rw [← Braid.strandPerm_eq_toPerm_inv]
  simp [Braid.strandPerm_cons, Braid.BraidGroup.adjSwap, lo, hi]

/-- On the full twist on two strands the second higher homotopy is not zero. -/
theorem fullTwist_u_two_ne_zero :
    ((TwistedAction.positive ℚ 2 0).tensor (TwistedAction.positive ℚ 2 0)).u 2 ≠ 0 := by
  intro h
  let M := positiveEH ℚ 2 0
  let μ : M.carrier →ₗ[ℚ] MvPolynomial (Fin 2) ℚ :=
    (mulMap ℚ 2 0 ∘ₗ LinearMap.fst ℚ
      (MvPolynomial (Fin 2) ℚ ⊗[invariants ℚ 2 0] MvPolynomial (Fin 2) ℚ)
      (MvPolynomial (Fin 2) ℚ) :)
  have hμl : ∀ (j : Fin 2) (p : (MvPolynomial (Fin 2) ℚ ⊗[invariants ℚ 2 0]
      MvPolynomial (Fin 2) ℚ) × MvPolynomial (Fin 2) ℚ),
      μ (M.xl j p) = MvPolynomial.X j * μ p := fun j p => by
    change mulMap ℚ 2 0 ((MvPolynomial.X j ⊗ₜ[invariants ℚ 2 0] 1) * p.1) =
      MvPolynomial.X j * mulMap ℚ 2 0 p.1
    rw [mulMap_mul, mulMap_tmul, mul_one]
  have hμr : ∀ (j : Fin 2) (p : (MvPolynomial (Fin 2) ℚ ⊗[invariants ℚ 2 0]
      MvPolynomial (Fin 2) ℚ) × MvPolynomial (Fin 2) ℚ),
      μ (M.xr j p) = MvPolynomial.X j * μ p := fun j p => by
    change mulMap ℚ 2 0 ((1 ⊗ₜ[invariants ℚ 2 0] MvPolynomial.X j) * p.1) =
      MvPolynomial.X j * mulMap ℚ 2 0 p.1
    rw [mulMap_mul, mulMap_tmul, one_mul]
  let F := tensorLift M M ((LinearMap.mul ℚ (MvPolynomial (Fin 2) ℚ)).compl₁₂ μ μ)
    (fun j m m' => by
      change μ (M.xr j m) * μ m' = μ m * μ (M.xl j m')
      refine (congrArg (· * μ m') (hμr j m)).trans ?_
      refine Eq.trans ?_ (congrArg (μ m * ·) (hμl j m')).symm
      ring)
  let m : M.carrier :=
    ((0 : MvPolynomial (Fin 2) ℚ ⊗[invariants ℚ 2 0] MvPolynomial (Fin 2) ℚ),
    (1 : MvPolynomial (Fin 2) ℚ))
  have hm : m ∈ M.piece (-1) 1 := by
    refine ⟨zero_mem _, ?_⟩
    change (1 : MvPolynomial (Fin 2) ℚ) ∈
      (if (1 : ℤ) - 1 = 0 then polyPiece ℚ 2 (-1 - -1) else ⊥)
    simpa using one_mem_polyPiece ℚ 2
  have hs : M.sign m = -m := by
    rw [M.sign_of_mem hm]
    simp
  have hlo : Braid.BraidGroup.adjSwap 2 (0 : Fin (2 - 1)) 0 = 1 := by decide
  have hhi : Braid.BraidGroup.adjSwap 2 (0 : Fin (2 - 1)) 1 = 0 := by decide
  have hlo' : lo 2 (0 : Fin (2 - 1)) = 0 := by decide
  have hhi' : hi 2 (0 : Fin (2 - 1)) = 1 := by decide
  obtain ⟨hp0, hp1, -, hu⟩ := positive_values (k := ℚ) (n := 2) 0
    (0 : MvPolynomial (Fin 2) ℚ ⊗[invariants ℚ 2 0] MvPolynomial (Fin 2) ℚ) 1
  rw [hlo'] at hp0
  rw [hhi'] at hp1
  let v : M.carrier := (unitMap ℚ 2 0 1, (0 : MvPolynomial (Fin 2) ℚ))
  have e0 : (TwistedAction.positive ℚ 2 0).ξ 0 m = v := hp0
  have e1 : (TwistedAction.positive ℚ 2 0).ξ 1 m = -v :=
    hp1.trans (Prod.ext rfl neg_zero.symm)
  have hv : μ v = MvPolynomial.X 0 - MvPolynomial.X 1 := by
    change mulMap ℚ 2 0 (unitMap ℚ 2 0 1) = _
    rw [unitMap_apply, mulMap_mul, mulMap_tmul, unitElement, map_sub, mulMap_tmul, mulMap_tmul,
      hlo', hhi', mul_one, one_mul, one_mul, mul_one]
  have h2 : (0 : (M.tensor M).carrier) = tmul M M (-v) (-v) + tmul M M v v := by
    have h' := tensor_u_two (TwistedAction.positive ℚ 2 0) (TwistedAction.positive ℚ 2 0) m m
    rw [h, Fin.sum_univ_two, hlo, hhi, hs, map_neg, map_neg, e0, e1, hu 2, neg_neg] at h'
    refine h'.trans ?_
    exact ((congrArg₂ (· + ·) (congrArg₂ (· + ·) (BimoduleComplex.zero_tmul _ _ m)
      (BimoduleComplex.tmul_zero _ _ m)) rfl).trans (by rw [add_zero, zero_add]))
  have h3 := congrArg F h2
  rw [map_zero, map_add] at h3
  change 0 = μ (-v) * μ (-v) + μ v * μ v at h3
  rw [map_neg, hv] at h3
  have h4 := congrArg (MvPolynomial.eval (fun j : Fin 2 => if j = 0 then (1 : ℚ) else 0)) h3
  norm_num at h4

/-- On the word of the full twist on two strands the second higher homotopy of the action does not
vanish. -/
theorem rouquierAction_u_two_ne_zero :
    (rouquierAction ℚ 2 [((0 : Fin (2 - 1)), true), (0, true)]).u 2 ≠ 0 := by
  intro h
  let a : Fin (2 - 1) × Bool := (0, true)
  let M := positiveEH ℚ 2 0
  let R := Soergel.regular ℚ 2
  let μ : M.carrier →ₗ[ℚ] MvPolynomial (Fin 2) ℚ :=
    (mulMap ℚ 2 0 ∘ₗ LinearMap.fst ℚ
      (MvPolynomial (Fin 2) ℚ ⊗[invariants ℚ 2 0] MvPolynomial (Fin 2) ℚ)
      (MvPolynomial (Fin 2) ℚ) :)
  have hμl : ∀ (j : Fin 2) (p : (MvPolynomial (Fin 2) ℚ ⊗[invariants ℚ 2 0]
      MvPolynomial (Fin 2) ℚ) × MvPolynomial (Fin 2) ℚ),
      μ (M.xl j p) = MvPolynomial.X j * μ p := fun j p => by
    change mulMap ℚ 2 0 ((MvPolynomial.X j ⊗ₜ[invariants ℚ 2 0] 1) * p.1) =
      MvPolynomial.X j * mulMap ℚ 2 0 p.1
    rw [mulMap_mul, mulMap_tmul, mul_one]
  have hμr : ∀ (j : Fin 2) (p : (MvPolynomial (Fin 2) ℚ ⊗[invariants ℚ 2 0]
      MvPolynomial (Fin 2) ℚ) × MvPolynomial (Fin 2) ℚ),
      μ (M.xr j p) = MvPolynomial.X j * μ p := fun j p => by
    change mulMap ℚ 2 0 ((1 ⊗ₜ[invariants ℚ 2 0] MvPolynomial.X j) * p.1) =
      MvPolynomial.X j * mulMap ℚ 2 0 p.1
    rw [mulMap_mul, mulMap_tmul, one_mul]
  let F : (M.tensor R).carrier →ₗ[ℚ] MvPolynomial (Fin 2) ℚ :=
    tensorLift M R ((LinearMap.mul ℚ (MvPolynomial (Fin 2) ℚ)).comp μ)
      fun j m (r : MvPolynomial (Fin 2) ℚ) => by
      change μ (M.xr j m) * r = μ m * (MvPolynomial.X j * r)
      refine (congrArg (· * r) (hμr j m)).trans ?_
      ring
  have hFl : ∀ (j : Fin 2) (t : (M.tensor R).carrier),
      F ((M.tensor R).xl j t) = MvPolynomial.X j * F t := fun j t => by
    induction t using tensor_induction with
    | tmul m r =>
      change μ (M.xl j m) * (show MvPolynomial (Fin 2) ℚ from r) =
        MvPolynomial.X j * (μ m * (show MvPolynomial (Fin 2) ℚ from r))
      refine (congrArg (· * (show MvPolynomial (Fin 2) ℚ from r)) (hμl j m)).trans ?_
      ring
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, mul_add]
  let G : (M.tensor (M.tensor R)).carrier →ₗ[ℚ] MvPolynomial (Fin 2) ℚ :=
    tensorLift M (M.tensor R) ((LinearMap.mul ℚ (MvPolynomial (Fin 2) ℚ)).compl₁₂ μ F)
      fun j m t => by
        change μ (M.xr j m) * F t = μ m * F ((M.tensor R).xl j t)
        rw [hFl]
        refine (congrArg (· * F t) (hμr j m)).trans ?_
        ring
  let m : M.carrier :=
    ((0 : MvPolynomial (Fin 2) ℚ ⊗[invariants ℚ 2 0] MvPolynomial (Fin 2) ℚ),
    (1 : MvPolynomial (Fin 2) ℚ))
  have hm : m ∈ M.piece (-1) 1 := by
    refine ⟨zero_mem _, ?_⟩
    change (1 : MvPolynomial (Fin 2) ℚ) ∈
      (if (1 : ℤ) - 1 = 0 then polyPiece ℚ 2 (-1 - -1) else ⊥)
    simpa using one_mem_polyPiece ℚ 2
  have hs : M.sign m = -m := by
    rw [M.sign_of_mem hm]
    simp
  have hlo : Braid.BraidGroup.adjSwap 2 (0 : Fin (2 - 1)) 0 = 1 := by decide
  have hhi : Braid.BraidGroup.adjSwap 2 (0 : Fin (2 - 1)) 1 = 0 := by decide
  let v : M.carrier := (unitMap ℚ 2 0 1, (0 : MvPolynomial (Fin 2) ℚ))
  obtain ⟨hp0, hp1, -, -⟩ := positive_values (k := ℚ) (n := 2) 0
    (0 : MvPolynomial (Fin 2) ℚ ⊗[invariants ℚ 2 0] MvPolynomial (Fin 2) ℚ) 1
  rw [show lo 2 (0 : Fin (2 - 1)) = 0 by decide] at hp0
  rw [show hi 2 (0 : Fin (2 - 1)) = 1 by decide] at hp1
  have e0 : (TwistedAction.positive ℚ 2 0).ξ 0 m = v := hp0
  have e1 : (TwistedAction.positive ℚ 2 0).ξ 1 m = -v :=
    hp1.trans (Prod.ext rfl neg_zero.symm)
  have hv : μ v = MvPolynomial.X 0 - MvPolynomial.X 1 := by
    change mulMap ℚ 2 0 (unitMap ℚ 2 0 1) = _
    rw [unitMap_apply, mulMap_mul, mulMap_tmul, unitElement, map_sub, mulMap_tmul, mulMap_tmul,
      show lo 2 (0 : Fin (2 - 1)) = 0 by decide, show hi 2 (0 : Fin (2 - 1)) = 1 by decide,
      mul_one, one_mul, one_mul, mul_one]
  let m' : (M.tensor R).carrier := tmul M R m (1 : MvPolynomial (Fin 2) ℚ)
  have hξ : ∀ j, F ((rouquierAction ℚ 2 [a]).ξ j m') =
      μ ((TwistedAction.positive ℚ 2 0).ξ j m) := fun j => by
    change μ ((TwistedAction.positive ℚ 2 0).ξ j m) * 1 + μ (M.sign m) * 0 = _
    rw [mul_one, mul_zero, add_zero]
  have hu : F ((rouquierAction ℚ 2 [a]).u 2 m') = 0 := by
    have h' := congrArg F (rouquierAction_cons_u_two (k := ℚ) a [] m (1 : MvPolynomial (Fin 2) ℚ))
    refine h'.trans ?_
    change F (tmul M R m (0 : MvPolynomial (Fin 2) ℚ) +
      ∑ j, tmul M R ((TwistedAction.positive ℚ 2 0).ξ j (M.sign m))
        (0 : MvPolynomial (Fin 2) ℚ)) = 0
    rw [map_add, map_sum]
    change μ m * 0 + ∑ j, μ ((TwistedAction.positive ℚ 2 0).ξ j (M.sign m)) * 0 = 0
    simp
  have h1 := congrArg G (rouquierAction_cons_u_two (k := ℚ) a [a] m m')
  rw [h] at h1
  have h2 : (0 : MvPolynomial (Fin 2) ℚ) = μ m * F ((rouquierAction ℚ 2 [a]).u 2 m') +
      ∑ j, μ ((TwistedAction.positive ℚ 2 0).ξ j (M.sign m)) *
        F ((rouquierAction ℚ 2 [a]).ξ (Braid.BraidGroup.adjSwap 2 0 j) m') := by
    refine Eq.trans ?_ (h1.trans ?_)
    · exact (map_zero G).symm
    · exact (G.map_add _ _).trans (congrArg₂ (· + ·) rfl (map_sum G _ _))
  rw [hu, Fin.sum_univ_two, hξ, hξ, hlo, hhi] at h2
  simp only [hs, map_neg, e0, e1, neg_neg, hv] at h2
  have h4 := congrArg (MvPolynomial.eval (fun j : Fin 2 => if j = 0 then (1 : ℚ) else 0)) h2
  norm_num at h4

/-- A pair of functionals that turn both actions into the multiplication by the variables gives
one on the tensor product. -/
theorem exists_evaluation {M N : BimoduleComplex k n} (μ : M.carrier →ₗ[k] MvPolynomial (Fin n) k)
    (ν : N.carrier →ₗ[k] MvPolynomial (Fin n) k)
    (hμl : ∀ j m, μ (M.xl j m) = MvPolynomial.X j * μ m)
    (hμr : ∀ j m, μ (M.xr j m) = MvPolynomial.X j * μ m)
    (hνl : ∀ j m, ν (N.xl j m) = MvPolynomial.X j * ν m)
    (hνr : ∀ j m, ν (N.xr j m) = MvPolynomial.X j * ν m) :
    ∃ F : (M.tensor N).carrier →ₗ[k] MvPolynomial (Fin n) k,
      (∀ m m', F (tmul M N m m') = μ m * ν m') ∧
      (∀ j t, F ((M.tensor N).xl j t) = MvPolynomial.X j * F t) ∧
      ∀ j t, F ((M.tensor N).xr j t) = MvPolynomial.X j * F t := by
  refine ⟨tensorLift M N ((LinearMap.mul k (MvPolynomial (Fin n) k)).compl₁₂ μ ν)
    (fun j m m' => ?_), fun m m' => rfl, fun j t => ?_, fun j t => ?_⟩
  · change μ (M.xr j m) * ν m' = μ m * ν (N.xl j m')
    rw [hμr, hνl]
    ring
  · induction t using tensor_induction with
    | tmul m m' =>
      change μ (M.xl j m) * ν m' = MvPolynomial.X j * (μ m * ν m')
      rw [hμl, mul_assoc]
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, mul_add]
  · induction t using tensor_induction with
    | tmul m m' =>
      change μ m * ν (N.xr j m') = MvPolynomial.X j * (μ m * ν m')
      rw [hνr, mul_left_comm]
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, mul_add]

/-- The product is bracketed from the right: on the word `σ₁⁻¹ σ₂⁻¹ σ₂⁻¹` the third higher
homotopy weights the first two crossings at their common strand by the variables of that strand
before, between and after the whole word. -/
theorem rouquierAction_u_three_right :
    ∃ G : (rouquierEH ℚ 3 [((0 : Fin (3 - 1)), false), (1, false), (1, false)]).carrier →ₗ[ℚ]
        MvPolynomial (Fin 3) ℚ,
      (∀ (p : (negativeEH ℚ 3 0).carrier) (q r : (negativeEH ℚ 3 1).carrier)
          (f : MvPolynomial (Fin 3) ℚ),
        G (tmul (negativeEH ℚ 3 0) ((negativeEH ℚ 3 1).tensor
            ((negativeEH ℚ 3 1).tensor (Soergel.regular ℚ 3))) p
          (tmul (negativeEH ℚ 3 1) ((negativeEH ℚ 3 1).tensor (Soergel.regular ℚ 3)) q
            (tmul (negativeEH ℚ 3 1) (Soergel.regular ℚ 3) r f))) =
          (show MvPolynomial (Fin 3) ℚ from p.1) * (show MvPolynomial (Fin 3) ℚ from q.1) *
            mulMap ℚ 3 1 r.2 * f) ∧
      G ((rouquierAction ℚ 3 [((0 : Fin (3 - 1)), false), (1, false), (1, false)]).u 3
        (tmul (negativeEH ℚ 3 0) ((negativeEH ℚ 3 1).tensor
            ((negativeEH ℚ 3 1).tensor (Soergel.regular ℚ 3)))
          ((0 : MvPolynomial (Fin 3) ℚ), (1 : MvPolynomial (Fin 3) ℚ) ⊗ₜ[invariants ℚ 3 0] 1)
          (tmul (negativeEH ℚ 3 1) ((negativeEH ℚ 3 1).tensor (Soergel.regular ℚ 3))
            ((0 : MvPolynomial (Fin 3) ℚ), (1 : MvPolynomial (Fin 3) ℚ) ⊗ₜ[invariants ℚ 3 1] 1)
            (tmul (negativeEH ℚ 3 1) (Soergel.regular ℚ 3)
              ((0 : MvPolynomial (Fin 3) ℚ), (1 : MvPolynomial (Fin 3) ℚ) ⊗ₜ[invariants ℚ 3 1] 1)
              (1 : MvPolynomial (Fin 3) ℚ))))) =
        MvPolynomial.X 0 + 2 * MvPolynomial.X 1 := by
  let P := MvPolynomial (Fin 3) ℚ
  let R := Soergel.regular ℚ 3
  let A := negativeEH ℚ 3 0
  let B := negativeEH ℚ 3 1
  let μ (i : Fin (3 - 1)) : (negativeEH ℚ 3 i).carrier →ₗ[ℚ] P :=
    (LinearMap.fst ℚ P (P ⊗[invariants ℚ 3 i] P) :)
  let μc : B.carrier →ₗ[ℚ] P :=
    (mulMap ℚ 3 1 ∘ₗ LinearMap.snd ℚ P (P ⊗[invariants ℚ 3 1] P) :)
  obtain ⟨F, hF, hFl, hFr⟩ := exists_evaluation (M := B) (N := R) μc LinearMap.id
    (fun j (p : P × (P ⊗[invariants ℚ 3 1] P)) => by
      change mulMap ℚ 3 1 ((MvPolynomial.X j ⊗ₜ[invariants ℚ 3 1] 1) * p.2) = _
      rw [mulMap_mul, mulMap_tmul, mul_one]; rfl)
    (fun j (p : P × (P ⊗[invariants ℚ 3 1] P)) => by
      change mulMap ℚ 3 1 ((1 ⊗ₜ[invariants ℚ 3 1] MvPolynomial.X j) * p.2) = _
      rw [mulMap_mul, mulMap_tmul, one_mul]; rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)
  obtain ⟨F', hF', hF'l, hF'r⟩ := exists_evaluation (M := B) (N := B.tensor R) (μ 1) F
    (fun _ _ => rfl) (fun _ _ => rfl) hFl hFr
  obtain ⟨G, hG, -, -⟩ := exists_evaluation (M := A) (N := B.tensor (B.tensor R)) (μ 0) F'
    (fun _ _ => rfl) (fun _ _ => rfl) hF'l hF'r
  refine ⟨G, fun p q r f => (hG _ _).trans ?_, ?_⟩
  · exact (congrArg (μ 0 p * ·) ((hF' _ _).trans (congrArg (μ 1 q * ·) (hF r f)))).trans
      ((mul_assoc _ _ _).symm.trans (mul_assoc _ _ _).symm)
  let m (i : Fin (3 - 1)) : (negativeEH ℚ 3 i).carrier :=
    ((0 : P), (1 : P) ⊗ₜ[invariants ℚ 3 i] 1)
  have hs : ∀ i, (negativeEH ℚ 3 i).sign (m i) = m i := fun i => by
    have hm : m i ∈ (negativeEH ℚ 3 i).piece (-1) 0 := by
      refine ⟨zero_mem _, ?_⟩
      change (1 : P) ⊗ₜ[invariants ℚ 3 i] (1 : P) ∈
        (if (0 : ℤ) = 0 then soergelPiece ℚ 3 i (-1 + 1) else ⊥)
      rw [if_pos rfl]
      exact Submodule.subset_span ⟨0, 1, 1, one_mem_polyPiece ℚ 3,
        by simpa using one_mem_polyPiece ℚ 3, rfl⟩
    rw [(negativeEH ℚ 3 i).sign_of_mem hm]
    simp
  have hξ : ∀ i j, μ i ((TwistedAction.negative ℚ 3 i).ξ j (m i)) = crossingCoeff i j • 1 :=
    fun i j => by
      change crossingCoeff i j • mulMap ℚ 3 i ((1 : P) ⊗ₜ[invariants ℚ 3 i] 1) = _
      rw [mulMap_tmul, mul_one]
  let c : (B.tensor R).carrier := tmul B R (m 1) (1 : P)
  let t : (B.tensor (B.tensor R)).carrier := tmul B (B.tensor R) (m 1) c
  let N := TwistedAction.negative ℚ 3 1
  let W := N.tensor (TwistedAction.regular ℚ 3)
  let S := N.tensor W
  have hSξ : ∀ j, F' (S.ξ j t) = crossingCoeff 1 j • 1 := fun j => by
    have h1 := congrArg F' (tensor_xi_tmul N W j (m 1) c)
    refine h1.trans ?_
    have hc : F c = 1 := by
      refine (hF _ _).trans ?_
      change mulMap ℚ 3 1 ((1 : P) ⊗ₜ[invariants ℚ 3 1] 1) * 1 = 1
      rw [mulMap_tmul, mul_one, mul_one]
    rw [map_add, hF', hF', hξ, hs, hc, mul_one, show μ 1 (m 1) = 0 from rfl, zero_mul, add_zero]
  rw [rouquierAction_cons_u]
  refine (congrArg G (tensor_u_three (TwistedAction.letter ℚ 3 ((0 : Fin (3 - 1)), false))
    (TwistedAction.word ℚ 3 [((1 : Fin (3 - 1)), false), (1, false)]) (m 0) t)).trans ?_
  let v (j : Fin 3) : A.carrier := (TwistedAction.negative ℚ 3 0).ξ j (m 0)
  let y (j : Fin 3) : (B.tensor (B.tensor R)).carrier := S.ξ (Braid.BraidGroup.adjSwap 3 0 j) t
  let σ := Braid.strandPerm [((1 : Fin (3 - 1)), false), (1, false)]
  have hterm : ∀ j, μ 0 (v j) * F' ((B.tensor (B.tensor R)).xr
        (σ (Braid.BraidGroup.adjSwap 3 0 j)) (y j)) +
      μ 0 (A.xr (Braid.BraidGroup.adjSwap 3 0 j) (v j)) * F' (y j) +
      μ 0 (A.xl j (v j)) * F' (y j) =
      (MvPolynomial.X j + MvPolynomial.X (Braid.BraidGroup.adjSwap 3 0 j) +
        MvPolynomial.X (σ (Braid.BraidGroup.adjSwap 3 0 j))) *
        ((crossingCoeff 0 j • 1) * (crossingCoeff 1 (Braid.BraidGroup.adjSwap 3 0 j) • 1)) := by
    intro j
    rw [← hξ 0 j, ← hSξ, hF'r, show μ 0 (A.xr _ (v j)) = MvPolynomial.X _ * μ 0 (v j) from rfl,
      show μ 0 (A.xl j (v j)) = MvPolynomial.X j * μ 0 (v j) from rfl]
    ring
  have hsum : ∀ j, G (tmul A (B.tensor (B.tensor R)) (v j) ((B.tensor (B.tensor R)).xr
        (σ (Braid.BraidGroup.adjSwap 3 0 j)) (y j)) +
      tmul A (B.tensor (B.tensor R)) (A.xr (Braid.BraidGroup.adjSwap 3 0 j) (v j)) (y j) +
      tmul A (B.tensor (B.tensor R)) (A.xl j (v j)) (y j)) = _ := fun j =>
    ((map_add G _ _).trans (congrArg₂ (· + ·) ((map_add G _ _).trans
      (congrArg₂ (· + ·) (hG _ _) (hG _ _))) (hG _ _))).trans (hterm j)
  refine ((map_add G _ _).trans ((congrArg₂ (· + ·) ((map_add G _ _).trans
      ((congrArg₂ (· + ·) ?_ ((hG _ _).trans (zero_mul _))).trans (add_zero 0)))
    ((map_sum G _ _).trans (Finset.sum_congr rfl fun j _ => ?_))).trans (zero_add _))).trans
    (b := ∑ j, (MvPolynomial.X j + MvPolynomial.X (Braid.BraidGroup.adjSwap 3 0 j) +
      MvPolynomial.X (σ (Braid.BraidGroup.adjSwap 3 0 j))) *
      ((crossingCoeff 0 j • 1) * (crossingCoeff 1 (Braid.BraidGroup.adjSwap 3 0 j) • 1))) ?_
  · exact (congrArg G (BimoduleComplex.zero_tmul _ _ _)).trans (map_zero G)
  · refine Eq.trans ?_ (hsum j)
    refine congrArg G ?_
    let e := (TwistedAction.negative ℚ 3 0).ξ j (A.sign (m 0))
    change tmul A (B.tensor (B.tensor R)) e _ + tmul A (B.tensor (B.tensor R)) (A.xr _ e) _ +
      tmul A (B.tensor (B.tensor R)) (A.xl j e) _ = _
    simp only [e]
    rw [hs]
    rfl
  have h1 : ∀ j, σ j = j := by decide
  have h2 : ∀ j, crossingCoeff (0 : Fin (3 - 1)) j = ![1, -1, 0] j := by decide
  have h3 : ∀ j, crossingCoeff (1 : Fin (3 - 1)) j = ![0, 1, -1] j := by decide
  have h4 : ∀ j, Braid.BraidGroup.adjSwap 3 (0 : Fin (3 - 1)) j = ![1, 0, 2] j := by decide
  simp [Fin.sum_univ_three, h1, h2, h3, h4]
  ring

/-- An action with higher homotopies for every index restricts to a module over the algebra
`A_w` of the source, with `u 1, …, u n`, and such a module is determined by its `ξ` and these. -/
theorem exists_restrict {M : BimoduleComplex k n} {σ : Equiv.Perm (Fin n)}
    (T : TwistedAction M σ) : ∃! S : TwistedAction M σ n,
      S.ξ = T.ξ ∧ ∀ l, 1 ≤ l → l ≤ n → S.u l = T.u l := by
  have hA := T.isTwistedAction
  refine ⟨{ ξ := T.ξ
            u := fun l => if l ≤ n then T.u l else 0
            isTwistedAction :=
              { x_x := hA.x_x, y_y := hA.y_y, x_y := hA.x_y, map_symmetric := hA.map_symmetric
                x_d := hA.x_d, y_d := hA.y_d
                x_ξ := hA.x_ξ, y_ξ := hA.y_ξ
                x_u := fun i l => ?_
                y_u := fun i l => ?_
                u_u := fun l m => ?_
                u_ξ := fun l i => ?_
                d_d := hA.d_d, ξ_sq := hA.ξ_sq, ξ_ξ := hA.ξ_ξ, d_ξ := hA.d_ξ
                u_zero := by rw [if_pos (Nat.zero_le n)]; exact hA.u_zero
                u_eq_zero := fun l hl => if_neg (not_le.mpr (Nat.cast_lt.mp hl))
                x_deg := fun _ => trivial
                y_deg := fun _ => trivial
                d_deg := trivial
                ξ_deg := fun _ => trivial
                u_deg := fun _ => trivial
                d_u := fun l hl => ?_ }
            hasBidegree_ξ := T.hasBidegree_ξ
            hasBidegree_u := fun l => ?_ }, ⟨rfl, fun l _ hl => if_pos hl⟩, ?_⟩
  · split_ifs
    exacts [hA.x_u i l, Commute.zero_right _]
  · split_ifs
    exacts [hA.y_u i l, Commute.zero_right _]
  · split_ifs
    exacts [hA.u_u l m, Commute.zero_right _, Commute.zero_left _, Commute.zero_left _]
  · split_ifs
    exacts [hA.u_ξ l i, Commute.zero_left _]
  · rw [if_pos (Nat.cast_le.mp hl)]
    exact hA.d_u l le_top
  · split_ifs
    exacts [T.hasBidegree_u l, BimoduleComplex.hasBidegree_zero]
  · rintro ⟨ξ, u, hS, _, _⟩ ⟨rfl, hu⟩
    have hu' : u = fun l => if l ≤ n then T.u l else 0 := funext fun l => by
      rcases Nat.eq_zero_or_pos l with rfl | hl
      · rw [if_pos (Nat.zero_le n)]
        exact hS.u_zero.trans hA.u_zero.symm
      rcases le_or_gt l n with h | h
      · rw [if_pos h]
        exact hu l hl h
      · rw [if_neg (not_le.mpr h)]
        exact hS.u_eq_zero l (Nat.cast_lt.mpr h)
    subst hu'
    rfl

/-- The Rouquier complex of a braid word is a module over the algebra `A_w` of the source. -/
theorem nonempty_rouquier_module (w : List (Fin (n - 1) × Bool)) :
    Nonempty (TwistedAction (rouquierEH k n w)
      (Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk w)))⁻¹ n) :=
  let ⟨S, _⟩ := exists_restrict (rouquierAction k n w)
  ⟨S⟩

/-- The product of two modules over the algebras of the source, with `u 1, …, u n`, is again
one, and it is the restriction of the product of any two actions that restrict to the factors. -/
theorem tensor_module {M N : BimoduleComplex k n} {σ τ : Equiv.Perm (Fin n)}
    (S : TwistedAction M σ) (T : TwistedAction N τ) (S' : TwistedAction M σ n)
    (T' : TwistedAction N τ n) (hSξ : S'.ξ = S.ξ) (hTξ : T'.ξ = T.ξ)
    (hS : ∀ l : ℕ, l ≤ n → S'.u l = S.u l) (hT : ∀ l : ℕ, l ≤ n → T'.u l = T.u l) :
    (S'.tensor T').ξ = (S.tensor T).ξ ∧
      (∀ l : ℕ, l ≤ n → (S'.tensor T').u l = (S.tensor T).u l) ∧
      ∀ l : ℕ, n < l → (S'.tensor T').u l = 0 := by
  refine ⟨?_, fun l hl => ?_, fun l hl =>
    (S'.tensor T').isTwistedAction.u_eq_zero l (Nat.cast_lt.mpr hl)⟩
  · funext i
    exact tensor_ext _ _ fun m m' => by
      change tmul M N (S'.ξ i m) m' + tmul M N (M.sign m) (T'.ξ (σ i) m') =
        tmul M N (S.ξ i m) m' + tmul M N (M.sign m) (T.ξ (σ i) m')
      rw [hSξ, hTξ]
  · rw [TwistedAction.tensor_u _ _ le_top, TwistedAction.tensor_u _ _ (Nat.cast_le.mpr hl)]
    simp only [tensorHigher, hSξ, hTξ, hS l hl, hT l hl]

/-- The mixed term of the product of two crossings survives in a module over the algebra of the
source for two strands, whose last higher homotopy is `u 2`. -/
theorem exists_module_tensor_u_two_ne_zero :
    ∃ S : TwistedAction (positiveEH ℚ 2 0) (Braid.BraidGroup.adjSwap 2 0) (2 : ℕ),
      (S.tensor S).u 2 ≠ 0 := by
  obtain ⟨S, ⟨hξ, hu⟩, -⟩ := exists_restrict (TwistedAction.positive ℚ 2 0)
  refine ⟨S, fun h => fullTwist_u_two_ne_zero ?_⟩
  have hu' : ∀ l : ℕ, l ≤ 2 → S.u l = (TwistedAction.positive ℚ 2 0).u l := fun l hl =>
    (Nat.eq_zero_or_pos l).elim (fun h0 => by
      rw [h0]; exact S.isTwistedAction.u_zero.trans rfl) fun h0 => hu l h0 hl
  rw [← (tensor_module _ _ S S hξ hξ hu' hu').2.1 2 le_rfl]
  exact h

/-- The value of the second homotopy of the full twist on two strands: it takes `1 ⊗ 1` of the
top terms to twice `b* 1 ⊗ b* 1`. -/
theorem fullTwist_u_two_value :
    ((TwistedAction.positive ℚ 2 0).tensor (TwistedAction.positive ℚ 2 0)).u 2
      (tmul (positiveEH ℚ 2 0) (positiveEH ℚ 2 0)
        ((0 : MvPolynomial (Fin 2) ℚ ⊗[invariants ℚ 2 0] MvPolynomial (Fin 2) ℚ),
          (1 : MvPolynomial (Fin 2) ℚ))
        ((0 : MvPolynomial (Fin 2) ℚ ⊗[invariants ℚ 2 0] MvPolynomial (Fin 2) ℚ),
          (1 : MvPolynomial (Fin 2) ℚ))) =
      2 • tmul (positiveEH ℚ 2 0) (positiveEH ℚ 2 0)
        (unitMap ℚ 2 0 1, (0 : MvPolynomial (Fin 2) ℚ))
        (unitMap ℚ 2 0 1, (0 : MvPolynomial (Fin 2) ℚ)) := by
  let M := positiveEH ℚ 2 0
  let m : M.carrier :=
    ((0 : MvPolynomial (Fin 2) ℚ ⊗[invariants ℚ 2 0] MvPolynomial (Fin 2) ℚ),
    (1 : MvPolynomial (Fin 2) ℚ))
  let v : M.carrier := (unitMap ℚ 2 0 1, (0 : MvPolynomial (Fin 2) ℚ))
  have hm : m ∈ M.piece (-1) 1 := by
    refine ⟨zero_mem _, ?_⟩
    change (1 : MvPolynomial (Fin 2) ℚ) ∈
      (if (1 : ℤ) - 1 = 0 then polyPiece ℚ 2 (-1 - -1) else ⊥)
    simpa using one_mem_polyPiece ℚ 2
  have hs : M.sign m = -m := by
    rw [M.sign_of_mem hm]
    simp
  have hlo : Braid.BraidGroup.adjSwap 2 (0 : Fin (2 - 1)) 0 = 1 := by decide
  have hhi : Braid.BraidGroup.adjSwap 2 (0 : Fin (2 - 1)) 1 = 0 := by decide
  obtain ⟨hp0, hp1, -, hu⟩ := positive_values (k := ℚ) (n := 2) 0
    (0 : MvPolynomial (Fin 2) ℚ ⊗[invariants ℚ 2 0] MvPolynomial (Fin 2) ℚ) 1
  rw [show lo 2 (0 : Fin (2 - 1)) = 0 by decide] at hp0
  rw [show hi 2 (0 : Fin (2 - 1)) = 1 by decide] at hp1
  have e0 : (TwistedAction.positive ℚ 2 0).ξ 0 m = v := hp0
  have e1 : (TwistedAction.positive ℚ 2 0).ξ 1 m = -v :=
    hp1.trans (Prod.ext rfl neg_zero.symm)
  have hneg : tmul M M (-v) (-v) = tmul M M v v := by
    exact (LinearMap.map_neg₂ (tmulₗ M M) v (-v)).trans
      ((congrArg Neg.neg (map_neg (tmulₗ M M v) v)).trans (neg_neg _))
  have h' := tensor_u_two (TwistedAction.positive ℚ 2 0) (TwistedAction.positive ℚ 2 0) m m
  rw [Fin.sum_univ_two, hlo, hhi, hs, map_neg, map_neg, e0, e1, hu 2, neg_neg, hneg] at h'
  refine h'.trans ((congrArg (· + (tmul M M v v + tmul M M v v)) ?_).trans
    ((zero_add _).trans (two_nsmul _).symm))
  exact (congrArg₂ (· + ·) (BimoduleComplex.zero_tmul _ _ m)
    (BimoduleComplex.tmul_zero _ _ m)).trans (add_zero 0)

section ThreeFactors

variable {A B C : BimoduleComplex k n} {ρ σ τ : Equiv.Perm (Fin n)}
  (R : TwistedAction A ρ) (S : TwistedAction B σ) (T : TwistedAction C τ)

/-- On three factors bracketed from the right, the homotopies are the sum over the factors, each
relabelled by the permutations of the factors before it. -/
theorem tensor_three_xi (i : Fin n) (a : A.carrier) (b : B.carrier) (c : C.carrier) :
    (R.tensor (S.tensor T)).ξ i (tmul A (B.tensor C) a (tmul B C b c)) =
      tmul A (B.tensor C) (R.ξ i a) (tmul B C b c) +
        (tmul A (B.tensor C) (A.sign a) (tmul B C (S.ξ (ρ i) b) c) +
          tmul A (B.tensor C) (A.sign a) (tmul B C (B.sign b) (T.ξ (σ (ρ i)) c))) :=
  ((tensor_xi_tmul R (S.tensor T) i a (tmul B C b c)).trans
    (congrArg (tmul A (B.tensor C) (R.ξ i a) (tmul B C b c) + ·)
      ((congrArg (tmul A (B.tensor C) (A.sign a)) (tensor_xi_tmul S T (ρ i) b c)).trans
        (map_add (tmulₗ A (B.tensor C) _) _ _))))

/-- If the second homotopies of the three factors vanish, that of the product is the sum over the
three pairs of factors of the products of their homotopies. -/
theorem tensor_three_u_two (hR : R.u 2 = 0) (hS : S.u 2 = 0) (hT : T.u 2 = 0)
    (a : A.carrier) (b : B.carrier) (c : C.carrier) :
    (R.tensor (S.tensor T)).u 2 (tmul A (B.tensor C) a (tmul B C b c)) =
      ∑ j, tmul A (B.tensor C) a (tmul B C (S.ξ j (B.sign b)) (T.ξ (σ j) c)) +
        ∑ i, (tmul A (B.tensor C) (R.ξ i (A.sign a)) (tmul B C (S.ξ (ρ i) b) c) +
          tmul A (B.tensor C) (R.ξ i (A.sign a))
            (tmul B C (B.sign b) (T.ξ (σ (ρ i)) c))) := by
  refine (tensor_u_two R (S.tensor T) a (tmul B C b c)).trans ?_
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun i _ =>
    (congrArg (tmul A (B.tensor C) (R.ξ i (A.sign a))) (tensor_xi_tmul S T (ρ i) b c)).trans
      (map_add (tmulₗ A (B.tensor C) _) _ _))
  rw [hR]
  refine (congrArg₂ (· + ·) (BimoduleComplex.zero_tmul _ _ _) ?_).trans (zero_add _)
  refine (congrArg (tmul A (B.tensor C) a) ((tensor_u_two S T b c).trans ?_)).trans
    (map_sum (tmulₗ A (B.tensor C) a) _ _)
  rw [hS, hT]
  exact (congrArg (· + _) ((congrArg₂ (· + ·) (BimoduleComplex.zero_tmul _ _ c)
    (BimoduleComplex.tmul_zero _ _ b)).trans (add_zero 0))).trans (zero_add _)

/-- The two bracketings of three factors have homotopies of the same twist. -/
theorem tensor_assoc_perm (R : TwistedAction A ρ) (S : TwistedAction B σ)
    (T : TwistedAction C τ) :
    Nonempty (TwistedAction ((A.tensor B).tensor C) (τ * σ * ρ)) ∧
      Nonempty (TwistedAction (A.tensor (B.tensor C)) (τ * σ * ρ)) :=
  ⟨⟨((R.tensor S).tensor T).cast (mul_assoc τ σ ρ).symm⟩, ⟨R.tensor (S.tensor T)⟩⟩

/-- The tensor product is associative up to homotopy: the associator carries the `ξ` of one
bracketing to those of the other and each `u` to one differing by the boundary of a bimodule
map. -/
theorem tensor_assoc (i : Fin n) (l : ℕ) :
    (assocEquiv A B C).conjAlgEquiv k (((R.tensor S).tensor T).ξ i) =
        (R.tensor (S.tensor T)).ξ i ∧
      ∃ H : Module.End k (A.tensor (B.tensor C)).carrier,
        H ∈ (A.tensor (B.tensor C)).biCentralizer ∧
        (A.tensor (B.tensor C)).HasBidegree H (2 * l) (-3) ∧
        (assocEquiv A B C).conjAlgEquiv k (((R.tensor S).tensor T).u l) -
            (R.tensor (S.tensor T)).u l =
          (A.tensor (B.tensor C)).d * H + H * (A.tensor (B.tensor C)).d := by
  refine ⟨FurtherTheory.assoc_tensorHomotopy R.isTwistedAction S.isTwistedAction
    T.isTwistedAction (R.tensor S).isTwistedAction (S.tensor T).isTwistedAction i, ?_⟩
  rw [TwistedAction.tensor_u _ _ le_top, TwistedAction.tensor_u _ _ le_top]
  exact FurtherTheory.exists_assoc_tensorHigher R.isTwistedAction S.isTwistedAction
    T.isTwistedAction (R.tensor S).isTwistedAction (S.tensor T).isTwistedAction R.hasBidegree_ξ
    S.hasBidegree_ξ T.hasBidegree_ξ (TwistedAction.tensor_u _ _ le_top)
    (TwistedAction.tensor_u _ _ le_top)

/-- The homotopies on the other bracketing of three factors are given by the same terms. -/
theorem tensor_three_xi_left (i : Fin n) (a : A.carrier) (b : B.carrier) (c : C.carrier) :
    ((R.tensor S).tensor T).ξ i (tmul (A.tensor B) C (tmul A B a b) c) =
      tmul (A.tensor B) C (tmul A B (R.ξ i a) b) c +
        tmul (A.tensor B) C (tmul A B (A.sign a) (S.ξ (ρ i) b)) c +
          tmul (A.tensor B) C ((A.tensor B).sign (tmul A B a b)) (T.ξ (σ (ρ i)) c) :=
  ((tensor_xi_tmul (R.tensor S) T i (tmul A B a b) c).trans
    (congrArg (· + _) ((congrArg (fun z => tmul (A.tensor B) C z c)
      (tensor_xi_tmul R S i a b)).trans (LinearMap.map_add₂ (tmulₗ (A.tensor B) C) _ _ _))))

/-- On the other bracketing the second homotopy consists of the same three pairs. -/
theorem tensor_three_u_two_left (hR : R.u 2 = 0) (hS : S.u 2 = 0) (hT : T.u 2 = 0)
    (a : A.carrier) (b : B.carrier) (c : C.carrier) :
    ((R.tensor S).tensor T).u 2 (tmul (A.tensor B) C (tmul A B a b) c) =
      ∑ i, tmul (A.tensor B) C (tmul A B (R.ξ i (A.sign a)) (S.ξ (ρ i) b)) c +
        ∑ i, tmul (A.tensor B) C ((R.tensor S).ξ i ((A.tensor B).sign (tmul A B a b)))
          (T.ξ (σ (ρ i)) c) := by
  refine (tensor_u_two (R.tensor S) T (tmul A B a b) c).trans (congrArg₂ (· + ·) ?_ rfl)
  rw [hT]
  refine ((congrArg (_ + ·) (BimoduleComplex.tmul_zero _ _ _)).trans (add_zero _)).trans ?_
  refine (congrArg (fun z => tmul (A.tensor B) C z c) ((tensor_u_two R S a b).trans ?_)).trans
    (LinearMap.map_sum₂ (tmulₗ (A.tensor B) C) _ _ _)
  rw [hR, hS]
  exact (congrArg (· + _) ((congrArg₂ (· + ·) (BimoduleComplex.zero_tmul _ _ b)
    (BimoduleComplex.tmul_zero _ _ a)).trans (add_zero 0))).trans (zero_add _)

end ThreeFactors

/-- The differential `d + ∑ y i ξ i` with polynomial coefficients. -/
def yDifferential {M : BimoduleComplex k n} {σ : Equiv.Perm (Fin n)} (S : TwistedAction M σ) :
    Module.End k (MvPolynomial (Fin n) k ⊗[k] M.carrier) :=
  TensorProduct.map LinearMap.id M.d +
    ∑ i, TensorProduct.map (LinearMap.mulLeft k (MvPolynomial.X i)) (S.ξ i)

/-- The curvature of the y-ification. -/
theorem yDifferential_sq {M : BimoduleComplex k n} {σ : Equiv.Perm (Fin n)}
    (S : TwistedAction M σ) : yDifferential S * yDifferential S =
      ∑ i, TensorProduct.map (LinearMap.mulLeft k (MvPolynomial.X i)) (M.xl i - M.xr (σ i)) := by
  have h : yDifferential S = extensionDifferential id M.d S.ξ := by
    refine TensorProduct.ext' fun p m => ?_
    simp only [yDifferential, extensionDifferential, LinearMap.add_apply, LinearMap.sum_apply,
      Module.End.mul_apply, scalarEnd_tmul, coeffMulX, coeffEnd_tmul, TensorProduct.map_tmul, id,
      LinearMap.id_apply]
  rw [h, extensionDifferential_mul_self S.isTwistedAction]
  refine Finset.sum_congr rfl fun i _ => TensorProduct.ext' fun p m => rfl

/-- The y-ification of a tensor product is the tensor product of the y-ifications: the differential
of the first factor plus, with the sign of the first factor, that of the second, whose variable
`y (σ i)` is the variable `y i` of the product. -/
theorem tensor_yDifferential {M N : BimoduleComplex k n} {σ τ : Equiv.Perm (Fin n)}
    (S : TwistedAction M σ) (T : TwistedAction N τ) (p : MvPolynomial (Fin n) k) (m : M.carrier)
    (m' : N.carrier) :
    yDifferential (S.tensor T) (p ⊗ₜ[k] tmul M N m m') =
      TensorProduct.map LinearMap.id ((tmulₗ M N).flip m') (yDifferential S (p ⊗ₜ[k] m)) +
        TensorProduct.map (MvPolynomial.rename σ.symm).toLinearMap (tmulₗ M N (M.sign m))
          (yDifferential T (MvPolynomial.rename σ p ⊗ₜ[k] m')) := by
  have hD : ∀ {P : BimoduleComplex k n} {ρ : Equiv.Perm (Fin n)} (U : TwistedAction P ρ)
      (q : MvPolynomial (Fin n) k) (v : P.carrier),
      yDifferential U (q ⊗ₜ[k] v) = q ⊗ₜ[k] P.d v + ∑ i, (MvPolynomial.X i * q) ⊗ₜ[k] U.ξ i v :=
    fun U q v => by
      simp only [yDifferential, LinearMap.add_apply, LinearMap.sum_apply, TensorProduct.map_tmul,
        LinearMap.mulLeft_apply, LinearMap.id_apply]
  rw [hD, hD, hD, map_add, map_add, map_sum, map_sum,
    ← Equiv.sum_comp σ (fun j => TensorProduct.map (MvPolynomial.rename σ.symm).toLinearMap
      (tmulₗ M N (M.sign m)) _)]
  simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.flip_apply,
    AlgHom.toLinearMap_apply, map_mul, MvPolynomial.rename_X, MvPolynomial.rename_rename,
    Equiv.symm_apply_apply, Equiv.symm_comp_self, MvPolynomial.rename_id_apply]
  rw [add_add_add_comm, ← Finset.sum_add_distrib, ← TensorProduct.tmul_add]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ => ?_)
  rw [← TensorProduct.tmul_add]
  rfl

section Uniqueness

/-- Rouquier complexes of words of one braid have no chain maps of other homological degrees than
`0`, up to homotopy. -/
theorem nullHom_rouquierEH {w w' : List (Fin (n - 1) × Bool)}
    (h : Braid.BraidGroup.mk n (FreeGroup.mk w) = Braid.BraidGroup.mk n (FreeGroup.mk w'))
    {a b : ℤ} (hb : b ≠ 0) : NullHom (rouquierEH k n w) (rouquierEH k n w') a b := by
  have hR : NullHom (Soergel.regular k n) (Soergel.regular k n) a b := fun f hf => by
    rw [eq_zero_of_hasBidegree_regular hb hf.mem]
    exact IsNullHtpy.zero _ _ a b
  refine NullHom.of_htpyEquiv_right (rouquierEH_htpyEquiv_of_mk_eq k n w w' h) ?_
  have e := HtpyEquiv.rightUnit (rouquierEH k n w)
  exact NullHom.of_htpyEquiv_right e (NullHom.of_htpyEquiv_left e
    ((isInvertible_rouquierEH k n w).nullHom_tensorLeft_iff.mpr hR))

variable {M N : BimoduleComplex k n} {σ : Equiv.Perm (Fin n)}

/-- The commutator `D' F - ε F D` of the power series `F = ∑ y^α F α` with the differentials
`D = d + ∑ y i ξ i` of two twisted actions. -/
def yCommutator (S : TwistedAction M σ) (T : TwistedAction N σ) (ε : k)
    (F : (Fin n →₀ ℕ) → M.carrier →ₗ[k] N.carrier) (α : Fin n →₀ ℕ) : M.carrier →ₗ[k] N.carrier :=
  N.d ∘ₗ F α + ∑ i ∈ α.support, T.ξ i ∘ₗ F (α - Finsupp.single i 1) -
    ε • (F α ∘ₗ M.d + ∑ i ∈ α.support, F (α - Finsupp.single i 1) ∘ₗ S.ξ i)

/-- The power series `F` of bimodule maps is a morphism of twisted actions up to homotopy: it
commutes with the differentials `d + ∑ y i ξ i` and, up to homotopies, with the operators
`u l + ∑ i, hTwo l (x i) (x' (σ i)) ∂/∂y i`. -/
def IsActionMap (S : TwistedAction M σ) (T : TwistedAction N σ)
    (F : (Fin n →₀ ℕ) → M.carrier →ₗ[k] N.carrier) : Prop :=
  (∀ α, IsBimodHom M N (2 * α.degree) (-2 * α.degree) (F α)) ∧ yCommutator S T 1 F = 0 ∧
    ∀ l : ℕ, ∃ H : (Fin n →₀ ℕ) → M.carrier →ₗ[k] N.carrier,
      (∀ α, IsBimodHom M N (2 * l + 2 * α.degree) (-3 - 2 * α.degree) (H α)) ∧
        ∀ α, T.u l ∘ₗ F α - F α ∘ₗ S.u l +
          ∑ i, (α i + 1) • hTwo l (N.xl i) (N.xr (σ i)) ∘ₗ F (α + Finsupp.single i 1) =
            yCommutator S T (-1) H α

theorem yCommutator_eq (S : TwistedAction M σ) (T : TwistedAction N σ) (ε : k)
    (F : (Fin n →₀ ℕ) → M.carrier →ₗ[k] N.carrier) : yCommutator S T ε F =
      FurtherTheory.seriesLeft N.d T.ξ F - ε • FurtherTheory.seriesRight M.d S.ξ F :=
  funext fun α => by
    rw [Pi.sub_apply, Pi.smul_apply, FurtherTheory.seriesLeft_apply,
      FurtherTheory.seriesRight_apply]
    rfl

theorem exists_isActionMap (S : TwistedAction M σ) (T : TwistedAction N σ)
    (hMN : ∀ a b : ℤ, b < 0 → NullHom M N a b) (e : HtpyData M N) :
    ∃ F, F 0 = e.f ∧ IsActionMap S T F := by
  obtain ⟨F, hF, hF0, hd⟩ := FurtherTheory.exists_seriesMap S.isTwistedAction T.isTwistedAction
    (isBimodHom_xi S) (isBimodHom_xi T) hMN e.hf e.f_d
  refine ⟨F, hF0, fun α => (hF α).congr_deg (by ring) (by ring), ?_, fun l => ?_⟩
  · rw [yCommutator_eq, one_smul, hd, sub_self]
  · obtain ⟨H, hH, hHd⟩ := FurtherTheory.exists_seriesClass_homotopy S.isTwistedAction
      T.isTwistedAction (isBimodHom_xi S) (isBimodHom_xi T) hMN (isBimodHom_u S l)
      (isBimodHom_u T l) le_top le_top hF hd
    refine ⟨H, hH, fun α => ?_⟩
    rw [yCommutator_eq, neg_smul, one_smul, sub_neg_eq_add, ← hHd, FurtherTheory.seriesClass,
      LinearMap.add_apply, LinearMap.sum_apply, Pi.add_apply, Finset.sum_apply, add_comm]
    rfl

/-- Two such morphisms whose constant terms are homotopic are homotopic. -/
theorem exists_homotopy_isActionMap (S : TwistedAction M σ) (T : TwistedAction N σ)
    (hMN : ∀ a b : ℤ, b < 0 → NullHom M N a b)
    {F G : (Fin n →₀ ℕ) → M.carrier →ₗ[k] N.carrier} (hF : IsActionMap S T F)
    (hG : IsActionMap S T G) (h : IsNullHtpy M N 0 0 (F 0 - G 0)) :
    ∃ H : (Fin n →₀ ℕ) → M.carrier →ₗ[k] N.carrier,
      (∀ α, IsBimodHom M N (2 * α.degree) (-1 - 2 * α.degree) (H α)) ∧
        F - G = yCommutator S T (-1) H := by
  obtain ⟨h, hh, hFG⟩ := h
  have hd : FurtherTheory.seriesLeft N.d T.ξ (F - G) =
      FurtherTheory.seriesRight M.d S.ξ (F - G) := by
    have h1 := hF.2.1
    have h2 := hG.2.1
    rw [yCommutator_eq, one_smul, sub_eq_zero] at h1 h2
    rw [map_sub, map_sub, h1, h2]
  obtain ⟨H, hH, -, hHd⟩ := FurtherTheory.exists_seriesBoundary (p := 0) (q := 0)
    (Φ := F - G) S.isTwistedAction T.isTwistedAction (isBimodHom_xi S) (isBimodHom_xi T) hMN
    (by norm_num)
    (fun α => ((hF.1 α).sub (hG.1 α)).congr_deg (by ring) (by ring)) (by rw [hd]; simp) hh
    (LinearMap.ext hFG)
  refine ⟨H, fun α => (hH α).congr_deg (by ring) (by ring), ?_⟩
  rw [yCommutator_eq, hHd]
  simp

/-- The action of a braid word is invariant under the braid relations and unique: for words of one
braid and any action of the same twist on the second complex, every homotopy equivalence of the
complexes is the constant term of a morphism of the actions, and of only one up to homotopy. -/
theorem rouquierAction_unique {w w' : List (Fin (n - 1) × Bool)}
    (h : Braid.BraidGroup.mk n (FreeGroup.mk w) = Braid.BraidGroup.mk n (FreeGroup.mk w'))
    (T : TwistedAction (rouquierEH k n w')
      (Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk w)))⁻¹) :
    Nonempty (HtpyData (rouquierEH k n w) (rouquierEH k n w')) ∧
      ∀ e : HtpyData (rouquierEH k n w) (rouquierEH k n w'),
        (∃ F, F 0 = e.f ∧ IsActionMap (rouquierAction k n w) T F) ∧
          ∀ F G, F 0 = e.f → G 0 = e.f → IsActionMap (rouquierAction k n w) T F →
            IsActionMap (rouquierAction k n w) T G →
              ∃ H, (∀ α, IsBimodHom (rouquierEH k n w) (rouquierEH k n w') (2 * α.degree)
                (-1 - 2 * α.degree) (H α)) ∧
                F - G = yCommutator (rouquierAction k n w) T (-1) H := by
  refine ⟨rouquierEH_htpyEquiv_of_mk_eq k n w w' h, fun e =>
    ⟨exists_isActionMap _ T (fun a b hb => nullHom_rouquierEH h hb.ne) e,
      fun F G hF0 hG0 hF hG => ?_⟩⟩
  refine exists_homotopy_isActionMap _ T (fun a b hb => nullHom_rouquierEH h hb.ne) hF hG ?_
  rw [hF0, hG0, sub_self]
  exact IsNullHtpy.zero _ _ 0 0

end Uniqueness

theorem eq_zero_of_isNullHtpy_regular {a : ℤ}
    {f : (Soergel.regular k n).carrier →ₗ[k] (Soergel.regular k n).carrier}
    (h : IsNullHtpy (Soergel.regular k n) (Soergel.regular k n) a 0 f) : f = 0 := by
  obtain ⟨g, hg, hf⟩ := h
  have hg0 : g = 0 := eq_zero_of_hasBidegree_regular (by norm_num) hg.mem
  refine LinearMap.ext fun m => ?_
  rw [hf m, hg0]
  simp

/-- The Rouquier complex of a braid word has actions for the inverse of the permutation of the
braid and for no other permutation. -/
theorem rouquierAction_twist_forced [Nontrivial k] (w : List (Fin (n - 1) × Bool))
    (τ : Equiv.Perm (Fin n)) : Nonempty (TwistedAction (rouquierEH k n w) τ) ↔
      τ = (Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk w)))⁻¹ := by
  refine ⟨fun ⟨T⟩ => Equiv.ext fun i => ?_, fun h => h ▸ ⟨rouquierAction k n w⟩⟩
  set S := rouquierAction k n w
  set σ := (Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk w)))⁻¹
  set X := rouquierEH k n w
  have h1 : IsNullHtpy X X 2 0 (X.xr (σ i) - X.xr (τ i)) := by
    refine ⟨T.ξ i - S.ξ i,
      ((isBimodHom_xi T i).sub (isBimodHom_xi S i)).congr_deg rfl (by norm_num), fun m => ?_⟩
    have hT := LinearMap.congr_fun (T.isTwistedAction.d_ξ i) m
    have hS := LinearMap.congr_fun (S.isTwistedAction.d_ξ i) m
    simp only [LinearMap.add_apply, LinearMap.sub_apply, Module.End.mul_apply] at hT hS
    simp only [LinearMap.sub_apply, map_sub, Int.negOnePow_zero, Units.val_one, Int.cast_one,
      one_smul]
    rw [sub_add_sub_comm, hT, hS]
    abel
  obtain ⟨Y, ⟨e⟩, -⟩ := isInvertible_rouquierEH k n w
  have h2 := (h1.tensorLeft Y).comp_right e.isChainMap_g
  have h3 := eq_zero_of_isNullHtpy_regular (IsNullHtpy.comp_left e.isChainMap_f h2)
  let z : (Soergel.regular k n).carrier := (1 : MvPolynomial (Fin n) k)
  have h4 : e.f (e.g z) = z :=
    sub_eq_zero.mp (LinearMap.congr_fun (eq_zero_of_isNullHtpy_regular e.isNullHtpy_fg) z)
  have h5 : ∀ t, tensorMap LinearMap.id (X.xr (σ i) - X.xr (τ i)) (fun _ _ => rfl)
      h1.isChainMap.xl t = (Y.tensor X).xr (σ i) t - (Y.tensor X).xr (τ i) t := fun t => by
    induction t using tensor_induction with
    | tmul y x => exact map_sub (tmulₗ Y X y) _ _
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]; abel
  have h6 : e.f (tensorMap LinearMap.id (X.xr (σ i) - X.xr (τ i)) (fun _ _ => rfl)
      h1.isChainMap.xl (e.g z)) = 0 := LinearMap.congr_fun h3 z
  rw [h5, map_sub, e.hf.xr, e.hf.xr, h4] at h6
  have h7 : (MvPolynomial.X (σ i) * 1 - MvPolynomial.X (τ i) * 1 : MvPolynomial (Fin n) k) = 0 := h6
  rw [mul_one, mul_one, sub_eq_zero] at h7
  exact (MvPolynomial.X_injective h7).symm

/-- The other twist of the algebra: relabelling the homotopies by the permutation turns the
relations of `R_w A` into those of `A R_w`. -/
theorem relabel {ι A : Type*} [Fintype ι] [Ring A] {σ : Equiv.Perm ι} {x y : ι → A} {d : A}
    {ξ : ι → A} {u : ℕ → A} {N : ℕ∞} :
    IsTwistedAction σ x y d ξ u (fun _ => ⊤) N ↔
      IsTwistedAction 1 (x ∘ σ.symm) y d (ξ ∘ σ.symm) u (fun _ => ⊤) N := by
  constructor <;> intro h
  · exact
      { x_x := fun i j => h.x_x _ _
        y_y := h.y_y
        x_y := fun i j => h.x_y _ j
        map_symmetric := fun φ ψ hφ hψ p hp => by
          obtain ⟨μ, hμ⟩ := exists_ringHom_X h.x_x
          exact (map_symmetric_of_perm σ.symm (fun i => rfl) μ φ hμ hφ p hp).symm.trans
            (h.map_symmetric μ ψ hμ hψ p hp)
        x_d := fun i => h.x_d _
        y_d := h.y_d
        x_ξ := fun i j => h.x_ξ _ _
        y_ξ := fun i j => h.y_ξ i _
        x_u := fun i l => h.x_u _ l
        y_u := h.y_u
        u_u := h.u_u
        u_ξ := fun l i => h.u_ξ l _
        d_d := h.d_d
        ξ_sq := fun i => h.ξ_sq _
        ξ_ξ := fun i j => h.ξ_ξ _ _
        d_ξ := fun i => by simpa using h.d_ξ (σ.symm i)
        u_zero := h.u_zero
        u_eq_zero := h.u_eq_zero
        x_deg := fun _ => trivial
        y_deg := fun _ => trivial
        d_deg := trivial
        ξ_deg := fun _ => trivial
        u_deg := fun _ => trivial
        d_u := fun l hl => by
          rw [h.d_u l hl, ← Equiv.sum_comp σ.symm]
          simp }
  · have hx : ∀ i, x i = (x ∘ σ.symm) (σ i) := fun i => by simp
    have hξ : ∀ i, ξ i = (ξ ∘ σ.symm) (σ i) := fun i => by simp
    exact
      { x_x := fun i j => by rw [hx i, hx j]; exact h.x_x _ _
        y_y := h.y_y
        x_y := fun i j => by rw [hx i]; exact h.x_y _ j
        map_symmetric := fun φ ψ hφ hψ p hp => by
          obtain ⟨μ, hμ⟩ := exists_ringHom_X h.x_x
          exact (map_symmetric_of_perm σ.symm (fun i => rfl) φ μ hφ hμ p hp).trans
            (h.map_symmetric μ ψ hμ hψ p hp)
        x_d := fun i => by rw [hx i]; exact h.x_d _
        y_d := h.y_d
        x_ξ := fun i j => by rw [hx i, hξ j]; exact h.x_ξ _ _
        y_ξ := fun i j => by rw [hξ j]; exact h.y_ξ i _
        x_u := fun i l => by rw [hx i]; exact h.x_u _ l
        y_u := h.y_u
        u_u := h.u_u
        u_ξ := fun l i => by rw [hξ i]; exact h.u_ξ l _
        d_d := h.d_d
        ξ_sq := fun i => by rw [hξ i]; exact h.ξ_sq _
        ξ_ξ := fun i j => by rw [hξ i, hξ j]; exact h.ξ_ξ _ _
        d_ξ := fun i => by simpa using h.d_ξ (σ i)
        u_zero := h.u_zero
        u_eq_zero := h.u_eq_zero
        x_deg := fun _ => trivial
        y_deg := fun _ => trivial
        d_deg := trivial
        ξ_deg := fun _ => trivial
        u_deg := fun _ => trivial
        d_u := fun l hl => by
          rw [h.d_u l hl, ← Equiv.sum_comp σ]
          simp }

/-- The twisted counit: the standard bimodule of a permutation is a module over the algebra
twisted by that permutation and by no other, with all homotopies zero. -/
theorem twistedRegular_action [Nontrivial k] {σ τ : Equiv.Perm (Fin n)} :
    Nonempty (TwistedAction (twistedRegular k n σ) τ) ↔ τ = σ⁻¹ := by
  refine ⟨fun ⟨T⟩ => Equiv.ext fun i => ?_, ?_⟩
  · have hξ : T.ξ i = 0 := eq_zero_of_hasBidegree_twisted (by norm_num) (T.hasBidegree_ξ i)
    have h := T.isTwistedAction.d_ξ i
    rw [hξ, mul_zero, zero_mul, add_zero] at h
    have h1 : (0 : MvPolynomial (Fin n) k) =
        MvPolynomial.X i * 1 - MvPolynomial.X (σ (τ i)) * 1 :=
      LinearMap.congr_fun h (1 : MvPolynomial (Fin n) k)
    rw [mul_one, mul_one, eq_comm, sub_eq_zero] at h1
    exact σ.injective ((MvPolynomial.X_injective h1).symm.trans (σ.apply_symm_apply i).symm)
  · rintro rfl
    exact ⟨{
      ξ := fun _ => 0
      u := fun _ => 0
      isTwistedAction :=
        { x_x := fun i j => (twistedRegular k n σ).xl_comm i j
          y_y := fun i j => (twistedRegular k n σ).xr_comm i j
          x_y := fun i j => (twistedRegular k n σ).xl_xr_comm i j
          map_symmetric := map_symmetric_of_perm σ fun _ => rfl
          x_d := fun i => ((twistedRegular k n σ).d_xl i).symm
          y_d := fun i => ((twistedRegular k n σ).d_xr i).symm
          x_ξ := fun _ _ => Commute.zero_right _
          y_ξ := fun _ _ => Commute.zero_right _
          x_u := fun _ _ => Commute.zero_right _
          y_u := fun _ _ => Commute.zero_right _
          u_u := fun _ _ => Commute.zero_right _
          u_ξ := fun _ _ => Commute.zero_right _
          d_d := (twistedRegular k n σ).d_comp_d
          ξ_sq := fun _ => mul_zero _
          ξ_ξ := fun _ _ => by simp
          d_ξ := fun i => by
            rw [mul_zero, zero_mul, add_zero]
            exact (sub_eq_zero.mpr (congrArg (fun j => LinearMap.mulLeft k (MvPolynomial.X j :
              MvPolynomial (Fin n) k)) (σ.apply_symm_apply i).symm)).symm
          u_zero := rfl
          u_eq_zero := fun _ _ => rfl
          x_deg := fun _ => trivial
          y_deg := fun _ => trivial
          d_deg := trivial
          ξ_deg := fun _ => trivial
          u_deg := fun _ => trivial
          d_u := fun l _ => by simp }
      hasBidegree_ξ := fun _ => BimoduleComplex.hasBidegree_zero
      hasBidegree_u := fun _ => BimoduleComplex.hasBidegree_zero }⟩

end

end Soergel.TwistedActionSanity
