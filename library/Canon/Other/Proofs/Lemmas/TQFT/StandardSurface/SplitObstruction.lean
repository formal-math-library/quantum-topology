import Canon.Other.Proofs.Lemmas.Algebra.HandleShearPowers
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.HandleAction
import Mathlib.Algebra.Group.Prod
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Splittings that pushed handle twists do not keep

Let a subgroup of the fundamental group of the standard surface have as classes those supported on
some handles, with its null classes in its commutator subgroup, as the group of one side of a
separating curve. Its image in the Heisenberg group of two handles, one among them and one not,
lies in a commutative group. If twists in the handles followed by a conjugation keep the subgroup,
contracting the central coordinate shows that the class of the conjugating loop on the outer handle
is half of a difference of a class and its image. For the products of the twists with pushes round
all holes this fails once the twists are many.

## Main results

* `Canon.StandardSurface.exists_sub_eq_two_nsmul`;
* `Canon.StandardSurface.not_invariant_split`.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.StandardSurface

open HandlebodyProfile

variable {g : ℕ}

/-- The Heisenberg group of two pairs of integers, with the tensor product as centre. -/
@[ext]
private structure HandlePair where
  u : ℤ × ℤ
  v : ℤ × ℤ
  z : (ℤ × ℤ) × (ℤ × ℤ)

namespace HandlePair

private instance : Mul HandlePair :=
  ⟨fun p q => ⟨p.u + q.u, p.v + q.v, p.z + q.z + (p.u.1 • q.v, p.u.2 • q.v)⟩⟩
private instance : One HandlePair := ⟨⟨0, 0, 0⟩⟩
private instance : Inv HandlePair :=
  ⟨fun p => ⟨-p.u, -p.v, -p.z + (p.u.1 • p.v, p.u.2 • p.v)⟩⟩

@[simp] private lemma mul_u (p q : HandlePair) : (p * q).u = p.u + q.u := rfl
@[simp] private lemma mul_v (p q : HandlePair) : (p * q).v = p.v + q.v := rfl
@[simp] private lemma mul_z (p q : HandlePair) :
    (p * q).z = p.z + q.z + (p.u.1 • q.v, p.u.2 • q.v) := rfl
@[simp] private lemma one_u : (1 : HandlePair).u = 0 := rfl
@[simp] private lemma one_v : (1 : HandlePair).v = 0 := rfl
@[simp] private lemma one_z : (1 : HandlePair).z = 0 := rfl
@[simp] private lemma inv_u (p : HandlePair) : p⁻¹.u = -p.u := rfl
@[simp] private lemma inv_v (p : HandlePair) : p⁻¹.v = -p.v := rfl
@[simp] private lemma inv_z (p : HandlePair) :
    p⁻¹.z = -p.z + (p.u.1 • p.v, p.u.2 • p.v) := rfl

private instance : Group HandlePair where
  mul_assoc p q r := by ext <;> simp <;> ring
  one_mul p := by ext <;> simp
  mul_one p := by ext <;> simp
  inv_mul_cancel p := by ext <;> simp

/-- The pairs without second class. -/
private def base : Multiplicative ((ℤ × ℤ) × ((ℤ × ℤ) × (ℤ × ℤ))) →* HandlePair where
  toFun w := ⟨w.toAdd.1, 0, w.toAdd.2⟩
  map_one' := rfl
  map_mul' w w' := by ext <;> simp

/-- The first classes. -/
private def fst : Multiplicative (ℤ × ℤ) →* HandlePair where
  toFun w := ⟨w.toAdd, 0, 0⟩
  map_one' := rfl
  map_mul' w w' := by ext <;> simp

/-- The second classes. -/
private def snd : Multiplicative (ℤ × ℤ) →* HandlePair where
  toFun w := ⟨0, w.toAdd, 0⟩
  map_one' := rfl
  map_mul' w w' := by ext <;> simp

/-- The action of maps of the two pairs. -/
private def act (M N : ℤ × ℤ →+ ℤ × ℤ) : HandlePair →* HandlePair where
  toFun p := ⟨M p.u, N p.v, ((M (1, 0)).1 • N p.z.1 + (M (0, 1)).1 • N p.z.2,
    (M (1, 0)).2 • N p.z.1 + (M (0, 1)).2 • N p.z.2)⟩
  map_one' := by ext <;> simp
  map_mul' p q := by
    have hM : ∀ w : ℤ × ℤ, M w = w.1 • M (1, 0) + w.2 • M (0, 1) := fun w => by
      rw [← map_zsmul, ← map_zsmul, ← map_add]
      simp
    have h := hM p.u
    ext <;> simp only [mul_u, mul_v, mul_z, map_add, map_zsmul, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul, h] <;> ring

end HandlePair

/-- An element with exponents is a homomorphic image of them. -/
private theorem zpow_mul_zpow {P : Type*} [Group P] (h : Multiplicative (ℤ × ℤ) →* P) (w : ℤ × ℤ) :
    h (.ofAdd (1, 0)) ^ w.1 * h (.ofAdd (0, 1)) ^ w.2 = h (.ofAdd w) := by
  rw [← map_zpow h, ← map_zpow h, ← map_mul h]
  congr 1
  exact Multiplicative.toAdd.injective (by simp)

/-- An endomorphism that acts on the handles by additive maps acts so on the classes. -/
theorem ActsOnHandles.handleClass_apply {F : Fin g → (ℤ × ℤ →+ ℤ × ℤ)}
    {χ : FundamentalGroup (Surface g) (base g) →* FundamentalGroup (Surface g) (base g)}
    (hχ : ActsOnHandles (fun i => F i) χ) (w : FundamentalGroup (Surface g) (base g))
    (i : Fin g) : (handleClass g (χ w)).toAdd i = F i ((handleClass g w).toAdd i) := by
  let e : Multiplicative (Fin g → ℤ × ℤ) →* Multiplicative (ℤ × ℤ) :=
    (Pi.evalAddMonoidHom (fun _ : Fin g => ℤ × ℤ) i).toMultiplicative
  suffices h : (e.comp (handleClass g)).comp χ =
      (F i).toMultiplicative.comp (e.comp (handleClass g)) from
    congrArg Multiplicative.toAdd (DFunLike.congr_fun h w)
  refine hom_ext_loops (fun l hl => ?_) (fun l hl => ?_)
  · have h := hχ _ (handleClass g) (fun _ => Commute.all _ _) ⟨l, hl⟩ (1, 0)
    simp only [zpow_one, zpow_zero, mul_one] at h
    simp only [MonoidHom.comp_apply, h, map_mul, map_zpow, handleClass_x hl, handleClass_s hl]
    by_cases hi : (i : ℕ) = l
    · obtain rfl : i = ⟨l, hl⟩ := Fin.ext hi
      exact Multiplicative.toAdd.injective (by simp [e])
    · exact Multiplicative.toAdd.injective (by simp [e, hi])
  · have h := hχ _ (handleClass g) (fun _ => Commute.all _ _) ⟨l, hl⟩ (0, 1)
    simp only [zpow_one, zpow_zero, one_mul] at h
    simp only [MonoidHom.comp_apply, h, map_mul, map_zpow, handleClass_x hl, handleClass_s hl]
    by_cases hi : (i : ℕ) = l
    · obtain rfl : i = ⟨l, hl⟩ := Fin.ext hi
      exact Multiplicative.toAdd.injective (by simp [e])
    · exact Multiplicative.toAdd.injective (by simp [e, hi])

/-- **A kept side bounds the conjugating class.** A subgroup whose classes vanish on handle `j`
and take all values on handle `l` alone, with its null classes in its commutator subgroup, is kept
by maps of handles followed by conjugation by `c`. If the map of handle `l` has determinant one,
twice the class of `c` on handle `j` is a difference of a class and its image. -/
theorem exists_sub_eq_two_nsmul {l j : Fin g} (hlj : l ≠ j) {F : Fin g → (ℤ × ℤ →+ ℤ × ℤ)}
    (hdet : (F l (1, 0)).1 * (F l (0, 1)).2 - (F l (0, 1)).1 * (F l (1, 0)).2 = 1)
    {χ : FundamentalGroup (Surface g) (base g) →* FundamentalGroup (Surface g) (base g)}
    (hχ : ActsOnHandles (fun i => F i) χ) {c : FundamentalGroup (Surface g) (base g)}
    {G : Subgroup (FundamentalGroup (Surface g) (base g))}
    (hj : ∀ x ∈ G, (handleClass g x).toAdd j = 0)
    (hl : ∀ w, ∃ x ∈ G, handleClass g x = .ofAdd (Pi.single l w))
    (hnull : ∀ x ∈ G, handleClass g x = 1 → x ∈ ⁅G, G⁆)
    (hkeep : ∀ x ∈ G, c * χ x * c⁻¹ ∈ G) :
    ∃ τ, F j τ - τ = 2 • (handleClass g c).toAdd j := by
  obtain ⟨Φ, hΦ⟩ := exists_hom_of_commute (g := g)
    (fun i => if i = l then HandlePair.fst (.ofAdd (1, 0)) else
      if i = j then HandlePair.snd (.ofAdd (1, 0)) else 1)
    (fun i => if i = l then HandlePair.fst (.ofAdd (0, 1)) else
      if i = j then HandlePair.snd (.ofAdd (0, 1)) else 1)
    (fun i => by split_ifs <;> first | exact (Commute.all _ _).map _ | exact Commute.one_left _)
  let U : HandlePair →* Multiplicative (ℤ × ℤ) :=
    { toFun := fun p => .ofAdd p.u, map_one' := rfl, map_mul' := fun _ _ => rfl }
  let V : HandlePair →* Multiplicative (ℤ × ℤ) :=
    { toFun := fun p => .ofAdd p.v, map_one' := rfl, map_mul' := fun _ _ => rfl }
  let e : Fin g → (Multiplicative (Fin g → ℤ × ℤ) →* Multiplicative (ℤ × ℤ)) := fun i =>
    (Pi.evalAddMonoidHom (fun _ : Fin g => ℤ × ℤ) i).toMultiplicative
  have hu : U.comp Φ = (e l).comp (handleClass g) := by
    refine hom_ext_loops (fun i hi => ?_) (fun i hi => ?_)
    all_goals
      simp only [MonoidHom.comp_apply, (hΦ ⟨i, hi⟩).1, (hΦ ⟨i, hi⟩).2, handleClass_x hi,
        handleClass_s hi]
      apply Multiplicative.toAdd.injective
      by_cases h : i = (l : ℕ)
      · subst h
        simp [U, e, HandlePair.fst]
      · have h' : (⟨i, hi⟩ : Fin g) ≠ l := fun e' => h (congrArg Fin.val e')
        rw [if_neg h']
        split_ifs <;> simp [U, e, HandlePair.snd, Ne.symm h]
  have hv : V.comp Φ = (e j).comp (handleClass g) := by
    refine hom_ext_loops (fun i hi => ?_) (fun i hi => ?_)
    all_goals
      simp only [MonoidHom.comp_apply, (hΦ ⟨i, hi⟩).1, (hΦ ⟨i, hi⟩).2, handleClass_x hi,
        handleClass_s hi]
      apply Multiplicative.toAdd.injective
      by_cases h : i = (j : ℕ)
      · subst h
        simp [V, e, HandlePair.snd, hlj.symm]
      · have h' : (⟨i, hi⟩ : Fin g) ≠ j := fun e' => h (congrArg Fin.val e')
        rw [if_neg h']
        split_ifs <;> simp [V, e, HandlePair.fst, Ne.symm h]
  have hu' : ∀ w, (Φ w).u = (handleClass g w).toAdd l := fun w =>
    congrArg Multiplicative.toAdd (DFunLike.congr_fun hu w)
  have hv' : ∀ w, (Φ w).v = (handleClass g w).toAdd j := fun w =>
    congrArg Multiplicative.toAdd (DFunLike.congr_fun hv w)
  -- the Heisenberg group sees the twists as their action
  have hcomm : ∀ i : Fin g, Commute (Φ ((loops g).x i)) (Φ ((loops g).s i)) := fun i => by
    rw [(hΦ i).1, (hΦ i).2]
    split_ifs <;> first | exact (Commute.all _ _).map _ | exact Commute.one_left _
  have hact : Φ.comp χ = (HandlePair.act (F l) (F j)).comp Φ := by
    refine hom_ext_loops (fun i hi => ?_) (fun i hi => ?_)
    · have h := hχ _ Φ hcomm ⟨i, hi⟩ (1, 0)
      simp only [zpow_one, zpow_zero, mul_one] at h
      simp only [MonoidHom.comp_apply, h, (hΦ ⟨i, hi⟩).1, (hΦ ⟨i, hi⟩).2]
      split_ifs with h₁ h₂
      · rw [zpow_mul_zpow, h₁]
        ext <;> simp [HandlePair.act, HandlePair.fst]
      · rw [zpow_mul_zpow, h₂]
        ext <;> simp [HandlePair.act, HandlePair.snd]
      · simp
    · have h := hχ _ Φ hcomm ⟨i, hi⟩ (0, 1)
      simp only [zpow_one, zpow_zero, one_mul] at h
      simp only [MonoidHom.comp_apply, h, (hΦ ⟨i, hi⟩).1, (hΦ ⟨i, hi⟩).2]
      split_ifs with h₁ h₂
      · rw [zpow_mul_zpow, h₁]
        ext <;> simp [HandlePair.act, HandlePair.fst]
      · rw [zpow_mul_zpow, h₂]
        ext <;> simp [HandlePair.act, HandlePair.snd]
      · simp
  -- on the side the map factors through the classes
  have hfac : ∀ x ∈ G, ∀ y ∈ G, handleClass g x = handleClass g y → Φ x = Φ y := by
    intro x hx y hy hxy
    have hle : ⁅G, G⁆ ≤ Φ.ker := Subgroup.commutator_le.2 fun p hp q hq => by
      rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_commute]
      ext <;> simp [hv' p, hv' q, hj p hp, hj q hq] <;> ring
    have h := hle (hnull _ (G.mul_mem hx (G.inv_mem hy))
      (by rw [map_mul, map_inv, hxy, mul_inv_cancel]))
    rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one] at h
    exact h
  obtain ⟨x₀, hx₀, hc₀⟩ := hl (1, 0)
  obtain ⟨x₁, hx₁, hc₁⟩ := hl (0, 1)
  have hbase : ∀ x ∈ G,
      Φ x = HandlePair.base (.ofAdd ((handleClass g x).toAdd l, (Φ x).z)) := fun x hx =>
    HandlePair.ext (hu' x) ((hv' x).trans (hj x hx)) rfl
  set B := (handleClass g c).toAdd j
  -- the subgroup is kept, so its central coordinate is equivariant up to the class of `c`
  have key : ∀ p q : ℤ, ∀ w : ℤ × ℤ, F l (p, q) = w → ∀ y ∈ G,
      handleClass g y = .ofAdd (Pi.single l w) →
      (Φ y).z = ((F l (1, 0)).1 • F j (p • (Φ x₀).z.1 + q • (Φ x₁).z.1) +
          (F l (0, 1)).1 • F j (p • (Φ x₀).z.2 + q • (Φ x₁).z.2) - w.1 • B,
        (F l (1, 0)).2 • F j (p • (Φ x₀).z.1 + q • (Φ x₁).z.1) +
          (F l (0, 1)).2 • F j (p • (Φ x₀).z.2 + q • (Φ x₁).z.2) - w.2 • B) := by
    intro p q w hw y hy hyc
    set x := x₀ ^ p * x₁ ^ q with hxdef
    have hx : x ∈ G := G.mul_mem (G.zpow_mem hx₀ p) (G.zpow_mem hx₁ q)
    have hcx : (handleClass g x).toAdd = Pi.single l (p, q) := by
      rw [hxdef, map_mul, map_zpow, map_zpow, hc₀, hc₁]
      funext i
      rcases eq_or_ne i l with rfl | hi
      · ext <;> simp
      · simp [hi]
    have hΦx : Φ x = HandlePair.base
        (.ofAdd ((p, q), p • (Φ x₀).z + q • (Φ x₁).z)) := by
      rw [hxdef, map_mul, map_zpow, map_zpow, hbase x₀ hx₀, hbase x₁ hx₁,
        ← map_zpow HandlePair.base, ← map_zpow HandlePair.base, ← map_mul HandlePair.base]
      refine congrArg HandlePair.base (Multiplicative.toAdd.injective ?_)
      simp [hc₀, hc₁, HandlePair.base]
    have heq : handleClass g (c * χ x * c⁻¹) = handleClass g y := by
      rw [map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul, hyc]
      refine Multiplicative.toAdd.injective (funext fun i => ?_)
      rw [hχ.handleClass_apply, hcx]
      rcases eq_or_ne i l with rfl | hi
      · simpa using hw
      · simp [hi]
    have h := congrArg HandlePair.z (hfac _ (hkeep x hx) y hy heq)
    rw [← h, map_mul, map_mul, map_inv, show Φ (χ x) = HandlePair.act (F l) (F j) (Φ x) from
      DFunLike.congr_fun hact x, hΦx]
    have hcv : (Φ c).v = B := hv' c
    have hwu : F l (p, q) = w := hw
    ext <;> simp [HandlePair.act, HandlePair.base, hcv, hwu] <;> ring
  set a₀ := F l (1, 0) with ha₀
  set a₁ := F l (0, 1) with ha₁
  have hlin : ∀ p q : ℤ, F l (p, q) = p • a₀ + q • a₁ := fun p q => by
    rw [ha₀, ha₁, ← map_zsmul, ← map_zsmul, ← map_add]
    simp
  have h₀ := key a₁.2 (-a₀.2) (1, 0) (by
    rw [hlin]
    ext <;> simp
    · linear_combination hdet
    · ring) x₀ hx₀ hc₀
  have h₁ := key (-a₁.1) a₀.1 (0, 1) (by
    rw [hlin]
    ext <;> simp
    · ring
    · linear_combination hdet) x₁ hx₁ hc₁
  obtain ⟨⟨y01, y02⟩, hy0⟩ : ∃ y, (Φ x₀).z = y := ⟨_, rfl⟩
  obtain ⟨⟨y11, y12⟩, hy1⟩ : ∃ y, (Φ x₁).z = y := ⟨_, rfl⟩
  simp only [hy0, hy1, map_add, map_zsmul, Prod.mk.injEq] at h₀ h₁
  refine ⟨y01 + y12, ?_⟩
  rw [map_add]
  obtain ⟨h₀, -⟩ := h₀
  obtain ⟨-, h₁⟩ := h₁
  have e₀ := congrArg Prod.fst h₀
  have e₁ := congrArg Prod.fst h₁
  have e₂ := congrArg Prod.snd h₀
  have e₃ := congrArg Prod.snd h₁
  simp at e₀ e₁ e₂ e₃
  ext <;> simp
  · linear_combination -e₀ - e₁ - ((F j y01).1 + (F j y12).1) * hdet
  · linear_combination -e₂ - e₃ - ((F j y01).2 + (F j y12).2) * hdet

/-- Iterates of the shears are additive, of determinant one. -/
private theorem exists_addMonoidHom_iterate (n : ℤ) : ∀ m : ℕ, ∃ M : ℤ × ℤ →+ ℤ × ℤ,
    (∀ v, M v = (pairShear n)^[m] v) ∧
      (M (1, 0)).1 * (M (0, 1)).2 - (M (0, 1)).1 * (M (1, 0)).2 = 1
  | 0 => ⟨AddMonoidHom.id _, fun _ => rfl, by simp⟩
  | m + 1 => by
    obtain ⟨M, hM, hd⟩ := exists_addMonoidHom_iterate n m
    refine ⟨(pairShear n).comp M, fun v => ?_, ?_⟩
    · rw [AddMonoidHom.comp_apply, hM, Function.iterate_succ_apply']
    · simp only [AddMonoidHom.comp_apply, pairShear_apply]
      linear_combination hd

/-- **Pushed twists keep no split.** A subgroup with the classes supported on a non-empty set of
handles, with its null classes in its commutator subgroup, is not kept by the `m`-th power of the
twists in the handles followed by conjugation by a loop whose class on a handle outside the set is
the sum of the first `m` images of `(a, 0)`, if that handle has more turns than `|a|`. -/
theorem not_invariant_split (k : ℕ → ℤ) {m : ℕ} (hm : 0 < m) {a : ℤ} (ha : a ≠ 0)
    {T : Finset (Fin g)} (hT : T.Nonempty) {j : Fin g} (hj : j ∉ T) (hk : |a| < k j)
    {c : FundamentalGroup (Surface g) (base g)}
    (hc : (handleClass g c).toAdd j =
      ∑ t ∈ Finset.range m, (pairShear (2 * k j))^[t] (a, 0))
    {G : Subgroup (FundamentalGroup (Surface g) (base g))}
    (hsupp : ∀ x ∈ G, ∀ i ∉ T, (handleClass g x).toAdd i = 0)
    (hfull : ∀ w : Fin g → ℤ × ℤ, (∀ i ∉ T, w i = 0) → ∃ x ∈ G, handleClass g x = .ofAdd w)
    (hnull : ∀ x ∈ G, handleClass g x = 1 → x ∈ ⁅G, G⁆)
    (hkeep : ∀ x ∈ G,
      c * (loopAction (handleWord g k g) (handleWord_base k g))^[m] x * c⁻¹ ∈ G) : False := by
  obtain ⟨l, hl⟩ := hT
  choose M hM hdet using fun i : Fin g => exists_addMonoidHom_iterate (2 * k i) m
  obtain ⟨χ, hχ, hact⟩ := (actsOnHandles_handleWord (g := g) k).exists_iterate m
  rw [show (fun i : Fin g => (⇑(pairShear (2 * k i)))^[m]) = fun i => ⇑(M i) from
    funext fun i => funext fun v => (hM i v).symm] at hact
  obtain ⟨τ, hτ⟩ := exists_sub_eq_two_nsmul (l := l) (j := j) (fun e => hj (by rwa [← e]))
    (hdet l) hact
    (fun x hx => hsupp x hx j hj)
    (fun w => hfull _ fun i hi => Pi.single_eq_of_ne (fun e => hi (by rwa [e])) _) hnull
    (fun x hx => by rw [hχ]; exact hkeep x hx)
  rw [hc, hM] at hτ
  have hk0 : k j ≠ 0 := by have := abs_nonneg a; omega
  have h2 : (pairShear (2 * k j))^[m] τ - τ =
      ∑ t ∈ Finset.range m, (pairShear (2 * k j))^[t] (2 * a, 0) := by
    rw [hτ, Finset.smul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [show ((2 * a, 0) : ℤ × ℤ) = 2 • (a, 0) by simp, iterate_map_nsmul]
  obtain ⟨d, hd⟩ := HandleShear.dvd_of_iterate_sub_eq_sum (k := fun i : Fin g => k i) hk0 hm.ne' h2
  have hdvd : k j ∣ a := ⟨d, by linarith⟩
  have := Int.le_of_dvd (abs_pos.2 ha) ((dvd_abs _ _).2 hdvd)
  omega

end Canon.StandardSurface

end
