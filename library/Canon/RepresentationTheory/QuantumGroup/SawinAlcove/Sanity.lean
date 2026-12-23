import Canon.RepresentationTheory.QuantumGroup.SawinAlcove

namespace RootPairing.Base.SawinAlcoveSanity

open Module

/-- The integer dot product, by recursion on the length. -/
def dot : {n : ℕ} → (Fin n → ℤ) → (Fin n → ℤ) → ℤ
  | 0, _, _ => 0
  | _ + 1, x, y => x 0 * y 0 + dot (fun k => x k.succ) (fun k => y k.succ)

/-- `dot` is the sum of the coordinatewise products. -/
lemma dot_eq_sum : ∀ {n : ℕ} (x y : Fin n → ℤ), dot x y = ∑ k, x k * y k
  | 0, _, _ => by simp [dot]
  | _ + 1, x, y => by
    have ih := dot_eq_sum (fun k => x k.succ) (fun k => y k.succ)
    rw [Fin.sum_univ_succ]
    exact congrArg (x 0 * y 0 + ·) ih

/-- An integer vector, cast to `ℚ`. -/
def cv {n : ℕ} (x : Fin n → ℤ) : Fin n → ℚ := fun k => (x k : ℚ)

/-- Coordinates of `cv`. -/
@[simp] lemma cv_apply {n : ℕ} (x : Fin n → ℤ) (k : Fin n) : cv x k = (x k : ℚ) := rfl

/-- The functional `x ↦ Σ_k c_k x_k` on `ℚⁿ`. -/
def fn {n : ℕ} (c : Fin n → ℤ) : Dual ℚ (Fin n → ℚ) :=
  ∑ k, (c k : ℚ) • (LinearMap.proj k : (Fin n → ℚ) →ₗ[ℚ] ℚ)

/-- Value of `fn`. -/
lemma fn_apply {n : ℕ} (c : Fin n → ℤ) (x : Fin n → ℚ) : fn c x = ∑ k, (c k : ℚ) * x k := by
  simp [fn, LinearMap.sum_apply]

/-- `fn` on a cast integer vector is the integer dot product. -/
lemma fn_cv {n : ℕ} (c x : Fin n → ℤ) : fn c (cv x) = (dot x c : ℚ) := by
  rw [fn_apply, dot_eq_sum]
  push_cast
  exact Finset.sum_congr rfl fun k _ => by rw [cv_apply, mul_comm]

/-- `fn` is injective. -/
lemma fn_injective {n : ℕ} : Function.Injective (fn (n := n)) := by
  intro c d h
  funext k
  have hk := LinearMap.congr_fun h (Pi.single k (1 : ℚ))
  simp only [fn_apply, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at hk
  exact_mod_cast hk

/-- The first index `k` with `rt k = rt j - ⟨rt j, cr i⟩ • rt i` (or `j` if there is none). -/
def reflIdx {n m : ℕ} (rt cr : Fin m → Fin n → ℤ) (i j : Fin m) : Fin m :=
  ((List.finRange m).find? fun k =>
    decide (∀ l, rt k l = rt j l - dot (rt j) (cr i) * rt i l)).getD j

/-- A root pairing over `ℚ` on `ℚⁿ` from explicit integer roots and coroots. -/
def mkRP {n m : ℕ} (rt cr : Fin m → Fin n → ℤ)
    (hrt : ∀ i j, (∀ k, rt i k = rt j k) → i = j)
    (hcr : ∀ i j, (∀ k, cr i k = cr j k) → i = j)
    (two : ∀ i, dot (rt i) (cr i) = 2)
    (inv : ∀ i j, reflIdx rt cr i (reflIdx rt cr i j) = j)
    (hr : ∀ i j k, rt j k - dot (rt j) (cr i) * rt i k = rt (reflIdx rt cr i j) k)
    (hc : ∀ i j k, cr j k - dot (rt i) (cr j) * cr i k = cr (reflIdx rt cr i j) k) :
    RootPairing (Fin m) ℚ (Fin n → ℚ) (Dual ℚ (Fin n → ℚ)) where
  toLinearMap := Dual.eval ℚ (Fin n → ℚ)
  root := ⟨fun i => cv (rt i), fun i j h => hrt i j fun k => by
    have hk := congrFun h k
    simp only [cv_apply] at hk
    exact_mod_cast hk⟩
  coroot := ⟨fun i => fn (cr i), fun i j h => hcr i j fun k => congrFun (fn_injective h) k⟩
  root_coroot_two i := by
    show fn (cr i) (cv (rt i)) = 2
    rw [fn_cv, two]
    norm_num
  reflectionPerm i := ⟨reflIdx rt cr i, reflIdx rt cr i, inv i, inv i⟩
  reflectionPerm_root i j := by
    funext k
    show (rt j k : ℚ) - fn (cr i) (cv (rt j)) * (rt i k : ℚ) = (rt (reflIdx rt cr i j) k : ℚ)
    rw [fn_cv, ← hr i j k]
    push_cast
    ring
  reflectionPerm_coroot i j := by
    refine LinearMap.ext fun x => ?_
    show fn (cr j) x - fn (cr j) (cv (rt i)) * fn (cr i) x = fn (cr (reflIdx rt cr i j)) x
    rw [fn_cv]
    simp only [fn_apply, ← hc i j, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    ring

section mk

variable {n m : ℕ} {rt cr : Fin m → Fin n → ℤ} {hrt hcr two inv hr hc}

/-- Roots of `mkRP`. -/
@[simp] lemma root_mkRP (i : Fin m) :
    (mkRP rt cr hrt hcr two inv hr hc).root i = cv (rt i) := rfl

/-- Coroots of `mkRP`. -/
@[simp] lemma coroot_mkRP (i : Fin m) :
    (mkRP rt cr hrt hcr two inv hr hc).coroot i = fn (cr i) := rfl

/-- The pairing of `mkRP`, read through `fn`. -/
lemma toLinearMap_mkRP (x : Fin n → ℚ) (i : Fin m) :
    (mkRP rt cr hrt hcr two inv hr hc).toLinearMap x
      ((mkRP rt cr hrt hcr two inv hr hc).coroot i) = fn (cr i) x := rfl

/-- The invariant form of `mkRP`, read through `fn`. -/
lemma rootForm_mkRP (x y : Fin n → ℚ) :
    (mkRP rt cr hrt hcr two inv hr hc).RootForm x y = ∑ k, fn (cr k) x * fn (cr k) y := by
  rw [rootForm_apply_apply]
  rfl

/-- The pairing of roots of `mkRP` is the integer dot product. -/
lemma pairing_mkRP (i j : Fin m) :
    (mkRP rt cr hrt hcr two inv hr hc).pairing i j = (dot (rt i) (cr j) : ℚ) :=
  fn_cv (cr j) (rt i)

/-- `mkRP` is crystallographic: its pairings are integers. -/
instance : (mkRP rt cr hrt hcr two inv hr hc).IsCrystallographic :=
  ⟨fun i j => ⟨dot (rt i) (cr j), by rw [pairing_mkRP]; simp⟩⟩

/-- Reducedness when any two roots are equal or opposite (rank one). -/
lemma isReduced_mkRP_pm (h : ∀ i j, (∀ k, rt i k = rt j k) ∨ (∀ k, rt i k = -rt j k)) :
    (mkRP rt cr hrt hcr two inv hr hc).IsReduced := by
  refine ⟨fun i j _ => ?_⟩
  rcases h i j with h1 | h1
  · exact Or.inl (funext fun k => by simp [h1 k])
  · exact Or.inr (funext fun k => by simp [h1 k])

/-- Root data of a one-element base: each root is `± α_i`. -/
lemma root_single_mkRP {i : Fin m} (H : ∀ l, (∀ k, rt l k = rt i k) ∨ (∀ k, -rt l k = rt i k))
    (l : Fin m) :
    (mkRP rt cr hrt hcr two inv hr hc).root l = (mkRP rt cr hrt hcr two inv hr hc).root i ∨
      -(mkRP rt cr hrt hcr two inv hr hc).root l = (mkRP rt cr hrt hcr two inv hr hc).root i := by
  rcases H l with h | h
  · exact Or.inl (funext fun k => by simp [h k])
  · refine Or.inr (funext fun k => ?_)
    have hk := h k
    simp only [Pi.neg_apply, root_mkRP, cv_apply]
    exact_mod_cast hk

/-- Coroot data of a one-element base: each coroot is `± α_iˇ`. -/
lemma coroot_single_mkRP {i : Fin m} (H : ∀ l, (∀ k, cr l k = cr i k) ∨ (∀ k, -cr l k = cr i k))
    (l : Fin m) :
    (mkRP rt cr hrt hcr two inv hr hc).coroot l = (mkRP rt cr hrt hcr two inv hr hc).coroot i ∨
      -(mkRP rt cr hrt hcr two inv hr hc).coroot l =
        (mkRP rt cr hrt hcr two inv hr hc).coroot i := by
  rcases H l with h | h
  · exact Or.inl (by rw [coroot_mkRP, coroot_mkRP, show cr l = cr i from funext h])
  · refine Or.inr (LinearMap.ext fun x => ?_)
    show -fn (cr l) x = fn (cr i) x
    simp only [fn_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : ((-cr l k : ℤ) : ℚ) = (cr i k : ℚ) := by rw [h k]
    push_cast at hk
    linear_combination x k * hk

/-- Root data of a two-element base: each root is `± (p α_i + q α_j)`, `p, q ∈ ℕ`. -/
lemma root_pair_mkRP {i j : Fin m}
    (H : ∀ l, ∃ p q : Fin 4, (∀ k, rt l k = p.val * rt i k + q.val * rt j k) ∨
      (∀ k, -rt l k = p.val * rt i k + q.val * rt j k)) (l : Fin m) :
    ∃ p q : ℕ, (mkRP rt cr hrt hcr two inv hr hc).root l =
        p • (mkRP rt cr hrt hcr two inv hr hc).root i +
          q • (mkRP rt cr hrt hcr two inv hr hc).root j ∨
      -(mkRP rt cr hrt hcr two inv hr hc).root l =
        p • (mkRP rt cr hrt hcr two inv hr hc).root i +
          q • (mkRP rt cr hrt hcr two inv hr hc).root j := by
  obtain ⟨p, q, h | h⟩ := H l
  · refine ⟨p, q, Or.inl (funext fun k => ?_)⟩
    have hk : ((rt l k : ℤ) : ℚ) = ((p.val * rt i k + q.val * rt j k : ℤ) : ℚ) := by rw [h k]
    push_cast at hk
    simp only [Pi.add_apply, Pi.smul_apply, root_mkRP, cv_apply]
    simp only [nsmul_eq_mul]
    linear_combination hk
  · refine ⟨p, q, Or.inr (funext fun k => ?_)⟩
    have hk : ((-rt l k : ℤ) : ℚ) = ((p.val * rt i k + q.val * rt j k : ℤ) : ℚ) := by rw [h k]
    push_cast at hk
    simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, root_mkRP, cv_apply]
    simp only [nsmul_eq_mul]
    linear_combination hk

/-- Coroot data of a two-element base: each coroot is `± (p α_iˇ + q α_jˇ)`, `p, q ∈ ℕ`. -/
lemma coroot_pair_mkRP {i j : Fin m}
    (H : ∀ l, ∃ p q : Fin 4, (∀ k, cr l k = p.val * cr i k + q.val * cr j k) ∨
      (∀ k, -cr l k = p.val * cr i k + q.val * cr j k)) (l : Fin m) :
    ∃ p q : ℕ, (mkRP rt cr hrt hcr two inv hr hc).coroot l =
        p • (mkRP rt cr hrt hcr two inv hr hc).coroot i +
          q • (mkRP rt cr hrt hcr two inv hr hc).coroot j ∨
      -(mkRP rt cr hrt hcr two inv hr hc).coroot l =
        p • (mkRP rt cr hrt hcr two inv hr hc).coroot i +
          q • (mkRP rt cr hrt hcr two inv hr hc).coroot j := by
  obtain ⟨p, q, h | h⟩ := H l
  · refine ⟨p, q, Or.inl (LinearMap.ext fun x => ?_)⟩
    show fn (cr l) x = (p : ℕ) • fn (cr i) x + (q : ℕ) • fn (cr j) x
    simp only [fn_apply, nsmul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : ((cr l k : ℤ) : ℚ) = ((p.val * cr i k + q.val * cr j k : ℤ) : ℚ) := by rw [h k]
    push_cast at hk
    linear_combination x k * hk
  · refine ⟨p, q, Or.inr (LinearMap.ext fun x => ?_)⟩
    show -fn (cr l) x = (p : ℕ) • fn (cr i) x + (q : ℕ) • fn (cr j) x
    simp only [fn_apply, nsmul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : ((-cr l k : ℤ) : ℚ) = ((p.val * cr i k + q.val * cr j k : ℤ) : ℚ) := by rw [h k]
    push_cast at hk
    linear_combination x k * hk

end mk

section base

variable {ι M N : Type*} [DecidableEq ι] [AddCommGroup M] [Module ℚ M] [AddCommGroup N]
  [Module ℚ N]

/-- A base with one simple root `α_i`, when every root and coroot is `± α_i`, `± α_iˇ`. -/
def baseSingle (P : RootPairing ι ℚ M N) (i : ι)
    (hroot : ∀ l, P.root l = P.root i ∨ -P.root l = P.root i)
    (hcoroot : ∀ l, P.coroot l = P.coroot i ∨ -P.coroot l = P.coroot i) : P.Base where
  support := {i}
  linearIndepOn_root := by
    rw [Finset.coe_singleton]
    exact (linearIndepOn_singleton_iff ℚ).mpr (P.ne_zero i)
  linearIndepOn_coroot := by
    rw [Finset.coe_singleton]
    exact (linearIndepOn_singleton_iff ℚ).mpr (P.ne_zero' i)
  root_mem_or_neg_mem l := by
    have hi : P.root i ∈ AddSubmonoid.closure (P.root '' ↑({i} : Finset ι)) :=
      AddSubmonoid.subset_closure ⟨i, by simp, rfl⟩
    rcases hroot l with h | h
    · exact Or.inl (h ▸ hi)
    · exact Or.inr (h ▸ hi)
  coroot_mem_or_neg_mem l := by
    have hi : P.coroot i ∈ AddSubmonoid.closure (P.coroot '' ↑({i} : Finset ι)) :=
      AddSubmonoid.subset_closure ⟨i, by simp, rfl⟩
    rcases hcoroot l with h | h
    · exact Or.inl (h ▸ hi)
    · exact Or.inr (h ▸ hi)

/-- A base with two simple roots `α_i, α_j`, from a nondegenerate `2 × 2` Cartan matrix and
expansions of every root and coroot with coefficients in `ℕ`, up to sign. -/
def basePair (P : RootPairing ι ℚ M N) (i j : ι) (hij : i ≠ j)
    (hdet : P.pairing i j * P.pairing j i ≠ 4)
    (hroot : ∀ l, ∃ p q : ℕ, P.root l = p • P.root i + q • P.root j ∨
      -P.root l = p • P.root i + q • P.root j)
    (hcoroot : ∀ l, ∃ p q : ℕ, P.coroot l = p • P.coroot i + q • P.coroot j ∨
      -P.coroot l = p • P.coroot i + q • P.coroot j) : P.Base where
  support := {i, j}
  linearIndepOn_root := by
    have hne : (4 : ℚ) - P.pairing i j * P.pairing j i ≠ 0 := sub_ne_zero.mpr (Ne.symm hdet)
    rw [Finset.coe_insert, Finset.coe_singleton, LinearIndepOn.pair_iff _ hij]
    intro c d h
    have e1 := congrArg (fun x => P.coroot' i x) h
    have e2 := congrArg (fun x => P.coroot' j x) h
    simp only [map_add, map_smul, map_zero, root_coroot'_eq_pairing, pairing_same,
      smul_eq_mul] at e1 e2
    refine ⟨(mul_eq_zero.mp ?_).resolve_right hne, (mul_eq_zero.mp ?_).resolve_right hne⟩
    · linear_combination 2 * e1 - P.pairing j i * e2
    · linear_combination 2 * e2 - P.pairing i j * e1
  linearIndepOn_coroot := by
    have hne : (4 : ℚ) - P.pairing i j * P.pairing j i ≠ 0 := sub_ne_zero.mpr (Ne.symm hdet)
    rw [Finset.coe_insert, Finset.coe_singleton, LinearIndepOn.pair_iff _ hij]
    intro c d h
    have e1 := congrArg (fun y => P.toLinearMap (P.root i) y) h
    have e2 := congrArg (fun y => P.toLinearMap (P.root j) y) h
    simp only [map_add, map_smul, map_zero, root_coroot_eq_pairing, pairing_same,
      smul_eq_mul] at e1 e2
    refine ⟨(mul_eq_zero.mp ?_).resolve_right hne, (mul_eq_zero.mp ?_).resolve_right hne⟩
    · linear_combination 2 * e1 - P.pairing i j * e2
    · linear_combination 2 * e2 - P.pairing j i * e1
  root_mem_or_neg_mem l := by
    have hi : P.root i ∈ AddSubmonoid.closure (P.root '' ↑({i, j} : Finset ι)) :=
      AddSubmonoid.subset_closure ⟨i, by simp, rfl⟩
    have hj : P.root j ∈ AddSubmonoid.closure (P.root '' ↑({i, j} : Finset ι)) :=
      AddSubmonoid.subset_closure ⟨j, by simp, rfl⟩
    obtain ⟨p, q, h | h⟩ := hroot l
    · exact Or.inl (h ▸ add_mem (AddSubmonoid.nsmul_mem _ hi p) (AddSubmonoid.nsmul_mem _ hj q))
    · exact Or.inr (h ▸ add_mem (AddSubmonoid.nsmul_mem _ hi p) (AddSubmonoid.nsmul_mem _ hj q))
  coroot_mem_or_neg_mem l := by
    have hi : P.coroot i ∈ AddSubmonoid.closure (P.coroot '' ↑({i, j} : Finset ι)) :=
      AddSubmonoid.subset_closure ⟨i, by simp, rfl⟩
    have hj : P.coroot j ∈ AddSubmonoid.closure (P.coroot '' ↑({i, j} : Finset ι)) :=
      AddSubmonoid.subset_closure ⟨j, by simp, rfl⟩
    obtain ⟨p, q, h | h⟩ := hcoroot l
    · exact Or.inl (h ▸ add_mem (AddSubmonoid.nsmul_mem _ hi p) (AddSubmonoid.nsmul_mem _ hj q))
    · exact Or.inr (h ▸ add_mem (AddSubmonoid.nsmul_mem _ hi p) (AddSubmonoid.nsmul_mem _ hj q))

end base

/-- Two vectors of `ℚ²` with nonzero determinant are linearly independent. -/
lemma linIndep_of_det (v w : Fin 2 → ℚ) (h : v 0 * w 1 - v 1 * w 0 ≠ 0) :
    LinearIndependent ℚ ![v, w] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h0 := congrFun hst 0
  have h1 := congrFun hst 1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0 h1
  constructor
  · have : s * (v 0 * w 1 - v 1 * w 0) = 0 := by linear_combination w 1 * h0 - w 0 * h1
    exact (mul_eq_zero.mp this).resolve_right h
  · have : t * (v 0 * w 1 - v 1 * w 0) = 0 := by linear_combination v 0 * h1 - v 1 * h0
    exact (mul_eq_zero.mp this).resolve_right h

/-- Irreducibility on `ℚ²`: two roots that pair nontrivially both ways and span, and whose
coroots separate points. -/
lemma isIrreducible_of_pair {ι N : Type*} [AddCommGroup N] [Module ℚ N]
    (P : RootPairing ι ℚ (Fin 2 → ℚ) N) (i j : ι) (hij : P.pairing i j ≠ 0)
    (hji : P.pairing j i ≠ 0) (hsep : ∀ x, P.coroot' i x = 0 → P.coroot' j x = 0 → x = 0)
    (hspan : ∀ x, ∃ a b : ℚ, x = a • P.root i + b • P.root j) : P.IsIrreducible := by
  refine RootPairing.IsIrreducible.mk' P fun q hq hne => ?_
  have key : ∀ x ∈ q, ∀ l, P.coroot' l x ≠ 0 → P.root l ∈ q := by
    intro x hx l hl
    have h1 : P.reflection l x ∈ q := (Module.End.mem_invtSubmodule (f := _)).mp (hq l) hx
    rw [RootPairing.reflection_apply] at h1
    have h2 : P.coroot' l x • P.root l ∈ q := by simpa using q.sub_mem hx h1
    have h3 := q.smul_mem (P.coroot' l x)⁻¹ h2
    rwa [smul_smul, inv_mul_cancel₀ hl, one_smul] at h3
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff q).mp hne
  have hboth : P.root i ∈ q ∧ P.root j ∈ q := by
    by_cases hvi : P.coroot' i v = 0
    · have hj := key v hv j fun h => hv0 (hsep v hvi h)
      exact ⟨key _ hj i (by rwa [root_coroot'_eq_pairing]), hj⟩
    · have hi := key v hv i hvi
      exact ⟨hi, key _ hi j (by rwa [root_coroot'_eq_pairing])⟩
  rw [eq_top_iff]
  intro x _
  obtain ⟨a, b, rfl⟩ := hspan x
  exact q.add_mem (q.smul_mem a hboth.1) (q.smul_mem b hboth.2)

section rank2

variable {m : ℕ} {rt cr : Fin m → Fin 2 → ℤ} {hrt hcr two inv hr hc}

/-- Reducedness in rank two: two roots are equal, opposite, or independent. -/
lemma isReduced_mkRP2 (h : ∀ i j, (∀ k, rt i k = rt j k) ∨ (∀ k, rt i k = -rt j k) ∨
      rt i 0 * rt j 1 - rt i 1 * rt j 0 ≠ 0) :
    (mkRP rt cr hrt hcr two inv hr hc).IsReduced := by
  refine ⟨fun i j hlin => ?_⟩
  rcases h i j with h1 | h1 | h1
  · exact Or.inl (funext fun k => by simp [h1 k])
  · exact Or.inr (funext fun k => by simp [h1 k])
  · have h2 : ((rt i 0 : ℚ) * rt j 1 - rt i 1 * rt j 0) ≠ 0 := by exact_mod_cast h1
    exact absurd (linIndep_of_det (cv (rt i)) (cv (rt j)) h2) hlin

/-- Irreducibility in rank two, with `α_i = (1, 0)` and `α_j = (0, 1)`. -/
lemma isIrreducible_mkRP2 (i j : Fin m)
    (hstd : rt i 0 = 1 ∧ rt i 1 = 0 ∧ rt j 0 = 0 ∧ rt j 1 = 1)
    (hpair : dot (rt i) (cr j) ≠ 0 ∧ dot (rt j) (cr i) ≠ 0 ∧
      cr i 0 * cr j 1 - cr i 1 * cr j 0 ≠ 0) :
    (mkRP rt cr hrt hcr two inv hr hc).IsIrreducible := by
  obtain ⟨h1, h2, h3, h4⟩ := hstd
  obtain ⟨hij, hji, hdet⟩ := hpair
  refine isIrreducible_of_pair _ i j (by rw [pairing_mkRP]; exact_mod_cast hij)
    (by rw [pairing_mkRP]; exact_mod_cast hji) (fun x hi hj => ?_) (fun x => ⟨x 0, x 1, ?_⟩)
  · change fn (cr i) x = 0 at hi
    change fn (cr j) x = 0 at hj
    rw [fn_apply, Fin.sum_univ_two] at hi hj
    have hd : ((cr i 0 : ℚ) * cr j 1 - cr i 1 * cr j 0) ≠ 0 := by exact_mod_cast hdet
    have e0 : x 0 * ((cr i 0 : ℚ) * cr j 1 - cr i 1 * cr j 0) = 0 := by
      linear_combination (cr j 1 : ℚ) * hi - (cr i 1 : ℚ) * hj
    have e1 : x 1 * ((cr i 0 : ℚ) * cr j 1 - cr i 1 * cr j 0) = 0 := by
      linear_combination (cr i 0 : ℚ) * hj - (cr j 0 : ℚ) * hi
    funext k
    fin_cases k
    · exact (mul_eq_zero.mp e0).resolve_right hd
    · exact (mul_eq_zero.mp e1).resolve_right hd
  · funext k
    fin_cases k <;> simp [h1, h2, h3, h4]

/-- The height in a base with simple roots `α_i = (1, 0)`, `α_j = (0, 1)`. -/
lemma height_mkRP2 (b : (mkRP rt cr hrt hcr two inv hr hc).Base) {i j : Fin m} (hij : i ≠ j)
    (hb : b.support = {i, j}) (hstd : rt i 0 = 1 ∧ rt i 1 = 0 ∧ rt j 0 = 0 ∧ rt j 1 = 1)
    (l : Fin m) : b.height l = rt l 0 + rt l 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := hstd
  have heq : (mkRP rt cr hrt hcr two inv hr hc).root l = ∑ k ∈ b.support,
      (if k = i then rt l 0 else rt l 1) • (mkRP rt cr hrt hcr two inv hr hc).root k := by
    simp only [hb, Finset.sum_pair hij, hij.symm, ↓reduceIte]
    funext k
    fin_cases k <;> simp [h1, h2, h3, h4]
  rw [RootPairing.Base.height_eq_sum heq]
  simp only [hb, Finset.sum_pair hij, hij.symm, ↓reduceIte]

end rank2

/-- The height in a base with the one simple root `α_i = (1)`. -/
lemma height_mkRP1 {m : ℕ} {rt cr : Fin m → Fin 1 → ℤ} {hrt hcr two inv hr hc}
    (b : (mkRP rt cr hrt hcr two inv hr hc).Base) {i : Fin m}
    (hb : b.support = {i}) (hstd : rt i 0 = 1) (l : Fin m) : b.height l = rt l 0 := by
  have heq : (mkRP rt cr hrt hcr two inv hr hc).root l = ∑ k ∈ b.support,
      (fun _ => rt l 0) k • (mkRP rt cr hrt hcr two inv hr hc).root k := by
    rw [hb, Finset.sum_singleton]
    funext k
    obtain rfl : k = 0 := Subsingleton.elim _ _
    simp [hstd]
  rw [RootPairing.Base.height_eq_sum heq, hb, Finset.sum_singleton]

/-- Roots of `A₁`. -/
abbrev rtA1 : Fin 2 → Fin 1 → ℤ := ![![1], ![-1]]
/-- Coroots of `A₁`. -/
abbrev crA1 : Fin 2 → Fin 1 → ℤ := ![![2], ![-2]]

/-- `A₁` (the root system of `sl₂`) over `ℚ`, on `ℚ¹`. -/
abbrev PA1 : RootPairing (Fin 2) ℚ (Fin 1 → ℚ) (Dual ℚ (Fin 1 → ℚ)) :=
  mkRP rtA1 crA1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- `A₁` is reduced. -/
instance : PA1.IsReduced := isReduced_mkRP_pm (by decide)

/-- `A₁` is irreducible. -/
instance : PA1.IsIrreducible := RootPairing.IsIrreducible.mk' PA1 fun q _ hne => by
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff q).mp hne
  have h0 : v 0 ≠ 0 := fun h => hv0 (funext fun k => by
    obtain rfl : k = 0 := Subsingleton.elim _ _
    exact h)
  rw [eq_top_iff]
  intro x _
  have hx : x = (x 0 / v 0) • v := funext fun k => by
    obtain rfl : k = 0 := Subsingleton.elim _ _
    show x 0 = x 0 / v 0 * v 0
    rw [div_mul_cancel₀ _ h0]
  rw [hx]
  exact q.smul_mem _ hv

/-- The base `{α}` of `A₁`. -/
def bA1 : PA1.Base :=
  baseSingle PA1 0 (root_single_mkRP (by decide)) (coroot_single_mkRP (by decide))

/-- Roots of `B₂` in the coordinates of `α₁ = e₁ - e₂` (long) and `α₂ = e₂` (short):
`e₁ = α₁ + α₂`, `e₁ + e₂ = α₁ + 2α₂`. -/
abbrev rtB2 : Fin 8 → Fin 2 → ℤ :=
  ![![1, 0], ![0, 1], ![1, 1], ![1, 2], ![-1, 0], ![0, -1], ![-1, -1], ![-1, -2]]
/-- Coroots of `B₂`: `(e₁ - e₂)ˇ`, `2e₂`, `2e₁`, `e₁ + e₂` and their negatives. -/
abbrev crB2 : Fin 8 → Fin 2 → ℤ :=
  ![![2, -1], ![-2, 2], ![2, 0], ![0, 1], ![-2, 1], ![2, -2], ![-2, 0], ![0, -1]]

/-- `B₂` over `ℚ`. -/
abbrev PB2 : RootPairing (Fin 8) ℚ (Fin 2 → ℚ) (Dual ℚ (Fin 2 → ℚ)) :=
  mkRP rtB2 crB2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- `B₂` is reduced. -/
instance : PB2.IsReduced := isReduced_mkRP2 (by decide)
/-- `B₂` is irreducible. -/
instance : PB2.IsIrreducible := isIrreducible_mkRP2 0 1 (by decide) (by decide)

/-- The base `{e₁ - e₂, e₂}` of `B₂`. -/
def bB2 : PB2.Base :=
  basePair PB2 0 1 (by decide)
    (by rw [pairing_mkRP, pairing_mkRP]
        exact_mod_cast (by decide : dot (rtB2 0) (crB2 1) * dot (rtB2 1) (crB2 0) ≠ 4))
    (root_pair_mkRP (by decide)) (coroot_pair_mkRP (by decide))

/-- Membership in `Λ^+` unfolded. -/
lemma mem_dominantWeightMonoid_iff {ι M N : Type*} [AddCommGroup M] [Module ℚ M]
    [AddCommGroup N] [Module ℚ N] {P : RootPairing ι ℚ M N} (b : P.Base) (x : M) :
    x ∈ b.dominantWeightMonoid ↔ ∀ i ∈ b.support, ∃ n : ℕ, P.toLinearMap x (P.coroot i) = n :=
  Iff.rfl

/-- The positive roots of `A₁`: `α`. -/
lemma isPos_A1 (l : Fin 2) : bA1.IsPos l ↔ 0 < rtA1 l 0 := by
  rw [RootPairing.Base.isPos_iff, height_mkRP1 bA1 (i := 0) rfl (by decide) l]

/-- The positive roots of `B₂`: the first four. -/
lemma isPos_B2 (l : Fin 8) : bB2.IsPos l ↔ 0 < rtB2 l 0 + rtB2 l 1 := by
  rw [RootPairing.Base.isPos_iff, height_mkRP2 bB2 (i := 0) (j := 1) (by decide) rfl
    (by decide) l]

/-- `ρ = α/2` for `A₁`. -/
lemma rho_A1 : bA1.rho = ![1 / 2] := by
  simp only [RootPairing.Base.rho, RootPairing.Base.weylVector, invOf_eq_inv,
    Finset.sum_filter, isPos_A1, Fin.sum_univ_two]
  funext k
  fin_cases k
  norm_num [cv]

/-- `ρ = (3/2) α₁ + 2 α₂` for `B₂` (half of `(1,0) + (0,1) + (1,1) + (1,2)`). -/
lemma rho_B2 : bB2.rho = ![3 / 2, 2] := by
  simp only [RootPairing.Base.rho, RootPairing.Base.weylVector, invOf_eq_inv,
    Finset.sum_filter, isPos_B2, Fin.sum_univ_eight]
  funext k
  fin_cases k <;> simp [cv] <;> norm_num

/-- `l′ = 5` at `l = 5` (odd). -/
lemma sawinHalf_five : QuantumGroup.sawinHalf 5 = 5 := by decide
/-- `l′ = 5` at `l = 10` (even). -/
lemma sawinHalf_ten : QuantumGroup.sawinHalf 10 = 5 := by decide
/-- `l′ = 4` at `l = 8` (even). -/
lemma sawinHalf_eight : QuantumGroup.sawinHalf 8 = 4 := by decide

/-- The pairing of a root of `mkRP` with a coroot is the integer dot product. -/
lemma toLinearMap_root_mkRP {n m : ℕ} {rt cr : Fin m → Fin n → ℤ} {hrt hcr two inv hr hc}
    (i j : Fin m) :
    (mkRP rt cr hrt hcr two inv hr hc).toLinearMap ((mkRP rt cr hrt hcr two inv hr hc).root i)
      ((mkRP rt cr hrt hcr two inv hr hc).coroot j) = (dot (rt i) (cr j) : ℚ) :=
  fn_cv _ _

/-- The invariant form on two roots of `mkRP`, as an integer. -/
lemma rootForm_roots_mkRP {n m : ℕ} {rt cr : Fin m → Fin n → ℤ} {hrt hcr two inv hr hc}
    (i j : Fin m) :
    (mkRP rt cr hrt hcr two inv hr hc).RootForm ((mkRP rt cr hrt hcr two inv hr hc).root i)
      ((mkRP rt cr hrt hcr two inv hr hc).root j) =
        ((∑ k, dot (rt i) (cr k) * dot (rt j) (cr k) : ℤ) : ℚ) := by
  rw [rootForm_mkRP]
  push_cast
  simp only [root_mkRP, fn_cv]

/-- `A₁` is simply laced: `α` is its long dominant root. -/
theorem isLongDominantRoot_A1 : bA1.IsLongDominantRoot 0 := by
  refine ⟨(mem_dominantWeightMonoid_iff _ _).2 fun i hi => ?_, fun j => ?_⟩
  · have hi0 : i = 0 := by simpa [bA1, baseSingle] using hi
    subst hi0
    exact ⟨2, by rw [toLinearMap_root_mkRP]; exact_mod_cast (by decide : dot (rtA1 0) (crA1 0) = 2)⟩
  · rw [rootForm_roots_mkRP, rootForm_roots_mkRP, Int.cast_le]
    revert j
    simp only [← List.sum_ofFn]
    decide

/-- `A₁` is simply laced: `α` is also its short dominant root (`θ = φ`). -/
theorem isShortDominantRoot_A1 : bA1.IsShortDominantRoot 0 := by
  refine ⟨isLongDominantRoot_A1.1, fun j => ?_⟩
  rw [rootForm_roots_mkRP, rootForm_roots_mkRP, Int.cast_le]
  revert j
  simp only [← List.sum_ofFn]
  decide

/-- `θ = e₁ + e₂ = α₁ + 2α₂` is the long dominant root of `B₂`. -/
theorem isLongDominantRoot_B2 : bB2.IsLongDominantRoot 3 := by
  refine ⟨(mem_dominantWeightMonoid_iff _ _).2 fun i hi => ?_, fun j => ?_⟩
  · have hi01 : i = 0 ∨ i = 1 := by simpa [bB2, basePair] using hi
    rcases hi01 with rfl | rfl
    · exact ⟨0, by
        rw [toLinearMap_root_mkRP]; exact_mod_cast (by decide : dot (rtB2 3) (crB2 0) = 0)⟩
    · exact ⟨2, by
        rw [toLinearMap_root_mkRP]; exact_mod_cast (by decide : dot (rtB2 3) (crB2 1) = 2)⟩
  · rw [rootForm_roots_mkRP, rootForm_roots_mkRP, Int.cast_le]
    revert j
    simp only [← List.sum_ofFn]
    decide

/-- `φ = e₁ = α₁ + α₂` is the short dominant root of `B₂`. -/
theorem isShortDominantRoot_B2 : bB2.IsShortDominantRoot 2 := by
  refine ⟨(mem_dominantWeightMonoid_iff _ _).2 fun i hi => ?_, fun j => ?_⟩
  · have hi01 : i = 0 ∨ i = 1 := by simpa [bB2, basePair] using hi
    rcases hi01 with rfl | rfl
    · exact ⟨1, by
        rw [toLinearMap_root_mkRP]; exact_mod_cast (by decide : dot (rtB2 2) (crB2 0) = 1)⟩
    · exact ⟨0, by
        rw [toLinearMap_root_mkRP]; exact_mod_cast (by decide : dot (rtB2 2) (crB2 1) = 0)⟩
  · rw [rootForm_roots_mkRP, rootForm_roots_mkRP, Int.cast_le]
    revert j
    simp only [← List.sum_ofFn]
    decide

/-- Non-example: the short dominant root `e₁` of `B₂` is not long (`12 < 24`). -/
theorem not_isLongDominantRoot_B2_short : ¬ bB2.IsLongDominantRoot 2 := by
  rintro ⟨-, h⟩
  have h3 := h 3
  rw [rootForm_roots_mkRP, rootForm_roots_mkRP, Int.cast_le] at h3
  revert h3
  simp only [← List.sum_ofFn]
  decide

/-- Non-example: the long dominant root `e₁ + e₂` of `B₂` is not short (`24 > 12`). -/
theorem not_isShortDominantRoot_B2_long : ¬ bB2.IsShortDominantRoot 3 := by
  rintro ⟨-, h⟩
  have h2 := h 2
  rw [rootForm_roots_mkRP, rootForm_roots_mkRP, Int.cast_le] at h2
  revert h2
  simp only [← List.sum_ofFn]
  decide

/-- Non-example: the short simple root `α₂ = e₂` of `B₂` is short but not dominant
(`⟨e₂, α₁ˇ⟩ = -1`): the clause ⸤in `Λ^+`⸥ is not idle. -/
theorem not_isShortDominantRoot_B2_simple : ¬ bB2.IsShortDominantRoot 1 := by
  rintro ⟨h, -⟩
  obtain ⟨n, hn⟩ := (mem_dominantWeightMonoid_iff _ _).1 h 0 (by simp [bB2, basePair])
  rw [toLinearMap_root_mkRP, show dot (rtB2 1) (crB2 0) = -1 by decide] at hn
  have hn0 : (0 : ℚ) ≤ n := n.cast_nonneg
  push_cast at hn
  linarith

/-- The integer values `Σ_k ⟨α_i, kˇ⟩⟨α_j, kˇ⟩` of `P.RootForm` on the roots of `B₂` used below:
`(φ, φ) = 12`, `(θ, θ) = 24`, `(α₁, θ) = 0`, `(α₂, θ) = 12`, `(α₁, φ) = 12`, `(α₂, φ) = 0`. -/
lemma rootForm_values_B2 :
    (∑ k, dot (rtB2 2) (crB2 k) * dot (rtB2 2) (crB2 k)) = 12 ∧
    (∑ k, dot (rtB2 3) (crB2 k) * dot (rtB2 3) (crB2 k)) = 24 ∧
    (∑ k, dot (rtB2 0) (crB2 k) * dot (rtB2 3) (crB2 k)) = 0 ∧
    (∑ k, dot (rtB2 1) (crB2 k) * dot (rtB2 3) (crB2 k)) = 12 ∧
    (∑ k, dot (rtB2 0) (crB2 k) * dot (rtB2 2) (crB2 k)) = 12 ∧
    (∑ k, dot (rtB2 1) (crB2 k) * dot (rtB2 2) (crB2 k)) = 0 := by
  simp only [← List.sum_ofFn]
  decide

/-- `ρ` of `B₂` as a combination of the simple roots. -/
lemma rho_B2_roots :
    (![3 / 2, 2] : Fin 2 → ℚ) = (3 / 2 : ℚ) • PB2.root 0 + (2 : ℚ) • PB2.root 1 := by
  funext k
  fin_cases k <;> simp [cv]

/-- On `B₂`, Sawin's form gives the short root `e₁` square length `2`. -/
theorem sawinForm_B2_short : PB2.sawinForm 2 (PB2.root 2) (PB2.root 2) = 2 := by
  unfold RootPairing.sawinForm
  rw [rootForm_roots_mkRP, rootForm_values_B2.1]
  norm_num

/-- On `B₂`, Sawin's form gives the long root `e₁ + e₂` square length `4 = 2D` (`D = 2`); a
normalisation of the long roots to `2` would give `2`. -/
theorem sawinForm_B2_long : PB2.sawinForm 2 (PB2.root 3) (PB2.root 3) = 4 := by
  unfold RootPairing.sawinForm
  rw [rootForm_roots_mkRP, rootForm_roots_mkRP, rootForm_values_B2.1, rootForm_values_B2.2.1]
  norm_num

/-- `B₂`, `l = 8`: `l′ = 4`, `D = 2 ∣ 4`, so `θ₀ = θ`. -/
theorem sawinAlcoveRoot_B2_eight : PB2.sawinAlcoveRoot 3 2 8 = 3 := by
  unfold RootPairing.sawinAlcoveRoot
  rw [if_pos]
  refine ⟨2, ?_⟩
  rw [sawinHalf_eight, rootForm_roots_mkRP, rootForm_roots_mkRP, rootForm_values_B2.1,
    rootForm_values_B2.2.1]
  norm_num

/-- `B₂`, `l = 5`: `l′ = 5`, `D = 2 ∤ 5`, so `θ₀ = φ`. -/
theorem sawinAlcoveRoot_B2_five : PB2.sawinAlcoveRoot 3 2 5 = 2 := by
  unfold RootPairing.sawinAlcoveRoot
  rw [if_neg]
  rintro ⟨n, hn⟩
  rw [sawinHalf_five, rootForm_roots_mkRP, rootForm_roots_mkRP, rootForm_values_B2.1,
    rootForm_values_B2.2.1] at hn
  norm_num at hn
  have h : (n : ℚ) * 24 = 60 := by linarith
  have h' : n * 24 = 60 := by exact_mod_cast h
  omega

/-- `A₁`: `θ = φ`, so `θ₀ = α` at every `l`. -/
theorem sawinAlcoveRoot_A1 (l : ℕ) : PA1.sawinAlcoveRoot 0 0 l = 0 := by
  unfold RootPairing.sawinAlcoveRoot
  exact ite_self _

/-- `B₂`, `l = 5` (`θ₀ = φ`): `0 ∈ Λ^5`, as `⟨ρ, φ⟩ = h - 1 = 3 < 5`. -/
theorem zero_mem_B2_five :
    (0 : Fin 2 → ℚ) ∈ bB2.sawinAlcoveWeights 3 2 isLongDominantRoot_B2
      isShortDominantRoot_B2 5 := by
  refine ⟨zero_mem _, ?_⟩
  rw [sawinAlcoveRoot_B2_five, rho_B2, zero_add, sawinHalf_five, rho_B2_roots]
  unfold RootPairing.sawinForm
  rw [map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, rootForm_roots_mkRP, rootForm_roots_mkRP, rootForm_roots_mkRP,
    rootForm_values_B2.1, rootForm_values_B2.2.2.2.2.1, rootForm_values_B2.2.2.2.2.2]
  norm_num

/-- `B₂`, `l = 8` (`θ₀ = θ`): `0 ∉ Λ^8`, as `⟨ρ, θ⟩ = D(hˇ - 1) = 4 ≮ 4`. Reading `θ₀` as `φ`
(`⟨ρ, φ⟩ = 3 < 4`), or `⟨ , θ⟩` as the coroot pairing `⟨ρ, θˇ⟩ = 2`, would put `0` in. -/
theorem zero_not_mem_B2_eight :
    (0 : Fin 2 → ℚ) ∉ bB2.sawinAlcoveWeights 3 2 isLongDominantRoot_B2
      isShortDominantRoot_B2 8 := by
  rintro ⟨-, h⟩
  rw [sawinAlcoveRoot_B2_eight, rho_B2, zero_add, sawinHalf_eight, rho_B2_roots] at h
  unfold RootPairing.sawinForm at h
  rw [map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, rootForm_roots_mkRP, rootForm_roots_mkRP, rootForm_roots_mkRP,
    rootForm_values_B2.1, rootForm_values_B2.2.2.1, rootForm_values_B2.2.2.2.1] at h
  norm_num at h

/-- `B₂`, `l = 10`: `l′ = 5` is odd, so `D = 2 ∤ l′` (though `D ∣ l`) and `θ₀ = φ`. -/
theorem sawinAlcoveRoot_B2_ten : PB2.sawinAlcoveRoot 3 2 10 = 2 := by
  unfold RootPairing.sawinAlcoveRoot
  rw [if_neg]
  rintro ⟨n, hn⟩
  rw [sawinHalf_ten, rootForm_roots_mkRP, rootForm_roots_mkRP, rootForm_values_B2.1,
    rootForm_values_B2.2.1] at hn
  norm_num at hn
  have h : (n : ℚ) * 24 = 60 := by linarith
  have h' : n * 24 = 60 := by exact_mod_cast h
  omega

/-- The fundamental weight `ϖ₂ = (1/2) α₁ + α₂` of `B₂` (`⟨ϖ₂, α₁ˇ⟩ = 0`, `⟨ϖ₂, α₂ˇ⟩ = 1`) is
dominant. -/
lemma spin_dominant_B2 : (![1 / 2, 1] : Fin 2 → ℚ) ∈ bB2.dominantWeightMonoid := by
  refine (mem_dominantWeightMonoid_iff _ _).2 fun i hi => ?_
  have hi01 : i = 0 ∨ i = 1 := by simpa [bB2, basePair] using hi
  rcases hi01 with rfl | rfl
  · exact ⟨0, by rw [toLinearMap_mkRP]; norm_num [fn_apply]⟩
  · exact ⟨1, by rw [toLinearMap_mkRP]; norm_num [fn_apply]⟩

/-- `ϖ₂ + ρ = 2 α₁ + 3 α₂` in `B₂`. -/
lemma spin_add_rho_B2 :
    (![1 / 2, 1] : Fin 2 → ℚ) + ![3 / 2, 2] = (2 : ℚ) • PB2.root 0 + (3 : ℚ) • PB2.root 1 := by
  funext k
  fin_cases k <;> norm_num [cv]

/-- `B₂`: `ϖ₂ ∈ Λ^5` and `ϖ₂ ∈ Λ^10` (`θ₀ = φ`, `⟨ϖ₂ + ρ, φ⟩ = 4 < 5`). Reading `θ₀` as `θ`
always, or `D ∣ l′` as `D ∣ l` (at `l = 10`), gives `⟨ϖ₂ + ρ, θ⟩ = 6 ≮ 5` and drops it. -/
theorem spin_mem_B2_five_ten :
    (![1 / 2, 1] : Fin 2 → ℚ) ∈ bB2.sawinAlcoveWeights 3 2 isLongDominantRoot_B2
      isShortDominantRoot_B2 5 ∧
    (![1 / 2, 1] : Fin 2 → ℚ) ∈ bB2.sawinAlcoveWeights 3 2 isLongDominantRoot_B2
      isShortDominantRoot_B2 10 := by
  refine ⟨⟨spin_dominant_B2, ?_⟩, ⟨spin_dominant_B2, ?_⟩⟩
  · rw [sawinAlcoveRoot_B2_five, rho_B2, spin_add_rho_B2, sawinHalf_five]
    unfold RootPairing.sawinForm
    rw [map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, rootForm_roots_mkRP, rootForm_roots_mkRP, rootForm_roots_mkRP,
      rootForm_values_B2.1, rootForm_values_B2.2.2.2.2.1, rootForm_values_B2.2.2.2.2.2]
    norm_num
  · rw [sawinAlcoveRoot_B2_ten, rho_B2, spin_add_rho_B2, sawinHalf_ten]
    unfold RootPairing.sawinForm
    rw [map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, rootForm_roots_mkRP, rootForm_roots_mkRP, rootForm_roots_mkRP,
      rootForm_values_B2.1, rootForm_values_B2.2.2.2.2.1, rootForm_values_B2.2.2.2.2.2]
    norm_num

/-- `A₁`, `l = 5`: `3ϖ = (3/2)α ∈ Λ^5` (`⟨3ϖ + ρ, α⟩ = 4 < 5`). -/
theorem three_mem_A1_five :
    (![3 / 2] : Fin 1 → ℚ) ∈ bA1.sawinAlcoveWeights 0 0 isLongDominantRoot_A1
      isShortDominantRoot_A1 5 := by
  refine ⟨(mem_dominantWeightMonoid_iff _ _).2 fun i hi => ⟨3, ?_⟩, ?_⟩
  · have hi0 : i = 0 := by simpa [bA1, baseSingle] using hi
    subst hi0
    rw [toLinearMap_mkRP]
    norm_num [fn_apply]
  · rw [sawinAlcoveRoot_A1, rho_A1, sawinHalf_five]
    unfold RootPairing.sawinForm
    rw [rootForm_roots_mkRP, rootForm_mkRP]
    simp only [← List.sum_ofFn]
    norm_num [dot, fn_apply, cv]

/-- `A₁`, `l = 10`: `l′ = 5`, so `4ϖ = 2α ∉ Λ^10` (`⟨4ϖ + ρ, α⟩ = 5 ≮ 5`); reading `l′` as `l`
would put it in. -/
theorem four_not_mem_A1_ten :
    (![2] : Fin 1 → ℚ) ∉ bA1.sawinAlcoveWeights 0 0 isLongDominantRoot_A1
      isShortDominantRoot_A1 10 := by
  rintro ⟨-, h⟩
  rw [sawinAlcoveRoot_A1, rho_A1, sawinHalf_ten] at h
  unfold RootPairing.sawinForm at h
  rw [rootForm_roots_mkRP, rootForm_mkRP] at h
  simp only [← List.sum_ofFn] at h
  norm_num [dot, fn_apply, cv] at h

/-- `A₁`, `l = 5`: `-ρ ∉ Λ^5` although `⟨-ρ + ρ, α⟩ = 0 < 5`: it is not dominant. -/
theorem neg_rho_not_mem_A1_five :
    (![-1 / 2] : Fin 1 → ℚ) ∉ bA1.sawinAlcoveWeights 0 0 isLongDominantRoot_A1
      isShortDominantRoot_A1 5 := by
  rintro ⟨h, -⟩
  obtain ⟨n, hn⟩ := (mem_dominantWeightMonoid_iff _ _).1 h 0 (by simp [bA1, baseSingle])
  rw [toLinearMap_mkRP] at hn
  norm_num [fn_apply] at hn
  have hn0 : (0 : ℚ) ≤ n := n.cast_nonneg
  linarith

/-- `A₁`, `l = 5`: `4ϖ = 2α` lies on the upper wall of `C_5` (`⟨4ϖ + ρ, α⟩ = 5 ≤ 5`), so it is
in `C_5` but not in its interior `Λ^5`. -/
theorem four_mem_alcove_A1_five :
    (![2] : Fin 1 → ℚ) ∈ bA1.principalWeylAlcove 0 0 isLongDominantRoot_A1
      isShortDominantRoot_A1 5 ∧
    (![2] : Fin 1 → ℚ) ∉ bA1.sawinAlcoveWeights 0 0 isLongDominantRoot_A1
      isShortDominantRoot_A1 5 := by
  refine ⟨⟨fun i hi => ?_, ?_⟩, ?_⟩
  · have hi0 : i = 0 := by simpa [bA1, baseSingle] using hi
    subst hi0
    rw [rho_A1]
    unfold RootPairing.sawinForm
    rw [rootForm_roots_mkRP, rootForm_mkRP]
    simp only [← List.sum_ofFn]
    norm_num [dot, fn_apply, cv]
  · rw [sawinAlcoveRoot_A1, rho_A1, sawinHalf_five]
    unfold RootPairing.sawinForm
    rw [rootForm_roots_mkRP, rootForm_mkRP]
    simp only [← List.sum_ofFn]
    norm_num [dot, fn_apply, cv]
  · rintro ⟨-, h⟩
    rw [sawinAlcoveRoot_A1, rho_A1, sawinHalf_five] at h
    unfold RootPairing.sawinForm at h
    rw [rootForm_roots_mkRP, rootForm_mkRP] at h
    simp only [← List.sum_ofFn] at h
    norm_num [dot, fn_apply, cv] at h

/-- `A₁`, `l = 5`: `5ϖ` is beyond the upper wall (`⟨5ϖ + ρ, α⟩ = 6 > 5`), so not in `C_5`. -/
theorem five_not_mem_alcove_A1_five :
    (![5 / 2] : Fin 1 → ℚ) ∉ bA1.principalWeylAlcove 0 0 isLongDominantRoot_A1
      isShortDominantRoot_A1 5 := by
  rintro ⟨-, h⟩
  rw [sawinAlcoveRoot_A1, rho_A1, sawinHalf_five] at h
  unfold RootPairing.sawinForm at h
  rw [rootForm_roots_mkRP, rootForm_mkRP] at h
  simp only [← List.sum_ofFn] at h
  norm_num [dot, fn_apply, cv] at h

end RootPairing.Base.SawinAlcoveSanity
