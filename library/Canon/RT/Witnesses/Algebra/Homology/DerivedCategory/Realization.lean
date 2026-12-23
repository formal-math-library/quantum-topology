import Canon.Algebra.Homology.DerivedCategory.Realization
import Canon.Algebra.Homology.DerivedCategory.Realization.Sanity
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Module.BigOperators

universe v u

open CategoryTheory Limits Simplicial SimplicialFiberedSystem

namespace RT.Witnesses.Algebra.Homology.DerivedCategory.Realization

section Combinatorics

open SemiSimplexCategory

/-- The face map `δ_p : Δ_n → Δ_{n+1}` of `(Δ)₊`, missing `p`. -/
def δs {n : ℕ} (p : Fin (n + 2)) : ⦋n⦌ₛ ⟶ ⦋n + 1⦌ₛ :=
  homEquiv.symm (Fin.succAboveOrderEmb p)

lemma homEquiv_δs {n : ℕ} (p : Fin (n + 2)) :
    homEquiv (δs p) = Fin.succAboveOrderEmb p :=
  Equiv.apply_symm_apply _ _

lemma toSimplexCategory_map_δs {n : ℕ} (p : Fin (n + 2)) :
    toSimplexCategory.map (δs p) = SimplexCategory.δ p := by
  ext : 2
  simp [toSimplexCategory, homEquiv_δs, SimplexCategory.δ]

lemma mono_map {n m : ℕ} (a : ⦋n⦌ₛ ⟶ ⦋m⦌ₛ) :
    Mono (toSimplexCategory.map a : ⦋n⦌ ⟶ ⦋m⦌) :=
  SimplexCategory.mono_iff_injective.2 (homEquiv a).injective

lemma le_of_hom {n m : ℕ} (a : ⦋n⦌ₛ ⟶ ⦋m⦌ₛ) : n ≤ m :=
  @SimplexCategory.len_le_of_mono _ _ (toSimplexCategory.map a) (mono_map a)

lemma eq_id_of_hom {n : ℕ} (a : ⦋n⦌ₛ ⟶ ⦋n⦌ₛ) : a = 𝟙 _ := by
  exact toSimplexCategory.map_injective (by
    rw [@SimplexCategory.eq_id_of_mono _ (toSimplexCategory.map a) (mono_map a)]
    exact (toSimplexCategory.map_id _).symm)

lemma eq_δs {n : ℕ} (a : ⦋n⦌ₛ ⟶ ⦋n + 1⦌ₛ) : ∃ p, a = δs p := by
  obtain ⟨p, hp⟩ := @SimplexCategory.eq_δ_of_mono _ (toSimplexCategory.map a) (mono_map a)
  exact ⟨p, toSimplexCategory.map_injective (by rw [toSimplexCategory_map_δs]; exact hp)⟩

lemma δs_injective {n : ℕ} : Function.Injective (δs (n := n)) := by
  intro p q h
  have := congrArg toSimplexCategory.map h
  rw [toSimplexCategory_map_δs, toSimplexCategory_map_δs] at this
  exact SimplexCategory.δ_injective this

lemma faceSign_δs {n : ℕ} (p : Fin (n + 2)) :
    faceSign (homEquiv (δs p)) = (-1) ^ (p : ℕ) := by
  rw [homEquiv_δs, faceSign]
  have : Finset.univ \ Finset.univ.image (Fin.succAboveOrderEmb p) = {p} := by
    ext j
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, true_and,
      Finset.mem_singleton, Fin.succAboveOrderEmb_apply]
    constructor
    · intro h
      by_contra hj
      obtain ⟨z, hz⟩ := Fin.exists_succAbove_eq hj
      exact h ⟨z, hz⟩
    · rintro rfl ⟨z, hz⟩
      exact Fin.succAbove_ne _ _ hz
  rw [this, Finset.sum_singleton]

lemma δs_comp_δs {n : ℕ} {i j : Fin (n + 2)} (H : i ≤ j) :
    δs i ≫ δs j.succ = δs j ≫ δs i.castSucc :=
  toSimplexCategory.map_injective (by
    simp only [Functor.map_comp, toSimplexCategory_map_δs]
    exact SimplexCategory.δ_comp_δ H)

open scoped Classical in
/-- The pairs `(p, q)` with `δ_p ≫ δ_q = a : Δ_n → Δ_{n+2}` come in pairs of opposite sign
`(-1)^{p+q}` (the simplicial identity `δ_i ≫ δ_{j+1} = δ_j ≫ δ_i`, `i ≤ j`). -/
lemma sum_sign_pairs {n : ℕ} (a : ⦋n⦌ₛ ⟶ ⦋n + 2⦌ₛ) :
    ∑ pq : Fin (n + 2) × Fin (n + 3),
      (if δs pq.1 ≫ δs pq.2 = a then (-1 : ℤ) ^ (pq.1 : ℕ) * (-1) ^ (pq.2 : ℕ) else 0) = 0 := by
  refine Finset.sum_involution (fun pq _ ↦ if h : pq.1.castSucc < pq.2 then
      (pq.2.pred (Fin.ne_zero_of_lt h), pq.1.castSucc)
    else (pq.2.castPred (Fin.ne_last_of_lt (lt_of_le_of_lt (not_lt.1 h)
      (Fin.castSucc_lt_last pq.1))), pq.1.succ)) ?_ ?_ (fun _ _ ↦ Finset.mem_univ _) ?_
  · rintro ⟨p, q⟩ -
    by_cases h : p.castSucc < q
    · simp only [h, dite_true]
      have H : p ≤ q.pred (Fin.ne_zero_of_lt h) := by
        rw [Fin.le_iff_val_le_val, Fin.val_pred]; rw [Fin.lt_def] at h
        simp only [Fin.val_castSucc] at h; omega
      have e := δs_comp_δs H
      rw [Fin.succ_pred] at e
      rw [← e]
      have hq : (q : ℕ) = (q.pred (Fin.ne_zero_of_lt h) : ℕ) + 1 := by
        rw [Fin.val_pred]; rw [Fin.lt_def] at h; simp only [Fin.val_castSucc] at h; omega
      split_ifs
      · rw [hq, Fin.val_castSucc, pow_succ]; ring
      · simp
    · simp only [h, dite_false]
      have H : q.castPred (Fin.ne_last_of_lt (lt_of_le_of_lt (not_lt.1 h)
          (Fin.castSucc_lt_last p))) ≤ p := by
        rw [Fin.le_iff_val_le_val, Fin.coe_castPred]; rw [Fin.lt_def] at h
        simp only [Fin.val_castSucc] at h; omega
      have e := δs_comp_δs H
      rw [Fin.castSucc_castPred] at e
      rw [e]
      split_ifs
      · rw [Fin.coe_castPred, Fin.val_succ, pow_succ]; ring
      · simp
  · rintro ⟨p, q⟩ - -
    by_cases h : p.castSucc < q
    · simp only [h, dite_true, ne_eq, Prod.mk.injEq, not_and]
      intro h'
      rw [Fin.ext_iff, Fin.val_pred] at h'
      rw [Fin.lt_def] at h; simp only [Fin.val_castSucc] at h
      rw [Fin.ext_iff, Fin.val_castSucc]; omega
    · simp only [h, dite_false, ne_eq, Prod.mk.injEq, not_and]
      intro h'
      rw [Fin.ext_iff, Fin.coe_castPred] at h'
      intro h''
      rw [Fin.ext_iff, Fin.val_succ] at h''
      omega
  · rintro ⟨p, q⟩ -
    by_cases h : p.castSucc < q
    · have h' : ¬ (q.pred (Fin.ne_zero_of_lt h)).castSucc < p.castSucc := by
        rw [Fin.lt_def]; rw [Fin.lt_def] at h
        simp only [Fin.val_castSucc, Fin.val_pred, Fin.coe_castPred, Fin.val_succ] at h ⊢
        omega
      simp only [h, dite_true]
      rw [dif_neg h']
      simp
    · have h' : (q.castPred (Fin.ne_last_of_lt (lt_of_le_of_lt (not_lt.1 h)
          (Fin.castSucc_lt_last p)))).castSucc < p.succ := by
        rw [Fin.lt_def]; rw [Fin.lt_def] at h
        simp only [Fin.val_castSucc, Fin.val_pred, Fin.coe_castPred, Fin.val_succ] at h ⊢
        omega
      simp only [h, dite_false]
      rw [dif_pos h']
      simp

open scoped Classical in
/-- The face-sign sum over the factorisations `a = γ ≫ β` of `a : Δ_n → Δ_{n+2}` through
`Δ_{n+1}` vanishes. -/
lemma sum_faceSign_factorization {n : ℕ} (a : ⦋n⦌ₛ ⟶ ⦋n + 2⦌ₛ) [Fintype (Factorization a)] :
    ∑ x : Factorization a, (if (x.1.1 : ℕ) = n + 1 then
      faceSign (homEquiv x.1.2.1) * faceSign (homEquiv x.1.2.2) else 0) = 0 := by
  refine Eq.trans ?_ (sum_sign_pairs a)
  symm
  refine Finset.sum_bij_ne_zero (fun pq _ h ↦ ⟨⟨⟨n + 1, by omega⟩, δs pq.1, δs pq.2⟩,
    by by_contra hc; exact h (if_neg hc)⟩) (fun _ _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · rintro ⟨p, q⟩ _ _ ⟨p', q'⟩ _ _ h
    have h' := congrArg Subtype.val h
    simp only [Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq, true_and] at h'
    rw [δs_injective h'.1, δs_injective h'.2]
  · rintro ⟨⟨⟨k, hk⟩, γ, β⟩, hx⟩ - h
    have hk' : k = n + 1 := by by_contra hc; exact h (if_neg hc)
    subst hk'
    obtain ⟨p, rfl⟩ := eq_δs γ
    obtain ⟨q, rfl⟩ := eq_δs β
    exact ⟨(p, q), Finset.mem_univ _, by simpa [faceSign_δs] using hx, rfl⟩
  · rintro ⟨p, q⟩ - h
    have hc : δs p ≫ δs q = a := by by_contra hc; exact h (if_neg hc)
    simp only [hc, if_true, faceSign_δs]

end Combinatorics

section System

open SemiSimplexCategory

variable (B : Type u) [Category.{v} B] [Preadditive B]

/-- The constant system over `(Δ)₊`: every fibre `A(n)` is `B`, every inverse image `p(a)^*` and
every `p(e_n)^*`, `p(e_n)_#` is the identity functor, and every comparison isomorphism is the
identity (BBD 3.2.6 for the constant augmented semi-simplicial object at a point). -/
abbrev constSystem : SimplicialFiberedSystem B where
  fiber _ := B
  pull _ := 𝟭 B
  pullComp _ _ := Iso.refl _
  pullId _ := Iso.refl _
  pullComp_assoc _ _ _ _ := by simp
  pullComp_id_left _ _ := by simp
  pullComp_id_right _ _ := by simp
  pullBase _ := 𝟭 B
  pushBase _ := 𝟭 B
  adj _ := Adjunction.id
  pullBaseComp _ := Iso.refl _
  pullBaseComp_comp _ _ _ := by simp
  pullBaseComp_id _ _ := by simp

variable {B}

lemma comp_apply {X Y Z : (constSystem B).Tot} (f : (constSystem B).TotHom X Y)
    (g : (constSystem B).TotHom Y Z) {n m : ℕ} (a : ⦋n⦌ₛ ⟶ ⦋m⦌ₛ) :
    TotHom.comp f g n m a = letI := Fintype.ofFinite (Factorization a)
      (∑ x : Factorization a,
        (f _ _ x.1.2.1 : (X.obj n : B) ⟶ (Y.obj x.1.1 : B)) ≫
          (g _ _ x.1.2.2 : _ ⟶ (Z.obj m : B)) : (X.obj n : B) ⟶ (Z.obj m : B)) := by
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  show (𝟙 (X.obj n : B)) ≫ 𝟙 _ ≫ _ ≫ _ = _
  rw [Category.id_comp, Category.id_comp]
  rfl

lemma id_apply_self (X : (constSystem B).Tot) {n : ℕ} (a : ⦋n⦌ₛ ⟶ ⦋n⦌ₛ) :
    TotHom.id X n n a = 𝟙 _ := by
  rw [eq_id_of_hom a]
  simp only [TotHom.id, dite_true]
  show eqToHom _ ≫ 𝟙 _ = _
  rw [Category.comp_id]
  rfl

lemma id_apply_ne (X : (constSystem B).Tot) {n m : ℕ} (a : ⦋n⦌ₛ ⟶ ⦋m⦌ₛ) (h : n ≠ m) :
    TotHom.id X n m a = 0 :=
  dif_neg h

/-- The factorisation `a = 𝟙 ≫ a`. -/
def factId {n m : ℕ} (a : ⦋n⦌ₛ ⟶ ⦋m⦌ₛ) : Factorization a :=
  ⟨⟨⟨n, Nat.lt_succ_of_le (le_of_hom a)⟩, 𝟙 _, a⟩, Category.id_comp a⟩

/-- The factorisation `a = a ≫ 𝟙`. -/
def factId' {n m : ℕ} (a : ⦋n⦌ₛ ⟶ ⦋m⦌ₛ) : Factorization a :=
  ⟨⟨⟨m, Nat.lt_succ_self m⟩, a, 𝟙 _⟩, Category.comp_id a⟩

lemma eq_factId {n m : ℕ} {a : ⦋n⦌ₛ ⟶ ⦋m⦌ₛ} (x : Factorization a) (h : (x.1.1 : ℕ) = n) :
    x = factId a := by
  rcases x with ⟨⟨⟨k, hk⟩, γ, β⟩, hx⟩
  dsimp only at h
  subst h
  obtain rfl := eq_id_of_hom γ
  rw [Category.id_comp] at hx
  subst hx
  rfl

lemma eq_factId' {n m : ℕ} {a : ⦋n⦌ₛ ⟶ ⦋m⦌ₛ} (x : Factorization a) (h : (x.1.1 : ℕ) = m) :
    x = factId' a := by
  rcases x with ⟨⟨⟨k, hk⟩, γ, β⟩, hx⟩
  dsimp only at h
  subst h
  obtain rfl := eq_id_of_hom β
  rw [Category.comp_id] at hx
  subst hx
  rfl

lemma val_le {n m : ℕ} {a : ⦋n⦌ₛ ⟶ ⦋m⦌ₛ} (x : Factorization a) :
    n ≤ x.1.1 ∧ (x.1.1 : ℕ) ≤ m :=
  ⟨le_of_hom x.1.2.1, le_of_hom x.1.2.2⟩

/-- Reassociating a double factorisation: `a = (γ₁ ≫ γ₂) ≫ β ↦ a = γ₁ ≫ (γ₂ ≫ β)`. -/
def assocFun {n m : ℕ} (a : ⦋n⦌ₛ ⟶ ⦋m⦌ₛ) (y : Σ x : Factorization a, Factorization x.1.2.1) :
    Σ x : Factorization a, Factorization x.1.2.2 :=
  ⟨⟨⟨⟨y.2.1.1, by have := y.2.1.1.2; have := y.1.1.1.2; omega⟩, y.2.1.2.1,
      y.2.1.2.2 ≫ y.1.1.2.2⟩, by rw [← Category.assoc, y.2.2, y.1.2]⟩,
    ⟨⟨y.1.1.1, y.2.1.2.2, y.1.1.2.2⟩, rfl⟩⟩

/-- Reassociating a double factorisation: `a = γ ≫ (β₁ ≫ β₂) ↦ a = (γ ≫ β₁) ≫ β₂`. -/
def assocInv {n m : ℕ} (a : ⦋n⦌ₛ ⟶ ⦋m⦌ₛ) (y : Σ x : Factorization a, Factorization x.1.2.2) :
    Σ x : Factorization a, Factorization x.1.2.1 :=
  ⟨⟨⟨y.2.1.1, y.1.1.2.1 ≫ y.2.1.2.1, y.2.1.2.2⟩,
      by rw [Category.assoc, y.2.2, y.1.2]⟩,
    ⟨⟨⟨y.1.1.1, Nat.lt_succ_of_le (le_of_hom y.2.1.2.1)⟩, y.1.1.2.1, y.2.1.2.1⟩, rfl⟩⟩

lemma assocInv_assocFun_mk {n m : ℕ} (a : ⦋n⦌ₛ ⟶ ⦋m⦌ₛ) (k : Fin (m + 1))
    (γ : ⦋n⦌ₛ ⟶ ⦋(k : ℕ)⦌ₛ) (β : ⦋(k : ℕ)⦌ₛ ⟶ ⦋m⦌ₛ) (hx : γ ≫ β = a) (l : Fin (k + 1))
    (γ₁ : ⦋n⦌ₛ ⟶ ⦋(l : ℕ)⦌ₛ) (γ₂ : ⦋(l : ℕ)⦌ₛ ⟶ ⦋(k : ℕ)⦌ₛ) (hy : γ₁ ≫ γ₂ = γ) :
    assocInv a (assocFun a ⟨⟨⟨k, γ, β⟩, hx⟩, ⟨⟨l, γ₁, γ₂⟩, hy⟩⟩) =
      ⟨⟨⟨k, γ, β⟩, hx⟩, ⟨⟨l, γ₁, γ₂⟩, hy⟩⟩ := by
  subst hy
  rfl

lemma assocFun_assocInv_mk {n m : ℕ} (a : ⦋n⦌ₛ ⟶ ⦋m⦌ₛ) (k : Fin (m + 1))
    (γ : ⦋n⦌ₛ ⟶ ⦋(k : ℕ)⦌ₛ) (β : ⦋(k : ℕ)⦌ₛ ⟶ ⦋m⦌ₛ) (hx : γ ≫ β = a) (l : Fin (m + 1))
    (β₁ : ⦋(k : ℕ)⦌ₛ ⟶ ⦋(l : ℕ)⦌ₛ) (β₂ : ⦋(l : ℕ)⦌ₛ ⟶ ⦋m⦌ₛ) (hy : β₁ ≫ β₂ = β) :
    assocFun a (assocInv a ⟨⟨⟨k, γ, β⟩, hx⟩, ⟨⟨l, β₁, β₂⟩, hy⟩⟩) =
      ⟨⟨⟨k, γ, β⟩, hx⟩, ⟨⟨l, β₁, β₂⟩, hy⟩⟩ := by
  subst hy
  rfl

lemma assocInv_assocFun {n m : ℕ} (a : ⦋n⦌ₛ ⟶ ⦋m⦌ₛ)
    (y : Σ x : Factorization a, Factorization x.1.2.1) : assocInv a (assocFun a y) = y := by
  rcases y with ⟨⟨⟨k, γ, β⟩, hx⟩, ⟨⟨l, γ₁, γ₂⟩, hy⟩⟩
  exact assocInv_assocFun_mk a k γ β hx l γ₁ γ₂ hy

lemma assocFun_assocInv {n m : ℕ} (a : ⦋n⦌ₛ ⟶ ⦋m⦌ₛ)
    (y : Σ x : Factorization a, Factorization x.1.2.2) : assocFun a (assocInv a y) = y := by
  rcases y with ⟨⟨⟨k, γ, β⟩, hx⟩, ⟨⟨l, β₁, β₂⟩, hy⟩⟩
  exact assocFun_assocInv_mk a k γ β hx l β₁ β₂ hy

/-- Reassociating double factorisations. -/
def assocEquiv {n m : ℕ} (a : ⦋n⦌ₛ ⟶ ⦋m⦌ₛ) :
    (Σ x : Factorization a, Factorization x.1.2.1) ≃
      (Σ x : Factorization a, Factorization x.1.2.2) :=
  ⟨assocFun a, assocInv a, assocInv_assocFun a, assocFun_assocInv a⟩

lemma eStarD_self (K : CochainComplex B ℤ) (q : ℤ) {n : ℕ} (a : ⦋n⦌ₛ ⟶ ⦋n⦌ₛ) :
    (constSystem B).eStarD K q n n a = ((-1 : ℤ) ^ n) • K.d (q - n) (q + 1 - n) := by
  simp [eStarD]
  exact Category.id_comp _

lemma eStarD_succ (K : CochainComplex B ℤ) (q : ℤ) {n : ℕ} (a : ⦋n⦌ₛ ⟶ ⦋n + 1⦌ₛ) :
    (constSystem B).eStarD K q n (n + 1) a = faceSign (homEquiv a) •
      (K.XIsoOfEq (by push_cast; ring : q - n = q + 1 - ((n + 1 : ℕ) : ℤ))).hom := by
  simp [eStarD]
  exact Category.id_comp _

lemma eStarD_zero (K : CochainComplex B ℤ) (q : ℤ) {n k : ℕ} (a : ⦋n⦌ₛ ⟶ ⦋k⦌ₛ) (h₁ : k ≠ n)
    (h₂ : k ≠ n + 1) : (constSystem B).eStarD K q n k a = 0 := by
  simp [eStarD, h₁, h₂]
  exact comp_zero

lemma eStarMap_self {K L : CochainComplex B ℤ} (φ : K ⟶ L) (q : ℤ) {n : ℕ} (a : ⦋n⦌ₛ ⟶ ⦋n⦌ₛ) :
    (constSystem B).eStarMap φ q n n a = φ.f (q - n) := by
  simp [eStarMap]
  exact Category.id_comp _

lemma eStarMap_ne {K L : CochainComplex B ℤ} (φ : K ⟶ L) (q : ℤ) {n k : ℕ} (a : ⦋n⦌ₛ ⟶ ⦋k⦌ₛ)
    (h : k ≠ n) : (constSystem B).eStarMap φ q n k a = 0 := by
  simp [eStarMap, h]
  exact comp_zero

lemma sq_zero_aux (K : CochainComplex B ℤ) (q : ℤ) (n : ℕ) :
    ((-1 : ℤ) ^ n • K.d (q - n) (q + 1 - n)) ≫ ((-1 : ℤ) ^ n • K.d (q + 1 - n) (q + 1 + 1 - n)) =
      0 := by
  rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, HomologicalComplex.d_comp_d, smul_zero,
    smul_zero]

lemma face_aux (K : CochainComplex B ℤ) (q : ℤ) (n : ℕ) (s : ℤ)
    (h₁ : q + 1 - (n : ℤ) = q + 1 + 1 - ((n + 1 : ℕ) : ℤ))
    (h₂ : q - (n : ℤ) = q + 1 - ((n + 1 : ℕ) : ℤ)) :
    ((-1 : ℤ) ^ n • K.d (q - n) (q + 1 - n)) ≫ (s • (K.XIsoOfEq h₁).hom) +
      (s • (K.XIsoOfEq h₂).hom) ≫
        ((-1 : ℤ) ^ (n + 1) • K.d (q + 1 - ((n + 1 : ℕ) : ℤ)) (q + 1 + 1 - ((n + 1 : ℕ) : ℤ))) =
      0 := by
  simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul,
    HomologicalComplex.d_comp_XIsoOfEq_hom, HomologicalComplex.XIsoOfEq_hom_comp_d]
  rw [← add_smul, pow_succ]
  convert zero_smul ℤ _
  ring

lemma two_face_aux (K : CochainComplex B ℤ) (s t : ℤ) {p₁ p₂ p₃ : ℤ} (h₁ : p₁ = p₂)
    (h₂ : p₂ = p₃) : (s • (K.XIsoOfEq h₁).hom) ≫ (t • (K.XIsoOfEq h₂).hom) =
      (s * t) • (K.XIsoOfEq (h₁.trans h₂)).hom := by
  rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul,
    HomologicalComplex.XIsoOfEq_hom_comp_XIsoOfEq_hom]

lemma map_d_aux {K L : CochainComplex B ℤ} (φ : K ⟶ L) (s : ℤ) (p p' : ℤ) :
    φ.f p ≫ (s • L.d p p') = (s • K.d p p') ≫ φ.f p' := by
  rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp, HomologicalComplex.Hom.comm]

lemma map_iso_aux {K L : CochainComplex B ℤ} (φ : K ⟶ L) (s : ℤ) {p p' : ℤ} (h : p = p') :
    φ.f p ≫ (s • (L.XIsoOfEq h).hom) = (s • (K.XIsoOfEq h).hom) ≫ φ.f p' := by
  rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp, HomologicalComplex.XIsoOfEq_hom_naturality]

/-- The constant system is coherent: `tot(A₊)` is the incidence category of `(Δ)₊` over `B`, and
`d² = 0` on `e^*K` is the vanishing of the face-sign sums (`sum_faceSign_factorization`). -/
instance isCoherent : (constSystem B).IsCoherent where
  id_comp {X Y} f := by
    funext n m a
    rw [comp_apply, Finset.sum_eq_single (factId a)]
    · dsimp only [factId]
      rw [id_apply_self]
      exact Category.id_comp _
    · intro x _ hx
      rw [id_apply_ne X _ (fun h ↦ hx (eq_factId x h.symm))]
      exact zero_comp
    · simp
  comp_id {X Y} f := by
    funext n m a
    rw [comp_apply, Finset.sum_eq_single (factId' a)]
    · dsimp only [factId']
      rw [id_apply_self]
      exact Category.comp_id _
    · intro x _ hx
      rw [id_apply_ne Y _ (fun h ↦ hx (eq_factId' x h))]
      exact comp_zero
    · simp
  assoc {W X Y Z} f g h := by
    funext n m a
    simp only [comp_apply, Preadditive.sum_comp, Preadditive.comp_sum]
    letI := fun x : Factorization a ↦ Fintype.ofFinite (Factorization x.1.2.1)
    letI := fun x : Factorization a ↦ Fintype.ofFinite (Factorization x.1.2.2)
    letI := Fintype.ofFinite (Factorization a)
    refine (Fintype.sum_sigma (fun s : Σ x : Factorization a, Factorization x.1.2.1 ↦
      ((f _ _ s.2.1.2.1 : (W.obj n : B) ⟶ (X.obj s.2.1.1 : B)) ≫
        (g _ _ s.2.1.2.2 : _ ⟶ (Y.obj s.1.1.1 : B))) ≫
          (h _ _ s.1.1.2.2 : _ ⟶ (Z.obj m : B)))).symm.trans ?_
    refine (Fintype.sum_equiv (assocEquiv a) _
      (fun s : Σ x : Factorization a, Factorization x.1.2.2 ↦
        (f _ _ s.1.1.2.1 : (W.obj n : B) ⟶ (X.obj s.1.1.1 : B)) ≫
          (g _ _ s.2.1.2.1 : _ ⟶ (Y.obj s.2.1.1 : B)) ≫
            (h _ _ s.2.1.2.2 : _ ⟶ (Z.obj m : B))) ?_).trans (Fintype.sum_sigma _)
    rintro ⟨⟨⟨k, γ, β⟩, hx⟩, ⟨⟨l, γ₁, γ₂⟩, hy⟩⟩
    exact Category.assoc _ _ _
  idComponent_id X n := by
    show 𝟙 _ ≫ _ = _
    rw [id_apply_self]
    exact Category.id_comp _
  idComponent_comp {X Y Z} f g n := by
    show 𝟙 _ ≫ _ = (𝟙 _ ≫ _) ≫ (𝟙 _ ≫ _)
    simp only [Category.id_comp]
    rw [comp_apply, Finset.sum_eq_single (factId (𝟙 _))]
    · rfl
    · intro x _ hx
      exact absurd (eq_factId x (le_antisymm (val_le x).2 (val_le x).1)) hx
    · simp
  add_comp f f' g := by
    funext n m a
    simp only [comp_apply, Pi.add_apply, Preadditive.add_comp, Finset.sum_add_distrib]
  comp_add f g g' := by
    funext n m a
    simp only [comp_apply, Pi.add_apply, Preadditive.comp_add, Finset.sum_add_distrib]
  eStarD_comp K q := by
    funext n m a
    rw [comp_apply]
    show _ = 0
    have hnm := le_of_hom a
    by_cases h0 : m = n
    · subst h0
      rw [Finset.sum_eq_single (factId a)]
      · dsimp only [factId]
        rw [eStarD_self, eStarD_self]
        exact sq_zero_aux K q m
      · intro x _ hx
        have h1 : (x.1.1 : ℕ) ≠ m := fun h ↦ hx (eq_factId x h)
        rw [eStarD_zero K q _ h1 (by have := (val_le x).2; omega)]
        exact zero_comp
      · simp
    by_cases h1 : m = n + 1
    · subst h1
      have hne : factId a ≠ factId' a := fun h ↦ by
        have := congrArg (fun x : Factorization a ↦ (x.1.1 : ℕ)) h
        simp [factId, factId'] at this
      rw [Finset.sum_eq_add (factId a) (factId' a) hne]
      · dsimp only [factId, factId']
        rw [eStarD_self, eStarD_succ, eStarD_succ, eStarD_self]
        exact face_aux K q n _ _ _
      · intro x _ hx
        exfalso
        have := val_le x
        rcases Nat.lt_or_ge (x.1.1 : ℕ) (n + 1) with h | h
        · exact hx.1 (eq_factId x (by omega))
        · exact hx.2 (eq_factId' x (by omega))
      · simp
      · simp
    by_cases h2 : m = n + 2
    · subst h2
      have key : ∀ x : Factorization a,
          ((constSystem B).eStarD K q _ _ x.1.2.1 ≫ (constSystem B).eStarD K (q + 1) _ _ x.1.2.2 :
            K.X (q - n) ⟶ K.X (q + 1 + 1 - ((n + 2 : ℕ) : ℤ))) =
          (if (x.1.1 : ℕ) = n + 1 then
            faceSign (homEquiv x.1.2.1) * faceSign (homEquiv x.1.2.2) else 0) •
            (K.XIsoOfEq (by push_cast; ring)).hom := by
        rintro ⟨⟨⟨k, hk⟩, γ, β⟩, hx⟩
        dsimp only
        by_cases hk1 : k = n + 1
        · subst hk1
          rw [eStarD_succ, eStarD_succ, if_pos rfl]
          exact two_face_aux K _ _ _ _
        · rw [if_neg hk1, zero_smul]
          by_cases hk0 : k = n
          · subst hk0
            rw [eStarD_zero K (q + 1) β (by omega) (by omega)]
            exact comp_zero
          · rw [eStarD_zero K q γ hk0 hk1]
            exact zero_comp
      refine (Finset.sum_congr rfl fun x _ ↦ key x).trans ?_
      rw [← Finset.sum_smul, sum_faceSign_factorization, zero_smul]
      rfl
    · refine Finset.sum_eq_zero fun x _ ↦ ?_
      by_cases hk0 : (x.1.1 : ℕ) = n
      · rw [eStarD_zero K (q + 1) x.1.2.2 (by omega) (by omega)]
        exact comp_zero
      by_cases hk1 : (x.1.1 : ℕ) = n + 1
      · rw [eStarD_zero K (q + 1) x.1.2.2 (by omega) (by omega)]
        exact comp_zero
      · rw [eStarD_zero K q x.1.2.1 hk0 hk1]
        exact zero_comp
  eStarMap_comm {K L} φ q := by
    funext n m a
    rw [comp_apply, comp_apply, Finset.sum_eq_single (factId a),
      Finset.sum_eq_single (factId' a)]
    · dsimp only [factId, factId']
      rw [eStarMap_self, eStarMap_self]
      have hnm := le_of_hom a
      by_cases h0 : m = n
      · subst h0
        rw [eStarD_self, eStarD_self]
        exact map_d_aux φ _ _ _
      by_cases h1 : m = n + 1
      · subst h1
        rw [eStarD_succ, eStarD_succ]
        exact map_iso_aux φ _ _
      · rw [eStarD_zero K q a h0 h1, eStarD_zero L q a h0 h1]
        exact comp_zero.trans zero_comp.symm
    · intro x _ hx
      rw [eStarMap_ne φ (q + 1) x.1.2.2 (fun h ↦ hx (eq_factId' x h.symm))]
      exact comp_zero
    · simp
    · intro x _ hx
      rw [eStarMap_ne φ q x.1.2.1 (fun h ↦ hx (eq_factId x h))]
      exact zero_comp
    · simp

end System

section Model

/-- The constant system over `B = ModuleCat ℤ` (abelian groups). -/
abbrev S₀ : SimplicialFiberedSystem (ModuleCat.{0} ℤ) := constSystem _

/-- The object of `tot(A₊)` with `ℤ` in row `0` and `0` in the rows `n ≥ 1`. -/
def rowZero : S₀.Tot :=
  ⟨fun n ↦ match n with
    | 0 => ModuleCat.of ℤ ℤ
    | _ + 1 => ModuleCat.of ℤ PUnit⟩

/-- The zero object of `tot(A₊)`: `0` in every row. -/
def zeroTot : S₀.Tot :=
  ⟨fun _ ↦ ModuleCat.of ℤ PUnit⟩

lemma isZero_punit : IsZero (ModuleCat.of ℤ PUnit.{1}) :=
  ModuleCat.isZero_of_subsingleton _

lemma isZero_tot (X : S₀.Tot) (h : ∀ n, IsZero (X.obj n)) : IsZero X := by
  rw [IsZero.iff_id_eq_zero]
  funext n m a
  exact (h m).eq_of_tgt _ _

/-- The complex `L` of `C(tot A₊)`: `rowZero` in degree `0`, zero elsewhere. -/
noncomputable def complexL : CochainComplex S₀.Tot ℤ :=
  CochainComplex.of (fun p ↦ if p = 0 then rowZero else zeroTot) (fun _ ↦ 0)
    (fun _ ↦ zero_comp)

lemma isZero_complexL (p : ℤ) (n : ℕ) (h : p ≠ 0 ∨ n ≠ 0) : IsZero ((complexL.X p).obj n) := by
  show IsZero ((if p = 0 then rowZero else zeroTot).obj n)
  split_ifs with hp
  · rcases n with _ | n
    · omega
    · exact isZero_punit
  · exact isZero_punit

/-- `L = ℤ` (row `0`, degree `0`) as an object of `C(tot A₊)⁺`, with lower bound `0`. -/
noncomputable def objL : S₀.totPlus.FullSubcategory :=
  ⟨complexL, 0, fun n m hm ↦ isZero_complexL _ _ (by omega)⟩

lemma isZero_eSharpX (p : ℤ) (hp : p ≠ 0) : IsZero (eSharpX objL p) := by
  rw [IsZero.iff_id_eq_zero]
  exact biproduct.hom_ext _ _ fun j ↦ (isZero_complexL p j (Or.inl hp)).eq_of_tgt _ _

lemma eSharpD_comp (p : ℤ) : eSharpD objL p ≫ eSharpD objL (p + 1) = 0 := by
  by_cases hp : p = 0
  · rw [(isZero_eSharpX (p + 1) (by omega)).eq_of_src (eSharpD objL (p + 1)) 0, comp_zero]
  · exact (isZero_eSharpX p hp).eq_of_src _ _

instance : (eSharp objL eSharpD_comp).IsStrictlyGE 0 := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  exact isZero_eSharpX i (by omega)

lemma bInftyF_comm (p : ℤ) : bInftyF objL eSharpD_comp p ≫ objL.obj.d p (p + 1) =
    (S₀.eStar (eSharp objL eSharpD_comp)).d p (p + 1) ≫ bInftyF objL eSharpD_comp (p + 1) := by
  rw [show objL.obj.d p (p + 1) = 0 by simp [objL, complexL]; rfl, comp_zero]
  by_cases hp : p + 1 = 0
  · exact ((isZero_tot _ fun n ↦ isZero_eSharpX (p - n) (by omega)).eq_of_src _ _).symm
  · exact ((isZero_tot _ fun n ↦ isZero_complexL (p + 1) n (Or.inl hp)).eq_of_tgt _ _).symm

/-- Model: BBD's explicit chain-level counit `b_∞ : e^*e_#L ⟶ L` (3.2.13–3.2.14) for the
constant system over `ModuleCat ℤ` (`A(n) = A(-1) = Ab`, all `p(a)^*`, `p(e_n)^*`, `p(e_n)_#` the
identity) and `L = ℤ` in row `0`, degree `0`. Here `e_#L = ℤ` in degree `0`, `e^*e_#L` is `ℤ` in
row `n`, degree `n` for every `n`, and `b_∞` is the projection onto row `0`. The triangle
identity is `unitApp_comp_eSharpMap_bInfty`. -/
noncomputable def counit : ChainLevelCounit objL eSharpD_comp 0 :=
  ⟨bInfty objL eSharpD_comp bInftyF_comm,
    SimplicialFiberedSystem.Sanity.unitApp_comp_eSharpMap_bInfty objL eSharpD_comp bInftyF_comm 0⟩

/-- `e_#L` is nonzero in degree `0`: its row-`0` summand is `ℤ`. -/
lemma not_isZero_eSharpX_zero : ¬ IsZero (eSharpX objL 0) := by
  intro h
  have h1 : IsZero ((S₀.pushBase 0).obj ((objL.obj.X 0).obj 0)) :=
    h.of_mono (biproduct.ι (fun n : Fin ((0 - totPlusBound objL).toNat + 1) ↦
      (S₀.pushBase n).obj ((objL.obj.X 0).obj n)) ⟨0, Nat.succ_pos _⟩)
  change IsZero (ModuleCat.of ℤ ℤ) at h1
  rw [ModuleCat.isZero_of_iff_subsingleton] at h1
  exact zero_ne_one (Subsingleton.elim (0 : ℤ) 1)

/-- The model is not the degenerate counit: `b_∞ ≠ 0`. -/
theorem counit_hom_ne_zero : counit.hom ≠ 0 :=
  SimplicialFiberedSystem.ChainLevelCounit.Sanity.hom_ne_zero counit 0 not_isZero_eSharpX_zero

end Model

end RT.Witnesses.Algebra.Homology.DerivedCategory.Realization
