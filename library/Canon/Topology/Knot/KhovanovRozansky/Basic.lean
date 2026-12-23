import Canon.Lemmas.ComplementaryLemmas.KhovanovRozansky.CrossingDegrees
import Canon.Topology.Knot.KhovanovRozansky.MOY
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Dimension.Finrank

universe u

open CategoryTheory MvPolynomial Kronecker

structure MarkedDiagram where
  (M C A O : Type)
  [fintypeM : Fintype M] [fintypeC : Fintype C] [fintypeA : Fintype A] [fintypeO : Fintype O]
  [decEqM : DecidableEq M] [decEqC : DecidableEq C] [decEqA : DecidableEq A]
  boundary : Finset M
  src : A → M
  tgt : A → M
  inMark : C → Fin 2 → M
  outMark : C → Fin 2 → M
  positive : C → Bool
  dartEnd : (A ⊕ C × Fin 2 × Bool) × Bool → M ⊕ C
  dartEnd_eq : ∀ d, dartEnd d = match d with
    | (.inl a, b) => .inl (cond b (tgt a) (src a))
    | (.inr (c, i, true), b) => cond b (.inr c) (.inl (inMark c i))
    | (.inr (c, i, false), b) => cond b (.inl (outMark c i)) (.inr c)
  valence : ∀ m, if m ∈ boundary then Fintype.card {d // dartEnd d = .inl m} = 1 else
    Fintype.card {d // dartEnd d = .inl m ∧ d.2 = true} = 1 ∧
      Fintype.card {d // dartEnd d = .inl m ∧ d.2 = false} = 1
  rot : Equiv.Perm ((A ⊕ C × Fin 2 × Bool) × Bool)
  rot_end : ∀ d, dartEnd (rot d) = dartEnd d
  rot_ne : ∀ d m, dartEnd d = .inl m → m ∉ boundary → rot d ≠ d
  rot_crossing : ∀ c, rot (.inr (c, 0, true), true) = (.inr (c, 1, true), true) ∧
    rot (.inr (c, 1, true), true) = (.inr (c, 1, false), false) ∧
    rot (.inr (c, 1, false), false) = (.inr (c, 0, false), false) ∧
    rot (.inr (c, 0, false), false) = (.inr (c, 0, true), true)
  planar : Fintype.card M + Fintype.card C +
      Nat.card (Quot fun a b : (A ⊕ C × Fin 2 × Bool) × Bool => b = rot (a.1, !a.2)) =
    Fintype.card (A ⊕ C × Fin 2 × Bool) +
      2 * Nat.card (Quot fun a b : (A ⊕ C × Fin 2 × Bool) × Bool => b = rot a ∨ b = (a.1, !a.2))
  outer : ∀ d d' (b b' : M), b ∈ boundary → b' ∈ boundary → dartEnd d = .inl b →
    dartEnd d' = .inl b' →
    Quot.mk (fun a c : (A ⊕ C × Fin 2 × Bool) × Bool => c = rot a ∨ c = (a.1, !a.2)) d =
      Quot.mk _ d' →
    Quot.mk (fun a c : (A ⊕ C × Fin 2 × Bool) × Bool => c = rot (a.1, !a.2)) d = Quot.mk _ d'

attribute [instance] MarkedDiagram.fintypeM MarkedDiagram.fintypeC MarkedDiagram.fintypeA
  MarkedDiagram.fintypeO MarkedDiagram.decEqM MarkedDiagram.decEqC MarkedDiagram.decEqA

structure FactorizationComplex {R : Type u} [CommRing R] {σ : Type*} [SetLike σ R]
    (𝒜 : ℤ → σ) (δ : ℤ) (w : R) extends GradedFactorization 𝒜 δ w where
  hdeg : ι → ℤ
  d_hdeg : ∀ i j, hdeg i ≠ hdeg j → d i j = 0
  D : Matrix ι ι R
  D_eq_zero : ∀ i j, hdeg i ≠ hdeg j + 1 ∨ parity i ≠ parity j → D i j = 0
  D_mem : ∀ i j, D i j ∈ 𝒜 (deg j - deg i)
  D_mul_D : D * D = 0
  D_mul_d : D * d = d * D

namespace FactorizationComplex

variable {R : Type u} [CommRing R] {σ : Type*} [SetLike σ R] [AddSubgroupClass σ R]
  {𝒜 : ℤ → σ} {δ : ℤ} {w w' : R}

def hsign (M : FactorizationComplex 𝒜 δ w) : Matrix M.ι M.ι R :=
  Matrix.diagonal fun i => if Even (M.hdeg i) then 1 else -1

def congrPotential (M : FactorizationComplex 𝒜 δ w) (h : w = w') : FactorizationComplex 𝒜 δ w' :=
  ⟨M.toGradedFactorization.congrPotential h, M.hdeg, M.d_hdeg, M.D, M.D_eq_zero, M.D_mem,
    M.D_mul_D, M.D_mul_d⟩

def ofFactorization (F : GradedFactorization 𝒜 δ w) : FactorizationComplex 𝒜 δ w :=
  ⟨F, fun _ => 0, fun _ _ h => absurd rfl h, 0, fun _ _ _ => rfl, fun _ _ => zero_mem _,
    Matrix.zero_mul _, by rw [Matrix.zero_mul, Matrix.mul_zero]⟩

def tensor (M : FactorizationComplex 𝒜 δ w) (N : FactorizationComplex 𝒜 δ w') :
    FactorizationComplex 𝒜 δ (w + w') where
  toGradedFactorization := M.toGradedFactorization.tensor N.toGradedFactorization
  hdeg x := M.hdeg x.1 + N.hdeg x.2
  d_hdeg := by
    rintro ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ h
    show M.d x₁ y₁ * (1 : Matrix N.ι N.ι R) x₂ y₂ + M.sign x₁ y₁ * N.d x₂ y₂ = 0
    by_cases h₁ : x₁ = y₁ <;> by_cases h₂ : x₂ = y₂
    · exact absurd (by rw [h₁, h₂]) h
    · rw [Matrix.one_apply_ne h₂, mul_zero, N.d_hdeg x₂ y₂ fun e =>
        h (show M.hdeg x₁ + N.hdeg x₂ = M.hdeg y₁ + N.hdeg y₂ by rw [h₁, e]), mul_zero, add_zero]
    · rw [FreeFactorization.sign, Matrix.diagonal_apply_ne _ h₁, zero_mul, add_zero,
        M.d_hdeg x₁ y₁ fun e =>
          h (show M.hdeg x₁ + N.hdeg x₂ = M.hdeg y₁ + N.hdeg y₂ by rw [h₂, e]), zero_mul]
    · rw [Matrix.one_apply_ne h₂, FreeFactorization.sign, Matrix.diagonal_apply_ne _ h₁,
        mul_zero, zero_mul, add_zero]
  D := M.D ⊗ₖ (1 : Matrix N.ι N.ι R) + M.hsign ⊗ₖ N.D
  D_eq_zero := by
    rintro ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ h
    show M.D x₁ y₁ * (1 : Matrix N.ι N.ι R) x₂ y₂ + M.hsign x₁ y₁ * N.D x₂ y₂ = 0
    by_cases h₁ : x₁ = y₁ <;> by_cases h₂ : x₂ = y₂
    · subst h₁ h₂
      rw [M.D_eq_zero x₁ x₁ (Or.inl (by omega)), N.D_eq_zero x₂ x₂ (Or.inl (by omega)), zero_mul,
        mul_zero, add_zero]
    · subst h₁
      rw [Matrix.one_apply_ne h₂, mul_zero, zero_add, N.D_eq_zero x₂ y₂ ?_, mul_zero]
      rcases h with h | h
      · exact Or.inl fun e =>
          h (show M.hdeg x₁ + N.hdeg x₂ = M.hdeg x₁ + N.hdeg y₂ + 1 by rw [e]; ring)
      · exact Or.inr fun e =>
          h (show M.parity x₁ + N.parity x₂ = M.parity x₁ + N.parity y₂ by rw [e])
    · subst h₂
      rw [hsign, Matrix.diagonal_apply_ne _ h₁, zero_mul, add_zero, M.D_eq_zero x₁ y₁ ?_, zero_mul]
      rcases h with h | h
      · exact Or.inl fun e =>
          h (show M.hdeg x₁ + N.hdeg x₂ = M.hdeg y₁ + N.hdeg x₂ + 1 by rw [e]; ring)
      · exact Or.inr fun e =>
          h (show M.parity x₁ + N.parity x₂ = M.parity y₁ + N.parity x₂ by rw [e])
    · rw [Matrix.one_apply_ne h₂, hsign, Matrix.diagonal_apply_ne _ h₁, mul_zero, zero_mul,
        add_zero]
  D_mem := by
    rintro ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
    show M.D x₁ y₁ * (1 : Matrix N.ι N.ι R) x₂ y₂ + M.hsign x₁ y₁ * N.D x₂ y₂ ∈
      𝒜 (M.deg y₁ + N.deg y₂ - (M.deg x₁ + N.deg x₂))
    refine add_mem ?_ ?_
    · by_cases h : x₂ = y₂
      · have e : M.deg y₁ + N.deg y₂ - (M.deg x₁ + N.deg y₂) = M.deg y₁ - M.deg x₁ := by ring
        rw [h, Matrix.one_apply_eq, mul_one, e]; exact M.D_mem x₁ y₁
      · rw [Matrix.one_apply_ne h, mul_zero]; exact zero_mem _
    · by_cases h : x₁ = y₁
      · have e : M.deg y₁ + N.deg y₂ - (M.deg y₁ + N.deg x₂) = N.deg y₂ - N.deg x₂ := by ring
        rw [h, hsign, Matrix.diagonal_apply_eq, e]
        split_ifs
        · rw [one_mul]; exact N.D_mem x₂ y₂
        · rw [neg_one_mul]; exact neg_mem (N.D_mem x₂ y₂)
      · rw [hsign, Matrix.diagonal_apply_ne _ h, zero_mul]; exact zero_mem _
  D_mul_D := by
    have hT : M.hsign * M.hsign = 1 := by
      rw [hsign, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; ext i; split_ifs <;> simp only [mul_one, mul_neg, neg_neg]
    have hDT : M.D * M.hsign + M.hsign * M.D = 0 := by
      ext i j
      simp only [hsign, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
        Matrix.zero_apply]
      by_cases h : M.hdeg i = M.hdeg j + 1
      · simp only [h, Int.even_add_one]; split_ifs <;> ring
      · rw [M.D_eq_zero i j (Or.inl h)]; ring
    have key : (M.D ⊗ₖ (1 : Matrix N.ι N.ι R) + M.hsign ⊗ₖ N.D) *
        (M.D ⊗ₖ (1 : Matrix N.ι N.ι R) + M.hsign ⊗ₖ N.D) = 0 := by
      simp only [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul, M.D_mul_D, N.D_mul_D,
        hT, Matrix.one_mul, Matrix.mul_one, Matrix.zero_kronecker, Matrix.kronecker_zero,
        zero_add, add_zero]
      rw [← Matrix.add_kronecker, add_comm, hDT, Matrix.zero_kronecker]
    exact key
  D_mul_d := by
    have hAS : M.D * M.sign = M.sign * M.D := by
      ext i j
      simp only [FreeFactorization.sign, Matrix.mul_diagonal, Matrix.diagonal_mul]
      by_cases h : M.parity i = M.parity j
      · rw [h, mul_comm]
      · rw [M.D_eq_zero i j (Or.inr h), zero_mul, mul_zero]
    have hTd : M.hsign * M.d = M.d * M.hsign := by
      ext i j
      simp only [hsign, Matrix.mul_diagonal, Matrix.diagonal_mul]
      by_cases h : M.hdeg i = M.hdeg j
      · rw [h, mul_comm]
      · rw [M.d_hdeg i j h, zero_mul, mul_zero]
    have hTS : M.hsign * M.sign = M.sign * M.hsign := by
      rw [hsign, FreeFactorization.sign, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_mul_diagonal]
      congr 1; ext i; exact mul_comm _ _
    have key : (M.D ⊗ₖ (1 : Matrix N.ι N.ι R) + M.hsign ⊗ₖ N.D) *
        (M.d ⊗ₖ (1 : Matrix N.ι N.ι R) + M.sign ⊗ₖ N.d) =
        (M.d ⊗ₖ (1 : Matrix N.ι N.ι R) + M.sign ⊗ₖ N.d) *
          (M.D ⊗ₖ (1 : Matrix N.ι N.ι R) + M.hsign ⊗ₖ N.D) := by
      simp only [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
        Matrix.mul_one, M.D_mul_d, N.D_mul_d, hAS, hTd, hTS]
      abel
    exact key

def tensorList {ι : Type} (w : ι → R) (M : ∀ i, FactorizationComplex 𝒜 δ (w i)) :
    (l : List ι) → FactorizationComplex 𝒜 δ (l.map w).sum
  | [] =>
    ofFactorization (GradedFactorization.tensorList w (fun i => (M i).toGradedFactorization) [])
  | i :: l => ((M i).tensor (tensorList w M l)).congrPotential
    (by rw [List.map_cons, List.sum_cons])

variable [SetLike.GradedMonoid 𝒜]

def ofMap (a : ℤ) {X₀ X₁ : GradedFactorization 𝒜 δ w} (f : X₀ ⟶ X₁) :
    FactorizationComplex 𝒜 δ w where
  ι := X₀.ι ⊕ X₁.ι
  parity := Sum.elim X₀.parity X₁.parity
  deg := Sum.elim X₀.deg X₁.deg
  d := Matrix.fromBlocks X₀.d 0 0 X₁.d
  d_odd := by rintro (i | i) (j | j) h; exacts [X₀.d_odd i j h, rfl, rfl, X₁.d_odd i j h]
  d_mul_d := by
    rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul]
    simp only [X₀.d_mul_d, X₁.d_mul_d, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      smul_zero]
  d_mem := by rintro (i | i) (j | j); exacts [X₀.d_mem i j, zero_mem _, zero_mem _, X₁.d_mem i j]
  hdeg := Sum.elim (fun _ => a) fun _ => a + 1
  d_hdeg := by rintro (i | i) (j | j) h; exacts [absurd rfl h, rfl, rfl, absurd rfl h]
  D := Matrix.fromBlocks 0 0 f.1 0
  D_eq_zero := by
    rintro (i | i) (j | j) h
    · rfl
    · rfl
    · rcases h with h | h
      · exact absurd rfl h
      · exact (f.2.1 i j).1 fun e => h (show X₁.parity i = X₀.parity j by rw [e, add_zero])
    · rfl
  D_mem := by
    rintro (i | i) (j | j)
    · exact zero_mem _
    · exact zero_mem _
    · show f.1 i j ∈ 𝒜 (X₀.deg j - X₁.deg i)
      simpa only [add_zero] using (f.2.1 i j).2
    · exact zero_mem _
  D_mul_D := by
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, Matrix.fromBlocks_zero]
  D_mul_d := by
    have hf : X₁.d * f.1 = f.1 * X₀.d := f.2.2
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hf]

end FactorizationComplex

namespace FactorizationComplex

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R] {𝒜 : ℤ → Submodule k R}
  {δ : ℤ} {w : R}

def gradedPart (C : FactorizationComplex 𝒜 δ w) (h : ℤ) (s : ZMod 2) (m : ℤ) :
    Submodule k (C.ι → R) :=
  Submodule.pi Set.univ fun b => if C.hdeg b = h ∧ C.parity b = s then 𝒜 (m - C.deg b) else ⊥

abbrev homologyPiece (C : FactorizationComplex 𝒜 δ w) (i : ℤ) (e : ZMod 2) (j : ℤ) : Type u :=
  ↥(C.gradedPart i e j ⊓ LinearMap.ker ((Matrix.toLin' C.d).restrictScalars k) ⊓
      ((C.gradedPart (i + 1) (e + 1) (j - δ)).map ((Matrix.toLin' C.d).restrictScalars k)).comap
        ((Matrix.toLin' C.D).restrictScalars k)) ⧸
    ((C.gradedPart i (e + 1) (j - δ)).map ((Matrix.toLin' C.d).restrictScalars k) ⊔
      (C.gradedPart (i - 1) e j ⊓ LinearMap.ker ((Matrix.toLin' C.d).restrictScalars k)).map
        ((Matrix.toLin' C.D).restrictScalars k)).comap
      (C.gradedPart i e j ⊓ LinearMap.ker ((Matrix.toLin' C.d).restrictScalars k) ⊓
        ((C.gradedPart (i + 1) (e + 1) (j - δ)).map
          ((Matrix.toLin' C.d).restrictScalars k)).comap
          ((Matrix.toLin' C.D).restrictScalars k)).subtype

def cycles (C : FactorizationComplex 𝒜 δ w) (h : ℤ) (s : ZMod 2) (m : ℤ) :
    Submodule k (C.ι → R) :=
  C.gradedPart h s m ⊓ LinearMap.ker ((Matrix.toLin' C.d).restrictScalars k)

def reducedRel (C : FactorizationComplex 𝒜 δ w) (t : R) (a : ℤ) (_ht : t ∈ 𝒜 a) (h : ℤ)
    (s : ZMod 2) (m : ℤ) : Submodule k (C.ι → R) :=
  (C.gradedPart h (s + 1) (m - δ)).map ((Matrix.toLin' C.d).restrictScalars k) ⊔
    (C.cycles h s (m - a)).map ((LinearMap.lsmul R (C.ι → R) t).restrictScalars k)

abbrev reducedTerm (C : FactorizationComplex 𝒜 δ w) (t : R) (a : ℤ) (ht : t ∈ 𝒜 a) (h : ℤ)
    (s : ZMod 2) (m : ℤ) : Type u :=
  ↥(C.cycles h s m) ⧸ (C.reducedRel t a ht h s m).comap (C.cycles h s m).subtype

variable [SetLike.GradedMonoid 𝒜]

def reducedD (C : FactorizationComplex 𝒜 δ w) (t : R) (a : ℤ) (ht : t ∈ 𝒜 a) {h h' : ℤ}
    (hh : h' = h + 1) (s : ZMod 2) (m : ℤ) :
    C.reducedTerm t a ht h s m →ₗ[k] C.reducedTerm t a ht h' s m :=
  have hgr : ∀ {s : ZMod 2} {m : ℤ} {x : C.ι → R}, x ∈ C.gradedPart h s m →
      Matrix.toLin' C.D x ∈ C.gradedPart h' s m := by
    intro s m x hx
    subst hh
    refine Submodule.mem_pi.2 fun b _ => ?_
    rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
    have hx' := fun c => Submodule.mem_pi.1 hx c (Set.mem_univ c)
    split_ifs with hb
    · refine Submodule.sum_mem _ fun c _ => ?_
      have hc := hx' c
      split_ifs at hc with hc'
      · have := SetLike.GradedMul.mul_mem (C.D_mem b c) hc
        rwa [show C.deg c - C.deg b + (m - C.deg c) = m - C.deg b by ring] at this
      · rw [(Submodule.mem_bot k).1 hc, mul_zero]; exact zero_mem _
    · refine (Submodule.mem_bot k).2 (Finset.sum_eq_zero fun c _ => ?_)
      have hc := hx' c
      split_ifs at hc with hc'
      · rw [C.D_eq_zero b c (by
          by_contra hn; rw [not_or, not_not, not_not] at hn
          exact hb ⟨by rw [hn.1, hc'.1], by rw [hn.2, hc'.2]⟩),
          zero_mul]
      · rw [(Submodule.mem_bot k).1 hc, mul_zero]
  have hcyc : ∀ {s : ZMod 2} {m : ℤ} {x : C.ι → R}, x ∈ C.cycles h s m →
      Matrix.toLin' C.D x ∈ C.cycles h' s m := by
    intro s m x hx
    refine ⟨hgr hx.1, ?_⟩
    have hd : Matrix.toLin' C.d x = 0 := hx.2
    change Matrix.toLin' C.d (Matrix.toLin' C.D x) = 0
    rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, ← C.D_mul_d, Matrix.toLin'_mul,
      LinearMap.comp_apply, hd, map_zero]
  Submodule.mapQ _ _ (((Matrix.toLin' C.D).restrictScalars k).restrict fun _ hx => hcyc hx) (by
    rintro ⟨x, hx⟩ hxr
    obtain ⟨y, ⟨v, hv, rfl⟩, z, ⟨u, hu, rfl⟩, hyz⟩ := Submodule.mem_sup.1 hxr
    change Matrix.toLin' C.D x ∈ C.reducedRel t a ht h' s m
    have hyz' : x = Matrix.toLin' C.d v + t • u := hyz.symm
    rw [hyz', map_add, map_smul]
    refine Submodule.add_mem_sup ⟨Matrix.toLin' C.D v, hgr hv, ?_⟩
      ⟨Matrix.toLin' C.D u, hcyc hu, rfl⟩
    change Matrix.toLin' C.d (Matrix.toLin' C.D v) = Matrix.toLin' C.D (Matrix.toLin' C.d v)
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← Matrix.toLin'_mul,
      ← Matrix.toLin'_mul, C.D_mul_d])

abbrev reducedHomology (C : FactorizationComplex 𝒜 δ w) (t : R) (a : ℤ) (ht : t ∈ 𝒜 a) (h : ℤ)
    (s : ZMod 2) (m : ℤ) : Type u :=
  ↥(LinearMap.ker (C.reducedD t a ht (h' := h + 1) rfl s m)) ⧸
    (LinearMap.range (C.reducedD t a ht (h := h - 1) (sub_add_cancel h 1).symm s m)).comap
      (LinearMap.ker (C.reducedD t a ht (h' := h + 1) rfl s m)).subtype

end FactorizationComplex

namespace KhovanovRozansky

variable {R : Type u} [CommRing R] {σ : Type*} [SetLike σ R] [AddSubgroupClass σ R]
  {𝒜 : ℤ → σ} [SetLike.GradedMonoid 𝒜] {δ : ℤ} {w : R}

def crossingComplex (n : ℕ) {X₀ X₁ : GradedFactorization 𝒜 δ w} (positive : Bool)
    (χ₀ : (GradedFactorization.twist 0 (1 - n)).obj X₀ ⟶ (GradedFactorization.twist 0 (-n)).obj X₁)
    (χ₁ : (GradedFactorization.twist 0 n).obj X₁ ⟶ (GradedFactorization.twist 0 (n - 1)).obj X₀) :
    FactorizationComplex 𝒜 δ w :=
  cond positive (FactorizationComplex.ofMap 0 χ₀) (FactorizationComplex.ofMap (-1) χ₁)

def circleFactorization (n : ℕ) : GradedFactorization 𝒜 δ (0 : R) :=
  ⟨⟨Fin n, fun _ => 1, fun a => 2 * a + 1 - n, 0, fun _ _ _ => rfl,
    by rw [Matrix.zero_mul, zero_smul]⟩, fun _ _ => zero_mem _⟩

noncomputable def eulerCharacteristic (h : ℤ → ℤ → ℕ) : LaurentPolynomial ℤ :=
  ∑ᶠ i : ℤ, ∑ᶠ j : ℤ, ((i.negOnePow : ℤ) * h i j) • LaurentPolynomial.T j

noncomputable def poincarePolynomial (h : ℤ → ℤ → ℕ) : AddMonoidAlgebra ℤ (ℤ × ℤ) :=
  ∑ᶠ i : ℤ, ∑ᶠ j : ℤ, AddMonoidAlgebra.single (i, j) (h i j : ℤ)

end KhovanovRozansky

namespace MarkedDiagram

variable (D : MarkedDiagram) (k : Type u) [CommRing k] (n : ℕ)

abbrev grading : ℤ → Submodule k (MvPolynomial D.M k) := weightedHomogeneousSubmodule k fun _ => 2

noncomputable def boundaryPotential : MvPolynomial D.boundary k :=
  orientedPotential k n fun b =>
    if ∃ d : (D.A ⊕ D.C × Fin 2 × Bool) × Bool, d.2 = true ∧ D.dartEnd d = .inl b.1 then 1 else -1

noncomputable def piecePotential : D.C ⊕ D.A ⊕ D.O → MvPolynomial D.M k
  | .inl c => ∑ i, (X (D.outMark c i) ^ (n + 1) - X (D.inMark c i) ^ (n + 1))
  | .inr (.inl a) => X (D.tgt a) ^ (n + 1) - X (D.src a) ^ (n + 1)
  | .inr (.inr _) => 0

end MarkedDiagram

namespace ComplementaryLemmas.GradedFactorization

variable {R : Type u} [CommRing R] {σ : Type*} [SetLike σ R] [AddSubgroupClass σ R]
  {𝒜 : ℤ → σ} {δ : ℤ} {w : R}

/-- The graded factorization given by two square matrices of size two: `P` from the even part,
with a basis of the degrees `p`, to the odd part, with a basis of the degrees `q`, and `Q` back. -/
def ofBlocks (p q : Fin 2 → ℤ) (P Q : Matrix (Fin 2) (Fin 2) R)
    (hP : ∀ i j, P i j ∈ 𝒜 (p j - q i + δ)) (hQ : ∀ i j, Q i j ∈ 𝒜 (q j - p i + δ))
    (hQP : Q * P = w • (1 : Matrix (Fin 2) (Fin 2) R))
    (hPQ : P * Q = w • (1 : Matrix (Fin 2) (Fin 2) R)) : GradedFactorization 𝒜 δ w where
  ι := Fin 2 ⊕ Fin 2
  parity := Sum.elim 0 1
  deg := Sum.elim p q
  d := Matrix.fromBlocks 0 Q P 0
  d_odd := by
    rintro (i | i) (j | j) h
    exacts [rfl, absurd (show (0 : ZMod 2) = 1 + 1 by decide) h, absurd (zero_add 1).symm h, rfl]
  d_mul_d := by
    rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul]
    simp only [hQP, hPQ, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, smul_zero]
  d_mem := by
    rintro (i | i) (j | j)
    exacts [zero_mem _, hQ i j, hP i j, zero_mem _]

variable [SetLike.GradedMonoid 𝒜]

/-- The homomorphism `M{a} → N{b}` between two graded factorizations given by matrices that is
itself given by two matrices of degree `a - b`: `F₀` between the even parts and `F₁` between the
odd parts. -/
def homOfBlocks {p q p' q' : Fin 2 → ℤ} {P Q P' Q' : Matrix (Fin 2) (Fin 2) R}
    {hP : ∀ i j, P i j ∈ 𝒜 (p j - q i + δ)} {hQ : ∀ i j, Q i j ∈ 𝒜 (q j - p i + δ)}
    {hQP : Q * P = w • (1 : Matrix (Fin 2) (Fin 2) R)}
    {hPQ : P * Q = w • (1 : Matrix (Fin 2) (Fin 2) R)}
    {hP' : ∀ i j, P' i j ∈ 𝒜 (p' j - q' i + δ)} {hQ' : ∀ i j, Q' i j ∈ 𝒜 (q' j - p' i + δ)}
    {hQP' : Q' * P' = w • (1 : Matrix (Fin 2) (Fin 2) R)}
    {hPQ' : P' * Q' = w • (1 : Matrix (Fin 2) (Fin 2) R)} (a b : ℤ)
    (F₀ F₁ : Matrix (Fin 2) (Fin 2) R) (hF₀ : ∀ i j, F₀ i j ∈ 𝒜 (p j - p' i + (a - b)))
    (hF₁ : ∀ i j, F₁ i j ∈ 𝒜 (q j - q' i + (a - b))) (h₀ : F₁ * P = P' * F₀)
    (h₁ : F₀ * Q = Q' * F₁) :
    (GradedFactorization.twist 0 a).obj (ofBlocks (𝒜 := 𝒜) (δ := δ) p q P Q hP hQ hQP hPQ) ⟶
      (GradedFactorization.twist 0 b).obj (ofBlocks p' q' P' Q' hP' hQ' hQP' hPQ') :=
  ⟨Matrix.fromBlocks F₀ 0 0 F₁, by
    rintro (i | i) (j | j)
    · refine ⟨fun h => absurd (by rfl) h, ?_⟩
      show F₀ i j ∈ 𝒜 (p j + a - (p' i + b) + 0)
      convert hF₀ i j using 2; ring
    · exact ⟨fun _ => rfl, zero_mem _⟩
    · exact ⟨fun _ => rfl, zero_mem _⟩
    · refine ⟨fun h => absurd (by rfl) h, ?_⟩
      show F₁ i j ∈ 𝒜 (q j + a - (q' i + b) + 0)
      convert hF₁ i j using 2; ring, by
    show Matrix.fromBlocks 0 Q' P' 0 * Matrix.fromBlocks F₀ 0 0 F₁ =
      Matrix.fromBlocks F₀ 0 0 F₁ * Matrix.fromBlocks 0 Q P 0
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, h₀, h₁]⟩

end ComplementaryLemmas.GradedFactorization

namespace ComplementaryLemmas.MarkedDiagram

open _root_.KhovanovRozansky

variable (D : MarkedDiagram) (k : Type u) [CommRing k] (n : ℕ) (c : D.C)

/-- The potential of the crossing `c` is `x₁ⁿ⁺¹ + x₂ⁿ⁺¹ - x₃ⁿ⁺¹ - x₄ⁿ⁺¹`, with `x₁`, `x₂` at the
marks on the two strands that leave `c` and `x₃`, `x₄` at the marks on the two that enter it. -/
theorem sub_eq_piecePotential :
    X (D.outMark c 0) ^ (n + 1) + X (D.outMark c 1) ^ (n + 1) - X (D.inMark c 1) ^ (n + 1) -
      X (D.inMark c 0) ^ (n + 1) = D.piecePotential k n (.inl c) := by
  simp only [MarkedDiagram.piecePotential, Fin.sum_univ_two]
  ring

/-- The factorization `C(Γ⁰)` of the oriented resolution of the crossing `c`, in which one arc
runs from the mark `x₄` to `x₁` and one from `x₃` to `x₂`.  It is given by the matrices `P₀`, `P₁`
of Khovanov and Rozansky in a basis of the even part of the degrees `0` and `2 - 2 n` and a basis
of the odd part of the degrees `1 - n` and `1 - n`. -/
noncomputable def resolutionZero :
    GradedFactorization (D.grading k) (n + 1) (D.piecePotential k n (.inl c)) :=
  GradedFactorization.ofBlocks ![0, 2 - 2 * n] ![1 - n, 1 - n] _ _
    (KhovanovRozansky.resolutionZero_fst_mem k n _ _ _ _)
    (KhovanovRozansky.resolutionZero_snd_mem k n _ _ _ _)
    ((resolutionZeroMatrices_snd_mul_fst n _ _ _ _).trans
      (congrArg (· • 1) (sub_eq_piecePotential D k n c)))
    ((resolutionZeroMatrices_fst_mul_snd n _ _ _ _).trans
      (congrArg (· • 1) (sub_eq_piecePotential D k n c)))

/-- The factorization `C(Γ¹)` of the resolution of the crossing `c` with a wide edge.  It is given
by the matrices `Q₁`, `Q₂` of Khovanov and Rozansky in a basis of the even part of the degrees
`-1` and `3 - 2 n` and a basis of the odd part of the degrees `-n` and `2 - n`. -/
noncomputable def resolutionOne :
    GradedFactorization (D.grading k) (n + 1) (D.piecePotential k n (.inl c)) :=
  GradedFactorization.ofBlocks ![-1, 3 - 2 * n] ![-n, 2 - n] _ _
    (KhovanovRozansky.resolutionOne_fst_mem k n _ _ _ _)
    (KhovanovRozansky.resolutionOne_snd_mem k n _ _ _ _)
    ((resolutionOneMatrices_snd_mul_fst n _ _ _ _).trans
      (congrArg (· • 1) (sub_eq_piecePotential D k n c)))
    ((resolutionOneMatrices_fst_mul_snd n _ _ _ _).trans
      (congrArg (· • 1) (sub_eq_piecePotential D k n c)))

/-- The map `χ₀ : C(Γ⁰) → C(Γ¹)` of Khovanov and Rozansky at the crossing `c`, given by their
matrices `U₀`, `U₁` with the integer parameter `μ`.  It has degree `1`, so that it is a
homomorphism `C(Γ⁰){1 - n} → C(Γ¹){-n}`. -/
noncomputable def chiZero (μ : ℤ) :
    (GradedFactorization.twist 0 (1 - n)).obj (resolutionZero D k n c) ⟶
      (GradedFactorization.twist 0 (-n)).obj (resolutionOne D k n c) :=
  GradedFactorization.homOfBlocks (1 - n) (-n) _ _
    (fun i j => by convert KhovanovRozansky.chiZero_fst_mem k n _ _ _ _ μ i j using 2; ring)
    (fun i j => by convert KhovanovRozansky.chiZero_snd_mem k n _ _ _ _ μ i j using 2; ring)
    (chiZeroMatrices_snd_mul n _ _ _ _ μ) (chiZeroMatrices_fst_mul n _ _ _ _ μ)

/-- The map `χ₁ : C(Γ¹) → C(Γ⁰)` of Khovanov and Rozansky at the crossing `c`, given by their
matrices `V₀`, `V₁` with the integer parameter `l`.  It has degree `1`, so that it is a
homomorphism `C(Γ¹){n} → C(Γ⁰){n - 1}`. -/
noncomputable def chiOne (l : ℤ) :
    (GradedFactorization.twist 0 n).obj (resolutionOne D k n c) ⟶
      (GradedFactorization.twist 0 (n - 1)).obj (resolutionZero D k n c) :=
  GradedFactorization.homOfBlocks n (n - 1) _ _
    (fun i j => by convert KhovanovRozansky.chiOne_fst_mem k n _ _ _ _ l i j using 2; ring)
    (fun i j => by convert KhovanovRozansky.chiOne_snd_mem k n _ _ _ _ l i j using 2; ring)
    (chiOneMatrices_snd_mul n _ _ _ _ l) (chiOneMatrices_fst_mul n _ _ _ _ l)

end ComplementaryLemmas.MarkedDiagram

namespace MarkedDiagram

open ComplementaryLemmas.MarkedDiagram

variable (D : MarkedDiagram) (k : Type u) [CommRing k] (n : ℕ)

/-- The maps `χ₀ : C(Γ⁰) → C(Γ¹)` and `χ₁ : C(Γ¹) → C(Γ⁰)` of degree `1` between the graded
factorizations of the two resolutions of a crossing, chosen for every crossing of the marked
diagram `D`.  The factorizations are those of Khovanov and Rozansky at the four marks next to the
crossing.  So are the maps, up to the values of the two integers `μ` and `λ` in their matrices,
which the source leaves open since different values give homotopic maps.

See more: standard textbooks
See more: khovanov-rozansky-matrix-factorizations-i p.81
See more: khovanov-rozansky-matrix-factorizations-i p.82
Convention: the coefficients are any commutative ring `k`, which is `ℚ` in the source, and `n = 0` is allowed. -/
structure CrossingData where
  /-- The map `χ₀` of each crossing. -/
  χ₀ : ∀ c, (GradedFactorization.twist 0 (1 - n)).obj (resolutionZero D k n c) ⟶
    (GradedFactorization.twist 0 (-n)).obj (resolutionOne D k n c)
  /-- The map `χ₁` of each crossing. -/
  χ₁ : ∀ c, (GradedFactorization.twist 0 n).obj (resolutionOne D k n c) ⟶
    (GradedFactorization.twist 0 (n - 1)).obj (resolutionZero D k n c)
  exists_chiZero : ∀ c, ∃ μ : ℤ, χ₀ c = chiZero D k n c μ
  exists_chiOne : ∀ c, ∃ l : ℤ, χ₁ c = chiOne D k n c l

noncomputable def arcFactorization (i j : D.M) :
    GradedFactorization (D.grading k) (n + 1) (X i ^ (n + 1) - X j ^ (n + 1)) :=
  (GradedFactorization.rankOne (∑ a ∈ Finset.range (n + 1), X i ^ a * X j ^ (n + 1 - 1 - a))
    (X i - X j) (1 - n) (by
      refine Submodule.sum_mem _ fun a ha => (mem_weightedHomogeneousSubmodule _ _ _ _).2 ?_
      convert ((isWeightedHomogeneous_X k (fun _ : D.M => (2 : ℤ)) i).pow a).mul
        ((isWeightedHomogeneous_X k (fun _ : D.M => (2 : ℤ)) j).pow (n + 1 - 1 - a)) using 1
      have := Finset.mem_range.1 ha
      simp only [nsmul_eq_mul]
      omega) (by
      have e : (1 - n : ℤ) + (n + 1) = 2 := by ring
      rw [e]
      exact sub_mem (isWeightedHomogeneous_X k _ i) (isWeightedHomogeneous_X k _ j))).congrPotential
    (geom_sum₂_mul _ _ _)

noncomputable def krComplex (E : D.CrossingData k n) :
    FactorizationComplex (D.grading k) (n + 1)
      (Finset.univ.toList.map (D.piecePotential k n)).sum :=
  FactorizationComplex.tensorList _ (fun p => match p with
    | .inl c => KhovanovRozansky.crossingComplex n (D.positive c) (E.χ₀ c) (E.χ₁ c)
    | .inr (.inl a) => .ofFactorization (D.arcFactorization k n (D.tgt a) (D.src a))
    | .inr (.inr _) => .ofFactorization (KhovanovRozansky.circleFactorization n))
    Finset.univ.toList

abbrev reducedKRTerm (E : D.CrossingData k n) (m : D.M) (i : ℤ) (e : ZMod 2) (j : ℤ) :
    Type u :=
  (D.krComplex k n E).reducedTerm (X m) 2
    ((mem_weightedHomogeneousSubmodule _ _ _ _).2 (isWeightedHomogeneous_X k _ m)) i e (j + 1 - n)

noncomputable def reducedKRComplex (E : D.CrossingData k n) (m : D.M) (i : ℤ) (e : ZMod 2)
    (j : ℤ) : D.reducedKRTerm k n E m i e j →ₗ[k] D.reducedKRTerm k n E m (i + 1) e j :=
  (D.krComplex k n E).reducedD (X m) 2
    ((mem_weightedHomogeneousSubmodule _ _ _ _).2 (isWeightedHomogeneous_X k _ m)) rfl e (j + 1 - n)

end MarkedDiagram

namespace MarkedDiagram

variable (D : MarkedDiagram) (k : Type u) [Field k] (n : ℕ)

abbrev krHomology [CharZero k] [NeZero n] (E : D.CrossingData k n) (i j : ℤ) : Type u :=
  (D.krComplex k n E).homologyPiece i 0 j × (D.krComplex k n E).homologyPiece i 1 j

noncomputable def krEulerCharacteristic [CharZero k] [NeZero n]
    (E : D.CrossingData k n) : LaurentPolynomial ℤ :=
  KhovanovRozansky.eulerCharacteristic fun i j => Module.finrank k (D.krHomology k n E i j)

abbrev reducedKRHomology [CharZero k] [NeZero n] (E : D.CrossingData k n) (m : D.M) (i j : ℤ) :
    Type u :=
  (D.krComplex k n E).reducedHomology (X m) 2
      ((mem_weightedHomogeneousSubmodule _ _ _ _).2 (isWeightedHomogeneous_X k _ m)) i 0
      (j + 1 - n) ×
    (D.krComplex k n E).reducedHomology (X m) 2
      ((mem_weightedHomogeneousSubmodule _ _ _ _).2 (isWeightedHomogeneous_X k _ m)) i 1
      (j + 1 - n)

noncomputable def reducedKRPolynomial [CharZero k] [NeZero n] (E : D.CrossingData k n)
    (m : D.M) :
    AddMonoidAlgebra ℤ (ℤ × ℤ) :=
  KhovanovRozansky.poincarePolynomial fun i j =>
    Module.finrank k (D.reducedKRHomology k n E m i j)

end MarkedDiagram
