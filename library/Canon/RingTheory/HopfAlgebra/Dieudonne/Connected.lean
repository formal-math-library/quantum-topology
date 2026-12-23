import Canon.RingTheory.HopfAlgebra.Connected
import Canon.RingTheory.HopfAlgebra.Dieudonne
import Mathlib.CategoryTheory.Functor.Trifunctor
import Mathlib.Algebra.Colimit.Module
import Mathlib.Algebra.Module.MinimalAxioms
import Mathlib.RingTheory.Bialgebra.Convolution
import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.RingTheory.WittVector.Domain
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller

noncomputable section

universe u v

open CategoryTheory TensorProduct Coalgebra WithConv

namespace TruncatedWittVector.CoordRing

variable (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ]

/-- The bialgebra map `Wtκ_m → Wtκ_k`, `a_{p^j} ↦ G j`, for coordinates `G` of a homomorphism of
group schemes `W_k → W_m`: `ε (G j) = 0` and `Δ (G j)` is the `j`-th Witt coordinate of the sum
`(G ⊗ 1) + (1 ⊗ G)`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.3.9.
Catalogue: ht-con-functoriality-of-the-dieudonn-module-and-the-induced-frobeni. -/
def bialgHomOfWitt {m k : ℕ} (G : Fin m → CoordRing p k κ)
    (hε : ∀ j, CoordRing.counit p k κ (G j) = 0)
    (hΔ : ∀ j : Fin m, CoordRing.comul p k κ (G j) =
      (WittVector.extendByZero p (fun i => G i ⊗ₜ[κ] (1 : CoordRing p k κ)) +
        WittVector.extendByZero p (fun i => (1 : CoordRing p k κ) ⊗ₜ[κ] G i)).coeff j) :
    CoordRing p m κ →ₐc[κ] CoordRing p k κ :=
  let g : CoordRing p m κ →ₐ[κ] CoordRing p k κ := MvPolynomial.aeval G
  have hg : ∀ i, g (MvPolynomial.X i) = G i := fun i => MvPolynomial.aeval_X G i
  have hm : ∀ (φ : CoordRing p m κ ⊗[κ] CoordRing p m κ →+* CoordRing p k κ ⊗[κ] CoordRing p k κ)
      (f : Fin m → CoordRing p m κ ⊗[κ] CoordRing p m κ), WittVector.map φ
        (WittVector.extendByZero p f) = WittVector.extendByZero p (fun i => φ (f i)) :=
    fun φ f => WittVector.ext fun i => by
      by_cases h : i < m <;> simp only [WittVector.extendByZero, WittVector.map_coeff,
        WittVector.coeff_mk, h, ↓reduceDIte, map_zero]
  BialgHom.ofAlgHom g
    (MvPolynomial.algHom_ext fun j => by
      show CoordRing.counit p k κ (g (MvPolynomial.X j)) = CoordRing.counit p m κ (MvPolynomial.X j)
      rw [hg, hε]
      exact (MvPolynomial.aeval_X (R := κ) (S₁ := κ) (fun _ => 0) j).symm)
    (MvPolynomial.algHom_ext fun j => by
      show Algebra.TensorProduct.map g g (CoordRing.comul p m κ (MvPolynomial.X j)) =
        CoordRing.comul p k κ (g (MvPolynomial.X j))
      rw [hg, hΔ, show CoordRing.comul p m κ (MvPolynomial.X j) = _ from MvPolynomial.aeval_X _ j,
        ← AlgHom.coe_toRingHom, ← WittVector.map_coeff, map_add, hm, hm]
      simp only [AlgHom.coe_toRingHom]
      congr 3 <;> funext i
      · erw [Algebra.TensorProduct.map_tmul, hg, map_one]
      · refine (Algebra.TensorProduct.map_tmul g g (1 : CoordRing p m κ)
          (MvPolynomial.X i : CoordRing p m κ)).trans ?_
        rw [map_one, hg])

/-- `bialgHomOfWitt` sends the generator `a_{p^j}` to the coordinate `G j`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.3.9.
Catalogue: ht-con-functoriality-of-the-dieudonn-module-and-the-induced-frobeni. -/
@[simp] lemma bialgHomOfWitt_X {m k : ℕ} (G : Fin m → CoordRing p k κ) (hε) (hΔ) (j : Fin m) :
    bialgHomOfWitt p κ G hε hΔ (MvPolynomial.X j) = G j :=
  MvPolynomial.aeval_X G j

/-- `Wtκ_n` is cocommutative: the Witt addition is commutative.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.3.9.
Catalogue: ht-con-functoriality-of-the-dieudonn-module-and-the-induced-frobeni. -/
instance (n : ℕ) : IsCocomm κ (CoordRing p n κ) where
  comm_comp_comul := by
    have hm : ∀ (φ : CoordRing p n κ ⊗[κ] CoordRing p n κ →+* CoordRing p n κ ⊗[κ] CoordRing p n κ)
        (f : Fin n → CoordRing p n κ ⊗[κ] CoordRing p n κ), WittVector.map φ
          (WittVector.extendByZero p f) = WittVector.extendByZero p (fun i => φ (f i)) :=
      fun φ f => WittVector.ext fun i => by
        by_cases h : i < n <;> simp only [WittVector.extendByZero, WittVector.map_coeff,
          WittVector.coeff_mk, h, ↓reduceDIte, map_zero]
    let φ :=
      (Algebra.TensorProduct.comm κ (CoordRing p n κ) (CoordRing p n κ)).toRingEquiv.toRingHom
    have hφ : ∀ a b : CoordRing p n κ, φ (a ⊗ₜ b) = b ⊗ₜ a := fun a b => rfl
    have key : (Algebra.TensorProduct.comm κ _ _).toAlgHom.comp (CoordRing.comul p n κ) =
        CoordRing.comul p n κ := MvPolynomial.algHom_ext fun j => by
      show (Algebra.TensorProduct.comm κ _ _) (CoordRing.comul p n κ (MvPolynomial.X j)) =
        CoordRing.comul p n κ (MvPolynomial.X j)
      rw [show CoordRing.comul p n κ (MvPolynomial.X j) = _ from MvPolynomial.aeval_X _ j]
      refine (WittVector.map_coeff φ _ _).symm.trans ?_
      rw [map_add, hm, hm]
      exact congrArg (fun W => WittVector.coeff W (j : ℕ)) (add_comm _ _)
    exact LinearMap.ext fun x => DFunLike.congr_fun key x

/-- The Verschiebung `V : Wtκ_{n+1} → Wtκ_n`, `a_1 ↦ 0`, `a_{p^{i+1}} ↦ a_{p^i}`, the comorphism
of `V : W_n → W_{n+1}`; precomposition with it is the inclusion `DM(H)ₙ ⊆ DM(H)ₙ₊₁`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.3.9.
Catalogue: ht-con-functoriality-of-the-dieudonn-module-and-the-induced-frobeni. -/
def verschiebungHom (n : ℕ) : CoordRing p (n + 1) κ →ₐc[κ] CoordRing p n κ :=
  bialgHomOfWitt p κ (Fin.cons (0 : CoordRing p n κ) fun i => MvPolynomial.X i)
    (fun j => Fin.cases (map_zero _)
      (fun i => MvPolynomial.aeval_X (R := κ) (S₁ := κ) (fun _ => 0) i) j)
    (fun j => by
      have hv : ∀ (f : Fin n → CoordRing p n κ ⊗[κ] CoordRing p n κ)
          (F : Fin (n + 1) → CoordRing p n κ ⊗[κ] CoordRing p n κ), F 0 = 0 →
          (∀ i, F i.succ = f i) → WittVector.extendByZero p F =
            WittVector.verschiebung (WittVector.extendByZero p f) := by
        intro f F h0 hs
        ext (_ | i)
        · simp only [WittVector.verschiebung_coeff_zero, WittVector.extendByZero,
            WittVector.coeff_mk, show 0 < n + 1 by omega, ↓reduceDIte, Fin.zero_eta, h0]
        · rw [WittVector.verschiebung_coeff_add_one]
          by_cases h : i < n
          · simp only [WittVector.extendByZero, WittVector.coeff_mk, add_lt_add_iff_right, h,
              ↓reduceDIte, ← hs, Fin.succ_mk]
          · simp only [WittVector.extendByZero, WittVector.coeff_mk, add_lt_add_iff_right, h,
              ↓reduceDIte]
      generalize hG : (Fin.cons (0 : CoordRing p n κ) fun i => MvPolynomial.X i :
        Fin (n + 1) → CoordRing p n κ) = G
      have hG0 : G 0 = 0 := by rw [← hG]; rfl
      have hGs : ∀ i : Fin n, G i.succ = MvPolynomial.X i := fun i => by rw [← hG]; rfl
      rw [hv (fun i => MvPolynomial.X i ⊗ₜ 1) (fun i => G i ⊗ₜ[κ] (1 : CoordRing p n κ))
          (by rw [hG0, zero_tmul]) (fun i => by rw [hGs]),
        hv (fun i => 1 ⊗ₜ MvPolynomial.X i) (fun i => (1 : CoordRing p n κ) ⊗ₜ[κ] G i)
          (by rw [hG0, tmul_zero]) (fun i => by rw [hGs]),
        ← map_add WittVector.verschiebung]
      refine Fin.cases ?_ (fun i => ?_) j
      · rw [hG0, map_zero, Fin.val_zero, WittVector.verschiebung_coeff_zero]
      · rw [hGs, Fin.val_succ, WittVector.verschiebung_coeff_add_one]
        exact MvPolynomial.aeval_X _ i)

/-- The inclusion `Wtκ_n → Wtκ_{n+1}`, `a_{p^i} ↦ a_{p^i}`, the comorphism of the restriction
`W_{n+1} → W_n`; precomposition with it is `V : DM(H)ₙ₊₁ → DM(H)ₙ`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.3.9.
Catalogue: ht-con-functoriality-of-the-dieudonn-module-and-the-induced-frobeni. -/
def restrictHom (n : ℕ) : CoordRing p n κ →ₐc[κ] CoordRing p (n + 1) κ :=
  bialgHomOfWitt p κ (fun i => MvPolynomial.X i.castSucc) (fun i => MvPolynomial.aeval_X _ _)
    (fun j => by
      have ht : ∀ f : Fin (n + 1) → CoordRing p (n + 1) κ ⊗[κ] CoordRing p (n + 1) κ,
          WittVector.truncate n (WittVector.extendByZero p f) =
            WittVector.truncate n (WittVector.extendByZero p fun i : Fin n => f i.castSucc) :=
        fun f => TruncatedWittVector.ext fun i => by
          simp only [WittVector.coeff_truncate, WittVector.extendByZero, WittVector.coeff_mk,
            i.is_lt, show (i : ℕ) < n + 1 by omega, ↓reduceDIte, Fin.castSucc_mk]
      rw [show CoordRing.comul p (n + 1) κ (MvPolynomial.X j.castSucc) = _ from
          MvPolynomial.aeval_X _ _, Fin.coe_castSucc, ← WittVector.coeff_truncate _ j,
        ← WittVector.coeff_truncate _ j, map_add, map_add, ht, ht])

variable [CharP κ p]

/-- The Frobenius `Wtκ_n → Wtκ_n`, `a_{p^i} ↦ a_{p^i}^p` (`F_{Wt}`, through which `F : H^(p) → H`
acts: `F(f) = f ∘ F_{Wt}`, `ρ_H(F x) = ρ_H(x)^p`).
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.3.9.
Catalogue: ht-con-functoriality-of-the-dieudonn-module-and-the-induced-frobeni. -/
def frobeniusHom (n : ℕ) : CoordRing p n κ →ₐc[κ] CoordRing p n κ :=
  bialgHomOfWitt p κ (fun i => MvPolynomial.X i ^ p)
    (fun i => by
      refine (map_pow (CoordRing.counit p n κ) (MvPolynomial.X i : CoordRing p n κ) p).trans ?_
      erw [show CoordRing.counit p n κ (MvPolynomial.X i) = 0 from
        MvPolynomial.aeval_X _ i, zero_pow (Fact.out : p.Prime).ne_zero])
    (fun j => by
      haveI : CharP (CoordRing p n κ ⊗[κ] CoordRing p n κ) p := charP_of_injective_algebraMap
        (Bialgebra.algebraMap_injective (R := κ) (CoordRing p n κ ⊗[κ] CoordRing p n κ)) p
      have hm : ∀ (f : Fin n → CoordRing p n κ ⊗[κ] CoordRing p n κ), WittVector.map
          (frobenius _ p) (WittVector.extendByZero p f) =
            WittVector.extendByZero p (fun i => frobenius _ p (f i)) :=
        fun f => WittVector.ext fun i => by
          by_cases h : i < n <;> simp only [WittVector.extendByZero, WittVector.map_coeff,
            WittVector.coeff_mk, h, ↓reduceDIte, map_zero]
      refine (map_pow (CoordRing.comul p n κ) (MvPolynomial.X j : CoordRing p n κ) p).trans ?_
      erw [show CoordRing.comul p n κ (MvPolynomial.X j) = _ from MvPolynomial.aeval_X _ j]
      rw [← frobenius_def, ← WittVector.map_coeff, map_add, hm, hm]
      simp only [frobenius_def]
      congr 3 <;> funext i
      · exact (Algebra.TensorProduct.tmul_pow _ _ _).trans (by rw [one_pow]; rfl)
      · exact (Algebra.TensorProduct.tmul_pow _ _ _).trans (by rw [one_pow]; rfl))

/-- Witt multiplication by `c ∈ W(κ)` on `Wtκ_n`: `a_{p^i} ↦ (c · a)_i`, the comorphism of
`x ↦ c x` on the ring scheme `W_n`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.3.12.
Catalogue: ht-con-w-module-structure-on-the-witt-hopf-algebra-and-on-dieudonn. -/
def wittMulHom (n : ℕ) (c : WittVector p κ) : CoordRing p n κ →ₐc[κ] CoordRing p n κ :=
  bialgHomOfWitt p κ (fun i => (WittVector.map (algebraMap κ (CoordRing p n κ)) c *
      WittVector.extendByZero (T := CoordRing p n κ) p (fun j => MvPolynomial.X j)).coeff i)
    (fun i => by
      have h0 : ∀ j, CoordRing.counit p n κ (MvPolynomial.X j) = 0 :=
        fun j => MvPolynomial.aeval_X _ j
      refine (WittVector.map_coeff (CoordRing.counit p n κ).toRingHom _ _).symm.trans ?_
      rw [map_mul, show WittVector.map (CoordRing.counit p n κ).toRingHom
          (WittVector.extendByZero (T := CoordRing p n κ) p fun j => MvPolynomial.X j) = 0 from
        WittVector.ext fun k => by
          by_cases h : k < n <;> simp only [AlgHom.toRingHom_eq_coe,
            WittVector.extendByZero, WittVector.map_coeff, WittVector.coeff_mk, h, ↓reduceDIte,
            RingHom.coe_coe, h0, map_zero, WittVector.zero_coeff],
        mul_zero, WittVector.zero_coeff])
    (fun j => by
      have hm : ∀ (φ : CoordRing p n κ →+* CoordRing p n κ ⊗[κ] CoordRing p n κ)
          (f : Fin n → CoordRing p n κ), WittVector.map φ (WittVector.extendByZero p f) =
            WittVector.extendByZero p (fun i => φ (f i)) :=
        fun φ f => WittVector.ext fun i => by
          by_cases h : i < n <;> simp only [WittVector.extendByZero, WittVector.map_coeff,
            WittVector.coeff_mk, h, ↓reduceDIte, map_zero]
      have hC : ∀ φ : CoordRing p n κ →ₐ[κ] CoordRing p n κ ⊗[κ] CoordRing p n κ,
          WittVector.map φ.toRingHom (WittVector.map (algebraMap κ _) c) =
            WittVector.map (algebraMap κ _) c :=
        fun φ => WittVector.ext fun i => by
          simp only [WittVector.map_coeff]
          exact φ.commutes _
      have htr : ∀ W : WittVector p (CoordRing p n κ ⊗[κ] CoordRing p n κ),
          WittVector.truncate n (WittVector.extendByZero p fun i : Fin n => W.coeff i) =
            WittVector.truncate n W :=
        fun W => TruncatedWittVector.ext fun i => by
          simp only [WittVector.extendByZero, dite_eq_ite, WittVector.coeff_truncate,
            WittVector.coeff_mk, Fin.is_lt, ↓reduceIte]
      have hφ : ∀ (φ : CoordRing p n κ →ₐ[κ] CoordRing p n κ ⊗[κ] CoordRing p n κ) (i : ℕ),
          φ ((WittVector.map (algebraMap κ (CoordRing p n κ)) c *
            WittVector.extendByZero (T := CoordRing p n κ) p (fun j => MvPolynomial.X j)).coeff i) =
          (WittVector.map (algebraMap κ _) c *
            WittVector.extendByZero p (fun j => φ (MvPolynomial.X j))).coeff i := fun φ i => by
        refine (WittVector.map_coeff φ.toRingHom _ _).symm.trans ?_
        rw [map_mul, hC]
        exact congrArg (fun W => (WittVector.map (algebraMap κ _) c * W).coeff i)
          (hm φ.toRingHom fun j => MvPolynomial.X j)
      have hc : ∀ i : Fin n, CoordRing.comul p n κ (MvPolynomial.X i) =
          (WittVector.extendByZero (T := CoordRing p n κ ⊗[κ] CoordRing p n κ) p
              (fun i => (MvPolynomial.X i : CoordRing p n κ) ⊗ₜ[κ]
              (1 : CoordRing p n κ)) + WittVector.extendByZero
            (T := CoordRing p n κ ⊗[κ] CoordRing p n κ) p (fun i =>
              (1 : CoordRing p n κ) ⊗ₜ[κ] (MvPolynomial.X i : CoordRing p n κ))).coeff i :=
        fun i => MvPolynomial.aeval_X _ i
      have hL : ∀ i : ℕ, (WittVector.map (algebraMap κ (CoordRing p n κ)) c *
            WittVector.extendByZero (T := CoordRing p n κ) p
              (fun j => MvPolynomial.X j)).coeff i ⊗ₜ[κ]
              (1 : CoordRing p n κ) = (WittVector.map (algebraMap κ _) c *
            WittVector.extendByZero (T := CoordRing p n κ ⊗[κ] CoordRing p n κ) p
              (fun i => (MvPolynomial.X i : CoordRing p n κ) ⊗ₜ[κ]
              (1 : CoordRing p n κ))).coeff i :=
        fun i => hφ (Algebra.TensorProduct.includeLeft (S := κ)) i
      have hR : ∀ i : ℕ, (1 : CoordRing p n κ) ⊗ₜ[κ]
            (WittVector.map (algebraMap κ (CoordRing p n κ)) c * WittVector.extendByZero
              (T := CoordRing p n κ) p (fun j => MvPolynomial.X j)).coeff i =
          (WittVector.map (algebraMap κ _) c * WittVector.extendByZero
            (T := CoordRing p n κ ⊗[κ] CoordRing p n κ) p (fun i =>
              (1 : CoordRing p n κ) ⊗ₜ[κ] (MvPolynomial.X i : CoordRing p n κ))).coeff i :=
        fun i => hφ Algebra.TensorProduct.includeRight i
      rw [hφ (CoordRing.comul p n κ)]
      simp only [hc, hL, hR]
      rw [← WittVector.coeff_truncate _ j, ← WittVector.coeff_truncate _ j, map_mul, map_add,
        htr, htr, htr, ← map_add (WittVector.truncate n), ← mul_add, map_mul])

/-- The antipode of `Wtκ_n` as a bialgebra map: Witt multiplication by `-1`, the comorphism of
`x ↦ -x` on `W_n` (its underlying algebra map is the antipode, checked where it is used).
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.3.9.
Catalogue: ht-con-functoriality-of-the-dieudonn-module-and-the-induced-frobeni. -/
def antipodeHom (n : ℕ) : CoordRing p n κ →ₐc[κ] CoordRing p n κ :=
  wittMulHom p κ n (-1)

variable [PerfectRing κ p]

/-- The endomorphism `[λ]` of `Wtκ_n` for `λ ∈ W(κ)`: Witt multiplication by `φ^{-(n-1)}(λ)`,
so `[τ(c)](a_{p^i}) = c^{p^{1+i-n}} a_{p^i}` and `W(κ) → W(κ)/pⁿ` acts on `Wtκ_n`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.3.12.
Catalogue: ht-con-w-module-structure-on-the-witt-hopf-algebra-and-on-dieudonn. -/
def wittSMul (n : ℕ) (a : WittVector p κ) : CoordRing p n κ →ₐc[κ] CoordRing p n κ :=
  wittMulHom p κ n ((⇑(WittVector.frobeniusEquiv p κ).symm)^[n - 1] a)

end TruncatedWittVector.CoordRing

open TruncatedWittVector

namespace HopfAlgebra

variable (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] (H : Type v) [CommRing H] [Bialgebra κ H]

/-- The level `DM(H)ₙ ≃ Hom_{Hopf}(Wtκ_n, H)` of the Dieudonné module: bialgebra maps
`Wtκ_n → H` with the convolution sum `(f + g)(x) = Σ f(x₁) g(x₂)`, zero `x ↦ ε(x)`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.3.9.
Catalogue: ht-con-functoriality-of-the-dieudonn-module-and-the-induced-frobeni. -/
abbrev DieudonneLevel (n : ℕ) : Type (max u v) :=
  Additive (WithConv (CoordRing p n κ →ₐc[κ] H))

namespace DieudonneLevel

/-- Precomposition `f ↦ f ∘ g` with a bialgebra map `g : Wtκ_m → Wtκ_k`, a homomorphism.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.3.9.
Catalogue: ht-con-functoriality-of-the-dieudonn-module-and-the-induced-frobeni. -/
def precomp {m k : ℕ} (g : CoordRing p m κ →ₐc[κ] CoordRing p k κ) :
    DieudonneLevel p κ H k →+ DieudonneLevel p κ H m := MonoidHom.toAdditive
  { toFun := fun f => toConv (f.ofConv.comp g)
    map_one' := WithConv.ext <| BialgHom.ext fun x => by
      simp only [BialgHom.comp_apply, BialgHom.convOne_apply, CoalgHomClass.counit_comp_apply]
    map_mul' := fun f f' => WithConv.ext <| BialgHom.coe_linearMap_injective <|
      LinearMap.convMul_comp_coalgHom_distrib (toConv (f.ofConv : CoordRing p k κ →ₗ[κ] H))
        (toConv (f'.ofConv : CoordRing p k κ →ₗ[κ] H)) g.toCoalgHom }

/-- Functoriality `DM(H)ₙ → DM(H')ₙ`, `f ↦ φ ∘ f`, of a bialgebra map `φ : H → H'`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.3.9.
Catalogue: ht-con-functoriality-of-the-dieudonn-module-and-the-induced-frobeni. -/
def map {H' : Type v} [CommRing H'] [Bialgebra κ H'] (φ : H →ₐc[κ] H') (n : ℕ) :
    DieudonneLevel p κ H n →+ DieudonneLevel p κ H' n := MonoidHom.toAdditive
  { toFun := fun f => toConv (φ.comp f.ofConv)
    map_one' := WithConv.ext <| BialgHom.ext fun x => by
      simp only [BialgHom.comp_apply, BialgHom.convOne_apply, AlgHomClass.commutes]
    map_mul' := fun f f' => WithConv.ext <| BialgHom.coe_toAlgHom_injective <| by
      have hmul : ∀ {K : Type v} [CommRing K] [Bialgebra κ K]
          (g g' : WithConv (CoordRing p n κ →ₐc[κ] K)),
          ((g * g').ofConv : CoordRing p n κ →ₐ[κ] K) =
            (toConv (g.ofConv : CoordRing p n κ →ₐ[κ] K) * toConv (g'.ofConv : _ →ₐ[κ] K)).ofConv :=
        fun g g' => congrArg ofConv (BialgHom.toAlgHom_convMul g g')
      rw [BialgHom.comp_toAlgHom, hmul, AlgHom.comp_convMul_distrib, hmul, BialgHom.comp_toAlgHom,
        BialgHom.comp_toAlgHom] }

/-- The inclusion `DM(H)ₙ ⊆ DM(H)ₙ₊₁`: precomposition with `V : Wtκ_{n+1} → Wtκ_n`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.3.9.
Catalogue: ht-con-functoriality-of-the-dieudonn-module-and-the-induced-frobeni. -/
def transition (n : ℕ) : DieudonneLevel p κ H n →+ DieudonneLevel p κ H (n + 1) :=
  precomp p κ H (CoordRing.verschiebungHom p κ n)

/-- The Verschiebung `V : DM(H)ₙ₊₁ → DM(H)ₙ`, `V(f(a_{p^n})) = f(a_{p^{n-1}})`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.3.9.
Catalogue: ht-con-functoriality-of-the-dieudonn-module-and-the-induced-frobeni. -/
def verschiebung (n : ℕ) : DieudonneLevel p κ H (n + 1) →+ DieudonneLevel p κ H n :=
  precomp p κ H (CoordRing.restrictHom p κ n)

/-- The Frobenius `F : DM(H)ₙ → DM(H)ₙ` induced by `F : H^(p) → H`, `F(x) = x^p` on elements.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.3.9.
Catalogue: ht-con-functoriality-of-the-dieudonn-module-and-the-induced-frobeni. -/
def frobenius [CharP κ p] (n : ℕ) : DieudonneLevel p κ H n →+ DieudonneLevel p κ H n :=
  precomp p κ H (CoordRing.frobeniusHom p κ n)

/-- The action of `λ ∈ W(κ)` on `DM(H)ₙ`, `f ↦ f ∘ [λ]`; `τ(c)` acts by `c`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.3.12.
Catalogue: ht-con-w-module-structure-on-the-witt-hopf-algebra-and-on-dieudonn. -/
def wittSMul [CharP κ p] [PerfectRing κ p] (n : ℕ) (a : WittVector p κ) :
    DieudonneLevel p κ H n →+ DieudonneLevel p κ H n :=
  precomp p κ H (CoordRing.wittSMul p κ n a)

variable {p κ H}

/-- The (non-additive) inclusion `ρ_H : DM(H)ₙ₊₁ → H`, `f ↦ f(a_{p^n})`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 1.3.19.
Catalogue: ht-con-the-non-additive-inclusion-of-the-dieudonn-module-and-its-in. -/
def rho {n : ℕ} (f : DieudonneLevel p κ H (n + 1)) : H :=
  (Additive.toMul f).ofConv (MvPolynomial.X (Fin.last n))

/-- The class of `ρ_H(f)` in the cotangent space `m_H/m_H²` (`ρ_H(f) ∈ m_H = ker ε`), additive:
`(f + g)(c) - f(c) - g(c) ∈ m_H²` for `c = a_{p^n}` with `ε(c) = 0`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 1.3.19.
Catalogue: ht-con-the-non-additive-inclusion-of-the-dieudonn-module-and-its-in. -/
def toCotangent {n : ℕ} :
    DieudonneLevel p κ H (n + 1) →+ (RingHom.ker (Bialgebra.counitAlgHom κ H)).Cotangent where
  toFun f := Ideal.toCotangent _ ⟨rho f, by
    rw [RingHom.mem_ker, Bialgebra.counitAlgHom_apply, rho]
    erw [CoalgHomClass.counit_comp_apply]
    exact (show CoordRing.counit p (n + 1) κ (MvPolynomial.X (Fin.last n)) = 0 from
      MvPolynomial.aeval_X _ _)⟩
  map_zero' := by
    rw [Ideal.toCotangent_eq_zero]
    show algebraMap κ H (CoordRing.counit p (n + 1) κ (MvPolynomial.X (Fin.last n))) ∈ _
    rw [show CoordRing.counit p (n + 1) κ (MvPolynomial.X (Fin.last n)) = 0 from
      MvPolynomial.aeval_X _ _, map_zero]
    exact Submodule.zero_mem _
  map_add' f g := by
      let m := RingHom.ker (Bialgebra.counitAlgHom κ H)
      set F := (Additive.toMul f).ofConv
      set G := (Additive.toMul g).ofConv
      set c : CoordRing p (n + 1) κ := MvPolynomial.X (Fin.last n)
      have hm : ∀ {C : Type u} [CommRing C] [Bialgebra κ C] (F : C →ₐc[κ] H) (a : C),
          F a - algebraMap κ H (counit a) ∈ m := fun F a => by
        rw [RingHom.mem_ker, map_sub, Bialgebra.counitAlgHom_apply, Bialgebra.counitAlgHom_apply,
          Bialgebra.counit_algebraMap, CoalgHomClass.counit_comp_apply, sub_self]
      have key : ∀ z : CoordRing p (n + 1) κ ⊗[κ] CoordRing p (n + 1) κ,
          Algebra.TensorProduct.lift (F : CoordRing p (n + 1) κ →ₐ[κ] H) (G : _ →ₐ[κ] H)
              (fun _ _ => .all _ _) z -
            F (TensorProduct.rid κ _ (LinearMap.lTensor _ counit z)) -
            G (TensorProduct.lid κ _ (LinearMap.rTensor _ counit z)) +
            algebraMap κ H (counit (TensorProduct.rid κ _ (LinearMap.lTensor _ counit z))) ∈
              m ^ 2 :=
        fun z => by
          induction z using TensorProduct.induction_on with
          | zero => simp only [map_zero, sub_zero, add_zero, Submodule.zero_mem]
          | tmul a b =>
            rw [sq]
            convert Ideal.mul_mem_mul (hm F a) (hm G b) using 1
            simp only [Algebra.TensorProduct.lift_tmul, LinearMap.lTensor_tmul,
              LinearMap.rTensor_tmul,
              TensorProduct.rid_tmul, TensorProduct.lid_tmul, map_smul, smul_eq_mul,
              BialgHom.coe_toAlgHom]
            simp only [Algebra.smul_def, map_mul]
            ring
          | add a b ha hb =>
            convert Ideal.add_mem _ ha hb using 1
            simp only [map_add]
            ring
      have hc : counit (R := κ) c = 0 := MvPolynomial.aeval_X _ _
      have h := key (comul c)
      rw [Coalgebra.lTensor_counit_comul, Coalgebra.rTensor_counit_comul, TensorProduct.rid_tmul,
        TensorProduct.lid_tmul, one_smul, hc, map_zero, add_zero] at h
      rw [← map_add, Ideal.toCotangent_eq]
      show (Additive.toMul (f + g)).ofConv c - (F c + G c) ∈ m ^ 2
      rw [show (Additive.toMul (f + g)).ofConv c = (toConv (F : CoordRing p (n + 1) κ →ₐ[κ] H) *
          toConv (G : CoordRing p (n + 1) κ →ₐ[κ] H)).ofConv c from
        congrArg (fun φ => (ofConv φ) c) (BialgHom.toAlgHom_convMul (Additive.toMul f)
          (Additive.toMul g)), AlgHom.convMul_apply, ← sub_sub]
      exact h

end DieudonneLevel

/-- `DM(H)ₙ` is an abelian group: `-f = f ∘ S` with `S` the antipode of `Wtκ_n`, a bialgebra map
(`Wtκ_n` is commutative and cocommutative); the inverse law is the antipode law.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.3.9.
Catalogue: ht-con-functoriality-of-the-dieudonn-module-and-the-induced-frobeni. -/
instance (n : ℕ) : AddCommGroup (DieudonneLevel p κ H n) :=
  letI : Neg (DieudonneLevel p κ H n) :=
    ⟨DieudonneLevel.precomp p κ H (CoordRing.antipodeHom p κ n)⟩
  { (inferInstance : AddCommMonoid (DieudonneLevel p κ H n)) with
    neg := DieudonneLevel.precomp p κ H (CoordRing.antipodeHom p κ n)
    zsmul := zsmulRec
    neg_add_cancel := fun f => Additive.toMul.injective <| WithConv.ext <|
      BialgHom.coe_toAlgHom_injective <| by
        have hS : ((CoordRing.antipodeHom p κ n : _ →ₐc[κ] _) : CoordRing p n κ →ₐ[κ] _) =
            _root_.HopfAlgebra.antipodeAlgHom κ (CoordRing p n κ) :=
          MvPolynomial.algHom_ext fun j => by
            show CoordRing.wittMulHom p κ n (-1) (MvPolynomial.X j) =
              CoordRing.antipode p n κ (MvPolynomial.X j)
            rw [CoordRing.wittMulHom, CoordRing.bialgHomOfWitt_X, map_neg, map_one, neg_one_mul]
            exact (MvPolynomial.aeval_X (R := κ) (fun k : Fin n => (-WittVector.extendByZero p
              (fun i => (MvPolynomial.X i : CoordRing p n κ))).coeff k) j).symm
        refine (congrArg ofConv (BialgHom.toAlgHom_convMul (Additive.toMul
          (DieudonneLevel.precomp p κ H (CoordRing.antipodeHom p κ n) f))
          (Additive.toMul f))).trans ?_
        rw [show toConv ((Additive.toMul (DieudonneLevel.precomp p κ H
            (CoordRing.antipodeHom p κ n) f)).ofConv : CoordRing p n κ →ₐ[κ] H) =
            (toConv ((Additive.toMul f).ofConv : CoordRing p n κ →ₐ[κ] H))⁻¹ from
          congrArg toConv ((BialgHom.comp_toAlgHom _ _).trans (by rw [hS])), inv_mul_cancel]
        rfl }

/-- `DM(H)ₙ` is a `W(κ)`-module: `a • f = f ∘ [a]` (`DieudonneLevel.wittSMul`); the laws are
`[a + b] = [a] * [b]` in the convolution of `Wtκ_n`, `[ab] = [b] ∘ [a]` and `[1] = id`, checked on
the generators `a_{p^j}`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.3.12.
Catalogue: ht-con-w-module-structure-on-the-witt-hopf-algebra-and-on-dieudonn. -/
instance [CharP κ p] [PerfectRing κ p] (n : ℕ) :
    Module (WittVector p κ) (DieudonneLevel p κ H n) :=
  letI : SMul (WittVector p κ) (DieudonneLevel p κ H n) :=
    ⟨fun a f => DieudonneLevel.wittSMul p κ H n a f⟩
  have hX : ∀ (e : WittVector p κ) (j : Fin n), CoordRing.wittMulHom p κ n e (MvPolynomial.X j) =
      (WittVector.map (algebraMap κ (CoordRing p n κ)) e *
        WittVector.extendByZero (T := CoordRing p n κ) p (fun j => MvPolynomial.X j)).coeff j :=
    fun e j => CoordRing.bialgHomOfWitt_X p κ _ _ _ j
  have htr : ∀ W : WittVector p (CoordRing p n κ),
      WittVector.truncate n (WittVector.extendByZero p fun i : Fin n => W.coeff i) =
        WittVector.truncate n W :=
    fun W => TruncatedWittVector.ext fun i => by
      simp only [WittVector.extendByZero, dite_eq_ite, WittVector.coeff_truncate,
        WittVector.coeff_mk, Fin.is_lt, ↓reduceIte]
  have hadd : ∀ c d : WittVector p κ,
      ((CoordRing.wittMulHom p κ n (c + d) : CoordRing p n κ →ₐc[κ] CoordRing p n κ) :
        CoordRing p n κ →ₐ[κ] CoordRing p n κ) =
      (toConv (CoordRing.wittMulHom p κ n c : CoordRing p n κ →ₐ[κ] CoordRing p n κ) *
        toConv (CoordRing.wittMulHom p κ n d : CoordRing p n κ →ₐ[κ] CoordRing p n κ)).ofConv := by
    intro c d
    let A : CoordRing p n κ →ₐ[κ] CoordRing p n κ := CoordRing.wittMulHom p κ n c
    let B : CoordRing p n κ →ₐ[κ] CoordRing p n κ := CoordRing.wittMulHom p κ n d
    let L : CoordRing p n κ ⊗[κ] CoordRing p n κ →ₐ[κ] CoordRing p n κ :=
      Algebra.TensorProduct.lift A B (fun _ _ => .all _ _)
    have hL : ∀ j : Fin n, L (CoordRing.comul p n κ (MvPolynomial.X j)) =
        (WittVector.extendByZero p (fun i => A (MvPolynomial.X i)) +
          WittVector.extendByZero p (fun i => B (MvPolynomial.X i))).coeff j := by
      intro j
      rw [show CoordRing.comul p n κ (MvPolynomial.X j) = _ from MvPolynomial.aeval_X _ j]
      refine (WittVector.map_coeff L.toRingHom _ _).symm.trans ?_
      rw [map_add]
      congr 2
      · ext k
        by_cases h : k < n <;> simp only [WittVector.extendByZero, WittVector.map_coeff,
          WittVector.coeff_mk, h, ↓reduceDIte, map_zero, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        exact (Algebra.TensorProduct.lift_tmul A B _ _ _).trans (by rw [map_one, mul_one])
      · ext k
        by_cases h : k < n <;> simp only [WittVector.extendByZero, WittVector.map_coeff,
          WittVector.coeff_mk, h, ↓reduceDIte, map_zero, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        exact (Algebra.TensorProduct.lift_tmul A B _ _ _).trans (by rw [map_one, one_mul])
    have hA : (WittVector.extendByZero p fun i : Fin n => A (MvPolynomial.X i)) =
        WittVector.extendByZero p fun i : Fin n =>
          (WittVector.map (algebraMap κ (CoordRing p n κ)) c *
            WittVector.extendByZero (T := CoordRing p n κ) p (fun j => MvPolynomial.X j)).coeff i :=
      congrArg _ (funext fun i => hX c i)
    have hB : (WittVector.extendByZero p fun i : Fin n => B (MvPolynomial.X i)) =
        WittVector.extendByZero p fun i : Fin n =>
          (WittVector.map (algebraMap κ (CoordRing p n κ)) d *
            WittVector.extendByZero (T := CoordRing p n κ) p (fun j => MvPolynomial.X j)).coeff i :=
      congrArg _ (funext fun i => hX d i)
    refine MvPolynomial.algHom_ext fun j => ?_
    refine Eq.trans ?_ (AlgHom.convMul_apply (C := CoordRing p n κ) (toConv A) (toConv B)
      (MvPolynomial.X j)).symm
    show CoordRing.wittMulHom p κ n (c + d) (MvPolynomial.X j) =
      L (CoordRing.comul p n κ (MvPolynomial.X j))
    rw [hL, hX, hA, hB, ← WittVector.coeff_truncate _ j, ← WittVector.coeff_truncate _ j,
      map_add (WittVector.truncate n), htr, htr, ← map_add (WittVector.truncate n),
      map_add (WittVector.map _), add_mul]
  have hmul : ∀ c d : WittVector p κ,
      (CoordRing.wittMulHom p κ n d).comp (CoordRing.wittMulHom p κ n c) =
        CoordRing.wittMulHom p κ n (c * d) := by
    intro c d
    let B : CoordRing p n κ →ₐ[κ] CoordRing p n κ := CoordRing.wittMulHom p κ n d
    have hB : ∀ i : ℕ, B ((WittVector.map (algebraMap κ (CoordRing p n κ)) c *
        WittVector.extendByZero (T := CoordRing p n κ) p (fun j => MvPolynomial.X j)).coeff i) =
        (WittVector.map (algebraMap κ (CoordRing p n κ)) c *
          WittVector.extendByZero p (fun j => B (MvPolynomial.X j))).coeff i := by
      intro i
      refine (WittVector.map_coeff B.toRingHom _ _).symm.trans ?_
      rw [map_mul]
      congr 2
      · ext k
        simp only [WittVector.map_coeff]
        exact B.commutes _
      · ext k
        by_cases h : k < n <;> simp only [WittVector.extendByZero, WittVector.map_coeff,
          WittVector.coeff_mk, h, ↓reduceDIte, map_zero, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    have hE : (WittVector.extendByZero p fun i : Fin n => B (MvPolynomial.X i)) =
        WittVector.extendByZero p fun i : Fin n =>
          (WittVector.map (algebraMap κ (CoordRing p n κ)) d *
            WittVector.extendByZero (T := CoordRing p n κ) p (fun j => MvPolynomial.X j)).coeff i :=
      congrArg _ (funext fun i => hX d i)
    refine BialgHom.coe_toAlgHom_injective <| MvPolynomial.algHom_ext fun j => ?_
    show B (CoordRing.wittMulHom p κ n c (MvPolynomial.X j)) =
      CoordRing.wittMulHom p κ n (c * d) (MvPolynomial.X j)
    rw [hX, hB, hX, hE, ← WittVector.coeff_truncate _ j, ← WittVector.coeff_truncate _ j,
      map_mul (WittVector.truncate n), htr, ← map_mul (WittVector.truncate n),
      map_mul (WittVector.map _), mul_assoc]
  have hone : CoordRing.wittSMul p κ n 1 = BialgHom.id κ (CoordRing p n κ) :=
    BialgHom.coe_toAlgHom_injective <| MvPolynomial.algHom_ext fun j => by
      show CoordRing.wittMulHom p κ n _ (MvPolynomial.X j) = MvPolynomial.X j
      rw [Function.iterate_fixed (map_one _), hX, map_one, one_mul]
      simp only [WittVector.extendByZero, WittVector.coeff_mk, Fin.is_lt, ↓reduceDIte, Fin.eta]
      rfl
  have hpc : ∀ (g h : CoordRing p n κ →ₐc[κ] CoordRing p n κ) (y : DieudonneLevel p κ H n),
      DieudonneLevel.precomp p κ H g (DieudonneLevel.precomp p κ H h y) =
        DieudonneLevel.precomp p κ H (h.comp g) y := fun _ _ _ => rfl
  have hid : ∀ y : DieudonneLevel p κ H n,
      DieudonneLevel.precomp p κ H (BialgHom.id κ (CoordRing p n κ)) y = y := fun _ => rfl
  have hc : ∀ (g h : WithConv (CoordRing p n κ →ₐc[κ] H)),
      ((g * h).ofConv : CoordRing p n κ →ₐ[κ] H) =
        (toConv (g.ofConv : CoordRing p n κ →ₐ[κ] H) * toConv (h.ofConv : _ →ₐ[κ] H)).ofConv :=
    fun g h => congrArg ofConv (BialgHom.toAlgHom_convMul g h)
  have hpa : ∀ (g : CoordRing p n κ →ₐc[κ] CoordRing p n κ) (y : DieudonneLevel p κ H n),
      ((Additive.toMul (DieudonneLevel.precomp p κ H g y)).ofConv : CoordRing p n κ →ₐ[κ] H) =
        ((Additive.toMul y).ofConv : CoordRing p n κ →ₐ[κ] H).comp
          (g : CoordRing p n κ →ₐ[κ] CoordRing p n κ) := fun _ _ => rfl
  Module.ofMinimalAxioms (fun a f g => map_add (DieudonneLevel.wittSMul p κ H n a) f g)
    (fun a b f => Additive.toMul.injective <| WithConv.ext <| BialgHom.coe_toAlgHom_injective <| by
      refine (hpa _ f).trans ?_
      refine Eq.trans ?_ (hc (Additive.toMul (DieudonneLevel.precomp p κ H
        (CoordRing.wittSMul p κ n a) f)) (Additive.toMul (DieudonneLevel.precomp p κ H
          (CoordRing.wittSMul p κ n b) f))).symm
      rw [hpa, hpa, CoordRing.wittSMul, CoordRing.wittSMul, CoordRing.wittSMul, iterate_map_add,
        hadd, AlgHom.comp_convMul_distrib])
    (fun a b f => by
      refine Eq.trans ?_ (hpc (CoordRing.wittSMul p κ n a) (CoordRing.wittSMul p κ n b) f).symm
      show DieudonneLevel.precomp p κ H (CoordRing.wittSMul p κ n (a * b)) f = _
      rw [CoordRing.wittSMul, CoordRing.wittSMul, CoordRing.wittSMul, iterate_map_mul, hmul])
    (fun f => (congrArg (DieudonneLevel.precomp p κ H · f) hone).trans (hid f))

/-- The composite `DM(H)ₙ → DM(H)ₘ` of the transitions, `n ≤ m`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.3.9.
Catalogue: ht-con-functoriality-of-the-dieudonn-module-and-the-induced-frobeni. -/
def DieudonneLevel.transitionLE {n m : ℕ} (h : n ≤ m) :
    DieudonneLevel p κ H n →+ DieudonneLevel p κ H m :=
  Nat.leRec (motive := fun m _ => DieudonneLevel p κ H n →+ DieudonneLevel p κ H m)
    (AddMonoidHom.id _) (fun k _ g => (DieudonneLevel.transition p κ H k).comp g) h

/-- The Dieudonné module `DM(H) = ⋃ₙ DM(H)ₙ`: the colimit of the levels along the transitions
`DM(H)ₙ ⊆ DM(H)ₙ₊₁`, an abelian group.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.3.9.
Catalogue: ht-con-functoriality-of-the-dieudonn-module-and-the-induced-frobeni. -/
abbrev DieudonneModule : Type (max u v) :=
  AddCommGroup.DirectLimit (DieudonneLevel p κ H) fun _ _ h => DieudonneLevel.transitionLE p κ H h

namespace DieudonneModule

/-- The inclusion `DM(H)ₙ → DM(H)` of a level.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.3.9.
Catalogue: ht-con-functoriality-of-the-dieudonn-module-and-the-induced-frobeni. -/
def of (n : ℕ) : DieudonneLevel p κ H n →+ DieudonneModule p κ H :=
  AddCommGroup.DirectLimit.of _ _ n

/-- A family of maps out of the levels, compatible with the transitions, descends to `DM(H)`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.3.9.
Catalogue: ht-con-functoriality-of-the-dieudonn-module-and-the-induced-frobeni. -/
def lift {P : Type*} [AddCommGroup P] (g : ∀ n, DieudonneLevel p κ H n →+ P)
    (hg : ∀ n x, g (n + 1) (DieudonneLevel.transition p κ H n x) = g n x) :
    DieudonneModule p κ H →+ P :=
  AddCommGroup.DirectLimit.lift _ _ P g fun i j h => by
    induction j, h using Nat.le_induction with
    | base => exact fun x => by rw [DieudonneLevel.transitionLE, Nat.leRec_self]; rfl
    | succ k hk ih =>
      intro x
      rw [← ih x, DieudonneLevel.transitionLE, Nat.leRec_succ, AddMonoidHom.comp_apply, hg]
      rfl

/-- A levelwise map `DM(H)ₙ → DM(H')ₙ` commuting with the transitions descends to
`DM(H) → DM(H')`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.3.9.
Catalogue: ht-con-functoriality-of-the-dieudonn-module-and-the-induced-frobeni. -/
def ofLevels {H' : Type v} [CommRing H'] [Bialgebra κ H']
    (g : ∀ n, DieudonneLevel p κ H n →+ DieudonneLevel p κ H' n)
    (hg : ∀ n x, g (n + 1) (DieudonneLevel.transition p κ H n x) =
      DieudonneLevel.transition p κ H' n (g n x)) :
    DieudonneModule p κ H →+ DieudonneModule p κ H' :=
  lift p κ H (fun n => (of p κ H' n).comp (g n)) fun n x => by
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, hg, of, of,
      ← AddCommGroup.DirectLimit.of_f (Nat.le_succ n), DieudonneLevel.transitionLE,
      Nat.leRec_succ', AddMonoidHom.comp_apply, AddMonoidHom.id_apply]

/-- Functoriality `DM(H) → DM(H')` of a bialgebra map `φ : H → H'`, `x ↦ φ(x)`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.3.9.
Catalogue: ht-con-functoriality-of-the-dieudonn-module-and-the-induced-frobeni. -/
def map {H' : Type v} [CommRing H'] [Bialgebra κ H'] (φ : H →ₐc[κ] H') :
    DieudonneModule p κ H →+ DieudonneModule p κ H' :=
  ofLevels p κ H (DieudonneLevel.map p κ H φ) fun _ _ => rfl

/-- The Verschiebung `V : DM(H) → DM(H)`, on `DM(H)ₙ` the composite `DM(H)ₙ ⊆ DM(H)ₙ₊₁ → DM(H)ₙ`
(precomposition with the Verschiebung of `Wtκ_n`).
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.3.9.
Catalogue: ht-con-functoriality-of-the-dieudonn-module-and-the-induced-frobeni. -/
def verschiebung : DieudonneModule p κ H →+ DieudonneModule p κ H :=
  ofLevels p κ H (fun n => (DieudonneLevel.verschiebung p κ H n).comp
    (DieudonneLevel.transition p κ H n)) fun n x => by
    have hV : (CoordRing.restrictHom p κ n).comp (CoordRing.verschiebungHom p κ n) =
        (CoordRing.verschiebungHom p κ (n + 1)).comp (CoordRing.restrictHom p κ (n + 1)) :=
      BialgHom.coe_toAlgHom_injective <| MvPolynomial.algHom_ext fun j => by
        have hVX : ∀ (m : ℕ) (j : Fin (m + 1)), CoordRing.verschiebungHom p κ m
            (MvPolynomial.X j) = (Fin.cons (0 : CoordRing p m κ) fun i => MvPolynomial.X i :
              Fin (m + 1) → _) j := fun m j => CoordRing.bialgHomOfWitt_X p κ _ _ _ j
        have hRX : ∀ (m : ℕ) (i : Fin m), CoordRing.restrictHom p κ m (MvPolynomial.X i) =
            MvPolynomial.X i.castSucc := fun m i => CoordRing.bialgHomOfWitt_X p κ _ _ _ i
        show CoordRing.restrictHom p κ n (CoordRing.verschiebungHom p κ n (MvPolynomial.X j)) =
          CoordRing.verschiebungHom p κ (n + 1)
            (CoordRing.restrictHom p κ (n + 1) (MvPolynomial.X j))
        have hV0 : ∀ m : ℕ, CoordRing.verschiebungHom p κ m (MvPolynomial.X 0) = 0 :=
          fun m => CoordRing.bialgHomOfWitt_X p κ _ _ _ 0
        have hVs : ∀ (m : ℕ) (i : Fin m), CoordRing.verschiebungHom p κ m
            (MvPolynomial.X i.succ) = MvPolynomial.X i :=
          fun m i => CoordRing.bialgHomOfWitt_X p κ _ _ _ i.succ
        refine Fin.cases ?_ (fun i => ?_) j
        · rw [hV0, map_zero, hRX]
          exact (hV0 (n + 1)).symm
        · rw [hVs, hRX, hRX, ← Fin.succ_castSucc, hVs]
    have hpc : ∀ {a b c : ℕ} (g : CoordRing p a κ →ₐc[κ] CoordRing p b κ)
        (h : CoordRing p b κ →ₐc[κ] CoordRing p c κ) (y : DieudonneLevel p κ H c),
        DieudonneLevel.precomp p κ H g (DieudonneLevel.precomp p κ H h y) =
          DieudonneLevel.precomp p κ H (h.comp g) y := fun _ _ _ => rfl
    show DieudonneLevel.precomp p κ H (CoordRing.restrictHom p κ (n + 1))
        (DieudonneLevel.precomp p κ H (CoordRing.verschiebungHom p κ (n + 1))
          (DieudonneLevel.precomp p κ H (CoordRing.verschiebungHom p κ n) x)) =
      DieudonneLevel.precomp p κ H (CoordRing.verschiebungHom p κ n)
        (DieudonneLevel.precomp p κ H (CoordRing.restrictHom p κ n)
          (DieudonneLevel.precomp p κ H (CoordRing.verschiebungHom p κ n) x))
    rw [hpc, hpc, hpc, hpc, hV]

/-- The Frobenius `F : DM(H) → DM(H)`, `F(x) = x^p`, levelwise.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.3.9.
Catalogue: ht-con-functoriality-of-the-dieudonn-module-and-the-induced-frobeni. -/
def frobenius [CharP κ p] : DieudonneModule p κ H →+ DieudonneModule p κ H :=
  ofLevels p κ H (DieudonneLevel.frobenius p κ H) fun n x => by
    have hF : (CoordRing.verschiebungHom p κ n).comp (CoordRing.frobeniusHom p κ (n + 1)) =
        (CoordRing.frobeniusHom p κ n).comp (CoordRing.verschiebungHom p κ n) :=
      BialgHom.coe_toAlgHom_injective <| MvPolynomial.algHom_ext fun j => by
        have hV0 : ∀ m : ℕ, CoordRing.verschiebungHom p κ m (MvPolynomial.X 0) = 0 :=
          fun m => CoordRing.bialgHomOfWitt_X p κ _ _ _ 0
        have hVs : ∀ (m : ℕ) (i : Fin m), CoordRing.verschiebungHom p κ m
            (MvPolynomial.X i.succ) = MvPolynomial.X i :=
          fun m i => CoordRing.bialgHomOfWitt_X p κ _ _ _ i.succ
        have hFX : ∀ (m : ℕ) (i : Fin m), CoordRing.frobeniusHom p κ m (MvPolynomial.X i) =
            MvPolynomial.X i ^ p := fun m i => CoordRing.bialgHomOfWitt_X p κ _ _ _ i
        show CoordRing.verschiebungHom p κ n (CoordRing.frobeniusHom p κ (n + 1)
          (MvPolynomial.X j)) =
          CoordRing.frobeniusHom p κ n (CoordRing.verschiebungHom p κ n (MvPolynomial.X j))
        rw [hFX]
        erw [map_pow]
        refine Fin.cases ?_ (fun i => ?_) j
        · rw [hV0, zero_pow (Fact.out : p.Prime).ne_zero, map_zero]
        · rw [hVs, hFX]
          rfl
    have hpc : ∀ {a b c : ℕ} (g : CoordRing p a κ →ₐc[κ] CoordRing p b κ)
        (h : CoordRing p b κ →ₐc[κ] CoordRing p c κ) (y : DieudonneLevel p κ H c),
        DieudonneLevel.precomp p κ H g (DieudonneLevel.precomp p κ H h y) =
          DieudonneLevel.precomp p κ H (h.comp g) y := fun _ _ _ => rfl
    show DieudonneLevel.precomp p κ H (CoordRing.frobeniusHom p κ (n + 1))
        (DieudonneLevel.precomp p κ H (CoordRing.verschiebungHom p κ n) x) =
      DieudonneLevel.precomp p κ H (CoordRing.verschiebungHom p κ n)
        (DieudonneLevel.precomp p κ H (CoordRing.frobeniusHom p κ n) x)
    rw [hpc, hpc, hF]

/-- `DM(H)` is a `W(κ)`-module: the action on the levels descends, since the inclusions
`DM(H)ₙ ⊆ DM(H)ₙ₊₁` are `W(κ)`-linear (`V ∘ [c] = [F c] ∘ V` on `Wtκ_{n+1}`, from
`c · V x = V (F c · x)`, and `F φ^{-n} = φ^{-(n-1)}`).
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.3.12.
Catalogue: ht-con-w-module-structure-on-the-witt-hopf-algebra-and-on-dieudonn. -/
instance [CharP κ p] [PerfectRing κ p] :
    Module (WittVector p κ) (DieudonneModule p κ H) :=
  have hV : ∀ (n : ℕ) (c : WittVector p κ),
      (CoordRing.verschiebungHom p κ n).comp (CoordRing.wittMulHom p κ (n + 1) c) =
        (CoordRing.wittMulHom p κ n (WittVector.frobenius c)).comp
          (CoordRing.verschiebungHom p κ n) := by
    intro n c
    have : CharP (CoordRing p n κ) p := charP_of_injective_algebraMap
      (Bialgebra.algebraMap_injective (R := κ) (CoordRing p n κ)) p
    have hV0 : CoordRing.verschiebungHom p κ n (MvPolynomial.X 0) = 0 :=
      CoordRing.bialgHomOfWitt_X p κ _ _ _ 0
    have hVs : ∀ i : Fin n, CoordRing.verschiebungHom p κ n (MvPolynomial.X i.succ) =
        MvPolynomial.X i := fun i => CoordRing.bialgHomOfWitt_X p κ _ _ _ i.succ
    have hX : ∀ {m : ℕ} (e : WittVector p κ) (j : Fin m),
        CoordRing.wittMulHom p κ m e (MvPolynomial.X j) =
          (WittVector.map (algebraMap κ (CoordRing p m κ)) e *
            WittVector.extendByZero (T := CoordRing p m κ) p (fun j => MvPolynomial.X j)).coeff j :=
      fun e j => CoordRing.bialgHomOfWitt_X p κ _ _ _ j
    have hpush : ∀ i : ℕ, CoordRing.verschiebungHom p κ n
        ((WittVector.map (algebraMap κ (CoordRing p (n + 1) κ)) c *
          WittVector.extendByZero (T := CoordRing p (n + 1) κ) p
            (fun j => MvPolynomial.X j)).coeff i) =
        (WittVector.map (algebraMap κ (CoordRing p n κ)) c *
          WittVector.extendByZero p (fun j => CoordRing.verschiebungHom p κ n
            (MvPolynomial.X j))).coeff i := by
      intro i
      refine (WittVector.map_coeff (CoordRing.verschiebungHom p κ n :
        CoordRing p (n + 1) κ →ₐ[κ] CoordRing p n κ).toRingHom _ _).symm.trans ?_
      rw [map_mul]
      congr 2
      · ext k
        simp only [WittVector.map_coeff]
        exact AlgHomClass.commutes (CoordRing.verschiebungHom p κ n) _
      · ext k
        by_cases h : k < n + 1 <;> simp only [WittVector.extendByZero, WittVector.map_coeff,
          WittVector.coeff_mk, h, ↓reduceDIte, map_zero, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        rfl
    have hEV : (WittVector.extendByZero p fun j : Fin (n + 1) =>
        CoordRing.verschiebungHom p κ n (MvPolynomial.X j)) =
        WittVector.verschiebung (WittVector.extendByZero (T := CoordRing p n κ) p
          (fun j => MvPolynomial.X j)) := by
      ext (_ | i)
      · simp only [WittVector.verschiebung_coeff_zero, WittVector.extendByZero,
          WittVector.coeff_mk, show 0 < n + 1 by omega, ↓reduceDIte, Fin.zero_eta, hV0]
      · rw [WittVector.verschiebung_coeff_add_one]
        by_cases h : i < n
        · simp only [WittVector.extendByZero, WittVector.coeff_mk, add_lt_add_iff_right, h,
            ↓reduceDIte, ← hVs, Fin.succ_mk]
        · simp only [WittVector.extendByZero, WittVector.coeff_mk, add_lt_add_iff_right, h,
            ↓reduceDIte]
    have hF : WittVector.frobenius (WittVector.map (algebraMap κ (CoordRing p n κ)) c) =
        WittVector.map (algebraMap κ (CoordRing p n κ)) (WittVector.frobenius c) := by
      ext k
      rw [WittVector.coeff_frobenius_charP, WittVector.map_coeff, WittVector.map_coeff,
        WittVector.coeff_frobenius_charP, map_pow]
    refine BialgHom.coe_toAlgHom_injective <| MvPolynomial.algHom_ext fun j => ?_
    show CoordRing.verschiebungHom p κ n (CoordRing.wittMulHom p κ (n + 1) c (MvPolynomial.X j)) =
      CoordRing.wittMulHom p κ n (WittVector.frobenius c)
        (CoordRing.verschiebungHom p κ n (MvPolynomial.X j))
    rw [hX, hpush, hEV, mul_comm, ← WittVector.verschiebung_mul_frobenius, hF]
    refine Fin.cases ?_ (fun i => ?_) j
    · rw [hV0, map_zero, Fin.val_zero, WittVector.verschiebung_coeff_zero]
    · rw [hVs, hX, Fin.val_succ, WittVector.verschiebung_coeff_add_one, mul_comm]
  have hpc : ∀ {a b c : ℕ} (g : CoordRing p a κ →ₐc[κ] CoordRing p b κ)
      (h : CoordRing p b κ →ₐc[κ] CoordRing p c κ) (y : DieudonneLevel p κ H c),
      DieudonneLevel.precomp p κ H g (DieudonneLevel.precomp p κ H h y) =
        DieudonneLevel.precomp p κ H (h.comp g) y := fun _ _ _ => rfl
  letI : SMul (WittVector p κ) (DieudonneModule p κ H) :=
    ⟨fun a => ofLevels p κ H (fun n => DieudonneLevel.wittSMul p κ H n a) fun n x => by
      show DieudonneLevel.precomp p κ H (CoordRing.wittSMul p κ (n + 1) a)
          (DieudonneLevel.precomp p κ H (CoordRing.verschiebungHom p κ n) x) =
        DieudonneLevel.precomp p κ H (CoordRing.verschiebungHom p κ n)
          (DieudonneLevel.precomp p κ H (CoordRing.wittSMul p κ n a) x)
      rw [hpc, hpc, CoordRing.wittSMul, CoordRing.wittSMul, Nat.add_sub_cancel, hV]
      cases n with
      | zero =>
        have h0 : CoordRing.wittMulHom p κ 0 (WittVector.frobenius
            ((⇑(WittVector.frobeniusEquiv p κ).symm)^[0] a)) =
            CoordRing.wittMulHom p κ 0 ((⇑(WittVector.frobeniusEquiv p κ).symm)^[0 - 1] a) :=
          BialgHom.coe_toAlgHom_injective <| MvPolynomial.algHom_ext fun j => j.elim0
        rw [h0]
      | succ m =>
        rw [Nat.add_sub_cancel, Function.iterate_succ_apply']
        exact congrArg (fun e => DieudonneLevel.precomp p κ H
          ((CoordRing.wittMulHom p κ (m + 1) e).comp (CoordRing.verschiebungHom p κ (m + 1))) x)
          ((WittVector.frobeniusEquiv p κ).apply_symm_apply _)⟩
  have hof : ∀ (a : WittVector p κ) (n : ℕ) (y : DieudonneLevel p κ H n),
      a • of p κ H n y = of p κ H n (a • y) :=
    fun _ _ _ => AddCommGroup.DirectLimit.lift_of _ _ _ _ _
  Module.ofMinimalAxioms (fun a x y => map_add (ofLevels p κ H _ _) x y)
    (fun a b x => by
      induction x using AddCommGroup.DirectLimit.induction_on with
      | ih n y => rw [← of, hof, hof, hof, add_smul, map_add])
    (fun a b x => by
      induction x using AddCommGroup.DirectLimit.induction_on with
      | ih n y => rw [← of, hof, hof, hof, mul_smul])
    (fun x => by
      induction x using AddCommGroup.DirectLimit.induction_on with
      | ih n y => rw [← of, hof, one_smul])

/-- The (non-additive) inclusion `ρ_H : DM(H) → H`: `DieudonneLevel.rho` on the levels `n + 1` and
`0` on `DM(H)₀` (`ρ_H(f ∘ V) = f(V a_1) = f(0) = 0`), well defined since `ρ_H ∘ V = ρ_H`. It is
not additive, so it descends through the colimit as a set (`DirectLimit.lift` on representatives).
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 1.3.19.
Catalogue: ht-con-the-non-additive-inclusion-of-the-dieudonn-module-and-its-in. -/
def rho (x : DieudonneModule p κ H) : H :=
  have hr : ∀ (n : ℕ) (f : DieudonneLevel p κ H (n + 1)),
      DieudonneLevel.rho (DieudonneLevel.transition p κ H (n + 1) f) = DieudonneLevel.rho f :=
    fun n f => by
      show (Additive.toMul f).ofConv (CoordRing.verschiebungHom p κ (n + 1)
        (MvPolynomial.X (Fin.last (n + 1)))) =
          (Additive.toMul f).ofConv (MvPolynomial.X (Fin.last n))
      rw [← Fin.succ_last]
      exact congrArg (Additive.toMul f).ofConv
        (CoordRing.bialgHomOfWitt_X p κ _ _ _ (Fin.last n).succ)
  have hself : ∀ {n : ℕ} (h : n ≤ n) (y : DieudonneLevel p κ H n),
      DieudonneLevel.transitionLE p κ H h y = y := fun h y => by
    unfold DieudonneLevel.transitionLE
    rw [Nat.leRec_self]
    rfl
  have hsucc : ∀ {n m : ℕ} (h : n ≤ m) (h' : n ≤ m + 1) (y : DieudonneLevel p κ H n),
      DieudonneLevel.transitionLE p κ H h' y =
        DieudonneLevel.transition p κ H m (DieudonneLevel.transitionLE p κ H h y) :=
    fun h h' y => by
      unfold DieudonneLevel.transitionLE
      rw [Nat.leRec_succ _ _ h]
      rfl
  have hLE : ∀ (i j : ℕ) (h : i ≤ j) (y : DieudonneLevel p κ H i),
      DieudonneLevel.rho (DieudonneLevel.transition p κ H j
        (DieudonneLevel.transitionLE p κ H h y)) =
        DieudonneLevel.rho (DieudonneLevel.transition p κ H i y) := fun i j h => by
    induction j, h using Nat.le_induction with
    | base => exact fun y => by rw [hself]
    | succ k hk ih => exact fun y => by rw [hsucc hk, hr, ih]
  letI : DirectedSystem (DieudonneLevel p κ H) fun _ _ h =>
      (DieudonneLevel.transitionLE p κ H h).toNatLinearMap :=
    { map_self := fun i y => hself le_rfl y
      map_map := fun k j i hij hjk y => by
        show DieudonneLevel.transitionLE p κ H hjk (DieudonneLevel.transitionLE p κ H hij y) =
          DieudonneLevel.transitionLE p κ H (hij.trans hjk) y
        induction k, hjk using Nat.le_induction with
        | base => rw [hself]
        | succ k hk ih => rw [hsucc hk, hsucc (hij.trans hk), ih] }
  _root_.DirectLimit.lift (fun _ _ h => (DieudonneLevel.transitionLE p κ H h).toNatLinearMap)
    (fun n y => DieudonneLevel.rho (DieudonneLevel.transition p κ H n y))
    (fun i j h y => (hLE i j h y).symm)
    (Module.DirectLimit.linearEquiv _ _ x)

/-- The additive map `DM(H) → m_H/m_H²` induced by `ρ_H`: `DieudonneLevel.toCotangent` on the
levels `n + 1` and `0` on `DM(H)₀`, compatible with the inclusions (`ρ_H ∘ V = ρ_H`).
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 1.3.19.
Catalogue: ht-con-the-non-additive-inclusion-of-the-dieudonn-module-and-its-in. -/
def toCotangent :
    DieudonneModule p κ H →+ (RingHom.ker (Bialgebra.counitAlgHom κ H)).Cotangent :=
  lift p κ H (fun n => Nat.casesOn (motive := fun n => DieudonneLevel p κ H n →+
      (RingHom.ker (Bialgebra.counitAlgHom κ H)).Cotangent) n 0 fun _ => DieudonneLevel.toCotangent)
    fun n x => by
      cases n with
      | zero =>
        show DieudonneLevel.toCotangent (DieudonneLevel.transition p κ H 0 x) = 0
        rw [DieudonneLevel.toCotangent, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
          Ideal.toCotangent_eq_zero]
        show (Additive.toMul x).ofConv (CoordRing.verschiebungHom p κ 0
          (MvPolynomial.X (Fin.last 0))) ∈ _
        rw [show CoordRing.verschiebungHom p κ 0 (MvPolynomial.X (Fin.last 0)) = 0 from
          CoordRing.bialgHomOfWitt_X p κ _ _ _ 0, map_zero]
        exact Submodule.zero_mem _
      | succ m =>
        show DieudonneLevel.toCotangent (DieudonneLevel.transition p κ H (m + 1) x) =
          DieudonneLevel.toCotangent x
        have hr : DieudonneLevel.rho (DieudonneLevel.transition p κ H (m + 1) x) =
            DieudonneLevel.rho x := by
          show (Additive.toMul x).ofConv (CoordRing.verschiebungHom p κ (m + 1)
            (MvPolynomial.X (Fin.last (m + 1)))) =
              (Additive.toMul x).ofConv (MvPolynomial.X (Fin.last m))
          rw [← Fin.succ_last]
          exact congrArg (Additive.toMul x).ofConv
            (CoordRing.bialgHomOfWitt_X p κ _ _ _ (Fin.last m).succ)
        exact congrArg (Ideal.toCotangent _) (Subtype.ext hr)

/-- `F · DM(H)` as a `W(κ)`-submodule of `DM(H)`: `F` is `φ`-semilinear, `F(a • x) = φ(a) • F x`
(on `Wtκ_n`, `[c] ∘ F = F ∘ [φ c]`, from `F(c · w) = φ(c) · F(w)` in characteristic `p`), so
`a • F x = F(φ⁻¹(a) • x)` (`κ` perfect).
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 1.3.19.
Catalogue: ht-con-the-non-additive-inclusion-of-the-dieudonn-module-and-its-in. -/
def frobeniusRange [CharP κ p] [PerfectRing κ p] :
    Submodule (WittVector p κ) (DieudonneModule p κ H) where
  toAddSubmonoid := (frobenius p κ H).range.toAddSubmonoid
  smul_mem' a := by
    have hW : ∀ (n : ℕ) (c : WittVector p κ),
        (CoordRing.wittMulHom p κ n c).comp (CoordRing.frobeniusHom p κ n) =
          (CoordRing.frobeniusHom p κ n).comp
            (CoordRing.wittMulHom p κ n (WittVector.frobenius c)) := by
      intro n c
      have : CharP (CoordRing p n κ) p := charP_of_injective_algebraMap
        (Bialgebra.algebraMap_injective (R := κ) (CoordRing p n κ)) p
      have hX : ∀ (e : WittVector p κ) (j : Fin n),
          CoordRing.wittMulHom p κ n e (MvPolynomial.X j) =
            (WittVector.map (algebraMap κ (CoordRing p n κ)) e *
              WittVector.extendByZero (T := CoordRing p n κ) p
                (fun j => MvPolynomial.X j)).coeff j :=
        fun e j => CoordRing.bialgHomOfWitt_X p κ _ _ _ j
      have hFX : ∀ i : Fin n,
          CoordRing.frobeniusHom p κ n (MvPolynomial.X i) = MvPolynomial.X i ^ p :=
        fun i => CoordRing.bialgHomOfWitt_X p κ _ _ _ i
      have hpush : ∀ (e : WittVector p κ) (i : ℕ), CoordRing.frobeniusHom p κ n
          ((WittVector.map (algebraMap κ (CoordRing p n κ)) e *
            WittVector.extendByZero (T := CoordRing p n κ) p
              (fun j => MvPolynomial.X j)).coeff i) =
          (WittVector.map (algebraMap κ (CoordRing p n κ)) e *
            WittVector.extendByZero (T := CoordRing p n κ) p
              (fun j => MvPolynomial.X j ^ p)).coeff i := by
        intro e i
        refine (WittVector.map_coeff (CoordRing.frobeniusHom p κ n :
          CoordRing p n κ →ₐ[κ] CoordRing p n κ).toRingHom _ _).symm.trans ?_
        rw [map_mul]
        congr 2
        · ext k
          simp only [WittVector.map_coeff]
          exact AlgHomClass.commutes (CoordRing.frobeniusHom p κ n) _
        · ext k
          by_cases h : k < n <;> simp only [WittVector.extendByZero, WittVector.map_coeff,
            WittVector.coeff_mk, h, ↓reduceDIte, map_zero, AlgHom.toRingHom_eq_coe,
            RingHom.coe_coe]
          exact hFX _
      have hE : WittVector.frobenius (WittVector.extendByZero (T := CoordRing p n κ) p
          (fun j => MvPolynomial.X j)) =
          WittVector.extendByZero p (fun j => MvPolynomial.X j ^ p) := by
        ext k
        rw [WittVector.coeff_frobenius_charP]
        by_cases h : k < n <;> simp only [WittVector.extendByZero, WittVector.coeff_mk, h,
          ↓reduceDIte] <;>
          first | rfl | exact zero_pow (M₀ := CoordRing p n κ) (Fact.out : p.Prime).ne_zero
      have hF : WittVector.frobenius (WittVector.map (algebraMap κ (CoordRing p n κ)) c) =
          WittVector.map (algebraMap κ (CoordRing p n κ)) (WittVector.frobenius c) := by
        ext k
        rw [WittVector.coeff_frobenius_charP, WittVector.map_coeff, WittVector.map_coeff,
          WittVector.coeff_frobenius_charP, map_pow]
      refine BialgHom.coe_toAlgHom_injective <| MvPolynomial.algHom_ext fun j => ?_
      show CoordRing.wittMulHom p κ n c (CoordRing.frobeniusHom p κ n (MvPolynomial.X j)) =
        CoordRing.frobeniusHom p κ n
          (CoordRing.wittMulHom p κ n (WittVector.frobenius c) (MvPolynomial.X j))
      rw [hFX]
      erw [map_pow]
      rw [hX, hX, hpush, ← WittVector.coeff_frobenius_charP, map_mul, hF, hE]
      rfl
    have hpc : ∀ {a b c : ℕ} (g : CoordRing p a κ →ₐc[κ] CoordRing p b κ)
        (h : CoordRing p b κ →ₐc[κ] CoordRing p c κ) (y : DieudonneLevel p κ H c),
        DieudonneLevel.precomp p κ H g (DieudonneLevel.precomp p κ H h y) =
          DieudonneLevel.precomp p κ H (h.comp g) y := fun _ _ _ => rfl
    have hφ : ∀ k : ℕ, WittVector.frobenius ((⇑(WittVector.frobeniusEquiv p κ).symm)^[k]
        ((WittVector.frobeniusEquiv p κ).symm a)) =
          (⇑(WittVector.frobeniusEquiv p κ).symm)^[k] a := fun k => by
      rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
      exact (WittVector.frobeniusEquiv p κ).apply_symm_apply _
    rintro _ ⟨x, rfl⟩
    refine ⟨(WittVector.frobeniusEquiv p κ).symm a • x, ?_⟩
    induction x using AddCommGroup.DirectLimit.induction_on with
    | ih n y =>
      have hF : ∀ z : DieudonneLevel p κ H n,
          frobenius p κ H (of p κ H n z) = of p κ H n (DieudonneLevel.frobenius p κ H n z) :=
        fun _ => AddCommGroup.DirectLimit.lift_of _ _ _ _ _
      have hs : ∀ (e : WittVector p κ) (z : DieudonneLevel p κ H n),
          e • of p κ H n z = of p κ H n (e • z) :=
        fun _ _ => AddCommGroup.DirectLimit.lift_of _ _ _ _ _
      rw [← of, hs, hF, hF, hs]
      refine congrArg (of p κ H n) ?_
      show DieudonneLevel.precomp p κ H (CoordRing.frobeniusHom p κ n)
          (DieudonneLevel.precomp p κ H (CoordRing.wittSMul p κ n
            ((WittVector.frobeniusEquiv p κ).symm a)) y) =
        DieudonneLevel.precomp p κ H (CoordRing.wittSMul p κ n a)
          (DieudonneLevel.precomp p κ H (CoordRing.frobeniusHom p κ n) y)
      rw [hpc, hpc, CoordRing.wittSMul, CoordRing.wittSMul, hW, hφ]

/-- The `κ`-linear map `ρ_H : DM(H)/F DM(H) → m_H/m_H²`, as a map semilinear along
`W(κ) → κ`, `a ↦ a₀` (onto), into the `κ`-vector space `m_H/m_H²`: `ρ_H(F x) = ρ_H(x)^p ∈ m_H²`,
and `ρ_H(a • x) ≡ a₀ ρ_H(x)` mod `m_H²` (`a = τ(a₀) + p b` with `p = 0` on `m_H/m_H²`, and
`(τ(c) · w)ₙ = c^{pⁿ} wₙ`, so `τ(c)` acts on `ρ_H` by `c`).
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 1.3.19.
Catalogue: ht-con-the-non-additive-inclusion-of-the-dieudonn-module-and-its-in. -/
def quotFrobeniusToCotangent [CharP κ p] [PerfectRing κ p] :
    (DieudonneModule p κ H ⧸ frobeniusRange p κ H) →ₛₗ[(WittVector.constantCoeff :
      WittVector p κ →+* κ)] (RingHom.ker (Bialgebra.counitAlgHom κ H)).Cotangent :=
  have hτw : ∀ {R : Type u} [CommRing R] (r : R) (w : WittVector p R) (n : ℕ),
      (WittVector.teichmuller p r * w).coeff n = r ^ p ^ n * w.coeff n := by
    intro R _ r w n
    have hf : WittVector.IsPoly₂ p fun {R} [CommRing R] y x =>
        WittVector.teichmuller p (y.coeff 0) * x := by
      refine WittVector.IsPoly₂.comp (hh := WittVector.mulIsPoly₂)
        (hf := ⟨⟨fun n => if n = 0 then MvPolynomial.X 0 else 0, ?_⟩⟩)
        (hg := WittVector.idIsPolyI' p)
      intro R _ y
      funext n
      rcases n with _ | n
      · simp only [WittVector.teichmuller_coeff_zero, ↓reduceIte, MvPolynomial.aeval_X]
      · simp only [lt_add_iff_pos_left, Order.lt_add_one_iff, zero_le,
          WittVector.teichmuller_coeff_pos, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          ↓reduceIte, map_zero]
    have hg : WittVector.IsPoly₂ p fun {R} [CommRing R] y x =>
        WittVector.mk p (fun i => y.coeff 0 ^ p ^ i * x.coeff i) := by
      refine ⟨⟨fun n => MvPolynomial.X (0, 0) ^ p ^ n * MvPolynomial.X (1, n), ?_⟩⟩
      intro R _ y x
      funext n
      simp only [WittVector.coeff_mk, WittVector.peval, Fin.isValue, map_mul, map_pow,
        MvPolynomial.aeval_X, Function.uncurry_apply_pair, Matrix.cons_val',
        Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    have key := WittVector.IsPoly₂.ext hf hg (fun R _ y x n => by
      rw [map_mul, WittVector.ghostComponent_teichmuller, WittVector.ghostComponent_apply,
        WittVector.ghostComponent_apply, aeval_wittPolynomial, aeval_wittPolynomial,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      simp only [WittVector.coeff_mk, mul_pow, ← pow_mul, ← pow_add, Nat.add_sub_cancel' hi]
      ring) R (WittVector.teichmuller p r) w
    simpa only [WittVector.teichmuller_coeff_zero, WittVector.coeff_mk] using
      congrArg (fun w => w.coeff n) key
  have hτ : ∀ (c : κ) (x : DieudonneModule p κ H),
      toCotangent p κ H (WittVector.teichmuller p c • x) = c • toCotangent p κ H x := by
    intro c x
    induction x using AddCommGroup.DirectLimit.induction_on with
    | ih n y =>
      have hs : WittVector.teichmuller p c • of p κ H n y =
          of p κ H n (WittVector.teichmuller p c • y) :=
        AddCommGroup.DirectLimit.lift_of _ _ _ _ _
      rw [← of, hs]
      cases n with
      | zero =>
        have h0 : ∀ z, toCotangent p κ H (of p κ H 0 z) = 0 :=
          fun _ => AddCommGroup.DirectLimit.lift_of _ _ _ _ _
        rw [h0, h0, smul_zero]
      | succ n =>
        have h1 : ∀ z, toCotangent p κ H (of p κ H (n + 1) z) = DieudonneLevel.toCotangent z :=
          fun _ => AddCommGroup.DirectLimit.lift_of _ _ _ _ _
        rw [h1, h1]
        have hit : ∀ (k : ℕ) (d : κ), (⇑(WittVector.frobeniusEquiv p κ).symm)^[k]
            (WittVector.teichmuller p d) = WittVector.teichmuller p
              ((⇑(_root_.frobeniusEquiv κ p).symm)^[k] d) ∧
            ((⇑(_root_.frobeniusEquiv κ p).symm)^[k] d) ^ p ^ k = d := by
          intro k
          induction k with
          | zero => exact fun d => ⟨rfl, pow_one d⟩
          | succ k ih =>
            intro d
            have h1 : (WittVector.frobeniusEquiv p κ).symm (WittVector.teichmuller p d) =
                WittVector.teichmuller p ((_root_.frobeniusEquiv κ p).symm d) := by
              rw [WittVector.frobeniusEquiv_symm_apply, WittVector.map_teichmuller]
              rfl
            refine ⟨by rw [Function.iterate_succ_apply, h1, (ih _).1]; rfl, ?_⟩
            rw [Function.iterate_succ_apply, pow_succ, pow_mul, (ih _).2, ← frobenius_def,
              frobenius_apply_frobeniusEquiv_symm]
        have hr : DieudonneLevel.rho (WittVector.teichmuller p c • y) =
            algebraMap κ H c * DieudonneLevel.rho y := by
          show (Additive.toMul y).ofConv (CoordRing.wittMulHom p κ (n + 1)
            ((⇑(WittVector.frobeniusEquiv p κ).symm)^[n + 1 - 1] (WittVector.teichmuller p c))
              (MvPolynomial.X (Fin.last n))) = _
          rw [Nat.add_sub_cancel, (hit n c).1, CoordRing.wittMulHom, CoordRing.bialgHomOfWitt_X,
            WittVector.map_teichmuller, hτw, ← map_pow, Fin.val_last, (hit n c).2]
          simp only [WittVector.extendByZero, WittVector.coeff_mk, lt_add_one, ↓reduceDIte]
          exact (map_mul _ _ _).trans (congrArg (· * (Additive.toMul y).ofConv
            (MvPolynomial.X (Fin.last n))) (AlgHomClass.commutes (Additive.toMul y).ofConv c))
        rw [DieudonneLevel.toCotangent, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
          ← algebraMap_smul H c, ← map_smul]
        exact congrArg (Ideal.toCotangent _) (Subtype.ext (hr.trans (smul_eq_mul _ _).symm))
  (frobeniusRange p κ H).liftQ
    { toFun := toCotangent p κ H
      map_add' := map_add _
      map_smul' := fun a x => by
        obtain ⟨b, hb⟩ : ∃ b : WittVector p κ,
            a = WittVector.teichmuller p (a.coeff 0) + (p : WittVector p κ) * b := by
          have h0 : ∀ i < 1, (a - WittVector.teichmuller p (a.coeff 0)).coeff i = 0 := by
            intro i hi
            rw [Nat.lt_one_iff.mp hi, ← WittVector.constantCoeff_apply, map_sub,
              WittVector.constantCoeff_apply, WittVector.constantCoeff_apply,
              WittVector.teichmuller_coeff_zero, sub_self]
          refine ⟨(WittVector.frobeniusEquiv p κ).symm
            ((a - WittVector.teichmuller p (a.coeff 0)).shift 1), ?_⟩
          rw [mul_comm, ← WittVector.verschiebung_frobenius, ← WittVector.frobeniusEquiv_apply,
            RingEquiv.apply_symm_apply, ← Function.iterate_one WittVector.verschiebung,
            ← WittVector.eq_iterate_verschiebung h0, add_sub_cancel]
        have hp : ∀ v : (RingHom.ker (Bialgebra.counitAlgHom κ H)).Cotangent, p • v = 0 :=
          fun v => by rw [← Nat.cast_smul_eq_nsmul κ, CharP.cast_eq_zero, zero_smul]
        show toCotangent p κ H (a • x) = WittVector.constantCoeff a • toCotangent p κ H x
        conv_lhs => rw [hb]
        rw [add_smul, mul_smul, Nat.cast_smul_eq_nsmul, map_add, map_nsmul, hp, add_zero, hτ,
          WittVector.constantCoeff_apply] }
    fun z hz => by
      obtain ⟨x, rfl⟩ := hz
      rw [LinearMap.mem_ker]
      change toCotangent p κ H (frobenius p κ H x) = 0
      induction x using AddCommGroup.DirectLimit.induction_on with
      | ih n y =>
        have hF : frobenius p κ H (of p κ H n y) =
            of p κ H n (DieudonneLevel.frobenius p κ H n y) :=
          AddCommGroup.DirectLimit.lift_of _ _ _ _ _
        rw [← of, hF]
        cases n with
        | zero => exact AddCommGroup.DirectLimit.lift_of _ _ _ _ _
        | succ m =>
          refine (AddCommGroup.DirectLimit.lift_of _ _ _ _ _).trans ?_
          show DieudonneLevel.toCotangent (DieudonneLevel.frobenius p κ H (m + 1) y) = 0
          rw [DieudonneLevel.toCotangent, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
            Ideal.toCotangent_eq_zero]
          show (Additive.toMul y).ofConv (CoordRing.frobeniusHom p κ (m + 1)
            (MvPolynomial.X (Fin.last m))) ∈ _
          rw [show CoordRing.frobeniusHom p κ (m + 1) (MvPolynomial.X (Fin.last m)) =
            MvPolynomial.X (Fin.last m) ^ p from CoordRing.bialgHomOfWitt_X p κ _ _ _ _]
          erw [map_pow]
          refine Ideal.pow_le_pow_right (Fact.out : p.Prime).two_le (Ideal.pow_mem_pow ?_ p)
          rw [RingHom.mem_ker, Bialgebra.counitAlgHom_apply]
          erw [CoalgHomClass.counit_comp_apply]
          exact MvPolynomial.aeval_X _ _

end DieudonneModule

end HopfAlgebra

namespace Bialgebra

variable (κ : Type u) [Field κ] (H H' H'' : Type v) [CommRing H] [Bialgebra κ H] [CommRing H']
  [Bialgebra κ H'] [CommRing H''] [Bialgebra κ H'']

/-- A bilinear map of Hopf algebras `μ : H ⊗ H' → H''`: a coalgebra map with `μ(1 ⊗ y) = ε(y)`,
`μ(x ⊗ 1) = ε(x)`, `μ(xx' ⊗ y) = Σ μ(x ⊗ y₁) μ(x' ⊗ y₂)` and `μ(x ⊗ yy') = Σ μ(x₁ ⊗ y) μ(x₂ ⊗ y')`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 1.3.32.
Catalogue: ht-con-induced-map-on-primitives-and-cotangent-space-from-a-bilinea. -/
structure BilinearHom where
  toCoalgHom : H ⊗[κ] H' →ₗc[κ] H''
  map_one_tmul : ∀ y, toCoalgHom (1 ⊗ₜ y) = algebraMap κ H'' (counit (R := κ) y)
  map_tmul_one : ∀ x, toCoalgHom (x ⊗ₜ 1) = algebraMap κ H'' (counit (R := κ) x)
  map_mul_tmul : ∀ x x' y, toCoalgHom ((x * x') ⊗ₜ y) = LinearMap.mul' κ H''
    (_root_.TensorProduct.map (toCoalgHom : H ⊗[κ] H' →ₗ[κ] H'') toCoalgHom
      (TensorProduct.tensorTensorTensorComm κ H H H' H' ((x ⊗ₜ x') ⊗ₜ comul (R := κ) y)))
  map_tmul_mul : ∀ x y y', toCoalgHom (x ⊗ₜ (y * y')) = LinearMap.mul' κ H''
    (_root_.TensorProduct.map (toCoalgHom : H ⊗[κ] H' →ₗ[κ] H'') toCoalgHom
      (TensorProduct.tensorTensorTensorComm κ H H H' H' (comul (R := κ) x ⊗ₜ (y ⊗ₜ y'))))

variable {κ H H' H''}

/-- The map `μ̄ : Prim(H) ⊗ m_{H'}/m_{H'}² → Prim(H'')`, `x ⊗ [y] ↦ μ(x ⊗ y)`, induced by a
bilinear map of Hopf algebras (`μ(x ⊗ y)` is primitive, and `μ(x ⊗ yy') = 0` for `y, y' ∈ m`).
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 1.3.32.
Catalogue: ht-con-induced-map-on-primitives-and-cotangent-space-from-a-bilinea. -/
def BilinearHom.primCotangent (μ : BilinearHom κ H H' H'') :
    primitives κ H ⊗[κ] (RingHom.ker (counitAlgHom κ H')).Cotangent →ₗ[κ] primitives κ H'' :=
  let L := μ.toCoalgHom
  have hprim : ∀ x : primitives κ H, ∀ y : H', L (x.1 ⊗ₜ y) ∈ primitives κ H'' := fun x y => by
    have hx : comul (R := κ) x.1 = x.1 ⊗ₜ[κ] 1 + 1 ⊗ₜ[κ] x.1 := x.2
    have key : ∀ z : H' ⊗[κ] H', _root_.TensorProduct.map (L : H ⊗[κ] H' →ₗ[κ] H'') L
        (AlgebraTensorModule.tensorTensorTensorComm κ κ κ κ H H H' H'
          ((x.1 ⊗ₜ[κ] 1 + 1 ⊗ₜ[κ] x.1) ⊗ₜ z)) =
        L (x.1 ⊗ₜ _root_.TensorProduct.rid κ H' (LinearMap.lTensor H' counit z)) ⊗ₜ 1 +
          1 ⊗ₜ L (x.1 ⊗ₜ _root_.TensorProduct.lid κ H' (LinearMap.rTensor H' counit z)) :=
        fun z => by
      induction z using TensorProduct.induction_on with
      | zero => simp only [tmul_zero, map_zero, zero_tmul, add_zero]
      | tmul a b => simp only [add_tmul, map_add,
          AlgebraTensorModule.tensorTensorTensorComm_tmul, map_tmul, LinearMap.coe_coe,
          μ.map_one_tmul, Algebra.algebraMap_eq_smul_one, tmul_smul, ← smul_tmul',
          LinearMap.lTensor_tmul, rid_tmul, map_smul, LinearMap.rTensor_tmul, lid_tmul, L]
      | add a b ha hb =>
        rw [tmul_add, map_add (AlgebraTensorModule.tensorTensorTensorComm κ κ κ κ H H H' H'),
          map_add (_root_.TensorProduct.map (L : H ⊗[κ] H' →ₗ[κ] H'') (L : H ⊗[κ] H' →ₗ[κ] H'')),
          ha, hb]
        simp only [map_add, tmul_add, add_tmul]
        abel
    show comul (R := κ) (L (x.1 ⊗ₜ y)) = L (x.1 ⊗ₜ y) ⊗ₜ[κ] 1 + 1 ⊗ₜ[κ] L (x.1 ⊗ₜ y)
    rw [← CoalgHomClass.map_comp_comul_apply L (x.1 ⊗ₜ y), TensorProduct.comul_tmul, hx]
    refine (key (comul y)).trans ?_
    rw [Coalgebra.lTensor_counit_comul, Coalgebra.rTensor_counit_comul,
      _root_.TensorProduct.rid_tmul, _root_.TensorProduct.lid_tmul, one_smul]
  let m := RingHom.ker (counitAlgHom κ H')
  let B : primitives κ H →ₗ[κ] m →ₗ[κ] primitives κ H'' := LinearMap.mk₂ κ
    (fun x y => ⟨L (x.1 ⊗ₜ y.1), hprim x y.1⟩)
    (fun x x' y => Subtype.ext (show L ((x.1 + x'.1) ⊗ₜ y.1) = L (x.1 ⊗ₜ y.1) + L (x'.1 ⊗ₜ y.1)
      by rw [add_tmul, map_add]))
    (fun c x y => Subtype.ext (show L ((c • x.1) ⊗ₜ y.1) = c • L (x.1 ⊗ₜ y.1)
      by rw [← smul_tmul', map_smul]))
    (fun x y y' => Subtype.ext (show L (x.1 ⊗ₜ (y.1 + y'.1)) = L (x.1 ⊗ₜ y.1) + L (x.1 ⊗ₜ y'.1)
      by rw [tmul_add, map_add]))
    (fun c x y => Subtype.ext (show L (x.1 ⊗ₜ (c • y.1)) = c • L (x.1 ⊗ₜ y.1)
      by rw [tmul_smul, map_smul]))
  have hker : ∀ x, (m • ⊤ : Submodule H' m).restrictScalars κ ≤ LinearMap.ker (B x) :=
    fun x y hy => by
      have hx : comul (R := κ) x.1 = x.1 ⊗ₜ[κ] 1 + 1 ⊗ₜ[κ] x.1 := x.2
      refine Submodule.smul_induction_on ((Submodule.restrictScalars_mem κ _ _).mp hy)
        (fun r hr z _ => ?_)
        (fun a b ha hb => Submodule.add_mem _ ha hb)
      have hr' : counit (R := κ) r = 0 := (RingHom.mem_ker (f := counitAlgHom κ H')).mp hr
      have hz' : counit (R := κ) (z : H') = 0 := (RingHom.mem_ker (f := counitAlgHom κ H')).mp z.2
      rw [LinearMap.mem_ker]
      refine Subtype.ext ?_
      simp only [LinearMap.mk₂_apply, SetLike.val_smul, smul_eq_mul, μ.map_tmul_mul, hx,
        add_tmul, map_add, tensorTensorTensorComm_tmul, map_tmul, LinearMap.coe_coe,
        μ.map_one_tmul, hz', map_zero, tmul_zero, hr', zero_tmul, add_zero,
        ZeroMemClass.coe_zero, B, L]
  TensorProduct.lift
    { toFun := fun x => ((m • ⊤ : Submodule H' m).restrictScalars κ).liftQ (B x) (hker x) ∘ₗ
        (Submodule.Quotient.restrictScalarsEquiv κ (m • ⊤ : Submodule H' m)).symm.toLinearMap
      map_add' := fun x x' => LinearMap.ext fun z => by
        obtain ⟨y, rfl⟩ := Ideal.toCotangent_surjective _ z
        exact LinearMap.congr_fun (map_add B x x') y
      map_smul' := fun c x => LinearMap.ext fun z => by
        obtain ⟨y, rfl⟩ := Ideal.toCotangent_surjective _ z
        exact LinearMap.congr_fun (map_smul B c x) y }

/-- Postcomposition `ψ ∘ μ` of a bilinear map of Hopf algebras with a bialgebra map.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 1.3.32.
Catalogue: ht-con-induced-map-on-primitives-and-cotangent-space-from-a-bilinea. -/
def BilinearHom.postcomp {K : Type v} [CommRing K] [Bialgebra κ K] (ψ : H'' →ₐc[κ] K)
    (μ : BilinearHom κ H H' H'') : BilinearHom κ H H' K :=
  have hmul : ∀ w : (H ⊗[κ] H') ⊗[κ] (H ⊗[κ] H'), ψ (LinearMap.mul' κ H''
      (_root_.TensorProduct.map (μ.toCoalgHom : H ⊗[κ] H' →ₗ[κ] H'') μ.toCoalgHom w)) =
      LinearMap.mul' κ K (_root_.TensorProduct.map ((ψ.toCoalgHom.comp μ.toCoalgHom :
        H ⊗[κ] H' →ₗc[κ] K) : H ⊗[κ] H' →ₗ[κ] K) (ψ.toCoalgHom.comp μ.toCoalgHom) w) := fun w => by
    induction w using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul a b =>
      simp only [map_tmul, LinearMap.coe_coe, LinearMap.mul'_apply, map_mul,
        CoalgHom.comp_toLinearMap, LinearMap.coe_comp, Function.comp_apply]
      rfl
    | add a b ha hb => simp only [map_add, ha, hb]
  { toCoalgHom := ψ.toCoalgHom.comp μ.toCoalgHom
    map_one_tmul := fun y => (congrArg ψ (μ.map_one_tmul y)).trans (AlgHomClass.commutes ψ _)
    map_tmul_one := fun x => (congrArg ψ (μ.map_tmul_one x)).trans (AlgHomClass.commutes ψ _)
    map_mul_tmul := fun x x' y => (congrArg ψ (μ.map_mul_tmul x x' y)).trans (hmul _)
    map_tmul_mul := fun x y y' => (congrArg ψ (μ.map_tmul_mul x y y')).trans (hmul _) }

/-- Precomposition `μ ∘ (f ⊗ g)` of a bilinear map of Hopf algebras with bialgebra maps.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 1.3.32.
Catalogue: ht-con-induced-map-on-primitives-and-cotangent-space-from-a-bilinea. -/
def BilinearHom.precomp {H₀ H₀' : Type v} [CommRing H₀] [Bialgebra κ H₀] [CommRing H₀']
    [Bialgebra κ H₀'] (f : H₀ →ₐc[κ] H) (g : H₀' →ₐc[κ] H') (μ : BilinearHom κ H H' H'') :
    BilinearHom κ H₀ H₀' H'' :=
  let L : H₀ ⊗[κ] H₀' →ₗc[κ] H'' := μ.toCoalgHom.comp
    (Coalgebra.TensorProduct.map (f : H₀ →ₗc[κ] H) (g : H₀' →ₗc[κ] H'))
  have hL : ∀ x y, L (x ⊗ₜ y) = μ.toCoalgHom (f x ⊗ₜ g y) := fun _ _ => rfl
  { toCoalgHom := L
    map_one_tmul := fun y => by
      rw [hL, map_one, μ.map_one_tmul, CoalgHomClass.counit_comp_apply]
    map_tmul_one := fun x => by
      rw [hL, map_one, μ.map_tmul_one, CoalgHomClass.counit_comp_apply]
    map_mul_tmul := fun x x' y => by
      rw [hL, map_mul, μ.map_mul_tmul, ← CoalgHomClass.map_comp_comul_apply g y]
      generalize comul (R := κ) y = w
      induction w using TensorProduct.induction_on with
      | zero => simp only [map_zero, tmul_zero]
      | tmul b b' => rfl
      | add a b ha hb => simp only [map_add, tmul_add, ha, hb]
    map_tmul_mul := fun x y y' => by
      rw [hL, map_mul, μ.map_tmul_mul, ← CoalgHomClass.map_comp_comul_apply f x]
      generalize comul (R := κ) x = w
      induction w using TensorProduct.induction_on with
      | zero => simp only [map_zero, zero_tmul]
      | tmul b b' => rfl
      | add a b ha hb => simp only [map_add, add_tmul, ha, hb] }

end Bialgebra

namespace CommCocommBialgCat

variable (κ : Type u) [Field κ]

/-- The nonunital symmetric monoidal structure on `Hopf^c_κ` given by `⊠`: a bifunctor with maps
`H ⊠ H' → K` the bilinear maps `H ⊗ H' → K`, naturally in `H`, `H'` and `K` (the universal
property of the box product), with associator and braiding satisfying the pentagon, hexagon and
symmetry (no unit: `κ` is not connected for `⊠`).
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 1.3.22.
Catalogue: ht-con-nonunital-symmetric-monoidal-structure-on-connected-hopf-alg. -/
structure ConnectedBoxMonoidal where
  tensor : ConnectedHopfCat.{u, u} κ ⥤ ConnectedHopfCat.{u, u} κ ⥤ ConnectedHopfCat.{u, u} κ
  homEquiv : ∀ H H' K : ConnectedHopfCat.{u, u} κ, ((tensor.obj H).obj H' ⟶ K) ≃
    Bialgebra.BilinearHom κ H.obj.obj.obj H'.obj.obj.obj K.obj.obj.obj
  homEquiv_comp : ∀ {H H' K K' : ConnectedHopfCat.{u, u} κ} (φ : (tensor.obj H).obj H' ⟶ K)
    (ψ : K ⟶ K'), homEquiv H H' K' (φ ≫ ψ) = (homEquiv H H' K φ).postcomp ψ.hom.hom.hom.hom
  homEquiv_precomp : ∀ {H₀ H₀' H H' K : ConnectedHopfCat.{u, u} κ} (f : H₀ ⟶ H) (g : H₀' ⟶ H')
    (φ : (tensor.obj H).obj H' ⟶ K), homEquiv H₀ H₀' K
      ((tensor.map f).app H₀' ≫ (tensor.obj H).map g ≫ φ) =
      (homEquiv H H' K φ).precomp f.hom.hom.hom.hom g.hom.hom.hom.hom
  associator : bifunctorComp₁₂ tensor tensor ≅ bifunctorComp₂₃ tensor tensor
  braiding : tensor ≅ tensor.flip
  pentagon : ∀ a b c d, (tensor.map (((associator.hom.app a).app b).app c)).app d ≫
      ((associator.hom.app a).app ((tensor.obj b).obj c)).app d ≫
      (tensor.obj a).map (((associator.hom.app b).app c).app d) =
    ((associator.hom.app ((tensor.obj a).obj b)).app c).app d ≫
      ((associator.hom.app a).app b).app ((tensor.obj c).obj d)
  hexagon : ∀ a b c, ((associator.hom.app a).app b).app c ≫
      (braiding.hom.app a).app ((tensor.obj b).obj c) ≫ ((associator.hom.app b).app c).app a =
    (tensor.map ((braiding.hom.app a).app b)).app c ≫ ((associator.hom.app b).app a).app c ≫
      (tensor.obj b).map ((braiding.hom.app a).app c)
  symmetry : ∀ a b, (braiding.hom.app a).app b ≫ (braiding.hom.app b).app a = 𝟙 _

variable {κ}

/-- The pairing `μₙ(f, g) = ιₙ ≫ (f ⊠ g) : W → H ⊠ H'` on `Hom(W, H) × Hom(W, H')` for a
diagonal `ι : W → W ⊠ W`; at `W = Wtκ_n`, `ι = ιₙ` these assemble to `DM(H) × DM(H') → DM(H ⊠ H')`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.3.26.
Catalogue: ht-con-induced-pairing-on-dieudonn-modules-of-the-hopf-algebra-tens. -/
def ConnectedBoxMonoidal.pairing (T : ConnectedBoxMonoidal κ) {W H H' : ConnectedHopfCat.{u, u} κ}
    (ι : W ⟶ (T.tensor.obj W).obj W) (f : W ⟶ H) (g : W ⟶ H') : W ⟶ (T.tensor.obj H).obj H' :=
  ι ≫ (T.tensor.map f).app W ≫ (T.tensor.obj H).map g

end CommCocommBialgCat

