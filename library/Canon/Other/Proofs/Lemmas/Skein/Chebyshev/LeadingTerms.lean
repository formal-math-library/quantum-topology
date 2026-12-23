import Canon.Other.Proofs.Lemmas.Algebra.Chebyshev.Monic
import Canon.Other.Proofs.Lemmas.Algebra.StandardFaces.GradedThreading
import Canon.Other.Proofs.Lemmas.Algebra.StandardFaces.Leading
import Canon.Other.Proofs.Skein.ChebyshevFrobenius

/-!
# Leading terms of Chebyshev–Frobenius homomorphisms

When both skein algebras carry leading-term data of one shape in which each basis member is a
multiple of a product of simple loops at exponents that add up to its own, a Chebyshev–Frobenius
homomorphism of degree `m` leads at `m` times each exponent; so it is injective, and its target
is a domain if its source is one.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

open StandardFaces

/-- A Chebyshev polynomial in a homogeneous element is homogeneous when the classes have order
two. -/
theorem StandardFaces.Data.IsGraded.aeval_chebyshev {ι G k A : Type*} [AddCommGroup G] [Field k]
    [Ring A] [Algebra k A] {S : Shape ι} {D : Data S k A} {cls : (ι → ℕ) →+ G}
    (hD : D.IsGraded cls) (h2 : ∀ g : G, 2 • g = 0) {g : G} {x : A}
    (hx : D.IsHomogeneous cls g x) (n : ℕ) :
    D.IsHomogeneous cls (n • g) (Polynomial.aeval x (Polynomial.Chebyshev.C k n)) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [Nat.cast_zero, Polynomial.Chebyshev.C_zero, map_ofNat, zero_nsmul]
    exact map_ofNat (algebraMap k A) 2 ▸ (Data.degreeZero hD).algebraMap_mem 2
  | one => simpa using hx
  | more n ih₀ ih₁ =>
    have h := hD.mul hx ih₁
    rw [← succ_nsmul'] at h
    intro s hs
    rw [Nat.cast_add, Nat.cast_two, Polynomial.Chebyshev.C_add_two, map_sub, map_mul,
      Polynomial.aeval_X, map_sub, Finsupp.sub_apply] at hs
    rcases ne_or_eq (D.basis.repr (x * Polynomial.aeval x
        (Polynomial.Chebyshev.C k ((n : ℤ) + 1))) s) 0 with h' | h'
    · exact h s (by exact_mod_cast h')
    · rw [ih₀ s (by simpa [h'] using hs), add_nsmul, h2, add_zero]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F] {o : ManifoldOrientation I F}
  {k : Type*} [Field k] {ε ζ : kˣ} {ι : Type*} {S : Shape ι}

/-- A Chebyshev–Frobenius homomorphism of positive degree `m` sends a basis member, decomposed
into simple loops, to a non-zero multiple of the member at `m` times its exponent, up to lower
weight. -/
theorem IsChebyshevThreading.exists_leading {m : ℕ} [NeZero m]
    {Ch : SkeinAlgebra o k ε →ₐ[k] SkeinAlgebra o k ζ} (hCh : IsChebyshevThreading m Ch)
    (DC : Data S k (SkeinAlgebra o k ε)) (DA : Data S k (SkeinAlgebra o k ζ)) (s : S.L)
    (l : List S.L) (hs : (s : ι → ℕ) = (l.map fun t : S.L => (t : ι → ℕ)).sum)
    (hl : ∀ t ∈ l, 0 < S.weight t ∧ ∃ (γ : SimpleClosedCurve I F) (a b : k), a ≠ 0 ∧ b ≠ 0 ∧
      DC.basis t = a • γ.skein o k ε ∧ DA.basis t = b • γ.skein o k ζ)
    {c : k} (hc : c ≠ 0) (hprod : DC.basis s = c • (l.map DC.basis).prod) :
    ∃ u : k, u ≠ 0 ∧
      DA.deg (Ch (DC.basis s) - u • DA.basis ⟨m • (s : ι → ℕ), S.nsmul_std m s s.2⟩) <
        ((m * S.weight s : ℕ) : WithBot ℕ) := by
  have hlead : ∀ t ∈ l, ∃ u : k, u ≠ 0 ∧
      DA.deg (Ch (DC.basis t) - u • DA.basis ⟨m • (t : ι → ℕ), S.nsmul_std m t t.2⟩) <
        (S.weight (m • (t : ι → ℕ)) : WithBot ℕ) := fun t ht => by
    obtain ⟨hw, γ, a, b, ha, hb, hC, hA⟩ := hl t ht
    obtain ⟨hmon, hdeg⟩ := monic_natDegree_chebyshevC (R := k) (Nat.pos_of_neZero m)
    obtain ⟨u, hu, hd⟩ := DA.exists_leading_aeval hw (inv_ne_zero hb) hmon
    simp only [hdeg] at hd
    refine ⟨a * u, mul_ne_zero ha hu, ?_⟩
    rw [hC, map_smul, hCh γ, show γ.skein o k ζ = b⁻¹ • DA.basis t by
      rw [hA, smul_smul, inv_mul_cancel₀ hb, one_smul], mul_smul, ← smul_sub]
    exact (DA.deg_smul_le _ _).trans_lt hd
  obtain ⟨u, hu, hd⟩ := DA.exists_leading_prod m (fun t => Ch (DC.basis t)) l hlead s hs
  refine ⟨c * u, mul_ne_zero hc hu, ?_⟩
  rw [hprod, map_smul, map_list_prod, List.map_map, mul_smul, ← smul_sub]
  rw [map_nsmul, smul_eq_mul] at hd
  exact (DA.deg_smul_le _ _).trans_lt hd

/-- With leading-term data in which every member decomposes into simple loops, every
Chebyshev–Frobenius homomorphism of positive degree is injective. -/
theorem IsChebyshevThreading.injective_of_loops {m : ℕ} [NeZero m]
    {Ch : SkeinAlgebra o k ε →ₐ[k] SkeinAlgebra o k ζ} (hCh : IsChebyshevThreading m Ch)
    (DC : Data S k (SkeinAlgebra o k ε)) (DA : Data S k (SkeinAlgebra o k ζ))
    (hloops : ∀ s : S.L, ∃ l : List S.L,
      (s : ι → ℕ) = (l.map fun t : S.L => (t : ι → ℕ)).sum ∧
      (∀ t ∈ l, 0 < S.weight t ∧ ∃ (γ : SimpleClosedCurve I F) (a b : k), a ≠ 0 ∧ b ≠ 0 ∧
        DC.basis t = a • γ.skein o k ε ∧ DA.basis t = b • γ.skein o k ζ) ∧
      ∃ c : k, c ≠ 0 ∧ DC.basis s = c • (l.map DC.basis).prod) :
    Function.Injective Ch :=
  Data.injective_of_leading DC DA Ch.toLinearMap fun s => by
    obtain ⟨l, hs, hl, c, hc, hprod⟩ := hloops s
    exact hCh.exists_leading DC DA s l hs hl hc hprod

/-- With graded data that decompose into loops, classes having order two, a Chebyshev–Frobenius
homomorphism sends a basis member to an element of `m` times its class. -/
theorem IsChebyshevThreading.isHomogeneous_map_basis {G : Type*} [AddCommGroup G] {m : ℕ}
    {Ch : SkeinAlgebra o k ε →ₐ[k] SkeinAlgebra o k ζ} (hCh : IsChebyshevThreading m Ch)
    (DM : Data S k (SkeinAlgebra o k ε)) (DA : Data S k (SkeinAlgebra o k ζ))
    (h2 : ∀ g : G, 2 • g = 0) {cls : (ι → ℕ) →+ G} (hA : DA.IsGraded cls)
    (hloops : ∀ s : S.L, ∃ l : List S.L,
      (s : ι → ℕ) = (l.map fun t : S.L => (t : ι → ℕ)).sum ∧
      (∀ t ∈ l, 0 < S.weight t ∧ ∃ (γ : SimpleClosedCurve I F) (a b : k), a ≠ 0 ∧ b ≠ 0 ∧
        DM.basis t = a • γ.skein o k ε ∧ DA.basis t = b • γ.skein o k ζ) ∧
      ∃ c : k, c ≠ 0 ∧ DM.basis s = c • (l.map DM.basis).prod)
    (s : S.L) : DA.IsHomogeneous cls (m • cls s) (Ch (DM.basis s)) := by
  have hhom : ∀ t : S.L, DA.IsHomogeneous cls (cls t) (DA.basis t) := fun t x hx => by
    rw [DA.basis.repr_self, Finsupp.single_apply_ne_zero] at hx
    rw [hx.1]
  obtain ⟨l, hs, hl, c, hc, hprod⟩ := hloops s
  have key : ∀ Q : List S.L, (∀ t ∈ Q, t ∈ l) → DA.IsHomogeneous cls
      (m • cls (Q.map fun t : S.L => (t : ι → ℕ)).sum) (Ch (Q.map DM.basis).prod) := by
    intro Q
    induction Q with
    | nil =>
      intro _
      rw [List.map_nil, List.map_nil, List.sum_nil, List.prod_nil, map_zero, nsmul_zero, map_one]
      exact Data.isHomogeneous_one
    | cons t Q ih =>
      intro hQ
      rw [List.map_cons, List.map_cons, List.sum_cons, List.prod_cons, map_add, nsmul_add, map_mul]
      refine hA.mul ?_ (ih fun x hx => hQ x (List.mem_cons_of_mem _ hx))
      obtain ⟨-, η, a, b, -, hb, hM, hA'⟩ := hl t (hQ t List.mem_cons_self)
      rw [hM, map_smul, hCh η]
      intro x hx
      refine hA.aeval_chebyshev h2 (g := cls t) (x := η.skein o k ζ) (fun y hy => ?_) m x
        fun h0 => hx (by rw [map_smul, Finsupp.smul_apply, h0, smul_zero])
      refine hhom t y ?_
      rw [hA', map_smul, Finsupp.smul_apply, smul_eq_mul]
      exact mul_ne_zero hb hy
  intro x hx
  rw [hprod, map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul] at hx
  rw [hs]
  exact key l (fun _ h => h) x (right_ne_zero_of_mul hx)

variable [Finite ι]

/-- A Chebyshev–Frobenius homomorphism of positive degree from a commutative domain makes the
target a domain when both carry leading-term data that decompose into simple loops; its values
need not be central. -/
theorem IsChebyshevThreading.isDomain_of_loops {m : ℕ} [NeZero m]
    {Ch : SkeinAlgebra o k ε →ₐ[k] SkeinAlgebra o k ζ} (hCh : IsChebyshevThreading m Ch)
    (hcomm : ∀ x y : SkeinAlgebra o k ε, x * y = y * x) [IsDomain (SkeinAlgebra o k ε)]
    (DC : Data S k (SkeinAlgebra o k ε)) (DA : Data S k (SkeinAlgebra o k ζ))
    (hloops : ∀ s : S.L, ∃ l : List S.L,
      (s : ι → ℕ) = (l.map fun t : S.L => (t : ι → ℕ)).sum ∧
      (∀ t ∈ l, 0 < S.weight t ∧ ∃ (γ : SimpleClosedCurve I F) (a b : k), a ≠ 0 ∧ b ≠ 0 ∧
        DC.basis t = a • γ.skein o k ε ∧ DA.basis t = b • γ.skein o k ζ) ∧
      ∃ c : k, c ≠ 0 ∧ DC.basis s = c • (l.map DC.basis).prod) :
    IsDomain (SkeinAlgebra o k ζ) := by
  let : CommRing (SkeinAlgebra o k ε) :=
    { (inferInstance : Ring (SkeinAlgebra o k ε)) with mul_comm := hcomm }
  let : Module (SkeinAlgebra o k ε) (SkeinAlgebra o k ζ) := Module.compHom _ Ch.toRingHom
  have : IsScalarTower k (SkeinAlgebra o k ε) (SkeinAlgebra o k ζ) := ⟨fun r c x => by
    show Ch (r • c) * x = r • (Ch c * x)
    rw [map_smul, smul_mul_assoc]⟩
  have : IsScalarTower (SkeinAlgebra o k ε) (SkeinAlgebra o k ζ) (SkeinAlgebra o k ζ) :=
    ⟨fun c x y => mul_assoc (Ch c) x y⟩
  have hthr : Data.IsThreading DC DA m := fun s => by
    obtain ⟨l, hs, hl, c, hc, hprod⟩ := hloops s
    rw [show (RingHom.smulOneHom (DC.basis s) : SkeinAlgebra o k ζ) = Ch (DC.basis s) from
      mul_one _]
    exact hCh.exists_leading DC DA s l hs hl hc hprod
  have := Data.noZeroDivisors_of_threading hthr
  have : Nontrivial (SkeinAlgebra o k ζ) := ⟨⟨_, _, DA.basis.ne_zero ⟨0, S.zero_std⟩⟩⟩
  exact NoZeroDivisors.to_isDomain _

end Canon

end
